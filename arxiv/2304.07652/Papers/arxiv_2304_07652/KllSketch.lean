module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-GK KLL Sketch, Compactor Hierarchy, and Reservoir Sampler

This module formalizes the non-GK KLL sketch architecture from Sections 2 and 4 of Schiefer,
Chen, Indyk, Narayanan, Silwal, and Wagner, *"Learned Interpolation for Better Streaming
Quantile Approximation with Worst-Case Guarantees"* (`arXiv:2304.07652`):

* Exact single-compactor even/odd sorting compaction (`compactHalf`) and its exact per-compaction
  rank error (`0` on even ranks, `± 1` on odd ranks, `main.tex:151-155`).
* The `O(1)`-space block reservoir sampler implementing the lowest `H''` capacity-2 compactors
  (`main.tex:267-269`), together with its exact Hoeffding concentration bound via
  `Cslib.Probability.HasBoundedDifferences.pi_abs_sub_mean_ge`.
* The one-pass streaming KLL compactor hierarchy (`KllState`, `kllStreamStep`, `kllStreamRun`),
  its exact pointwise equivalence to the level-by-level compaction pipeline (`kllCascade`,
  `levelStream`), space bounds, `Nodup` preservation, compaction-count bounds
  (`m_h * k_h * 2^h ≤ n`), and level-by-level prefix invariance (`S'_b(X) = S_b(X)` for
  `b < H - t`, `main.tex:264-265`).

## Main definitions

* `Papers.arxiv_2304_07652.Kll.trueRank`, `Papers.arxiv_2304_07652.Kll.realRank`: exact rank
  `R(q) = |{i : x_i ≤ q}|` (`main.tex:72`).
* `Papers.arxiv_2304_07652.Kll.compactHalf`: single KLL compaction sorting items and keeping
  even or odd indices (`main.tex:131-136`).
* `Papers.arxiv_2304_07652.Kll.samplerPMF`, `Papers.arxiv_2304_07652.Kll.samplerOutput`,
  `Papers.arxiv_2304_07652.Kll.samplerRank`: block reservoir sampler for the bottom `H''`
  capacity-2 levels (`main.tex:267-269`).
* `Papers.arxiv_2304_07652.Kll.KllState`, `Papers.arxiv_2304_07652.Kll.kllStreamRun`,
  `Papers.arxiv_2304_07652.Kll.levelStream`: streaming and level-by-level KLL hierarchies.

## Main results

* `Papers.arxiv_2304_07652.Kll.compactHalf_rank_error`: exact per-compaction rank change.
* `Papers.arxiv_2304_07652.Kll.sampler_hoeffding_le`: exact two-sided Hoeffding bound
  `2 * exp (-2 * τ² / (n * 2^{H''}))` for the sampler on any stream length `n`.
* `Papers.arxiv_2304_07652.Kll.kllStreamRun_eq_cascade`: pointwise equivalence between
  one-pass item-by-item streaming and the level-by-level cascade.
* `Papers.arxiv_2304_07652.Kll.kllStreamRun_summary`: space bound, `Nodup` preservation, and
  exact telescoping rank-error decomposition across all levels (`main.tex:261`).
* `Papers.arxiv_2304_07652.Kll.kllStreamRun_prefix_eq`: prefix invariance `S'_b(X) = S_b(X)`
  for all levels `b < L` (`main.tex:264-265`).
-/

public section

namespace Papers.arxiv_2304_07652

namespace Kll

/-! ### True Rank and Single-Compactor Even/Odd Compaction (`main.tex:72, 131-155`) -/

/-- Exact integer rank `R(q) = |{i : x_i ≤ q}|` of query `q` in stream `xs` (`main.tex:72`). -/
noncomputable def trueRank (xs : List ℝ) (q : ℝ) : ℕ := by
  classical
  exact (xs.filter (fun x => decide (x ≤ q))).length

/-- Real-valued exact rank `(trueRank xs q : ℝ)`. -/
@[expose] noncomputable def realRank (xs : List ℝ) (q : ℝ) : ℝ :=
  (trueRank xs q : ℝ)

theorem trueRank_nil (q : ℝ) : trueRank [] q = 0 := by
  classical
  simp [trueRank]

theorem trueRank_append (xs ys : List ℝ) (q : ℝ) :
    trueRank (xs ++ ys) q = trueRank xs q + trueRank ys q := by
  classical
  simp [trueRank, List.filter_append]

theorem trueRank_cons (x : ℝ) (xs : List ℝ) (q : ℝ) :
    trueRank (x :: xs) q = (if x ≤ q then 1 else 0) + trueRank xs q := by
  classical
  unfold trueRank
  by_cases h : x ≤ q <;> simp [h]
  omega

theorem trueRank_singleton (x q : ℝ) :
    trueRank [x] q = if x ≤ q then 1 else 0 := by
  rw [trueRank_cons, trueRank_nil, add_zero]

theorem trueRank_perm {xs ys : List ℝ} (h : xs.Perm ys) (q : ℝ) :
    trueRank xs q = trueRank ys q := by
  classical
  unfold trueRank
  exact (h.filter _).length_eq

theorem trueRank_le_length (xs : List ℝ) (q : ℝ) : trueRank xs q ≤ xs.length := by
  classical
  exact List.length_filter_le _ _

theorem realRank_append (xs ys : List ℝ) (q : ℝ) :
    realRank (xs ++ ys) q = realRank xs q + realRank ys q := by
  unfold realRank
  rw [trueRank_append, Nat.cast_add]

/-- Keep elements at even 0-based indices (`chooseOdd = true`, corresponding to 1-based odd
positions) or odd 0-based indices (`chooseOdd = false`, 1-based even positions). -/
def takeHalf : Bool → List ℝ → List ℝ
  | _, [] => []
  | true, [a] => [a]
  | false, [_] => []
  | true, a :: _ :: rest => a :: takeHalf true rest
  | false, _ :: b :: rest => b :: takeHalf false rest

/-- Single KLL compaction (`main.tex:131-136`): sort `xs` and retain either the odd-indexed
(`chooseOdd = true`) or even-indexed (`chooseOdd = false`) 1-based elements. -/
noncomputable def compactHalf (xs : List ℝ) (chooseOdd : Bool) : List ℝ := by
  classical
  exact takeHalf chooseOdd (xs.mergeSort (fun a b => decide (a ≤ b)))

theorem takeHalf_length_even (b : Bool) :
    ∀ xs : List ℝ, 2 ∣ xs.length → 2 * (takeHalf b xs).length = xs.length
  | [], _ => by cases b <;> simp [takeHalf]
  | [_], h => by simp at h
  | a :: c :: rest, h => by
    have hrest : 2 ∣ rest.length := by
      simp only [List.length_cons] at h
      omega
    have ih := takeHalf_length_even b rest hrest
    cases b <;> simp only [takeHalf, List.length_cons] <;> omega

theorem takeHalf_subset (b : Bool) : ∀ (xs : List ℝ) {x : ℝ}, x ∈ takeHalf b xs → x ∈ xs
  | [], _, h => by cases b <;> simp [takeHalf] at h
  | [a], x, h => by
    cases b
    · simp [takeHalf] at h
    · simp only [takeHalf, List.mem_singleton] at h ⊢
      exact h
  | a :: c :: rest, x, h => by
    cases b
    · simp only [takeHalf, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (takeHalf_subset false rest hr))
    · simp only [takeHalf, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (takeHalf_subset true rest hr))

theorem takeHalf_nodup (b : Bool) : ∀ {xs : List ℝ}, xs.Nodup → (takeHalf b xs).Nodup
  | [], _ => by cases b <;> simp [takeHalf]
  | [_], _ => by cases b <;> simp [takeHalf]
  | a :: c :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have hnd_c := List.nodup_cons.1 hnd.2
    have ih := takeHalf_nodup b hnd_c.2
    cases b
    · simp only [takeHalf, List.nodup_cons]
      refine ⟨fun hmem => hnd_c.1 (takeHalf_subset false rest hmem), ih⟩
    · simp only [takeHalf, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_cons_of_mem _ (takeHalf_subset true rest hmem)), ih⟩

theorem compactHalf_length {xs : List ℝ} (heven : 2 ∣ xs.length) (b : Bool) :
    2 * (compactHalf xs b).length = xs.length := by
  classical
  unfold compactHalf
  have hlen : (xs.mergeSort (fun a c => decide (a ≤ c))).length = xs.length :=
    List.length_mergeSort _
  rw [← hlen] at heven ⊢
  exact takeHalf_length_even b _ heven

theorem compactHalf_subset (xs : List ℝ) (b : Bool) {x : ℝ} (hx : x ∈ compactHalf xs b) :
    x ∈ xs := by
  classical
  unfold compactHalf at hx
  exact (List.mergeSort_perm xs _).subset (takeHalf_subset b _ hx)

theorem compactHalf_nodup {xs : List ℝ} (hnd : xs.Nodup) (b : Bool) :
    (compactHalf xs b).Nodup := by
  classical
  unfold compactHalf
  exact takeHalf_nodup b ((List.mergeSort_perm xs _).nodup_iff.2 hnd)

/-- Exact rank count of `takeHalf b s` on a sorted (`Pairwise (· ≤ ·)`) list `s` of even length. -/
private theorem takeHalf_trueRank_sorted (q : ℝ) :
    ∀ (s : List ℝ), s.Pairwise (· ≤ ·) → 2 ∣ s.length →
      (2 * (trueRank (takeHalf true s) q : ℝ) - (trueRank s q : ℝ) =
        if Even (trueRank s q) then 0 else 1) ∧
      (2 * (trueRank (takeHalf false s) q : ℝ) - (trueRank s q : ℝ) =
        if Even (trueRank s q) then 0 else -1)
  | [], _, _ => by simp [takeHalf, trueRank_nil]
  | [_], _, h => by simp at h
  | a :: c :: rest, hpair, heven => by
    have hrest_even : 2 ∣ rest.length := by simp only [List.length_cons] at heven; omega
    have hac : a ≤ c := (List.pairwise_cons.1 hpair).1 c List.mem_cons_self
    have hrest_pair : rest.Pairwise (· ≤ ·) :=
      (List.pairwise_cons.1 (List.pairwise_cons.1 hpair).2).2
    have hrest_ge : ∀ x ∈ rest, c ≤ x := (List.pairwise_cons.1 (List.pairwise_cons.1 hpair).2).1
    have ih := takeHalf_trueRank_sorted q rest hrest_pair hrest_even
    by_cases hc : c ≤ q
    · have ha : a ≤ q := hac.trans hc
      have htot : trueRank (a :: c :: rest) q = 2 + trueRank rest q := by
        simp only [trueRank_cons, ha, hc, ↓reduceIte]; omega
      have ht : trueRank (takeHalf true (a :: c :: rest)) q =
          1 + trueRank (takeHalf true rest) q := by
        simp only [takeHalf, trueRank_cons, ha, ↓reduceIte]
      have hf : trueRank (takeHalf false (a :: c :: rest)) q =
          1 + trueRank (takeHalf false rest) q := by
        simp only [takeHalf, trueRank_cons, hc, ↓reduceIte]
      have hev_iff : Even (2 + trueRank rest q) ↔ Even (trueRank rest q) := by
        constructor
        · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; omega
        · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; omega
      rw [htot, ht, hf, if_congr hev_iff rfl rfl, if_congr hev_iff rfl rfl]
      push_cast
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    · have hrest0 : trueRank rest q = 0 := by
        classical
        unfold trueRank
        rw [List.filter_eq_nil_iff.2 fun x hx => by
          simp only [decide_eq_true_eq, not_le]
          exact lt_of_lt_of_le (not_le.mp hc) (hrest_ge x hx), List.length_nil]
      have ht0 : trueRank (takeHalf true rest) q = 0 := by
        have h := ih.1; simp only [hrest0, show Even (0 : ℕ) by decide, ↓reduceIte,
          Nat.cast_zero, sub_zero] at h
        exact_mod_cast (show (trueRank (takeHalf true rest) q : ℝ) = 0 by linarith)
      have hf0 : trueRank (takeHalf false rest) q = 0 := by
        have h := ih.2; simp only [hrest0, show Even (0 : ℕ) by decide, ↓reduceIte,
          Nat.cast_zero, sub_zero] at h
        exact_mod_cast (show (trueRank (takeHalf false rest) q : ℝ) = 0 by linarith)
      by_cases ha : a ≤ q
      · simp only [takeHalf, trueRank_cons, ha, hc, ↓reduceIte, hrest0, ht0, hf0,
          show ¬ Even (1 : ℕ) by decide]; norm_num
      · simp only [takeHalf, trueRank_cons, ha, hc, ↓reduceIte, hrest0, ht0, hf0]; norm_num

/-- **Exact per-compaction KLL rank error** (`main.tex:151-155`):
for any buffer `xs` of even length and any query `q : ℝ`, a single KLL compaction changes
weighted rank by `0` if `trueRank xs q` is even, and by `+1` (`chooseOdd = true`) or `-1`
(`chooseOdd = false`) if `trueRank xs q` is odd (in units of the level's weight `w_h = 2^h`). -/
theorem compactHalf_rank_error {xs : List ℝ} (heven : 2 ∣ xs.length) (b : Bool) (q : ℝ) :
    2 * (trueRank (compactHalf xs b) q : ℝ) - (trueRank xs q : ℝ) =
      if Even (trueRank xs q) then 0 else if b then 1 else -1 := by
  classical
  let s := xs.mergeSort (fun a c => decide (a ≤ c))
  have hperm : s.Perm xs := List.mergeSort_perm xs _
  have hrank : trueRank s q = trueRank xs q := trueRank_perm hperm q
  have hlen : 2 ∣ s.length := by rw [hperm.length_eq]; exact heven
  have hpair : s.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort' (r := fun a c : ℝ => a ≤ c) xs
    have hdec : (fun a c : ℝ => decide (a ≤ c)) = (fun a c : ℝ => decide (a ≤ c)) := rfl
    simpa [s] using h
  have hboth := takeHalf_trueRank_sorted q s hpair hlen
  unfold compactHalf
  rw [← hrank]
  cases b
  · simpa using hboth.2
  · simpa using hboth.1

/-! ### `O(1)`-Space Block Reservoir Sampler (`main.tex:267-269`) -/

/-- Number of blocks (full blocks of size `2^{H''}` plus an optional partial tail block)
partitioning a stream of length `n` at sampler height `H''`. -/
@[expose] def samplerNumBlocks (n H'' : ℕ) : ℕ :=
  n / 2 ^ H'' + if n % 2 ^ H'' = 0 then 0 else 1

/-- Size of block `i` in the partition of length `n` into blocks of size `2^{H''}`. -/
@[expose] def samplerBlockSize (n H'' : ℕ) (i : Fin (samplerNumBlocks n H'')) : ℕ :=
  if i.val < n / 2 ^ H'' then 2 ^ H'' else n % 2 ^ H''

theorem samplerNumBlocks_eq_of_mod_zero {n H'' : ℕ} (h : n % 2 ^ H'' = 0) :
    samplerNumBlocks n H'' = n / 2 ^ H'' := by simp [samplerNumBlocks, h]

theorem samplerNumBlocks_eq_of_mod_ne_zero {n H'' : ℕ} (h : n % 2 ^ H'' ≠ 0) :
    samplerNumBlocks n H'' = n / 2 ^ H'' + 1 := by simp [samplerNumBlocks, h]

theorem div_lt_samplerNumBlocks {n H'' j : ℕ} (hj : j ≤ n) (hcase : j < n ∨ j % 2 ^ H'' ≠ 0) :
    j / 2 ^ H'' < samplerNumBlocks n H'' := by
  by_cases hmod : n % 2 ^ H'' = 0
  · rw [samplerNumBlocks_eq_of_mod_zero hmod]
    have hjlt : j < n := hcase.elim id fun h => by
      by_contra hge; have : j = n := by omega
      rw [this] at h; exact h hmod
    by_contra hge
    have hmul := Nat.mul_le_mul_left (2 ^ H'') (not_lt.1 hge)
    have := Nat.div_add_mod n (2 ^ H''); have := Nat.div_add_mod j (2 ^ H''); omega
  · rw [samplerNumBlocks_eq_of_mod_ne_zero hmod]
    have := Nat.div_le_div_right (c := 2 ^ H'') hj; omega

theorem samplerBlockSize_full {n H'' : ℕ} {i : Fin (samplerNumBlocks n H'')}
    (h : i.val < n / 2 ^ H'') : samplerBlockSize n H'' i = 2 ^ H'' := by
  simp [samplerBlockSize, h]

theorem samplerBlockSize_tail {n H'' : ℕ} {i : Fin (samplerNumBlocks n H'')}
    (h : n / 2 ^ H'' ≤ i.val) : samplerBlockSize n H'' i = n % 2 ^ H'' := by
  simp [samplerBlockSize, not_lt.2 h]

theorem samplerBlockSize_pos (n H'' : ℕ) (i : Fin (samplerNumBlocks n H'')) :
    0 < samplerBlockSize n H'' i := by
  unfold samplerBlockSize
  have hB : 0 < 2 ^ H'' := Nat.pos_of_ne_zero (by positivity)
  split_ifs with h
  · exact hB
  · have hi := i.isLt
    unfold samplerNumBlocks at hi
    by_contra h0
    have hmod : n % 2 ^ H'' = 0 := Nat.le_zero.mp (not_lt.mp h0)
    simp only [hmod, ↓reduceIte, add_zero] at hi
    omega

theorem samplerBlockSize_le (n H'' : ℕ) (i : Fin (samplerNumBlocks n H'')) :
    samplerBlockSize n H'' i ≤ 2 ^ H'' := by
  unfold samplerBlockSize
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Nat.mod_lt n (by positivity))

/-- The slice of items in block `i` of stream `X` at sampler height `H''`. -/
@[expose] def samplerBlock (X : List ℝ) (H'' : ℕ) (i : Fin (samplerNumBlocks X.length H'')) :
    List ℝ :=
  let B := 2 ^ H''
  (X.drop (i.val * B)).take (samplerBlockSize X.length H'' i)

theorem samplerBlock_length (X : List ℝ) (H'' : ℕ) (i : Fin (samplerNumBlocks X.length H'')) :
    (samplerBlock X H'' i).length = samplerBlockSize X.length H'' i := by
  unfold samplerBlock samplerBlockSize
  have hB : 0 < 2 ^ H'' := by positivity
  rw [List.length_take, List.length_drop]
  split_ifs with h
  · have hmul : (i.val + 1) * 2 ^ H'' ≤ (X.length / 2 ^ H'') * 2 ^ H'' :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
    have hdiv : (X.length / 2 ^ H'') * 2 ^ H'' ≤ X.length := Nat.div_mul_le_self _ _
    have : i.val * 2 ^ H'' + 2 ^ H'' ≤ X.length := by
      have : (i.val + 1) * 2 ^ H'' = i.val * 2 ^ H'' + 2 ^ H'' := by ring
      omega
    omega
  · have hi := i.isLt
    unfold samplerNumBlocks at hi
    have hne : X.length % 2 ^ H'' ≠ 0 := by
      intro h0
      simp only [h0, ↓reduceIte, add_zero] at hi
      omega
    simp only [hne, ↓reduceIte] at hi
    have hieq : i.val = X.length / 2 ^ H'' := by omega
    rw [hieq]
    have hdm := Nat.div_add_mod X.length (2 ^ H'')
    have : X.length / 2 ^ H'' * 2 ^ H'' + X.length % 2 ^ H'' = X.length := by
      rw [Nat.mul_comm]; exact hdm
    omega

/-- Concatenating all sampler blocks reconstructs the original stream `X` exactly. -/
theorem flatten_samplerBlocks (X : List ℝ) (H'' : ℕ) :
    ((List.finRange (samplerNumBlocks X.length H'')).map (samplerBlock X H'')).flatten = X := by
  have hB : 0 < 2 ^ H'' := by positivity
  set B := 2 ^ H''
  have haux : ∀ (k : ℕ) (hk : k ≤ X.length / B),
      ((List.range k).map fun j => (X.drop (j * B)).take B).flatten = X.take (k * B) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega)]
      simp only [List.map_singleton, List.flatten_singleton]
      have heq : (k + 1) * B = k * B + B := by ring
      rw [heq, ← List.take_append_drop (k * B) (X.take (k * B + B)), List.take_take,
        Nat.min_eq_left (by omega : k * B ≤ k * B + B), List.drop_take]
      simp
  by_cases hmod : X.length % B = 0
  · have hnum : samplerNumBlocks X.length H'' = X.length / B := by
      simp [samplerNumBlocks, B, hmod]
    have hmap : (List.finRange (samplerNumBlocks X.length H'')).map (samplerBlock X H'') =
        (List.range (X.length / B)).map (fun j => (X.drop (j * B)).take B) := by
      apply List.ext_getElem
      · simp [hnum]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
        unfold samplerBlock samplerBlockSize
        have hjlt : j < X.length / B := by simpa using hj2
        simp [B, hjlt]
    rw [hmap, haux (X.length / B) le_rfl]
    have hdm : X.length / B * B = X.length := by
      have := Nat.div_add_mod X.length B
      rw [hmod, add_zero, Nat.mul_comm] at this
      exact this
    rw [hdm, List.take_length]
  · have hnum : samplerNumBlocks X.length H'' = X.length / B + 1 := by
      simp [samplerNumBlocks, B, hmod]
    have hmap : (List.finRange (samplerNumBlocks X.length H'')).map (samplerBlock X H'') =
        (List.range (X.length / B)).map (fun j => (X.drop (j * B)).take B) ++
          [(X.drop ((X.length / B) * B)).take (X.length % B)] := by
      apply List.ext_getElem
      · simp [hnum]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_finRange]
        by_cases hjlt : j < X.length / B
        · rw [List.getElem_append_left (by simpa using hjlt)]
          simp only [List.getElem_map, List.getElem_range]
          unfold samplerBlock samplerBlockSize
          simp [B, hjlt]
        · have hj1' : j < X.length / B + 1 := by simpa [hnum] using hj1
          have hjeq : j = X.length / B := by omega
          rw [List.getElem_append_right (by simpa using (show X.length / B ≤ j by omega))]
          simp only [List.length_map, List.length_range, hjeq, Nat.sub_self,
            List.getElem_singleton]
          unfold samplerBlock samplerBlockSize
          simp [B]
    rw [hmap, List.flatten_append, haux (X.length / B) le_rfl, List.flatten_singleton]
    have hdm : X.length / B * B + X.length % B = X.length := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod X.length B
    have htake : (X.drop (X.length / B * B)).take (X.length % B) = X.drop (X.length / B * B) := by
      apply List.take_of_length_le
      rw [List.length_drop]
      omega
    rw [htake, List.take_append_drop]

/-- Type of sampler random choices for stream length `n` and sampler height `H''`: one uniform
index per block. -/
abbrev SamplerOutcome (n H'' : ℕ) : Type :=
  ∀ i : Fin (samplerNumBlocks n H''), Fin (samplerBlockSize n H'' i)

/-- Joint product distribution of the independent block reservoir choices. -/
noncomputable def samplerPMF (n H'' : ℕ) : PMF (SamplerOutcome n H'') :=
  let _ : ∀ i : Fin (samplerNumBlocks n H''), Nonempty (Fin (samplerBlockSize n H'' i)) :=
    fun i => ⟨⟨0, samplerBlockSize_pos n H'' i⟩⟩
  Cslib.Probability.PMF.pi fun i =>
    Cslib.Probability.PMF.uniformOfFintype (Fin (samplerBlockSize n H'' i))

/-- The item selected by the sampler in block `i`. -/
@[expose] def samplerPick (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    (i : Fin (samplerNumBlocks X.length H'')) : ℝ :=
  (samplerBlock X H'' i)[(ω i).val]'(by rw [samplerBlock_length]; exact (ω i).isLt)

/-- The list of full-block sampled items (weight `2^{H''}` each) forwarded to KLL level `H''`. -/
@[expose] def samplerOutput (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'') : List ℝ :=
  (List.finRange (X.length / 2 ^ H'')).map fun j =>
    samplerPick X H'' ω ⟨j.val, by unfold samplerNumBlocks; omega⟩

/-- Contribution of the optional partial tail block (`size = n % 2^{H''}`) stored in the `O(1)`
reservoir buffer. -/
@[expose] noncomputable def samplerTailRank (X : List ℝ) (H'' : ℕ)
    (ω : SamplerOutcome X.length H'') (q : ℝ) : ℝ := by
  classical
  exact if h : X.length % 2 ^ H'' = 0 then 0
  else
    let iLast : Fin (samplerNumBlocks X.length H'') :=
      ⟨X.length / 2 ^ H'', by unfold samplerNumBlocks; simp [h]⟩
    if samplerPick X H'' ω iLast ≤ q then ((X.length % 2 ^ H'' : ℕ) : ℝ) else 0

/-- Total rank contribution estimated by the block reservoir sampler (full blocks of weight
`2^{H''}` plus optional tail block of weight `n % 2^{H''}`). -/
@[expose] noncomputable def samplerRank (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    (q : ℝ) : ℝ :=
  (trueRank (samplerOutput X H'' ω) q : ℝ) * (2 : ℝ) ^ H'' + samplerTailRank X H'' ω q

theorem samplerOutput_length (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'') :
    (samplerOutput X H'' ω).length = X.length / 2 ^ H'' := by
  simp [samplerOutput]

theorem samplerOutput_getElem (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    {j : ℕ} (hj : j < (samplerOutput X H'' ω).length) :
    (samplerOutput X H'' ω)[j]'hj =
      samplerPick X H'' ω ⟨j, by
        rw [samplerOutput_length] at hj; unfold samplerNumBlocks; omega⟩ := by
  simp [samplerOutput]

theorem samplerTailRank_of_mod_zero (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    (q : ℝ) (h : X.length % 2 ^ H'' = 0) : samplerTailRank X H'' ω q = 0 := by
  unfold samplerTailRank; simp [h]

theorem samplerTailRank_of_mod_ne_zero (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    (q : ℝ) (h : X.length % 2 ^ H'' ≠ 0) :
    samplerTailRank X H'' ω q =
      if samplerPick X H'' ω ⟨X.length / 2 ^ H'',
        by rw [samplerNumBlocks_eq_of_mod_ne_zero h]; omega⟩ ≤ q
      then ((X.length % 2 ^ H'' : ℕ) : ℝ) else 0 := by
  unfold samplerTailRank; simp [h]

theorem samplerRank_eq_output_add_tail (X : List ℝ) (H'' : ℕ) (ω : SamplerOutcome X.length H'')
    (q : ℝ) :
    samplerRank X H'' ω q =
      (trueRank (samplerOutput X H'' ω) q : ℝ) * (2 : ℝ) ^ H'' + samplerTailRank X H'' ω q := rfl

/-- At sampler height `H'' = 0` (block size `1`), the sampler is exact: `samplerOutput = X`,
`samplerTailRank = 0`, and `samplerRank = realRank`. -/
theorem sampler_zero_exact (X : List ℝ) (ω : SamplerOutcome X.length 0) (q : ℝ) :
    samplerOutput X 0 ω = X ∧ samplerTailRank X 0 ω q = 0 ∧
      samplerRank X 0 ω q = realRank X q := by
  have hout : samplerOutput X 0 ω = X := by
    apply List.ext_getElem
    · simp [samplerOutput]
    · intro i hi1 hi2
      simp only [samplerOutput, List.getElem_map, List.getElem_finRange]
      unfold samplerPick samplerBlock
      have hsz : samplerBlockSize X.length 0 ⟨i, by unfold samplerNumBlocks; simp; omega⟩ = 1 := by
        unfold samplerBlockSize; simp [hi2]
      have h0 : (ω ⟨i, by unfold samplerNumBlocks; simp; omega⟩).val = 0 := by
        have hlt := (ω ⟨i, by unfold samplerNumBlocks; simp; omega⟩).isLt
        omega
      simp [h0, hsz]
  have htail : samplerTailRank X 0 ω q = 0 := by unfold samplerTailRank; simp [Nat.mod_one]
  refine ⟨hout, htail, ?_⟩
  simp [samplerRank, hout, htail, realRank]

/-- If the input stream `X` is duplicate-free, then `samplerOutput X H'' ω` is duplicate-free
and every emitted item belongs to `X`. -/
theorem samplerOutput_nodup {X : List ℝ} (hnd : X.Nodup) (H'' : ℕ)
    (ω : SamplerOutcome X.length H'') : (samplerOutput X H'' ω).Nodup := by
  rw [← flatten_samplerBlocks X H'', List.nodup_flatten] at hnd
  refine (List.nodup_finRange _).map fun j₁ j₂ heq => ?_
  by_contra hne
  let i₁ : Fin (samplerNumBlocks X.length H'') := ⟨j₁.val, by unfold samplerNumBlocks; omega⟩
  let i₂ : Fin (samplerNumBlocks X.length H'') := ⟨j₂.val, by unfold samplerNumBlocks; omega⟩
  have hi_ne : i₁ ≠ i₂ := fun h => hne (Fin.ext (congrArg Fin.val h : i₁.val = i₂.val))
  have hpw := List.pairwise_map.1 hnd.2
  have hdisj : List.Disjoint (samplerBlock X H'' i₁) (samplerBlock X H'' i₂) := by
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have := List.pairwise_iff_getElem.1 hpw i₁.val i₂.val (by simp) (by simp) (Fin.lt_def.1 hlt)
      simpa using this
    · have := List.pairwise_iff_getElem.1 hpw i₂.val i₁.val (by simp) (by simp) (Fin.lt_def.1 hgt)
      exact (by simpa using this :
        List.Disjoint (samplerBlock X H'' i₂) (samplerBlock X H'' i₁)).symm
  have hm1 : samplerPick X H'' ω i₁ ∈ samplerBlock X H'' i₁ := List.getElem_mem _
  have hm2 : samplerPick X H'' ω i₂ ∈ samplerBlock X H'' i₂ := List.getElem_mem _
  rw [show samplerPick X H'' ω i₁ = samplerPick X H'' ω i₂ from heq] at hm1
  exact hdisj hm1 hm2

/-- Per-block score: `blockSize i` if the picked item is `≤ q`, else `0`. -/
private noncomputable def blockScore (X : List ℝ) (H'' : ℕ) (q : ℝ)
    (i : Fin (samplerNumBlocks X.length H''))
    (idx : Fin (samplerBlockSize X.length H'' i)) : ℝ := by
  classical
  exact if (samplerBlock X H'' i)[idx.val]'(by rw [samplerBlock_length]; exact idx.isLt) ≤ q
    then (samplerBlockSize X.length H'' i : ℝ) else 0

private theorem samplerRank_eq_sum_blockScore (X : List ℝ) (H'' : ℕ)
    (ω : SamplerOutcome X.length H'') (q : ℝ) :
    samplerRank X H'' ω q =
      ∑ i : Fin (samplerNumBlocks X.length H''), blockScore X H'' q i (ω i) := by
  classical
  have hfull : (trueRank (samplerOutput X H'' ω) q : ℝ) * (2 : ℝ) ^ H'' =
      ∑ j : Fin (X.length / 2 ^ H''),
        blockScore X H'' q ⟨j.val, by unfold samplerNumBlocks; omega⟩
          (ω ⟨j.val, by unfold samplerNumBlocks; omega⟩) := by
    unfold trueRank samplerOutput
    rw [List.filter_map]
    have hcount : ((List.finRange (X.length / 2 ^ H'')).filter
        ((fun x => decide (x ≤ q)) ∘ fun j : Fin (X.length / 2 ^ H'') =>
          samplerPick X H'' ω ⟨j.val, by unfold samplerNumBlocks; omega⟩)).length =
        (Finset.univ.filter fun j : Fin (X.length / 2 ^ H'') =>
          samplerPick X H'' ω ⟨j.val, by unfold samplerNumBlocks; omega⟩ ≤ q).card := by
      have hcard : ∀ (l : List (Fin (X.length / 2 ^ H''))) (p : Fin (X.length / 2 ^ H'') → Bool),
          l.Nodup → (l.filter p).length = (l.toFinset.filter (fun x => p x = true)).card := by
        intro l p hl
        rw [← List.toFinset_card_of_nodup (hl.filter p)]
        congr 1
        ext x
        simp
      rw [hcard _ _ (List.nodup_finRange _)]
      congr 1
      ext j
      simp
    rw [List.length_map, hcount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold blockScore samplerPick
    have hsz := samplerBlockSize_full (n := X.length) (H'' := H'')
      (i := ⟨j.val, by unfold samplerNumBlocks; omega⟩) j.isLt
    split_ifs <;> simp [hsz]
  unfold samplerRank samplerTailRank
  rw [hfull]
  by_cases hmod : X.length % 2 ^ H'' = 0
  · simp only [hmod, ↓reduceDIte, add_zero]
    have hnum := samplerNumBlocks_eq_of_mod_zero hmod
    refine Fintype.sum_equiv (finCongr hnum.symm) _ _ fun j => ?_
    have hjeq : (finCongr hnum.symm j : Fin (samplerNumBlocks X.length H'')) =
        ⟨j.val, by unfold samplerNumBlocks; omega⟩ := Fin.ext rfl
    rw [hjeq]
  · simp only [hmod, ↓reduceDIte]
    have hnum := samplerNumBlocks_eq_of_mod_ne_zero hmod
    rw [Fintype.sum_equiv (finCongr hnum) _ (fun k =>
      blockScore X H'' q ((finCongr hnum).symm k) (ω ((finCongr hnum).symm k)))
      (fun i => by rw [Equiv.symm_apply_apply]), Fin.sum_univ_castSucc]
    congr 1
    have hlast : (finCongr hnum).symm (Fin.last (X.length / 2 ^ H'')) =
        ⟨X.length / 2 ^ H'', by rw [hnum]; omega⟩ := Fin.ext rfl
    rw [hlast]
    unfold blockScore samplerPick
    have hsz := samplerBlockSize_tail (n := X.length) (H'' := H'')
      (i := ⟨X.length / 2 ^ H'', by rw [hnum]; omega⟩) le_rfl
    split_ifs <;> simp [hsz]

/-- Sum of expected block scores equals the exact rank `realRank X q`. -/
private theorem sum_expect_blockScore (X : List ℝ) (H'' : ℕ) (q : ℝ) :
    ∑ i : Fin (samplerNumBlocks X.length H''),
      ∑ a : Fin (samplerBlockSize X.length H'' i),
        ((@Cslib.Probability.PMF.uniformOfFintype (Fin (samplerBlockSize X.length H'' i)) _
          ⟨⟨0, samplerBlockSize_pos X.length H'' i⟩⟩ a).toReal) *
          blockScore X H'' q i a = realRank X q := by
  classical
  have hblk : ∀ i : Fin (samplerNumBlocks X.length H''),
      ∑ a : Fin (samplerBlockSize X.length H'' i),
        ((@Cslib.Probability.PMF.uniformOfFintype (Fin (samplerBlockSize X.length H'' i)) _
          ⟨⟨0, samplerBlockSize_pos X.length H'' i⟩⟩ a).toReal) *
          blockScore X H'' q i a = (trueRank (samplerBlock X H'' i) q : ℝ) := by
    intro i
    have hpos : 0 < samplerBlockSize X.length H'' i := samplerBlockSize_pos X.length H'' i
    have : Nonempty (Fin (samplerBlockSize X.length H'' i)) := ⟨⟨0, hpos⟩⟩
    have hunif : ∀ a : Fin (samplerBlockSize X.length H'' i),
        (Cslib.Probability.PMF.uniformOfFintype (Fin (samplerBlockSize X.length H'' i)) a).toReal =
          ((samplerBlockSize X.length H'' i : ℝ))⁻¹ := by
      intro a
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp_rw [hunif]
    rw [← Finset.mul_sum]
    have hsum : ∑ a : Fin (samplerBlockSize X.length H'' i), blockScore X H'' q i a =
        (trueRank (samplerBlock X H'' i) q : ℝ) * (samplerBlockSize X.length H'' i : ℝ) := by
      unfold blockScore
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hlen := samplerBlock_length X H'' i
      have hlist : (samplerBlock X H'' i) =
          (List.finRange (samplerBlockSize X.length H'' i)).map
            (fun a => (samplerBlock X H'' i)[a.val]'(by rw [hlen]; exact a.isLt)) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro j hj1 hj2; simp
      conv_rhs => rw [hlist]
      unfold trueRank
      rw [List.filter_map, List.length_map]
      have hcard : ((List.finRange (samplerBlockSize X.length H'' i)).filter
          (fun a => decide
            ((samplerBlock X H'' i)[a.val]'(by rw [hlen]; exact a.isLt) ≤ q))).length =
          (Finset.univ.filter fun a : Fin (samplerBlockSize X.length H'' i) =>
            (samplerBlock X H'' i)[a.val]'(by rw [hlen]; exact a.isLt) ≤ q).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1
        ext a
        simp
      exact_mod_cast hcard.symm
    rw [hsum]
    have hne : (samplerBlockSize X.length H'' i : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hpos
    field_simp [hne]
  simp_rw [hblk]
  have hflat : ∀ ls : List (List ℝ), (trueRank ls.flatten q : ℝ) =
      (ls.map (fun l => (trueRank l q : ℝ))).sum := by
    intro ls
    induction ls with
    | nil => simp [trueRank_nil]
    | cons l rest ih =>
      simp only [List.flatten_cons, trueRank_append, Nat.cast_add, List.map_cons, List.sum_cons, ih]
  have hEq : ∑ i : Fin (samplerNumBlocks X.length H''), (trueRank (samplerBlock X H'' i) q : ℝ) =
      (((List.finRange (samplerNumBlocks X.length H'')).map (samplerBlock X H'')).map
        (fun l => (trueRank l q : ℝ))).sum := by
    rw [List.map_map, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2; simp
  rw [hEq, ← hflat, flatten_samplerBlocks]
  rfl

/-- Sum of squared block sizes is bounded by `n * 2^{H''}`. -/
private theorem sum_samplerBlockSize_sq_le (n H'' : ℕ) :
    ∑ i : Fin (samplerNumBlocks n H''), ((samplerBlockSize n H'' i : ℝ)) ^ 2 ≤
      (n : ℝ) * (2 : ℝ) ^ H'' := by
  have h1 : ∑ i : Fin (samplerNumBlocks n H''), ((samplerBlockSize n H'' i : ℝ)) ^ 2 ≤
      ∑ i : Fin (samplerNumBlocks n H''), (samplerBlockSize n H'' i : ℝ) * (2 : ℝ) ^ H'' := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : (samplerBlockSize n H'' i : ℝ) ≤ (2 : ℝ) ^ H'' := by
      exact_mod_cast samplerBlockSize_le n H'' i
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  rw [← Finset.sum_mul] at h1
  have hsum : ∑ i : Fin (samplerNumBlocks n H''), (samplerBlockSize n H'' i : ℝ) = (n : ℝ) := by
    set B := 2 ^ H''
    by_cases hmod : n % B = 0
    · have hnum : samplerNumBlocks n H'' = n / B := by simp [samplerNumBlocks, B, hmod]
      rw [Fintype.sum_equiv (finCongr hnum) _
        (fun j => (samplerBlockSize n H'' ((finCongr hnum).symm j) : ℝ)) (fun i => by simp)]
      have hconst : ∀ j : Fin (n / B),
          (samplerBlockSize n H'' ((finCongr hnum).symm j) : ℝ) = (B : ℝ) := by
        intro j
        unfold samplerBlockSize
        simp [B, j.isLt]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hdm : n / B * B = n := by
        have := Nat.div_add_mod n B
        rw [hmod, add_zero, Nat.mul_comm] at this
        exact this
      exact_mod_cast hdm
    · have hnum : samplerNumBlocks n H'' = n / B + 1 := by simp [samplerNumBlocks, B, hmod]
      rw [Fintype.sum_equiv (finCongr hnum) _
        (fun j => (samplerBlockSize n H'' ((finCongr hnum).symm j) : ℝ)) (fun i => by simp),
        Fin.sum_univ_castSucc]
      have hconst : ∀ j : Fin (n / B),
          (samplerBlockSize n H'' ((finCongr hnum).symm j.castSucc) : ℝ) = (B : ℝ) := by
        intro j
        unfold samplerBlockSize
        simp [B, j.isLt]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hlast : (samplerBlockSize n H'' ((finCongr hnum).symm (Fin.last (n / B))) : ℝ) =
          ((n % B : ℕ) : ℝ) := by
        unfold samplerBlockSize
        simp [B]
      rw [hlast]
      have hdm : n / B * B + n % B = n := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod n B
      exact_mod_cast hdm
  rw [hsum] at h1
  exact h1

/-- **Exact two-sided Hoeffding bound for the block reservoir sampler** (`main.tex:267-269, 277`):
for any stream `X` of length `n`, any sampler height `H''`, any query `q : ℝ`, and any `τ ≥ 0`:
`Pr[|samplerRank X H'' ω q - realRank X q| ≥ τ] ≤ 2 * exp (-2 * τ² / (n * 2^{H''}))`. -/
theorem sampler_hoeffding_le (X : List ℝ) (H'' : ℕ) (q : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((samplerPMF X.length H'').toOuterMeasure
      {ω | τ ≤ |samplerRank X H'' ω q - realRank X q|}).toReal ≤
      2 * Real.exp (-2 * τ ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'')) := by
  classical
  have : ∀ i : Fin (samplerNumBlocks X.length H''),
      Nonempty (Fin (samplerBlockSize X.length H'' i)) :=
    fun i => ⟨⟨0, samplerBlockSize_pos X.length H'' i⟩⟩
  let p : ∀ i : Fin (samplerNumBlocks X.length H''),
      PMF (Fin (samplerBlockSize X.length H'' i)) :=
    fun i => Cslib.Probability.PMF.uniformOfFintype _
  let f : SamplerOutcome X.length H'' → ℝ := fun ω =>
    ∑ i, blockScore X H'' q i (ω i)
  let c : Fin (samplerNumBlocks X.length H'') → ℝ := fun i =>
    (samplerBlockSize X.length H'' i : ℝ)
  have hf_bd : Cslib.Probability.HasBoundedDifferences f c := by
    refine Cslib.Probability.hasBoundedDifferences_sum fun i a b => ?_
    unfold blockScore
    have hnn : (0 : ℝ) ≤ (samplerBlockSize X.length H'' i : ℝ) := Nat.cast_nonneg _
    split_ifs <;> simp [c, abs_of_nonneg hnn, hnn]
  have hmean : ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y = realRank X q := by
    rw [Cslib.Probability.PMF.sum_pi_mul_sum]
    exact sum_expect_blockScore X H'' q
  have hbd := hf_bd.pi_abs_sub_mean_ge p hτ
  have heq : {ω | τ ≤ |samplerRank X H'' ω q - realRank X q|} =
      {ω | τ ≤ |f ω - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean, f, samplerRank_eq_sum_blockScore]
  rw [samplerPMF, heq]
  refine hbd.trans ?_
  by_cases hn0 : X.length = 0
  · have hsum0 : ∑ i : Fin (samplerNumBlocks X.length H''), c i ^ 2 = 0 := by
      have hnb : samplerNumBlocks X.length H'' = 0 := by simp [samplerNumBlocks, hn0]
      simp [hnb]
    rw [hsum0, hn0]
    simp
  · have hsum_pos : 0 < ∑ i : Fin (samplerNumBlocks X.length H''), c i ^ 2 := by
      have hnb_pos : 0 < samplerNumBlocks X.length H'' := by
        by_cases hmod : X.length % 2 ^ H'' = 0
        · rw [samplerNumBlocks_eq_of_mod_zero hmod]
          by_contra h0
          have hq : X.length / 2 ^ H'' = 0 := Nat.le_zero.mp (not_lt.mp h0)
          have hdm := Nat.div_add_mod X.length (2 ^ H'')
          rw [hq, hmod] at hdm; simp at hdm; exact hn0 hdm.symm
        · rw [samplerNumBlocks_eq_of_mod_ne_zero hmod]; exact Nat.succ_pos _
      refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hnb_pos⟩, Finset.mem_univ _⟩
      have hpos : (0 : ℝ) < (samplerBlockSize X.length H'' i : ℝ) := by
        exact_mod_cast samplerBlockSize_pos X.length H'' i
      exact pow_pos hpos 2
    have hsum_le := sum_samplerBlockSize_sq_le X.length H''
    have hneg_le : -2 * τ ^ 2 / ∑ i, c i ^ 2 ≤
        -2 * τ ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'') := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * τ ^ 2) hsum_pos hsum_le
      have h1 : -2 * τ ^ 2 / ∑ i, c i ^ 2 = -(2 * τ ^ 2 / ∑ i, c i ^ 2) := by ring
      have h2 : -2 * τ ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'') =
          -(2 * τ ^ 2 / ((X.length : ℝ) * (2 : ℝ) ^ H'')) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hneg_le) (by norm_num)

/-! ### Single-Level Compactor Stream Machine & Exact Levelwise Pipeline -/

/-- State of one KLL compactor at a single level: current buffer (`< cap` items) and count of
compactions performed so far. -/
structure SingleKll where
  /-- Current items stored in this compactor. -/
  buf : List ℝ
  /-- Number of compactions completed at this level so far. -/
  compactions : ℕ

/-- Insert one item into a single KLL compactor of capacity `cap`, using coin oracle `c : ℕ → Bool`;
returns the updated compactor and any promoted output items (`[]` or `cap / 2` items). -/
noncomputable def singleStep (cap : ℕ) (c : ℕ → Bool) (st : SingleKll) (x : ℝ) :
    SingleKll × List ℝ :=
  let buf' := st.buf ++ [x]
  if buf'.length = cap then
    (⟨[], st.compactions + 1⟩, compactHalf buf' (c st.compactions))
  else
    (⟨buf', st.compactions⟩, [])

/-- Feed a list of items `xs` one by one into a single KLL compactor, accumulating all promoted
outputs in arrival order. -/
noncomputable def singleFeed (cap : ℕ) (c : ℕ → Bool) (st : SingleKll) :
    List ℝ → SingleKll × List ℝ
  | [] => (st, [])
  | x :: rest =>
    let r1 := singleStep cap c st x
    let r2 := singleFeed cap c r1.1 rest
    (r2.1, r1.2 ++ r2.2)

theorem singleFeed_append (cap : ℕ) (c : ℕ → Bool) (st : SingleKll) (xs ys : List ℝ) :
    singleFeed cap c st (xs ++ ys) =
      let r1 := singleFeed cap c st xs
      let r2 := singleFeed cap c r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing st with
  | nil => simp [singleFeed]
  | cons x rest ih =>
    simp only [List.cons_append, singleFeed, ih, List.append_assoc]

/-- Exact single-level compaction rank-error sum across all compactions in `singleFeed`. -/
noncomputable def singleLevelErr (cap : ℕ) (c : ℕ → Bool) (st : SingleKll) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | x :: rest, q =>
    let buf' := st.buf ++ [x]
    if buf'.length = cap then
      let out := compactHalf buf' (c st.compactions)
      (2 * (trueRank out q : ℝ) - (trueRank buf' q : ℝ)) +
        singleLevelErr cap c ⟨[], st.compactions + 1⟩ rest q
    else
      singleLevelErr cap c ⟨buf', st.compactions⟩ rest q

theorem singleFeed_invariants (cap : ℕ) (hcap : 2 ≤ cap) (heven : 2 ∣ cap) (c : ℕ → Bool)
    (xs : List ℝ) :
    ∀ (st : SingleKll), st.buf.length < cap →
      let r := singleFeed cap c st xs
      r.1.buf.length < cap ∧
      r.1.compactions = st.compactions + (st.buf.length + xs.length) / cap ∧
      2 * r.2.length = ((st.buf.length + xs.length) / cap) * cap ∧
      r.1.buf.length = (st.buf.length + xs.length) % cap ∧
      (∀ q : ℝ, 2 * (trueRank r.2 q : ℝ) + (trueRank r.1.buf q : ℝ) -
        ((trueRank st.buf q : ℝ) + (trueRank xs q : ℝ)) = singleLevelErr cap c st xs q) := by
  induction xs with
  | nil =>
    intro st hlt
    simp only [singleFeed, List.length_nil, add_zero, singleLevelErr, trueRank_nil, Nat.cast_zero]
    refine ⟨hlt, ?_, ?_, ?_, fun q => by ring⟩
    · rw [Nat.div_eq_of_lt hlt, add_zero]
    · rw [Nat.div_eq_of_lt hlt]; simp
    · rw [Nat.mod_eq_of_lt hlt]
  | cons x rest ih =>
    intro st hlt
    dsimp only [singleFeed, singleStep, singleLevelErr]
    by_cases hfull : (st.buf ++ [x]).length = cap
    · simp only [hfull, ↓reduceIte]
      have ih0 := ih ⟨[], st.compactions + 1⟩ (by simp; omega)
      dsimp only at ih0
      obtain ⟨hblt, hcomp, houtlen, hbmod, herr⟩ := ih0
      have hst_len : st.buf.length + 1 = cap := by simpa using hfull
      have htot_eq : st.buf.length + (x :: rest).length = cap + rest.length := by
        simp only [List.length_cons]; omega
      have hdiv : (cap + rest.length) / cap = 1 + rest.length / cap := by
        rw [Nat.add_comm, Nat.add_div_right _ (by omega)]; omega
      have hmod : (cap + rest.length) % cap = rest.length % cap := by
        rw [Nat.add_comm, Nat.add_mod_right]
      have hch_len : 2 * (compactHalf (st.buf ++ [x]) (c st.compactions)).length = cap := by
        rw [← hfull]; exact compactHalf_length (by rw [hfull]; exact heven) _
      refine ⟨hblt, ?_, ?_, ?_, fun q => ?_⟩
      · rw [htot_eq, hdiv, hcomp]; simp; omega
      · rw [htot_eq, hdiv, List.length_append, Nat.mul_add, hch_len]
        simp only [List.length_nil, zero_add] at houtlen
        rw [houtlen]; ring
      · rw [htot_eq, hmod]; simpa using hbmod
      · have hq := herr q
        simp only [trueRank_nil, Nat.cast_zero, zero_add] at hq
        rw [trueRank_append, trueRank_cons, Nat.cast_add]
        have hbx : (trueRank (st.buf ++ [x]) q : ℝ) =
            (trueRank st.buf q : ℝ) + ((if x ≤ q then 1 else 0 : ℕ) : ℝ) := by
          rw [trueRank_append, trueRank_singleton, Nat.cast_add]
        push_cast at hq hbx ⊢
        linarith
    · simp only [hfull, ↓reduceIte]
      have hblt1 : (st.buf ++ [x]).length < cap := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfull ⊢
        omega
      have ih1 := ih ⟨st.buf ++ [x], st.compactions⟩ hblt1
      dsimp only at ih1
      obtain ⟨hblt, hcomp, houtlen, hbmod, herr⟩ := ih1
      have hlen_eq : (st.buf ++ [x]).length + rest.length = st.buf.length + (x :: rest).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine ⟨hblt, ?_, ?_, ?_, fun q => ?_⟩
      · rw [← hlen_eq]; exact hcomp
      · rw [← hlen_eq]; simpa using houtlen
      · rw [← hlen_eq]; exact hbmod
      · have hq := herr q
        have hbx : (trueRank (st.buf ++ [x]) q : ℝ) =
            (trueRank st.buf q : ℝ) + ((if x ≤ q then 1 else 0 : ℕ) : ℝ) := by
          rw [trueRank_append, trueRank_singleton, Nat.cast_add]
        simp only [List.nil_append, trueRank_cons]
        push_cast at hq hbx ⊢
        linarith

/-- `Nodup` and subset preservation for `singleFeed`. -/
theorem singleFeed_nodup (cap : ℕ) (c : ℕ → Bool) (xs : List ℝ) :
    ∀ (st : SingleKll), (st.buf ++ xs).Nodup →
      let r := singleFeed cap c st xs
      (r.1.buf ++ r.2).Nodup ∧ ∀ y ∈ r.1.buf ++ r.2, y ∈ st.buf ++ xs := by
  induction xs with
  | nil =>
    intro st hnd
    simp only [singleFeed, List.append_nil] at hnd ⊢
    exact ⟨hnd, fun _ h => h⟩
  | cons x rest ih =>
    intro st hnd
    dsimp only [singleFeed, singleStep]
    have hassoc : (st.buf ++ [x]) ++ rest = st.buf ++ x :: rest := by simp
    rw [← hassoc] at hnd
    have hnd_split := List.nodup_append.1 hnd
    by_cases hfull : (st.buf ++ [x]).length = cap
    · simp only [hfull, ↓reduceIte]
      have ih0 := ih ⟨[], st.compactions + 1⟩ (by simpa using hnd_split.2.1)
      dsimp only at ih0
      have hout_nd : (compactHalf (st.buf ++ [x]) (c st.compactions)).Nodup :=
        compactHalf_nodup hnd_split.1 _
      refine ⟨?_, ?_⟩
      · have hperm : List.Perm
            ((singleFeed cap c ⟨[], st.compactions + 1⟩ rest).1.buf ++
              (compactHalf (st.buf ++ [x]) (c st.compactions) ++
                (singleFeed cap c ⟨[], st.compactions + 1⟩ rest).2))
            (compactHalf (st.buf ++ [x]) (c st.compactions) ++
              ((singleFeed cap c ⟨[], st.compactions + 1⟩ rest).1.buf ++
                (singleFeed cap c ⟨[], st.compactions + 1⟩ rest).2)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        rw [hperm.nodup_iff, List.nodup_append]
        refine ⟨hout_nd, ih0.1, fun a ha b hb heq => ?_⟩
        subst heq
        have ha' : a ∈ st.buf ++ [x] := compactHalf_subset _ _ ha
        have hb' : a ∈ rest := by simpa using ih0.2 a hb
        exact hnd_split.2.2 a ha' a hb' rfl
      · intro y hy
        rw [← hassoc]
        simp only [List.mem_append] at hy ⊢
        rcases hy with hy1 | hy2 | hy3
        · exact Or.inr (by simpa using ih0.2 y (List.mem_append_left _ hy1))
        · exact Or.inl (List.mem_append.1 (compactHalf_subset _ _ hy2))
        · exact Or.inr (by simpa using ih0.2 y (List.mem_append_right _ hy3))
    · simp only [hfull, ↓reduceIte, List.nil_append]
      have ih1 := ih ⟨st.buf ++ [x], st.compactions⟩ hnd
      rw [← hassoc]
      exact ih1

/-- Each compaction of `singleFeed` from empty state processes the exact `i`-th chunk of size
`cap`, so `singleLevelErr` is a sum over `i ∈ range (xs.length / cap)` of per-compaction errors
depending ONLY on `xs` and `c i`! -/
theorem singleLevelErr_eq_sum_chunks (cap : ℕ) (hcap : 2 ≤ cap) (heven : 2 ∣ cap)
    (c : ℕ → Bool) (xs : List ℝ) (q : ℝ) :
    singleLevelErr cap c ⟨[], 0⟩ xs q =
      ∑ i ∈ Finset.range (xs.length / cap),
        let chunk := (xs.drop (i * cap)).take cap
        if Even (trueRank chunk q) then 0 else if c i then 1 else -1 := by
  have hgen : ∀ (ys : List ℝ) (k : ℕ) (st : SingleKll), st.buf.length < cap →
      st.compactions = k →
      singleLevelErr cap c st ys q =
        ∑ i ∈ Finset.range ((st.buf.length + ys.length) / cap),
          let chunk := ((st.buf ++ ys).drop (i * cap)).take cap
          if Even (trueRank chunk q) then 0 else if c (k + i) then 1 else -1 := by
    intro ys
    induction ys with
    | nil =>
      intro k st hlt _
      simp only [singleLevelErr, List.length_nil, add_zero, Nat.div_eq_of_lt hlt,
        Finset.range_zero, Finset.sum_empty]
    | cons x rest ih =>
      intro k st hlt hcomp
      subst hcomp
      dsimp only [singleLevelErr]
      by_cases hfull : (st.buf ++ [x]).length = cap
      · simp only [hfull, ↓reduceIte]
        have hst_len : st.buf.length + 1 = cap := by simpa using hfull
        have htot : st.buf.length + (x :: rest).length = cap + rest.length := by
          simp only [List.length_cons]; omega
        have hdiv : (cap + rest.length) / cap = rest.length / cap + 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ (by omega)]
        rw [htot, hdiv, Finset.sum_range_succ']
        have ih0 := ih (st.compactions + 1) ⟨[], st.compactions + 1⟩ (by simp; omega) rfl
        simp only [List.length_nil, zero_add, List.nil_append] at ih0
        rw [ih0, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hassoc : st.buf ++ x :: rest = (st.buf ++ [x]) ++ rest := by simp
          have hdrop : (st.buf ++ x :: rest).drop ((i + 1) * cap) = rest.drop (i * cap) := by
            have hmul : (i + 1) * cap = cap + i * cap := by ring
            rw [hmul, hassoc, ← List.drop_drop, List.drop_left' hfull]
          have hadd : st.compactions + (i + 1) = st.compactions + 1 + i := by omega
          rw [hdrop, hadd]
        · have h0 : ((st.buf ++ x :: rest).drop (0 * cap)).take cap = st.buf ++ [x] := by
            have hassoc : st.buf ++ x :: rest = (st.buf ++ [x]) ++ rest := by simp
            rw [Nat.zero_mul, List.drop_zero, hassoc, List.take_left' hfull]
          rw [h0, add_zero]
          exact compactHalf_rank_error (by rw [hfull]; exact heven) (c st.compactions) q
      · simp only [hfull, ↓reduceIte]
        have hblt1 : (st.buf ++ [x]).length < cap := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hfull ⊢; omega
        have hlen_eq : (st.buf ++ [x]).length + rest.length =
            st.buf.length + (x :: rest).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hassoc : (st.buf ++ [x]) ++ rest = st.buf ++ x :: rest := by simp
        rw [ih st.compactions ⟨st.buf ++ [x], st.compactions⟩ hblt1 rfl, hlen_eq, hassoc]
  simpa using hgen xs 0 ⟨[], 0⟩ (by simp; omega) rfl

/-! ### Multi-Level KLL Hierarchy: One-Pass Streaming vs. Level-by-Level Pipeline -/

/-- State of an `L`-level KLL hierarchy: one `SingleKll` compactor per level `0, ..., L - 1`. -/
abbrev KllState (L : ℕ) : Type := Fin L → SingleKll

/-- Initial empty state of an `L`-level KLL hierarchy. -/
@[expose] def kllInit (L : ℕ) : KllState L := fun _ => ⟨[], 0⟩

/-- Total number of items currently stored across all `L` KLL compactors. -/
@[expose] def kllWordCount {L : ℕ} (st : KllState L) : ℕ :=
  ∑ l : Fin L, (st l).buf.length

/-- Push a batch of items `xs` into levels `l, l + 1, ..., L - 1` eagerly (one-pass cascading),
returning the updated state and the items overflowing past level `L - 1`. -/
noncomputable def kllCascade {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool) :
    (l : ℕ) → KllState L → List ℝ → KllState L × List ℝ
  | l, st, xs =>
    if h : l < L then
      let idx : Fin L := ⟨l, h⟩
      let r1 := singleFeed (cap idx) (coins idx) (st idx) xs
      let st1 : KllState L := Function.update st idx r1.1
      kllCascade cap coins (l + 1) st1 r1.2
    else
      (st, xs)
termination_by l => L - l

/-- One-pass streaming update: insert one item `x` at level `0` and cascade compactions upward. -/
@[expose] noncomputable def kllStreamStep {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool)
    (st : KllState L) (x : ℝ) : KllState L × List ℝ :=
  kllCascade cap coins 0 st [x]

/-- One-pass streaming execution over an input stream `xs : List ℝ`, returning the final `KllState`
and the chronological stream of overflow items promoted out of the top level `L - 1`. -/
@[expose] noncomputable def kllStreamRun {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool)
    (st : KllState L) : List ℝ → KllState L × List ℝ
  | [] => (st, [])
  | x :: rest =>
    let r1 := kllStreamStep cap coins st x
    let r2 := kllStreamRun cap coins r1.1 rest
    (r2.1, r1.2 ++ r2.2)

/-- Exact equivalence: cascading `xs ++ ys` from level `l` equals cascading `xs` then `ys`. -/
theorem kllCascade_append {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool) :
    ∀ (k : ℕ) (l : ℕ), L - l = k → ∀ (st : KllState L) (xs ys : List ℝ),
      kllCascade cap coins l st (xs ++ ys) =
        let r1 := kllCascade cap coins l st xs
        let r2 := kllCascade cap coins l r1.1 ys
        (r2.1, r1.2 ++ r2.2) := by
  intro k
  induction k with
  | zero =>
    intro l hl st xs ys
    have hnot : ¬ l < L := by omega
    conv_lhs => rw [kllCascade]
    conv_rhs => rw [kllCascade]
    simp only [hnot, ↓reduceDIte]
    rw [kllCascade]
    simp [hnot]
  | succ k ih =>
    intro l hl st xs ys
    have hlt : l < L := by omega
    let idx : Fin L := ⟨l, hlt⟩
    conv_lhs => rw [kllCascade]
    conv_rhs => rw [kllCascade]
    simp only [hlt, ↓reduceDIte, singleFeed_append]
    set r1x := singleFeed (cap idx) (coins idx) (st idx) xs
    set r1y := singleFeed (cap idx) (coins idx) r1x.1 ys
    have hno_mod : ∀ (m : ℕ) (l' : ℕ), L - l' = m → l < l' →
        ∀ (s : KllState L) (zs : List ℝ), (kllCascade cap coins l' s zs).1 idx = s idx := by
      intro m
      induction m with
      | zero =>
        intro l' hl' _ s zs
        rw [kllCascade]; simp [show ¬ l' < L by omega]
      | succ m ihm =>
        intro l' hl' hll' s zs
        have hl'lt : l' < L := by omega
        rw [kllCascade]; simp only [hl'lt, ↓reduceDIte]
        rw [ihm (l' + 1) (by omega) (by omega)]
        have hne : idx ≠ ⟨l', hl'lt⟩ := fun h => by
          have : l = l' := congrArg Fin.val h
          omega
        exact Function.update_of_ne hne _ _
    have hcomm : ∀ (m : ℕ) (l' : ℕ), L - l' = m → l < l' →
        ∀ (s : KllState L) (v : SingleKll) (zs : List ℝ),
          kllCascade cap coins l' (Function.update s idx v) zs =
            (Function.update (kllCascade cap coins l' s zs).1 idx v,
              (kllCascade cap coins l' s zs).2) := by
      intro m
      induction m with
      | zero =>
        intro l' hl' _ s v zs
        rw [kllCascade, kllCascade]; simp [show ¬ l' < L by omega]
      | succ m ihm =>
        intro l' hl' hll' s v zs
        have hl'lt : l' < L := by omega
        have hne : (⟨l', hl'lt⟩ : Fin L) ≠ idx := fun h => by
          have : l' = l := congrArg Fin.val h; omega
        conv_lhs => rw [kllCascade]
        conv_rhs => rw [kllCascade]
        simp only [hl'lt, ↓reduceDIte, Function.update_of_ne hne]
        rw [Function.update_comm hne.symm]
        exact ihm (l' + 1) (by omega) (by omega) _ v _
    set mid := kllCascade cap coins (l + 1) (Function.update st idx r1x.1) r1x.2
    have hst_idx : mid.1 idx = r1x.1 := by
      rw [hno_mod k (l + 1) (by omega) (by omega), Function.update_self]
    have hupd_eq : Function.update st idx r1y.1 =
        Function.update (Function.update st idx r1x.1) idx r1y.1 := by
      ext j; by_cases hj : j = idx <;> simp [hj]
    have hlhs : kllCascade cap coins (l + 1) (Function.update st idx r1y.1) (r1x.2 ++ r1y.2) =
        (Function.update (kllCascade cap coins (l + 1) mid.1 r1y.2).1 idx r1y.1,
          mid.2 ++ (kllCascade cap coins (l + 1) mid.1 r1y.2).2) := by
      rw [hupd_eq, hcomm k (l + 1) (by omega) (by omega),
        ih (l + 1) (by omega) (Function.update st idx r1x.1) r1x.2 r1y.2]
    have hrhs : kllCascade cap coins l mid.1 ys =
        (Function.update (kllCascade cap coins (l + 1) mid.1 r1y.2).1 idx r1y.1,
          (kllCascade cap coins (l + 1) mid.1 r1y.2).2) := by
      rw [kllCascade]
      simp only [hlt, ↓reduceDIte]
      change kllCascade cap coins (l + 1)
          (Function.update mid.1 idx (singleFeed (cap idx) (coins idx) (mid.1 idx) ys).1)
          (singleFeed (cap idx) (coins idx) (mid.1 idx) ys).2 = _
      rw [hst_idx]
      exact hcomm k (l + 1) (by omega) (by omega) mid.1 r1y.1 r1y.2
    rw [hlhs]
    change _ = (let r2 := kllCascade cap coins l mid.1 ys; (r2.1, mid.2 ++ r2.2))
    rw [hrhs]

/-- **Pointwise streaming-vs-levelwise equivalence**:
one-pass item-by-item streaming `kllStreamRun cap coins st xs` is identically equal to
`kllCascade cap coins 0 st xs` (running level `0`, then level `1`, ..., then level `L - 1`)! -/
theorem kllStreamRun_eq_cascade {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool)
    (st : KllState L) (xs : List ℝ) :
    kllStreamRun cap coins st xs = kllCascade cap coins 0 st xs := by
  induction xs generalizing st with
  | nil =>
    have hnil : ∀ (k l : ℕ), L - l = k → ∀ s : KllState L,
        kllCascade cap coins l s [] = (s, []) := by
      intro k
      induction k with
      | zero =>
        intro l hl s; rw [kllCascade]; simp [show ¬ l < L by omega]
      | succ k ih =>
        intro l hl s
        have hlt : l < L := by omega
        rw [kllCascade]; simp only [hlt, ↓reduceDIte, singleFeed]
        have hupd : Function.update s ⟨l, hlt⟩ (s ⟨l, hlt⟩) = s := Function.update_eq_self _ _
        rw [hupd]
        exact ih (l + 1) (by omega) s
    simp only [kllStreamRun]
    exact (hnil L 0 (by omega) st).symm
  | cons x rest ih =>
    simp only [kllStreamRun, kllStreamStep, ih]
    have h := kllCascade_append cap coins L 0 (by omega) st [x] rest
    simpa using h.symm

/-- Levelwise stream entering level `l` (`0 ≤ l ≤ L`), defined recursively by passing the
input stream `xs` through `singleFeed` at levels `0, 1, ..., l - 1`. -/
@[expose] noncomputable def levelStream {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool)
    (xs : List ℝ) : (l : ℕ) → List ℝ
  | 0 => xs
  | l + 1 =>
    if h : l < L then
      (singleFeed (cap ⟨l, h⟩) (coins ⟨l, h⟩) ⟨[], 0⟩ (levelStream cap coins xs l)).2
    else
      levelStream cap coins xs l

/-- Deterministic number of items entering level `l` (`0 ≤ l ≤ L`), depending ONLY on `xs.length`
and capacities `cap` (independent of all coin flips!). -/
@[expose] def detLevelLen {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => N
  | l + 1 =>
    if h : l < L then
      (detLevelLen cap N l / cap ⟨l, h⟩) * (cap ⟨l, h⟩ / 2)
    else
      detLevelLen cap N l

/-- Deterministic number of compactions `m_l` at level `l : Fin L` for input length `N`. -/
@[expose] def detCompactions {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) (l : Fin L) : ℕ :=
  detLevelLen cap N l.val / cap l

theorem levelStream_succ_of_lt {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool)
    (xs : List ℝ) {l : ℕ} (hl : l < L) :
    levelStream cap coins xs (l + 1) =
      (singleFeed (cap ⟨l, hl⟩) (coins ⟨l, hl⟩) ⟨[], 0⟩ (levelStream cap coins xs l)).2 := by
  simp [levelStream, hl]

theorem detLevelLen_zero {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) : detLevelLen cap N 0 = N := rfl

theorem detLevelLen_succ_of_lt {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) {l : ℕ} (hl : l < L) :
    detLevelLen cap N (l + 1) = (detLevelLen cap N l / cap ⟨l, hl⟩) * (cap ⟨l, hl⟩ / 2) := by
  simp [detLevelLen, hl]

theorem detCompactions_eq_div {L : ℕ} (cap : Fin L → ℕ) (N : ℕ) (l : Fin L) :
    detCompactions cap N l = detLevelLen cap N l.val / cap l := rfl

theorem levelStream_length {L : ℕ} (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    (coins : Fin L → ℕ → Bool) (xs : List ℝ) :
    ∀ l : ℕ, (levelStream cap coins xs l).length = detLevelLen cap xs.length l
  | 0 => rfl
  | l + 1 => by
    simp only [levelStream, detLevelLen]
    split_ifs with h
    · have ih := levelStream_length cap hcap coins xs l
      have hinv := singleFeed_invariants (cap ⟨l, h⟩) (hcap ⟨l, h⟩).1 (hcap ⟨l, h⟩).2
        (coins ⟨l, h⟩) (levelStream cap coins xs l) ⟨[], 0⟩
        (by simp; have := (hcap ⟨l, h⟩).1; omega)
      have hout := hinv.2.2.1
      simp only [List.length_nil, zero_add] at hout
      rw [ih] at hout
      obtain ⟨r, hr⟩ := (hcap ⟨l, h⟩).2
      have hhalf : cap ⟨l, h⟩ / 2 = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
      rw [hhalf]
      have hout2 : 2 * (singleFeed (cap ⟨l, h⟩) (coins ⟨l, h⟩) ⟨[], 0⟩
          (levelStream cap coins xs l)).2.length =
          2 * ((detLevelLen cap xs.length l / cap ⟨l, h⟩) * r) := by
        rw [hout, hr]; ring
      omega
    · exact levelStream_length cap hcap coins xs l

/-- **Exact compaction-count bound** (`main.tex:409`):
for every valid level `l ≤ L`, `detLevelLen cap N l * 2 ^ l ≤ N`. -/
theorem detLevelLen_mul_pow_le_of_le {L : ℕ} (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    (N : ℕ) : ∀ l : ℕ, l ≤ L → detLevelLen cap N l * 2 ^ l ≤ N
  | 0, _ => by simp [detLevelLen]
  | l + 1, hl => by
    have hlt : l < L := by omega
    have ih := detLevelLen_mul_pow_le_of_le cap hcap N l (by omega)
    simp only [detLevelLen, hlt, ↓reduceDIte]
    obtain ⟨r, hr⟩ := (hcap ⟨l, hlt⟩).2
    have hhalf : cap ⟨l, hlt⟩ / 2 = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    rw [hhalf, pow_succ]
    have h1 : (detLevelLen cap N l / cap ⟨l, hlt⟩) * r * (2 ^ l * 2) =
        (detLevelLen cap N l / cap ⟨l, hlt⟩) * cap ⟨l, hlt⟩ * 2 ^ l := by
      rw [hr]; ring
    rw [h1]
    have hdiv : (detLevelLen cap N l / cap ⟨l, hlt⟩) * cap ⟨l, hlt⟩ ≤ detLevelLen cap N l :=
      Nat.div_mul_le_self _ _
    exact (Nat.mul_le_mul_right (2 ^ l) hdiv).trans ih

theorem detCompactions_mul_cap_mul_pow_le {L : ℕ} (cap : Fin L → ℕ)
    (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) (N : ℕ) (l : Fin L) :
    detCompactions cap N l * cap l * 2 ^ l.val ≤ N := by
  unfold detCompactions
  have hdiv : (detLevelLen cap N l.val / cap l) * cap l ≤ detLevelLen cap N l.val :=
    Nat.div_mul_le_self _ _
  exact (Nat.mul_le_mul_right (2 ^ l.val) hdiv).trans
    (detLevelLen_mul_pow_le_of_le cap hcap N l.val (le_of_lt l.isLt))

/-- Exact characterization of `kllCascade` starting from `kllInit L` in terms of `levelStream`
and `singleFeed` at each level! -/
theorem kllCascade_from_init {L : ℕ} (cap : Fin L → ℕ) (coins : Fin L → ℕ → Bool) (xs : List ℝ) :
    ∀ (k l : ℕ), L - l = k → ∀ (st : KllState L), (∀ i : Fin L, l ≤ i.val → st i = ⟨[], 0⟩) →
      (∀ i : Fin L, l ≤ i.val →
        (kllCascade cap coins l st (levelStream cap coins xs l)).1 i =
          (singleFeed (cap i) (coins i) ⟨[], 0⟩ (levelStream cap coins xs i.val)).1) ∧
      (∀ i : Fin L, i.val < l →
        (kllCascade cap coins l st (levelStream cap coins xs l)).1 i = st i) ∧
      (kllCascade cap coins l st (levelStream cap coins xs l)).2 =
        levelStream cap coins xs L := by
  intro k
  induction k with
  | zero =>
    intro l hl st _
    have hnot : ¬ l < L := by omega
    rw [kllCascade]; simp only [hnot, ↓reduceDIte]
    have hle : L ≤ l := by omega
    have heqL : ∀ d : ℕ, levelStream cap coins xs (L + d) = levelStream cap coins xs L := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
        have hnot' : ¬ L + d < L := by omega
        change (if h : L + d < L then _ else levelStream cap coins xs (L + d)) = _
        simp only [hnot', ↓reduceDIte]
        exact ihd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨fun i hi => absurd (lt_of_lt_of_le i.isLt (Nat.le_add_right L d)) (not_lt.mpr hi),
      fun _ _ => trivial, heqL d⟩
  | succ k ih =>
    intro l hl st hzero
    have hlt : l < L := by omega
    let idx : Fin L := ⟨l, hlt⟩
    rw [kllCascade]; simp only [hlt, ↓reduceDIte]
    have hst_l : st idx = ⟨[], 0⟩ := hzero idx le_rfl
    rw [hst_l]
    have hnext : (singleFeed (cap idx) (coins idx) ⟨[], 0⟩ (levelStream cap coins xs l)).2 =
        levelStream cap coins xs (l + 1) := by
      simp [levelStream, hlt, idx]
    rw [hnext]
    set st1 := Function.update st idx
      (singleFeed (cap idx) (coins idx) ⟨[], 0⟩ (levelStream cap coins xs l)).1
    have hzero1 : ∀ i : Fin L, l + 1 ≤ i.val → st1 i = ⟨[], 0⟩ := by
      intro i hi
      have hne : i ≠ idx := fun h => by have : i.val = l := congrArg Fin.val h; omega
      simp only [st1, Function.update_of_ne hne]
      exact hzero i (by omega)
    obtain ⟨hge, hlt', hout⟩ := ih (l + 1) (by omega) st1 hzero1
    refine ⟨fun i hi => ?_, fun i hi => ?_, hout⟩
    · rcases eq_or_lt_of_le hi with heq | hgt
      · have hieq : i = idx := Fin.ext heq.symm
        rw [hlt' i (by omega)]
        simp [st1, hieq, idx]
      · exact hge i (by omega)
    · have hne : i ≠ idx := fun h => by have : i.val = l := congrArg Fin.val h; omega
      rw [hlt' i (by omega)]
      exact Function.update_of_ne hne _ _

/-- **Main structural summary of `kllStreamRun`**:
from `kllInit L`, running one-pass item-by-item streaming on `xs`:
1. Every level `l` has final buffer `< cap l`, so `kllWordCount ≤ ∑ l, cap l`.
2. Overflow has length `detLevelLen cap xs.length L` and is `Nodup` if `xs.Nodup`.
3. **Exact telescoping rank decomposition** (`main.tex:261`) with base height `H₀`:
   `(∑ l, trueRank (finalBuf l) q * 2^{H₀ + l}) + trueRank overflow q * 2^{H₀ + L}
      - trueRank xs q * 2^{H₀}
    = ∑ l, 2^{H₀ + l} * singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream l) q`. -/
theorem kllStreamRun_summary {L : ℕ} (cap : Fin L → ℕ) (hcap : ∀ l, 2 ≤ cap l ∧ 2 ∣ cap l)
    (coins : Fin L → ℕ → Bool) (xs : List ℝ) (H₀ : ℕ) :
    let res := kllStreamRun cap coins (kllInit L) xs
    (∀ l : Fin L, (res.1 l).buf.length < cap l) ∧
    kllWordCount res.1 ≤ ∑ l : Fin L, cap l ∧
    res.2 = levelStream cap coins xs L ∧
    (xs.Nodup → res.2.Nodup) ∧
    (∀ q : ℝ,
      (∑ l : Fin L, (trueRank (res.1 l).buf q : ℝ) * (2 : ℝ) ^ (H₀ + l.val)) +
        (trueRank res.2 q : ℝ) * (2 : ℝ) ^ (H₀ + L) -
        (trueRank xs q : ℝ) * (2 : ℝ) ^ H₀ =
      ∑ l : Fin L, (2 : ℝ) ^ (H₀ + l.val) *
        singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q) := by
  dsimp only
  rw [kllStreamRun_eq_cascade]
  have hcas := kllCascade_from_init cap coins xs L 0 (by omega) (kllInit L) (fun _ _ => rfl)
  have hst : ∀ l : Fin L, (kllCascade cap coins 0 (kllInit L) xs).1 l =
      (singleFeed (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val)).1 :=
    fun l => hcas.1 l (Nat.zero_le _)
  have hout : (kllCascade cap coins 0 (kllInit L) xs).2 = levelStream cap coins xs L := hcas.2.2
  have hblt : ∀ l : Fin L, ((kllCascade cap coins 0 (kllInit L) xs).1 l).buf.length < cap l := by
    intro l
    rw [hst l]
    exact (singleFeed_invariants (cap l) (hcap l).1 (hcap l).2 (coins l)
      (levelStream cap coins xs l.val) ⟨[], 0⟩ (by simp; have := (hcap l).1; omega)).1
  refine ⟨hblt, ?_, hout, ?_, fun q => ?_⟩
  · unfold kllWordCount
    exact Finset.sum_le_sum fun l _ => le_of_lt (hblt l)
  · intro hnd
    rw [hout]
    have hnd_lvl : ∀ l : ℕ, (levelStream cap coins xs l).Nodup := by
      intro l
      induction l with
      | zero => exact hnd
      | succ l ih =>
        simp only [levelStream]
        split_ifs with h
        · have hsf := singleFeed_nodup (cap ⟨l, h⟩) (coins ⟨l, h⟩)
            (levelStream cap coins xs l) ⟨[], 0⟩ (by simpa using ih)
          exact (List.nodup_append.1 hsf.1).2.1
        · exact ih
    exact hnd_lvl L
  · -- Telescope level by level!
    rw [hout]
    have hstep : ∀ l : Fin L,
        (trueRank ((kllCascade cap coins 0 (kllInit L) xs).1 l).buf q : ℝ) *
          (2 : ℝ) ^ (H₀ + l.val) +
        (trueRank (levelStream cap coins xs (l.val + 1)) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val + 1) -
        (trueRank (levelStream cap coins xs l.val) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val) =
        (2 : ℝ) ^ (H₀ + l.val) *
          singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins xs l.val) q := by
      intro l
      rw [hst l, levelStream_succ_of_lt cap coins xs l.isLt, pow_succ]
      have hinv := (singleFeed_invariants (cap l) (hcap l).1 (hcap l).2 (coins l)
        (levelStream cap coins xs l.val) ⟨[], 0⟩
        (by simp; have := (hcap l).1; omega)).2.2.2.2 q
      simp only [trueRank_nil, Nat.cast_zero, zero_add] at hinv
      rw [← hinv]; ring
    rw [← Finset.sum_congr rfl fun l _ => hstep l]
    have hteles : ∀ (k : ℕ) (hk : k ≤ L),
        ∑ l ∈ Finset.range k,
          ((trueRank (levelStream cap coins xs (l + 1)) q : ℝ) * (2 : ℝ) ^ (H₀ + l + 1) -
            (trueRank (levelStream cap coins xs l) q : ℝ) * (2 : ℝ) ^ (H₀ + l)) =
        (trueRank (levelStream cap coins xs k) q : ℝ) * (2 : ℝ) ^ (H₀ + k) -
          (trueRank xs q : ℝ) * (2 : ℝ) ^ H₀ := by
      intro k
      induction k with
      | zero => intro _; simp [levelStream]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega), show H₀ + (k + 1) = H₀ + k + 1 by omega]; ring
    have hrearr : ∑ l : Fin L,
        ((trueRank ((kllCascade cap coins 0 (kllInit L) xs).1 l).buf q : ℝ) *
          (2 : ℝ) ^ (H₀ + l.val) +
        (trueRank (levelStream cap coins xs (l.val + 1)) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val + 1) -
        (trueRank (levelStream cap coins xs l.val) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val)) =
        (∑ l : Fin L, (trueRank ((kllCascade cap coins 0 (kllInit L) xs).1 l).buf q : ℝ) *
          (2 : ℝ) ^ (H₀ + l.val)) +
        ∑ l : Fin L,
          ((trueRank (levelStream cap coins xs (l.val + 1)) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val + 1) -
            (trueRank (levelStream cap coins xs l.val) q : ℝ) * (2 : ℝ) ^ (H₀ + l.val)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hrearr, Fin.sum_univ_eq_sum_range (fun l =>
        (trueRank (levelStream cap coins xs (l + 1)) q : ℝ) * (2 : ℝ) ^ (H₀ + l + 1) -
          (trueRank (levelStream cap coins xs l) q : ℝ) * (2 : ℝ) ^ (H₀ + l)),
      hteles L le_rfl]
    ring

/-- **Level-by-level prefix invariance** (`main.tex:264-265`, `S'_b(X) = S_b(X)` for `b < H - t`):
extending a KLL hierarchy from `L₁` levels to `L₂ ≥ L₁` levels leaves every level `b < L₁`
(its buffer, compaction count, and input stream) completely identical. -/
theorem kllStreamRun_prefix_eq {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂)
    (cap₁ : Fin L₁ → ℕ) (cap₂ : Fin L₂ → ℕ)
    (hcap_eq : ∀ l : Fin L₁, cap₂ ⟨l.val, lt_of_lt_of_le l.isLt hle⟩ = cap₁ l)
    (coins₁ : Fin L₁ → ℕ → Bool) (coins₂ : Fin L₂ → ℕ → Bool)
    (hcoins_eq : ∀ l : Fin L₁, coins₂ ⟨l.val, lt_of_lt_of_le l.isLt hle⟩ = coins₁ l)
    (xs : List ℝ) :
    (∀ l : Fin L₁,
      (kllStreamRun cap₂ coins₂ (kllInit L₂) xs).1 ⟨l.val, lt_of_lt_of_le l.isLt hle⟩ =
        (kllStreamRun cap₁ coins₁ (kllInit L₁) xs).1 l) ∧
    levelStream cap₂ coins₂ xs L₁ = (kllStreamRun cap₁ coins₁ (kllInit L₁) xs).2 := by
  have hls : ∀ k : ℕ, k ≤ L₁ → levelStream cap₂ coins₂ xs k = levelStream cap₁ coins₁ xs k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt1 : k < L₁ := by omega
      have hlt2 : k < L₂ := lt_of_lt_of_le hlt1 hle
      simp only [levelStream, hlt1, hlt2, ↓reduceDIte]
      rw [hcap_eq ⟨k, hlt1⟩, hcoins_eq ⟨k, hlt1⟩, ih (by omega)]
  rw [kllStreamRun_eq_cascade, kllStreamRun_eq_cascade]
  have hc1 := kllCascade_from_init cap₁ coins₁ xs L₁ 0 (by omega) (kllInit L₁) (fun _ _ => rfl)
  have hc2 := kllCascade_from_init cap₂ coins₂ xs L₂ 0 (by omega) (kllInit L₂) (fun _ _ => rfl)
  refine ⟨fun l => ?_, ?_⟩
  · have h2 := hc2.1 ⟨l.val, lt_of_lt_of_le l.isLt hle⟩ (Nat.zero_le _)
    have h1 := hc1.1 l (Nat.zero_le _)
    simp only [levelStream] at h1 h2
    rw [h2, h1, hcap_eq l, hcoins_eq l, hls l.val (le_of_lt l.isLt)]
  · have h1 := hc1.2.2
    simp only [levelStream] at h1
    rw [h1, hls L₁ le_rfl]

/-- The stream entering level `l` depends only on coins at strictly lower levels `< l`. -/
theorem levelStream_congr_coins {L : ℕ} (cap : Fin L → ℕ) {coins₁ coins₂ : Fin L → ℕ → Bool}
    (xs : List ℝ) : ∀ l : ℕ, (∀ j : Fin L, j.val < l → coins₁ j = coins₂ j) →
      levelStream cap coins₁ xs l = levelStream cap coins₂ xs l
  | 0, _ => rfl
  | l + 1, h => by
    simp only [levelStream]
    split_ifs with hlt
    · rw [h ⟨l, hlt⟩ (Nat.lt_succ_self l),
        levelStream_congr_coins cap xs l (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    · exact levelStream_congr_coins cap xs l (fun j hj => h j (Nat.lt_succ_of_lt hj))

end Kll

end Papers.arxiv_2304_07652
