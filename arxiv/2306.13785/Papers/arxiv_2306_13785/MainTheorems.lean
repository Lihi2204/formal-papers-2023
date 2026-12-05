module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_13785.BalanceFlatten
public import Papers.arxiv_2306_13785.BatchedContains
public import Papers.arxiv_2306_13785.BatchedInsert
public import Papers.arxiv_2306_13785.BatchedRemove
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.InterpolationIndex
public import Papers.arxiv_2306_13785.MergeRank
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.Rebuilding
public import Papers.arxiv_2306_13785.SmoothExpected
public import Papers.arxiv_2306_13785.UpdateHelpers
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Headline Theorems (Theorems 1–2) and Non-Degenerate Witnesses (Section 8)

This module assembles the headline complexity theorems of Section 8 (`main.tex:817-838`) of
Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation Search Tree*
(`arXiv:2306.13785`), together with non-degenerate joint non-vacuity witnesses:

- `theorem1_flatten_build_rebuild`: Theorem 1 (`main.tex:821-828`) for maintained ISTs
  (`3 ≤ H`, `p < q`): `O(n)` work and polylogarithmic (`O(log^2 n) ⊆ O(log^3 n)`) span for
  `flattenTimed` and `rebuildTimed`, and `O(n)` work and `O(log n * log log n)` span for
  `buildIdealTimed` (plus `theorem1_build_with_id` including parallel `ID` construction).
- `theorem1_general_height`: Theorem 1 span bound directly under any `O(log^2 n)` height hypothesis
  (`main.tex:826-827`).
- `theorem2_batched_operations`: Theorem 2 (`main.tex:831-837`) for `containsBatchedTimed`,
  `insertBatchedTimed`, and `removeBatchedTimed` on maintained ISTs: exact set semantics,
  maintained-balance preservation, amortized sequential-matching work, and polylogarithmic span
  `O(log n * log^2(n + m))`.
- `theorem2_poly_batch_span`: pure `O(log^3 n) ⊆ O(log^4 n)` span bound in `n` whenever batch size
  is polynomially bounded (`m ≤ (n + 2)^d`), paired with `counterexample_unbounded_batch_span`
  proving why unbounded `m ≫ n` cannot admit a span bound independent of `m`.
- `nonvacuity_maintained_ist_witness` and `nonvacuity_smooth_uniform_witness`: concrete
  non-degenerate (`n = 20`, non-leaf `height ≥ 1`, batch `m = 5`, `H = 10`, `p = 1`, `q = 4`;
  and uniform `U(0, 1)`) joint satisfiability witnesses.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Theorem 1: Flatten, Build, and Rebuild Complexity (`main.tex:821-828`) -/

/-- Theorem 1 (`main.tex:821-828`) for maintained ISTs (`3 ≤ H`, `p < q`):
1. `flattenTimed` on a maintained IST of `n` live keys returns `t.liveKeys` in `O(n)` work and
   `O(log^2 n)` (hence `O(log^3 n)`) span.
2. `buildIdealTimed` on a sorted array of `n` keys produces an ideal IST in `O(n)` work and
   `O(log n * log log n)` span.
3. `rebuildTimed` on a maintained IST of `n` live keys produces an equivalent ideal IST in `O(n)`
   work and `O(log^2 n)` (hence `O(log^3 n)`) span. -/
theorem theorem1_flatten_build_rebuild {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hpq : p < q)
    {t : IST K} (hm : IsMaintained H p q t)
    {xs : List K} (hxs : xs.Pairwise (· < ·)) :
    let n := t.liveSize
    let C := q + p
    -- (1) Flatten
    (flattenTimed t).val = t.liveKeys ∧
      (flattenTimed t).dag.work ≤ 32 * (C * n) + 6 ∧
      (flattenTimed t).dag.span ≤
        (Nat.log 2 (C * n) + 64 * C ^ 2 + 1) * (10 * Nat.clog 2 (C * n + 2) + 12) ∧
    -- (2) Build ideal IST
      (buildIdealTimed H xs).val.liveKeys = xs ∧
      IsIdealIST H (buildIdealTimed H xs).val ∧
      (buildIdealTimed H xs).dag.work ≤ 20 * xs.length + 2 ∧
      (buildIdealTimed H xs).dag.span ≤
        (Nat.clog 2 (Nat.clog 2 (xs.length + 2) + 1) + 6) *
          (4 * Nat.clog 2 (xs.length + 2) + 4) ∧
    -- (3) Rebuild
      (rebuildTimed H t).val.liveKeys = t.liveKeys ∧
      IsIdealIST H (rebuildTimed H t).val ∧
      (rebuildTimed H t).dag.work ≤ 52 * (C * n) + 8 ∧
      (rebuildTimed H t).dag.span ≤
        (Nat.log 2 (C * n) + 64 * C ^ 2 + 1) * (10 * Nat.clog 2 (C * n + 2) + 12) +
          (Nat.clog 2 (Nat.clog 2 (C * n + 2) + 1) + 6) *
            (4 * Nat.clog 2 (C * n + 2) + 4) := by
  intro n C
  have hps_le : t.physSize ≤ C * n :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q - p))
      (hm.physSize_le_linear_liveSize hpq)
  have hht_le : t.height ≤ Nat.log 2 (C * n) + 64 * C ^ 2 := by
    have h1 := hm.height_le_log hpq
    have hcomm : p + q = C := by omega
    rw [hcomm] at h1
    exact h1
  have hcl_le : Nat.clog 2 (t.physSize + 2) ≤ Nat.clog 2 (C * n + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hcl2_le : Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) ≤
      Nat.clog 2 (Nat.clog 2 (C * n + 2) + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hfw := work_flattenTimed_le hm.valid.nonEmptyRep
  have hfs := span_flattenTimed_le t
  have hbi := buildIdealTimed_spec hH hxs
  have hbw := work_buildIdealTimed_le H xs
  have hbs := span_buildIdealTimed_le hH hxs
  have hreb := rebuildTimed_spec hH hm.valid
  have hfs_bnd : (flattenTimed t).dag.span ≤
      (Nat.log 2 (C * n) + 64 * C ^ 2 + 1) * (10 * Nat.clog 2 (C * n + 2) + 12) :=
    le_trans hfs (Nat.mul_le_mul (by omega) (by omega))
  have hreb_sp : (rebuildTimed H t).dag.span ≤
      (Nat.log 2 (C * n) + 64 * C ^ 2 + 1) * (10 * Nat.clog 2 (C * n + 2) + 12) +
        (Nat.clog 2 (Nat.clog 2 (C * n + 2) + 1) + 6) *
          (4 * Nat.clog 2 (C * n + 2) + 4) :=
    le_trans hreb.2.2.2 (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
      (Nat.mul_le_mul (by omega) (by omega)))
  exact ⟨flattenTimed_val t, by omega, hfs_bnd,
    hbi.2.1, hbi.2.2, hbw, hbs,
    hreb.1, hreb.2.1, by omega, hreb_sp⟩

/-- Theorem 1 (build with parallel `ID` index array, Section 7.3, `main.tex:809-815, 822`):
building an ideal IST together with all interpolation index arrays `ID` of size `⌊√n⌋` at every
node still uses `O(n)` total work (`≤ 100 * n + 10`) and `O(log n * log log n)` total span. -/
theorem theorem1_build_with_id {H : ℕ} (hH : 3 ≤ H) {xs : List ℝ} (hxs : xs.Pairwise (· < ·)) :
    (buildIdealWithIDTimed H xs).val.liveKeys = xs ∧
      IsIdealIST H (buildIdealWithIDTimed H xs).val ∧
      (buildIdealWithIDTimed H xs).dag.work ≤ 100 * xs.length + 10 ∧
      (buildIdealWithIDTimed H xs).dag.span ≤
        (Nat.clog 2 (Nat.clog 2 (xs.length + 2) + 1) + 6) *
          (8 * Nat.clog 2 (xs.length + 2) + 8) := by
  have hval := buildIdealWithIDTimed_val H xs
  have hbi := buildIdealTimed_spec hH hxs
  exact ⟨by rw [hval]; exact hbi.2.1, by rw [hval]; exact hbi.2.2,
    le_trans (Nat.le_add_right _ _) (work_buildIdealWithIDTimed_le H xs),
    span_buildIdealWithIDTimed_le hH hxs⟩

/-- Theorem 1 (`main.tex:826-827`) under any `O(log^2 n)` height hypothesis:
`flattenTimed` and `rebuildTimed` have `O(log^3 n)` span. -/
theorem theorem1_general_height {K : Type*} [LinearOrder K] {H c : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hv : IsValidIST t)
    (hht : t.height ≤ c * (Nat.clog 2 (t.physSize + 2) + 1) ^ 2) :
    let L := Nat.clog 2 (t.physSize + 2)
    (flattenTimed t).dag.span ≤ (c * (L + 1) ^ 2 + 1) * (10 * L + 12) ∧
      (rebuildTimed H t).dag.span ≤
        (c * (L + 1) ^ 2 + 1) * (10 * L + 12) +
          (Nat.clog 2 (L + 1) + 6) * (4 * L + 4) := by
  intro L
  have hfs := span_flattenTimed_le t
  have hreb := (rebuildTimed_spec hH hv).2.2.2
  have hht' : t.height + 1 ≤ c * (L + 1) ^ 2 + 1 := Nat.add_le_add_right hht 1
  exact ⟨le_trans hfs (Nat.mul_le_mul_right _ hht'),
    le_trans hreb (Nat.add_le_add_right (Nat.mul_le_mul_right _ hht') _)⟩

/-! ### Theorem 2: Parallel-Batched Work & Span Complexity (`main.tex:831-837`) -/

/-- Theorem 2 (`main.tex:831-837`) for maintained ISTs (`3 ≤ H`, `0 < p < q`):
for any sorted batch `keys` of size `m` on a maintained IST `t` of `n` live keys:
1. All three batched operations (`containsBatchedTimed`, `insertBatchedTimed`, `removeBatchedTimed`)
   satisfy exact `ParallelBatchedSet` semantics and preserve `IsMaintained H p q`.
2. Work matches sequential execution of all `m` operations (amortized via potential
   `Φ(t) = potentialCoeff p q * t.potential`) for any per-node search cost bounding `expScanTimed`.
3. Total span is `O(log n * log^2(n + m))` (and `≤ O((t.height + 1) * log^2(n + m))`). -/
theorem theorem2_batched_operations {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q)
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    let n := t.liveSize
    let C := q + p
    let γ := potentialCoeff p q
    let S := (keys.map (seqSearchWork nodeCost t)).sum
    let H_bnd := Nat.log 2 (C * n) + 64 * C ^ 2 + 1
    let L := Nat.clog 2 (C * n + keys.length + 2)
    -- (1) Exact correctness and balance preservation
    (containsBatchedTimed approxPos t keys).val = keys.map (fun x ↦ decide (x ∈ t.liveKeys)) ∧
      IsMaintained H p q (insertBatchedTimed H p q approxPos t keys).val ∧
      (insertBatchedTimed H p q approxPos t keys).val.liveSet = t.liveSet ∪ keys.toFinset ∧
      IsMaintained H p q (removeBatchedTimed H p q approxPos t keys).val ∧
      (removeBatchedTimed H p q approxPos t keys).val.liveSet = t.liveSet \ keys.toFinset ∧
    -- (2) Sequential-matching (amortized) work bounds
      (containsBatchedTimed approxPos t keys).dag.work ≤ 155 * S + 1 ∧
      (insertBatchedTimed H p q approxPos t keys).dag.work +
          γ * (insertBatchedTimed H p q approxPos t keys).val.potential ≤
        γ * t.potential + (330 * H + 480 + 2 * γ) * S + 10 ∧
      (removeBatchedTimed H p q approxPos t keys).dag.work +
          γ * (removeBatchedTimed H p q approxPos t keys).val.potential ≤
        γ * t.potential + (330 * H + 480 + 2 * γ) * S + 10 ∧
    -- (3) Polylogarithmic span bounds `O(log n * log^2(n + m))`
      (containsBatchedTimed approxPos t keys).dag.span ≤ H_bnd * (50 * (L + 1) ^ 2 + 20) ∧
      (insertBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * (190 * (L + 1) ^ 2 + 60) ∧
      (removeBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * (190 * (L + 1) ^ 2 + 60) := by
  intro n C γ S H_bnd L
  have hps_le : t.physSize ≤ C * n :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q - p))
      (hm.physSize_le_linear_liveSize hpq)
  have hht_le : t.height + 1 ≤ H_bnd := by
    have h1 := hm.height_le_log hpq
    have hcomm : p + q = C := by omega
    rw [hcomm] at h1
    exact Nat.add_le_add_right h1 1
  have hcl_le : Nat.clog 2 (t.physSize + keys.length + 2) ≤ L :=
    Nat.clog_mono_right 2 (by omega)
  have hpow_le : (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 ≤ (L + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hcb_v := containsBatchedTimed_val approxPos hm.valid hkeys
  have hins := insertBatchedTimed_spec hH approxPos hm hkeys
  have hrem := removeBatchedTimed_spec hH approxPos hm hkeys
  have hcb_w := work_containsBatchedTimed_le approxPos nodeCost hcost hm.valid hkeys
  have hins_w := work_insertBatchedTimed_le hH hp hpq approxPos nodeCost hcost hm hkeys
  have hrem_w := work_removeBatchedTimed_le hH hp hpq approxPos nodeCost hcost hm hkeys
  have hcb_s : (containsBatchedTimed approxPos t keys).dag.span ≤
      H_bnd * (50 * (L + 1) ^ 2 + 20) :=
    le_trans (span_containsBatchedTimed_le approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by omega))
  have hins_s : (insertBatchedTimed H p q approxPos t keys).dag.span ≤
      H_bnd * (190 * (L + 1) ^ 2 + 60) :=
    le_trans (span_insertBatchedTimed_le (p := p) (q := q) hH approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by omega))
  have hrem_s : (removeBatchedTimed H p q approxPos t keys).dag.span ≤
      H_bnd * (190 * (L + 1) ^ 2 + 60) :=
    le_trans (span_removeBatchedTimed_le (p := p) (q := q) hH approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by omega))
  exact ⟨hcb_v, hins.1, hins.2, hrem.1, hrem.2, hcb_w, hins_w, hrem_w, hcb_s, hins_s, hrem_s⟩

/-- Theorem 2 pure `O(log^3 n) ⊆ O(log^4 n)` span bound solely in `n` under any polynomial batch
size bound `|keys| ≤ (n + 2)^d` (`d ≥ 1`, repairing the unbounded-batch edge case shown in
`counterexample_unbounded_batch_span`, `main.tex:832`). -/
theorem theorem2_poly_batch_span {K : Type*} [LinearOrder K] {H p q d : ℕ}
    (hH : 3 ≤ H) (hpq : p < q) (hd : 1 ≤ d)
    (approxPos : List K → K → ℕ)
    {t : IST K} (hm : IsMaintained H p q t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hpoly : keys.length ≤ (t.liveSize + 2) ^ d) :
    let n := t.liveSize
    let C := q + p
    let Ln := Nat.clog 2 (C * n + 2)
    let H_bnd := Nat.log 2 (C * n) + 64 * C ^ 2 + 1
    let B := 190 * (d * Ln + 2) ^ 2 + 60
    (containsBatchedTimed approxPos t keys).dag.span ≤ H_bnd * B ∧
      (insertBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * B ∧
      (removeBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * B := by
  intro n C Ln H_bnd B
  have hps_le : t.physSize ≤ C * n :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q - p))
      (hm.physSize_le_linear_liveSize hpq)
  have hht_le : t.height + 1 ≤ H_bnd := by
    have h1 := hm.height_le_log hpq
    have hcomm : p + q = C := by omega
    rw [hcomm] at h1
    exact Nat.add_le_add_right h1 1
  have hC_pos : 1 ≤ C := by omega
  have hbase_le : n + 2 ≤ C * n + 2 := by
    have : n ≤ C * n := Nat.le_mul_of_pos_left n hC_pos
    omega
  have hpow_base : (n + 2) ^ d ≤ (C * n + 2) ^ d := Nat.pow_le_pow_left hbase_le d
  have hpow_clog : C * n + 2 ≤ 2 ^ Ln := Nat.le_pow_clog (by decide : 1 < 2) _
  have hsum_le : t.physSize + keys.length + 2 ≤ 2 ^ (d * Ln + 1) := by
    have h1 : (C * n + 2) ^ d ≤ (2 ^ Ln) ^ d := Nat.pow_le_pow_left hpow_clog d
    have h2 : (2 ^ Ln) ^ d = 2 ^ (d * Ln) := by rw [← Nat.pow_mul, mul_comm]
    have h3 : C * n + 2 ≤ (C * n + 2) ^ d := Nat.le_self_pow (by omega) _
    have h4 : 2 ^ (d * Ln + 1) = 2 ^ (d * Ln) + 2 ^ (d * Ln) := by rw [Nat.pow_succ]; omega
    have hk_le : keys.length ≤ 2 ^ (d * Ln) := le_trans hpoly (le_trans hpow_base (h2 ▸ h1))
    have hp_le : t.physSize + 2 ≤ 2 ^ (d * Ln) :=
      le_trans (by omega) (le_trans h3 (h2 ▸ h1))
    omega
  have hcl_le : Nat.clog 2 (t.physSize + keys.length + 2) ≤ d * Ln + 1 :=
    Nat.clog_le_of_le_pow hsum_le
  have hpow_sq : (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 ≤ (d * Ln + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hcb_s : (containsBatchedTimed approxPos t keys).dag.span ≤ H_bnd * B :=
    le_trans (span_containsBatchedTimed_le approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by dsimp only [B]; omega))
  have hins_s : (insertBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * B :=
    le_trans (span_insertBatchedTimed_le (p := p) (q := q) hH approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by dsimp only [B]; omega))
  have hrem_s : (removeBatchedTimed H p q approxPos t keys).dag.span ≤ H_bnd * B :=
    le_trans (span_removeBatchedTimed_le (p := p) (q := q) hH approxPos hm.valid hkeys)
      (Nat.mul_le_mul hht_le (by dsimp only [B]; omega))
  exact ⟨hcb_s, hins_s, hrem_s⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Concrete non-degenerate joint non-vacuity witness for Theorems 1 and 2 (`n = 20`, `H = 10`,
`p = 1`, `q = 4`, non-leaf ideal/maintained IST with `height ≥ 1`, and strictly sorted batch
`[2, 7, 15, 21, 25]` of size `m = 5` mixing present and absent keys). -/
theorem nonvacuity_maintained_ist_witness :
    ∃ (t : IST ℕ) (keys : List ℕ),
      IsIdealIST 10 t ∧
      IsMaintained 10 1 4 t ∧
      t.liveSize = 20 ∧
      1 ≤ t.height ∧
      keys.length = 5 ∧
      keys.Pairwise (· < ·) ∧
      (containsBatchedTimed (fun _ _ ↦ 0) t keys).val = [true, true, true, false, false] ∧
      IsMaintained 10 1 4 (insertBatchedTimed 10 1 4 (fun _ _ ↦ 0) t keys).val ∧
      (insertBatchedTimed 10 1 4 (fun _ _ ↦ 0) t keys).val.liveSet = t.liveSet ∪ keys.toFinset ∧
      IsMaintained 10 1 4 (removeBatchedTimed 10 1 4 (fun _ _ ↦ 0) t keys).val ∧
      (removeBatchedTimed 10 1 4 (fun _ _ ↦ 0) t keys).val.liveSet = t.liveSet \ keys.toFinset := by
  let xs : List ℕ := List.range 20
  let t : IST ℕ := (buildIdealTimed 10 xs).val
  let keys : List ℕ := [2, 7, 15, 21, 25]
  have hxs : xs.Pairwise (· < ·) := List.pairwise_lt_range
  have hbi := buildIdealTimed_spec (H := 10) (by decide) hxs
  have hideal : IsIdealIST 10 t := hbi.2.2
  have hm : IsMaintained 10 1 4 t := hideal.isMaintained (by decide)
  have hlive_eq : t.liveKeys = xs := hbi.2.1
  have hlive_sz : t.liveSize = 20 := by simp [IST.liveSize_eq_length_liveKeys, hlive_eq, xs]
  have hht_ge : 1 ≤ t.height := by
    have haux : ∀ u : IST ℕ, IsIdealIST 10 u → u.liveSize = 20 → 1 ≤ u.height := by
      intro u hiu hsz
      cases hiu with
      | @leaf entries s i m hv _ hsH _ _ =>
        have hsm : s = (IST.leaf entries s i m).liveSize := hv.sizeMatches.storedSize_eq
        omega
      | @node first rest s i m _ _ _ _ _ _ _ _ _ _ _ =>
        have := IST.height_child_lt (t := IST.node first rest s i m) (c := first)
          (by simp)
        omega
    exact haux t hideal hlive_sz
  have hkeys : keys.Pairwise (· < ·) := by decide
  have hcb := containsBatchedTimed_val (fun _ _ ↦ 0) hm.valid hkeys
  have hcb_val : (containsBatchedTimed (fun _ _ ↦ 0) t keys).val =
      [true, true, true, false, false] := by
    rw [hcb, hlive_eq]
    decide
  have hins := insertBatchedTimed_spec (H := 10) (p := 1) (q := 4) (by decide)
    (fun _ _ ↦ 0) hm hkeys
  have hrem := removeBatchedTimed_spec (H := 10) (p := 1) (q := 4) (by decide)
    (fun _ _ ↦ 0) hm hkeys
  exact ⟨t, keys, hideal, hm, hlive_sz, hht_ge, rfl, hkeys, hcb_val,
    hins.1, hins.2, hrem.1, hrem.2⟩

/-- Concrete non-degenerate joint non-vacuity witness for smooth distributions and Definition 6:
`U(0, 1)` is `(1/2, 1)`-smooth on `[0, 1]` and uniform removal on `{1, 2, 3}` assigns probability
`1/3` to each element. -/
theorem nonvacuity_smooth_uniform_witness :
    IsSmoothDensity (uniformDensity 0 1) 0 1 (1 / 2) 1 ∧
      ∃ hS : ({1, 2, 3} : Finset ℕ).Nonempty,
        IsRandomRemoval ({1, 2, 3} : Finset ℕ) hS (randomRemovalPMF {1, 2, 3} hS) ∧
          randomRemovalPMF ({1, 2, 3} : Finset ℕ) hS 2 = (3 : ENNReal)⁻¹ := by
  refine ⟨uniform_isSmoothDensity (by norm_num) le_rfl (by norm_num),
    Finset.insert_nonempty 1 {2, 3}, isRandomRemoval_self _ _, ?_⟩
  rw [randomRemovalPMF_apply_mem (Finset.insert_nonempty 1 {2, 3}) (by simp)]
  norm_num

/-! ### Section 7.3 Literal-Pseudocode Counterexamples (`main.tex:793, 796, 814`) -/

/-- Counterexample to the literal child-slice index ranges in Section 7.3 (`main.tex:793, 796`):
for `m = 16`, `k = ⌊√16⌋ - 1 = 3`, `keys = [0, ..., 15]`, the representatives are
`Rep = [3, 6, 9]`, and the literal slices `C[0] = keys[0..3)`, `C[i] = keys[i*k+1..(i+1)*k)` for
`1 ≤ i ≤ k - 2` (only `i = 1`, i.e., `[4..6)`), and `C[k] = keys[k^2..m) = keys[9..16)` omit
`keys[7] = 7` (from missing `C[2]`) while duplicating `Rep[2] = keys[9] = 9` inside `C[3]`. -/
theorem counterexample_section73_child_slice_bounds :
    let m := 16
    let k := Nat.sqrt m - 1
    let keys := List.range m
    let rep := (List.range k).map fun i ↦ (i + 1) * k
    let c0 := keys.take k
    let cMidLiteral := (List.range (k - 2)).flatMap fun j ↦
      (keys.take ((j + 2) * k)).drop ((j + 1) * k + 1)
    let cLastLiteral := keys.drop (k ^ 2)
    keys.Pairwise (· < ·) ∧
      k = 3 ∧
      7 ∈ keys ∧
      7 ∉ rep ∧ 7 ∉ c0 ∧ 7 ∉ cMidLiteral ∧ 7 ∉ cLastLiteral ∧
      9 ∈ rep ∧ 9 ∈ cLastLiteral := by
  have hsq : Nat.sqrt 16 = 4 := by
    have h1 : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have h2 : Nat.sqrt 16 < 5 := Nat.sqrt_lt'.mpr (by decide)
    omega
  refine ⟨List.pairwise_lt_range, ?_⟩
  rw [hsq]
  decide

/-- Counterexample to the literal argument order `ID := Rank(bounds, node.Rep)` in Section 7.3
(`main.tex:814`): relative to Section 2.4 (`main.tex:214`), where `Rank(A, B)` has length `|B|`
with entry `i` equal to `ElemRank(A, B[i])`, passing `(bounds, rep)` with `bounds = [0, 5, 10]`
(`|bounds| = 3`) and `rep = [2, 8]` (`|rep| = 2`) produces an array of length `2 ≠ |bounds|`,
whereas `Rank(rep, bounds)` has length `3 = |bounds|` and stores `ElemRank(rep, bounds[i])`. -/
theorem counterexample_section73_id_rank_arg_order :
    let bounds : List ℕ := [0, 5, 10]
    let rep : List ℕ := [2, 8]
    bounds.Pairwise (· < ·) ∧
      rep.Pairwise (· < ·) ∧
      (prank bounds rep).val.length ≠ bounds.length ∧
      (prank rep bounds).val = [0, 1, 2] := by
  have hbw : ([0, 5, 10] : List ℕ).Pairwise (· < ·) := by decide
  have hrw : ([2, 8] : List ℕ).Pairwise (· < ·) := by decide
  have h1 : (prank ([0, 5, 10] : List ℕ) ([2, 8] : List ℕ)).val =
      ([2, 8] : List ℕ).map (elemRank [0, 5, 10]) := prank_spec hbw hrw
  have h2 : (prank ([2, 8] : List ℕ) ([0, 5, 10] : List ℕ)).val =
      ([0, 5, 10] : List ℕ).map (elemRank [2, 8]) := prank_spec hrw hbw
  refine ⟨hbw, hrw, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h2]
    have hr0 : elemRank ([2, 8] : List ℕ) 0 = 0 :=
      elemRank_eq_zero_of_forall_gt (by simp)
    have hr5 : elemRank ([2, 8] : List ℕ) 5 = 1 :=
      elemRank_eq_of_split 5 (by decide) (by simp) (by simp)
    have hr10 : elemRank ([2, 8] : List ℕ) 10 = 2 :=
      elemRank_eq_length_of_forall_le (by simp)
    simp [hr0, hr5, hr10]

end

end Papers.arxiv_2306_13785
