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
public import Mathlib.Data.Nat.Sqrt
public import Papers.arxiv_2306_13785.BalanceFlatten
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.InterpolationIndex
public import Papers.arxiv_2306_13785.MergeRank
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Ideal IST Construction and Subtree Rebuilding (Sections 7.1 and 7.3)

This module formalizes Section 7.1 (`main.tex:671-703`), Section 7.3 (`main.tex:771-815`), and
Theorem 1 (`main.tex:821-828`) of Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation
Search Tree* (`arXiv:2306.13785`):

- `buildIdealTimed` and `buildIdealWithIDTimed`: parallel ideal IST construction with the repaired
  `1 ≤ i ≤ k - 1` and `k^2 + 1` slice bounds, proving `IsIdealIST H`, `O(n)` work (including
  parallel `ID` construction!), and `O(log n * log log n)` span.
- `rebuildTimed`, `rebuildWithInsertTimed`, `rebuildWithRemoveTimed`: parallel subtree rebuilding,
  proving correctness, `IsIdealIST H`, `O(physSize + |B|)` work, and `O(log^3 n)` /
  `O(log^3 n + log^2(n + |B|))` span.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Parallel Ideal IST Construction (Section 7.3, `main.tex:771-815`) -/

/-- Child slice `j` (`0 ≤ j < k`) for `buildIdealTimed` (`main.tex:793-796`, repairing both the
loop upper bound to `j < k - 1` and the final child start index to `k^2 + 1`). -/
def idealChildSlice {K : Type*} (xs : List K) (k j : ℕ) : List K :=
  if j + 1 < k then
    (xs.take ((j + 2) * k)).drop ((j + 1) * k + 1)
  else
    xs.drop (k * k + 1)

private theorem idealChildSlice_length_lt {K : Type*} (xs : List K) {k j : ℕ}
    (hk : 1 ≤ k) (hk2 : k * k < xs.length) :
    (idealChildSlice xs k j).length < xs.length := by
  unfold idealChildSlice
  split_ifs with h
  · rw [List.length_drop, List.length_take]
    have h1 : (j + 2) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2 : (j + 2) * k = (j + 1) * k + k := by ring
    omega
  · rw [List.length_drop]
    have hpos : 1 ≤ k * k := by nlinarith
    omega

private theorem idealChildSlice_length_inner {K : Type*} (xs : List K) {k j : ℕ}
    (hk : 1 ≤ k) (hk2 : k * k < xs.length) (hj : j + 1 < k) :
    (idealChildSlice xs k j).length = k - 1 := by
  unfold idealChildSlice
  simp only [hj, ↓reduceIte, List.length_drop, List.length_take]
  have h1 : (j + 2) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
  have h2 : (j + 2) * k = (j + 1) * k + k := by ring
  omega

private theorem idealChildSlice_length_last {K : Type*} (xs : List K) {k j : ℕ}
    (hnot : ¬ j + 1 < k) :
    (idealChildSlice xs k j).length = xs.length - (k * k + 1) := by
  unfold idealChildSlice
  simp only [hnot, ↓reduceIte, List.length_drop]

private def idealPiece {K : Type*} (xs : List K) (k j : ℕ) : List K :=
  if h : (j + 1) * k < xs.length then
    xs[(j + 1) * k]'h :: idealChildSlice xs k j
  else
    []

private theorem ideal_partition_prefix {K : Type*} (xs : List K) {k m : ℕ}
    (hk : 1 ≤ k) (hm : m < k) (hk2 : k * k < xs.length) :
    xs.take k ++ (List.range m).flatMap (idealPiece xs k) = xs.take ((m + 1) * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      ih (by omega)]
    have hidx : (m + 1) * k < xs.length := by
      have : (m + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hmk : m + 1 < k := hm
    have hpiece : idealPiece xs k m =
        xs[(m + 1) * k]'hidx :: (xs.take ((m + 2) * k)).drop ((m + 1) * k + 1) := by
      simp [idealPiece, hidx, idealChildSlice, hmk]
    rw [hpiece]
    have hle : (m + 1) * k ≤ (m + 2) * k := by
      have : (m + 2) * k = (m + 1) * k + k := by ring
      omega
    have hlt : (m + 1) * k < (xs.take ((m + 2) * k)).length := by
      rw [List.length_take]
      have : (m + 2) * k = (m + 1) * k + k := by ring
      omega
    have hdrop : (xs.take ((m + 2) * k)).drop ((m + 1) * k) =
        xs[(m + 1) * k]'hidx :: (xs.take ((m + 2) * k)).drop ((m + 1) * k + 1) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_take]
    rw [← hdrop]
    have htake : (xs.take ((m + 2) * k)).take ((m + 1) * k) = xs.take ((m + 1) * k) := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [← htake, List.take_append_drop]

private theorem ideal_partition_full {K : Type*} (xs : List K) {k : ℕ}
    (hk : 1 ≤ k) (hk2 : k * k < xs.length) :
    xs.take k ++ (List.range k).flatMap (idealPiece xs k) = xs := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hrange : List.range k = List.range (k - 1) ++ [k - 1] := by
    conv_lhs => rw [hk_eq, List.range_succ]
  rw [hrange, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
    ideal_partition_prefix xs hk (by omega) hk2]
  have hmul : (k - 1 + 1) * k = k * k := by rw [← hk_eq]
  have hnot : ¬ (k - 1) + 1 < k := by omega
  have hpiece : idealPiece xs k (k - 1) = xs[k * k]'hk2 :: xs.drop (k * k + 1) := by
    unfold idealPiece idealChildSlice
    simp only [hmul, hk2, ↓reduceDIte, hnot, ↓reduceIte]
  rw [hpiece, hmul, ← List.drop_eq_getElem_cons hk2, List.take_append_drop]

private theorem sum_idealChildSlice_length {K : Type*} (xs : List K) {k : ℕ}
    (hk : 1 ≤ k) (hk2 : k * k < xs.length) :
    (xs.take k).length +
      ((List.range k).map fun j ↦ (idealChildSlice xs k j).length).sum = xs.length - k := by
  have hpart := ideal_partition_full xs hk hk2
  have hlen := congrArg List.length hpart
  rw [List.length_append] at hlen
  suffices h : ((List.range k).flatMap (idealPiece xs k)).length =
      k + ((List.range k).map fun j ↦ (idealChildSlice xs k j).length).sum by omega
  have hgen : ∀ (l : List ℕ), (∀ j ∈ l, j < k) →
      (l.flatMap (idealPiece xs k)).length =
      l.length + (l.map fun j ↦ (idealChildSlice xs k j).length).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      have ha_lt : a < k := hl a List.mem_cons_self
      have hidx : (a + 1) * k < xs.length := by
        have : (a + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        omega
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
        List.sum_cons, idealPiece, hidx, ↓reduceDIte]
      have hih := ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
      omega
  simpa using hgen (List.range k) (fun _ h ↦ List.mem_range.mp h)

private theorem map_attach_eq' {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x ↦ f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]

private theorem flatMap_attach_eq' {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x ↦ f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]

private theorem sqrt_branch_bounds {H n : ℕ} (hH : 3 ≤ H) (hle : ¬ n ≤ H) :
    2 ≤ Nat.sqrt n ∧ 1 ≤ Nat.sqrt n - 1 ∧ Nat.sqrt n - 1 < n ∧
      (Nat.sqrt n - 1) * (Nat.sqrt n - 1) < n := by
  have hr2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlin : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.le_mul_self _
  have hlt2 : (Nat.sqrt n - 1) * (Nat.sqrt n - 1) < Nat.sqrt n * Nat.sqrt n :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  exact ⟨hr2, by omega, by omega, by omega⟩

private theorem ideal_rep_idx_lt {H n j : ℕ} (hH : 3 ≤ H) (hle : ¬ n ≤ H)
    (hj : j < Nat.sqrt n - 1) :
    (j + 1) * (Nat.sqrt n - 1) < n := by
  have hbr := sqrt_branch_bounds hH hle
  have hle' : (j + 1) * (Nat.sqrt n - 1) ≤ (Nat.sqrt n - 1) * (Nat.sqrt n - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact lt_of_le_of_lt hle' hbr.2.2.2

/-- Parallel construction of an ideally balanced IST (`build_IST_subarray`, Section 7.3,
`main.tex:771-808`, repaired for `1 ≤ i ≤ k - 1` and `k^2 + 1`). Requires `3 ≤ H`. -/
def buildIdealTimed {K : Type*} (H : ℕ) (xs : List K) : Timed (IST K) :=
  if hH : 3 ≤ H then
    if hle : xs.length ≤ H then
      ⟨.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0,
        ForkJoin.pfor (fun (_ : Fin xs.length) ↦ .atomic)⟩
    else
      let n := xs.length
      let k := Nat.sqrt n - 1
      have hbr := sqrt_branch_bounds hH hle
      let copyRepDag := ForkJoin.pfor (fun (_ : Fin k) ↦ .atomic)
      let firstT := buildIdealTimed H (xs.take k)
      let restTs : List (Timed (K × Bool × IST K)) :=
        (List.range k).attach.map fun ⟨j, hj⟩ ↦
          have hidx : (j + 1) * k < n := ideal_rep_idx_lt hH hle (List.mem_range.mp hj)
          let _ := idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2 (j := j)
          let childT := buildIdealTimed H (idealChildSlice xs k j)
          ⟨(xs[(j + 1) * k]'hidx, true, childT.val), childT.dag⟩
      let parDag := ForkJoin.par firstT.dag (ForkJoin.pforList (restTs.map Timed.dag))
      ⟨.node firstT.val (restTs.map Timed.val) n n 0, .seq copyRepDag parDag⟩
  else
    ⟨.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0,
      ForkJoin.pfor (fun (_ : Fin xs.length) ↦ .atomic)⟩
termination_by xs.length
decreasing_by
  · exact Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1
  · exact idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2

private theorem buildIdealTimed_node_val {K : Type*} {H : ℕ} (hH : 3 ≤ H) {xs : List K}
    (hle : ¬ xs.length ≤ H) :
    let k := Nat.sqrt xs.length - 1
    (buildIdealTimed H xs).val =
      IST.node (buildIdealTimed H (xs.take k)).val
        ((List.range k).attach.map fun ⟨j, hj⟩ ↦
          have hidx : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle (List.mem_range.mp hj)
          (xs[(j + 1) * k]'hidx, true, (buildIdealTimed H (idealChildSlice xs k j)).val))
        xs.length xs.length 0 := by
  intro k
  conv_lhs => unfold buildIdealTimed
  simp only [hH, hle, ↓reduceDIte]
  congr 1
  rw [List.map_map]
  rfl

private theorem buildIdealTimed_node_dag {K : Type*} {H : ℕ} (hH : 3 ≤ H) {xs : List K}
    (hle : ¬ xs.length ≤ H) :
    let k := Nat.sqrt xs.length - 1
    (buildIdealTimed H xs).dag =
      ForkJoin.seq (ForkJoin.pfor (fun (_ : Fin k) ↦ .atomic))
        (ForkJoin.par (buildIdealTimed H (xs.take k)).dag
          (ForkJoin.pforList
            ((List.range k).map fun j ↦ (buildIdealTimed H (idealChildSlice xs k j)).dag))) := by
  intro k
  conv_lhs => unfold buildIdealTimed
  simp only [hH, hle, ↓reduceDIte]
  congr 2; congr 1
  rw [List.map_map]
  exact map_attach_eq' (List.range k) fun j ↦ (buildIdealTimed H (idealChildSlice xs k j)).dag

/-- Full specification of `buildIdealTimed`: produces an ideally balanced (and hence valid,
all-live, maintained) IST whose `physKeys` and `liveKeys` equal `xs`. -/
theorem buildIdealTimed_spec {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {xs : List K} (hxs : xs.Pairwise (· < ·)) :
    (buildIdealTimed H xs).val.physKeys = xs ∧
      (buildIdealTimed H xs).val.liveKeys = xs ∧
      IsIdealIST H (buildIdealTimed H xs).val := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases hle : xs.length ≤ H
    · unfold buildIdealTimed
      simp only [hH, hle, ↓reduceDIte]
      have hphys : (IST.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0).physKeys = xs := by
        rw [IST.physKeys_leaf, List.map_map]
        have hcomp : Prod.fst ∘ (fun k : K ↦ (k, true)) = id := rfl
        rw [hcomp, List.map_id]
      have hall : (IST.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0).AllLive :=
        IST.AllLive.leaf fun e he ↦ by
          rcases List.mem_map.mp he with ⟨x, _, rfl⟩; rfl
      have hlive : (IST.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0).liveKeys = xs := by
        rw [IST.liveKeys_eq_physKeys_of_allLive hall, hphys]
      have hpw_leaf : (IST.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0).physKeys.Pairwise
          (· < ·) := by rw [hphys]; exact hxs
      have hv : IsValidIST (IST.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0) :=
        ⟨hpw_leaf, IST.SizeMatches.leaf (by simp [IST.liveSize_eq_length_liveKeys,
          hlive]), IST.NonEmptyRep.leaf⟩
      exact ⟨hphys, hlive, IsIdealIST.leaf hv hall hle rfl rfl⟩
    · have hbr := sqrt_branch_bounds hH hle
      set k := Nat.sqrt xs.length - 1
      have hih_first := ih (xs.take k).length
        (Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1) (pairwise_lt_take hxs k) rfl
      have hih_child : ∀ j, j < k →
          (buildIdealTimed H (idealChildSlice xs k j)).val.physKeys = idealChildSlice xs k j ∧
          (buildIdealTimed H (idealChildSlice xs k j)).val.liveKeys = idealChildSlice xs k j ∧
          IsIdealIST H (buildIdealTimed H (idealChildSlice xs k j)).val := by
        intro j _
        have hpw_sl : (idealChildSlice xs k j).Pairwise (· < ·) := by
          unfold idealChildSlice
          split_ifs
          · exact pairwise_lt_drop (pairwise_lt_take hxs _) _
          · exact pairwise_lt_drop hxs _
        exact ih _ (idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2) hpw_sl rfl
      set first := (buildIdealTimed H (xs.take k)).val
      set rest : List (K × Bool × IST K) :=
        (List.range k).attach.map fun ⟨j, hj⟩ ↦
          have hidx : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle (List.mem_range.mp hj)
          (xs[(j + 1) * k]'hidx, true, (buildIdealTimed H (idealChildSlice xs k j)).val)
      have hval_eq : (buildIdealTimed H xs).val = IST.node first rest xs.length xs.length 0 :=
        buildIdealTimed_node_val hH hle
      rw [hval_eq]
      have hphys : (IST.node first rest xs.length xs.length 0).physKeys = xs := by
        rw [IST.physKeys_node, hih_first.1]
        have hfm : (rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys) =
            (List.range k).flatMap (idealPiece xs k) := by
          simp only [rest, List.flatMap_map]
          refine Eq.trans ?_ (flatMap_attach_eq' (List.range k) (idealPiece xs k))
          refine List.flatMap_congr fun ⟨j, hj⟩ _ ↦ ?_
          have hj' : j < k := List.mem_range.mp hj
          have hidx : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle hj'
          simp only [(hih_child j hj').1, idealPiece, hidx, ↓reduceDIte]
        rw [hfm]
        exact ideal_partition_full xs hbr.2.1 hbr.2.2.2
      have hall : (IST.node first rest xs.length xs.length 0).AllLive := by
        refine IST.AllLive.node hih_first.2.2.allLive ?_ ?_
        · intro e he
          rcases List.mem_map.mp he with ⟨⟨j, hj⟩, _, rfl⟩
          rfl
        · intro e he
          rcases List.mem_map.mp he with ⟨⟨j, hj⟩, _, rfl⟩
          exact (hih_child j (List.mem_range.mp hj)).2.2.allLive
      have hlive : (IST.node first rest xs.length xs.length 0).liveKeys = xs := by
        rw [IST.liveKeys_eq_physKeys_of_allLive hall, hphys]
      have hrest_len : rest.length = k := by simp [rest]
      have hsm : (IST.node first rest xs.length xs.length 0).SizeMatches := by
        refine IST.SizeMatches.node (by simp [IST.liveSize_eq_length_liveKeys,
          hlive]) hih_first.2.2.valid.sizeMatches
          ?_
        intro e he
        rcases List.mem_map.mp he with ⟨⟨j, hj⟩, _, rfl⟩
        exact (hih_child j (List.mem_range.mp hj)).2.2.valid.sizeMatches
      have hne : (IST.node first rest xs.length xs.length 0).NonEmptyRep := by
        refine IST.NonEmptyRep.node (by
            intro hemp
            have : rest.length = 0 := by simp [hemp]
            have := hbr.2.1; omega)
          hih_first.2.2.valid.nonEmptyRep ?_
        intro e he
        rcases List.mem_map.mp he with ⟨⟨j, hj⟩, _, rfl⟩
        exact (hih_child j (List.mem_range.mp hj)).2.2.valid.nonEmptyRep
      have hpw_node : (IST.node first rest xs.length xs.length 0).physKeys.Pairwise (· < ·) := by
        rw [hphys]; exact hxs
      have hv : IsValidIST (IST.node first rest xs.length xs.length 0) := ⟨hpw_node, hsm, hne⟩
      have hget_rest : ∀ (j : ℕ) (hj : j < rest.length),
          (rest[j]'hj).1 = xs[(j + 1) * k]'(ideal_rep_idx_lt hH hle (by omega)) ∧
          (rest[j]'hj).2.2 = (buildIdealTimed H (idealChildSlice xs k j)).val := by
        intro j hj
        simp [rest]
      refine ⟨hphys, hlive, IsIdealIST.node hv hall (by omega) rfl rfl hrest_len
        ?_ ?_ ?_ hih_first.2.2 ?_⟩
      · simp only [first, IST.liveSize_eq_length_liveKeys, hih_first.2.1, List.length_take]
        have := hbr.2.2.1; omega
      · intro j hj
        rw [(hget_rest j (by omega)).2]
        simp only [IST.liveSize_eq_length_liveKeys, (hih_child j (by omega)).2.1]
        rw [idealChildSlice_length_inner xs hbr.2.1 hbr.2.2.2 (by omega)]
        omega
      · intro j hj
        have hidx_xs : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle (by omega)
        refine ⟨by rw [hphys]; exact hidx_xs, ?_⟩
        rw [(hget_rest j hj).1]
        simp only [hphys]
        rfl
      · intro e he
        rcases List.mem_map.mp he with ⟨⟨j, hj⟩, _, rfl⟩
        exact (hih_child j (List.mem_range.mp hj)).2.2

/-- Work bound for `buildIdealTimed`: `O(n)` (`main.tex:822`, Theorem 1). -/
theorem work_buildIdealTimed_le {K : Type*} (H : ℕ) (xs : List K) :
    (buildIdealTimed H xs).dag.work ≤ 20 * xs.length + 2 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases hH : 3 ≤ H
    · by_cases hle : xs.length ≤ H
      · unfold buildIdealTimed
        simp only [hH, hle, ↓reduceDIte]
        have hp := ForkJoin.work_pfor_le (fun (_ : Fin xs.length) ↦ ForkJoin.atomic)
        simp only [ForkJoin.work_atomic, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
        omega
      · have hbr := sqrt_branch_bounds hH hle
        set k := Nat.sqrt xs.length - 1
        rw [buildIdealTimed_node_dag hH hle]
        simp only [ForkJoin.work_seq, ForkJoin.work_par]
        have hcopy := ForkJoin.work_pfor_le (fun (_ : Fin k) ↦ ForkJoin.atomic)
        simp only [ForkJoin.work_atomic, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcopy
        have hfirst := ih (xs.take k).length
          (Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1) (xs.take k) rfl
        have hpfor := ForkJoin.work_pforList_le
          ((List.range k).map fun j ↦ (buildIdealTimed H (idealChildSlice xs k j)).dag)
        have hsum_children :
            (((List.range k).map fun j ↦
              (buildIdealTimed H (idealChildSlice xs k j)).dag).map ForkJoin.work).sum ≤
            20 * ((List.range k).map fun j ↦ (idealChildSlice xs k j).length).sum + 2 * k := by
          have hgen : ∀ (l : List ℕ),
              ((l.map fun j ↦ (buildIdealTimed H (idealChildSlice xs k j)).dag).map
                ForkJoin.work).sum ≤
              20 * (l.map fun j ↦ (idealChildSlice xs k j).length).sum + 2 * l.length := by
            intro l
            induction l with
            | nil => simp
            | cons a tl ihtl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have ha := ih (idealChildSlice xs k a).length
                (idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2) (idealChildSlice xs k a) rfl
              omega
          simpa using hgen (List.range k)
        have hsum_len := sum_idealChildSlice_length xs hbr.2.1 hbr.2.2.2
        simp only [List.length_map, List.length_range] at hpfor
        have hk1 := hbr.2.1
        have htk : (xs.take k).length = k := by
          rw [List.length_take]; exact Nat.min_eq_left (le_of_lt hbr.2.2.1)
        change (ForkJoin.pfor fun (_ : Fin k) ↦ ForkJoin.atomic).work +
            ((buildIdealTimed H (xs.take k)).dag.work +
              (ForkJoin.pforList ((List.range k).map fun j ↦
                (buildIdealTimed H (idealChildSlice xs k j)).dag)).work + 2) ≤
          20 * xs.length + 2
        omega
    · unfold buildIdealTimed
      simp only [hH, ↓reduceDIte]
      have hp := ForkJoin.work_pfor_le (fun (_ : Fin xs.length) ↦ ForkJoin.atomic)
      simp only [ForkJoin.work_atomic, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
      omega

/-- Span bound for `buildIdealTimed` via tree height:
`≤ (height + 1) * (4 * clog₂(n + 2) + 4)`. -/
theorem span_buildIdealTimed_le_height {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {xs : List K} (hxs : xs.Pairwise (· < ·)) :
    (buildIdealTimed H xs).dag.span ≤
      ((buildIdealTimed H xs).val.height + 1) * (4 * Nat.clog 2 (xs.length + 2) + 4) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases hle : xs.length ≤ H
    · unfold buildIdealTimed
      simp only [hH, hle, ↓reduceDIte, IST.height_leaf]
      have hs := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
        (fun (_ : Fin xs.length) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
      have hcl : Nat.clog 2 xs.length ≤ Nat.clog 2 (xs.length + 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega
    · have hbr := sqrt_branch_bounds hH hle
      set k := Nat.sqrt xs.length - 1
      have hval_eq := buildIdealTimed_node_val hH hle
      set ht := (buildIdealTimed H xs).val.height
      set L := 4 * Nat.clog 2 (xs.length + 2) + 4
      have hcopy := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
        (fun (_ : Fin k) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
      have hcl_k : Nat.clog 2 k ≤ Nat.clog 2 (xs.length + 2) :=
        Nat.clog_mono_right 2 (by have := hbr.2.2.1; omega)
      have hf_h : (buildIdealTimed H (xs.take k)).val.height < ht := by
        have hmem : (buildIdealTimed H (xs.take k)).val ∈ (buildIdealTimed H xs).val.children := by
          rw [hval_eq]; simp only [IST.children_node,
            List.mem_cons]; exact Or.inl rfl
        exact IST.height_child_lt hmem
      have hf_sp : (buildIdealTimed H (xs.take k)).dag.span ≤ ht * L := by
        have h1 := ih (xs.take k).length
          (Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1) (pairwise_lt_take hxs k) rfl
        have hcl : Nat.clog 2 ((xs.take k).length + 2) ≤ Nat.clog 2 (xs.length + 2) :=
          Nat.clog_mono_right 2 (by rw [List.length_take]; omega)
        exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
      have hht_pos : 1 ≤ ht := by omega
      have hhtL_pos : 1 ≤ ht * L := Nat.mul_pos hht_pos (by omega)
      have hr_sp_each : ∀ d ∈ ((List.range k).map fun j ↦
          (buildIdealTimed H (idealChildSlice xs k j)).dag), d.span ≤ ht * L := by
        intro d hd
        rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩
        have hpw_sl : (idealChildSlice xs k j).Pairwise (· < ·) := by
          unfold idealChildSlice
          split_ifs
          · exact pairwise_lt_drop (pairwise_lt_take hxs _) _
          · exact pairwise_lt_drop hxs _
        have h1 := ih _ (idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2) hpw_sl rfl
        have hcl : Nat.clog 2 ((idealChildSlice xs k j).length + 2) ≤ Nat.clog 2 (xs.length + 2) :=
          Nat.clog_mono_right 2 (by
            have := idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2 (j := j); omega)
        have hch_h : (buildIdealTimed H (idealChildSlice xs k j)).val.height < ht := by
          have hj' : j < k := List.mem_range.mp hj
          have hidx : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle hj'
          have hmem : (buildIdealTimed H (idealChildSlice xs k j)).val ∈
              (buildIdealTimed H xs).val.children := by
            rw [hval_eq]
            simp only [IST.children_node, List.mem_cons, List.mem_map]
            refine Or.inr ⟨(xs[(j + 1) * k]'hidx, true,
                (buildIdealTimed H (idealChildSlice xs k j)).val), ?_, rfl⟩
            exact ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩
          exact IST.height_child_lt hmem
        exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
      have hpfor := ForkJoin.span_pforList_le_of_forall (B := ht * L) hhtL_pos _ hr_sp_each
      simp only [List.length_map, List.length_range] at hpfor
      rw [buildIdealTimed_node_dag hH hle]
      simp only [ForkJoin.span_seq, ForkJoin.span_par]
      have hpar_le : max (buildIdealTimed H (xs.take k)).dag.span
          (ForkJoin.pforList ((List.range k).map fun j ↦
            (buildIdealTimed H (idealChildSlice xs k j)).dag)).span ≤
          ht * L + 2 * Nat.clog 2 k := by omega
      have hstep_le : (ForkJoin.pfor fun (_ : Fin k) ↦ ForkJoin.atomic).span +
          2 * Nat.clog 2 k + 2 ≤ L := by omega
      nlinarith

/-- `O(log n * log log n)` span bound for `buildIdealTimed` (`main.tex:822`, Theorem 1). -/
theorem span_buildIdealTimed_le {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {xs : List K} (hxs : xs.Pairwise (· < ·)) :
    (buildIdealTimed H xs).dag.span ≤
      (Nat.clog 2 (Nat.clog 2 (xs.length + 2) + 1) + 6) *
        (4 * Nat.clog 2 (xs.length + 2) + 4) := by
  have hsp := buildIdealTimed_spec hH hxs
  have hht := hsp.2.2.height_le hH
  simp only [IST.liveSize_eq_length_liveKeys, hsp.2.1] at hht
  have hspan := span_buildIdealTimed_le_height hH hxs
  exact le_trans hspan (Nat.mul_le_mul_right _ (by omega))

/-! ### Parallel Ideal IST Construction with Lightweight `ID` Index (`main.tex:809-815`) -/

/-- Representative array extracted at spacing `k = ⌊√n⌋ - 1` (`main.tex:778`). -/
private def idealRepList {K : Type*} {H : ℕ} (hH : 3 ≤ H) {xs : List K}
    (hle : ¬ xs.length ≤ H) : List K :=
  let k := Nat.sqrt xs.length - 1
  (List.range k).attach.map fun ⟨j, hj⟩ ↦
    have hidx : (j + 1) * k < xs.length := ideal_rep_idx_lt hH hle (List.mem_range.mp hj)
    xs[(j + 1) * k]'hidx

private theorem idealRepList_length {K : Type*} {H : ℕ} (hH : 3 ≤ H) {xs : List K}
    (hle : ¬ xs.length ≤ H) :
    (idealRepList hH hle).length = Nat.sqrt xs.length - 1 := by
  simp [idealRepList]

/-- Parallel construction of an ideal IST on real keys that ALSO builds the `Θ(√n)` lightweight
`ID` index array at every node via `buildIDTimed` (`main.tex:809-815`). -/
noncomputable def buildIdealWithIDTimed (H : ℕ) (xs : List ℝ) : Timed (IST ℝ) :=
  if hH : 3 ≤ H then
    if hle : xs.length ≤ H then
      let idT := buildIDTimed xs (xs.headD 0) (xs.getLastD 0) (Nat.sqrt xs.length)
      let copyDag := ForkJoin.pfor (fun (_ : Fin xs.length) ↦ .atomic)
      ⟨.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0, .seq copyDag idT.dag⟩
    else
      let n := xs.length
      let r := Nat.sqrt n
      let k := r - 1
      have hbr := sqrt_branch_bounds hH hle
      let copyRepDag := ForkJoin.pfor (fun (_ : Fin k) ↦ .atomic)
      let idT := buildIDTimed (idealRepList hH hle) (xs.headD 0) (xs.getLastD 0) r
      let firstT := buildIdealWithIDTimed H (xs.take k)
      let restTs : List (Timed (ℝ × Bool × IST ℝ)) :=
        (List.range k).attach.map fun ⟨j, hj⟩ ↦
          have hidx : (j + 1) * k < n := ideal_rep_idx_lt hH hle (List.mem_range.mp hj)
          let _ := idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2 (j := j)
          let childT := buildIdealWithIDTimed H (idealChildSlice xs k j)
          ⟨(xs[(j + 1) * k]'hidx, true, childT.val), childT.dag⟩
      let parDag := ForkJoin.par firstT.dag (ForkJoin.pforList (restTs.map Timed.dag))
      ⟨.node firstT.val (restTs.map Timed.val) n n 0,
        .seq copyRepDag (.seq idT.dag parDag)⟩
  else
    ⟨.leaf (xs.map fun k ↦ (k, true)) xs.length xs.length 0,
      ForkJoin.pfor (fun (_ : Fin xs.length) ↦ .atomic)⟩
termination_by xs.length
decreasing_by
  · exact Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1
  · exact idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2

private theorem buildIdealWithIDTimed_node_dag {H : ℕ} (hH : 3 ≤ H) {xs : List ℝ}
    (hle : ¬ xs.length ≤ H) :
    let r := Nat.sqrt xs.length
    let k := r - 1
    (buildIdealWithIDTimed H xs).dag =
      ForkJoin.seq (ForkJoin.pfor (fun (_ : Fin k) ↦ .atomic))
        (ForkJoin.seq (buildIDTimed (idealRepList hH hle) (xs.headD 0) (xs.getLastD 0) r).dag
          (ForkJoin.par (buildIdealWithIDTimed H (xs.take k)).dag
            (ForkJoin.pforList
              ((List.range k).map fun j ↦
                (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag)))) := by
  intro r k
  conv_lhs => unfold buildIdealWithIDTimed
  simp only [hH, hle, ↓reduceDIte]
  congr 1; congr 1; congr 1; congr 1
  rw [List.map_map]
  exact map_attach_eq' (List.range k) fun j ↦
    (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag

/-- `buildIdealWithIDTimed` produces the exact same IST as `buildIdealTimed`. -/
theorem buildIdealWithIDTimed_val (H : ℕ) (xs : List ℝ) :
    (buildIdealWithIDTimed H xs).val = (buildIdealTimed H xs).val := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases hH : 3 ≤ H
    · by_cases hle : xs.length ≤ H
      · unfold buildIdealWithIDTimed buildIdealTimed
        simp only [hH, hle, ↓reduceDIte]
      · have hbr := sqrt_branch_bounds hH hle
        set k := Nat.sqrt xs.length - 1
        conv_lhs => unfold buildIdealWithIDTimed
        conv_rhs => unfold buildIdealTimed
        simp only [hH, hle, ↓reduceDIte]
        congr 1
        · exact ih (xs.take k).length
            (Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1) (xs.take k) rfl
        · simp only [List.map_map]
          refine List.map_congr_left fun ⟨j, hj⟩ _ ↦ ?_
          simp only [Function.comp_apply]
          congr 2
          exact ih _ (idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2) _ rfl
    · unfold buildIdealWithIDTimed buildIdealTimed
      simp only [hH, ↓reduceDIte]

private theorem log_le_two_sqrt_add_one (k : ℕ) :
    Nat.log 2 k ≤ 2 * Nat.sqrt (k - 1) + 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · set u := Nat.sqrt (k - 1)
    have hlt : k - 1 < (u + 1) * (u + 1) := Nat.lt_succ_sqrt (k - 1)
    have hpow : (u + 1) * (u + 1) < 2 ^ (2 * u + 2) := by
      clear hk hlt
      induction u with
      | zero => decide
      | succ u ih =>
        have hstep : 2 ^ (2 * (u + 1) + 2) = 4 * 2 ^ (2 * u + 2) := by
          have : 2 * (u + 1) + 2 = 2 * u + 2 + 2 := by omega
          rw [this, pow_add]; ring
        rw [hstep]
        nlinarith
    have hlt' : k < 2 ^ (2 * u + 2) := by omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hk hlt')

/-- Work bound for `buildIdealWithIDTimed`: EVEN INCLUDING constructing the `Θ(√n)` lightweight
`ID` index at every node via `pfor` + `binarySearch`, total work is still `O(n)`!
Proved via the concave potential `W(n) + 10 * √n ≤ 100 * n + 10`. -/
theorem work_buildIdealWithIDTimed_le (H : ℕ) (xs : List ℝ) :
    (buildIdealWithIDTimed H xs).dag.work + 10 * Nat.sqrt xs.length ≤
      100 * xs.length + 10 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases hH : 3 ≤ H
    · by_cases hle : xs.length ≤ H
      · unfold buildIdealWithIDTimed
        simp only [hH, hle, ↓reduceDIte, ForkJoin.work_seq]
        have hcopy := ForkJoin.work_pfor_le (fun (_ : Fin xs.length) ↦ ForkJoin.atomic)
        simp only [ForkJoin.work_atomic, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcopy
        have hid := work_buildIDTimed_le xs (xs.headD 0) (xs.getLastD 0) (Nat.sqrt xs.length)
        have hlog := log_le_two_sqrt_add_one xs.length
        have hsq_le : Nat.sqrt (xs.length - 1) ≤ Nat.sqrt xs.length :=
          Nat.sqrt_le_sqrt (by omega)
        have hsq_n : Nat.sqrt xs.length * Nat.sqrt xs.length ≤ xs.length := Nat.sqrt_le _
        have hsq_lin : Nat.sqrt xs.length ≤ xs.length := Nat.sqrt_le_self _
        have hprod : (Nat.sqrt xs.length + 1) * (Nat.log 2 xs.length + 4) ≤
            2 * xs.length + 7 * Nat.sqrt xs.length + 5 := by nlinarith
        omega
      · have hbr := sqrt_branch_bounds hH hle
        set r := Nat.sqrt xs.length
        set k := r - 1
        rw [buildIdealWithIDTimed_node_dag hH hle]
        simp only [ForkJoin.work_seq, ForkJoin.work_par]
        have hcopy := ForkJoin.work_pfor_le (fun (_ : Fin k) ↦ ForkJoin.atomic)
        simp only [ForkJoin.work_atomic, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcopy
        have hid := work_buildIDTimed_le (idealRepList hH hle) (xs.headD 0) (xs.getLastD 0) r
        rw [idealRepList_length] at hid
        have hlog := log_le_two_sqrt_add_one k
        have hr2 := hbr.1
        have hk1 := hbr.2.1
        have hid_bound :
            (buildIDTimed (idealRepList hH hle) (xs.headD 0) (xs.getLastD 0) r).dag.work ≤
              2 * (k + 2) * Nat.sqrt (k - 1) + 5 * (k + 2) + 1 := by
          have : r + 1 = k + 2 := by omega
          rw [this] at hid
          nlinarith
        have hfirst := ih (xs.take k).length
          (Nat.lt_of_le_of_lt (List.length_take_le k xs) hbr.2.2.1) (xs.take k) rfl
        have hfirst_sq : Nat.sqrt (k - 1) ≤ Nat.sqrt (xs.take k).length :=
          Nat.sqrt_le_sqrt (by rw [List.length_take]; have := hbr.2.2.1; omega)
        have hpfor := ForkJoin.work_pforList_le
          ((List.range k).map fun j ↦ (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag)
        simp only [List.length_map, List.length_range] at hpfor
        have hchild_size_ge : ∀ j, j < k → k - 1 ≤ (idealChildSlice xs k j).length := by
          intro j hj
          by_cases hj1 : j + 1 < k
          · rw [idealChildSlice_length_inner xs hbr.2.1 hbr.2.2.2 hj1]
          · rw [idealChildSlice_length_last xs hj1]
            have hsq : r * r ≤ xs.length := Nat.sqrt_le xs.length
            have hkr : (k + 1) * (k + 1) ≤ xs.length := by
              have : k + 1 = r := by omega
              rw [this]; exact hsq
            have h2k : k * k + 2 * k + 1 ≤ xs.length := by nlinarith
            omega
        have hsum_children :
            (((List.range k).map fun j ↦
              (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag).map ForkJoin.work).sum +
              10 * k * Nat.sqrt (k - 1) ≤
            100 * ((List.range k).map fun j ↦ (idealChildSlice xs k j).length).sum + 10 * k := by
          have hgen : ∀ (l : List ℕ), (∀ j ∈ l, j < k) →
              ((l.map fun j ↦ (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag).map
                ForkJoin.work).sum + 10 * l.length * Nat.sqrt (k - 1) ≤
              100 * (l.map fun j ↦ (idealChildSlice xs k j).length).sum + 10 * l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ihtl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have ha_lt := hl a List.mem_cons_self
              have ha := ih (idealChildSlice xs k a).length
                (idealChildSlice_length_lt xs hbr.2.1 hbr.2.2.2) (idealChildSlice xs k a) rfl
              have ha_sq : Nat.sqrt (k - 1) ≤ Nat.sqrt (idealChildSlice xs k a).length :=
                Nat.sqrt_le_sqrt (hchild_size_ge a ha_lt)
              have htl := ihtl fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
              have h10a : 10 * Nat.sqrt (k - 1) ≤ 10 * Nat.sqrt (idealChildSlice xs k a).length :=
                Nat.mul_le_mul_left 10 ha_sq
              have hdist : 10 * (tl.length + 1) * Nat.sqrt (k - 1) =
                  10 * Nat.sqrt (k - 1) + 10 * tl.length * Nat.sqrt (k - 1) := by ring
              omega
          simpa using hgen (List.range k) (fun _ h ↦ List.mem_range.mp h)
        have hsum_len := sum_idealChildSlice_length xs hbr.2.1 hbr.2.2.2
        have hsqrt_k : 2 * (k + 2) * Nat.sqrt (k - 1) ≤ 10 * (k + 1) * Nat.sqrt (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hdist_k : 10 * (k + 1) * Nat.sqrt (k - 1) =
            10 * Nat.sqrt (k - 1) + 10 * k * Nat.sqrt (k - 1) := by ring
        have h10first : 10 * Nat.sqrt (k - 1) ≤ 10 * Nat.sqrt (xs.take k).length :=
          Nat.mul_le_mul_left 10 hfirst_sq
        have htk : (xs.take k).length = k := by
          rw [List.length_take]; exact Nat.min_eq_left (le_of_lt hbr.2.2.1)
        change (ForkJoin.pfor fun (_ : Fin k) ↦ ForkJoin.atomic).work +
            ((buildIDTimed (idealRepList hH hle) (xs.headD 0) (xs.getLastD 0) r).dag.work +
              ((buildIdealWithIDTimed H (xs.take k)).dag.work +
                (ForkJoin.pforList ((List.range k).map fun j ↦
                  (buildIdealWithIDTimed H (idealChildSlice xs k j)).dag)).work + 2)) +
            10 * r ≤ 100 * xs.length + 10
        omega
    · unfold buildIdealWithIDTimed
      simp only [hH, ↓reduceDIte]
      have hp := ForkJoin.work_pfor_le (fun (_ : Fin xs.length) ↦ ForkJoin.atomic)
      simp only [ForkJoin.work_atomic, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
      have hsq : Nat.sqrt xs.length ≤ xs.length := Nat.sqrt_le_self _
      omega

/-- `O(log n * log log n)` span bound for `buildIdealWithIDTimed` (including `ID` construction at
every level). -/
theorem span_buildIdealWithIDTimed_le {H : ℕ} (hH : 3 ≤ H) {xs : List ℝ}
    (hxs : xs.Pairwise (· < ·)) :
    (buildIdealWithIDTimed H xs).dag.span ≤
      (Nat.clog 2 (Nat.clog 2 (xs.length + 2) + 1) + 6) *
        (8 * Nat.clog 2 (xs.length + 2) + 8) := by
  have hmain : ∀ m (ys : List ℝ), ys.length = m → ys.Pairwise (· < ·) →
      (buildIdealWithIDTimed H ys).dag.span ≤
        ((buildIdealTimed H ys).val.height + 1) * (8 * Nat.clog 2 (ys.length + 2) + 8) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ys hm hys
      subst hm
      by_cases hle : ys.length ≤ H
      · unfold buildIdealWithIDTimed buildIdealTimed
        simp only [hH, hle, ↓reduceDIte, ForkJoin.span_seq,
          IST.height_leaf]
        have hcopy := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
          (fun (_ : Fin ys.length) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
        have hid := span_buildIDTimed_le ys (ys.headD 0) (ys.getLastD 0) (Nat.sqrt ys.length)
        have hcl1 : Nat.clog 2 ys.length ≤ Nat.clog 2 (ys.length + 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hcl2 : Nat.clog 2 (Nat.sqrt ys.length + 1) ≤ Nat.clog 2 (ys.length + 2) :=
          Nat.clog_mono_right 2 (by have := Nat.sqrt_le_self ys.length; omega)
        have hlog_le : Nat.log 2 ys.length ≤ Nat.clog 2 (ys.length + 2) :=
          le_trans (Nat.log_le_clog 2 _) hcl1
        omega
      · have hbr := sqrt_branch_bounds hH hle
        set r := Nat.sqrt ys.length
        set k := r - 1
        have hval_eq := buildIdealTimed_node_val hH hle
        set ht := (buildIdealTimed H ys).val.height
        set L := 8 * Nat.clog 2 (ys.length + 2) + 8
        have hcopy := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
          (fun (_ : Fin k) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
        have hid := span_buildIDTimed_le (idealRepList hH hle) (ys.headD 0) (ys.getLastD 0) r
        rw [idealRepList_length] at hid
        change (buildIDTimed (idealRepList hH hle) (ys.headD 0) (ys.getLastD 0) r).dag.span ≤
            2 * Nat.clog 2 (r + 1) + Nat.log 2 k + 2 at hid
        have hcl_k : Nat.clog 2 k ≤ Nat.clog 2 (ys.length + 2) :=
          Nat.clog_mono_right 2 (by have := hbr.2.2.1; omega)
        have hcl_r : Nat.clog 2 (r + 1) ≤ Nat.clog 2 (ys.length + 2) :=
          Nat.clog_mono_right 2 (by have := Nat.sqrt_le_self ys.length; omega)
        have hlog_k : Nat.log 2 k ≤ Nat.clog 2 (ys.length + 2) :=
          le_trans (Nat.log_le_clog 2 k) hcl_k
        have hf_h : (buildIdealTimed H (ys.take k)).val.height < ht := by
          have hmem : (buildIdealTimed H (ys.take k)).val ∈
              (buildIdealTimed H ys).val.children := by
            rw [hval_eq]; simp only [IST.children_node,
              List.mem_cons]; exact Or.inl rfl
          exact IST.height_child_lt hmem
        have hf_sp : (buildIdealWithIDTimed H (ys.take k)).dag.span ≤ ht * L := by
          have h1 := ih (ys.take k).length
            (Nat.lt_of_le_of_lt (List.length_take_le k ys) hbr.2.2.1)
            (ys.take k) rfl (pairwise_lt_take hys k)
          have hcl : Nat.clog 2 ((ys.take k).length + 2) ≤ Nat.clog 2 (ys.length + 2) :=
            Nat.clog_mono_right 2 (by rw [List.length_take]; omega)
          exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
        have hht_pos : 1 ≤ ht := by omega
        have hhtL_pos : 1 ≤ ht * L := Nat.mul_pos hht_pos (by omega)
        have hr_sp_each : ∀ d ∈ ((List.range k).map fun j ↦
            (buildIdealWithIDTimed H (idealChildSlice ys k j)).dag), d.span ≤ ht * L := by
          intro d hd
          rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩
          have hpw_sl : (idealChildSlice ys k j).Pairwise (· < ·) := by
            unfold idealChildSlice
            split_ifs
            · exact pairwise_lt_drop (pairwise_lt_take hys _) _
            · exact pairwise_lt_drop hys _
          have h1 := ih (idealChildSlice ys k j).length
            (idealChildSlice_length_lt ys hbr.2.1 hbr.2.2.2) (idealChildSlice ys k j) rfl hpw_sl
          have hcl : Nat.clog 2 ((idealChildSlice ys k j).length + 2) ≤
              Nat.clog 2 (ys.length + 2) :=
            Nat.clog_mono_right 2 (by
              have := idealChildSlice_length_lt ys hbr.2.1 hbr.2.2.2 (j := j); omega)
          have hch_h : (buildIdealTimed H (idealChildSlice ys k j)).val.height < ht := by
            have hj' : j < k := List.mem_range.mp hj
            have hidx : (j + 1) * k < ys.length := ideal_rep_idx_lt hH hle hj'
            have hmem : (buildIdealTimed H (idealChildSlice ys k j)).val ∈
                (buildIdealTimed H ys).val.children := by
              rw [hval_eq]
              simp only [IST.children_node, List.mem_cons, List.mem_map]
              refine Or.inr ⟨(ys[(j + 1) * k]'hidx, true,
                  (buildIdealTimed H (idealChildSlice ys k j)).val), ?_, rfl⟩
              exact ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩
            exact IST.height_child_lt hmem
          exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
        have hpfor := ForkJoin.span_pforList_le_of_forall (B := ht * L) hhtL_pos _ hr_sp_each
        simp only [List.length_map, List.length_range] at hpfor
        rw [buildIdealWithIDTimed_node_dag hH hle]
        simp only [ForkJoin.span_seq, ForkJoin.span_par]
        have hpar_le : max (buildIdealWithIDTimed H (ys.take k)).dag.span
            (ForkJoin.pforList ((List.range k).map fun j ↦
              (buildIdealWithIDTimed H (idealChildSlice ys k j)).dag)).span ≤
            ht * L + 2 * Nat.clog 2 k := by omega
        have hstep_le : (ForkJoin.pfor fun (_ : Fin k) ↦ ForkJoin.atomic).span +
            (buildIDTimed (idealRepList hH hle) (ys.headD 0) (ys.getLastD 0) r).dag.span +
            2 * Nat.clog 2 k + 2 ≤ L := by omega
        nlinarith
  have hsp := buildIdealTimed_spec hH hxs
  have hht := hsp.2.2.height_le hH
  simp only [IST.liveSize_eq_length_liveKeys, hsp.2.1] at hht
  exact le_trans (hmain xs.length xs rfl hxs) (Nat.mul_le_mul_right _ (by omega))

/-! ### Parallel Subtree Rebuilding (Section 7.1, `main.tex:689-703`) -/

/-- Pure parallel subtree rebuilding (`main.tex:822`): `Flatten` followed by `buildIdealTimed`. -/
def rebuildTimed {K : Type*} (H : ℕ) (t : IST K) : Timed (IST K) :=
  (flattenTimed t).bind (buildIdealTimed H)

/-- Rebuilding triggered by `InsertBatched` (`main.tex:696`): `Flatten`, `pmerge`, then
`buildIdealTimed`. -/
def rebuildWithInsertTimed {K : Type*} [LinearOrder K] (H : ℕ) (t : IST K) (keys : List K) :
    Timed (IST K) :=
  (flattenTimed t).bind fun flat ↦ (pmerge flat keys).bind (buildIdealTimed H)

/-- Rebuilding triggered by `RemoveBatched` (`main.tex:698`): `Flatten`, `pdiff`, then
`buildIdealTimed`. -/
def rebuildWithRemoveTimed {K : Type*} [LinearOrder K] (H : ℕ) (t : IST K) (keys : List K) :
    Timed (IST K) :=
  (flattenTimed t).bind fun flat ↦ (pdiff flat keys).bind (buildIdealTimed H)

/-- Correctness, ideal balance, work, and span of `rebuildTimed` (`main.tex:822`, Theorem 1). -/
theorem rebuildTimed_spec {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hv : IsValidIST t) :
    (rebuildTimed H t).val.liveKeys = t.liveKeys ∧
      IsIdealIST H (rebuildTimed H t).val ∧
      (rebuildTimed H t).dag.work ≤ 52 * t.physSize + 8 ∧
      (rebuildTimed H t).dag.span ≤
        (t.height + 1) * (10 * Nat.clog 2 (t.physSize + 2) + 12) +
          (Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) + 6) *
            (4 * Nat.clog 2 (t.physSize + 2) + 4) := by
  unfold rebuildTimed
  simp only [Timed.bind_val, Timed.bind_dag, ForkJoin.work_seq,
    ForkJoin.span_seq, flattenTimed_val]
  have hbi := buildIdealTimed_spec hH hv.pairwise_liveKeys
  have hwf := work_flattenTimed_le hv.nonEmptyRep
  have hwb := work_buildIdealTimed_le H t.liveKeys
  have hsf := span_flattenTimed_le t
  have hsb := span_buildIdealTimed_le hH hv.pairwise_liveKeys
  have hle : t.liveKeys.length ≤ t.physSize := t.liveSize_le_physSize
  have hcl1 : Nat.clog 2 (t.liveKeys.length + 2) ≤ Nat.clog 2 (t.physSize + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hcl2 : Nat.clog 2 (Nat.clog 2 (t.liveKeys.length + 2) + 1) ≤
      Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) := Nat.clog_mono_right 2 (by omega)
  have hmul : (Nat.clog 2 (Nat.clog 2 (t.liveKeys.length + 2) + 1) + 6) *
      (4 * Nat.clog 2 (t.liveKeys.length + 2) + 4) ≤
      (Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) + 6) *
        (4 * Nat.clog 2 (t.physSize + 2) + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨hbi.2.1, hbi.2.2, by omega, by omega⟩

/-- Correctness, ideal balance, work, and span of `rebuildWithInsertTimed` (`main.tex:696`). -/
theorem rebuildWithInsertTimed_spec {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (∀ x, x ∈ (rebuildWithInsertTimed H t keys).val.liveKeys ↔ x ∈ t.liveKeys ∨ x ∈ keys) ∧
      (rebuildWithInsertTimed H t keys).val.liveSet = t.liveSet ∪ keys.toFinset ∧
      IsIdealIST H (rebuildWithInsertTimed H t keys).val ∧
      (rebuildWithInsertTimed H t keys).dag.work ≤ 82 * (t.physSize + keys.length) + 38 ∧
      (rebuildWithInsertTimed H t keys).dag.span ≤
        (t.height + 1) * (10 * Nat.clog 2 (t.physSize + 2) + 12) +
          15 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 +
          (Nat.clog 2 (Nat.clog 2 (t.physSize + keys.length + 2) + 1) + 6) *
            (4 * Nat.clog 2 (t.physSize + keys.length + 2) + 4) := by
  unfold rebuildWithInsertTimed
  simp only [Timed.bind_val, Timed.bind_dag, ForkJoin.work_seq,
    ForkJoin.span_seq, flattenTimed_val]
  have hm := pmerge_spec hv.pairwise_liveKeys hkeys
  have hbi := buildIdealTimed_spec hH hm.1
  have hwf := work_flattenTimed_le hv.nonEmptyRep
  have hwm := work_pmerge_le t.liveKeys keys
  have hwb := work_buildIdealTimed_le H (pmerge t.liveKeys keys).val
  have hsf := span_flattenTimed_le t
  have hsm := span_pmerge_le t.liveKeys keys
  have hsb := span_buildIdealTimed_le hH hm.1
  have hle : t.liveKeys.length ≤ t.physSize := t.liveSize_le_physSize
  have hmlen : (pmerge t.liveKeys keys).val.length ≤ t.liveKeys.length + keys.length := by
    have hnd := nodup_of_pairwise_lt hm.1
    have hsub : (pmerge t.liveKeys keys).val.toFinset ⊆ t.liveKeys.toFinset ∪ keys.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      exact (hm.2 x).mp hx
    calc (pmerge t.liveKeys keys).val.length
        = (pmerge t.liveKeys keys).val.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (t.liveKeys.toFinset ∪ keys.toFinset).card := Finset.card_le_card hsub
      _ ≤ t.liveKeys.toFinset.card + keys.toFinset.card := Finset.card_union_le _ _
      _ ≤ t.liveKeys.length + keys.length :=
          Nat.add_le_add (List.toFinset_card_le t.liveKeys) (List.toFinset_card_le keys)
  have hmem : ∀ x, x ∈ (buildIdealTimed H (pmerge t.liveKeys keys).val).val.liveKeys ↔
      x ∈ t.liveKeys ∨ x ∈ keys := by
    intro x; rw [hbi.2.1]; exact hm.2 x
  have hset : (buildIdealTimed H (pmerge t.liveKeys keys).val).val.liveSet =
      t.liveSet ∪ keys.toFinset := by
    ext x; simp [IST.mem_liveSet, hmem]
  have hcl_m1 : Nat.clog 2 (t.liveKeys.length + keys.length + 2) ≤
      Nat.clog 2 (t.physSize + keys.length + 2) := Nat.clog_mono_right 2 (by omega)
  have hcl_b1 : Nat.clog 2 ((pmerge t.liveKeys keys).val.length + 2) ≤
      Nat.clog 2 (t.physSize + keys.length + 2) := Nat.clog_mono_right 2 (by omega)
  have hcl_b2 : Nat.clog 2 (Nat.clog 2 ((pmerge t.liveKeys keys).val.length + 2) + 1) ≤
      Nat.clog 2 (Nat.clog 2 (t.physSize + keys.length + 2) + 1) := Nat.clog_mono_right 2 (by omega)
  have hm_sp : (pmerge t.liveKeys keys).dag.span ≤
      15 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 :=
    le_trans hsm (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left (by omega) 2))
  have hb_sp : (buildIdealTimed H (pmerge t.liveKeys keys).val).dag.span ≤
      (Nat.clog 2 (Nat.clog 2 (t.physSize + keys.length + 2) + 1) + 6) *
        (4 * Nat.clog 2 (t.physSize + keys.length + 2) + 4) :=
    le_trans hsb (Nat.mul_le_mul (by omega) (by omega))
  exact ⟨hmem, hset, hbi.2.2, by omega, by omega⟩

/-- Correctness, ideal balance, work, and span of `rebuildWithRemoveTimed` (`main.tex:698`). -/
theorem rebuildWithRemoveTimed_spec {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (∀ x, x ∈ (rebuildWithRemoveTimed H t keys).val.liveKeys ↔ x ∈ t.liveKeys ∧ x ∉ keys) ∧
      (rebuildWithRemoveTimed H t keys).val.liveSet = t.liveSet \ keys.toFinset ∧
      IsIdealIST H (rebuildWithRemoveTimed H t keys).val ∧
      (rebuildWithRemoveTimed H t keys).dag.work ≤ 96 * (t.physSize + keys.length) + 55 ∧
      (rebuildWithRemoveTimed H t keys).dag.span ≤
        (t.height + 1) * (10 * Nat.clog 2 (t.physSize + 2) + 12) +
          26 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 5 +
          (Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) + 6) *
            (4 * Nat.clog 2 (t.physSize + 2) + 4) := by
  unfold rebuildWithRemoveTimed
  simp only [Timed.bind_val, Timed.bind_dag, ForkJoin.work_seq,
    ForkJoin.span_seq, flattenTimed_val]
  have hd := pdiff_spec hv.pairwise_liveKeys hkeys
  have hbi := buildIdealTimed_spec hH hd.2
  have hwf := work_flattenTimed_le hv.nonEmptyRep
  have hwd := work_pdiff_le t.liveKeys keys
  have hwb := work_buildIdealTimed_le H (pdiff t.liveKeys keys).val
  have hsf := span_flattenTimed_le t
  have hsd := span_pdiff_le t.liveKeys keys
  have hsb := span_buildIdealTimed_le hH hd.2
  have hle : t.liveKeys.length ≤ t.physSize := t.liveSize_le_physSize
  have hdlen : (pdiff t.liveKeys keys).val.length ≤ t.liveKeys.length := by
    rw [hd.1]
    exact List.length_filter_le _ _
  have hmem : ∀ x, x ∈ (buildIdealTimed H (pdiff t.liveKeys keys).val).val.liveKeys ↔
      x ∈ t.liveKeys ∧ x ∉ keys := by
    intro x; rw [hbi.2.1, hd.1, List.mem_filter]; simp
  have hset : (buildIdealTimed H (pdiff t.liveKeys keys).val).val.liveSet =
      t.liveSet \ keys.toFinset := by
    ext x; simp [IST.mem_liveSet, hmem]
  have hcl_d1 : Nat.clog 2 (t.liveKeys.length + keys.length + 2) ≤
      Nat.clog 2 (t.physSize + keys.length + 2) := Nat.clog_mono_right 2 (by omega)
  have hcl_b1 : Nat.clog 2 ((pdiff t.liveKeys keys).val.length + 2) ≤
      Nat.clog 2 (t.physSize + 2) := Nat.clog_mono_right 2 (by omega)
  have hcl_b2 : Nat.clog 2 (Nat.clog 2 ((pdiff t.liveKeys keys).val.length + 2) + 1) ≤
      Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) := Nat.clog_mono_right 2 (by omega)
  have hd_sp : (pdiff t.liveKeys keys).dag.span ≤
      26 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 5 :=
    le_trans hsd (Nat.add_le_add_right
      (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_left (by omega) 2)) 5)
  have hb_sp : (buildIdealTimed H (pdiff t.liveKeys keys).val).dag.span ≤
      (Nat.clog 2 (Nat.clog 2 (t.physSize + 2) + 1) + 6) *
        (4 * Nat.clog 2 (t.physSize + 2) + 4) :=
    le_trans hsb (Nat.mul_le_mul (by omega) (by omega))
  exact ⟨hmem, hset, hbi.2.2, by omega, by omega⟩

end

end Papers.arxiv_2306_13785
