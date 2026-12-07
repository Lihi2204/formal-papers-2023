module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Qingyi Wang,
   "Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical TSP with Customized Cost
   Matrix", arXiv:2302.02102, https://arxiv.org/abs/2302.02102. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02102.IntraZonePath

import Mathlib.Tactic.Linarith

/-!
# Post-Processing Reversal Rules, Route Validity Check, Fallback Sort, and Full Pipeline

Formalization of Section 3.3 (`lines 240–264`, Equations (4)–(5) and
the sequence validity fallback) together with the end-to-end hierarchical TSP routing pipeline of
Xiaotong Guo, Baichuan Mo, and Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using
Hierarchical TSP with Customized Cost Matrix* (`arXiv:2302.02102`,
`main.tex`).

## Main declarations

* **Post-processing parameters and stop-level aggregates**:
  - `Papers.arxiv_2302_02102.PostProcessParams`,
    `Papers.arxiv_2302_02102.paperDefaultPostParams`
    (`p = 15`, `θ = 1.22`, `η = 3`).
  - `Papers.arxiv_2302_02102.DeliveryInstance.stopVolume`,
    `Papers.arxiv_2302_02102.customerStops`,
    `Papers.arxiv_2302_02102.prefixCount`, `Papers.arxiv_2302_02102.firstSlice`,
    `Papers.arxiv_2302_02102.lastSlice`,
    `Papers.arxiv_2302_02102.avgPlannedServiceTimeFirst`,
    `Papers.arxiv_2302_02102.avgPlannedServiceTimeLast`,
    `Papers.arxiv_2302_02102.totalPackageVolFirst`,
    `Papers.arxiv_2302_02102.totalPackageVolLast`.
* **Customer-stop reversal and guarded Equations (4)–(5)**:
  - `Papers.arxiv_2302_02102.reverseCustomerStops`,
    `Papers.arxiv_2302_02102.customerStops_reverseCustomerStops`,
    `Papers.arxiv_2302_02102.naive_reverse_fails_validity`.
  - `Papers.arxiv_2302_02102.ShouldReverseByServiceTime`,
    `Papers.arxiv_2302_02102.shouldReverseByServiceTime_iff_mul`,
    `Papers.arxiv_2302_02102.not_shouldReverseByServiceTime_reverseCustomerStops`.
  - `Papers.arxiv_2302_02102.ShouldReverseByVolume`,
    `Papers.arxiv_2302_02102.shouldReverseByVolume_iff_mul`,
    `Papers.arxiv_2302_02102.not_shouldReverseByVolume_reverseCustomerStops`.
  - `Papers.arxiv_2302_02102.reverseByServiceTime`,
    `Papers.arxiv_2302_02102.reverseByServiceTime_idempotent`,
    `Papers.arxiv_2302_02102.reverseByVolume`,
    `Papers.arxiv_2302_02102.reverseByVolume_idempotent`,
    `Papers.arxiv_2302_02102.postProcessReversal`,
    `Papers.arxiv_2302_02102.not_shouldReverseByServiceTime_postProcessReversal`,
    `Papers.arxiv_2302_02102.not_shouldReverseByVolume_postProcessReversal`.
* **Sequence validity check and Zone-ID-sorted fallback (`line 263`)**:
  - `Papers.arxiv_2302_02102.IsValidRouteSequence`, `Papers.arxiv_2302_02102.zoneIdCmp`,
    `Papers.arxiv_2302_02102.zoneIdLe`, `Papers.arxiv_2302_02102.zoneSortedFallbackSequence`,
    `Papers.arxiv_2302_02102.isValidRouteSequence_zoneSortedFallbackSequence`,
    `Papers.arxiv_2302_02102.zoneSortedFallbackSequence_contiguous`.
  - `Papers.arxiv_2302_02102.applyPostProcessing`,
    `Papers.arxiv_2302_02102.isValidRouteSequence_applyPostProcessing`,
    `Papers.arxiv_2302_02102.applyPostProcessing_eq_postProcessReversal_of_isValid`.
* **End-to-end Hierarchical TSP pipeline and witnesses**:
  - `Papers.arxiv_2302_02102.hierarchicalTSPPipeline`,
    `Papers.arxiv_2302_02102.hierarchicalTSPPipeline_spec`.
  - `Papers.arxiv_2302_02102.sampleDeliveryInstance_eq4_reversal_witness`,
    `Papers.arxiv_2302_02102.volume_reversal_witness`,
    `Papers.arxiv_2302_02102.multiPackage_volume_reversal_witness`,
    `Papers.arxiv_2302_02102.fallback_sort_witness`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_pipeline_witness`.

## Source correspondence

* `main.tex` (Section 3.3,
  `lines 240–264`):
  - Planned-service-time reversal rule (`lines 249–254`, Eq. 4, `p = 15, θ = 1.22`):
    `Papers.arxiv_2302_02102.ShouldReverseByServiceTime`,
    `Papers.arxiv_2302_02102.reverseByServiceTime`.
  - Package-volume reversal rule on remaining routes (`lines 256–261`, Eq. 5, `η = 3`,
    `depth × width × height`): `Papers.arxiv_2302_02102.DeliveryInstance.stopVolume`,
    `Papers.arxiv_2302_02102.ShouldReverseByVolume`,
    `Papers.arxiv_2302_02102.postProcessReversal`.
  - Sequence validity check and Zone-ID sorting fallback (`line 263`):
    `Papers.arxiv_2302_02102.IsValidRouteSequence`,
    `Papers.arxiv_2302_02102.zoneSortedFallbackSequence`,
    `Papers.arxiv_2302_02102.applyPostProcessing`.

## Formalization Notes

The source equations (4)–(5) share the duplicate LaTeX label `eq_planned_time`, leave rounding of
`p%` of stops unspecified (formalized via ceiling `prefixCount`), and omit explicit denominator
positivity guards `p^+ > 0` / `v^+ > 0`, which are enforced explicitly via `0 < pPlus` and
`0 < vPlus` (`shouldReverseByServiceTime_iff_mul`, `shouldReverseByVolume_iff_mul`).
-/

public section

namespace Papers.arxiv_2302_02102

/-! ### Post-Processing Hyperparameters, Volumes, and Stop Slices -/

section PostProcessMetrics

/-- Hyperparameters `(p, θ, η)` for Section 3.3 post-processing (`lines 249–261`). -/
@[ext]
structure PostProcessParams where
  /-- Percentage `p` (`%`) of first and last customer stops inspected in Eqs. (4)–(5). -/
  p : ℕ
  /-- Service-time reversal threshold `θ` in Eq. (4). -/
  θ : ℝ
  /-- Package-volume reversal threshold `η` in Eq. (5). -/
  η : ℝ

/-- Finalized post-processing parameters from Section 3.3 (`lines 254, 261`): `p = 15`,
`θ = 1.22`, `η = 3`. -/
@[expose]
def paperDefaultPostParams : PostProcessParams :=
  ⟨15, 1.22, 3⟩

namespace DeliveryInstance

/-- Total package volume `∑ (depth × width × height)` across all packages at customer stop
`s`. -/
@[expose]
def stopVolume (I : DeliveryInstance) (s : Fin I.numStops) : ℝ :=
  ((I.packageDims s).map fun d ↦ d.1 * d.2.1 * d.2.2).sum

lemma stopVolume_def (I : DeliveryInstance) (s : Fin I.numStops) :
    I.stopVolume s = ((I.packageDims s).map fun d ↦ d.1 * d.2.1 * d.2.2).sum :=
  rfl

/-- Package volume is nonnegative whenever all package dimensions at every stop are
nonnegative. -/
lemma stopVolume_nonneg (I : DeliveryInstance)
    (hd : ∀ s, ∀ d ∈ I.packageDims s, 0 ≤ d.1 ∧ 0 ≤ d.2.1 ∧ 0 ≤ d.2.2)
    (s : Fin I.numStops) :
    0 ≤ I.stopVolume s :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨d, hdMem, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (mul_nonneg (hd s d hdMem).1 (hd s d hdMem).2.1) (hd s d hdMem).2.2

end DeliveryInstance

/-- Extracts the ordered list of customer stops `s : Fin I.numStops` from a stop sequence
`seq : List (Fin (I.numStops + 1))` by discarding depot `0`. -/
@[expose]
def customerStops (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) :
    List (Fin I.numStops) :=
  seq.filterMap (Fin.cases none some)

lemma customerStops_def (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) :
    customerStops I seq = seq.filterMap (Fin.cases none some) :=
  rfl

@[simp]
lemma customerStops_nil (I : DeliveryInstance) :
    customerStops I [] = [] :=
  rfl

@[simp]
lemma customerStops_cons_zero (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) :
    customerStops I (0 :: seq) = customerStops I seq := by
  rw [customerStops_def I, customerStops_def I, List.filterMap_cons_none rfl]

@[simp]
lemma customerStops_cons_succ (I : DeliveryInstance) (s : Fin I.numStops)
    (seq : List (Fin (I.numStops + 1))) :
    customerStops I (s.succ :: seq) = s :: customerStops I seq := by
  simp [customerStops_def I]

@[simp]
lemma customerStops_reverse (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) :
    customerStops I seq.reverse = (customerStops I seq).reverse := by
  simp [customerStops_def I, List.filterMap_reverse]

/-- Reverses the customer delivery stops while keeping depot `0` anchored at the front whenever the
route starts at `0`. -/
@[expose]
def reverseCustomerStops {n : ℕ} (seq : List (Fin (n + 1))) : List (Fin (n + 1)) :=
  match seq with
  | [] => []
  | 0 :: rest => 0 :: rest.reverse
  | a :: rest => (a :: rest).reverse

@[simp]
lemma reverseCustomerStops_nil {n : ℕ} :
    reverseCustomerStops ([] : List (Fin (n + 1))) = [] :=
  rfl

@[simp]
lemma reverseCustomerStops_zero_cons {n : ℕ} (rest : List (Fin (n + 1))) :
    reverseCustomerStops (0 :: rest) = 0 :: rest.reverse :=
  rfl

lemma reverseCustomerStops_ne_zero_cons {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0)
    (rest : List (Fin (n + 1))) :
    reverseCustomerStops (a :: rest) = (a :: rest).reverse := by
  induction a using Fin.cases with
  | zero => exact False.elim (ha rfl)
  | succ _ => rfl

/-- `reverseCustomerStops` always yields a permutation of `seq`. -/
lemma reverseCustomerStops_perm {n : ℕ} (seq : List (Fin (n + 1))) :
    (reverseCustomerStops seq).Perm seq := by
  cases seq with
  | nil => simp
  | cons a rest =>
    induction a using Fin.cases with
    | zero =>
      rw [reverseCustomerStops_zero_cons]
      exact (List.reverse_perm rest).cons 0
    | succ s =>
      rw [reverseCustomerStops_ne_zero_cons (Fin.succ_ne_zero s) rest]
      exact List.reverse_perm (s.succ :: rest)

/-- When `seq.head? = some 0`, `reverseCustomerStops seq` keeps `head? = some 0`. -/
lemma reverseCustomerStops_head?_zero {n : ℕ} {seq : List (Fin (n + 1))}
    (hhead : seq.head? = some 0) :
    (reverseCustomerStops seq).head? = some 0 := by
  cases seq with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = 0 := by simpa using hhead
    subst ha
    simp

/-- `reverseCustomerStops` is an involution whenever `seq` starts at `0` or contains no leading
`0` at either end (in particular for any route with `head? = some 0`). -/
lemma reverseCustomerStops_reverseCustomerStops_of_head?_zero {n : ℕ}
    {seq : List (Fin (n + 1))} (hhead : seq.head? = some 0) :
    reverseCustomerStops (reverseCustomerStops seq) = seq := by
  cases seq with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = 0 := by simpa using hhead
    subst ha
    simp

/-- Applying `customerStops` after `reverseCustomerStops` always reverses the customer stop list. -/
@[simp]
lemma customerStops_reverseCustomerStops (I : DeliveryInstance)
    (seq : List (Fin (I.numStops + 1))) :
    customerStops I (reverseCustomerStops seq) = (customerStops I seq).reverse := by
  cases seq with
  | nil => simp [customerStops_nil I]
  | cons a rest =>
    induction a using Fin.cases with
    | zero => simp [customerStops_cons_zero I, customerStops_reverse I]
    | succ s =>
      rw [reverseCustomerStops_ne_zero_cons (Fin.succ_ne_zero s) rest, customerStops_reverse I]

/-- Contrast with naive full-list reversal: reversing `(0 :: rest)` directly with `List.reverse`
moves depot `0` away from the head whenever `rest` is nonempty and `0 ∉ rest`. -/
theorem naive_reverse_fails_validity {n : ℕ} {rest : List (Fin (n + 1))} (hne : rest ≠ [])
    (hnot0 : (0 : Fin (n + 1)) ∉ rest) :
    (0 :: rest).reverse.head? ≠ some 0 := by
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (List.cons_ne_nil 0 rest)]
  intro heq
  have hlast : (0 :: rest).getLast (List.cons_ne_nil 0 rest) = 0 := Option.some.inj heq
  rw [List.getLast_cons hne] at hlast
  exact hnot0 (hlast ▸ List.getLast_mem hne)

/-- Number of stops in the first/last `p%` of a length-`n` customer stop sequence: ceiling
`min n ⌈n * p / 100⌉`. Equals `0` when `n = 0`, and lies in `[1, n]` whenever `1 ≤ p` and
`1 ≤ n`. -/
@[expose]
def prefixCount (p n : ℕ) : ℕ :=
  min n ((n * p + 99) / 100)

lemma prefixCount_def (p n : ℕ) :
    prefixCount p n = min n ((n * p + 99) / 100) :=
  rfl

@[simp]
lemma prefixCount_zero_right (p : ℕ) :
    prefixCount p 0 = 0 := by
  simp [prefixCount_def]

lemma prefixCount_le (p n : ℕ) :
    prefixCount p n ≤ n :=
  Nat.min_le_left _ _

lemma prefixCount_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    1 ≤ prefixCount p n := by
  rw [prefixCount_def]
  have h1 : 0 < n * p := Nat.mul_pos hn hp
  have h2 : 1 ≤ (n * p + 99) / 100 := by omega
  exact Nat.le_min.mpr ⟨hn, h2⟩

/-- First `p%` slice of customer stops. -/
@[expose]
def firstSlice {α : Type*} (p : ℕ) (stops : List α) : List α :=
  stops.take (prefixCount p stops.length)

/-- Last `p%` slice of customer stops. -/
@[expose]
def lastSlice {α : Type*} (p : ℕ) (stops : List α) : List α :=
  (stops.reverse.take (prefixCount p stops.length)).reverse

@[simp]
lemma firstSlice_length {α : Type*} (p : ℕ) (stops : List α) :
    (firstSlice p stops).length = prefixCount p stops.length := by
  simp [firstSlice, prefixCount_le]

@[simp]
lemma lastSlice_length {α : Type*} (p : ℕ) (stops : List α) :
    (lastSlice p stops).length = prefixCount p stops.length := by
  simp [lastSlice, prefixCount_le]

@[simp]
lemma firstSlice_reverse {α : Type*} (p : ℕ) (stops : List α) :
    firstSlice p stops.reverse = (lastSlice p stops).reverse := by
  simp [firstSlice, lastSlice]

@[simp]
lemma lastSlice_reverse {α : Type*} (p : ℕ) (stops : List α) :
    lastSlice p stops.reverse = (firstSlice p stops).reverse := by
  simp [firstSlice, lastSlice]

/-- Average planned service time `p^+` over the first `p%` of customer stops `stops`. -/
@[expose]
noncomputable def avgPlannedServiceTimeFirst (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) : ℝ :=
  ((firstSlice p stops).map I.plannedServiceTime).sum / ((firstSlice p stops).length : ℝ)

/-- Average planned service time `p^-` over the last `p%` of customer stops `stops`. -/
@[expose]
noncomputable def avgPlannedServiceTimeLast (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) : ℝ :=
  ((lastSlice p stops).map I.plannedServiceTime).sum / ((lastSlice p stops).length : ℝ)

/-- Total package volume `v^+` over the first `p%` of customer stops `stops`. -/
@[expose]
def totalPackageVolFirst (I : DeliveryInstance) (p : ℕ) (stops : List (Fin I.numStops)) : ℝ :=
  ((firstSlice p stops).map I.stopVolume).sum

/-- Total package volume `v^-` over the last `p%` of customer stops `stops`. -/
@[expose]
def totalPackageVolLast (I : DeliveryInstance) (p : ℕ) (stops : List (Fin I.numStops)) : ℝ :=
  ((lastSlice p stops).map I.stopVolume).sum

private lemma avgPlannedServiceTimeFirst_eq (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    avgPlannedServiceTimeFirst I p stops =
      ((firstSlice p stops).map I.plannedServiceTime).sum / ((firstSlice p stops).length : ℝ) :=
  rfl

private lemma avgPlannedServiceTimeLast_eq (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    avgPlannedServiceTimeLast I p stops =
      ((lastSlice p stops).map I.plannedServiceTime).sum / ((lastSlice p stops).length : ℝ) :=
  rfl

private lemma totalPackageVolFirst_eq (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    totalPackageVolFirst I p stops = ((firstSlice p stops).map I.stopVolume).sum :=
  rfl

private lemma totalPackageVolLast_eq (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    totalPackageVolLast I p stops = ((lastSlice p stops).map I.stopVolume).sum :=
  rfl

@[simp]
lemma avgPlannedServiceTimeFirst_reverse (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    avgPlannedServiceTimeFirst I p stops.reverse = avgPlannedServiceTimeLast I p stops := by
  rw [avgPlannedServiceTimeFirst_eq I, avgPlannedServiceTimeLast_eq I]
  simp [List.map_reverse]

@[simp]
lemma avgPlannedServiceTimeLast_reverse (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    avgPlannedServiceTimeLast I p stops.reverse = avgPlannedServiceTimeFirst I p stops := by
  rw [avgPlannedServiceTimeLast_eq I, avgPlannedServiceTimeFirst_eq I]
  simp [List.map_reverse]

@[simp]
lemma totalPackageVolFirst_reverse (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    totalPackageVolFirst I p stops.reverse = totalPackageVolLast I p stops := by
  rw [totalPackageVolFirst_eq I, totalPackageVolLast_eq I]
  simp [List.map_reverse]

@[simp]
lemma totalPackageVolLast_reverse (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) :
    totalPackageVolLast I p stops.reverse = totalPackageVolFirst I p stops := by
  rw [totalPackageVolLast_eq I, totalPackageVolFirst_eq I]
  simp [List.map_reverse]

lemma avgPlannedServiceTimeFirst_nonneg (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) (hnonneg : ∀ s, 0 ≤ I.plannedServiceTime s) :
    0 ≤ avgPlannedServiceTimeFirst I p stops :=
  div_nonneg (List.sum_nonneg fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hnonneg s) (Nat.cast_nonneg _)

lemma avgPlannedServiceTimeLast_nonneg (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) (hnonneg : ∀ s, 0 ≤ I.plannedServiceTime s) :
    0 ≤ avgPlannedServiceTimeLast I p stops :=
  div_nonneg (List.sum_nonneg fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hnonneg s) (Nat.cast_nonneg _)

lemma totalPackageVolFirst_nonneg (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) (hnonneg : ∀ s, 0 ≤ I.stopVolume s) :
    0 ≤ totalPackageVolFirst I p stops :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hnonneg s

lemma totalPackageVolLast_nonneg (I : DeliveryInstance) (p : ℕ)
    (stops : List (Fin I.numStops)) (hnonneg : ∀ s, 0 ≤ I.stopVolume s) :
    0 ≤ totalPackageVolLast I p stops :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hnonneg s

end PostProcessMetrics

/-! ### Equations (4)–(5) Reversal Rules and Stability -/

section ReversalRules

/-- Guarded Eq. (4) planned-service-time reversal condition (`lines 250–254`):
`0 < p^+` and `p^- / p^+ ≥ θ`. -/
@[expose]
def ShouldReverseByServiceTime (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : Prop :=
  let stops := customerStops I seq
  let pPlus := avgPlannedServiceTimeFirst I params.p stops
  let pMinus := avgPlannedServiceTimeLast I params.p stops
  0 < pPlus ∧ params.θ ≤ pMinus / pPlus

lemma shouldReverseByServiceTime_def (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByServiceTime I params seq =
      (0 < avgPlannedServiceTimeFirst I params.p (customerStops I seq) ∧
        params.θ ≤ avgPlannedServiceTimeLast I params.p (customerStops I seq) /
          avgPlannedServiceTimeFirst I params.p (customerStops I seq)) :=
  rfl

@[simp, grind =]
lemma shouldReverseByServiceTime_iff (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByServiceTime I params seq ↔
      0 < avgPlannedServiceTimeFirst I params.p (customerStops I seq) ∧
        params.θ ≤ avgPlannedServiceTimeLast I params.p (customerStops I seq) /
          avgPlannedServiceTimeFirst I params.p (customerStops I seq) :=
  Iff.of_eq (shouldReverseByServiceTime_def I params seq)

/-- Multiplication characterization of `ShouldReverseByServiceTime`, clearing division under the
explicit positive-denominator guard `0 < p^+`. -/
lemma shouldReverseByServiceTime_iff_mul (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByServiceTime I params seq ↔
      0 < avgPlannedServiceTimeFirst I params.p (customerStops I seq) ∧
        params.θ * avgPlannedServiceTimeFirst I params.p (customerStops I seq) ≤
          avgPlannedServiceTimeLast I params.p (customerStops I seq) := by
  rw [shouldReverseByServiceTime_iff I]
  refine and_congr_right fun hpos ↦ le_div_iff₀ hpos

/-- Guarded Eq. (5) package-volume reversal condition (`lines 256–261`):
`0 < v^+` and `v^- / v^+ ≥ η`. -/
@[expose]
def ShouldReverseByVolume (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : Prop :=
  let stops := customerStops I seq
  let vPlus := totalPackageVolFirst I params.p stops
  let vMinus := totalPackageVolLast I params.p stops
  0 < vPlus ∧ params.η ≤ vMinus / vPlus

lemma shouldReverseByVolume_def (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByVolume I params seq =
      (0 < totalPackageVolFirst I params.p (customerStops I seq) ∧
        params.η ≤ totalPackageVolLast I params.p (customerStops I seq) /
          totalPackageVolFirst I params.p (customerStops I seq)) :=
  rfl

@[simp, grind =]
lemma shouldReverseByVolume_iff (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByVolume I params seq ↔
      0 < totalPackageVolFirst I params.p (customerStops I seq) ∧
        params.η ≤ totalPackageVolLast I params.p (customerStops I seq) /
          totalPackageVolFirst I params.p (customerStops I seq) :=
  Iff.of_eq (shouldReverseByVolume_def I params seq)

/-- Multiplication characterization of `ShouldReverseByVolume`, clearing division under the
explicit positive-denominator guard `0 < v^+`. -/
lemma shouldReverseByVolume_iff_mul (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    ShouldReverseByVolume I params seq ↔
      0 < totalPackageVolFirst I params.p (customerStops I seq) ∧
        params.η * totalPackageVolFirst I params.p (customerStops I seq) ≤
          totalPackageVolLast I params.p (customerStops I seq) := by
  rw [shouldReverseByVolume_iff I]
  refine and_congr_right fun hpos ↦ le_div_iff₀ hpos

private lemma not_reversed_ratio_of_one_lt {θ a b : ℝ} (hθ : 1 < θ)
    (ha : 0 < a) (hmul : θ * a ≤ b) :
    ¬ (0 < b ∧ θ * b ≤ a) := by
  rintro ⟨hb, hrev⟩
  have ha_lt_b : a < b := lt_of_lt_of_le (lt_mul_of_one_lt_left ha hθ) hmul
  have hb_lt_tb : b < θ * b := lt_mul_of_one_lt_left hb hθ
  linarith

/-- Whenever `1 < params.θ`, reversing a route triggered by Eq. (4) disables Eq. (4) on the
reversed route. -/
theorem not_shouldReverseByServiceTime_reverseCustomerStops {I : DeliveryInstance}
    {params : PostProcessParams} (hθ : 1 < params.θ)
    {seq : List (Fin (I.numStops + 1))} (hrev : ShouldReverseByServiceTime I params seq) :
    ¬ ShouldReverseByServiceTime I params (reverseCustomerStops seq) := by
  rw [shouldReverseByServiceTime_iff_mul] at hrev ⊢
  simp only [customerStops_reverseCustomerStops, avgPlannedServiceTimeFirst_reverse,
    avgPlannedServiceTimeLast_reverse]
  exact not_reversed_ratio_of_one_lt hθ hrev.1 hrev.2

/-- Whenever `1 < params.η`, reversing a route triggered by Eq. (5) disables Eq. (5) on the
reversed route. -/
theorem not_shouldReverseByVolume_reverseCustomerStops {I : DeliveryInstance}
    {params : PostProcessParams} (hη : 1 < params.η)
    {seq : List (Fin (I.numStops + 1))} (hrev : ShouldReverseByVolume I params seq) :
    ¬ ShouldReverseByVolume I params (reverseCustomerStops seq) := by
  rw [shouldReverseByVolume_iff_mul] at hrev ⊢
  simp only [customerStops_reverseCustomerStops, totalPackageVolFirst_reverse,
    totalPackageVolLast_reverse]
  exact not_reversed_ratio_of_one_lt hη hrev.1 hrev.2

/-- Stage 1 post-processing reversal operator (Eq. 4, planned service time). -/
@[expose]
noncomputable def reverseByServiceTime (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : List (Fin (I.numStops + 1)) :=
  let _ : Decidable (ShouldReverseByServiceTime I params seq) := Classical.propDecidable _
  if ShouldReverseByServiceTime I params seq then reverseCustomerStops seq else seq

private lemma reverseByServiceTime_eq (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    reverseByServiceTime I params seq =
      (let _ : Decidable (ShouldReverseByServiceTime I params seq) := Classical.propDecidable _
      if ShouldReverseByServiceTime I params seq then reverseCustomerStops seq else seq) :=
  rfl

/-- When Eq. (4) holds, `reverseByServiceTime` returns `reverseCustomerStops seq`. -/
lemma reverseByServiceTime_of_pos (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (h : ShouldReverseByServiceTime I params seq) :
    reverseByServiceTime I params seq = reverseCustomerStops seq := by
  rw [reverseByServiceTime_eq I]
  split_ifs
  rfl

/-- When Eq. (4) fails, `reverseByServiceTime` leaves `seq` unchanged. -/
lemma reverseByServiceTime_of_neg (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (h : ¬ ShouldReverseByServiceTime I params seq) :
    reverseByServiceTime I params seq = seq := by
  rw [reverseByServiceTime_eq I]
  split_ifs
  rfl

/-- Stage 2 post-processing reversal operator (Eq. 5, package volume). -/
@[expose]
noncomputable def reverseByVolume (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : List (Fin (I.numStops + 1)) :=
  let _ : Decidable (ShouldReverseByVolume I params seq) := Classical.propDecidable _
  if ShouldReverseByVolume I params seq then reverseCustomerStops seq else seq

private lemma reverseByVolume_eq (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    reverseByVolume I params seq =
      (let _ : Decidable (ShouldReverseByVolume I params seq) := Classical.propDecidable _
      if ShouldReverseByVolume I params seq then reverseCustomerStops seq else seq) :=
  rfl

/-- When Eq. (5) holds, `reverseByVolume` returns `reverseCustomerStops seq`. -/
lemma reverseByVolume_of_pos (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (h : ShouldReverseByVolume I params seq) :
    reverseByVolume I params seq = reverseCustomerStops seq := by
  rw [reverseByVolume_eq I]
  split_ifs
  rfl

/-- When Eq. (5) fails, `reverseByVolume` leaves `seq` unchanged. -/
lemma reverseByVolume_of_neg (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (h : ¬ ShouldReverseByVolume I params seq) :
    reverseByVolume I params seq = seq := by
  rw [reverseByVolume_eq I]
  split_ifs
  rfl

/-- `reverseByServiceTime` is idempotent whenever `1 < params.θ`. -/
theorem reverseByServiceTime_idempotent {I : DeliveryInstance} {params : PostProcessParams}
    (hθ : 1 < params.θ) (seq : List (Fin (I.numStops + 1))) :
    reverseByServiceTime I params (reverseByServiceTime I params seq) =
      reverseByServiceTime I params seq := by
  classical
  by_cases h : ShouldReverseByServiceTime I params seq
  · have hnot := not_shouldReverseByServiceTime_reverseCustomerStops hθ h
    rw [reverseByServiceTime_of_pos I params h, reverseByServiceTime_of_neg I params hnot]
  · rw [reverseByServiceTime_of_neg I params h, reverseByServiceTime_of_neg I params h]

/-- `reverseByVolume` is idempotent whenever `1 < params.η`. -/
theorem reverseByVolume_idempotent {I : DeliveryInstance} {params : PostProcessParams}
    (hη : 1 < params.η) (seq : List (Fin (I.numStops + 1))) :
    reverseByVolume I params (reverseByVolume I params seq) = reverseByVolume I params seq := by
  classical
  by_cases h : ShouldReverseByVolume I params seq
  · have hnot := not_shouldReverseByVolume_reverseCustomerStops hη h
    rw [reverseByVolume_of_pos I params h, reverseByVolume_of_neg I params hnot]
  · rw [reverseByVolume_of_neg I params h, reverseByVolume_of_neg I params h]

/-- Combined two-stage post-processing reversal rule (`lines 250–261`): first test Eq. (4)
(service time); routes already reversed by Eq. (4) are kept fixed, while remaining routes are
tested by Eq. (5) (package volume). -/
@[expose]
noncomputable def postProcessReversal (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : List (Fin (I.numStops + 1)) :=
  let _ : Decidable (ShouldReverseByServiceTime I params seq) := Classical.propDecidable _
  let _ : Decidable (ShouldReverseByVolume I params seq) := Classical.propDecidable _
  if ShouldReverseByServiceTime I params seq then reverseCustomerStops seq
  else if ShouldReverseByVolume I params seq then reverseCustomerStops seq
  else seq

private lemma postProcessReversal_eq (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    postProcessReversal I params seq =
      (let _ : Decidable (ShouldReverseByServiceTime I params seq) := Classical.propDecidable _
      let _ : Decidable (ShouldReverseByVolume I params seq) := Classical.propDecidable _
      if ShouldReverseByServiceTime I params seq then reverseCustomerStops seq
      else if ShouldReverseByVolume I params seq then reverseCustomerStops seq
      else seq) :=
  rfl

/-- When Eq. (4) triggers, `postProcessReversal` returns `reverseCustomerStops seq`. -/
lemma postProcessReversal_of_serviceTime (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (hs : ShouldReverseByServiceTime I params seq) :
    postProcessReversal I params seq = reverseCustomerStops seq := by
  rw [postProcessReversal_eq I]
  split_ifs
  rfl

/-- When Eq. (4) does not trigger and Eq. (5) triggers, `postProcessReversal` returns
`reverseCustomerStops seq`. -/
lemma postProcessReversal_of_volume (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))}
    (hns : ¬ ShouldReverseByServiceTime I params seq)
    (hv : ShouldReverseByVolume I params seq) :
    postProcessReversal I params seq = reverseCustomerStops seq := by
  rw [postProcessReversal_eq I]
  split_ifs
  rfl

/-- When neither Eq. (4) nor Eq. (5) triggers, `postProcessReversal` leaves `seq` unchanged. -/
lemma postProcessReversal_of_neither (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))}
    (hns : ¬ ShouldReverseByServiceTime I params seq)
    (hnv : ¬ ShouldReverseByVolume I params seq) :
    postProcessReversal I params seq = seq := by
  rw [postProcessReversal_eq I]
  split_ifs
  rfl

/-- `postProcessReversal` always produces a permutation of `seq`. -/
lemma postProcessReversal_perm (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) :
    (postProcessReversal I params seq).Perm seq := by
  classical
  rw [postProcessReversal_eq I]
  split_ifs
  · exact reverseCustomerStops_perm seq
  · exact reverseCustomerStops_perm seq
  · exact List.Perm.refl seq

/-- `postProcessReversal` preserves `head? = some 0`. -/
lemma postProcessReversal_head?_zero (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (hhead : seq.head? = some 0) :
    (postProcessReversal I params seq).head? = some 0 := by
  classical
  rw [postProcessReversal_eq I]
  split_ifs
  · exact reverseCustomerStops_head?_zero hhead
  · exact reverseCustomerStops_head?_zero hhead
  · exact hhead

/-- Every route reversed by Eq. (4) (`ShouldReverseByServiceTime`) satisfies
`¬ ShouldReverseByServiceTime` after `postProcessReversal` whenever `1 < params.θ`. -/
theorem not_shouldReverseByServiceTime_postProcessReversal {I : DeliveryInstance}
    {params : PostProcessParams} (hθ : 1 < params.θ)
    {seq : List (Fin (I.numStops + 1))}
    (hn : ShouldReverseByServiceTime I params seq ∨ ¬ ShouldReverseByVolume I params seq) :
    ¬ ShouldReverseByServiceTime I params (postProcessReversal I params seq) := by
  classical
  rcases hn with hs | hnv
  · rw [postProcessReversal_of_serviceTime I params hs]
    exact not_shouldReverseByServiceTime_reverseCustomerStops hθ hs
  · by_cases hs : ShouldReverseByServiceTime I params seq
    · rw [postProcessReversal_of_serviceTime I params hs]
      exact not_shouldReverseByServiceTime_reverseCustomerStops hθ hs
    · rw [postProcessReversal_of_neither I params hs hnv]
      exact hs

/-- Every route not reversed by Eq. (4) (`¬ ShouldReverseByServiceTime`) satisfies
`¬ ShouldReverseByVolume` after `postProcessReversal` whenever `1 < params.η`. -/
theorem not_shouldReverseByVolume_postProcessReversal {I : DeliveryInstance}
    {params : PostProcessParams} (hη : 1 < params.η)
    {seq : List (Fin (I.numStops + 1))} (hns : ¬ ShouldReverseByServiceTime I params seq) :
    ¬ ShouldReverseByVolume I params (postProcessReversal I params seq) := by
  classical
  by_cases hv : ShouldReverseByVolume I params seq
  · rw [postProcessReversal_of_volume I params hns hv]
    exact not_shouldReverseByVolume_reverseCustomerStops hη hv
  · rw [postProcessReversal_of_neither I params hns hv]
    exact hv

end ReversalRules

/-! ### Sequence Validity Check, Zone-ID Fallback Sort, and End-to-End Pipeline -/

section ValidityAndFallback

/-- Sequence validity predicate (`line 263`): the first stop is the depot `0` (`INIT`) and the
estimated sequence contains the exact same stop IDs (with multiplicity `1`) as the route
`List.finRange (I.numStops + 1)`. -/
@[expose]
def IsValidRouteSequence (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) : Prop :=
  seq.head? = some 0 ∧ seq.Perm (List.finRange (I.numStops + 1))

lemma isValidRouteSequence_def (I : DeliveryInstance) (seq : List (Fin (I.numStops + 1))) :
    IsValidRouteSequence I seq =
      (seq.head? = some 0 ∧ seq.Perm (List.finRange (I.numStops + 1))) :=
  rfl

@[simp, grind =]
lemma isValidRouteSequence_iff (I : DeliveryInstance) {seq : List (Fin (I.numStops + 1))} :
    IsValidRouteSequence I seq ↔ seq.head? = some 0 ∧ seq.Perm (List.finRange (I.numStops + 1)) :=
  Iff.of_eq (isValidRouteSequence_def I seq)

instance instDecidableIsValidRouteSequence (I : DeliveryInstance)
    (seq : List (Fin (I.numStops + 1))) :
    Decidable (IsValidRouteSequence I seq) :=
  decidable_of_iff' _ (isValidRouteSequence_iff I)

/-- `reverseCustomerStops` preserves `IsValidRouteSequence`. -/
lemma isValidRouteSequence_reverseCustomerStops (I : DeliveryInstance)
    {seq : List (Fin (I.numStops + 1))} (hval : IsValidRouteSequence I seq) :
    IsValidRouteSequence I (reverseCustomerStops seq) :=
  ⟨reverseCustomerStops_head?_zero hval.1, (reverseCustomerStops_perm seq).trans hval.2⟩

/-- `postProcessReversal` preserves `IsValidRouteSequence`. -/
lemma isValidRouteSequence_postProcessReversal (I : DeliveryInstance) (params : PostProcessParams)
    {seq : List (Fin (I.numStops + 1))} (hval : IsValidRouteSequence I seq) :
    IsValidRouteSequence I (postProcessReversal I params seq) :=
  ⟨postProcessReversal_head?_zero I params hval.1,
    (postProcessReversal_perm I params seq).trans hval.2⟩

/-- Total computable lexicographic `Ordering` on `ZoneId`, comparing `major.area`, `major.index`,
`inner.num`, and `inner.letter`. -/
@[expose]
def zoneIdCmp (z₁ z₂ : ZoneId) : Ordering :=
  (compare z₁.major.area z₂.major.area).then
    ((compare z₁.major.index z₂.major.index).then
      ((compare z₁.inner.num z₂.inner.num).then
        (compare z₁.inner.letter z₂.inner.letter)))

/-- Computable total preorder relation on `ZoneId` induced by `zoneIdCmp`. -/
@[expose]
def zoneIdLe (z₁ z₂ : ZoneId) : Bool :=
  (zoneIdCmp z₁ z₂).isLE

private lemma then_eq_eq_iff (o₁ o₂ : Ordering) :
    o₁.then o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
  cases o₁ <;> cases o₂ <;> simp

private lemma then_swap {α β : Type*} (c₁ : α → α → Ordering) (c₂ : β → β → Ordering)
    (h₁ : ∀ x y, c₁ x y = (c₁ y x).swap) (h₂ : ∀ x y, c₂ x y = (c₂ y x).swap)
    (x₁ x₂ : α) (y₁ y₂ : β) :
    (c₁ x₁ x₂).then (c₂ y₁ y₂) = ((c₁ x₂ x₁).then (c₂ y₂ y₁)).swap := by
  rw [h₁ x₁ x₂, h₂ y₁ y₂]
  cases c₁ x₂ x₁ <;> cases c₂ y₂ y₁ <;> rfl

private lemma transCmp_pullback_then {γ α β : Type*} (f : γ → α) (g : γ → β)
    (c₁ : α → α → Ordering) (c₂ : β → β → Ordering)
    [Std.TransCmp c₁] [Std.LawfulEqCmp c₁] [Std.TransCmp c₂] :
    Std.TransCmp (fun x y ↦ (c₁ (f x) (f y)).then (c₂ (g x) (g y))) where
  eq_swap {x y} := then_swap c₁ c₂ (fun _ _ ↦ Std.OrientedCmp.eq_swap)
    (fun _ _ ↦ Std.OrientedCmp.eq_swap) (f x) (f y) (g x) (g y)
  isLE_trans {x y z} hxy hyz := by
    cases h1 : c₁ (f x) (f y) <;> cases h2 : c₁ (f y) (f z)
    · have h1le : (c₁ (f x) (f y)).isLE = true := by simp [h1]
      have h2le : (c₁ (f y) (f z)).isLE = true := by simp [h2]
      have hne : c₁ (f x) (f z) ≠ .gt :=
        Ordering.isLE_iff_ne_gt.mp (Std.TransCmp.isLE_trans h1le h2le)
      cases h3 : c₁ (f x) (f z) with
      | lt => simp
      | eq =>
        exfalso
        have hxz : f x = f z := Std.LawfulEqCmp.eq_of_compare h3
        rw [← hxz] at h2
        have hsw := Std.OrientedCmp.eq_swap (cmp := c₁) (a := f x) (b := f y)
        rw [h1, h2] at hsw
        cases hsw
      | gt => exact False.elim (hne h3)
    · have hyz_eq : f y = f z := Std.LawfulEqCmp.eq_of_compare h2
      simp [← hyz_eq, h1]
    · simp [h2] at hyz
    · have hxy_eq : f x = f y := Std.LawfulEqCmp.eq_of_compare h1
      simp [hxy_eq, h2]
    · have hxy_eq : f x = f y := Std.LawfulEqCmp.eq_of_compare h1
      have hyz_eq : f y = f z := Std.LawfulEqCmp.eq_of_compare h2
      simp only [h1, h2, Ordering.eq_then] at hxy hyz
      rw [hxy_eq, hyz_eq, Std.ReflCmp.compare_self (cmp := c₁), Ordering.eq_then]
      exact Std.TransCmp.isLE_trans (cmp := c₂) hxy hyz
    · simp [h2] at hyz
    · simp [h1] at hxy
    · simp [h1] at hxy
    · simp [h1] at hxy

private lemma lawfulEqCmp_pair {α β : Type*} (c₁ : α → α → Ordering) (c₂ : β → β → Ordering)
    [Std.LawfulEqCmp c₁] [Std.LawfulEqCmp c₂] :
    Std.LawfulEqCmp (fun p q : α × β ↦ (c₁ p.1 q.1).then (c₂ p.2 q.2)) where
  compare_self {p} := by
    simp [Std.ReflCmp.compare_self (cmp := c₁), Std.ReflCmp.compare_self (cmp := c₂)]
  eq_of_compare {p q} h := by
    cases h1 : c₁ p.1 q.1 <;> simp only [h1] at h
    · cases h
    · exact Prod.ext (Std.LawfulEqCmp.eq_of_compare h1) (Std.LawfulEqCmp.eq_of_compare h)
    · cases h

private lemma isTrans_zoneIdCmp : Std.TransCmp zoneIdCmp := by
  let c2 : (ℤ × Char) → (ℤ × Char) → Ordering :=
    fun p q ↦ (compare p.1 q.1).then (compare p.2 q.2)
  have _ : Std.TransCmp c2 := transCmp_pullback_then Prod.fst Prod.snd compare compare
  have _ : Std.LawfulEqCmp c2 := lawfulEqCmp_pair compare compare
  let c3 : (ℤ × ℤ × Char) → (ℤ × ℤ × Char) → Ordering :=
    fun p q ↦ (compare p.1 q.1).then (c2 p.2 q.2)
  have _ : Std.TransCmp c3 := transCmp_pullback_then Prod.fst Prod.snd compare c2
  exact transCmp_pullback_then (fun z : ZoneId ↦ z.major.area)
    (fun z : ZoneId ↦ (z.major.index, z.inner.num, z.inner.letter)) compare c3

private lemma zoneIdCmp_eq_iff {z₁ z₂ : ZoneId} : zoneIdCmp z₁ z₂ = .eq ↔ z₁ = z₂ := by
  unfold zoneIdCmp
  rw [then_eq_eq_iff, then_eq_eq_iff, then_eq_eq_iff]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  constructor
  · rintro ⟨ha, hi, hn, hl⟩
    exact ZoneId.ext (MajorZone.ext ha hi) (InnerZone.ext hn hl)
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

lemma zoneIdLe_refl (z : ZoneId) : zoneIdLe z z = true := by
  have : zoneIdCmp z z = .eq := zoneIdCmp_eq_iff.mpr rfl
  simp [zoneIdLe, this]

lemma zoneIdLe_trans {z₁ z₂ z₃ : ZoneId} (h₁₂ : zoneIdLe z₁ z₂ = true)
    (h₂₃ : zoneIdLe z₂ z₃ = true) : zoneIdLe z₁ z₃ = true :=
  @Std.TransCmp.isLE_trans ZoneId zoneIdCmp isTrans_zoneIdCmp z₁ z₂ z₃ h₁₂ h₂₃

lemma zoneIdLe_total (z₁ z₂ : ZoneId) : (zoneIdLe z₁ z₂ || zoneIdLe z₂ z₁) = true := by
  have hsw : zoneIdCmp z₁ z₂ = (zoneIdCmp z₂ z₁).swap := isTrans_zoneIdCmp.eq_swap
  unfold zoneIdLe
  cases h : zoneIdCmp z₂ z₁ <;> simp [hsw, h]

lemma zoneIdLe_antisymm {z₁ z₂ : ZoneId} (h₁₂ : zoneIdLe z₁ z₂ = true)
    (h₂₁ : zoneIdLe z₂ z₁ = true) : z₁ = z₂ := by
  have hsw : zoneIdCmp z₁ z₂ = (zoneIdCmp z₂ z₁).swap := isTrans_zoneIdCmp.eq_swap
  unfold zoneIdLe at h₁₂ h₂₁
  cases h : zoneIdCmp z₂ z₁
  · simp [hsw, h] at h₁₂
  · exact (zoneIdCmp_eq_iff.mp h).symm
  · simp [h] at h₂₁

/-- Fallback sequence obtained by sorting all customer stops `List.finRange I.numStops` by their
`ZoneId` (with depot `0` placed first, `line 263`). -/
@[expose]
def zoneSortedFallbackSequence (I : DeliveryInstance) : List (Fin (I.numStops + 1)) :=
  let sortedStops := (List.finRange I.numStops).mergeSort fun s₁ s₂ ↦
    zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂))
  0 :: sortedStops.map Fin.succ

@[simp]
lemma zoneSortedFallbackSequence_head? (I : DeliveryInstance) :
    (zoneSortedFallbackSequence I).head? = some 0 :=
  rfl

/-- `zoneSortedFallbackSequence I` is always a permutation of `List.finRange (I.numStops + 1)`. -/
theorem zoneSortedFallbackSequence_perm (I : DeliveryInstance) :
    (zoneSortedFallbackSequence I).Perm (List.finRange (I.numStops + 1)) := by
  rw [zoneSortedFallbackSequence]
  have hperm_stops : ((List.finRange I.numStops).mergeSort fun s₁ s₂ ↦
      zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂))).Perm
      (List.finRange I.numStops) :=
    List.mergeSort_perm _ _
  have hmap := (hperm_stops.map Fin.succ).cons 0
  have hfin : (0 :: (List.finRange I.numStops).map Fin.succ) = List.finRange (I.numStops + 1) :=
    List.finRange_succ.symm
  exact hfin ▸ hmap

/-- `zoneSortedFallbackSequence I` always satisfies `IsValidRouteSequence I`. -/
theorem isValidRouteSequence_zoneSortedFallbackSequence (I : DeliveryInstance) :
    IsValidRouteSequence I (zoneSortedFallbackSequence I) :=
  ⟨zoneSortedFallbackSequence_head? I, zoneSortedFallbackSequence_perm I⟩

/-- Customer stops in `zoneSortedFallbackSequence I` are sorted monotonically by `ZoneId`, so
identical-`ZoneId` stops form contiguous intervals (`line 263`). -/
theorem zoneSortedFallbackSequence_contiguous (I : DeliveryInstance) :
    let stops := customerStops I (zoneSortedFallbackSequence I)
    stops.Pairwise (fun s₁ s₂ ↦ zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂)) =
      true) ∧
      ∀ (i k j : ℕ) (hi : i < stops.length) (hk : k < stops.length) (hj : j < stops.length),
        i ≤ k → k ≤ j →
        I.zoneId (I.stopZone (stops[i]'hi)) = I.zoneId (I.stopZone (stops[j]'hj)) →
        I.zoneId (I.stopZone (stops[k]'hk)) = I.zoneId (I.stopZone (stops[i]'hi)) := by
  have hcust : customerStops I (zoneSortedFallbackSequence I) =
      (List.finRange I.numStops).mergeSort fun s₁ s₂ ↦
        zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂)) := by
    rw [zoneSortedFallbackSequence, customerStops_cons_zero]
    simp only [customerStops_def, List.filterMap_map]
    have hcomp : (Fin.cases none (some : Fin I.numStops → Option (Fin I.numStops)) ∘ Fin.succ) =
        some := by
      funext s
      rfl
    rw [hcomp, List.filterMap_some]
  rw [hcust]
  have hpair : ((List.finRange I.numStops).mergeSort fun s₁ s₂ ↦
      zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂))).Pairwise
      (fun s₁ s₂ ↦ zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂)) = true) :=
    List.pairwise_mergeSort
      (le := fun s₁ s₂ ↦ zoneIdLe (I.zoneId (I.stopZone s₁)) (I.zoneId (I.stopZone s₂)))
      (fun _ _ _ hab hbc ↦ zoneIdLe_trans hab hbc)
      (fun _ _ ↦ zoneIdLe_total _ _)
      (List.finRange I.numStops)
  refine ⟨hpair, fun i k j hi hk hj hik hkj heq ↦ ?_⟩
  have hpw := List.pairwise_iff_getElem.mp hpair
  rcases Nat.eq_or_lt_of_le hik with rfl | hik_lt
  · rfl
  · rcases Nat.eq_or_lt_of_le hkj with rfl | hkj_lt
    · exact heq.symm
    · have h1 := hpw i k hi hk hik_lt
      have h2 := hpw k j hk hj hkj_lt
      rw [heq] at h1
      exact (zoneIdLe_antisymm h2 h1).trans heq.symm

/-- Full Section 3.3 post-processing (`lines 249–263`): applies the two-stage reversal rule
(`postProcessReversal`), checks route validity (`IsValidRouteSequence`), and falls back to
`zoneSortedFallbackSequence` whenever either validity criterion fails. -/
@[expose]
noncomputable def applyPostProcessing (I : DeliveryInstance) (params : PostProcessParams)
    (seq : List (Fin (I.numStops + 1))) : List (Fin (I.numStops + 1)) :=
  let seq' := postProcessReversal I params seq
  if IsValidRouteSequence I seq' then seq' else zoneSortedFallbackSequence I

/-- `applyPostProcessing` unconditionally returns a valid route sequence (`head? = some 0` and
permutation of `List.finRange (I.numStops + 1)`). -/
theorem isValidRouteSequence_applyPostProcessing (I : DeliveryInstance)
    (params : PostProcessParams) (seq : List (Fin (I.numStops + 1))) :
    IsValidRouteSequence I (applyPostProcessing I params seq) := by
  dsimp only [applyPostProcessing]
  split_ifs with h
  · exact h
  · exact isValidRouteSequence_zoneSortedFallbackSequence I

/-- When the input route `seq` already satisfies `IsValidRouteSequence I`, `applyPostProcessing`
avoids the fallback and returns `postProcessReversal I params seq`. -/
theorem applyPostProcessing_eq_postProcessReversal_of_isValid (I : DeliveryInstance)
    (params : PostProcessParams) {seq : List (Fin (I.numStops + 1))}
    (hval : IsValidRouteSequence I seq) :
    applyPostProcessing I params seq = postProcessReversal I params seq := by
  dsimp only [applyPostProcessing]
  split_ifs with h
  · rfl
  · exact absurd (isValidRouteSequence_postProcessReversal I params hval) h

/-- When `postProcessReversal I params seq` fails `IsValidRouteSequence I`, `applyPostProcessing`
returns `zoneSortedFallbackSequence I`. -/
theorem applyPostProcessing_eq_fallback_of_not_isValid (I : DeliveryInstance)
    (params : PostProcessParams) {seq : List (Fin (I.numStops + 1))}
    (hnot : ¬ IsValidRouteSequence I (postProcessReversal I params seq)) :
    applyPostProcessing I params seq = zoneSortedFallbackSequence I := by
  rw [show applyPostProcessing I params seq =
      if IsValidRouteSequence I (postProcessReversal I params seq) then
        postProcessReversal I params seq
      else zoneSortedFallbackSequence I from rfl]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- **End-to-End Hierarchical TSP Prediction Pipeline**: solves the customized zone-level Tour-TSP
(`optimalZoneSequence`), solves intra-zone Path-TSPs via Algorithm 1 (`completeStopSequence`), and
applies Section 3.3 post-processing (`applyPostProcessing`). -/
noncomputable def hierarchicalTSPPipeline (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (zParams : ZoneHeuristicParams) (k : ℕ) (pParams : PostProcessParams) :
    List (Fin (I.numStops + 1)) :=
  applyPostProcessing I pParams (hierarchicalRouteStops I hpos zParams k)

/-- **End-to-End Pipeline Specification**: for every route with `1 ≤ I.numZones` and nonempty zones,
`hierarchicalTSPPipeline` equals `postProcessReversal` on `hierarchicalRouteStops` (never triggering
the fallback), starts at depot `0`, visits every stop exactly once, and visits zones in either
`optimalZoneSequence` or its reversal `(optimalZoneSequence).reverse`. -/
theorem hierarchicalTSPPipeline_spec (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (hne : I.IsNonemptyZones) (zParams : ZoneHeuristicParams) (k : ℕ)
    (pParams : PostProcessParams) :
    let finalSeq := hierarchicalTSPPipeline I hpos zParams k pParams
    let tspSeq := hierarchicalRouteStops I hpos zParams k
    let zoneSeq := optimalZoneSequence I hpos zParams
    finalSeq = postProcessReversal I pParams tspSeq ∧
      IsValidRouteSequence I finalSeq ∧
      (finalSeq = tspSeq ∨ finalSeq = reverseCustomerStops tspSeq) ∧
      (firstAppearanceZones (stopZoneSeq I tspSeq) = zoneSeq) := by
  intro finalSeq tspSeq zoneSeq
  have htsp := hierarchicalRouteStops_spec I hpos hne zParams k
  have hval_tsp : IsValidRouteSequence I tspSeq := ⟨htsp.1, htsp.2.1⟩
  have hno_fb : finalSeq = postProcessReversal I pParams tspSeq :=
    applyPostProcessing_eq_postProcessReversal_of_isValid I pParams hval_tsp
  have hval_final : IsValidRouteSequence I finalSeq :=
    hno_fb ▸ isValidRouteSequence_postProcessReversal I pParams hval_tsp
  have hcases : finalSeq = tspSeq ∨ finalSeq = reverseCustomerStops tspSeq := by
    rw [hno_fb]
    classical
    unfold postProcessReversal
    split_ifs
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨hno_fb, hval_final, hcases, htsp.2.2⟩

end ValidityAndFallback

/-! ### Concrete Non-Vacuity and Scenario Witnesses -/

section Witnesses

private lemma customerStops_fin7_asc :
    customerStops sampleDeliveryInstance [0, 1, 2, 3, 4, 5, 6] =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
       ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by
  decide

private lemma plannedServiceTime_sample_eq (s : Fin sampleDeliveryInstance.numStops) :
    sampleDeliveryInstance.plannedServiceTime s = (s.1 : ℝ) * 15 + 30 :=
  rfl

private lemma stopVolume_sample_eq (s : Fin sampleDeliveryInstance.numStops) :
    sampleDeliveryInstance.stopVolume s = (10 + (s.1 : ℝ)) * 8 * 6 := by
  simp [DeliveryInstance.stopVolume, sampleDeliveryInstance_packageDims_eq]

private lemma not_shouldReverse_sample_rev_init :
    let badSeq : List (Fin (sampleDeliveryInstance.numStops + 1)) :=
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin (sampleDeliveryInstance.numStops + 1))).reverse
    ¬ ShouldReverseByServiceTime sampleDeliveryInstance paperDefaultPostParams badSeq ∧
      ¬ ShouldReverseByVolume sampleDeliveryInstance paperDefaultPostParams badSeq := by
  intro badSeq
  let s0 : Fin sampleDeliveryInstance.numStops := ⟨0, by decide⟩
  let s1 : Fin sampleDeliveryInstance.numStops := ⟨1, by decide⟩
  let s2 : Fin sampleDeliveryInstance.numStops := ⟨2, by decide⟩
  let s3 : Fin sampleDeliveryInstance.numStops := ⟨3, by decide⟩
  let s4 : Fin sampleDeliveryInstance.numStops := ⟨4, by decide⟩
  let s5 : Fin sampleDeliveryInstance.numStops := ⟨5, by decide⟩
  have hcust : customerStops sampleDeliveryInstance badSeq = [s5, s4, s3, s2, s1, s0] := by
    decide
  have hfirst : firstSlice paperDefaultPostParams.p [s5, s4, s3, s2, s1, s0] = [s5] := by decide
  have hlast : lastSlice paperDefaultPostParams.p [s5, s4, s3, s2, s1, s0] = [s0] := by decide
  have hp_plus : avgPlannedServiceTimeFirst sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance badSeq) = 105 := by
    rw [hcust, avgPlannedServiceTimeFirst, hfirst]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Nat.cast_one, div_one, plannedServiceTime_sample_eq s5]
    norm_num
  have hp_minus : avgPlannedServiceTimeLast sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance badSeq) = 30 := by
    rw [hcust, avgPlannedServiceTimeLast, hlast]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Nat.cast_one, div_one, plannedServiceTime_sample_eq s0]
    norm_num
  have hv_plus : totalPackageVolFirst sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance badSeq) = 720 := by
    rw [hcust, totalPackageVolFirst, hfirst]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stopVolume_sample_eq s5]
    norm_num
  have hv_minus : totalPackageVolLast sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance badSeq) = 480 := by
    rw [hcust, totalPackageVolLast, hlast]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stopVolume_sample_eq s0]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [shouldReverseByServiceTime_iff_mul, hp_plus, hp_minus]
    norm_num [paperDefaultPostParams]
  · rw [shouldReverseByVolume_iff_mul, hv_plus, hv_minus]
    norm_num [paperDefaultPostParams]

/-- Concrete Eq. (4) planned-service-time reversal witness on `sampleDeliveryInstance`:
along `[0, 1, 2, 3, 4, 5, 6]`, `p = 15%` inspects `1` stop at each end (`p^+ = 30`, `p^- = 105`,
ratio `7 / 2 ≥ 1.22`), triggering reversal to `[0, 6, 5, 4, 3, 2, 1]`, which preserves `head? = 0`,
passes validity, and satisfies `¬ ShouldReverseByServiceTime` and `¬ ShouldReverseByVolume`. -/
theorem sampleDeliveryInstance_eq4_reversal_witness :
    let seq : List (Fin (sampleDeliveryInstance.numStops + 1)) := [0, 1, 2, 3, 4, 5, 6]
    let outSeq := applyPostProcessing sampleDeliveryInstance paperDefaultPostParams seq
    ShouldReverseByServiceTime sampleDeliveryInstance paperDefaultPostParams seq ∧
      outSeq = [0, 6, 5, 4, 3, 2, 1] ∧
      IsValidRouteSequence sampleDeliveryInstance outSeq ∧
      ¬ ShouldReverseByServiceTime sampleDeliveryInstance paperDefaultPostParams outSeq ∧
      ¬ ShouldReverseByVolume sampleDeliveryInstance paperDefaultPostParams outSeq := by
  intro seq outSeq
  let s0 : Fin sampleDeliveryInstance.numStops := ⟨0, by decide⟩
  let s1 : Fin sampleDeliveryInstance.numStops := ⟨1, by decide⟩
  let s2 : Fin sampleDeliveryInstance.numStops := ⟨2, by decide⟩
  let s3 : Fin sampleDeliveryInstance.numStops := ⟨3, by decide⟩
  let s4 : Fin sampleDeliveryInstance.numStops := ⟨4, by decide⟩
  let s5 : Fin sampleDeliveryInstance.numStops := ⟨5, by decide⟩
  have hcust : customerStops sampleDeliveryInstance seq = [s0, s1, s2, s3, s4, s5] :=
    customerStops_fin7_asc
  have hfirst_fwd : firstSlice paperDefaultPostParams.p [s0, s1, s2, s3, s4, s5] = [s0] := by
    decide
  have hlast_fwd : lastSlice paperDefaultPostParams.p [s0, s1, s2, s3, s4, s5] = [s5] := by
    decide
  have hp_plus : avgPlannedServiceTimeFirst sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance seq) = 30 := by
    rw [hcust, avgPlannedServiceTimeFirst, hfirst_fwd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Nat.cast_one, div_one, plannedServiceTime_sample_eq s0]
    norm_num
  have hp_minus : avgPlannedServiceTimeLast sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance seq) = 105 := by
    rw [hcust, avgPlannedServiceTimeLast, hlast_fwd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, Nat.cast_one, div_one, plannedServiceTime_sample_eq s5]
    norm_num
  have htrig : ShouldReverseByServiceTime sampleDeliveryInstance paperDefaultPostParams seq := by
    rw [shouldReverseByServiceTime_iff_mul, hp_plus, hp_minus]
    norm_num [paperDefaultPostParams]
  have hnot_rev := not_shouldReverseByServiceTime_reverseCustomerStops
    (by norm_num [paperDefaultPostParams] : 1 < paperDefaultPostParams.θ) htrig
  have hrev_eq : reverseCustomerStops seq = [0, 6, 5, 4, 3, 2, 1] := by decide
  have hval_seq : IsValidRouteSequence sampleDeliveryInstance seq :=
    ⟨rfl, by decide⟩
  have hout : outSeq = [0, 6, 5, 4, 3, 2, 1] := by
    dsimp only [outSeq]
    rw [applyPostProcessing_eq_postProcessReversal_of_isValid _ _ hval_seq,
      postProcessReversal_of_serviceTime _ _ htrig, hrev_eq]
  have hcust_rev : customerStops sampleDeliveryInstance [0, 6, 5, 4, 3, 2, 1] =
      [s5, s4, s3, s2, s1, s0] := by decide
  have hfirst_rev : firstSlice paperDefaultPostParams.p [s5, s4, s3, s2, s1, s0] = [s5] := by
    decide
  have hlast_rev : lastSlice paperDefaultPostParams.p [s5, s4, s3, s2, s1, s0] = [s0] := by
    decide
  have hv_plus : totalPackageVolFirst sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance [0, 6, 5, 4, 3, 2, 1]) = 720 := by
    rw [hcust_rev, totalPackageVolFirst, hfirst_rev]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stopVolume_sample_eq s5]
    norm_num
  have hv_minus : totalPackageVolLast sampleDeliveryInstance paperDefaultPostParams.p
      (customerStops sampleDeliveryInstance [0, 6, 5, 4, 3, 2, 1]) = 480 := by
    rw [hcust_rev, totalPackageVolLast, hlast_rev]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stopVolume_sample_eq s0]
    norm_num
  have hnot_vol : ¬ ShouldReverseByVolume sampleDeliveryInstance paperDefaultPostParams outSeq := by
    rw [hout, shouldReverseByVolume_iff_mul, hv_plus, hv_minus]
    norm_num [paperDefaultPostParams]
  refine ⟨htrig, hout, hout ▸ isValidRouteSequence_reverseCustomerStops _ hval_seq, ?_, hnot_vol⟩
  rw [hout, ← hrev_eq]
  exact hnot_rev

/-- Concrete Eq. (5) package-volume reversal witness (where service times are equal so Eq. (4) does
not fire, while package volume jumps from `10` to `40` so `v^- / v^+ = 4 ≥ 3` triggers Eq. (5)). -/
theorem volume_reversal_witness :
    let I : DeliveryInstance := {
      numZones := 1
      numStops := 2
      zoneId := fun _ ↦ zoneA2Dot2A
      stopZone := fun _ ↦ 0
      stopTravelTime := Matrix.of fun i j ↦ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)
      stopCoord := fun _ ↦ 0
      plannedServiceTime := fun _ ↦ 30
      packageDims := fun s ↦ if s = 0 then [(2, 5, 1)] else [(4, 5, 2)]
    }
    let seq : List (Fin (I.numStops + 1)) := [0, 1, 2]
    ¬ ShouldReverseByServiceTime I paperDefaultPostParams seq ∧
      ShouldReverseByVolume I paperDefaultPostParams seq ∧
      applyPostProcessing I paperDefaultPostParams seq = [0, 2, 1] := by
  intro I seq
  have hcust : customerStops I seq = [0, 1] := by decide
  have hfirst : firstSlice paperDefaultPostParams.p ([0, 1] : List (Fin I.numStops)) = [0] := by
    decide
  have hlast : lastSlice paperDefaultPostParams.p ([0, 1] : List (Fin I.numStops)) = [1] := by
    decide
  have hnot_svc : ¬ ShouldReverseByServiceTime I paperDefaultPostParams seq := by
    rw [shouldReverseByServiceTime_iff_mul, hcust, avgPlannedServiceTimeFirst,
      avgPlannedServiceTimeLast, hfirst, hlast]
    dsimp [I, paperDefaultPostParams]
    norm_num
  have hvol0 : I.stopVolume 0 = 10 := by
    dsimp [I, DeliveryInstance.stopVolume]
    norm_num
  have hvol1 : I.stopVolume 1 = 40 := by
    dsimp [I, DeliveryInstance.stopVolume]
    norm_num
  have hvol : ShouldReverseByVolume I paperDefaultPostParams seq := by
    rw [shouldReverseByVolume_iff_mul, hcust, totalPackageVolFirst, totalPackageVolLast,
      hfirst, hlast]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hvol0, hvol1]
    norm_num [paperDefaultPostParams]
  have hval_seq : IsValidRouteSequence I seq :=
    ⟨rfl, by decide⟩
  have hrev_eq : reverseCustomerStops seq = [0, 2, 1] := by decide
  refine ⟨hnot_svc, hvol, ?_⟩
  rw [applyPostProcessing_eq_postProcessReversal_of_isValid _ _ hval_seq,
    postProcessReversal_of_volume _ _ hnot_svc hvol, hrev_eq]

/-- Multi-package Eq. (5) witness: stop `0` has two small packages (`2×2×1 + 3×2×1 = 10`) and
stop `1` has two larger packages (`4×5×1 + 2×5×2 = 40`), so `v^- / v^+ = 4 ≥ 3` triggers Eq. (5)
while equal service times avoid Eq. (4). -/
theorem multiPackage_volume_reversal_witness :
    let I : DeliveryInstance := {
      numZones := 1
      numStops := 2
      zoneId := fun _ ↦ zoneA2Dot2A
      stopZone := fun _ ↦ 0
      stopTravelTime := Matrix.of fun i j ↦ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)
      stopCoord := fun _ ↦ 0
      plannedServiceTime := fun _ ↦ 30
      packageDims := fun s ↦
        if s = 0 then [(2, 2, 1), (3, 2, 1)] else [(4, 5, 1), (2, 5, 2)]
    }
    let seq : List (Fin (I.numStops + 1)) := [0, 1, 2]
    I.stopVolume 0 = 10 ∧
      I.stopVolume 1 = 40 ∧
      ¬ ShouldReverseByServiceTime I paperDefaultPostParams seq ∧
      ShouldReverseByVolume I paperDefaultPostParams seq ∧
      applyPostProcessing I paperDefaultPostParams seq = [0, 2, 1] := by
  intro I seq
  have hcust : customerStops I seq = [0, 1] := by decide
  have hfirst : firstSlice paperDefaultPostParams.p ([0, 1] : List (Fin I.numStops)) = [0] := by
    decide
  have hlast : lastSlice paperDefaultPostParams.p ([0, 1] : List (Fin I.numStops)) = [1] := by
    decide
  have hnot_svc : ¬ ShouldReverseByServiceTime I paperDefaultPostParams seq := by
    rw [shouldReverseByServiceTime_iff_mul, hcust, avgPlannedServiceTimeFirst,
      avgPlannedServiceTimeLast, hfirst, hlast]
    dsimp [I, paperDefaultPostParams]
    norm_num
  have hvol0 : I.stopVolume 0 = 10 := by
    dsimp [I, DeliveryInstance.stopVolume]
    norm_num
  have hvol1 : I.stopVolume 1 = 40 := by
    dsimp [I, DeliveryInstance.stopVolume]
    norm_num
  have hvol : ShouldReverseByVolume I paperDefaultPostParams seq := by
    rw [shouldReverseByVolume_iff_mul, hcust, totalPackageVolFirst, totalPackageVolLast,
      hfirst, hlast]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hvol0, hvol1]
    norm_num [paperDefaultPostParams]
  have hval_seq : IsValidRouteSequence I seq :=
    ⟨rfl, by decide⟩
  have hrev_eq : reverseCustomerStops seq = [0, 2, 1] := by decide
  refine ⟨hvol0, hvol1, hnot_svc, hvol, ?_⟩
  rw [applyPostProcessing_eq_postProcessReversal_of_isValid _ _ hval_seq,
    postProcessReversal_of_volume _ _ hnot_svc hvol, hrev_eq]

/-- Concrete fallback witness (`line 263`): naive full-list reversal `[0, 1, 2, 3, 4, 5, 6].reverse`
displaces depot `0` to the tail, fails `IsValidRouteSequence`, and causes `applyPostProcessing` to
return `zoneSortedFallbackSequence`, which restores `head? = some 0`, `Perm (List.finRange 7)`,
and Zone-ID contiguity. -/
theorem fallback_sort_witness :
    let badSeq : List (Fin (sampleDeliveryInstance.numStops + 1)) :=
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin (sampleDeliveryInstance.numStops + 1))).reverse
    let outSeq := applyPostProcessing sampleDeliveryInstance paperDefaultPostParams badSeq
    badSeq.head? ≠ some 0 ∧
      ¬ IsValidRouteSequence sampleDeliveryInstance (postProcessReversal sampleDeliveryInstance
        paperDefaultPostParams badSeq) ∧
      outSeq = zoneSortedFallbackSequence sampleDeliveryInstance ∧
      IsValidRouteSequence sampleDeliveryInstance outSeq := by
  intro badSeq outSeq
  have hnot0 : (0 : Fin (sampleDeliveryInstance.numStops + 1)) ∉
      ([1, 2, 3, 4, 5, 6] : List (Fin (sampleDeliveryInstance.numStops + 1))) := by decide
  have hhead_bad : badSeq.head? ≠ some 0 :=
    naive_reverse_fails_validity (List.cons_ne_nil _ _) hnot0
  have hno_rev := not_shouldReverse_sample_rev_init
  have hpost_eq : postProcessReversal sampleDeliveryInstance paperDefaultPostParams badSeq =
      badSeq :=
    postProcessReversal_of_neither _ _ hno_rev.1 hno_rev.2
  have hnot_val : ¬ IsValidRouteSequence sampleDeliveryInstance
      (postProcessReversal sampleDeliveryInstance paperDefaultPostParams badSeq) := by
    rw [hpost_eq]
    exact fun hval ↦ hhead_bad hval.1
  have hout : outSeq = zoneSortedFallbackSequence sampleDeliveryInstance :=
    applyPostProcessing_eq_fallback_of_not_isValid _ _ hnot_val
  exact ⟨hhead_bad, hnot_val, hout, hout ▸ isValidRouteSequence_zoneSortedFallbackSequence _⟩

/-- End-to-end hierarchical TSP witness on `sampleDeliveryInstance`: running the full pipeline
(Sections 3.1–3.3) with `paperDefaultZoneParams`, `paperDefaultK = 3`, and
`paperDefaultPostParams` yields a valid 7-stop route anchored at `0`. -/
theorem sampleDeliveryInstance_pipeline_witness :
    let finalSeq := hierarchicalTSPPipeline sampleDeliveryInstance (by decide)
      paperDefaultZoneParams paperDefaultK paperDefaultPostParams
    IsValidRouteSequence sampleDeliveryInstance finalSeq ∧
      finalSeq.length = 7 ∧
      finalSeq = postProcessReversal sampleDeliveryInstance paperDefaultPostParams
        (hierarchicalRouteStops sampleDeliveryInstance (by decide)
          paperDefaultZoneParams paperDefaultK) := by
  have hspec := hierarchicalTSPPipeline_spec sampleDeliveryInstance (by decide)
    isNonemptyZones_sampleDeliveryInstance paperDefaultZoneParams paperDefaultK
    paperDefaultPostParams
  have hlen : (hierarchicalTSPPipeline sampleDeliveryInstance (by decide)
      paperDefaultZoneParams paperDefaultK paperDefaultPostParams).length = 7 := by
    rw [hspec.2.1.2.length_eq, List.length_finRange]
    rfl
  exact ⟨hspec.2.1, hlen, hspec.1⟩

end Witnesses

end Papers.arxiv_2302_02102
