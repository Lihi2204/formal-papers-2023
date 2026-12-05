module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Metric Entropy of Deaconu–Renault Systems

General metric entropy theory for Deaconu–Renault systems on metric spaces: extended-real
cardinality logarithms `Papers.arxiv_2301_09238.cardLog`, orbit domain index sets
`orbitDomainIndices`,
dynamical distances `dynDist` and balls `dynBall`, separated/spanning cardinalities
`sepCard`/`spanCard` and inner-closed approximations `ssepCard`/`sspanCard`, Bowen-type metric
entropy `metricScaleEntropy`/`metricCompactEntropy`/`metricEntropy` with equivalent formulations,
step monotonicity under `HasDenseNextDomain`, and invariance under uniformly equivalent metrics
and bi-uniformly continuous conjugacies.

## Main declarations

* `Papers.arxiv_2301_09238.cardLog`, `Papers.arxiv_2301_09238.cardLog_mono`,
  `Papers.arxiv_2301_09238.cardLog_mul_le`.
* `Papers.arxiv_2301_09238.DR.orbitDomainIndices`, `Papers.arxiv_2301_09238.DR.dynDist`,
  `Papers.arxiv_2301_09238.DR.dynDist_triangle_of_mem_iterDom`,
  `Papers.arxiv_2301_09238.DR.dynBall`,
  `Papers.arxiv_2301_09238.DR.exists_open_nhds_dynDist_gt`.
* `Papers.arxiv_2301_09238.DR.IsSeparated`, `Papers.arxiv_2301_09238.DR.IsSpanning`,
  `Papers.arxiv_2301_09238.DR.sepCard`, `Papers.arxiv_2301_09238.DR.spanCard`,
  `Papers.arxiv_2301_09238.DR.ssepCard`, `Papers.arxiv_2301_09238.DR.sspanCard`,
  `Papers.arxiv_2301_09238.DR.exists_finite_isSpanning`,
  `Papers.arxiv_2301_09238.DR.spanCard_lt_top_of_isCompact_inter_isClosed`,
    `Papers.arxiv_2301_09238.DR.sepCard_le_spanCard_half_of_subset_iterDom`,
  `Papers.arxiv_2301_09238.DR.sspanCard_le_ssepCard`,
  `Papers.arxiv_2301_09238.DR.ssepCard_le_sspanCard_half`,
  `Papers.arxiv_2301_09238.DR.ssepCard_eq_sepCard_inter_iterDom`,
  `Papers.arxiv_2301_09238.DR.spanCard_inter_iterDom_le_sspanCard_half`,
  `Papers.arxiv_2301_09238.DR.sepCard_inter_iterDom_le_closure`,
  `Papers.arxiv_2301_09238.DR.sepCard_inter_closure_le_half`,
  `Papers.arxiv_2301_09238.DR.spanCard_inter_closure_le_iterDom`.
* `Papers.arxiv_2301_09238.DR.metricScaleEntropy`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy`, `Papers.arxiv_2301_09238.DR.metricEntropy`,
  `Papers.arxiv_2301_09238.DR.tendsto_metricScaleEntropy_metricCompactEntropy`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy_eq_sspan`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy_eq_sep_iterDom`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy_eq_sep_closure_of_isOpen`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_eq_iSup_compactOpen`.
* `Papers.arxiv_2301_09238.DR.HasDenseNextDomain`,
  `Papers.arxiv_2301_09238.DR.hasDenseNextDomain_iff_orbitDomainIndices`,
  `Papers.arxiv_2301_09238.DR.ssepCard_mono_succ`.
* `Papers.arxiv_2301_09238.MetricsContinuouslyEquiv`,
  `Papers.arxiv_2301_09238.MetricUniformlyContWrt`,
  `Papers.arxiv_2301_09238.MetricsUniformlyEquiv`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_eq_of_metricsUniformlyEquiv`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_eq_of_uniformConjugacy`.

## Source correspondence

* `main.tex` (Section 3):
  * `\label{def:I_n}`, `\label{lema d_n}`: `orbitDomainIndices`, `dynDist`,
    `dynDist_triangle_of_mem_iterDom`, `dynDist_eq_zero_iff`, `exists_open_nhds_dynDist_gt`.
  * `\label{definicaosepspan}`, `\label{dynamicball}`: `IsSeparated`,
    `IsSpanning`, `sepCard`, `spanCard`, `dynBall`, `exists_finite_isSpanning`,
    `spanCard_lt_top_of_isCompact_inter_isClosed`,
    `spanCard_le_sepCard`, `sepCard_le_spanCard_half_of_subset_iterDom`.
  * `\label{papagaio}`, `\label{compactopenprop}`:
    `ssepCard`, `sspanCard`, `sspanCard_le_ssepCard`, `ssepCard_le_sspanCard_half`,
    `ssepCard_eq_sepCard_inter_iterDom`, `spanCard_inter_iterDom_le_sspanCard_half`,
    `sepCard_inter_iterDom_le_closure`, `sepCard_inter_closure_le_half`,
    `spanCard_inter_closure_le_iterDom`.
  * `\label{defentropy}`: `metricScaleEntropy`, `metricCompactEntropy`, `metricEntropy`,
    `tendsto_metricScaleEntropy_metricCompactEntropy`, `metricCompactEntropy_eq_sspan`,
    `metricCompactEntropy_eq_sep_iterDom`, `metricCompactEntropy_eq_sep_closure_of_isOpen`,
    `metricEntropy_eq_iSup_compactOpen`.
  * `\label{niceone}` and step monotonicity: `HasDenseNextDomain`,
    `hasDenseNextDomain_iff_orbitDomainIndices`, `ssepCard_mono_succ`.
  * `\label{invariance by the metric}` and uniform-conjugacy invariance: `MetricsContinuouslyEquiv`,
    `MetricUniformlyContWrt`, `MetricsUniformlyEquiv`, `metricEntropy_eq_of_metricsUniformlyEquiv`,
    `metricEntropy_eq_of_uniformConjugacy`.

## Formalization Notes

* In `\label{compactopenprop}` (Item 2), the preprint writes `x_m \in K \cap Dom(\sigma^n)` instead
  of `x_m \in K \cap Dom(\sigma^{n-1})`; `spanCard_inter_closure_le_iterDom` uses `iterDom (n - 1)`.
* In `\label{compactopenprop}` (Item 1), the preprint chooses a separated set of largest
  cardinality; since the supremum may be infinite, `sepCard_inter_closure_le_half` bounds every
  separated subset directly and takes the supremum.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2301_09238

open PaperLib.Dynamics

/-! ### 1. Extended-Real Cardinality Logarithm -/

section CardLog

/-- Extended-real natural logarithm on `ℕ∞`: `⊤ ↦ ⊤` and `n ↦ ENNReal.ofReal (Real.log n)`. -/
noncomputable def cardLog (c : ℕ∞) : ℝ≥0∞ :=
  match c with | ⊤ => ⊤ | (n : ℕ) => ENNReal.ofReal (Real.log (n : ℝ))
theorem cardLog_def (c : ℕ∞) :
    cardLog c = match c with | ⊤ => ⊤ | (n : ℕ) => ENNReal.ofReal (Real.log (n : ℝ)) := rfl
@[simp, grind =] theorem cardLog_top : cardLog ⊤ = ⊤ := rfl
@[simp, grind =] theorem cardLog_coe (n : ℕ) : cardLog (n : ℕ∞) = ENNReal.ofReal (Real.log n) := rfl
@[simp, grind =] theorem cardLog_zero : cardLog 0 = 0 := by rw [← Nat.cast_zero, cardLog_coe]; simp
@[simp, grind =] theorem cardLog_one : cardLog 1 = 0 := by rw [← Nat.cast_one, cardLog_coe]; simp
@[simp, grind =] theorem cardLog_eq_top_iff {c : ℕ∞} : cardLog c = ⊤ ↔ c = ⊤ := by cases c <;> simp

/-- `cardLog` is monotone on `ℕ∞`. -/
theorem cardLog_mono : Monotone cardLog := fun a b hab ↦ by
  cases b with
  | top => exact le_top
  | coe n =>
    cases a with
    | top => exact absurd hab (by simp)
    | coe m =>
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
      exact ENNReal.ofReal_le_ofReal
        (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (Nat.cast_le.mp hab)))
theorem cardLog_le_of_le {a b : ℕ∞} (h : a ≤ b) : cardLog a ≤ cardLog b := cardLog_mono h

/-- Subadditivity of `cardLog` under multiplication in `ℕ∞`. -/
theorem cardLog_mul_le (a b : ℕ∞) : cardLog (a * b) ≤ cardLog a + cardLog b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  cases a with
  | top => simp
  | coe m => cases b with
    | top => simp
    | coe n =>
      rw [← Nat.cast_mul, cardLog_coe, cardLog_coe, cardLog_coe, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (by simpa using ha0))
          (Nat.cast_ne_zero.mpr (by simpa using hb0))]
      exact ENNReal.ofReal_add_le
end CardLog

/-! ### 2. Orbit Domain Indices, Next-Domain Density, and Topology Transport -/

namespace DR

section OrbitIndices

variable {X : Type*} [TopologicalSpace X] (S : DeaconuRenaultMap X)

/-- The finite set of orbit indices `i < n` at which `x ∈ S.iterDom i`. -/
noncomputable def orbitDomainIndices (n : ℕ) (x : X) : Finset ℕ :=
  @Finset.filter ℕ (fun i ↦ x ∈ S.iterDom i) (Classical.decPred _) (Finset.range n)
theorem orbitDomainIndices_def (n : ℕ) (x : X) :
    orbitDomainIndices S n x =
      @Finset.filter ℕ (fun i ↦ x ∈ S.iterDom i) (Classical.decPred _) (Finset.range n) := rfl
@[simp, grind =] theorem mem_orbitDomainIndices {n : ℕ} {x : X} {i : ℕ} :
    i ∈ orbitDomainIndices S n x ↔ i < n ∧ x ∈ S.iterDom i := by simp [orbitDomainIndices]
@[simp, grind =] theorem orbitDomainIndices_zero (x : X) : orbitDomainIndices S 0 x = ∅ := by
  ext; simp
theorem zero_mem_orbitDomainIndices {n : ℕ} (hn : 1 ≤ n) (x : X) : 0 ∈ orbitDomainIndices S n x :=
  (mem_orbitDomainIndices S).mpr ⟨hn, by simp⟩
theorem orbitDomainIndices_nonempty {n : ℕ} (hn : 1 ≤ n) (x : X) :
    (orbitDomainIndices S n x).Nonempty := ⟨0, zero_mem_orbitDomainIndices S hn x⟩
theorem orbitDomainIndices_inter_nonempty {n : ℕ} (hn : 1 ≤ n) (x y : X) :
    (orbitDomainIndices S n x ∩ orbitDomainIndices S n y).Nonempty :=
  ⟨0, Finset.mem_inter.mpr ⟨zero_mem_orbitDomainIndices S hn x, zero_mem_orbitDomainIndices S hn y⟩⟩

theorem orbitDomainIndices_eq_range_of_mem {n : ℕ} {x : X} (hx : x ∈ S.iterDom (n - 1)) :
    orbitDomainIndices S n x = Finset.range n := by
  ext i; rw [mem_orbitDomainIndices S, Finset.mem_range]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, S.iterDom_mono_le (Nat.le_sub_one_of_lt hi) hx⟩⟩
theorem mem_iterDom_sub_one_iff_orbitDomainIndices_eq_range {n : ℕ} (hn : 1 ≤ n) {x : X} :
    x ∈ S.iterDom (n - 1) ↔ orbitDomainIndices S n x = Finset.range n :=
  ⟨orbitDomainIndices_eq_range_of_mem S, fun h ↦
    ((mem_orbitDomainIndices S).mp (h ▸ Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos))).2⟩
theorem orbitDomainIndices_initial_segment {n : ℕ} {x : X} {i j : ℕ}
    (hi : i ∈ orbitDomainIndices S n x) (hji : j ≤ i) : j ∈ orbitDomainIndices S n x := by
  rw [mem_orbitDomainIndices S] at hi ⊢; exact ⟨lt_of_le_of_lt hji hi.1, S.iterDom_mono_le hji hi.2⟩
theorem orbitDomainIndices_mono {m n : ℕ} (h : m ≤ n) (x : X) :
    orbitDomainIndices S m x ⊆ orbitDomainIndices S n x := fun _ hi ↦ by
  rw [mem_orbitDomainIndices S] at hi ⊢; exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

/-- Next-domain density: every `x ∈ S.iterDom (n - 1)` (`n ≥ 1`) lies in `closure (S.iterDom n)`. -/
def HasDenseNextDomain : Prop :=
  ∀ n ≥ 1, ∀ x ∈ S.iterDom (n - 1), ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ S.iterDom n
theorem hasDenseNextDomain_def :
    HasDenseNextDomain S =
      (∀ n ≥ 1, ∀ x ∈ S.iterDom (n - 1), ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ S.iterDom n) := rfl
/-- Characterization of `HasDenseNextDomain` in terms of `orbitDomainIndices`. -/
theorem hasDenseNextDomain_iff_orbitDomainIndices :
    HasDenseNextDomain S ↔
      ∀ n ≥ 1, ∀ x, orbitDomainIndices S n x = Finset.range n →
        ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, orbitDomainIndices S (n + 1) y = Finset.range (n + 1) :=
  ⟨fun h n hn x hx U hU hxU ↦
      let ⟨y, hyU, hydom⟩ := h n hn x
        ((mem_iterDom_sub_one_iff_orbitDomainIndices_eq_range S hn).mpr hx) U hU hxU
      ⟨y, hyU, orbitDomainIndices_eq_range_of_mem S hydom⟩,
    fun h n hn x hx U hU hxU ↦
      let ⟨y, hyU, hyidx⟩ := h n hn x (orbitDomainIndices_eq_range_of_mem S hx) U hU hxU
      ⟨y, hyU, (mem_iterDom_sub_one_iff_orbitDomainIndices_eq_range S (Nat.succ_pos n)).mpr hyidx⟩⟩
theorem hasDenseNextDomain_of_dense_iterDom (hd : ∀ n : ℕ, Dense (S.iterDom n)) :
    HasDenseNextDomain S := fun n _ x _ U hU hxU ↦
  let ⟨y, hyU, hydom⟩ := (hd n).inter_open_nonempty U hU ⟨x, hxU⟩; ⟨y, hyU, hydom⟩
end OrbitIndices

/-- Transport a Deaconu–Renault system along an equality `ht : t₁ = t₂` of topologies on `X`. -/
def ofTopologyEq {X : Type*} {t₁ t₂ : TopologicalSpace X} (ht : t₁ = t₂)
    (S : @DeaconuRenaultMap X t₁) : @DeaconuRenaultMap X t₂ := by subst ht; exact S
@[simp, grind =] theorem ofTopologyEq_dom {X : Type*} {t₁ t₂ : TopologicalSpace X} (ht : t₁ = t₂)
    (S : @DeaconuRenaultMap X t₁) :
    @DeaconuRenaultMap.dom X t₂ (ofTopologyEq ht S) = @DeaconuRenaultMap.dom X t₁ S := by
  subst ht; rfl
@[simp, grind =] theorem ofTopologyEq_toFun {X : Type*} {t₁ t₂ : TopologicalSpace X} (ht : t₁ = t₂)
    (S : @DeaconuRenaultMap X t₁) :
    @DeaconuRenaultMap.toFun X t₂ (ofTopologyEq ht S) = @DeaconuRenaultMap.toFun X t₁ S := by
  subst ht; rfl

/-! ### 3. Dynamical Distance and Open Dynamical Balls -/

section DynamicalDistance

variable {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)

/-- The `n`-th dynamical distance `d_n(x, y) = max_{i ∈ I_n(x) ∩ I_n(y)} d(σ^i(x), σ^i(y))` for
`n ≥ 1`, and `0` for `n = 0`. -/
noncomputable def dynDist : ℕ → X → X → ℝ
  | 0, _, _ => 0
  | m + 1, x, y =>
      (orbitDomainIndices S (m + 1) x ∩ orbitDomainIndices S (m + 1) y).sup'
        (orbitDomainIndices_inter_nonempty S (Nat.succ_pos m) x y)
        (fun i ↦ dist (S.toFun^[i] x) (S.toFun^[i] y))
theorem dynDist_def (n : ℕ) (x y : X) :
    dynDist S n x y = match n with
      | 0 => 0
      | m + 1 => (orbitDomainIndices S (m + 1) x ∩ orbitDomainIndices S (m + 1) y).sup'
          (orbitDomainIndices_inter_nonempty S (Nat.succ_pos m) x y)
          (fun i ↦ dist (S.toFun^[i] x) (S.toFun^[i] y)) := by cases n <;> rfl
@[simp, grind =] theorem dynDist_zero (x y : X) : dynDist S 0 x y = 0 := rfl
theorem dist_iter_le_dynDist {n i : ℕ} {x y : X}
    (hx : i ∈ orbitDomainIndices S n x) (hy : i ∈ orbitDomainIndices S n y) :
    dist (S.toFun^[i] x) (S.toFun^[i] y) ≤ dynDist S n x y := by
  cases n with
  | zero => simp at hx
  | succ m =>
    exact Finset.le_sup' (fun j ↦ dist (S.toFun^[j] x) (S.toFun^[j] y))
      (Finset.mem_inter.mpr ⟨hx, hy⟩)
theorem dist_le_dynDist {n : ℕ} (hn : 1 ≤ n) (x y : X) : dist x y ≤ dynDist S n x y :=
  dist_iter_le_dynDist S (zero_mem_orbitDomainIndices S hn x) (zero_mem_orbitDomainIndices S hn y)
theorem dynDist_nonneg (n : ℕ) (x y : X) : 0 ≤ dynDist S n x y := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact dist_nonneg.trans (dist_le_dynDist S (Nat.succ_pos m) x y)
theorem dynDist_le_iff {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    dynDist S n x y ≤ r ↔ ∀ i ∈ orbitDomainIndices S n x, i ∈ orbitDomainIndices S n y →
      dist (S.toFun^[i] x) (S.toFun^[i] y) ≤ r := by
  cases n with
  | zero => omega
  | succ m => simp only [dynDist, Finset.sup'_le_iff, Finset.mem_inter, and_imp]
theorem lt_dynDist_iff {n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    r < dynDist S n x y ↔ ∃ i ∈ orbitDomainIndices S n x, i ∈ orbitDomainIndices S n y ∧
      r < dist (S.toFun^[i] x) (S.toFun^[i] y) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [dynDist, Finset.lt_sup'_iff, Finset.mem_inter]
    exact ⟨fun ⟨i, ⟨hx, hy⟩, h⟩ ↦ ⟨i, hx, hy, h⟩, fun ⟨i, hx, hy, h⟩ ↦ ⟨i, ⟨hx, hy⟩, h⟩⟩
@[simp, grind =] theorem dynDist_self (n : ℕ) (x : X) : dynDist S n x x = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    exact le_antisymm ((dynDist_le_iff S (Nat.succ_pos m)).mpr fun _ _ _ ↦ by simp)
      (dynDist_nonneg S (m + 1) x x)
theorem dynDist_comm (n : ℕ) (x y : X) : dynDist S n x y = dynDist S n y x := by
  cases n with
  | zero => rfl
  | succ m =>
    have hle : ∀ a b, dynDist S (m + 1) a b ≤ dynDist S (m + 1) b a := fun a b ↦
      (dynDist_le_iff S (Nat.succ_pos m)).mpr fun _ ha hb ↦ by
        rw [dist_comm]; exact dist_iter_le_dynDist S hb ha
    exact le_antisymm (hle x y) (hle y x)
theorem dynDist_mono_n {m n : ℕ} (h : m ≤ n) (x y : X) : dynDist S m x y ≤ dynDist S n x y := by
  cases m with
  | zero => exact dynDist_nonneg S n x y
  | succ k =>
    exact (dynDist_le_iff S (Nat.succ_pos k)).mpr fun _ hx hy ↦
      dist_iter_le_dynDist S (orbitDomainIndices_mono S h x hx) (orbitDomainIndices_mono S h y hy)
theorem dynDist_eq_dist_of_inter_singleton {n : ℕ} (hn : 1 ≤ n) {x y : X}
    (h : orbitDomainIndices S n x ∩ orbitDomainIndices S n y = {0}) : dynDist S n x y = dist x y :=
  le_antisymm ((dynDist_le_iff S hn).mpr fun i hix hiy ↦ by
    have hi0 : i = 0 := Finset.mem_singleton.mp (h ▸ Finset.mem_inter.mpr ⟨hix, hiy⟩)
    subst hi0; simp) (dist_le_dynDist S hn x y)

/-- Triangle inequality for `dynDist S n` restricted to `S.iterDom (n - 1)` when `n ≥ 1`. -/
theorem dynDist_triangle_of_mem_iterDom {n : ℕ} (hn : 1 ≤ n) {x y z : X}
    (hx : x ∈ S.iterDom (n - 1)) (hy : y ∈ S.iterDom (n - 1)) (hz : z ∈ S.iterDom (n - 1)) :
    dynDist S n x z ≤ dynDist S n x y + dynDist S n y z := by
  rw [dynDist_le_iff S hn, orbitDomainIndices_eq_range_of_mem S hx,
    orbitDomainIndices_eq_range_of_mem S hz]
  intro i hi _
  exact (dist_triangle _ (S.toFun^[i] y) _).trans <| add_le_add
    (dist_iter_le_dynDist S (orbitDomainIndices_eq_range_of_mem S hx ▸ hi)
      (orbitDomainIndices_eq_range_of_mem S hy ▸ hi))
    (dist_iter_le_dynDist S (orbitDomainIndices_eq_range_of_mem S hy ▸ hi)
      (orbitDomainIndices_eq_range_of_mem S hz ▸ hi))

/-- For `n ≥ 1`, `dynDist S n x y = 0` if and only if `x = y`. -/
theorem dynDist_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {x y : X} : dynDist S n x y = 0 ↔ x = y :=
  ⟨fun h ↦ dist_le_zero.mp (h ▸ dist_le_dynDist S hn x y), fun h ↦ by subst h; simp⟩

/-- Open dynamical ball `U(x, n, ε) = ⋂ i ∈ I_n(x), S.iterPreimage i (Metric.ball (S^[i] x) ε)`. -/
def dynBall (x : X) (n : ℕ) (ε : ℝ) : Set X :=
  ⋂ i ∈ orbitDomainIndices S n x, S.iterPreimage i (Metric.ball (S.toFun^[i] x) ε)
theorem dynBall_def (x : X) (n : ℕ) (ε : ℝ) :
    dynBall S x n ε =
      ⋂ i ∈ orbitDomainIndices S n x, S.iterPreimage i (Metric.ball (S.toFun^[i] x) ε) := rfl
@[simp, grind =] theorem mem_dynBall_iff {x y : X} {n : ℕ} {ε : ℝ} :
    y ∈ dynBall S x n ε ↔ ∀ i ∈ orbitDomainIndices S n x,
      y ∈ S.iterDom i ∧ dist (S.toFun^[i] y) (S.toFun^[i] x) < ε := by
  simp [dynBall, Metric.mem_ball]
theorem self_mem_dynBall (x : X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : x ∈ dynBall S x n ε :=
  (mem_dynBall_iff S).mpr fun _ hi ↦ ⟨((mem_orbitDomainIndices S).mp hi).2, by simpa using hε⟩
theorem isOpen_dynBall (x : X) (n : ℕ) (ε : ℝ) : IsOpen (dynBall S x n ε) :=
  isOpen_biInter_finset fun _ _ ↦ S.isOpen_iterPreimage Metric.isOpen_ball

/-- Points `y ∈ dynBall S x n ε` satisfy `dynDist S n x y < ε` for `n ≥ 1`. -/
theorem dynDist_lt_of_mem_dynBall {x y : X} {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hy : y ∈ dynBall S x n ε) : dynDist S n x y < ε := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [dynDist, Finset.sup'_lt_iff, Finset.mem_inter]
    intro i ⟨hix, _⟩; rw [dist_comm]; exact ((mem_dynBall_iff S).mp hy i hix).2

/-- If `n ≥ 1` and `ε < dynDist S n x₁ x₂`, there exist open neighborhoods `V₁` of `x₁` and `V₂` of
`x₂` with `ε < dynDist S n z₁ z₂` on `V₁ × V₂`. -/
theorem exists_open_nhds_dynDist_gt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x₁ x₂ : X}
    (h : ε < dynDist S n x₁ x₂) :
    ∃ V₁ V₂ : Set X, IsOpen V₁ ∧ IsOpen V₂ ∧ x₁ ∈ V₁ ∧ x₂ ∈ V₂ ∧
      ∀ z₁ ∈ V₁, ∀ z₂ ∈ V₂, ε < dynDist S n z₁ z₂ := by
  obtain ⟨j, hj₁, hj₂, hdist⟩ := (lt_dynDist_iff S hn).mp h
  let r : ℝ := (dist (S.toFun^[j] x₁) (S.toFun^[j] x₂) - ε) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hdist)
  refine ⟨S.iterPreimage j (Metric.ball (S.toFun^[j] x₁) r),
    S.iterPreimage j (Metric.ball (S.toFun^[j] x₂) r),
    S.isOpen_iterPreimage Metric.isOpen_ball, S.isOpen_iterPreimage Metric.isOpen_ball,
    ⟨((mem_orbitDomainIndices S).mp hj₁).2, Metric.mem_ball_self hr⟩,
    ⟨((mem_orbitDomainIndices S).mp hj₂).2, Metric.mem_ball_self hr⟩, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hdz₁ : dist (S.toFun^[j] x₁) (S.toFun^[j] z₁) < r := by
    rw [dist_comm]; exact Metric.mem_ball.mp hz₁.2
  have hdz₂ : dist (S.toFun^[j] z₂) (S.toFun^[j] x₂) < r := Metric.mem_ball.mp hz₂.2
  have htri := dist_triangle4 (S.toFun^[j] x₁) (S.toFun^[j] z₁) (S.toFun^[j] z₂) (S.toFun^[j] x₂)
  have hlt : ε < dist (S.toFun^[j] z₁) (S.toFun^[j] z₂) := by dsimp [r] at hdz₁ hdz₂; linarith
  exact hlt.trans_le (dist_iter_le_dynDist S
    ((mem_orbitDomainIndices S).mpr ⟨((mem_orbitDomainIndices S).mp hj₁).1, hz₁.1⟩)
    ((mem_orbitDomainIndices S).mpr ⟨((mem_orbitDomainIndices S).mp hj₁).1, hz₂.1⟩))
end DynamicalDistance

/-! ### 4. Separated and Spanning Sets -/

section SeparatedSpanning

variable {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)

/-- A subset `A ⊆ E` is `(n, ε)`-separated if distinct `x, y ∈ A` satisfy `ε < dynDist S n x y`. -/
def IsSeparated (E : Set X) (n : ℕ) (ε : ℝ) (A : Set X) : Prop :=
  A ⊆ E ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε < dynDist S n x y
theorem isSeparated_def (E : Set X) (n : ℕ) (ε : ℝ) (A : Set X) :
    IsSeparated S E n ε A = (A ⊆ E ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε < dynDist S n x y) := rfl
@[simp, grind =] theorem isSeparated_iff {E : Set X} {n : ℕ} {ε : ℝ} {A : Set X} :
    IsSeparated S E n ε A ↔ A ⊆ E ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε < dynDist S n x y := Iff.rfl

/-- A subset `B ⊆ E` is `(n, ε)`-spanning for `E` if every `x ∈ E` has `y ∈ B` with
`dynDist S n x y ≤ ε`. -/
def IsSpanning (E : Set X) (n : ℕ) (ε : ℝ) (B : Set X) : Prop :=
  B ⊆ E ∧ ∀ x ∈ E, ∃ y ∈ B, dynDist S n x y ≤ ε
theorem isSpanning_def (E : Set X) (n : ℕ) (ε : ℝ) (B : Set X) :
    IsSpanning S E n ε B = (B ⊆ E ∧ ∀ x ∈ E, ∃ y ∈ B, dynDist S n x y ≤ ε) := rfl
@[simp, grind =] theorem isSpanning_iff {E : Set X} {n : ℕ} {ε : ℝ} {B : Set X} :
    IsSpanning S E n ε B ↔ B ⊆ E ∧ ∀ x ∈ E, ∃ y ∈ B, dynDist S n x y ≤ ε := Iff.rfl

/-- Supremum of cardinalities of `(n, ε)`-separated subsets of `E`. -/
noncomputable def sepCard (n : ℕ) (ε : ℝ) (E : Set X) : ℕ∞ :=
  ⨆ (A : Set X) (_ : IsSeparated S E n ε A), A.encard
theorem sepCard_def (n : ℕ) (ε : ℝ) (E : Set X) :
    sepCard S n ε E = ⨆ (A : Set X) (_ : IsSeparated S E n ε A), A.encard := rfl

/-- Infimum of cardinalities of `(n, ε)`-spanning subsets of `E`. -/
noncomputable def spanCard (n : ℕ) (ε : ℝ) (E : Set X) : ℕ∞ :=
  ⨅ (B : Set X) (_ : IsSpanning S E n ε B), B.encard
theorem spanCard_def (n : ℕ) (ε : ℝ) (E : Set X) :
    spanCard S n ε E = ⨅ (B : Set X) (_ : IsSpanning S E n ε B), B.encard := rfl
theorem encard_le_sepCard {n : ℕ} {ε : ℝ} {E A : Set X} (hA : IsSeparated S E n ε A) :
    A.encard ≤ sepCard S n ε E := le_iSup₂_of_le A hA le_rfl
theorem sepCard_le_iff {n : ℕ} {ε : ℝ} {E : Set X} {c : ℕ∞} :
    sepCard S n ε E ≤ c ↔ ∀ A, IsSeparated S E n ε A → A.encard ≤ c := by simp [sepCard]
@[simp, grind =] theorem sepCard_empty (n : ℕ) (ε : ℝ) : sepCard S n ε ∅ = 0 :=
  le_antisymm ((sepCard_le_iff S).mpr fun _ hA ↦ by rw [Set.subset_empty_iff.mp hA.1]; simp) bot_le
theorem sepCard_mono_subset {n : ℕ} {ε : ℝ} {E₁ E₂ : Set X} (h : E₁ ⊆ E₂) :
    sepCard S n ε E₁ ≤ sepCard S n ε E₂ :=
  (sepCard_le_iff S).mpr fun _ hA ↦ encard_le_sepCard S ⟨hA.1.trans h, hA.2⟩
theorem sepCard_antitone_eps {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (E : Set X) :
    sepCard S n ε₂ E ≤ sepCard S n ε₁ E :=
  (sepCard_le_iff S).mpr fun _ hA ↦
    encard_le_sepCard S ⟨hA.1, fun x hx y hy hxy ↦ lt_of_le_of_lt hε (hA.2 x hx y hy hxy)⟩
theorem sepCard_lt_top_iff {n : ℕ} {ε : ℝ} {E : Set X} :
    sepCard S n ε E < ⊤ ↔ ∃ N : ℕ, ∀ A, IsSeparated S E n ε A → A.encard ≤ N :=
  ⟨fun h ↦ by cases hEq : sepCard S n ε E with
    | top => exact absurd hEq (ne_of_lt h)
    | coe N => exact ⟨N, fun A hA ↦ hEq ▸ encard_le_sepCard S hA⟩,
   fun ⟨N, hN⟩ ↦ lt_of_le_of_lt ((sepCard_le_iff S).mpr hN) (ENat.natCast_lt_top N)⟩
/-- Whenever `sepCard S n ε E < ⊤`, the supremum is attained by an `(n, ε)`-separated set. -/
theorem exists_isSeparated_encard_eq {n : ℕ} {ε : ℝ} {E : Set X} (h : sepCard S n ε E < ⊤) :
    ∃ A, IsSeparated S E n ε A ∧ A.encard = sepCard S n ε E := by
  have : Nonempty {A : Set X // IsSeparated S E n ε A} :=
    ⟨⟨∅, Set.empty_subset E, fun _ hx ↦ False.elim hx⟩⟩
  have hEq : sepCard S n ε E = ⨆ A : {A : Set X // IsSeparated S E n ε A}, A.1.encard := by
    rw [sepCard, iSup_subtype']
  obtain ⟨⟨A, hA⟩, hcard⟩ := ENat.exists_eq_iSup_of_lt_top (hEq ▸ h)
  exact ⟨A, hA, hcard.trans hEq.symm⟩
theorem spanCard_le_encard {n : ℕ} {ε : ℝ} {E B : Set X} (hB : IsSpanning S E n ε B) :
    spanCard S n ε E ≤ B.encard := iInf₂_le B hB
theorem le_spanCard_iff {n : ℕ} {ε : ℝ} {E : Set X} {c : ℕ∞} :
    c ≤ spanCard S n ε E ↔ ∀ B, IsSpanning S E n ε B → c ≤ B.encard := by simp [spanCard]
@[simp, grind =] theorem spanCard_empty (n : ℕ) (ε : ℝ) : spanCard S n ε ∅ = 0 :=
  le_antisymm (by
    simpa using spanCard_le_encard S (B := ∅) ⟨Set.Subset.rfl, fun _ hx ↦ False.elim hx⟩) bot_le
theorem spanCard_antitone_eps {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (E : Set X) :
    spanCard S n ε₂ E ≤ spanCard S n ε₁ E := (le_spanCard_iff S).mpr fun _ hB ↦
  spanCard_le_encard S ⟨hB.1, fun x hx ↦ let ⟨y, hy, hd⟩ := hB.2 x hx; ⟨y, hy, hd.trans hε⟩⟩
/-- Whenever `spanCard S n ε E < ⊤`, the infimum is attained by an `(n, ε)`-spanning set. -/
theorem exists_isSpanning_encard_eq {n : ℕ} {ε : ℝ} {E : Set X} (h : spanCard S n ε E < ⊤) :
    ∃ B, IsSpanning S E n ε B ∧ B.encard = spanCard S n ε E := by
  have : Nonempty {B : Set X // IsSpanning S E n ε B} := by
    by_contra hemp
    have : IsEmpty {B : Set X // IsSpanning S E n ε B} := not_nonempty_iff.mp hemp
    exact ne_of_lt h (by rw [spanCard, iInf_subtype', iInf_of_empty])
  have hEq : spanCard S n ε E = ⨅ B : {B : Set X // IsSpanning S E n ε B}, B.1.encard := by
    rw [spanCard, iInf_subtype']
  obtain ⟨⟨B, hB⟩, hcard⟩ :=
    ENat.exists_eq_iInf (fun B : {B : Set X // IsSpanning S E n ε B} ↦ B.1.encard)
  exact ⟨B, hB, hcard.trans hEq.symm⟩

/-- Every compact `C ⊆ X` admits a finite `(n, ε)`-spanning set for `n ≥ 1` and `ε > 0`. -/
theorem exists_finite_isSpanning {C : Set X} (hC : IsCompact C) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) : ∃ B : Set X, B.Finite ∧ IsSpanning S C n ε B := by
  obtain ⟨t, htC, htfin, hsub⟩ := hC.elim_finite_subcover_image
    (fun x _ ↦ isOpen_dynBall S x n ε) fun x hx ↦ Set.mem_biUnion hx (self_mem_dynBall S x n hε)
  refine ⟨t, htfin, htC, fun y hy ↦ ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (hsub hy)
  exact ⟨x, hxt, by rw [dynDist_comm S]; exact (dynDist_lt_of_mem_dynBall S hn hyx).le⟩

/-- For compact `K`, closed `F`, `n ≥ 1`, and `ε > 0`, `spanCard S n ε (K ∩ F)` is finite. -/
theorem spanCard_lt_top_of_isCompact_inter_isClosed {K F : Set X} (hK : IsCompact K)
    (hF : IsClosed F) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : spanCard S n ε (K ∩ F) < ⊤ :=
  let ⟨_, hBfin, hBspan⟩ := exists_finite_isSpanning S (hK.inter_right hF) hn hε
  lt_of_le_of_lt (spanCard_le_encard S hBspan) hBfin.encard_lt_top

/-- On any `E ⊆ S.iterDom (n - 1)` with `n ≥ 1`, `sepCard S n ε E ≤ spanCard S n (ε / 2) E`. -/
theorem sepCard_le_spanCard_half_of_subset_iterDom {E : Set X} {n : ℕ} (hn : 1 ≤ n)
    (hE : E ⊆ S.iterDom (n - 1)) (ε : ℝ) : sepCard S n ε E ≤ spanCard S n (ε / 2) E := by
  refine (sepCard_le_iff S).mpr fun A hA ↦ (le_spanCard_iff S).mpr fun B hB ↦ ?_
  choose Φ hΦB hΦd using fun x : A ↦ hB.2 x.1 (hA.1 x.2)
  have hinj : Function.Injective (fun x : A ↦ (⟨Φ x, hΦB x⟩ : B)) := fun x₁ x₂ heq ↦ by
    have hΦeq : Φ x₁ = Φ x₂ := congrArg Subtype.val heq
    by_contra hne
    have hgt := hA.2 x₁.1 x₁.2 x₂.1 x₂.2 fun h ↦ hne (Subtype.ext h)
    have htri := dynDist_triangle_of_mem_iterDom S hn
      (hE (hA.1 x₁.2)) (hE (hB.1 (hΦB x₁))) (hE (hA.1 x₂.2))
    have hd₂ : dynDist S n (Φ x₁) x₂.1 ≤ ε / 2 := by rw [hΦeq, dynDist_comm S]; exact hΦd x₂
    linarith [hΦd x₁]
  simpa only [ENat.card_coe_set_eq] using ENat.card_le_card_of_injective hinj

/-- For compact `K`, closed `F ⊆ S.iterDom (n - 1)`, `n ≥ 1`, and `ε > 0`,
`sepCard S n ε (K ∩ F)` is finite. -/
theorem sepCard_lt_top_of_isCompact_inter_isClosed {K F : Set X} {n : ℕ} (hK : IsCompact K)
    (hF : IsClosed F) (hF_sub : F ⊆ S.iterDom (n - 1)) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    sepCard S n ε (K ∩ F) < ⊤ :=
  lt_of_le_of_lt
    (sepCard_le_spanCard_half_of_subset_iterDom S hn (Set.inter_subset_right.trans hF_sub) ε)
    (spanCard_lt_top_of_isCompact_inter_isClosed S hK hF hn (half_pos hε))

/-- For any `E ⊆ X`, `n : ℕ`, and `0 ≤ ε`, `spanCard S n ε E ≤ sepCard S n ε E`. -/
theorem spanCard_le_sepCard {E : Set X} {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    spanCard S n ε E ≤ sepCard S n ε E := by
  by_cases hfin : sepCard S n ε E < ⊤
  · obtain ⟨C, hCsep, hCcard⟩ := exists_isSeparated_encard_eq S hfin
    have hCspan : IsSpanning S E n ε C := ⟨hCsep.1, fun x hx ↦ by
      by_cases hxC : x ∈ C
      · exact ⟨x, hxC, by simpa using hε⟩
      · by_contra hno; push Not at hno
        have hins : IsSeparated S E n ε (insert x C) := ⟨Set.insert_subset hx hCsep.1,
          fun u hu v hv huv ↦ by
            rcases Set.mem_insert_iff.mp hu with rfl | huC <;>
              rcases Set.mem_insert_iff.mp hv with rfl | hvC
            · exact absurd rfl huv
            · exact hno v hvC
            · rw [dynDist_comm S]; exact hno u huC
            · exact hCsep.2 u huC v hvC huv⟩
        have hle : C.encard + 1 ≤ C.encard := by
          rw [← Set.encard_insert_of_notMem hxC, hCcard]; exact encard_le_sepCard S hins
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (hCcard ▸ hfin))
        rw [← hk] at hle; norm_cast at hle; omega⟩
    exact hCcard ▸ spanCard_le_encard S hCspan
  · rw [not_lt, top_le_iff] at hfin; rw [hfin]; exact le_top


/-- Supremum of `sepCard S n ε (K ∩ F)` over closed subsets `F ⊆ S.iterDom (n - 1)`. -/
noncomputable def ssepCard (n : ℕ) (ε : ℝ) (K : Set X) : ℕ∞ :=
  ⨆ (F : Set X) (_ : IsClosed F) (_ : F ⊆ S.iterDom (n - 1)), sepCard S n ε (K ∩ F)
theorem ssepCard_def (n : ℕ) (ε : ℝ) (K : Set X) :
    ssepCard S n ε K =
      ⨆ (F : Set X) (_ : IsClosed F) (_ : F ⊆ S.iterDom (n - 1)), sepCard S n ε (K ∩ F) := rfl

/-- Supremum of `spanCard S n ε (K ∩ F)` over closed subsets `F ⊆ S.iterDom (n - 1)`. -/
noncomputable def sspanCard (n : ℕ) (ε : ℝ) (K : Set X) : ℕ∞ :=
  ⨆ (F : Set X) (_ : IsClosed F) (_ : F ⊆ S.iterDom (n - 1)), spanCard S n ε (K ∩ F)
theorem sspanCard_def (n : ℕ) (ε : ℝ) (K : Set X) :
    sspanCard S n ε K =
      ⨆ (F : Set X) (_ : IsClosed F) (_ : F ⊆ S.iterDom (n - 1)), spanCard S n ε (K ∩ F) := rfl
theorem ssepCard_mono_subset {n : ℕ} {ε : ℝ} {K₁ K₂ : Set X} (h : K₁ ⊆ K₂) :
    ssepCard S n ε K₁ ≤ ssepCard S n ε K₂ :=
  iSup₂_mono fun F _ ↦ iSup_mono fun _ ↦ sepCard_mono_subset S (Set.inter_subset_inter_left F h)

/-- Monotonicity of `sspanCard S n ε` for a closed subset `K₁ ⊆ K₂`. -/
theorem sspanCard_mono_subset {n : ℕ} {ε : ℝ} {K₁ K₂ : Set X} (hK₁ : IsClosed K₁) (h : K₁ ⊆ K₂) :
    sspanCard S n ε K₁ ≤ sspanCard S n ε K₂ :=
  iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun hFsub ↦ by
    have hKF : K₂ ∩ (K₁ ∩ F) = K₁ ∩ F := by ext x; exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨h hx.1, hx⟩⟩
    rw [← hKF]
    exact le_iSup₂_of_le (K₁ ∩ F) (hK₁.inter hF) <|
      le_iSup_of_le (Set.inter_subset_right.trans hFsub) le_rfl
theorem ssepCard_antitone_eps {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (K : Set X) :
    ssepCard S n ε₂ K ≤ ssepCard S n ε₁ K :=
  iSup₂_mono fun F _ ↦ iSup_mono fun _ ↦ sepCard_antitone_eps S hε (K ∩ F)
theorem sspanCard_antitone_eps {n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (K : Set X) :
    sspanCard S n ε₂ K ≤ sspanCard S n ε₁ K :=
  iSup₂_mono fun F _ ↦ iSup_mono fun _ ↦ spanCard_antitone_eps S hε (K ∩ F)

/-- For `0 ≤ ε`, `sspanCard S n ε K ≤ ssepCard S n ε K`. -/
theorem sspanCard_le_ssepCard {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (K : Set X) :
    sspanCard S n ε K ≤ ssepCard S n ε K :=
  iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦ spanCard_le_sepCard S hε

/-- For `n ≥ 1`, `ssepCard S n ε K ≤ sspanCard S n (ε / 2) K`. -/
theorem ssepCard_le_sspanCard_half {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (K : Set X) :
    ssepCard S n ε K ≤ sspanCard S n (ε / 2) K :=
  iSup₂_mono fun _ _ ↦ iSup_mono fun hFsub ↦
    sepCard_le_spanCard_half_of_subset_iterDom S hn (Set.inter_subset_right.trans hFsub) ε

/-- Direct formula: `ssepCard S n ε K = sepCard S n ε (K ∩ S.iterDom (n - 1))`. -/
theorem ssepCard_eq_sepCard_inter_iterDom (n : ℕ) (ε : ℝ) (K : Set X) :
    ssepCard S n ε K = sepCard S n ε (K ∩ S.iterDom (n - 1)) := by
  refine le_antisymm
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hFsub ↦
      sepCard_mono_subset S (Set.inter_subset_inter_right K hFsub))
    ((sepCard_le_iff S).mpr fun A hA ↦ ?_)
  by_cases hAfin : A.Finite
  · exact (encard_le_sepCard S
      ⟨Set.subset_inter (hA.1.trans Set.inter_subset_left) Set.Subset.rfl, hA.2⟩).trans <|
      le_iSup₂_of_le A hAfin.isClosed (le_iSup_of_le (hA.1.trans Set.inter_subset_right) le_rfl)
  · have hAinf : A.Infinite := hAfin
    rw [hAinf.encard_eq, ← ENat.iSup_natCast]
    refine iSup_le fun m ↦ ?_
    obtain ⟨B, hBA, hBcard⟩ := hAinf.exists_subset_card_eq m
    have hBsub : (B : Set X) ⊆ K ∩ S.iterDom (n - 1) := hBA.trans hA.1
    have hBsep : IsSeparated S (K ∩ (B : Set X)) n ε (B : Set X) :=
      ⟨Set.subset_inter (hBsub.trans Set.inter_subset_left) Set.Subset.rfl,
        fun x hx y hy hxy ↦ hA.2 x (hBA hx) y (hBA hy) hxy⟩
    have hm_eq : (m : ℕ∞) = (B : Set X).encard := by rw [Set.encard_coe_eq_coe_finsetCard, hBcard]
    exact hm_eq ▸ (encard_le_sepCard S hBsep).trans <| le_iSup₂_of_le (B : Set X)
      B.finite_toSet.isClosed (le_iSup_of_le (hBsub.trans Set.inter_subset_right) le_rfl)

/-- For `n ≥ 1`, `spanCard S n ε (K ∩ S.iterDom (n - 1)) ≤ sspanCard S n (ε / 2) K`. -/
theorem spanCard_inter_iterDom_le_sspanCard_half {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (K : Set X) :
    spanCard S n ε (K ∩ S.iterDom (n - 1)) ≤ sspanCard S n (ε / 2) K := by
  by_cases htop : sspanCard S n (ε / 2) K = ⊤
  · rw [htop]; exact le_top
  have hlt : sspanCard S n (ε / 2) K < ⊤ := lt_top_iff_ne_top.mpr htop
  have : Nonempty {F : Set X // IsClosed F ∧ F ⊆ S.iterDom (n - 1)} :=
    ⟨⟨∅, isClosed_empty, Set.empty_subset _⟩⟩
  have hEq : sspanCard S n (ε / 2) K =
      ⨆ (F : {F : Set X // IsClosed F ∧ F ⊆ S.iterDom (n - 1)}),
        spanCard S n (ε / 2) (K ∩ F.1) :=
    le_antisymm (iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun hFsub ↦
        le_iSup (fun G : {F : Set X // IsClosed F ∧ F ⊆ S.iterDom (n - 1)} ↦
          spanCard S n (ε / 2) (K ∩ G.1)) ⟨F, hF, hFsub⟩)
      (iSup_le fun ⟨F, hF, hFsub⟩ ↦ le_iSup₂_of_le F hF (le_iSup_of_le hFsub le_rfl))
  obtain ⟨⟨F, hFclosed, hFsub⟩, hFcard⟩ := ENat.exists_eq_iSup_of_lt_top (hEq ▸ hlt)
  rw [← hEq] at hFcard
  obtain ⟨B, hBspan, hBcard⟩ := exists_isSpanning_encard_eq S (hFcard.symm ▸ hlt)
  have hBspan_all : IsSpanning S (K ∩ S.iterDom (n - 1)) n ε B := by
    refine ⟨hBspan.1.trans (Set.inter_subset_inter_right K hFsub), fun y hy ↦ ?_⟩
    by_contra hfar; push Not at hfar
    have hyF_sep : ∀ x ∈ K ∩ F, ε / 2 < dynDist S n x y := fun x hx ↦ by
      by_contra hle; push Not at hle
      obtain ⟨b, hbB, hxb⟩ := hBspan.2 x hx
      have htri := dynDist_triangle_of_mem_iterDom S hn hy.2 (hFsub hx.2) (hFsub (hBspan.1 hbB).2)
      rw [dynDist_comm S n y x] at htri; linarith [hfar b hbB]
    have hKF₁ : K ∩ insert y F = insert y (K ∩ F) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      exact ⟨fun ⟨hzK, hz⟩ ↦ hz.elim Or.inl fun hzF ↦ Or.inr ⟨hzK, hzF⟩,
        fun hz ↦ hz.elim (fun h ↦ by subst h; exact ⟨hy.1, Or.inl rfl⟩)
          fun ⟨hzK, hzF⟩ ↦ ⟨hzK, Or.inr hzF⟩⟩
    have hF₁le : spanCard S n (ε / 2) (K ∩ insert y F) ≤ sspanCard S n (ε / 2) K :=
      le_iSup₂_of_le (insert y F) (Set.insert_eq y F ▸ isClosed_singleton.union hFclosed)
        (le_iSup_of_le (Set.insert_subset hy.2 hFsub) le_rfl)
    obtain ⟨C, hCspan, hCcard⟩ := exists_isSpanning_encard_eq S (lt_of_le_of_lt hF₁le hlt)
    have hyC : y ∈ C := by
      obtain ⟨c, hcC, hyc⟩ := hCspan.2 y ⟨hy.1, Set.mem_insert y F⟩
      rcases Set.mem_insert_iff.mp (hKF₁ ▸ hCspan.1 hcC) with rfl | hcKF
      · exact hcC
      · rw [dynDist_comm S] at hyc; linarith [hyF_sep c hcKF]
    have hC₁span : IsSpanning S (K ∩ F) n (ε / 2) (C \ {y}) :=
      ⟨fun _ hc ↦ (Set.mem_insert_iff.mp (hKF₁ ▸ hCspan.1 hc.1)).resolve_left hc.2, fun x hx ↦ by
        obtain ⟨c, hcC, hxc⟩ := hCspan.2 x (hKF₁ ▸ Set.mem_insert_of_mem y hx)
        exact ⟨c, ⟨hcC, by rintro rfl; linarith [hyF_sep x hx]⟩, hxc⟩⟩
    have hy_notMem : y ∉ C \ {y} := fun h ↦ h.2 rfl
    have hC₁_add : (C \ {y}).encard + 1 = C.encard := by
      rw [← Set.encard_insert_of_notMem hy_notMem, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hyC]
    have hBne : B.encard ≠ ⊤ := ne_of_lt (by rw [hBcard, hFcard]; exact hlt)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hBne
    have hle' : B.encard + 1 ≤ B.encard :=
      (add_le_add_left (hBcard ▸ spanCard_le_encard S hC₁span) 1).trans
        (hC₁_add.le.trans (by rw [hCcard, hBcard, hFcard]; exact hF₁le))
    rw [← hk] at hle'; norm_cast at hle'; omega
  exact (spanCard_le_encard S hBspan_all).trans (by rw [hBcard, hFcard])

/-- `sepCard S n ε (K ∩ S.iterDom (n - 1)) ≤ sepCard S n ε (K ∩ closure (S.iterDom (n - 1)))`. -/
theorem sepCard_inter_iterDom_le_closure (n : ℕ) (ε : ℝ) (K : Set X) :
    sepCard S n ε (K ∩ S.iterDom (n - 1)) ≤ sepCard S n ε (K ∩ closure (S.iterDom (n - 1))) :=
  sepCard_mono_subset S (Set.inter_subset_inter_right K subset_closure)

/-- For open `K`, `n ≥ 1`, and `ε > 0`,
`sepCard S n ε (K ∩ closure (S.iterDom (n - 1))) ≤ sepCard S n (ε / 2) (K ∩ S.iterDom (n - 1))`. -/
theorem sepCard_inter_closure_le_half {K : Set X} (hK_open : IsOpen K) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    sepCard S n ε (K ∩ closure (S.iterDom (n - 1))) ≤
      sepCard S n (ε / 2) (K ∩ S.iterDom (n - 1)) := by
  refine (sepCard_le_iff S).mpr fun A hA ↦ ?_
  choose f hf_mem hf_dom using fun a : A ↦ mem_closure_iff.mp (hA.1 a.2).2
    (dynBall S a.1 n (ε / 4) ∩ K) ((isOpen_dynBall S a.1 n (ε / 4)).inter hK_open)
    ⟨self_mem_dynBall S a.1 n (by positivity), (hA.1 a.2).1⟩
  have hdist_f : ∀ a b : A, a ≠ b → ε / 2 < dynDist S n (f a) (f b) := fun a b hab ↦ by
    obtain ⟨i, hia, hib, hdist⟩ :=
      (lt_dynDist_iff S hn).mp (hA.2 a.1 a.2 b.1 b.2 fun h ↦ hab (Subtype.ext h))
    have hlt_n : i < n := ((mem_orbitDomainIndices S).mp hia).1
    have hda : dist (S.toFun^[i] a.1) (S.toFun^[i] (f a)) < ε / 4 := by
      rw [dist_comm]; exact ((mem_dynBall_iff S).mp (hf_mem a).1 i hia).2
    have hdb : dist (S.toFun^[i] (f b)) (S.toFun^[i] b.1) < ε / 4 :=
      ((mem_dynBall_iff S).mp (hf_mem b).1 i hib).2
    have htri := dist_triangle4 (S.toFun^[i] a.1) (S.toFun^[i] (f a)) (S.toFun^[i] (f b))
      (S.toFun^[i] b.1)
    exact (show ε / 2 < dist (S.toFun^[i] (f a)) (S.toFun^[i] (f b)) by linarith).trans_le
      (dist_iter_le_dynDist S
        (orbitDomainIndices_eq_range_of_mem S (hf_dom a) ▸ Finset.mem_range.mpr hlt_n)
        (orbitDomainIndices_eq_range_of_mem S (hf_dom b) ▸ Finset.mem_range.mpr hlt_n))
  have hinj : Function.Injective f := fun a b heq ↦ by
    by_contra hab; have hlt := hdist_f a b hab; rw [heq, dynDist_self S] at hlt; linarith
  have hBsep : IsSeparated S (K ∩ S.iterDom (n - 1)) n (ε / 2) (Set.range f) :=
    ⟨by rintro _ ⟨a, rfl⟩; exact ⟨(hf_mem a).2, hf_dom a⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne; exact hdist_f a b fun hab ↦ hne (congrArg f hab)⟩
  have hcard : A.encard = (Set.range f).encard := by rw [hinj.encard_range, ENat.card_coe_set_eq]
  exact hcard ▸ encard_le_sepCard S hBsep

/-- For open `K` and `n ≥ 1`,
`spanCard S n ε (K ∩ closure (S.iterDom (n - 1))) ≤ spanCard S n ε (K ∩ S.iterDom (n - 1))`. -/
theorem spanCard_inter_closure_le_iterDom {K : Set X} (hK_open : IsOpen K) {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) :
    spanCard S n ε (K ∩ closure (S.iterDom (n - 1))) ≤ spanCard S n ε (K ∩ S.iterDom (n - 1)) := by
  by_cases htop : spanCard S n ε (K ∩ S.iterDom (n - 1)) = ⊤
  · rw [htop]; exact le_top
  have hlt : spanCard S n ε (K ∩ S.iterDom (n - 1)) < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨B, hBspan, hBcard⟩ := exists_isSpanning_encard_eq S hlt
  have : Finite B := (Set.encard_lt_top_iff.mp (hBcard.symm ▸ hlt)).to_subtype
  have hBspan_cl : IsSpanning S (K ∩ closure (S.iterDom (n - 1))) n ε B := by
    refine ⟨hBspan.1.trans (Set.inter_subset_inter_right K subset_closure), fun x hx ↦ ?_⟩
    choose xSeq hxSeq_mem hxSeq_dom using fun m : ℕ ↦ mem_closure_iff.mp hx.2
      (dynBall S x n (1 / ((m : ℝ) + 1)) ∩ K) ((isOpen_dynBall S x n _).inter hK_open)
      ⟨self_mem_dynBall S x n (by positivity), hx.1⟩
    choose bSeq hbSeq_B hbSeq_dist using
      fun m : ℕ ↦ hBspan.2 (xSeq m) ⟨(hxSeq_mem m).2, hxSeq_dom m⟩
    obtain ⟨⟨b, hbB⟩, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ (⟨bSeq m, hbSeq_B m⟩ : B))
    refine ⟨b, hbB, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    have hinf_set : {m : ℕ | (⟨bSeq m, hbSeq_B m⟩ : B) = ⟨b, hbB⟩}.Infinite :=
      Set.infinite_coe_iff.mp hinf
    obtain ⟨m, hm_fib, hm_not⟩ := hinf_set.exists_notMem_finite (Set.finite_le_nat N)
    have hdx_xm := dynDist_lt_of_mem_dynBall S hn (hxSeq_mem m).1
    have hbm : bSeq m = b := congrArg Subtype.val hm_fib
    have hxm_b : dynDist S n (xSeq m) b ≤ ε := hbm ▸ hbSeq_dist m
    have htri : dynDist S n x b ≤ dynDist S n x (xSeq m) + dynDist S n (xSeq m) b :=
      (dynDist_le_iff S hn).mpr fun i hix hib ↦
        let hixm := orbitDomainIndices_eq_range_of_mem S (hxSeq_dom m) ▸
          Finset.mem_range.mpr ((mem_orbitDomainIndices S).mp hix).1
        (dist_triangle _ (S.toFun^[i] (xSeq m)) _).trans
          (add_le_add (dist_iter_le_dynDist S hix hixm) (dist_iter_le_dynDist S hixm hib))
    have hinv_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (not_le.mp hm_not).le)
    linarith
  exact hBcard ▸ spanCard_le_encard S hBspan_cl

end SeparatedSpanning

/-! ### 5. Metric Entropy, Equivalent Formulations, and Step Monotonicity -/

section MetricEntropy

variable {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)

/-- Scale-`ε` metric entropy `h_ε(S, K) = limsup_{n → ∞} cardLog (ssepCard n ε K) / n` in `ℝ≥0∞`. -/
noncomputable def metricScaleEntropy (K : Set X) (ε : ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ cardLog (ssepCard S n ε K) / (n : ℝ≥0∞)) Filter.atTop
theorem metricScaleEntropy_def (K : Set X) (ε : ℝ) :
    metricScaleEntropy S K ε =
      Filter.limsup (fun n : ℕ ↦ cardLog (ssepCard S n ε K) / (n : ℝ≥0∞)) Filter.atTop := rfl

/-- Metric entropy of `S` on `K ⊆ X`, defined as `⨆ ε > 0, h_ε(S, K)`. -/
noncomputable def metricCompactEntropy (K : Set X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), metricScaleEntropy S K ε
theorem metricCompactEntropy_def (K : Set X) :
    metricCompactEntropy S K = ⨆ (ε : ℝ) (_ : 0 < ε), metricScaleEntropy S K ε := rfl

/-- Metric entropy of `S`, defined as `⨆ K compact, metricCompactEntropy S K`. -/
noncomputable def metricEntropy : ℝ≥0∞ :=
  ⨆ (K : Set X) (_ : IsCompact K), metricCompactEntropy S K
theorem metricEntropy_def :
    metricEntropy S = ⨆ (K : Set X) (_ : IsCompact K), metricCompactEntropy S K := rfl
theorem metricScaleEntropy_antitone_eps (K : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    metricScaleEntropy S K ε₂ ≤ metricScaleEntropy S K ε₁ :=
  Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (cardLog_mono (ssepCard_antitone_eps S hε K)) (n : ℝ≥0∞)

/-- As `ε → 0⁺`, `metricScaleEntropy S K ε` converges to `metricCompactEntropy S K`. -/
theorem tendsto_metricScaleEntropy_metricCompactEntropy (K : Set X) :
    Filter.Tendsto (metricScaleEntropy S K) (𝓝[>] 0) (𝓝 (metricCompactEntropy S K)) :=
  have hanti : Antitone (metricScaleEntropy S K) :=
    fun _ _ h ↦ metricScaleEntropy_antitone_eps S K h
  by simpa [metricCompactEntropy, sSup_image] using hanti.tendsto_nhdsGT (0 : ℝ)
theorem metricCompactEntropy_mono {K L : Set X} (h : K ⊆ L) :
    metricCompactEntropy S K ≤ metricCompactEntropy S L :=
  iSup₂_mono fun _ _ ↦ Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (cardLog_mono (ssepCard_mono_subset S h)) (n : ℝ≥0∞)
theorem metricCompactEntropy_le_metricEntropy {K : Set X} (hK : IsCompact K) :
    metricCompactEntropy S K ≤ metricEntropy S := le_iSup₂_of_le K hK le_rfl

/-- Equivalent formulation of `metricCompactEntropy S K` via `sspanCard S`. -/
theorem metricCompactEntropy_eq_sspan (K : Set X) :
    metricCompactEntropy S K =
      ⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.limsup (fun n : ℕ ↦ cardLog (sspanCard S n ε K) / (n : ℝ≥0∞)) Filter.atTop := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_)
    (iSup₂_mono fun ε hε ↦ Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun _ ↦
      ENNReal.div_le_div_right (cardLog_mono (sspanCard_le_ssepCard S hε.le K)) _)
  refine (Filter.limsup_le_limsup ?_).trans (le_iSup₂_of_le (ε / 2) (half_pos hε) le_rfl)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact ENNReal.div_le_div_right (cardLog_mono (ssepCard_le_sspanCard_half S hn ε K)) _

/-- Equivalent formulation of `metricCompactEntropy S K` via `K ∩ S.iterDom (n - 1)`. -/
theorem metricCompactEntropy_eq_sep_iterDom (K : Set X) :
    metricCompactEntropy S K =
      ⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.limsup (fun n : ℕ ↦ cardLog (sepCard S n ε (K ∩ S.iterDom (n - 1))) / (n : ℝ≥0∞))
          Filter.atTop := by
  simp_rw [metricCompactEntropy, metricScaleEntropy, ssepCard_eq_sepCard_inter_iterDom S]

/-- For open `K`, `metricCompactEntropy S K` equals the closure-based formulation. -/
theorem metricCompactEntropy_eq_sep_closure_of_isOpen {K : Set X} (hK_open : IsOpen K) :
    metricCompactEntropy S K =
      ⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.limsup
          (fun n : ℕ ↦ cardLog (sepCard S n ε (K ∩ closure (S.iterDom (n - 1)))) / (n : ℝ≥0∞))
          Filter.atTop := by
  rw [metricCompactEntropy_eq_sep_iterDom S]
  refine le_antisymm
    (iSup₂_mono fun ε _ ↦ Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun n ↦
      ENNReal.div_le_div_right (cardLog_mono (sepCard_inter_iterDom_le_closure S n ε K)) _)
    (iSup₂_le fun ε hε ↦ ?_)
  refine (Filter.limsup_le_limsup ?_).trans (le_iSup₂_of_le (ε / 2) (half_pos hε) le_rfl)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact ENNReal.div_le_div_right (cardLog_mono (sepCard_inter_closure_le_half S hK_open hn hε)) _

/-- If `X` has a topological basis `B` of compact open sets, then `metricEntropy S` equals the
supremum of `metricCompactEntropy S K` over compact open sets `K ⊆ X`. -/
theorem metricEntropy_eq_iSup_compactOpen {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hB_comp : ∀ U ∈ B, IsCompact U) :
    metricEntropy S =
      ⨆ (K : Set X) (_ : IsCompact K) (_ : IsOpen K), metricCompactEntropy S K := by
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_)
    (iSup_le fun _ ↦ iSup_le fun hK ↦ iSup_le fun _ ↦ metricCompactEntropy_le_metricEntropy S hK)
  obtain ⟨t, htB, htfin, hKsub⟩ := hK.elim_finite_subcover_image (fun U hU ↦ hB.isOpen hU)
    fun x _ ↦ let ⟨U, hUB, hxU, _⟩ := hB.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      Set.mem_biUnion hUB hxU
  exact (metricCompactEntropy_mono S hKsub).trans <|
    le_iSup₂_of_le (⋃ U ∈ t, U) (htfin.isCompact_biUnion fun U hU ↦ hB_comp U (htB hU))
      (le_iSup_of_le (isOpen_biUnion fun U hU ↦ hB.isOpen (htB hU)) le_rfl)

/-- Under `HasDenseNextDomain S`, `ssepCard S n ε K ≤ ssepCard S (n + 1) ε K` for compact open `K`.
-/
theorem ssepCard_mono_succ (h : HasDenseNextDomain S) {K : Set X} (hK_comp : IsCompact K)
    (hK_open : IsOpen K) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ssepCard S n ε K ≤ ssepCard S (n + 1) ε K := by
  classical
  refine iSup_le fun F ↦ iSup_le fun hF_closed ↦ iSup_le fun hF_sub ↦ ?_
  have hfin := sepCard_lt_top_of_isCompact_inter_isClosed S hK_comp hF_closed hF_sub hn hε
  obtain ⟨A, hAsep, hAcard⟩ := exists_isSeparated_encard_eq S hfin
  have hAfin : A.Finite := Set.encard_lt_top_iff.mp (hAcard.symm ▸ hfin)
  let U : X → X → Set X := fun a b ↦ if h : a ∈ A ∧ b ∈ A ∧ a ≠ b then
    (exists_open_nhds_dynDist_gt S hn (hAsep.2 a h.1 b h.2.1 h.2.2)).choose else Set.univ
  let W : X → X → Set X := fun a b ↦ if h : a ∈ A ∧ b ∈ A ∧ a ≠ b then
    (exists_open_nhds_dynDist_gt S hn (hAsep.2 a h.1 b h.2.1 h.2.2)).choose_spec.choose
    else Set.univ
  have hspec : ∀ a b, (hab : a ∈ A ∧ b ∈ A ∧ a ≠ b) → IsOpen (U a b) ∧ IsOpen (W a b) ∧
      a ∈ U a b ∧ b ∈ W a b ∧ ∀ z₁ ∈ U a b, ∀ z₂ ∈ W a b, ε < dynDist S n z₁ z₂ :=
    fun a b hab ↦ by simpa only [U, W, dite_eq_left hab] using
      (exists_open_nhds_dynDist_gt S hn (hAsep.2 a hab.1 b hab.2.1 hab.2.2)).choose_spec.choose_spec
  let V : X → Set X := fun a ↦ K ∩ (⋂ b ∈ A, U a b) ∩ (⋂ b ∈ A, W b a)
  have hVopen : ∀ a ∈ A, IsOpen (V a) := fun a ha ↦
    (hK_open.inter (hAfin.isOpen_biInter fun b hb ↦
      if hab : a = b then by simp [U, hab] else (hspec a b ⟨ha, hb, hab⟩).1)).inter
      (hAfin.isOpen_biInter fun b hb ↦
        if hba : b = a then by simp [W, hba] else (hspec b a ⟨hb, ha, hba⟩).2.1)
  have hVmem : ∀ a ∈ A, a ∈ V a := fun a ha ↦ ⟨⟨(hAsep.1 ha).1, Set.mem_iInter₂.mpr fun b hb ↦
    if hab : a = b then by simp [U, hab] else (hspec a b ⟨ha, hb, hab⟩).2.2.1⟩,
    Set.mem_iInter₂.mpr fun b hb ↦
      if hba : b = a then by simp [W, hba] else (hspec b a ⟨hb, ha, hba⟩).2.2.2.1⟩
  choose w hwV hwdom using fun a : A ↦
    h n hn a.1 (hF_sub (hAsep.1 a.2).2) (V a.1) (hVopen a.1 a.2) (hVmem a.1 a.2)
  have hdist_w : ∀ a b : A, a ≠ b → ε < dynDist S (n + 1) (w a) (w b) := fun a b hab ↦
    ((hspec a.1 b.1 ⟨a.2, b.2, fun heq ↦ hab (Subtype.ext heq)⟩).2.2.2.2 (w a)
      (Set.mem_iInter₂.mp (hwV a).1.2 b.1 b.2) (w b)
      (Set.mem_iInter₂.mp (hwV b).2 a.1 a.2)).trans_le (dynDist_mono_n S (Nat.le_succ n) _ _)
  have hinj : Function.Injective w := fun a b heq ↦ by
    by_contra hab; have hlt := hdist_w a b hab; rw [heq, dynDist_self S] at hlt; linarith
  have : Finite A := hAfin.to_subtype
  have hWsep : IsSeparated S (K ∩ Set.range w) (n + 1) ε (Set.range w) :=
    ⟨Set.subset_inter (by rintro _ ⟨a, rfl⟩; exact (hwV a).1.1) Set.Subset.rfl,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne; exact hdist_w a b fun hab ↦ hne (congrArg w hab)⟩
  have hcard : A.encard = (Set.range w).encard := by rw [hinj.encard_range, ENat.card_coe_set_eq]
  rw [← hAcard, hcard]
  exact (encard_le_sepCard S hWsep).trans <| le_iSup₂_of_le (Set.range w)
    (Set.finite_range w).isClosed (le_iSup_of_le (by rintro _ ⟨a, rfl⟩; exact hwdom a) le_rfl)

end MetricEntropy
end DR

/-! ### 6. Metric Equivalence, Metric Invariance, and Uniform Conjugacy -/

section MetricEquivalence

/-- Two metrics `m₁`, `m₂` are *continuously equivalent* if `id` is continuous both ways. -/
def MetricsContinuouslyEquiv {X : Type*} (m₁ m₂ : MetricSpace X) : Prop :=
  @Continuous X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace id ∧
    @Continuous X X m₂.toUniformSpace.toTopologicalSpace m₁.toUniformSpace.toTopologicalSpace id
theorem metricsContinuouslyEquiv_def {X : Type*} (m₁ m₂ : MetricSpace X) :
    MetricsContinuouslyEquiv m₁ m₂ = (@Continuous X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id ∧ @Continuous X X
      m₂.toUniformSpace.toTopologicalSpace m₁.toUniformSpace.toTopologicalSpace id) := rfl
@[simp, grind =] theorem metricsContinuouslyEquiv_iff {X : Type*} {m₁ m₂ : MetricSpace X} :
    MetricsContinuouslyEquiv m₁ m₂ ↔ @Continuous X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id ∧ @Continuous X X
      m₂.toUniformSpace.toTopologicalSpace m₁.toUniformSpace.toTopologicalSpace id := Iff.rfl
/-- Continuously equivalent metrics induce the same topology on `X`. -/
theorem MetricsContinuouslyEquiv.toTopologicalSpace_eq {X : Type*} {m₁ m₂ : MetricSpace X}
    (h : MetricsContinuouslyEquiv m₁ m₂) :
    m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
  TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ @Continuous.isOpen_preimage X X m₂.toUniformSpace.toTopologicalSpace
        m₁.toUniformSpace.toTopologicalSpace id h.2 s hs,
      fun hs ↦ @Continuous.isOpen_preimage X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace id h.1 s hs⟩
/-- `m₂` is *uniformly continuous w.r.t.* `m₁` if `id : (X, m₁) → (X, m₂)` is uniformly continuous.
-/
def MetricUniformlyContWrt {X : Type*} (m₁ m₂ : MetricSpace X) : Prop :=
  @UniformContinuous X X m₁.toUniformSpace m₂.toUniformSpace id
theorem metricUniformlyContWrt_def {X : Type*} (m₁ m₂ : MetricSpace X) :
    MetricUniformlyContWrt m₁ m₂ =
      @UniformContinuous X X m₁.toUniformSpace m₂.toUniformSpace id := rfl
@[simp, grind =] theorem metricUniformlyContWrt_iff {X : Type*} {m₁ m₂ : MetricSpace X} :
    MetricUniformlyContWrt m₁ m₂ ↔
      @UniformContinuous X X m₁.toUniformSpace m₂.toUniformSpace id := Iff.rfl
/-- Two metrics `m₁`, `m₂` are *uniformly equivalent* if `id` is uniformly continuous both ways. -/
def MetricsUniformlyEquiv {X : Type*} (m₁ m₂ : MetricSpace X) : Prop :=
  MetricUniformlyContWrt m₁ m₂ ∧ MetricUniformlyContWrt m₂ m₁
theorem metricsUniformlyEquiv_def {X : Type*} (m₁ m₂ : MetricSpace X) :
    MetricsUniformlyEquiv m₁ m₂ = (MetricUniformlyContWrt m₁ m₂ ∧ MetricUniformlyContWrt m₂ m₁) :=
  rfl
@[simp, grind =] theorem metricsUniformlyEquiv_iff {X : Type*} {m₁ m₂ : MetricSpace X} :
    MetricsUniformlyEquiv m₁ m₂ ↔ MetricUniformlyContWrt m₁ m₂ ∧ MetricUniformlyContWrt m₂ m₁ :=
  Iff.rfl
/-- Uniformly equivalent metrics induce the same topology on `X`. -/
theorem MetricsUniformlyEquiv.toTopologicalSpace_eq {X : Type*} {m₁ m₂ : MetricSpace X}
    (h : MetricsUniformlyEquiv m₁ m₂) :
    m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
  MetricsContinuouslyEquiv.toTopologicalSpace_eq
    ⟨@UniformContinuous.continuous X X m₁.toUniformSpace m₂.toUniformSpace id h.1,
      @UniformContinuous.continuous X X m₂.toUniformSpace m₁.toUniformSpace id h.2⟩
end MetricEquivalence
namespace DR
section MetricInvariance
/-- Uniformly continuous conjugacies decrease `metricCompactEntropy` via preimage `φ.symm '' L`. -/
theorem metricCompactEntropy_le_of_uniformContinuous_conjugacy {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (hconj : IsConjugacy S T φ) (hφ : UniformContinuous φ) (L : Set Y) :
    metricCompactEntropy T L ≤ metricCompactEntropy S (φ.symm '' L) := by
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hφ ε hε
  have hsep_le : ∀ n ≥ 1, ssepCard T n ε L ≤ ssepCard S n (δ / 2) (φ.symm '' L) := fun n hn ↦ by
    rw [ssepCard_eq_sepCard_inter_iterDom T, ssepCard_eq_sepCard_inter_iterDom S, sepCard_le_iff T]
    intro B hB
    have hAsep : IsSeparated S ((φ.symm '' L) ∩ S.iterDom (n - 1)) n (δ / 2) (φ.symm '' B) :=
      ⟨by rintro _ ⟨y, hyB, rfl⟩
          exact ⟨⟨y, (hB.1 hyB).1, rfl⟩, (hconj.symm.mem_iterDom_iff (n - 1)).mpr (hB.1 hyB).2⟩,
       by rintro _ ⟨y₁, hy₁B, rfl⟩ _ ⟨y₂, hy₂B, rfl⟩ hne
          obtain ⟨i, hi₁, hi₂, hdist⟩ := (lt_dynDist_iff T hn).mp
            (hB.2 y₁ hy₁B y₂ hy₂B fun h ↦ hne (congrArg φ.symm h))
          have hlt_n : i < n := ((mem_orbitDomainIndices T).mp hi₁).1
          have hx₁ := (hconj.symm.mem_iterDom_iff i).mpr ((mem_orbitDomainIndices T).mp hi₁).2
          have hx₂ := (hconj.symm.mem_iterDom_iff i).mpr ((mem_orbitDomainIndices T).mp hi₂).2
          have heq₁ : T.toFun^[i] y₁ = φ (S.toFun^[i] (φ.symm y₁)) := by
            simpa only [Function.comp_apply, φ.apply_symm_apply] using hconj.eqOn_iter i hx₁
          have heq₂ : T.toFun^[i] y₂ = φ (S.toFun^[i] (φ.symm y₂)) := by
            simpa only [Function.comp_apply, φ.apply_symm_apply] using hconj.eqOn_iter i hx₂
          rw [heq₁, heq₂] at hdist
          have hdist_x : δ / 2 < dist (S.toFun^[i] (φ.symm y₁)) (S.toFun^[i] (φ.symm y₂)) := by
            by_contra hle; push Not at hle
            exact not_lt_of_gt hdist (huc (lt_of_le_of_lt hle (half_lt_self hδ)))
          exact hdist_x.trans_le (dist_iter_le_dynDist S
            ((mem_orbitDomainIndices S).mpr ⟨hlt_n, hx₁⟩)
            ((mem_orbitDomainIndices S).mpr ⟨hlt_n, hx₂⟩))⟩
    exact (φ.symm.injective.encard_image B).symm ▸ encard_le_sepCard S hAsep
  refine (Filter.limsup_le_limsup ?_).trans (le_iSup₂_of_le (δ / 2) (half_pos hδ) le_rfl)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact ENNReal.div_le_div_right (cardLog_mono (hsep_le n hn)) (n : ℝ≥0∞)
/-- A uniformly continuous conjugacy `φ : X ≃ₜ Y` satisfies `metricEntropy T ≤ metricEntropy S`. -/
theorem metricEntropy_le_of_uniformContinuous_conjugacy {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (hconj : IsConjugacy S T φ) (hφ : UniformContinuous φ) : metricEntropy T ≤ metricEntropy S :=
  iSup₂_le fun L hL ↦ (metricCompactEntropy_le_of_uniformContinuous_conjugacy hconj hφ L).trans
    (metricCompactEntropy_le_metricEntropy S (hL.image φ.symm.continuous))
/-- Metric entropy is invariant under bi-uniformly continuous conjugacies. -/
theorem metricEntropy_eq_of_uniformConjugacy {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (hconj : IsConjugacy S T φ) (hφ : UniformContinuous φ) (hφ_inv : UniformContinuous φ.symm) :
    metricEntropy S = metricEntropy T :=
  le_antisymm (metricEntropy_le_of_uniformContinuous_conjugacy hconj.symm hφ_inv)
    (metricEntropy_le_of_uniformContinuous_conjugacy hconj hφ)
/-- Metric entropy is invariant under uniformly equivalent metrics on `X`. -/
theorem metricEntropy_eq_of_metricsUniformlyEquiv {X : Type*} {m₁ m₂ : MetricSpace X}
    (h : MetricsUniformlyEquiv m₁ m₂)
    {S₁ : @DeaconuRenaultMap X m₁.toUniformSpace.toTopologicalSpace}
    {S₂ : @DeaconuRenaultMap X m₂.toUniformSpace.toTopologicalSpace}
    (hdom : @DeaconuRenaultMap.dom X m₁.toUniformSpace.toTopologicalSpace S₁ =
      @DeaconuRenaultMap.dom X m₂.toUniformSpace.toTopologicalSpace S₂)
    (hfun : Set.EqOn (@DeaconuRenaultMap.toFun X m₁.toUniformSpace.toTopologicalSpace S₁)
      (@DeaconuRenaultMap.toFun X m₂.toUniformSpace.toTopologicalSpace S₂)
      (@DeaconuRenaultMap.dom X m₁.toUniformSpace.toTopologicalSpace S₁)) :
    @metricEntropy X m₁ S₁ = @metricEntropy X m₂ S₂ := by
  let φ : @Homeomorph X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk X X m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace
      (Equiv.refl X)
      (@UniformContinuous.continuous X X m₁.toUniformSpace m₂.toUniformSpace id h.1)
      (@UniformContinuous.continuous X X m₂.toUniformSpace m₁.toUniformSpace id h.2)
  exact @metricEntropy_eq_of_uniformConjugacy X X m₁ m₂ S₁ S₂ φ
    ⟨fun x hx ↦ ⟨hdom ▸ hx, (hfun hx).symm⟩, fun y hy ↦ ⟨hdom.symm ▸ hy, hfun (hdom.symm ▸ hy)⟩⟩
    h.1 h.2
/-- Transporting a system to a uniformly equivalent metric preserves its metric entropy. -/
theorem metricEntropy_ofTopologyEq_eq {X : Type*} {m₁ m₂ : MetricSpace X}
    (h : MetricsUniformlyEquiv m₁ m₂)
    (S : @DeaconuRenaultMap X m₁.toUniformSpace.toTopologicalSpace) :
    @metricEntropy X m₁ S = @metricEntropy X m₂ (ofTopologyEq h.toTopologicalSpace_eq S) :=
  metricEntropy_eq_of_metricsUniformlyEquiv h (ofTopologyEq_dom h.toTopologicalSpace_eq S).symm
    fun _ _ ↦ (congrFun (ofTopologyEq_toFun h.toTopologicalSpace_eq S) _).symm
end MetricInvariance
end DR
end Papers.arxiv_2301_09238
