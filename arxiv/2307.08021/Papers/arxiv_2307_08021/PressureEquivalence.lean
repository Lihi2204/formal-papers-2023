module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08021.BasicProperties

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Equivalence and Open-Cover Localization of Weighted Topological Pressure

Formalization of Proposition 2.3 and Theorem 2.5 of Fangzhou Cai, *Local weighted topological
pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024), under standard Lean axioms:

1. **Proposition 2.3** (`\label{pro2.3}`, citing Feng–Huang Proposition 3.5): equivalence of
   $\mathbf{a}$-weighted topological pressure and average $\mathbf{a}$-weighted topological
   pressure via scale comparison $P^{\mathbf{a}}(T_1, Z, 6\varepsilon, f) \le
   P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f) \le P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$.
2. **Theorem 2.5**: supremum and small-diameter limit representations of both
   $P^{\mathbf{a}}(Z, f)$ and $P_W^{\mathbf{a}}(Z, f)$ in terms of open-cover local weighted
   topological pressures $P^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f)$ and
   $P_W^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f)$.

## Main declarations

- `Papers.arxiv_2307_08021.avgWeightedScalePressure_le_weightedScalePressure`,
  `Papers.arxiv_2307_08021.weightedScalePressure_six_mul_le_avgWeightedScalePressure`,
  `Papers.arxiv_2307_08021.weightedPressure_eq_avgWeightedPressure`: Proposition 2.3.
- `Papers.arxiv_2307_08021.coverDiam`, `Papers.arxiv_2307_08021.maxCoverDiam`,
  `Papers.arxiv_2307_08021.weightedPressure_eq_iSup_localWeightedPressure`,
  `Papers.arxiv_2307_08021.weightedPressure_eq_iSup_finite_localWeightedPressure`,
  `Papers.arxiv_2307_08021.tendsto_localWeightedPressure_small_diam`,
  `Papers.arxiv_2307_08021.avgWeightedPressure_eq_iSup_avgLocalWeightedPressure`,
  `Papers.arxiv_2307_08021.avgWeightedPressure_eq_iSup_finite_avgLocalWeightedPressure`,
  `Papers.arxiv_2307_08021.tendsto_avgLocalWeightedPressure_small_diam`,
  `Papers.arxiv_2307_08021.weightedPressure_eq_local_and_avg_identities`: Theorem 2.5.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 216–218 (Proposition 2.3):
  `avgWeightedScalePressure_le_weightedScalePressure`,
  `weightedScalePressure_six_mul_le_avgWeightedScalePressure`,
  `weightedPressure_eq_avgWeightedPressure`.
- Lines 255–275 (Theorem 2.5):
  `coverDiam`, `maxCoverDiam`, `neBot_comap_maxCoverDiam`,
  `localWeightedPressure_le_weightedScalePressure_of_lebesgue`,
  `weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt`,
  `avgLocalWeightedPressure_le_avgWeightedScalePressure_of_lebesgue`,
  `avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt`,
  `weightedPressure_eq_iSup_localWeightedPressure`,
  `weightedPressure_eq_iSup_finite_localWeightedPressure`,
  `tendsto_localWeightedPressure_small_diam`,
  `avgWeightedPressure_eq_iSup_avgLocalWeightedPressure`,
  `avgWeightedPressure_eq_iSup_finite_avgLocalWeightedPressure`,
  `tendsto_avgLocalWeightedPressure_small_diam`,
  `weightedPressure_eq_local_and_avg_identities`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Private Helpers for `EReal` Thresholds and Finite/Countable Sums -/

private lemma sInf_coe_zero_le_of_le {M₁ M₂ : ℝ → ℝ≥0∞} (hle : ∀ s : ℝ, M₁ s ≤ M₂ s) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} ≤
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0} := by
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  exact sInf_le ⟨s, rfl, nonpos_iff_eq_zero.mp (hs ▸ hle s)⟩

private lemma tsum_finsetSum_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' j : ℕ, g i j) = ∑' j : ℕ, ∑ i ∈ s, g i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    exact tsum_congr fun j ↦ (Finset.sum_insert (f := fun i ↦ g i j) ha).symm

private lemma sum_telescoping_half (R : ℕ) :
    (∑ r ∈ Finset.range R,
      (1 : ℝ) / (2 * ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) =
      (1 : ℝ) / 2 - (1 : ℝ) / (2 * ((R + 1 : ℕ) : ℝ)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (R : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (R : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ### Section 1: Proposition 2.3 (Weighted vs. Average Weighted Pressure) -/

/-- For any scale $\varepsilon$, $W_{N,\varepsilon}^{\mathbf{a},s}(Z, f) \le
\Lambda_{N,\varepsilon}^{\mathbf{a},s}(Z, f)$, since every unweighted Bowen cover gives a weighted
Bowen cover with unit weights $c_j = 1$. -/
lemma avgWeightedPressurePremeasure_le_weightedPressurePremeasure {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (Z : Set (X 0)) (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a Z s N ε f ≤
      weightedPressurePremeasure T τ a Z s N ε f := by
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressureFnPremeasure_def,
    weightedPressurePremeasure_def]
  refine le_iInf₂ fun c hc ↦ ?_
  rw [isBowenSubcover_iff] at hc
  let c' : ℕ → Option (ℕ × Set (X 0) × ℝ) :=
    fun j ↦ (c j).map fun p ↦ (p.1, p.2, (1 : ℝ))
  have hc' : IsWeightedBowenCover T τ a (Z.indicator fun _ ↦ (1 : ℝ)) N ε c' := by
    rw [isWeightedBowenCover_iff]
    refine ⟨fun j n A w hj ↦ ?_, fun x ↦ ?_⟩
    · cases hcj : c j with
      | none => simp [c', hcj] at hj
      | some p =>
        simp only [c', hcj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl, rfl⟩ := hj
        obtain ⟨hn, hne, hm, hx⟩ := hc.1 j p.1 p.2 hcj
        exact ⟨hn, zero_lt_one, hne, hm, hx⟩
    · by_cases hxZ : x ∈ Z
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc.2 hxZ)
        cases hcj : c j with
        | none => simp [hcj] at hj
        | some p =>
          simp only [hcj, Option.elim_some] at hj
          have h1 : (1 : ℝ≥0∞) ≤
              Option.elim (c' j) 0
                (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) x) := by
            simp [c', hcj, Set.indicator_of_mem hj]
          have h2 : Option.elim (c' j) (0 : ℝ≥0∞)
              (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) x) ≤
              ∑' k : ℕ, Option.elim (c' k) (0 : ℝ≥0∞)
                (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) x) :=
            le_tsum (fun k ↦ Option.elim (c' k) (0 : ℝ≥0∞)
              (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) x)) j
          simpa [Set.indicator_of_mem hxZ] using h1.trans h2
      · simp [Set.indicator_of_notMem hxZ]
  refine (iInf₂_le_of_le c' hc' le_rfl).trans_eq ?_
  refine tsum_congr fun j ↦ ?_
  cases hcj : c j with
  | none => simp [c', hcj]
  | some p => simp [c', hcj]

/-- **Proposition 2.3 (Upper Scale Inequality)**:
$P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f) \le P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$. -/
theorem avgWeightedScalePressure_le_weightedScalePressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (Z : Set (X 0)) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z ε f ≤ weightedScalePressure T τ a Z ε f := by
  rw [avgWeightedScalePressure_def, weightedScalePressure_def]
  refine sInf_coe_zero_le_of_le fun s ↦ ?_
  rw [avgWeightedPressureMeasure_def, weightedPressureMeasure_def]
  exact iSup_mono fun N ↦
    avgWeightedPressurePremeasure_le_weightedPressurePremeasure T τ a Z s (N + 1) ε f

section WeightedVitali

private abbrev BowenCoord {m : ℕ} (a : Fin (m + 1) → ℝ) (n : ℕ) : Type :=
  Σ i : Fin (m + 1), Fin (weightedHorizon a i n)

private lemma bowenCoord_nonempty {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {n : ℕ} (hn : 1 ≤ n) : (Finset.univ : Finset (BowenCoord a n)).Nonempty := by
  have hpos : 0 < weightedHorizon a 0 n := by
    rw [weightedHorizon_zero_left]
    exact Nat.ceil_pos.mpr (mul_pos (isValidWeights_iff.mp ha).1 (Nat.cast_pos.mpr hn))
  exact ⟨⟨0, ⟨0, hpos⟩⟩, Finset.mem_univ _⟩

private noncomputable def weightedBowenDist {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) {n : ℕ} (hn : 1 ≤ n) (x y : X 0) : ℝ :=
  (Finset.univ : Finset (BowenCoord a n)).sup' (bowenCoord_nonempty ha hn) fun p ↦
    dist ((T p.1)^[p.2.1] (τ p.1 x)) ((T p.1)^[p.2.1] (τ p.1 y))

private lemma weightedBowenDist_lt_iff {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) {n : ℕ} (hn : 1 ≤ n)
    {x y : X 0} {r : ℝ} :
    weightedBowenDist T τ ha hn x y < r ↔ y ∈ weightedBowenBall T τ a n x r := by
  rw [weightedBowenDist, Finset.sup'_lt_iff, mem_weightedBowenBall_iff]
  constructor
  · intro h i j hj
    exact h ⟨i, ⟨j, hj⟩⟩ (Finset.mem_univ _)
  · rintro h ⟨i, j⟩ _
    exact h i j.1 j.2

private lemma weightedBowenDist_self {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) {n : ℕ} (hn : 1 ≤ n) (x : X 0) :
    weightedBowenDist T τ ha hn x x = 0 := by
  rw [weightedBowenDist]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp) ?_
  obtain ⟨p₀, hp₀⟩ := bowenCoord_nonempty ha hn
  exact (by simp : (0 : ℝ) = dist ((T p₀.1)^[p₀.2.1] (τ p₀.1 x))
    ((T p₀.1)^[p₀.2.1] (τ p₀.1 x))).trans_le
    (Finset.le_sup' (f := fun p : BowenCoord a n ↦
      dist ((T p.1)^[p.2.1] (τ p.1 x)) ((T p.1)^[p.2.1] (τ p.1 x))) hp₀)

private lemma weightedBowenDist_comm {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) {n : ℕ} (hn : 1 ≤ n) (x y : X 0) :
    weightedBowenDist T τ ha hn x y = weightedBowenDist T τ ha hn y x := by
  simp only [weightedBowenDist, dist_comm]

private lemma weightedBowenDist_triangle {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) {n : ℕ} (hn : 1 ≤ n) (x y z : X 0) :
    weightedBowenDist T τ ha hn x z ≤
      weightedBowenDist T τ ha hn x y + weightedBowenDist T τ ha hn y z := by
  rw [weightedBowenDist]
  refine Finset.sup'_le _ _ fun p hp ↦ (dist_triangle _ ((T p.1)^[p.2.1] (τ p.1 y)) _).trans
    (add_le_add
      (Finset.le_sup' (f := fun q : BowenCoord a n ↦
        dist ((T q.1)^[q.2.1] (τ q.1 x)) ((T q.1)^[q.2.1] (τ q.1 y))) hp)
      (Finset.le_sup' (f := fun q : BowenCoord a n ↦
        dist ((T q.1)^[q.2.1] (τ q.1 y)) ((T q.1)^[q.2.1] (τ q.1 z))) hp))

private lemma exists_maximal_separated_subset {α : Type*} (D : α → α → ℝ)
    (hself : ∀ x, D x x = 0) (hcomm : ∀ x y, D x y = D y x)
    (Y : Set α) {r : ℝ} (hr : 0 < r) :
    ∃ S ⊆ Y, S.Pairwise (fun u v ↦ r ≤ D u v) ∧ ∀ z ∈ Y, ∃ y ∈ S, D y z < r := by
  let ℱ : Set (Set α) := {S | S ⊆ Y ∧ S.Pairwise fun u v ↦ r ≤ D u v}
  obtain ⟨S, hS_max⟩ := zorn_subset ℱ fun C hC hchain ↦ by
    refine ⟨⋃₀ C, ⟨Set.sUnion_subset fun s hs ↦ (hC hs).1, fun u hu v hv huv ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s₁, hs₁, hus₁⟩ := Set.mem_sUnion.mp hu
    obtain ⟨s₂, hs₂, hvs₂⟩ := Set.mem_sUnion.mp hv
    rcases hchain.total hs₁ hs₂ with h12 | h21
    · exact (hC hs₂).2 (h12 hus₁) hvs₂ huv
    · exact (hC hs₁).2 hus₁ (h21 hvs₂) huv
  refine ⟨S, hS_max.prop.1, hS_max.prop.2, fun z hz ↦ ?_⟩
  by_cases hzS : z ∈ S
  · exact ⟨z, hzS, by rw [hself]; exact hr⟩
  · by_contra hno
    push Not at hno
    have hins_mem : insert z S ∈ ℱ := by
      refine ⟨Set.insert_subset hz hS_max.prop.1, ?_⟩
      rintro u (rfl | hu) v (rfl | hv) huv
      · exact absurd rfl huv
      · rw [hcomm]; exact hno v hv
      · exact hno u hu
      · exact hS_max.prop.2 hu hv huv
    exact hzS (hS_max.2 hins_mem (Set.subset_insert z S) (Set.mem_insert z S))

private lemma nat_cube_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * Real.exp (-δ * (n : ℝ)) ≤ 27 / δ ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℝ := δ * (n : ℝ) / 3
  have hu_pos : 0 < u := by positivity
  have hexp_ge : u ^ 3 ≤ Real.exp (δ * (n : ℝ)) := by
    have h1 : u ≤ Real.exp u := (lt_add_of_pos_right u zero_lt_one).le.trans (Real.add_one_le_exp u)
    have h3 : (Real.exp u) ^ 3 = Real.exp (δ * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring
    exact (pow_le_pow_left₀ hu_pos.le h1 3).trans_eq h3
  have hprod : (n : ℝ) ^ 3 * Real.exp (-δ * (n : ℝ)) =
      (27 / δ ^ 3) * (u ^ 3 * Real.exp (-(δ * (n : ℝ)))) := by
    dsimp [u]; field_simp [hδ.ne']; ring
  have hle1 : u ^ 3 * Real.exp (-(δ * (n : ℝ))) ≤ 1 := by
    calc u ^ 3 * Real.exp (-(δ * (n : ℝ)))
        ≤ Real.exp (δ * (n : ℝ)) * Real.exp (-(δ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hprod]
  exact mul_le_of_le_one_right (by positivity) hle1

/-- **Proposition 2.3 (Feng–Huang Vitali Scale Inequality)**:
for any compact top factor space $X_0$, factor tower $(X_i, T_i)_{i=0}^m$, valid weights
$\mathbf{a}$, Borel-measurable $X_0$, continuous potential $f \in C(X_0, \mathbb{R})$, subset
$Z \subseteq X_0$, and scale $\varepsilon > 0$,
$$P^{\mathbf{a}}(T_1, Z, 6\varepsilon, f) \le P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f).$$ -/
theorem weightedScalePressure_six_mul_le_avgWeightedScalePressure {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [CompactSpace (X 0)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (Z : Set (X 0)) {ε : ℝ} (hε : 0 < ε) (f : C(X 0, ℝ)) :
    weightedScalePressure T τ a Z (6 * ε) f ≤ avgWeightedScalePressure T τ a Z ε f := by
  classical
  have ha₀ : 0 < a 0 := (isValidWeights_iff.mp ha).1
  rw [avgWeightedScalePressure_def]
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  suffices hall : ∀ s' : ℝ, s < s' → weightedPressureMeasure T τ a Z s' (6 * ε) f = 0 by
    have hle_all : ∀ δ : ℝ, 0 < δ → weightedScalePressure T τ a Z (6 * ε) f ≤
        ((s + δ : ℝ) : EReal) := fun δ hδ ↦ by
      rw [weightedScalePressure_def]
      exact sInf_le ⟨s + δ, rfl, hall (s + δ) (by linarith)⟩
    generalize hP : weightedScalePressure T τ a Z (6 * ε) f = P at hle_all ⊢
    induction P using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      exact EReal.coe_le_coe_iff.mp (hle_all δ hδ)
    | top =>
      exact absurd (hle_all 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  intro s' hs'
  let δ : ℝ := s' - s
  have hδ : 0 < δ := sub_pos.mpr hs'
  let C_f : ℕ := ⌈((⌈a 0⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ + 1
  let K₀ : ℝ := 216 * Real.exp 1 * (C_f : ℝ) / δ ^ 3
  have hK₀_pos : 0 < K₀ := by
    have : 1 ≤ C_f := Nat.le_add_left 1 _
    positivity
  rw [weightedPressureMeasure_def]
  refine nonpos_iff_eq_zero.mp (iSup_le fun M_idx ↦ ?_)
  let N : ℕ := M_idx + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 M_idx
  have hW0 : avgWeightedPressurePremeasure T τ a Z s N ε f = 0 := by
    have hle := le_iSup (fun M : ℕ ↦ avgWeightedPressurePremeasure T τ a Z s (M + 1) ε f) M_idx
    rw [avgWeightedPressureMeasure_def] at hs
    exact nonpos_iff_eq_zero.mp (hs ▸ hle)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  rw [zero_add]
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hW_lt : avgWeightedPressurePremeasure T τ a Z s N ε f <
      ENNReal.ofReal ((η : ℝ) / (K₀ + 1)) := by
    rw [hW0]; exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressureFnPremeasure_def, iInf_lt_iff] at hW_lt
  obtain ⟨c, hW_lt⟩ := hW_lt
  rw [iInf_lt_iff] at hW_lt
  obtain ⟨hc, hcost_lt⟩ := hW_lt
  let B (n : ℕ) : ℕ := ⌈((⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ + 1
  have hB_pos (n : ℕ) : 1 ≤ B n := Nat.le_add_left 1 _
  have hB_le_mul (n : ℕ) (hn : 1 ≤ n) : B n ≤ C_f * n := by
    have hceil1 : ⌈a 0 * (n : ℝ)⌉₊ ≤ ⌈a 0⌉₊ * n := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil (a 0)) (Nat.cast_nonneg n)
    have hceil1_r : (⌈a 0 * (n : ℝ)⌉₊ : ℝ) ≤ ((⌈a 0⌉₊ * n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hceil1
    have hdiv_le : ((⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖) / a 0 ≤
        (((⌈a 0⌉₊ : ℝ) * ‖f‖) / a 0) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hceil1_r (norm_nonneg f)
      have hdiv := div_le_div_of_nonneg_right hmul ha₀.le
      rw [Nat.cast_mul] at hdiv
      linarith [show ((⌈a 0⌉₊ : ℝ) * (n : ℝ) * ‖f‖) / a 0 =
        (((⌈a 0⌉₊ : ℝ) * ‖f‖) / a 0) * (n : ℝ) by ring]
    have hceil2 : ⌈((⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ ≤
        ⌈((⌈a 0⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ * n :=
      Nat.ceil_le.mpr (hdiv_le.trans (by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)))
    calc B n = ⌈((⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ + 1 := rfl
      _ ≤ ⌈((⌈a 0⌉₊ : ℝ) * ‖f‖) / a 0⌉₊ * n + n := Nat.add_le_add hceil2 hn
      _ = C_f * n := by dsimp [C_f]; ring
  let M_val (n : ℕ) (A : Set (X 0)) : ℝ :=
    (1 / a 0) * sSup ((birkhoffSum (T 0) f ⌈a 0 * (n : ℝ)⌉₊) '' A)
  have hM_bounds {n : ℕ} {A : Set (X 0)} (hA : A.Nonempty) :
      -(B n : ℝ) ≤ M_val n A ∧ M_val n A < (B n : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hA
    let k := ⌈a 0 * (n : ℝ)⌉₊
    have hbdd : BddAbove ((birkhoffSum (T 0) f k) '' A) := by
      refine ⟨(k : ℝ) * ‖f‖, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
        (T := T 0) (φ := f) (B := ‖f‖) (n := k) (x := x)
        fun j _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
    have hlo_pt : -(k : ℝ) * ‖f‖ ≤ birkhoffSum (T 0) f k x₀ := by
      have hneg := birkhoffSum_le_nsmul_of_forall_le (T := T 0) (φ := fun y ↦ -f y)
        (B := ‖f‖) (n := k) (x := x₀) fun j _ ↦
          (neg_le_abs (f ((T 0)^[j] x₀))).trans (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _)
      have hsum_neg : birkhoffSum (T 0) (fun y ↦ -f y) k x₀ = -birkhoffSum (T 0) f k x₀ := by
        change (∑ j ∈ Finset.range k, -f ((T 0)^[j] x₀)) = -∑ j ∈ Finset.range k, f ((T 0)^[j] x₀)
        exact Finset.sum_neg_distrib _
      rw [hsum_neg, nsmul_eq_mul] at hneg; linarith
    have hsup_lo : -(k : ℝ) * ‖f‖ ≤ sSup ((birkhoffSum (T 0) f k) '' A) :=
      hlo_pt.trans (le_csSup hbdd (Set.mem_image_of_mem _ hx₀))
    have hsup_hi : sSup ((birkhoffSum (T 0) f k) '' A) ≤ (k : ℝ) * ‖f‖ := by
      refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
      rintro _ ⟨x, _, rfl⟩
      simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
        (T := T 0) (φ := f) (B := ‖f‖) (n := k) (x := x)
        fun j _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
    have hB_ge : ((k : ℝ) * ‖f‖) / a 0 + 1 ≤ (B n : ℝ) := by
      dsimp only [B, k]; push_cast; linarith [Nat.le_ceil (((⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖) / a 0)]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hsup_lo (one_div_nonneg.mpr ha₀.le)
      have h2 : (1 / a 0) * (-(k : ℝ) * ‖f‖) = -(((k : ℝ) * ‖f‖) / a 0) := by ring
      dsimp only [M_val, k]; linarith
    · have h1 := mul_le_mul_of_nonneg_left hsup_hi (one_div_nonneg.mpr ha₀.le)
      have h2 : (1 / a 0) * ((k : ℝ) * ‖f‖) = ((k : ℝ) * ‖f‖) / a 0 := by ring
      dsimp only [M_val, k]; linarith
  let SliceIdx := Σ r : ℕ, Fin (2 * B (N + r))
  let slotOf (j : ℕ) : Option SliceIdx :=
    match c j with
    | none => none
    | some (n, A, _) =>
      let r : ℕ := n - N
      let q_val : ℕ := ⌊M_val (N + r) A + (B (N + r) : ℝ)⌋₊
      if hq : q_val < 2 * B (N + r) then some ⟨r, ⟨q_val, hq⟩⟩ else none
  let m_lo (p : SliceIdx) : ℝ := (p.2.1 : ℝ) - (B (N + p.1) : ℝ)
  have hslot_spec {j n : ℕ} {A : Set (X 0)} {w : ℝ} (hcj : c j = some (n, A, w)) :
      ∃ p : SliceIdx, slotOf j = some p ∧ n = N + p.1 ∧
        m_lo p ≤ M_val n A ∧ M_val n A ≤ m_lo p + 1 := by
    have h_el := (isWeightedBowenCover_iff.mp hc).1 j n A w hcj
    let r : ℕ := n - N
    have hnr : N + r = n := Nat.add_sub_of_le h_el.1
    have hbd := hM_bounds (n := n) h_el.2.2.1
    have hfl_nn : 0 ≤ M_val (N + r) A + (B (N + r) : ℝ) := by
      rw [hnr]; linarith [hbd.1]
    let q_val := ⌊M_val (N + r) A + (B (N + r) : ℝ)⌋₊
    have hq_lt : q_val < 2 * B (N + r) := by
      dsimp [q_val]; rw [Nat.floor_lt hfl_nn]; push_cast; rw [hnr]; linarith [hbd.2]
    refine ⟨⟨r, ⟨q_val, hq_lt⟩⟩, ?_, hnr.symm, ?_, ?_⟩
    · dsimp only [slotOf]
      rw [hcj]
      dsimp only
      split_ifs with hq
      · rfl
      · exact absurd hq_lt hq
    · dsimp [m_lo, q_val]; rw [hnr]
      linarith [Nat.floor_le (by rw [← hnr]; exact hfl_nn : 0 ≤ M_val n A + (B n : ℝ))]
    · dsimp [m_lo, q_val]; rw [hnr]
      linarith [Nat.lt_floor_add_one (M_val n A + (B n : ℝ))]
  let thresh (p : SliceIdx) : ℝ :=
    1 / (2 * ((p.1 + 1 : ℕ) : ℝ) * ((p.1 + 2 : ℕ) : ℝ) * (2 * (B (N + p.1) : ℝ)))
  have hthresh_pos (p : SliceIdx) : 0 < thresh p := by
    have : 0 < (B (N + p.1) : ℝ) := Nat.cast_pos.mpr (hB_pos _)
    dsimp [thresh]; positivity
  let sliceInd (p : SliceIdx) (j : ℕ) (x : X 0) : ℝ≥0∞ :=
    if slotOf j = some p then
      Option.elim (c j) 0 (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) x)
    else 0
  let Z_slice (p : SliceIdx) : Set (X 0) :=
    {z ∈ Z | ENNReal.ofReal (thresh p) < ∑' j : ℕ, sliceInd p j z}
  have hZ_cov : Z ⊆ ⋃ p : SliceIdx, Z_slice p := by
    intro z hzZ
    by_contra hnot
    simp only [Set.mem_iUnion, Z_slice, Set.mem_sep_iff, not_exists, not_and, not_lt] at hnot
    have hdom := (isWeightedBowenCover_iff.mp hc).2 z
    simp only [Set.indicator_of_mem hzZ, ENNReal.ofReal_one] at hdom
    have hfin_le : ∀ J : Finset ℕ,
        (∑ j ∈ J, Option.elim (c j) (0 : ℝ≥0∞)
          (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) z)) ≤
          ENNReal.ofReal (1 / 2) := by
      intro J
      let R : ℕ := J.sup fun j ↦ Option.elim (slotOf j) 0 Sigma.fst
      let S_act : Finset SliceIdx :=
        (Finset.range (R + 1)).sigma fun _ ↦ Finset.univ
      have hpoint (j : ℕ) (hj : j ∈ J) :
          Option.elim (c j) (0 : ℝ≥0∞)
            (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) z) =
            ∑ p ∈ S_act, sliceInd p j z := by
        cases hcj : c j with
        | none =>
          simp only [Option.elim_none]
          symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
          dsimp [sliceInd]; split_ifs <;> simp [hcj]
        | some q =>
          obtain ⟨p₀, hp₀, _, _, _⟩ := hslot_spec hcj
          have hp₀_mem : p₀ ∈ S_act := by
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Finset.mem_univ _⟩
            have hle := Finset.le_sup (f := fun k ↦ Option.elim (slotOf k) 0 Sigma.fst) hj
            simpa [hp₀] using hle
          rw [Finset.sum_eq_single p₀
            (fun p _ hp ↦ by
              have hne : slotOf j ≠ some p := by
                rw [hp₀]; exact Option.some_inj.not.mpr hp.symm
              simp [sliceInd, hne])
            (fun h ↦ absurd hp₀_mem h)]
          simp [sliceInd, hp₀, hcj]
      calc (∑ j ∈ J, Option.elim (c j) (0 : ℝ≥0∞)
              (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) z))
          = ∑ j ∈ J, ∑ p ∈ S_act, sliceInd p j z := Finset.sum_congr rfl hpoint
        _ = ∑ p ∈ S_act, ∑ j ∈ J, sliceInd p j z := Finset.sum_comm
        _ ≤ ∑ p ∈ S_act, ∑' j : ℕ, sliceInd p j z :=
            Finset.sum_le_sum fun p _ ↦ sum_le_tsum J
        _ ≤ ∑ p ∈ S_act, ENNReal.ofReal (thresh p) :=
            Finset.sum_le_sum fun p _ ↦ hnot p hzZ
        _ = ∑ r ∈ Finset.range (R + 1),
              ∑ q : Fin (2 * B (N + r)), ENNReal.ofReal (thresh ⟨r, q⟩) := Finset.sum_sigma _ _ _
        _ = ENNReal.ofReal (∑ r ∈ Finset.range (R + 1),
              1 / (2 * ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [thresh]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1
            have hB0 : (B (N + r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hB_pos _))
            push_cast; field_simp [hB0]
        _ ≤ ENNReal.ofReal (1 / 2) := by
            rw [sum_telescoping_half]
            exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
    have htsum_le : (∑' j : ℕ, Option.elim (c j) (0 : ℝ≥0∞)
        (fun q ↦ q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) z)) ≤ ENNReal.ofReal (1 / 2) := by
      rw [tsum_eq_iSup_sum]
      exact iSup_le hfin_le
    have hbad := hdom.trans htsum_le
    have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_lt_of_ge hbad hlt1
  let U_slice (p : SliceIdx) : Set (X 0) :=
    ⋃ j : {j : ℕ // slotOf j = some p}, Option.elim (c j.1) ∅ (fun q ↦ q.2.1)
  have hU_meas (p : SliceIdx) : MeasurableSet (U_slice p) := by
    refine MeasurableSet.iUnion fun j ↦ ?_
    cases hcj : c j.1 with
    | none => simp
    | some q => exact ((isWeightedBowenCover_iff.mp hc).1 j.1 q.1 q.2.1 q.2.2 hcj).2.2.2.1
  have hZ_sub_U (p : SliceIdx) : Z_slice p ⊆ U_slice p := by
    intro z hz
    by_contra hnot
    have hzero : (∑' j : ℕ, sliceInd p j z) = 0 := by
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      dsimp only [sliceInd]
      split_ifs with hs
      · cases hcj : c j with
        | none => simp
        | some q =>
          have hz_not : z ∉ q.2.1 := fun hzq ↦ hnot (Set.mem_iUnion.mpr
            ⟨⟨j, hs⟩, by simp [hcj, hzq]⟩)
          simp [Set.indicator_of_notMem hz_not]
      · rfl
    have hlt := hz.2; rw [hzero] at hlt; exact not_lt_zero hlt
  have hslice_extract (p : SliceIdx) :
      ∃ F_p : Finset (X 0), (↑F_p : Set (X 0)) ⊆ Z_slice p ∧
        (Z_slice p ⊆ ⋃ y ∈ F_p, U_slice p ∩ weightedBowenBall T τ a (N + p.1) y (2 * ε)) ∧
        (F_p.card : ℝ≥0∞) * ENNReal.ofReal (thresh p) ≤
          ∑' j : ℕ, if slotOf j = some p then
            Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0 := by
    have hn_pos : 1 ≤ N + p.1 := by omega
    obtain ⟨S, hS_sub, hS_sep, hS_net⟩ := exists_maximal_separated_subset
      (weightedBowenDist T τ ha hn_pos) (weightedBowenDist_self T τ ha hn_pos)
      (weightedBowenDist_comm T τ ha hn_pos) (Z_slice p) (r := 2 * ε) (by positivity)
    have hfinset_bd : ∀ F : Finset (X 0), (↑F : Set (X 0)) ⊆ S →
        (F.card : ℝ≥0∞) * ENNReal.ofReal (thresh p) ≤
          ∑' j : ℕ, if slotOf j = some p then
            Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0 := by
      intro F hFS
      have hle_pt (y : X 0) (hy : y ∈ F) :
          ENNReal.ofReal (thresh p) ≤ ∑' j : ℕ, sliceInd p j y :=
        (hS_sub (hFS hy)).2.le
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (thresh p)
          = ∑ _y ∈ F, ENNReal.ofReal (thresh p) := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ F, ∑' j : ℕ, sliceInd p j y := Finset.sum_le_sum hle_pt
        _ = ∑' j : ℕ, ∑ y ∈ F, sliceInd p j y := tsum_finsetSum_ennreal F _
        _ ≤ ∑' j : ℕ, if slotOf j = some p then
              Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0 := by
            refine tsum_le_tsum fun j ↦ ?_
            dsimp only [sliceInd]
            split_ifs with hs
            · cases hcj : c j with
              | none => simp
              | some q =>
                obtain ⟨_, hp_eq, hn_eq, _, _⟩ := hslot_spec hcj
                rw [hs] at hp_eq; injection hp_eq with hp_eq; subst hp_eq
                obtain ⟨_, _, _, _, x₀, hx₀⟩ :=
                  (isWeightedBowenCover_iff.mp hc).1 j q.1 q.2.1 q.2.2 hcj
                simp only [Option.elim_some]
                have hcard_le1 : (F.filter (· ∈ q.2.1)).card ≤ 1 := by
                  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
                  rw [Finset.mem_filter] at hy₁ hy₂
                  by_contra hne
                  have hsep := hS_sep (hFS hy₁.1) (hFS hy₂.1) hne
                  have hd₁ : weightedBowenDist T τ ha hn_pos x₀ y₁ < ε :=
                    (weightedBowenDist_lt_iff T τ ha hn_pos).mpr (hn_eq ▸ hx₀ hy₁.2)
                  have hd₂ : weightedBowenDist T τ ha hn_pos x₀ y₂ < ε :=
                    (weightedBowenDist_lt_iff T τ ha hn_pos).mpr (hn_eq ▸ hx₀ hy₂.2)
                  have htri := weightedBowenDist_triangle T τ ha hn_pos y₁ x₀ y₂
                  rw [weightedBowenDist_comm T τ ha hn_pos y₁ x₀] at htri
                  linarith
                have hsum_ind : (∑ y ∈ F, q.2.1.indicator (fun _ ↦ ENNReal.ofReal q.2.2) y) =
                    ((F.filter (· ∈ q.2.1)).card : ℝ≥0∞) * ENNReal.ofReal q.2.2 := by
                  rw [Finset.sum_congr rfl fun y _ ↦ Set.indicator_apply _ _ _,
                    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                rw [hsum_ind]
                exact mul_le_of_le_one_left zero_le (by exact_mod_cast hcard_le1)
            · simp
    have hcw_lt_top : (∑' j : ℕ, if slotOf j = some p then
        Option.elim (c j) (0 : ℝ≥0∞) (fun q ↦ ENNReal.ofReal q.2.2) else 0) < ⊤ := by
      let f_lo : ℝ := Real.exp (-s * ((N + p.1 : ℕ) : ℝ) + m_lo p)
      have hf_lo_pos : 0 < f_lo := Real.exp_pos _
      have hmul_le : ENNReal.ofReal f_lo * (∑' j : ℕ, if slotOf j = some p then
          Option.elim (c j) (0 : ℝ≥0∞) (fun q ↦ ENNReal.ofReal q.2.2) else 0) ≤
          ∑' j : ℕ, Option.elim (c j) 0
            (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun j ↦ ?_
        split_ifs with hs
        · cases hcj : c j with
          | none => simp
          | some q =>
            obtain ⟨p', hp', hn_eq, hlo, _⟩ := hslot_spec hcj
            rw [hs] at hp'; injection hp' with hp'; subst hp'
            simp only [Option.elim_some, weightedTermCost_apply]
            rw [mul_comm (ENNReal.ofReal f_lo)]
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
            have hlo' : m_lo p ≤
                (1 / a 0) * sSup ((birkhoffSum (T 0) f ⌈a 0 * (q.1 : ℝ)⌉₊) '' q.2.1) := hlo
            change -s * ((N + p.1 : ℕ) : ℝ) + m_lo p ≤ _
            rw [← hn_eq]; linarith
        · simp
      have hlt := hmul_le.trans_lt (hcost_lt.trans ENNReal.ofReal_lt_top)
      refine lt_top_iff_ne_top.mpr fun htop ↦ lt_irrefl (⊤ : ℝ≥0∞) ?_
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hf_lo_pos).ne'] at hlt
      exact hlt
    have hS_fin : S.Finite := by
      by_contra hinf
      let Q := (∑' j : ℕ, if slotOf j = some p then
        Option.elim (c j) (0 : ℝ≥0∞) (fun q ↦ ENNReal.ofReal q.2.2) else 0) /
        ENNReal.ofReal (thresh p)
      have hQ_lt : Q < ⊤ := ENNReal.div_lt_top hcw_lt_top.ne
        (ENNReal.ofReal_pos.mpr (hthresh_pos p)).ne'
      let K_cap : ℕ := ⌊Q.toReal⌋₊ + 1
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf K_cap
      have hbd := hfinset_bd F hFS
      have hle_Q : (K_cap : ℝ≥0∞) ≤ Q := by
        rw [← hFcard]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hthresh_pos p)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr hbd
      have hreal := ENNReal.toReal_mono hQ_lt.ne hle_Q
      rw [ENNReal.toReal_natCast] at hreal
      dsimp [K_cap] at hreal
      push_cast at hreal
      have hfl := Nat.lt_floor_add_one Q.toReal
      linarith
    refine ⟨hS_fin.toFinset, fun y hy ↦ hS_sub (hS_fin.mem_toFinset.mp hy), fun z hz ↦ ?_,
      hfinset_bd hS_fin.toFinset fun y hy ↦ hS_fin.mem_toFinset.mp hy⟩
    obtain ⟨y, hyS, hdyz⟩ := hS_net z hz
    exact Set.mem_iUnion₂.mpr ⟨y, hS_fin.mem_toFinset.mpr hyS, hZ_sub_U p hz,
      (weightedBowenDist_lt_iff T τ ha hn_pos).mp hdyz⟩
  choose F_slice hF_sub hF_cov hF_card using hslice_extract
  let OutIdx := Σ p : SliceIdx, {y : X 0 // y ∈ F_slice p}
  have _ : Countable SliceIdx := inferInstance
  have _ : Countable OutIdx := inferInstance
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat OutIdx
  let cellSet (idx : OutIdx) : Set (X 0) :=
    U_slice idx.1 ∩ weightedBowenBall T τ a (N + idx.1.1) idx.2.1 (2 * ε)
  let d : ℕ → Option (ℕ × Set (X 0)) := fun l ↦
    if h : ∃ idx : OutIdx, enc idx = l then
      some (N + h.choose.1.1, cellSet h.choose)
    else none
  have hd_cov : IsBowenSubcover T τ a Z N (6 * ε) d := by
    rw [isBowenSubcover_iff]
    refine ⟨fun l n E hdl ↦ ?_, fun z hzZ ↦ ?_⟩
    · dsimp only [d] at hdl
      split_ifs at hdl with hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hdl
      obtain ⟨rfl, rfl⟩ := hdl
      let idx := hex.choose
      have hyZ : idx.2.1 ∈ Z_slice idx.1 := hF_sub idx.1 idx.2.2
      have hy_mem : idx.2.1 ∈ cellSet idx :=
        ⟨hZ_sub_U idx.1 hyZ, self_mem_weightedBowenBall T τ a _ idx.2.1 (by positivity)⟩
      have hopen_ball : IsOpen (weightedBowenBall T τ a (N + idx.1.1) idx.2.1 (2 * ε)) :=
        isOpen_weightedBowenBall hTower.continuous_map hTower.continuous_tau a _ _ _
      refine ⟨Nat.le_add_right N _, ⟨idx.2.1, hy_mem⟩,
        (hU_meas idx.1).inter hopen_ball.measurableSet, idx.2.1, ?_⟩
      exact Set.inter_subset_right.trans
        (weightedBowenBall_mono_radius T τ a _ idx.2.1 (by linarith))
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hZ_cov hzZ)
      obtain ⟨y, hyF, hz_cell⟩ := Set.mem_iUnion₂.mp (hF_cov p hp)
      let idx : OutIdx := ⟨p, ⟨y, hyF⟩⟩
      have hex : ∃ idx' : OutIdx, enc idx' = enc idx := ⟨idx, rfl⟩
      have hch : hex.choose = idx := henc hex.choose_spec
      have hd_enc : d (enc idx) = some (N + p.1, cellSet idx) := by
        simp only [d, hex, ↓reduceDIte, hch]; rfl
      refine Set.mem_iUnion.mpr ⟨enc idx, ?_⟩
      rw [hd_enc]; exact hz_cell
  rw [weightedPressurePremeasure_def]
  refine (iInf₂_le_of_le d hd_cov le_rfl).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun L_fin ↦ ?_
  let L_pos : Finset ℕ := L_fin.filter fun l ↦ ∃ idx : OutIdx, enc idx = l
  let Idx_fin : Finset OutIdx :=
    L_pos.attach.image fun l ↦ (Finset.mem_filter.mp l.2).2.choose
  let P_fin : Finset SliceIdx := Idx_fin.image Sigma.fst
  have hsum_L_le : (∑ l ∈ L_fin, Option.elim (d l) 0
      (fun q ↦ weightedTermCost (T 0) (a 0) s' f q.1 q.2)) ≤
      ∑ p ∈ P_fin, (F_slice p).card *
        ENNReal.ofReal (Real.exp (-s' * ((N + p.1 : ℕ) : ℝ) + m_lo p + 1)) := by
    have hrew : (∑ l ∈ L_fin, Option.elim (d l) 0
        (fun q ↦ weightedTermCost (T 0) (a 0) s' f q.1 q.2)) =
        ∑ idx ∈ Idx_fin, weightedTermCost (T 0) (a 0) s' f (N + idx.1.1) (cellSet idx) := by
      rw [← Finset.sum_filter_add_sum_filter_not L_fin (fun l ↦ ∃ idx : OutIdx, enc idx = l),
        Finset.sum_eq_zero (s := L_fin.filter fun l ↦ ¬ ∃ idx : OutIdx, enc idx = l)
          (fun l hl ↦ by
            have hnot := (Finset.mem_filter.mp hl).2
            simp [d, hnot]),
        add_zero]
      change (∑ l ∈ L_pos, Option.elim (d l) 0
        (fun q ↦ weightedTermCost (T 0) (a 0) s' f q.1 q.2)) = _
      symm
      refine Finset.sum_bij (fun idx _ ↦ enc idx)
        (fun idx hidx ↦ by
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hidx
          have hex := (Finset.mem_filter.mp l.2).2
          rw [hex.choose_spec]
          exact l.2)
        (fun _ _ _ _ h ↦ henc h)
        (fun l hl ↦ by
          have hex := (Finset.mem_filter.mp hl).2
          exact ⟨hex.choose, Finset.mem_image_of_mem _ (Finset.mem_attach L_pos ⟨l, hl⟩),
            hex.choose_spec⟩)
        (fun idx _ ↦ by
          have hex : ∃ idx' : OutIdx, enc idx' = enc idx := ⟨idx, rfl⟩
          have hch : hex.choose = idx := henc hex.choose_spec
          have hd_enc : d (enc idx) = some (N + idx.1.1, cellSet idx) := by
            simp only [d, hex, ↓reduceDIte, hch]
          rw [hd_enc, Option.elim_some])
    rw [hrew]
    have hcell_cost (idx : OutIdx) :
        weightedTermCost (T 0) (a 0) s' f (N + idx.1.1) (cellSet idx) ≤
          ENNReal.ofReal (Real.exp (-s' * ((N + idx.1.1 : ℕ) : ℝ) + m_lo idx.1 + 1)) := by
      rw [weightedTermCost_apply]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hyZ : idx.2.1 ∈ Z_slice idx.1 := hF_sub idx.1 idx.2.2
      have hne : (cellSet idx).Nonempty :=
        ⟨idx.2.1, hZ_sub_U idx.1 hyZ, self_mem_weightedBowenBall T τ a _ idx.2.1 (by positivity)⟩
      have hsup_le : (1 / a 0) *
          sSup ((birkhoffSum (T 0) f ⌈a 0 * ((N + idx.1.1 : ℕ) : ℝ)⌉₊) '' cellSet idx) ≤
          m_lo idx.1 + 1 := by
        rw [one_div_mul_eq_div, div_le_iff₀ ha₀]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨⟨j, hj_slot⟩, hxj⟩ := Set.mem_iUnion.mp hx.1
        cases hcj : c j with
        | none => simp [hcj] at hxj
        | some q =>
          simp only [hcj, Option.elim_some] at hxj
          obtain ⟨p', hp', hn_eq, _, hhi⟩ := hslot_spec hcj
          rw [hj_slot] at hp'; injection hp' with hp'; subst hp'
          have hbdd_q : BddAbove ((birkhoffSum (T 0) f ⌈a 0 * (q.1 : ℝ)⌉₊) '' q.2.1) := by
            refine ⟨(⌈a 0 * (q.1 : ℝ)⌉₊ : ℝ) * ‖f‖, ?_⟩
            rintro _ ⟨z, _, rfl⟩
            simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
              (T := T 0) (φ := f) (B := ‖f‖) (n := ⌈a 0 * (q.1 : ℝ)⌉₊) (x := z)
              fun t _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
          have hx_le := le_csSup hbdd_q (Set.mem_image_of_mem _ hxj)
          have hmul := mul_le_mul_of_nonneg_left hhi ha₀.le
          have hcancel : a 0 * M_val q.1 q.2.1 =
              sSup ((birkhoffSum (T 0) f ⌈a 0 * (q.1 : ℝ)⌉₊) '' q.2.1) := by
            dsimp [M_val]; field_simp [ha₀.ne']
          rw [hcancel] at hmul
          rw [hn_eq] at hx_le hmul
          linarith
      linarith
    calc (∑ idx ∈ Idx_fin, weightedTermCost (T 0) (a 0) s' f (N + idx.1.1) (cellSet idx))
        ≤ ∑ idx ∈ Idx_fin,
            ENNReal.ofReal (Real.exp (-s' * ((N + idx.1.1 : ℕ) : ℝ) + m_lo idx.1 + 1)) :=
          Finset.sum_le_sum fun idx _ ↦ hcell_cost idx
      _ ≤ ∑ p ∈ P_fin, ∑ _y ∈ F_slice p,
            ENNReal.ofReal (Real.exp (-s' * ((N + p.1 : ℕ) : ℝ) + m_lo p + 1)) := by
          let S_big : Finset OutIdx := P_fin.sigma fun p ↦ (F_slice p).attach
          have hsub : Idx_fin ⊆ S_big := fun idx hidx ↦
            Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hidx, Finset.mem_attach _ _⟩
          refine (Finset.sum_le_sum_of_subset hsub).trans_eq ?_
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun p _ ↦ by simp
      _ = ∑ p ∈ P_fin, (F_slice p).card *
            ENNReal.ofReal (Real.exp (-s' * ((N + p.1 : ℕ) : ℝ) + m_lo p + 1)) := by
          simp [nsmul_eq_mul]
  have hslice_cost (p : SliceIdx) :
      ((F_slice p).card : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-s' * ((N + p.1 : ℕ) : ℝ) + m_lo p + 1)) ≤
        ENNReal.ofReal K₀ * ∑' j : ℕ, if slotOf j = some p then
          Option.elim (c j) 0
            (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1)
          else 0 := by
    let n := N + p.1
    have hn1 : 1 ≤ n := by omega
    have hcoeff_le : Real.exp (1 - δ * (n : ℝ)) / thresh p ≤ K₀ := by
      have hr1 : ((p.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : p.1 + 1 ≤ N + p.1)
      have hr2 : ((p.1 + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : p.1 + 2 ≤ 2 * (N + p.1) := by omega
        exact_mod_cast this
      have hBn : (B n : ℝ) ≤ (C_f : ℝ) * (n : ℝ) := by exact_mod_cast hB_le_mul n hn1
      have hinv_t : 1 / thresh p =
          4 * ((p.1 + 1 : ℕ) : ℝ) * ((p.1 + 2 : ℕ) : ℝ) * (B n : ℝ) := by
        dsimp [thresh, n]
        have hB0 : (B (N + p.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hB_pos _))
        field_simp [hB0]; ring
      have hinv_le : 1 / thresh p ≤ 8 * (C_f : ℝ) * (n : ℝ) ^ 3 := by
        rw [hinv_t]
        have h1 : 4 * ((p.1 + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by linarith
        have h2 : (4 * ((p.1 + 1 : ℕ) : ℝ)) * ((p.1 + 2 : ℕ) : ℝ) ≤
            (4 * (n : ℝ)) * (2 * (n : ℝ)) :=
          mul_le_mul h1 hr2 (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hBn (by positivity) (by positivity)
        linarith [show (4 * (n : ℝ)) * (2 * (n : ℝ)) * ((C_f : ℝ) * (n : ℝ)) =
          8 * (C_f : ℝ) * (n : ℝ) ^ 3 by ring]
      calc Real.exp (1 - δ * (n : ℝ)) / thresh p
          = Real.exp 1 * ((1 / thresh p) * Real.exp (-δ * (n : ℝ))) := by
            have hexp : 1 - δ * (n : ℝ) = 1 + (-δ * (n : ℝ)) := by ring
            rw [div_eq_mul_one_div, hexp, Real.exp_add]; ring
        _ ≤ Real.exp 1 * ((8 * (C_f : ℝ) * (n : ℝ) ^ 3) * Real.exp (-δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = 8 * Real.exp 1 * (C_f : ℝ) * ((n : ℝ) ^ 3 * Real.exp (-δ * (n : ℝ))) := by ring
        _ ≤ 8 * Real.exp 1 * (C_f : ℝ) * (27 / δ ^ 3) :=
            mul_le_mul_of_nonneg_left (nat_cube_mul_exp_neg_le hδ hn1) (by positivity)
        _ = K₀ := by dsimp [K₀]; ring
    have hexp_split : Real.exp (-s' * (n : ℝ) + m_lo p + 1) =
        thresh p * (Real.exp (1 - δ * (n : ℝ)) / thresh p) *
          Real.exp (-s * (n : ℝ) + m_lo p) := by
      have ht_ne : thresh p ≠ 0 := (hthresh_pos p).ne'
      have hexp_eq : Real.exp (1 - δ * (n : ℝ)) * Real.exp (-s * (n : ℝ) + m_lo p) =
          Real.exp (-s' * (n : ℝ) + m_lo p + 1) := by
        rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
      calc Real.exp (-s' * (n : ℝ) + m_lo p + 1)
          = Real.exp (1 - δ * (n : ℝ)) * Real.exp (-s * (n : ℝ) + m_lo p) := hexp_eq.symm
        _ = thresh p * (Real.exp (1 - δ * (n : ℝ)) / thresh p) *
              Real.exp (-s * (n : ℝ) + m_lo p) := by field_simp [ht_ne]
    calc ((F_slice p).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-s' * (n : ℝ) + m_lo p + 1))
        = (((F_slice p).card : ℝ≥0∞) * ENNReal.ofReal (thresh p)) *
            ENNReal.ofReal (Real.exp (1 - δ * (n : ℝ)) / thresh p) *
            ENNReal.ofReal (Real.exp (-s * (n : ℝ) + m_lo p)) := by
          rw [hexp_split, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (hthresh_pos p).le]
          ac_rfl
      _ ≤ (∑' j : ℕ, if slotOf j = some p then
            Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0) *
            ENNReal.ofReal K₀ *
            ENNReal.ofReal (Real.exp (-s * (n : ℝ) + m_lo p)) :=
          mul_le_mul' (mul_le_mul' (hF_card p) (ENNReal.ofReal_le_ofReal hcoeff_le)) le_rfl
      _ = ENNReal.ofReal K₀ * ((∑' j : ℕ, if slotOf j = some p then
            Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0) *
            ENNReal.ofReal (Real.exp (-s * (n : ℝ) + m_lo p))) := by ac_rfl
      _ = ENNReal.ofReal K₀ * ∑' j : ℕ, ((if slotOf j = some p then
            Option.elim (c j) 0 (fun q ↦ ENNReal.ofReal q.2.2) else 0) *
            ENNReal.ofReal (Real.exp (-s * (n : ℝ) + m_lo p))) := by
          rw [← ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal K₀ * ∑' j : ℕ, if slotOf j = some p then
            Option.elim (c j) 0
              (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1)
            else 0 := by
          refine mul_le_mul_right (tsum_le_tsum fun j ↦ ?_) _
          split_ifs with hs
          · cases hcj : c j with
            | none => simp
            | some q =>
              obtain ⟨p', hp', hn_eq, hlo, _⟩ := hslot_spec hcj
              rw [hs] at hp'; injection hp' with hp'; subst hp'
              simp only [Option.elim_some, weightedTermCost_apply]
              refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
              have hlo' : m_lo p ≤
                  (1 / a 0) * sSup ((birkhoffSum (T 0) f ⌈a 0 * (q.1 : ℝ)⌉₊) '' q.2.1) := hlo
              change -s * ((N + p.1 : ℕ) : ℝ) + m_lo p ≤ _
              rw [← hn_eq]; linarith
          · simp
  calc (∑ l ∈ L_fin, Option.elim (d l) 0
          (fun q ↦ weightedTermCost (T 0) (a 0) s' f q.1 q.2))
      ≤ ∑ p ∈ P_fin, ((F_slice p).card : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-s' * ((N + p.1 : ℕ) : ℝ) + m_lo p + 1)) := hsum_L_le
      _ ≤ ∑ p ∈ P_fin, ENNReal.ofReal K₀ * ∑' j : ℕ, if slotOf j = some p then
          Option.elim (c j) 0
            (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1)
          else 0 := Finset.sum_le_sum fun p _ ↦ hslice_cost p
      _ = ENNReal.ofReal K₀ * ∑' j : ℕ, ∑ p ∈ P_fin, if slotOf j = some p then
          Option.elim (c j) 0
            (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1)
          else 0 := by rw [← Finset.mul_sum, tsum_finsetSum_ennreal]
      _ ≤ ENNReal.ofReal K₀ * ∑' j : ℕ, Option.elim (c j) 0
          (fun q ↦ ENNReal.ofReal q.2.2 * weightedTermCost (T 0) (a 0) s f q.1 q.2.1) := by
        refine mul_le_mul_right (tsum_le_tsum fun j ↦ ?_) _
        cases hs : slotOf j with
        | none => simp
        | some p₀ =>
          by_cases hp₀ : p₀ ∈ P_fin
          · rw [Finset.sum_eq_single p₀
              (fun p _ hp ↦ by
                have hne : some p₀ ≠ some p := Option.some_inj.not.mpr hp.symm
                simp [hne])
              (fun h ↦ absurd hp₀ h)]
            simp
          · rw [Finset.sum_eq_zero fun p hp ↦ by
              have hne : some p₀ ≠ some p := fun h ↦ hp₀ (Option.some_inj.mp h ▸ hp)
              simp [hne]]
            exact zero_le
      _ ≤ ENNReal.ofReal K₀ * ENNReal.ofReal ((η : ℝ) / (K₀ + 1)) :=
          mul_le_mul_right hcost_lt.le _
      _ ≤ (η : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_mul hK₀_pos.le, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

/-- **Proposition 2.3 (Equivalence of Weighted and Average Weighted Topological Pressure)**:
$$P^{\mathbf{a}}(T_1, Z, f) = P_W^{\mathbf{a}}(T_1, Z, f).$$ -/
theorem weightedPressure_eq_avgWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [CompactSpace (X 0)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (Z : Set (X 0)) (f : C(X 0, ℝ)) :
    weightedPressure T τ a Z f = avgWeightedPressure T τ a Z f := by
  rw [weightedPressure_def, avgWeightedPressure_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦
    (avgWeightedScalePressure_le_weightedScalePressure T τ a Z ε f).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ weightedScalePressure T τ a Z r f) ε hε))
  have h6 : ε = 6 * (ε / 6) := by ring
  rw [h6]
  exact (weightedScalePressure_six_mul_le_avgWeightedScalePressure hTower ha Z
    (by positivity : 0 < ε / 6) f).trans
    (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ avgWeightedScalePressure T τ a Z r f)
      (ε / 6) (by positivity))

end WeightedVitali

/-! ### Section 2: Theorem 2.5 (Localization by Open Covers and Small-Diameter Limit) -/

/-- Diameter $\mathrm{diam}(\mathcal{U}) := \sup_{U \in \mathcal{U}} \mathrm{diam}(U)$ of a set
family $\mathcal{U}$ in a pseudometric space. -/
noncomputable def coverDiam {X : Type*} [PseudoMetricSpace X] (𝒰 : Set (Set X)) : ℝ :=
  sSup (Metric.diam '' 𝒰)

lemma coverDiam_def {X : Type*} [PseudoMetricSpace X] (𝒰 : Set (Set X)) :
    coverDiam 𝒰 = sSup (Metric.diam '' 𝒰) := by rfl

lemma bddAbove_diam_image_of_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (𝒰 : Set (Set X)) : BddAbove (Metric.diam '' 𝒰) :=
  ⟨Metric.diam (Set.univ : Set X), by
    rintro _ ⟨U, _, rfl⟩
    exact Metric.diam_mono (Set.subset_univ U) isCompact_univ.isBounded⟩

lemma coverDiam_nonneg {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (𝒰 : Set (Set X)) :
    0 ≤ coverDiam 𝒰 := by
  rw [coverDiam_def]
  rcases 𝒰.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
  · simp
  · exact Metric.diam_nonneg.trans
      (le_csSup (bddAbove_diam_image_of_compact 𝒰) (Set.mem_image_of_mem _ hU))

lemma diam_le_coverDiam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {𝒰 : Set (Set X)} {U : Set X} (hU : U ∈ 𝒰) : Metric.diam U ≤ coverDiam 𝒰 :=
  le_csSup (bddAbove_diam_image_of_compact 𝒰) (Set.mem_image_of_mem _ hU)

/-- Every compact pseudometric space admits a finite open cover of diameter strictly less than
$\delta > 0$. -/
lemma exists_finite_openCover_coverDiam_lt {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ 𝒰 : Set (Set X), 𝒰.Finite ∧ IsOpenCover Set.univ 𝒰 ∧ coverDiam 𝒰 < δ := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (δ / 3)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  let 𝒰 : Set (Set X) := (fun x : X ↦ Metric.ball x (δ / 3)) '' (s : Set X)
  have hfin : 𝒰.Finite := s.finite_toSet.image _
  have hcov : IsOpenCover Set.univ 𝒰 := by
    rw [isOpenCover_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨y, _, rfl⟩; exact Metric.isOpen_ball
    · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_sUnion.mpr ⟨Metric.ball y (δ / 3), ⟨y, hys, rfl⟩, hxy⟩
  refine ⟨𝒰, hfin, hcov, ?_⟩
  rw [coverDiam_def]
  rcases 𝒰.eq_empty_or_nonempty with h_emp | h_ne
  · rw [h_emp, Set.image_empty, Real.sSup_empty]; exact hδ
  · refine lt_of_le_of_lt (csSup_le (h_ne.image _) ?_) (by linarith : 2 * (δ / 3) < δ)
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact Metric.diam_ball (by positivity)

private lemma exists_mem_weightedCoverJoin_of_lebesgue {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hTower : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))}
    {ε : ℝ} (hleb : ∀ i (y : X i), ∃ U ∈ 𝒰 i, Metric.ball y ε ⊆ U) (n : ℕ) (x : X 0) :
    ∃ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n, weightedBowenBall T τ a n x ε ⊆ E := by
  have hV_ex : ∀ i : Fin (m + 1),
      ∃ V ∈ dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n),
        weightedBowenBall T τ a n x ε ⊆ V := fun i ↦ by
    cases hH : weightedHorizon a i n with
    | zero => exact ⟨Set.univ, by simp [dynSetCover_zero], Set.subset_univ _⟩
    | succ h =>
      choose U_k hU_k_mem hU_k_ball using fun k : Fin (h + 1) ↦
        hleb i ((T i)^[k.1] (τ i x))
      refine ⟨⋂ k : Fin (h + 1), (T 0)^[k.1] ⁻¹' (τ i ⁻¹' U_k k),
        mem_dynSetCover_succ_iff.mpr
          ⟨fun k ↦ τ i ⁻¹' U_k k, fun k ↦ ⟨U_k k, hU_k_mem k, rfl⟩, rfl⟩,
        fun z hz ↦ Set.mem_iInter.mpr fun k ↦ ?_⟩
      rw [mem_weightedBowenBall_iff] at hz
      simp only [Set.mem_preimage, (hTower.semiconj_tau i).iterate_right k.1 z]
      refine hU_k_ball k ?_
      rw [Metric.mem_ball, dist_comm]
      exact hz i k.1 (by omega)
  choose V hV_mem hV_sub using hV_ex
  exact ⟨⋂ i : Fin (m + 1), V i, mem_weightedCoverJoin_iff.mpr ⟨V, hV_mem, rfl⟩,
    Set.subset_iInter hV_sub⟩

private lemma subset_weightedBowenBall_of_coverDiam_lt {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))} {ε : ℝ}
    (hdiam : ∀ i, coverDiam (𝒰 i) < ε) {n : ℕ} {E : Set (X 0)}
    (hE : E ∈ weightedCoverJoin (T 0) τ a 𝒰 n) {A : Set (X 0)} (hAE : A ⊆ E)
    {x₀ : X 0} (hx₀ : x₀ ∈ A) : A ⊆ weightedBowenBall T τ a n x₀ ε := by
  obtain ⟨V, hV, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
  intro y hy
  rw [mem_weightedBowenBall_iff]
  intro i j hj
  have hVi := hV i
  obtain ⟨h, hH⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : weightedHorizon a i n ≠ 0)
  rw [hH, mem_dynSetCover_succ_iff] at hVi
  obtain ⟨W, hW, hVi_eq⟩ := hVi
  let t : Fin (h + 1) := ⟨j, by omega⟩
  obtain ⟨U, hU_mem, hWU⟩ := mem_coverPreimage_iff.mp (hW t)
  have hx₀_V : x₀ ∈ V i := (Set.mem_iInter.mp (hAE hx₀)) i
  have hy_V : y ∈ V i := (Set.mem_iInter.mp (hAE hy)) i
  rw [hVi_eq, Set.mem_iInter] at hx₀_V hy_V
  have hx₀_U : (T i)^[j] (τ i x₀) ∈ U := by
    have h1 : (T 0)^[j] x₀ ∈ W t := hx₀_V t
    rw [← hWU, Set.mem_preimage, (hTower.semiconj_tau i).iterate_right j x₀] at h1
    exact h1
  have hy_U : (T i)^[j] (τ i y) ∈ U := by
    have h1 : (T 0)^[j] y ∈ W t := hy_V t
    rw [← hWU, Set.mem_preimage, (hTower.semiconj_tau i).iterate_right j y] at h1
    exact h1
  exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ U))
    hx₀_U hy_U).trans_lt ((diam_le_coverDiam hU_mem).trans_lt (hdiam i))

/-- Lebesgue-number upper bound $P^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) \le
P^{\mathbf{a}}(T_1, Z, \varepsilon, f)$ when every ball of radius $\varepsilon$ lies inside a
cover element. -/
theorem localWeightedPressure_le_weightedScalePressure_of_lebesgue {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))} {ε : ℝ}
    (hleb : ∀ i (y : X i), ∃ U ∈ 𝒰 i, Metric.ball y ε ⊆ U)
    (Z : Set (X 0)) (f : X 0 → ℝ) :
    localWeightedPressure (T 0) τ a 𝒰 Z f ≤ weightedScalePressure T τ a Z ε f := by
  rw [localWeightedPressure_def, weightedScalePressure_def]
  refine sInf_coe_zero_le_of_le fun s ↦ ?_
  rw [localWeightedPressureMeasure_def, weightedPressureMeasure_def]
  refine iSup_mono fun N ↦ ?_
  rw [localWeightedPressurePremeasure_def, weightedPressurePremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isBowenSubcover_iff] at hc
  refine ⟨isLocalCoverSubcover_iff.mpr ⟨fun j n A hcj ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, hne, hm, x, hx_sub⟩ := hc.1 j n A hcj
  obtain ⟨E, hE, hball⟩ := exists_mem_weightedCoverJoin_of_lebesgue hTower a hleb n x
  exact ⟨hn, hne, hm, E, hE, hx_sub.trans hball⟩

/-- Small-diameter lower bound $P^{\mathbf{a}}(T_1, Z, \varepsilon, f) \le
P^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f)$ when $\mathrm{diam}(\mathcal{U}_i) < \varepsilon$
for all $i$. -/
theorem weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hTower : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))}
    {ε : ℝ} (hdiam : ∀ i, coverDiam (𝒰 i) < ε) (Z : Set (X 0)) (f : X 0 → ℝ) :
    weightedScalePressure T τ a Z ε f ≤ localWeightedPressure (T 0) τ a 𝒰 Z f := by
  rw [weightedScalePressure_def, localWeightedPressure_def]
  refine sInf_coe_zero_le_of_le fun s ↦ ?_
  rw [weightedPressureMeasure_def, localWeightedPressureMeasure_def]
  refine iSup_mono fun N ↦ ?_
  rw [weightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isLocalCoverSubcover_iff] at hc
  refine ⟨isBowenSubcover_iff.mpr ⟨fun j n A hcj ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, ⟨x₀, hx₀⟩, hm, E, hE, hAE⟩ := hc.1 j n A hcj
  exact ⟨hn, ⟨x₀, hx₀⟩, hm, x₀, subset_weightedBowenBall_of_coverDiam_lt hTower a hdiam hE hAE hx₀⟩

/-- Lebesgue-number upper bound $P_W^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) \le
P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f)$. -/
theorem avgLocalWeightedPressure_le_avgWeightedScalePressure_of_lebesgue {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))} {ε : ℝ}
    (hleb : ∀ i (y : X i), ∃ U ∈ 𝒰 i, Metric.ball y ε ⊆ U)
    (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgLocalWeightedPressure (T 0) τ a 𝒰 Z f ≤ avgWeightedScalePressure T τ a Z ε f := by
  rw [avgLocalWeightedPressure_def, avgWeightedScalePressure_def]
  refine sInf_coe_zero_le_of_le fun s ↦ ?_
  rw [avgLocalWeightedPressureMeasure_def, avgWeightedPressureMeasure_def]
  refine iSup_mono fun N ↦ ?_
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
    avgWeightedPressurePremeasure_def, avgWeightedPressureFnPremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isWeightedBowenCover_iff] at hc
  refine ⟨isWeightedLocalCover_iff.mpr ⟨fun j n A w hcj ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, hw, hne, hm, x, hx_sub⟩ := hc.1 j n A w hcj
  obtain ⟨E, hE, hball⟩ := exists_mem_weightedCoverJoin_of_lebesgue hTower a hleb n x
  exact ⟨hn, hw, hne, hm, E, hE, hx_sub.trans hball⟩

/-- Small-diameter lower bound $P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f) \le
P_W^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f)$ when $\mathrm{diam}(\mathcal{U}_i) < \varepsilon$
for all $i$. -/
theorem avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hTower : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))}
    {ε : ℝ} (hdiam : ∀ i, coverDiam (𝒰 i) < ε) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z ε f ≤ avgLocalWeightedPressure (T 0) τ a 𝒰 Z f := by
  rw [avgWeightedScalePressure_def, avgLocalWeightedPressure_def]
  refine sInf_coe_zero_le_of_le fun s ↦ ?_
  rw [avgWeightedPressureMeasure_def, avgLocalWeightedPressureMeasure_def]
  refine iSup_mono fun N ↦ ?_
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressureFnPremeasure_def,
    avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isWeightedLocalCover_iff] at hc
  refine ⟨isWeightedBowenCover_iff.mpr ⟨fun j n A w hcj ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, hw, ⟨x₀, hx₀⟩, hm, E, hE, hAE⟩ := hc.1 j n A w hcj
  exact ⟨hn, hw, ⟨x₀, hx₀⟩, hm, x₀,
    subset_weightedBowenBall_of_coverDiam_lt hTower a hdiam hE hAE hx₀⟩

private lemma exists_common_lebesgue {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) :
    ∃ ε > 0, ∀ i (y : X i), ∃ U ∈ 𝒰 i, Metric.ball y ε ⊆ U := by
  choose δ_i hδ_i_pos hleb_i using fun i : Fin (m + 1) ↦
    lebesgue_number_lemma_of_metric_sUnion isCompact_univ
      (fun U hU ↦ (h𝒰_cov i).isOpen hU) (h𝒰_cov i).isSetCover
  let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
  refine ⟨ε₀, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_i_pos i, fun i y ↦ ?_⟩
  obtain ⟨U, hU, hball⟩ := hleb_i i y (Set.mem_univ y)
  exact ⟨U, hU, (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ i))).trans hball⟩

/-- **Theorem 2.5 (Supremum over all open covers for $P^{\mathbf{a}}$)**:
$$P^{\mathbf{a}}(Z, f) = \sup_{\{\mathcal{U}_i\}} P^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f).$$ -/
theorem weightedPressure_eq_iSup_localWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    weightedPressure T τ a Z f =
      ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, IsOpenCover Set.univ (𝒰 i)),
        localWeightedPressure (T 0) τ a 𝒰 Z f := by
  refine le_antisymm ?_ (iSup₂_le fun 𝒰 h𝒰 ↦ ?_)
  · rw [weightedPressure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    choose 𝒰 _ h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
      exists_finite_openCover_coverDiam_lt (X := X i) hε
    exact (weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt hTower a h𝒰_diam Z
      f).trans (le_iSup₂_of_le 𝒰 h𝒰_cov le_rfl)
  · obtain ⟨ε₀, hε₀, hleb⟩ := exists_common_lebesgue h𝒰
    rw [weightedPressure_def]
    exact (localWeightedPressure_le_weightedScalePressure_of_lebesgue hTower a hleb Z f).trans
      (le_iSup₂_of_le ε₀ hε₀ le_rfl)

/-- **Theorem 2.5 (Supremum over finite open covers for $P^{\mathbf{a}}$)**:
$$P^{\mathbf{a}}(Z, f) =
\sup_{\{\mathcal{U}_i\} \text{ finite}} P^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f).$$ -/
theorem weightedPressure_eq_iSup_finite_localWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    weightedPressure T τ a Z f =
      ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, (𝒰 i).Finite ∧ IsOpenCover Set.univ (𝒰 i)),
        localWeightedPressure (T 0) τ a 𝒰 Z f := by
  refine le_antisymm ?_ (iSup₂_le fun 𝒰 h𝒰 ↦ ?_)
  · rw [weightedPressure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    choose 𝒰 h𝒰_fin h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
      exists_finite_openCover_coverDiam_lt (X := X i) hε
    exact (weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt hTower a h𝒰_diam Z
      f).trans (le_iSup₂_of_le 𝒰 (fun i ↦ ⟨h𝒰_fin i, h𝒰_cov i⟩) le_rfl)
  · rw [weightedPressure_eq_iSup_localWeightedPressure hTower a Z f]
    exact le_iSup₂_of_le 𝒰 (fun i ↦ (h𝒰 i).2) le_rfl

/-- **Theorem 2.5 (Supremum over all open covers for $P_W^{\mathbf{a}}$)**:
$$P_W^{\mathbf{a}}(Z, f) = \sup_{\{\mathcal{U}_i\}} P_W^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f).$$ -/
theorem avgWeightedPressure_eq_iSup_avgLocalWeightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgWeightedPressure T τ a Z f =
      ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, IsOpenCover Set.univ (𝒰 i)),
        avgLocalWeightedPressure (T 0) τ a 𝒰 Z f := by
  refine le_antisymm ?_ (iSup₂_le fun 𝒰 h𝒰 ↦ ?_)
  · rw [avgWeightedPressure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    choose 𝒰 _ h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
      exists_finite_openCover_coverDiam_lt (X := X i) hε
    exact (avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt hTower a h𝒰_diam Z
      f).trans (le_iSup₂_of_le 𝒰 h𝒰_cov le_rfl)
  · obtain ⟨ε₀, hε₀, hleb⟩ := exists_common_lebesgue h𝒰
    rw [avgWeightedPressure_def]
    exact (avgLocalWeightedPressure_le_avgWeightedScalePressure_of_lebesgue hTower a hleb Z
      f).trans (le_iSup₂_of_le ε₀ hε₀ le_rfl)

/-- **Theorem 2.5 (Supremum over finite open covers for $P_W^{\mathbf{a}}$)**:
$$P_W^{\mathbf{a}}(Z, f) =
\sup_{\{\mathcal{U}_i\} \text{ finite}} P_W^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f).$$ -/
theorem avgWeightedPressure_eq_iSup_finite_avgLocalWeightedPressure {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hTower : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    avgWeightedPressure T τ a Z f =
      ⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, (𝒰 i).Finite ∧ IsOpenCover Set.univ (𝒰 i)),
        avgLocalWeightedPressure (T 0) τ a 𝒰 Z f := by
  refine le_antisymm ?_ (iSup₂_le fun 𝒰 h𝒰 ↦ ?_)
  · rw [avgWeightedPressure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    choose 𝒰 h𝒰_fin h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
      exists_finite_openCover_coverDiam_lt (X := X i) hε
    exact (avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt hTower a h𝒰_diam Z
      f).trans (le_iSup₂_of_le 𝒰 (fun i ↦ ⟨h𝒰_fin i, h𝒰_cov i⟩) le_rfl)
  · rw [avgWeightedPressure_eq_iSup_avgLocalWeightedPressure hTower a Z f]
    exact le_iSup₂_of_le 𝒰 (fun i ↦ (h𝒰 i).2) le_rfl

/-- Maximum cover diameter $\max_{0 \le i \le m} \mathrm{diam}(\mathcal{U}_i)$ of a tuple of open
covers on a factor tower. -/
noncomputable def maxCoverDiam {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    (𝒰 : ∀ i, Set (Set (X i))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ coverDiam (𝒰 i)

lemma maxCoverDiam_def {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)]
    (𝒰 : ∀ i, Set (Set (X i))) :
    maxCoverDiam 𝒰 = Finset.univ.sup' Finset.univ_nonempty fun i ↦ coverDiam (𝒰 i) := by rfl

/-- The filter of open-cover tuples with $\max_i \mathrm{diam}(\mathcal{U}_i) \to 0$ is nontrivial
(`NeBot`), ensuring uniqueness of small-diameter limits. -/
theorem neBot_comap_maxCoverDiam {m : ℕ} (X : Fin (m + 1) → Type*)
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] :
    Filter.NeBot (Filter.comap
      (fun 𝒰 : {𝒰 : ∀ i, Set (Set (X i)) // ∀ i, IsOpenCover Set.univ (𝒰 i)} ↦
        maxCoverDiam 𝒰.1) (𝓝 0)) := by
  rw [Filter.comap_neBot_iff]
  intro S hS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS
  choose 𝒰 _ h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
    exists_finite_openCover_coverDiam_lt (X := X i) hδ
  refine ⟨⟨𝒰, h𝒰_cov⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg]
  · rw [maxCoverDiam_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ h𝒰_diam i
  · rw [maxCoverDiam_def]
    exact (coverDiam_nonneg (𝒰 0)).trans
      (Finset.le_sup' (f := fun i ↦ coverDiam (𝒰 i)) (Finset.mem_univ 0))

/-- **Theorem 2.5 (Small-diameter limit for $P^{\mathbf{a}}$)**:
$$\lim_{\max_i \mathrm{diam}(\mathcal{U}_i) \to 0} P^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f) =
P^{\mathbf{a}}(Z, f).$$ -/
theorem tendsto_localWeightedPressure_small_diam {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    Tendsto
      (fun 𝒰 : {𝒰 : ∀ i, Set (Set (X i)) // ∀ i, IsOpenCover Set.univ (𝒰 i)} ↦
        localWeightedPressure (T 0) τ a 𝒰.1 Z f)
      (Filter.comap (fun 𝒰 ↦ maxCoverDiam 𝒰.1) (𝓝 0))
      (𝓝 (weightedPressure T τ a Z f)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [weightedPressure_def] at hb
    have hex : ∃ ε > 0, b < weightedScalePressure T τ a Z ε f := by
      by_contra hall; push Not at hall; exact not_le_of_gt hb (iSup₂_le hall)
    obtain ⟨ε, hε, hbε⟩ := hex
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun 𝒰 h𝒰 ↦ hbε.trans_le ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at h𝒰
    have hlt : maxCoverDiam 𝒰.1 < ε := (le_abs_self _).trans_lt h𝒰
    rw [maxCoverDiam_def, Finset.sup'_lt_iff] at hlt
    exact weightedScalePressure_le_localWeightedPressure_of_coverDiam_lt hTower a
      (fun i ↦ hlt i (Finset.mem_univ i)) Z f
  · refine ⟨Set.univ, Filter.univ_mem, fun 𝒰 _ ↦ ?_⟩
    rw [weightedPressure_eq_iSup_localWeightedPressure hTower a Z f] at hb
    exact (le_iSup₂_of_le 𝒰.1 𝒰.2 le_rfl).trans_lt hb

/-- **Theorem 2.5 (Small-diameter limit for $P_W^{\mathbf{a}}$)**:
$$\lim_{\max_i \mathrm{diam}(\mathcal{U}_i) \to 0} P_W^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f) =
P_W^{\mathbf{a}}(Z, f).$$ -/
theorem tendsto_avgLocalWeightedPressure_small_diam {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    Tendsto
      (fun 𝒰 : {𝒰 : ∀ i, Set (Set (X i)) // ∀ i, IsOpenCover Set.univ (𝒰 i)} ↦
        avgLocalWeightedPressure (T 0) τ a 𝒰.1 Z f)
      (Filter.comap (fun 𝒰 ↦ maxCoverDiam 𝒰.1) (𝓝 0))
      (𝓝 (avgWeightedPressure T τ a Z f)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [avgWeightedPressure_def] at hb
    have hex : ∃ ε > 0, b < avgWeightedScalePressure T τ a Z ε f := by
      by_contra hall; push Not at hall; exact not_le_of_gt hb (iSup₂_le hall)
    obtain ⟨ε, hε, hbε⟩ := hex
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun 𝒰 h𝒰 ↦ hbε.trans_le ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at h𝒰
    have hlt : maxCoverDiam 𝒰.1 < ε := (le_abs_self _).trans_lt h𝒰
    rw [maxCoverDiam_def, Finset.sup'_lt_iff] at hlt
    exact avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt hTower a
      (fun i ↦ hlt i (Finset.mem_univ i)) Z f
  · refine ⟨Set.univ, Filter.univ_mem, fun 𝒰 _ ↦ ?_⟩
    rw [avgWeightedPressure_eq_iSup_avgLocalWeightedPressure hTower a Z f] at hb
    exact (le_iSup₂_of_le 𝒰.1 𝒰.2 le_rfl).trans_lt hb

/-- **Theorem 2.5 (Full Five-Term Localization Identity)**:
$$P^{\mathbf{a}}(Z, f) = \sup_{\{\mathcal{U}_i\}} P^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f) =
P_W^{\mathbf{a}}(Z, f) = \sup_{\{\mathcal{U}_i\}} P_W^{\mathbf{a}}(Z, \{\mathcal{U}_i\}, f),$$
together with both small-diameter limits as $\max_i \mathrm{diam}(\mathcal{U}_i) \to 0$. -/
theorem weightedPressure_eq_local_and_avg_identities {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (Z : Set (X 0)) (f : C(X 0, ℝ)) :
    weightedPressure T τ a Z f =
        (⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, IsOpenCover Set.univ (𝒰 i)),
          localWeightedPressure (T 0) τ a 𝒰 Z f) ∧
      weightedPressure T τ a Z f = avgWeightedPressure T τ a Z f ∧
      avgWeightedPressure T τ a Z f =
        (⨆ (𝒰 : ∀ i, Set (Set (X i))) (_ : ∀ i, IsOpenCover Set.univ (𝒰 i)),
          avgLocalWeightedPressure (T 0) τ a 𝒰 Z f) ∧
      Tendsto
        (fun 𝒰 : {𝒰 : ∀ i, Set (Set (X i)) // ∀ i, IsOpenCover Set.univ (𝒰 i)} ↦
          localWeightedPressure (T 0) τ a 𝒰.1 Z f)
        (Filter.comap (fun 𝒰 ↦ maxCoverDiam 𝒰.1) (𝓝 0))
        (𝓝 (weightedPressure T τ a Z f)) ∧
      Tendsto
        (fun 𝒰 : {𝒰 : ∀ i, Set (Set (X i)) // ∀ i, IsOpenCover Set.univ (𝒰 i)} ↦
          avgLocalWeightedPressure (T 0) τ a 𝒰.1 Z f)
        (Filter.comap (fun 𝒰 ↦ maxCoverDiam 𝒰.1) (𝓝 0))
        (𝓝 (weightedPressure T τ a Z f)) := by
  have heq := weightedPressure_eq_avgWeightedPressure hTower ha Z f
  refine ⟨weightedPressure_eq_iSup_localWeightedPressure hTower a Z f, heq,
    avgWeightedPressure_eq_iSup_avgLocalWeightedPressure hTower a Z f,
    tendsto_localWeightedPressure_small_diam hTower a Z f, ?_⟩
  rw [heq]
  exact tendsto_avgLocalWeightedPressure_small_diam hTower a Z f

end Papers.arxiv_2307_08021
