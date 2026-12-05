module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.MaximalCycles.Measurability
public import Papers.arxiv_2310_00350.GeometricConnectivity.ComponentMoments

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Isolated Connected Subclusters on the Flat Torus: Bridge and Factorial Moments

Provides the deterministic bridge from isolated connected $k$-subclusters $\hat{N}_k(r, R)$ to
the $k$-cluster persistent Betti number $\beta_0^{r, R}$ and maximal $\pi$-value
$\Pi^{(k)}_{\max}$, together with the multivariate-Mecke first-moment lower bound and
second-factorial-moment upper bound for $\hat{N}_k(r, R)$ on `Dynamics.FlatTorus d`
(`main.tex` Appendix B, lines 689–713).

## Main declarations

- `Papers.arxiv_2310_00350.torusNumIsolatedSubclusters_le_kClusterPersistentBetti`,
  `Papers.arxiv_2310_00350.div_le_torusKClusterMaxPi_of_two_le_isolated`:
  deterministic inequality $\hat{N}_k(r, R) \le \beta_0^{r, R}$ and consequence
  $\hat{N}_k(r, R) \ge 2 \implies R / r \le \Pi^{(k)}_{\max}$.
- `Papers.arxiv_2310_00350.lintegral_torusNumIsolatedSubclusters_ge`:
  first-moment lower bound on $\mathbb{E}[\hat{N}_k(r, R)]$.
- `Papers.arxiv_2310_00350.lintegral_torusNumIsolatedSubclusters_mul_pred_le`:
  second-factorial-moment upper bound on $\mathbb{E}[\hat{N}_k(r, R)(\hat{N}_k(r, R) - 1)]$.

## Source correspondence

- `main.tex` Appendix B (lines 689–713): first and second moment bounds for $\hat{N}_k(r, R)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Deterministic Bridge from Isolated Subclusters to $\Pi^{(k)}_{\max}$ -/

section IsolatedBridge

private lemma walk_stays_in_isolated_subcluster {d : ℕ} {R : ℝ} {ω : PointConfig (FlatTorus d)}
    {S : Set (FlatTorus d)}
    (hisol : (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x R) = ∅)
    {a b : ω.pts} (w : (gilbertConfigGraph R ω).Walk a b) (ha : a.1 ∈ S) :
    b.1 ∈ S := by
  induction w with
  | nil => exact ha
  | @cons u v z huv w' ih =>
    have hv : v.1 ∈ S := by
      by_contra hvnot
      have hdist : dist v.1 u.1 ≤ R := by
        rw [dist_comm]
        exact ((gilbertConfigGraph_adj_iff R ω u v).mp huv).2
      have hmem : v.1 ∈ (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x R) :=
        ⟨⟨v.2, hvnot⟩, mem_iUnion₂.mpr ⟨u.1, ha, Metric.mem_closedBall.mpr hdist⟩⟩
      rw [hisol] at hmem
      exact hmem
    exact ih hv

private lemma walk_from_subcluster_to_gilbert {d : ℕ} {r : ℝ} {ω : PointConfig (FlatTorus d)}
    {S : Set (FlatTorus d)} (hS : S ⊆ ω.pts)
    {a b : S} (w : (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Walk a b) :
    (gilbertConfigGraph r ω).Reachable ⟨a.1, hS a.2⟩ ⟨b.1, hS b.2⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv w' ih =>
    have hadj : (gilbertConfigGraph r ω).Adj ⟨u.1, hS u.2⟩ ⟨v.1, hS v.2⟩ := by
      rw [gilbertConfigGraph_adj_iff]
      rw [SimpleGraph.geometricGraph_adj] at huv
      exact ⟨fun h ↦ huv.1 (Subtype.ext (Subtype.mk.inj h)), huv.2⟩
    exact hadj.reachable.trans ih

/-- Every isolated connected `k`-subcluster at `(r, R)` (`r ≤ R`, `1 ≤ k`) yields a distinct
active component in $\beta_0^{r, R}$, so $\hat{N}_k(r, R) \le \beta_0^{r, R}$. -/
theorem torusNumIsolatedSubclusters_le_kClusterPersistentBetti {d k : ℕ} (hk : 1 ≤ k)
    {r R : ℝ≥0} (hrR : r ≤ R) (ω : PointConfig (FlatTorus d)) :
    torusNumIsolatedSubclusters (r : ℝ) (R : ℝ) k ω ≤
      @kClusterPersistentBetti ω.pts (torusConfig_pts_finite ω).fintype ⊤
        (torusDistWeight ω) k r R hrR := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  rw [torusNumIsolatedSubclusters_def, kClusterPersistentBetti_eq_ncard_activeComponents]
  have hstd (t : ℝ≥0) : standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) t =
      gilbertConfigGraph (t : ℝ) ω := by
    ext a b
    simp only [standardSublevel_adj, SimpleGraph.top_adj, gilbertConfigGraph_adj_iff]
    exact and_congr_right fun _ ↦ by rw [← NNReal.coe_le_coe, torusDistWeight_mk]
  let 𝒜 : Set (Set (FlatTorus d)) :=
    {S : Set (FlatTorus d) | IsIsolatedSubcluster (r : ℝ) (R : ℝ) k ω S}
  let ℬ : Set (standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R).ConnectedComponent :=
    kClusterActiveComponents (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k r R
  have hS (S : 𝒜) := (isIsolatedSubcluster_iff (r : ℝ) (R : ℝ) k ω S.1).mp S.2
  have hne (S : 𝒜) : S.1.Nonempty := by
    have hpos : 0 < S.1.ncard := by rw [(hS S).2.1]; omega
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  let rep (S : 𝒜) : ω.pts := ⟨(hne S).some, (hS S).1 (hne S).some_mem⟩
  let φ : 𝒜 → ℬ := fun S ↦
    ⟨(standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R).connectedComponentMk (rep S),
      by
        refine mem_kClusterActiveComponents_iff.mpr ⟨rep S, rfl, ?_⟩
        rw [clusterSize_eq_ncard_supp, hstd r]
        let C := (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk (rep S)
        have hsub : S.1 ⊆ Subtype.val '' C.supp := by
          intro y hy
          obtain ⟨w⟩ := (hS S).2.2.1.preconnected ⟨(hne S).some, (hne S).some_mem⟩ ⟨y, hy⟩
          have hreach := walk_from_subcluster_to_gilbert (hS S).1 w
          refine ⟨⟨y, (hS S).1 hy⟩, ?_, rfl⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
        calc k = S.1.ncard := (hS S).2.1.symm
          _ ≤ (Subtype.val '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = C.supp.ncard := Set.ncard_image_of_injective _ Subtype.val_injective⟩
  have hφ_inj : Injective φ := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    have hcomp :
        (standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R).connectedComponentMk
          (rep S₁) =
        (standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R).connectedComponentMk
          (rep S₂) := congrArg Subtype.val hEq
    have hreach : (gilbertConfigGraph (R : ℝ) ω).Reachable (rep S₁) (rep S₂) := by
      rw [← hstd R]
      exact SimpleGraph.ConnectedComponent.eq.mp hcomp
    obtain ⟨w⟩ := hreach
    have hmem1 : (rep S₂).1 ∈ S₁.1 :=
      walk_stays_in_isolated_subcluster (hS S₁).2.2.2 w (hne S₁).some_mem
    have hmem2 : (rep S₂).1 ∈ S₂.1 := (hne S₂).some_mem
    by_contra hneS
    have hdisj := (disjoint_and_dist_gt_of_ne_isIsolatedSubcluster
      (NNReal.coe_le_coe.mpr hrR) S₁.2 S₂.2 hneS).1
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  have : Finite ℬ := (Set.toFinite ℬ).to_subtype
  rw [← Nat.card_coe_set_eq 𝒜, ← Nat.card_coe_set_eq ℬ]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- Deterministic lower bound: for `2 ≤ k` and `r ≤ R`, having at least `2` isolated
`(r, R)`-subclusters implies `R / r ≤ torusKClusterMaxPi d k ω`. -/
theorem div_le_torusKClusterMaxPi_of_two_le_isolated {d k : ℕ} (hk : 2 ≤ k) {r R : ℝ≥0}
    (hrR : r ≤ R) {ω : PointConfig (FlatTorus d)}
    (h2 : 2 ≤ torusNumIsolatedSubclusters (r : ℝ) (R : ℝ) k ω) :
    (R : ℝ) / (r : ℝ) ≤ torusKClusterMaxPi d k ω := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  have hbetti : 2 ≤ kClusterPersistentBetti (⊤ : SimpleGraph ω.pts) (torusDistWeight ω)
      k r R hrR :=
    h2.trans (torusNumIsolatedSubclusters_le_kClusterPersistentBetti (by omega) hrR ω)
  have hcard : 0 < Fintype.card ω.pts := by
    have hle := kClusterPersistentBetti_le_card (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k hrR
    omega
  have : Nonempty ω.pts := Fintype.card_pos_iff.mp hcard
  have hW : ∀ u v : ω.pts, (⊤ : SimpleGraph ω.pts).Adj u v → 0 < torusDistWeight ω s(u, v) := by
    intro u v huv
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, torusDistWeight_mk]
    exact dist_pos.mpr fun h ↦ (by simpa using huv : u ≠ v) (Subtype.ext h)
  rw [torusKClusterMaxPi_def]
  exact div_le_kClusterMaxPi_of_pos_weight hk hW hrR SimpleGraph.connected_top hbetti

end IsolatedBridge

/-! ### 2. First- and Second-Moment Bounds for $\hat{N}_k(r, R)$ -/

section IsolatedSubclusterMoments

private lemma measurable_expNeg_torusUnionClosedBall_two (d k : ℕ) (r R : ℝ) (n : ℝ≥0) :
    Measurable fun x : Fin k → FlatTorus d ↦
      {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
        (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞)) x := by
  have hconn_m : MeasurableSet
      {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected} :=
    measurableSet_geometricGraph_invariant k r SimpleGraph.Connected
  refine Measurable.indicator ?_ hconn_m
  have hvol_m : Measurable fun x : Fin k → FlatTorus d ↦
      flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R) := by
    let A : Set ((Fin k → FlatTorus d) × FlatTorus d) :=
      ⋃ i : Fin k, {q | dist q.2 (q.1 i) ≤ R}
    have hA : MeasurableSet A := MeasurableSet.iUnion fun i ↦
      measurableSet_le
        (continuous_snd.dist ((continuous_apply i).comp continuous_fst)).measurable measurable_const
    have heq : (fun x : Fin k → FlatTorus d ↦
        flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) =
        fun x ↦ ∫⁻ y, A.indicator 1 (x, y) ∂flatTorusHaarMeasure d := by
      funext x
      have hslice :
          (fun y : FlatTorus d ↦ A.indicator (1 : ((Fin k → FlatTorus d) × FlatTorus d) → ℝ≥0∞)
            (x, y)) = (⋃ i, Metric.closedBall (x i) R).indicator 1 := by
        funext y
        by_cases hy : y ∈ ⋃ i, Metric.closedBall (x i) R
        · have hmem : (x, y) ∈ A := by
            rcases mem_iUnion.mp hy with ⟨i, hi⟩
            exact mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mp hi⟩
          rw [indicator_of_mem hmem, indicator_of_mem hy]; rfl
        · have hnot : (x, y) ∉ A := by
            intro hmem; rcases mem_iUnion.mp hmem with ⟨i, hi⟩
            exact hy (mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr hi⟩)
          rw [indicator_of_notMem hnot, indicator_of_notMem hy]
      rw [hslice, lintegral_indicator_one (MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall)]
    rw [heq]
    exact (measurable_one.indicator hA).lintegral_prod_right'
  exact (measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp
    (measurable_const.mul hvol_m)

/-- **First-moment lower bound** for isolated connected `k`-subclusters $\hat{N}_k(r, R)$ on
`FlatTorus d` (`main.tex:692–704`). -/
theorem lintegral_torusNumIsolatedSubclusters_ge {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hr_half : r / 2 < 1 / 2) (n : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-((n : ℝ) * (2 * R) ^ d * unitBallVolume d)) *
        ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        (((r / 2) ^ d * unitBallVolume d) ^ (k - 1))) ≤
      ∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [lintegral_torusNumIsolatedSubclusters hd r R (m + 1) n]
  let F : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
    {x : Fin (m + 1) → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
      (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞))
  have hF_meas : Measurable F := measurable_expNeg_torusUnionClosedBall_two d (m + 1) r R n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
  have hmp_split : MeasurePreserving e.symm
      ((flatTorusHaarMeasure d).prod (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d))
      (Measure.pi fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
  set c_exp : ℝ := Real.exp (-((n : ℝ) * (2 * R) ^ d * unitBallVolume d))
  have hR0 : 0 ≤ R := hr0.trans hrR
  have hpt (x₀ : FlatTorus d) (x' : Fin m → FlatTorus d) :
      (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ (r / 2)).indicator
        (fun _ ↦ ENNReal.ofReal c_exp) x' ≤ F (Fin.cons x₀ x') := by
    let x_full : Fin (m + 1) → FlatTorus d := Fin.cons x₀ x'
    change _ ≤ F x_full
    by_cases hx' : x' ∈ Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ (r / 2)
    · rw [indicator_of_mem hx']
      have hdist_x₀ (i : Fin (m + 1)) : dist (x_full i) x₀ ≤ r / 2 :=
        Fin.cases (by dsimp only [x_full]; rw [Fin.cons_zero, dist_self]; linarith)
          (fun j ↦ Metric.mem_closedBall.mp (hx' j (mem_univ j))) i
      have hconn : (SimpleGraph.geometricGraph x_full r).Connected := by
        have : Nonempty (Fin (m + 1)) := ⟨0⟩
        refine ⟨fun i j ↦ ?_⟩
        by_cases hij : i = j
        · rw [hij]
        · refine SimpleGraph.Adj.reachable ((SimpleGraph.geometricGraph_adj x_full r i j).mpr
            ⟨hij, ?_⟩)
          linarith [dist_triangle_right (x_full i) (x_full j) x₀, hdist_x₀ i, hdist_x₀ j]
      have hunion_sub : (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) R) ⊆
          Metric.closedBall x₀ (2 * R) := by
        intro z hz
        rcases mem_iUnion.mp hz with ⟨i, hi⟩
        rw [Metric.mem_closedBall] at hi ⊢
        linarith [dist_triangle z (x_full i) x₀, hdist_x₀ i]
      have hvol_le : flatTorusHaarMeasure d
          (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) R) ≤
          ENNReal.ofReal ((2 * R) ^ d * unitBallVolume d) :=
        (measure_mono hunion_sub).trans (flatTorusHaarMeasure_closedBall_le x₀ (by positivity))
      have hmul_le : (n : ℝ≥0∞) * flatTorusHaarMeasure d
          (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) R) ≤
          ENNReal.ofReal ((n : ℝ) * (2 * R) ^ d * unitBallVolume d) := by
        calc (n : ℝ≥0∞) * flatTorusHaarMeasure d
              (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) R)
            ≤ (n : ℝ≥0∞) * ENNReal.ofReal ((2 * R) ^ d * unitBallVolume d) :=
              mul_le_mul_right hvol_le _
          _ = ENNReal.ofReal ((n : ℝ) * (2 * R) ^ d * unitBallVolume d) := by
              rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
                ← ENNReal.ofReal_mul (NNReal.coe_nonneg n), mul_assoc]
      have hexp_ge : ENNReal.ofReal c_exp ≤
          (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
            (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) R)) : ℝ≥0∞) := by
        rw [show ENNReal.ofReal c_exp =
            (ENNReal.expNeg (ENNReal.ofReal ((n : ℝ) * (2 * R) ^ d * unitBallVolume d)) : ℝ≥0∞)
            from (expNeg_ofReal_eq (mul_nonneg (mul_nonneg (NNReal.coe_nonneg n)
              (pow_nonneg (by positivity) d)) (unitBallVolume_nonneg d))).symm]
        exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul_le)
      rwa [show F x_full = (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
        (⋃ i, Metric.closedBall (x_full i) R)) : ℝ≥0∞) from indicator_of_mem hconn _]
    · rw [indicator_of_notMem hx']
      exact zero_le
  have hint_ge : ENNReal.ofReal (c_exp * (((r / 2) ^ d * unitBallVolume d) ^ m)) ≤
      ∫⁻ x : Fin (m + 1) → FlatTorus d, F x
        ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) := by
    rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
      MeasureTheory.lintegral_prod (fun p ↦ F (e.symm p))
        (hF_meas.comp e.symm.measurable).aemeasurable]
    calc ENNReal.ofReal (c_exp * (((r / 2) ^ d * unitBallVolume d) ^ m))
        = ∫⁻ _x₀ : FlatTorus d,
            ENNReal.ofReal c_exp * (ENNReal.ofReal ((r / 2) ^ d * unitBallVolume d)) ^ m
            ∂flatTorusHaarMeasure d := by
          rw [lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (by positivity) d)
              (unitBallVolume_nonneg d)),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d,
              (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ (r / 2)).indicator
                (fun _ ↦ ENNReal.ofReal c_exp) x'
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d := by
          refine lintegral_congr fun x₀ ↦ ?_
          rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
            Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            flatTorusHaarMeasure_closedBall x₀ (by positivity) hr_half]
      _ ≤ ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d :=
          lintegral_mono fun x₀ ↦ lintegral_mono fun x' ↦ hpt x₀ x'
      _ = ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, F (e.symm (x₀, x'))
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d := by
          refine lintegral_congr fun x₀ ↦ lintegral_congr fun x' ↦ ?_
          change F (Fin.cons x₀ x') = F (Fin.insertNth 0 x₀ x')
          simp only [Fin.insertNth_zero]
          rfl
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
  have hpref : ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) =
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hfac_pos,
      ENNReal.ofReal_pow (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (c_exp * ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          (((r / 2) ^ d * unitBallVolume d) ^ (m + 1 - 1)))
      = ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          ENNReal.ofReal (c_exp * (((r / 2) ^ d * unitBallVolume d) ^ m)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [Nat.add_sub_cancel]; ring
    _ ≤ ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) *
          ∫⁻ x : Fin (m + 1) → FlatTorus d, F x
            ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) := by
        rw [hpref]
        exact mul_le_mul_right hint_ge _

/-- **Second factorial moment upper bound** for isolated connected `k`-subclusters $\hat{N}_k(r, R)$
on `FlatTorus d` (`main.tex:709`): splits disjoint-ball pairs (`≤ (𝔼[N̂_k])²`) from overlapping
pairs bounded by `O(n^{2k} R^d r^{2d(k-1)})`. -/
theorem lintegral_torusNumIsolatedSubclusters_mul_pred_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hkr : ((k - 1 : ℕ) : ℝ) * r ≤ R) (n : ℝ≥0) :
    ∫⁻ ω, ((torusNumIsolatedSubclusters r R k ω *
        (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≤
      (∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d)) ^ 2 +
      ENNReal.ofReal (((n : ℝ) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) *
        ((4 * R) ^ d * unitBallVolume d) *
        (((((k - 1 : ℕ) : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * (k - 1)))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hR0 : 0 ≤ R := hr0.trans hrR
  let πk : Measure (Fin (m + 1) → FlatTorus d) :=
    Measure.pi fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d
  let F : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
    {x : Fin (m + 1) → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
      (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞))
  have hF_meas : Measurable F := measurable_expNeg_torusUnionClosedBall_two d (m + 1) r R n
  let R₀ : ℝ := (m : ℝ) * r
  have hR₀ : 0 ≤ R₀ := by positivity
  let B_near : Set ((Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d)) :=
    {p | (∀ i : Fin (m + 1), p.1 i ∈ Metric.closedBall (p.1 0) R₀) ∧
      p.2 0 ∈ Metric.closedBall (p.1 0) (4 * R) ∧
      (∀ j : Fin (m + 1), p.2 j ∈ Metric.closedBall (p.2 0) R₀)}
  let E_pair : Set ((Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d)) :=
    {p | (SimpleGraph.geometricGraph p.1 r).Connected ∧
      (SimpleGraph.geometricGraph p.2 r).Connected ∧
      ∀ i j : Fin (m + 1), R < dist (p.1 i) (p.2 j)}
  let H : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
    fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
      ((⋃ i, Metric.closedBall (p.1 i) R) ∪ (⋃ j, Metric.closedBall (p.2 j) R))) : ℝ≥0∞)
  have hpt (p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d)) :
      E_pair.indicator H p ≤ F p.1 * F p.2 + B_near.indicator 1 p := by
    by_cases hp : p ∈ E_pair
    · rw [indicator_of_mem hp]
      by_cases hfar : ∀ i j : Fin (m + 1), 2 * R < dist (p.1 i) (p.2 j)
      · have hdisj : Disjoint (⋃ i, Metric.closedBall (p.1 i) R)
            (⋃ j, Metric.closedBall (p.2 j) R) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          rcases mem_iUnion.mp hz1 with ⟨i, hi⟩
          rcases mem_iUnion.mp hz2 with ⟨j, hj⟩
          have h1 : dist (p.1 i) z ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hi
          have h2 : dist z (p.2 j) ≤ R := Metric.mem_closedBall.mp hj
          linarith [dist_triangle (p.1 i) z (p.2 j), hfar i j]
        have hvol_add : flatTorusHaarMeasure d
            ((⋃ i, Metric.closedBall (p.1 i) R) ∪ (⋃ j, Metric.closedBall (p.2 j) R)) =
            flatTorusHaarMeasure d (⋃ i, Metric.closedBall (p.1 i) R) +
            flatTorusHaarMeasure d (⋃ j, Metric.closedBall (p.2 j) R) :=
          measure_union hdisj (MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall)
        have hH_eq : H p = F p.1 * F p.2 := by
          dsimp only [H, F]
          rw [indicator_of_mem hp.1, indicator_of_mem hp.2.1, hvol_add, mul_add,
            ENNReal.expNeg_add, ENNReal.coe_mul]
        rw [hH_eq]
        exact le_self_add
      · push Not at hfar
        obtain ⟨i₀, j₀, hij⟩ := hfar
        have hmem_near : p ∈ B_near := by
          refine ⟨fun i ↦ Metric.mem_closedBall.mpr ?_,
            Metric.mem_closedBall.mpr ?_, fun j ↦ Metric.mem_closedBall.mpr ?_⟩
          · simpa [R₀] using dist_le_pred_mul_of_geometricGraph_connected hr0 hp.1 i 0
          · have hx := dist_le_pred_mul_of_geometricGraph_connected hr0 hp.1 i₀ 0
            have hy := dist_le_pred_mul_of_geometricGraph_connected hr0 hp.2.1 0 j₀
            have htri1 := dist_triangle (p.2 0) (p.2 j₀) (p.1 i₀)
            have htri2 := dist_triangle (p.2 0) (p.1 i₀) (p.1 0)
            rw [dist_comm (p.2 j₀) (p.1 i₀)] at htri1
            simp only [Nat.add_sub_cancel] at hx hy hkr
            linarith
          · simpa [R₀] using dist_le_pred_mul_of_geometricGraph_connected hr0 hp.2.1 j 0
        rw [indicator_of_mem hmem_near, Pi.one_apply]
        have hH_le : H p ≤ 1 := by dsimp only [H]; exact_mod_cast ENNReal.expNeg_le_one _
        exact hH_le.trans le_add_self
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hprod_F : ∫⁻ p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d),
      F p.1 * F p.2 ∂(πk.prod πk) = (∫⁻ x, F x ∂πk) ^ 2 := by
    rw [MeasureTheory.lintegral_prod_mul hF_meas.aemeasurable hF_meas.aemeasurable, sq]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
  have hmp_split : MeasurePreserving e.symm
      ((flatTorusHaarMeasure d).prod (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d)) πk :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
  have he_symm_eq (y₀ : FlatTorus d) (y' : Fin m → FlatTorus d) :
      e.symm (y₀, y') = Fin.cons y₀ y' := by
    ext i
    exact congrFun (Fin.insertNth_zero (α := fun _ ↦ FlatTorus d) y₀ y') i
  have hB_meas : MeasurableSet B_near := by
    have h1 : MeasurableSet {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
        ∀ i : Fin (m + 1), p.1 i ∈ Metric.closedBall (p.1 0) R₀} := by
      rw [show {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
          ∀ i : Fin (m + 1), p.1 i ∈ Metric.closedBall (p.1 0) R₀} =
          ⋂ i : Fin (m + 1), {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
            dist (p.1 i) (p.1 0) ≤ R₀} by ext p; simp [Metric.mem_closedBall]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (((continuous_apply i).comp continuous_fst).dist
          ((continuous_apply 0).comp continuous_fst)).measurable measurable_const
    have h2 : MeasurableSet {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
        p.2 0 ∈ Metric.closedBall (p.1 0) (4 * R)} :=
      measurableSet_le
        (((continuous_apply 0).comp continuous_snd).dist
          ((continuous_apply 0).comp continuous_fst)).measurable measurable_const
    have h3 : MeasurableSet {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
        ∀ j : Fin (m + 1), p.2 j ∈ Metric.closedBall (p.2 0) R₀} := by
      rw [show {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
          ∀ j : Fin (m + 1), p.2 j ∈ Metric.closedBall (p.2 0) R₀} =
          ⋂ j : Fin (m + 1), {p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d) |
            dist (p.2 j) (p.2 0) ≤ R₀} by ext p; simp [Metric.mem_closedBall]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le
        (((continuous_apply j).comp continuous_snd).dist
          ((continuous_apply 0).comp continuous_snd)).measurable measurable_const
    exact h1.inter (h2.inter h3)
  have hnear_int : ∫⁻ p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d),
      B_near.indicator 1 p ∂(πk.prod πk) ≤
      ENNReal.ofReal (((4 * R) ^ d * unitBallVolume d) *
        ((R₀ ^ d * unitBallVolume d) ^ (2 * m))) := by
    rw [MeasureTheory.lintegral_prod (fun p ↦ B_near.indicator 1 p)
      (measurable_one.indicator hB_meas).aemeasurable]
    have hinner_y (x : Fin (m + 1) → FlatTorus d) :
        ∫⁻ y : Fin (m + 1) → FlatTorus d, B_near.indicator 1 (x, y) ∂πk ≤
          ({x : Fin (m + 1) → FlatTorus d |
            ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1 x) *
          (ENNReal.ofReal ((4 * R) ^ d * unitBallVolume d) *
            (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m) := by
      by_cases hx : ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀
      · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
        have hslice_meas : Measurable (fun y : Fin (m + 1) → FlatTorus d ↦
            B_near.indicator (1 : ((Fin (m + 1) → FlatTorus d) ×
              (Fin (m + 1) → FlatTorus d)) → ℝ≥0∞) (x, y)) :=
          (measurable_one.indicator hB_meas).comp (measurable_const.prodMk measurable_id)
        rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
          MeasureTheory.lintegral_prod (fun p ↦ B_near.indicator 1 (x, e.symm p))
            (hslice_meas.comp e.symm.measurable).aemeasurable]
        calc ∫⁻ y₀ : FlatTorus d,
                ∫⁻ y' : Fin m → FlatTorus d, B_near.indicator 1 (x, e.symm (y₀, y'))
                  ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
                ∂flatTorusHaarMeasure d
            ≤ ∫⁻ y₀ : FlatTorus d,
                ∫⁻ y' : Fin m → FlatTorus d,
                  (Metric.closedBall (x 0) (4 * R)).indicator (fun _ ↦
                    (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall y₀ R₀).indicator 1 y') y₀
                  ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
                ∂flatTorusHaarMeasure d := by
              refine lintegral_mono fun y₀ ↦ lintegral_mono fun y' ↦ ?_
              rw [he_symm_eq y₀ y']
              by_cases hmem : (x, Fin.cons y₀ y') ∈ B_near
              · rw [indicator_of_mem hmem, Pi.one_apply]
                have hy₀ : y₀ ∈ Metric.closedBall (x 0) (4 * R) := hmem.2.1
                have hy' : y' ∈ Set.univ.pi fun _ : Fin m ↦ Metric.closedBall y₀ R₀ :=
                  fun j _ ↦ hmem.2.2 j.succ
                rw [indicator_of_mem hy₀, indicator_of_mem hy', Pi.one_apply]
              · rw [indicator_of_notMem hmem]
                exact zero_le
          _ = ∫⁻ y₀ : FlatTorus d,
                (Metric.closedBall (x 0) (4 * R)).indicator
                  (fun y₀ ↦ (flatTorusHaarMeasure d (Metric.closedBall y₀ R₀)) ^ m) y₀
                ∂flatTorusHaarMeasure d := by
              refine lintegral_congr fun y₀ ↦ ?_
              by_cases hy₀ : y₀ ∈ Metric.closedBall (x 0) (4 * R)
              · simp_rw [indicator_of_mem hy₀]
                rw [lintegral_indicator_one
                      (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
                  Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              · simp [hy₀]
          _ ≤ ∫⁻ y₀ : FlatTorus d,
                (Metric.closedBall (x 0) (4 * R)).indicator
                  (fun _ ↦ (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m) y₀
                ∂flatTorusHaarMeasure d := by
              refine lintegral_mono fun y₀ ↦ ?_
              by_cases hy₀ : y₀ ∈ Metric.closedBall (x 0) (4 * R)
              · rw [indicator_of_mem hy₀, indicator_of_mem hy₀]
                exact pow_le_pow_left' (flatTorusHaarMeasure_closedBall_le y₀ hR₀) m
              · simp [hy₀]
          _ = (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m *
                flatTorusHaarMeasure d (Metric.closedBall (x 0) (4 * R)) :=
              lintegral_indicator_const measurableSet_closedBall _
          _ ≤ ENNReal.ofReal ((4 * R) ^ d * unitBallVolume d) *
                (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m := by
              rw [mul_comm]
              exact mul_le_mul_left (flatTorusHaarMeasure_closedBall_le (x 0) (by positivity)) _
      · rw [indicator_of_notMem hx, zero_mul]
        have hzero (y : Fin (m + 1) → FlatTorus d) :
            B_near.indicator (1 : ((Fin (m + 1) → FlatTorus d) ×
              (Fin (m + 1) → FlatTorus d)) → ℝ≥0∞) (x, y) = 0 :=
          indicator_of_notMem (fun (h : (x, y) ∈ B_near) ↦ hx h.1) _
        simp_rw [hzero]
        simp
    have hx_int : ∫⁻ x : Fin (m + 1) → FlatTorus d,
        {x : Fin (m + 1) → FlatTorus d |
          ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1 x ∂πk ≤
        (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m := by
      have hxm : MeasurableSet {x : Fin (m + 1) → FlatTorus d |
          ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀} := by
        rw [show {x : Fin (m + 1) → FlatTorus d |
            ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀} =
            ⋂ i : Fin (m + 1), {x : Fin (m + 1) → FlatTorus d | dist (x i) (x 0) ≤ R₀} by
          ext x; simp [Metric.mem_closedBall]]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le
          ((continuous_apply i).dist (continuous_apply 0)).measurable measurable_const
      rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
        MeasureTheory.lintegral_prod
          (fun p ↦ {x : Fin (m + 1) → FlatTorus d |
            ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1 (e.symm p))
          ((measurable_one.indicator hxm).comp e.symm.measurable).aemeasurable]
      calc ∫⁻ x₀ : FlatTorus d,
              ∫⁻ x' : Fin m → FlatTorus d,
                {x : Fin (m + 1) → FlatTorus d |
                  ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1
                  (e.symm (x₀, x'))
                ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
              ∂flatTorusHaarMeasure d
          ≤ ∫⁻ x₀ : FlatTorus d,
              ∫⁻ x' : Fin m → FlatTorus d,
                (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R₀).indicator 1 x'
                ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
              ∂flatTorusHaarMeasure d := by
            refine lintegral_mono fun x₀ ↦ lintegral_mono fun x' ↦ ?_
            rw [he_symm_eq x₀ x']
            let Sx : Set (Fin (m + 1) → FlatTorus d) :=
              {x | ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}
            change Sx.indicator 1 (Fin.cons x₀ x') ≤ _
            by_cases hmem : (Fin.cons x₀ x' : Fin (m + 1) → FlatTorus d) ∈ Sx
            · have hx' : x' ∈ Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R₀ := fun j _ ↦ by
                have hj := hmem j.succ
                rwa [Fin.cons_succ, Fin.cons_zero] at hj
              rw [indicator_of_mem hmem, indicator_of_mem hx', Pi.one_apply, Pi.one_apply]
            · rw [indicator_of_notMem hmem]; exact zero_le
        _ = ∫⁻ x₀ : FlatTorus d, (flatTorusHaarMeasure d (Metric.closedBall x₀ R₀)) ^ m
              ∂flatTorusHaarMeasure d := by
            refine lintegral_congr fun x₀ ↦ ?_
            rw [lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
              Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∫⁻ _x₀ : FlatTorus d, (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m
              ∂flatTorusHaarMeasure d :=
            lintegral_mono fun x₀ ↦ pow_le_pow_left' (flatTorusHaarMeasure_closedBall_le x₀ hR₀) m
        _ = (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m := by
            rw [lintegral_const, measure_univ, mul_one]
    calc ∫⁻ x : Fin (m + 1) → FlatTorus d,
            ∫⁻ y : Fin (m + 1) → FlatTorus d, B_near.indicator 1 (x, y) ∂πk ∂πk
        ≤ ∫⁻ x : Fin (m + 1) → FlatTorus d,
            ({x : Fin (m + 1) → FlatTorus d |
              ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1 x) *
            (ENNReal.ofReal ((4 * R) ^ d * unitBallVolume d) *
              (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m) ∂πk :=
          lintegral_mono hinner_y
      _ = (∫⁻ x : Fin (m + 1) → FlatTorus d,
            {x : Fin (m + 1) → FlatTorus d |
              ∀ i : Fin (m + 1), x i ∈ Metric.closedBall (x 0) R₀}.indicator 1 x ∂πk) *
            (ENNReal.ofReal ((4 * R) ^ d * unitBallVolume d) *
              (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      _ ≤ (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m *
            (ENNReal.ofReal ((4 * R) ^ d * unitBallVolume d) *
              (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m) :=
          mul_le_mul_left hx_int _
      _ = ENNReal.ofReal (((4 * R) ^ d * unitBallVolume d) *
            ((R₀ ^ d * unitBallVolume d) ^ (2 * m))) := by
          rw [mul_left_comm, ← pow_add, ← two_mul,
            ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg hR₀ d) (unitBallVolume_nonneg d)),
            ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by positivity) d)
              (unitBallVolume_nonneg d))]
  have hprod_meas : Measurable (fun p : (Fin (m + 1) → FlatTorus d) ×
      (Fin (m + 1) → FlatTorus d) ↦ F p.1 * F p.2) :=
    (hF_meas.comp measurable_fst).mul (hF_meas.comp measurable_snd)
  have hint_tot : ∫⁻ p : (Fin (m + 1) → FlatTorus d) × (Fin (m + 1) → FlatTorus d),
      E_pair.indicator H p ∂(πk.prod πk) ≤
      (∫⁻ x, F x ∂πk) ^ 2 +
      ENNReal.ofReal (((4 * R) ^ d * unitBallVolume d) *
        ((R₀ ^ d * unitBallVolume d) ^ (2 * m))) := by
    calc ∫⁻ p, E_pair.indicator H p ∂(πk.prod πk)
        ≤ ∫⁻ p, (F p.1 * F p.2 + B_near.indicator 1 p) ∂(πk.prod πk) := lintegral_mono hpt
      _ = (∫⁻ p, F p.1 * F p.2 ∂(πk.prod πk)) +
            (∫⁻ p, B_near.indicator 1 p ∂(πk.prod πk)) := lintegral_add_left hprod_meas _
      _ ≤ (∫⁻ x, F x ∂πk) ^ 2 +
            ENNReal.ofReal (((4 * R) ^ d * unitBallVolume d) *
              ((R₀ ^ d * unitBallVolume d) ^ (2 * m))) := by
          rw [hprod_F]
          exact add_le_add_right hnear_int _
  rw [lintegral_torusNumIsolatedSubclusters_mul_pred hd hrR (m + 1) n,
    lintegral_torusNumIsolatedSubclusters hd r R (m + 1) n]
  have hpref_sq : ((n : ℝ≥0∞) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ≥0∞) ^ 2)) =
      ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ← pow_mul, mul_comm (m + 1) 2]
  have hpref_real : ((n : ℝ≥0∞) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ≥0∞) ^ 2)) =
      ENNReal.ofReal ((n : ℝ) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ) ^ 2)) := by
    have hfac2 : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) ^ 2 := by positivity
    rw [ENNReal.ofReal_div_of_pos hfac2, ENNReal.ofReal_pow (NNReal.coe_nonneg n),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ((n : ℝ≥0∞) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ≥0∞) ^ 2)) *
          ∫⁻ p, E_pair.indicator H p ∂(πk.prod πk)
      ≤ ((n : ℝ≥0∞) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ≥0∞) ^ 2)) *
          ((∫⁻ x, F x ∂πk) ^ 2 +
            ENNReal.ofReal (((4 * R) ^ d * unitBallVolume d) *
              ((R₀ ^ d * unitBallVolume d) ^ (2 * m)))) :=
        mul_le_mul_right hint_tot _
    _ = (((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) * ∫⁻ x, F x ∂πk) ^ 2 +
          ENNReal.ofReal (((n : ℝ) ^ (2 * (m + 1)) / ((Nat.factorial (m + 1) : ℝ) ^ 2)) *
            ((4 * R) ^ d * unitBallVolume d) *
            (((((m + 1 - 1 : ℕ) : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * (m + 1 - 1)))) := by
        rw [mul_add]
        congr 1
        · rw [hpref_sq, mul_pow]
        · rw [hpref_real, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [Nat.add_sub_cancel, R₀]; ring

end IsolatedSubclusterMoments

end Papers.arxiv_2310_00350
