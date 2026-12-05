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

public import Papers.arxiv_2310_00350.TorusGeometry.FlatTorusMeasure
public import Papers.arxiv_2310_00350.TorusGeometry.VolumeBounds
public import Papers.arxiv_2310_00350.TorusGeometry.MeasurableEnum
public import Papers.arxiv_2310_00350.TorusGeometry.IsolatedSubclusters
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.PointProcess.EuclideanPointConfig

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Flat Torus Geometry, Measurable Enumeration, and Multivariate Mecke Calculus

Shared geometric, measure-theoretic, measurability, and Slivnyak–Mecke toolkit for the Poisson
random geometric graph $G(n, r)$ on the $d$-dimensional flat torus $\mathbb{T}^d$ in Section 6 and
Appendices A–B of Bobrowski–Skraba (`arXiv:2310.00350v1`).

This module re-exports four focused leaf submodules:
- `Papers.arxiv_2310_00350.TorusGeometry.FlatTorusMeasure`: translation invariance, atomlessness,
  exact and upper-bounded ball volumes, and local Euclidean change of variables for
  `Dynamics.flatTorusHaarMeasure d`.
- `Papers.arxiv_2310_00350.TorusGeometry.VolumeBounds`: Euclidean crescent, two-ball union, and
  diameter-endpoint empty-volume lower bounds.
- `Papers.arxiv_2310_00350.TorusGeometry.MeasurableEnum`: measurable lexicographical enumeration
  of finite point configurations and measurability of graph invariants on boxes and `FlatTorus d`.
- `Papers.arxiv_2310_00350.TorusGeometry.IsolatedSubclusters`: isolated connected $k$-subclusters
  $\hat{N}_k(r, R)$, connected $k$-subsets $N_k(r)$, component identifications, measurability, and
  pairwise separation.

In addition, this module proves the exact multivariate Slivnyak–Mecke first and second factorial
moment formulas for $\hat{N}_k(r, R)$, $N_k(r)$, and connected components of size $k$.

## Main declarations

- `Papers.arxiv_2310_00350.lintegral_torusNumIsolatedSubclusters`: exact multivariate Mecke
  first moment formula for $\hat{N}_k(r, R)$ (`main.tex:692`).
- `Papers.arxiv_2310_00350.lintegral_torusNumComponents`: exact first moment formula for
  connected components of size $k$ (`R = r`).
- `Papers.arxiv_2310_00350.lintegral_torusNumConnectedSubsets`: exact first moment formula for
  connected $k$-subsets $N_k(r)$ (`main.tex:670`).
- `Papers.arxiv_2310_00350.lintegral_torusNumIsolatedSubclusters_mul_pred`: exact second
  factorial moment formula for $\hat{N}_k(r, R)$ when `r ≤ R`.
- `Papers.arxiv_2310_00350.lintegral_torusNumComponents_mul_pred`: exact second factorial moment
  formula for connected components of size $k$.

## Source correspondence

- `main.tex` Section 6.1–6.3, Appendices A–B (lines 475–714): flat torus Poisson point process,
  component counts $N_k$, connected $k$-subset count $N_k(r)$, isolated subcluster count
  $\hat{N}_k(r, R)$, and multivariate Mecke first and second moment identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal

section MultivariateMecke

/-! ### Joint measurability of the void-ball-union event -/

private lemma measurableSet_void_union_closedBall (d k : ℕ) (R : ℝ) :
    MeasurableSet {p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
      p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅} := by
  let A : Set ((Fin k → FlatTorus d) × FlatTorus d) :=
    ⋃ i : Fin k, {q : (Fin k → FlatTorus d) × FlatTorus d | dist q.2 (q.1 i) ≤ R}
  have hA : MeasurableSet A :=
    MeasurableSet.iUnion fun i ↦
      measurableSet_le (continuous_snd.dist ((continuous_apply i).comp continuous_fst)).measurable
        measurable_const
  let g : (Fin k → FlatTorus d) × FlatTorus d → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  let Φ : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) → ℝ≥0∞ :=
    fun p ↦ ∑' y : ↑(p.2.pts ∩ univ), g (p.1, y.1)
  have hΦ : Measurable Φ :=
    measurable_tsum_window_prod isCompact_univ.isBounded MeasurableSet.univ hg
  have heq : {p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
      p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅} = Φ ⁻¹' {0} := by
    ext ⟨x, ω⟩
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Φ, tsum_eq_zero_iff,
      Set.eq_empty_iff_forall_notMem, mem_inter_iff, not_and]
    constructor
    · intro h ⟨y, hy⟩
      have hynot : (x, y) ∉ A := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact h y hy.1 (mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr hi⟩)
      exact indicator_of_notMem hynot 1
    · intro h y hyω hyU
      rcases mem_iUnion.mp hyU with ⟨i, hi⟩
      have hmem : (x, y) ∈ A := mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mp hi⟩
      have h1 := h ⟨y, hyω, mem_univ y⟩
      dsimp only [g] at h1
      rw [indicator_of_mem hmem, Pi.one_apply] at h1
      exact one_ne_zero h1
  rw [heq]
  exact hΦ (measurableSet_singleton 0)

/-! ### Exact first moment via multivariate Slivnyak–Mecke -/

private noncomputable def isoGeometricGraphRange {d k : ℕ} {x : Fin k → FlatTorus d}
    (hx : Injective x) (r : ℝ) :
    SimpleGraph.geometricGraph x r ≃g
      SimpleGraph.geometricGraph (Subtype.val : range x → FlatTorus d) r where
  toEquiv := Equiv.ofInjective x hx
  map_rel_iff' := by
    intro i j
    rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
    exact and_congr (Equiv.ofInjective x hx).injective.ne_iff Iff.rfl

private lemma isIsolatedSubcluster_range_iff {d k : ℕ} {r R : ℝ}
    {ω : PointConfig (FlatTorus d)} (x : distinctTuples k ω.pts) :
    IsIsolatedSubcluster r R k ω (range x.1) ↔
      (SimpleGraph.geometricGraph x.1 r).Connected ∧
        (ω.eraseSet (range x.1)).pts ∩ (⋃ i : Fin k, Metric.closedBall (x.1 i) R) = ∅ := by
  have hx := mem_distinctTuples_iff.mp x.2
  have hcard : (range x.1).ncard = k := by
    rw [Set.ncard_range_of_injective hx.1, Nat.card_fin]
  have hconn := (isoGeometricGraphRange hx.1 r).connected_iff
  have hunion : (⋃ y ∈ range x.1, Metric.closedBall y R) =
      ⋃ i : Fin k, Metric.closedBall (x.1 i) R := Set.biUnion_range
  simp only [isIsolatedSubcluster_iff, PointConfig.pts_eraseSet, hx.2, hcard, true_and, hconn,
    hunion]

private lemma card_distinctTuples_with_range {d k : ℕ} {ω : PointConfig (FlatTorus d)}
    {S : Set (FlatTorus d)} (hS : S ⊆ ω.pts) (hcard : S.ncard = k) :
    Nat.card {x : distinctTuples k ω.pts // range x.1 = S} = Nat.factorial k := by
  have hSfin : S.Finite := (torusConfig_pts_finite ω).subset hS
  have : Finite S := hSfin.to_subtype
  have hScard : Nat.card S = k := (Nat.card_coe_set_eq S).trans hcard
  let eS : S ≃ Fin k := Finite.equivFinOfCardEq hScard
  let e₁ : {x : distinctTuples k ω.pts // range x.1 = S} ≃ (Fin k ≃ S) :=
    { toFun := fun ⟨x, hx⟩ ↦
        Equiv.ofBijective (fun i ↦ ⟨x.1 i, hx ▸ mem_range_self i⟩)
          ⟨fun i j h ↦ (mem_distinctTuples_iff.mp x.2).1 (Subtype.ext_iff.mp h),
           fun ⟨y, hy⟩ ↦ by rcases hx.symm ▸ hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
      invFun := fun e ↦
        ⟨⟨fun i ↦ (e i).1, mem_distinctTuples_iff.mpr
          ⟨Subtype.val_injective.comp e.injective, fun y ⟨i, hi⟩ ↦ hi ▸ hS (e i).2⟩⟩,
          Set.ext fun y ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦
            ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }
  let e₂ : (Fin k ≃ S) ≃ Equiv.Perm (Fin k) := Equiv.equivCongr (Equiv.refl (Fin k)) eS
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma finite_distinctTuples_torus {d m : ℕ} (ω : PointConfig (FlatTorus d)) :
    Finite (distinctTuples m ω.pts) := by
  have : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  refine Finite.of_injective
    (fun x : distinctTuples m ω.pts ↦
      (fun i : Fin m ↦ (⟨x.1 i, (mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩⟩ : ω.pts))) ?_
  intro x y h
  exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

private lemma tsum_distinctTuples_isolated_eq {d k : ℕ} (r R : ℝ)
    (ω : PointConfig (FlatTorus d)) :
    (∑' x : distinctTuples k ω.pts,
      ({p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
        (SimpleGraph.geometricGraph p.1 r).Connected ∧
        p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅}.indicator
          (fun _ ↦ (1 : ℝ≥0∞))) (x.1, ω.eraseSet (range x.1))) =
      (Nat.factorial k : ℝ≥0∞) * (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞) := by
  classical
  have : Finite (distinctTuples k ω.pts) := finite_distinctTuples_torus ω
  let _inst : Fintype (distinctTuples k ω.pts) := Fintype.ofFinite _
  let 𝒜 : Set (Set (FlatTorus d)) := {S : Set (FlatTorus d) | IsIsolatedSubcluster r R k ω S}
  have h𝒜fin : 𝒜.Finite :=
    (torusConfig_pts_finite ω).powerset.subset fun _ hS ↦ (isIsolatedSubcluster_iff ..).mp hS |>.1
  rw [tsum_fintype]
  let T : Finset (distinctTuples k ω.pts) :=
    Finset.univ.filter fun x ↦ IsIsolatedSubcluster r R k ω (range x.1)
  have hsum : (∑ x : distinctTuples k ω.pts,
      ({p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
        (SimpleGraph.geometricGraph p.1 r).Connected ∧
        p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅}.indicator
          (fun _ ↦ (1 : ℝ≥0∞))) (x.1, ω.eraseSet (range x.1))) = (T.card : ℝ≥0∞) := by
    have hpt (x : distinctTuples k ω.pts) :
        ({p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
          (SimpleGraph.geometricGraph p.1 r).Connected ∧
          p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅}.indicator
            (fun _ ↦ (1 : ℝ≥0∞))) (x.1, ω.eraseSet (range x.1)) =
          if x ∈ T then (1 : ℝ≥0∞) else 0 := by
      by_cases hx : IsIsolatedSubcluster r R k ω (range x.1)
      · have hx' := (isIsolatedSubcluster_range_iff x).mp hx
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [indicator_of_mem hx']; simp [hxT]
      · have hx' : ¬ ((SimpleGraph.geometricGraph x.1 r).Connected ∧
            (ω.eraseSet (range x.1)).pts ∩ (⋃ i : Fin k, Metric.closedBall (x.1 i) R) = ∅) :=
          fun h ↦ hx ((isIsolatedSubcluster_range_iff x).mpr h)
        have hxT : x ∉ T := fun h ↦ hx (Finset.mem_filter.mp h).2
        rw [indicator_of_notMem hx']; simp [hxT]
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, torusNumIsolatedSubclusters_def]
  have hcardT : T.card = Nat.factorial k * 𝒜.ncard := by
    have hmaps : ∀ x ∈ T, range x.1 ∈ h𝒜fin.toFinset := fun x hx ↦
      h𝒜fin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib (S : Set (FlatTorus d)) (hS : S ∈ h𝒜fin.toFinset) :
        (T.filter fun x ↦ range x.1 = S).card = Nat.factorial k := by
      have hS𝒜 : IsIsolatedSubcluster r R k ω S := h𝒜fin.mem_toFinset.mp hS
      have hS𝒜' := (isIsolatedSubcluster_iff ..).mp hS𝒜
      have hfilt : (T.filter fun x ↦ range x.1 = S) =
          Finset.univ.filter fun x : distinctTuples k ω.pts ↦ range x.1 = S := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hS𝒜, h⟩⟩
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_distinctTuples_with_range hS𝒜'.1 hS𝒜'.2.1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_coe_finset, h𝒜fin.coe_toFinset]
  rw [hcardT, Nat.cast_mul]

/-- **Exact Multivariate Mecke First Moment Formula** for isolated connected $k$-subclusters
$\hat{N}_k(r, R)$ on the flat torus `FlatTorus d` (`main.tex:692`). -/
theorem lintegral_torusNumIsolatedSubclusters {d : ℕ} (hd : 1 ≤ d) (r R : ℝ) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((n : ℝ≥0∞) ^ k / (Nat.factorial k : ℝ≥0∞)) *
        ∫⁻ x : Fin k → FlatTorus d,
          {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
            (fun x ↦ (ENNReal.expNeg
              ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞)) x
          ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := by
  have : NeZero d := ⟨by omega⟩
  let E_conn : Set (Fin k → FlatTorus d) :=
    {x | (SimpleGraph.geometricGraph x r).Connected}
  let E_void : Set ((Fin k → FlatTorus d) × PointConfig (FlatTorus d)) :=
    {p | p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅}
  let E : Set ((Fin k → FlatTorus d) × PointConfig (FlatTorus d)) :=
    (E_conn ×ˢ univ) ∩ E_void
  let F : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) → ℝ≥0∞ :=
    E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hEconn : MeasurableSet E_conn :=
    measurableSet_geometricGraph_invariant k r SimpleGraph.Connected
  have hEvoid : MeasurableSet E_void := measurableSet_void_union_closedBall d k R
  have hF : Measurable F :=
    measurable_const.indicator ((hEconn.prod MeasurableSet.univ).inter hEvoid)
  have hmecke := lintegral_tsum_distinctTuples_poissonConfigMeasure n (flatTorusHaarMeasure d) k hF
  have hE_eq : E = {p : (Fin k → FlatTorus d) × PointConfig (FlatTorus d) |
      (SimpleGraph.geometricGraph p.1 r).Connected ∧
      p.2.pts ∩ (⋃ i : Fin k, Metric.closedBall (p.1 i) R) = ∅} := by
    ext p; simp [E, E_conn, E_void]
  have hlhs : ∫⁻ ω, (∑' x : distinctTuples k ω.pts, F (x.1, ω.eraseSet (range x.1)))
      ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      (Nat.factorial k : ℝ≥0∞) *
        ∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d) := by
    have hcongr : ∀ ω : PointConfig (FlatTorus d),
        (∑' x : distinctTuples k ω.pts, F (x.1, ω.eraseSet (range x.1))) =
          (Nat.factorial k : ℝ≥0∞) * (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞) := fun ω ↦ by
      simp only [F, hE_eq]
      exact tsum_distinctTuples_isolated_eq r R ω
    simp_rw [hcongr]
    exact lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  have hinner (x : Fin k → FlatTorus d) :
      ∫⁻ ω, F (x, ω) ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
        E_conn.indicator (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞)) x := by
    by_cases hx : x ∈ E_conn
    · rw [indicator_of_mem hx]
      have hW : MeasurableSet (⋃ i : Fin k, Metric.closedBall (x i) R) :=
        MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
      have hslice : (fun ω : PointConfig (FlatTorus d) ↦ F (x, ω)) =
          {ω : PointConfig (FlatTorus d) |
            ω.pts ∩ (⋃ i : Fin k, Metric.closedBall (x i) R) = ∅}.indicator 1 := by
        ext ω
        by_cases hω : ω.pts ∩ (⋃ i : Fin k, Metric.closedBall (x i) R) = ∅
        · have hmem : (x, ω) ∈ E := ⟨⟨hx, mem_univ ω⟩, hω⟩
          rw [show F (x, ω) = 1 from indicator_of_mem hmem _, indicator_of_mem hω, Pi.one_apply]
        · have hnot : (x, ω) ∉ E := fun h ↦ hω h.2
          rw [show F (x, ω) = 0 from indicator_of_notMem hnot _, indicator_of_notMem hω]
      rw [hslice, lintegral_indicator_one (measurableSet_pts_inter_eq_empty hW),
        poissonConfigMeasure_inter_eq_empty n (flatTorusHaarMeasure d) hW]
    · rw [indicator_of_notMem hx]
      simp_rw [show ∀ ω, F (x, ω) = 0 from fun ω ↦ by
        dsimp only [F]
        exact indicator_of_notMem (fun h : (x, ω) ∈ E ↦ hx h.1.1) _]
      rw [lintegral_zero]
  rw [hlhs] at hmecke
  simp_rw [hinner] at hmecke
  have hfac_ne_zero : (Nat.factorial k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_ne_top : (Nat.factorial k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d)
      = (Nat.factorial k : ℝ≥0∞)⁻¹ * ((Nat.factorial k : ℝ≥0∞) *
          ∫⁻ ω, (torusNumIsolatedSubclusters r R k ω : ℝ≥0∞)
            ∂poissonConfigMeasure n (flatTorusHaarMeasure d)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne_zero hfac_ne_top, one_mul]
    _ = (Nat.factorial k : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ k *
          ∫⁻ x : Fin k → FlatTorus d,
            E_conn.indicator (fun x ↦ (ENNReal.expNeg
              ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞)) x
            ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d)) := by
        rw [hmecke]
    _ = ((n : ℝ≥0∞) ^ k / (Nat.factorial k : ℝ≥0∞)) *
          ∫⁻ x : Fin k → FlatTorus d,
            E_conn.indicator (fun x ↦ (ENNReal.expNeg
              ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) R)) : ℝ≥0∞)) x
            ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := by
        rw [← mul_assoc, div_eq_mul_inv, mul_comm (Nat.factorial k : ℝ≥0∞)⁻¹]

/-- **Exact Multivariate Mecke First Moment Formula** for connected components of size `k` of
`gilbertConfigGraph r ω` on `FlatTorus d`. -/
theorem lintegral_torusNumComponents {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumComponents r k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((n : ℝ≥0∞) ^ k / (Nat.factorial k : ℝ≥0∞)) *
        ∫⁻ x : Fin k → FlatTorus d,
          {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
            (fun x ↦ (ENNReal.expNeg
              ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞)) x
          ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := by
  simp_rw [← torusNumIsolatedSubclusters_self r k]
  exact lintegral_torusNumIsolatedSubclusters hd r r k n

/-- **Exact Multivariate Mecke First Moment Formula** for connected `k`-subsets of `ω.pts` at
radius `r` on `FlatTorus d` (`main.tex:670`). -/
theorem lintegral_torusNumConnectedSubsets {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumConnectedSubsets r k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((n : ℝ≥0∞) ^ k / (Nat.factorial k : ℝ≥0∞)) *
        ∫⁻ x : Fin k → FlatTorus d,
          {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator 1 x
          ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := by
  simp_rw [← torusNumIsolatedSubclusters_neg_one r k]
  rw [lintegral_torusNumIsolatedSubclusters hd r (-1) k n]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : (SimpleGraph.geometricGraph x r).Connected <;> simp [hx]

/-! ### Exact second factorial moment via multivariate Slivnyak–Mecke -/

private def finTwoMulEquivSum (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

private noncomputable def splitTupleEquiv (d k : ℕ) :
    ((Fin k → FlatTorus d) × (Fin k → FlatTorus d)) ≃ᵐ (Fin (2 * k) → FlatTorus d) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k ↦ FlatTorus d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * k) ↦ FlatTorus d) (finTwoMulEquivSum k))

private lemma splitTupleEquiv_apply_inl {d k : ℕ}
    (x y : Fin k → FlatTorus d) (i : Fin k) :
    splitTupleEquiv d k (x, y) (finTwoMulEquivSum k (.inl i)) = x i := by
  simp only [splitTupleEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitTupleEquiv_apply_inr {d k : ℕ}
    (x y : Fin k → FlatTorus d) (j : Fin k) :
    splitTupleEquiv d k (x, y) (finTwoMulEquivSum k (.inr j)) = y j := by
  simp only [splitTupleEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitTupleEquiv_symm_fst {d k : ℕ} (w : Fin (2 * k) → FlatTorus d) (i : Fin k) :
    ((splitTupleEquiv d k).symm w).1 i = w (finTwoMulEquivSum k (.inl i)) := by
  have h := splitTupleEquiv_apply_inl ((splitTupleEquiv d k).symm w).1
    ((splitTupleEquiv d k).symm w).2 i
  rw [Prod.mk.eta, (splitTupleEquiv d k).apply_symm_apply] at h
  exact h.symm

private lemma splitTupleEquiv_symm_snd {d k : ℕ} (w : Fin (2 * k) → FlatTorus d) (j : Fin k) :
    ((splitTupleEquiv d k).symm w).2 j = w (finTwoMulEquivSum k (.inr j)) := by
  have h := splitTupleEquiv_apply_inr ((splitTupleEquiv d k).symm w).1
    ((splitTupleEquiv d k).symm w).2 j
  rw [Prod.mk.eta, (splitTupleEquiv d k).apply_symm_apply] at h
  exact h.symm

private lemma range_eq_union_split {d k : ℕ} (w : Fin (2 * k) → FlatTorus d) :
    range w = range ((splitTupleEquiv d k).symm w).1 ∪ range ((splitTupleEquiv d k).symm w).2 := by
  ext z
  simp only [mem_range, mem_union, splitTupleEquiv_symm_fst, splitTupleEquiv_symm_snd]
  constructor
  · rintro ⟨t, rfl⟩
    rcases (finTwoMulEquivSum k).surjective t with ⟨s, rfl⟩
    rcases s with i | j
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨finTwoMulEquivSum k (.inl i), rfl⟩
    · exact ⟨finTwoMulEquivSum k (.inr j), rfl⟩

private lemma measurePreserving_splitTupleEquiv (d k : ℕ) :
    MeasurePreserving (splitTupleEquiv d k)
      ((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
        (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d))
      (Measure.pi fun _ : Fin (2 * k) ↦ flatTorusHaarMeasure d) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (2 * k) ↦ flatTorusHaarMeasure d)
    (finTwoMulEquivSum k)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin k ↦ flatTorusHaarMeasure d))

private lemma pair_isolated_iff {d k : ℕ} {r R : ℝ} (hrR : r ≤ R)
    {ω : PointConfig (FlatTorus d)} (w : distinctTuples (2 * k) ω.pts) :
    let p := (splitTupleEquiv d k).symm w.1
    ((SimpleGraph.geometricGraph p.1 r).Connected ∧
      (SimpleGraph.geometricGraph p.2 r).Connected ∧
      (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
      (ω.eraseSet (range w.1)).pts ∩
        ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
          (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅) ↔
    (IsIsolatedSubcluster r R k ω (range p.1) ∧
      IsIsolatedSubcluster r R k ω (range p.2) ∧
      range p.1 ≠ range p.2) := by
  intro p
  have hw := mem_distinctTuples_iff.mp w.2
  have hp1_inj : Injective p.1 := fun i₁ i₂ h ↦ by
    have h' := hw.1 (by simpa [p, splitTupleEquiv_symm_fst] using h)
    exact Sum.inl.inj ((finTwoMulEquivSum k).injective h')
  have hp2_inj : Injective p.2 := fun j₁ j₂ h ↦ by
    have h' := hw.1 (by simpa [p, splitTupleEquiv_symm_snd] using h)
    exact Sum.inr.inj ((finTwoMulEquivSum k).injective h')
  have hdisj : Disjoint (range p.1) (range p.2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have h' := hw.1 (by simpa [p, splitTupleEquiv_symm_fst, splitTupleEquiv_symm_snd] using hj.symm)
    exact Sum.inl_ne_inr ((finTwoMulEquivSum k).injective h')
  have hsub1 : range p.1 ⊆ ω.pts := (range_eq_union_split w.1 ▸ subset_union_left).trans hw.2
  have hsub2 : range p.2 ⊆ ω.pts := (range_eq_union_split w.1 ▸ subset_union_right).trans hw.2
  have hcard1 : (range p.1).ncard = k := by
    rw [Set.ncard_range_of_injective hp1_inj, Nat.card_fin]
  have hcard2 : (range p.2).ncard = k := by
    rw [Set.ncard_range_of_injective hp2_inj, Nat.card_fin]
  have hconn1 := (isoGeometricGraphRange hp1_inj r).connected_iff
  have hconn2 := (isoGeometricGraphRange hp2_inj r).connected_iff
  constructor
  · rintro ⟨hc1, hc2, hsep, hvoid⟩
    have hisol1 : (ω.pts \ range p.1) ∩ (⋃ x ∈ range p.1, Metric.closedBall x R) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨hzω, hz1⟩, hzU⟩
      rcases mem_iUnion₂.mp hzU with ⟨_, ⟨i, rfl⟩, hzi⟩
      by_cases hz2 : z ∈ range p.2
      · rcases hz2 with ⟨j, rfl⟩
        exact (hsep i j).not_ge (by rw [dist_comm]; exact Metric.mem_closedBall.mp hzi)
      · have hz_er : z ∈ (ω.eraseSet (range w.1)).pts := by
          rw [PointConfig.pts_eraseSet, range_eq_union_split]
          exact ⟨hzω, fun h ↦ h.elim hz1 hz2⟩
        have hmem : z ∈ (ω.eraseSet (range w.1)).pts ∩
            ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
              (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) :=
          ⟨hz_er, Or.inl (mem_iUnion.mpr ⟨i, hzi⟩)⟩
        rw [hvoid] at hmem
        exact hmem
    have hisol2 : (ω.pts \ range p.2) ∩ (⋃ y ∈ range p.2, Metric.closedBall y R) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨hzω, hz2⟩, hzU⟩
      rcases mem_iUnion₂.mp hzU with ⟨_, ⟨j, rfl⟩, hzj⟩
      by_cases hz1 : z ∈ range p.1
      · rcases hz1 with ⟨i, rfl⟩
        exact (hsep i j).not_ge (Metric.mem_closedBall.mp hzj)
      · have hz_er : z ∈ (ω.eraseSet (range w.1)).pts := by
          rw [PointConfig.pts_eraseSet, range_eq_union_split]
          exact ⟨hzω, fun h ↦ h.elim hz1 hz2⟩
        have hmem : z ∈ (ω.eraseSet (range w.1)).pts ∩
            ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
              (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) :=
          ⟨hz_er, Or.inr (mem_iUnion.mpr ⟨j, hzj⟩)⟩
        rw [hvoid] at hmem
        exact hmem
    have hne : range p.1 ≠ range p.2 := by
      intro heq
      obtain ⟨i₀⟩ := hc1.nonempty
      exact Set.disjoint_left.mp hdisj (mem_range_self i₀) (heq ▸ mem_range_self i₀)
    exact ⟨(isIsolatedSubcluster_iff ..).mpr ⟨hsub1, hcard1, hconn1.mp hc1, hisol1⟩,
      (isIsolatedSubcluster_iff ..).mpr ⟨hsub2, hcard2, hconn2.mp hc2, hisol2⟩, hne⟩
  · rintro ⟨hS1, hS2, hne⟩
    have hS1' := (isIsolatedSubcluster_iff ..).mp hS1
    have hS2' := (isIsolatedSubcluster_iff ..).mp hS2
    have hsep := (disjoint_and_dist_gt_of_ne_isIsolatedSubcluster hrR hS1 hS2 hne).2
    refine ⟨hconn1.mpr hS1'.2.2.1, hconn2.mpr hS2'.2.2.1,
      fun i j ↦ hsep (p.1 i) (mem_range_self i) (p.2 j) (mem_range_self j), ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_er, hzU⟩
    rw [PointConfig.pts_eraseSet, range_eq_union_split] at hz_er
    rcases hzU with hz1 | hz2
    · rcases mem_iUnion.mp hz1 with ⟨i, hzi⟩
      have hmem : z ∈ (ω.pts \ range p.1) ∩ (⋃ x ∈ range p.1, Metric.closedBall x R) :=
        ⟨⟨hz_er.1, fun h ↦ hz_er.2 (Or.inl h)⟩, mem_iUnion₂.mpr ⟨p.1 i, mem_range_self i, hzi⟩⟩
      rw [hS1'.2.2.2] at hmem
      exact hmem
    · rcases mem_iUnion.mp hz2 with ⟨j, hzj⟩
      have hmem : z ∈ (ω.pts \ range p.2) ∩ (⋃ y ∈ range p.2, Metric.closedBall y R) :=
        ⟨⟨hz_er.1, fun h ↦ hz_er.2 (Or.inr h)⟩, mem_iUnion₂.mpr ⟨p.2 j, mem_range_self j, hzj⟩⟩
      rw [hS2'.2.2.2] at hmem
      exact hmem

private lemma card_distinctTuples_pair_with_ranges {d k : ℕ} {ω : PointConfig (FlatTorus d)}
    {S₁ S₂ : Set (FlatTorus d)} (hS₁ : S₁ ⊆ ω.pts) (hS₂ : S₂ ⊆ ω.pts)
    (hcard₁ : S₁.ncard = k) (hcard₂ : S₂.ncard = k) (hdisj : Disjoint S₁ S₂) :
    Nat.card {w : distinctTuples (2 * k) ω.pts //
      range ((splitTupleEquiv d k).symm w.1).1 = S₁ ∧
      range ((splitTupleEquiv d k).symm w.1).2 = S₂} = (Nat.factorial k) ^ 2 := by
  have hS₁fin : S₁.Finite := (torusConfig_pts_finite ω).subset hS₁
  have hS₂fin : S₂.Finite := (torusConfig_pts_finite ω).subset hS₂
  have : Finite S₁ := hS₁fin.to_subtype
  have : Finite S₂ := hS₂fin.to_subtype
  have hScard₁ : Nat.card S₁ = k := (Nat.card_coe_set_eq S₁).trans hcard₁
  have hScard₂ : Nat.card S₂ = k := (Nat.card_coe_set_eq S₂).trans hcard₂
  let eS₁ : S₁ ≃ Fin k := Finite.equivFinOfCardEq hScard₁
  let eS₂ : S₂ ≃ Fin k := Finite.equivFinOfCardEq hScard₂
  let e₁ : {w : distinctTuples (2 * k) ω.pts //
      range ((splitTupleEquiv d k).symm w.1).1 = S₁ ∧
      range ((splitTupleEquiv d k).symm w.1).2 = S₂} ≃ (Fin k ≃ S₁) × (Fin k ≃ S₂) :=
    { toFun := fun ⟨w, h₁, h₂⟩ ↦
        have hw := mem_distinctTuples_iff.mp w.2
        have hinj₁ : Injective ((splitTupleEquiv d k).symm w.1).1 := fun i₁ i₂ h ↦ by
          have h' := hw.1 (by simpa [splitTupleEquiv_symm_fst] using h)
          exact Sum.inl.inj ((finTwoMulEquivSum k).injective h')
        have hinj₂ : Injective ((splitTupleEquiv d k).symm w.1).2 := fun j₁ j₂ h ↦ by
          have h' := hw.1 (by simpa [splitTupleEquiv_symm_snd] using h)
          exact Sum.inr.inj ((finTwoMulEquivSum k).injective h')
        (Equiv.ofBijective (fun i ↦ ⟨((splitTupleEquiv d k).symm w.1).1 i, h₁ ▸ mem_range_self i⟩)
          ⟨fun i₁ i₂ h ↦ hinj₁ (Subtype.ext_iff.mp h),
           fun ⟨y, hy⟩ ↦ by rcases h₁.symm ▸ hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩,
         Equiv.ofBijective (fun j ↦ ⟨((splitTupleEquiv d k).symm w.1).2 j, h₂ ▸ mem_range_self j⟩)
          ⟨fun j₁ j₂ h ↦ hinj₂ (Subtype.ext_iff.mp h),
           fun ⟨y, hy⟩ ↦ by rcases h₂.symm ▸ hy with ⟨j, rfl⟩; exact ⟨j, rfl⟩⟩)
      invFun := fun ⟨f₁, f₂⟩ ↦
        let wfn : Fin (2 * k) → FlatTorus d :=
          splitTupleEquiv d k (fun i ↦ (f₁ i).1, fun j ↦ (f₂ j).1)
        have hw_inj : Injective wfn := by
          intro t₁ t₂ h
          rcases (finTwoMulEquivSum k).surjective t₁ with ⟨s₁, rfl⟩
          rcases (finTwoMulEquivSum k).surjective t₂ with ⟨s₂, rfl⟩
          rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
          · simp only [wfn, splitTupleEquiv_apply_inl] at h
            rw [f₁.injective (Subtype.ext h)]
          · simp only [wfn, splitTupleEquiv_apply_inl, splitTupleEquiv_apply_inr] at h
            exact False.elim (Set.disjoint_left.mp hdisj (f₁ i₁).2 (h ▸ (f₂ j₂).2))
          · simp only [wfn, splitTupleEquiv_apply_inl, splitTupleEquiv_apply_inr] at h
            exact False.elim (Set.disjoint_left.mp hdisj (h ▸ (f₁ i₂).2) (f₂ j₁).2)
          · simp only [wfn, splitTupleEquiv_apply_inr] at h
            rw [f₂.injective (Subtype.ext h)]
        have hw_sub : range wfn ⊆ ω.pts := by
          rintro z ⟨t, rfl⟩
          rcases (finTwoMulEquivSum k).surjective t with ⟨s, rfl⟩
          rcases s with i | j
          · dsimp only [wfn]; rw [splitTupleEquiv_apply_inl]; exact hS₁ (f₁ i).2
          · dsimp only [wfn]; rw [splitTupleEquiv_apply_inr]; exact hS₂ (f₂ j).2
        have hsymm : (splitTupleEquiv d k).symm wfn =
            (fun i ↦ (f₁ i).1, fun j ↦ (f₂ j).1) :=
          (splitTupleEquiv d k).symm_apply_apply _
        ⟨⟨wfn, mem_distinctTuples_iff.mpr ⟨hw_inj, hw_sub⟩⟩,
          by
            rw [hsymm]
            exact Set.ext fun y ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f₁ i).2, fun hy ↦
              ⟨f₁.symm ⟨y, hy⟩, congrArg Subtype.val (f₁.apply_symm_apply ⟨y, hy⟩)⟩⟩,
          by
            rw [hsymm]
            exact Set.ext fun y ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ (f₂ j).2, fun hy ↦
              ⟨f₂.symm ⟨y, hy⟩, congrArg Subtype.val (f₂.apply_symm_apply ⟨y, hy⟩)⟩⟩⟩
      left_inv := fun ⟨⟨w, _⟩, _, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact (splitTupleEquiv d k).apply_symm_apply w
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        apply Prod.ext
        · ext i
          change ((splitTupleEquiv d k).symm
            (splitTupleEquiv d k (fun i ↦ (f₁ i).1, fun j ↦ (f₂ j).1))).1 i = (f₁ i).1
          rw [(splitTupleEquiv d k).symm_apply_apply]
        · ext j
          change ((splitTupleEquiv d k).symm
            (splitTupleEquiv d k (fun i ↦ (f₁ i).1, fun j ↦ (f₂ j).1))).2 j = (f₂ j).1
          rw [(splitTupleEquiv d k).symm_apply_apply] }
  let e₂ : ((Fin k ≃ S₁) × (Fin k ≃ S₂)) ≃ Equiv.Perm (Fin k) × Equiv.Perm (Fin k) :=
    Equiv.prodCongr (Equiv.equivCongr (Equiv.refl (Fin k)) eS₁)
      (Equiv.equivCongr (Equiv.refl (Fin k)) eS₂)
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, sq]

private lemma tsum_distinctTuples_pair_isolated_eq {d k : ℕ} {r R : ℝ} (hrR : r ≤ R)
    (ω : PointConfig (FlatTorus d)) :
    (∑' w : distinctTuples (2 * k) ω.pts,
      ({q : (Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d) |
        let p := (splitTupleEquiv d k).symm q.1
        (SimpleGraph.geometricGraph p.1 r).Connected ∧
        (SimpleGraph.geometricGraph p.2 r).Connected ∧
        (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
        q.2.pts ∩ ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
          (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅}.indicator
          (fun _ ↦ (1 : ℝ≥0∞))) (w.1, ω.eraseSet (range w.1))) =
      ((Nat.factorial k : ℝ≥0∞) ^ 2) *
        ((torusNumIsolatedSubclusters r R k ω *
          (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞) := by
  classical
  have : Finite (distinctTuples (2 * k) ω.pts) := finite_distinctTuples_torus ω
  let _inst : Fintype (distinctTuples (2 * k) ω.pts) := Fintype.ofFinite _
  let 𝒜 : Set (Set (FlatTorus d)) := {S : Set (FlatTorus d) | IsIsolatedSubcluster r R k ω S}
  have h𝒜fin : 𝒜.Finite :=
    (torusConfig_pts_finite ω).powerset.subset fun _ hS ↦ (isIsolatedSubcluster_iff ..).mp hS |>.1
  rw [tsum_fintype]
  let T : Finset (distinctTuples (2 * k) ω.pts) :=
    Finset.univ.filter fun w ↦
      let p := (splitTupleEquiv d k).symm w.1
      IsIsolatedSubcluster r R k ω (range p.1) ∧
        IsIsolatedSubcluster r R k ω (range p.2) ∧
        range p.1 ≠ range p.2
  have hsum : (∑ w : distinctTuples (2 * k) ω.pts,
      ({q : (Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d) |
        let p := (splitTupleEquiv d k).symm q.1
        (SimpleGraph.geometricGraph p.1 r).Connected ∧
        (SimpleGraph.geometricGraph p.2 r).Connected ∧
        (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
        q.2.pts ∩ ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
          (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅}.indicator
          (fun _ ↦ (1 : ℝ≥0∞))) (w.1, ω.eraseSet (range w.1))) = (T.card : ℝ≥0∞) := by
    have hpt (w : distinctTuples (2 * k) ω.pts) :
        ({q : (Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d) |
          let p := (splitTupleEquiv d k).symm q.1
          (SimpleGraph.geometricGraph p.1 r).Connected ∧
          (SimpleGraph.geometricGraph p.2 r).Connected ∧
          (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
          q.2.pts ∩ ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
            (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅}.indicator
            (fun _ ↦ (1 : ℝ≥0∞))) (w.1, ω.eraseSet (range w.1)) =
          if w ∈ T then (1 : ℝ≥0∞) else 0 := by
      by_cases hw : w ∈ T
      · have hw' := (pair_isolated_iff hrR w).mpr (Finset.mem_filter.mp hw).2
        rw [indicator_of_mem hw']; simp [hw]
      · have hw' : ¬ (let p := (splitTupleEquiv d k).symm w.1
            (SimpleGraph.geometricGraph p.1 r).Connected ∧
            (SimpleGraph.geometricGraph p.2 r).Connected ∧
            (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
            (ω.eraseSet (range w.1)).pts ∩
              ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
                (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅) :=
          fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, (pair_isolated_iff hrR w).mp h⟩)
        rw [indicator_of_notMem hw']; simp [hw]
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, torusNumIsolatedSubclusters_def]
  have hcardT : T.card = (Nat.factorial k) ^ 2 * (𝒜.ncard * (𝒜.ncard - 1)) := by
    let proj : distinctTuples (2 * k) ω.pts → Set (FlatTorus d) × Set (FlatTorus d) := fun w ↦
      (range ((splitTupleEquiv d k).symm w.1).1, range ((splitTupleEquiv d k).symm w.1).2)
    have hmaps : ∀ w ∈ T, proj w ∈ h𝒜fin.toFinset.offDiag := fun w hw ↦ by
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_offDiag.mpr
        ⟨h𝒜fin.mem_toFinset.mpr hw'.1, h𝒜fin.mem_toFinset.mpr hw'.2.1, hw'.2.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib (P : Set (FlatTorus d) × Set (FlatTorus d)) (hP : P ∈ h𝒜fin.toFinset.offDiag) :
        (T.filter fun w ↦ proj w = P).card = (Nat.factorial k) ^ 2 := by
      rcases Finset.mem_offDiag.mp hP with ⟨h1, h2, hne⟩
      have hS₁ : IsIsolatedSubcluster r R k ω P.1 := h𝒜fin.mem_toFinset.mp h1
      have hS₂ : IsIsolatedSubcluster r R k ω P.2 := h𝒜fin.mem_toFinset.mp h2
      have hS₁' := (isIsolatedSubcluster_iff ..).mp hS₁
      have hS₂' := (isIsolatedSubcluster_iff ..).mp hS₂
      have hdisj := (disjoint_and_dist_gt_of_ne_isIsolatedSubcluster hrR hS₁ hS₂ hne).1
      have hfilt : (T.filter fun w ↦ proj w = P) =
          Finset.univ.filter fun w : distinctTuples (2 * k) ω.pts ↦
            range ((splitTupleEquiv d k).symm w.1).1 = P.1 ∧
            range ((splitTupleEquiv d k).symm w.1).2 = P.2 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, proj, Prod.ext_iff]
        exact ⟨fun h ↦ h.2, fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.symm ▸ hS₁, h₂.symm ▸ hS₂,
          by rw [h₁, h₂]; exact hne⟩, h₁, h₂⟩⟩
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_distinctTuples_pair_with_ranges hS₁'.1 hS₂'.1 hS₁'.2.1 hS₂'.2.1 hdisj
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.offDiag_card]
    have hncard : h𝒜fin.toFinset.card = 𝒜.ncard := by
      rw [← Set.ncard_coe_finset, h𝒜fin.coe_toFinset]
    rw [hncard]
    congr 1
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hcardT, Nat.cast_mul, Nat.cast_pow]

/-- **Exact Multivariate Mecke Second Factorial Moment Formula** for isolated connected
$k$-subclusters $\hat{N}_k(r, R)$ on `FlatTorus d` when `r ≤ R`. -/
theorem lintegral_torusNumIsolatedSubclusters_mul_pred {d : ℕ} (hd : 1 ≤ d) {r R : ℝ}
    (hrR : r ≤ R) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, ((torusNumIsolatedSubclusters r R k ω *
        (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) *
        ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d),
          {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
            (SimpleGraph.geometricGraph p.1 r).Connected ∧
            (SimpleGraph.geometricGraph p.2 r).Connected ∧
            ∀ i j : Fin k, R < dist (p.1 i) (p.2 j)}.indicator
            (fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
              ((⋃ i, Metric.closedBall (p.1 i) R) ∪
                (⋃ j, Metric.closedBall (p.2 j) R))) : ℝ≥0∞)) p
          ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
            (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) := by
  have : NeZero d := ⟨by omega⟩
  let E_pair : Set ((Fin k → FlatTorus d) × (Fin k → FlatTorus d)) :=
    {p | (SimpleGraph.geometricGraph p.1 r).Connected ∧
      (SimpleGraph.geometricGraph p.2 r).Connected ∧
      ∀ i j : Fin k, R < dist (p.1 i) (p.2 j)}
  have hEpair : MeasurableSet E_pair := by
    have h1 : MeasurableSet {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
        (SimpleGraph.geometricGraph p.1 r).Connected} :=
      measurable_fst (measurableSet_geometricGraph_invariant k r SimpleGraph.Connected)
    have h2 : MeasurableSet {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
        (SimpleGraph.geometricGraph p.2 r).Connected} :=
      measurable_snd (measurableSet_geometricGraph_invariant k r SimpleGraph.Connected)
    have h3 : MeasurableSet {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
        ∀ i j : Fin k, R < dist (p.1 i) (p.2 j)} := by
      have heq : {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
          ∀ i j : Fin k, R < dist (p.1 i) (p.2 j)} =
          ⋂ i : Fin k, ⋂ j : Fin k, {p | R < dist (p.1 i) (p.2 j)} := by
        ext p; simp
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      exact measurableSet_lt measurable_const
        (((continuous_apply i).comp continuous_fst).dist
          ((continuous_apply j).comp continuous_snd)).measurable
    exact h1.inter (h2.inter h3)
  let E_base : Set (Fin (2 * k) → FlatTorus d) := (splitTupleEquiv d k).symm ⁻¹' E_pair
  have hEbase : MeasurableSet E_base := (splitTupleEquiv d k).symm.measurable hEpair
  let E_void : Set ((Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d)) :=
    {q | q.2.pts ∩ (⋃ t : Fin (2 * k), Metric.closedBall (q.1 t) R) = ∅}
  have hEvoid : MeasurableSet E_void := measurableSet_void_union_closedBall d (2 * k) R
  have hunion_split (w : Fin (2 * k) → FlatTorus d) :
      (⋃ t : Fin (2 * k), Metric.closedBall (w t) R) =
        (⋃ i : Fin k, Metric.closedBall (((splitTupleEquiv d k).symm w).1 i) R) ∪
          (⋃ j : Fin k, Metric.closedBall (((splitTupleEquiv d k).symm w).2 j) R) := by
    ext z
    simp only [mem_iUnion, mem_union, splitTupleEquiv_symm_fst, splitTupleEquiv_symm_snd]
    constructor
    · rintro ⟨t, ht⟩
      rcases (finTwoMulEquivSum k).surjective t with ⟨s, rfl⟩
      rcases s with i | j
      · exact Or.inl ⟨i, ht⟩
      · exact Or.inr ⟨j, ht⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨finTwoMulEquivSum k (.inl i), hi⟩
      · exact ⟨finTwoMulEquivSum k (.inr j), hj⟩
  let E : Set ((Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d)) :=
    (E_base ×ˢ univ) ∩ E_void
  let G : (Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d) → ℝ≥0∞ :=
    E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hG : Measurable G :=
    measurable_const.indicator ((hEbase.prod MeasurableSet.univ).inter hEvoid)
  have hmecke :=
    lintegral_tsum_distinctTuples_poissonConfigMeasure n (flatTorusHaarMeasure d) (2 * k) hG
  have hE_eq : E = {q : (Fin (2 * k) → FlatTorus d) × PointConfig (FlatTorus d) |
      let p := (splitTupleEquiv d k).symm q.1
      (SimpleGraph.geometricGraph p.1 r).Connected ∧
      (SimpleGraph.geometricGraph p.2 r).Connected ∧
      (∀ i j : Fin k, R < dist (p.1 i) (p.2 j)) ∧
      q.2.pts ∩ ((⋃ i : Fin k, Metric.closedBall (p.1 i) R) ∪
        (⋃ j : Fin k, Metric.closedBall (p.2 j) R)) = ∅} := by
    ext ⟨w, η⟩
    simp only [E, E_base, E_pair, E_void, mem_inter_iff, mem_prod, mem_preimage, mem_univ,
      and_true, mem_ofPred_eq, hunion_split w]
    tauto
  have hlhs : ∫⁻ ω, (∑' w : distinctTuples (2 * k) ω.pts, G (w.1, ω.eraseSet (range w.1)))
      ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((Nat.factorial k : ℝ≥0∞) ^ 2) *
        ∫⁻ ω, ((torusNumIsolatedSubclusters r R k ω *
            (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d) := by
    have hcongr : ∀ ω : PointConfig (FlatTorus d),
        (∑' w : distinctTuples (2 * k) ω.pts, G (w.1, ω.eraseSet (range w.1))) =
          ((Nat.factorial k : ℝ≥0∞) ^ 2) *
            ((torusNumIsolatedSubclusters r R k ω *
              (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞) := fun ω ↦ by
      simp only [G, hE_eq]
      exact tsum_distinctTuples_pair_isolated_eq hrR ω
    simp_rw [hcongr]
    exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  let H : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) → ℝ≥0∞ :=
    E_pair.indicator fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
      ((⋃ i, Metric.closedBall (p.1 i) R) ∪ (⋃ j, Metric.closedBall (p.2 j) R))) : ℝ≥0∞)
  have hinner (w : Fin (2 * k) → FlatTorus d) :
      ∫⁻ ω, G (w, ω) ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
        H ((splitTupleEquiv d k).symm w) := by
    by_cases hw : w ∈ E_base
    · have hp : (splitTupleEquiv d k).symm w ∈ E_pair := hw
      rw [show H ((splitTupleEquiv d k).symm w) = (ENNReal.expNeg ((n : ℝ≥0∞) *
          flatTorusHaarMeasure d
            ((⋃ i, Metric.closedBall (((splitTupleEquiv d k).symm w).1 i) R) ∪
              (⋃ j, Metric.closedBall (((splitTupleEquiv d k).symm w).2 j) R))) : ℝ≥0∞) from
        indicator_of_mem hp _]
      rw [← hunion_split w]
      have hW : MeasurableSet (⋃ t : Fin (2 * k), Metric.closedBall (w t) R) :=
        MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
      have hslice : (fun ω : PointConfig (FlatTorus d) ↦ G (w, ω)) =
          {ω : PointConfig (FlatTorus d) |
            ω.pts ∩ (⋃ t : Fin (2 * k), Metric.closedBall (w t) R) = ∅}.indicator 1 := by
        ext ω
        by_cases hω : ω.pts ∩ (⋃ t : Fin (2 * k), Metric.closedBall (w t) R) = ∅
        · have hmem : (w, ω) ∈ E := ⟨⟨hw, mem_univ ω⟩, hω⟩
          rw [show G (w, ω) = 1 from indicator_of_mem hmem _, indicator_of_mem hω, Pi.one_apply]
        · have hnot : (w, ω) ∉ E := fun h ↦ hω h.2
          rw [show G (w, ω) = 0 from indicator_of_notMem hnot _, indicator_of_notMem hω]
      rw [hslice, lintegral_indicator_one (measurableSet_pts_inter_eq_empty hW),
        poissonConfigMeasure_inter_eq_empty n (flatTorusHaarMeasure d) hW]
    · have hp : (splitTupleEquiv d k).symm w ∉ E_pair := hw
      rw [show H ((splitTupleEquiv d k).symm w) = 0 from indicator_of_notMem hp _]
      simp_rw [show ∀ ω, G (w, ω) = 0 from fun ω ↦ by
        dsimp only [G]
        exact indicator_of_notMem (fun h : (w, ω) ∈ E ↦ hw h.1.1) _]
      rw [lintegral_zero]
  have houter : ∫⁻ w : Fin (2 * k) → FlatTorus d, H ((splitTupleEquiv d k).symm w)
      ∂Measure.pi (fun _ : Fin (2 * k) ↦ flatTorusHaarMeasure d) =
      ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d), H p
        ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
          (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) := by
    have hmp := measurePreserving_splitTupleEquiv d k
    rw [← hmp.lintegral_comp_emb (splitTupleEquiv d k).measurableEmbedding
      (fun w ↦ H ((splitTupleEquiv d k).symm w))]
    exact lintegral_congr fun p ↦ by rw [(splitTupleEquiv d k).symm_apply_apply]
  rw [hlhs] at hmecke
  simp_rw [hinner] at hmecke
  rw [houter] at hmecke
  have hfac2_ne_zero : ((Nat.factorial k : ℝ≥0∞) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hfac2_ne_top : ((Nat.factorial k : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc ∫⁻ ω, ((torusNumIsolatedSubclusters r R k ω *
          (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d)
      = ((Nat.factorial k : ℝ≥0∞) ^ 2)⁻¹ * (((Nat.factorial k : ℝ≥0∞) ^ 2) *
          ∫⁻ ω, ((torusNumIsolatedSubclusters r R k ω *
              (torusNumIsolatedSubclusters r R k ω - 1) : ℕ) : ℝ≥0∞)
            ∂poissonConfigMeasure n (flatTorusHaarMeasure d)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac2_ne_zero hfac2_ne_top, one_mul]
    _ = ((Nat.factorial k : ℝ≥0∞) ^ 2)⁻¹ * ((n : ℝ≥0∞) ^ (2 * k) *
          ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d), H p
            ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
              (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d))) := by
        rw [hmecke]
    _ = ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) *
          ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d), H p
            ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
              (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) := by
        rw [← mul_assoc, div_eq_mul_inv, mul_comm ((Nat.factorial k : ℝ≥0∞) ^ 2)⁻¹]

/-- **Exact Multivariate Mecke Second Factorial Moment Formula** for connected components of size
`k` of `gilbertConfigGraph r ω` on `FlatTorus d`. -/
theorem lintegral_torusNumComponents_mul_pred {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, ((torusNumComponents r k ω * (torusNumComponents r k ω - 1) : ℕ) : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) *
        ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d),
          {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
            (SimpleGraph.geometricGraph p.1 r).Connected ∧
            (SimpleGraph.geometricGraph p.2 r).Connected ∧
            ∀ i j : Fin k, r < dist (p.1 i) (p.2 j)}.indicator
            (fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
              ((⋃ i, Metric.closedBall (p.1 i) r) ∪
                (⋃ j, Metric.closedBall (p.2 j) r))) : ℝ≥0∞)) p
          ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
            (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) := by
  simp_rw [← torusNumIsolatedSubclusters_self r k]
  exact lintegral_torusNumIsolatedSubclusters_mul_pred hd le_rfl k n

end MultivariateMecke

end Papers.arxiv_2310_00350
