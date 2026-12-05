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

public import Papers.arxiv_2310_00350.GeometricConnectivity.SecondMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Dimension-One Disproof of Theorem 6.1 ($G(n, r)$) and Conjecture 6.4

In dimension $d = 1$ ($\mathbb{T}^1$, where $\omega_1 = 2$ and $\Lambda = 2 n r$), the literal
statements of Theorem 6.1 (`thm:rg_conn`, $G(n, r)$ half) and Conjecture 6.4 in Bobrowski–Skraba
(`arXiv:2310.00350v1`) fail: whenever $2 n r_n = \log n + w(n)$ with $w(n) \to \infty$ and
$w(n) = o(\log n)$, the $k$-cluster subgraph $G^{(k)}(n, r_n)$ is asymptotically almost surely
*disconnected* for every $k \ge 1$.

The proof partitions $\mathbb{T}^1$ into $M = \lfloor 1 / (2 r_n) \rfloor$ disjoint blocks of
length $2 r_n$, each split into a gap interval $I_j$ of length $1.2 r_n$ and a pocket interval
$J_j$ of length $0.8 r_n$. By Poisson independence on disjoint Borel sets, the block events
$A_j = \{\omega \cap I_j = \emptyset \land \#(\omega \cap J_j) \ge k\}$ are independent with
common probability $p_n = e^{-0.6 \Lambda_n} \mathbb{P}(\mathrm{Pois}(0.4 \Lambda_n) \ge k)$, so
$M p_n \to \infty$. By Chebyshev's inequality, at least two blocks succeed asymptotically almost
surely, producing at least two cliques of size $\ge k$ separated on both arcs of $\mathbb{T}^1$ by
empty gaps of length $1.2 r_n > r_n$.

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_torus_dimOne_kCluster_connected_zero`: for `d = 1` and every
  `k ≥ 1`, whenever $w(n) \to \infty$, $w(n) = o(\log n)$, and eventually $2 n r_n = \log n + w(n)$,
  $\mathbb{P}(G^{(k)}(n, r_n) \text{ is connected}) \to 0$.
- `Papers.arxiv_2310_00350.not_torusGeometricKClusterConjecture_one`: disproof of
  `ProbabilityTheory.TorusGeometricKClusterConjecture 1 k` for every `k ≥ 1`.
- `Papers.arxiv_2310_00350.tendsto_torus_dimOne_connected_zero`,
  `Papers.arxiv_2310_00350.exists_torus_dimOne_rg_conn_counterexample`: disproof of the $d = 1$
  case of Theorem 6.1 (`thm:rg_conn`) for $G(n, r)$.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485; Conjecture 6.4, lines 520–526):
  counterexample showing that $d \ge 2$ is required in both statements.

## Formalization Notes

- `main.tex:479–485` (`thm:rg_conn`) and `main.tex:520–526` (Conjecture 6.4) omit the hypothesis
  $d \ge 2$ for the $G(n, r)$ model; this module provides a compiling counterexample for $d = 1$
  and every $k \ge 1$.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section DimOneGeometry

private def unitCell1 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 < 1}

private noncomputable def torusIco1 (a b : ℝ) : Set (FlatTorus 1) :=
  flatTorusQuotient 1 '' {x : EuclideanSpace ℝ (Fin 1) | a ≤ x.ofLp 0 ∧ x.ofLp 0 < b}

private lemma norm_euclidean1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0)]

private lemma injOn_flatTorusQuotient_unitCell1 :
    Set.InjOn (flatTorusQuotient 1) unitCell1 := by
  intro x hx y hy hxy
  have hmem : x - y ∈ intLatticeSubgroup 1 := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change flatTorusQuotient 1 (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  rcases mem_intLatticeSubgroup_iff.mp hmem with ⟨m, hm⟩
  ext i
  fin_cases i
  have hm0 : x.ofLp 0 - y.ofLp 0 = (m 0 : ℝ) := by
    simpa [intCastVec_ofLp_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hm.symm
  have hlt1 : (m 0 : ℝ) < 1 := by linarith [hx.2, hy.1]
  have hgt1 : (-1 : ℝ) < (m 0 : ℝ) := by linarith [hx.1, hy.2]
  have hm_eq : m 0 = 0 := by
    have h1 : m 0 < 1 := by exact_mod_cast hlt1
    have h2 : -1 < m 0 := by exact_mod_cast hgt1
    omega
  rw [hm_eq, Int.cast_zero] at hm0
  change x.ofLp 0 = y.ofLp 0
  linarith

private lemma measurableSet_eucIco1 (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | a ≤ x.ofLp 0 ∧ x.ofLp 0 < b} := by
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  exact (measurableSet_le measurable_const h0).inter (measurableSet_lt h0 measurable_const)

private lemma measurableSet_torusIco1 (a b : ℝ) : MeasurableSet (torusIco1 a b) :=
  measurableSet_image_flatTorusQuotient (measurableSet_eucIco1 a b)

private lemma flatTorusHaarMeasure_torusIco1 {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    flatTorusHaarMeasure 1 (torusIco1 a b) = ENNReal.ofReal (b - a) := by
  have hsub : {x : EuclideanSpace ℝ (Fin 1) | a ≤ x.ofLp 0 ∧ x.ofLp 0 < b} ⊆ unitCell1 :=
    fun _ hx ↦ ⟨ha0.trans hx.1, hx.2.trans_le hb1⟩
  rw [torusIco1, flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn (measurableSet_eucIco1 a b)
    (injOn_flatTorusQuotient_unitCell1.mono hsub)]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    PiLp.volume_preserving_toLp (Fin 1)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin 1) | a ≤ x.ofLp 0 ∧ x.ofLp 0 < b} =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Ico a b := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Ico]
    constructor
    · intro h i; fin_cases i; exact h
    · intro h; exact h 0
  rw [← hmp.measure_preimage (measurableSet_eucIco1 a b).nullMeasurableSet, hpre,
    Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ico]

private lemma disjoint_torusIco1 {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1) (hdisj : Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂)) :
    Disjoint (torusIco1 a₁ b₁) (torusIco1 a₂ b₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : x = y := injOn_flatTorusQuotient_unitCell1
    ⟨ha₁.trans hx.1, hx.2.trans_le hb₁⟩ ⟨ha₂.trans hy.1, hy.2.trans_le hb₂⟩ hyx.symm
  subst hxy
  exact Set.disjoint_left.mp hdisj hx hy

private lemma exists_lift_unitCell1 (x : FlatTorus 1) :
    ∃ u : EuclideanSpace ℝ (Fin 1), u ∈ unitCell1 ∧ flatTorusQuotient 1 u = x := by
  obtain ⟨v, rfl⟩ := flatTorusQuotient_surjective 1 x
  let m : Fin 1 → ℤ := fun _ ↦ ⌊v.ofLp 0⌋
  refine ⟨v - intCastVec 1 m, ?_, ?_⟩
  · constructor
    · simp only [PiLp.sub_apply, intCastVec_ofLp_apply, m]
      linarith [Int.floor_le (v.ofLp 0)]
    · simp only [PiLp.sub_apply, intCastVec_ofLp_apply, m]
      linarith [Int.lt_floor_add_one (v.ofLp 0)]
  · rw [map_sub]
    have h0 : flatTorusQuotient 1 (intCastVec 1 m) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (mem_intLatticeSubgroup_iff.mpr ⟨m, rfl⟩)
    rw [h0, sub_zero]

private lemma dist_torusIco1_le {a b : ℝ} {x y : FlatTorus 1}
    (hx : x ∈ torusIco1 a b) (hy : y ∈ torusIco1 a b) : dist x y ≤ b - a := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  calc dist (flatTorusQuotient 1 u) (flatTorusQuotient 1 v)
      ≤ dist u v := dist_flatTorusQuotient_le 1 u v
    _ = |u.ofLp 0 - v.ofLp 0| := by rw [dist_eq_norm, norm_euclidean1]; simp
    _ ≤ b - a := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

private lemma exists_int_abs_sub_le_dist_flatTorus1 (u v : EuclideanSpace ℝ (Fin 1)) :
    ∃ m : ℤ, |u.ofLp 0 - v.ofLp 0 - (m : ℝ)| ≤
      dist (flatTorusQuotient 1 u) (flatTorusQuotient 1 v) := by
  set D : ℝ := dist (flatTorusQuotient 1 u) (flatTorusQuotient 1 v)
  have hmem : flatTorusQuotient 1 (u - v) ∈ Metric.closedBall (0 : FlatTorus 1) D := by
    rw [Metric.mem_closedBall, dist_zero_right, map_sub, ← dist_eq_norm]
  have himg : flatTorusQuotient 1 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) D =
      Metric.closedBall (0 : FlatTorus 1) D := by
    simpa [map_zero] using image_flatTorusQuotient_closedBall 1 0 D
  rcases himg.symm ▸ hmem with ⟨w, hwD, hwq⟩
  have hlat : (u - v) - w ∈ intLatticeSubgroup 1 := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change flatTorusQuotient 1 ((u - v) - w) = 0
    rw [map_sub, hwq, sub_self]
  rcases mem_intLatticeSubgroup_iff.mp hlat with ⟨m, hm⟩
  refine ⟨m 0, ?_⟩
  have hw_eq : w.ofLp 0 = u.ofLp 0 - v.ofLp 0 - (m 0 : ℝ) := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hm
    simp only [PiLp.sub_apply, intCastVec_ofLp_apply] at h0
    linarith
  rw [← hw_eq, ← norm_euclidean1 w]
  simpa [Metric.mem_closedBall, dist_zero_right] using hwD

private noncomputable def dimOneGap (r : ℝ) (j : ℕ) : Set (FlatTorus 1) :=
  torusIco1 ((j : ℝ) * (2 * r)) ((j : ℝ) * (2 * r) + (6 / 5 : ℝ) * r)

private noncomputable def dimOnePocket (r : ℝ) (j : ℕ) : Set (FlatTorus 1) :=
  torusIco1 ((j : ℝ) * (2 * r) + (6 / 5 : ℝ) * r) (((j : ℝ) + 1) * (2 * r))

private lemma not_kClusterSubgraph_connected_of_two_good_blocks {r : ℝ} (hr : 0 < r)
    {M k : ℕ} (hk : 1 ≤ k) (hMr : (M : ℝ) * (2 * r) ≤ 1)
    {ω : PointConfig (FlatTorus 1)} {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂)
    (hI₁ : ω.pts ∩ dimOneGap r j₁.1 = ∅) (hJ₁ : k ≤ (ω.pts ∩ dimOnePocket r j₁.1).ncard)
    (hI₂ : ω.pts ∩ dimOneGap r j₂.1 = ∅) (hJ₂ : k ≤ (ω.pts ∩ dimOnePocket r j₂.1).ncard) :
    ¬ ((gilbertConfigGraph r ω).kClusterSubgraph k).Connected := by
  wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
  · exact this hne.symm hI₂ hJ₂ hI₁ hJ₁
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
  have hj₁_lt : ((j₁.1 : ℝ) + 1) ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hj₂_le : ((j₂.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j₂.2
  have hj₂_bound : ((j₂.1 : ℝ) + 1) * (2 * r) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hj₂_le (by positivity)).trans hMr
  let a₁ : ℝ := (j₁.1 : ℝ) * (2 * r) + (6 / 5 : ℝ) * r
  let a₂ : ℝ := (j₂.1 : ℝ) * (2 * r) + (6 / 5 : ℝ) * r
  let Arc₁ : Set (FlatTorus 1) := torusIco1 a₁ ((j₂.1 : ℝ) * (2 * r))
  let Arc₂ : Set (FlatTorus 1) := torusIco1 0 ((j₁.1 : ℝ) * (2 * r)) ∪ torusIco1 a₂ 1
  have hsep : ∀ x ∈ Arc₁, ∀ y ∈ Arc₂, r < dist x y := by
    rintro x ⟨u, hu, rfl⟩ y (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · obtain ⟨m, hm⟩ := exists_int_abs_sub_le_dist_flatTorus1 u v
      refine lt_of_lt_of_le ?_ hm
      have hlo : (6 / 5 : ℝ) * r < u.ofLp 0 - v.ofLp 0 := by
        dsimp only [a₁] at hu; linarith [hu.1, hv.2]
      have hhi : u.ofLp 0 - v.ofLp 0 < 1 - 2 * r := by linarith [hu.2, hv.1, hj₂_bound]
      rcases le_or_gt m 0 with hm0 | hm1
      · have hm0' : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        calc r < u.ofLp 0 - v.ofLp 0 - (m : ℝ) := by linarith
          _ ≤ |u.ofLp 0 - v.ofLp 0 - (m : ℝ)| := le_abs_self _
      · have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm1
        calc r < -(u.ofLp 0 - v.ofLp 0 - (m : ℝ)) := by linarith
          _ ≤ |u.ofLp 0 - v.ofLp 0 - (m : ℝ)| := neg_le_abs _
    · obtain ⟨m, hm⟩ := exists_int_abs_sub_le_dist_flatTorus1 u v
      refine lt_of_lt_of_le ?_ hm
      have hlo : (6 / 5 : ℝ) * r < v.ofLp 0 - u.ofLp 0 := by
        dsimp only [a₂] at hv; linarith [hv.1, hu.2]
      have hhi : v.ofLp 0 - u.ofLp 0 < 1 - (6 / 5 : ℝ) * r := by
        have : (0 : ℝ) ≤ (j₁.1 : ℝ) * (2 * r) := by positivity
        dsimp only [a₁] at hu; linarith [hv.2, hu.1]
      rcases le_or_gt 0 m with hm0 | hmneg
      · have hm0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        calc r < -(u.ofLp 0 - v.ofLp 0 - (m : ℝ)) := by linarith
          _ ≤ |u.ofLp 0 - v.ofLp 0 - (m : ℝ)| := neg_le_abs _
      · have hm1' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hmneg
        calc r < u.ofLp 0 - v.ofLp 0 - (m : ℝ) := by linarith
          _ ≤ |u.ofLp 0 - v.ofLp 0 - (m : ℝ)| := le_abs_self _
  have hcov : ∀ z ∈ ω.pts, z ∈ Arc₁ ∨ z ∈ Arc₂ := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := exists_lift_unitCell1 z
    by_cases h1 : u.ofLp 0 < (j₁.1 : ℝ) * (2 * r)
    · exact Or.inr (Or.inl ⟨u, ⟨hu.1, h1⟩, rfl⟩)
    · push Not at h1
      by_cases h2 : u.ofLp 0 < a₁
      · exfalso
        have hmem : flatTorusQuotient 1 u ∈ ω.pts ∩ dimOneGap r j₁.1 :=
          ⟨hz, ⟨u, ⟨h1, h2⟩, rfl⟩⟩
        rw [hI₁] at hmem; exact hmem
      · push Not at h2
        by_cases h3 : u.ofLp 0 < (j₂.1 : ℝ) * (2 * r)
        · exact Or.inl ⟨u, ⟨h2, h3⟩, rfl⟩
        · push Not at h3
          by_cases h4 : u.ofLp 0 < a₂
          · exfalso
            have hmem : flatTorusQuotient 1 u ∈ ω.pts ∩ dimOneGap r j₂.1 :=
              ⟨hz, ⟨u, ⟨h3, h4⟩, rfl⟩⟩
            rw [hI₂] at hmem; exact hmem
          · push Not at h4
            exact Or.inr (Or.inr ⟨u, ⟨h4, hu.2⟩, rfl⟩)
  have hJ₁_sub : dimOnePocket r j₁.1 ⊆ Arc₁ := by
    rintro z ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu.1, hu.2.trans_le (mul_le_mul_of_nonneg_right hj₁_lt (by positivity))⟩, rfl⟩
  have hJ₂_sub : dimOnePocket r j₂.1 ⊆ Arc₂ := by
    rintro z ⟨u, hu, rfl⟩
    exact Or.inr ⟨u, ⟨hu.1, hu.2.trans_le hj₂_bound⟩, rfl⟩
  have hclique (j : Fin M) {u v : ω.pts} (hu : u.1 ∈ dimOnePocket r j.1)
      (hv : v.1 ∈ dimOnePocket r j.1) : (gilbertConfigGraph r ω).Reachable u v := by
    by_cases huv : u = v
    · rw [huv]
    · refine SimpleGraph.Adj.reachable ((gilbertConfigGraph_adj_iff r ω u v).mpr ⟨huv, ?_⟩)
      have hd := dist_torusIco1_le hu hv
      linarith
  have hne₁ : (ω.pts ∩ dimOnePocket r j₁.1).Nonempty :=
    (Set.ncard_pos ((torusConfig_pts_finite ω).subset inter_subset_left)).mp (by omega)
  have hne₂ : (ω.pts ∩ dimOnePocket r j₂.1).Nonempty :=
    (Set.ncard_pos ((torusConfig_pts_finite ω).subset inter_subset_left)).mp (by omega)
  obtain ⟨x₁, hx₁ω, hx₁J⟩ := hne₁
  obtain ⟨x₂, hx₂ω, hx₂J⟩ := hne₂
  let u₁ : ω.pts := ⟨x₁, hx₁ω⟩
  let u₂ : ω.pts := ⟨x₂, hx₂ω⟩
  have hcard_ge (j : Fin M) (u : ω.pts) (huJ : u.1 ∈ dimOnePocket r j.1)
      (hJ : k ≤ (ω.pts ∩ dimOnePocket r j.1).ncard) :
      k ≤ ((gilbertConfigGraph r ω).connectedComponentMk u).supp.ncard := by
    have hsub : ω.pts ∩ dimOnePocket r j.1 ⊆
        Subtype.val '' ((gilbertConfigGraph r ω).connectedComponentMk u).supp := by
      rintro y ⟨hyω, hyJ⟩
      refine ⟨⟨y, hyω⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hclique j hyJ huJ
    have hle := Set.ncard_le_ncard hsub
      ((torusConfig_pts_finite ω).subset fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
    exact hJ.trans hle
  have hu₁_k : k ≤ ((gilbertConfigGraph r ω).connectedComponentMk u₁).supp.ncard :=
    hcard_ge j₁ u₁ hx₁J hJ₁
  have hu₂_k : k ≤ ((gilbertConfigGraph r ω).connectedComponentMk u₂).supp.ncard :=
    hcard_ge j₂ u₂ hx₂J hJ₂
  have hwalk_arc :
      ∀ {a b : ω.pts}, (gilbertConfigGraph r ω).Walk a b → a.1 ∈ Arc₁ → b.1 ∈ Arc₁ := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons p q z hpq _ ih =>
      intro hp
      rcases hcov q.1 q.2 with hq1 | hq2
      · exact ih hq1
      · exfalso
        have hdist : dist p.1 q.1 ≤ r := ((gilbertConfigGraph_adj_iff r ω p q).mp hpq).2
        linarith [hsep p.1 hp q.1 hq2]
  have hnot_reach : ¬ (gilbertConfigGraph r ω).Reachable u₁ u₂ := by
    rintro ⟨w⟩
    have hu₂_arc1 : u₂.1 ∈ Arc₁ := hwalk_arc w (hJ₁_sub hx₁J)
    have hu₂_arc2 : u₂.1 ∈ Arc₂ := hJ₂_sub hx₂J
    have hlt' := hsep u₂.1 hu₂_arc1 u₂.1 hu₂_arc2
    simp only [dist_self] at hlt'
    linarith
  intro hconn
  exact hnot_reach ((SimpleGraph.kClusterSubgraph_reachable_iff _ k ⟨u₁, hu₁_k⟩ ⟨u₂, hu₂_k⟩).mp
    (hconn.preconnected ⟨u₁, hu₁_k⟩ ⟨u₂, hu₂_k⟩))

end DimOneGeometry

section DimOneProbabilistic

private lemma lintegral_finset_sum_d1 {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma poissonMeasure_real_ge_half_of_large (k : ℕ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ μ : ℝ≥0, M₀ ≤ (μ : ℝ) →
      (1 / 2 : ℝ) ≤ (poissonMeasure μ).real {m : ℕ | k ≤ m} := by
  have hlim : Tendsto (fun t : ℝ ↦ (k : ℝ) * (t ^ (k : ℝ) * Real.exp (-(1 : ℝ) * t)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max 1 M₁, le_max_left _ _, fun μ hμ ↦ ?_⟩
  have hμ1 : 1 ≤ (μ : ℝ) := (le_max_left _ _).trans hμ
  have hμM : M₁ ≤ (μ : ℝ) := (le_max_right _ _).trans hμ
  have hlt_eq : {m : ℕ | m < k} = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by
    ext m; simp
  have hlt_le : (poissonMeasure μ).real {m : ℕ | m < k} ≤ 1 / 2 := by
    calc (poissonMeasure μ).real {m : ℕ | m < k}
        = (poissonMeasure μ).real (⋃ m ∈ Finset.range k, ({m} : Set ℕ)) := by rw [hlt_eq]
      _ ≤ ∑ m ∈ Finset.range k, (poissonMeasure μ).real {m} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ m ∈ Finset.range k, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ m / (Nat.factorial m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ poissonMeasure_real_singleton μ m
      _ ≤ ∑ _ ∈ Finset.range k, (μ : ℝ) ^ k * Real.exp (-(μ : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmk : m ≤ k := le_of_lt (Finset.mem_range.mp hm)
          have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
          have hpow : (μ : ℝ) ^ m ≤ (μ : ℝ) ^ k := pow_le_pow_right₀ hμ1 hmk
          calc Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ m / (Nat.factorial m : ℝ)
              ≤ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ m := div_le_self (by positivity) hfac
            _ ≤ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k := by gcongr
            _ = (μ : ℝ) ^ k * Real.exp (-(μ : ℝ)) := mul_comm _ _
      _ = (k : ℝ) * ((μ : ℝ) ^ (k : ℝ) * Real.exp (-(1 : ℝ) * (μ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_natCast, neg_one_mul]
      _ ≤ 1 / 2 := hM₁ (μ : ℝ) hμM
  have hcompl : {m : ℕ | k ≤ m} = {m : ℕ | m < k}ᶜ := by ext m; simp
  rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
  linarith

private lemma tendsto_log_nat_atTop_d1 :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **Dimension-one disconnection theorem**: for `d = 1`, every `k ≥ 1`, any $w(n) = o(\log n)$,
and any radius sequence $r_n$ with eventually $2 n r_n = \log n + w(n)$, the $k$-cluster subgraph
$G^{(k)}(n, r_n)$ is asymptotically almost surely disconnected. -/
theorem tendsto_torus_dimOne_kCluster_connected_zero {k : ℕ} (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (n : ℝ)) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * (r n : ℝ) = Real.log (n : ℝ) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1)).real
        {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
      atTop (𝓝 0) := by
  have hlam_div : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) * (r n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + w n / Real.log (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hw_o
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hr, tendsto_log_nat_atTop_d1.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hrn hlog
    rw [hrn]; field_simp [hlog.ne']
  have hr_zero : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_mul_rpow_neg_geom 1 zero_lt_one
    refine squeeze_zero' (Eventually.of_forall fun n ↦ NNReal.coe_nonneg (r n)) ?_ hlim
    filter_upwards [hlam_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop 1,
      tendsto_log_nat_atTop_d1.eventually (eventually_gt_atTop (0 : ℝ))] with n hdiv hn1 hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : 2 * (n : ℝ) * (r n : ℝ) ≤ 2 * Real.log (n : ℝ) := (div_le_iff₀ hlog).mp hdiv
    rw [Real.rpow_neg_one]
    have hmul : 2 * (n : ℝ) * (r n : ℝ) ≤ 2 * (n : ℝ) * (Real.log (n : ℝ) * (n : ℝ)⁻¹) := by
      have : 2 * (n : ℝ) * (Real.log (n : ℝ) * (n : ℝ)⁻¹) = 2 * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  obtain ⟨M₀, hM₀_ge1, hpois_half⟩ := poissonMeasure_real_ge_half_of_large k
  have htail_zero : Tendsto (fun n : ℕ ↦
      24 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (24 : ℝ))).mul
      (tendsto_pow_log_mul_rpow_neg_geom 1 (by norm_num : (0 : ℝ) < 3 / 10))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail_zero
  filter_upwards [hr,
    hlam_div.eventually
      (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 7 / 6)),
    hr_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 1,
    tendsto_log_nat_atTop_d1.eventually (eventually_ge_atTop (max 2 (5 * M₀))),
    htail_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2))]
    with n hrn hdiv hr4 hn1 hlog_big htail2
  set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1)
  set Λ : ℝ := 2 * (n : ℝ) * (r n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_big
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hΛ_ge : Real.log (n : ℝ) / 2 ≤ Λ := by
    have := (le_div_iff₀ hlog_pos).mp hdiv.1; linarith
  have hΛ_le : Λ ≤ (7 / 6 : ℝ) * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hdiv.2
  have hΛ_pos : 0 < Λ := by linarith
  have hr_pos : 0 < (r n : ℝ) := by
    by_contra hle
    have hr0 : (r n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg (r n))
    rw [show Λ = 0 by simp [Λ, hr0]] at hΛ_pos
    exact lt_irrefl 0 hΛ_pos
  set M : ℕ := ⌊1 / (2 * (r n : ℝ))⌋₊
  have hinv_gt2 : (2 : ℝ) < 1 / (2 * (r n : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hM_ge2 : 2 ≤ M := Nat.le_floor hinv_gt2.le
  have hM_le : (M : ℝ) * (2 * (r n : ℝ)) ≤ 1 := by
    have hfl : (M : ℝ) ≤ 1 / (2 * (r n : ℝ)) := Nat.floor_le (by positivity)
    exact (le_div_iff₀ (by positivity)).mp hfl
  have hM_ge : 1 / (4 * (r n : ℝ)) ≤ (M : ℝ) := by
    have hlt : 1 / (2 * (r n : ℝ)) - 1 < (M : ℝ) := by
      linarith [Nat.lt_floor_add_one (1 / (2 * (r n : ℝ)))]
    have h2 : 1 / (4 * (r n : ℝ)) ≤ 1 / (2 * (r n : ℝ)) - 1 := by
      have : 1 / (4 * (r n : ℝ)) = 1 / (2 * (r n : ℝ)) - 1 / (4 * (r n : ℝ)) := by ring
      have : 1 < 1 / (4 * (r n : ℝ)) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    linarith
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (n : ℝ≥0)
    (flatTorusHaarMeasure 1)
  let B : Fin M × Bool → Set (FlatTorus 1) := fun idx ↦
    if idx.2 then dimOnePocket (r n : ℝ) idx.1.1 else dimOneGap (r n : ℝ) idx.1.1
  have hB_meas (idx : Fin M × Bool) : MeasurableSet (B idx) := by
    cases h : idx.2 <;> simp [B, h, dimOneGap, dimOnePocket, measurableSet_torusIco1]
  have hB_disj : Pairwise (Disjoint on B) := by
    intro idx₁ idx₂ hne
    have h1_lt : ((idx₁.1.1 : ℝ) + 1) * (2 * (r n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt idx₁.1.2)
        (by positivity)).trans hM_le
    have h2_lt : ((idx₂.1.1 : ℝ) + 1) * (2 * (r n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt idx₂.1.2)
        (by positivity)).trans hM_le
    rcases idx₁ with ⟨j₁, b₁⟩
    rcases idx₂ with ⟨j₂, b₂⟩
    dsimp only [Function.onFun, B]
    have hIco_disj : ∀ (a₁ c₁ a₂ c₂ : ℝ), (c₁ ≤ a₂ ∨ c₂ ≤ a₁) →
        Disjoint (Set.Ico a₁ c₁) (Set.Ico a₂ c₂) := fun a₁ c₁ a₂ c₂ h ↦ by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rcases h with h | h <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, dimOneGap, dimOnePocket]
    · have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
      refine disjoint_torusIco1 (by positivity) (by linarith) (by positivity) (by linarith)
        (hIco_disj _ _ _ _ ?_)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · left; have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · right; have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    · refine disjoint_torusIco1 (by positivity) (by linarith) (by positivity) h2_lt
        (hIco_disj _ _ _ _ ?_)
      rcases le_or_gt j₁.1 j₂.1 with hle | hgt
      · left; have : (j₁.1 : ℝ) ≤ (j₂.1 : ℝ) := by exact_mod_cast hle
        nlinarith
      · right; have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    · refine disjoint_torusIco1 (by positivity) h1_lt (by positivity) (by linarith)
        (hIco_disj _ _ _ _ ?_)
      rcases le_or_gt j₂.1 j₁.1 with hle | hgt
      · right; have : (j₂.1 : ℝ) ≤ (j₁.1 : ℝ) := by exact_mod_cast hle
        nlinarith
      · left; have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    · have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
      refine disjoint_torusIco1 (by positivity) h1_lt (by positivity) h2_lt
        (hIco_disj _ _ _ _ ?_)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · left; have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · right; have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
  have hindep := hprm.iIndepFun_eval hB_meas hB_disj
  let A (j : Fin M) : Set (PointConfig (FlatTorus 1)) :=
    {ω | ω.pts ∩ dimOneGap (r n : ℝ) j.1 = ∅ ∧ k ≤ (ω.pts ∩ dimOnePocket (r n : ℝ) j.1).ncard}
  have hmeas_gap (j : Fin M) : MeasurableSet (dimOneGap (r n : ℝ) j.1) :=
    measurableSet_torusIco1 _ _
  have hmeas_pocket (j : Fin M) : MeasurableSet (dimOnePocket (r n : ℝ) j.1) :=
    measurableSet_torusIco1 _ _
  have hA_eq (j : Fin M) : A j =
      ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, false))) ⁻¹' {0}) ∩
      ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, true))) ⁻¹' Set.Ici (k : ℝ≥0∞)) := by
    ext ω
    simp only [A, B, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ici,
      Bool.false_eq_true, ↓reduceIte]
    rw [ω.toMeasure_apply (hmeas_gap j), ω.toMeasure_apply (hmeas_pocket j)]
    have hfinJ : (ω.pts ∩ dimOnePocket (r n : ℝ) j.1).Finite :=
      (torusConfig_pts_finite ω).subset inter_subset_left
    rw [ENat.toENNReal_eq_zero, encard_eq_zero, ← hfinJ.cast_ncard_eq, ENat.toENNReal_coe,
      Nat.cast_le]
  have hA_meas (j : Fin M) : MeasurableSet (A j) := by
    rw [hA_eq j]
    have hm1 : Measurable fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, false)) :=
      (Measure.measurable_coe (hB_meas (j, false))).comp PointConfig.measurable_toMeasure
    have hm2 : Measurable fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, true)) :=
      (Measure.measurable_coe (hB_meas (j, true))).comp PointConfig.measurable_toMeasure
    exact (hm1 (measurableSet_singleton 0)).inter (hm2 measurableSet_Ici)
  have hvol_gap (j : Fin M) :
      flatTorusHaarMeasure 1 (dimOneGap (r n : ℝ) j.1) =
        ENNReal.ofReal ((6 / 5 : ℝ) * (r n : ℝ)) := by
    have hj : ((j.1 : ℝ) + 1) * (2 * (r n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.2)
        (by positivity)).trans hM_le
    rw [dimOneGap, flatTorusHaarMeasure_torusIco1 (by positivity) (by linarith)]
    congr 1; ring
  have hvol_pocket (j : Fin M) :
      flatTorusHaarMeasure 1 (dimOnePocket (r n : ℝ) j.1) =
        ENNReal.ofReal ((4 / 5 : ℝ) * (r n : ℝ)) := by
    have hj : ((j.1 : ℝ) + 1) * (2 * (r n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.2)
        (by positivity)).trans hM_le
    rw [dimOnePocket, flatTorusHaarMeasure_torusIco1 (by positivity) hj]
    congr 1; ring
  set μ_J : ℝ≥0 := Real.toNNReal ((2 / 5 : ℝ) * Λ)
  have hμ_J_coe : (μ_J : ℝ) = (2 / 5 : ℝ) * Λ := Real.coe_toNNReal _ (by positivity)
  have hμ_J_eq (j : Fin M) :
      (((n : ℝ≥0) • flatTorusHaarMeasure 1) (dimOnePocket (r n : ℝ) j.1)).toNNReal = μ_J := by
    have hmul_eq : ENNReal.ofReal ((n : ℝ) * ((4 / 5 : ℝ) * (r n : ℝ))) = (μ_J : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, hμ_J_coe]; congr 1; dsimp only [Λ]; ring
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hvol_pocket j,
      show ((n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), hmul_eq, ENNReal.toNNReal_coe]
  have hP_gap (j : Fin M) :
      P ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, false))) ⁻¹' {0}) =
        ENNReal.ofReal (Real.exp (-(3 / 5 : ℝ) * Λ)) := by
    have heq : (fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, false))) ⁻¹' {0} =
        {ω : PointConfig (FlatTorus 1) | ω.pts ∩ dimOneGap (r n : ℝ) j.1 = ∅} := by
      ext ω
      simp only [B, Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      rw [ω.toMeasure_apply (hmeas_gap j), ENat.toENNReal_eq_zero, encard_eq_zero]
    rw [heq]
    change (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1))
        {ω | ω.pts ∩ dimOneGap (r n : ℝ) j.1 = ∅} = _
    rw [poissonConfigMeasure_inter_eq_empty (n : ℝ≥0) (flatTorusHaarMeasure 1) (hmeas_gap j),
      hvol_gap j,
      show ((n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), expNeg_ofReal_eq (by positivity)]
    congr 2; dsimp only [Λ]; ring
  have hP_pocket (j : Fin M) :
      P ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, true))) ⁻¹' Set.Ici (k : ℝ≥0∞)) =
        poissonMeasure μ_J {m : ℕ | k ≤ m} := by
    have hlt_top : ((n : ℝ≥0) • flatTorusHaarMeasure 1) (dimOnePocket (r n : ℝ) j.1) < ∞ := by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hvol_pocket j]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have hlaw := hprm.hasLaw_natFloor (hmeas_pocket j) hlt_top
    rw [hμ_J_eq j] at hlaw
    have hset : (fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, true))) ⁻¹'
        Set.Ici (k : ℝ≥0∞) =
        (fun ω : PointConfig (FlatTorus 1) ↦
          ⌊(ω.toMeasure (dimOnePocket (r n : ℝ) j.1)).toNNReal⌋₊) ⁻¹' {m : ℕ | k ≤ m} := by
      ext ω
      simp only [B, ↓reduceIte, mem_preimage, mem_Ici, mem_ofPred_eq]
      rw [ω.toMeasure_apply (hmeas_pocket j)]
      have hfinJ : (ω.pts ∩ dimOnePocket (r n : ℝ) j.1).Finite :=
        (torusConfig_pts_finite ω).subset inter_subset_left
      rw [← hfinJ.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toNNReal_natCast,
        Nat.floor_natCast, Nat.cast_le]
    rw [hset]
    change (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1))
        ((fun ω ↦ ⌊(ω.toMeasure (dimOnePocket (r n : ℝ) j.1)).toNNReal⌋₊) ⁻¹' {m | k ≤ m}) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (Set.to_countable _).measurableSet,
      hlaw.map_eq]
  set p_blk : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(3 / 5 : ℝ) * Λ)) *
      poissonMeasure μ_J {m : ℕ | k ≤ m}
  have hP_A (j : Fin M) : P (A j) = p_blk := by
    rw [hA_eq j]
    let S : Finset (Fin M × Bool) := {(j, false), (j, true)}
    let sets : Fin M × Bool → Set ℝ≥0∞ := fun idx ↦ if idx.2 then Set.Ici (k : ℝ≥0∞) else {0}
    have hsets : ∀ idx ∈ S, MeasurableSet (sets idx) := fun idx _ ↦ by
      cases h : idx.2 <;> simp [sets, h, measurableSet_Ici]
    have hmul := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) S hsets
    have hne_pair : (j, false) ≠ (j, true) := by simp
    have hlhs :
        (⋂ idx ∈ S, (fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B idx)) ⁻¹' sets idx) =
        ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, false))) ⁻¹' {0}) ∩
        ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j, true))) ⁻¹'
          Set.Ici (k : ℝ≥0∞)) := by
      ext ω; simp [S, sets]
    rw [hlhs, Finset.prod_pair hne_pair] at hmul
    simp only [sets, Bool.false_eq_true, ↓reduceIte] at hmul
    change P _ = P _ * P _ at hmul
    rw [hmul, hP_gap j, hP_pocket j]
  have hP_inter (j₁ j₂ : Fin M) (hne : j₁ ≠ j₂) : P (A j₁ ∩ A j₂) = p_blk * p_blk := by
    rw [hA_eq j₁, hA_eq j₂]
    let S : Finset (Fin M × Bool) := {(j₁, false), (j₁, true), (j₂, false), (j₂, true)}
    let sets : Fin M × Bool → Set ℝ≥0∞ := fun idx ↦ if idx.2 then Set.Ici (k : ℝ≥0∞) else {0}
    have hsets : ∀ idx ∈ S, MeasurableSet (sets idx) := fun idx _ ↦ by
      cases h : idx.2 <;> simp [sets, h, measurableSet_Ici]
    have hmul := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) S hsets
    have hlhs :
        (⋂ idx ∈ S, (fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B idx)) ⁻¹' sets idx) =
        (((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j₁, false))) ⁻¹' {0}) ∩
          ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j₁, true))) ⁻¹'
            Set.Ici (k : ℝ≥0∞))) ∩
        (((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j₂, false))) ⁻¹' {0}) ∩
          ((fun ω : PointConfig (FlatTorus 1) ↦ ω.toMeasure (B (j₂, true))) ⁻¹'
            Set.Ici (k : ℝ≥0∞))) := by
      ext ω
      simp only [S, sets, mem_iInter, Finset.mem_insert, Finset.mem_singleton, mem_inter_iff,
        mem_preimage]
      constructor
      · intro h
        exact ⟨⟨h (j₁, false) (Or.inl rfl), h (j₁, true) (Or.inr (Or.inl rfl))⟩,
          ⟨h (j₂, false) (Or.inr (Or.inr (Or.inl rfl))),
           h (j₂, true) (Or.inr (Or.inr (Or.inr rfl)))⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ idx (rfl | rfl | rfl | rfl)
        · exact h1
        · exact h2
        · exact h3
        · exact h4
    have h1 : (j₁, false) ∉ ({(j₁, true), (j₂, false), (j₂, true)} : Finset (Fin M × Bool)) := by
      simp [hne]
    have h2 : (j₁, true) ∉ ({(j₂, false), (j₂, true)} : Finset (Fin M × Bool)) := by simp [hne]
    have h3 : (j₂, false) ≠ (j₂, true) := by simp
    rw [hlhs, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_pair h3] at hmul
    simp only [sets, Bool.false_eq_true, ↓reduceIte] at hmul
    change P _ = P _ * (P _ * (P _ * P _)) at hmul
    rw [hmul, hP_gap j₁, hP_pocket j₁, hP_gap j₂, hP_pocket j₂]
    dsimp only [p_blk]; ring
  let N_good : PointConfig (FlatTorus 1) → ℕ :=
    fun ω ↦ ∑ j : Fin M, (A j).indicator (fun _ ↦ (1 : ℕ)) ω
  have hN_meas : Measurable N_good :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hA_meas j)
  have hE1 : ∫⁻ ω, (N_good ω : ℝ≥0∞) ∂P = (M : ℝ≥0∞) * p_blk := by
    have hcast : (fun ω ↦ (N_good ω : ℝ≥0∞)) =
        fun ω ↦ ∑ j : Fin M, (A j).indicator (1 : PointConfig (FlatTorus 1) → ℝ≥0∞) ω := by
      funext ω; simp only [N_good, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hω : ω ∈ A j <;> simp [hω]
    rw [hcast, lintegral_finset_sum_d1 _ fun j _ ↦ measurable_one.indicator (hA_meas j)]
    simp_rw [lintegral_indicator_one (hA_meas _), hP_A, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hE2 : ∫⁻ ω, ((N_good ω * (N_good ω - 1) : ℕ) : ℝ≥0∞) ∂P =
      ((M * (M - 1) : ℕ) : ℝ≥0∞) * (p_blk * p_blk) := by
    have hcast : (fun ω ↦ ((N_good ω * (N_good ω - 1) : ℕ) : ℝ≥0∞)) =
        fun ω ↦ ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag,
          (A p.1 ∩ A p.2).indicator (1 : PointConfig (FlatTorus 1) → ℝ≥0∞) ω := by
      funext ω
      classical
      let T : Finset (Fin M) := Finset.univ.filter fun j ↦ ω ∈ A j
      have hN_eq : N_good ω = T.card := by
        simp [N_good, T, Finset.sum_indicator_eq_sum_filter]
      have hsum_eq : ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag,
          (A p.1 ∩ A p.2).indicator (1 : PointConfig (FlatTorus 1) → ℝ≥0∞) ω =
            (T.offDiag.card : ℝ≥0∞) := by
        have hfilt : T.offDiag = (Finset.univ : Finset (Fin M)).offDiag.filter
            fun p ↦ ω ∈ A p.1 ∩ A p.2 := by
          ext ⟨j₁, j₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ,
            true_and, mem_inter_iff, T]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : ω ∈ A p.1 ∩ A p.2 <;> simp [hp]
      rw [hN_eq, hsum_eq, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [hcast, lintegral_finset_sum_d1 _ fun p _ ↦
      measurable_one.indicator ((hA_meas p.1).inter (hA_meas p.2))]
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin M)).offDiag,
        ∫⁻ ω, (A p.1 ∩ A p.2).indicator (1 : PointConfig (FlatTorus 1) → ℝ≥0∞) ω ∂P =
          p_blk * p_blk := fun p hp ↦ by
      rw [lintegral_indicator_one ((hA_meas p.1).inter (hA_meas p.2)),
        hP_inter p.1 p.2 (Finset.mem_offDiag.mp hp).2.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_sub_left_distrib, mul_one]
  have hp_ne_top : p_blk ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h1_top : ∫⁻ ω, (N_good ω : ℝ≥0∞) ∂P ≠ ⊤ := by
    rw [hE1]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hp_ne_top
  have h2_top : ∫⁻ ω, ((N_good ω * (N_good ω - 1) : ℕ) : ℝ≥0∞) ∂P ≠ ⊤ := by
    rw [hE2]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hp_ne_top hp_ne_top)
  set m₁ : ℝ := (∫⁻ ω, (N_good ω : ℝ≥0∞) ∂P).toReal
  set m₂ : ℝ := (∫⁻ ω, ((N_good ω * (N_good ω - 1) : ℕ) : ℝ≥0∞) ∂P).toReal
  have hm₁_eq : m₁ = (M : ℝ) * p_blk.toReal := by
    dsimp only [m₁]; rw [hE1, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hm₂_le : m₂ ≤ m₁ ^ 2 := by
    dsimp only [m₂]
    rw [hE2, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, hm₁_eq, mul_pow,
      sq (M : ℝ), sq p_blk.toReal]
    have hM_le_sq : ((M * (M - 1) : ℕ) : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
      have : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hM_le_sq
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hp_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ)) ≤ p_blk.toReal := by
    dsimp only [p_blk]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hμ_ge : M₀ ≤ (μ_J : ℝ) := by
      rw [hμ_J_coe]
      have h5 : 5 * M₀ ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog_big
      linarith only [h5, hΛ_ge]
    have hpois : (1 / 2 : ℝ) ≤ (poissonMeasure μ_J).real {m : ℕ | k ≤ m} := hpois_half μ_J hμ_ge
    have hexp_ge : (n : ℝ) ^ (-(7 / 10 : ℝ)) ≤ Real.exp (-(3 / 5 : ℝ) * Λ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hΛ_le])
    calc (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ))
        = (n : ℝ) ^ (-(7 / 10 : ℝ)) * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ Real.exp (-(3 / 5 : ℝ) * Λ) * (poissonMeasure μ_J).real {m : ℕ | k ≤ m} :=
          mul_le_mul hexp_ge hpois (by norm_num) (Real.exp_pos _).le
  have hm₁_ge : (n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ)) ≤ m₁ := by
    have hM_lb : (n : ℝ) / (3 * Real.log (n : ℝ)) ≤ (M : ℝ) := by
      have h1 : (n : ℝ) / (2 * Λ) = 1 / (4 * (r n : ℝ)) := by
        dsimp only [Λ]; field_simp [hn_pos.ne', hr_pos.ne']; ring
      have h2 : (n : ℝ) / (3 * Real.log (n : ℝ)) ≤ (n : ℝ) / (2 * Λ) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith only [hΛ_le, hlog_pos])
      linarith only [h1 ▸ h2, hM_ge]
    have hprod_eq :
        ((n : ℝ) / (3 * Real.log (n : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ))) =
        (n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ)) := by
      have hn_pow : (n : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ)) = (n : ℝ) ^ (3 / 10 : ℝ) := by
        conv_lhs => left; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      calc ((n : ℝ) / (3 * Real.log (n : ℝ))) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ)))
          = ((n : ℝ) * (n : ℝ) ^ (-(7 / 10 : ℝ))) / (6 * Real.log (n : ℝ)) := by ring
        _ = (n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ)) := by rw [hn_pow]
    rw [hm₁_eq, ← hprod_eq]
    exact mul_le_mul hM_lb hp_ge (by positivity) (Nat.cast_nonneg M)
  have hm₁_ge2 : 2 ≤ m₁ := by
    have h1 : 2 ≤ (n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right htail2
        (Real.rpow_pos_of_pos hn_pos (3 / 10 : ℝ)).le
      have hcancel : (n : ℝ) ^ (-(3 / 10 : ℝ)) * (n : ℝ) ^ (3 / 10 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsimp :
          24 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ))) * (n : ℝ) ^ (3 / 10 : ℝ) =
          24 * Real.log (n : ℝ) := by
        calc 24 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ))) * (n : ℝ) ^ (3 / 10 : ℝ)
            = 24 * Real.log (n : ℝ) *
                ((n : ℝ) ^ (-(3 / 10 : ℝ)) * (n : ℝ) ^ (3 / 10 : ℝ)) := by ring
          _ = 24 * Real.log (n : ℝ) := by rw [hcancel, mul_one]
      linarith only [hmul, hsimp]
    exact h1.trans hm₁_ge
  have hsub : {ω : PointConfig (FlatTorus 1) |
      ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected} ⊆
      {ω : PointConfig (FlatTorus 1) | (N_good ω : ℝ) ≤ 1} := by
    intro ω hconn
    by_contra hgt
    have h2 : 2 ≤ N_good ω := by
      have h1 : (1 : ℝ) < (N_good ω : ℝ) := not_le.mp hgt
      have h1' : 1 < N_good ω := by exact_mod_cast h1
      exact Nat.succ_le_of_lt h1'
    classical
    let T : Finset (Fin M) := Finset.univ.filter fun j ↦ ω ∈ A j
    have hTcard : 2 ≤ T.card := by
      have hNT : N_good ω = T.card := by
        simp [N_good, T, Finset.sum_indicator_eq_sum_filter]
      exact hNT ▸ h2
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hTcard)
    have hA₁ := (Finset.mem_filter.mp hj₁).2
    have hA₂ := (Finset.mem_filter.mp hj₂).2
    exact not_kClusterSubgraph_connected_of_two_good_blocks hr_pos hk hM_le hne
      hA₁.1 hA₁.2 hA₂.1 hA₂.2 hconn
  have hcheb := probReal_nat_le_of_factorial_second_moment hN_meas h1_top h2_top
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hm₁_ge2)
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hm₁_ge2
  have hdenom : (m₁ / 2) ^ 2 ≤ (m₁ - 1) ^ 2 := by nlinarith only [hm₁_ge2]
  have hinv_eq : 4 / ((n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ))) =
      24 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ))) := by
    rw [Real.rpow_neg hn_pos.le, div_div_eq_mul_div, div_eq_mul_inv]
    ring
  calc P.real {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected}
      ≤ P.real {ω | (N_good ω : ℝ) ≤ 1} := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (m₂ - m₁ ^ 2 + m₁) / (m₁ - 1) ^ 2 := hcheb
    _ ≤ m₁ / (m₁ - 1) ^ 2 := by gcongr; linarith only [hm₂_le]
    _ ≤ m₁ / (m₁ / 2) ^ 2 := div_le_div_of_nonneg_left hm₁_pos.le (by positivity) hdenom
    _ = 4 / m₁ := by field_simp [hm₁_pos.ne']; ring
    _ ≤ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) / (6 * Real.log (n : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm₁_ge
    _ = 24 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ))) := hinv_eq

/-- **Disproof of Conjecture 6.4 in dimension $d = 1$**: for every $k \ge 1$,
`ProbabilityTheory.TorusGeometricKClusterConjecture 1 k` is false. -/
theorem not_torusGeometricKClusterConjecture_one (k : ℕ) (hk : 1 ≤ k) :
    ¬ TorusGeometricKClusterConjecture 1 k := by
  intro hconj
  let w : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (Real.log (n : ℝ)))
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_d1
  have hw_top : Tendsto w atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    exact (h1.comp hll_top).congr fun n ↦ (Real.sqrt_eq_rpow _).symm
  have hw_o_ll : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hw_top.inv_tendsto_atTop
    · filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
      exact div_nonneg (Real.sqrt_nonneg _) hll.le
    · filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
      have hsq : w n * w n = Real.log (Real.log (n : ℝ)) := Real.mul_self_sqrt hll.le
      have hpos : 0 < w n := Real.sqrt_pos.mpr hll
      refine le_of_eq ?_
      conv_lhs => rhs; rw [← hsq]
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div]; rfl
  have hw_o_log : Tendsto (fun n : ℕ ↦ w n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (w n / Real.log (Real.log (n : ℝ))) *
          (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 (0 * 0)) :=
      hw_o_ll.mul tendsto_log_log_div_log_geom
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
    field_simp [hll.ne']
  let r : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ((Real.log (n : ℝ) + w n) / (2 * (n : ℝ)))
  have hr2 : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * (r n : ℝ) = Real.log (n : ℝ) + w n := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_log_nat_atTop_d1.eventually (eventually_ge_atTop (0 : ℝ))] with n hn1 hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnn : 0 ≤ (Real.log (n : ℝ) + w n) / (2 * (n : ℝ)) :=
      div_nonneg (add_nonneg hlog (Real.sqrt_nonneg _)) (by positivity)
    dsimp only [r]
    rw [Real.coe_toNNReal _ hnn]
    field_simp [hn_pos.ne']
  have hr_conj : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume 1 * (r n : ℝ) ^ 1 =
        Real.log (n : ℝ) - (((1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) + w n := by
    filter_upwards [hr2] with n hrn
    rw [unitBallVolume_one, pow_one, Nat.cast_one]
    linarith
  rw [torusGeometricKClusterConjecture_def] at hconj
  have h1 := hconj hw_top hw_o_ll hr_conj
  have h0 := tendsto_torus_dimOne_kCluster_connected_zero hk hw_o_log hr2
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
  norm_num at h01

/-- **Dimension-one disproof of Theorem 6.1 (`thm:rg_conn`)**: for `d = 1`, any $w(n) = o(\log n)$,
and eventually $2 n r_n = \log n + w(n)$, $\mathbb{P}(G(n, r_n) \text{ is connected}) \to 0$. -/
theorem tendsto_torus_dimOne_connected_zero
    {w : ℕ → ℝ} (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (n : ℝ)) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * (r n : ℝ) = Real.log (n : ℝ) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1)).real
        {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
      atTop (𝓝 0) := by
  have h0 := tendsto_torus_dimOne_kCluster_connected_zero (k := 1) le_rfl hw_o hr
  refine h0.congr fun n ↦ ?_
  congr 1; ext ω
  have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  exact SimpleGraph.kClusterSubgraph_one_connected_iff (gilbertConfigGraph (r n : ℝ) ω)

/-- Explicit counterexample to the literal $d = 1$ case of Theorem 6.1 (`thm:rg_conn`) for
$G(n, r)$: there exist $w(n) \to \infty$ and $r_n$ with eventually $n \omega_1 r_n = \log n + w(n)$
such that $\mathbb{P}(G(n, r_n) \text{ is connected}) \to 0$ (hence not converging to `1`). -/
theorem exists_torus_dimOne_rg_conn_counterexample :
    ∃ (w : ℕ → ℝ) (r : ℕ → ℝ≥0),
      Tendsto w atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) * unitBallVolume 1 * (r n : ℝ) ^ 1 = Real.log (n : ℝ) + w n) ∧
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1)).real
          {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure 1)).real
          {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
        atTop (𝓝 1) := by
  let w : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (Real.log (n : ℝ)))
  let r : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ((Real.log (n : ℝ) + w n) / (2 * (n : ℝ)))
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_d1
  have hw_top : Tendsto w atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    exact (h1.comp hll_top).congr fun n ↦ (Real.sqrt_eq_rpow _).symm
  have hw_o_ll : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hw_top.inv_tendsto_atTop
    · filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
      exact div_nonneg (Real.sqrt_nonneg _) hll.le
    · filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
      have hsq : w n * w n = Real.log (Real.log (n : ℝ)) := Real.mul_self_sqrt hll.le
      have hpos : 0 < w n := Real.sqrt_pos.mpr hll
      refine le_of_eq ?_
      conv_lhs => rhs; rw [← hsq]
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div]; rfl
  have hw_o_log : Tendsto (fun n : ℕ ↦ w n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (w n / Real.log (Real.log (n : ℝ))) *
          (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 (0 * 0)) :=
      hw_o_ll.mul tendsto_log_log_div_log_geom
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
    field_simp [hll.ne']
  have hr2 : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * (r n : ℝ) = Real.log (n : ℝ) + w n := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_log_nat_atTop_d1.eventually (eventually_ge_atTop (0 : ℝ))] with n hn1 hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnn : 0 ≤ (Real.log (n : ℝ) + w n) / (2 * (n : ℝ)) :=
      div_nonneg (add_nonneg hlog (Real.sqrt_nonneg _)) (by positivity)
    dsimp only [r]
    rw [Real.coe_toNNReal _ hnn]
    field_simp [hn_pos.ne']
  have hr1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume 1 * (r n : ℝ) ^ 1 = Real.log (n : ℝ) + w n := by
    filter_upwards [hr2] with n hrn
    rw [unitBallVolume_one, pow_one]; linarith
  have h0 := tendsto_torus_dimOne_connected_zero hw_o_log hr2
  refine ⟨w, r, hw_top, hr1, h0, fun h1 ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

end DimOneProbabilistic

end Papers.arxiv_2310_00350
