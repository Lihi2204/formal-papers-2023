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

public import Papers.arxiv_2310_00350.TorusGeometry
public import Papers.arxiv_2310_00350.GeometricConnectivity.ComponentMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform Flat-Torus Connectivity at Logarithmic Scaling via Grid Tiling

Establishes a uniform-in-dimension ($d \ge 1$) connectivity upper bound for the Poisson random
geometric graph `gilbertConfigGraph R_n ω` on `Dynamics.FlatTorus d` at logarithmic radius
$R_n = (C_d \log n / n)^{1/d}$ with $C_d = 2 (4 \sqrt{d})^d$ (`main.tex` Appendix B, line 677).

By partitioning $(0, 1]^d$ into $M^d$ half-open grid cubes of side $1 / M$, whenever every torus
grid cube contains a Poisson point and $2 \sqrt{d} / M \le R$, any two points in identical or
grid-adjacent cubes lie within distance $R$, forcing `gilbertConfigGraph R ω` to be connected.
A union bound over the $M^d$ empty-cube void probabilities then gives
$\mathbb{P}(G(n, R_n) \text{ connected}) \to 1$ uniformly for all $d \ge 1$.

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_prob_torusGraph_connected_log`:
  uniform connectivity bound $\mathbb{P}((gilbertConfigGraph R_n ω).Connected) \to 1$ for all
  $d \ge 1$.

## Source correspondence

- `main.tex` Appendix B (line 677): connectivity of $G(n, R_n)$ when $\Lambda = n R_n^d = C \log n$
  for all $d \ge 1$, supplying the death-time upper bound for Theorem 6.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

section DeathUpperBound

/-- Half-open Euclidean grid cube `∏_i (q_i / M, (q_i + 1) / M]` inside `(0, 1]^d`. -/
private def gridCube (d M : ℕ) (q : Fin d → Fin M) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, ((q i : ℝ) / (M : ℝ)) < x.ofLp i ∧ x.ofLp i ≤ (((q i : ℝ) + 1) / (M : ℝ))}

/-- Projected flat-torus grid cube `flatTorusQuotient d '' gridCube d M q`. -/
private noncomputable def torusGridCube (d M : ℕ) (q : Fin d → Fin M) : Set (FlatTorus d) :=
  flatTorusQuotient d '' gridCube d M q

private lemma measurableSet_gridCube (d M : ℕ) (q : Fin d → Fin M) :
    MeasurableSet (gridCube d M q) := by
  have heq : gridCube d M q = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Ioc ((q i : ℝ) / (M : ℝ)) (((q i : ℝ) + 1) / (M : ℝ))) := by
    ext x; simp [gridCube]
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

private lemma measurableSet_torusGridCube (d M : ℕ) (q : Fin d → Fin M) :
    MeasurableSet (torusGridCube d M q) :=
  measurableSet_image_flatTorusQuotient (measurableSet_gridCube d M q)

private lemma injOn_flatTorusQuotient_unitHalfOpen (d : ℕ) :
    Set.InjOn (flatTorusQuotient d)
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < x.ofLp i ∧ x.ofLp i ≤ 1} := by
  intro x hx y hy hxy
  have h0 : flatTorusQuotient d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [flatTorusQuotient_def] at h0
  have hmem : x - y ∈ intLatticeSubgroup d := (QuotientAddGroup.eq_zero_iff (x - y)).mp h0
  rcases mem_intLatticeSubgroup_iff.mp hmem with ⟨m, hm⟩
  ext i
  have hxi := hx i
  have hyi := hy i
  have hm_i : x.ofLp i - y.ofLp i = (m i : ℝ) := by
    simpa [intCastVec_ofLp_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hm.symm
  have h1 : m i < 1 := by exact_mod_cast (show (m i : ℝ) < 1 by linarith)
  have h2 : -1 < m i := by exact_mod_cast (show (-1 : ℝ) < (m i : ℝ) by linarith)
  have hm0 : m i = 0 := by omega
  rw [hm0, Int.cast_zero] at hm_i
  linarith

private lemma flatTorusHaarMeasure_torusGridCube {d M : ℕ} (hM : 1 ≤ M) (q : Fin d → Fin M) :
    flatTorusHaarMeasure d (torusGridCube d M q) = ENNReal.ofReal ((1 / (M : ℝ)) ^ d) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsub : gridCube d M q ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < x.ofLp i ∧ x.ofLp i ≤ 1} := by
    intro x hx i
    have hqi := hx i
    have hq_nonneg : (0 : ℝ) ≤ (q i : ℝ) / (M : ℝ) := by positivity
    have hq_le : ((q i : ℝ) + 1) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast Nat.succ_le_of_lt (q i).isLt
    exact ⟨lt_of_le_of_lt hq_nonneg hqi.1, hqi.2.trans hq_le⟩
  rw [torusGridCube, flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn
    (measurableSet_gridCube d M q) ((injOn_flatTorusQuotient_unitHalfOpen d).mono hsub)]
  let S : Set (Fin d → ℝ) :=
    Set.univ.pi fun i : Fin d ↦ Set.Ioc ((q i : ℝ) / (M : ℝ)) (((q i : ℝ) + 1) / (M : ℝ))
  have hpre :
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (gridCube d M q) = S := by
    ext x; simp [gridCube, S]
  have hvol := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_gridCube d M q).nullMeasurableSet
  rw [← hvol, hpre]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) S = _
  dsimp only [S]
  rw [Measure.pi_pi]
  have hfac (i : Fin d) :
      volume (Set.Ioc ((q i : ℝ) / (M : ℝ)) (((q i : ℝ) + 1) / (M : ℝ))) =
        ENNReal.ofReal (1 / (M : ℝ)) := by
    rw [Real.volume_Ioc]
    congr 1
    field_simp [hM_pos.ne']
    ring
  simp_rw [hfac]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity)]

private lemma mem_iUnion_torusGridCube {d M : ℕ} (hM : 1 ≤ M) (y : FlatTorus d) :
    ∃ q : Fin d → Fin M, y ∈ torusGridCube d M q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨x, rfl⟩ := flatTorusQuotient_surjective d y
  let k : Fin d → ℤ := fun i ↦ ⌈x.ofLp i⌉ - 1
  let z : EuclideanSpace ℝ (Fin d) := x - intCastVec d k
  have hz_q : flatTorusQuotient d z = flatTorusQuotient d x := by
    have hk0 : flatTorusQuotient d (intCastVec d k) = 0 := by
      rw [flatTorusQuotient_def]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (mem_intLatticeSubgroup_iff.mpr ⟨k, rfl⟩)
    rw [map_sub, hk0, sub_zero]
  have hz_mem (i : Fin d) : 0 < z.ofLp i ∧ z.ofLp i ≤ 1 := by
    have hcoord : z.ofLp i = x.ofLp i - ((⌈x.ofLp i⌉ : ℝ) - 1) := by
      simp [z, k, intCastVec_ofLp_apply]
    rw [hcoord]
    exact ⟨by linarith [Int.ceil_lt_add_one (x.ofLp i)], by linarith [Int.le_ceil (x.ofLp i)]⟩
  have hq_lt (i : Fin d) : Nat.ceil ((M : ℝ) * z.ofLp i) - 1 < M := by
    have hpos : 1 ≤ Nat.ceil ((M : ℝ) * z.ofLp i) :=
      Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hM_pos (hz_mem i).1))
    have hle : Nat.ceil ((M : ℝ) * z.ofLp i) ≤ M :=
      Nat.ceil_le.mpr (by nlinarith [(hz_mem i).2])
    omega
  refine ⟨fun i ↦ ⟨Nat.ceil ((M : ℝ) * z.ofLp i) - 1, hq_lt i⟩, z, fun i ↦ ?_, hz_q⟩
  have hpos : 1 ≤ Nat.ceil ((M : ℝ) * z.ofLp i) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hM_pos (hz_mem i).1))
  constructor
  · rw [div_lt_iff₀ hM_pos, mul_comm]
    exact Nat.lt_ceil.mp (by omega : Nat.ceil ((M : ℝ) * z.ofLp i) - 1 <
      Nat.ceil ((M : ℝ) * z.ofLp i))
  · rw [le_div_iff₀ hM_pos, mul_comm]
    have hcast : (((Nat.ceil ((M : ℝ) * z.ofLp i) - 1 : ℕ) : ℝ) + 1) =
        (Nat.ceil ((M : ℝ) * z.ofLp i) : ℝ) := by
      have : Nat.ceil ((M : ℝ) * z.ofLp i) - 1 + 1 = Nat.ceil ((M : ℝ) * z.ofLp i) := by omega
      exact_mod_cast this
    rw [hcast]
    exact Nat.le_ceil _

private lemma dist_le_of_mem_torusGridCube_adj {d M : ℕ} (hM : 1 ≤ M)
    {q₁ q₂ : Fin d → Fin M} (hadj : ∀ i : Fin d, |(q₁ i : ℤ) - (q₂ i : ℤ)| ≤ 1)
    {u v : FlatTorus d} (hu : u ∈ torusGridCube d M q₁) (hv : v ∈ torusGridCube d M q₂) :
    dist u v ≤ 2 * Real.sqrt (d : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  have hcoord (i : Fin d) : |x.ofLp i - y.ofLp i| ≤ 2 / (M : ℝ) := by
    have hxi := hx i
    have hyi := hy i
    have hab : |(q₁ i : ℝ) - (q₂ i : ℝ)| ≤ 1 := by exact_mod_cast hadj i
    rcases abs_le.mp hab with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor
    · have h1 : -(2 / (M : ℝ)) ≤ ((q₁ i : ℝ) - (q₂ i : ℝ) - 1) / (M : ℝ) := by
        rw [← neg_div, div_le_div_iff_of_pos_right hM_pos]; linarith
      have h2 : ((q₁ i : ℝ) - (q₂ i : ℝ) - 1) / (M : ℝ) ≤ x.ofLp i - y.ofLp i := by
        have := sub_le_sub hxi.1.le hyi.2
        have hrew : (q₁ i : ℝ) / (M : ℝ) - ((q₂ i : ℝ) + 1) / (M : ℝ) =
            ((q₁ i : ℝ) - (q₂ i : ℝ) - 1) / (M : ℝ) := by ring
        linarith
      linarith
    · have h1 : ((q₁ i : ℝ) - (q₂ i : ℝ) + 1) / (M : ℝ) ≤ 2 / (M : ℝ) := by
        rw [div_le_div_iff_of_pos_right hM_pos]; linarith
      have h2 : x.ofLp i - y.ofLp i ≤ ((q₁ i : ℝ) - (q₂ i : ℝ) + 1) / (M : ℝ) := by
        have := sub_le_sub hxi.2 hyi.1.le
        have hrew : ((q₁ i : ℝ) + 1) / (M : ℝ) - (q₂ i : ℝ) / (M : ℝ) =
            ((q₁ i : ℝ) - (q₂ i : ℝ) + 1) / (M : ℝ) := by ring
        linarith
      linarith
  have hnorm : ‖x - y‖ ≤ 2 * Real.sqrt (d : ℝ) / (M : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖(x - y).ofLp i‖ ^ 2 ≤ (d : ℝ) * (2 / (M : ℝ)) ^ 2 := by
      calc ∑ i : Fin d, ‖(x - y).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (2 / (M : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h := hcoord i
            rw [Real.norm_eq_abs, PiLp.sub_apply]
            exact sq_le_sq' (by linarith [abs_nonneg (x.ofLp i - y.ofLp i)]) h
        _ = (d : ℝ) * (2 / (M : ℝ)) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ‖(x - y).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * (2 / (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * (2 / (M : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      _ = 2 * Real.sqrt (d : ℝ) / (M : ℝ) := by ring
  exact (dist_flatTorusQuotient_le d x y).trans (by rwa [dist_eq_norm])

/-- If every torus grid cube `torusGridCube d M q` contains a point of `ω.pts` and
`2 * √d / M ≤ R`, then `gilbertConfigGraph R ω` is connected. -/
private lemma connected_gilbertConfigGraph_of_forall_torusGridCube_nonempty {d M : ℕ}
    (hM : 1 ≤ M) {R : ℝ} (hMR : 2 * Real.sqrt (d : ℝ) / (M : ℝ) ≤ R)
    {ω : PointConfig (FlatTorus d)}
    (hnonempty : ∀ q : Fin d → Fin M, (ω.pts ∩ torusGridCube d M q).Nonempty) :
    (gilbertConfigGraph R ω).Connected := by
  have h0_ne : (ω.pts ∩ torusGridCube d M (fun _ ↦ ⟨0, hM⟩)).Nonempty := hnonempty _
  obtain ⟨x₀, hx₀⟩ := h0_ne
  have : Nonempty ω.pts := ⟨⟨x₀, hx₀.1⟩⟩
  have hreach_step : ∀ {q₁ q₂ : Fin d → Fin M},
      (∀ i : Fin d, |(q₁ i : ℤ) - (q₂ i : ℤ)| ≤ 1) →
      ∀ (u v : ω.pts), u.1 ∈ torusGridCube d M q₁ → v.1 ∈ torusGridCube d M q₂ →
      (gilbertConfigGraph R ω).Reachable u v := by
    intro q₁ q₂ hadj u v hu hv
    by_cases huv : u = v
    · rw [huv]
    · refine SimpleGraph.Adj.reachable ((gilbertConfigGraph_adj_iff R ω u v).mpr ⟨huv, ?_⟩)
      exact (dist_le_of_mem_torusGridCube_adj hM hadj hu hv).trans hMR
  have hreach_grid : ∀ (n : ℕ) (q₁ q₂ : Fin d → Fin M),
      (∑ i : Fin d, Int.natAbs ((q₁ i : ℤ) - (q₂ i : ℤ))) = n →
      ∀ (u v : ω.pts), u.1 ∈ torusGridCube d M q₁ → v.1 ∈ torusGridCube d M q₂ →
      (gilbertConfigGraph R ω).Reachable u v := by
    intro n
    induction n with
    | zero =>
      intro q₁ q₂ hsum u v hu hv
      have hq : q₁ = q₂ := by
        ext i
        have hi := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        have h0 : (q₁ i : ℤ) - (q₂ i : ℤ) = 0 := Int.natAbs_eq_zero.mp hi
        omega
      subst hq
      exact hreach_step (fun i ↦ by simp) u v hu hv
    | succ m ih =>
      intro q₁ q₂ hsum u v hu hv
      have hex : ∃ i₀ : Fin d, q₁ i₀ ≠ q₂ i₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin d, Int.natAbs ((q₁ i : ℤ) - (q₂ i : ℤ)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      classical
      let nextVal : Fin M :=
        if hlt : (q₁ i₀ : ℕ) < (q₂ i₀ : ℕ) then ⟨(q₁ i₀ : ℕ) + 1, by omega⟩
        else ⟨(q₁ i₀ : ℕ) - 1, by omega⟩
      let q' : Fin d → Fin M := Function.update q₁ i₀ nextVal
      have hadj : ∀ i : Fin d, |(q₁ i : ℤ) - (q' i : ℤ)| ≤ 1 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [q', Function.update_self, nextVal]
          split_ifs with hlt
          · norm_num
          · have hgt : (q₂ i : ℕ) < (q₁ i : ℕ) := by
              have hne : (q₁ i : ℕ) ≠ (q₂ i : ℕ) := fun h ↦ hi₀ (Fin.ext h)
              omega
            have hcast : (((q₁ i : ℕ) - 1 : ℕ) : ℤ) = (q₁ i : ℤ) - 1 := by omega
            simp only [hcast]
            norm_num
        · simp [q', Function.update_of_ne hi]
      have hdrop : Int.natAbs ((q' i₀ : ℤ) - (q₂ i₀ : ℤ)) + 1 =
          Int.natAbs ((q₁ i₀ : ℤ) - (q₂ i₀ : ℤ)) := by
        simp only [q', Function.update_self, nextVal]
        have hne : (q₁ i₀ : ℕ) ≠ (q₂ i₀ : ℕ) := fun h ↦ hi₀ (Fin.ext h)
        split_ifs with hlt
        · simp only [Nat.cast_add, Nat.cast_one]; omega
        · have hgt : (q₂ i₀ : ℕ) < (q₁ i₀ : ℕ) := by omega
          have hcast : (((q₁ i₀ : ℕ) - 1 : ℕ) : ℤ) = (q₁ i₀ : ℤ) - 1 := by omega
          rw [hcast]; omega
      have hsum' : ∑ i : Fin d, Int.natAbs ((q' i : ℤ) - (q₂ i : ℤ)) = m := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun i : Fin d ↦ Int.natAbs ((q' i : ℤ) - (q₂ i : ℤ))) (Finset.mem_univ i₀)
        have hadd1 := Finset.add_sum_erase Finset.univ
          (fun i : Fin d ↦ Int.natAbs ((q₁ i : ℤ) - (q₂ i : ℤ))) (Finset.mem_univ i₀)
        have herase : ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((q' i : ℤ) - (q₂ i : ℤ)) =
            ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((q₁ i : ℤ) - (q₂ i : ℤ)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [q', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        omega
      obtain ⟨w, hw⟩ := hnonempty q'
      exact (hreach_step hadj u ⟨w, hw.1⟩ hu hw.2).trans (ih q' q₂ hsum' ⟨w, hw.1⟩ v hw.2 hv)
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := mem_iUnion_torusGridCube hM u.1
  obtain ⟨q₂, hq₂⟩ := mem_iUnion_torusGridCube hM v.1
  exact hreach_grid _ q₁ q₂ rfl u v hq₁ hq₂

/-- Grid-tiling union bound for non-connectivity of `gilbertConfigGraph R ω` on `FlatTorus d`. -/
private lemma prob_not_connected_torusGraph_le_grid {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {R : ℝ}
    (hMR : 2 * Real.sqrt (d : ℝ) / (M : ℝ) ≤ R) (n : ℝ≥0) :
    poissonConfigMeasure n (flatTorusHaarMeasure d)
        {ω : PointConfig (FlatTorus d) | ¬ (gilbertConfigGraph R ω).Connected} ≤
      (M : ℝ≥0∞) ^ d * ENNReal.expNeg ((n : ℝ≥0∞) * ENNReal.ofReal ((1 / (M : ℝ)) ^ d)) := by
  have : NeZero d := ⟨by omega⟩
  have hsub : {ω : PointConfig (FlatTorus d) | ¬ (gilbertConfigGraph R ω).Connected} ⊆
      ⋃ q : Fin d → Fin M, {ω : PointConfig (FlatTorus d) |
        ω.pts ∩ torusGridCube d M q = ∅} := by
    intro ω hnot
    by_contra hall
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hall
    exact hnot (connected_gilbertConfigGraph_of_forall_torusGridCube_nonempty hM hMR fun q ↦
      Set.nonempty_iff_ne_empty.mpr (hall q))
  calc poissonConfigMeasure n (flatTorusHaarMeasure d)
          {ω | ¬ (gilbertConfigGraph R ω).Connected}
      ≤ poissonConfigMeasure n (flatTorusHaarMeasure d)
          (⋃ q : Fin d → Fin M, {ω | ω.pts ∩ torusGridCube d M q = ∅}) := measure_mono hsub
    _ ≤ ∑ q : Fin d → Fin M, poissonConfigMeasure n (flatTorusHaarMeasure d)
          {ω | ω.pts ∩ torusGridCube d M q = ∅} := measure_iUnion_fintype_le _ _
    _ = ∑ q : Fin d → Fin M,
          (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d (torusGridCube d M q)) : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        exact poissonConfigMeasure_inter_eq_empty n (flatTorusHaarMeasure d)
          (measurableSet_torusGridCube d M q)
    _ = ∑ _q : Fin d → Fin M,
          (ENNReal.expNeg ((n : ℝ≥0∞) * ENNReal.ofReal ((1 / (M : ℝ)) ^ d)) : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun q _ ↦ by rw [flatTorusHaarMeasure_torusGridCube hM q]
    _ = (M : ℝ≥0∞) ^ d *
          (ENNReal.expNeg ((n : ℝ≥0∞) * ENNReal.ofReal ((1 / (M : ℝ)) ^ d)) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- **Death upper bound (uniform for all $d \ge 1$)** (`main.tex:677`): with
$C_d = 2 (4 \sqrt{d})^d$ and $R_n = (C_d \log n / n)^{1/d}$, the random geometric graph
`gilbertConfigGraph R_n ω` on `FlatTorus d` is connected with probability tending to `1`. -/
theorem tendsto_prob_torusGraph_connected_log {d : ℕ} (hd : 1 ≤ d) :
    let C_d : ℝ := 2 * (4 * Real.sqrt (d : ℝ)) ^ d
    let R : ℕ → ℝ := fun n ↦ (C_d * Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (d : ℝ))
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (gilbertConfigGraph (R n) ω).Connected}) atTop (𝓝 1) := by
  intro C_d R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hCd_pos : 0 < C_d := by positivity
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_pow_log_mul_rpow_neg_geom 1 (zero_lt_one (α := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [pow_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hRd_zero : Tendsto (fun n : ℕ ↦ C_d * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := hlog_div.const_mul C_d
    rw [mul_zero] at h
    exact h.congr fun n ↦ by ring
  have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcompl_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | ¬ (gilbertConfigGraph (R n) ω).Connected}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv_zero
    filter_upwards [eventually_ge_atTop 1,
      hlog_top.eventually (eventually_ge_atTop (1 : ℝ)),
      hRd_zero.eventually (eventually_lt_nhds (show 0 < (2 * Real.sqrt (d : ℝ)) ^ d by positivity))]
      with n hn1 hlog_ge_one hRd_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hRd_pos : 0 < C_d * Real.log (n : ℝ) / (n : ℝ) := by positivity
    have hR_pos : 0 < R n := Real.rpow_pos_of_pos hRd_pos _
    have hRn_pow : (R n) ^ d = C_d * Real.log (n : ℝ) / (n : ℝ) := by
      rw [show (R n) ^ d = (R n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
      dsimp only [R]
      rw [← Real.rpow_mul hRd_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hR_le : R n ≤ 2 * Real.sqrt (d : ℝ) := by
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by omega : d ≠ 0)
      rw [hRn_pow] at this
      linarith
    have hratio_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) / R n := (one_le_div hR_pos).mpr hR_le
    let M : ℕ := Nat.ceil (2 * Real.sqrt (d : ℝ) / R n)
    have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMR : 2 * Real.sqrt (d : ℝ) / (M : ℝ) ≤ R n := by
      rw [div_le_iff₀ hM_pos]
      have h1 : 2 * Real.sqrt (d : ℝ) / R n ≤ (M : ℝ) := Nat.le_ceil _
      exact ((div_le_iff₀ hR_pos).mp h1).trans_eq (mul_comm _ _)
    have hM_le : (M : ℝ) ≤ 4 * Real.sqrt (d : ℝ) / R n := by
      have hceil : (M : ℝ) < 2 * Real.sqrt (d : ℝ) / R n + 1 := Nat.ceil_lt_add_one (by linarith)
      have hdoub : 2 * Real.sqrt (d : ℝ) / R n + 2 * Real.sqrt (d : ℝ) / R n =
          4 * Real.sqrt (d : ℝ) / R n := by ring
      linarith
    have hMd_le : (M : ℝ) ^ d ≤ (n : ℝ) / (2 * Real.log (n : ℝ)) := by
      calc (M : ℝ) ^ d
          ≤ (4 * Real.sqrt (d : ℝ) / R n) ^ d := pow_le_pow_left₀ hM_pos.le hM_le d
        _ = (4 * Real.sqrt (d : ℝ)) ^ d / (R n) ^ d := div_pow _ _ d
        _ = (4 * Real.sqrt (d : ℝ)) ^ d / (C_d * Real.log (n : ℝ) / (n : ℝ)) := by rw [hRn_pow]
        _ = (n : ℝ) / (2 * Real.log (n : ℝ)) := by
            dsimp only [C_d]; field_simp [hn_pos.ne', hlog_pos.ne', hsqd_pos.ne']
    have hMd_pos : 0 < (M : ℝ) ^ d := pow_pos hM_pos d
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * (1 / (M : ℝ)) ^ d := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hMd_pos]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (n : ℝ))).mp hMd_le
      linarith
    have hexp_le : Real.exp (-((n : ℝ) * (1 / (M : ℝ)) ^ d)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc Real.exp (-((n : ℝ) * (1 / (M : ℝ)) ^ d))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
              rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 2)]
    have hbd := prob_not_connected_torusGraph_le_grid hd hM1 hMR (n : ℝ≥0)
    have hrhs_le : (M : ℝ≥0∞) ^ d *
        (ENNReal.expNeg ((n : ℝ≥0∞) * ENNReal.ofReal ((1 / (M : ℝ)) ^ d)) : ℝ≥0∞) ≤
        ENNReal.ofReal (n : ℝ)⁻¹ := by
      rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from by simp,
        ← ENNReal.ofReal_mul hn_pos.le,
        expNeg_ofReal_eq (by positivity),
        show (M : ℝ≥0∞) ^ d = ENNReal.ofReal ((M : ℝ) ^ d) by
          rw [ENNReal.ofReal_pow hM_pos.le, ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul hMd_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMd_le_n : (M : ℝ) ^ d ≤ (n : ℝ) := hMd_le.trans (div_le_self hn_pos.le (by linarith))
      calc (M : ℝ) ^ d * Real.exp (-((n : ℝ) * (1 / (M : ℝ)) ^ d))
          ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul hMd_le_n hexp_le (Real.exp_pos _).le hn_pos.le
        _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    rw [Measure.real, ← ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd.trans hrhs_le)
  have h1 : Tendsto (fun n : ℕ ↦ 1 -
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | ¬ (gilbertConfigGraph (R n) ω).Connected}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hcompl_zero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hmeas : MeasurableSet {ω : PointConfig (FlatTorus d) |
      (gilbertConfigGraph (R n) ω).Connected} := measurable_torusGraph_connected d (R n)
  have hcompl_eq : {ω : PointConfig (FlatTorus d) | ¬ (gilbertConfigGraph (R n) ω).Connected} =
      {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph (R n) ω).Connected}ᶜ := rfl
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas]
  ring

end DeathUpperBound

end Papers.arxiv_2310_00350
