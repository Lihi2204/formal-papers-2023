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
public import Papers.arxiv_2310_00350.GeometricConnectivity.TorusPenrose

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Large-Diameter Component Exclusion and Supercritical Connectivity on $\mathbb{T}^d$ ($d \ge 2$)

This module completes **Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ 1-branch** (`main.tex:479–485`) for
all dimensions $d \ge 2$ and arbitrary diverging functions $w(n) \to \infty$:
whenever $n \omega_d r_n^d = \log n + w(n)$ eventually,
$$\lim_{n \to \infty} \mathbb{P}(G(n, r_n) \text{ is connected}) = 1.$$

## Proof overview

1. **Torus grid partition (`Fin d → ZMod M`)**: partition $\mathbb{T}^d$ into $M^d$ disjoint
   half-open cubes of side $1 / M$, where $M_n = \lceil 2 \sqrt{d} / r_n \rceil$. Cells differing by
   at most $1$ in every cyclic coordinate lie within torus distance $2 \sqrt{d} / M \le r$, while
   any two points within distance $r$ have cells differing by at most $J = \lceil 3 \sqrt{d} \rceil
   + 2$ in every cyclic coordinate.
2. **Bad-box exclusion**: choose $K$ depending only on $d$ so that $n K / M_n^d \ge 2 \Lambda_n$ and
   set $R = K J + K$. A union bound over all $M_n^d$ box centers and $K$-subsets of empty cells in
   each radius-$R$ box gives $\mathbb{P}(\text{bad box}) = O(1 / n) \to 0$.
3. **Deterministic $d \ge 2$ slice-net and box confinement**: outside the bad-box event, every box
   contains a completely occupied $(d - 1)$-slice in every coordinate direction, and for $d \ge 2$
   all completely occupied slices across all boxes lie in a single giant connected component $C^*$.
   Any other component $C \neq C^*$ cannot exit the radius-$R$ box around any of its points (else
   a discrete intermediate-value argument produces $K$ disjoint lines to a slice of $C^*$, hence
   $K$ distinct empty cells in that box), so $C$ has diameter at most $(R + 1) r$.
4. **Assembly and monotonicity upgrade**: combining Proposition 6.3 (`k = 1`) for isolated vertices,
   `prob_smallDiamEvent_le` for components of size $\ge 2$ and diameter $\le (R + 1) r$, and the
   bad-box bound establishes connectivity for $w(n) = o(\log \log n)$. Monotonicity of
   `(gilbertConfigGraph r ω).Connected` in $r$ then upgrades the result to arbitrary $w(n) \to
   \infty$ via $\tilde{w}(n) = \min(w(n), \sqrt{\log \log n})$.

## Main declarations

- `Papers.arxiv_2310_00350.gilbertConfigGraph_connected_mono`: monotonicity of connectivity of
  `gilbertConfigGraph r ω` in the radius `r`.
- `Papers.arxiv_2310_00350.tendsto_torus_connected_one_of_o_loglog`: Theorem 6.1 ($G(n, r)$
  1-branch) for `2 ≤ d` when $w(n) \to \infty$ and $w(n) = o(\log \log n)$.
- `Papers.arxiv_2310_00350.tendsto_torus_connected_one`: **Theorem 6.1 (`thm:rg_conn`)**,
  $G(n, r)$ 1-branch for all `2 ≤ d` and arbitrary $w(n) \to \infty$.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485): supercritical connectivity of $G(n, r)$ on
  $\mathbb{T}^d$ for $d \ge 2$.

## Formalization Notes

- Requires $d \ge 2$; see `Papers.arxiv_2310_00350.GeometricConnectivity.DimOneDisproof` for the
  $d = 1$ counterexample.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### Step 1: Cyclic grid partition of `FlatTorus d` -/

section GridPartition

private def gridCell (d M : ℕ) (q : Fin d → ZMod M) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (((q i).val : ℝ) / (M : ℝ)) < x.ofLp i ∧
    x.ofLp i ≤ ((((q i).val : ℝ) + 1) / (M : ℝ))}

private noncomputable def torusCell (d M : ℕ) (q : Fin d → ZMod M) : Set (FlatTorus d) :=
  flatTorusQuotient d '' gridCell d M q

private lemma measurableSet_gridCell (d M : ℕ) (q : Fin d → ZMod M) :
    MeasurableSet (gridCell d M q) := by
  have heq : gridCell d M q = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦
        Set.Ioc (((q i).val : ℝ) / (M : ℝ)) ((((q i).val : ℝ) + 1) / (M : ℝ))) := by
    ext x; simp [gridCell]
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

private lemma measurableSet_torusCell (d M : ℕ) (q : Fin d → ZMod M) :
    MeasurableSet (torusCell d M q) :=
  measurableSet_image_flatTorusQuotient (measurableSet_gridCell d M q)

private lemma injOn_flatTorusQuotient_unitCube (d : ℕ) :
    Set.InjOn (flatTorusQuotient d)
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < x.ofLp i ∧ x.ofLp i ≤ 1} := by
  intro x hx y hy hxy
  have h0 : flatTorusQuotient d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [flatTorusQuotient_def] at h0
  rcases mem_intLatticeSubgroup_iff.mp ((QuotientAddGroup.eq_zero_iff (x - y)).mp h0) with ⟨m, hm⟩
  ext i
  have hxi := hx i; have hyi := hy i
  have hm_i : x.ofLp i - y.ofLp i = (m i : ℝ) := by
    simpa [intCastVec_ofLp_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hm.symm
  have h1 : m i < 1 := by exact_mod_cast (show (m i : ℝ) < 1 by linarith)
  have h2 : -1 < m i := by exact_mod_cast (show (-1 : ℝ) < (m i : ℝ) by linarith)
  have hm0 : m i = 0 := by omega
  rw [hm0, Int.cast_zero] at hm_i; linarith

private lemma gridCell_subset_unitCube {d M : ℕ} [NeZero M] (q : Fin d → ZMod M) :
    gridCell d M q ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 < x.ofLp i ∧ x.ofLp i ≤ 1} := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  intro x hx i
  have hq_le : (((q i).val : ℝ) + 1) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (q i))
  exact ⟨lt_of_le_of_lt (by positivity) (hx i).1, (hx i).2.trans hq_le⟩

private lemma flatTorusHaarMeasure_torusCell {d M : ℕ} [NeZero M] (q : Fin d → ZMod M) :
    flatTorusHaarMeasure d (torusCell d M q) = ENNReal.ofReal ((1 / (M : ℝ)) ^ d) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [torusCell, flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn
    (measurableSet_gridCell d M q)
    ((injOn_flatTorusQuotient_unitCube d).mono (gridCell_subset_unitCube q))]
  let S : Set (Fin d → ℝ) :=
    Set.univ.pi fun i : Fin d ↦
      Set.Ioc (((q i).val : ℝ) / (M : ℝ)) ((((q i).val : ℝ) + 1) / (M : ℝ))
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (gridCell d M q) = S :=
    by ext x; simp [gridCell, S]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_gridCell d M q).nullMeasurableSet, hpre]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) S = _
  dsimp only [S]; rw [Measure.pi_pi]
  have hfac (i : Fin d) :
      volume (Set.Ioc (((q i).val : ℝ) / (M : ℝ)) ((((q i).val : ℝ) + 1) / (M : ℝ))) =
        ENNReal.ofReal (1 / (M : ℝ)) := by
    rw [Real.volume_Ioc]; congr 1; field_simp [hM_pos.ne']; ring
  simp_rw [hfac]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

private lemma pairwise_disjoint_torusCell {d M : ℕ} [NeZero M] :
    Pairwise (Disjoint on torusCell d M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  intro q₁ q₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hxeq : x = y := injOn_flatTorusQuotient_unitCube d
    (gridCell_subset_unitCube q₁ hx) (gridCell_subset_unitCube q₂ hy) hxy.symm
  subst hxeq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hval_ne : (q₁ i).val ≠ (q₂ i).val := fun h ↦ hi (ZMod.val_injective M h)
  have h1 := hx i; have h2 := hy i
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have : (((q₁ i).val : ℝ) + 1) / (M : ℝ) ≤ ((q₂ i).val : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hM_pos]; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (((q₂ i).val : ℝ) + 1) / (M : ℝ) ≤ ((q₁ i).val : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hM_pos]; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma exists_mem_torusCell {d M : ℕ} [NeZero M] (y : FlatTorus d) :
    ∃ q : Fin d → ZMod M, y ∈ torusCell d M q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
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
    have hle : Nat.ceil ((M : ℝ) * z.ofLp i) ≤ M := Nat.ceil_le.mpr (by nlinarith [(hz_mem i).2])
    omega
  refine ⟨fun i ↦ ((Nat.ceil ((M : ℝ) * z.ofLp i) - 1 : ℕ) : ZMod M), z, fun i ↦ ?_, hz_q⟩
  rw [ZMod.val_natCast_of_lt (hq_lt i)]
  have hpos : 1 ≤ Nat.ceil ((M : ℝ) * z.ofLp i) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hM_pos (hz_mem i).1))
  constructor
  · rw [div_lt_iff₀ hM_pos, mul_comm (z.ofLp i)]
    exact Nat.lt_ceil.mp (by omega : Nat.ceil ((M : ℝ) * z.ofLp i) - 1 <
      Nat.ceil ((M : ℝ) * z.ofLp i))
  · rw [le_div_iff₀ hM_pos, mul_comm (z.ofLp i)]
    have hcast : (((Nat.ceil ((M : ℝ) * z.ofLp i) - 1 : ℕ) : ℝ) + 1) =
        (Nat.ceil ((M : ℝ) * z.ofLp i) : ℝ) := by
      have : Nat.ceil ((M : ℝ) * z.ofLp i) - 1 + 1 = Nat.ceil ((M : ℝ) * z.ofLp i) := by omega
      exact_mod_cast this
    rw [hcast]; exact Nat.le_ceil _

private lemma dist_le_of_zmod_offset {d M L : ℕ} [NeZero M]
    {q₁ q₂ : Fin d → ZMod M}
    (hoff : ∀ i : Fin d, ∃ δ : ℤ, |δ| ≤ (L : ℤ) ∧ q₁ i = q₂ i + (δ : ZMod M))
    {u v : FlatTorus d} (hu : u ∈ torusCell d M q₁) (hv : v ∈ torusCell d M q₂) :
    dist u v ≤ ((L : ℝ) + 1) * Real.sqrt (d : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  choose δ hδ_le hδ_eq using hoff
  have hdvd (i : Fin d) : (M : ℤ) ∣ ((q₁ i).val : ℤ) - ((q₂ i).val : ℤ) - δ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hδ_eq i]; ring
  choose m hm using hdvd
  let x' : EuclideanSpace ℝ (Fin d) := x - intCastVec d m
  have hx'_q : flatTorusQuotient d x' = flatTorusQuotient d x := by
    have hm0 : flatTorusQuotient d (intCastVec d m) = 0 := by
      rw [flatTorusQuotient_def]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (mem_intLatticeSubgroup_iff.mpr ⟨m, rfl⟩)
    rw [map_sub, hm0, sub_zero]
  have hcoord (i : Fin d) : |x'.ofLp i - y.ofLp i| ≤ ((L : ℝ) + 1) / (M : ℝ) := by
    have hxi := hx i; have hyi := hy i
    have hδr : |(δ i : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hδ_le i
    rcases abs_le.mp hδr with ⟨hlo, hhi⟩
    have hm_r : ((q₁ i).val : ℝ) - ((q₂ i).val : ℝ) - (M : ℝ) * (m i : ℝ) = (δ i : ℝ) := by
      exact_mod_cast (show ((q₁ i).val : ℤ) - ((q₂ i).val : ℤ) - (M : ℤ) * m i = δ i by
        linarith [hm i])
    have hdiff : x'.ofLp i - y.ofLp i = x.ofLp i - y.ofLp i - (m i : ℝ) := by
      simp [x', intCastVec_ofLp_apply]; ring
    rw [hdiff, abs_le]
    have hlo' : ((δ i : ℝ) - 1) / (M : ℝ) ≤ x.ofLp i - y.ofLp i - (m i : ℝ) := by
      have hsub := sub_le_sub hxi.1.le hyi.2
      have hrew : ((q₁ i).val : ℝ) / (M : ℝ) - (((q₂ i).val : ℝ) + 1) / (M : ℝ) - (m i : ℝ) =
          ((δ i : ℝ) - 1) / (M : ℝ) := by rw [← hm_r]; field_simp [hM_pos.ne']; ring
      linarith
    have hhi' : x.ofLp i - y.ofLp i - (m i : ℝ) ≤ ((δ i : ℝ) + 1) / (M : ℝ) := by
      have hsub := sub_le_sub hxi.2 hyi.1.le
      have hrew : (((q₁ i).val : ℝ) + 1) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ) - (m i : ℝ) =
          ((δ i : ℝ) + 1) / (M : ℝ) := by rw [← hm_r]; field_simp [hM_pos.ne']; ring
      linarith
    exact ⟨le_trans (by rw [← neg_div, div_le_div_iff_of_pos_right hM_pos]; linarith) hlo',
      hhi'.trans (by rw [div_le_div_iff_of_pos_right hM_pos]; linarith)⟩
  have hnorm : ‖x' - y‖ ≤ ((L : ℝ) + 1) * Real.sqrt (d : ℝ) / (M : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖(x' - y).ofLp i‖ ^ 2 ≤ (d : ℝ) * (((L : ℝ) + 1) / (M : ℝ)) ^ 2 := by
      calc ∑ i : Fin d, ‖(x' - y).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (((L : ℝ) + 1) / (M : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, PiLp.sub_apply]
            exact sq_le_sq' (by linarith [abs_nonneg (x'.ofLp i - y.ofLp i), hcoord i]) (hcoord i)
        _ = (d : ℝ) * (((L : ℝ) + 1) / (M : ℝ)) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ‖(x' - y).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * (((L : ℝ) + 1) / (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * (((L : ℝ) + 1) / (M : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      _ = ((L : ℝ) + 1) * Real.sqrt (d : ℝ) / (M : ℝ) := by ring
  rw [← hx'_q]
  exact (dist_flatTorusQuotient_le d x' y).trans (by rwa [dist_eq_norm])

private lemma exists_zmod_offset_of_dist_le {d M J : ℕ} [NeZero M] {r : ℝ}
    (hMr : (M : ℝ) * r + 2 ≤ (J : ℝ))
    {q₁ q₂ : Fin d → ZMod M} {u v : FlatTorus d}
    (hu : u ∈ torusCell d M q₁) (hv : v ∈ torusCell d M q₂) (hdist : dist u v ≤ r) :
    ∀ i : Fin d, ∃ δ : ℤ, |δ| ≤ (J : ℤ) ∧ q₁ i = q₂ i + (δ : ZMod M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  have hnorm_lt : ‖(QuotientAddGroup.mk (x - y) :
      EuclideanSpace ℝ (Fin d) ⧸ intLatticeSubgroup d)‖ < r + 1 / (M : ℝ) := by
    change ‖flatTorusQuotient d (x - y)‖ < r + 1 / (M : ℝ)
    rw [map_sub, ← dist_eq_norm]; linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  obtain ⟨w, hw_eq, hw_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hnorm_lt
  have hmem : (x - y) - w ∈ intLatticeSubgroup d :=
    (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hw_eq, sub_self])
  rcases mem_intLatticeSubgroup_iff.mp hmem with ⟨m, hm⟩
  have hw_eq_sub : w = x - y - intCastVec d m := by rw [hm]; abel
  intro i
  let δ : ℤ := ((q₁ i).val : ℤ) - ((q₂ i).val : ℤ) - (M : ℤ) * m i
  refine ⟨δ, ?_, ?_⟩
  · have hwi : |x.ofLp i - y.ofLp i - (m i : ℝ)| < r + 1 / (M : ℝ) := by
      have h1 : ‖w.ofLp i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
      have h2 : w.ofLp i = x.ofLp i - y.ofLp i - (m i : ℝ) := by
        rw [hw_eq_sub]; simp [intCastVec_ofLp_apply]
      rw [h2, Real.norm_eq_abs] at h1; exact h1.trans_lt hw_lt
    have hxi := hx i; have hyi := hy i
    have hgrid : |(((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ)) -
        (x.ofLp i - y.ofLp i)| ≤ 1 / (M : ℝ) := by
      rw [abs_le]
      have h1 := sub_le_sub hxi.2 hyi.1.le
      have h2 := sub_le_sub hxi.1.le hyi.2
      have ha : (((q₁ i).val : ℝ) + 1) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ) =
          ((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by ring
      have hb : ((q₁ i).val : ℝ) / (M : ℝ) - (((q₂ i).val : ℝ) + 1) / (M : ℝ) =
          ((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ) - 1 / (M : ℝ) := by ring
      exact ⟨by linarith, by linarith⟩
    have hδ_div : (δ : ℝ) / (M : ℝ) =
        (((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ)) - (m i : ℝ) := by
      dsimp only [δ]; push_cast; field_simp [hM_pos.ne']
    have hδ_abs : |(δ : ℝ) / (M : ℝ)| < r + 2 / (M : ℝ) := by
      have hsplit : (δ : ℝ) / (M : ℝ) =
          ((((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ)) - (x.ofLp i - y.ofLp i)) +
          (x.ofLp i - y.ofLp i - (m i : ℝ)) := by rw [hδ_div]; ring
      rw [hsplit]
      calc _ ≤ |(((q₁ i).val : ℝ) / (M : ℝ) - ((q₂ i).val : ℝ) / (M : ℝ)) -
                (x.ofLp i - y.ofLp i)| + |x.ofLp i - y.ofLp i - (m i : ℝ)| := abs_add_le _ _
        _ < 1 / (M : ℝ) + (r + 1 / (M : ℝ)) := add_lt_add_of_le_of_lt hgrid hwi
        _ = r + 2 / (M : ℝ) := by ring
    have hδ_real : |(δ : ℝ)| < (J : ℝ) := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos] at hδ_abs
      have hrhs : (r + 2 / (M : ℝ)) * (M : ℝ) = (M : ℝ) * r + 2 := by
        rw [add_mul, div_mul_cancel₀ _ hM_pos.ne']; ring
      linarith
    exact_mod_cast hδ_real.le
  · dsimp only [δ]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring

end GridPartition

/-! ### Step 2: Bad-box event and Poisson void union bound -/

section BadBoxBound

private def boxOffsets (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma mem_boxOffsets_iff {R : ℕ} {t : ℤ} :
    t ∈ boxOffsets R ↔ -(R : ℤ) ≤ t ∧ t ≤ (R : ℤ) := Finset.mem_Icc

private lemma card_boxOffsets (R : ℕ) : (boxOffsets R).card = 2 * R + 1 := by
  simp only [boxOffsets, Int.card_Icc]; omega

private def boxPoint {d M : ℕ} (q₀ : Fin d → ZMod M) (Δ : Fin d → ℤ) : Fin d → ZMod M :=
  fun i ↦ q₀ i + (Δ i : ZMod M)

private def gridBox (d M R : ℕ) (q₀ : Fin d → ZMod M) : Finset (Fin d → ZMod M) :=
  (Fintype.piFinset fun _ : Fin d ↦ boxOffsets R).image (boxPoint q₀)

private lemma card_gridBox_le (d M R : ℕ) (q₀ : Fin d → ZMod M) :
    (gridBox d M R q₀).card ≤ (2 * R + 1) ^ d := by
  calc (gridBox d M R q₀).card
      ≤ (Fintype.piFinset fun _ : Fin d ↦ boxOffsets R).card := Finset.card_image_le
    _ = (2 * R + 1) ^ d := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          card_boxOffsets]

private lemma zmod_intCast_inj_of_abs_le {M B : ℕ} (hB : 2 * B + 1 ≤ M) {a b : ℤ}
    (ha : |a| ≤ (B : ℤ)) (hb : |b| ≤ (B : ℤ)) (heq : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have h0 : ((a - b : ℤ) : ZMod M) = 0 := by push_cast; rw [heq, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) M).mp h0
  have hab : |a - b| < (M : ℤ) := by
    have h1 := abs_le.mp ha; have h2 := abs_le.mp hb
    have : |a - b| ≤ 2 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    omega
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
    have hge : (M : ℤ) ≤ |a - b| := by
      rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]; nlinarith
    omega
  rw [hk0, mul_zero] at hk; omega

private lemma boxPoint_inj_of_abs_le {d M B : ℕ} (hB : 2 * B + 1 ≤ M)
    (q₀ : Fin d → ZMod M) {Δ₁ Δ₂ : Fin d → ℤ}
    (h1 : ∀ i, |Δ₁ i| ≤ (B : ℤ)) (h2 : ∀ i, |Δ₂ i| ≤ (B : ℤ))
    (heq : boxPoint q₀ Δ₁ = boxPoint q₀ Δ₂) : Δ₁ = Δ₂ := by
  ext i
  exact zmod_intCast_inj_of_abs_le hB (h1 i) (h2 i) (add_left_cancel (congrFun heq i))

private lemma mem_gridBox_iff {d M R : ℕ} {q₀ q : Fin d → ZMod M} :
    q ∈ gridBox d M R q₀ ↔ ∃ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) ∧ boxPoint q₀ Δ = q := by
  simp [gridBox, Fintype.mem_piFinset]

private noncomputable def emptyCellsInBox (d M R : ℕ) (q₀ : Fin d → ZMod M)
    (ω : PointConfig (FlatTorus d)) : Finset (Fin d → ZMod M) := by
  classical
  exact (gridBox d M R q₀).filter fun q ↦ ω.pts ∩ torusCell d M q = ∅

private def badBoxEvent (d M R K : ℕ) (ω : PointConfig (FlatTorus d)) : Prop :=
  ∃ q₀ : Fin d → ZMod M, K ≤ (emptyCellsInBox d M R q₀ ω).card

private lemma prob_badBoxEvent_le {d M R K : ℕ} (hd : 1 ≤ d) [NeZero M] (n : ℝ≥0) :
    (poissonConfigMeasure n (flatTorusHaarMeasure d)) {ω | badBoxEvent d M R K ω} ≤
      ENNReal.ofReal ((M : ℝ) ^ d * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
        Real.exp (-((n : ℝ) * (K : ℝ) / (M : ℝ) ^ d))) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set P := poissonConfigMeasure n (flatTorusHaarMeasure d)
  have hsub : {ω : PointConfig (FlatTorus d) | badBoxEvent d M R K ω} ⊆
      ⋃ q₀ : Fin d → ZMod M, ⋃ T ∈ (gridBox d M R q₀).powersetCard K,
        {ω : PointConfig (FlatTorus d) | ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅} := by
    rintro ω ⟨q₀, hK⟩
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hK
    have hT_box : T ∈ (gridBox d M R q₀).powersetCard K :=
      Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩
    refine mem_iUnion.mpr ⟨q₀, mem_iUnion₂.mpr ⟨T, hT_box, ?_⟩⟩
    change ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzω, hzU⟩
    rcases mem_iUnion₂.mp hzU with ⟨q, hqT, hzq⟩
    have hmem : z ∈ ω.pts ∩ torusCell d M q := ⟨hzω, hzq⟩
    rw [(Finset.mem_filter.mp (hTsub hqT)).2] at hmem; exact hmem
  have hvoid (T : Finset (Fin d → ZMod M)) (hTcard : T.card = K) :
      P {ω | ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅} =
        ENNReal.ofReal (Real.exp (-((n : ℝ) * (K : ℝ) / (M : ℝ) ^ d))) := by
    have hTm : MeasurableSet (⋃ q ∈ T, torusCell d M q) :=
      T.measurableSet_biUnion fun q _ ↦ measurableSet_torusCell d M q
    rw [poissonConfigMeasure_inter_eq_empty n (flatTorusHaarMeasure d) hTm]
    have hvol : flatTorusHaarMeasure d (⋃ q ∈ T, torusCell d M q) =
        ENNReal.ofReal ((K : ℝ) / (M : ℝ) ^ d) := by
      rw [measure_biUnion_finset (fun q₁ _ q₂ _ hne ↦ pairwise_disjoint_torusCell hne)
        (fun q _ ↦ measurableSet_torusCell d M q)]
      simp_rw [flatTorusHaarMeasure_torusCell]
      rw [Finset.sum_const, hTcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg K), one_div, inv_pow, div_eq_mul_inv]
    rw [hvol, show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg n), expNeg_ofReal_eq (by positivity)]
    congr 2; ring
  have hcard_pc (q₀ : Fin d → ZMod M) :
      (((gridBox d M R q₀).powersetCard K).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((2 * R + 1) ^ d)) := by
    have hnat : ((gridBox d M R q₀).powersetCard K).card ≤ 2 ^ ((2 * R + 1) ^ d) := by
      calc ((gridBox d M R q₀).powersetCard K).card
          ≤ (gridBox d M R q₀).powerset.card :=
            Finset.card_le_card fun T hT ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
        _ = 2 ^ (gridBox d M R q₀).card := Finset.card_powerset _
        _ ≤ 2 ^ ((2 * R + 1) ^ d) := Nat.pow_le_pow_right (by norm_num) (card_gridBox_le d M R q₀)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hnat)
  calc P {ω | badBoxEvent d M R K ω}
      ≤ P (⋃ q₀ : Fin d → ZMod M, ⋃ T ∈ (gridBox d M R q₀).powersetCard K,
          {ω | ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅}) := measure_mono hsub
    _ ≤ ∑ q₀ : Fin d → ZMod M,
          P (⋃ T ∈ (gridBox d M R q₀).powersetCard K,
            {ω | ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ q₀ : Fin d → ZMod M,
          ∑ T ∈ (gridBox d M R q₀).powersetCard K,
            P {ω | ω.pts ∩ (⋃ q ∈ T, torusCell d M q) = ∅} :=
        Finset.sum_le_sum fun q₀ _ ↦ measure_biUnion_finset_le _ _
    _ = ∑ q₀ : Fin d → ZMod M,
          (((gridBox d M R q₀).powersetCard K).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-((n : ℝ) * (K : ℝ) / (M : ℝ) ^ d))) := by
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        rw [Finset.sum_congr rfl fun T hT ↦ hvoid T (Finset.mem_powersetCard.mp hT).2,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _q₀ : Fin d → ZMod M,
          ENNReal.ofReal ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
            ENNReal.ofReal (Real.exp (-((n : ℝ) * (K : ℝ) / (M : ℝ) ^ d))) :=
        Finset.sum_le_sum fun q₀ _ ↦ by gcongr; exact hcard_pc q₀
    _ = ENNReal.ofReal ((M : ℝ) ^ d * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
          Real.exp (-((n : ℝ) * (K : ℝ) / (M : ℝ) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, Nat.cast_pow,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end BadBoxBound

/-! ### Step 3: Deterministic `d ≥ 2` slice-net and box confinement -/

section DeterministicSliceNet

private def otherCoord {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : {j : Fin d // i ≠ j} :=
  if h0 : i.val = 0 then
    ⟨⟨1, hd⟩, fun heq ↦ by have h : i.val = 1 := congrArg Fin.val heq; omega⟩
  else
    ⟨⟨0, by omega⟩, fun heq ↦ by have h : i.val = 0 := congrArg Fin.val heq; omega⟩

private lemma reachable_of_mem_torusCell_adj {d M : ℕ} [NeZero M] {r : ℝ}
    (hMr : 2 * Real.sqrt (d : ℝ) ≤ (M : ℝ) * r)
    {ω : PointConfig (FlatTorus d)} {q₁ q₂ : Fin d → ZMod M}
    (hadj : ∀ i : Fin d, ∃ δ : ℤ, |δ| ≤ 1 ∧ q₁ i = q₂ i + (δ : ZMod M))
    {u v : ω.pts} (hu : u.1 ∈ torusCell d M q₁) (hv : v.1 ∈ torusCell d M q₂) :
    (gilbertConfigGraph r ω).Reachable u v := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  by_cases huv : u = v
  · rw [huv]
  · refine SimpleGraph.Adj.reachable ((gilbertConfigGraph_adj_iff r ω u v).mpr ⟨huv, ?_⟩)
    exact (dist_le_of_zmod_offset (L := 1) hadj hu hv).trans
      (by rw [div_le_iff₀ hM_pos]; push_cast; linarith)

private lemma reachable_along_line {d M : ℕ} [NeZero M] {r : ℝ}
    (hMr : 2 * Real.sqrt (d : ℝ) ≤ (M : ℝ) * r)
    {ω : PointConfig (FlatTorus d)} (q₀ : Fin d → ZMod M) (Δ : Fin d → ℤ) (i₀ : Fin d)
    {a b : ℤ}
    (hocc : ∀ t : ℤ, min a b ≤ t → t ≤ max a b →
      (ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update Δ i₀ t))).Nonempty)
    {u v : ω.pts}
    (hu : u.1 ∈ torusCell d M (boxPoint q₀ (Function.update Δ i₀ a)))
    (hv : v.1 ∈ torusCell d M (boxPoint q₀ (Function.update Δ i₀ b))) :
    (gilbertConfigGraph r ω).Reachable u v := by
  suffices h : ∀ n : ℕ, ∀ (a b : ℤ), Int.natAbs (b - a) = n →
      (∀ t : ℤ, min a b ≤ t → t ≤ max a b →
        (ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update Δ i₀ t))).Nonempty) →
      ∀ (u v : ω.pts),
        u.1 ∈ torusCell d M (boxPoint q₀ (Function.update Δ i₀ a)) →
        v.1 ∈ torusCell d M (boxPoint q₀ (Function.update Δ i₀ b)) →
        (gilbertConfigGraph r ω).Reachable u v from
    h (Int.natAbs (b - a)) a b rfl hocc u v hu hv
  intro n
  induction n with
  | zero =>
    intro a b hab _ u v hu hv
    have hEq : a = b := by omega
    subst hEq
    exact reachable_of_mem_torusCell_adj hMr (fun _ ↦ ⟨0, by norm_num, by simp⟩) hu hv
  | succ n ih =>
    intro a b hab hocc u v hu hv
    let step : ℤ := if a < b then 1 else -1
    let a' : ℤ := a + step
    have ha'_mem : min a b ≤ a' ∧ a' ≤ max a b := by
      dsimp only [a', step]; split_ifs <;> omega
    have ha'_dist : Int.natAbs (b - a') = n := by
      dsimp only [a', step]; split_ifs <;> omega
    obtain ⟨w_pt, hwω, hwcell⟩ := hocc a' ha'_mem.1 ha'_mem.2
    let w : ω.pts := ⟨w_pt, hwω⟩
    have hadj : ∀ i : Fin d, ∃ δ : ℤ, |δ| ≤ 1 ∧
        boxPoint q₀ (Function.update Δ i₀ a) i =
        boxPoint q₀ (Function.update Δ i₀ a') i + (δ : ZMod M) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        refine ⟨-step, by dsimp only [step]; split_ifs <;> norm_num, ?_⟩
        simp only [boxPoint, Function.update_self, a']; push_cast; ring
      · exact ⟨0, by norm_num, by simp [boxPoint, Function.update_of_ne hi]⟩
    have hocc' : ∀ t : ℤ, min a' b ≤ t → t ≤ max a' b →
        (ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update Δ i₀ t))).Nonempty := by
      intro t ht1 ht2
      refine hocc t ?_ ?_
      · dsimp only [a', step] at ht1 ⊢; split_ifs at ht1 ⊢ <;> omega
      · dsimp only [a', step] at ht2 ⊢; split_ifs at ht2 ⊢ <;> omega
    exact (reachable_of_mem_torusCell_adj hMr hadj (u := u) (v := w) hu hwcell).trans
      (ih a' b ha'_dist hocc' w v hwcell hv)

private lemma exists_occupied_slice {d M R K : ℕ} (hM : 2 * R + 1 ≤ M)
    {ω : PointConfig (FlatTorus d)} (q₀ : Fin d → ZMod M)
    (hgood : (emptyCellsInBox d M R q₀ ω).card < K) (j : Fin d)
    {S : Finset ℤ} (hS_card : K ≤ S.card) :
    ∃ t ∈ S, ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
      (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty := by
  classical
  by_contra hnone
  push Not at hnone
  let f : ℤ → (Fin d → ZMod M) := fun t ↦
    if ht : t ∈ S then boxPoint q₀ (hnone t ht).choose else q₀
  have hf_maps : S.image f ⊆ emptyCellsInBox d M R q₀ ω := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, htS, rfl⟩
    simp only [f, htS, ↓reduceDIte, emptyCellsInBox, Finset.mem_filter]
    have hspec := (hnone t htS).choose_spec
    exact ⟨mem_gridBox_iff.mpr ⟨_, hspec.1, rfl⟩, hspec.2.2⟩
  have hf_inj : Set.InjOn f S := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' : t₁ ∈ S := ht₁; have ht₂' : t₂ ∈ S := ht₂
    simp only [f, ht₁', ht₂', ↓reduceDIte] at heq
    have h1 := (hnone t₁ ht₁).choose_spec; have h2 := (hnone t₂ ht₂).choose_spec
    have hΔeq := boxPoint_inj_of_abs_le hM q₀
      (fun i ↦ abs_le.mpr (mem_boxOffsets_iff.mp (h1.1 i)))
      (fun i ↦ abs_le.mpr (mem_boxOffsets_iff.mp (h2.1 i))) heq
    have hj := congrFun hΔeq j; rw [h1.2.1, h2.2.1] at hj; exact hj
  have hcard_le : S.card ≤ (emptyCellsInBox d M R q₀ ω).card := by
    rw [← Finset.card_image_of_injOn hf_inj]; exact Finset.card_le_card hf_maps
  omega

private lemma reachable_within_occupied_slice {d M R : ℕ} [NeZero M] {r : ℝ}
    (hMr : 2 * Real.sqrt (d : ℝ) ≤ (M : ℝ) * r)
    {ω : PointConfig (FlatTorus d)} (q₀ : Fin d → ZMod M) (j : Fin d) (t : ℤ)
    (hslice : ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
      (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty)
    {Δ₁ Δ₂ : Fin d → ℤ}
    (h1 : ∀ i, Δ₁ i ∈ boxOffsets R) (h1j : Δ₁ j = t)
    (h2 : ∀ i, Δ₂ i ∈ boxOffsets R) (h2j : Δ₂ j = t)
    {u v : ω.pts}
    (hu : u.1 ∈ torusCell d M (boxPoint q₀ Δ₁))
    (hv : v.1 ∈ torusCell d M (boxPoint q₀ Δ₂)) :
    (gilbertConfigGraph r ω).Reachable u v := by
  let Φ : ℕ → Fin d → ℤ := fun k i ↦ if i.val < k then Δ₂ i else Δ₁ i
  have hΦ_box (k : ℕ) (i : Fin d) : Φ k i ∈ boxOffsets R := by
    dsimp only [Φ]; split_ifs <;> [exact h2 i; exact h1 i]
  have hΦ_j (k : ℕ) : Φ k j = t := by dsimp only [Φ]; split_ifs <;> assumption
  have hstep : ∀ k : ℕ, k ≤ d →
      ∀ w : ω.pts, w.1 ∈ torusCell d M (boxPoint q₀ (Φ k)) →
        (gilbertConfigGraph r ω).Reachable u w := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      have hΦ0 : Φ 0 = Δ₁ := by ext i; simp [Φ]
      rw [hΦ0] at hw
      exact reachable_of_mem_torusCell_adj hMr (fun _ ↦ ⟨0, by norm_num, by simp⟩) hu hw
    | succ k ih =>
      intro hk w hw
      obtain ⟨w₀_pt, hw₀ω, hw₀cell⟩ := hslice (Φ k) (hΦ_box k) (hΦ_j k)
      let w₀ : ω.pts := ⟨w₀_pt, hw₀ω⟩
      let i₀ : Fin d := ⟨k, by omega⟩
      have hupd1 : Function.update (Φ k) i₀ (Δ₁ i₀) = Φ k := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [Φ, i₀]
        · simp [Function.update_of_ne hi]
      have hupd2 : Function.update (Φ k) i₀ (Δ₂ i₀) = Φ (k + 1) := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [Φ, i₀]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          dsimp only [Φ]; simp only [show i.val < k + 1 ↔ i.val < k by omega]
      have hline : ∀ s : ℤ, min (Δ₁ i₀) (Δ₂ i₀) ≤ s → s ≤ max (Δ₁ i₀) (Δ₂ i₀) →
          (ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update (Φ k) i₀ s))).Nonempty := by
        intro s hs1 hs2
        refine hslice (Function.update (Φ k) i₀ s) (fun i ↦ ?_) ?_
        · by_cases hi : i = i₀
          · rw [hi, Function.update_self, mem_boxOffsets_iff]
            have ha := mem_boxOffsets_iff.mp (h1 i₀)
            have hb := mem_boxOffsets_iff.mp (h2 i₀); omega
          · rw [Function.update_of_ne hi]; exact hΦ_box k i
        · by_cases hij : j = i₀
          · rw [hij, Function.update_self]; rw [← hij, h1j, h2j] at hs1 hs2; omega
          · rw [Function.update_of_ne hij]; exact hΦ_j k
      exact (ih (by omega) w₀ hw₀cell).trans
        (reachable_along_line hMr q₀ (Φ k) i₀ hline (u := w₀) (v := w)
          (by rwa [hupd1]) (by rwa [hupd2]))
  have hΦd : Φ d = Δ₂ := by ext i; simp [Φ, i.isLt]
  exact hstep d le_rfl v (by rwa [hΦd])

private lemma discrete_ivt_bins {J N m : ℕ} (hJ : 1 ≤ J) {a : ℕ → ℤ}
    (ha0 : a 0 = 0) (hstep : ∀ u < N, |a (u + 1) - a u| ≤ (J : ℤ))
    (hm : m * J ≤ Int.natAbs (a N)) :
    ∃ u ≤ N, m * J ≤ Int.natAbs (a u) ∧ Int.natAbs (a u) < (m + 1) * J := by
  classical
  have hex : ∃ u : ℕ, m * J ≤ Int.natAbs (a u) := ⟨N, hm⟩
  let u₀ := Nat.find hex
  have hu₀_ge : m * J ≤ Int.natAbs (a u₀) := Nat.find_spec hex
  refine ⟨u₀, Nat.find_min' hex hm, hu₀_ge, ?_⟩
  cases h : u₀ with
  | zero =>
    rw [h, ha0, Int.natAbs_zero] at hu₀_ge; rw [ha0, Int.natAbs_zero]
    have hm0 : m = 0 := by nlinarith
    subst hm0; omega
  | succ u' =>
    have hlt : Int.natAbs (a u') < m * J := by
      have := Nat.find_min hex (show u' < u₀ by omega); omega
    have hst := hstep u' (by have := Nat.find_min' hex hm; omega)
    have htri : Int.natAbs (a (u' + 1)) ≤ Int.natAbs (a u') + J := by
      have h1 : |a (u' + 1)| ≤ |a u'| + |a (u' + 1) - a u'| := by
        conv_lhs => rw [show a (u' + 1) = a u' + (a (u' + 1) - a u') by ring]
        exact abs_add_le _ _
      have h2 : (Int.natAbs (a (u' + 1)) : ℤ) ≤ (Int.natAbs (a u') : ℤ) + (J : ℤ) := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs]; linarith
      exact_mod_cast h2
    calc Int.natAbs (a (u' + 1)) ≤ Int.natAbs (a u') + J := htri
      _ < m * J + J := by omega
      _ = (m + 1) * J := by ring

private lemma exists_small_or_isolated_component_of_not_badBoxEvent
    {d M R K J : ℕ} [NeZero M] (hd : 2 ≤ d) (hK : 2 ≤ K) (hJ : 1 ≤ J)
    (hR : R = K * J + K) (hM : 4 * (R + J + 2) ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hMr_lo : 2 * Real.sqrt (d : ℝ) ≤ (M : ℝ) * r)
    (hMr_hi : (M : ℝ) * r + 2 ≤ (J : ℝ))
    {ω : PointConfig (FlatTorus d)} (hgood : ¬ badBoxEvent d M R K ω)
    (hdisconn : ¬ (gilbertConfigGraph r ω).Connected) :
    1 ≤ torusNumComponents r 1 ω ∨ smallDiamEvent r ((R : ℝ) + 1) ω := by
  classical
  have hM_box : 2 * R + 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hbox_lt (q₀ : Fin d → ZMod M) : (emptyCellsInBox d M R q₀ ω).card < K := by
    by_contra hge; exact hgood ⟨q₀, not_lt.mp hge⟩
  have hbox_slice (q₀ : Fin d → ZMod M) (j : Fin d) :
      ∃ t ∈ boxOffsets R, ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
        (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty :=
    exists_occupied_slice hM_box q₀ (hbox_lt q₀) j (by rw [card_boxOffsets]; omega)
  -- Pick the giant component `C_star` from an occupied slice at center `0` in direction `0`.
  obtain ⟨t_init, ht_init, hslice_init⟩ := hbox_slice 0 ⟨0, by omega⟩
  obtain ⟨v_star_pt, hv_star_ω, hv_star_cell⟩ :=
    hslice_init (fun _ ↦ t_init) (fun _ ↦ ht_init) rfl
  let v_star : ω.pts := ⟨v_star_pt, hv_star_ω⟩
  let C_star : (gilbertConfigGraph r ω).ConnectedComponent :=
    (gilbertConfigGraph r ω).connectedComponentMk v_star
  -- Any two completely occupied slices in the same box lie in the same connected component.
  have hsame_box_slices (q₀ : Fin d → ZMod M) {j₁ j₂ : Fin d} {t₁ t₂ : ℤ}
      (ht₁ : t₁ ∈ boxOffsets R) (ht₂ : t₂ ∈ boxOffsets R)
      (hs₁ : ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j₁ = t₁ →
        (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty)
      (hs₂ : ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j₂ = t₂ →
        (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty)
      {Δ₁ Δ₂ : Fin d → ℤ}
      (hΔ₁ : ∀ i, Δ₁ i ∈ boxOffsets R) (hΔ₁j : Δ₁ j₁ = t₁)
      (hΔ₂ : ∀ i, Δ₂ i ∈ boxOffsets R) (hΔ₂j : Δ₂ j₂ = t₂)
      {u v : ω.pts}
      (hu : u.1 ∈ torusCell d M (boxPoint q₀ Δ₁))
      (hv : v.1 ∈ torusCell d M (boxPoint q₀ Δ₂)) :
      (gilbertConfigGraph r ω).Reachable u v := by
    have hinter {a b : Fin d} (hab : a ≠ b) {ta tb : ℤ}
        (hta : ta ∈ boxOffsets R) (htb : tb ∈ boxOffsets R)
        (hsa : ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ a = ta →
          (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty)
        (hsb : ∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ b = tb →
          (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty)
        {Δa Δb : Fin d → ℤ}
        (hΔa : ∀ i, Δa i ∈ boxOffsets R) (hΔaj : Δa a = ta)
        (hΔb : ∀ i, Δb i ∈ boxOffsets R) (hΔbj : Δb b = tb)
        {ua ub : ω.pts}
        (hua : ua.1 ∈ torusCell d M (boxPoint q₀ Δa))
        (hub : ub.1 ∈ torusCell d M (boxPoint q₀ Δb)) :
        (gilbertConfigGraph r ω).Reachable ua ub := by
      let Δm : Fin d → ℤ := fun i ↦ if i = a then ta else if i = b then tb else 0
      have hΔm_box (i : Fin d) : Δm i ∈ boxOffsets R := by
        dsimp only [Δm]; split_ifs
        · exact hta
        · exact htb
        · rw [mem_boxOffsets_iff]; omega
      obtain ⟨w_pt, hwω, hwcell⟩ := hsa Δm hΔm_box (by simp [Δm])
      let w : ω.pts := ⟨w_pt, hwω⟩
      exact (reachable_within_occupied_slice hMr_lo q₀ a ta hsa hΔa hΔaj hΔm_box (by simp [Δm])
        (u := ua) (v := w) hua hwcell).trans
        (reachable_within_occupied_slice hMr_lo q₀ b tb hsb hΔm_box (by simp [Δm, hab.symm])
          hΔb hΔbj (u := w) (v := ub) hwcell hub)
    by_cases hj : j₁ = j₂
    · subst hj
      obtain ⟨j', hne⟩ := otherCoord hd j₁
      obtain ⟨t', ht', hs'⟩ := hbox_slice q₀ j'
      obtain ⟨w_pt, hwω, hwcell⟩ := hs' (fun _ ↦ t') (fun _ ↦ ht') rfl
      let w : ω.pts := ⟨w_pt, hwω⟩
      exact (hinter hne ht₁ ht' hs₁ hs' hΔ₁ hΔ₁j (fun _ ↦ ht') rfl (ua := u) (ub := w) hu hwcell
        ).trans (hinter hne.symm ht' ht₂ hs' hs₂ (fun _ ↦ ht') rfl hΔ₂ hΔ₂j (ua := w) (ub := v)
          hwcell hv)
    · exact hinter hj ht₁ ht₂ hs₁ hs₂ hΔ₁ hΔ₁j hΔ₂ hΔ₂j hu hv
  -- Every completely occupied slice in every box belongs to `C_star`.
  have hgiant_slice : ∀ q₀ : Fin d → ZMod M, ∀ (j : Fin d) (t : ℤ),
      t ∈ boxOffsets R →
      (∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
        (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty) →
      ∀ (Δ : Fin d → ℤ), (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
      ∀ u : ω.pts, u.1 ∈ torusCell d M (boxPoint q₀ Δ) →
        (gilbertConfigGraph r ω).connectedComponentMk u = C_star := by
    suffices h : ∀ s : ℕ, ∀ q₀ : Fin d → ZMod M, (∑ i : Fin d, (q₀ i).val) = s →
        ∀ (j : Fin d) (t : ℤ), t ∈ boxOffsets R →
        (∀ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
          (ω.pts ∩ torusCell d M (boxPoint q₀ Δ)).Nonempty) →
        ∀ (Δ : Fin d → ℤ), (∀ i, Δ i ∈ boxOffsets R) → Δ j = t →
        ∀ u : ω.pts, u.1 ∈ torusCell d M (boxPoint q₀ Δ) →
          (gilbertConfigGraph r ω).connectedComponentMk u = C_star from
      fun q₀ ↦ h (∑ i : Fin d, (q₀ i).val) q₀ rfl
    intro s
    induction s with
    | zero =>
      intro q₀ hsum j t ht hs Δ hΔ hΔj u hu
      have hq0 : q₀ = 0 := by
        ext i; exact (ZMod.val_eq_zero (q₀ i)).mp
          (Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i))
      subst hq0
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (hsame_box_slices 0 ht ht_init hs hslice_init hΔ hΔj (fun _ ↦ ht_init) rfl
          (u := u) (v := v_star) hu hv_star_cell)
    | succ s ih =>
      intro q₀ hsum j t ht hs Δ hΔ hΔj u hu
      have hex_pos : ∃ m : Fin d, 0 < (q₀ m).val := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin d, (q₀ i).val = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨m, hm_pos⟩ := hex_pos
      let q' : Fin d → ZMod M := Function.update q₀ m (((q₀ m).val - 1 : ℕ) : ZMod M)
      have hqm_val : (q' m).val = (q₀ m).val - 1 := by
        simp only [q', Function.update_self]
        exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt (q₀ m); omega)
      have hq'_sum : (∑ i : Fin d, (q' i).val) = s := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (q₀ i).val) (Finset.mem_univ m)
        have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (q' i).val) (Finset.mem_univ m)
        have hrest : ∑ i ∈ Finset.univ.erase m, (q' i).val =
            ∑ i ∈ Finset.univ.erase m, (q₀ i).val :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [q', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        omega
      have hq0_eq (i : Fin d) : q₀ i = q' i + (if i = m then 1 else 0) := by
        by_cases hi : i = m
        · subst hi; simp only [q', Function.update_self, ↓reduceIte]
          have h1 : (((q₀ i).val - 1 : ℕ) : ZMod M) + (1 : ZMod M) =
              (((q₀ i).val - 1 + 1 : ℕ) : ZMod M) := by push_cast; rfl
          rw [h1, show (q₀ i).val - 1 + 1 = (q₀ i).val by omega, ZMod.natCast_zmod_val]
        · simp [q', hi]
      let S_ov : Finset ℤ := Finset.Icc (-(R : ℤ) + 1) (R : ℤ)
      have hS_sub : S_ov ⊆ boxOffsets R := by
        intro x hx; rw [Finset.mem_Icc] at hx; rw [mem_boxOffsets_iff]; omega
      obtain ⟨t', ht'S, hs'⟩ := exists_occupied_slice hM_box q' (hbox_lt q') m (S := S_ov)
        (by simp only [S_ov, Int.card_Icc]; omega)
      have ht'_mem : -(R : ℤ) + 1 ≤ t' ∧ t' ≤ (R : ℤ) := Finset.mem_Icc.mp ht'S
      have ht'1_mem : t' - 1 ∈ boxOffsets R := by rw [mem_boxOffsets_iff]; omega
      have hs0 : ∀ Δ' : Fin d → ℤ, (∀ i, Δ' i ∈ boxOffsets R) → Δ' m = t' - 1 →
          (ω.pts ∩ torusCell d M (boxPoint q₀ Δ')).Nonempty := by
        intro Δ' hΔ' hΔ'm
        have hbp : boxPoint q₀ Δ' = boxPoint q' (Function.update Δ' m t') := by
          ext i; by_cases hi : i = m
          · subst hi; simp only [boxPoint, hq0_eq i, ↓reduceIte, Function.update_self, hΔ'm]
            push_cast; ring
          · simp [boxPoint, hq0_eq i, hi]
        rw [hbp]
        refine hs' (Function.update Δ' m t') (fun i ↦ ?_) (Function.update_self m t' Δ')
        by_cases hi : i = m
        · subst hi; rw [Function.update_self]; exact hS_sub ht'S
        · rw [Function.update_of_ne hi]; exact hΔ' i
      let Δ_br : Fin d → ℤ := Function.update (fun _ ↦ (0 : ℤ)) m (t' - 1)
      have hΔ_br_box (i : Fin d) : Δ_br i ∈ boxOffsets R := by
        dsimp only [Δ_br]; by_cases hi : i = m
        · subst hi; rw [Function.update_self]; exact ht'1_mem
        · rw [Function.update_of_ne hi, mem_boxOffsets_iff]; omega
      obtain ⟨w_pt, hwω, hwcell⟩ := hs0 Δ_br hΔ_br_box (Function.update_self _ _ _)
      let w : ω.pts := ⟨w_pt, hwω⟩
      have huw : (gilbertConfigGraph r ω).Reachable u w :=
        hsame_box_slices q₀ ht ht'1_mem hs hs0 hΔ hΔj hΔ_br_box (Function.update_self _ _ _)
          (u := u) (v := w) hu hwcell
      have hw_bp : boxPoint q₀ Δ_br = boxPoint q' (Function.update (fun _ ↦ (0 : ℤ)) m t') := by
        ext i; by_cases hi : i = m
        · subst hi; simp only [boxPoint, hq0_eq i, ↓reduceIte, Δ_br, Function.update_self]
          push_cast; ring
        · simp [boxPoint, hq0_eq i, hi, Δ_br]
      have hw_star : (gilbertConfigGraph r ω).connectedComponentMk w = C_star := by
        refine ih q' hq'_sum m t' (hS_sub ht'S) hs' (Function.update (fun _ ↦ (0 : ℤ)) m t')
          (fun i ↦ ?_) (Function.update_self _ _ _) w (by rwa [← hw_bp])
        by_cases hi : i = m
        · subst hi; rw [Function.update_self]; exact hS_sub ht'S
        · rw [Function.update_of_ne hi, mem_boxOffsets_iff]; omega
      exact (SimpleGraph.ConnectedComponent.eq.mpr huw).trans hw_star
  -- Find a component `C ≠ C_star`.
  have : Nonempty ω.pts := ⟨v_star⟩
  have hex_other : ∃ C : (gilbertConfigGraph r ω).ConnectedComponent, C ≠ C_star := by
    by_contra hall; push Not at hall; apply hdisconn
    exact ⟨fun u v ↦ SimpleGraph.ConnectedComponent.eq.mp ((hall _).trans (hall _).symm)⟩
  obtain ⟨C, hC_ne⟩ := hex_other
  have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  have hC_pos : 1 ≤ C.supp.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp)
  by_cases hcard1 : C.supp.ncard = 1
  · left; rw [torusNumComponents_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨C, hcard1⟩)
  · right
    have hcard2 : 2 ≤ C.supp.ncard := by omega
    obtain ⟨x₀, hx₀C⟩ := C.nonempty_supp
    obtain ⟨q₀, hq₀⟩ := exists_mem_torusCell (M := M) x₀.1
    -- Box confinement: every vertex `y ∈ C.supp` lies in `gridBox d M R q₀`.
    have hconfined : ∀ y ∈ C.supp,
        ∃ Δ : Fin d → ℤ, (∀ i, Δ i ∈ boxOffsets R) ∧ y.1 ∈ torusCell d M (boxPoint q₀ Δ) := by
      intro y hyC; by_contra hnot
      have hreach : (gilbertConfigGraph r ω).Reachable x₀ y := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀C hyC
        exact SimpleGraph.ConnectedComponent.eq.mp (hx₀C.trans hyC.symm)
      obtain ⟨w⟩ := hreach
      let L := w.length
      let vert : ℕ → ω.pts := fun s ↦ w.getVert s
      choose q hq_mem using fun s : ℕ ↦ exists_mem_torusCell (M := M) (vert s).1
      have hq0_eq : q 0 = q₀ := by
        by_contra hne
        have hv0 : vert 0 = x₀ := w.getVert_zero
        exact Set.disjoint_left.mp (pairwise_disjoint_torusCell hne) (hq_mem 0) (hv0 ▸ hq₀)
      have hqL_out : q L ∉ gridBox d M R q₀ := by
        intro hmem; rcases mem_gridBox_iff.mp hmem with ⟨Δ, hΔ, hΔeq⟩
        have hvL : vert L = y := w.getVert_length
        exact hnot ⟨Δ, hΔ, hΔeq ▸ hvL ▸ hq_mem L⟩
      have hex_exit : ∃ s : ℕ, q s ∉ gridBox d M R q₀ := ⟨L, hqL_out⟩
      let s_exit := Nat.find hex_exit
      have hs_out : q s_exit ∉ gridBox d M R q₀ := Nat.find_spec hex_exit
      have hs_le_L : s_exit ≤ L := Nat.find_min' hex_exit hqL_out
      have hs_pos : 1 ≤ s_exit := by
        by_contra h0; have hs0 : s_exit = 0 := by omega
        rw [hs0, hq0_eq] at hs_out
        exact hs_out (mem_gridBox_iff.mpr ⟨0,
          fun _ ↦ by change (0 : ℤ) ∈ boxOffsets R; rw [mem_boxOffsets_iff]; omega,
          by ext i; simp [boxPoint]⟩)
      have hprev_in (u : ℕ) (hu : u < s_exit) : q u ∈ gridBox d M R q₀ := by
        by_contra hout; exact Nat.find_min hex_exit hu hout
      let Δu : ℕ → Fin d → ℤ := fun u ↦
        if hu : u < s_exit then (mem_gridBox_iff.mp (hprev_in u hu)).choose else 0
      have hΔu_box (u : ℕ) (hu : u < s_exit) (i : Fin d) : Δu u i ∈ boxOffsets R := by
        simp only [Δu, hu, ↓reduceDIte]
        exact (mem_gridBox_iff.mp (hprev_in u hu)).choose_spec.1 i
      have hΔu_eq (u : ℕ) (hu : u < s_exit) : boxPoint q₀ (Δu u) = q u := by
        simp only [Δu, hu, ↓reduceDIte]
        exact (mem_gridBox_iff.mp (hprev_in u hu)).choose_spec.2
      have hΔ0 : Δu 0 = 0 := by
        refine boxPoint_inj_of_abs_le hM_box q₀
          (fun i ↦ abs_le.mpr (mem_boxOffsets_iff.mp (hΔu_box 0 (by omega) i)))
          (fun _ ↦ by simp) ?_
        rw [hΔu_eq 0 (by omega), hq0_eq]; ext i; simp [boxPoint]
      have hstep_all (u : ℕ) (hu : u + 1 < s_exit) (i : Fin d) :
          |Δu (u + 1) i - Δu u i| ≤ (J : ℤ) := by
        have hadj := w.adj_getVert_succ (show u < L by omega)
        have hdist : dist (vert (u + 1)).1 (vert u).1 ≤ r := by
          rw [_root_.dist_comm]; exact ((gilbertConfigGraph_adj_iff r ω _ _).mp hadj).2
        obtain ⟨δ, hδ_le, hδ_eq⟩ :=
          exists_zmod_offset_of_dist_le hMr_hi (hq_mem (u + 1)) (hq_mem u) hdist i
        have h1 := congrFun (hΔu_eq (u + 1) hu) i
        have h2 := congrFun (hΔu_eq u (by omega)) i
        have hmod : ((Δu (u + 1) i - Δu u i : ℤ) : ZMod M) = (δ : ZMod M) := by
          have h3 : q₀ i + (Δu (u + 1) i : ZMod M) =
              q₀ i + (Δu u i : ZMod M) + (δ : ZMod M) := by
            rw [← h1, ← h2] at hδ_eq; exact hδ_eq
          have h4 : (Δu (u + 1) i : ZMod M) = (Δu u i : ZMod M) + (δ : ZMod M) :=
            add_left_cancel (a := q₀ i) (by rw [← add_assoc]; exact h3)
          push_cast; rw [h4]; ring
        have ha1 := mem_boxOffsets_iff.mp (hΔu_box (u + 1) hu i)
        have ha2 := mem_boxOffsets_iff.mp (hΔu_box u (by omega) i)
        have heq := zmod_intCast_inj_of_abs_le (B := 2 * R + J) (by omega)
          (by rw [abs_le]; constructor <;> omega)
          (by have := abs_le.mp hδ_le; rw [abs_le]; constructor <;> omega) hmod
        rw [heq]; exact hδ_le
      -- Exit step from `s_exit - 1` to `s_exit`: find an exiting coordinate `i₀`.
      have hadj_exit : (gilbertConfigGraph r ω).Adj (vert (s_exit - 1)) (vert s_exit) := by
        have h1 := w.adj_getVert_succ (show s_exit - 1 < L by omega)
        rwa [show s_exit - 1 + 1 = s_exit by omega] at h1
      have hdist_exit : dist (vert s_exit).1 (vert (s_exit - 1)).1 ≤ r := by
        rw [_root_.dist_comm]; exact ((gilbertConfigGraph_adj_iff r ω _ _).mp hadj_exit).2
      choose δ_exit hδ_exit_le hδ_exit_eq using
        exists_zmod_offset_of_dist_le hMr_hi (hq_mem s_exit) (hq_mem (s_exit - 1)) hdist_exit
      let Δ_exit : Fin d → ℤ := fun i ↦ Δu (s_exit - 1) i + δ_exit i
      have hΔ_exit_bp : boxPoint q₀ Δ_exit = q s_exit := by
        ext i; have h2 := congrFun (hΔu_eq (s_exit - 1) (by omega)) i
        simp only [boxPoint, Δ_exit]; push_cast; rw [← add_assoc]
        change boxPoint q₀ (Δu (s_exit - 1)) i + (δ_exit i : ZMod M) = q s_exit i
        rw [h2, hδ_exit_eq i]
      have hex_coord : ∃ i₀ : Fin d, Δ_exit i₀ ∉ boxOffsets R := by
        by_contra hall; push Not at hall
        exact hs_out (mem_gridBox_iff.mpr ⟨Δ_exit, hall, hΔ_exit_bp⟩)
      obtain ⟨i₀, hi₀_out⟩ := hex_coord
      have hfar : (K - 1) * J ≤ Int.natAbs (Δu (s_exit - 1) i₀) := by
        rw [mem_boxOffsets_iff] at hi₀_out
        have habs_exit : (R : ℤ) + 1 ≤ |Δ_exit i₀| := by
          rw [le_abs]; by_cases hpos : Δ_exit i₀ ≤ (R : ℤ) <;> [right; left] <;> omega
        have htri : |Δ_exit i₀| ≤ |Δu (s_exit - 1) i₀| + (J : ℤ) := by
          dsimp only [Δ_exit]
          exact (abs_add_le _ _).trans (by linarith [hδ_exit_le i₀])
        have hnat_z : (((K - 1) * J : ℕ) : ℤ) ≤ (Int.natAbs (Δu (s_exit - 1) i₀) : ℤ) := by
          have ha : (Int.natAbs (Δu (s_exit - 1) i₀) : ℤ) = |Δu (s_exit - 1) i₀| :=
            Int.natCast_natAbs _
          have hsub : (K - 1) * J + J = K * J := by
            have : (K - 1 + 1) * J = K * J := by rw [Nat.sub_add_cancel (by omega)]
            linarith
          have hsub_z : (((K - 1) * J : ℕ) : ℤ) + (J : ℤ) = (K * J : ℕ) := by exact_mod_cast hsub
          have hR_z : (R : ℤ) = (K * J : ℕ) + (K : ℤ) := by exact_mod_cast hR
          omega
        exact_mod_cast hnat_z
      have hbins (m : Fin K) : ∃ u ≤ s_exit - 1,
          m.val * J ≤ Int.natAbs (Δu u i₀) ∧ Int.natAbs (Δu u i₀) < (m.val + 1) * J := by
        refine discrete_ivt_bins hJ (a := fun u ↦ Δu u i₀) (by rw [hΔ0]; rfl)
          (fun u hu ↦ hstep_all u (by omega) i₀) ?_
        exact (Nat.mul_le_mul_right J (by omega : m.val ≤ K - 1)).trans hfar
      choose um hum_le hum_lo hum_hi using hbins
      have hum_lt (m : Fin K) : um m < s_exit := by have := hum_le m; omega
      obtain ⟨j₀, hj₀_ne⟩ := otherCoord hd i₀
      obtain ⟨t₀, ht₀, hslice₀⟩ := hbox_slice q₀ j₀
      have hempty_line (m : Fin K) : ∃ s ∈ boxOffsets R,
          ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update (Δu (um m)) j₀ s)) = ∅ := by
        by_contra hall; push Not at hall
        have hocc_line : ∀ s : ℤ, min (Δu (um m) j₀) t₀ ≤ s → s ≤ max (Δu (um m) j₀) t₀ →
            (ω.pts ∩ torusCell d M (boxPoint q₀ (Function.update (Δu (um m)) j₀ s))).Nonempty := by
          intro s hs1 hs2
          have hs_box : s ∈ boxOffsets R := by
            have ha := mem_boxOffsets_iff.mp (hΔu_box (um m) (hum_lt m) j₀)
            have hb := mem_boxOffsets_iff.mp ht₀
            rw [mem_boxOffsets_iff]; omega
          exact hall s hs_box
        have hΔ_target_box (i : Fin d) : Function.update (Δu (um m)) j₀ t₀ i ∈ boxOffsets R := by
          by_cases hi : i = j₀
          · subst hi; rw [Function.update_self]; exact ht₀
          · rw [Function.update_of_ne hi]; exact hΔu_box (um m) (hum_lt m) i
        obtain ⟨z_pt, hzω, hzcell⟩ := hslice₀ (Function.update (Δu (um m)) j₀ t₀)
          hΔ_target_box (Function.update_self _ _ _)
        let z : ω.pts := ⟨z_pt, hzω⟩
        have hz_star : (gilbertConfigGraph r ω).connectedComponentMk z = C_star :=
          hgiant_slice q₀ j₀ t₀ ht₀ hslice₀ (Function.update (Δu (um m)) j₀ t₀)
            hΔ_target_box (Function.update_self _ _ _) z hzcell
        have hv_mem_box : (vert (um m)).1 ∈
            torusCell d M (boxPoint q₀ (Function.update (Δu (um m)) j₀ (Δu (um m) j₀))) := by
          rw [Function.update_eq_self, hΔu_eq (um m) (hum_lt m)]; exact hq_mem (um m)
        have hreach_z : (gilbertConfigGraph r ω).Reachable (vert (um m)) z :=
          reachable_along_line hMr_lo q₀ (Δu (um m)) j₀ hocc_line hv_mem_box hzcell
        have hv_in_C : (gilbertConfigGraph r ω).connectedComponentMk (vert (um m)) = C := by
          have hreach_x0 : (gilbertConfigGraph r ω).Reachable x₀ (vert (um m)) :=
            (w.takeUntil (vert (um m)) (w.getVert_mem_support (um m))).reachable
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀C
          exact (SimpleGraph.ConnectedComponent.eq.mpr hreach_x0.symm).trans hx₀C
        exact hC_ne (hv_in_C.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach_z).trans
          hz_star))
      choose sm hsm_box hsm_empty using hempty_line
      let e : Fin K → (Fin d → ZMod M) :=
        fun m ↦ boxPoint q₀ (Function.update (Δu (um m)) j₀ (sm m))
      have he_maps : Finset.univ.image e ⊆ emptyCellsInBox d M R q₀ ω := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨m, _, rfl⟩
        simp only [emptyCellsInBox, Finset.mem_filter]
        refine ⟨mem_gridBox_iff.mpr ⟨Function.update (Δu (um m)) j₀ (sm m), fun i ↦ ?_, rfl⟩,
          hsm_empty m⟩
        by_cases hi : i = j₀
        · subst hi; rw [Function.update_self]; exact hsm_box m
        · rw [Function.update_of_ne hi]; exact hΔu_box (um m) (hum_lt m) i
      have he_inj : Injective e := by
        intro m₁ m₂ heq
        have hbox (m : Fin K) (i : Fin d) : |Function.update (Δu (um m)) j₀ (sm m) i| ≤ (R : ℤ) :=
          by by_cases hi : i = j₀
             · subst hi; rw [Function.update_self]
               exact abs_le.mpr (mem_boxOffsets_iff.mp (hsm_box m))
             · rw [Function.update_of_ne hi]
               exact abs_le.mpr (mem_boxOffsets_iff.mp (hΔu_box (um m) (hum_lt m) i))
        have hΔeq := boxPoint_inj_of_abs_le hM_box q₀ (hbox m₁) (hbox m₂) heq
        have hi₀_eq : Δu (um m₁) i₀ = Δu (um m₂) i₀ := by
          simpa [Function.update_of_ne hj₀_ne] using congrFun hΔeq i₀
        have h1 := hum_lo m₁; have h2 := hum_hi m₁; have h3 := hum_lo m₂; have h4 := hum_hi m₂
        rw [hi₀_eq] at h1 h2
        exact Fin.ext (by nlinarith)
      have hcard_ge : K ≤ (emptyCellsInBox d M R q₀ ω).card := by
        have h1 : (Finset.univ.image e).card = K := by
          rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
        exact h1 ▸ Finset.card_le_card he_maps
      exact (hbox_lt q₀).not_ge hcard_ge
    -- Diameter bound on `C` from box confinement.
    refine exists_smallDiamEvent_of_small_component C hcard2 fun u huC v hvC ↦ ?_
    obtain ⟨Δ₁, hΔ₁, hu_cell⟩ := hconfined u huC
    obtain ⟨Δ₂, hΔ₂, hv_cell⟩ := hconfined v hvC
    have hoff (i : Fin d) : ∃ δ : ℤ, |δ| ≤ ((2 * R : ℕ) : ℤ) ∧
        boxPoint q₀ Δ₁ i = boxPoint q₀ Δ₂ i + (δ : ZMod M) := by
      refine ⟨Δ₁ i - Δ₂ i, ?_, by simp only [boxPoint]; push_cast; ring⟩
      have h1 := mem_boxOffsets_iff.mp (hΔ₁ i); have h2 := mem_boxOffsets_iff.mp (hΔ₂ i)
      rw [abs_le]; push_cast; constructor <;> omega
    have hsqrt_le : Real.sqrt (d : ℝ) / (M : ℝ) ≤ r / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc dist u.1 v.1
        ≤ (((2 * R : ℕ) : ℝ) + 1) * Real.sqrt (d : ℝ) / (M : ℝ) :=
          dist_le_of_zmod_offset (L := 2 * R) hoff hu_cell hv_cell
      _ = (((2 * R : ℕ) : ℝ) + 1) * (Real.sqrt (d : ℝ) / (M : ℝ)) := by ring
      _ ≤ (((2 * R : ℕ) : ℝ) + 1) * (r / 2) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ ≤ ((R : ℝ) + 1) * r := by push_cast; nlinarith

end DeterministicSliceNet

/-! ### Step 4: Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ 1-branch for all `d ≥ 2` -/

section SupercriticalConnectivity

/-- Connectivity of the Poisson random geometric graph `gilbertConfigGraph r ω` is monotone in
the connection radius `r`. -/
theorem gilbertConfigGraph_connected_mono {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {ω : PointConfig X}
    (hconn : (gilbertConfigGraph r₁ ω).Connected) :
    (gilbertConfigGraph r₂ ω).Connected := by
  have hle : gilbertConfigGraph r₁ ω ≤ gilbertConfigGraph r₂ ω := fun u v huv ↦ by
    rw [gilbertConfigGraph_adj_iff] at huv ⊢
    exact ⟨huv.1, huv.2.trans hr⟩
  have : Nonempty ω.pts := hconn.nonempty
  exact ⟨fun u v ↦ (hconn.preconnected u v).mono hle⟩

private lemma measurableSet_connected_gilbertConfigGraph {d : ℕ} (r : ℝ≥0) :
    MeasurableSet {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph (r : ℝ) ω).Connected} := by
  have heq : {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph (r : ℝ) ω).Connected} =
      {ω : PointConfig (FlatTorus d) | (torusKClusterGraph r 1 ω).Connected} := by
    ext ω; simp only [mem_ofPred_eq]
    have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
    rw [← SimpleGraph.kClusterSubgraph_one_connected_iff,
      ← torusKClusterGraph_connected_iff_kClusterSubgraph]
  rw [heq]; exact measurable_torus_kCluster_connected d r 1

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ 1-branch (`o(log log n)` regime)**
(`main.tex:479–485`): for all `d ≥ 2`, if $w(n) \to \infty$ with $w(n) = o(\log \log n)$ and
eventually $n \omega_d r_n^d = \log n + w(n)$, then
$\mathbb{P}(G(n, r_n) \text{ is connected}) \to 1$. -/
theorem tendsto_torus_connected_one_of_o_loglog {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
      atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hr_zero_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - (0 : ℝ) * Real.log (Real.log (n : ℝ)) + w n := by
    filter_upwards [hr] with n hrn; linarith
  obtain ⟨hlam_div, hr_zero, hlam_ge2, hr_pos⟩ :=
    eventually_lambda_and_radius_bounds hd1 0 hw_o hr_zero_eq
  set c_d : ℝ := 1 / (unitBallVolume d * (3 * Real.sqrt (d : ℝ)) ^ d)
  have hc_d_pos : 0 < c_d := by positivity
  let K : ℕ := max 2 (Nat.ceil (2 / c_d))
  have hK : 2 ≤ K := le_max_left _ _
  have hKc : 2 ≤ c_d * (K : ℝ) := by
    have h1 : 2 / c_d ≤ (K : ℝ) :=
      (Nat.le_ceil (2 / c_d)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / c_d)))
    linarith [(div_le_iff₀ hc_d_pos).mp h1]
  let J : ℕ := Nat.ceil (3 * Real.sqrt (d : ℝ)) + 2
  have hJ : 1 ≤ J := by omega
  let R : ℕ := K * J + K
  set R₀ : ℝ := (R : ℝ) + 1
  obtain ⟨C₁, η, _, hη_pos, hsmall_ub⟩ := prob_smallDiamEvent_le hd (by positivity : 0 < R₀)
  -- Term 1: isolated vertices vanish by Proposition 6.3 (`k = 1`).
  have hr_k1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * (((1 : ℕ) : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) + w n := by
    filter_upwards [hr] with n hrn; push_cast; linarith
  have hN1_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω}) atTop (𝓝 0) := by
    have h1sub : Tendsto (fun n : ℕ ↦
        1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | torusNumComponents (r n : ℝ) 1 ω = 0}) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_torusNumComponents_eq_zero_one hd1 le_rfl hw_top hw_o hr_k1)
    refine h1sub.congr fun n ↦ ?_
    have hcompl : {ω : PointConfig (FlatTorus d) | 1 ≤ torusNumComponents (r n : ℝ) 1 ω} =
        {ω : PointConfig (FlatTorus d) | torusNumComponents (r n : ℝ) 1 ω = 0}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; omega
    have hmeas0 : MeasurableSet
        {ω : PointConfig (FlatTorus d) | torusNumComponents (r n : ℝ) 1 ω = 0} :=
      (measurable_torusNumComponents d (r n : ℝ) 1) (measurableSet_singleton 0)
    rw [hcompl, probReal_compl_eq_one_sub hmeas0]
  -- Term 2: small-diameter components of size ≥ 2 vanish.
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | smallDiamEvent (r n : ℝ) R₀ ω}) atTop (𝓝 0) := by
    let ub (n : ℕ) : ℝ :=
      C₁ * Real.exp (-w n) + 2 * R₀ ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * η)))
    have hub_zero : Tendsto ub atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C₁ * Real.exp (-w n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C₁)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw_top))
      have h2 : Tendsto (fun n : ℕ ↦
          2 * R₀ ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * η)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * R₀ ^ d)).mul
          (tendsto_pow_log_mul_rpow_neg_geom 1 (by positivity : 0 < 2 * η))
      simpa [ub] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_zero
    filter_upwards [hr, hr_pos,
      hr_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (R₀ + 1)))),
      hlam_ge2, hlam_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hw_top.eventually (eventually_ge_atTop (0 : ℝ)),
      eventually_ge_atTop 1, hlog_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hrn hrp hrsmall hlam2 hlam_hi hw0 hn1 hlog_pos
    set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
    set Λ : ℝ := (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hR₀r : (R₀ + 1) * (r n : ℝ) < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R₀ + 1))).mp hrsmall; linarith
    have hpb := hsmall_ub (n := (n : ℝ≥0)) hrp hR₀r
      (by simpa [NNReal.coe_natCast] using (show (1 : ℝ) ≤ Λ by linarith))
    simp only [NNReal.coe_natCast] at hpb
    have hreal : P.real {ω | smallDiamEvent (r n : ℝ) R₀ ω} ≤
        C₁ * (n : ℝ) * Real.exp (-Λ) +
          R₀ ^ d * (n : ℝ) * Λ * Real.exp (-((1 + 2 * η) * Λ)) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
        0 ≤ C₁ * (n : ℝ) * Real.exp (-Λ) +
          R₀ ^ d * (n : ℝ) * Λ * Real.exp (-((1 + 2 * η) * Λ)))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hpb
    have ht1 : C₁ * (n : ℝ) * Real.exp (-Λ) = C₁ * Real.exp (-w n) := by
      have hΛeq : -Λ = -Real.log (n : ℝ) + -w n := by dsimp only [Λ]; linarith
      rw [hΛeq, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]; field_simp [hn_pos.ne']
    have hΛ_ge_log : Real.log (n : ℝ) ≤ Λ := by dsimp only [Λ]; linarith
    have hΛ_le_2log : Λ ≤ 2 * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hlam_hi
    have hexp_le : (n : ℝ) * Real.exp (-((1 + 2 * η) * Λ)) ≤ (n : ℝ) ^ (-(2 * η)) := by
      have h1 : -((1 + 2 * η) * Λ) ≤ -Real.log (n : ℝ) + -(2 * η) * Real.log (n : ℝ) := by
        nlinarith
      calc (n : ℝ) * Real.exp (-((1 + 2 * η) * Λ))
          ≤ (n : ℝ) * Real.exp (-Real.log (n : ℝ) + -(2 * η) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hn_pos.le
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * η))) := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
              Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
        _ = (n : ℝ) ^ (-(2 * η)) := by field_simp [hn_pos.ne']
    have ht2 : R₀ ^ d * (n : ℝ) * Λ * Real.exp (-((1 + 2 * η) * Λ)) ≤
        2 * R₀ ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * η))) := by
      calc R₀ ^ d * (n : ℝ) * Λ * Real.exp (-((1 + 2 * η) * Λ))
          = R₀ ^ d * (Λ * ((n : ℝ) * Real.exp (-((1 + 2 * η) * Λ)))) := by ring
        _ ≤ R₀ ^ d * ((2 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 * η))) := by gcongr
        _ = 2 * R₀ ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * η))) := by ring
    exact hreal.trans (by dsimp only [ub]; linarith)
  -- Term 3: bad-box event vanishes.
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (2 * Real.sqrt (d : ℝ) / (r n : ℝ))
  have hbad_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | badBoxEvent d (M n) R K ω}) atTop (𝓝 0) := by
    let C_box : ℝ := (2 : ℝ) ^ ((2 * R + 1) ^ d) / c_d
    have hub_zero : Tendsto (fun n : ℕ ↦ C_box * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_box)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_zero
    filter_upwards [hr, hr_pos, hr_zero.eventually (Iio_mem_nhds hsqrt_pos),
      hlam_ge2, hw_top.eventually (eventually_ge_atTop (0 : ℝ)), eventually_ge_atTop 1]
      with n hrn hrp hr_lt hlam2 hw0 hn1
    have hM_ge1 : 1 ≤ M n := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have : NeZero (M n) := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
    set Λ : ℝ := (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d
    have hM_le : (M n : ℝ) ≤ 3 * Real.sqrt (d : ℝ) / (r n : ℝ) := by
      have h1 : (M n : ℝ) < 2 * Real.sqrt (d : ℝ) / (r n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) / (r n : ℝ) := (one_le_div hrp).mpr hr_lt.le
      linarith [show 2 * Real.sqrt (d : ℝ) / (r n : ℝ) + Real.sqrt (d : ℝ) / (r n : ℝ) =
        3 * Real.sqrt (d : ℝ) / (r n : ℝ) by ring]
    have hMd_le : (M n : ℝ) ^ d ≤ (n : ℝ) / (c_d * Λ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d).trans_eq ?_
      rw [div_pow]; dsimp only [c_d, Λ]
      field_simp [hω_pos.ne', (pow_pos hrp d).ne',
        (pow_pos (by positivity : 0 < 3 * Real.sqrt (d : ℝ)) d).ne', (by linarith : Λ ≠ 0)]
    have hMd_le_n : (M n : ℝ) ^ d ≤ (n : ℝ) / c_d :=
      hMd_le.trans (div_le_div_of_nonneg_left hn_pos.le hc_d_pos (by nlinarith))
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d := by
      have hM_pos : (0 : ℝ) < (M n : ℝ) ^ d := by positivity
      have h1 : c_d * Λ ≤ (n : ℝ) / (M n : ℝ) ^ d := by
        rw [le_div_iff₀ hM_pos]
        have := (le_div_iff₀ (by positivity : 0 < c_d * Λ)).mp hMd_le; linarith
      have h2 : 2 * Λ ≤ (n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d := by
        calc 2 * Λ ≤ (c_d * (K : ℝ)) * Λ := mul_le_mul_of_nonneg_right hKc (by linarith)
          _ = (K : ℝ) * (c_d * Λ) := by ring
          _ ≤ (K : ℝ) * ((n : ℝ) / (M n : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
          _ = (n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d := by ring
      have h3 : Real.log (n : ℝ) ≤ Λ := by dsimp only [Λ]; linarith
      linarith
    have hexp_le : Real.exp (-((n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d)) ≤ ((n : ℝ)⁻¹) ^ 2 := by
      calc Real.exp (-((n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-Real.log (n : ℝ))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ = ((n : ℝ)⁻¹) ^ 2 := by rw [Real.exp_neg, Real.exp_log hn_pos]
    have hpb := prob_badBoxEvent_le (d := d) (M := M n) (R := R) (K := K) hd1 (n : ℝ≥0)
    simp only [NNReal.coe_natCast] at hpb
    have hreal : P.real {ω | badBoxEvent d (M n) R K ω} ≤
        (M n : ℝ) ^ d * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
          Real.exp (-((n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d)) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
        0 ≤ (M n : ℝ) ^ d * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
          Real.exp (-((n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d)))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hpb
    calc P.real {ω | badBoxEvent d (M n) R K ω}
        ≤ (M n : ℝ) ^ d * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) *
            Real.exp (-((n : ℝ) * (K : ℝ) / (M n : ℝ) ^ d)) := hreal
      _ ≤ ((n : ℝ) / c_d) * ((2 : ℝ) ^ ((2 * R + 1) ^ d)) * ((n : ℝ)⁻¹) ^ 2 := by gcongr
      _ = C_box * (n : ℝ)⁻¹ := by dsimp only [C_box]; field_simp [hn_pos.ne', hc_d_pos.ne']
  -- Combine the three error events via the deterministic slice-net implication.
  have hdisconn_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | ¬ (gilbertConfigGraph (r n : ℝ) ω).Connected}) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | badBoxEvent d (M n) R K ω} +
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω} +
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | smallDiamEvent (r n : ℝ) R₀ ω}) atTop (𝓝 0) := by
      simpa using (hbad_zero.add hN1_zero).add hsmall_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
    have hthresh : 0 < min (Real.sqrt (d : ℝ))
        (2 * Real.sqrt (d : ℝ) / ((4 * (R + J + 2) : ℕ) : ℝ)) := by positivity
    filter_upwards [hr_pos, hr_zero.eventually (Iio_mem_nhds hthresh)] with n hrp hr_lt
    have hr_lt1 : (r n : ℝ) < Real.sqrt (d : ℝ) := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_lt2 : (r n : ℝ) < 2 * Real.sqrt (d : ℝ) / ((4 * (R + J + 2) : ℕ) : ℝ) :=
      lt_of_lt_of_le hr_lt (min_le_right _ _)
    have hM_large : 4 * (R + J + 2) ≤ M n := by
      have h1 : ((4 * (R + J + 2) : ℕ) : ℝ) < 2 * Real.sqrt (d : ℝ) / (r n : ℝ) :=
        (lt_div_iff₀ hrp).mpr (by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((4 * (R + J + 2) : ℕ) : ℝ))).mp hr_lt2
          linarith)
      exact_mod_cast (h1.le.trans (Nat.le_ceil _))
    have : NeZero (M n) := ⟨by omega⟩
    have hMr_lo : 2 * Real.sqrt (d : ℝ) ≤ (M n : ℝ) * (r n : ℝ) :=
      (div_le_iff₀ hrp).mp (Nat.le_ceil _)
    have hMr_hi : (M n : ℝ) * (r n : ℝ) + 2 ≤ (J : ℝ) := by
      have h1 : (M n : ℝ) < 2 * Real.sqrt (d : ℝ) / (r n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (M n : ℝ) * (r n : ℝ) < 3 * Real.sqrt (d : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right h1 hrp
        rw [add_mul, div_mul_cancel₀ _ hrp.ne', one_mul] at hmul; linarith
      have h3 : 3 * Real.sqrt (d : ℝ) ≤ (Nat.ceil (3 * Real.sqrt (d : ℝ)) : ℝ) := Nat.le_ceil _
      dsimp only [J]; push_cast; linarith
    have hsub : {ω : PointConfig (FlatTorus d) | ¬ (gilbertConfigGraph (r n : ℝ) ω).Connected} ⊆
        ({ω | badBoxEvent d (M n) R K ω} ∪ {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω}) ∪
          {ω | smallDiamEvent (r n : ℝ) R₀ ω} := by
      intro ω hdis
      by_cases hbad : badBoxEvent d (M n) R K ω
      · exact Or.inl (Or.inl hbad)
      · rcases exists_small_or_isolated_component_of_not_badBoxEvent hd hK hJ rfl hM_large
          hrp.le hMr_lo hMr_hi hbad hdis with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
    calc P.real {ω | ¬ (gilbertConfigGraph (r n : ℝ) ω).Connected}
        ≤ P.real (({ω | badBoxEvent d (M n) R K ω} ∪
            {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω}) ∪
            {ω | smallDiamEvent (r n : ℝ) R₀ ω}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ P.real ({ω | badBoxEvent d (M n) R K ω} ∪
            {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω}) +
          P.real {ω | smallDiamEvent (r n : ℝ) R₀ ω} := measureReal_union_le _ _
      _ ≤ P.real {ω | badBoxEvent d (M n) R K ω} +
          P.real {ω | 1 ≤ torusNumComponents (r n : ℝ) 1 ω} +
          P.real {ω | smallDiamEvent (r n : ℝ) R₀ ω} := by
          gcongr; exact measureReal_union_le _ _
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | ¬ (gilbertConfigGraph (r n : ℝ) ω).Connected}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdisconn_zero
  refine h1sub.congr fun n ↦ ?_
  have hcompl : {ω : PointConfig (FlatTorus d) | ¬ (gilbertConfigGraph (r n : ℝ) ω).Connected} =
      {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph (r n : ℝ) ω).Connected}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_connected_gilbertConfigGraph (r n))]; ring

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ 1-branch** (`main.tex:479–485`): for ALL `d ≥ 2` and
ANY diverging sequence $w(n) \to \infty$ (without requiring $w(n) = o(\log \log n)$), if
eventually $n \omega_d r_n^d = \log n + w(n)$, then
$$\lim_{n \to \infty} \mathbb{P}(G(n, r_n) \text{ is connected}) = 1.$$ -/
theorem tendsto_torus_connected_one {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
      atTop (𝓝 1) := by
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (Real.log (n : ℝ)))
  have hs_top : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    exact (h1.comp hll_top).congr fun n ↦ (Real.sqrt_eq_rpow _).symm
  let w' : ℕ → ℝ := fun n ↦ min (w n) (s n)
  have hw'_top : Tendsto w' atTop atTop := by
    rw [Filter.tendsto_atTop] at hw_top hs_top ⊢
    intro b
    filter_upwards [hw_top b, hs_top b] with n h1 h2
    exact le_min h1 h2
  have hw'_o : Tendsto (fun n : ℕ ↦ w' n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hs_top.inv_tendsto_atTop
    · filter_upwards [hw'_top.eventually (eventually_ge_atTop (0 : ℝ)),
        hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hw0 hll
      exact div_nonneg hw0 hll.le
    · filter_upwards [hll_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
      have hsq : s n * s n = Real.log (Real.log (n : ℝ)) := Real.mul_self_sqrt hll.le
      have hs_pos : 0 < s n := Real.sqrt_pos.mpr hll
      have hdiv_eq : s n / Real.log (Real.log (n : ℝ)) = (s n)⁻¹ := by
        conv_lhs => rhs; rw [← hsq]
        rw [div_mul_eq_div_div, div_self hs_pos.ne', one_div]
      change w' n / Real.log (Real.log (n : ℝ)) ≤ (s n)⁻¹
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hll.le
  let r' : ℕ → ℝ≥0 := fun n ↦
    Real.toNNReal (((Real.log (n : ℝ) + w' n) / ((n : ℝ) * unitBallVolume d)) ^ ((d : ℝ)⁻¹))
  have hr' : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r' n : ℝ) ^ d = Real.log (n : ℝ) + w' n := by
    filter_upwards [eventually_ge_atTop 1,
      hlog_top.eventually (eventually_ge_atTop (0 : ℝ)),
      hw'_top.eventually (eventually_ge_atTop (0 : ℝ))] with n hn1 hlog hw0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    set a : ℝ := (Real.log (n : ℝ) + w' n) / ((n : ℝ) * unitBallVolume d)
    have ha_nn : 0 ≤ a := div_nonneg (add_nonneg hlog hw0) (by positivity)
    have hr'_coe : (r' n : ℝ) = a ^ ((d : ℝ)⁻¹) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg ha_nn _)
    rw [hr'_coe, ← Real.rpow_natCast, ← Real.rpow_mul ha_nn, inv_mul_cancel₀ hd_ne, Real.rpow_one]
    dsimp only [a]; field_simp [hn_pos.ne', hω_pos.ne']
  have hr'_le : ∀ᶠ n : ℕ in atTop, (r' n : ℝ) ≤ (r n : ℝ) := by
    filter_upwards [hr, hr', eventually_ge_atTop 1] with n hrn hr'n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : (r' n : ℝ) ^ d ≤ (r n : ℝ) ^ d := by
      have hmul : (n : ℝ) * unitBallVolume d * (r' n : ℝ) ^ d ≤
          (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d := by
        rw [hr'n, hrn]; linarith [min_le_left (w n) (s n)]
      exact le_of_mul_le_mul_left hmul (mul_pos hn_pos hω_pos)
    by_contra hgt
    exact not_lt.mpr hpow (pow_lt_pow_left₀ (not_le.mp hgt) (NNReal.coe_nonneg (r n)) (by omega))
  have h1 := tendsto_torus_connected_one_of_o_loglog hd hw'_top hw'_o hr'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d))))
  filter_upwards [hr'_le] with n hle
  exact measureReal_mono (fun ω hconn ↦ gilbertConfigGraph_connected_mono hle hconn)
    (measure_ne_top _ _)

end SupercriticalConnectivity

end Papers.arxiv_2310_00350
