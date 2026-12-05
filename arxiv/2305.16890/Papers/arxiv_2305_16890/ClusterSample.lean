module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
public import Papers.arxiv_2305_16890.Duality
public import Papers.arxiv_2305_16890.WeightedPMF
public import Papers.arxiv_2305_16890.UniformConv

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map

/-!
# Voronoi Partition and Per-Cluster Importance Sampling

This module proves **Theorem 3** (`focs22_assignment_coreset`, `main.tex:414-424`, citing
`[focs22]`) and **Theorem 4** (`consS_theorem`, `main.tex:428-439`)
unconditionally under standard Lean axioms.

## Proof Architecture
1. Run boosted `k`-means++ (`KMeansPP`) to obtain a bicriteria seed `B ⊆ X` (`|B| ≤ k`, cost
   `≤ β(z, k) · OPT_unconstrained`) and assign every `x ∈ X` to its nearest seed `owner x ∈ B`
   in `O(k · |X|)` metric queries (`assignVoronoiListProg`).
2. Inside each Voronoi cluster `A_b = {x ∈ X | owner x = b}`, draw `m` IID samples from the
   importance distribution `p_b(x) = (1/2) w(x)/W_b + (1/2) w(x) d(x, b)^z / Φ_b` and rescale the
   importance weights so the cluster's total weight equals `W_b` identically.
3. Combine strong Kantorovich duality + truncated costs (`Duality.lean`), Hoeffding concentration
   for the rescaling ratio (`Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`), and our
   uniform convergence theorem for bounded union-of-sublevel families (`UniformConv.lean`) to prove
   Theorem 3 for any fixed `C` and all valid `Γ`, then union-bound over `J^k` for Theorem 4.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-! ## Section 1: Voronoi Partition Oracle Program -/

/-- Query nearest point in nonempty `B` together with its exact distance (`cost ≤ |B|`). -/
noncomputable def nearestPairProg {𝒳 : Type u} (x : 𝒳) (B : Finset 𝒳) (hB : B.Nonempty) :
    MetricProg 𝒳 (𝒳 × ℝ) :=
  match hL : B.toList with
  | [] => absurd (Finset.toList_eq_nil.mp hL) hB.ne_empty
  | y₀ :: rest => MetricProg.nearestInList x y₀ rest

private theorem nearestPairProg_cost {𝒳 : Type u} [MetricSpace 𝒳] (x : 𝒳) (B : Finset 𝒳)
    (hB : B.Nonempty) :
    (nearestPairProg x B hB).cost = B.card := by
  unfold nearestPairProg
  split
  · rename_i hL
    exact absurd (Finset.toList_eq_nil.mp hL) hB.ne_empty
  · rename_i y₀ rest hL
    rw [MetricProg.nearestInList_cost]
    have := congrArg List.length hL
    rw [Finset.length_toList, List.length_cons] at this
    omega

private theorem nearestPairProg_eval {𝒳 : Type u} [MetricSpace 𝒳] (x : 𝒳) (B : Finset 𝒳)
    (hB : B.Nonempty) :
    ∃ p : 𝒳 × ℝ, (nearestPairProg x B hB).eval = PMF.pure p ∧
      p.1 ∈ B ∧ p.2 = dist x p.1 ∧ ∀ b ∈ B, p.2 ≤ dist x b := by
  unfold nearestPairProg
  split
  · rename_i hL
    exact absurd (Finset.toList_eq_nil.mp hL) hB.ne_empty
  · rename_i y₀ rest hL
    obtain ⟨p, heval, hmem, hdist, hmin⟩ := MetricProg.nearestInList_eval x y₀ rest
    refine ⟨p, heval, ?_, hdist, ?_⟩
    · exact Finset.mem_toList.mp (hL.symm ▸ hmem)
    · intro b hb
      exact hmin b (hL ▸ Finset.mem_toList.mpr hb)

/-- Assign every point in list `L` to its nearest seed in `B` (`cost ≤ L.length * B.card`). -/
noncomputable def assignVoronoiListProg {𝒳 : Type u} [DecidableEq 𝒳] (B : Finset 𝒳)
    (hB : B.Nonempty) : List 𝒳 → MetricProg 𝒳 (𝒳 → 𝒳 × ℝ)
  | [] => .ret fun _ ↦ (hB.choose, 0)
  | x :: xs =>
      (nearestPairProg x B hB).bind fun px ↦
        (assignVoronoiListProg B hB xs).map fun f y ↦ if y = x then px else f y

theorem assignVoronoiListProg_cost {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (B : Finset 𝒳) (hB : B.Nonempty) (L : List 𝒳) :
    (assignVoronoiListProg B hB L).cost ≤ L.length * B.card := by
  induction L with
  | nil => simp [assignVoronoiListProg]
  | cons x xs ih =>
    simp only [assignVoronoiListProg, List.length_cons]
    have hbind := MetricProg.cost_bind_le (B := xs.length * B.card) (nearestPairProg x B hB)
      (fun px ↦ (assignVoronoiListProg B hB xs).map fun f y ↦ if y = x then px else f y)
      (fun _ ↦ by rw [MetricProg.cost_map_eq]; exact ih)
    rw [nearestPairProg_cost] at hbind
    calc
      ((nearestPairProg x B hB).bind fun px ↦
          (assignVoronoiListProg B hB xs).map fun f y ↦ if y = x then px else f y).cost
          ≤ B.card + xs.length * B.card := hbind
      _ = (xs.length + 1) * B.card := by ring

theorem assignVoronoiListProg_eval {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (B : Finset 𝒳) (hB : B.Nonempty) (L : List 𝒳) :
    ∃ f : 𝒳 → 𝒳 × ℝ, (assignVoronoiListProg B hB L).eval = PMF.pure f ∧
      ∀ x ∈ L, (f x).1 ∈ B ∧ (f x).2 = dist x (f x).1 ∧ ∀ b ∈ B, (f x).2 ≤ dist x b := by
  induction L with
  | nil =>
    exact ⟨fun _ ↦ (hB.choose, 0), by simp [assignVoronoiListProg], fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    obtain ⟨px, hpx_eval, hpx_mem, hpx_dist, hpx_min⟩ := nearestPairProg_eval x B hB
    obtain ⟨f, hf_eval, hf_spec⟩ := ih
    refine ⟨fun y ↦ if y = x then px else f y, ?_, ?_⟩
    · simp only [assignVoronoiListProg, MetricProg.eval_bind, MetricProg.eval_map, hpx_eval,
        PMF.pure_bind, hf_eval, PMF.pure_map]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · simp only [↓reduceIte]
        exact ⟨hpx_mem, hpx_dist, hpx_min⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte]; exact ⟨hpx_mem, hpx_dist, hpx_min⟩
        · simp only [hyx, ↓reduceIte]; exact hf_spec y hys

/-! ## Section 2: Cluster Importance Distribution and Weight Rescaling -/

/-- Cluster importance distribution
`p(x) = (1 / 2) * w(x) / W + (1 / 2) * w(x) * d(x) / Φ` on cluster `A`. -/
noncomputable def clusterImpPMF {𝒳 : Type*} (A : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hW : 0 < ∑ x ∈ A, w x) (d : 𝒳 → ℝ) (hd : ∀ x ∈ A, 0 ≤ d x)
    (hΦ : 0 < ∑ x ∈ A, (w x : ℝ) * d x) : PMF 𝒳 :=
  let W : ℝ := ∑ x ∈ A, (w x : ℝ)
  let Φ : ℝ := ∑ x ∈ A, (w x : ℝ) * d x
  let wImp : 𝒳 → ℝ≥0 := fun x ↦
    Real.toNNReal ((w x : ℝ) / (2 * W) + (w x : ℝ) * d x / (2 * Φ))
  have hWpos : 0 < W := by
    dsimp only [W]; rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hW
  have hΦpos : 0 < Φ := hΦ
  have hsum_one : ∑ x ∈ A, (wImp x : ℝ) = 1 := by
    have hpt : ∀ x ∈ A, (wImp x : ℝ) = (w x : ℝ) / (2 * W) + (w x : ℝ) * d x / (2 * Φ) :=
      fun x hx ↦ Real.coe_toNNReal _ (add_nonneg (div_nonneg (NNReal.coe_nonneg _) (by positivity))
        (div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hd x hx)) (by positivity)))
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    change W / (2 * W) + Φ / (2 * Φ) = 1
    field_simp [hWpos.ne', hΦpos.ne']
    ring
  have hwImp_pos : 0 < ∑ x ∈ A, wImp x := by
    rw [← NNReal.coe_pos, NNReal.coe_sum, hsum_one]
    norm_num
  weightedPMF A wImp hwImp_pos

private theorem clusterImpPMF_apply_toReal {𝒳 : Type*} [DecidableEq 𝒳]
    {A : Finset 𝒳} {w : 𝒳 → ℝ≥0} (hW : 0 < ∑ x ∈ A, w x)
    {d : 𝒳 → ℝ} (hd : ∀ x ∈ A, 0 ≤ d x) (hΦ : 0 < ∑ x ∈ A, (w x : ℝ) * d x) (x : 𝒳) :
    ((clusterImpPMF A w hW d hd hΦ) x).toReal =
      if x ∈ A then
        (w x : ℝ) / (2 * ∑ y ∈ A, (w y : ℝ)) +
        (w x : ℝ) * d x / (2 * ∑ y ∈ A, (w y : ℝ) * d y)
      else 0 := by
  unfold clusterImpPMF
  dsimp only
  rw [weightedPMF_apply_toReal]
  have hWpos : (0 : ℝ) < ∑ y ∈ A, (w y : ℝ) := by
    rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hW
  have hsum_one : ∑ y ∈ A,
      ((Real.toNNReal ((w y : ℝ) / (2 * ∑ u ∈ A, (w u : ℝ)) +
        (w y : ℝ) * d y / (2 * ∑ u ∈ A, (w u : ℝ) * d u)) : ℝ≥0) : ℝ) = 1 := by
    have hpt : ∀ y ∈ A,
        ((Real.toNNReal ((w y : ℝ) / (2 * ∑ u ∈ A, (w u : ℝ)) +
          (w y : ℝ) * d y / (2 * ∑ u ∈ A, (w u : ℝ) * d u)) : ℝ≥0) : ℝ) =
        (w y : ℝ) / (2 * ∑ u ∈ A, (w u : ℝ)) +
          (w y : ℝ) * d y / (2 * ∑ u ∈ A, (w u : ℝ) * d u) := fun y hy ↦
      Real.coe_toNNReal _ (add_nonneg (div_nonneg (NNReal.coe_nonneg _) (by positivity))
        (div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hd y hy)) (by positivity)))
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    field_simp [hWpos.ne', hΦ.ne']
    ring
  split_ifs with hx
  · rw [hsum_one, div_one, Real.coe_toNNReal]
    exact add_nonneg (div_nonneg (NNReal.coe_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hd x hx)) (by positivity))
  · rfl

private theorem mem_support_clusterImpPMF {𝒳 : Type*}
    {A : Finset 𝒳} {w : 𝒳 → ℝ≥0} {hW : 0 < ∑ x ∈ A, w x}
    {d : 𝒳 → ℝ} {hd : ∀ x ∈ A, 0 ≤ d x} {hΦ : 0 < ∑ x ∈ A, (w x : ℝ) * d x} {x : 𝒳}
    (hx : x ∈ (clusterImpPMF A w hW d hd hΦ).support) :
    x ∈ A ∧ 0 < w x ∧ 0 < ((clusterImpPMF A w hW d hd hΦ) x).toReal := by
  classical
  have hxA : x ∈ A := mem_of_mem_support_weightedPMF hx
  have hne0 : (clusterImpPMF A w hW d hd hΦ) x ≠ 0 := (PMF.mem_support_iff _ x).mp hx
  have hp_pos : 0 < ((clusterImpPMF A w hW d hd hΦ) x).toReal :=
    ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ x)
  have hwx_pos : 0 < w x := by
    by_contra h0
    push Not at h0
    have hw0 : w x = 0 := le_antisymm h0 bot_le
    rw [clusterImpPMF_apply_toReal] at hp_pos
    simp only [hxA, ↓reduceIte, hw0, NNReal.coe_zero, zero_div, zero_mul, add_zero] at hp_pos
    exact lt_irrefl 0 hp_pos
  exact ⟨hxA, hwx_pos, hp_pos⟩

/-- Build a rescaled weighted subset from `m` IID draws `v : Fin m → 𝒳` from `p`, normalized so its
total weight equals `W = ∑ x ∈ A, w x` identically. -/
noncomputable def rescaledSampleSubset {𝒳 : Type*} [DecidableEq 𝒳]
    (A : Finset 𝒳) (w : 𝒳 → ℝ≥0) (p : PMF 𝒳) {m : ℕ} (v : Fin m → 𝒳) : WeightedSubset 𝒳 :=
  let W : ℝ := ∑ x ∈ A, (w x : ℝ)
  let uRaw : Fin m → ℝ := fun r ↦
    if 0 < (p (v r)).toReal then (w (v r) : ℝ) / ((m : ℝ) * (p (v r)).toReal) else 0
  let rawTotal : ℝ := ∑ r : Fin m, uRaw r
  let uScaled : Fin m → ℝ≥0 := fun r ↦
    if 0 < rawTotal then Real.toNNReal ((W / rawTotal) * uRaw r) else 0
  ⟨Finset.univ.image v, fun y ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ v r = y), uScaled r⟩

private theorem rescaledSampleSubset_spec {𝒳 : Type*} [DecidableEq 𝒳]
    {A : Finset 𝒳} {w : 𝒳 → ℝ≥0} (hW : 0 < ∑ x ∈ A, w x)
    {d : 𝒳 → ℝ} (hd : ∀ x ∈ A, 0 ≤ d x) (hΦ : 0 < ∑ x ∈ A, (w x : ℝ) * d x)
    {m : ℕ} (hm : 0 < m) {v : Fin m → 𝒳}
    (hv : ∀ r : Fin m, v r ∈ (clusterImpPMF A w hW d hd hΦ).support) :
    let p := clusterImpPMF A w hW d hd hΦ
    let T := rescaledSampleSubset A w p v
    let W : ℝ := ∑ x ∈ A, (w x : ℝ)
    let uRaw : Fin m → ℝ := fun r ↦ (w (v r) : ℝ) / ((m : ℝ) * (p (v r)).toReal)
    let rawTotal : ℝ := ∑ r : Fin m, uRaw r
    0 < rawTotal ∧
    T.points ⊆ A ∧
    T.points.card ≤ m ∧
    (∀ y ∉ T.points, T.weight y = 0) ∧
    (∑ y ∈ T.points, T.weight y = ∑ x ∈ A, w x) ∧
    (∀ g : 𝒳 → ℝ, ∑ y ∈ T.points, (T.weight y : ℝ) * g y =
      (W / rawTotal) * ∑ r : Fin m, uRaw r * g (v r)) := by
  intro p T W uRaw rawTotal
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hWpos : 0 < W := by dsimp only [W]; rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hW
  have hv_mem : ∀ r : Fin m, v r ∈ A ∧ 0 < w (v r) ∧ 0 < (p (v r)).toReal := fun r ↦
    mem_support_clusterImpPMF (hv r)
  have huRaw_pos : ∀ r : Fin m, 0 < uRaw r := fun r ↦
    div_pos (NNReal.coe_pos.mpr (hv_mem r).2.1) (mul_pos hm_pos (hv_mem r).2.2)
  have hrawTotal_pos : 0 < rawTotal :=
    Finset.sum_pos (fun r _ ↦ huRaw_pos r) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  have hT_sub : T.points ⊆ A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact (hv_mem r).1
  have hT_card : T.points.card ≤ m := by
    simpa [T, rescaledSampleSubset, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := v)
  have hT_zero : ∀ y ∉ T.points, T.weight y = 0 := by
    intro y hy
    change ∑ r ∈ Finset.univ.filter (fun r ↦ v r = y), _ = 0
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    exfalso
    apply hy
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
  have hsum_g : ∀ g : 𝒳 → ℝ, ∑ y ∈ T.points, (T.weight y : ℝ) * g y =
      (W / rawTotal) * ∑ r : Fin m, uRaw r * g (v r) := by
    intro g
    have huScaled_coe : ∀ r : Fin m,
        ((if 0 < rawTotal then Real.toNNReal ((W / rawTotal) * uRaw r) else 0 : ℝ≥0) : ℝ) =
        (W / rawTotal) * uRaw r := fun r ↦ by
      simp only [hrawTotal_pos, ↓reduceIte]
      exact Real.coe_toNNReal _ (mul_nonneg (div_nonneg hWpos.le hrawTotal_pos.le)
        (huRaw_pos r).le)
    have hT_w_eq : ∀ y : 𝒳, (T.weight y : ℝ) =
        ∑ r ∈ Finset.univ.filter (fun r ↦ v r = y), (W / rawTotal) * uRaw r := fun y ↦ by
      unfold T rescaledSampleSubset
      dsimp only
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrp : 0 < (p (v r)).toReal := (hv_mem r).2.2
      have hraw_eq : (∑ r' : Fin m, if 0 < (p (v r')).toReal then
          (w (v r') : ℝ) / ((m : ℝ) * (p (v r')).toReal) else 0) = rawTotal :=
        Finset.sum_congr rfl fun r' _ ↦ by simp only [(hv_mem r').2.2, ↓reduceIte]; rfl
      simp only [hraw_eq, hrawTotal_pos, hrp, ↓reduceIte]
      exact Real.coe_toNNReal _ (mul_nonneg (div_nonneg hWpos.le hrawTotal_pos.le)
        (huRaw_pos r).le)
    calc
      ∑ y ∈ T.points, (T.weight y : ℝ) * g y
          = ∑ y ∈ Finset.univ.image v,
              (∑ r ∈ Finset.univ.filter (fun r ↦ v r = y), (W / rawTotal) * uRaw r) * g y := by
        refine Finset.sum_congr rfl fun y _ ↦ by rw [hT_w_eq y]
      _ = ∑ y ∈ Finset.univ.image v,
            ∑ r ∈ Finset.univ.filter (fun r ↦ v r = y), (W / rawTotal) * uRaw r * g (v r) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      _ = ∑ r : Fin m, (W / rawTotal) * uRaw r * g (v r) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := Finset.univ.image v)
          (fun r _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ r))]
      _ = (W / rawTotal) * ∑ r : Fin m, uRaw r * g (v r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hW_eq : ∑ y ∈ T.points, T.weight y = ∑ x ∈ A, w x := by
    rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_sum]
    have h1 := hsum_g (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]
    exact div_mul_cancel₀ W hrawTotal_pos.ne'
  exact ⟨hrawTotal_pos, hT_sub, hT_card, hT_zero, hW_eq, hsum_g⟩

/-! ## Section 3: Single-Cluster Dual Discrepancy Bound -/

/-- **Single-cluster concentration theorem**: drawing `m` IID samples from `clusterImpPMF` on a
Voronoi cluster `A_b` (with `W_b > 0` and `Φ_b > 0`) yields a rescaled weighted subset `T_b` whose
dual discrepancy against `A_b` is uniformly at most `3 * η * (2 * truncBoundConst z (ε/4) * Φ_b)`
across ALL dual vectors `lam : Fin k → ℝ`, with failure probability at most `δ_cl`. -/
private theorem single_cluster_dual_prob_bad_le {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {z k m : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k) (hm : 0 < m)
    {ε η δ_cl : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hδcl : 0 < δ_cl)
    (A : Finset 𝒳) (b : 𝒳) (w : 𝒳 → ℝ≥0) (hW : 0 < ∑ x ∈ A, w x)
    (hΦ : 0 < ∑ x ∈ A, (w x : ℝ) * dist x b ^ z)
    (C : Fin k → 𝒳)
    (hm_rad : let M := Nat.ceil (8 / η) + 1
      Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)) ≤ η / 8 ∧
      Real.sqrt (Real.log (2 * (M : ℝ) / (δ_cl / 2)) / (2 * (m : ℝ))) ≤ η / 8)
    (hm_hoeff : 2 * Real.exp (-((m : ℝ) * (η / 2) ^ 2) / 2) ≤ δ_cl / 2) :
    let d : 𝒳 → ℝ := fun x ↦ dist x b ^ z
    have hd : ∀ x ∈ A, 0 ≤ d x := fun _ _ ↦ by positivity
    let p := clusterImpPMF A w hW d hd hΦ
    let Φ : ℝ := ∑ x ∈ A, (w x : ℝ) * dist x b ^ z
    let B_b : ℝ := 2 * truncBoundConst z (ε / 4) * Φ
    let Δ : (Fin k → ℝ) → 𝒳 → ℝ := fun lam x ↦
      dualMin hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam x -
      dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam b
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      { v : Fin m → 𝒳 | ∃ lam : Fin k → ℝ,
        3 * η * B_b <
          |(∑ x ∈ A, (w x : ℝ) * Δ lam x) -
            (∑ y ∈ (rescaledSampleSubset A w p v).points,
              ((rescaledSampleSubset A w p v).weight y : ℝ) * Δ lam y)| }).toReal ≤ δ_cl := by
  intro d hd p Φ B_b Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hWpos : (0 : ℝ) < ∑ x ∈ A, (w x : ℝ) := by
    rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hW
  set W : ℝ := ∑ x ∈ A, (w x : ℝ)
  have hKpos : 0 < truncBoundConst z (ε / 4) := truncBoundConst_pos (by positivity)
  have hBb_pos : 0 < B_b := by positivity
  -- Restrict `p` to `A_pos = { x ∈ A | 0 < w x }` so `0 < w x` and `0 < (p x).toReal` everywhere
  let A_pos : Finset 𝒳 := A.filter fun x ↦ 0 < w x
  let Z := { x : 𝒳 // x ∈ A_pos }
  have hp_zero_of_not_mem : ∀ {x : 𝒳}, x ∉ A_pos → p x = 0 := by
    intro x hx
    by_contra hne
    have hsup := mem_support_clusterImpPMF ((PMF.mem_support_iff p x).mpr hne)
    exact hx (Finset.mem_filter.mpr ⟨hsup.1, hsup.2.1⟩)
  have hp_Z_pos : ∀ z₀ : Z, 0 < (p z₀.1).toReal := fun z₀ ↦ by
    have hzA : z₀.1 ∈ A := (Finset.mem_filter.mp z₀.2).1
    have hzw : 0 < w z₀.1 := (Finset.mem_filter.mp z₀.2).2
    rw [clusterImpPMF_apply_toReal]
    simp only [hzA, ↓reduceIte]
    have hwz : (0 : ℝ) < (w z₀.1 : ℝ) := NNReal.coe_pos.mpr hzw
    have h1 : 0 < (w z₀.1 : ℝ) / (2 * W) := div_pos hwz (by positivity)
    have h2 : 0 ≤ (w z₀.1 : ℝ) * d z₀.1 / (2 * Φ) :=
      div_nonneg (mul_nonneg hwz.le (hd z₀.1 hzA)) (by positivity)
    linarith
  have hp_Z_mem : ∀ z₀ : Z, z₀.1 ∈ p.support := fun z₀ ↦ by
    rw [PMF.mem_support_iff]
    intro h0
    have := hp_Z_pos z₀
    rw [h0, ENNReal.toReal_zero] at this
    exact lt_irrefl 0 this
  have hsum_A_pos : ∀ f : 𝒳 → ℝ,
      ∑ z₀ : Z, (w z₀.1 : ℝ) * f z₀.1 = ∑ x ∈ A, (w x : ℝ) * f x := fun f ↦ by
    rw [Finset.sum_coe_sort A_pos (fun x ↦ (w x : ℝ) * f x)]
    refine Finset.sum_subset (Finset.filter_subset _ A) fun x hx hnot ↦ ?_
    have hw0 : w x = 0 := by
      have : ¬ 0 < w x := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
      exact le_antisymm (not_lt.mp this) bot_le
    simp [hw0]
  let D : PMF Z := ⟨fun z₀ ↦ p z₀.1, by
    have hsum : ∑ z₀ : Z, p z₀.1 = 1 := by
      rw [Finset.sum_coe_sort A_pos p, ← PMF.tsum_coe p, tsum_eq_sum (s := A_pos)]
      intro x hx
      exact hp_zero_of_not_mem hx
    exact hsum ▸ hasSum_fintype _⟩
  have hD_apply : ∀ z₀ : Z, D z₀ = p z₀.1 := fun _ ↦ rfl
  have hD_map : D.map Subtype.val = p := by
    ext x
    rw [PMF.map_apply]
    by_cases hx : x ∈ A_pos
    · rw [tsum_eq_single (⟨x, hx⟩ : Z)]
      · simp [hD_apply]
      · intro z₀ hz₀
        have hne : x ≠ z₀.1 := fun h ↦ hz₀ (Subtype.ext h.symm)
        simp [hne]
    · rw [hp_zero_of_not_mem hx]
      simp only [tsum_eq_zero_iff, ite_eq_right_iff]
      intro z₀ hxz
      exact absurd (hxz ▸ z₀.2) hx
  have hmap_iid : (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).map (fun s i ↦ (s i).1) =
      Cslib.Probability.PMF.iid p m := by
    rw [← Cslib.Probability.PMF.iid_eq_pi, ← Cslib.Probability.PMF.iid_map, hD_map]
  -- Event 1 (Hoeffding): rescaling factor `rawTotal / W` stays within `η` of `1`
  let fW : Z → ℝ := fun z₀ ↦ (w z₀.1 : ℝ) / (2 * W * (p z₀.1).toReal)
  have hfW_le1 : ∀ z₀ : Z, |fW z₀| ≤ 1 := fun z₀ ↦ by
    have hzA : z₀.1 ∈ A := (Finset.mem_filter.mp z₀.2).1
    have hp_ge : (w z₀.1 : ℝ) / (2 * W) ≤ (p z₀.1).toReal := by
      rw [clusterImpPMF_apply_toReal]
      simp only [hzA, ↓reduceIte]
      have : 0 ≤ (w z₀.1 : ℝ) * d z₀.1 / (2 * Φ) :=
        div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hd z₀.1 hzA)) (by positivity)
      linarith
    have hnn : 0 ≤ fW z₀ := div_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by positivity)
      (hp_Z_pos z₀).le)
    rw [abs_of_nonneg hnn]
    dsimp only [fW]
    rw [div_le_one (mul_pos (by positivity) (hp_Z_pos z₀))]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * W)).mp hp_ge
    linarith
  have hfW_exp : ∑ z₀ : Z, (D z₀).toReal * fW z₀ = 1 / 2 := by
    have hpt : ∀ z₀ : Z, (D z₀).toReal * fW z₀ = (w z₀.1 : ℝ) / (2 * W) := fun z₀ ↦ by
      rw [hD_apply]
      dsimp only [fW]
      have hpne : (p z₀.1).toReal ≠ 0 := (hp_Z_pos z₀).ne'
      field_simp [hpne, hWpos.ne']
    rw [Finset.sum_congr rfl fun z₀ _ ↦ hpt z₀, ← Finset.sum_div]
    have hW_eq : ∑ z₀ : Z, (w z₀.1 : ℝ) = W := by
      simpa only [mul_one] using hsum_A_pos (fun _ ↦ 1)
    rw [hW_eq]
    field_simp [hWpos.ne']
  let BadW : Set (Fin m → Z) :=
    { s | η / 2 ≤ |(∑ i : Fin m, fW (s i)) / (m : ℝ) - ∑ z₀ : Z, (D z₀).toReal * fW z₀| }
  have hBadW_le : ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure BadW).toReal ≤
      δ_cl / 2 := by
    have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) D fW hfW_le1
      (γ := η / 2) (by positivity)
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
    rw [ENNReal.toReal_ofReal (by positivity)] at htoR
    exact htoR.trans hm_hoeff
  -- Event 2 (Uniform Convergence): unrescaled importance estimate stays within `η * B_b`
  let h : (Fin k → ℝ) → Z → ℝ := fun lam z₀ ↦ ((w z₀.1 : ℝ) / (p z₀.1).toReal) * Δ lam z₀.1
  let ℱ : Set (Z → ℝ) := Set.range h
  have hΔ_abs : ∀ (lam : Fin k → ℝ) (x : 𝒳), |Δ lam x| ≤ truncBoundConst z (ε / 4) * d x := by
    intro lam x
    have h1 := abs_dualMin_truncCost_sub_ref_le hk (fun _ ↦ b) hz (by positivity : 0 < ε / 4)
      C lam x
    have hconst : dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam x =
        dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam b :=
      dualMin_congr hk lam fun _ ↦ rfl
    rw [hconst] at h1
    exact h1
  have hbound : ∀ f ∈ ℱ, ∀ z₀ : Z, f z₀ ∈ Set.Icc (-B_b) B_b := by
    rintro _ ⟨lam, rfl⟩ z₀
    rw [Set.mem_Icc, ← abs_le]
    have hzA : z₀.1 ∈ A := (Finset.mem_filter.mp z₀.2).1
    have hΔ_le : |Δ lam z₀.1| ≤ truncBoundConst z (ε / 4) * d z₀.1 := hΔ_abs lam z₀.1
    have hq_nn : 0 ≤ (w z₀.1 : ℝ) / (p z₀.1).toReal :=
      div_nonneg (NNReal.coe_nonneg _) (hp_Z_pos z₀).le
    rw [show h lam z₀ = ((w z₀.1 : ℝ) / (p z₀.1).toReal) * Δ lam z₀.1 from rfl,
      abs_mul, abs_of_nonneg hq_nn]
    have hprod_le : ((w z₀.1 : ℝ) / (p z₀.1).toReal) * d z₀.1 ≤ 2 * Φ := by
      have hp_ge : (w z₀.1 : ℝ) * d z₀.1 / (2 * Φ) ≤ (p z₀.1).toReal := by
        rw [clusterImpPMF_apply_toReal]
        simp only [hzA, ↓reduceIte]
        have : 0 ≤ (w z₀.1 : ℝ) / (2 * W) := div_nonneg (NNReal.coe_nonneg _) (by positivity)
        linarith
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Φ)).mp hp_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (hp_Z_pos z₀)]
      linarith
    calc
      ((w z₀.1 : ℝ) / (p z₀.1).toReal) * |Δ lam z₀.1|
          ≤ ((w z₀.1 : ℝ) / (p z₀.1).toReal) * (truncBoundConst z (ε / 4) * d z₀.1) :=
        mul_le_mul_of_nonneg_left hΔ_le hq_nn
      _ = truncBoundConst z (ε / 4) * (((w z₀.1 : ℝ) / (p z₀.1).toReal) * d z₀.1) := by ring
      _ ≤ truncBoundConst z (ε / 4) * (2 * Φ) := mul_le_mul_of_nonneg_left hprod_le hKpos.le
      _ = B_b := by dsimp only [B_b]; ring
  have hsublevel : ∀ t : ℝ, ∃ g : Fin k → Z → ℝ, ∀ f ∈ ℱ,
      (fun z₀ ↦ @decide (f z₀ ≤ t) (Classical.propDecidable _)) ∈ unionSublevelClass g := by
    intro t
    refine ⟨fun i z₀ ↦ truncCost (fun _ ↦ b) z (ε / 4) C z₀.1 i -
        t / ((w z₀.1 : ℝ) / (p z₀.1).toReal), ?_⟩
    rintro _ ⟨lam, rfl⟩
    rw [mem_unionSublevelClass_iff]
    let r_b : ℝ := dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam b
    refine ⟨fun i ↦ lam i + r_b, fun z₀ ↦ ?_⟩
    have hq_pos : 0 < (w z₀.1 : ℝ) / (p z₀.1).toReal :=
      div_pos (NNReal.coe_pos.mpr (Finset.mem_filter.mp z₀.2).2) (hp_Z_pos z₀)
    have hiff : h lam z₀ ≤ t ↔
        ∃ i : Fin k, truncCost (fun _ ↦ b) z (ε / 4) C z₀.1 i -
          t / ((w z₀.1 : ℝ) / (p z₀.1).toReal) ≤ lam i + r_b := by
      dsimp only [h, Δ]
      rw [mul_comm, ← le_div_iff₀ hq_pos, sub_le_iff_le_add]
      change dualMin hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam z₀.1 ≤
        t / ((w z₀.1 : ℝ) / (p z₀.1).toReal) + r_b ↔ _
      constructor
      · intro hle
        obtain ⟨i, hi⟩ := exists_dualMin_eq hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam z₀.1
        exact ⟨i, by linarith⟩
      · rintro ⟨i, hi⟩
        have hle := dualMin_le hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam z₀.1 i
        linarith
    simp only [decide_eq_decide]
    exact hiff
  let BadU : Set (Fin m → Z) :=
    { s | ∃ f ∈ ℱ, η * B_b < |(∑ z₀ : Z, (D z₀).toReal * f z₀) - (∑ i : Fin m, f (s i)) / (m : ℝ)| }
  have hBadU_le : ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure BadU).toReal ≤
      δ_cl / 2 :=
    uniform_conv_bounded_sublevel D hm hBb_pos hη0 (half_pos hδcl) hbound hsublevel hm_rad
  -- Combine `BadW` and `BadU` via `hmap_iid`
  rw [← hmap_iid, PMF.toOuterMeasure_map_apply]
  have hpre_sub : (fun (s : Fin m → Z) i ↦ (s i).1) ⁻¹'
      { v : Fin m → 𝒳 | ∃ lam : Fin k → ℝ, 3 * η * B_b <
        |(∑ x ∈ A, (w x : ℝ) * Δ lam x) -
          (∑ y ∈ (rescaledSampleSubset A w p v).points,
            ((rescaledSampleSubset A w p v).weight y : ℝ) * Δ lam y)| } ⊆ BadW ∪ BadU := by
    intro s hs
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨lam, hgt⟩ := hs
    have hv_supp : ∀ i : Fin m, (s i).1 ∈ p.support := fun i ↦ hp_Z_mem (s i)
    have hspec := rescaledSampleSubset_spec hW hd hΦ hm hv_supp
    set rawTotal : ℝ := ∑ i : Fin m, (w (s i).1 : ℝ) / ((m : ℝ) * (p (s i).1).toReal)
    have hraw_pos : 0 < rawTotal := hspec.1
    have hsum_T : ∑ y ∈ (rescaledSampleSubset A w p fun i ↦ (s i).1).points,
        ((rescaledSampleSubset A w p fun i ↦ (s i).1).weight y : ℝ) * Δ lam y =
        (W / rawTotal) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ)) := by
      rw [hspec.2.2.2.2.2 (Δ lam)]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [h, p]
      have hpne : ((clusterImpPMF A w hW d hd hΦ) (s i).1).toReal ≠ 0 := (hp_Z_pos (s i)).ne'
      field_simp [hm_pos.ne', hpne]
    have hsum_E : ∑ z₀ : Z, (D z₀).toReal * h lam z₀ = ∑ x ∈ A, (w x : ℝ) * Δ lam x := by
      have hpt : ∀ z₀ : Z, (D z₀).toReal * h lam z₀ = (w z₀.1 : ℝ) * Δ lam z₀.1 := fun z₀ ↦ by
        rw [hD_apply]
        dsimp only [h]
        field_simp [(hp_Z_pos z₀).ne']
      rw [Finset.sum_congr rfl fun z₀ _ ↦ hpt z₀]
      exact hsum_A_pos (Δ lam)
    -- Bound `|W / rawTotal - 1| ≤ 2 * η` from `s ∉ BadW`
    have hW_err : |W / rawTotal - 1| ≤ 2 * η := by
      have hnotW : |(∑ i : Fin m, fW (s i)) / (m : ℝ) - 1 / 2| < η / 2 := by
        have h1 : ¬ η / 2 ≤ |(∑ i : Fin m, fW (s i)) / (m : ℝ) -
            ∑ z₀ : Z, (D z₀).toReal * fW z₀| := hnot.1
        rw [hfW_exp] at h1
        exact lt_of_not_ge h1
      have havg_eq : (∑ i : Fin m, fW (s i)) / (m : ℝ) = rawTotal / (2 * W) := by
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [fW]
        field_simp [hm_pos.ne', hWpos.ne', (hp_Z_pos (s i)).ne']
      rw [havg_eq] at hnotW
      have h1 : |rawTotal / W - 1| < η := by
        have hrew : rawTotal / (2 * W) - 1 / 2 = (1 / 2 : ℝ) * (rawTotal / W - 1) := by
          field_simp [hWpos.ne']
        rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hnotW
        linarith
      have hlo : 1 / 2 < rawTotal / W := by
        have := (abs_lt.mp h1).1
        linarith
      have hdiff_eq : |W / rawTotal - 1| = |rawTotal / W - 1| / (rawTotal / W) := by
        rw [show W / rawTotal - 1 = -(rawTotal / W - 1) / (rawTotal / W) by
          field_simp [hWpos.ne', hraw_pos.ne']; ring,
          abs_div, abs_neg, abs_of_pos (div_pos hraw_pos hWpos)]
      rw [hdiff_eq]
      rw [div_le_iff₀ (div_pos hraw_pos hWpos)]
      nlinarith
    -- Bound `|E - X_raw| ≤ η * B_b` from `s ∉ BadU`
    have hU_err : |(∑ x ∈ A, (w x : ℝ) * Δ lam x) - (∑ i : Fin m, h lam (s i)) / (m : ℝ)| ≤
        η * B_b := by
      have hnotU : ∀ f ∈ ℱ, |(∑ z₀ : Z, (D z₀).toReal * f z₀) -
          (∑ i : Fin m, f (s i)) / (m : ℝ)| ≤ η * B_b := by
        intro f hf
        by_contra hlt
        exact hnot.2 ⟨f, hf, lt_of_not_ge hlt⟩
      simpa only [hsum_E] using hnotU (h lam) ⟨lam, rfl⟩
    -- Bound `|E| ≤ B_b / 2` directly from `abs_dualMin_truncCost_sub_ref_le`
    have hE_le : |∑ x ∈ A, (w x : ℝ) * Δ lam x| ≤ B_b / 2 := by
      calc
        |∑ x ∈ A, (w x : ℝ) * Δ lam x|
            ≤ ∑ x ∈ A, |(w x : ℝ) * Δ lam x| := Finset.abs_sum_le_sum_abs ..
        _ = ∑ x ∈ A, (w x : ℝ) * |Δ lam x| := Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        _ ≤ ∑ x ∈ A, (w x : ℝ) * (truncBoundConst z (ε / 4) * d x) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (hΔ_abs lam x) (NNReal.coe_nonneg _)
        _ = truncBoundConst z (ε / 4) * Φ := by
            dsimp only [Φ, d]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = B_b / 2 := by dsimp only [B_b]; ring
    have hXraw_le : |(∑ i : Fin m, h lam (s i)) / (m : ℝ)| ≤ B_b := by
      have htri := abs_sub_le ((∑ i : Fin m, h lam (s i)) / (m : ℝ))
        (∑ x ∈ A, (w x : ℝ) * Δ lam x) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      nlinarith
    -- Triangle inequality contradicts `hgt`
    rw [hsum_T] at hgt
    have htri : |(∑ x ∈ A, (w x : ℝ) * Δ lam x) -
        (W / rawTotal) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ))| ≤
        |(∑ x ∈ A, (w x : ℝ) * Δ lam x) - (∑ i : Fin m, h lam (s i)) / (m : ℝ)| +
        |W / rawTotal - 1| * |(∑ i : Fin m, h lam (s i)) / (m : ℝ)| := by
      have h1 := abs_sub_le (∑ x ∈ A, (w x : ℝ) * Δ lam x)
        ((∑ i : Fin m, h lam (s i)) / (m : ℝ))
        ((W / rawTotal) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ)))
      have h2 : |(∑ i : Fin m, h lam (s i)) / (m : ℝ) -
          (W / rawTotal) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ))| =
          |W / rawTotal - 1| * |(∑ i : Fin m, h lam (s i)) / (m : ℝ)| := by
        rw [show (∑ i : Fin m, h lam (s i)) / (m : ℝ) -
            (W / rawTotal) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ)) =
            -(W / rawTotal - 1) * ((∑ i : Fin m, h lam (s i)) / (m : ℝ)) by ring,
          abs_mul, abs_neg]
      linarith
    have hmul : |W / rawTotal - 1| * |(∑ i : Fin m, h lam (s i)) / (m : ℝ)| ≤ (2 * η) * B_b :=
      mul_le_mul hW_err hXraw_le (abs_nonneg _) (by positivity)
    linarith
  have hmono := MeasureTheory.OuterMeasure.mono
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure hpre_sub
  have hadd := MeasureTheory.measure_union_le
    (μ := (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure) BadW BadU
  have htoR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
    (hmono.trans hadd)
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoR
  exact htoR.trans (by linarith [hBadW_le, hBadU_le])

/-! ## Section 4: Cluster Folding, Theorem 3 (`[focs22]`), and Theorem 4 (`thm:consS`) -/

/-- Combine two weighted subsets by taking union of points and summing weight functions. -/
noncomputable def mergeWeightedSubset {𝒳 : Type*} [DecidableEq 𝒳]
    (T₁ T₂ : WeightedSubset 𝒳) : WeightedSubset 𝒳 :=
  ⟨T₁.points ∪ T₂.points, fun y ↦ T₁.weight y + T₂.weight y⟩

private theorem mergeWeightedSubset_sum {𝒳 : Type*} [DecidableEq 𝒳]
    {T₁ T₂ : WeightedSubset 𝒳}
    (h1 : ∀ y ∉ T₁.points, T₁.weight y = 0) (h2 : ∀ y ∉ T₂.points, T₂.weight y = 0)
    (g : 𝒳 → ℝ) :
    ∑ y ∈ (mergeWeightedSubset T₁ T₂).points, ((mergeWeightedSubset T₁ T₂).weight y : ℝ) * g y =
      (∑ y ∈ T₁.points, (T₁.weight y : ℝ) * g y) +
      (∑ y ∈ T₂.points, (T₂.weight y : ℝ) * g y) := by
  unfold mergeWeightedSubset
  dsimp only
  simp_rw [NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact (Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ by simp [h1 y hy]).symm
  · exact (Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ by simp [h2 y hy]).symm

/-- Sample `m` weighted points from a single Voronoi cluster `A_b = { x ∈ X | (owner x).1 = b }`. -/
noncomputable def sampleSingleClusterProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (owner : 𝒳 → 𝒳 × ℝ) (m : ℕ) (b : 𝒳) :
    MetricProg 𝒳 (WeightedSubset 𝒳) :=
  let A_b : Finset 𝒳 := X.filter fun x ↦ (owner x).1 = b
  if hW : 0 < ∑ x ∈ A_b, w x then
    let d : 𝒳 → ℝ := fun x ↦ (owner x).2 ^ z
    if hdn : ∀ x ∈ A_b, 0 ≤ d x then
      if hΦ : 0 < ∑ x ∈ A_b, (w x : ℝ) * d x then
        let p := clusterImpPMF A_b w hW d hdn hΦ
        (MetricProg.sampleIID X p (fun _ hx ↦
          (Finset.mem_filter.mp (mem_support_clusterImpPMF hx).1).1) m).map
          (rescaledSampleSubset A_b w p)
      else
        .ret ⟨{b}, fun y ↦ if y = b then ∑ x ∈ A_b, w x else 0⟩
    else
      .ret ⟨∅, fun _ ↦ 0⟩
  else
    .ret ⟨∅, fun _ ↦ 0⟩

private theorem sampleSingleClusterProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (owner : 𝒳 → 𝒳 × ℝ) (m : ℕ) (b : 𝒳) :
    (sampleSingleClusterProg X w z owner m b).cost ≤ m * X.card := by
  unfold sampleSingleClusterProg
  dsimp only
  split_ifs
  · rw [MetricProg.cost_map_eq]
    exact MetricProg.sampleIID_cost ..
  · simp
  · simp
  · simp

private theorem sampleSingleClusterProg_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {z : ℕ} (hz : z = 1 ∨ z = 2) {owner : 𝒳 → 𝒳 × ℝ}
    (howner : ∀ x ∈ X, (owner x).2 = dist x (owner x).1)
    {m : ℕ} (hm : 0 < m) {b : 𝒳} {T : WeightedSubset 𝒳}
    (hT : T ∈ (sampleSingleClusterProg X w z owner m b).eval.support) :
    let A_b := X.filter fun x ↦ (owner x).1 = b
    T.points ⊆ A_b ∧ T.points.card ≤ m ∧ (∀ y ∉ T.points, T.weight y = 0) ∧
    (∑ y ∈ T.points, T.weight y = ∑ x ∈ A_b, w x) := by
  intro A_b
  unfold sampleSingleClusterProg at hT
  dsimp only at hT
  have hd_eq : ∀ x ∈ A_b, (owner x).2 ^ z = dist x b ^ z := fun x hx ↦ by
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hxb : (owner x).1 = b := (Finset.mem_filter.mp hx).2
    rw [howner x hxX, hxb]
  have hdn : ∀ x ∈ A_b, 0 ≤ (owner x).2 ^ z := fun x hx ↦ by rw [hd_eq x hx]; positivity
  by_cases hW : 0 < ∑ x ∈ A_b, w x
  · dsimp only [A_b] at hW hdn
    simp only [hW, ↓reduceDIte] at hT
    rw [dite_eq_left_of_eq_true (eq_true hdn)] at hT
    by_cases hΦ : 0 < ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b), (w x : ℝ) * (owner x).2 ^ z
    · simp only [hΦ, ↓reduceDIte, MetricProg.eval_map, MetricProg.sampleIID_eval,
        PMF.mem_support_map_iff] at hT
      obtain ⟨v, hv, rfl⟩ := hT
      have hv_supp : ∀ i : Fin m,
        v i ∈ (clusterImpPMF A_b w hW (fun x ↦ (owner x).2 ^ z) hdn hΦ).support := by
        intro i
        rw [PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply] at hv
        rw [PMF.mem_support_iff]
        intro h0
        exact hv (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hspec := rescaledSampleSubset_spec hW hdn hΦ hm hv_supp
      exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩
    · simp only [hΦ, ↓reduceDIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hT
      subst hT
      have hΦ0 : ∑ x ∈ A_b, (w x : ℝ) * dist x b ^ z = 0 := by
        have hle : ∑ x ∈ A_b, (w x : ℝ) * (owner x).2 ^ z ≤ 0 := not_lt.mp hΦ
        have heq : ∑ x ∈ A_b, (w x : ℝ) * dist x b ^ z =
            ∑ x ∈ A_b, (w x : ℝ) * (owner x).2 ^ z :=
          Finset.sum_congr rfl fun x hx ↦ by rw [hd_eq x hx]
        rw [heq]
        exact le_antisymm hle (Finset.sum_nonneg fun x hx ↦
          mul_nonneg (NNReal.coe_nonneg _) (hdn x hx))
      have hb_mem : b ∈ A_b := by
        have hne : ∃ x ∈ A_b, 0 < w x := by
          by_contra hall
          push Not at hall
          have h0 : ∑ x ∈ A_b, w x = 0 := Finset.sum_eq_zero fun x hx ↦
            le_antisymm (hall x hx) bot_le
          exact lt_irrefl 0 (h0 ▸ hW)
        obtain ⟨x₀, hx₀, hw₀⟩ := hne
        have hterm0 : (w x₀ : ℝ) * dist x₀ b ^ z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hΦ0 x₀ hx₀
        have hd0 : dist x₀ b ^ z = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left (NNReal.coe_pos.mpr hw₀).ne'
        have hzpos : z ≠ 0 := by rcases hz with rfl | rfl <;> omega
        have hdist0 : dist x₀ b = 0 := pow_eq_zero_iff hzpos |>.mp hd0
        rwa [dist_eq_zero.mp hdist0] at hx₀
      refine ⟨Finset.singleton_subset_iff.mpr hb_mem, by simpa using Nat.succ_le_of_lt hm,
        fun y hy ↦ ?_, by simp [A_b]⟩
      have : y ≠ b := fun h ↦ hy (Finset.mem_singleton.mpr h)
      simp [this]
  · dsimp only [A_b] at hW
    simp only [hW, ↓reduceDIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hT
    subst hT
    have hW0 : ∑ x ∈ A_b, w x = 0 := le_antisymm (not_lt.mp hW) bot_le
    exact ⟨Finset.empty_subset _, Nat.zero_le _, fun _ _ ↦ rfl, by simp [hW0]⟩

/-- Fold `sampleSingleClusterProg` over a list of seeds `L`. -/
noncomputable def sampleClustersListProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (owner : 𝒳 → 𝒳 × ℝ) (m : ℕ) :
    List 𝒳 → MetricProg 𝒳 (WeightedSubset 𝒳)
  | [] => .ret ⟨∅, fun _ ↦ 0⟩
  | b :: bs =>
      (sampleSingleClusterProg X w z owner m b).bind fun T₁ ↦
        (sampleClustersListProg X w z owner m bs).map fun T₂ ↦ mergeWeightedSubset T₁ T₂

theorem sampleClustersListProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (owner : 𝒳 → 𝒳 × ℝ) (m : ℕ) (L : List 𝒳) :
    (sampleClustersListProg X w z owner m L).cost ≤ L.length * m * X.card := by
  induction L with
  | nil => simp [sampleClustersListProg]
  | cons b bs ih =>
    simp only [sampleClustersListProg, List.length_cons]
    have hbind := MetricProg.cost_bind_le (B := bs.length * m * X.card)
      (sampleSingleClusterProg X w z owner m b)
      (fun T₁ ↦ (sampleClustersListProg X w z owner m bs).map fun T₂ ↦ mergeWeightedSubset T₁ T₂)
      (fun _ ↦ by rw [MetricProg.cost_map_eq]; exact ih)
    have hhead := sampleSingleClusterProg_cost_le X w z owner m b
    calc
      _ ≤ m * X.card + bs.length * m * X.card := hbind.trans (Nat.add_le_add_right hhead _)
      _ = (bs.length + 1) * m * X.card := by ring

theorem sampleClustersListProg_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {z : ℕ} (hz : z = 1 ∨ z = 2) {owner : 𝒳 → 𝒳 × ℝ}
    (howner : ∀ x ∈ X, (owner x).2 = dist x (owner x).1)
    {m : ℕ} (hm : 0 < m) {L : List 𝒳} (hnd : L.Nodup) {T : WeightedSubset 𝒳}
    (hT : T ∈ (sampleClustersListProg X w z owner m L).eval.support) :
    T.points ⊆ X ∧ T.points.card ≤ L.length * m ∧ (∀ y ∉ T.points, T.weight y = 0) ∧
    (∑ y ∈ T.points, T.weight y = ∑ b ∈ L.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 =
      b), w x) := by
  induction L generalizing T with
  | nil =>
    simp only [sampleClustersListProg, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hT
    subst hT
    simp
  | cons b bs ih =>
    simp only [sampleClustersListProg, MetricProg.eval_bind, MetricProg.eval_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hT
    obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := hT
    rw [List.nodup_cons] at hnd
    have hs1 := sampleSingleClusterProg_support hz howner hm hT₁
    have hs2 := ih hnd.2 hT₂
    refine ⟨Finset.union_subset (hs1.1.trans (Finset.filter_subset _ X)) hs2.1, ?_, ?_, ?_⟩
    · calc
        (T₁.points ∪ T₂.points).card ≤ T₁.points.card + T₂.points.card := Finset.card_union_le ..
        _ ≤ m + bs.length * m := Nat.add_le_add hs1.2.1 hs2.2.1
        _ = (bs.length + 1) * m := by ring
    · intro y hy
      unfold mergeWeightedSubset at hy ⊢
      dsimp only at hy ⊢
      rw [Finset.mem_union, not_or] at hy
      rw [hs1.2.2.1 y hy.1, hs2.2.2.1 y hy.2, add_zero]
    · rw [← NNReal.coe_inj, NNReal.coe_sum]
      have hms := mergeWeightedSubset_sum hs1.2.2.1 hs2.2.2.1 (fun _ ↦ 1)
      simp only [mul_one] at hms
      rw [hms, ← NNReal.coe_sum, ← NNReal.coe_sum, hs1.2.2.2, hs2.2.2.2]
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
      push_cast; rfl

/-- Per-cluster dual discrepancy bound across all clusters in `L` (union bound). -/
theorem sampleClustersListProg_dual_prob_bad_le {𝒳 : Type u} [MetricSpace 𝒳]
    [DecidableEq 𝒳] {z k m : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k) (hm : 0 < m)
    {ε η δ_cl : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hδcl : 0 < δ_cl) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) {owner : 𝒳 → 𝒳 × ℝ}
    (howner : ∀ x ∈ X, (owner x).2 = dist x (owner x).1)
    (C : Fin k → 𝒳)
    (hm_rad : let M := Nat.ceil (8 / η) + 1
      Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)) ≤ η / 8 ∧
      Real.sqrt (Real.log (2 * (M : ℝ) / (δ_cl / 2)) / (2 * (m : ℝ))) ≤ η / 8)
    (hm_hoeff : 2 * Real.exp (-((m : ℝ) * (η / 2) ^ 2) / 2) ≤ δ_cl / 2)
    (L : List 𝒳) (hnd : L.Nodup) :
    let cT := truncCost (fun x ↦ (owner x).1) z (ε / 4) C
    ((sampleClustersListProg X w z owner m L).eval.toOuterMeasure
      { T : WeightedSubset 𝒳 | ∃ lam : Fin k → ℝ,
        6 * η * truncBoundConst z (ε / 4) *
            (∑ b ∈ L.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
              (w x : ℝ) * dist x b ^ z) <
          |(∑ b ∈ L.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b),
              (w x : ℝ) * dualMin hk cT lam x) -
            (∑ y ∈ T.points, (T.weight y : ℝ) * dualMin hk cT lam y)| }).toReal ≤
      (L.length : ℝ) * δ_cl := by
  intro cT
  have hKpos : 0 < truncBoundConst z (ε / 4) := truncBoundConst_pos (by positivity)
  induction L with
  | nil =>
    simp only [sampleClustersListProg, MetricProg.eval_ret, List.toFinset_nil, Finset.sum_empty,
      mul_zero, List.length_nil, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2
    let A_b : Finset 𝒳 := X.filter fun x ↦ (owner x).1 = b
    let Φ_b : ℝ := ∑ x ∈ A_b, (w x : ℝ) * dist x b ^ z
    let Φ_bs : ℝ := ∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
      (w x : ℝ) * dist x b' ^ z
    -- Single-cluster failure probability is at most `δ_cl`
    let Good1 : Set (WeightedSubset 𝒳) :=
      { T₁ | T₁.points ⊆ A_b ∧ (∀ y ∉ T₁.points, T₁.weight y = 0) ∧
        ∀ lam : Fin k → ℝ,
          |(∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) -
            (∑ y ∈ T₁.points, (T₁.weight y : ℝ) * dualMin hk cT lam y)| ≤
          6 * η * truncBoundConst z (ε / 4) * Φ_b }
    have hbad1 : ((sampleSingleClusterProg X w z owner m b).eval.toOuterMeasure Good1ᶜ).toReal ≤
        δ_cl := by
      have hd_eq : ∀ x ∈ A_b, (owner x).2 ^ z = dist x b ^ z := fun x hx ↦ by
        rw [howner x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2]
      have hdn : ∀ x ∈ A_b, 0 ≤ (owner x).2 ^ z := fun x hx ↦ by rw [hd_eq x hx]; positivity
      have hcT_eq : ∀ x ∈ A_b, ∀ lam : Fin k → ℝ,
          dualMin hk cT lam x = dualMin hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam x := by
        intro x hx lam
        have hxb : (owner x).1 = b := (Finset.mem_filter.mp hx).2
        exact dualMin_congr hk lam fun i ↦ truncCost_congr C hxb i
      unfold sampleSingleClusterProg
      dsimp only
      by_cases hW : 0 < ∑ x ∈ A_b, w x
      · dsimp only [A_b] at hW hdn
        simp only [hW, ↓reduceDIte]
        rw [dite_eq_left_of_eq_true (eq_true hdn)]
        by_cases hΦ : 0 < ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b), (w x : ℝ) * (owner x).2 ^ z
        · simp only [hΦ, ↓reduceDIte, MetricProg.eval_map, MetricProg.sampleIID_eval]
          have hΦ_eq : ∑ x ∈ A_b, (w x : ℝ) * (owner x).2 ^ z = Φ_b :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hd_eq x hx]
          have hΦ' : 0 < Φ_b := hΦ_eq ▸ hΦ
          have hp_eq : clusterImpPMF A_b w hW (fun x ↦ (owner x).2 ^ z) hdn hΦ =
              clusterImpPMF A_b w hW (fun x ↦ dist x b ^ z) (fun _ _ ↦ by positivity) hΦ' := by
            ext x
            conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
            conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
            congr 1
            rw [clusterImpPMF_apply_toReal, clusterImpPMF_apply_toReal]
            split_ifs with hx
            · rw [hd_eq x hx, hΦ_eq]
            · rfl
          rw [hp_eq, PMF.toOuterMeasure_map_apply]
          set p := clusterImpPMF A_b w hW (fun x ↦ dist x b ^ z) (fun _ _ ↦ by positivity) hΦ'
          let Δ : (Fin k → ℝ) → 𝒳 → ℝ := fun lam x ↦
            dualMin hk (truncCost (fun _ ↦ b) z (ε / 4) C) lam x -
            dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam b
          have hsc := single_cluster_dual_prob_bad_le hz hk hm hε0 hη0 hη_half hδcl
            A_b b w hW hΦ' C hm_rad hm_hoeff
          refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_).trans
            hsc
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine CompleteLattice.summable.tsum_le_tsum (fun v ↦ ?_) CompleteLattice.summable
          by_cases hv : v ∈ (Cslib.Probability.PMF.iid p m).support
          · have hv_supp : ∀ i : Fin m, v i ∈ p.support := by
              intro i
              rw [PMF.mem_support_iff, Cslib.Probability.PMF.iid_apply] at hv
              rw [PMF.mem_support_iff]
              intro h0; exact hv (Finset.prod_eq_zero (Finset.mem_univ i) h0)
            have hspec := rescaledSampleSubset_spec hW (fun _ _ ↦ by positivity) hΦ' hm hv_supp
            by_cases hmem : v ∈ rescaledSampleSubset A_b w p ⁻¹' Good1ᶜ
            · have hmem2 : v ∈ { v : Fin m → 𝒳 | ∃ lam : Fin k → ℝ,
                  3 * η * (2 * truncBoundConst z (ε / 4) * Φ_b) <
                    |(∑ x ∈ A_b, (w x : ℝ) * Δ lam x) -
                      (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ) * Δ lam y)| } := by
                have hnotG : ¬ (rescaledSampleSubset A_b w p v ∈ Good1) := hmem
                have hex_lam : ∃ lam : Fin k → ℝ, 6 * η * truncBoundConst z (ε / 4) * Φ_b <
                    |(∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) -
                      (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ) *
                          dualMin hk cT lam y)| := by
                  by_contra hall
                  push Not at hall
                  exact hnotG ⟨hspec.2.1, hspec.2.2.2.1, hall⟩
                obtain ⟨lam, hgt⟩ := hex_lam
                refine ⟨lam, ?_⟩
                let r_b : ℝ := dualMin hk (fun _ i ↦ dist b (C i) ^ z) lam b
                have hsub_eq : (∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) -
                    (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                      ((rescaledSampleSubset A_b w p v).weight y : ℝ) * dualMin hk cT lam y) =
                    (∑ x ∈ A_b, (w x : ℝ) * Δ lam x) -
                    (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                      ((rescaledSampleSubset A_b w p v).weight y : ℝ) * Δ lam y) := by
                  have h1 : ∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x =
                      (∑ x ∈ A_b, (w x : ℝ) * Δ lam x) + (∑ x ∈ A_b, (w x : ℝ)) * r_b := by
                    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun x hx ↦ ?_
                    rw [hcT_eq x hx lam]; dsimp only [Δ, r_b]; ring
                  have h2 : ∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ) * dualMin hk cT lam y =
                      (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ) * Δ lam y) +
                      (∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ)) * r_b := by
                    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun y hy ↦ ?_
                    rw [hcT_eq y (hspec.2.1 hy) lam]; dsimp only [Δ, r_b]; ring
                  have hW_eq : ∑ y ∈ (rescaledSampleSubset A_b w p v).points,
                        ((rescaledSampleSubset A_b w p v).weight y : ℝ) =
                      ∑ x ∈ A_b, (w x : ℝ) := by
                    rw [← NNReal.coe_sum, ← NNReal.coe_sum, hspec.2.2.2.2.1]
                  rw [h1, h2, hW_eq]; ring
                rw [← hsub_eq]
                linarith
              change Set.indicator _ _ v ≤ Set.indicator _ _ v
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
            · change Set.indicator _ _ v ≤ Set.indicator _ _ v
              rw [Set.indicator_of_notMem hmem]
              exact bot_le
          · rw [PMF.mem_support_iff, not_not] at hv
            simp [Set.indicator, hv]
        · -- Zero cluster cost: single point `b` reproduces every sum identically
          simp only [hΦ, ↓reduceDIte, MetricProg.eval_ret]
          have hΦ0 : Φ_b = 0 := by
            have hle : ∑ x ∈ A_b, (w x : ℝ) * (owner x).2 ^ z ≤ 0 := not_lt.mp hΦ
            have heq : Φ_b = ∑ x ∈ A_b, (w x : ℝ) * (owner x).2 ^ z :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hd_eq x hx]
            rw [heq]
            exact le_antisymm hle (Finset.sum_nonneg fun x hx ↦
              mul_nonneg (NNReal.coe_nonneg _) (hdn x hx))
          have hpt_eq : ∀ x ∈ A_b, w x = 0 ∨ x = b := by
            intro x hx
            by_cases hwx : w x = 0
            · exact Or.inl hwx
            · right
              have hterm0 : (w x : ℝ) * dist x b ^ z = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hΦ0 x hx
              have hd0 : dist x b ^ z = 0 :=
                (mul_eq_zero.mp hterm0).resolve_left (NNReal.coe_ne_zero.mpr hwx)
              have hzpos : z ≠ 0 := by rcases hz with rfl | rfl <;> omega
              exact dist_eq_zero.mp ((pow_eq_zero_iff hzpos).mp hd0)
          have hb_mem : b ∈ A_b := by
            have hne : ∃ x ∈ A_b, w x ≠ 0 := by
              by_contra hall; push Not at hall
              exact lt_irrefl 0 ((Finset.sum_eq_zero hall) ▸ hW)
            obtain ⟨x₀, hx₀, hw₀⟩ := hne
            rcases hpt_eq x₀ hx₀ with h0 | rfl
            · exact absurd h0 hw₀
            · exact hx₀
          have hinG : (⟨{b}, fun y ↦ if y = b then ∑ x ∈ A_b, w x else 0⟩ : WeightedSubset 𝒳) ∈
              Good1 := by
            refine ⟨Finset.singleton_subset_iff.mpr hb_mem, fun y hy ↦ by
              have : y ≠ b := fun h ↦ hy (Finset.mem_singleton.mpr h); simp [this], fun lam ↦ ?_⟩
            have hsum_eq : ∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x =
                ((∑ x ∈ A_b, w x : ℝ≥0) : ℝ) * dualMin hk cT lam b := by
              rw [NNReal.coe_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rcases hpt_eq x hx with h0 | rfl
              · simp [h0]
              · rfl
            simp only [Finset.sum_singleton, ↓reduceIte, hsum_eq, sub_self, abs_zero]
            have hΦb_nn : 0 ≤ Φ_b := Finset.sum_nonneg fun _ _ ↦ by positivity
            positivity
          have hinG' : (⟨{b}, fun y ↦
              if y = b then ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b), w x else 0⟩ :
              WeightedSubset 𝒳) ∈ Good1 := hinG
          rw [PMF.toOuterMeasure_pure_apply]
          simp only [Set.mem_compl_iff, hinG', not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
          exact hδcl.le
      · -- Zero total weight in `A_b`: empty subset reproduces every sum identically
        dsimp only [A_b] at hW
        simp only [hW, ↓reduceDIte, MetricProg.eval_ret]
        have hW0 : ∑ x ∈ A_b, w x = 0 := le_antisymm (not_lt.mp hW) bot_le
        have hwx0 : ∀ x ∈ A_b, w x = 0 := (Finset.sum_eq_zero_iff).mp hW0
        have hinG : (⟨∅, fun _ ↦ 0⟩ : WeightedSubset 𝒳) ∈ Good1 := by
          refine ⟨Finset.empty_subset _, fun _ _ ↦ rfl, fun lam ↦ ?_⟩
          have hsum0 : ∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by simp [hwx0 x hx]
          simp only [hsum0, Finset.sum_empty, sub_self, abs_zero]
          have hΦb_nn : 0 ≤ Φ_b := Finset.sum_nonneg fun _ _ ↦ by positivity
          positivity
        rw [PMF.toOuterMeasure_pure_apply]
        simp only [Set.mem_compl_iff, hinG, not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
        exact hδcl.le
    -- Combine head `b` and tail `bs` via `toOuterMeasure_bind_failure_toReal_le`
    have hb_not_mem : b ∉ bs.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp only [sampleClustersListProg, MetricProg.eval_bind, MetricProg.eval_map,
      List.toFinset_cons, Finset.sum_insert hb_not_mem, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (sampleSingleClusterProg X w z owner m b).eval _ Good1 _
      (error := (bs.length : ℝ) * δ_cl) (by positivity) ?_).trans (by linarith)
    intro T₁ _ hT₁G
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_).trans hih
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine CompleteLattice.summable.tsum_le_tsum (fun T₂ ↦ ?_) CompleteLattice.summable
    by_cases hT₂ : T₂ ∈ (sampleClustersListProg X w z owner m bs).eval.support
    · have hs2 := sampleClustersListProg_support hz howner hm hnd.2 hT₂
      by_cases hmem : T₂ ∈ (fun T₂ ↦ mergeWeightedSubset T₁ T₂) ⁻¹'
          { T : WeightedSubset 𝒳 | ∃ lam : Fin k → ℝ,
            6 * η * truncBoundConst z (ε / 4) * (Φ_b + Φ_bs) <
              |((∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) +
                (∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
                  (w x : ℝ) * dualMin hk cT lam x)) -
                (∑ y ∈ T.points, (T.weight y : ℝ) * dualMin hk cT lam y)| }
      · have hmem2 : T₂ ∈ { T : WeightedSubset 𝒳 | ∃ lam : Fin k → ℝ,
            6 * η * truncBoundConst z (ε / 4) * Φ_bs <
              |(∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
                  (w x : ℝ) * dualMin hk cT lam x) -
                (∑ y ∈ T.points, (T.weight y : ℝ) * dualMin hk cT lam y)| } := by
          obtain ⟨lam, hgt⟩ := hmem
          refine ⟨lam, ?_⟩
          have hms := mergeWeightedSubset_sum hT₁G.2.1 hs2.2.2.1 (dualMin hk cT lam)
          rw [hms] at hgt
          have hsplit : ((∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) +
                (∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
                  (w x : ℝ) * dualMin hk cT lam x)) -
              ((∑ y ∈ T₁.points, (T₁.weight y : ℝ) * dualMin hk cT lam y) +
                (∑ y ∈ T₂.points, (T₂.weight y : ℝ) * dualMin hk cT lam y)) =
              ((∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) -
                (∑ y ∈ T₁.points, (T₁.weight y : ℝ) * dualMin hk cT lam y)) +
              ((∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
                  (w x : ℝ) * dualMin hk cT lam x) -
                (∑ y ∈ T₂.points, (T₂.weight y : ℝ) * dualMin hk cT lam y)) := by ring
          rw [hsplit] at hgt
          have htri := abs_add_le
            ((∑ x ∈ A_b, (w x : ℝ) * dualMin hk cT lam x) -
              (∑ y ∈ T₁.points, (T₁.weight y : ℝ) * dualMin hk cT lam y))
            ((∑ b' ∈ bs.toFinset, ∑ x ∈ X.filter (fun x ↦ (owner x).1 = b'),
                (w x : ℝ) * dualMin hk cT lam x) -
              (∑ y ∈ T₂.points, (T₂.weight y : ℝ) * dualMin hk cT lam y))
          have h1 := hT₁G.2.2 lam
          linarith
        change Set.indicator _ _ T₂ ≤ Set.indicator _ _ T₂
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · change Set.indicator _ _ T₂ ≤ Set.indicator _ _ T₂
        rw [Set.indicator_of_notMem hmem]
        exact bot_le
    · rw [PMF.mem_support_iff, not_not] at hT₂
      simp [Set.indicator, hT₂]


end Papers.arxiv_2305_16890
