module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.SmallDiamMax

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Analytical Engine for `Compete(S)`: Pipelining, Spread Supermartingale & Causal Isolation

This module proves the core probabilistic, deterministic, and radio-network isolation theorems
powering **Theorem `thm:compete`** of Peter Davies (`arXiv:2303.16832`):

1. **Exponential & Inverse-Scale Distribution (`scaleWeightPMF`)**: `exp_neg_le_one_sub_add_sq`
   (`|x| ≤ 1/2 → exp(-x) ≤ 1 - x + x^2`) and the inverse-scale distribution `w(j) ∝ 2^{-j}`
   on `S = scaleRange D`, under which `w(j) * 2^j` is uniform over `S` so Theorem `thm:cprop`
   (`≥ 0.77` good scales) directly gives `Ω(1 / log_D α)` expected progress per unit time.
2. **Cluster-Gap Stability & Coarse-Boundary Chernoff Bound (`hasClusterGap_of_dist_le`,
   `coarse_boundary_weight_whp`)**: triangle-inequality propagation of `HasClusterGap` across balls
   and high-probability Chernoff concentration (`CslibFrontier.Probability.Chernoff`) of the total
   weighted coarse-boundary cost along every shortest path using disjoint `(T_coarse + 1)`-balls.
3. **Weighted-Path Exponential Supermartingale (`weightedSpread_tail_le`)**: general stopped
   exponential supermartingale via `iterBind_supermartingale_le`, yielding `exp(-θ * T_base)` tail
   failure for single-token spread along any weighted path.
4. **Deterministic `|S|`-Pipelining Induction (`pipelining_induction`)**: exact inductive
   pipelining from Single-Token Spread + monotonicity/soundness + `L_max`-radius blocking to
   global maximum dissemination in `W(x_0, y) + |S| * Δ_pipe` rounds.
5. **Radio-Network Causal Isolation (`radio_causal_isolation`)**: exact distributional equality
   of a global `RadioProtocol` restricted to any causally self-contained subset `A ⊆ V` whose
   external boundary stays silent, transferring `icpProtocol_correct_whp` directly onto isolated
   fine clusters running asynchronously inside distinct coarse clusters.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section ExpAndScaleWeight

/-- Elementary quadratic exponential bound valid on both sides of `0`:
for `|x| ≤ 1 / 2`, `Real.exp (-x) ≤ 1 - x + x ^ 2`. -/
theorem exp_neg_le_one_sub_add_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have h := Real.exp_neg_le_one_sub_add_sq_div_two hx0
    nlinarith [sq_nonneg x]
  · let y : ℝ := -x
    have hy0 : 0 ≤ y := by dsimp [y]; linarith
    have hy_half : y ≤ 1 / 2 := by
      have := (abs_le.mp hx).1
      dsimp [y]; linarith
    have hy1 : y ≤ 1 := by linarith
    have hb := Real.exp_bound' hy0 hy1 (n := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hfac3 : ((3 : ℕ).factorial : ℝ) * (3 : ℝ) = 18 := by norm_num
    rw [hfac3] at hb
    have hcube : y ^ 3 * ((3 : ℝ) + 1) / 18 ≤ y ^ 2 / 2 := by
      have hsq : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    have hfin : Real.exp y ≤ 1 + y + y ^ 2 := by linarith
    dsimp only [y] at hfin
    linarith

/-- Normalization constant `Z = ∑ j ∈ S, 2 ^ (-j)` for the inverse-scale distribution on `S`. -/
noncomputable def scaleWeightNorm (S : Finset ℕ) : ℝ :=
  ∑ j ∈ S, (2 : ℝ) ^ (-(j : ℝ))

theorem scaleWeightNorm_pos {S : Finset ℕ} (hS : S.Nonempty) : 0 < scaleWeightNorm S := by
  unfold scaleWeightNorm
  exact Finset.sum_pos (fun j _ ↦ by positivity) hS

/-- Inverse-scale distribution `w(j) = 2^{-j} / ∑_{k ∈ S} 2^{-k}` on a nonempty finite set of
scales `S : Finset ℕ`. Under `w`, the mass `w(j) * 2^j = 1 / Z` is uniform on `S`. -/
noncomputable def scaleWeightPMF (S : Finset ℕ) (hS : S.Nonempty) : PMF S :=
  PMF.ofFintype
    (fun j : S ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(j.1 : ℝ)) / scaleWeightNorm S))
    (by
      have hZ : 0 < scaleWeightNorm S := scaleWeightNorm_pos hS
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
      have hsum : (∑ j : S, (2 : ℝ) ^ (-(j.1 : ℝ)) / scaleWeightNorm S) = 1 := by
        rw [← Finset.sum_div, Finset.univ_eq_attach]
        have hattach : (∑ j ∈ S.attach, (2 : ℝ) ^ (-(j.1 : ℝ))) = scaleWeightNorm S := by
          rw [scaleWeightNorm]
          exact Finset.sum_attach S fun k ↦ (2 : ℝ) ^ (-(k : ℝ))
        rw [hattach, div_self (ne_of_gt hZ)]
      rw [hsum, ENNReal.ofReal_one])

theorem scaleWeightPMF_apply_toReal {S : Finset ℕ} (hS : S.Nonempty) (j : S) :
    (scaleWeightPMF S hS j).toReal = (2 : ℝ) ^ (-(j.1 : ℝ)) / scaleWeightNorm S := by
  have hZ : 0 < scaleWeightNorm S := scaleWeightNorm_pos hS
  rw [scaleWeightPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

theorem scaleWeightPMF_sum_pow_two {S : Finset ℕ} (hS : S.Nonempty) :
    (∑ j : S, (scaleWeightPMF S hS j).toReal * (2 : ℝ) ^ (j.1 : ℕ)) =
      (S.card : ℝ) / scaleWeightNorm S := by
  have hterm : ∀ j : S,
      (scaleWeightPMF S hS j).toReal * (2 : ℝ) ^ (j.1 : ℕ) = 1 / scaleWeightNorm S := by
    intro j
    rw [scaleWeightPMF_apply_toReal, div_mul_eq_mul_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j.1 ≠ 0)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]

theorem scaleWeightPMF_sum_filter_pow_two {S G : Finset ℕ} (hS : S.Nonempty) (hGS : G ⊆ S) :
    (∑ j : S, (scaleWeightPMF S hS j).toReal *
        if j.1 ∈ G then (2 : ℝ) ^ (j.1 : ℕ) else 0) =
      (G.card : ℝ) / scaleWeightNorm S := by
  have hterm : ∀ j : S,
      ((scaleWeightPMF S hS j).toReal * if j.1 ∈ G then (2 : ℝ) ^ (j.1 : ℕ) else 0) =
        if j.1 ∈ G then 1 / scaleWeightNorm S else 0 := fun j ↦ by
    split_ifs
    · rw [scaleWeightPMF_apply_toReal, div_mul_eq_mul_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j.1 ≠ 0)]
    · ring
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]
  congr 1
  have hcard : (Finset.univ.filter fun j : S ↦ j.1 ∈ G).card = G.card := by
    refine Finset.card_bij (fun (j : S) _ ↦ j.1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, hGS hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
  exact_mod_cast hcard

theorem scaleWeightPMF_sum_sq_pow_two {S : Finset ℕ} (hS : S.Nonempty)
    {jMax : ℕ} (hmax : ∀ j ∈ S, j ≤ jMax) :
    (∑ j : S, (scaleWeightPMF S hS j).toReal * ((2 : ℝ) ^ (j.1 : ℕ)) ^ 2) ≤
      2 * (2 : ℝ) ^ jMax / scaleWeightNorm S := by
  have hZ : 0 < scaleWeightNorm S := scaleWeightNorm_pos hS
  have hterm : ∀ j : S,
      (scaleWeightPMF S hS j).toReal * ((2 : ℝ) ^ (j.1 : ℕ)) ^ 2 =
        (2 : ℝ) ^ (j.1 : ℕ) / scaleWeightNorm S := fun j ↦ by
    rw [scaleWeightPMF_apply_toReal, sq, ← mul_assoc, div_mul_eq_mul_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j.1 ≠ 0), one_div, inv_mul_eq_div]
  simp_rw [hterm, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ)
  have hsub : S ⊆ Finset.range (jMax + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax j hj))
  have hsum_eq : (∑ j : S, (2 : ℝ) ^ (j.1 : ℕ)) = ∑ j ∈ S, (2 : ℝ) ^ j := by
    rw [Finset.univ_eq_attach]; exact Finset.sum_attach S fun k ↦ (2 : ℝ) ^ k
  rw [hsum_eq]
  have hmono : (∑ j ∈ S, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range (jMax + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hgeom : (∑ j ∈ Finset.range (jMax + 1), (2 : ℝ) ^ j) ≤ 2 * (2 : ℝ) ^ jMax := by
    have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (jMax + 1)
    rw [hg]
    have hpow : (2 : ℝ) ^ (jMax + 1) = 2 * (2 : ℝ) ^ jMax := by ring
    linarith
  exact hmono.trans hgeom

end ExpAndScaleWeight

section ClusterGapAndCoarseBoundary

/-- **Triangle-inequality stability of `HasClusterGap`**: if `HasClusterGap G M g z (r + d)` holds
and `G.dist v z ≤ d`, then `HasClusterGap G M g v r` holds as well! -/
theorem hasClusterGap_of_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} {g : M → ℕ} {v z : V} {r d : ℕ}
    (hdist : G.dist v z ≤ d) (hgap : HasClusterGap G M g z (r + d)) :
    HasClusterGap G M g v r := by
  rw [hasClusterGap_iff] at hgap ⊢
  rcases hgap with ⟨w, hw⟩
  refine ⟨w, fun u hu ↦ ?_⟩
  have h1 := hw u hu
  have htvw : G.dist v w.1 ≤ G.dist v z + G.dist z w.1 := hconn.dist_triangle
  have htzu : G.dist z u.1 ≤ G.dist z v + G.dist v u.1 := hconn.dist_triangle
  have hzv : G.dist z v = G.dist v z := SimpleGraph.dist_comm
  omega

/-- **Local ball dependence of `HasClusterGap`**: when `M` is a maximal independent set and all
shifts satisfy `g w ≤ T`, whether `HasClusterGap G M g v r` holds depends ONLY on the values of
`g` on MIS centers within distance `2 * T + 2 * r + 3` of `v`. -/
theorem hasClusterGap_congr_ball {V : Type*} {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) {T r : ℕ}
    {g₁ g₂ : M → ℕ} (hg₁ : ∀ w, g₁ w ≤ T) (hg₂ : ∀ w, g₂ w ≤ T)
    {v : V} (hagree : ∀ w : M, G.dist v w.1 ≤ 2 * T + 2 * r + 3 → g₁ w = g₂ w) :
    HasClusterGap G M g₁ v r ↔ HasClusterGap G M g₂ v r := by
  have hdir : ∀ (ga gb : M → ℕ), (∀ w, ga w ≤ T) → (∀ w, gb w ≤ T) →
      (∀ w : M, G.dist v w.1 ≤ 2 * T + 2 * r + 3 → ga w = gb w) →
      HasClusterGap G M ga v r → HasClusterGap G M gb v r := by
    intro ga gb hga hgb hag hgap
    rcases exists_mem_mis_dist_le_one hM v with ⟨u₀, hu₀⟩
    rw [hasClusterGap_iff] at hgap ⊢
    rcases hgap with ⟨w, hw⟩
    have hdw_le : G.dist v w.1 ≤ T + 1 := by
      by_cases hwu : w = u₀
      · subst hwu; omega
      · have h1 := hw u₀ (Ne.symm hwu)
        have h2 := hga w
        omega
    refine ⟨w, fun u hu ↦ ?_⟩
    have heqw : ga w = gb w := hag w (by omega)
    by_cases hdu : G.dist v u.1 ≤ 2 * T + 2 * r + 3
    · have hequ : ga u = gb u := hag u hdu
      have h1 := hw u hu
      omega
    · have h2 := hgb u
      omega
  exact ⟨hdir g₁ g₂ hg₁ hg₂ hagree,
    hdir g₂ g₁ hg₂ hg₁ fun w hw ↦ (hagree w hw).symm⟩

/-- **Shortest-path vertex listing**: for any connected graph `G` and vertices `u, y`, there is a
function `p : ℕ → V` with `p 0 = u`, `p (G.dist u y) = y`, and `G.dist (p i) (p j) = j - i`
for all `i ≤ j ≤ G.dist u y`. -/
theorem exists_shortest_path_seq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (u y : V) :
    ∃ p : ℕ → V, p 0 = u ∧ p (G.dist u y) = y ∧
      (∀ i < G.dist u y, G.Adj (p i) (p (i + 1))) ∧
      (∀ i j, i ≤ j → j ≤ G.dist u y → G.dist (p i) (p j) = j - i) := by
  rcases hconn.exists_walk_length_eq_dist u y with ⟨w, hwlen⟩
  refine ⟨fun i ↦ w.getVert i, SimpleGraph.Walk.getVert_zero w, ?_, ?_, ?_⟩
  · rw [← hwlen]; exact SimpleGraph.Walk.getVert_length w
  · intro i hi
    exact SimpleGraph.Walk.adj_getVert_succ w (by omega)
  · intro i j hij hj
    have hle : ∀ a b, a ≤ b → b ≤ G.dist u y →
        G.dist (w.getVert a) (w.getVert b) ≤ b - a := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp [SimpleGraph.dist_self]
      | succ b ih =>
        by_cases hab' : a = b + 1
        · subst hab'; simp [SimpleGraph.dist_self]
        · have h1 := ih (by omega) (by omega)
          have hadj : G.Adj (w.getVert b) (w.getVert (b + 1)) :=
            SimpleGraph.Walk.adj_getVert_succ w (by omega)
          have htri : G.dist (w.getVert a) (w.getVert (b + 1)) ≤
              G.dist (w.getVert a) (w.getVert b) + G.dist (w.getVert b) (w.getVert (b + 1)) :=
            hconn.dist_triangle
          have h1step : G.dist (w.getVert b) (w.getVert (b + 1)) = 1 :=
            G.dist_eq_one_iff_adj.mpr hadj
          omega
    have h0i := hle 0 i (Nat.zero_le i) (by omega)
    have hij' := hle i j hij hj
    have hjr := hle j (G.dist u y) hj le_rfl
    have htri1 : G.dist (w.getVert 0) (w.getVert (G.dist u y)) ≤
        G.dist (w.getVert 0) (w.getVert i) + G.dist (w.getVert i) (w.getVert (G.dist u y)) :=
      hconn.dist_triangle
    have htri2 : G.dist (w.getVert i) (w.getVert (G.dist u y)) ≤
        G.dist (w.getVert i) (w.getVert j) + G.dist (w.getVert j) (w.getVert (G.dist u y)) :=
      hconn.dist_triangle
    have hwend : w.getVert (G.dist u y) = y := by
      rw [← hwlen]; exact SimpleGraph.Walk.getVert_length w
    rw [SimpleGraph.Walk.getVert_zero w, hwend] at htri1
    rw [SimpleGraph.Walk.getVert_zero w] at h0i
    rw [hwend] at hjr htri2
    dsimp only
    omega

private theorem pmf_pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] (q : ∀ i, PMF (α i)) (k : ι) :
    (Cslib.Probability.PMF.pi q).map (fun f ↦ f k) = q k := by
  classical
  let : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext a
  rw [PMF.map_apply, tsum_fintype]
  have hsplit : ∀ f : ∀ i, α i, Cslib.Probability.PMF.pi q f =
      q k (f k) * ∏ j ∈ Finset.univ.erase k, q j (f j) := fun f ↦ by
    rw [Cslib.Probability.PMF.pi_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  let e : (∀ i, α i) ≃ α k × (∀ j : {j : ι // j ≠ k}, α j.1) :=
    { toFun := fun f ↦ (f k, fun j ↦ f j.1)
      invFun := fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun f ↦ funext fun j ↦ by
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp)
        (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  rw [Fintype.sum_equiv e _
    (fun p ↦ if a = p.1 then q k p.1 * ∏ j : {j : ι // j ≠ k}, q j.1 (p.2 j) else 0)
    (fun f ↦ by
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases h : a = f k
      · simp only [h, ↓reduceIte]
        rw [hsplit f]
        congr 1
        refine Finset.prod_bij (fun j _ ↦ ⟨j, (Finset.mem_erase.mp ‹_›).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h' ↦ congrArg Subtype.val h')
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      · simp [h])]
  rw [Fintype.sum_prod_type]
  have houter : ∀ x : α k, (∑ y : (∀ j : {j : ι // j ≠ k}, α j.1),
      if a = x then q k x * ∏ j, q j.1 (y j) else 0) =
      if x = a then q k a else 0 := fun x ↦ by
    by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte, ← Finset.mul_sum]
      have h1 : (∑ y : (∀ j : {j : ι // j ≠ k}, α j.1), ∏ j, q j.1 (y j)) = 1 := by
        have hts := (Cslib.Probability.PMF.pi (fun j : {j : ι // j ≠ k} ↦ q j.1)).tsum_coe
        rw [tsum_fintype] at hts
        simpa [Cslib.Probability.PMF.pi_apply] using hts
      rw [h1, mul_one]
    · have hne : a ≠ x := Ne.symm hx
      simp [hx, hne]
  simp_rw [houter]
  simp

/-- **Coarse-Boundary Chernoff Concentration along Disjoint-Ball Subsequences**:
Given any finite set of vertices `pts : Fin m → V` pairwise separated by distance
`> 2 * (2 * T + 2 * r + 3)` (e.g. a residue class spaced by `S_stride = 4 * T + 4 * r + 7` along a
shortest path), the coarse-boundary events `¬ HasClusterGap G M g (pts k) r` depend on pairwise
disjoint balls of MIS centers, so by `CslibFrontier.Probability.Chernoff.pi_sum_ge_one_add_mul`,
if each single event has probability `≤ p_bad`, then
`ℙ(#{k | ¬ HasClusterGap G M g (pts k) r} ≥ (1 + δ) * (m * p_bad)) ≤
  exp (-(δ ^ 2 / 3) * (m * p_bad))` (for `0 ≤ δ ≤ 1`). -/
theorem coarse_boundary_subseq_chernoff {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {β p_bad δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {T r m : ℕ} (pts : Fin m → V)
    (hsep : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      2 * (2 * T + 2 * r + 3) < G.dist (pts k₁) (pts k₂))
    (hsingle : ∀ k : Fin m,
      ((geomShiftTruncPMF M β T).toOuterMeasure
        {g | ¬ HasClusterGap G M (fun w ↦ (g w).1) (pts k) r}).toReal ≤ p_bad) :
    ((geomShiftTruncPMF M β T).toOuterMeasure
      {g | (1 + δ) * ((m : ℝ) * p_bad) ≤
        (by classical
          exact ∑ k : Fin m, if ¬ HasClusterGap G M (fun w ↦ (g w).1)
            (pts k) r then (1 : ℝ) else 0)}).toReal ≤
      Real.exp (-(δ ^ 2 / 3) * ((m : ℝ) * p_bad)) := by
  classical
  -- Partition `M` into `m` pairwise disjoint local balls `ball k` plus remainder `remBall`:
  let rad : ℕ := 2 * T + 2 * r + 3
  let ball (k : Fin m) : Finset M := Finset.univ.filter fun w : M ↦ G.dist (pts k) w.1 ≤ rad
  have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (ball k₁) (ball k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have d1 : G.dist (pts k₁) w.1 ≤ rad := (Finset.mem_filter.mp hw₁).2
    have d2 : G.dist (pts k₂) w.1 ≤ rad := (Finset.mem_filter.mp hw₂).2
    have htri : G.dist (pts k₁) (pts k₂) ≤ G.dist (pts k₁) w.1 + G.dist w.1 (pts k₂) :=
      hconn.dist_triangle
    have hcomm : G.dist w.1 (pts k₂) = G.dist (pts k₂) w.1 := SimpleGraph.dist_comm
    have hgt := hsep k₁ k₂ hne
    omega
  -- Independent per-ball PMFs `q k` plus remainder `qRem`:
  let remBall : Finset M := Finset.univ \ (Finset.univ.biUnion ball)
  let pElem : PMF (Fin (T + 1)) := geomTruncPMF β T
  let q (k : Fin m) : PMF (ball k → Fin (T + 1)) := Cslib.Probability.PMF.pi fun _ ↦ pElem
  let qRem : PMF (remBall → Fin (T + 1)) := Cslib.Probability.PMF.pi fun _ ↦ pElem
  -- Bijection between `M → Fin (T + 1)` and per-ball × remainder tables:
  let splitFn (g : M → Fin (T + 1)) :
      (∀ k : Fin m, ball k → Fin (T + 1)) × (remBall → Fin (T + 1)) :=
    (fun k w ↦ g w.1, fun w ↦ g w.1)
  have hmem_part : ∀ w : M, (∃ k : Fin m, w ∈ ball k) ∨ w ∈ remBall := fun w ↦ by
    by_cases hex : ∃ k : Fin m, w ∈ ball k
    · exact Or.inl hex
    · right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact hex
  let joinFn (pair : (∀ k : Fin m, ball k → Fin (T + 1)) × (remBall → Fin (T + 1))) :
      M → Fin (T + 1) := fun w ↦
    if h : ∃ k : Fin m, w ∈ ball k then
      pair.1 (Classical.choose h) ⟨w, Classical.choose_spec h⟩
    else
      pair.2 ⟨w, (hmem_part w).resolve_left h⟩
  have hsplit_join : ∀ pair, splitFn (joinFn pair) = pair := by
    rintro ⟨fb, fr⟩
    refine Prod.ext (funext fun k ↦ funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · dsimp only [splitFn, joinFn]
      have hex : ∃ k' : Fin m, w.1 ∈ ball k' := ⟨k, w.2⟩
      rw [dite_eq_left hex]
      have hk_eq : Classical.choose hex = k := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec hex) w.2
      generalize_proofs hmem
      revert hmem
      rw [hk_eq]
      intro hmem; rfl
    · dsimp only [splitFn, joinFn]
      have hnot : ¬ ∃ k' : Fin m, w.1 ∈ ball k' := by
        have hmem := (Finset.mem_sdiff.mp w.2).2
        simpa [Finset.mem_biUnion] using hmem
      rw [dite_eq_right hnot]
  have hjoin_split : ∀ g, joinFn (splitFn g) = g := by
    intro g; funext w
    dsimp only [joinFn, splitFn]
    split_ifs <;> rfl
  let equiv : (M → Fin (T + 1)) ≃
      ((∀ k : Fin m, ball k → Fin (T + 1)) × (remBall → Fin (T + 1))) :=
    ⟨splitFn, joinFn, hjoin_split, hsplit_join⟩
  -- Local indicator `score k` testing `¬ HasClusterGap` using default 0 outside `ball k`:
  let extBall (k : Fin m) (gk : ball k → Fin (T + 1)) : M → Fin (T + 1) := fun w ↦
    if hw : w ∈ ball k then gk ⟨w, hw⟩ else ⟨0, Nat.zero_lt_succ T⟩
  let score (k : Fin m) (gk : ball k → Fin (T + 1)) : ℝ :=
    if ¬ HasClusterGap G M (fun w ↦ (extBall k gk w).1) (pts k) r then 1 else 0
  have hscore_eq : ∀ (k : Fin m) (g : M → Fin (T + 1)),
      score k (fun w : ball k ↦ g w.1) =
        if ¬ HasClusterGap G M (fun w ↦ (g w).1) (pts k) r then 1 else 0 := by
    intro k g
    have hiff := hasClusterGap_congr_ball hM (T := T) (r := r)
      (g₁ := fun w ↦ (extBall k (fun u : ball k ↦ g u.1) w).1)
      (g₂ := fun w ↦ (g w).1)
      (fun w ↦ Nat.lt_succ_iff.mp (extBall k (fun u : ball k ↦ g u.1) w).2)
      (fun w ↦ Nat.lt_succ_iff.mp (g w).2)
      (v := pts k)
      (fun w hw ↦ by
        have hmem : w ∈ ball k := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        simp [extBall, hmem])
    simp only [score, hiff]
  -- Pushing `geomShiftTruncPMF M β T` forward along `fun g k w ↦ g w.1` equals `PMF.pi q`!
  have hmap_pi : (geomShiftTruncPMF M β T).map (fun g (k : Fin m) (w : ball k) ↦ g w.1) =
      Cslib.Probability.PMF.pi q := by
    ext fb
    rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply]
    -- Reindex the `tsum` over `g : M → Fin (T + 1)` via `equiv`:
    have hprod_split : ∀ g : M → Fin (T + 1),
        geomShiftTruncPMF M β T g =
          (∏ k : Fin m, q k (fun w : ball k ↦ g w.1)) * qRem (fun w : remBall ↦ g w.1) := by
      intro g
      rw [geomShiftTruncPMF_eq_pi, Cslib.Probability.PMF.pi_apply]
      have hcov : Finset.univ = (Finset.univ.biUnion ball) ∪ remBall := by
        ext w; simp only [Finset.mem_union, Finset.mem_univ, true_iff, Finset.mem_biUnion, true_and]
        exact hmem_part w
      have hdisj_rem : Disjoint (Finset.univ.biUnion ball) remBall := disjoint_sdiff_self_right
      rw [hcov, Finset.prod_union hdisj_rem,
        Finset.prod_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Cslib.Probability.PMF.pi_apply, Finset.univ_eq_attach]
        exact (Finset.prod_attach (ball k) fun w ↦ pElem (g w)).symm
      · rw [Cslib.Probability.PMF.pi_apply, Finset.univ_eq_attach]
        exact (Finset.prod_attach remBall fun w ↦ pElem (g w)).symm
    have hsum_eq :
        (∑' g : M → Fin (T + 1),
          if fb = (fun k w ↦ g w.1) then geomShiftTruncPMF M β T g else 0) =
          ∑' fr : remBall → Fin (T + 1),
            (∏ k : Fin m, q k (fb k)) * qRem fr := by
      rw [tsum_fintype, Fintype.sum_equiv equiv
        (fun g ↦ if fb = (fun k w ↦ g w.1) then geomShiftTruncPMF M β T g else 0)
        (fun pair ↦ if fb = (fun k w ↦ (joinFn pair) w.1) then
          geomShiftTruncPMF M β T (joinFn pair) else 0)
        (fun g ↦ by
          have h1 : joinFn (equiv g) = g := hjoin_split g
          rw [h1])]
      rw [Fintype.sum_prod_type]
      have houter : ∀ fb' : (∀ k : Fin m, ball k → Fin (T + 1)),
          (∑ fr : remBall → Fin (T + 1),
            if fb = (fun k w ↦ (joinFn (fb', fr)) w.1) then
              geomShiftTruncPMF M β T (joinFn (fb', fr)) else 0) =
          if fb' = fb then ∑ fr : remBall → Fin (T + 1), (∏ k : Fin m, q k (fb k)) * qRem fr
          else 0 := by
        intro fb'
        have hproj : ∀ fr, (fun k (w : ball k) ↦ (joinFn (fb', fr)) w.1) = fb' := fun fr ↦
          congrArg Prod.fst (hsplit_join (fb', fr))
        have hproj_rem : ∀ fr, (fun (w : remBall) ↦ (joinFn (fb', fr)) w.1) = fr := fun fr ↦
          congrArg Prod.snd (hsplit_join (fb', fr))
        by_cases hfb : fb' = fb
        · subst hfb
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun fr _ ↦ ?_
          have hpk : ∀ k, (fun w : ball k ↦ (joinFn (fb', fr)) w.1) = fb' k := fun k ↦
            congrFun (hproj fr) k
          rw [hproj fr, ite_eq_left rfl, hprod_split, hproj_rem fr]
          simp_rw [hpk]
        · have hne : fb ≠ fb' := Ne.symm hfb
          simp only [hfb, ↓reduceIte]
          exact Finset.sum_eq_zero fun fr _ ↦ by rw [hproj fr, ite_eq_right hne]
      simp_rw [houter]
      rw [Finset.sum_ite_eq' Finset.univ fb, ite_eq_left (Finset.mem_univ fb), tsum_fintype]
    refine (tsum_congr fun a ↦ by by_cases h : fb = fun k w ↦ a w.1 <;> simp [h]).trans
      (hsum_eq.trans ?_)
    rw [ENNReal.tsum_mul_left, qRem.tsum_coe, mul_one]
  -- Check mean of `score k` under `q k` equals `ℙ(¬ HasClusterGap ... (pts k)) ≤ p_bad`:
  have hmean_k : ∀ k : Fin m,
      (∑ gk : ball k → Fin (T + 1), (q k gk).toReal * score k gk) ≤ p_bad := by
    intro k
    have hmarg : (geomShiftTruncPMF M β T).map
        (fun (g : M → Fin (T + 1)) (w : ball k) ↦ g w.1) = q k := by
      have h1 : (fun (g : M → Fin (T + 1)) (w : ball k) ↦ g w.1) =
          (fun fb : (∀ j : Fin m, ball j → Fin (T + 1)) ↦ fb k) ∘
            (fun (g : M → Fin (T + 1)) (j : Fin m) (w : ball j) ↦ g w.1) := rfl
      rw [h1, ← PMF.map_comp, hmap_pi]
      exact pmf_pi_map_eval q k
    have hscore_sum : (∑ gk : ball k → Fin (T + 1), (q k gk).toReal * score k gk) =
        ((q k).toOuterMeasure
          {gk | ¬ HasClusterGap G M (fun w ↦ (extBall k gk w).1) (pts k) r}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rfl
    rw [hscore_sum, ← hmarg, PMF.toOuterMeasure_map_apply]
    have hpre : (fun (g : M → Fin (T + 1)) (w : ball k) ↦ g w.1) ⁻¹'
        {gk | ¬ HasClusterGap G M (fun w ↦ (extBall k gk w).1) (pts k) r} =
        {g : M → Fin (T + 1) | ¬ HasClusterGap G M (fun w ↦ (g w).1) (pts k) r} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact not_congr (hasClusterGap_congr_ball hM
        (fun w ↦ Nat.lt_succ_iff.mp (extBall k (fun u : ball k ↦ g u.1) w).2)
        (fun w ↦ Nat.lt_succ_iff.mp (g w).2)
        (fun w hw ↦ by
          have hmem : w ∈ ball k := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
          simp [extBall, hmem]))
    rw [hpre]
    exact hsingle k
  have hmean_tot :
      (∑ k : Fin m, ∑ gk : ball k → Fin (T + 1), (q k gk).toReal * score k gk) ≤
        (m : ℝ) * p_bad := by
    calc ∑ k : Fin m, ∑ gk : ball k → Fin (T + 1), (q k gk).toReal * score k gk
        ≤ ∑ _k : Fin m, p_bad := Finset.sum_le_sum fun k _ ↦ hmean_k k
      _ = (m : ℝ) * p_bad := by simp [nsmul_eq_mul]
  have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one q score
    (fun k gk _ ↦ by
      dsimp only [score]
      split_ifs <;> simp)
    hmean_tot hδ0 hδ1
  -- Rewrite event via `hmap_pi` and `hscore_eq`:
  have hpre_ev :
      {g : M → Fin (T + 1) | (1 + δ) * ((m : ℝ) * p_bad) ≤
        ∑ k : Fin m, if ¬ HasClusterGap G M (fun w ↦ (g w).1) (pts k) r then
          (1 : ℝ) else 0} =
      (fun (g : M → Fin (T + 1)) (k : Fin m) (w : ball k) ↦ g w.1) ⁻¹'
        {fb : ∀ k : Fin m, ball k → Fin (T + 1) |
          (1 + δ) * ((m : ℝ) * p_bad) ≤ ∑ k : Fin m, score k (fb k)} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    simp_rw [hscore_eq]
  rw [hpre_ev, ← PMF.toOuterMeasure_map_apply, hmap_pi]
  convert hchern using 2
  ring

end ClusterGapAndCoarseBoundary

section WeightedSpreadSupermartingale

/-- **Stopped Exponential Supermartingale Tail Bound** (`weightedSpread_tail_le`):
Suppose a Markov chain `kern : α → PMF α` tracks a progress coordinate `pos : α → ℝ` and
clock `clk : α → ℝ`, starting from `(pos a₀ = 0, clk a₀ = 0)`. Whenever `pos a < target`,
one step satisfies the exponential supermartingale drift condition
`∑' b, kern a b * ofReal (exp (-θ * ((pos b - pos a) - (clk b - clk a)))) ≤ 1`
(and `pos b ≥ target` once `pos a ≥ target`), then after ANY `Q` steps, the probability that
the chain has NOT reached `target` while having elapsed clock `clk b ≥ target + T_base` is at most
`Real.exp (-θ * T_base)`. -/
theorem weightedSpread_tail_le {α : Type*} (kern : α → PMF α)
    (pos clk : α → ℝ) {θ target T_base : ℝ} (hθ : 0 < θ)
    (hstep_stop : ∀ a, target ≤ pos a →
      ∀ b ∈ (kern a).support, target ≤ pos b ∧ clk b = clk a)
    (hstep_drift : ∀ a, pos a < target →
      (∑' b, kern a b *
        ENNReal.ofReal (Real.exp (-θ * ((pos b - pos a) - (clk b - clk a))))) ≤ 1)
    (Q : ℕ) (a₀ : α) (hpos0 : pos a₀ = 0) (hclk0 : clk a₀ = 0) :
    ((iterBind kern Q a₀).toOuterMeasure
      {b | pos b < target ∧ target + T_base ≤ clk b}).toReal ≤
      Real.exp (-θ * T_base) := by
  classical
  let Φ (a : α) : ℝ≥0∞ :=
    if target ≤ pos a then 0 else ENNReal.ofReal (Real.exp (-θ * (pos a - clk a)))
  have hsuper : ∀ a, ∑' b, kern a b * Φ b ≤ Φ a := fun a ↦ by
    by_cases hdone : target ≤ pos a
    · simp only [Φ, hdone, ↓reduceIte]
      have h0 : ∀ b, kern a b * (if target ≤ pos b then 0 else
          ENNReal.ofReal (Real.exp (-θ * (pos b - clk b)))) = 0 := fun b ↦ by
        by_cases hsupp : b ∈ (kern a).support
        · simp [(hstep_stop a hdone b hsupp).1]
        · have hz : kern a b = 0 := by simpa [PMF.mem_support_iff] using hsupp
          simp [hz]
      simp_rw [h0, tsum_zero, le_refl]
    · have hlt : pos a < target := lt_of_not_ge hdone
      simp only [Φ, hdone, ↓reduceIte]
      have hpt : ∀ b, kern a b * (if target ≤ pos b then 0 else
            ENNReal.ofReal (Real.exp (-θ * (pos b - clk b)))) ≤
          ENNReal.ofReal (Real.exp (-θ * (pos a - clk a))) *
            (kern a b * ENNReal.ofReal (Real.exp (-θ * ((pos b - pos a) - (clk b - clk a))))) :=
        fun b ↦ by
          by_cases hdb : target ≤ pos b
          · simp [hdb]
          · simp only [hdb, ↓reduceIte]
            have hexp : Real.exp (-θ * (pos b - clk b)) =
                Real.exp (-θ * (pos a - clk a)) *
                  Real.exp (-θ * ((pos b - pos a) - (clk b - clk a))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
            exact le_of_eq (by ring)
      calc ∑' b, kern a b * (if target ≤ pos b then 0 else
              ENNReal.ofReal (Real.exp (-θ * (pos b - clk b))))
          ≤ ∑' b, ENNReal.ofReal (Real.exp (-θ * (pos a - clk a))) *
              (kern a b * ENNReal.ofReal (Real.exp (-θ * ((pos b - pos a) - (clk b - clk a))))) :=
            tsum_le_tsum hpt
        _ = ENNReal.ofReal (Real.exp (-θ * (pos a - clk a))) *
              ∑' b, kern a b *
                ENNReal.ofReal (Real.exp (-θ * ((pos b - pos a) - (clk b - clk a)))) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Real.exp (-θ * (pos a - clk a))) * 1 :=
            mul_le_mul_of_nonneg_left (hstep_drift a hlt) zero_le
        _ = ENNReal.ofReal (Real.exp (-θ * (pos a - clk a))) := mul_one _
  have hiter := iterBind_supermartingale_le kern Φ hsuper Q a₀
  have hΦ0 : Φ a₀ ≤ 1 := by
    dsimp only [Φ]
    split_ifs
    · exact zero_le
    · rw [hpos0, hclk0, sub_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  -- Markov's inequality on `E := {b | pos b < target ∧ target + T_base ≤ clk b}`:
  let E : Set α := {b | pos b < target ∧ target + T_base ≤ clk b}
  have hmarkov_enn :
      ENNReal.ofReal (Real.exp (θ * T_base)) * (iterBind kern Q a₀).toOuterMeasure E ≤
        ∑' b, iterBind kern Q a₀ b * Φ b := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b ↦ ?_
    by_cases hb : b ∈ E
    · rw [Set.indicator_of_mem hb]
      rcases hb with ⟨hlt, hclk⟩
      have hnot : ¬ target ≤ pos b := not_le_of_gt hlt
      simp only [Φ, hnot, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
      refine Real.exp_le_exp.mpr ?_
      have hdiff : T_base ≤ -(pos b - clk b) := by linarith
      nlinarith
    · rw [Set.indicator_of_notMem hb, mul_zero]; exact zero_le
  have hmul_le : ENNReal.ofReal (Real.exp (θ * T_base)) *
      (iterBind kern Q a₀).toOuterMeasure E ≤ 1 :=
    hmarkov_enn.trans (hiter.trans hΦ0)
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)),
    ENNReal.toReal_one] at htr
  have hpos_exp : 0 < Real.exp (θ * T_base) := Real.exp_pos _
  have hinv : Real.exp (-θ * T_base) = (Real.exp (θ * T_base))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hdiv : ((iterBind kern Q a₀).toOuterMeasure E).toReal ≤
      (Real.exp (θ * T_base))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos_exp, mul_comm]
    exact htr
  rw [hinv]
  exact hdiv

end WeightedSpreadSupermartingale

section WeightedDistanceAndPipelining

/-- Vertex-weighted walk length `walkWeight w p`: sums `w v` over all vertices departed along `p`
(i.e. `0` on `.nil`, and `w u + walkWeight w q` on `.cons hadj q`). -/
def walkWeight {V : Type*} {G : SimpleGraph V} (w : V → ℝ) : ∀ {u y : V}, G.Walk u y → ℝ
  | _, _, .nil => 0
  | u, _, .cons _ q => w u + walkWeight w q

theorem walkWeight_nil {V : Type*} {G : SimpleGraph V} (w : V → ℝ) (u : V) :
    walkWeight w (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  rw [walkWeight]

theorem walkWeight_cons {V : Type*} {G : SimpleGraph V} (w : V → ℝ) {u v y : V}
    (h : G.Adj u v) (q : G.Walk v y) :
    walkWeight w (SimpleGraph.Walk.cons h q) = w u + walkWeight w q := by
  rw [walkWeight]

theorem walkWeight_append {V : Type*} {G : SimpleGraph V} (w : V → ℝ) {u v y : V}
    (p : G.Walk u v) (q : G.Walk v y) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp [walkWeight_nil]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkWeight_cons, ih, add_assoc]

theorem walkWeight_nonneg {V : Type*} {G : SimpleGraph V} {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v)
    {u y : V} (p : G.Walk u y) : 0 ≤ walkWeight w p := by
  induction p with
  | nil => rw [walkWeight_nil]
  | @cons a _ _ _ _ ih => rw [walkWeight_cons]; linarith [hw0 a]

theorem walkWeight_le_mul_length {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {C_max : ℝ}
    (hwmax : ∀ v, w v ≤ C_max) {u y : V} (p : G.Walk u y) :
    walkWeight w p ≤ C_max * (p.length : ℝ) := by
  induction p with
  | nil => simp [walkWeight_nil]
  | @cons a _ _ _ q ih =>
    rw [walkWeight_cons, SimpleGraph.Walk.length_cons]
    push_cast
    linarith [hwmax a]

theorem walkWeight_eq_sum_getVert {V : Type*} {G : SimpleGraph V} (w : V → ℝ) {u y : V}
    (p : G.Walk u y) :
    walkWeight w p = ∑ i ∈ Finset.range p.length, w (p.getVert i) := by
  induction p with
  | nil => simp [walkWeight_nil]
  | cons h q ih =>
    rw [walkWeight_cons, SimpleGraph.Walk.length_cons, Finset.sum_range_succ',
      SimpleGraph.Walk.getVert_zero, ih, add_comm]
    congr 1

/-- Bypassing cycles never increases `walkWeight` when vertex weights are nonnegative. -/
theorem walkWeight_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw0 : ∀ v, 0 ≤ w v) {u y : V} (p : G.Walk u y) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.bypass]
    split_ifs with hmem
    · -- `a ∈ q.bypass.support`: dropping prefix up to `a` only drops nonnegative weights!
      have hdrop : ∀ {x y : V} (r : G.Walk x y) (hr : a ∈ r.support),
          walkWeight w (r.dropUntil a hr) ≤ walkWeight w r := by
        intro x y r hr
        induction r with
        | nil =>
          rcases List.mem_singleton.mp hr with rfl
          rfl
        | @cons x₁ x₂ y h' r' ihr =>
          rw [SimpleGraph.Walk.dropUntil]
          split_ifs with hxa
          · subst hxa; exact le_rfl
          · have hmem' : a ∈ r'.support := by
              rcases List.mem_cons.mp hr with rfl | h'
              · exact absurd rfl hxa
              · exact h'
            have hle := ihr hmem'
            rw [walkWeight_cons]
            linarith [hw0 x₁]
      have h1 := hdrop q.bypass hmem
      rw [walkWeight_cons]
      linarith [hw0 a]
    · rw [walkWeight_cons, walkWeight_cons]
      linarith

/-- Vertex-weighted shortest-walk distance `distW G w u y` on a finite connected graph `G`,
defined as the infimum of `walkWeight w p` over all walks `p : G.Walk u y` (attained by a simple
path of length `< Fintype.card V`). -/
noncomputable def distW {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (u y : V) : ℝ :=
  sInf (Set.range fun p : G.Walk u y ↦ walkWeight w p)

/-- Existence of a simple path `p : G.Walk u y` (`p.IsPath`) attaining `distW G w u y`. -/
theorem exists_distW_path {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) (u y : V) :
    ∃ p : G.Walk u y, p.IsPath ∧ walkWeight w p = distW G w u y ∧
      ∀ q : G.Walk u y, walkWeight w p ≤ walkWeight w q := by
  classical
  have := Fintype.ofFinite V
  -- The set of all simple paths `G.Path u y` is finite (via support injection) and nonempty:
  have hfin : Finite (G.Path u y) := by
    refine Finite.of_injective (f := fun (p : G.Path u y) (i : Fin (Fintype.card V)) ↦
      p.1.support[i.1]?) ?_
    intro p q hpq
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    refine List.ext_getElem? fun i ↦ ?_
    by_cases hi : i < Fintype.card V
    · exact congrFun hpq ⟨i, hi⟩
    · have hp_le : p.1.support.length ≤ Fintype.card V := p.2.support_nodup.length_le_card
      have hq_le : q.1.support.length ≤ Fintype.card V := q.2.support_nodup.length_le_card
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  let : Fintype (G.Path u y) := Fintype.ofFinite (G.Path u y)
  let paths : Finset (G.Path u y) := Finset.univ
  have hne : paths.Nonempty := by
    rcases hconn u y with ⟨w0⟩
    exact ⟨w0.toPath, Finset.mem_univ _⟩
  rcases Finset.exists_min_image paths (fun p ↦ walkWeight w p.1) hne with ⟨pMin, _, hmin⟩
  have hle_all : ∀ q : G.Walk u y, walkWeight w pMin.1 ≤ walkWeight w q := fun q ↦
    (hmin q.toPath (Finset.mem_univ _)).trans (walkWeight_bypass_le hw0 q)
  have heq : walkWeight w pMin.1 = distW G w u y := by
    apply le_antisymm
    · refine le_csInf ⟨walkWeight w pMin.1, pMin.1, rfl⟩ ?_
      rintro _ ⟨q, rfl⟩
      exact hle_all q
    · refine csInf_le ⟨0, ?_⟩ ⟨pMin.1, rfl⟩
      rintro _ ⟨q, rfl⟩
      exact walkWeight_nonneg hw0 q
  exact ⟨pMin.1, pMin.2, heq, hle_all⟩

theorem distW_nonneg {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) (u y : V) : 0 ≤ distW G w u y := by
  rcases exists_distW_path hconn hw0 u y with ⟨p, _, hp, _⟩
  rw [← hp]; exact walkWeight_nonneg hw0 p

theorem distW_le_walkWeight {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) {u y : V} (q : G.Walk u y) :
    distW G w u y ≤ walkWeight w q := by
  rcases exists_distW_path hconn hw0 u y with ⟨p, _, hp, hle⟩
  rw [← hp]; exact hle q

theorem distW_triangle {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) (u v y : V) :
    distW G w u y ≤ distW G w u v + distW G w v y := by
  rcases exists_distW_path hconn hw0 u v with ⟨p₁, _, hp₁, _⟩
  rcases exists_distW_path hconn hw0 v y with ⟨p₂, _, hp₂, _⟩
  rw [← hp₁, ← hp₂, ← walkWeight_append]
  exact distW_le_walkWeight hconn hw0 (p₁.append p₂)

theorem distW_le_mul_dist {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} {C_max : ℝ} (hw0 : ∀ v, 0 ≤ w v) (hwmax : ∀ v, w v ≤ C_max)
    (u y : V) :
    distW G w u y ≤ C_max * (G.dist u y : ℝ) := by
  rcases hconn.exists_walk_length_eq_dist u y with ⟨p, hp⟩
  rw [← hp]
  exact (distW_le_walkWeight hconn hw0 p).trans (walkWeight_le_mul_length hwmax p)

/-- Along any `distW`-optimal walk `p : G.Walk u y`, every prefix/suffix split at index `i` is
exact: `distW G w u (p.getVert i) + distW G w (p.getVert i) y = distW G w u y` and
`walkWeight w (p.drop i) = distW G w (p.getVert i) y`! -/
theorem walkWeight_split_optimal {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) {u y : V} (p : G.Walk u y)
    (hopt : walkWeight w p = distW G w u y) (i : ℕ) (hi : i ≤ p.length) :
    distW G w u (p.getVert i) = ∑ k ∈ Finset.range i, w (p.getVert k) ∧
    distW G w (p.getVert i) y = ∑ k ∈ Finset.Ico i p.length, w (p.getVert k) := by
  -- Split `p` into prefix `p₁` of length `i` and suffix `p₂` of length `p.length - i`:
  have hsplit : ∀ {a b : V} (r : G.Walk a b) (k : ℕ), k ≤ r.length →
      ∃ (v : V) (_ : v = r.getVert k) (r₁ : G.Walk a v) (r₂ : G.Walk v b),
        walkWeight w r₁ = ∑ j ∈ Finset.range k, w (r.getVert j) ∧
        walkWeight w r₂ = ∑ j ∈ Finset.Ico k r.length, w (r.getVert j) := by
    intro a b r k
    induction r generalizing k with
    | @nil a =>
      intro hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨a, by simp, SimpleGraph.Walk.nil, SimpleGraph.Walk.nil,
        by rw [walkWeight_nil]; simp, by rw [walkWeight_nil]; simp⟩
    | @cons a₁ a₂ b h r' ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨a₁, by simp, SimpleGraph.Walk.nil, SimpleGraph.Walk.cons h r',
          by simp [walkWeight_nil], ?_⟩
        rw [walkWeight_eq_sum_getVert, Nat.Ico_zero_eq_range]
      | succ k' =>
        rw [SimpleGraph.Walk.length_cons] at hk
        rcases ih k' (by omega) with ⟨v, hv, r₁, r₂, hr₁, hr₂⟩
        refine ⟨v, hv.trans (by simp [SimpleGraph.Walk.getVert_cons_succ]),
          SimpleGraph.Walk.cons h r₁, r₂, ?_, ?_⟩
        · rw [walkWeight_cons, hr₁, Finset.sum_range_succ',
            SimpleGraph.Walk.getVert_zero, add_comm]
          congr 1
        · rw [hr₂, SimpleGraph.Walk.length_cons]
          have hbij : ∑ j ∈ Finset.Ico (k' + 1) (r'.length + 1),
              w ((SimpleGraph.Walk.cons h r').getVert j) =
              ∑ j ∈ Finset.Ico k' r'.length, w (r'.getVert j) := by
            refine Finset.sum_bij (fun j _ ↦ j - 1)
              (fun j hj ↦ Finset.mem_Ico.mpr (by
                have := Finset.mem_Ico.mp hj; omega))
              (fun j₁ hj₁ j₂ hj₂ hsub ↦ by
                have h1 := Finset.mem_Ico.mp hj₁; have h2 := Finset.mem_Ico.mp hj₂; omega)
              (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr (by
                have := Finset.mem_Ico.mp hj; omega), by omega⟩)
              (fun j hj ↦ by
                have h1 := Finset.mem_Ico.mp hj
                have hj1 : j = (j - 1) + 1 := by omega
                conv_lhs => rw [hj1, SimpleGraph.Walk.getVert_cons_succ])
          exact hbij.symm
  rcases hsplit p i hi with ⟨v, hv, p₁, p₂, hp₁, hp₂⟩
  subst hv
  have hle1 : distW G w u (p.getVert i) ≤ ∑ k ∈ Finset.range i, w (p.getVert k) :=
    hp₁ ▸ distW_le_walkWeight hconn hw0 p₁
  have hle2 : distW G w (p.getVert i) y ≤ ∑ k ∈ Finset.Ico i p.length, w (p.getVert k) :=
    hp₂ ▸ distW_le_walkWeight hconn hw0 p₂
  have hsum_tot : (∑ k ∈ Finset.range i, w (p.getVert k)) +
      (∑ k ∈ Finset.Ico i p.length, w (p.getVert k)) = distW G w u y := by
    rw [← hopt, walkWeight_eq_sum_getVert]
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (fun k ↦ w (p.getVert k)) (Nat.zero_le i) hi
  have htri : distW G w u y ≤ distW G w u (p.getVert i) + distW G w (p.getVert i) y :=
    distW_triangle hconn hw0 u (p.getVert i) y
  exact ⟨by linarith, by linarith⟩

/-- **Abstract Single-Token Spread Property** on a message trace `msgAt : ℕ → V → Option Msg`
along designated walks `walkOf u y : G.Walk u y` (chosen as `distW`-optimal paths): whenever
`m_cur` is unblocked on the suffix of `walkOf u y` starting at `i₀` throughout `[t₀, t₁]` and
`t₁ - t₀ ≥ distW (p i₀) y + T_base + T_step`, vertex `y` learns `≥ m_cur` by `t₁`. -/
@[expose] def UnblockedWalkSpreadProp {V Msg : Type*} [LinearOrder Msg]
    (G : SimpleGraph V)
    (w : V → ℝ) (walkOf : ∀ u y : V, G.Walk u y) (L_max T_step : ℕ) (T_base : ℝ)
    (msgAt : ℕ → V → Option Msg) : Prop :=
  ∀ (m_prev m_cur : Option Msg),
    (∀ t v m, msgAt t v = some m → optGt (some m) m_prev = true → optLe m_cur (some m)) →
    ∀ (x₀ y : V) (i₀ : ℕ), i₀ ≤ (walkOf x₀ y).length →
      ∀ (t₀ t₁ : ℕ),
        optLe m_cur (msgAt t₀ ((walkOf x₀ y).getVert i₀)) →
        (∀ t, t₀ ≤ t → t ≤ t₁ →
          ∀ i, i₀ ≤ i → i ≤ (walkOf x₀ y).length →
            optLe m_cur (msgAt t ((walkOf x₀ y).getVert i)) →
            (∀ j, i < j → j ≤ (walkOf x₀ y).length →
              ¬ optLe m_cur (msgAt t ((walkOf x₀ y).getVert j))) →
            ∀ z, G.dist ((walkOf x₀ y).getVert i) z ≤ L_max → optLe m_prev (msgAt t z)) →
        (t₀ : ℝ) + distW G w ((walkOf x₀ y).getVert i₀) y + T_base + (T_step : ℝ) ≤
          (t₁ : ℝ) →
        optLe m_cur (msgAt t₁ y)

/-- **Deterministic `|S|`-Pipelining Induction (`pipelining_induction`)**:
Under `UnblockedWalkSpreadProp` along `distW`-optimal walks `walkOf x₀ y`, monotonicity, and
soundness, EVERY vertex `y ∈ V` learns the maximum message `m_max = initVal x₀` by round
`distW G w x₀ y + |S| * Δ_pipe`, where
`Δ_pipe = T_base + T_step + C_max * L_max + 2`! -/
theorem pipelining_induction {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected)
    (w : V → ℝ) {C_max T_base : ℝ} (hw0 : ∀ v, 0 ≤ w v) (hwmax : ∀ v, w v ≤ C_max)
    (hCmax : 0 ≤ C_max) (hTbase : 0 ≤ T_base)
    (walkOf : ∀ u y : V, G.Walk u y)
    (hwalk_opt : ∀ u y, walkWeight w (walkOf u y) = distW G w u y)
    {L_max T_step : ℕ}
    (initVal : V → Option Msg) (msgAt : ℕ → V → Option Msg)
    (hmsg0 : ∀ v, optLe (initVal v) (msgAt 0 v))
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → ∀ v, optLe (msgAt t₁ v) (msgAt t₂ v))
    (hsound : ∀ t v m, msgAt t v = some m → ∃ z, initVal z = some m)
    (hspread : UnblockedWalkSpreadProp G w walkOf L_max T_step T_base msgAt)
    {x₀ : V} {m_max : Msg} (hx₀ : initVal x₀ = some m_max) :
    let S : Finset V := Finset.univ.filter fun v ↦ (initVal v).isSome = true
    let Δ_pipe : ℝ := T_base + (T_step : ℝ) + C_max * (L_max : ℝ) + 2
    ∀ (y : V) (t : ℕ),
      distW G w x₀ y + (S.card : ℝ) * Δ_pipe ≤ (t : ℝ) →
      optLe (some m_max) (msgAt t y) := by
  classical
  intro S Δ_pipe
  have hΔpos : 0 < Δ_pipe := by dsimp [Δ_pipe]; positivity
  -- Collect all distinct genuine messages in sorted ascending order `sortedM`:
  let M_set : Finset Msg := Finset.univ.biUnion fun v ↦
    match initVal v with | some m => {m} | none => ∅
  have hm_mem : ∀ v m, initVal v = some m → m ∈ M_set := fun v m hm ↦
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp [hm]⟩
  have hM_card : M_set.card ≤ S.card := by
    let f : V → Finset Msg := fun v ↦ match initVal v with | some m => {m} | none => ∅
    have hsub : M_set ⊆ S.biUnion f := by
      intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨v, _, hmv⟩
      refine Finset.mem_biUnion.mpr ⟨v, ?_, hmv⟩
      cases hiv : initVal v with
      | none => simp [hiv] at hmv
      | some m' => exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hiv]⟩
    calc M_set.card ≤ (S.biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (f v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ ↦ by
            dsimp only [f]; cases initVal v <;> simp
      _ = S.card := by simp
  let sortedM : List Msg := M_set.sort (· ≤ ·)
  have hlen : sortedM.length = M_set.card := Finset.length_sort _
  have hsorted_lt : ∀ i j (hi : i < sortedM.length) (hj : j < sortedM.length),
      i < j → sortedM[i] < sortedM[j] := fun i j hi hj hij ↦
    lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp (Finset.pairwise_sort M_set (· ≤ ·)) i j hi hj hij)
      (List.pairwise_iff_getElem.mp (Finset.sort_nodup M_set (· ≤ ·)) i j hi hj hij)
  have hmem_sorted : ∀ m, m ∈ M_set ↔ ∃ i : Fin sortedM.length, sortedM[i.1] = m := by
    intro m
    rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨⟨i, hi⟩, heq⟩,
      fun ⟨⟨i, hi⟩, heq⟩ ↦ ⟨i, hi, heq⟩⟩
  -- Let `k_max` be the index of `m_max` in `sortedM`:
  rcases (hmem_sorted m_max).mp (hm_mem x₀ m_max hx₀) with ⟨k_max, hk_max⟩
  have hind : ∀ k (hk : k < sortedM.length), k ≤ k_max.1 →
      ∀ (y : V) (t : ℕ),
        distW G w x₀ y + ((k + 1 : ℕ) : ℝ) * Δ_pipe ≤ (t : ℝ) →
        optLe (some sortedM[k]) (msgAt t y) := by
    intro k
    induction k with
    | zero =>
      intro hk _ y t ht
      have hmin_all : ∀ t' v m, msgAt t' v = some m →
          optGt (some m) none = true → optLe (some sortedM[0]) (some m) := by
        intro t' v m hmv _
        rcases hsound t' v m hmv with ⟨z, hz⟩
        rcases (hmem_sorted m).mp (hm_mem z m hz) with ⟨⟨im, him⟩, rfl⟩
        rw [optLe_some_iff]
        by_cases h0 : im = 0
        · subst h0; exact le_rfl
        · exact le_of_lt (hsorted_lt 0 im hk him (by omega))
      have hx0_le : optLe (some sortedM[0]) (msgAt 0 ((walkOf x₀ y).getVert 0)) := by
        rw [SimpleGraph.Walk.getVert_zero]
        have hle_max : optLe (some sortedM[0]) (some m_max) := by
          rw [← hk_max, optLe_some_iff]
          by_cases h0 : k_max.1 = 0
          · simp [h0]
          · exact le_of_lt (hsorted_lt 0 k_max.1 hk k_max.2 (by omega))
        exact optLe_trans hle_max (hx₀ ▸ hmsg0 x₀)
      refine hspread none (some sortedM[0]) hmin_all x₀ y 0 (Nat.zero_le _) 0 t hx0_le
        (fun _ _ _ _ _ _ _ _ z _ ↦ optLe_none _) ?_
      rw [SimpleGraph.Walk.getVert_zero]
      push_cast at ht ⊢
      dsimp only [Δ_pipe] at ht
      have hCL : 0 ≤ C_max * (L_max : ℝ) := by positivity
      linarith
    | succ k ih =>
      intro hk hkle y t ht
      have hih := ih (by omega) (by omega)
      -- Every genuine message strictly greater than `sortedM[k]` is `≥ sortedM[k + 1]`!
      have hnext_all : ∀ t' v m, msgAt t' v = some m →
          optGt (some m) (some sortedM[k]) = true →
          optLe (some sortedM[k + 1]) (some m) := by
        intro t' v m hmv hgt
        rw [optGt_some_some, decide_eq_true_eq] at hgt
        rcases hsound t' v m hmv with ⟨z, hz⟩
        rcases (hmem_sorted m).mp (hm_mem z m hz) with ⟨⟨im, him⟩, rfl⟩
        rw [optLe_some_iff]
        have hlt_idx : k < im := by
          by_contra hle_i
          push Not at hle_i
          rcases eq_or_lt_of_le hle_i with rfl | hlt'
          · exact lt_irrefl _ hgt
          · exact lt_asymm hgt (hsorted_lt im k him (by omega) hlt')
        by_cases heq_i : k + 1 = im
        · subst heq_i; exact le_rfl
        · exact le_of_lt (hsorted_lt (k + 1) im hk him (by omega))
      -- Follow the `distW`-optimal walk `p := walkOf x₀ y`!
      let p : G.Walk x₀ y := walkOf x₀ y
      have hx0_cur : optLe (some sortedM[k + 1]) (msgAt 0 (p.getVert 0)) := by
        rw [SimpleGraph.Walk.getVert_zero]
        have hle_max : optLe (some sortedM[k + 1]) (some m_max) := by
          rw [← hk_max, optLe_some_iff]
          rcases eq_or_lt_of_le hkle with heq | hlt
          · simp [heq]
          · exact le_of_lt (hsorted_lt (k + 1) k_max.1 hk k_max.2 hlt)
        exact optLe_trans hle_max (hx₀ ▸ hmsg0 x₀)
      -- Define frontier index `J τ := max {i ≤ p.length | optLe (some sortedM[k + 1]) (msgAt τ
      -- (p.getVert i))}`
      let reachSet (τ : ℕ) : Finset ℕ :=
        (Finset.range (p.length + 1)).filter fun i ↦ optLe (some sortedM[k +
          1]) (msgAt τ (p.getVert i))
      have hreach_ne : ∀ τ, (reachSet τ).Nonempty := fun τ ↦
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
          optLe_trans hx0_cur (hmono 0 τ (Nat.zero_le τ) _)⟩⟩
      let J (τ : ℕ) : ℕ := (reachSet τ).max' (hreach_ne τ)
      have hJ_le : ∀ τ, J τ ≤ p.length := fun τ ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
      have hJ_hold : ∀ τ, optLe (some sortedM[k + 1]) (msgAt τ (p.getVert (J τ))) := fun τ ↦
        (Finset.mem_filter.mp (Finset.max'_mem (reachSet τ) (hreach_ne τ))).2
      have hJ_max : ∀ τ j, j ≤ p.length →
          optLe (some sortedM[k + 1]) (msgAt τ (p.getVert j)) → j ≤ J τ := by
        intro τ j hj hhold
        exact Finset.le_max' (reachSet τ) j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hhold⟩)
      -- Let `t_start := ⌈((k + 1) : ℝ) * Δ_pipe + C_max * L_max⌉₊`!
      let t_guard : ℝ := ((k + 1 : ℕ) : ℝ) * Δ_pipe + C_max * (L_max : ℝ)
      let t_start : ℕ := Nat.ceil t_guard
      have ht_start_ge : t_guard ≤ (t_start : ℝ) := Nat.le_ceil t_guard
      have ht_start_lt : (t_start : ℝ) < t_guard + 1 :=
        Nat.ceil_lt_add_one (by dsimp [t_guard]; positivity)
      have ht_start_le_t : t_start ≤ t := by
        have hW0 : 0 ≤ distW G w x₀ y := distW_nonneg hconn hw0 x₀ y
        have hleR : (t_start : ℝ) ≤ (t : ℝ) := by
          have h2 : ((k + 1 + 1 : ℕ) : ℝ) * Δ_pipe =
              ((k + 1 : ℕ) : ℝ) * Δ_pipe + Δ_pipe := by
            push_cast; ring
          rw [h2] at ht
          dsimp only [Δ_pipe] at ht
          linarith
        exact_mod_cast hleR
      -- `goodT`: rounds `τ ∈ [t_start, t]` where `τ ≤ t_guard + 1 + distW x₀ (p (J τ))`:
      let goodT : Finset ℕ := (Finset.Icc t_start t).filter fun τ ↦
        (τ : ℝ) ≤ t_guard + 1 + distW G w x₀ (p.getVert (J τ))
      have hgoodT_ne : goodT.Nonempty := by
        refine ⟨t_start, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht_start_le_t⟩, ?_⟩⟩
        have hW0 : 0 ≤ distW G w x₀ (p.getVert (J t_start)) := distW_nonneg hconn hw0 _ _
        linarith
      let tStar : ℕ := goodT.max' hgoodT_ne
      have htStar_mem := Finset.mem_filter.mp (Finset.max'_mem goodT hgoodT_ne)
      have htStar_ge : t_start ≤ tStar := (Finset.mem_Icc.mp htStar_mem.1).1
      have htStar_le : tStar ≤ t := (Finset.mem_Icc.mp htStar_mem.1).2
      have htStar_bd : (tStar : ℝ) ≤ t_guard + 1 + distW G w x₀ (p.getVert (J tStar)) :=
        htStar_mem.2
      by_cases hdone : J tStar = p.length
      · have hhold := hJ_hold tStar
        rw [hdone, SimpleGraph.Walk.getVert_length] at hhold
        exact optLe_trans hhold (hmono tStar t htStar_le y)
      · -- If `tStar = t`, check whether `tStar + 1 ≤ t`:
        by_cases ht_eq : tStar = t
        · exfalso
          -- Actually if `tStar = t`, we don't have a contradiction unless `tStar < t`!
          -- Wait: CAN `tStar = t` when `J tStar < p.length`?!
          -- CHECK!! At `tStar = t`:
          -- `t ≤ t_guard + 1 + distW G w x₀ (p.getVert (J tStar))`
          -- `  ≤ ((k + 1) * Δ_pipe + C_max * L_max) + 1 + distW G w x₀ y`
          -- `  < distW G w x₀ y + (k + 2) * Δ_pipe ≤ t`!!
          -- CONTRADICTION!! Because `C_max * L_max + 1 < Δ_pipe` (by `+ 2`!)!!
          have hsplit := walkWeight_split_optimal hconn hw0 p (hwalk_opt x₀ y) (J tStar)
            (hJ_le tStar)
          have hdist_le : distW G w x₀ (p.getVert (J tStar)) ≤ distW G w x₀ y := by
            have h2 := distW_nonneg hconn hw0 (p.getVert (J tStar)) y
            have htot : distW G w x₀ (p.getVert (J tStar)) + distW G w (p.getVert (J tStar)) y =
                distW G w x₀ y := by
              rw [hsplit.1, hsplit.2, ← hwalk_opt x₀ y, walkWeight_eq_sum_getVert,
                ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
              exact Finset.sum_Ico_consecutive (fun m ↦ w (p.getVert m))
                (Nat.zero_le _) (hJ_le tStar)
            linarith
          have h2 : ((k + 1 + 1 : ℕ) : ℝ) * Δ_pipe =
              ((k + 1 : ℕ) : ℝ) * Δ_pipe + Δ_pipe := by
            push_cast; ring
          rw [h2] at ht
          rw [ht_eq] at htStar_bd hdist_le
          dsimp only [t_guard, Δ_pipe] at htStar_bd ht
          linarith
        · -- Therefore `tStar + 1 ≤ t`, and for EVERY `τ ∈ [tStar + 1, t]`, `τ ∉ goodT`,
          -- which means `τ > t_guard + 1 + distW G w x₀ (p.getVert (J τ))`!
          have htStar1_le : tStar + 1 ≤ t := by omega
          have hunblk : ∀ τ, tStar + 1 ≤ τ → τ ≤ t →
              ∀ i, J tStar ≤ i → i ≤ p.length →
                optLe (some sortedM[k + 1]) (msgAt τ (p.getVert i)) →
                (∀ j, i < j → j ≤ p.length →
                  ¬ optLe (some sortedM[k + 1]) (msgAt τ (p.getVert j))) →
                ∀ z, G.dist (p.getVert i) z ≤ L_max →
                  optLe (some sortedM[k]) (msgAt τ z) := by
            intro τ hτ_lo hτ_hi i _ hi_le hi_hold hi_max z hdz
            have hi_eq : i = J τ := by
              apply le_antisymm (hJ_max τ i hi_le hi_hold)
              by_contra hlt
              push Not at hlt
              exact hi_max (J τ) hlt (hJ_le τ) (hJ_hold τ)
            subst hi_eq
            have hnot_good : τ ∉ goodT := fun hmem ↦ by
              have hle := Finset.le_max' goodT τ hmem
              omega
            have hgt : t_guard + 1 + distW G w x₀ (p.getVert (J τ)) < (τ : ℝ) := by
              by_contra hle
              push Not at hle
              exact hnot_good (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, hτ_hi⟩, hle⟩)
            have htri : distW G w x₀ z ≤
                distW G w x₀ (p.getVert (J τ)) + C_max * (L_max : ℝ) := by
              have h1 := distW_triangle hconn hw0 x₀ (p.getVert (J τ)) z
              have h2 := distW_le_mul_dist hconn hw0 hwmax (p.getVert (J τ)) z
              have h3 : C_max * (G.dist (p.getVert (J τ)) z : ℝ) ≤ C_max * (L_max : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hdz) hCmax
              linarith
            refine hih z τ ?_
            dsimp only [t_guard] at hgt
            linarith
          have hhold1 : optLe (some sortedM[k + 1]) (msgAt (tStar + 1) (p.getVert (J tStar))) :=
            optLe_trans (hJ_hold tStar) (hmono tStar (tStar + 1) (Nat.le_succ _) _)
          refine hspread (some sortedM[k]) (some sortedM[k + 1]) hnext_all x₀ y (J tStar)
            (hJ_le tStar) (tStar + 1) t hhold1 hunblk ?_
          have hsplit := walkWeight_split_optimal hconn hw0 p (hwalk_opt x₀ y) (J tStar)
            (hJ_le tStar)
          have htot : distW G w x₀ (p.getVert (J tStar)) + distW G w (p.getVert (J tStar)) y =
              distW G w x₀ y := by
            rw [hsplit.1, hsplit.2, ← hwalk_opt x₀ y, walkWeight_eq_sum_getVert,
              ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
            exact Finset.sum_Ico_consecutive (fun m ↦ w (p.getVert m))
              (Nat.zero_le _) (hJ_le tStar)
          have h2 : ((k + 1 + 1 : ℕ) : ℝ) * Δ_pipe =
              ((k + 1 : ℕ) : ℝ) * Δ_pipe + Δ_pipe := by
            push_cast; ring
          rw [h2] at ht
          push_cast
          dsimp only [t_guard, Δ_pipe] at htStar_bd ht
          linarith
  -- Conclude at `k = k_max.1`:
  intro y t ht
  have hk_le_S : k_max.1 + 1 ≤ S.card := by
    have : k_max.1 < M_set.card := hlen ▸ k_max.2
    omega
  have hk_le_SR : ((k_max.1 + 1 : ℕ) : ℝ) * Δ_pipe ≤ (S.card : ℝ) * Δ_pipe :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_S) (le_of_lt hΔpos)
  rw [← hk_max]
  exact hind k_max.1 k_max.2 le_rfl y t (by linarith)

end WeightedDistanceAndPipelining

section RadioCausalIsolation

/-- Execute a `RadioProtocol` for `T` rounds starting from round index `r₀` and arbitrary initial
configuration `cfg`. -/
noncomputable def RadioProtocol.runStateFrom {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (r₀ : ℕ) (cfg : V → S) :
    ℕ → PMF (V → S)
  | 0 => PMF.pure cfg
  | k + 1 => (P.runStateFrom G r₀ cfg k).bind (P.step G (r₀ + k))

theorem RadioProtocol.runStateFrom_zero {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (r₀ : ℕ) (cfg : V → S) :
    P.runStateFrom G r₀ cfg 0 = PMF.pure cfg := by
  rw [RadioProtocol.runStateFrom]

theorem RadioProtocol.runStateFrom_succ {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (r₀ : ℕ) (cfg : V → S) (k : ℕ) :
    P.runStateFrom G r₀ cfg (k + 1) =
      (P.runStateFrom G r₀ cfg k).bind (P.step G (r₀ + k)) := by
  rw [RadioProtocol.runStateFrom]

theorem RadioProtocol.runState_add {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (r₀ k : ℕ) :
    P.runState G x (r₀ + k) =
      (P.runState G x r₀).bind (fun cfg ↦ P.runStateFrom G r₀ cfg k) := by
  induction k with
  | zero =>
    simp [RadioProtocol.runStateFrom_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, RadioProtocol.runState_succ, ih, PMF.bind_bind]
    congr 1

theorem RadioProtocol.runStateFrom_zero_eq_runState {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (k : ℕ) :
    P.runStateFrom G 0 (fun v ↦ P.init (x v)) k = P.runState G x k := by
  induction k with
  | zero => rw [RadioProtocol.runStateFrom_zero, RadioProtocol.runState_zero]
  | succ k ih =>
    rw [RadioProtocol.runStateFrom_succ, Nat.zero_add, ih, RadioProtocol.runState_succ]

private theorem pmf_map_congr {α β : Type*} (μ : PMF α) (f g : α → β)
    (hfg : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b; simp only [PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [hfg a ha]
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- **Radio-Network Causal Isolation Theorem**:
Let `P₁, P₂` be two `RadioProtocol`s on `G` sharing coin/message types `(R, M)`, and let
`A : Finset V` be a subset of vertices with a state projection `proj : S₁ → S₂` such that over
rounds `0 ≤ k < T`:
1. `cfg₁` projects to `cfg₂` on `A`: `∀ v ∈ A, proj (cfg₁ v) = cfg₂ v`.
2. On reachable states `s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support` and `v ∈ A`, `P₁` at
   round `r₀ + k` agrees with `P₂` at round `k` through `proj` (`coin`, `send`, `recv`).
3. On reachable states `s₁` of `P₁` and `s₂` of `P₂` at step `k`, every external neighbor
   `u ∉ A` of any `v ∈ A` stays silent (`send = none` on coin support).

Then the marginal of `P₁.runStateFrom G r₀ cfg₁ T` projected onto `A` via `proj` is
**IDENTICAL** to the marginal of `P₂.runStateFrom G 0 cfg₂ T` restricted to `A`! -/
theorem radio_causal_isolation {V I₁ I₂ S₁ S₂ R M O₁ O₂ : Type*} [Fintype V] [Finite R]
    {G : SimpleGraph V}
    (P₁ : RadioProtocol I₁ S₁ R M O₁) (P₂ : RadioProtocol I₂ S₂ R M O₂)
    (r₀ T : ℕ) (cfg₁ : V → S₁) (cfg₂ : V → S₂)
    (A : Finset V) (proj : S₁ → S₂)
    (hinit : ∀ v ∈ A, proj (cfg₁ v) = cfg₂ v)
    (hcoin : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support,
      ∀ v ∈ A, P₁.coin (r₀ + k) (s₁ v) = P₂.coin k (proj (s₁ v)))
    (hsend : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support,
      ∀ v ∈ A, ∀ c ∈ (P₁.coin (r₀ + k) (s₁ v)).support,
        P₁.send (r₀ + k) (s₁ v) c = P₂.send k (proj (s₁ v)) c)
    (hrecv : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support,
      ∀ v ∈ A, ∀ c ∈ (P₁.coin (r₀ + k) (s₁ v)).support, ∀ h : Option M,
        proj (P₁.recv (r₀ + k) (s₁ v) c h) = P₂.recv k (proj (s₁ v)) c h)
    (hsil₁ : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support,
      ∀ v ∈ A, ∀ u, G.Adj v u → u ∉ A →
        ∀ c ∈ (P₁.coin (r₀ + k) (s₁ u)).support, P₁.send (r₀ + k) (s₁ u) c = none)
    (hsil₂ : ∀ k < T, ∀ s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support,
      ∀ v ∈ A, ∀ u, G.Adj v u → u ∉ A →
        ∀ c ∈ (P₂.coin k (s₂ u)).support, P₂.send k (s₂ u) c = none) :
    (P₁.runStateFrom G r₀ cfg₁ T).map (fun s (v : A) ↦ proj (s v.1)) =
      (P₂.runStateFrom G 0 cfg₂ T).map (fun s (v : A) ↦ s v.1) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  have hmain : ∀ k ≤ T,
      (P₁.runStateFrom G r₀ cfg₁ k).map (fun s (v : A) ↦ proj (s v.1)) =
        (P₂.runStateFrom G 0 cfg₂ k).map (fun s (v : A) ↦ s v.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [RadioProtocol.runStateFrom_zero, PMF.pure_map]
      congr 1; funext ⟨v, hv⟩; exact hinit v hv
    | succ k ih =>
      intro hk
      have hkl : k < T := by omega
      have hih := ih (by omega)
      -- Define the induced `A`-local one-step kernel `stepA : (A → S₂) → PMF (A → S₂)`!
      let txA (sA : A → S₂) (cA : A → R) (u : V) : Option M :=
        if hu : u ∈ A then P₂.send k (sA ⟨u, hu⟩) (cA ⟨u, hu⟩) else none
      let stepA (sA : A → S₂) : PMF (A → S₂) :=
        (Cslib.Probability.PMF.pi fun v : A ↦ P₂.coin k (sA v)).map
          (fun cA v ↦ P₂.recv k (sA v) (cA v) (radioDeliver G (txA sA cA) v.1))
      -- Helper: restricting `PMF.pi p` to `A` equals `PMF.pi (fun v : A ↦ p v.1)`:
      have hpi_restrict : ∀ (p : V → PMF R),
          (Cslib.Probability.PMF.pi p).map (fun c (v : A) ↦ c v.1) =
            Cslib.Probability.PMF.pi fun v : A ↦ p v.1 := fun p ↦ by
        ext cA
        rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
        let B : Finset V := Finset.univ \ A
        let e : (V → R) ≃ ((A → R) × (B → R)) :=
          { toFun := fun c ↦ (fun v ↦ c v.1, fun v ↦ c v.1)
            invFun := fun pair v ↦
              if hv : v ∈ A then pair.1 ⟨v, hv⟩
              else pair.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
            left_inv := fun c ↦ funext fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
            right_inv := fun ⟨ca, cb⟩ ↦ Prod.ext
              (funext fun ⟨v, hv⟩ ↦ by simp [hv])
              (funext fun ⟨v, hv⟩ ↦ by
                have hnot : v ∉ A := (Finset.mem_sdiff.mp hv).2
                simp [hnot]) }
        have hprod : ∀ c : V → R, Cslib.Probability.PMF.pi p c =
            (∏ v : A, p v.1 (c v.1)) * (∏ v : B, p v.1 (c v.1)) := fun c ↦ by
          rw [Cslib.Probability.PMF.pi_apply]
          have hcov : Finset.univ = A ∪ B := by
            ext v; simp only [Finset.mem_union, Finset.mem_univ, true_iff, B, Finset.mem_sdiff,
              true_and]; exact em (v ∈ A)
          have hdisj : Disjoint A B := disjoint_sdiff_self_right
          rw [hcov, Finset.prod_union hdisj]
          congr 1
          · rw [Finset.univ_eq_attach]; exact (Finset.prod_attach A fun v ↦ p v (c v)).symm
          · rw [Finset.univ_eq_attach]; exact (Finset.prod_attach B fun v ↦ p v (c v)).symm
        rw [Fintype.sum_equiv e _
            (fun pair ↦ if cA = pair.1 then
              (∏ v : A, p v.1 (pair.1 v)) * (∏ v : B, p v.1 (pair.2 v)) else 0)
            (fun c ↦ by
              dsimp only [e, Equiv.coe_fn_mk]
              by_cases h : cA = fun v ↦ c v.1
              · simp only [h, ↓reduceIte]; exact hprod c
              · simp [h])]
        rw [Fintype.sum_prod_type]
        have houter : ∀ ca : A → R,
            (∑ cb : B → R, if cA = ca then
              (∏ v : A, p v.1 (ca v)) * (∏ v : B, p v.1 (cb v)) else 0) =
            if ca = cA then ∏ v : A, p v.1 (cA v) else 0 := fun ca ↦ by
          by_cases hca : ca = cA
          · subst hca
            simp only [↓reduceIte, ← Finset.mul_sum]
            have hsum1 : (∑ cb : B → R, ∏ v : B, p v.1 (cb v)) = 1 := by
              have hts := (Cslib.Probability.PMF.pi fun v : B ↦ p v.1).tsum_coe
              rw [tsum_fintype] at hts
              simpa [Cslib.Probability.PMF.pi_apply] using hts
            rw [hsum1, mul_one]
          · have hne : cA ≠ ca := Ne.symm hca
            simp [hca, hne]
        simp_rw [houter]; simp
      -- `radioDeliver G tx₁ v = radioDeliver G tx₂ v` when `tx₁, tx₂` agree on `N[v]`:
      have hdel_congr : ∀ (tx₁ tx₂ : V → Option M) (v : V),
          tx₁ v = tx₂ v → (∀ u, G.Adj v u → tx₁ u = tx₂ u) →
          radioDeliver G tx₁ v = radioDeliver G tx₂ v := by
        intro tx₁ tx₂ v hv hnb
        cases h1 : radioDeliver G tx₁ v with
        | some m =>
          rcases (radioDeliver_eq_some_iff ..).mp h1 with ⟨hv0, u, hvu, htu, huniq⟩
          symm; rw [radioDeliver_eq_some_iff]
          refine ⟨hv ▸ hv0, u, hvu, (hnb u hvu) ▸ htu, fun w hvw htw ↦
            huniq w hvw ((hnb w hvw).symm ▸ htw)⟩
        | none =>
          cases h2 : radioDeliver G tx₂ v with
          | none => rfl
          | some m =>
            rcases (radioDeliver_eq_some_iff ..).mp h2 with ⟨hv0, u, hvu, htu, huniq⟩
            have h1' : radioDeliver G tx₁ v = some m := by
              rw [radioDeliver_eq_some_iff]
              refine ⟨hv.symm ▸ hv0, u, hvu, (hnb u hvu).symm ▸ htu, fun w hvw htw ↦
                huniq w hvw ((hnb w hvw) ▸ htw)⟩
            rw [h1'] at h1; cases h1
      -- Step 1: `(P₁.step G (r₀ + k) s₁).map (proj ∘ ·|_A) = stepA (proj ∘ s₁|_A)`.
      have hstep1 : ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support,
          (P₁.step G (r₀ + k) s₁).map (fun s (v : A) ↦ proj (s v.1)) =
            stepA (fun v : A ↦ proj (s₁ v.1)) := by
        intro s₁ hs₁
        rw [RadioProtocol.step_eq_map_pi, PMF.map_comp]
        let μc := Cslib.Probability.PMF.pi fun v : V ↦ P₁.coin (r₀ + k) (s₁ v)
        have hmap_eq : ∀ c ∈ μc.support,
            (fun (v : A) ↦ proj (P₁.recv (r₀ + k) (s₁ v.1) (c v.1)
              (radioDeliver G (fun u ↦ P₁.send (r₀ + k) (s₁ u) (c u)) v.1))) =
            (fun (v : A) ↦ P₂.recv k (proj (s₁ v.1)) (c v.1)
              (radioDeliver G
                (txA (fun u : A ↦ proj (s₁ u.1)) (fun u : A ↦ c u.1)) v.1)) := by
          intro c hc
          have hcv : ∀ u : V, c u ∈ (P₁.coin (r₀ + k) (s₁ u)).support := fun u ↦ by
            rw [PMF.mem_support_iff] at hc ⊢
            intro h0; apply hc
            rw [Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ u) h0
          funext ⟨v, hv⟩
          rw [hrecv k hkl s₁ hs₁ v hv (c v) (hcv v)]
          congr 1
          refine hdel_congr _ _ v ?_ fun u hvu ↦ ?_
          · simp only [txA, hv, ↓reduceDIte]
            exact hsend k hkl s₁ hs₁ v hv (c v) (hcv v)
          · by_cases hu : u ∈ A
            · simp only [txA, hu, ↓reduceDIte]
              exact hsend k hkl s₁ hs₁ u hu (c u) (hcv u)
            · simp only [txA, hu, ↓reduceDIte]
              exact hsil₁ k hkl s₁ hs₁ v hv u hvu hu (c u) (hcv u)
        have hrew : μc.map ((fun s (v : A) ↦ proj (s v.1)) ∘ fun coins v ↦
              P₁.recv (r₀ + k) (s₁ v) (coins v)
                (radioDeliver G (fun w ↦ P₁.send (r₀ + k) (s₁ w) (coins w)) v)) =
            (μc.map (fun c (v : A) ↦ c v.1)).map
              (fun cA (v : A) ↦ P₂.recv k (proj (s₁ v.1)) (cA v)
                (radioDeliver G (txA (fun u : A ↦ proj (s₁ u.1)) cA) v.1)) := by
          rw [PMF.map_comp]
          exact pmf_map_congr μc _ _ hmap_eq
        rw [hrew, hpi_restrict]
        have hcoin_eq : (fun v : A ↦ P₁.coin (r₀ + k) (s₁ v.1)) =
            fun v : A ↦ P₂.coin k (proj (s₁ v.1)) :=
          funext fun ⟨v, hv⟩ ↦ hcoin k hkl s₁ hs₁ v hv
        rw [hcoin_eq]
      -- Step 2: For every `s₂ ∈ support`, `(P₂.step G k s₂).map (·|_A) = stepA (s₂|_A)`.
      have hstep2 : ∀ s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support,
          (P₂.step G k s₂).map (fun s (v : A) ↦ s v.1) =
            stepA (fun v : A ↦ s₂ v.1) := by
        intro s₂ hs₂
        rw [RadioProtocol.step_eq_map_pi, PMF.map_comp]
        let μc := Cslib.Probability.PMF.pi fun v : V ↦ P₂.coin k (s₂ v)
        have hmap_eq : ∀ c ∈ μc.support,
            (fun (v : A) ↦ P₂.recv k (s₂ v.1) (c v.1)
              (radioDeliver G (fun u ↦ P₂.send k (s₂ u) (c u)) v.1)) =
            (fun (v : A) ↦ P₂.recv k (s₂ v.1) (c v.1)
              (radioDeliver G (txA (fun u : A ↦ s₂ u.1) (fun u : A ↦ c u.1)) v.1)) := by
          intro c hc
          have hcv : ∀ u : V, c u ∈ (P₂.coin k (s₂ u)).support := fun u ↦ by
            rw [PMF.mem_support_iff] at hc ⊢
            intro h0; apply hc
            rw [Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ u) h0
          funext ⟨v, hv⟩
          congr 1
          refine hdel_congr _ _ v (by simp [txA, hv]) fun u hvu ↦ ?_
          by_cases hu : u ∈ A
          · simp [txA, hu]
          · simp only [txA, hu, ↓reduceDIte]
            exact hsil₂ k hkl s₂ hs₂ v hv u hvu hu (c u) (hcv u)
        have hrew : μc.map ((fun s (v : A) ↦ s v.1) ∘ fun coins v ↦
              P₂.recv k (s₂ v) (coins v)
                (radioDeliver G (fun w ↦ P₂.send k (s₂ w) (coins w)) v)) =
            (μc.map (fun c (v : A) ↦ c v.1)).map
              (fun cA (v : A) ↦ P₂.recv k (s₂ v.1) (cA v)
                (radioDeliver G (txA (fun u : A ↦ s₂ u.1) cA) v.1)) := by
          rw [PMF.map_comp]
          exact pmf_map_congr μc _ _ hmap_eq
        rw [hrew, hpi_restrict]
      -- Combine via `PMF.map_bind` + `PMF.bind_map` + `hih`!
      rw [RadioProtocol.runStateFrom_succ, RadioProtocol.runStateFrom_succ, Nat.zero_add,
        PMF.map_bind, PMF.map_bind]
      have hbind1 :
          (P₁.runStateFrom G r₀ cfg₁ k).bind
            (fun s₁ ↦ (P₁.step G (r₀ + k) s₁).map (fun s (v : A) ↦ proj (s v.1))) =
          ((P₁.runStateFrom G r₀ cfg₁ k).map
            (fun s (v : A) ↦ proj (s v.1))).bind stepA := by
        rw [PMF.bind_map]
        ext out; simp only [PMF.bind_apply]
        refine tsum_congr fun s₁ ↦ ?_
        by_cases hs₁ : s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ k).support
        · rw [hstep1 s₁ hs₁]; rfl
        · have hz : P₁.runStateFrom G r₀ cfg₁ k s₁ = 0 := by
            simpa [PMF.mem_support_iff] using hs₁
          simp [hz]
      have hbind2 :
          (P₂.runStateFrom G 0 cfg₂ k).bind
            (fun s₂ ↦ (P₂.step G k s₂).map (fun s (v : A) ↦ s v.1)) =
          ((P₂.runStateFrom G 0 cfg₂ k).map (fun s (v : A) ↦ s v.1)).bind stepA := by
        rw [PMF.bind_map]
        ext out; simp only [PMF.bind_apply]
        refine tsum_congr fun s₂ ↦ ?_
        by_cases hs₂ : s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support
        · rw [hstep2 s₂ hs₂]; rfl
        · have hz : P₂.runStateFrom G 0 cfg₂ k s₂ = 0 := by
            simpa [PMF.mem_support_iff] using hs₂
          simp [hz]
      rw [hbind1, hbind2, hih]
  exact hmain T le_rfl

end RadioCausalIsolation

end Papers.arxiv_2303_16832
