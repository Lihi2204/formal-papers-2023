module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05606.Defs
public import Papers.arxiv_2309_05606.Trees
public import Papers.arxiv_2309_05606.MinDegreeThree
public import Papers.arxiv_2309_05606.DegeneracyTwo
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degeneracy 2 Combined Bounds, Forest Dichotomy, and Exact Order of Magnitude for Triangles

This module completes the formalization of the degeneracy-2, forest-dichotomy, and triangle colour
distribution thresholds from Zhuo Wu and Jun Yan, *"Distribution of colours in rainbow $H$-free
colourings"* (`arXiv:2309.05606v1`), under standard Lean axioms:

1. **Combined two-sided bounds for positive degeneracy 2 (`degen2_bounds`)**: for any finite graph
   $H$ on $m$ vertices with $\mathrm{posDegeneracy}(H) = 2$, $g(H, k)$ is finite for every $k$,
   satisfies $\lceil k / m^3 \rceil \le g(H, k) \le \lfloor 5000000 \, k^{3/2} / (\log k)^{1/2}
   \rfloor$ eventually, and satisfies $k = O(g(H, k))$ and
   $g(H, k) = O(k^{3/2} / (\log k)^{1/2})$.
2. **Forest dichotomy (`forall_rainbowColorThreshold_ne_top_iff_not_isAcyclic`)**: for a finite
   graph $H$, $g(H, k)$ is finite for every $k$ if and only if $H$ is not a forest.
3. **Sharp triangle lower bound (`triangle_threshold_lower`)**: for all sufficiently large $k$,
   $\lfloor \frac{1}{10} k^{3/2} / (\log k)^{1/2} \rfloor + 1 \le g(k)$, proved via the iterative
   strong Gallai decomposition splitting process and potential function
   $\Phi_a(x) = x^2 / 2 - 4(a + 1)\log x$.
4. **Exact order of magnitude for triangles (`triangle_threshold_theta`,
   `triangle_threshold_explicit_bounds`)**: $g(k)$ is finite for every $k$ and
   $g(k) = \Theta(k^{3/2} / (\log k)^{1/2})$, resolving the problem of Gyárfás, Pálvölgyi,
   Patkós, and Wales.
5. **Concrete small-$k$ benchmark (`triangleColorThreshold_three_ge_four`)**: $4 \le g(3)$.

## Main declarations

- `Papers.arxiv_2309_05606.degen2_bounds`
- `Papers.arxiv_2309_05606.forall_rainbowColorThreshold_ne_top_iff_not_isAcyclic`
- `Papers.arxiv_2309_05606.triangle_threshold_lower`
- `Papers.arxiv_2309_05606.triangle_threshold_explicit_bounds`
- `Papers.arxiv_2309_05606.triangle_threshold_theta`
- `Papers.arxiv_2309_05606.triangleColorThreshold_three_ge_four`

## Source correspondence

- `main.tex` (`arXiv:2309.05606v1`): Section 1 and Section 5 (`\label{t}`, proof of
  `\label{triangle}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05606

open Finset Function

/-! ### 1. Combined Two-Sided Bounds for Positive Degeneracy 2 -/

section DegeneracyTwoCombined

/-- For any finite graph `H` on `m = Fintype.card W` vertices with `posDegeneracy H = 2`,
`g(H, k)` is finite for all `k`, bounded below eventually by `⌈k / m³⌉` (so `k = O(g(H, k))`),
and bounded above eventually by `⌊5000000 * k^(3/2) / (Real.log k)^(1/2)⌋`
(so `g(H, k) = O(k^(3/2) / (Real.log k)^(1/2))`). -/
theorem degen2_bounds {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hdeg : posDegeneracy H = 2) :
    (∀ k : ℕ, rainbowColorThreshold H k ≠ ⊤) ∧
    (∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℕ) : ℕ∞) ≤
        rainbowColorThreshold H k) ∧
    (∀ᶠ k : ℕ in Filter.atTop,
      rainbowColorThreshold H k ≤
        ((Nat.floor ((5000000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) : ℕ) : ℕ∞)) ∧
    ((fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ))) ∧
    ((fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2))) := by
  have hdeg_eq : H.degeneracy = 2 := (posDegeneracy_eq_iff_degeneracy_eq (by decide)).mp hdeg
  have hne : Nonempty W := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : H.degeneracy ≤ Nat.card W - 1 := H.degeneracy_le_card_sub_one_of_finite
    have hcard0 : Nat.card W = 0 := Nat.card_of_isEmpty
    omega
  have hne_top : ∀ k : ℕ, rainbowColorThreshold H k ≠ ⊤ := degen2_finite hdeg
  obtain ⟨K, hK⟩ := general_lower H
  have hlower : ∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℕ) : ℕ∞) ≤
        rainbowColorThreshold H k :=
    Filter.eventually_atTop.mpr ⟨K, hK⟩
  have hbigO_lower :
      (fun k : ℕ ↦ (k : ℝ)) =O[Filter.atTop]
        (fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((Fintype.card W : ℝ) ^ 3) ?_
    filter_upwards [hlower] with k hk
    have hm_pos : (0 : ℝ) < (Fintype.card W : ℝ) ^ 3 := by
      have : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
      positivity
    have hceil_le : Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) ≤
        (rainbowColorThreshold H k).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hne_top k)]
      exact hk
    have hk_le : (k : ℝ) / ((Fintype.card W : ℝ) ^ 3) ≤
        ((rainbowColorThreshold H k).toNat : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have hk_mul : (k : ℝ) ≤
        ((Fintype.card W : ℝ) ^ 3) * ((rainbowColorThreshold H k).toNat : ℝ) := by
      rw [div_le_iff₀ hm_pos] at hk_le
      simpa [mul_comm] using hk_le
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact ⟨hne_top, hlower, degen2_threshold_upper hdeg, hbigO_lower, degen2_isBigO hdeg⟩

/-- Complete finiteness dichotomy for `rainbowColorThreshold`: for any finite graph `H`,
`g(H, k)` is finite for every `k : ℕ` if and only if `H` is not a forest (`¬ H.IsAcyclic`). -/
theorem forall_rainbowColorThreshold_ne_top_iff_not_isAcyclic {W : Type*} [Finite W]
    {H : SimpleGraph W} :
    (∀ k : ℕ, rainbowColorThreshold H k ≠ ⊤) ↔ ¬ H.IsAcyclic := by
  have : Fintype W := Fintype.ofFinite W
  constructor
  · intro hfin hacyc
    obtain ⟨k, hk⟩ := (tree1 hacyc).exists
    exact hfin k hk
  · intro hnot
    have hne1 : posDegeneracy H ≠ 1 := mt posDegeneracy_eq_one_iff_isAcyclic.mp hnot
    have hge1 : 1 ≤ posDegeneracy H := one_le_posDegeneracy H
    rcases eq_or_lt_of_le (by omega : 2 ≤ posDegeneracy H) with h2 | h3
    · exact degen2_finite h2.symm
    · exact (degen3_bounds h3).2.1

end DegeneracyTwoCombined

/-! ### 2. Lower Bound and Exact Order of Magnitude for Triangles -/

section TriangleLowerBound

private noncomputable def triReal (k : ℕ) : ℝ :=
  (1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)

private noncomputable def triTargetN (k : ℕ) : ℕ := Nat.floor (triReal k)
private def triB (k : ℕ) : ℕ := k / 2
private def triKCeil (k : ℕ) : ℕ := (k + 1) / 2
private noncomputable def triRem (k : ℕ) : ℕ := (triTargetN k).choose 2 - triB k * triB k
private noncomputable def triA (k : ℕ) : ℕ := triRem k / triKCeil k
private noncomputable def triC (k : ℕ) : ℕ := triRem k % triKCeil k

private noncomputable def triSeq (k : ℕ) : Fin k → ℕ :=
  fun i ↦ if i.val < triC k then triA k + 1 else if i.val < triKCeil k then triA k else triB k

private noncomputable def potentialPhi (a : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 / 2 - 4 * ((a + 1 : ℕ) : ℝ) * Real.log x

private def firstHalfEdges {n k : ℕ} (col : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (k_ceil : ℕ) (S : Finset (Fin n)) : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
  Finset.univ.filter fun edge ↦ edge.1.toFinset ⊆ S ∧ (col edge).val < k_ceil

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self m))

private structure TriParams (k : ℕ) where
  s : ℝ
  u : ℝ
  hs_pos : 0 < s
  hu_pos : 0 < u
  hs_pow : s ^ 2 = (k : ℝ)
  hu_pow : u ^ 2 = Real.log (k : ℝ)
  hs_lb : (10 ^ 4 : ℝ) ≤ s
  hu_lb : (10 : ℝ) ≤ u
  hu_s : u ^ 4 ≤ s

private lemma eventually_triParams :
    ∀ᶠ k : ℕ in Filter.atTop, Nonempty (TriParams k) := by
  have hlog_ge : ∀ᶠ k : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (100 : ℝ))
  have hk_ge : ∀ᶠ k : ℕ in Filter.atTop, (10 ^ 8 : ℝ) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 8 : ℝ))
  have hbound : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ ((1 : ℝ) / 4)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num)).bound zero_lt_one
  have hlog_rpow : ∀ᶠ k : ℕ in Filter.atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound, hk_ge, hlog_ge]
      with k hbk hk hlog
    rwa [one_mul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbk
  filter_upwards [hlog_ge, hk_ge, hlog_rpow] with k hlog hk hrpow
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_pos : 0 < Real.log k := by linarith
  let s : ℝ := (k : ℝ) ^ ((1 : ℝ) / 2)
  let u : ℝ := (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)
  have hs_pow : s ^ 2 = (k : ℝ) := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have hu_pow : u ^ 2 = Real.log (k : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
  have hs_lb : (10 ^ 4 : ℝ) ≤ s := by
    by_contra hlt; push Not at hlt
    have h2 : s ^ 2 < ((10 ^ 4 : ℝ)) ^ 2 := by gcongr
    linarith [show ((10 ^ 4 : ℝ)) ^ 2 = (10 ^ 8 : ℝ) by norm_num]
  have hu_lb : (10 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have h2 : u ^ 2 < (10 : ℝ) ^ 2 := by gcongr
    linarith [show (10 : ℝ) ^ 2 = (100 : ℝ) by norm_num]
  have hu_s : u ^ 4 ≤ s := by
    have hsq : (Real.log (k : ℝ)) ^ 2 ≤ ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
    have hk12 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = s := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    linarith [show u ^ 4 = (Real.log (k : ℝ)) ^ 2 by rw [← hu_pow]; ring]
  exact ⟨⟨s, u, Real.rpow_pos_of_pos hk_pos _, Real.rpow_pos_of_pos hlog_pos _,
    hs_pow, hu_pow, hs_lb, hu_lb, hu_s⟩⟩

private lemma TriParams.k_ge {k : ℕ} (P : TriParams k) : 10 ^ 8 ≤ k := by
  have hsq : (10 ^ 4 : ℝ) ^ 2 ≤ P.s ^ 2 := pow_le_pow_left₀ (by norm_num) P.hs_lb 2
  exact_mod_cast (by linarith [P.hs_pow, show ((10 ^ 8 : ℕ) : ℝ) = (10 ^ 4 : ℝ) ^ 2 by norm_num] :
    ((10 ^ 8 : ℕ) : ℝ) ≤ (k : ℝ))

private lemma TriParams.log_ge {k : ℕ} (P : TriParams k) : (100 : ℝ) ≤ Real.log (k : ℝ) := by
  have hsq : (10 : ℝ) ^ 2 ≤ P.u ^ 2 := pow_le_pow_left₀ (by norm_num) P.hu_lb 2
  linarith [P.hu_pow, show (10 : ℝ) ^ 2 = (100 : ℝ) by norm_num]

private lemma TriParams.triReal_eq {k : ℕ} (P : TriParams k) :
    triReal k = (1 / 10 : ℝ) * P.s ^ 3 / P.u := by
  have hk_r : (k : ℝ) ^ ((3 : ℝ) / 2) = P.s ^ 3 := by
    rw [← P.hs_pow, ← Real.rpow_natCast, ← Real.rpow_mul P.hs_pos.le]; norm_num
  have hlog_r : (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) = P.u := by
    rw [← P.hu_pow, ← Real.rpow_natCast, ← Real.rpow_mul P.hu_pos.le]; norm_num
  rw [triReal, hk_r, hlog_r]

private lemma TriParams.hundred_mul_k_le_n {k : ℕ} (P : TriParams k) :
    100 * k ≤ triTargetN k := by
  refine Nat.le_floor ?_
  rw [P.triReal_eq, Nat.cast_mul, Nat.cast_ofNat, ← P.hs_pow, le_div_iff₀ P.hu_pos]
  have hu3 : (1000 : ℝ) ≤ P.u ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num) P.hu_lb 3
    linarith [show (10 : ℝ) ^ 3 = (1000 : ℝ) by norm_num]
  have hus : 1000 * P.u ≤ P.s := by
    have h1 : 1000 * P.u ≤ P.u ^ 3 * P.u := mul_le_mul_of_nonneg_right hu3 P.hu_pos.le
    linarith [P.hu_s, show P.u ^ 3 * P.u = P.u ^ 4 by ring]
  have hmul := mul_le_mul_of_nonneg_left hus
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) (pow_nonneg P.hs_pos.le 2))
  linarith [show ((1 / 10 : ℝ) * P.s ^ 2) * (1000 * P.u) = 100 * P.s ^ 2 * P.u by ring,
    show ((1 / 10 : ℝ) * P.s ^ 2) * P.s = (1 / 10 : ℝ) * P.s ^ 3 by ring]

private lemma TriParams.n_le_triReal {k : ℕ} (P : TriParams k) :
    (triTargetN k : ℝ) ≤ (1 / 10 : ℝ) * P.s ^ 3 / P.u := by
  have hpos : 0 ≤ triReal k := by
    rw [P.triReal_eq]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg P.hs_pos.le 3)) P.hu_pos.le
  exact P.triReal_eq ▸ Nat.floor_le hpos

private lemma TriParams.triB_mul_le_choose {k : ℕ} (P : TriParams k) :
    triB k * triB k ≤ (triTargetN k).choose 2 := by
  have hk := P.k_ge; have hn := P.hundred_mul_k_le_n
  have hb : 2 * triB k ≤ k := Nat.mul_div_le k 2
  have hn1 : 99 * k ≤ triTargetN k - 1 := by omega
  have h1 : 2 * (triB k * triB k) ≤ 2 * (triTargetN k).choose 2 := by
    rw [two_mul_choose_two_eq]; nlinarith
  omega

private lemma TriParams.four_le_triA {k : ℕ} (P : TriParams k) : 4 ≤ triA k := by
  have hk := P.k_ge; have hn := P.hundred_mul_k_le_n
  have hkc_pos : 0 < triKCeil k := by dsimp [triKCeil]; omega
  rw [triA, Nat.le_div_iff_mul_le hkc_pos]
  have hb : 2 * triB k ≤ k := Nat.mul_div_le k 2
  have hkc : triKCeil k ≤ k := by dsimp [triKCeil]; omega
  have hn1 : 99 * k ≤ triTargetN k - 1 := by omega
  have h2 : 2 * (4 * triKCeil k + triB k * triB k) ≤ 2 * (triTargetN k).choose 2 := by
    rw [two_mul_choose_two_eq]; nlinarith
  dsimp [triRem]; omega

private lemma TriParams.four_mul_triA_add_one_le {k : ℕ} (P : TriParams k) :
    4 * ((triA k + 1 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
  have hk_ge := P.k_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith [P.log_ge]
  have ha_nat : triA k * k ≤ triTargetN k * triTargetN k := by
    have hk_le : k ≤ 2 * triKCeil k := by dsimp [triKCeil]; omega
    have hch : 2 * (triTargetN k).choose 2 ≤ triTargetN k * triTargetN k := by
      rw [two_mul_choose_two_eq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    calc triA k * k ≤ triA k * (2 * triKCeil k) := Nat.mul_le_mul_left _ hk_le
      _ = 2 * (triA k * triKCeil k) := by ring
      _ ≤ 2 * triRem k := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ 2 * (triTargetN k).choose 2 := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ ≤ triTargetN k * triTargetN k := hch
  have ha_real : (triA k : ℝ) * (k : ℝ) ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 3 / Real.log (k : ℝ) := by
    have h1 : (triA k : ℝ) * (k : ℝ) ≤ (triTargetN k : ℝ) ^ 2 := by
      simpa [sq] using (by exact_mod_cast ha_nat :
        ((triA k * k : ℕ) : ℝ) ≤ ((triTargetN k * triTargetN k : ℕ) : ℝ))
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) P.n_le_triReal 2
    have h3 : ((1 / 10 : ℝ) * P.s ^ 3 / P.u) ^ 2 =
        (1 / 100 : ℝ) * (k : ℝ) ^ 3 / Real.log (k : ℝ) := by
      rw [div_pow, ← P.hu_pow]
      have hs6 : ((1 / 10 : ℝ) * P.s ^ 3) ^ 2 = (1 / 100 : ℝ) * (P.s ^ 2) ^ 3 := by ring
      rw [hs6, P.hs_pow]
    exact h1.trans (h2.trans_eq h3)
  have ha_bound : (triA k : ℝ) ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
    rw [le_div_iff₀ hlog_pos] at ha_real ⊢
    have hrew : (1 / 100 : ℝ) * (k : ℝ) ^ 3 = ((1 / 100 : ℝ) * (k : ℝ) ^ 2) * (k : ℝ) := by ring
    have hlhs : (triA k : ℝ) * Real.log (k : ℝ) * (k : ℝ) =
        (triA k : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) hk_pos
  have h4 := P.four_le_triA
  have h45 : 4 * ((triA k + 1 : ℕ) : ℝ) ≤ 5 * (triA k : ℝ) := by
    exact_mod_cast (by omega : 4 * (triA k + 1) ≤ 5 * triA k)
  linarith [mul_le_mul_of_nonneg_left ha_bound (by norm_num : (0 : ℝ) ≤ 5),
    show 5 * ((1 / 100 : ℝ) * (k : ℝ) ^ 2 / Real.log (k : ℝ)) =
      (1 / 20 : ℝ) * (k : ℝ) ^ 2 / Real.log (k : ℝ) by ring]

private lemma TriParams.four_mul_triA_add_one_le_sq {k : ℕ} (P : TriParams k) :
    4 * ((triA k + 1 : ℕ) : ℝ) ≤ (1 / 2000 : ℝ) * (k : ℝ) ^ 2 := by
  have hdiv := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ (1 / 20 : ℝ) * (k : ℝ) ^ 2) (by norm_num) P.log_ge
  linarith [P.four_mul_triA_add_one_le]

private lemma card_filter_val_lt {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < m).card = m := by
  rw [Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, j.isLt.trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩), Finset.card_fin]

private lemma TriParams.sum_firstHalf_and_isNGoodSequence {k : ℕ} (P : TriParams k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < triKCeil k), triSeq k i = triRem k) ∧
      IsNGoodSequence (triTargetN k) k (triSeq k) := by
  have hk_ge := P.k_ge
  have hkc_pos : 0 < triKCeil k := by dsimp [triKCeil]; omega
  have hkc_le : triKCeil k ≤ k := by dsimp [triKCeil]; omega
  have hc_lt : triC k < triKCeil k := Nat.mod_lt _ hkc_pos
  let firstHalf : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.val < triKCeil k
  let secondHalf : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ ¬ i.val < triKCeil k
  have hfirst_eq : ∀ i ∈ firstHalf,
      triSeq k i = triA k + if i.val < triC k then 1 else 0 := by
    intro i hi
    have hilt : i.val < triKCeil k := (Finset.mem_filter.mp hi).2
    dsimp [triSeq]; split_ifs <;> omega
  have hfirst_sum : ∑ i ∈ firstHalf, triSeq k i = triRem k := by
    rw [Finset.sum_congr rfl hfirst_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]
    have hcard1 : firstHalf.card = triKCeil k := card_filter_val_lt hkc_le
    have hfilt_eq :
        firstHalf.filter (fun i : Fin k ↦ i.val < triC k) =
          Finset.univ.filter (fun i : Fin k ↦ i.val < triC k) := by
      ext i
      simp only [firstHalf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hc_lt, h⟩⟩
    rw [hcard1, hfilt_eq, card_filter_val_lt (hc_lt.le.trans hkc_le)]
    exact Nat.div_add_mod (triRem k) (triKCeil k)
  have hsecond_eq : ∀ i ∈ secondHalf, triSeq k i = triB k := by
    intro i hi
    have hinlt : ¬ i.val < triKCeil k := (Finset.mem_filter.mp hi).2
    have hinc : ¬ i.val < triC k := fun h ↦ hinlt (h.trans hc_lt)
    simp [triSeq, hinc, hinlt]
  have hsecond_sum : ∑ i ∈ secondHalf, triSeq k i = triB k * triB k := by
    rw [Finset.sum_congr rfl hsecond_eq, Finset.sum_const, smul_eq_mul]
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k ↦ i.val < triKCeil k) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    change firstHalf.card + secondHalf.card = k at htot
    rw [card_filter_val_lt hkc_le] at htot
    have hcard2 : secondHalf.card = triB k := by dsimp [triKCeil, triB] at htot ⊢; omega
    rw [hcard2]
  refine ⟨hfirst_sum, ?_⟩
  rw [isNGoodSequence_iff]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k ↦ i.val < triKCeil k) (f := triSeq k)
  rw [← hsplit, hfirst_sum, hsecond_sum]
  exact Nat.sub_add_cancel P.triB_mul_le_choose

private lemma finpartition_sum_card_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    ∑ A ∈ P.parts, A.card = Fintype.card V := by
  have hbi : P.parts.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), P.mem_part (Finset.mem_univ x)⟩
  simpa only [Finset.card_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB), id_eq,
    Finset.card_univ] using congrArg Finset.card hbi

private lemma TriParams.potential_lower_bound_base {k : ℕ} (P : TriParams k)
    {s_card : ℕ} (hS_lb : (triB k + 2) / 2 ≤ s_card) (hbase : s_card ≤ triB k + 1) :
    potentialPhi (triA k) (s_card : ℝ) - potentialPhi (triA k) ((triB k + 1 : ℕ) : ℝ) ≤ 0 := by
  set x : ℝ := (s_card : ℝ)
  set y : ℝ := ((triB k + 1 : ℕ) : ℝ)
  have hk_ge := P.k_ge
  have hk_le_4x : k ≤ 4 * s_card := by dsimp [triB] at hS_lb; omega
  have hx_lb : (k : ℝ) / 4 ≤ x := by
    have hcast : (k : ℝ) ≤ 4 * (s_card : ℝ) := by exact_mod_cast hk_le_4x
    linarith
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hxy : x ≤ y := Nat.cast_le.mpr hbase
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hlog_diff : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy_pos.ne' hx_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    have h2 : y / x - 1 = (y - x) / x := by field_simp [hx_pos.ne']
    linarith
  have ha_le_xy : 4 * ((triA k + 1 : ℕ) : ℝ) ≤ x * (y + x) / 2 := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    have hmul_xy : ((k : ℝ) / 4) * ((k : ℝ) / 2) ≤ x * (y + x) :=
      mul_le_mul hx_lb (by linarith) hk_nn hx_pos.le
    linarith [P.four_mul_triA_add_one_le_sq,
      show ((k : ℝ) / 4) * ((k : ℝ) / 2) = (k : ℝ) ^ 2 / 8 by ring]
  have hmul1 :
      4 * ((triA k + 1 : ℕ) : ℝ) * (Real.log y - Real.log x) ≤
        4 * ((triA k + 1 : ℕ) : ℝ) * ((y - x) / x) :=
    mul_le_mul_of_nonneg_left hlog_diff (by positivity)
  have hmul2 :
      4 * ((triA k + 1 : ℕ) : ℝ) * ((y - x) / x) ≤ (x * (y + x) / 2) * ((y - x) / x) :=
    mul_le_mul_of_nonneg_right ha_le_xy (div_nonneg (sub_nonneg.mpr hxy) hx_pos.le)
  have hident : (x * (y + x) / 2) * ((y - x) / x) = y ^ 2 / 2 - x ^ 2 / 2 := by
    field_simp [hx_pos.ne']; ring
  dsimp [potentialPhi]
  linarith [hmul1.trans (hmul2.trans_eq hident)]

private lemma TriParams.gallai_split_exists {k : ℕ} (P : TriParams k)
    (col : SimpleGraph.TopEdgeLabeling (Fin (triTargetN k)) (Fin k))
    (hdist : HasColorDistribution col (triSeq k))
    (hgallai : col.IsGallaiColoring)
    {S : Finset (Fin (triTargetN k))} (hbase : triB k + 1 < S.card) :
    ∃ (S' : Finset (Fin (triTargetN k))) (t : ℕ),
      1 ≤ t ∧ 2 * t ≤ S.card ∧ S'.card = S.card - t ∧
      t * S'.card + (firstHalfEdges col (triKCeil k) S').card ≤
        (firstHalfEdges col (triKCeil k) S).card ∧
      t * S'.card ≤ 2 * (triA k + 1) := by
  classical
  have hS_two : 2 ≤ Fintype.card S := by rw [Fintype.card_coe]; omega
  let emb : S ↪ Fin (triTargetN k) := ⟨Subtype.val, Subtype.val_injective⟩
  let cS : SimpleGraph.TopEdgeLabeling S (Fin k) := col.pullback emb
  have hcS_gallai : cS.IsGallaiColoring := hgallai.pullback emb
  obtain ⟨Q, hQ_strong⟩ :=
    SimpleGraph.TopEdgeLabeling.exists_strongGallaiPartition hcS_gallai hS_two
  have hbase_lt : ∀ γ ∈ Q.baseColors, γ.val < triKCeil k ∧ triSeq k γ ≤ triA k + 1 := by
    intro γ hγ
    have h1 : triB k + 1 ≤ (Q.interEdgesOfColor γ).card := by
      have hcardS : Fintype.card S = S.card := Fintype.card_coe S
      have hstr := hQ_strong γ hγ; omega
    have hbe : triB k + 1 ≤ triSeq k γ := h1.trans
      ((Q.card_interEdgesOfColor_le_filter emb γ).trans_eq (hasColorDistribution_iff.mp hdist γ))
    have hlt : γ.val < triKCeil k := by
      by_contra hnot
      have hkc_pos : 0 < triKCeil k := by have := P.k_ge; dsimp [triKCeil]; omega
      have hnc : ¬ γ.val < triC k := fun h ↦ hnot (h.trans (Nat.mod_lt _ hkc_pos))
      have heq : triSeq k γ = triB k := by simp [triSeq, hnc, hnot]
      omega
    exact ⟨hlt, by dsimp [triSeq]; split_ifs <;> omega⟩
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image Q.partition.parts Finset.card
    (Finset.card_pos.mp (lt_of_lt_of_le (by decide) Q.two_le_card_parts))
  let t : ℕ := Y.card
  have ht_pos : 1 ≤ t := Finset.card_pos.mpr (Q.nonempty_of_mem_parts hY_mem)
  have h2t_le : 2 * t ≤ S.card := by
    have hsum := finpartition_sum_card_parts Q.partition
    rw [Fintype.card_coe] at hsum
    have hle_sum : Q.partition.parts.card * t ≤ ∑ A ∈ Q.partition.parts, A.card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun A hA ↦ hY_min A hA
    have h2le := Nat.mul_le_mul_right t Q.two_le_card_parts; omega
  let Y_sub : Finset (Fin (triTargetN k)) := Y.image Subtype.val
  have hY_sub_card : Y_sub.card = t := Finset.card_image_of_injective Y Subtype.val_injective
  have hY_sub_S : Y_sub ⊆ S := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact u.2
  let S' : Finset (Fin (triTargetN k)) := S \ Y_sub
  have hS'_card : S'.card = S.card - t := by
    rw [Finset.card_sdiff_of_subset hY_sub_S, hY_sub_card]
  have hpair_ne : ∀ p ∈ Y_sub ×ˢ S', p.1 ≠ p.2 := fun p hp heq ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2 (heq ▸ (Finset.mem_product.mp hp).1)
  have hn_two : 2 ≤ triTargetN k := by have := P.k_ge; have := P.hundred_mul_k_le_n; omega
  let defEdge : (⊤ : SimpleGraph (Fin (triTargetN k))).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.ne_of_val_ne Nat.zero_ne_one⟩
  let crossEdgeFun : Fin (triTargetN k) × Fin (triTargetN k) →
      (⊤ : SimpleGraph (Fin (triTargetN k))).edgeSet :=
    fun p ↦ if hp : p ∈ Y_sub ×ˢ S' then ⟨s(p.1, p.2), hpair_ne p hp⟩ else defEdge
  have hcross_eq : ∀ p (hp : p ∈ Y_sub ×ˢ S'),
      crossEdgeFun p = ⟨s(p.1, p.2), hpair_ne p hp⟩ := fun p hp ↦ by
    dsimp [crossEdgeFun]; split_ifs; rfl
  have hcross_inj : Set.InjOn crossEdgeFun (Y_sub ×ˢ S' : Finset _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    rw [hcross_eq p₁ hp₁, hcross_eq p₂ hp₂] at heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact ((Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2
        (h1 ▸ (Finset.mem_product.mp hp₁).1)).elim
  have hcross_base : ∀ p ∈ Y_sub ×ˢ S', col (crossEdgeFun p) ∈ Q.baseColors := by
    intro p hp
    have hp_prod := Finset.mem_product.mp hp
    obtain ⟨yS, hySY, hy_eq⟩ := Finset.mem_image.mp hp_prod.1
    let zS : S := ⟨p.2, (Finset.mem_sdiff.mp hp_prod.2).1⟩
    have hzSY : zS ∉ Y := fun hz ↦
      (Finset.mem_sdiff.mp hp_prod.2).2 (Finset.mem_image_of_mem Subtype.val hz)
    let B : Finset S := Q.partition.part zS
    have hB_mem : B ∈ Q.partition.parts := Q.partition.part_mem.mpr (Finset.mem_univ zS)
    have hzSB : zS ∈ B := Q.partition.mem_part (Finset.mem_univ zS)
    obtain ⟨γ, hγ, hmono⟩ :=
      Q.inter_part_monochromatic Y hY_mem B hB_mem (fun heq ↦ hzSY (heq ▸ hzSB))
    have hyzS : yS ≠ zS :=
      fun heq ↦ hpair_ne p hp (hy_eq.symm.trans (congrArg Subtype.val heq))
    have hedge_eq : crossEdgeFun p = ⟨s(yS.1, zS.1), emb.injective.ne hyzS⟩ := by
      rw [hcross_eq p hp]; exact Subtype.ext (by simp [hy_eq, zS])
    rw [hedge_eq]
    change cS.get yS zS hyzS ∈ Q.baseColors
    rwa [hmono yS hySY zS hzSB hyzS]
  have hcross_sdiff : ∀ p ∈ Y_sub ×ˢ S',
      crossEdgeFun p ∈
        firstHalfEdges col (triKCeil k) S \ firstHalfEdges col (triKCeil k) S' := by
    intro p hp
    have hp_prod := Finset.mem_product.mp hp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_, (hbase_lt _ (hcross_base p hp)).1⟩, fun hmemS' ↦ ?_⟩
    · rw [hcross_eq p hp]; intro v hv
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
      · exact hY_sub_S hp_prod.1
      · exact (Finset.mem_sdiff.mp hp_prod.2).1
    · have hsubS' := (Finset.mem_filter.mp hmemS').2.1
      rw [hcross_eq p hp] at hsubS'
      exact (Finset.mem_sdiff.mp
        (hsubS' (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left p.1 p.2)))).2 hp_prod.1
  have hcard_edges :
      t * S'.card + (firstHalfEdges col (triKCeil k) S').card ≤
        (firstHalfEdges col (triKCeil k) S).card := by
    have hinj_le :=
      Finset.card_le_card_of_injOn crossEdgeFun (fun p hp ↦ hcross_sdiff p hp) hcross_inj
    rw [Finset.card_product, hY_sub_card] at hinj_le
    have hsub_edges :
        firstHalfEdges col (triKCeil k) S' ⊆ firstHalfEdges col (triKCeil k) S := fun e he ↦
      let ⟨_, hsub, hlt⟩ := Finset.mem_filter.mp he
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans Finset.sdiff_subset, hlt⟩
    have hadd := Finset.card_sdiff_add_card_eq_card hsub_edges; omega
  have ht_S'_le : t * S'.card ≤ 2 * (triA k + 1) := by
    let baseFibers : Finset (⊤ : SimpleGraph (Fin (triTargetN k))).edgeSet :=
      Q.baseColors.biUnion fun γ ↦ Finset.univ.filter fun edge ↦ @id (Fin k) (col edge) = γ
    have hinj_base : (Y_sub ×ˢ S').card ≤ baseFibers.card :=
      Finset.card_le_card_of_injOn crossEdgeFun (fun p hp ↦ Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨col (crossEdgeFun p), hcross_base p (Finset.mem_coe.mp hp),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)) hcross_inj
    rw [Finset.card_product, hY_sub_card] at hinj_base
    refine hinj_base.trans ?_
    calc baseFibers.card
        ≤ ∑ γ ∈ Q.baseColors,
            (Finset.univ.filter fun edge ↦ @id (Fin k) (col edge) = γ).card :=
          Finset.card_biUnion_le
      _ = ∑ γ ∈ Q.baseColors, triSeq k γ :=
          Finset.sum_congr rfl fun γ _ ↦ hasColorDistribution_iff.mp hdist γ
      _ ≤ ∑ _ ∈ Q.baseColors, (triA k + 1) :=
          Finset.sum_le_sum fun γ hγ ↦ (hbase_lt γ hγ).2
      _ = Q.baseColors.card * (triA k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (triA k + 1) := Nat.mul_le_mul_right _ Q.card_baseColors_le_two
  exact ⟨S', t, ht_pos, h2t_le, hS'_card, hcard_edges, ht_S'_le⟩

private lemma TriParams.potential_lower_bound_step {k : ℕ} (P : TriParams k)
    (col : SimpleGraph.TopEdgeLabeling (Fin (triTargetN k)) (Fin k))
    (hdist : HasColorDistribution col (triSeq k))
    (hgallai : col.IsGallaiColoring) :
    ∀ m : ℕ, ∀ S : Finset (Fin (triTargetN k)), S.card = m → (triB k + 2) / 2 ≤ S.card →
      potentialPhi (triA k) (S.card : ℝ) - potentialPhi (triA k) ((triB k + 1 : ℕ) : ℝ) ≤
        ((firstHalfEdges col (triKCeil k) S).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hS_lb
    by_cases hbase : S.card ≤ triB k + 1
    · exact (P.potential_lower_bound_base hS_lb hbase).trans (Nat.cast_nonneg _)
    · push Not at hbase
      obtain ⟨S', t, ht_pos, h2t_le, hS'_card, hcard_edges, ht_S'_le⟩ :=
        P.gallai_split_exists col hdist hgallai hbase
      have htS_le : t * S.card ≤ 4 * (triA k + 1) := by
        have hS_le_2S' : S.card ≤ 2 * S'.card := by omega
        calc t * S.card ≤ t * (2 * S'.card) := Nat.mul_le_mul_left t hS_le_2S'
          _ = 2 * (t * S'.card) := by ring
          _ ≤ 2 * (2 * (triA k + 1)) := Nat.mul_le_mul_left 2 ht_S'_le
          _ = 4 * (triA k + 1) := by ring
      have hx_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx'_pos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx'_eq : (S'.card : ℝ) = (S.card : ℝ) - (t : ℝ) := by
        rw [hS'_card, Nat.cast_sub (by omega : t ≤ S.card)]
      have htS_real : (t : ℝ) * (S.card : ℝ) ≤ 4 * ((triA k + 1 : ℕ) : ℝ) := by
        exact_mod_cast htS_le
      have hcard_edges_real :
          (t : ℝ) * (S'.card : ℝ) + ((firstHalfEdges col (triKCeil k) S').card : ℝ) ≤
            ((firstHalfEdges col (triKCeil k) S).card : ℝ) := by
        exact_mod_cast hcard_edges
      set x : ℝ := (S.card : ℝ)
      set x' : ℝ := (S'.card : ℝ)
      have hlog_step : (t : ℝ) / x ≤ Real.log x - Real.log x' := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hx'_pos hx_pos)
        rw [Real.log_div hx'_pos.ne' hx_pos.ne'] at h1
        have h2 : x' / x - 1 = -((t : ℝ) / x) := by rw [hx'_eq]; field_simp [hx_pos.ne']; ring
        linarith
      have htsq_le :
          (t : ℝ) ^ 2 / 2 ≤ 4 * ((triA k + 1 : ℕ) : ℝ) * (Real.log x - Real.log x') := by
        have hmul1 :=
          mul_le_mul_of_nonneg_right htS_real (div_nonneg (Nat.cast_nonneg t) hx_pos.le)
        have htx : ((t : ℝ) * x) * ((t : ℝ) / x) = (t : ℝ) ^ 2 := by field_simp [hx_pos.ne']
        have hmul2 := mul_le_mul_of_nonneg_left hlog_step
          (by positivity : (0 : ℝ) ≤ 4 * ((triA k + 1 : ℕ) : ℝ))
        have hhalf : (t : ℝ) ^ 2 / 2 ≤ (t : ℝ) ^ 2 := by nlinarith
        linarith
      have hphi_diff : potentialPhi (triA k) x - potentialPhi (triA k) x' ≤ (t : ℝ) * x' := by
        dsimp [potentialPhi]
        have hsq_diff : x ^ 2 / 2 - x' ^ 2 / 2 = (t : ℝ) * x' + (t : ℝ) ^ 2 / 2 := by
          rw [hx'_eq]; ring
        linarith
      have hih := ih S'.card (by omega) S' rfl (by omega)
      linarith

/-- Lower bound for Gallai colour distributions: for all sufficiently large `k`,
`⌊(1 / 10) * k^(3/2) / (Real.log k)^(1/2)⌋ + 1 ≤ triangleColorThreshold k`. -/
theorem triangle_threshold_lower :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.floor ((1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
        (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) + 1 : ℕ) : ℕ∞) ≤
        triangleColorThreshold k := by
  classical
  filter_upwards [eventually_triParams] with k ⟨P⟩
  change ((triTargetN k + 1 : ℕ) : ℕ∞) ≤ triangleColorThreshold k
  rw [triangleColorThreshold_def, le_rainbowColorThreshold_iff]
  intro N hN hreal
  rw [realizesAllDistributions_def] at hreal
  obtain ⟨hsum_first, he_good⟩ := P.sum_firstHalf_and_isNGoodSequence
  obtain ⟨col, hdist, hrf⟩ := hreal (triTargetN k) (by omega) (triSeq k) he_good
  have hgallai : col.IsGallaiColoring :=
    isRainbowFree_top_three_iff_isGallaiColoring.mp hrf
  have hk_ge := P.k_ge
  have hn_ge := P.hundred_mul_k_le_n
  have huniv_card : (Finset.univ : Finset (Fin (triTargetN k))).card = triTargetN k := by
    rw [Finset.card_univ, Fintype.card_fin]
  have huniv_lb : (triB k + 2) / 2 ≤ (Finset.univ : Finset (Fin (triTargetN k))).card := by
    rw [huniv_card]; dsimp [triB]; omega
  have hpot := P.potential_lower_bound_step col hdist hgallai (triTargetN k)
    Finset.univ huniv_card huniv_lb
  rw [huniv_card] at hpot
  have hfirst_univ : (firstHalfEdges col (triKCeil k) Finset.univ).card = triRem k := by
    let firstHalf : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.val < triKCeil k
    have hbi : firstHalfEdges col (triKCeil k) Finset.univ =
        firstHalf.biUnion fun i ↦ Finset.univ.filter fun e ↦ @id (Fin k) (col e) = i := by
      ext edge; simp [firstHalfEdges, firstHalf, Finset.subset_univ]
    rw [hbi, Finset.card_biUnion (fun i _ j _ hij ↦
      Finset.disjoint_filter.mpr fun _ _ hi hj ↦ hij (hi.symm.trans hj))]
    exact (Finset.sum_congr rfl fun i _ ↦ hasColorDistribution_iff.mp hdist i).trans hsum_first
  have hupper_edges :
      ((firstHalfEdges col (triKCeil k) Finset.univ).card : ℝ) ≤
        (triTargetN k : ℝ) ^ 2 / 2 - (triB k : ℝ) ^ 2 := by
    rw [hfirst_univ]; dsimp [triRem]
    rw [Nat.cast_sub P.triB_mul_le_choose, Nat.cast_mul, ← sq]
    have hch_nat : 2 * (triTargetN k).choose 2 ≤ triTargetN k * triTargetN k := by
      rw [two_mul_choose_two_eq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have hcast : (2 : ℝ) * ((triTargetN k).choose 2 : ℝ) ≤ (triTargetN k : ℝ) ^ 2 := by
      simpa [sq] using (by exact_mod_cast hch_nat :
        ((2 * (triTargetN k).choose 2 : ℕ) : ℝ) ≤ ((triTargetN k * triTargetN k : ℕ) : ℝ))
    linarith
  have hb_ge : 100 ≤ triB k := by dsimp [triB]; omega
  have hb_pos : (0 : ℝ) < (triB k : ℝ) := by exact_mod_cast (by omega : 0 < triB k)
  have hn_pos : (0 : ℝ) < (triTargetN k : ℝ) := by exact_mod_cast (by omega : 0 < triTargetN k)
  have hb1_sq : ((triB k + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ 2 * (triB k : ℝ) ^ 2 / 3 := by
    have hb_real : (100 : ℝ) ≤ (triB k : ℝ) := by exact_mod_cast hb_ge
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hb_sq_lb : (k : ℝ) ^ 2 / 5 ≤ (triB k : ℝ) ^ 2 := by
    have hk_le : k ≤ 2 * triB k + 1 := by dsimp [triB]; omega
    have hk_real : (k : ℝ) ≤ 2 * (triB k : ℝ) + 1 := by exact_mod_cast hk_le
    have hk_100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 100 ≤ k)
    nlinarith
  have hlog_nb :
      Real.log (triTargetN k : ℝ) - Real.log ((triB k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) := by
    have hlog_mono := Real.log_le_log hb_pos (Nat.cast_le.mpr (Nat.le_succ (triB k)))
    have hdiv_le_k : (triTargetN k : ℝ) / (triB k : ℝ) ≤ (k : ℝ) := by
      rw [div_le_iff₀ hb_pos]
      have hk_3b : k ≤ 3 * triB k := by dsimp [triB]; omega
      have hk_div3 : (k : ℝ) / 3 ≤ (triB k : ℝ) := by
        have hcast : (k : ℝ) ≤ 3 * (triB k : ℝ) := by exact_mod_cast hk_3b
        linarith
      have hn_le : (triTargetN k : ℝ) ≤ (1 / 10 : ℝ) * (k : ℝ) * P.s := by
        have hu1 : (1 : ℝ) ≤ P.u := by linarith [P.hu_lb]
        have h2 := div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) (pow_nonneg P.hs_pos.le 3))
          zero_lt_one hu1
        have h3 : (1 / 10 : ℝ) * P.s ^ 3 / 1 = (1 / 10 : ℝ) * P.s ^ 2 * P.s := by ring
        rw [P.hs_pow] at h3; linarith [P.n_le_triReal]
      have hs_le_k : (3 / 10 : ℝ) * P.s ≤ (k : ℝ) := by
        rw [← P.hs_pow]; have hs1 : (1 : ℝ) ≤ P.s := by linarith [P.hs_lb]
        nlinarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      nlinarith
    have hlog_div := Real.log_le_log (div_pos hn_pos hb_pos) hdiv_le_k
    rw [Real.log_div hn_pos.ne' hb_pos.ne'] at hlog_div
    linarith
  have hlog_term_le :
      4 * ((triA k + 1 : ℕ) : ℝ) *
        (Real.log (triTargetN k : ℝ) - Real.log ((triB k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 / 20 := by
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith [P.log_ge]
    have h1 := mul_le_mul_of_nonneg_left hlog_nb
      (by positivity : (0 : ℝ) ≤ 4 * ((triA k + 1 : ℕ) : ℝ))
    have h2 := mul_le_mul_of_nonneg_right P.four_mul_triA_add_one_le hlog_pos.le
    rw [div_mul_cancel₀ _ hlog_pos.ne'] at h2; linarith
  have hk_sq_pos : 0 < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  dsimp [potentialPhi] at hpot
  linarith

/-- Explicit two-sided asymptotic bounds for `triangleColorThreshold k`. -/
theorem triangle_threshold_explicit_bounds :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) ≤
        ((triangleColorThreshold k).toNat : ℝ) ∧
      ((triangleColorThreshold k).toNat : ℝ) ≤
        (5000000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hlog_pos_ev : ∀ᶠ k : ℕ in Filter.atTop, (0 : ℝ) < Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (0 : ℝ))
  filter_upwards [triangle_threshold_lower, degen2_threshold_upper posDegeneracy_witnesses.1,
    hlog_pos_ev] with k hlow hupp hlog_pos
  have hne : triangleColorThreshold k ≠ ⊤ := by
    rw [triangleColorThreshold_def]; exact degen2_finite posDegeneracy_witnesses.1 k
  have hlow_nat :
      Nat.floor ((1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
        (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) + 1 ≤ (triangleColorThreshold k).toNat := by
    rwa [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]
  have hupp_nat :
      (triangleColorThreshold k).toNat ≤
        Nat.floor ((5000000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
    rwa [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne, triangleColorThreshold_def]
  refine ⟨?_, ?_⟩
  · have hlt := Nat.lt_floor_add_one
      ((1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2))
    have hle :
        ((Nat.floor ((1 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) + 1 : ℕ) : ℝ) ≤
          ((triangleColorThreshold k).toNat : ℝ) := by exact_mod_cast hlow_nat
    rw [Nat.cast_add, Nat.cast_one] at hle
    exact hlt.le.trans hle
  · have hnonneg :
        0 ≤ (5000000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      positivity
    exact (by exact_mod_cast hupp_nat : ((triangleColorThreshold k).toNat : ℝ) ≤ _).trans
      (Nat.floor_le hnonneg)

/-- **Resolution of the Gyárfás-Pálvölgyi-Patkós-Wales problem**:
`triangleColorThreshold k` is finite for every `k` and satisfies
`g(k) = Θ(k^(3/2) / (Real.log k)^(1/2))`. -/
theorem triangle_threshold_theta :
    (∀ k : ℕ, triangleColorThreshold k ≠ ⊤) ∧
    (fun k : ℕ ↦ ((triangleColorThreshold k).toNat : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
  have hfin : ∀ k : ℕ, triangleColorThreshold k ≠ ⊤ := fun k ↦ by
    rw [triangleColorThreshold_def]; exact degen2_finite posDegeneracy_witnesses.1 k
  refine ⟨hfin, Asymptotics.IsBigO.antisymm ?_ ?_⟩
  · simpa only [triangleColorThreshold_def] using degen2_isBigO posDegeneracy_witnesses.1
  · refine Asymptotics.IsBigO.of_bound 10 ?_
    have hlog_pos_ev : ∀ᶠ k : ℕ in Filter.atTop, (0 : ℝ) < Real.log (k : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))
    filter_upwards [triangle_threshold_explicit_bounds, hlog_pos_ev] with k ⟨hlow, _⟩ hlog_pos
    have hg_nn : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      positivity
    rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [mul_div_assoc] at hlow; linarith

end TriangleLowerBound

/-! ### 3. Concrete Small-Colour Benchmark Witness -/

section BenchmarkWitness

/-- Concrete benchmark lower bound: with `3` colours, the `3`-good sequence `![1, 1, 1]` on `K_3`
forces all three edges of `K_3` to receive distinct colours (forming a rainbow triangle), so
`4 ≤ triangleColorThreshold 3`. -/
theorem triangleColorThreshold_three_ge_four :
    ((4 : ℕ) : ℕ∞) ≤ triangleColorThreshold 3 := by
  rw [triangleColorThreshold_def, le_rainbowColorThreshold_iff]
  intro N hN hreal
  rw [realizesAllDistributions_def] at hreal
  let e : Fin 3 → ℕ := ![1, 1, 1]
  have he : IsNGoodSequence 3 3 e := by rw [isNGoodSequence_iff]; decide
  obtain ⟨c, hdist, hrf⟩ := hreal 3 (by omega) e he
  have hc_inj : Function.Injective c := by
    intro x y hxy; by_contra hne
    have hcard_ge :
        2 ≤ (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦
          @id (Fin 3) (c edge) = c x).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, hne⟩
    have hcard_eq := hasColorDistribution_iff.mp hdist (c x)
    have he_all : ∀ i : Fin 3, e i = 1 := fun i ↦ by fin_cases i <;> rfl
    have he_one : e (c x) = 1 := he_all (c x)
    omega
  let idCopy : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph (Fin 3)) :=
    ⟨SimpleGraph.Hom.id, Function.injective_id⟩
  refine isRainbowFree_iff.mp hrf idCopy fun e₁ e₂ heq ↦ ?_
  have hmap : ∀ edge : (⊤ : SimpleGraph (Fin 3)).edgeSet,
      idCopy.toHom.mapEdgeSet edge = edge := fun edge ↦ Subtype.ext (congrFun Sym2.map_id edge.1)
  change c (idCopy.toHom.mapEdgeSet e₁) = c (idCopy.toHom.mapEdgeSet e₂) at heq
  rw [hmap e₁, hmap e₂] at heq
  exact hc_inj heq

end BenchmarkWitness

end Papers.arxiv_2309_05606
