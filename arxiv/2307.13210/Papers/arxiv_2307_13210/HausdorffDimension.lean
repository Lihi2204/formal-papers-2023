module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Weighted
   twisted inhomogeneous diophantine approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210, DOI: https://doi.org/10.1088/1361-6544/ad871b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13210.MeasureDichotomy
public import PaperLib.MeasureTheory.Geometric.RectangleMassTransference

import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
import Mathlib.Analysis.PSeries

/-!
# Hausdorff Dimension for Weighted Twisted Inhomogeneous Approximation

Formalization of Theorems 2 and 3 (`\ref{dim result}` and `\ref{dim result 2}`) and Section 3.3
of Mumtaz Hussain and Benjamin Ward, *Weighted Twisted Inhomogeneous Diophantine Approximation*
(`arXiv:2307.13210`):

1. **Covering upper bound** (`weightedJarnikDim_div_eq`, `dimH_twistedApproxSet_rpow_le`): for
   arbitrary `n, m ≥ 1`, weight vector `α`, matrix `A`, and `τ_i > 0`, covering `W_A(r ↦ r^{-τ_i})`
   on dyadic shells `2^k ≤ |q|_α < 2^{k+1}` by closed balls of radius `(2^k)^{-τ_j}` yields
   `dimH (W_A(r ↦ r^{-τ_i})) ≤ ENNReal.ofReal (weightedJarnikDim (τ / m))`.
2. **Wang--Wu lower bound** (`hausdorffMeasure_ball_inter_twistedApproxSet_eq_top_of_lt`,
   `le_dimH_ball_inter_twistedApproxSet_rpow`, `le_dimH_twistedApproxSet_rpow`): for `(v, α)`-badly
   approximable `A` and `τ_i ≥ v_i m / n`, combining `localUbiquitous_twisted_dyadic_separation`
   with `hausdorffMeasure_ball_inter_rectLimsup_eq_top` and `le_dimH_ball_inter_rectLimsup`
   yields `ENNReal.ofReal (wangWuDim a t) ≤ dimH (B ∩ W_A(Ψ))` and infinite Hausdorff measure
   inside every ball `B ⊆ [0, 1]^n` when `wangWuDim a t < n`.
3. **Theorem 2 (`\ref{dim result}`)**: `dimH_twistedApproxSet_unweighted_eq` establishes both
   `dimH W_A(Ψ) = s` and `μH[s] (B ∩ W_A(Ψ)) = ⊤` for `v = (1, ..., 1)` and `τ_i > m / n`.
4. **Theorem 3 (`\ref{dim result 2}`) and erratum**: `wangWuDim_finTwo_eq_min`,
   `dimH_twistedApproxSet_finTwo_repaired`, `dimH_twistedApproxSet_finTwo_eq_of_min_le`,
   `annoying_condition_of_min_ge`, the concrete counterexample `dim_result_2_counterexample`
   showing that when `min τ₀ τ₁ > m` and `τ₀ ≠ τ₁` the upper-bound minimum selects `m / min τ₀ τ₁`
   rather than `(m + max τ₀ τ₁ - min τ₀ τ₁) / max τ₀ τ₁`, and positive witnesses for Theorems 2–3.

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `weightedJarnikDim_div_eq`, `dimH_twistedApproxSet_rpow_le`: Section 3.3 covering upper bound.
- `hausdorffMeasure_ball_inter_twistedApproxSet_eq_top_of_lt`,
  `le_dimH_ball_inter_twistedApproxSet_rpow`, `le_dimH_twistedApproxSet_rpow`: Wang--Wu
  mass-transference lower bounds along dyadic return levels.
- `dimH_twistedApproxSet_unweighted_eq`: Theorem 2 (`\ref{dim result}`).
- `wangWuDim_finTwo_eq_min`, `dimH_twistedApproxSet_finTwo_repaired`,
  `dimH_twistedApproxSet_finTwo_eq_of_min_le`, `annoying_condition_of_min_ge`,
  `dim_result_2_counterexample`: Theorem 3 (`\ref{dim result 2}`), Remark on `\eqref{annoying
  condition}`, repaired dimension identity, and concrete counterexample.
- `dimH_twistedApproxSet_sqrt_two_diag_unweighted_witness`,
  `dimH_twistedApproxSet_sqrt_two_diag_weighted_witness`: positive non-vacuity witnesses for
  Theorems 2 and 3.

## Source correspondence

From `main.tex`:
- Theorem `\ref{dim result}` (`main.tex:412-425`) and Section 3.3 (`main.tex:770-828`):
  `weightedJarnikDim_div_eq`, `dimH_twistedApproxSet_rpow_le`,
  `dimH_twistedApproxSet_unweighted_eq`.
- Theorem `\ref{dim result 2}` (`main.tex:427-440`), Remark (`main.tex:441-444`), and Section 3.3
  (`main.tex:830-931`): `wangWuDim_finTwo_eq_min`, `dimH_twistedApproxSet_finTwo_repaired`,
  `dimH_twistedApproxSet_finTwo_eq_of_min_le`, `annoying_condition_of_min_ge`,
  `dim_result_2_counterexample`.

## Formalization notes

- In Theorem `\ref{dim result}` (`main.tex:419`), the index variables `i` and `j` are transposed
  between `\min_{1 ≤ i ≤ n}` and `\sum_{i : \tau_j > \tau_i}`; the intended minimum is over the
  denominator index `j`, matching `main.tex:793` and `weightedJarnikDim_div_eq`.
- In Section 3.3 (`main.tex:771-795`), grouping `q` into dyadic shells `2^k ≤ |q|_α < 2^{k+1}`
  rather than fixed integer values `|q|_α = r` avoids the fractional-norm issue when `α ≠ 1`.

## Formalization Notes

- Theorem `\ref{dim result 2}` (`main.tex:427-440`, proved at `main.tex:854-881`): omitting the
  condition `min {τ_1, τ_2} ≤ m` makes the equality `dimH W_A(Ψ) = (m + max τ - min τ) / max τ`
  false whenever `min {τ_1, τ_2} > m` and `τ_1 ≠ τ_2` (a case explicitly admitted by the
  `min ≥ m` remark on `main.tex:443`). The actual dimension is
  `min (m / min τ) ((m + max τ - min τ) / max τ)`, formalized in
  `dimH_twistedApproxSet_finTwo_repaired`, with `dimH_twistedApproxSet_finTwo_eq_of_min_le`
  under `min τ ≤ m` and the counterexample `dim_result_2_counterexample` for `m = n = 2`,
  `v = α = ![3 / 4, 5 / 4]`, `A = diag(√2, √2)`, `τ = ![3, 4]`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_13210

/-! ### Covering Upper Bound for Power-Law Twisted Approximation -/

section UpperBound

private lemma exists_closedBall_grid_cover_rect {d : ℕ} (center R : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) (hR : ∀ i, 0 < R i) :
    ∃ G : Finset (Fin d → ℝ), (G.card : ℝ) ≤ ∏ i : Fin d, (R i / η + 1) ∧
      {x : Fin d → ℝ | ∀ i, |x i - center i| < R i} ⊆ ⋃ z ∈ G, Metric.closedBall z η := by
  classical
  let m : Fin d → ℕ := fun i ↦ Nat.ceil (R i / η)
  let pt : (∀ i : Fin d, Fin (m i)) → (Fin d → ℝ) :=
    fun q i ↦ center i - R i + (2 * (q i : ℝ) + 1) * η
  refine ⟨Finset.univ.image pt, (Nat.cast_le.mpr Finset.card_image_le).trans <| by
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr with i
    exact (Nat.ceil_lt_add_one (div_pos (hR i) hη).le).le, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d,
      ∃ q : Fin (m i), |x i - (center i - R i + (2 * (q : ℝ) + 1) * η)| ≤ η := fun i ↦ by
    have hxi := abs_lt.mp (hx i)
    let k : ℕ := Nat.floor ((x i - (center i - R i)) / (2 * η))
    have hk_nn : 0 ≤ (x i - (center i - R i)) / (2 * η) := div_nonneg (by linarith) (by positivity)
    have hk_lt : k < m i := by
      rw [← @Nat.cast_lt ℝ]
      calc (k : ℝ) ≤ (x i - (center i - R i)) / (2 * η) := Nat.floor_le hk_nn
        _ < (2 * R i) / (2 * η) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
        _ = R i / η := by field_simp [hη.ne']
        _ ≤ m i := Nat.le_ceil _
    refine ⟨⟨k, hk_lt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp (Nat.floor_le hk_nn)
      nlinarith
    · have := (div_lt_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp
        (Nat.lt_floor_add_one ((x i - (center i - R i)) / (2 * η)))
      nlinarith
  choose q hq using hcoord
  refine mem_iUnion₂.mpr ⟨pt q, Finset.mem_image_of_mem pt (Finset.mem_univ q), ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hη.le]; intro i; simpa [Real.dist_eq, pt] using hq i

/-- Scaled Jarník--Besicovitch dimension formula for exponents `τ i / m`:
`weightedJarnikDim (fun i ↦ τ i / m) = min_j (m + ∑_{τ_i < τ_j} (τ_j - τ_i)) / τ_j`. -/
theorem weightedJarnikDim_div_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (τ : Fin n → ℝ) :
    weightedJarnikDim (fun i ↦ τ i / m) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun j ↦
        ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [weightedJarnikDim_def]
  simp only [hn0, ↓reduceDIte]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ τ i / m < τ j / m) =
      Finset.univ.filter (fun i : Fin n ↦ τ i < τ j) := by
    ext i
    simp [div_lt_div_iff_of_pos_right hm0]
  rw [hfilt]
  by_cases hτj : τ j = 0
  · simp [hτj]
  · simp_rw [← sub_div, ← Finset.sum_div]
    field_simp [hm0.ne', hτj]

/-- **Section 3.3 covering upper bound**: for `1 ≤ n`, `1 ≤ m`, weight vector `α`, arbitrary
matrix `A : Matrix (Fin n) (Fin m) ℝ`, and positive exponents `τ_i > 0`,
`dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) ≤ ENNReal.ofReal (weightedJarnikDim (τ / m))`.
-/
theorem dimH_twistedApproxSet_rpow_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) ≤
      ENNReal.ofReal (weightedJarnikDim (fun i ↦ τ i / m)) := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin n ↦
      ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i)) / τ k)
    Finset.univ_nonempty
  let S_j : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)
  have hSj_nn : 0 ≤ S_j := Finset.sum_nonneg fun i hi ↦
    sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  have hw_eq : weightedJarnikDim (fun i ↦ τ i / m) = ((m : ℝ) + S_j) / τ j := by
    rw [weightedJarnikDim_div_eq hn hm τ]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ j))
      (Finset.le_inf' Finset.univ_nonempty _ fun k hk ↦ hj_min k hk)
  have hs₀_pos : 0 < weightedJarnikDim (fun i ↦ τ i / m) := by
    rw [hw_eq]
    exact div_pos (by linarith) (hτ j)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ := weightedJarnikDim (fun i ↦ τ i / m) + (ε : ℝ)
  have hs_gt : weightedJarnikDim (fun i ↦ τ i / m) < s := by
    dsimp only [s]; linarith [show (0 : ℝ) < (ε : ℝ) from mod_cast hε]
  have hs_pos : 0 < s := hs₀_pos.trans hs_gt
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  rw [show ENNReal.ofReal (weightedJarnikDim (fun i ↦ τ i / m)) + ε = (s_nn : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal (p := s_nn),
      show (s_nn : ℝ) = weightedJarnikDim (fun i ↦ τ i / m) + (ε : ℝ) from rfl,
      ENNReal.ofReal_add hs₀_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
  suffices hzero : μH[s_nn] (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = 0 by
    rw [dimH_eq_iInf]
    exact iInf₂_le s_nn hzero
  let shell : ℕ → Finset (Fin m → ℤ) := fun k ↦
    @Finset.filter _ (fun q : Fin m → ℤ ↦ (2 : ℝ) ^ k ≤ weightedIntSupNorm α q)
      (Classical.decPred _) (weightedIntBall α ((2 : ℝ) ^ (k + 1)))
  let P_q : (Fin m → ℤ) → Finset (Fin n → ℤ) := fun q ↦
    Fintype.piFinset fun i : Fin n ↦
      Finset.Icc (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ - 1) (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ + 1)
  have hPq_card (q : Fin m → ℤ) : ((P_q q).card : ℝ) = (3 : ℝ) ^ n := by
    have hcard_i (i : Fin n) :
        (Finset.Icc (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ - 1)
          (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ + 1)).card = 3 := by
      rw [Int.card_Icc]; omega
    simp [P_q, Fintype.card_piFinset, hcard_i]
  let cover : ∀ (k : ℕ) (q : Fin m → ℤ) (p : Fin n → ℤ),
      {G : Finset (Fin n → ℝ) // (G.card : ℝ) ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ S_j ∧
        {x : Fin n → ℝ | ∀ i, |x i - ((A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ))| <
          ((2 : ℝ) ^ k) ^ (-τ i)} ⊆
          ⋃ z ∈ G, Metric.closedBall z (((2 : ℝ) ^ k) ^ (-τ j))} := fun k q p ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hex := exists_closedBall_grid_cover_rect
      (fun i : Fin n ↦ (A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ))
      (fun i : Fin n ↦ ((2 : ℝ) ^ k) ^ (-τ i))
      (η := ((2 : ℝ) ^ k) ^ (-τ j))
      (Real.rpow_pos_of_pos h2k_pos (-τ j)) (fun i ↦ Real.rpow_pos_of_pos h2k_pos (-τ i))
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1.trans ?_,
      (Classical.choose_spec hex).2⟩
    calc ∏ i : Fin n, (((2 : ℝ) ^ k) ^ (-τ i) / ((2 : ℝ) ^ k) ^ (-τ j) + 1)
        ≤ ∏ i : Fin n,
            (2 * ((2 : ℝ) ^ k) ^ (if τ i < τ j then τ j - τ i else 0)) := by
          gcongr with i
          rw [← Real.rpow_sub h2k_pos, show -τ i - -τ j = τ j - τ i by ring]
          split_ifs with hlt
          · linarith [Real.one_le_rpow h2k_ge1 (show 0 ≤ τ j - τ i by linarith)]
          · rw [Real.rpow_zero]
            linarith [Real.rpow_le_one_of_one_le_of_nonpos h2k_ge1
              (show τ j - τ i ≤ 0 by linarith [not_lt.mp hlt])]
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ S_j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos h2k_pos, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  let I : ℕ → Finset (Fin n → ℝ) := fun k ↦
    (shell k).biUnion fun q ↦ (P_q q).biUnion fun p ↦ (cover k q p).1
  have hsub_limsup :
      twistedApproxSet A α (fun i r ↦ r ^ (-τ i)) ⊆
        Filter.limsup (fun k ↦ ⋃ z ∈ I k, Metric.closedBall z (((2 : ℝ) ^ k) ^ (-τ j)))
          Filter.atTop := by
    intro b hb
    rw [mem_twistedApproxSet_iff_infinite_q] at hb
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    let used : Finset (Fin m → ℤ) := (Finset.range N).biUnion shell
    obtain ⟨q, ⟨hq0, p, hqp⟩, hq_not⟩ := (hb.2.sdiff used.finite_toSet).nonempty
    have hq_ge1 : (1 : ℝ) ≤ weightedIntSupNorm α q :=
      one_le_weightedIntSupNorm_of_ne_zero hα.pos hq0
    have hq_nn : 0 ≤ weightedIntSupNorm α q := weightedIntSupNorm_nonneg α q
    let k : ℕ := Nat.log 2 ⌊weightedIntSupNorm α q⌋₊
    have hfl_pos : 0 < ⌊weightedIntSupNorm α q⌋₊ := Nat.floor_pos.mpr hq_ge1
    have h2k_le : (2 : ℝ) ^ k ≤ weightedIntSupNorm α q := by
      have := Nat.pow_log_le_self 2 hfl_pos.ne'
      exact_mod_cast (le_trans (Nat.cast_le.mpr this) (Nat.floor_le hq_nn))
    have hq_lt_2k1 : weightedIntSupNorm α q < (2 : ℝ) ^ (k + 1) := by
      have hlt : ⌊weightedIntSupNorm α q⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have hlt' : (⌊weightedIntSupNorm α q⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
      exact (Nat.lt_floor_add_one _).trans_le hlt'
    have hq_shell : q ∈ shell k := Finset.mem_filter.mpr
      ⟨(mem_weightedIntBall_iff hα.pos (pow_nonneg zero_le_two _) q).mpr hq_lt_2k1.le, h2k_le⟩
    have hk_ge : N ≤ k := by
      by_contra! hlt
      exact hq_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hlt, hq_shell⟩)
    have hp_mem : p ∈ P_q q := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hq_lt1 : (weightedIntSupNorm α q) ^ (-τ i) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (neg_nonpos.mpr (hτ i).le)
      have hbi := abs_lt.mp ((hqp i).trans_le hq_lt1)
      have hfl := Int.floor_le ((A *ᵥ fun j ↦ (q j : ℝ)) i)
      have hfl1 := Int.lt_floor_add_one ((A *ᵥ fun j ↦ (q j : ℝ)) i)
      have hb0 : (0 : ℝ) ≤ b i := hb.1.1 i
      have hb1 : b i ≤ (1 : ℝ) := hb.1.2 i
      have hplo : (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ - 2 : ℤ) < p i := Int.cast_lt (R := ℝ).mp <| by
        push_cast; linarith
      have hphi : p i < (⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ + 2 : ℤ) := Int.cast_lt (R := ℝ).mp <| by
        push_cast; linarith
      omega
    have hb_rect : ∀ i : Fin n,
        |b i - ((A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ))| < ((2 : ℝ) ^ k) ^ (-τ i) := fun i ↦ by
      rw [show b i - ((A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ)) =
          -((A *ᵥ fun j ↦ (q j : ℝ)) i - b i - (p i : ℝ)) by ring, abs_neg]
      have hpow : (weightedIntSupNorm α q) ^ (-τ i) ≤ ((2 : ℝ) ^ k) ^ (-τ i) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos zero_lt_two k) h2k_le (neg_nonpos.mpr (hτ i).le)
      exact (hqp i).trans_le hpow
    obtain ⟨z, hzG, hbz⟩ := mem_iUnion₂.mp ((cover k q p).2.2 hb_rect)
    refine ⟨k, hk_ge, mem_iUnion₂.mpr ⟨z, ?_, hbz⟩⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq_shell, Finset.mem_biUnion.mpr ⟨p, hp_mem, hzG⟩⟩
  rw [show (μH[s_nn] : Measure (Fin n → ℝ)) _ = μH[(s_nn : ℝ)] _ from rfl,
    show (s_nn : ℝ) = s from rfl, ← gaugeHausdorffMeasure_rpow hs_pos]
  refine measure_mono_null hsub_limsup ?_
  refine gaugeHausdorffMeasure_limsup_eq_zero_of_summable
    (X := Fin n → ℝ) (ι := Fin n → ℝ) (f := fun r : ℝ ↦ r ^ s)
    (isDimensionFunction_rpow hs_pos).monotoneOn (fun t ht ↦ Real.rpow_pos_of_pos ht s)
    I (fun k z ↦ Metric.closedBall z (((2 : ℝ) ^ k) ^ (-τ j)))
    (fun k _ ↦ 2 * ((2 : ℝ) ^ k) ^ (-τ j))
    (fun k _ _ ↦ mul_pos two_pos (Real.rpow_pos_of_pos (pow_pos zero_lt_two k) _))
    (fun k z _ ↦ Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ by
      rw [Metric.mem_closedBall] at hu hv; linarith [dist_triangle_right u v z]) ?_
  have hI_card (k : ℕ) :
      ((I k).card : ℝ) ≤ (6 : ℝ) ^ m * (3 : ℝ) ^ n * (2 : ℝ) ^ n *
        (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ k) ^ S_j := by
    have hshell_card : ((shell k).card : ℝ) ≤ (6 : ℝ) ^ m * (2 : ℝ) ^ (m * k) := by
      have hsub_ball : (shell k : Set (Fin m → ℤ)) ⊆
          {q : Fin m → ℤ | weightedIntSupNorm α q ≤ (2 : ℝ) ^ (k + 1)} := fun q hq ↦
        (mem_weightedIntBall_iff hα.pos (pow_nonneg zero_le_two _) q).mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      have hnc : ((shell k).card : ℝ) ≤
          ({q : Fin m → ℤ | weightedIntSupNorm α q ≤ (2 : ℝ) ^ (k + 1)}.ncard : ℝ) := by
        rw [← Set.ncard_coe_finset (shell k)]
        exact_mod_cast Set.ncard_le_ncard hsub_ball
          (finite_setOf_weightedIntSupNorm_le hα.pos _)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      refine hnc.trans ((ncard_weightedIntSupNorm_le_mul_pow hα h2ge1).trans_eq ?_)
      rw [pow_succ, ← mul_pow, ← mul_assoc, mul_right_comm (3 : ℝ) ((2 : ℝ) ^ k) 2,
        show (3 : ℝ) * 2 = 6 by norm_num, mul_pow, ← pow_mul, mul_comm k m]
    have h1 : (I k).card ≤ ∑ q ∈ shell k, ∑ p ∈ P_q q, ((cover k q p).1.card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ Finset.card_biUnion_le)
    calc ((I k).card : ℝ)
        ≤ ∑ q ∈ shell k, ∑ p ∈ P_q q, (((cover k q p).1.card : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ q ∈ shell k, ∑ _p ∈ P_q q, ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ S_j) :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun p _ ↦ (cover k q p).2.1
      _ = ((shell k).card : ℝ) * ((3 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ S_j)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, hPq_card, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((6 : ℝ) ^ m * (2 : ℝ) ^ (m * k)) *
            ((3 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ S_j)) := by gcongr
      _ = (6 : ℝ) ^ m * (3 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ k) ^ S_j := by
          ring
  let q_geom : ℝ := (2 : ℝ) ^ ((m : ℝ) + S_j - s * τ j)
  have hexp_neg : (m : ℝ) + S_j - s * τ j < 0 := by
    have : weightedJarnikDim (fun i ↦ τ i / m) * τ j = (m : ℝ) + S_j := by
      rw [hw_eq, div_mul_cancel₀ _ (hτ j).ne']
    linarith [mul_lt_mul_of_pos_right hs_gt (hτ j)]
  have hq_nn : 0 ≤ q_geom := Real.rpow_nonneg zero_le_two _
  have hq_lt1 : q_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
  let C_const : ℝ := (6 : ℝ) ^ m * (3 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ s
  have hterm_le (k : ℕ) :
      ∑ _z ∈ I k, (2 * ((2 : ℝ) ^ k) ^ (-τ j)) ^ s ≤ C_const * q_geom ^ k := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    calc ∑ _z ∈ I k, (2 * ((2 : ℝ) ^ k) ^ (-τ j)) ^ s
        = ((I k).card : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ k) ^ (-τ j * s)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.mul_rpow zero_le_two (by positivity),
            ← Real.rpow_mul h2k_pos.le]
      _ ≤ ((6 : ℝ) ^ m * (3 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ k) ^ S_j) *
            ((2 : ℝ) ^ s * ((2 : ℝ) ^ k) ^ (-τ j * s)) := by gcongr; exact hI_card k
      _ = C_const * q_geom ^ k := by
          have hp1 : (2 : ℝ) ^ (m * k) = ((2 : ℝ) ^ k) ^ (m : ℝ) := by
            rw [Real.rpow_natCast, ← pow_mul, mul_comm m k]
          rw [hp1]
          have hcomb : ((2 : ℝ) ^ k) ^ (m : ℝ) * ((2 : ℝ) ^ k) ^ S_j *
              ((2 : ℝ) ^ k) ^ (-τ j * s) = q_geom ^ k := by
            rw [← Real.rpow_add h2k_pos, ← Real.rpow_add h2k_pos, ← Real.rpow_natCast q_geom k]
            dsimp only [q_geom]
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two]
            congr 1; ring
          calc (6 : ℝ) ^ m * (3 : ℝ) ^ n * (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (m : ℝ) *
                ((2 : ℝ) ^ k) ^ S_j * ((2 : ℝ) ^ s * ((2 : ℝ) ^ k) ^ (-τ j * s))
              = C_const * (((2 : ℝ) ^ k) ^ (m : ℝ) * ((2 : ℝ) ^ k) ^ S_j *
                  ((2 : ℝ) ^ k) ^ (-τ j * s)) := by dsimp only [C_const]; ring
            _ = C_const * q_geom ^ k := by rw [hcomb]
  exact Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    hterm_le ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left C_const)

end UpperBound

/-! ### Wang--Wu Mass-Transference Lower Bound Along Dyadic Return Levels -/

section LowerBound

private lemma rectLimsup_twisted_dyadic_subset {n m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    {τ : Fin n → ℝ} (hτ_pos : ∀ i, 0 < τ i)
    {ℓ : ℕ → ℕ} (hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {x₀ : Fin n → ℝ} {r₀ : ℝ} (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Metric.ball x₀ r₀ ∩ Filter.limsup
        (fun k ↦ ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
          (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
            weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
            y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
          {z : Fin n → ℝ | ∀ i, |z i - y i| < (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i)})
        Filter.atTop ⊆
      Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i)) := by
  classical
  rintro b ⟨hbB, hbLim⟩
  refine ⟨hbB, ?_⟩
  let c_α : ℝ := dyadicSeparationConst α
  obtain ⟨hc_pos, hc_le⟩ := dyadicSeparationConst_pos_le_quarter hm hα
  rw [Filter.mem_limsup_iff_frequently_mem] at hbLim
  rw [mem_twistedApproxSet_iff_infinite_q]
  refine ⟨hB_sub hbB, fun hfin ↦ ?_⟩
  obtain ⟨B_q, hBq⟩ : ∃ B_q : ℝ, ∀ q ∈ {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
      ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
        (weightedIntSupNorm α q) ^ (-τ i)}, weightedIntSupNorm α q ≤ B_q := by
    by_cases hne : hfin.toFinset.Nonempty
    · exact ⟨hfin.toFinset.sup' hne (weightedIntSupNorm α), fun q hq ↦
        Finset.le_sup' (weightedIntSupNorm α) (hfin.mem_toFinset.mpr hq)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun q hq ↦ by
        have : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hq
        rw [hne] at this
        exact absurd this (Finset.notMem_empty q)⟩
  have hev_k : ∀ᶠ k in Filter.atTop, B_q < (c_α / 4) * (2 : ℝ) ^ ℓ k :=
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_atTop).const_mul_atTop
      (by positivity : 0 < c_α / 4)).eventually_gt_atTop B_q
  obtain ⟨k, hku, hk_gt⟩ := (hbLim.and_eventually hev_k).exists
  rcases mem_iUnion₂.mp hku with ⟨y, ⟨q, hq_lo, hq_hi, rfl⟩, hy_rect⟩
  have hq_pos : 0 < weightedIntSupNorm α q := lt_of_lt_of_le (by positivity) hq_lo
  have hq_ne : q ≠ 0 := (weightedIntSupNorm_pos_iff hα.pos).mp hq_pos
  let p : Fin n → ℤ := fun i ↦ ⌊(A *ᵥ (fun j ↦ (q j : ℝ))) i⌋
  have hq_mem : q ∈ {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
      ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
        (weightedIntSupNorm α q) ^ (-τ i)} := by
    refine ⟨hq_ne, p, fun i ↦ ?_⟩
    have hbi : |b i - fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) i| <
        (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i) := hy_rect i
    have heq_diff : (A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ) =
        -(b i - fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) i) := by
      simp only [p, fractVec_apply, Int.fract]
      ring
    have hc_le_one : c_α ≤ 1 := hc_le.trans (by norm_num)
    have hq_le_2l : weightedIntSupNorm α q ≤ (2 : ℝ) ^ ℓ k :=
      hq_hi.trans ((mul_le_mul_of_nonneg_right hc_le_one (by positivity)).trans_eq (one_mul _))
    have hpow_le : (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i) ≤
        (weightedIntSupNorm α q) ^ (-τ i) := by
      have hδτ : δ ^ (τ i) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le (hτ_pos i).le
      have h2eq : ((2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i) = ((2 : ℝ) ^ ℓ k) ^ (-τ i) := by
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (ℓ k),
          ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hq2l : ((2 : ℝ) ^ ℓ k) ^ (-τ i) ≤ (weightedIntSupNorm α q) ^ (-τ i) :=
        Real.rpow_le_rpow_of_nonpos hq_pos hq_le_2l (neg_nonpos.mpr (hτ_pos i).le)
      calc (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i)
          = δ ^ (τ i) * ((2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (τ i) :=
            Real.mul_rpow hδ_pos.le (Real.rpow_nonneg zero_le_two _)
        _ ≤ 1 * ((2 : ℝ) ^ ℓ k) ^ (-τ i) := by
            rw [← h2eq]
            exact mul_le_mul_of_nonneg_right hδτ
              (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _)
        _ = ((2 : ℝ) ^ ℓ k) ^ (-τ i) := one_mul _
        _ ≤ (weightedIntSupNorm α q) ^ (-τ i) := hq2l
    rw [heq_diff, abs_neg]
    exact hbi.trans_le hpow_le
  exact (lt_of_le_of_lt (hBq q hq_mem) hk_gt).not_ge hq_lo

private lemma twisted_dyadic_wangWu_setup {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin n → ℝ} (hτ_ge : ∀ i, v i * ((m : ℝ) / n) ≤ τ i) :
    ∃ (ℓ : ℕ → ℕ) (δ : ℝ),
      Filter.Tendsto ℓ Filter.atTop Filter.atTop ∧ 0 < δ ∧ δ ≤ 1 ∧
        Filter.Tendsto (fun k : ℕ ↦ δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) Filter.atTop (nhds 0) ∧
        (∀ i : Fin n, 0 < v i * ((m : ℝ) / n)) ∧
        (∀ i : Fin n, 0 ≤ τ i - v i * ((m : ℝ) / n)) ∧
        (∀ i : Fin n, 0 < τ i) ∧
        ∃ c : ℝ, 0 < c ∧
          ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ r_u > 0,
            Metric.ball x r_u ⊆ Set.Icc (0 : Fin n → ℝ) 1 →
            ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
              volume (Metric.ball x r_u ∩
                ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
                  (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
                    weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
                    y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
                  {z : Fin n → ℝ | ∀ i,
                    |z i - y i| < (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (v i * ((m : ℝ) / n))}) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnsing : ¬IsWeightedSingular v α A := hbad.not_isWeightedSingular hn hm hv hα
  obtain ⟨ε₀, hε₀, k₀, hk₀⟩ :=
    (isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet hn hm hv hα A).mp hbad
  let ε : ℝ := min ε₀ 1
  have hε0 : 0 < ε := lt_min hε₀ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hsub_ret : Set.Ici k₀ ⊆ returnLevelSet v α A ε :=
    hk₀.trans (returnLevelSet_anti v α A (min_le_left ε₀ 1))
  have hε_inf : (returnLevelSet v α A ε).Infinite := (Set.Ici_infinite k₀).mono hsub_ret
  let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hε_inf).tendsto_atTop
  let a : Fin n → ℝ := fun i ↦ v i * ((m : ℝ) / n)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ mul_pos (hv.pos i) (div_pos hm0 hn0)
  have ht_nn : ∀ i, 0 ≤ τ i - a i := fun i ↦ sub_nonneg.mpr (hτ_ge i)
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ (ha_pos i).trans_le (hτ_ge i)
  let a_max : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have ha_max_pos : 0 < a_max :=
    (ha_pos (Classical.arbitrary (Fin n))).trans_le
      (Finset.le_sup' a (Finset.mem_univ (Classical.arbitrary (Fin n))))
  have hε2_pos : 0 < ε / 2 := half_pos hε0
  have hε2_lt1 : ε / 2 < 1 := by linarith
  let δ : ℝ := (ε / 2) ^ (a_max)⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε2_pos _
  have hδ_le : δ ≤ 1 := Real.rpow_le_one hε2_pos.le hε2_lt1.le (inv_pos.mpr ha_max_pos).le
  have hr_tend : Filter.Tendsto (fun k : ℕ ↦ δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ ℓ k) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hℓ_atTop
    have hcongr : (fun k : ℕ ↦ δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) =
        fun k : ℕ ↦ δ * ((2 : ℝ)⁻¹) ^ ℓ k := by
      ext k
      congr 1
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
    rw [hcongr]
    simpa using hpow.const_mul δ
  have hubiq := (localUbiquitous_twisted_dyadic_separation hn hm hv hα hnsing hε0 hε_inf).2
  obtain ⟨c, hc, hubiq'⟩ := isLocallyUbiquitousRect_iff.mp hubiq
  refine ⟨ℓ, δ, hℓ_atTop, hδ_pos, hδ_le, hr_tend, ha_pos, ht_nn, hτ_pos, c, hc,
    fun x hx r_u hr_u hsub ↦ ?_⟩
  filter_upwards [hubiq' x hx r_u hr_u hsub] with k hk
  refine hk.trans (measure_mono (Set.inter_subset_inter_right _ ?_))
  refine iUnion₂_subset fun y hy z hz ↦ ?_
  have hy' : ∃ q : Fin m → ℤ,
      (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
        weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
        y = fractVec (A *ᵥ fun j ↦ (q j : ℝ)) := by
    dsimp only [ℓ]
    simpa using hy
  refine mem_iUnion₂.mpr ⟨y, hy', fun i ↦ ?_⟩
  have hzi : |z i - y i| < (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := hz i
  have hpow_le : (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * a i)) ≤ (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^ a i := by
    have hle1 : ε / 2 ≤ δ ^ (a i) := by
      rw [← Real.rpow_mul hε2_pos.le]
      have hexp_le : (a_max)⁻¹ * a i ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one ha_max_pos]
        exact Finset.le_sup' a (Finset.mem_univ i)
      calc ε / 2 = (ε / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (ε / 2) ^ ((a_max)⁻¹ * a i) :=
            Real.rpow_le_rpow_of_exponent_ge hε2_pos hε2_lt1.le hexp_le
    have h2eq : (2 : ℝ) ^ (-((ℓ k : ℝ) * a i)) = ((2 : ℝ) ^ (-(ℓ k : ℝ))) ^ (a i) := by
      rw [← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [Real.mul_rpow hδ_pos.le (Real.rpow_nonneg zero_le_two _), ← h2eq]
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg zero_le_two _)
  exact hzi.trans_le (by simpa [a, mul_assoc] using hpow_le)

/-- **Wang--Wu infinite-measure transference**: for `(v, α)`-badly approximable `A` and
`τ_i ≥ v_i m / n`, if `s = wangWuDim (fun i ↦ v i * m / n) (fun i ↦ τ i - v i * m / n) < n`,
then every open ball `Metric.ball x₀ r₀ ⊆ [0, 1]^n` satisfies
`μH[s] (Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ⊤`. -/
theorem hausdorffMeasure_ball_inter_twistedApproxSet_eq_top_of_lt {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin n → ℝ} (hτ_ge : ∀ i, v i * ((m : ℝ) / n) ≤ τ i)
    (hlt : wangWuDim (fun i ↦ v i * ((m : ℝ) / n)) (fun i ↦ τ i - v i * ((m : ℝ) / n)) < n)
    {x₀ : Fin n → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    μH[wangWuDim (fun i ↦ v i * ((m : ℝ) / n)) (fun i ↦ τ i - v i * ((m : ℝ) / n))]
      (Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ⊤ := by
  obtain ⟨ℓ, δ, hℓ_atTop, hδ_pos, hδ_le, hr_tend, ha_pos, ht_nn, hτ_pos, c, hc, hubiq⟩ :=
    twisted_dyadic_wangWu_setup hn hm hv hα hbad hτ_ge
  have htop := hausdorffMeasure_ball_inter_rectLimsup_eq_top ha_pos ht_nn hlt
    (fun k ↦ mul_pos hδ_pos (Real.rpow_pos_of_pos zero_lt_two _)) hr_tend hc hubiq hr₀ hB_sub
  have hsub := rectLimsup_twisted_dyadic_subset hm hα A hτ_pos hℓ_atTop hδ_pos hδ_le hB_sub
  have hsub' : Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
        (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
          weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
          y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
        {z : Fin n → ℝ | ∀ i, |z i - y i| < (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^
          (v i * ((m : ℝ) / n) + (τ i - v i * ((m : ℝ) / n)))}) Filter.atTop ⊆
      Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i)) := by
    simpa [add_sub_cancel] using hsub
  exact top_unique (htop.symm.trans_le (measure_mono hsub'))

/-- **Wang--Wu ball-intersection dimension lower bound**: for `(v, α)`-badly approximable `A`
and `τ_i ≥ v_i m / n`, every open ball `Metric.ball x₀ r₀ ⊆ [0, 1]^n` satisfies
`ENNReal.ofReal (wangWuDim (fun i ↦ v i * m / n) (fun i ↦ τ i - v i * m / n)) ≤
dimH (Metric.ball x₀ r₀ ∩ W_A(r ↦ r^{-τ_i}))`. -/
theorem le_dimH_ball_inter_twistedApproxSet_rpow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin n → ℝ} (hτ_ge : ∀ i, v i * ((m : ℝ) / n) ≤ τ i)
    {x₀ : Fin n → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    ENNReal.ofReal
        (wangWuDim (fun i ↦ v i * ((m : ℝ) / n)) (fun i ↦ τ i - v i * ((m : ℝ) / n))) ≤
      dimH (Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) := by
  obtain ⟨ℓ, δ, hℓ_atTop, hδ_pos, hδ_le, hr_tend, ha_pos, ht_nn, hτ_pos, c, hc, hubiq⟩ :=
    twisted_dyadic_wangWu_setup hn hm hv hα hbad hτ_ge
  have hle := le_dimH_ball_inter_rectLimsup ha_pos ht_nn
    (fun k ↦ mul_pos hδ_pos (Real.rpow_pos_of_pos zero_lt_two _)) hr_tend hc hubiq hr₀ hB_sub
  have hsub := rectLimsup_twisted_dyadic_subset hm hα A hτ_pos hℓ_atTop hδ_pos hδ_le hB_sub
  have hsub' : Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
        (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
          weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
          y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
        {z : Fin n → ℝ | ∀ i, |z i - y i| < (δ * (2 : ℝ) ^ (-(ℓ k : ℝ))) ^
          (v i * ((m : ℝ) / n) + (τ i - v i * ((m : ℝ) / n)))}) Filter.atTop ⊆
      Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i)) := by
    simpa [add_sub_cancel] using hsub
  exact hle.trans (dimH_mono hsub')

/-- **Wang--Wu global dimension lower bound**: for `(v, α)`-badly approximable `A` and
`τ_i ≥ v_i m / n`,
`ENNReal.ofReal (wangWuDim (fun i ↦ v i * m / n) (fun i ↦ τ i - v i * m / n)) ≤
dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i)))`. -/
theorem le_dimH_twistedApproxSet_rpow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin n → ℝ} (hτ_ge : ∀ i, v i * ((m : ℝ) / n) ≤ τ i) :
    ENNReal.ofReal
        (wangWuDim (fun i ↦ v i * ((m : ℝ) / n)) (fun i ↦ τ i - v i * ((m : ℝ) / n))) ≤
      dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) := by
  let x₀ : Fin n → ℝ := fun _ ↦ 1 / 2
  have hB_sub : Metric.ball x₀ (1 / 4 : ℝ) ⊆ Set.Icc (0 : Fin n → ℝ) 1 := fun y hy ↦ by
    have hyc : ∀ i, |y i - 1 / 2| < 1 / 4 := fun i ↦ by
      simpa [x₀, Real.dist_eq] using (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp
        (Metric.mem_ball.mp hy) i
    exact ⟨fun i ↦ by change (0 : ℝ) ≤ y i; linarith [(abs_lt.mp (hyc i)).1],
      fun i ↦ by change y i ≤ (1 : ℝ); linarith [(abs_lt.mp (hyc i)).2]⟩
  exact (le_dimH_ball_inter_twistedApproxSet_rpow hn hm hv hα hbad hτ_ge (by norm_num)
    hB_sub).trans (dimH_mono inter_subset_right)

end LowerBound

/-! ### Theorem 2 (`\ref{dim result}`): Unweighted `v = (1, ..., 1)` Dimension and Measure -/

section TheoremTwo

private lemma wangWuDim_const_div_eq_weightedJarnikDim {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {τ : Fin n → ℝ} (hτ : ∀ i, (m : ℝ) / n < τ i) :
    wangWuDim (fun _ : Fin n ↦ (m : ℝ) / n) (fun i ↦ τ i - (m : ℝ) / n) =
        weightedJarnikDim (fun i ↦ τ i / m) ∧
      wangWuDim (fun _ : Fin n ↦ (m : ℝ) / n) (fun i ↦ τ i - (m : ℝ) / n) < n := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a : Fin n → ℝ := fun _ ↦ (m : ℝ) / n
  let t : Fin n → ℝ := fun i ↦ τ i - (m : ℝ) / n
  have ha_pos : ∀ i, 0 < a i := fun _ ↦ div_pos hm0 hnr
  have ht_pos : ∀ i, 0 < t i := fun i ↦ sub_pos.mpr (hτ i)
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ht_pos i).le
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ (ha_pos i).trans (hτ i)
  have hlt_n : wangWuDim a t < n := by
    refine lt_of_le_of_ne (wangWuDim_pos_and_le_dim hn ha_pos ht_nn).2 ?_
    intro heq
    have h0 := (wangWuDim_eq_dim_iff ha_pos ht_nn).mp heq (Classical.arbitrary (Fin n))
    exact (ht_pos (Classical.arbitrary (Fin n))).ne' h0
  have hcand_a (i : Fin n) : wangWuCandidate a t (a i) = n := by
    rw [wangWuCandidate_eq_sum_min_max (ha_pos i) ht_nn]
    simp only [a, div_self (ha_pos i).ne', le_max_left, min_eq_left, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcand_τ (j : Fin n) :
      wangWuCandidate a t (τ j) =
        ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ j), (τ j - τ i)) / τ j := by
    rw [wangWuCandidate_eq_sum_min_max (hτ_pos j) ht_nn]
    let K₂ := Finset.univ.filter (fun i : Fin n ↦ τ i ≤ τ j)
    let K₃ := Finset.univ \ K₂
    have hterm₂ : ∀ i ∈ K₂,
        min 1 (max (a i / τ j) (1 - t i / τ j)) = ((m : ℝ) / n + (τ j - τ i)) / τ j :=
        fun i hi ↦ by
      have hle : τ i ≤ τ j := (Finset.mem_filter.mp hi).2
      have hmax : max (a i / τ j) (1 - t i / τ j) = 1 - t i / τ j := by
        rw [max_eq_right]
        rw [le_sub_iff_add_le, ← add_div, div_le_one (hτ_pos j)]
        dsimp only [a, t]; linarith
      have hmin : min 1 (1 - t i / τ j) = 1 - t i / τ j :=
        min_eq_right (sub_le_self 1 (div_nonneg (ht_nn i) (hτ_pos j).le))
      rw [hmax, hmin]
      dsimp only [t]
      field_simp [(hτ_pos j).ne']
      ring
    have hterm₃ : ∀ i ∈ K₃,
        min 1 (max (a i / τ j) (1 - t i / τ j)) = ((m : ℝ) / n) / τ j := fun i hi ↦ by
      have hlt : τ j < τ i := not_le.mp fun hle ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      have hmax : max (a i / τ j) (1 - t i / τ j) = a i / τ j := by
        rw [max_eq_left]
        rw [sub_le_iff_le_add, ← add_div, one_le_div (hτ_pos j)]
        dsimp only [a, t]; linarith
      have hmin : min 1 (a i / τ j) = a i / τ j :=
        min_eq_right ((div_lt_one (hτ_pos j)).mpr (hτ j)).le
      rw [hmax, hmin]
    conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ K₂)]
    rw [Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_congr rfl hterm₂, Finset.sum_congr rfl hterm₃]
    have hcard_sum : (K₂.card : ℝ) + (K₃.card : ℝ) = n := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K₂)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have : K₂.card + K₃.card = n := by
        dsimp only [K₃]; omega
      exact_mod_cast this
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
    calc (K₂.card : ℝ) * (((m : ℝ) / n) / τ j) + (∑ i ∈ K₂, (τ j - τ i)) / τ j +
          (K₃.card : ℝ) * (((m : ℝ) / n) / τ j)
        = (((K₂.card : ℝ) + K₃.card) * ((m : ℝ) / n)) / τ j +
            (∑ i ∈ K₂, (τ j - τ i)) / τ j := by ring
      _ = (m : ℝ) / τ j + (∑ i ∈ K₂, (τ j - τ i)) / τ j := by
          rw [hcard_sum, mul_div_cancel₀ _ hnr.ne']
  have hw_eq : wangWuDim a t = weightedJarnikDim (fun i ↦ τ i / m) := by
    have hinf_tau :
        (Finset.univ.image τ).inf' (Finset.univ_nonempty.image τ) (wangWuCandidate a t) =
          weightedJarnikDim (fun i ↦ τ i / m) := by
      rw [Finset.inf'_image, weightedJarnikDim_eq_inf_filter_le hn0 (fun i ↦ τ i / m)]
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [hcand_τ j]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ τ i / m ≤ τ j / m) =
          Finset.univ.filter (fun i : Fin n ↦ τ i ≤ τ j) := by
        ext i; simp [div_le_div_iff_of_pos_right hm0]
      rw [hfilt]
      simp_rw [← sub_div, ← Finset.sum_div]
      field_simp [hm0.ne', (hτ_pos j).ne']
    have hunion : wangWuDim a t =
        min ((Finset.univ.image a).inf' (Finset.univ_nonempty.image a) (wangWuCandidate a t))
            ((Finset.univ.image τ).inf' (Finset.univ_nonempty.image τ) (wangWuCandidate a t)) := by
      simp only [wangWuDim_def, hn0, ↓reduceDIte]
      have heq_set : (Finset.univ.image fun i ↦ a i + t i) = Finset.univ.image τ := by
        congr 1; ext i; dsimp only [a, t]; ring
      rw [heq_set, Finset.inf'_union]
    have ha_min :
        (Finset.univ.image a).inf' (Finset.univ_nonempty.image a) (wangWuCandidate a t) = n := by
      rw [Finset.inf'_image]
      exact le_antisymm
        ((Finset.inf'_le (fun i ↦ wangWuCandidate a t (a i))
          (Finset.mem_univ (Classical.arbitrary (Fin n)))).trans_eq
            (hcand_a (Classical.arbitrary (Fin n))))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hcand_a i).ge)
    rw [hunion, ha_min, hinf_tau] at hlt_n ⊢
    exact min_eq_right ((min_lt_iff.mp hlt_n).resolve_left (lt_irrefl _)).le
  exact ⟨hw_eq, hw_eq ▸ hlt_n⟩

/-- **Theorem 2 (`\ref{dim result}`)**: for `v = (1, ..., 1)`, any weight vector `α`, any
`(v, α)`-badly approximable matrix `A`, and `τ_i > m / n` (`1 ≤ i ≤ n`), setting
`s = min_{1 ≤ j ≤ n} (m + ∑_{i : τ_i < τ_j} (τ_j - τ_i)) / τ_j`, we have
`dimH W_A(r ↦ r^{-τ_i}) = s` and `μH[s] (B ∩ W_A(r ↦ r^{-τ_i})) = ⊤` for every open ball
`B ⊆ [0, 1]^n`. -/
theorem dimH_twistedApproxSet_unweighted_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα : IsWeightVec α) {A : Matrix (Fin n) (Fin m) ℝ}
    (hbad : IsWeightedBadlyApproximable (fun _ : Fin n ↦ (1 : ℝ)) α A)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, (m : ℝ) / n < τ i) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let s : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦
      ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ENNReal.ofReal s ∧
      ∀ (x₀ : Fin n → ℝ) {r₀ : ℝ}, 0 < r₀ →
        Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin n → ℝ) 1 →
        μH[s] (Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ⊤ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ (div_pos hm0 hn0).trans (hτ i)
  have hτ_ge : ∀ i, (1 : ℝ) * ((m : ℝ) / n) ≤ τ i := fun i ↦ by
    rw [one_mul]; exact (hτ i).le
  have ⟨hw_eq, hlt_n⟩ := wangWuDim_const_div_eq_weightedJarnikDim hn hm hτ
  have hs_eq :
      weightedJarnikDim (fun i ↦ τ i / m) =
        Finset.univ.inf' Finset.univ_nonempty fun j ↦
          ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j :=
    weightedJarnikDim_div_eq hn hm τ
  have hv : IsWeightVec (fun _ : Fin n ↦ (1 : ℝ)) := isWeightVec_const_one n
  refine ⟨le_antisymm ?_ ?_, fun x₀ r₀ hr₀ hB_sub ↦ ?_⟩
  · rw [← hs_eq]
    exact dimH_twistedApproxSet_rpow_le hn hm hα A hτ_pos
  · rw [← hs_eq, ← hw_eq]
    simpa [one_mul] using le_dimH_twistedApproxSet_rpow hn hm hv hα hbad hτ_ge
  · have hw_s :
        wangWuDim (fun _ : Fin n ↦ (1 : ℝ) * ((m : ℝ) / n))
          (fun i ↦ τ i - (1 : ℝ) * ((m : ℝ) / n)) =
          Finset.univ.inf' Finset.univ_nonempty fun j ↦
            ((m : ℝ) + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j := by
      simpa [one_mul] using hw_eq.trans hs_eq
    have hlt' :
        wangWuDim (fun _ : Fin n ↦ (1 : ℝ) * ((m : ℝ) / n))
          (fun i ↦ τ i - (1 : ℝ) * ((m : ℝ) / n)) < n := by
      simpa [one_mul] using hlt_n
    rw [← hw_s]
    exact hausdorffMeasure_ball_inter_twistedApproxSet_eq_top_of_lt hn hm hv hα hbad hτ_ge
      hlt' hr₀ hB_sub

end TheoremTwo

/-! ### Theorem 3 (`\ref{dim result 2}`): Planar `n = 2` Weighted Dimension and Erratum -/

section TheoremThree

private lemma wangWu_piece_eq_of_le_a {a t A : ℝ} (hA : 0 < A) (hle : A ≤ a) :
    min 1 (max (a / A) (1 - t / A)) = 1 :=
  min_eq_left (((one_le_div hA).mpr hle).trans (le_max_left _ _))

private lemma wangWu_piece_eq_of_a_le_le_tau {a τ A : ℝ} (hA : 0 < A) (hle₁ : a ≤ A)
    (hle₂ : A ≤ τ) :
    min 1 (max (a / A) (1 - (τ - a) / A)) = a / A := by
  have h1 : 1 - (τ - a) / A ≤ a / A := by
    rw [sub_le_iff_le_add, ← add_div, add_sub_cancel, one_le_div hA]
    exact hle₂
  rw [max_eq_left h1, min_eq_right ((div_le_one hA).mpr hle₁)]

private lemma wangWu_piece_eq_of_tau_le {a τ A : ℝ} (haτ : a ≤ τ) (hA : 0 < A) (hle : τ ≤ A) :
    min 1 (max (a / A) (1 - (τ - a) / A)) = 1 - (τ - a) / A := by
  have h1 : a / A ≤ 1 - (τ - a) / A := by
    rw [le_sub_iff_add_le, ← add_div, add_sub_cancel, div_le_one hA]
    exact hle
  rw [max_eq_right h1, min_eq_right (sub_le_self 1 (div_nonneg (sub_nonneg.mpr haτ) hA.le))]

private lemma finTwo_univ_inf' (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le g (Finset.mem_univ 0)) (Finset.inf'_le g (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty g fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma wangWu_finTwo_ordered {m : ℕ} (hm : 1 ≤ m) {v₀ v₁ τ₀ τ₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hv_sum : v₀ + v₁ = 2)
    (hτ₀ : v₀ * ((m : ℝ) / 2) ≤ τ₀) (hτ₁ : v₁ * ((m : ℝ) / 2) ≤ τ₁) (hτ₀₁ : τ₀ ≤ τ₁)
    (hcond :
      ((m : ℝ) - τ₀) / τ₁ ≤
        min ((min v₀ v₁ * m) / (τ₀ * 2)) (min v₀ v₁ / max v₀ v₁)) :
    let a₀ : ℝ := v₀ * ((m : ℝ) / 2)
    let a₁ : ℝ := v₁ * ((m : ℝ) / 2)
    let f : ℝ → ℝ := fun A ↦
      min 1 (max (a₀ / A) (1 - (τ₀ - a₀) / A)) + min 1 (max (a₁ / A) (1 - (τ₁ - a₁) / A))
    let target : ℝ := min ((m : ℝ) / τ₀) (((m : ℝ) + τ₁ - τ₀) / τ₁)
    (target ≤ f a₀ ∧ target ≤ f a₁ ∧ target ≤ f τ₀ ∧ target ≤ f τ₁) ∧
      (f τ₀ = target ∨ f τ₁ = target) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a₀ : ℝ := v₀ * ((m : ℝ) / 2)
  let a₁ : ℝ := v₁ * ((m : ℝ) / 2)
  let f : ℝ → ℝ := fun A ↦
    min 1 (max (a₀ / A) (1 - (τ₀ - a₀) / A)) + min 1 (max (a₁ / A) (1 - (τ₁ - a₁) / A))
  let target : ℝ := min ((m : ℝ) / τ₀) (((m : ℝ) + τ₁ - τ₀) / τ₁)
  have ha₀_pos : 0 < a₀ := mul_pos hv₀ (by positivity)
  have ha₁_pos : 0 < a₁ := mul_pos hv₁ (by positivity)
  have hτ₀_pos : 0 < τ₀ := ha₀_pos.trans_le hτ₀
  have hτ₁_pos : 0 < τ₁ := ha₁_pos.trans_le hτ₁
  have ha_sum : a₀ + a₁ = m := by
    calc a₀ + a₁ = (v₀ + v₁) * ((m : ℝ) / 2) := by dsimp only [a₀, a₁]; ring
      _ = 2 * ((m : ℝ) / 2) := by rw [hv_sum]
      _ = m := by ring
  have hm_v : v₀ * (m : ℝ) + v₁ * (m : ℝ) = 2 * m := by
    calc v₀ * (m : ℝ) + v₁ * (m : ℝ) = (v₀ + v₁) * m := by ring
      _ = 2 * m := by rw [hv_sum]
  have hf_tau1 : f τ₁ = ((m : ℝ) + τ₁ - τ₀) / τ₁ := by
    dsimp only [f]
    rw [wangWu_piece_eq_of_tau_le hτ₀ hτ₁_pos hτ₀₁, wangWu_piece_eq_of_tau_le hτ₁ hτ₁_pos le_rfl]
    field_simp [hτ₁_pos.ne']
    linarith [hm_v]
  have htarget_le2 : target ≤ 2 := by
    have hf_le2 : f τ₁ ≤ 2 := by
      dsimp only [f]
      linarith [min_le_left (1 : ℝ) (max (a₀ / τ₁) (1 - (τ₀ - a₀) / τ₁)),
        min_le_left (1 : ℝ) (max (a₁ / τ₁) (1 - (τ₁ - a₁) / τ₁))]
    exact (min_le_right _ _).trans (hf_tau1 ▸ hf_le2)
  have hcond₁ : ((m : ℝ) - τ₀) / τ₁ ≤ (min v₀ v₁ * m) / (τ₀ * 2) :=
    hcond.trans (min_le_left _ _)
  have hcond₂ : ((m : ℝ) - τ₀) / τ₁ ≤ min v₀ v₁ / max v₀ v₁ :=
    hcond.trans (min_le_right _ _)
  have hform : ((m : ℝ) + τ₁ - τ₀) / τ₁ = 1 + ((m : ℝ) - τ₀) / τ₁ := by
    field_simp [hτ₁_pos.ne']; ring
  have hfa₀ : target ≤ f a₀ := by
    by_cases h01 : a₀ ≤ a₁
    · dsimp only [f]
      rw [wangWu_piece_eq_of_le_a ha₀_pos le_rfl, wangWu_piece_eq_of_le_a ha₀_pos h01]
      linarith
    · push Not at h01
      have hminv : min v₀ v₁ = v₁ := min_eq_right (by
        by_contra! hlt
        have : a₀ ≤ a₁ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
        linarith)
      have hmaxv : max v₀ v₁ = v₀ := max_eq_left (by
        by_contra! hlt
        have : a₀ ≤ a₁ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
        linarith)
      have ha_rat : min v₀ v₁ / max v₀ v₁ = a₁ / a₀ := by
        rw [hminv, hmaxv]; dsimp only [a₀, a₁]; field_simp [hm0.ne']
      dsimp only [f]
      rw [wangWu_piece_eq_of_le_a ha₀_pos le_rfl,
        wangWu_piece_eq_of_a_le_le_tau ha₀_pos h01.le (hτ₀.trans hτ₀₁)]
      rw [ha_rat] at hcond₂
      calc target ≤ ((m : ℝ) + τ₁ - τ₀) / τ₁ := min_le_right _ _
        _ = 1 + ((m : ℝ) - τ₀) / τ₁ := hform
        _ ≤ 1 + a₁ / a₀ := by linarith
  have hfa₁ : target ≤ f a₁ := by
    by_cases h10 : a₁ ≤ a₀
    · dsimp only [f]
      rw [wangWu_piece_eq_of_le_a ha₁_pos h10, wangWu_piece_eq_of_le_a ha₁_pos le_rfl]
      linarith
    · push Not at h10
      by_cases ha₁τ₀ : a₁ ≤ τ₀
      · have hminv : min v₀ v₁ = v₀ := min_eq_left (by
          by_contra! hlt
          have : a₁ ≤ a₀ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
          linarith)
        have hmaxv : max v₀ v₁ = v₁ := max_eq_right (by
          by_contra! hlt
          have : a₁ ≤ a₀ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
          linarith)
        have ha_rat : min v₀ v₁ / max v₀ v₁ = a₀ / a₁ := by
          rw [hminv, hmaxv]; dsimp only [a₀, a₁]; field_simp [hm0.ne']
        dsimp only [f]
        rw [wangWu_piece_eq_of_a_le_le_tau ha₁_pos h10.le ha₁τ₀,
          wangWu_piece_eq_of_le_a ha₁_pos le_rfl]
        rw [ha_rat] at hcond₂
        calc target ≤ ((m : ℝ) + τ₁ - τ₀) / τ₁ := min_le_right _ _
          _ = 1 + ((m : ℝ) - τ₀) / τ₁ := hform
          _ ≤ a₀ / a₁ + 1 := by linarith
      · push Not at ha₁τ₀
        dsimp only [f]
        rw [wangWu_piece_eq_of_tau_le hτ₀ ha₁_pos ha₁τ₀.le,
          wangWu_piece_eq_of_le_a ha₁_pos le_rfl]
        have hmτ_pos : 0 < (m : ℝ) - τ₀ := by linarith
        have hdiv_le : ((m : ℝ) - τ₀) / τ₁ ≤ ((m : ℝ) - τ₀) / a₁ :=
          div_le_div_of_nonneg_left hmτ_pos.le ha₁_pos hτ₁
        have heq_f : 1 - (τ₀ - a₀) / a₁ + 1 = 1 + ((m : ℝ) - τ₀) / a₁ := by
          field_simp [ha₁_pos.ne']; linarith
        calc target ≤ ((m : ℝ) + τ₁ - τ₀) / τ₁ := min_le_right _ _
          _ = 1 + ((m : ℝ) - τ₀) / τ₁ := hform
          _ ≤ 1 + ((m : ℝ) - τ₀) / a₁ := by linarith
          _ = 1 - (τ₀ - a₀) / a₁ + 1 := heq_f.symm
  have hfτ₀ : target ≤ f τ₀ ∧ (f τ₀ = target ∨ f τ₁ = target) := by
    by_cases hτ₀a₁ : τ₀ ≤ a₁
    · have ha₀a₁ : a₀ ≤ a₁ := hτ₀.trans hτ₀a₁
      have hminv : min v₀ v₁ = v₀ := min_eq_left (by
        by_contra! hlt
        have : a₁ < a₀ := mul_lt_mul_of_pos_right hlt (by positivity)
        linarith)
      have ha_rat : (min v₀ v₁ * m) / (τ₀ * 2) = a₀ / τ₀ := by
        rw [hminv]; dsimp only [a₀]; ring
      have hf0_eq : f τ₀ = a₀ / τ₀ + 1 := by
        dsimp only [f]
        rw [wangWu_piece_eq_of_a_le_le_tau hτ₀_pos hτ₀ le_rfl,
          wangWu_piece_eq_of_le_a hτ₀_pos hτ₀a₁]
      rw [ha_rat] at hcond₁
      have hge : target ≤ f τ₀ := by
        rw [hf0_eq]
        calc target ≤ ((m : ℝ) + τ₁ - τ₀) / τ₁ := min_le_right _ _
          _ = 1 + ((m : ℝ) - τ₀) / τ₁ := hform
          _ ≤ a₀ / τ₀ + 1 := by linarith
      have hmτ_pos : 0 < (m : ℝ) - τ₀ := by linarith
      have hle_m : ((m : ℝ) + τ₁ - τ₀) / τ₁ ≤ (m : ℝ) / τ₀ := by
        rw [hform, show (m : ℝ) / τ₀ = 1 + ((m : ℝ) - τ₀) / τ₀ by field_simp [hτ₀_pos.ne']; ring]
        linarith [div_le_div_of_nonneg_left hmτ_pos.le hτ₀_pos hτ₀₁]
      refine ⟨hge, Or.inr ?_⟩
      rw [hf_tau1]
      exact (min_eq_right hle_m).symm
    · push Not at hτ₀a₁
      have hf0_eq : f τ₀ = (m : ℝ) / τ₀ := by
        dsimp only [f]
        rw [wangWu_piece_eq_of_a_le_le_tau hτ₀_pos hτ₀ le_rfl,
          wangWu_piece_eq_of_a_le_le_tau hτ₀_pos hτ₀a₁.le hτ₀₁]
        rw [← add_div, ha_sum]
      refine ⟨hf0_eq ▸ min_le_left _ _, ?_⟩
      rcases le_total ((m : ℝ) / τ₀) (((m : ℝ) + τ₁ - τ₀) / τ₁) with hle | hle
      · exact Or.inl (hf0_eq.trans (min_eq_left hle).symm)
      · exact Or.inr (hf_tau1.trans (min_eq_right hle).symm)
  exact ⟨⟨hfa₀, hfa₁, hfτ₀.1, hf_tau1 ▸ min_le_right _ _⟩, hfτ₀.2⟩

/-- Explicit `n = 2` evaluation of `wangWuDim` under the weighted threshold condition
`\eqref{annoying condition}`: regardless of whether `min τ₀ τ₁ ≤ m` or `min τ₀ τ₁ > m`,
`wangWuDim a t = min (m / min τ₀ τ₁) ((m + max τ₀ τ₁ - min τ₀ τ₁) / max τ₀ τ₁) =
weightedJarnikDim (τ / m)`. -/
theorem wangWuDim_finTwo_eq_min {m : ℕ} (hm : 1 ≤ m) {v τ : Fin 2 → ℝ} (hv : IsWeightVec v)
    (hτ : ∀ i : Fin 2, v i * ((m : ℝ) / 2) ≤ τ i)
    (hcond :
      (m - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        min ((min (v 0) (v 1) * m) / (min (τ 0) (τ 1) * 2))
          (min (v 0) (v 1) / max (v 0) (v 1))) :
    let a : Fin 2 → ℝ := fun i ↦ v i * ((m : ℝ) / 2)
    let t : Fin 2 → ℝ := fun i ↦ τ i - a i
    wangWuDim a t =
        min ((m : ℝ) / min (τ 0) (τ 1))
          (((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1)) ∧
      wangWuDim a t = weightedJarnikDim (fun i ↦ τ i / m) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a : Fin 2 → ℝ := fun i ↦ v i * ((m : ℝ) / 2)
  let t : Fin 2 → ℝ := fun i ↦ τ i - a i
  have ha_pos : ∀ i : Fin 2, 0 < a i := fun i ↦ mul_pos (hv.pos i) (by positivity)
  have ht_nn : ∀ i : Fin 2, 0 ≤ t i := fun i ↦ sub_nonneg.mpr (hτ i)
  have hτ_pos : ∀ i : Fin 2, 0 < τ i := fun i ↦ (ha_pos i).trans_le (hτ i)
  let target : ℝ :=
    min ((m : ℝ) / min (τ 0) (τ 1))
      (((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1))
  have hjarnik : weightedJarnikDim (fun i ↦ τ i / m) = target := by
    rw [weightedJarnikDim_div_eq (by decide) hm τ, finTwo_univ_inf']
    rcases lt_trichotomy (τ 0) (τ 1) with h01 | h01 | h10
    · have h0 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 0) = ∅ := by
        ext i; fin_cases i <;> simp [h01.not_gt]
      have h1 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 1) = {0} := by
        ext i; fin_cases i <;> simp [h01]
      simp [h0, h1, target, min_eq_left h01.le, max_eq_right h01.le, add_sub_assoc]
    · have h0 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 0) = ∅ := by
        ext i; fin_cases i <;> simp [h01]
      have h1 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 1) = ∅ := by
        ext i; fin_cases i <;> simp [h01]
      simp [h1, target, h01]
    · have h0 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 0) = {1} := by
        ext i; fin_cases i <;> simp [h10]
      have h1 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 1) = ∅ := by
        ext i; fin_cases i <;> simp [h10.not_gt]
      simp [h0, h1, target, min_eq_right h10.le, max_eq_left h10.le, min_comm, add_sub_assoc]
  have hv_sum : v 0 + v 1 = 2 := by simpa [Fin.sum_univ_two] using hv.sum_eq
  have hcand_prop :
      (∀ i : Fin 2, target ≤ wangWuCandidate a t (a i) ∧
        target ≤ wangWuCandidate a t (τ i)) ∧
      (wangWuCandidate a t (τ 0) = target ∨ wangWuCandidate a t (τ 1) = target) := by
    rcases le_total (τ 0) (τ 1) with h01 | h10
    · have hcond' :
          ((m : ℝ) - τ 0) / τ 1 ≤
            min ((min (v 0) (v 1) * m) / (τ 0 * 2)) (min (v 0) (v 1) / max (v 0) (v 1)) := by
        simpa [min_eq_left h01, max_eq_right h01] using hcond
      have hord := wangWu_finTwo_ordered hm (hv.pos 0) (hv.pos 1) hv_sum (hτ 0) (hτ 1) h01 hcond'
      have hcand_eq (A : ℝ) (hA : 0 < A) :
          wangWuCandidate a t A =
            min 1 (max (a 0 / A) (1 - (τ 0 - a 0) / A)) +
              min 1 (max (a 1 / A) (1 - (τ 1 - a 1) / A)) := by
        rw [wangWuCandidate_eq_sum_min_max hA ht_nn, Fin.sum_univ_two]
      simp_rw [hcand_eq _ (ha_pos _), hcand_eq _ (hτ_pos _)]
      have htarget_eq : min ((m : ℝ) / τ 0) (((m : ℝ) + τ 1 - τ 0) / τ 1) = target := by
        simp [target, min_eq_left h01, max_eq_right h01]
      rw [htarget_eq] at hord
      refine ⟨fun i ↦ ?_, hord.2⟩
      fin_cases i
      · exact ⟨hord.1.1, hord.1.2.2.1⟩
      · exact ⟨hord.1.2.1, hord.1.2.2.2⟩
    · have hcond' :
          ((m : ℝ) - τ 1) / τ 0 ≤
            min ((min (v 1) (v 0) * m) / (τ 1 * 2)) (min (v 1) (v 0) / max (v 1) (v 0)) := by
        simpa [min_eq_right h10, max_eq_left h10, min_comm, max_comm] using hcond
      have hord := wangWu_finTwo_ordered hm (hv.pos 1) (hv.pos 0)
        (by linarith) (hτ 1) (hτ 0) h10 hcond'
      have hcand_eq (A : ℝ) (hA : 0 < A) :
          wangWuCandidate a t A =
            min 1 (max (a 1 / A) (1 - (τ 1 - a 1) / A)) +
              min 1 (max (a 0 / A) (1 - (τ 0 - a 0) / A)) := by
        rw [wangWuCandidate_eq_sum_min_max hA ht_nn, Fin.sum_univ_two, add_comm]
      simp_rw [hcand_eq _ (ha_pos _), hcand_eq _ (hτ_pos _)]
      have htarget_eq : min ((m : ℝ) / τ 1) (((m : ℝ) + τ 0 - τ 1) / τ 0) = target := by
        simp [target, min_eq_right h10, max_eq_left h10]
      rw [htarget_eq] at hord
      refine ⟨fun i ↦ ?_, hord.2.symm⟩
      fin_cases i
      · exact ⟨hord.1.2.1, hord.1.2.2.2⟩
      · exact ⟨hord.1.1, hord.1.2.2.1⟩
  have hw_eq : wangWuDim a t = target := by
    refine le_antisymm ?_ ?_
    · rcases hcand_prop.2 with h0 | h1
      · exact (wangWuDim_le_candidate ha_pos ht_nn (hτ_pos 0)).trans_eq h0
      · exact (wangWuDim_le_candidate ha_pos ht_nn (hτ_pos 1)).trans_eq h1
    · simp only [wangWuDim_def, Nat.reduceEqDiff, ↓reduceDIte, Finset.le_inf'_iff]
      intro A hA
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
      · exact (hcand_prop.1 i).1
      · have heq : a i + t i = τ i := by dsimp only [a, t]; ring
        rw [heq]
        exact (hcand_prop.1 i).2
  exact ⟨hw_eq, hw_eq.trans hjarnik.symm⟩

/-- **Theorem 3 (`\ref{dim result 2}`, sharp form)**: for `n = 2`, `1 ≤ m`, weight vectors `v`,
`α`, any `(v, α)`-badly approximable matrix `A`, exponents `τ_i ≥ v_i m / 2`, and
`\eqref{annoying condition}`,
`dimH W_A(r ↦ r^{-τ_i}) = min (m / min τ₀ τ₁) ((m + max τ₀ τ₁ - min τ₀ τ₁) / max τ₀ τ₁)`. -/
theorem dimH_twistedApproxSet_finTwo_repaired {m : ℕ} (hm : 1 ≤ m)
    {v : Fin 2 → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin 2) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin 2 → ℝ} (hτ : ∀ i : Fin 2, v i * ((m : ℝ) / 2) ≤ τ i)
    (hcond :
      (m - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        min ((min (v 0) (v 1) * m) / (min (τ 0) (τ 1) * 2))
          (min (v 0) (v 1) / max (v 0) (v 1))) :
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) =
      ENNReal.ofReal (min ((m : ℝ) / min (τ 0) (τ 1))
        (((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1))) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : ∀ i : Fin 2, 0 < τ i := fun i ↦
    (mul_pos (hv.pos i) (by positivity)).trans_le (hτ i)
  have ⟨hw_eq, hj_eq⟩ := wangWuDim_finTwo_eq_min hm hv hτ hcond
  have hj_target :
      weightedJarnikDim (fun i ↦ τ i / m) =
        min ((m : ℝ) / min (τ 0) (τ 1))
          (((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1)) :=
    hj_eq.symm.trans hw_eq
  refine le_antisymm ?_ ?_
  · rw [← hj_target]
    exact dimH_twistedApproxSet_rpow_le (by decide) hm hα A hτ_pos
  · rw [← hw_eq]
    simpa [Nat.cast_ofNat] using le_dimH_twistedApproxSet_rpow (by decide) hm hv hα hbad hτ

/-- **Theorem 3 (`\ref{dim result 2}`, original conclusion under `min τ₀ τ₁ ≤ m`)**: under the
hypotheses of `dimH_twistedApproxSet_finTwo_repaired` together with `min (τ 0) (τ 1) ≤ m`,
`dimH W_A(r ↦ r^{-τ_i}) = (m + max τ₀ τ₁ - min τ₀ τ₁) / max τ₀ τ₁`. -/
theorem dimH_twistedApproxSet_finTwo_eq_of_min_le {m : ℕ} (hm : 1 ≤ m)
    {v : Fin 2 → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin 2) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {τ : Fin 2 → ℝ} (hτ : ∀ i : Fin 2, v i * ((m : ℝ) / 2) ≤ τ i)
    (hcond :
      (m - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        min ((min (v 0) (v 1) * m) / (min (τ 0) (τ 1) * 2))
          (min (v 0) (v 1) / max (v 0) (v 1)))
    (hmin_le : min (τ 0) (τ 1) ≤ m) :
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) =
      ENNReal.ofReal (((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : ∀ i : Fin 2, 0 < τ i := fun i ↦
    (mul_pos (hv.pos i) (by positivity)).trans_le (hτ i)
  have hmin_pos : 0 < min (τ 0) (τ 1) := lt_min (hτ_pos 0) (hτ_pos 1)
  have hmax_pos : 0 < max (τ 0) (τ 1) := hmin_pos.trans_le min_le_max
  have hle :
      ((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        (m : ℝ) / min (τ 0) (τ 1) := by
    have h1 : ((m : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) =
        1 + ((m : ℝ) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) := by
      field_simp [hmax_pos.ne']; ring
    have h2 : (m : ℝ) / min (τ 0) (τ 1) =
        1 + ((m : ℝ) - min (τ 0) (τ 1)) / min (τ 0) (τ 1) := by
      field_simp [hmin_pos.ne']; ring
    rw [h1, h2]
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hmin_le) hmin_pos min_le_max]
  rw [dimH_twistedApproxSet_finTwo_repaired hm hv hα hbad hτ hcond, min_eq_right hle]

/-- **Remark verification (`main.tex:443`)**: whenever `m ≤ min (τ 0) (τ 1)`, the side condition
`\eqref{annoying condition}` holds automatically. -/
theorem annoying_condition_of_min_ge {m : ℕ} (hm : 1 ≤ m) {v τ : Fin 2 → ℝ} (hv : IsWeightVec v)
    (hτ : ∀ i : Fin 2, v i * ((m : ℝ) / 2) ≤ τ i) (hmin_ge : (m : ℝ) ≤ min (τ 0) (τ 1)) :
    ((m : ℝ) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
      min ((min (v 0) (v 1) * m) / (min (τ 0) (τ 1) * 2))
        (min (v 0) (v 1) / max (v 0) (v 1)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : ∀ i : Fin 2, 0 < τ i := fun i ↦
    (mul_pos (hv.pos i) (by positivity)).trans_le (hτ i)
  have hmin_pos : 0 < min (τ 0) (τ 1) := lt_min (hτ_pos 0) (hτ_pos 1)
  have hmax_pos : 0 < max (τ 0) (τ 1) := hmin_pos.trans_le min_le_max
  have hmin_v_pos : 0 < min (v 0) (v 1) := lt_min (hv.pos 0) (hv.pos 1)
  have hmax_v_pos : 0 < max (v 0) (v 1) := hmin_v_pos.trans_le min_le_max
  have hlhs : ((m : ℝ) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmin_ge) hmax_pos.le
  have hrhs : 0 ≤ min ((min (v 0) (v 1) * m) / (min (τ 0) (τ 1) * 2))
      (min (v 0) (v 1) / max (v 0) (v 1)) :=
    le_min (by positivity) (div_nonneg hmin_v_pos.le hmax_v_pos.le)
  exact hlhs.trans hrhs

/-- **Erratum counterexample for Theorem 3 (`\ref{dim result 2}`)**: with `n = m = 2`,
`v = α = ![3 / 4, 5 / 4]`, `A = diag(√2, √2)`, and `τ = ![3, 4]`, every standing assumption,
theorem hypothesis `τ_i ≥ v_i m / 2`, `\eqref{annoying condition}`, and the remark threshold
`min τ₀ τ₁ ≥ m` are satisfied, yet
`dimH W_A(r ↦ r^{-τ_i}) = 2 / 3 ≠ 3 / 4 = (m + max τ₀ τ₁ - min τ₀ τ₁) / max τ₀ τ₁`. -/
theorem dim_result_2_counterexample :
    let v : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    let α : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ : Fin 2 ↦ √2)
    let τ : Fin 2 → ℝ := ![3, 4]
    IsWeightVec v ∧ IsWeightVec α ∧ IsWeightedBadlyApproximable v α A ∧
      (∀ i : Fin 2, v i * ((2 : ℝ) / 2) ≤ τ i) ∧
      ((2 : ℝ) ≤ min (τ 0) (τ 1)) ∧
      ((2 : ℝ) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        min ((min (v 0) (v 1) * 2) / (min (τ 0) (τ 1) * 2))
          (min (v 0) (v 1) / max (v 0) (v 1)) ∧
      dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ENNReal.ofReal (2 / 3) ∧
      dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) ≠
        ENNReal.ofReal (((2 : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1)) := by
  intro v α A τ
  have hw : IsWeightVec v := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [v], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [v]
  have hbad : IsWeightedBadlyApproximable v α A :=
    isWeightedBadlyApproximable_sqrt_two_diag_of_eq hw
  have hτ : ∀ i : Fin 2, v i * ((2 : ℝ) / 2) ≤ τ i := fun i ↦ by
    fin_cases i <;> norm_num [v, τ]
  have hmin_ge : (2 : ℝ) ≤ min (τ 0) (τ 1) := by norm_num [τ]
  have hcond := annoying_condition_of_min_ge (m := 2) (by decide) hw hτ hmin_ge
  have hdim := dimH_twistedApproxSet_finTwo_repaired (m := 2) (by decide) hw hw hbad hτ hcond
  have hdim_eq : dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ENNReal.ofReal (2 / 3) := by
    rw [hdim]
    congr 1
    norm_num [τ]
  have hclaim_eq :
      ((2 : ℝ) + max (τ 0) (τ 1) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) = 3 / 4 := by
    norm_num [τ]
  have hne : ENNReal.ofReal (2 / 3 : ℝ) ≠ ENNReal.ofReal (3 / 4 : ℝ) := by
    intro h
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
    norm_num at hreal
  exact ⟨hw, hw, hbad, hτ, hmin_ge, hcond, hdim_eq, by rw [hdim_eq, hclaim_eq]; exact hne⟩

end TheoremThree

/-! ### Concrete Non-Vacuity Witnesses for Theorems 2 and 3 -/

section Witnesses

/-- Positive non-vacuity witness for Theorem 2 (`n = m = 2`, `v = α = ![1, 1]`,
`A = diag(√2, √2)`, `τ = ![2, 4]`): `dimH W_A(r ↦ r^{-τ_i}) = 1` and every open ball
`B ⊆ [0, 1]^2` satisfies `μH[1] (B ∩ W_A(r ↦ r^{-τ_i})) = ⊤`. -/
theorem dimH_twistedApproxSet_sqrt_two_diag_unweighted_witness :
    let α : Fin 2 → ℝ := ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ : Fin 2 ↦ √2)
    let τ : Fin 2 → ℝ := ![2, 4]
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ENNReal.ofReal 1 ∧
      ∀ (x₀ : Fin 2 → ℝ) {r₀ : ℝ}, 0 < r₀ →
        Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin 2 → ℝ) 1 →
        μH[1] (Metric.ball x₀ r₀ ∩ twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ⊤ := by
  intro α A τ
  have h11 : IsWeightVec α := ⟨fun i ↦ by fin_cases i <;> norm_num [α],
    by rw [Fin.sum_univ_two]; norm_num [α]⟩
  have hbad : IsWeightedBadlyApproximable (fun _ : Fin 2 ↦ (1 : ℝ)) α A :=
    isWeightedBadlyApproximable_sqrt_two_diag_finTwo
  have hτ : ∀ i : Fin 2, ((2 : ℕ) : ℝ) / (2 : ℕ) < τ i := fun i ↦ by
    fin_cases i <;> norm_num [τ]
  have hthm := dimH_twistedApproxSet_unweighted_eq (n := 2) (m := 2) (by decide) (by decide)
    h11 hbad hτ
  dsimp only at hthm
  push_cast at hthm
  have hs_eq :
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦
        ((2 : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ j), (τ j - τ i)) / τ j) =
        1 := by
    rw [finTwo_univ_inf']
    have h0 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 0) = ∅ := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty] <;>
        norm_num [τ]
    have h1 : Finset.univ.filter (fun i : Fin 2 ↦ τ i < τ 1) = {0} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] <;>
        norm_num [τ]
    simp only [h0, h1, Finset.sum_empty, Finset.sum_singleton]
    norm_num [τ]
  rw [hs_eq] at hthm
  exact hthm

/-- Positive non-vacuity witness for Theorem 3 (`n = m = 2`, `v = α = ![3 / 4, 5 / 4]`,
`A = diag(√2, √2)`, `τ = ![3 / 2, 3]`, where `min τ₀ τ₁ = 3 / 2 ≤ 2`):
`dimH W_A(r ↦ r^{-τ_i}) = ENNReal.ofReal (7 / 6)`. -/
theorem dimH_twistedApproxSet_sqrt_two_diag_weighted_witness :
    let α : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ : Fin 2 ↦ √2)
    let τ : Fin 2 → ℝ := ![3 / 2, 3]
    dimH (twistedApproxSet A α (fun i r ↦ r ^ (-τ i))) = ENNReal.ofReal (7 / 6) := by
  intro α A τ
  have hw : IsWeightVec α := ⟨fun i ↦ by fin_cases i <;> norm_num [α],
    by rw [Fin.sum_univ_two]; norm_num [α]⟩
  have hbad : IsWeightedBadlyApproximable α α A :=
    isWeightedBadlyApproximable_sqrt_two_diag_of_eq hw
  have hτ : ∀ i : Fin 2, α i * ((2 : ℝ) / 2) ≤ τ i := fun i ↦ by
    fin_cases i <;> norm_num [α, τ]
  have hcond :
      ((2 : ℝ) - min (τ 0) (τ 1)) / max (τ 0) (τ 1) ≤
        min ((min (α 0) (α 1) * 2) / (min (τ 0) (τ 1) * 2))
          (min (α 0) (α 1) / max (α 0) (α 1)) := by
    norm_num [α, τ]
  have hmin_le : min (τ 0) (τ 1) ≤ 2 := by norm_num [τ]
  rw [dimH_twistedApproxSet_finTwo_eq_of_min_le (m := 2) (by decide) hw hw hbad hτ hcond hmin_le]
  congr 1
  norm_num [τ]

end Witnesses

end Papers.arxiv_2307_13210
