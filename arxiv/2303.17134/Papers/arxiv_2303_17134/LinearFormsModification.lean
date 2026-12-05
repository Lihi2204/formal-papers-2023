module

public import Papers.arxiv_2303_17134.LinearFormsSetup

import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence Half, Target-Radius Modification, and Water-Filling for Linear Forms

This module formalizes the Borel–Cantelli convergence half of the weighted linear-forms measure
theorem, the target-radius modification lemma, and the capped water-filling vector construction
from Dmitry Kleinbock and Baowei Wang, *Measure theoretic laws for limsup sets defined by
rectangles* (`arXiv:2303.17134`).

## Main declarations

- Convergence half of the weighted linear-forms theorem:
  `Papers.arxiv_2303_17134.card_intBox_le`,
  `Papers.arxiv_2303_17134.volume_linearFormsLimsupSet_eq_zero`.
- Section 6 target-radius modification lemma:
  `Papers.arxiv_2303_17134.tendsto_phi_atTop_of_geom_growth`,
  `Papers.arxiv_2303_17134.finite_uq_le`,
  `Papers.arxiv_2303_17134.exists_modified_phi_linearForms`.
- Capped water-filling vector for Minkowski linear-forms radii:
  `Papers.arxiv_2303_17134.waterFillVec`, `Papers.arxiv_2303_17134.waterFillVec_def`,
  `Papers.arxiv_2303_17134.waterFillVec_spec`.
- Integer-vector norm sum bounds:
  `Papers.arxiv_2303_17134.intVecNorm_eq_sup_natAbs`,
  `Papers.arxiv_2303_17134.add_pow_le_two_mul_pow_add`,
  `Papers.arxiv_2303_17134.sum_inv_intVecNorm_pow_le`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 2.2 / Section 6, Theorem  convergence half:
    `volume_linearFormsLimsupSet_eq_zero`.
  - Section 6, Lemma  (lines 1049–1153): `exists_modified_phi_linearForms`.
  - Section 6, Lemma  (water-filling auxiliary radii): `waterFillVec`,
    `waterFillVec_spec`.

## Formalization Notes

- In Sections 5 and 6 (`\eqref{f7}`, `\eqref{f10}`, and line 1227), the uncapped auxiliary radius
  $\widetilde{\rho}_i(u) = \varphi_i(u) (\prod_j \varphi_j(u) \prod_k \Phi_k(u))^{-1/d}$ can
  exceed `1` when $d \ge 2$ and the coordinate target functions decay at different rates, violating
  the hypothesis $\widetilde{\rho}_i(u) \le 1$ needed to ensure $\mathbf{q} \ne 0$ in Minkowski's
  linear forms theorem and breaking rectangular ubiquity. Replacing this formula by a capped
  water-filling radius $\widetilde{\rho}_i(u) = \min(s^*(u) \varphi_i(u), 1)$ (`waterFillVec`) with
  $\prod_i \widetilde{\rho}_i(u) = (\prod_k \Phi_k(u))^{-1}$ restores $\widetilde{\rho}_i \le 1$
  and rectangular ubiquity.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 4: Convergence Half of the Weighted Linear-Forms Theorem -/

section ConvergenceLinearForms

/-- Upper bound `3^h ∏_k Q_k` on the cardinality of `∏_k [-Q_k, Q_k]` (`Q_k ≥ 1`). -/
theorem card_intBox_le {h : ℕ} (Q : Fin h → ℕ) (hQ : ∀ k, 1 ≤ Q k) :
    ((Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Q k : ℤ)) (Q k)).card : ℝ) ≤
      (3 : ℝ) ^ h * ∏ k : Fin h, (Q k : ℝ) := by
  have h1 : (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Q k : ℤ)) (Q k)).card ≤
      ∏ k : Fin h, (3 * Q k) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_le_prod fun k _ ↦ ?_
    have hk := hQ k; rw [Int.card_Icc]; omega
  refine (Nat.cast_le.mpr h1).trans_eq ?_
  rw [Nat.cast_prod, Finset.prod_congr rfl fun k _ ↦ Nat.cast_mul 3 (Q k),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_cast

private lemma volume_unitCube_linearFormEvent_le {d h : ℕ} (hh : 1 ≤ h)
    {q : Fin h → ℤ} (hq : q ≠ 0) {δ : Fin d → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    volume {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
      ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < δ i} ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i : Fin d, δ i) := by
  have heq : {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
      ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < δ i} =
      Set.univ.pi fun i : Fin d ↦
        {a ∈ Set.Icc (0 : Fin h → ℝ) 1 | distToInt (∑ k, a k * (q k : ℝ)) < δ i} := by
    ext A; simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq, volume_pi_pi]
  calc (∏ i : Fin d, volume {a ∈ Set.Icc (0 : Fin h → ℝ) 1 |
        distToInt (∑ k, a k * (q k : ℝ)) < δ i})
      ≤ ∏ i : Fin d, ENNReal.ofReal (2 * δ i) :=
        Finset.prod_le_prod fun i _ ↦ volume_unitCube_inter_distToInt_dot_le hh hq (hδ i)
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i : Fin d, δ i) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (hδ i),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Convergence part of the weighted linear-forms measure theorem: when the `M`-adic growth ratio
of `Φ` is bounded above by `c₂ > 1` and `∑_{q ≥ 1} q⁻¹ (∏_i φ_i(q)) (∏_k Φ_k(q)) < ∞`, the
linear-forms limsup set `W(φ, Φ)` has Lebesgue volume `0`. -/
theorem volume_linearFormsLimsupSet_eq_zero {d h : ℕ} (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    (hΦ_reg : ∃ M : ℕ, 1 < M ∧ ∃ c₂ : ℝ, 1 < c₂ ∧
      ∀ᶠ n in atTop, ∀ k, (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ))
    (hsumm : Summable fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) :
    volume (linearFormsLimsupSet φ Φ) = 0 := by
  classical
  obtain ⟨M, hM, c₂, hc₂, hreg_ev⟩ := hΦ_reg
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hreg_ev
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂
  let S_box (n : ℕ) : Finset (Fin h → ℤ) :=
    (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Φ k (M ^ (n + 1)) : ℤ))
      (Φ k (M ^ (n + 1)))).filter (· ≠ 0)
  let E (n : ℕ) : Set (Fin d → Fin h → ℝ) :=
    ⋃ q ∈ S_box n, {A ∈ Set.Icc 0 1 | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i (M ^ n)}
  have hsub : linearFormsLimsupSet φ Φ ⊆ Filter.limsup E atTop := by
    intro A ⟨hA_icc, hinf⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    obtain ⟨u, huM, hu1, q, hq0, hdist, hbound⟩ := nat_set_infinite_iff.mp hinf (M ^ N)
    let n : ℕ := Nat.log M u
    have hMn_le : M ^ n ≤ u := Nat.pow_log_le_self M (by omega)
    have hu_lt : u < M ^ (n + 1) := Nat.lt_pow_succ_log_self (by omega) u
    have hNn : N ≤ n := Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hM).mp (huM.trans_lt hu_lt))
    refine ⟨n, hNn, Set.mem_biUnion ?_ ⟨hA_icc, fun i ↦ (hdist i).trans_le (hφ_anti i hMn_le)⟩⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr
      (abs_le.mp ?_), hq0⟩
    have hk : (q k).natAbs ≤ Φ k (M ^ (n + 1)) :=
      (hbound k).trans (hΦ_mono k hu1 (Nat.one_le_pow _ _ (by omega)) hu_lt.le)
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hk
  let b (n : ℕ) : ℝ :=
    (3 : ℝ) ^ h * (2 : ℝ) ^ d * (∏ i, φ i (M ^ n)) * (∏ k, (Φ k (M ^ (n + 1)) : ℝ))
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)) (by positivity)
  have hvol_E : ∀ n, volume (E n) ≤ ENNReal.ofReal (b n) := fun n ↦ by
    calc volume (E n)
        ≤ ∑ q ∈ S_box n, volume {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
            ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i (M ^ n)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ S_box n, ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i, φ i (M ^ n)) :=
          Finset.sum_le_sum fun q hq ↦ volume_unitCube_linearFormEvent_le hh
            (Finset.mem_filter.mp hq).2 (fun i ↦ (hφ_pos i _).le)
      _ ≤ ENNReal.ofReal (b n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : ((S_box n).card : ℝ) ≤ (3 : ℝ) ^ h * ∏ k, (Φ k (M ^ (n + 1)) : ℝ) :=
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
              (card_intBox_le _ fun k ↦ hΦ_pos k _ (Nat.one_le_pow _ _ (by omega)))
          dsimp only [b]
          calc ((S_box n).card : ℝ) * ((2 : ℝ) ^ d * ∏ i, φ i (M ^ n))
              ≤ ((3 : ℝ) ^ h * ∏ k, (Φ k (M ^ (n + 1)) : ℝ)) *
                  ((2 : ℝ) ^ d * ∏ i, φ i (M ^ n)) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity)
                  (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le))
            _ = _ := by ring
  let g (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (m + 1)) * (∏ k, (Φ k (m + 1) : ℝ))
  have hg_nn : ∀ m, 0 ≤ g m := fun m ↦ mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)) (by positivity)
  have hstep_b : ∀ t ≥ n₀, b (t + 1) ≤ (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ (2 * h) * (M : ℝ) *
      ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m := fun t ht ↦ by
    have hΦ_2 : (∏ k, (Φ k (M ^ (t + 2)) : ℝ)) ≤ c₂ ^ h * ∏ k, (Φ k (M ^ (t + 1)) : ℝ) := by
      calc (∏ k, (Φ k (M ^ (t + 2)) : ℝ))
          ≤ ∏ k : Fin h, (c₂ * (Φ k (M ^ (t + 1)) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun k _ ↦ hn₀ (t + 1) (by omega) k)
        _ = c₂ ^ h * ∏ k, (Φ k (M ^ (t + 1)) : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hterm_le : ∀ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1),
        ((M ^ (t + 1) : ℕ) : ℝ)⁻¹ * (∏ i, φ i (M ^ (t + 1))) * (∏ k, (Φ k (M ^ (t + 1)) : ℝ)) ≤
          c₂ ^ h * g m := fun m hm ↦ by
      have hm_lo : M ^ t ≤ m + 1 := by
        have := (Finset.mem_Ico.mp hm).1; have := Nat.one_le_pow t M (by omega); omega
      have hm_hi : m + 1 ≤ M ^ (t + 1) := by
        have := (Finset.mem_Ico.mp hm).2; have := Nat.one_le_pow (t + 1) M (by omega); omega
      have hinv : ((M ^ (t + 1) : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hm_hi)
      have hφ_m : (∏ i, φ i (M ^ (t + 1))) ≤ ∏ i, φ i (m + 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hφ_pos i _).le) (fun i _ ↦ hφ_anti i hm_hi)
      have hΦ_m : (∏ k, (Φ k (M ^ (t + 1)) : ℝ)) ≤ c₂ ^ h * ∏ k, (Φ k (m + 1) : ℝ) := by
        calc (∏ k, (Φ k (M ^ (t + 1)) : ℝ))
            ≤ ∏ k : Fin h, (c₂ * (Φ k (M ^ t) : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun k _ ↦ hn₀ t ht k)
          _ ≤ ∏ k : Fin h, (c₂ * (Φ k (m + 1) : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (hΦ_mono k (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos m) hm_lo))
                hc₂_pos.le
          _ = c₂ ^ h * ∏ k, (Φ k (m + 1) : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc ((M ^ (t + 1) : ℕ) : ℝ)⁻¹ * (∏ i, φ i (M ^ (t + 1))) * (∏ k, (Φ k (M ^ (t + 1)) : ℝ))
          ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (m + 1)) * (c₂ ^ h * ∏ k, (Φ k (m + 1) : ℝ)) :=
            mul_le_mul (mul_le_mul hinv hφ_m (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)
              (by positivity)) hΦ_m (by positivity)
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le))
        _ = c₂ ^ h * g m := by dsimp only [g]; ring
    have hcard_ico : ((M ^ t : ℕ) : ℝ) ≤
        ((Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1)).card : ℝ) := by
      rw [Nat.card_Ico]; refine Nat.cast_le.mpr ?_
      have h1 := Nat.one_le_pow t M (by omega)
      have h2 : 2 * M ^ t ≤ M ^ (t + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hM
      omega
    let val_t := ((M ^ (t + 1) : ℕ) : ℝ)⁻¹ * (∏ i, φ i (M ^ (t + 1))) *
      (∏ k, (Φ k (M ^ (t + 1)) : ℝ))
    have hval_nn : 0 ≤ val_t := mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)) (by positivity)
    have hsum_ge : ((M ^ t : ℕ) : ℝ) * val_t ≤
        c₂ ^ h * ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m :=
      (mul_le_mul_of_nonneg_right hcard_ico hval_nn).trans <| by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMt_pos : (0 : ℝ) < ((M ^ t : ℕ) : ℝ) := by positivity
    have hcancel : (M : ℝ) * (((M ^ t : ℕ) : ℝ) * val_t) =
        (∏ i, φ i (M ^ (t + 1))) * (∏ k, (Φ k (M ^ (t + 1)) : ℝ)) := by
      dsimp only [val_t]; rw [pow_succ', Nat.cast_mul]; field_simp [hM_pos.ne', hMt_pos.ne']
    have hmain : (∏ i, φ i (M ^ (t + 1))) * (∏ k, (Φ k (M ^ (t + 1)) : ℝ)) ≤
        (M : ℝ) * c₂ ^ h * ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m := by
      rw [← hcancel, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_ge hM_pos.le
    have hφ_prod_nn : 0 ≤ (3 : ℝ) ^ h * (2 : ℝ) ^ d * ∏ i, φ i (M ^ (t + 1)) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)
    calc b (t + 1)
        ≤ (3 : ℝ) ^ h * (2 : ℝ) ^ d * (∏ i, φ i (M ^ (t + 1))) *
            (c₂ ^ h * ∏ k, (Φ k (M ^ (t + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦ_2 hφ_prod_nn
      _ = (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ h *
            ((∏ i, φ i (M ^ (t + 1))) * (∏ k, (Φ k (M ^ (t + 1)) : ℝ))) := by ring
      _ ≤ (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ h *
            ((M : ℝ) * c₂ ^ h * ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ (2 * h) * (M : ℝ) *
            ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m := by rw [two_mul, pow_add]; ring
  have htele : ∀ T : ℕ, ∑ t ∈ Finset.range T, ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m =
      ∑ m ∈ Finset.Ico 0 (M ^ T - 1), g m := fun T ↦ by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive g (Nat.zero_le _)
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ T)) 1)]
  have hb_summ : Summable b := by
    refine summable_of_sum_range_le hb_nn (c := (∑ n ∈ Finset.range (n₀ + 1), b n) +
      (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ (2 * h) * (M : ℝ) * (∑' m, g m)) fun N ↦ ?_
    rcases le_or_gt N (n₀ + 1) with hle | hgt
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        fun _ _ _ ↦ hb_nn _).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (tsum_nonneg hg_nn)))
    · rw [← Finset.sum_range_add_sum_Ico b hgt.le]
      refine add_le_add le_rfl ?_
      have h1 : ∑ n ∈ Finset.Ico (n₀ + 1) N, b n = ∑ t ∈ Finset.Ico n₀ (N - 1), b (t + 1) := by
        refine Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun _ hn₁ _ hn₂ h ↦ ?_)
          (fun t ht ↦ ?_) (fun n hn ↦ ?_)
        · rw [Finset.mem_Ico] at hn ⊢; omega
        · rw [Finset.mem_Ico] at hn₁ hn₂; omega
        · rw [Finset.mem_Ico] at ht
          exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Ico] at hn; congr 1; omega
      rw [h1]
      refine ((Finset.sum_le_sum fun t ht ↦ hstep_b t (Finset.mem_Ico.mp ht).1).trans ?_).trans
        (mul_le_mul_of_nonneg_left
          (htele N ▸ hsumm.sum_le_tsum _ fun m _ ↦ hg_nn m) (by positivity))
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp ht).2; omega))
        fun _ _ _ ↦ Finset.sum_nonneg fun m _ ↦ hg_nn m) (by positivity)
  have htsum_ne : (∑' n : ℕ, volume (E n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_E)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_summ]; exact ENNReal.ofReal_ne_top
  exact measure_mono_null hsub (measure_limsup_atTop_eq_zero htsum_ne)

end ConvergenceLinearForms

/-! ### Section 6 Lemma 6.1: Target Radius Modification Lemma -/

section ModificationLemma

/-- Under `M`-adic geometric lower growth with factor `c₁ > 1`, each `Φ k` tends to `∞`. -/
theorem tendsto_phi_atTop_of_geom_growth {h : ℕ} {Φ : Fin h → ℕ → ℕ}
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    {M : ℕ} (hM : 1 < M) {c₁ : ℝ} (hc₁ : 1 < c₁)
    (hΦ_low : ∀ᶠ n in atTop, ∀ k, c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ)) (k : Fin h) :
    Tendsto (Φ k) atTop atTop := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hΦ_low
  have hpow_ge : ∀ m : ℕ, c₁ ^ m ≤ (Φ k (M ^ (n₀ + m)) : ℝ) := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, Nat.add_zero]
      exact_mod_cast hΦ_pos k (M ^ n₀) (Nat.one_le_pow _ _ (by omega))
    | succ m ih =>
      calc c₁ ^ (m + 1) = c₁ * c₁ ^ m := pow_succ' c₁ m
        _ ≤ c₁ * (Φ k (M ^ (n₀ + m)) : ℝ) := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc₁.le)
        _ ≤ (Φ k (M ^ (n₀ + (m + 1))) : ℝ) := by
          rw [← Nat.add_assoc]; exact hn₀ (n₀ + m) (Nat.le_add_right n₀ m) k
  rw [Filter.tendsto_atTop_atTop]; intro B
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hc₁).eventually_ge_atTop (B : ℝ))
  refine ⟨M ^ (n₀ + m), fun u hu ↦ ?_⟩
  have h1 : (B : ℝ) ≤ (Φ k (M ^ (n₀ + m)) : ℝ) := (hm m le_rfl).trans (hpow_ge m)
  exact (Nat.cast_le.mp h1).trans
    (hΦ_mono k (Nat.one_le_pow _ _ (by omega)) ((Nat.one_le_pow _ _ (by omega)).trans hu) hu)

/-- Finiteness of integer vectors `q : Fin h → ℤ` with `max_k Φ_k⁻¹(|q_k|⁺) ≤ U`. -/
theorem finite_uq_le {h : ℕ} {Φ : Fin h → ℕ → ℕ}
    (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1)) (hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop)
    (U : ℕ) :
    {q : Fin h → ℤ |
      (Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))) ≤ U}.Finite := by
  let U' := max 1 U
  refine (Set.Finite.pi' fun k : Fin h ↦ Set.finite_Icc (-(Φ k U' : ℤ)) (Φ k U')).subset
    fun q hq k ↦ abs_le.mp ?_
  have hk : posIntAbs (q k) ≤ Φ k U' :=
    (phiGenInv_le_iff (hΦ_mono k) (hΦ_top k) (le_max_left 1 U)).mp
      ((Finset.le_sup (f := fun j ↦ phiGenInv (Φ j) (posIntAbs (q j)))
        (Finset.mem_univ k)).trans (hq.trans (le_max_right 1 U)))
  simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr ((natAbs_le_posIntAbs _).trans hk)

/-- Modification lemma for systems of linear forms: under two-sided `M`-adic geometric growth of
`Φ`, there exist positive antitone functions `φ_tilde : Fin d → ℕ → ℝ` tending to `0` such that
`volume (linearFormsLimsupSet φ_tilde Φ) = volume (linearFormsLimsupSet φ Φ)` and
`(max_k Φ_k(u))^d (∏_k Φ_k(u)) (∏_i φ_tilde_i(u)) → ∞` as `u → ∞`. -/
theorem exists_modified_phi_linearForms {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    {M : ℕ} (hM : 1 < M) {c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hΦ_reg : ∀ᶠ n in atTop, ∀ k,
      c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ) ∧
        (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ)) :
    ∃ φ_tilde : Fin d → ℕ → ℝ,
      (∀ i u, 0 < φ_tilde i u) ∧ (∀ i, Antitone (φ_tilde i)) ∧
      (∀ i, Tendsto (φ_tilde i) atTop (𝓝 0)) ∧
      volume (linearFormsLimsupSet φ_tilde Φ) = volume (linearFormsLimsupSet φ Φ) ∧
      Tendsto (fun u : ℕ ↦ ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) ^ d *
        (∏ k, (Φ k u : ℝ)) * (∏ i, φ_tilde i u)) atTop atTop := by
  classical
  have hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop := fun k ↦
    tendsto_phi_atTop_of_geom_growth hΦ_pos hΦ_mono hM hc₁
      (hΦ_reg.mono fun _ hn j ↦ (hn j).1) k
  let k₀ : Fin h := ⟨0, hh⟩
  let S (u : ℕ) : ℝ := ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ)
  let P (u : ℕ) : ℝ := ∏ k : Fin h, (Φ k u : ℝ)
  have hS_ge1 : ∀ u ≥ 1, 1 ≤ S u := fun u hu ↦ by
    dsimp only [S]
    exact_mod_cast (hΦ_pos k₀ u hu).trans (Finset.le_sup (f := fun k ↦ Φ k u) (Finset.mem_univ k₀))
  have hP_ge1 : ∀ u ≥ 1, 1 ≤ P u := fun u hu ↦
    Finset.one_le_prod₀ fun k _ ↦ by exact_mod_cast hΦ_pos k u hu
  have hS_mono : MonotoneOn S (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hle ↦ by
    dsimp only [S]; exact_mod_cast Finset.sup_mono_fun fun k _ ↦ hΦ_mono k hu₁ hu₂ hle
  have hP_mono : MonotoneOn P (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hle ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      fun k _ ↦ Nat.cast_le.mpr (hΦ_mono k hu₁ hu₂ hle)
  have hS_top : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun u ↦ Nat.cast_le.mpr
      (Finset.le_sup (f := fun k ↦ Φ k u) (Finset.mem_univ k₀)))
      (tendsto_natCast_atTop_atTop.comp (hΦ_top k₀))
  let exp_d : ℝ := (d : ℝ) - 1 / 2
  have hexp_pos : 0 < exp_d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [exp_d]; linarith
  let g (u : ℕ) : ℝ := (S (max 1 u) ^ exp_d * P (max 1 u))⁻¹
  have hg_pos : ∀ u, 0 < g u := fun u ↦ inv_pos.mpr <| mul_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hS_ge1 _ (le_max_left 1 u))) _)
    (zero_lt_one.trans_le (hP_ge1 _ (le_max_left 1 u)))
  have hg_anti : Antitone g := fun u₁ u₂ hle ↦ inv_anti₀
    (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hS_ge1 _ (le_max_left 1 u₁))) _)
      (zero_lt_one.trans_le (hP_ge1 _ (le_max_left 1 u₁))))
    (mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans (hS_ge1 _ (le_max_left 1 u₁)))
      (hS_mono (le_max_left 1 u₁) (le_max_left 1 u₂) (max_le_max_left 1 hle)) hexp_pos.le)
      (hP_mono (le_max_left 1 u₁) (le_max_left 1 u₂) (max_le_max_left 1 hle))
      (zero_le_one.trans (hP_ge1 _ (le_max_left 1 u₁)))
      (Real.rpow_nonneg (zero_le_one.trans (hS_ge1 _ (le_max_left 1 u₂))) _))
  have hg_id : ∀ u ≥ 1, S u ^ d * P u * g u = S u ^ (1 / 2 : ℝ) := fun u hu ↦ by
    have hSu_pos : 0 < S u := zero_lt_one.trans_le (hS_ge1 u hu)
    have hPu_ne : P u ≠ 0 := (zero_lt_one.trans_le (hP_ge1 u hu)).ne'
    dsimp only [g]; rw [max_eq_right hu, mul_inv, mul_comm (S u ^ exp_d)⁻¹, ← mul_assoc,
      mul_assoc (S u ^ d), mul_inv_cancel₀ hPu_ne, mul_one, ← Real.rpow_natCast (S u) d,
      ← Real.rpow_neg hSu_pos.le, ← Real.rpow_add hSu_pos]
    congr 1; dsimp only [exp_d]; ring
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f := fun u : ℕ ↦ S (max 1 u) ^ exp_d)
      (fun u ↦ le_mul_of_one_le_right
        (Real.rpow_nonneg (zero_le_one.trans (hS_ge1 _ (le_max_left 1 u))) _)
        (hP_ge1 _ (le_max_left 1 u)))
      ((tendsto_rpow_atTop hexp_pos).comp (hS_top.comp
        (tendsto_atTop_mono (le_max_right 1) tendsto_id))))
  let uq (q : Fin h → ℤ) : ℕ := Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))
  have huq_ge1 : ∀ q, 1 ≤ uq q := fun q ↦ (one_le_phiGenInv (hΦ_top k₀) _).trans
    (Finset.le_sup (f := fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))) (Finset.mem_univ k₀))
  have hnull_off : ∀ (ψ_u : Fin d → ℕ → ℝ) (B_bad : Set ℕ),
      (∀ i u, 0 < ψ_u i u) → (∀ u ∈ B_bad, 1 ≤ u → ∏ i, ψ_u i u ≤ g u) →
      volume {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
        {q : Fin h → ℤ | q ≠ 0 ∧ uq q ∈ B_bad ∧
          ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < ψ_u i (uq q)}.Infinite} = 0 := by
    intro ψ_u B_bad hψ_pos hψ_le
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hΦ_reg
    let Q_shell (t : ℕ) : Finset (Fin h → ℤ) :=
      (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Φ k (M ^ (t + 1)) : ℤ))
        (Φ k (M ^ (t + 1)))).filter fun q ↦ q ≠ 0 ∧ uq q ∈ B_bad ∧ M ^ t ≤ uq q ∧ uq q < M ^ (t + 1)
    let E_sh (t : ℕ) : Set (Fin d → Fin h → ℝ) :=
      ⋃ q ∈ Q_shell t, {A ∈ Set.Icc 0 1 | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < ψ_u i (uq q)}
    have hsub_sh : {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
        {q : Fin h → ℤ | q ≠ 0 ∧ uq q ∈ B_bad ∧
          ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < ψ_u i (uq q)}.Infinite} ⊆
        Filter.limsup E_sh atTop := by
      intro A ⟨hA_icc, hinf_q⟩
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]; intro N
      obtain ⟨q, ⟨hq0, hqB, hdist⟩, hq_ge⟩ :=
        (hinf_q.sdiff (finite_uq_le hΦ_mono hΦ_top (M ^ N))).nonempty
      have hMN : M ^ N < uq q := not_le.mp hq_ge
      let t : ℕ := Nat.log M (uq q)
      have ht1 : M ^ t ≤ uq q := Nat.pow_log_le_self M (by have := huq_ge1 q; omega)
      have ht2 : uq q < M ^ (t + 1) := Nat.lt_pow_succ_log_self hM (uq q)
      have hNt : N ≤ t := Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hM).mp (hMN.trans ht2))
      refine ⟨t, hNt, Set.mem_biUnion (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦
        Finset.mem_Icc.mpr (abs_le.mp ?_), hq0, hqB, ht1, ht2⟩) ⟨hA_icc, hdist⟩⟩
      have hk : posIntAbs (q k) ≤ Φ k (M ^ (t + 1)) :=
        (phiGenInv_le_iff (hΦ_mono k) (hΦ_top k) (Nat.one_le_pow _ _ (by omega))).mp
          ((Finset.le_sup (f := fun j ↦ phiGenInv (Φ j) (posIntAbs (q j)))
            (Finset.mem_univ k)).trans ht2.le)
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr ((natAbs_le_posIntAbs _).trans hk)
    let w_sh (t : ℕ) : ℝ := (3 : ℝ) ^ h * (2 : ℝ) ^ d * P (M ^ (t + 1)) * g (M ^ t)
    have hw_nn : ∀ t, 0 ≤ w_sh t := fun t ↦ mul_nonneg (mul_nonneg (by positivity)
      (zero_le_one.trans (hP_ge1 _ (Nat.one_le_pow _ _ (by omega))))) (hg_pos _).le
    have hvol_sh : ∀ t, volume (E_sh t) ≤ ENNReal.ofReal (w_sh t) := fun t ↦ by
      calc volume (E_sh t)
          ≤ ∑ q ∈ Q_shell t, volume {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
              ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < ψ_u i (uq q)} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ Q_shell t, ENNReal.ofReal ((2 : ℝ) ^ d * g (M ^ t)) :=
            Finset.sum_le_sum fun q hq ↦ by
              obtain ⟨_, hq0, hqB, ht1, _⟩ := Finset.mem_filter.mp hq
              exact (volume_unitCube_linearFormEvent_le hh hq0 (fun i ↦ (hψ_pos i _).le)).trans
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  ((hψ_le _ hqB (huq_ge1 q)).trans (hg_anti ht1)) (by positivity)))
        _ ≤ ENNReal.ofReal (w_sh t) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard : ((Q_shell t).card : ℝ) ≤ (3 : ℝ) ^ h * P (M ^ (t + 1)) :=
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
                (card_intBox_le _ fun k ↦ hΦ_pos k _ (Nat.one_le_pow _ _ (by omega)))
            dsimp only [w_sh]
            calc ((Q_shell t).card : ℝ) * ((2 : ℝ) ^ d * g (M ^ t))
                ≤ ((3 : ℝ) ^ h * P (M ^ (t + 1))) * ((2 : ℝ) ^ d * g (M ^ t)) :=
                  mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (hg_pos _).le)
              _ = (3 : ℝ) ^ h * (2 : ℝ) ^ d * P (M ^ (t + 1)) * g (M ^ t) := by ring
    let r_geom : ℝ := (c₁ ^ exp_d)⁻¹
    have hr_pos : 0 < r_geom := inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hc₁) _)
    have hr_lt1 : r_geom < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hc₁ hexp_pos)
    have hS_pow : ∀ m : ℕ, c₁ ^ m ≤ S (M ^ (n₀ + m)) := fun m ↦ by
      induction m with
      | zero => simpa using hS_ge1 (M ^ n₀) (Nat.one_le_pow _ _ (by omega))
      | succ m ih =>
        obtain ⟨k_m, _, hk_m⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k₀, Finset.mem_univ k₀⟩
          fun k ↦ Φ k (M ^ (n₀ + m))
        have hstep_S : c₁ * S (M ^ (n₀ + m)) ≤ S (M ^ (n₀ + (m + 1))) := by
          have h1 : S (M ^ (n₀ + m)) = (Φ k_m (M ^ (n₀ + m)) : ℝ) := by simp [S, hk_m]
          have h2 : (Φ k_m (M ^ (n₀ + (m + 1))) : ℝ) ≤ S (M ^ (n₀ + (m + 1))) :=
            Nat.cast_le.mpr (Finset.le_sup (f := fun k ↦ Φ k (M ^ (n₀ + (m + 1))))
              (Finset.mem_univ k_m))
          have hstep_k : c₁ * (Φ k_m (M ^ (n₀ + m)) : ℝ) ≤ (Φ k_m (M ^ (n₀ + (m + 1))) : ℝ) := by
            rw [← Nat.add_assoc]; exact (hn₀ (n₀ + m) (Nat.le_add_right n₀ m) k_m).1
          rw [h1]; exact hstep_k.trans h2
        calc c₁ ^ (m + 1) = c₁ * c₁ ^ m := pow_succ' c₁ m
          _ ≤ c₁ * S (M ^ (n₀ + m)) := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc₁.le)
          _ ≤ S (M ^ (n₀ + (m + 1))) := hstep_S
    have hw_tail : ∀ m : ℕ, w_sh (m + n₀) ≤
        (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ h * r_geom ^ m := fun m ↦ by
      rw [Nat.add_comm]
      have hP_step : P (M ^ (n₀ + m + 1)) ≤ c₂ ^ h * P (M ^ (n₀ + m)) := by
        calc P (M ^ (n₀ + m + 1))
            ≤ ∏ k : Fin h, (c₂ * (Φ k (M ^ (n₀ + m)) : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
                fun k _ ↦ (hn₀ (n₀ + m) (Nat.le_add_right n₀ m) k).2
          _ = c₂ ^ h * P (M ^ (n₀ + m)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hSm_inv : (S (M ^ (n₀ + m)) ^ exp_d)⁻¹ ≤ r_geom ^ m := by
        have h1 : (c₁ ^ m) ^ exp_d ≤ S (M ^ (n₀ + m)) ^ exp_d :=
          Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hc₁.le) m) (hS_pow m) hexp_pos.le
        have h2 : (c₁ ^ m) ^ exp_d = (c₁ ^ exp_d) ^ m := by
          rw [← Real.rpow_natCast c₁ m, ← Real.rpow_mul (zero_le_one.trans hc₁.le), mul_comm,
            Real.rpow_mul (zero_le_one.trans hc₁.le), Real.rpow_natCast]
        rw [h2] at h1
        exact (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc₁) _) m) h1).trans_eq
          (inv_pow _ m).symm
      have hPu_pos : 0 < P (M ^ (n₀ + m)) :=
        zero_lt_one.trans_le (hP_ge1 _ (Nat.one_le_pow _ _ (by omega)))
      dsimp only [w_sh, g]
      rw [max_eq_right (Nat.one_le_pow _ _ (by omega)), mul_inv]
      calc (3 : ℝ) ^ h * (2 : ℝ) ^ d * P (M ^ (n₀ + m + 1)) *
            ((S (M ^ (n₀ + m)) ^ exp_d)⁻¹ * (P (M ^ (n₀ + m)))⁻¹)
          ≤ (3 : ℝ) ^ h * (2 : ℝ) ^ d * (c₂ ^ h * P (M ^ (n₀ + m))) *
            (r_geom ^ m * (P (M ^ (n₀ + m)))⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP_step (by positivity))
              (mul_le_mul_of_nonneg_right hSm_inv (inv_nonneg.mpr hPu_pos.le))
              (by positivity) (by positivity)
        _ = (3 : ℝ) ^ h * (2 : ℝ) ^ d * c₂ ^ h * r_geom ^ m := by field_simp [hPu_pos.ne']
    have hw_summ : Summable w_sh := by
      rw [← summable_nat_add_iff n₀]
      exact Summable.of_nonneg_of_le (fun m ↦ hw_nn (m + n₀)) hw_tail
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _)
    have htsum_ne : (∑' t : ℕ, volume (E_sh t)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_sh)
      rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_summ]; exact ENNReal.ofReal_ne_top
    exact measure_mono_null hsub_sh (measure_limsup_atTop_eq_zero htsum_ne)
  let N₁ : Set ℕ := {u : ℕ | 1 ≤ u ∧ g u ≤ ∏ i, φ i u}
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv_top : Tendsto (fun u : ℕ ↦ S u ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hS_top
  by_cases hN₁ : N₁.Infinite
  · let c_init : ℝ := (g 0) ^ ((1 : ℝ) / (d : ℝ))
    let stepFn (prev nxt : Fin d → ℝ) (tgt : ℝ) : Fin d → ℝ :=
      let G : ℝ → ℝ := fun t ↦ ∏ i : Fin d, (t * prev i + (1 - t) * nxt i)
      if hG : tgt ∈ Set.Icc (G 0) (G 1) then
        let t_star := Classical.choose (intermediate_value_Icc (a := (0 : ℝ)) (b := 1)
          zero_le_one (by fun_prop : Continuous G).continuousOn hG)
        fun i ↦ t_star * prev i + (1 - t_star) * nxt i
      else prev
    have hstep_spec : ∀ (prev nxt : Fin d → ℝ) (tgt : ℝ),
        (∀ i, nxt i ≤ prev i) → (∏ i, nxt i) ≤ tgt → tgt ≤ (∏ i, prev i) →
        (∀ i, nxt i ≤ stepFn prev nxt tgt i ∧ stepFn prev nxt tgt i ≤ prev i) ∧
          ∏ i, stepFn prev nxt tgt i = tgt := by
      intro prev nxt tgt hle h0 h1
      let G : ℝ → ℝ := fun t ↦ ∏ i : Fin d, (t * prev i + (1 - t) * nxt i)
      have hG_mem : tgt ∈ Set.Icc (G 0) (G 1) := ⟨by simpa [G] using h0, by simpa [G] using h1⟩
      obtain ⟨⟨ht0, ht1⟩, hGt⟩ := Classical.choose_spec (intermediate_value_Icc (a := (0 : ℝ))
        (b := 1) zero_le_one (by fun_prop : Continuous G).continuousOn hG_mem)
      let t_s := Classical.choose (intermediate_value_Icc (a := (0 : ℝ)) (b := 1)
        zero_le_one (by fun_prop : Continuous G).continuousOn hG_mem)
      have heq : stepFn prev nxt tgt = fun i ↦ t_s * prev i + (1 - t_s) * nxt i :=
        dite_eq_left_of_eq_true (eq_true hG_mem)
      rw [heq]
      exact ⟨fun i ↦ ⟨by nlinarith [hle i], by nlinarith [hle i]⟩, hGt⟩
    let buildVec : ℕ → (Fin d → ℝ) :=
      Nat.rec (fun i ↦ max (φ i 0) c_init) fun u prev ↦
        if u + 1 ∈ N₁ then fun i ↦ φ i (u + 1)
        else stepFn prev (fun i ↦ φ i (u + 1)) (g (u + 1))
    let φ_tilde : Fin d → ℕ → ℝ := fun i u ↦ buildVec u i
    have hbv_succ : ∀ u, buildVec (u + 1) = if u + 1 ∈ N₁ then fun i ↦ φ i (u + 1)
        else stepFn (buildVec u) (fun i ↦ φ i (u + 1)) (g (u + 1)) := fun _ ↦ rfl
    have hc_init_pow : ∏ _i : Fin d, c_init = g 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast c_init d]
      dsimp only [c_init]
      rw [← Real.rpow_mul (hg_pos 0).le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hinv_base : ∀ u : ℕ, (∀ i, φ i u ≤ φ_tilde i u) ∧ g u ≤ ∏ i, φ_tilde i u ∧
        (u ∈ N₁ → ∀ i, φ_tilde i u = φ i u) ∧
        (1 ≤ u → u ∉ N₁ → ∏ i, φ_tilde i u = g u) := by
      intro u; induction u with
      | zero =>
        refine ⟨fun i ↦ le_max_left _ _, ?_, fun h ↦ absurd h.1 (by omega),
          fun h ↦ absurd h (by omega)⟩
        exact hc_init_pow.symm.trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.rpow_pos_of_pos (hg_pos 0) _).le)
            fun i _ ↦ le_max_right _ _)
      | succ u ih =>
        by_cases hu1 : u + 1 ∈ N₁
        · exact ⟨fun i ↦ by simp [φ_tilde, hbv_succ, hu1],
            by simpa [φ_tilde, hbv_succ, hu1] using hu1.2,
            fun _ i ↦ by simp [φ_tilde, hbv_succ, hu1], fun _ hn ↦ (hn hu1).elim⟩
        · have hsp := hstep_spec (buildVec u) (fun i ↦ φ i (u + 1)) (g (u + 1))
            (fun i ↦ (hφ_anti i (Nat.le_succ u)).trans (ih.1 i))
            (le_of_not_ge fun hge ↦ hu1 ⟨Nat.succ_pos u, hge⟩)
            ((hg_anti (Nat.le_succ u)).trans ih.2.1)
          have heq_u : ∀ i, φ_tilde i (u + 1) =
              stepFn (buildVec u) (fun i ↦ φ i (u + 1)) (g (u + 1)) i :=
            fun i ↦ by simp [φ_tilde, hbv_succ, hu1]
          simp_rw [heq_u]
          exact ⟨fun i ↦ (hsp.1 i).1, hsp.2.ge, fun h ↦ (hu1 h).elim, fun _ _ ↦ hsp.2⟩
    have htilde_pos : ∀ i u, 0 < φ_tilde i u := fun i u ↦ (hφ_pos i u).trans_le ((hinv_base u).1 i)
    have htilde_anti : ∀ i, Antitone (φ_tilde i) := fun i ↦ antitone_nat_of_succ_le fun u ↦ by
      by_cases hu1 : u + 1 ∈ N₁
      · simp only [φ_tilde, hbv_succ, hu1, ↓reduceIte]
        exact (hφ_anti i (Nat.le_succ u)).trans ((hinv_base u).1 i)
      · have hsp := hstep_spec (buildVec u) (fun j ↦ φ j (u + 1)) (g (u + 1))
          (fun j ↦ (hφ_anti j (Nat.le_succ u)).trans ((hinv_base u).1 j))
          (le_of_not_ge fun hge ↦ hu1 ⟨Nat.succ_pos u, hge⟩)
          ((hg_anti (Nat.le_succ u)).trans (hinv_base u).2.1)
        simpa [φ_tilde, hbv_succ, hu1] using (hsp.1 i).2
    have htilde_zero : ∀ i, Tendsto (φ_tilde i) atTop (𝓝 0) := fun i ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨U₀, hU₀⟩ := (Metric.tendsto_atTop.mp (hφ_zero i)) ε hε
      obtain ⟨u₁, hu₁_ge, hu₁_N⟩ := nat_set_infinite_iff.mp hN₁ U₀
      refine ⟨u₁, fun u hu ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (htilde_pos i u)]
      have h1 := hU₀ u₁ hu₁_ge
      rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_pos i u₁)] at h1
      exact ((htilde_anti i hu).trans_eq ((hinv_base u₁).2.2.1 hu₁_N i)).trans_lt h1
    have hsub_orig : linearFormsLimsupSet φ Φ ⊆ linearFormsLimsupSet φ_tilde Φ := by
      rintro A ⟨hA_icc, hinf⟩
      refine ⟨hA_icc, Set.Infinite.mono ?_ hinf⟩
      rintro u ⟨hu1, q, hq0, hd_u, hb_u⟩
      exact ⟨hu1, q, hq0, fun i ↦ (hd_u i).trans_le ((hinv_base u).1 i), hb_u⟩
    have hvol_eq : volume (linearFormsLimsupSet φ_tilde Φ) = volume (linearFormsLimsupSet φ Φ) := by
      refine le_antisymm ?_ (measure_mono hsub_orig)
      rw [linearFormsLimsupSet_eq_qLimsup hh htilde_pos htilde_anti htilde_zero hΦ_pos hΦ_mono
          hΦ_top,
        linearFormsLimsupSet_eq_qLimsup hh hφ_pos hφ_anti hφ_zero hΦ_pos hΦ_mono hΦ_top]
      let OffSet := {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
        {q : Fin h → ℤ | q ≠ 0 ∧ uq q ∈ N₁ᶜ ∧
          ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ_tilde i (uq q)}.Infinite}
      have hoff_null : volume OffSet = 0 := hnull_off φ_tilde N₁ᶜ htilde_pos
        fun u hun hu1 ↦ ((hinv_base u).2.2.2 hu1 hun).le
      have hcov : {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
          {q : Fin h → ℤ | q ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
            φ_tilde i (uq q)}.Infinite} ⊆
          {A ∈ Set.Icc 0 1 | {q : Fin h → ℤ | q ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
            φ i (uq q)}.Infinite} ∪ OffSet := by
        rintro A ⟨hA_icc, hinf_q⟩
        by_cases h_on : {q : Fin h → ℤ | q ≠ 0 ∧ uq q ∈ N₁ ∧
            ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ_tilde i (uq q)}.Infinite
        · refine Or.inl ⟨hA_icc, Set.Infinite.mono ?_ h_on⟩
          rintro q ⟨hq0, hqN, hdist⟩
          refine ⟨hq0, fun i ↦ ?_⟩
          have hd_i := hdist i
          rwa [(hinv_base (uq q)).2.2.1 hqN i] at hd_i
        · rw [Set.not_infinite] at h_on
          refine Or.inr ⟨hA_icc, Set.Infinite.mono ?_ (hinf_q.sdiff h_on)⟩
          rintro q ⟨⟨hq0, hdist⟩, hnot_N⟩
          exact ⟨hq0, fun hN ↦ hnot_N ⟨hq0, hN, hdist⟩, hdist⟩
      calc volume _ ≤ volume _ + volume OffSet := (measure_mono hcov).trans (measure_union_le _ _)
        _ = volume _ := by rw [hoff_null, add_zero]
    refine ⟨φ_tilde, htilde_pos, htilde_anti, htilde_zero, hvol_eq,
      tendsto_atTop_mono' atTop ?_ hdiv_top⟩
    filter_upwards [eventually_ge_atTop 1] with u hu
    calc S u ^ (1 / 2 : ℝ) = S u ^ d * P u * g u := (hg_id u hu).symm
      _ ≤ S u ^ d * P u * ∏ i, φ_tilde i u :=
        mul_le_mul_of_nonneg_left (hinv_base u).2.1
          (mul_nonneg (pow_nonneg (zero_le_one.trans (hS_ge1 u hu)) d)
            (zero_le_one.trans (hP_ge1 u hu)))
  · rw [Set.not_infinite] at hN₁
    let φ_tilde : Fin d → ℕ → ℝ := fun _ u ↦ (g u) ^ ((1 : ℝ) / (d : ℝ))
    have htilde_pos : ∀ i u, 0 < φ_tilde i u := fun _ u ↦ Real.rpow_pos_of_pos (hg_pos u) _
    have htilde_anti : ∀ i, Antitone (φ_tilde i) := fun _ u₁ u₂ hle ↦
      Real.rpow_le_rpow (hg_pos u₂).le (hg_anti hle) (by positivity)
    have htilde_zero : ∀ i, Tendsto (φ_tilde i) atTop (𝓝 0) := fun _ ↦ by
      have hcomp := (Real.continuousAt_rpow_const 0 (1 / (d : ℝ))
        (Or.inr (by positivity))).tendsto.comp hg_zero
      rwa [Real.zero_rpow (by positivity)] at hcomp
    have hprod_tilde : ∀ u, ∏ i, φ_tilde i u = g u := fun u ↦ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast ((g u) ^ (1 / (d : ℝ))) d,
        ← Real.rpow_mul (hg_pos u).le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hvol_tilde0 : volume (linearFormsLimsupSet φ_tilde Φ) = 0 := by
      rw [linearFormsLimsupSet_eq_qLimsup hh htilde_pos htilde_anti htilde_zero hΦ_pos hΦ_mono
        hΦ_top]
      simpa using hnull_off φ_tilde Set.univ htilde_pos fun u _ _ ↦ (hprod_tilde u).le
    have hvol_orig0 : volume (linearFormsLimsupSet φ Φ) = 0 := by
      rw [linearFormsLimsupSet_eq_qLimsup hh hφ_pos hφ_anti hφ_zero hΦ_pos hΦ_mono hΦ_top]
      obtain ⟨U_max, hU_max⟩ := hN₁.bddAbove
      have hsub_off : {A ∈ Set.Icc (0 : Fin d → Fin h → ℝ) 1 |
          {q : Fin h → ℤ | q ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
            φ i (uq q)}.Infinite} ⊆
          {A ∈ Set.Icc 0 1 | {q : Fin h → ℤ | q ≠ 0 ∧ uq q ∈ N₁ᶜ ∧
            ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i (uq q)}.Infinite} := by
        rintro A ⟨hA_icc, hinf_q⟩
        refine ⟨hA_icc, Set.Infinite.mono ?_ (hinf_q.sdiff (finite_uq_le hΦ_mono hΦ_top U_max))⟩
        rintro q ⟨⟨hq0, hdist⟩, hnot_low⟩
        exact ⟨hq0, fun hN ↦ hnot_low (hU_max hN), hdist⟩
      exact measure_mono_null hsub_off
        (hnull_off φ N₁ᶜ hφ_pos fun u hun hu1 ↦ le_of_not_ge fun hge ↦ hun ⟨hu1, hge⟩)
    refine ⟨φ_tilde, htilde_pos, htilde_anti, htilde_zero, hvol_tilde0.trans hvol_orig0.symm,
      tendsto_atTop_mono' atTop ?_ hdiv_top⟩
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [hprod_tilde u, hg_id u hu]

end ModificationLemma


/-! ### Capped Water-Filling Auxiliary Vector -/

section WaterFilling

/-- Capped water-filling vector `min (s* · a_i, 1)` achieving product `P_inv` whenever
`1 ≤ d`, `0 < a_i ≤ 1`, and `∏_i a_i ≤ P_inv ≤ 1`. -/
noncomputable def waterFillVec {d : ℕ} (a : Fin d → ℝ) (P_inv : ℝ) : Fin d → ℝ :=
  if h : 1 ≤ d ∧ (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∏ i, a i ≤ P_inv) ∧ P_inv ≤ 1 then
    let h_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
    let s_max : ℝ := (Finset.univ.inf' h_ne a)⁻¹
    let H : ℝ → ℝ := fun s ↦ ∏ i : Fin d, min (s * a i) 1
    if hH : 1 ≤ s_max ∧ P_inv ∈ Set.Icc (H 1) (H s_max) then
      let s_star := Classical.choose (intermediate_value_Icc hH.1
        (by fun_prop : Continuous H).continuousOn hH.2)
      fun i ↦ min (s_star * a i) 1
    else fun _ ↦ 1
  else fun _ ↦ 1

/-- Definitional unfolding of `waterFillVec`. -/
theorem waterFillVec_def {d : ℕ} (a : Fin d → ℝ) (P_inv : ℝ) :
    waterFillVec a P_inv =
      if h : 1 ≤ d ∧ (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∏ i, a i ≤ P_inv) ∧ P_inv ≤ 1 then
        let h_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
        let s_max : ℝ := (Finset.univ.inf' h_ne a)⁻¹
        let H : ℝ → ℝ := fun s ↦ ∏ i : Fin d, min (s * a i) 1
        if hH : 1 ≤ s_max ∧ P_inv ∈ Set.Icc (H 1) (H s_max) then
          let s_star := Classical.choose (intermediate_value_Icc hH.1
            (by fun_prop : Continuous H).continuousOn hH.2)
          fun i ↦ min (s_star * a i) 1
        else fun _ ↦ 1
      else fun _ ↦ 1 := rfl

/-- Specification of `waterFillVec`: when `1 ≤ d`, `0 < a_i ≤ 1`, and `∏_i a_i ≤ P_inv ≤ 1`,
`waterFillVec a P_inv` satisfies `0 < a_i ≤ waterFillVec a P_inv i ≤ 1` and exact product
`∏_i waterFillVec a P_inv i = P_inv`. -/
theorem waterFillVec_spec {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} {P_inv : ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_le : ∀ i, a i ≤ 1) (hprod : ∏ i, a i ≤ P_inv)
    (hP_le : P_inv ≤ 1) :
    (∀ i, 0 < waterFillVec a P_inv i) ∧ (∀ i, a i ≤ waterFillVec a P_inv i) ∧
      (∀ i, waterFillVec a P_inv i ≤ 1) ∧ ∏ i, waterFillVec a P_inv i = P_inv := by
  have hcond : 1 ≤ d ∧ (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∏ i, a i ≤ P_inv) ∧ P_inv ≤ 1 :=
    ⟨hd, fun i ↦ ⟨ha_pos i, ha_le i⟩, hprod, hP_le⟩
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let h_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let a_min : ℝ := Finset.univ.inf' h_ne a
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff h_ne).mpr fun i _ ↦ ha_pos i
  have ha_min_le1 : a_min ≤ 1 := (Finset.inf'_le a (Finset.mem_univ i₀)).trans (ha_le i₀)
  let s_max : ℝ := a_min⁻¹
  have hs_max : 1 ≤ s_max := one_le_inv₀ ha_min_pos |>.mpr ha_min_le1
  let H : ℝ → ℝ := fun s ↦ ∏ i : Fin d, min (s * a i) 1
  have hH1 : H 1 = ∏ i, a i := Finset.prod_congr rfl fun i _ ↦ by
    rw [one_mul, min_eq_left (ha_le i)]
  have hHmax : H s_max = 1 := by
    refine (Finset.prod_congr rfl fun i _ ↦ min_eq_right ?_).trans Finset.prod_const_one
    have hle : a_min ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
    calc (1 : ℝ) = s_max * a_min := (inv_mul_cancel₀ ha_min_pos.ne').symm
      _ ≤ s_max * a i := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha_min_pos.le)
  have hH_cond : 1 ≤ s_max ∧ P_inv ∈ Set.Icc (H 1) (H s_max) :=
    ⟨hs_max, hH1 ▸ hprod, hHmax ▸ hP_le⟩
  obtain ⟨⟨hs1, _⟩, hHs⟩ := Classical.choose_spec (intermediate_value_Icc hs_max
    (by fun_prop : Continuous H).continuousOn hH_cond.2)
  let s_star := Classical.choose (intermediate_value_Icc hs_max
    (by fun_prop : Continuous H).continuousOn hH_cond.2)
  have heq_c : waterFillVec a P_inv =
      (let s_max : ℝ := (Finset.univ.inf' h_ne a)⁻¹
       let H : ℝ → ℝ := fun s ↦ ∏ i : Fin d, min (s * a i) 1
       if hH : 1 ≤ s_max ∧ P_inv ∈ Set.Icc (H 1) (H s_max) then
         let s_star := Classical.choose (intermediate_value_Icc hH.1
           (by fun_prop : Continuous H).continuousOn hH.2)
         fun i ↦ min (s_star * a i) 1
       else fun _ ↦ 1) := dite_eq_left_of_eq_true (eq_true hcond)
  have heq : waterFillVec a P_inv = fun i ↦ min (s_star * a i) 1 :=
    heq_c.trans (dite_eq_left_of_eq_true (eq_true hH_cond))
  rw [heq]
  have hge_a : ∀ i, a i ≤ min (s_star * a i) 1 := fun i ↦
    le_min (le_mul_of_one_le_left (ha_pos i).le hs1) (ha_le i)
  exact ⟨fun i ↦ (ha_pos i).trans_le (hge_a i), hge_a, fun _ ↦ min_le_right _ _, hHs⟩

end WaterFilling


section NormSumBounds

/-- Equality between `intVecNorm q` and `max_k |q_k|` for `1 ≤ h`. -/
theorem intVecNorm_eq_sup_natAbs {h : ℕ} (hh : 1 ≤ h) (q : Fin h → ℤ) :
    intVecNorm q = ((Finset.univ.sup fun k ↦ (q k).natAbs : ℕ) : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : intVecNorm (0 : Fin h → ℤ) = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ (intVecNorm_pos_iff.mp hp) rfl) (intVecNorm_nonneg 0)
    have hsup0 : (Finset.univ.sup fun _ : Fin h ↦ (0 : ℕ)) = 0 :=
      Finset.sup_const ⟨⟨0, hh⟩, Finset.mem_univ _⟩ 0
    simp [h0, hsup0]
  · obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      fun k ↦ (q k).natAbs
    refine le_antisymm ?_ ?_
    · rw [← hk₀, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun k ↦ (q k).natAbs) (Finset.mem_univ k₀))
    · have h1 : ((Finset.univ.sup fun k ↦ (q k).natAbs : ℕ) : ℝ) = |(q k₁ : ℝ)| := by
        rw [hk₁, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [h1]; exact abs_coord_le_intVecNorm q k₁

/-- Elementary bound `(a + b)^d ≤ (2 a)^d + (2 b)^d` for nonnegative `a, b`. -/
theorem add_pow_le_two_mul_pow_add (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ d ≤ (2 * a) ^ d + (2 * b) ^ d := by
  rcases le_total a b with hab | hba
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * b) d).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * a) d).trans
      (le_add_of_nonneg_right (by positivity))

/-- Dyadic/thresholded reciprocal norm sum bound over `∏_k [-Q_k, Q_k] \ {0}`. -/
theorem sum_inv_intVecNorm_pow_le {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (Q : Fin h → ℕ) (hQ : ∀ k, 1 ≤ Q k) :
    let h_ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    let Q_min : ℕ := Finset.univ.inf' h_ne Q
    let S_all := (Fintype.piFinset fun k : Fin h ↦ Finset.Icc (-(Q k : ℤ)) (Q k)).filter (· ≠ 0)
    (∑ q ∈ S_all, (intVecNorm q ^ d)⁻¹) * (∏ k : Fin h, (Q k : ℝ))⁻¹ ≤
      2 * (3 : ℝ) ^ h * (Real.sqrt (Q_min : ℝ))⁻¹ := by
  classical
  intro h_ne Q_min S_all
  have hQmin_ge1 : 1 ≤ Q_min := (Finset.le_inf'_iff h_ne Q).mpr fun k _ ↦ hQ k
  let T : ℝ := Real.sqrt (Q_min : ℝ)
  have hT_ge1 : 1 ≤ T := Real.one_le_sqrt.mpr (by exact_mod_cast hQmin_ge1)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hP_pos : 0 < ∏ k : Fin h, (Q k : ℝ) :=
    Finset.prod_pos fun k _ ↦ by exact_mod_cast hQ k
  rw [← Finset.sum_filter_add_sum_filter_not S_all (fun q ↦ intVecNorm q ≤ T), add_mul]
  have h1 : (∑ q ∈ S_all.filter (fun q ↦ intVecNorm q ≤ T), (intVecNorm q ^ d)⁻¹) *
      (∏ k, (Q k : ℝ))⁻¹ ≤ (3 : ℝ) ^ h * T⁻¹ := by
    let T_nat : ℕ := ⌊T⌋₊
    have hTnat_ge1 : 1 ≤ T_nat := Nat.le_floor (by simpa using hT_ge1)
    have hTnat_le : (T_nat : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hsub_T : S_all.filter (fun q ↦ intVecNorm q ≤ T) ⊆
        Fintype.piFinset fun _ : Fin h ↦ Finset.Icc (-(T_nat : ℤ)) T_nat := fun q hq ↦ by
      obtain ⟨_, hleT⟩ := Finset.mem_filter.mp hq
      refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)
      have hk_r : ((q k).natAbs : ℝ) ≤ T := by
        have := (abs_coord_le_intVecNorm q k).trans hleT
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
      have hk_n : (q k).natAbs ≤ T_nat := Nat.le_floor hk_r
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hk_n
    have hcard_T : ((S_all.filter (fun q ↦ intVecNorm q ≤ T)).card : ℝ) ≤ (3 : ℝ) ^ h * T ^ h := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub_T)).trans
        ((card_intBox_le (fun _ ↦ T_nat) fun _ ↦ hTnat_ge1).trans ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hTnat_le h)
        (by positivity)
    have hterm1 : ∀ q ∈ S_all.filter (fun q ↦ intVecNorm q ≤ T), (intVecNorm q ^ d)⁻¹ ≤ 1 := by
      intro q hq
      have hq0 : q ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      obtain ⟨k_nz, hk_nz⟩ : ∃ k, q k ≠ 0 := Function.ne_iff.mp hq0
      have hnorm_ge1 : 1 ≤ intVecNorm q := by
        rw [intVecNorm_eq_sup_natAbs hh q]
        exact_mod_cast (Int.natAbs_pos.mpr hk_nz).trans_le
          (Finset.le_sup (f := fun k ↦ (q k).natAbs) (Finset.mem_univ k_nz))
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hnorm_ge1)
    have hP_ge_T : T ^ h * T ≤ ∏ k : Fin h, (Q k : ℝ) := by
      have hTh_ge : T ≤ T ^ h := le_self_pow₀ hT_ge1 (by omega)
      calc T ^ h * T ≤ T ^ h * T ^ h := mul_le_mul_of_nonneg_left hTh_ge (by positivity)
        _ = (T ^ 2) ^ h := by rw [← mul_pow, sq]
        _ = (Q_min : ℝ) ^ h := by rw [Real.sq_sqrt (Nat.cast_nonneg Q_min)]
        _ = ∏ _k : Fin h, (Q_min : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ k : Fin h, (Q k : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            fun k _ ↦ Nat.cast_le.mpr (Finset.inf'_le Q (Finset.mem_univ k))
    calc (∑ q ∈ S_all.filter (fun q ↦ intVecNorm q ≤ T), (intVecNorm q ^ d)⁻¹) * (∏ k, (Q k : ℝ))⁻¹
        ≤ ((S_all.filter (fun q ↦ intVecNorm q ≤ T)).card : ℝ) * (∏ k, (Q k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum hterm1).trans_eq (by simp)) (inv_nonneg.mpr hP_pos.le)
      _ ≤ ((3 : ℝ) ^ h * T ^ h) * (T ^ h * T)⁻¹ :=
          mul_le_mul hcard_T (inv_anti₀ (by positivity) hP_ge_T)
            (inv_nonneg.mpr hP_pos.le) (by positivity)
      _ = (3 : ℝ) ^ h * T⁻¹ := by
          have hTh_ne : T ^ h ≠ 0 := (pow_pos hT_pos h).ne'
          field_simp [hTh_ne, hT_pos.ne']
  have h2 : (∑ q ∈ S_all.filter (fun q ↦ ¬ intVecNorm q ≤ T), (intVecNorm q ^ d)⁻¹) *
      (∏ k, (Q k : ℝ))⁻¹ ≤ (3 : ℝ) ^ h * T⁻¹ := by
    have hterm2 : ∀ q ∈ S_all.filter (fun q ↦ ¬ intVecNorm q ≤ T),
        (intVecNorm q ^ d)⁻¹ ≤ T⁻¹ := fun q hq ↦ by
      have hgt : T < intVecNorm q := not_le.mp (Finset.mem_filter.mp hq).2
      have hTd : T ≤ intVecNorm q ^ d :=
        (le_self_pow₀ hT_ge1 (by omega)).trans (pow_le_pow_left₀ hT_pos.le hgt.le d)
      exact inv_anti₀ hT_pos hTd
    have hcard_all : ((S_all.filter (fun q ↦ ¬ intVecNorm q ≤ T)).card : ℝ) ≤
        (3 : ℝ) ^ h * ∏ k, (Q k : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))).trans
        (card_intBox_le Q hQ)
    calc (∑ q ∈ S_all.filter (fun q ↦ ¬ intVecNorm q ≤ T), (intVecNorm q ^ d)⁻¹) *
          (∏ k, (Q k : ℝ))⁻¹
        ≤ (((S_all.filter (fun q ↦ ¬ intVecNorm q ≤ T)).card : ℝ) * T⁻¹) * (∏ k, (Q k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum hterm2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
            (inv_nonneg.mpr hP_pos.le)
      _ ≤ ((3 : ℝ) ^ h * ∏ k, (Q k : ℝ)) * T⁻¹ * (∏ k, (Q k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_all (inv_nonneg.mpr hT_pos.le))
            (inv_nonneg.mpr hP_pos.le)
      _ = (3 : ℝ) ^ h * T⁻¹ := by field_simp [hP_pos.ne']
  linarith

end NormSumBounds

end Papers.arxiv_2303_17134
