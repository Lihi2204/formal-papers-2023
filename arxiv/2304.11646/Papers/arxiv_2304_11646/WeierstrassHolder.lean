module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.WeierstrassDefs

import Papers.arxiv_2304_11646.RoughPathGeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hölder Regularity, First-Level Tail Bounds, and Sharp Non-Convergence in $C^\alpha$

Formalization of global and uniform $\alpha$-Hölder continuity of scalar and vector Weierstrass
series and their partial sums, first-level uniform supremum and chordal-increment tail bounds, and
sharp non-convergence of Weierstrass partial sums in $C^\alpha([0, 1], \mathbb{R}^d)$ from Section 3
(lines 206–219, 412–414, and 429–467) of `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Global and uniform $\alpha$-Hölder bounds**:
  `weierstrassHolderConst`, `holderWith_weierstrassCosTrunc`, `holderWith_weierstrassCos`,
  `holderWith_weierstrassSinTrunc`, `holderWith_weierstrassSin`, `holderWith_weierstrassCosAB`,
  `memHolder_weierstrassCos_Icc`, `memHolder_weierstrassCos_Icc_one`,
  `memHolder_weierstrassCosAB_Icc`, `memHolder_weierstrassCosAB_Icc_one`,
  `memHolder_weierstrassSin_Icc`, `nnHolderNorm_weierstrassCosTrunc_le`,
  `nnHolderNorm_weierstrassSinTrunc_le`, `nnHolderNorm_weierstrassCosTrunc_le_of_le`,
  `nnHolderNorm_weierstrassSinTrunc_le_of_le`, `holderWith_weierstrassVec_of_le`,
  `memHolder_weierstrassVec_of_le`, `holderWith_weierstrassVecTrunc_of_le`,
  `nnHolderNorm_weierstrassVecTrunc_le_of_le`, `memHolder_weierstrassSinVec_of_le`,
  `nnHolderNorm_weierstrassSinVecTrunc_le_of_le`.
- **First-level supremum and chordal-increment tail bounds**:
  `abs_weierstrassCos_sub_weierstrassCosTrunc_le`,
  `abs_weierstrassCos_increment_sub_trunc_le`,
  `abs_weierstrassSin_sub_weierstrassSinTrunc_le`,
  `abs_weierstrassSin_increment_sub_trunc_le`,
  `norm_weierstrassVec_sub_weierstrassVecTrunc_le`,
  `norm_weierstrassVec_increment_sub_trunc_le`,
  `norm_weierstrassSinVec_sub_weierstrassSinVecTrunc_le`,
  `norm_weierstrassSinVec_increment_sub_trunc_le`.
- **Sharp non-convergence in $C^\alpha([0, 1], \mathbb{R}^d)$**:
  `nnHolderNorm_weierstrassCos_sub_trunc_ge_of_odd`,
  `nnHolderNorm_weierstrassCos_sub_trunc_ge_of_even`,
  `not_tendsto_nnHolderNorm_weierstrassCos_sub_trunc`,
  `not_tendsto_nnHolderNorm_weierstrassVec_sub_trunc`.

## Source correspondence

- Prop. 3.1 (`\label{prop:Holder-continuity}`, lines 206–219): `weierstrassHolderConst`,
  `holderWith_weierstrassCosTrunc`, `holderWith_weierstrassCos`,
  `holderWith_weierstrassCosAB`, `memHolder_weierstrassCos_Icc_one`,
  `memHolder_weierstrassVec_of_le`, `nnHolderNorm_weierstrassVecTrunc_le_of_le`.
- Sec. 3 first-level supremum tail bound (`\label{eq:sup-first}`, lines 412–414):
  `abs_weierstrassCos_sub_weierstrassCosTrunc_le`,
  `norm_weierstrassVec_increment_sub_trunc_le`,
  `norm_weierstrassSinVec_increment_sub_trunc_le`.
- Prop. 3.7 (`\label{proposition:ref-1}`, lines 429–467):
  `nnHolderNorm_weierstrassCos_sub_trunc_ge_of_odd`,
  `nnHolderNorm_weierstrassCos_sub_trunc_ge_of_even`,
  `not_tendsto_nnHolderNorm_weierstrassCos_sub_trunc`,
  `not_tendsto_nnHolderNorm_weierstrassVec_sub_trunc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2304_11646

open RoughPath

private lemma rpow_neg_natCast_mul (b : ℕ) (α : ℝ) (n : ℕ) :
    (b : ℝ) ^ (-(n : ℝ) * α) = ((b : ℝ) ^ (-α)) ^ n := by
  rw [show -(n : ℝ) * α = (-α) * (n : ℝ) by ring, Real.rpow_mul (Nat.cast_nonneg b),
    Real.rpow_natCast]

private lemma rpow_neg_lt_one {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    (b : ℝ) ^ (-α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < b by omega)) (neg_lt_zero.mpr hα)

private lemma rpow_neg_pos {b : ℕ} (hb : 2 ≤ b) (α : ℝ) : 0 < (b : ℝ) ^ (-α) :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < b by omega)) (-α)

private lemma summable_pow_mul_bounded {a : ℝ} (ha : |a| < 1) {g : ℕ → ℝ}
    (hg : ∀ n, |g n| ≤ 1) : Summable fun n : ℕ ↦ a ^ n * g n :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg a) ha) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) n) (hg n)

private lemma abs_tsum_pow_tail_le {a : ℝ} (ha : |a| < 1) {g : ℕ → ℝ} (hg : ∀ k, |g k| ≤ 1)
    (N : ℕ) : |∑' k : ℕ, a ^ (N + 1 + k) * g k| ≤ (|a| / (1 - |a|)) * |a| ^ N := by
  have hmaj : Summable fun k : ℕ ↦ |a| ^ (N + 1) * |a| ^ k :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left (|a| ^ (N + 1))
  have hbound : ∀ k : ℕ, ‖a ^ (N + 1 + k) * g k‖ ≤ |a| ^ (N + 1) * |a| ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) k) (hg k))
      (pow_nonneg (abs_nonneg a) (N + 1))
  have hs := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc
    |∑' k : ℕ, a ^ (N + 1 + k) * g k| ≤ ∑' k : ℕ, ‖a ^ (N + 1 + k) * g k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, |a| ^ (N + 1) * |a| ^ k := hs.tsum_le_tsum hbound hmaj
    _ = |a| ^ (N + 1) * (1 - |a|)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg a) ha]
    _ = (|a| / (1 - |a|)) * |a| ^ N := by rw [pow_succ]; ring

private lemma euclid_norm_le_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ ∑ i : Fin d, |u.ofLp i| := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _,
    (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u.ofLp i))⟩

/-! ### 1. Global $\alpha$-Hölder continuity and uniform truncation bounds -/

/-- Explicit global $\alpha$-Hölder constant
$\frac{\pi b}{b^{1 - \alpha} - 1} + \frac{2}{1 - b^{-\alpha}}$ (clamped to $\mathbb{R}_{\ge 0}$)
for the Weierstrass series and all its partial sums when $b \ge 2$ and $0 < \alpha < 1$. -/
noncomputable def weierstrassHolderConst (b : ℕ) (α : ℝ) : ℝ≥0 :=
  Real.toNNReal (Real.pi * (b : ℝ) / ((b : ℝ) ^ (1 - α) - 1) + 2 / (1 - (b : ℝ) ^ (-α)))

theorem weierstrassHolderConst_def (b : ℕ) (α : ℝ) :
    weierstrassHolderConst b α =
      Real.toNNReal (Real.pi * (b : ℝ) / ((b : ℝ) ^ (1 - α) - 1) + 2 / (1 - (b : ℝ) ^ (-α))) := rfl

private lemma coe_weierstrassHolderConst {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (weierstrassHolderConst b α : ℝ) =
      Real.pi * (b : ℝ) / ((b : ℝ) ^ (1 - α) - 1) + 2 / (1 - (b : ℝ) ^ (-α)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hq : 0 < (b : ℝ) ^ (1 - α) - 1 := sub_pos.mpr (Real.one_lt_rpow hb1 (sub_pos.mpr hα1))
  have hr : 0 < 1 - (b : ℝ) ^ (-α) := sub_pos.mpr (rpow_neg_lt_one hb hα0)
  have hpi : 0 < Real.pi := Real.pi_pos
  exact Real.coe_toNNReal _ (by positivity)

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  rw [geom_sum_eq hr1.ne, show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
    rw [div_eq_div_iff hrm1 h1mr.ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) h1mr.le

private lemma holderWith_of_forall_norm_sub_le {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {C γ : ℝ≥0} {f : X → E}
    (h : ∀ t s : X, ‖f t - f s‖ ≤ (C : ℝ) * dist t s ^ (γ : ℝ)) : HolderWith C γ f := by
  intro t s
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [coe_nndist, dist_eq_norm, NNReal.coe_mul, NNReal.coe_rpow] using h t s

private lemma abs_sum_weierstrass_trunc_sub_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {φ : ℝ → ℝ} (hφ_bdd : ∀ x, |φ x| ≤ 1)
    (hφ_lip : ∀ x y, |φ x - φ y| ≤ |x - y|) (N : ℕ) (t s : ℝ) :
    |(∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) * φ ((b : ℝ) ^ n * Real.pi * t)) -
      (∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) * φ ((b : ℝ) ^ n * Real.pi * s))| ≤
      (weierstrassHolderConst b α : ℝ) * |t - s| ^ α := by
  set δ : ℝ := |t - s|
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  set r : ℝ := (b : ℝ) ^ (-α)
  have hr0 : 0 < r := rpow_neg_pos hb α
  have hr1 : r < 1 := rpow_neg_lt_one hb hα0
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  set q : ℝ := (b : ℝ) ^ (1 - α)
  have hq1 : 1 < q := Real.one_lt_rpow hb1 (sub_pos.mpr hα1)
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst_eq := coe_weierstrassHolderConst hb hα0 hα1
  have hterm_bdd : ∀ x y : ℝ, |φ x - φ y| ≤ 2 := fun x y ↦
    (abs_sub _ _).trans ((add_le_add (hφ_bdd x) (hφ_bdd y)).trans_eq (by norm_num))
  rw [← Finset.sum_sub_distrib]
  have htri : |∑ n ∈ Finset.range (N + 1),
      ((b : ℝ) ^ (-(n : ℝ) * α) * φ ((b : ℝ) ^ n * Real.pi * t) -
        (b : ℝ) ^ (-(n : ℝ) * α) * φ ((b : ℝ) ^ n * Real.pi * s))| ≤
      ∑ n ∈ Finset.range (N + 1),
        r ^ n * |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
      rw [← mul_sub, abs_mul, rpow_neg_natCast_mul, abs_of_pos (pow_pos hr0 n)]
  refine htri.trans ?_
  rcases eq_or_lt_of_le (abs_nonneg _ : 0 ≤ δ) with hδ_eq | hδ_pos
  · rw [sub_eq_zero.mp (abs_eq_zero.mp hδ_eq.symm)]
    simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero]; positivity
  · rcases le_or_gt 1 δ with hδ_ge1 | hδ_lt1
    · have hsum2 : ∑ n ∈ Finset.range (N + 1),
          r ^ n * |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| ≤
          2 / (1 - r) := by
        calc
          _ ≤ (∑ n ∈ Finset.range (N + 1), r ^ n) * 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun n _ ↦
              mul_le_mul_of_nonneg_left (hterm_bdd _ _) (pow_nonneg hr0.le n)
          _ ≤ (1 / (1 - r)) * 2 :=
            mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hr0.le hr1 (N + 1)) zero_le_two
          _ = 2 / (1 - r) := by ring
      calc
        _ ≤ (2 / (1 - r)) * 1 := by linarith
        _ ≤ (weierstrassHolderConst b α : ℝ) * δ ^ α := by
          rw [hconst_eq]
          exact mul_le_mul (by linarith [div_nonneg (mul_nonneg hpi.le hb0.le) hqm1.le])
            (Real.one_le_rpow hδ_ge1 hα0.le) zero_le_one (by positivity)
    · have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
      change 0 < δ at hδ_pos; set x : ℝ := -Real.log δ / Real.log (b : ℝ)
      have hx_pos : 0 < x := div_pos (neg_pos.mpr (Real.log_neg hδ_pos hδ_lt1)) hlogb
      set K : ℕ := ⌊x⌋₊
      have hδ_upper : δ ≤ (b : ℝ) ^ (-(K : ℝ)) := by
        have h1 := (le_div_iff₀ hlogb).mp (Nat.floor_le hx_pos.le)
        rw [← Real.exp_log hδ_pos, Real.rpow_def_of_pos hb0]
        exact Real.exp_le_exp.mpr (by linarith)
      have hδ_lower : (b : ℝ) ^ (-((K : ℝ) + 1)) ≤ δ := by
        have h1 := (div_lt_iff₀ hlogb).mp (Nat.lt_floor_add_one x)
        rw [← Real.exp_log hδ_pos, Real.rpow_def_of_pos hb0]
        exact Real.exp_le_exp.mpr (by linarith)
      have hbK_δ : (b : ℝ) ^ K * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hδ_upper (pow_nonneg hb0.le K)).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero])
      have hrK1_le : r ^ (K + 1) ≤ δ ^ α := by
        calc
          r ^ (K + 1) = ((b : ℝ) ^ (-((K : ℝ) + 1))) ^ α := by
            dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
            congr 1; push_cast; ring
          _ ≤ δ ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hb0.le _) hδ_lower hα0.le
      have hq_eq : q = (b : ℝ) * r := by
        dsimp [q, r]; rw [show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add hb0, Real.rpow_one]
      rw [(Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun n ↦ n ≤ K) _).symm]
      have hbulk : ∑ n ∈ (Finset.range (N + 1)).filter (· ≤ K),
          r ^ n * |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| ≤
          (Real.pi * (b : ℝ) / (q - 1)) * δ ^ α := by
        have hsub : (Finset.range (N + 1)).filter (· ≤ K) ⊆ Finset.range (K + 1) := fun n hn ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2)
        have h1 : ∑ n ∈ (Finset.range (N + 1)).filter (· ≤ K),
            r ^ n * |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| ≤
            (∑ n ∈ Finset.range (K + 1), q ^ n) * (Real.pi * δ) := by
          rw [Finset.sum_mul]
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (Finset.sum_le_sum fun n _ ↦ ?_)
          have hlip_n : |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| ≤
              (b : ℝ) ^ n * (Real.pi * δ) :=
            (hφ_lip _ _).trans_eq (by
              rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hb0.le n),
                abs_of_pos hpi, mul_assoc])
          calc
            _ ≤ r ^ n * ((b : ℝ) ^ n * (Real.pi * δ)) :=
              mul_le_mul_of_nonneg_left hlip_n (pow_nonneg hr0.le n)
            _ = q ^ n * (Real.pi * δ) := by rw [hq_eq, mul_pow]; ring
        have hgeom_q : ∑ n ∈ Finset.range (K + 1), q ^ n ≤ q ^ (K + 1) / (q - 1) := by
          rw [geom_sum_eq hq1.ne']; exact div_le_div_of_nonneg_right (by linarith) hqm1.le
        have hqK1_δ : q ^ (K + 1) * δ ≤ (b : ℝ) * δ ^ α := by
          calc
            q ^ (K + 1) * δ = (b : ℝ) * ((b : ℝ) ^ K * δ) * r ^ (K + 1) := by
              rw [hq_eq, mul_pow, pow_succ']; ring
            _ ≤ (b : ℝ) * 1 * δ ^ α := mul_le_mul
                (mul_le_mul_of_nonneg_left hbK_δ hb0.le) hrK1_le (pow_nonneg hr0.le _)
                (by positivity)
            _ = (b : ℝ) * δ ^ α := by ring
        calc
          _ ≤ (q ^ (K + 1) / (q - 1)) * (Real.pi * δ) :=
              h1.trans (mul_le_mul_of_nonneg_right hgeom_q (by positivity))
          _ = (Real.pi / (q - 1)) * (q ^ (K + 1) * δ) := by ring
          _ ≤ (Real.pi / (q - 1)) * ((b : ℝ) * δ ^ α) :=
              mul_le_mul_of_nonneg_left hqK1_δ (by positivity)
          _ = (Real.pi * (b : ℝ) / (q - 1)) * δ ^ α := by ring
      have htail : ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬ n ≤ K),
          r ^ n * |φ ((b : ℝ) ^ n * Real.pi * t) - φ ((b : ℝ) ^ n * Real.pi * s)| ≤
          (2 / (1 - r)) * δ ^ α := by
        rcases le_or_gt (N + 1) (K + 1) with hNK | hKN
        · have hempty : (Finset.range (N + 1)).filter (fun n ↦ ¬ n ≤ K) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun n hn hnot ↦ by
              have hn' := Finset.mem_range.mp hn; omega
          rw [hempty, Finset.sum_empty]; positivity
        · have hfilter_eq : (Finset.range (N + 1)).filter (fun n ↦ ¬ n ≤ K) =
              Finset.Ico (K + 1) (N + 1) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilter_eq]
          calc
            _ ≤ ∑ n ∈ Finset.Ico (K + 1) (N + 1), r ^ n * 2 :=
              Finset.sum_le_sum fun n _ ↦
                mul_le_mul_of_nonneg_left (hterm_bdd _ _) (pow_nonneg hr0.le n)
            _ = (2 * r ^ (K + 1)) * ∑ m ∈ Finset.range (N + 1 - (K + 1)), r ^ m := by
              rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
            _ ≤ (2 * δ ^ α) * (1 / (1 - r)) := mul_le_mul
                (mul_le_mul_of_nonneg_left hrK1_le zero_le_two)
                (geom_sum_le_inv_one_sub hr0.le hr1 _)
                (Finset.sum_nonneg fun m _ ↦ pow_nonneg hr0.le m) (by positivity)
            _ = (2 / (1 - r)) * δ ^ α := by ring
      exact (add_le_add hbulk htail).trans_eq (by rw [hconst_eq]; ring)

/-- Uniform global $\alpha$-Hölder bound on `weierstrassCosTrunc b α N` across all $N$. -/
theorem holderWith_weierstrassCosTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (N : ℕ) : HolderWith (weierstrassHolderConst b α) ⟨α, hα0.le⟩ (weierstrassCosTrunc b α N) :=
  holderWith_of_forall_norm_sub_le fun t s ↦ by
    change |weierstrassCosTrunc b α N t - weierstrassCosTrunc b α N s| ≤
      (weierstrassHolderConst b α : ℝ) * |t - s| ^ α
    rw [weierstrassCosTrunc_def, weierstrassCosTrunc_def]
    exact abs_sum_weierstrass_trunc_sub_le hb hα0 hα1 Real.abs_cos_le_one Real.abs_cos_sub_cos_le
      N t s

/-- Global $\alpha$-Hölder continuity of `weierstrassCos b α` on $\mathbb{R}$. -/
theorem holderWith_weierstrassCos {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HolderWith (weierstrassHolderConst b α) ⟨α, hα0.le⟩ (weierstrassCos b α) :=
  holderWith_of_forall_norm_sub_le fun t s ↦ le_of_tendsto
    (((tendsto_weierstrassCosTrunc hb hα0 t).sub (tendsto_weierstrassCosTrunc hb hα0 s)).norm)
    (Filter.Eventually.of_forall fun N ↦ by
      change |weierstrassCosTrunc b α N t - weierstrassCosTrunc b α N s| ≤
        (weierstrassHolderConst b α : ℝ) * |t - s| ^ α
      rw [weierstrassCosTrunc_def, weierstrassCosTrunc_def]
      exact abs_sum_weierstrass_trunc_sub_le hb hα0 hα1 Real.abs_cos_le_one
        Real.abs_cos_sub_cos_le N t s)

/-- Uniform global $\alpha$-Hölder bound on `weierstrassSinTrunc b α N` across all $N$. -/
theorem holderWith_weierstrassSinTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (N : ℕ) : HolderWith (weierstrassHolderConst b α) ⟨α, hα0.le⟩ (weierstrassSinTrunc b α N) :=
  holderWith_of_forall_norm_sub_le fun t s ↦ by
    change |weierstrassSinTrunc b α N t - weierstrassSinTrunc b α N s| ≤
      (weierstrassHolderConst b α : ℝ) * |t - s| ^ α
    rw [weierstrassSinTrunc_def, weierstrassSinTrunc_def]
    exact abs_sum_weierstrass_trunc_sub_le hb hα0 hα1 Real.abs_sin_le_one Real.abs_sin_sub_sin_le
      N t s

/-- Global $\alpha$-Hölder continuity of `weierstrassSin b α` on $\mathbb{R}$. -/
theorem holderWith_weierstrassSin {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HolderWith (weierstrassHolderConst b α) ⟨α, hα0.le⟩ (weierstrassSin b α) :=
  holderWith_of_forall_norm_sub_le fun t s ↦ le_of_tendsto
    (((tendsto_weierstrassSinTrunc hb hα0 t).sub (tendsto_weierstrassSinTrunc hb hα0 s)).norm)
    (Filter.Eventually.of_forall fun N ↦ by
      change |weierstrassSinTrunc b α N t - weierstrassSinTrunc b α N s| ≤
        (weierstrassHolderConst b α : ℝ) * |t - s| ^ α
      rw [weierstrassSinTrunc_def, weierstrassSinTrunc_def]
      exact abs_sum_weierstrass_trunc_sub_le hb hα0 hα1 Real.abs_sin_le_one
        Real.abs_sin_sub_sin_le N t s)

/-- Global $\alpha$-Hölder continuity of `weierstrassCosAB a b` for $0 < a < 1$, $b \ge 2$,
and $a b > 1$, with $\alpha = -\log a / \log b$. -/
theorem holderWith_weierstrassCosAB {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℕ} (hb : 2 ≤ b)
    (hab : 1 < a * (b : ℝ)) :
    HolderWith (weierstrassHolderConst b (-Real.log a / Real.log (b : ℝ)))
      ⟨-Real.log a / Real.log (b : ℝ), (weierstrass_param_equiv ha0 ha1 hb hab).1.1.le⟩
      (weierstrassCosAB a b) := fun x y ↦ by
  rw [← congrFun (weierstrassCos_neg_log_div_log ha0 hb) x,
    ← congrFun (weierstrassCos_neg_log_div_log ha0 hb) y]
  exact holderWith_weierstrassCos hb (weierstrass_param_equiv ha0 ha1 hb hab).1.1
    (weierstrass_param_equiv ha0 ha1 hb hab).1.2 x y

/-- For $b \ge 2$ and $0 < \alpha < 1$, $W_{b, \alpha} \in C^\alpha([0, T], \mathbb{R})$. -/
theorem memHolder_weierstrassCos_Icc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (T : ℝ) : MemHolder ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassCos b α)) :=
  ⟨weierstrassHolderConst b α, fun x y ↦ holderWith_weierstrassCos hb hα0 hα1 x.1 y.1⟩

/-- For $b \ge 2$ and $0 < \alpha < 1$, $W_{b, \alpha} \in C^\alpha([0, 1], \mathbb{R})$. -/
theorem memHolder_weierstrassCos_Icc_one {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    MemHolder ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassCos b α)) :=
  memHolder_weierstrassCos_Icc hb hα0 hα1 1

/-- For $0 < a < 1$, $b \ge 2$, and $a b > 1$, $W_{a, b} \in C^\alpha([0, T], \mathbb{R})$ with
$\alpha = -\log a / \log b$. -/
theorem memHolder_weierstrassCosAB_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℕ} (hb : 2 ≤ b)
    (hab : 1 < a * (b : ℝ)) (T : ℝ) :
    MemHolder ⟨-Real.log a / Real.log (b : ℝ), (weierstrass_param_equiv ha0 ha1 hb hab).1.1.le⟩
      ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassCosAB a b)) :=
  ⟨weierstrassHolderConst b (-Real.log a / Real.log (b : ℝ)),
    fun x y ↦ holderWith_weierstrassCosAB ha0 ha1 hb hab x.1 y.1⟩

/-- For $0 < a < 1$, $b \ge 2$, and $a b > 1$, $W_{a, b} \in C^\alpha([0, 1], \mathbb{R})$ with
$\alpha = -\log a / \log b$. -/
theorem memHolder_weierstrassCosAB_Icc_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℕ}
    (hb : 2 ≤ b) (hab : 1 < a * (b : ℝ)) :
    MemHolder ⟨-Real.log a / Real.log (b : ℝ), (weierstrass_param_equiv ha0 ha1 hb hab).1.1.le⟩
      ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassCosAB a b)) :=
  memHolder_weierstrassCosAB_Icc ha0 ha1 hb hab 1

/-- For $b \ge 2$ and $0 < \alpha < 1$, `weierstrassSin b α` belongs to
$C^\alpha([0, T], \mathbb{R})$. -/
theorem memHolder_weierstrassSin_Icc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (T : ℝ) : MemHolder ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassSin b α)) :=
  ⟨weierstrassHolderConst b α, fun x y ↦ holderWith_weierstrassSin hb hα0 hα1 x.1 y.1⟩

private lemma holderWith_restrict_of_le {C : ℝ≥0} {α : ℝ} (hα0 : 0 ≤ α) {T : ℝ} (hT : 0 ≤ T)
    {β : ℝ≥0} (hβα : (β : ℝ) ≤ α) {f : ℝ → ℝ} (hf : HolderWith C ⟨α, hα0⟩ f) :
    HolderWith (C * (Real.toNNReal T) ^ (α - (β : ℝ))) β ((Set.Icc (0 : ℝ) T).domRestrict f) := by
  have hr : HolderWith C ⟨α, hα0⟩ ((Set.Icc (0 : ℝ) T).domRestrict f) := fun x y ↦ hf x.1 y.1
  exact holderWith_restrict_iff_twoParamHolderWith.mpr
    (twoParamHolderWith_of_le_Icc hT (NNReal.coe_le_coe.mp hβα)
      (holderWith_restrict_iff_twoParamHolderWith.mp hr))

/-- Uniform `nnHolderNorm` bound on `weierstrassCosTrunc` on $[0, T]$ at exponent $\alpha$. -/
theorem nnHolderNorm_weierstrassCosTrunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (T : ℝ) (N : ℕ) :
    nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassCosTrunc b α N)) ≤
      weierstrassHolderConst b α :=
  HolderWith.nnholderNorm_le fun x y ↦ holderWith_weierstrassCosTrunc hb hα0 hα1 N x.1 y.1

/-- Uniform `nnHolderNorm` bound on `weierstrassSinTrunc` on $[0, T]$ at exponent $\alpha$. -/
theorem nnHolderNorm_weierstrassSinTrunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (T : ℝ) (N : ℕ) :
    nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassSinTrunc b α N)) ≤
      weierstrassHolderConst b α :=
  HolderWith.nnholderNorm_le fun x y ↦ holderWith_weierstrassSinTrunc hb hα0 hα1 N x.1 y.1

/-- Uniform `nnHolderNorm` bound on `weierstrassCosTrunc` on $[0, T]$ at $\beta \le \alpha$. -/
theorem nnHolderNorm_weierstrassCosTrunc_le_of_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0} (hβα : (β : ℝ) ≤ α) (N : ℕ) :
    nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassCosTrunc b α N)) ≤
      weierstrassHolderConst b α * (Real.toNNReal T) ^ (α - (β : ℝ)) :=
  (holderWith_restrict_of_le hα0.le hT hβα
    (holderWith_weierstrassCosTrunc hb hα0 hα1 N)).nnholderNorm_le

/-- Uniform `nnHolderNorm` bound on `weierstrassSinTrunc` on $[0, T]$ at $\beta \le \alpha$. -/
theorem nnHolderNorm_weierstrassSinTrunc_le_of_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0} (hβα : (β : ℝ) ≤ α) (N : ℕ) :
    nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassSinTrunc b α N)) ≤
      weierstrassHolderConst b α * (Real.toNNReal T) ^ (α - (β : ℝ)) :=
  (holderWith_restrict_of_le hα0.le hT hβα
    (holderWith_weierstrassSinTrunc hb hα0 hα1 N)).nnholderNorm_le

private lemma holderWith_toLp_of_coord {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    {C : Fin d → ℝ≥0} {α : Fin d → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hβ : ∀ i, (β : ℝ) ≤ α i)
    {f : Fin d → ℝ → ℝ} (hf : ∀ i, HolderWith (C i) ⟨α i, hα0 i⟩ (f i)) :
    HolderWith (∑ i : Fin d, C i * (Real.toNNReal T) ^ (α i - (β : ℝ))) β
      ((Set.Icc (0 : ℝ) T).domRestrict fun t ↦ WithLp.toLp 2 fun i ↦ f i t) := by
  have hcoord : ∀ i, HolderWith (C i * (Real.toNNReal T) ^ (α i - (β : ℝ))) β
      ((Set.Icc (0 : ℝ) T).domRestrict (f i)) := fun i ↦ by
    have hr : HolderWith (C i) ⟨α i, hα0 i⟩ ((Set.Icc (0 : ℝ) T).domRestrict (f i)) :=
      fun x y ↦ hf i x.1 y.1
    exact holderWith_restrict_iff_twoParamHolderWith.mpr
      (twoParamHolderWith_of_le_Icc hT (NNReal.coe_le_coe.mp (hβ i))
        (holderWith_restrict_iff_twoParamHolderWith.mp hr))
  refine holderWith_restrict_iff_twoParamHolderWith.mpr (twoParamHolderWith_iff.mpr fun s t ↦ ?_)
  calc
    ‖(WithLp.toLp 2 fun i ↦ f i t) - (WithLp.toLp 2 fun i ↦ f i s)‖
        ≤ ∑ i : Fin d, |f i t - f i s| := euclid_norm_le_sum _
    _ ≤ ∑ i : Fin d, ((C i * (Real.toNNReal T) ^ (α i - (β : ℝ)) : ℝ≥0) : ℝ) *
          dist s t ^ (β : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.norm_eq_abs] using
          (holderWith_restrict_iff_twoParamHolderWith.mp (hcoord i)) s t
    _ = ((∑ i : Fin d, C i * (Real.toNNReal T) ^ (α i - (β : ℝ)) : ℝ≥0) : ℝ) *
          dist s t ^ (β : ℝ) := by rw [NNReal.coe_sum, Finset.sum_mul]

/-- Explicit $\beta$-Hölder bound on `weierstrassVec` on $[0, T]$ for $\beta \le \alpha_i$. -/
theorem holderWith_weierstrassVec_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) :
    HolderWith (∑ i : Fin d, weierstrassHolderConst (b i) (α i) *
      (Real.toNNReal T) ^ (α i - (β : ℝ))) β
      ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassVec d b α)) :=
  holderWith_toLp_of_coord hT (fun i ↦ (hα i).1.le) hβ fun i ↦
    holderWith_weierstrassCos (hb i) (hα i).1 (hα i).2

/-- Membership `MemHolder β` of `weierstrassVec` on $[0, T]$ for $\beta \le \alpha_i$. -/
theorem memHolder_weierstrassVec_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) :
    MemHolder β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassVec d b α)) :=
  (holderWith_weierstrassVec_of_le hb hα hT hβ).memHolder

/-- Uniform $N$-independent $\beta$-Hölder bound on `weierstrassVecTrunc` on $[0, T]$. -/
theorem holderWith_weierstrassVecTrunc_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) (N : ℕ) :
    HolderWith (∑ i : Fin d, weierstrassHolderConst (b i) (α i) *
      (Real.toNNReal T) ^ (α i - (β : ℝ))) β
      ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassVecTrunc d b α N)) :=
  holderWith_toLp_of_coord hT (fun i ↦ (hα i).1.le) hβ fun i ↦
    holderWith_weierstrassCosTrunc (hb i) (hα i).1 (hα i).2 N

/-- Uniform $N$-independent `nnHolderNorm` bound on `weierstrassVecTrunc` on $[0, T]$. -/
theorem nnHolderNorm_weierstrassVecTrunc_le_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) (N : ℕ) :
    nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassVecTrunc d b α N)) ≤
      ∑ i : Fin d, weierstrassHolderConst (b i) (α i) *
        (Real.toNNReal T) ^ (α i - (β : ℝ)) :=
  (holderWith_weierstrassVecTrunc_of_le hb hα hT hβ N).nnholderNorm_le

/-- Membership `MemHolder β` of `weierstrassSinVec` on $[0, T]$ for $\beta \le \alpha_i$. -/
theorem memHolder_weierstrassSinVec_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) :
    MemHolder β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassSinVec d b α)) :=
  (holderWith_toLp_of_coord hT (fun i ↦ (hα i).1.le) hβ fun i ↦
    holderWith_weierstrassSin (hb i) (hα i).1 (hα i).2).memHolder

/-- Uniform $N$-independent `nnHolderNorm` bound on `weierstrassSinVecTrunc`. -/
theorem nnHolderNorm_weierstrassSinVecTrunc_le_of_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {T : ℝ} (hT : 0 ≤ T) {β : ℝ≥0}
    (hβ : ∀ i, (β : ℝ) ≤ α i) (N : ℕ) :
    nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (weierstrassSinVecTrunc d b α N)) ≤
      ∑ i : Fin d, weierstrassHolderConst (b i) (α i) *
        (Real.toNNReal T) ^ (α i - (β : ℝ)) :=
  (holderWith_toLp_of_coord hT (fun i ↦ (hα i).1.le) hβ fun i ↦
    holderWith_weierstrassSinTrunc (hb i) (hα i).1 (hα i).2 N).nnholderNorm_le

/-! ### 2. First-level supremum and chordal-increment tail bounds -/

private lemma abs_tsum_tail_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) {g : ℕ → ℝ}
    (hg : ∀ k, |g k| ≤ 1) (N : ℕ) :
    |∑' k : ℕ, (b : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * α) * g k| ≤
      ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * (b : ℝ) ^ (-(N : ℝ) * α) := by
  have hr0 : 0 < (b : ℝ) ^ (-α) := rpow_neg_pos hb α
  have ha : |(b : ℝ) ^ (-α)| < 1 := by rw [abs_of_pos hr0]; exact rpow_neg_lt_one hb hα
  simpa only [← rpow_neg_natCast_mul, abs_of_pos hr0] using abs_tsum_pow_tail_le ha hg N

/-- Uniform supremum tail bound $|W_{b, \alpha}(t) - W_{b, \alpha, N}(t)| \le
\frac{b^{-\alpha}}{1 - b^{-\alpha}} b^{-N\alpha}$. -/
theorem abs_weierstrassCos_sub_weierstrassCosTrunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (t : ℝ) :
    |weierstrassCos b α t - weierstrassCosTrunc b α N t| ≤
      ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * (b : ℝ) ^ (-(N : ℝ) * α) := by
  rw [weierstrassCos_sub_weierstrassCosTrunc hb hα N t]
  exact abs_tsum_tail_le hb hα (fun _ ↦ Real.abs_cos_le_one _) N

/-- Uniform chordal-increment tail bound $|(W_{b, \alpha}(t) - W_{b, \alpha}(s)) -
(W_{b, \alpha, N}(t) - W_{b, \alpha, N}(s))| \le \frac{2 b^{-\alpha}}{1 - b^{-\alpha}}
b^{-N\alpha}$. -/
theorem abs_weierstrassCos_increment_sub_trunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (s t : ℝ) :
    |(weierstrassCos b α t - weierstrassCos b α s) -
        (weierstrassCosTrunc b α N t - weierstrassCosTrunc b α N s)| ≤
      2 * ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * (b : ℝ) ^ (-(N : ℝ) * α) := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans
    ((add_le_add (abs_weierstrassCos_sub_weierstrassCosTrunc_le hb hα N t)
      (abs_weierstrassCos_sub_weierstrassCosTrunc_le hb hα N s)).trans_eq (by ring))

/-- Uniform supremum tail bound for `weierstrassSin` and `weierstrassSinTrunc`. -/
theorem abs_weierstrassSin_sub_weierstrassSinTrunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (t : ℝ) :
    |weierstrassSin b α t - weierstrassSinTrunc b α N t| ≤
      ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * (b : ℝ) ^ (-(N : ℝ) * α) := by
  rw [weierstrassSin_sub_weierstrassSinTrunc hb hα N t]
  exact abs_tsum_tail_le hb hα (fun _ ↦ Real.abs_sin_le_one _) N

/-- Uniform chordal-increment tail bound for `weierstrassSin` and `weierstrassSinTrunc`. -/
theorem abs_weierstrassSin_increment_sub_trunc_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (s t : ℝ) :
    |(weierstrassSin b α t - weierstrassSin b α s) -
        (weierstrassSinTrunc b α N t - weierstrassSinTrunc b α N s)| ≤
      2 * ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * (b : ℝ) ^ (-(N : ℝ) * α) := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans
    ((add_le_add (abs_weierstrassSin_sub_weierstrassSinTrunc_le hb hα N t)
      (abs_weierstrassSin_sub_weierstrassSinTrunc_le hb hα N s)).trans_eq (by ring))

/-- Euclidean tail bound on `weierstrassVec d b α t - weierstrassVecTrunc d b α N t`. -/
theorem norm_weierstrassVec_sub_weierstrassVecTrunc_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (N : ℕ) (t : ℝ) :
    ‖weierstrassVec d b α t - weierstrassVecTrunc d b α N t‖ ≤ ∑ i : Fin d,
      ((b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) * (b i : ℝ) ^ (-(N : ℝ) * α i) :=
  (euclid_norm_le_sum _).trans <| Finset.sum_le_sum fun i _ ↦
    abs_weierstrassCos_sub_weierstrassCosTrunc_le (hb i) (hα i) N t

/-- Euclidean chordal-increment tail bound on `(weierstrassVec - weierstrassVecTrunc)`. -/
theorem norm_weierstrassVec_increment_sub_trunc_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (N : ℕ) (s t : ℝ) :
    ‖(weierstrassVec d b α t - weierstrassVec d b α s) -
        (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N s)‖ ≤ 2 * ∑ i : Fin d,
      ((b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) * (b i : ℝ) ^ (-(N : ℝ) * α i) := by
  rw [Finset.mul_sum]; refine (euclid_norm_le_sum _).trans <| Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, weierstrassVec_apply, weierstrassVecTrunc_apply, mul_assoc] using
    abs_weierstrassCos_increment_sub_trunc_le (hb i) (hα i) N s t

/-- Euclidean tail bound on `weierstrassSinVec d b α t - weierstrassSinVecTrunc d b α N t`. -/
theorem norm_weierstrassSinVec_sub_weierstrassSinVecTrunc_le {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (N : ℕ) (t : ℝ) :
    ‖weierstrassSinVec d b α t - weierstrassSinVecTrunc d b α N t‖ ≤ ∑ i : Fin d,
      ((b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) * (b i : ℝ) ^ (-(N : ℝ) * α i) :=
  (euclid_norm_le_sum _).trans <| Finset.sum_le_sum fun i _ ↦
    abs_weierstrassSin_sub_weierstrassSinTrunc_le (hb i) (hα i) N t

/-- Euclidean chordal-increment tail bound on `(weierstrassSinVec - weierstrassSinVecTrunc)`. -/
theorem norm_weierstrassSinVec_increment_sub_trunc_le {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (N : ℕ) (s t : ℝ) :
    ‖(weierstrassSinVec d b α t - weierstrassSinVec d b α s) -
        (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N s)‖ ≤ 2 * ∑ i : Fin d,
      ((b i : ℝ) ^ (-α i) / (1 - (b i : ℝ) ^ (-α i))) * (b i : ℝ) ^ (-(N : ℝ) * α i) := by
  rw [Finset.mul_sum]; refine (euclid_norm_le_sum _).trans <| Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, weierstrassSinVec_apply, weierstrassSinVecTrunc_apply, mul_assoc]
    using abs_weierstrassSin_increment_sub_trunc_le (hb i) (hα i) N s t

/-! ### 3. Non-convergence of partial sums in $C^\alpha([0, 1], \mathbb{R}^d)$ -/

private lemma memHolder_weierstrassCos_sub_trunc_Icc_one {b : ℕ} (hb : 2 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    MemHolder ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
      (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r)) := by
  have h1 := memHolder_restrict_iff_memTwoParamHolder.mp
    (memHolder_weierstrassCos_Icc_one hb hα0 hα1)
  have htrunc : MemHolder ⟨α, hα0.le⟩
      ((Set.Icc (0 : ℝ) 1).domRestrict (weierstrassCosTrunc b α N)) :=
    ⟨weierstrassHolderConst b α, fun x y ↦ holderWith_weierstrassCosTrunc hb hα0 hα1 N x.1 y.1⟩
  have h2 := memHolder_restrict_iff_memTwoParamHolder.mp htrunc
  refine memHolder_restrict_iff_memTwoParamHolder.mpr ?_
  have heq : (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      (weierstrassCos b α st.2 - weierstrassCosTrunc b α N st.2) -
        (weierstrassCos b α st.1 - weierstrassCosTrunc b α N st.1)) =
      (fun st ↦ weierstrassCos b α st.2 - weierstrassCos b α st.1) -
        (fun st ↦ weierstrassCosTrunc b α N st.2 - weierstrassCosTrunc b α N st.1) :=
    funext fun st ↦ sub_sub_sub_comm _ _ _ _
  rw [heq]; exact h1.sub h2

private lemma le_coe_nnHolderNorm_restrict {T : ℝ} {γ : ℝ≥0} {f : ℝ → ℝ}
    (hf : MemHolder γ ((Set.Icc (0 : ℝ) T).domRestrict f)) {s t : Set.Icc (0 : ℝ) T}
    (hd : 0 < dist s t ^ (γ : ℝ)) :
    |f t - f s| / dist s t ^ (γ : ℝ) ≤
      (nnHolderNorm γ ((Set.Icc (0 : ℝ) T).domRestrict f) : ℝ) := by
  rw [nnHolderNorm_restrict_eq_nnTwoParamHolderNorm hf, div_le_iff₀ hd, ← Real.norm_eq_abs]
  exact (memHolder_restrict_iff_memTwoParamHolder.mp hf).twoParamHolderWith_nnTwoParamHolderNorm s t

private lemma inv_pow_mem_Icc_one {b : ℕ} (hb : 2 ≤ b) (M : ℕ) :
    ((b : ℝ) ^ M)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hb1)⟩

private lemma inv_pow_rpow_eq (b M : ℕ) (α : ℝ) :
    (((b : ℝ) ^ M)⁻¹) ^ α = (b : ℝ) ^ (-(M : ℝ) * α) := by
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  rw [Real.inv_rpow (pow_nonneg hb0 M), ← Real.rpow_natCast, ← Real.rpow_mul hb0,
    ← Real.rpow_neg hb0, neg_mul_eq_neg_mul]

private lemma tail_diff_at_inv_pow {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (N M : ℕ) :
    (weierstrassCos b α ((b : ℝ) ^ M)⁻¹ - weierstrassCosTrunc b α N ((b : ℝ) ^ M)⁻¹) -
      (weierstrassCos b α 0 - weierstrassCosTrunc b α N 0) =
      ∑' k : ℕ, ((b : ℝ) ^ (-α)) ^ (N + 1 + k) *
        (Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ M)⁻¹) - 1) := by
  set r : ℝ := (b : ℝ) ^ (-α)
  have hr0 : 0 < r := rpow_neg_pos hb α
  have ha : |r| < 1 := by rw [abs_of_pos hr0]; exact rpow_neg_lt_one hb hα0
  rw [weierstrassCos_sub_weierstrassCosTrunc hb hα0 N ((b : ℝ) ^ M)⁻¹,
    weierstrassCos_sub_weierstrassCosTrunc hb hα0 N 0]
  have hs1 : Summable fun k : ℕ ↦ (b : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * α) *
      Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ M)⁻¹) := by
    simpa only [rpow_neg_natCast_mul, pow_add, mul_assoc] using
      ((summable_pow_mul_bounded ha fun _ ↦ Real.abs_cos_le_one _).mul_left (r ^ (N + 1)))
  have hs2 : Summable fun k : ℕ ↦ (b : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * α) *
      Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * 0) := by
    simpa only [rpow_neg_natCast_mul, pow_add, mul_assoc] using
      ((summable_pow_mul_bounded ha fun _ ↦ Real.abs_cos_le_one _).mul_left (r ^ (N + 1)))
  rw [← hs1.tsum_sub hs2]; congr 1; ext k
  rw [mul_zero, Real.cos_zero, rpow_neg_natCast_mul, mul_sub, mul_one]

private lemma le_nnHolderNorm_at_inv_pow {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (N M : ℕ) {c : ℝ} (hc : 0 < c)
    (hsum : ∑' k : ℕ, ((b : ℝ) ^ (-α)) ^ (N + 1 + k) *
      (Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ M)⁻¹) - 1) =
        -c * ((b : ℝ) ^ (-α)) ^ M) :
    c ≤ (nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
      (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r)) : ℝ) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr0 : 0 < (b : ℝ) ^ (-α) := rpow_neg_pos hb α
  have hF := memHolder_weierstrassCos_sub_trunc_Icc_one hb hα0 hα1 N
  let s : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨((b : ℝ) ^ M)⁻¹, inv_pow_mem_Icc_one hb M⟩
  have hd_rpow : dist s t ^ α = ((b : ℝ) ^ (-α)) ^ M := by
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq,
      show (t : ℝ) - (s : ℝ) = ((b : ℝ) ^ M)⁻¹ - 0 from rfl,
      sub_zero, abs_of_pos (inv_pos.mpr (pow_pos hb0 M)), inv_pow_rpow_eq b M α,
      rpow_neg_natCast_mul]
  have hd_pos : 0 < dist s t ^ ((⟨α, hα0.le⟩ : ℝ≥0) : ℝ) := by
    change 0 < dist s t ^ α; rw [hd_rpow]; exact pow_pos hr0 M
  have hquot : |(weierstrassCos b α t - weierstrassCosTrunc b α N t) -
      (weierstrassCos b α s - weierstrassCosTrunc b α N s)| /
      dist s t ^ ((⟨α, hα0.le⟩ : ℝ≥0) : ℝ) = c := by
    change |(weierstrassCos b α ((b : ℝ) ^ M)⁻¹ - weierstrassCosTrunc b α N ((b : ℝ) ^ M)⁻¹) -
      (weierstrassCos b α 0 - weierstrassCosTrunc b α N 0)| / dist s t ^ α = c
    rw [tail_diff_at_inv_pow hb hα0 N M, hsum, hd_rpow, neg_mul, abs_neg, abs_mul,
      abs_of_pos hc, abs_of_pos (pow_pos hr0 M), mul_div_cancel_right₀ _ (pow_pos hr0 M).ne']
  rw [← hquot]; exact le_coe_nnHolderNorm_restrict hF hd_pos

/-- Odd-$b$ lower bound on the $\alpha$-Hölder norm of $W_{b, \alpha} - W_{b, \alpha, N}$ on
$[0, 1]$: $\|W_{b, \alpha} - W_{b, \alpha, N}\|_\alpha \ge
\frac{2 b^{-\alpha}}{1 - b^{-\alpha}}$. -/
theorem nnHolderNorm_weierstrassCos_sub_trunc_ge_of_odd {b : ℕ} (hb_odd : Odd b) (hb : 2 ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    2 * (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α)) ≤
      (nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
        (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r)) : ℝ) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set r : ℝ := (b : ℝ) ^ (-α)
  have hr0 : 0 < r := rpow_neg_pos hb α
  have hr1 : r < 1 := rpow_neg_lt_one hb hα0
  refine le_nnHolderNorm_at_inv_pow hb hα0 hα1 N N
    (div_pos (mul_pos zero_lt_two hr0) (sub_pos.mpr hr1)) ?_
  have hcos_odd : ∀ k : ℕ,
      Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ N)⁻¹) = -1 := fun k ↦ by
    have hcancel : (b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ N)⁻¹ =
        (b : ℝ) ^ (k + 1) * Real.pi := by
      rw [show N + 1 + k = N + (k + 1) by omega, pow_add]; field_simp [(pow_pos hb0 N).ne']
    obtain ⟨q, hq⟩ := hb_odd.pow (n := k + 1)
    have harg : (b : ℝ) ^ (k + 1) * Real.pi = Real.pi + (q : ℤ) * (2 * Real.pi) := by
      rw [← Nat.cast_pow, hq]; push_cast; ring
    rw [hcancel, harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hterm : (fun k : ℕ ↦ ((b : ℝ) ^ (-α)) ^ (N + 1 + k) *
      (Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ N)⁻¹) - 1)) =
      fun k : ℕ ↦ (-2 * r ^ (N + 1)) * r ^ k := by
    ext k; change r ^ (N + 1 + k) * _ = _; rw [hcos_odd k, pow_add]; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, pow_succ]; ring

/-- Even-$b$ lower bound on the $\alpha$-Hölder norm of $W_{b, \alpha} - W_{b, \alpha, N}$ on
$[0, 1]$: $\|W_{b, \alpha} - W_{b, \alpha, N}\|_\alpha \ge 2$. -/
theorem nnHolderNorm_weierstrassCos_sub_trunc_ge_of_even {b : ℕ} (hb_even : Even b) (hb : 2 ≤ b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (2 : ℝ) ≤ (nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
      (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r)) : ℝ) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set r : ℝ := (b : ℝ) ^ (-α)
  have hr0 : 0 < r := rpow_neg_pos hb α
  have hr1 : r < 1 := rpow_neg_lt_one hb hα0
  refine le_nnHolderNorm_at_inv_pow hb hα0 hα1 N (N + 1) zero_lt_two ?_
  have hcos_cancel : ∀ k : ℕ,
      (b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹ = (b : ℝ) ^ k * Real.pi := fun k ↦ by
    rw [pow_add]; field_simp [(pow_pos hb0 (N + 1)).ne']
  have hcos_succ : ∀ m : ℕ, Real.cos ((b : ℝ) ^ (m + 1) * Real.pi) = 1 := fun m ↦ by
    obtain ⟨q, hq⟩ := hb_even
    have harg : (b : ℝ) ^ (m + 1) * Real.pi = 0 + ((b ^ m * q : ℕ) : ℤ) * (2 * Real.pi) := by
      rw [← Nat.cast_pow, pow_succ, hq]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  change (∑' k : ℕ, r ^ (N + 1 + k) *
    (Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹) - 1)) = -2 * r ^ (N + 1)
  have hs_tail : Summable fun k : ℕ ↦ r ^ (N + 1 + k) *
      (Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹) - 1) := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one hr0.le hr1).mul_left (r ^ (N + 1))).mul_right 2) fun k ↦ ?_
    have hc1 := Real.abs_cos_le_one ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹)
    have hc2 : |Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹) - 1| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_one]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 (N + 1 + k)), pow_add]
    exact (mul_le_mul_of_nonneg_left hc2 (mul_nonneg (pow_nonneg hr0.le (N + 1))
      (pow_nonneg hr0.le k)))
  rw [hs_tail.tsum_eq_zero_add]
  have h0 : r ^ (N + 1 + 0) *
      (Real.cos ((b : ℝ) ^ (N + 1 + 0) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹) - 1) =
      -2 * r ^ (N + 1) := by
    rw [hcos_cancel 0, pow_zero, one_mul, Real.cos_pi, add_zero]; ring
  have hsucc : (∑' m : ℕ, r ^ (N + 1 + (m + 1)) *
      (Real.cos ((b : ℝ) ^ (N + 1 + (m + 1)) * Real.pi * ((b : ℝ) ^ (N + 1))⁻¹) - 1)) = 0 := by
    convert tsum_zero with m
    rw [hcos_cancel (m + 1), hcos_succ m, sub_self, mul_zero]
  rw [h0, hsucc, add_zero]

/-- Scalar non-convergence in $C^\alpha([0, 1], \mathbb{R})$: for $b \ge 2$ and $0 < \alpha < 1$,
$\|W_{b, \alpha} - W_{b, \alpha, N}\|_\alpha$ does not tend to $0$ as $N \to \infty$. -/
theorem not_tendsto_nnHolderNorm_weierstrassCos_sub_trunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ Filter.Tendsto (fun N ↦ nnHolderNorm ⟨α, hα0.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
        (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r))) Filter.atTop (𝓝 0) := by
  intro htend
  have htend_r := NNReal.tendsto_coe.mpr htend
  have ⟨c, hc0, hge⟩ : ∃ c : ℝ, 0 < c ∧ ∀ N, c ≤ (nnHolderNorm ⟨α, hα0.le⟩
      ((Set.Icc (0 : ℝ) 1).domRestrict
        (fun r ↦ weierstrassCos b α r - weierstrassCosTrunc b α N r)) : ℝ) := by
    rcases Nat.even_or_odd b with h_even | h_odd
    · exact ⟨2, zero_lt_two, nnHolderNorm_weierstrassCos_sub_trunc_ge_of_even h_even hb hα0 hα1⟩
    · exact ⟨2 * (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α)),
        div_pos (mul_pos zero_lt_two (rpow_neg_pos hb α)) (sub_pos.mpr (rpow_neg_lt_one hb hα0)),
        nnHolderNorm_weierstrassCos_sub_trunc_ge_of_odd h_odd hb hα0 hα1⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_r (c / 2) (half_pos hc0)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
  linarith [hge N]

/-- Vector non-convergence in $C^{\alpha_{\min}}([0, 1], \mathbb{R}^d)$: for $d \ge 1$, $b_i \ge 2$,
$0 < \alpha_i < 1$, and $\alpha_{\min} = \min_i \alpha_i$, the partial sums $W_N$ do not converge
to $W$ in the $\alpha_{\min}$-Hölder seminorm on $[0, 1]$. -/
theorem not_tendsto_nnHolderNorm_weierstrassVec_sub_trunc (d : ℕ) [NeZero d] {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) :
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    have hα_min0 : 0 ≤ α_min :=
      (Finset.le_inf'_iff Finset.univ_nonempty α).mpr fun i _ ↦ (hα i).1.le
    ¬ Filter.Tendsto (fun N ↦ nnHolderNorm ⟨α_min, hα_min0⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
        (fun r ↦ weierstrassVec d b α r - weierstrassVecTrunc d b α N r))) Filter.atTop (𝓝 0) := by
  intro α_min hα_min0 htend
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  have hβ_le : ∀ i : Fin d, ((⟨α_min, hα_min0⟩ : ℝ≥0) : ℝ) ≤ α i := fun i ↦
    Finset.inf'_le α (Finset.mem_univ i)
  have hcoord_le : ∀ N : ℕ,
      (nnHolderNorm ⟨α i₀, (hα i₀).1.le⟩ ((Set.Icc (0 : ℝ) 1).domRestrict fun r ↦
        weierstrassCos (b i₀) (α i₀) r - weierstrassCosTrunc (b i₀) (α i₀) N r) : ℝ) ≤
      (nnHolderNorm ⟨α_min, hα_min0⟩ ((Set.Icc (0 : ℝ) 1).domRestrict fun r ↦
        weierstrassVec d b α r - weierstrassVecTrunc d b α N r) : ℝ) := fun N ↦ by
    have h1 := memHolder_restrict_iff_memTwoParamHolder.mp
      (memHolder_weierstrassVec_of_le hb hα zero_le_one hβ_le)
    have h2 := memHolder_restrict_iff_memTwoParamHolder.mp
      (holderWith_weierstrassVecTrunc_of_le hb hα zero_le_one hβ_le N).memHolder
    have heq : (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        (weierstrassVec d b α st.2 - weierstrassVecTrunc d b α N st.2) -
          (weierstrassVec d b α st.1 - weierstrassVecTrunc d b α N st.1)) =
        (fun st ↦ weierstrassVec d b α st.2 - weierstrassVec d b α st.1) -
          (fun st ↦ weierstrassVecTrunc d b α N st.2 - weierstrassVecTrunc d b α N st.1) :=
      funext fun st ↦ sub_sub_sub_comm _ _ _ _
    have hmem_vec : MemHolder ⟨α_min, hα_min0⟩ ((Set.Icc (0 : ℝ) 1).domRestrict
        fun r ↦ weierstrassVec d b α r - weierstrassVecTrunc d b α N r) :=
      memHolder_restrict_iff_memTwoParamHolder.mpr (by rw [heq]; exact h1.sub h2)
    rw [show (⟨α i₀, (hα i₀).1.le⟩ : ℝ≥0) = ⟨α_min, hα_min0⟩ from Subtype.ext hi₀.symm,
      nnHolderNorm_restrict_eq_nnTwoParamHolderNorm hmem_vec]
    refine NNReal.coe_le_coe.mpr <| HolderWith.nnholderNorm_le
      (holderWith_restrict_iff_twoParamHolderWith.mpr (twoParamHolderWith_iff.mpr fun s t ↦ ?_))
    exact (PiLp.norm_apply_le _ i₀).trans
      ((memHolder_restrict_iff_memTwoParamHolder.mp
        hmem_vec).twoParamHolderWith_nnTwoParamHolderNorm s t)
  exact not_tendsto_nnHolderNorm_weierstrassCos_sub_trunc (hb i₀) (hα i₀).1 (hα i₀).2
    (NNReal.tendsto_coe.mp (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _) hcoord_le
      ((NNReal.continuous_coe.continuousAt.tendsto).comp htend)))

end Papers.arxiv_2304_11646
