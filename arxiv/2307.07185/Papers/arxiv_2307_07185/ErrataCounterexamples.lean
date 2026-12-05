module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea, "Conic
   cancellation laws and some applications", arXiv:2307.07185, https://arxiv.org/abs/2307.07185.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.SetOptimization.ConeCompact

import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Finite-Dimensional Conic Cancellation Counterexamples

Explicit counterexamples in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` ordered by the regular canonical
rotated second-order cone `ProperCone.rotatedSecondOrderCone ℝ` disproving the unguarded
finite-dimensional conic Rådström cancellation statement of `arXiv:2307.07185v1`:

1. **Counterexample 1 (closed convex `B`, unbounded `K`-compact `C`)**:
   `errataA`, `errataBClosed`, `errataCSeq`, and `pr_Rad_finit_counterexample_closed`, together
   with `errata_induction_step_counterexample` exhibiting a supporting hyperplane slice whose
   pullback cone fails sequential compactness.
2. **Counterexample 2 (bounded convex `B`, unbounded `K`-compact `C`)**:
   `errataBBdd`, `errataCBdd`, and `pr_Rad_finit_counterexample_bounded`.

## Main declarations

- `Papers.arxiv_2307_07185.errataA`, `Papers.arxiv_2307_07185.errataA_def`,
  `Papers.arxiv_2307_07185.mem_errataA_iff`.
- `Papers.arxiv_2307_07185.errataBClosed`, `Papers.arxiv_2307_07185.errataBClosed_def`,
  `Papers.arxiv_2307_07185.mem_errataBClosed_iff`.
- `Papers.arxiv_2307_07185.errataCSeq`, `Papers.arxiv_2307_07185.errataCSeq_def`,
  `Papers.arxiv_2307_07185.mem_errataCSeq_iff`.
- `Papers.arxiv_2307_07185.pr_Rad_finit_counterexample_closed`,
  `Papers.arxiv_2307_07185.errata_induction_step_counterexample`.
- `Papers.arxiv_2307_07185.errataBBdd`, `Papers.arxiv_2307_07185.errataBBdd_def`,
  `Papers.arxiv_2307_07185.mem_errataBBdd_iff`.
- `Papers.arxiv_2307_07185.errataCBdd`, `Papers.arxiv_2307_07185.errataCBdd_def`,
  `Papers.arxiv_2307_07185.mem_errataCBdd_iff`.
- `Papers.arxiv_2307_07185.pr_Rad_finit_counterexample_bounded`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.07185v1`):
- `\label{pr_Rad_finit}` (lines 623–732): counterexamples to unguarded finite-dimensional conic
  cancellation (`pr_Rad_finit_counterexample_closed`, `pr_Rad_finit_counterexample_bounded`) and
  failure of the hyperplane induction step (`errata_induction_step_counterexample`).

## Formalization Notes

In `main.tex` (`arXiv:2307.07185v1`), `\label{pr_Rad_finit}`
(lines 623–732) claims that in finite dimension, `C` being `K`-sequentially compact suffices for
`A + C ⊆ C + B + K` to imply `A ⊆ convexHull ℝ B + K`. Because `C` need not be norm-bounded, the
hyperplane slice step (lines 711–731) fails along tangential boundary faces of non-polyhedral
cones such as `ProperCone.rotatedSecondOrderCone ℝ`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2307_07185

private lemma rot_ext {x y : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)}
    (h₀ : x.fst.fst = y.fst.fst) (h₂ : x.fst.snd = y.fst.snd) (h₁ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective (Prod.ext h₀ h₂)) h₁)

private lemma norm_rot_fst_fst (r : ℝ) :
    ‖(WithLp.toLp 2 (WithLp.toLp 2 (r, (0 : ℝ)), (0 : ℝ)) :
      WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))‖ = |r| := by
  have hsq :
      ‖(WithLp.toLp 2 (WithLp.toLp 2 (r, (0 : ℝ)), (0 : ℝ)) :
        WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))‖ ^ 2 = |r| ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.toLp 2 (r, (0 : ℝ)), (0 : ℝ)) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)), abs_nonneg r]

/-! ### Counterexample 1: closed convex `B` and `K`-compact `C` -/

/-- Singleton `{0}` in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` for the cancellation counterexamples. -/
def errataA : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) := {0}

/-- Definitional equality for `errataA`. -/
lemma errataA_def : errataA = {(0 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))} := rfl

/-- Membership characterization for `errataA`. -/
@[simp, grind =] lemma mem_errataA_iff {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)} :
    x ∈ errataA ↔ x = 0 := .rfl

/-- Closed convex set `{((u, v), y) | u = 0 ∧ y < 0 ∧ 1 ≤ y * v}` in
`WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)`. -/
def errataBClosed : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  {x | x.fst.fst = 0 ∧ x.snd < 0 ∧ 1 ≤ x.snd * x.fst.snd}

/-- Definitional equality for `errataBClosed`. -/
lemma errataBClosed_def :
    errataBClosed = {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) |
      x.fst.fst = 0 ∧ x.snd < 0 ∧ 1 ≤ x.snd * x.fst.snd} := rfl

/-- Membership characterization for `errataBClosed`. -/
@[simp, grind =] lemma mem_errataBClosed_iff {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)} :
    x ∈ errataBClosed ↔ x.fst.fst = 0 ∧ x.snd < 0 ∧ 1 ≤ x.snd * x.fst.snd := .rfl

/-- Unbounded `ProperCone.rotatedSecondOrderCone ℝ`-compact sequence
`{0} ∪ {((0, (n + 1)⁴ / 2), n + 1)}` in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)`. -/
noncomputable def errataCSeq : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  {0} ∪ Set.range fun n : ℕ ↦
    WithLp.toLp 2 (WithLp.toLp 2 (0, (((n + 1 : ℕ) : ℝ) ^ 4) / 2), ((n + 1 : ℕ) : ℝ))

/-- Definitional equality for `errataCSeq`. -/
lemma errataCSeq_def :
    errataCSeq = {0} ∪ Set.range fun n : ℕ ↦
      WithLp.toLp 2 (WithLp.toLp 2 (0, (((n + 1 : ℕ) : ℝ) ^ 4) / 2), ((n + 1 : ℕ) : ℝ)) := rfl

/-- Membership characterization for `errataCSeq`. -/
@[simp, grind =] lemma mem_errataCSeq_iff {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)} :
    x ∈ errataCSeq ↔ x = 0 ∨ ∃ n : ℕ,
      WithLp.toLp 2 (WithLp.toLp 2 (0, (((n + 1 : ℕ) : ℝ) ^ 4) / 2), ((n + 1 : ℕ) : ℝ)) = x :=
  .rfl

/-- `errataA` is nonempty. -/
theorem errataA_nonempty : errataA.Nonempty := ⟨0, rfl⟩

/-- `errataBClosed` is nonempty. -/
theorem errataBClosed_nonempty : errataBClosed.Nonempty := by
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (0, -1), -1), ?_⟩
  simp [mem_errataBClosed_iff]

/-- `errataBClosed` is closed in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)`. -/
theorem isClosed_errataBClosed : IsClosed errataBClosed := by
  have heq : errataBClosed =
      {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) | x.fst.fst = 0} ∩
        ({x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) | x.snd ≤ 0} ∩
          {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) | 1 ≤ x.snd * x.fst.snd}) := by
    ext x
    simp only [mem_errataBClosed_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
    refine lt_of_le_of_ne h1 fun h0 ↦ ?_
    rw [h0, zero_mul] at h2
    linarith
  rw [heq]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop)))

/-- `errataBClosed` is convex. -/
theorem convex_errataBClosed : Convex ℝ errataBClosed := by
  rintro x hx y hy a b ha hb hab
  simp only [mem_errataBClosed_iff, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
    WithLp.smul_snd, smul_eq_mul] at hx hy ⊢
  have hx1 : x.snd < 0 := hx.2.1
  have hy1 : y.snd < 0 := hy.2.1
  have hcomb1 : a * x.snd + b * y.snd < 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab]; linarith
    · linarith [mul_neg_of_pos_of_neg ha_pos hx1, mul_nonpos_of_nonneg_of_nonpos hb hy1.le]
  let u := -x.snd
  let v := -x.fst.snd
  let u' := -y.snd
  let v' := -y.fst.snd
  have hu : 0 < u := neg_pos.mpr hx1
  have hu' : 0 < u' := neg_pos.mpr hy1
  have huv_ge : 1 ≤ u * v := by simpa [u, v] using hx.2.2
  have huv'_ge : 1 ≤ u' * v' := by simpa [u', v'] using hy.2.2
  have hv : 0 < v := by
    by_contra hv_le; push Not at hv_le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.le hv_le]
  have hv' : 0 < v' := by
    by_contra hv'_le; push Not at hv'_le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu'.le hv'_le]
  have hcross_sq : 4 ≤ (u * v' + u' * v) ^ 2 := by
    have hprod : 1 ≤ (u * v) * (u' * v') := by nlinarith
    nlinarith [sq_nonneg (u * v' - u' * v)]
  have hcross : 2 ≤ u * v' + u' * v := by
    have hnn : 0 ≤ u * v' + u' * v := by positivity
    nlinarith [sq_nonneg (u * v' + u' * v - 2)]
  refine ⟨by simp [hx.1, hy.1], hcomb1, ?_⟩
  have hprod_eq : (a * x.snd + b * y.snd) * (a * x.fst.snd + b * y.fst.snd) =
      a ^ 2 * (u * v) + b ^ 2 * (u' * v') + a * b * (u * v' + u' * v) := by
    dsimp [u, v, u', v']; ring
  rw [hprod_eq]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

private lemma errataCSeq_pt_sub_cone_mem {n : ℕ} :
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    (WithLp.toLp 2 (WithLp.toLp 2 (1 / m ^ 2, m ^ 4 / 2), m) :
      WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈ ProperCone.rotatedSecondOrderCone ℝ := by
  intro m
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  have hm : 0 < m := by positivity
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  refine ⟨by positivity, by positivity, ?_⟩
  have heq : 2 * (1 / m ^ 2) * (m ^ 4 / 2) = m ^ 2 := by
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  linarith

/-- `errataCSeq` is `ProperCone.rotatedSecondOrderCone ℝ`-compact. -/
theorem isKCompact_errataCSeq : (ProperCone.rotatedSecondOrderCone ℝ).IsKCompact errataCSeq := by
  refine ⟨⟨0, Set.mem_union_left _ rfl⟩, fun 𝒰 hopen hcov ↦ ?_⟩
  obtain ⟨U₀, hU₀, u₀, hu₀, k₀, hk₀, hu₀k₀⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_union_left _ rfl))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hopen U₀ hU₀).mem_nhds hu₀)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  let p : ℕ → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) := fun n ↦
    WithLp.toLp 2 (WithLp.toLp 2 (0, (((n + 1 : ℕ) : ℝ) ^ 4) / 2), ((n + 1 : ℕ) : ℝ))
  have hp_mem : ∀ n, p n ∈ errataCSeq := fun n ↦ Set.mem_union_right _ ⟨n, rfl⟩
  choose U_fn hU_fn_mem hU_fn_cov using fun n ↦ Set.mem_iUnion₂.mp (hcov (hp_mem n))
  refine ⟨insert U₀ (U_fn '' (Finset.range N : Set ℕ)), ?_,
    ((Finset.range N).finite_toSet.image U_fn).insert U₀, fun y hy ↦ ?_⟩
  · rintro U (rfl | ⟨n, -, rfl⟩)
    · exact hU₀
    · exact hU_fn_mem n
  · rcases hy with rfl | ⟨n, rfl⟩
    · exact Set.mem_iUnion₂.mpr ⟨U₀, Set.mem_insert _ _, u₀, hu₀, k₀, hk₀, hu₀k₀⟩
    · by_cases hn : n < N
      · exact Set.mem_iUnion₂.mpr
          ⟨U_fn n, Set.mem_insert_of_mem _ ⟨n, Finset.mem_range.mpr hn, rfl⟩, hU_fn_cov n⟩
      · have hNn : N ≤ n := Nat.le_of_not_lt hn
        let m : ℝ := ((n + 1 : ℕ) : ℝ)
        have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hm_pos : 0 < m := by linarith
        have hm_gt : 1 / r < m := by
          dsimp [m]; exact hN.trans_le (by exact_mod_cast Nat.le_trans hNn (Nat.le_succ n))
        have hm_inv : 1 / m ^ 2 < r := by
          have h1 : 1 / m ^ 2 ≤ 1 / m := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
            nlinarith
          have h2 : 1 / m < r :=
            (div_lt_iff₀ hm_pos).mpr (((div_lt_iff₀ hr).mp hm_gt).trans_eq (mul_comm _ _))
          exact h1.trans_lt h2
        let k_n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
          WithLp.toLp 2 (WithLp.toLp 2 (1 / m ^ 2, m ^ 4 / 2), m)
        have hk_n : k_n ∈ ProperCone.rotatedSecondOrderCone ℝ := errataCSeq_pt_sub_cone_mem
        let v : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
          WithLp.toLp 2 (WithLp.toLp 2 (-(1 / m ^ 2), 0), 0)
        have hv_norm : ‖v‖ < r := by
          rw [norm_rot_fst_fst, abs_neg, abs_of_nonneg (by positivity)]
          exact hm_inv
        have hu_mem : u₀ + v ∈ U₀ := hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hv_norm)
        have heq_sum : (u₀ + v) + (k₀ + k_n) = p n := by
          have hvp : v + k_n = p n := rot_ext (by simp [v, k_n, p])
            (by simp [v, k_n, p, m]) (by simp [v, k_n, p, m])
          dsimp only at hu₀k₀
          calc (u₀ + v) + (k₀ + k_n) = (u₀ + k₀) + (v + k_n) := by abel
            _ = 0 + p n := by rw [hu₀k₀, hvp]
            _ = p n := zero_add _
        exact Set.mem_iUnion₂.mpr ⟨U₀, Set.mem_insert _ _, u₀ + v, hu_mem, k₀ + k_n,
          (ProperCone.rotatedSecondOrderCone ℝ).add_mem hk₀ hk_n, heq_sum⟩

/-- `errataCSeq` is `ProperCone.rotatedSecondOrderCone ℝ`-sequentially compact. -/
theorem isKSeqCompact_errataCSeq :
    (ProperCone.rotatedSecondOrderCone ℝ).IsKSeqCompact errataCSeq :=
  isKCompact_errataCSeq.isKSeqCompact

/-- The sum `errataA + errataCSeq` is contained in
`errataCSeq + errataBClosed + ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem errataA_add_errataCSeq_subset :
    errataA + errataCSeq ⊆
      errataCSeq + errataBClosed + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
  rintro _ ⟨a, ha, c, hc, rfl⟩
  obtain rfl : a = 0 := ha
  dsimp only
  rw [zero_add]
  rcases hc with rfl | ⟨n, rfl⟩
  · refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (0, 1 / 2), 1) +
        WithLp.toLp 2 (WithLp.toLp 2 (0, -1), -1),
      Set.add_mem_add (Set.mem_union_right _ ⟨0, by norm_num⟩) ?_,
      WithLp.toLp 2 (WithLp.toLp 2 (0, 1 / 2), 0), ?_, ?_⟩
    · simp [mem_errataBClosed_iff]
    · rw [SetLike.mem_coe, ProperCone.mem_rotatedSecondOrderCone_iff]; norm_num
    · exact rot_ext (by simp) (by norm_num) (by norm_num)
  · let m : ℝ := ((n + 1 : ℕ) : ℝ)
    let p_next : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (0, ((((n + 1) + 1 : ℕ) : ℝ) ^ 4) / 2),
        (((n + 1) + 1 : ℕ) : ℝ))
    let b : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (0, (m ^ 4 - (m + 1) ^ 4) / 2), -1)
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hb : b ∈ errataBClosed := by
      simp only [mem_errataBClosed_iff, b, WithLp.toLp_fst, WithLp.toLp_snd]
      refine ⟨trivial, by norm_num, ?_⟩
      nlinarith [sq_nonneg m]
    refine ⟨p_next + b, Set.add_mem_add (Set.mem_union_right _ ⟨n + 1, rfl⟩) hb,
      0, (ProperCone.rotatedSecondOrderCone ℝ).zero_mem, ?_⟩
    dsimp only
    rw [add_zero]
    exact rot_ext (by simp [p_next, b]) (by simp [p_next, b, m]; ring) (by simp [p_next, b])

/-- `errataA` is not contained in
`convexHull ℝ errataBClosed + ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem not_errataA_subset_convexHull_errataBClosed_add_cone :
    ¬ errataA ⊆ convexHull ℝ errataBClosed + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
  intro hsub
  have h0 : (0 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈
      errataBClosed + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
    rw [← convex_errataBClosed.convexHull_eq]
    exact hsub rfl
  obtain ⟨b, hb, k, hk, hbk⟩ := Set.mem_add.mp h0
  have hk_eq : k = -b := eq_neg_of_add_eq_zero_right hbk
  rw [hk_eq, SetLike.mem_coe, ProperCone.mem_rotatedSecondOrderCone_iff] at hk
  simp only [mem_errataBClosed_iff] at hb
  simp only [WithLp.neg_fst, WithLp.neg_snd, hb.1, neg_zero, mul_zero, zero_mul, norm_neg,
    Real.norm_eq_abs, sq_abs] at hk
  have hb1_0 : b.snd = 0 := by nlinarith [hk.2.2]
  linarith [hb.2.1]

/-- Combined counterexample showing `ProperCone.rotatedSecondOrderCone ℝ`-sequential compactness
alone does not yield finite-dimensional conic cancellation even for closed convex `B`. -/
theorem pr_Rad_finit_counterexample_closed :
    (ProperCone.rotatedSecondOrderCone ℝ).IsRegular ∧
      errataA.Nonempty ∧ errataBClosed.Nonempty ∧
      IsClosed errataBClosed ∧ Convex ℝ errataBClosed ∧
      (ProperCone.rotatedSecondOrderCone ℝ).IsKCompact errataCSeq ∧
      (ProperCone.rotatedSecondOrderCone ℝ).IsKSeqCompact errataCSeq ∧
      errataA + errataCSeq ⊆
        errataCSeq + errataBClosed + (ProperCone.rotatedSecondOrderCone ℝ : Set _) ∧
      ¬ errataA ⊆ convexHull ℝ errataBClosed + (ProperCone.rotatedSecondOrderCone ℝ : Set _) :=
  ⟨ProperCone.isRegular_rotatedSecondOrderCone, errataA_nonempty, errataBClosed_nonempty,
    isClosed_errataBClosed, convex_errataBClosed, isKCompact_errataCSeq,
    isKSeqCompact_errataCSeq, errataA_add_errataCSeq_subset,
    not_errataA_subset_convexHull_errataBClosed_add_cone⟩

/-- Hyperplane-slice counterexample for the induction step: for
`x₀ = WithLp.toLp 2 (WithLp.toLp 2 (1, 0), 0)`, `x₀ ≠ 0`, `x₀` pairs nonnegatively with
`ProperCone.rotatedSecondOrderCone ℝ`, and `errataCSeq` lies inside `(span ℝ {x₀})ᗮ`, yet the
slice of `errataCSeq` fails sequential compactness relative to the comap cone. -/
theorem errata_induction_step_counterexample :
    let x₀ : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) := WithLp.toLp 2 (WithLp.toLp 2 (1, 0), 0)
    x₀ ≠ 0 ∧
      (∀ k ∈ ProperCone.rotatedSecondOrderCone ℝ, 0 ≤ ⟪x₀, k⟫_ℝ) ∧
      errataCSeq ⊆ ((Submodule.span ℝ {x₀})ᗮ : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) ∧
      ¬ ((ProperCone.rotatedSecondOrderCone ℝ).comap
          ((Submodule.span ℝ {x₀})ᗮ).subtypeL).IsKSeqCompact
          (((Submodule.span ℝ {x₀})ᗮ).subtypeL ⁻¹' errataCSeq) := by
  intro x₀
  let Z : Submodule ℝ (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) := (Submodule.span ℝ {x₀})ᗮ
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ↦ v.fst.fst) h0
    simp [x₀] at h
  have hinner_eq : ∀ v : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ), ⟪x₀, v⟫_ℝ = v.fst.fst := fun v ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [x₀]
  have hx₀_dual : ∀ k ∈ ProperCone.rotatedSecondOrderCone ℝ, 0 ≤ ⟪x₀, k⟫_ℝ := fun k hk ↦ by
    rw [hinner_eq]
    exact (ProperCone.mem_rotatedSecondOrderCone_iff.mp hk).1
  have hCZ : errataCSeq ⊆ (Z : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) := by
    intro c hc
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, hinner_eq]
    rcases hc with rfl | ⟨n, rfl⟩
    · simp
    · simp
  refine ⟨hx₀_ne, hx₀_dual, hCZ, fun hseq ↦ ?_⟩
  let a : ℕ → Z := fun n ↦
    ⟨WithLp.toLp 2 (WithLp.toLp 2 (0, (((n + 1 : ℕ) : ℝ) ^ 4) / 2), ((n + 1 : ℕ) : ℝ)),
      hCZ (Set.mem_union_right _ ⟨n, rfl⟩)⟩
  have ha : ∀ n, a n ∈ Z.subtypeL ⁻¹' errataCSeq := fun n ↦ Set.mem_union_right _ ⟨n, rfl⟩
  obtain ⟨c, hc, u, -, φ, hφ, hconv⟩ := hseq.2 a ha
  have hc1 : ∀ n, ((c n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))).snd = 0 := fun n ↦ by
    have hcZ : (c n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈ Z := (c n).2
    have h0 : ((c n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))).fst.fst = 0 := by
      rw [← hinner_eq, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hcZ x₀ (Submodule.subset_span rfl)
    have hcK : (c n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈
        ProperCone.rotatedSecondOrderCone ℝ := hc n
    rw [ProperCone.mem_rotatedSecondOrderCone_iff, h0] at hcK
    have hsq : ((c n : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))).snd ^ 2 ≤ 0 := by
      simpa [Real.norm_eq_abs, sq_abs] using hcK.2.2
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  let eval1 : Z → ℝ := fun v ↦ (v : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)).snd
  have hcont_eval1 : Continuous eval1 := by dsimp [eval1]; fun_prop
  have hlim : Tendsto (fun n ↦ ((φ n + 1 : ℕ) : ℝ)) atTop (𝓝 (eval1 u)) := by
    have hcont := (hcont_eval1.tendsto u).comp hconv
    refine hcont.congr fun n ↦ ?_
    simp [eval1, a, hc1 (φ n)]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (lt_add_one (eval1 u))))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (eval1 u + 1)
  let n := max N₀ N₁
  have h1 : ((φ n + 1 : ℕ) : ℝ) < eval1 u + 1 := hN₀ n (le_max_left _ _)
  have h2 : eval1 u + 1 < ((n + 1 : ℕ) : ℝ) :=
    hN₁.trans_le (by exact_mod_cast Nat.le_trans (le_max_right N₀ N₁) (Nat.le_succ n))
  have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (hφ.id_le n)
  linarith

/-! ### Counterexample 2: bounded convex `B` and `K`-compact `C` -/

/-- Bounded convex set `{((u, v), y) | u = 0 ∧ -1 ≤ y ∧ y < 0 ∧ v = -1}` in
`WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)`. -/
def errataBBdd : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  {x | x.fst.fst = 0 ∧ -1 ≤ x.snd ∧ x.snd < 0 ∧ x.fst.snd = -1}

/-- Definitional equality for `errataBBdd`. -/
lemma errataBBdd_def :
    errataBBdd = {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) |
      x.fst.fst = 0 ∧ -1 ≤ x.snd ∧ x.snd < 0 ∧ x.fst.snd = -1} := rfl

/-- Membership characterization for `errataBBdd`. -/
@[simp, grind =] lemma mem_errataBBdd_iff {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)} :
    x ∈ errataBBdd ↔ x.fst.fst = 0 ∧ -1 ≤ x.snd ∧ x.snd < 0 ∧ x.fst.snd = -1 := .rfl

/-- Spiral sequence in `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` paired with `errataBBdd`. -/
noncomputable def errataCBdd : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :=
  Set.range fun q : Σ m : ℕ, Fin ((m + 1) ^ 3) ↦
    WithLp.toLp 2 (WithLp.toLp 2 (0, (∑ i ∈ Finset.range q.1, ((i + 1 : ℕ) : ℝ) ^ 3) +
      (q.2.1 : ℝ)), (q.1 : ℝ) + (q.2.1 : ℝ) / ((q.1 + 1 : ℝ) ^ 3))

/-- Definitional equality for `errataCBdd`. -/
lemma errataCBdd_def :
    errataCBdd = Set.range fun q : Σ m : ℕ, Fin ((m + 1) ^ 3) ↦
      WithLp.toLp 2 (WithLp.toLp 2 (0, (∑ i ∈ Finset.range q.1, ((i + 1 : ℕ) : ℝ) ^ 3) +
        (q.2.1 : ℝ)), (q.1 : ℝ) + (q.2.1 : ℝ) / ((q.1 + 1 : ℝ) ^ 3)) := rfl

/-- Membership characterization for `errataCBdd`. -/
@[simp, grind =] lemma mem_errataCBdd_iff {x : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)} :
    x ∈ errataCBdd ↔ ∃ q : Σ m : ℕ, Fin ((m + 1) ^ 3),
      WithLp.toLp 2 (WithLp.toLp 2 (0, (∑ i ∈ Finset.range q.1, ((i + 1 : ℕ) : ℝ) ^ 3) +
        (q.2.1 : ℝ)), (q.1 : ℝ) + (q.2.1 : ℝ) / ((q.1 + 1 : ℝ) ^ 3)) = x := .rfl

/-- `errataBBdd` is nonempty. -/
theorem errataBBdd_nonempty : errataBBdd.Nonempty := by
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (0, -1), -1), ?_⟩
  simp only [mem_errataBBdd_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  norm_num

/-- `errataBBdd` is norm-bounded. -/
theorem isBounded_errataBBdd : Bornology.IsBounded errataBBdd := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))).mpr
    ⟨2, fun x hx ↦ ?_⟩
  rw [mem_errataBBdd_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x.fst.fst ^ 2 = 0 := by rw [hx.1]; norm_num
    have h1 : x.snd ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2.1]
    have h2 : x.fst.snd ^ 2 = 1 := by rw [hx.2.2.2]; norm_num
    linarith
  nlinarith [norm_nonneg x]

/-- `errataBBdd` is convex. -/
theorem convex_errataBBdd : Convex ℝ errataBBdd := by
  rintro x hx y hy a b ha hb hab
  simp only [mem_errataBBdd_iff, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
    WithLp.smul_snd, smul_eq_mul] at hx hy ⊢
  have hlt : a * x.snd + b * y.snd < 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab]; linarith [hy.2.2.1]
    · linarith [mul_neg_of_pos_of_neg ha_pos hx.2.2.1,
        mul_nonpos_of_nonneg_of_nonpos hb hy.2.2.1.le]
  refine ⟨by simp [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], hlt,
    by rw [hx.2.2.2, hy.2.2.2]; nlinarith⟩

private lemma four_mul_sum_cubes (m : ℕ) :
    4 * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ 3 = (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `errataCBdd` is `ProperCone.rotatedSecondOrderCone ℝ`-compact. -/
theorem isKCompact_errataCBdd : (ProperCone.rotatedSecondOrderCone ℝ).IsKCompact errataCBdd := by
  let p : (Σ m : ℕ, Fin ((m + 1) ^ 3)) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) := fun q ↦
    WithLp.toLp 2 (WithLp.toLp 2 (0, (∑ i ∈ Finset.range q.1, ((i + 1 : ℕ) : ℝ) ^ 3) +
      (q.2.1 : ℝ)), (q.1 : ℝ) + (q.2.1 : ℝ) / ((q.1 + 1 : ℝ) ^ 3))
  have hp0 : p ⟨0, ⟨0, by norm_num⟩⟩ = 0 := rot_ext (by simp [p]) (by simp [p]) (by simp [p])
  have h0_mem : (0 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈ errataCBdd := ⟨⟨0, ⟨0, by norm_num⟩⟩, hp0⟩
  refine ⟨⟨0, h0_mem⟩, fun 𝒰 hopen hcov ↦ ?_⟩
  obtain ⟨U₀, hU₀, u₀, hu₀, k₀, hk₀, hu₀k₀⟩ := Set.mem_iUnion₂.mp (hcov h0_mem)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hopen U₀ hU₀).mem_nhds hu₀)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / r)
  let N := N₀ + 1
  let F : Finset (Σ m : ℕ, Fin ((m + 1) ^ 3)) := (Finset.range N).sigma fun _ ↦ Finset.univ
  choose U_fn hU_fn_mem hU_fn_cov using fun q ↦ Set.mem_iUnion₂.mp (hcov (Set.mem_range_self q))
  refine ⟨insert U₀ (U_fn '' (F : Set _)), ?_, (F.finite_toSet.image U_fn).insert U₀,
    fun y hy ↦ ?_⟩
  · rintro U (rfl | ⟨q, -, rfl⟩)
    · exact hU₀
    · exact hU_fn_mem q
  · rcases hy with ⟨⟨m, j⟩, rfl⟩
    by_cases hm : m < N
    · exact Set.mem_iUnion₂.mpr ⟨U_fn ⟨m, j⟩,
        Set.mem_insert_of_mem _ ⟨⟨m, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm,
          Finset.mem_univ _⟩, rfl⟩, hU_fn_cov ⟨m, j⟩⟩
    · have hNm : N ≤ m := Nat.le_of_not_lt hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_trans (Nat.le_add_left 1 N₀) hNm
      have hm_pos : (0 : ℝ) < m := by linarith
      have hm_gt : 2 / r < (m : ℝ) := hN₀.trans_le (by exact_mod_cast hNm.trans' (Nat.le_succ N₀))
      have hm_inv : 2 / (m : ℝ) ^ 2 < r := by
        have h1 : 2 / (m : ℝ) ^ 2 ≤ 2 / (m : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
          nlinarith
        have h2 : 2 / (m : ℝ) < r :=
          (div_lt_iff₀ hm_pos).mpr (((div_lt_iff₀ hr).mp hm_gt).trans_eq (mul_comm _ _))
        exact h1.trans_lt h2
      let x := p ⟨m, j⟩
      let k : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
        WithLp.toLp 2 (WithLp.toLp 2 (2 / (m : ℝ) ^ 2, x.fst.snd), x.snd)
      have hk : k ∈ ProperCone.rotatedSecondOrderCone ℝ := by
        rw [ProperCone.mem_rotatedSecondOrderCone_iff]
        have hx1_eq : x.snd = (m : ℝ) + (j.1 : ℝ) / ((m : ℝ) + 1) ^ 3 := rfl
        have hx1_nonneg : 0 ≤ x.snd := by rw [hx1_eq]; positivity
        have hx1_le : x.snd ≤ (m : ℝ) + 1 := by
          have hj_lt : (j.1 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast j.2
          have hj_le : (j.1 : ℝ) / ((m : ℝ) + 1) ^ 3 ≤ 1 := by
            rw [div_le_one (by positivity)]
            push_cast at hj_lt
            exact hj_lt.le
          linarith
        have hx1_sq : x.snd ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := sq_le_sq' (by linarith) hx1_le
        have hx2_nonneg : 0 ≤ x.fst.snd := by
          have hx2_eq : x.fst.snd = (∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ 3) + (j.1 : ℝ) :=
            rfl
          rw [hx2_eq]
          exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
        have h4x2 : (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ 4 * x.fst.snd := by
          have hx2_eq : x.fst.snd = (∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ 3) + (j.1 : ℝ) :=
            rfl
          rw [hx2_eq]
          have hsum := four_mul_sum_cubes m
          have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
          linarith
        have hquad : x.snd ^ 2 ≤ 2 * (2 / (m : ℝ) ^ 2) * x.fst.snd := by
          have hm2 : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
          have heq : 2 * (2 / (m : ℝ) ^ 2) * x.fst.snd = (4 * x.fst.snd) / (m : ℝ) ^ 2 := by ring
          rw [heq, le_div_iff₀ hm2]
          nlinarith
        simpa [k, Real.norm_eq_abs, sq_abs] using ⟨by positivity, hx2_nonneg, hquad⟩
      let v : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
        WithLp.toLp 2 (WithLp.toLp 2 (-(2 / (m : ℝ) ^ 2), 0), 0)
      have hv_norm : ‖v‖ < r := by
        rw [norm_rot_fst_fst, abs_neg, abs_of_nonneg (by positivity)]
        exact hm_inv
      have hu_mem : u₀ + v ∈ U₀ := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hv_norm)
      have heq_sum : (u₀ + v) + (k₀ + k) = x := by
        have hvx : v + k = x := rot_ext (by simp [v, k, x, p]) (by simp [v, k]) (by simp [v, k])
        dsimp only at hu₀k₀
        calc (u₀ + v) + (k₀ + k) = (u₀ + k₀) + (v + k) := by abel
          _ = 0 + x := by rw [hu₀k₀, hvx]
          _ = x := zero_add _
      exact Set.mem_iUnion₂.mpr ⟨U₀, Set.mem_insert _ _, u₀ + v, hu_mem, k₀ + k,
        (ProperCone.rotatedSecondOrderCone ℝ).add_mem hk₀ hk, heq_sum⟩

/-- `errataCBdd` is `ProperCone.rotatedSecondOrderCone ℝ`-sequentially compact. -/
theorem isKSeqCompact_errataCBdd :
    (ProperCone.rotatedSecondOrderCone ℝ).IsKSeqCompact errataCBdd :=
  isKCompact_errataCBdd.isKSeqCompact

/-- The sum `errataA + errataCBdd` is contained in
`errataCBdd + errataBBdd + ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem errataA_add_errataCBdd_subset :
    errataA + errataCBdd ⊆
      errataCBdd + errataBBdd + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
  let p : (Σ m : ℕ, Fin ((m + 1) ^ 3)) → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) := fun q ↦
    WithLp.toLp 2 (WithLp.toLp 2 (0, (∑ i ∈ Finset.range q.1, ((i + 1 : ℕ) : ℝ) ^ 3) +
      (q.2.1 : ℝ)), (q.1 : ℝ) + (q.2.1 : ℝ) / ((q.1 + 1 : ℝ) ^ 3))
  rintro _ ⟨a, ha, c, hc, rfl⟩
  obtain rfl : a = 0 := ha
  dsimp only
  rw [zero_add]
  obtain ⟨⟨m, j⟩, rfl⟩ := hc
  let b : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (0, -1), -(1 / ((m : ℝ) + 1) ^ 3))
  have hb : b ∈ errataBBdd := by
    simp only [mem_errataBBdd_iff, b, WithLp.toLp_fst, WithLp.toLp_snd]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm3_ge : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ hm1
    have hm3_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 := by linarith
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [neg_le, neg_neg]; exact div_le_one_of_le₀ hm3_ge hm3_pos.le
    · rw [neg_lt_zero]; exact div_pos zero_lt_one hm3_pos
  by_cases hj : j.1 + 1 < (m + 1) ^ 3
  · let q' : Σ k : ℕ, Fin ((k + 1) ^ 3) := ⟨m, ⟨j.1 + 1, hj⟩⟩
    refine ⟨p q' + b, Set.add_mem_add ⟨q', rfl⟩ hb,
      0, (ProperCone.rotatedSecondOrderCone ℝ).zero_mem, ?_⟩
    dsimp only
    rw [add_zero]
    exact rot_ext (by simp [p, q', b]) (by simp [p, q', b]; ring) (by simp [p, q', b]; ring)
  · have hj_eq : j.1 + 1 = (m + 1) ^ 3 := le_antisymm j.2 (Nat.le_of_not_lt hj)
    let q' : Σ k : ℕ, Fin ((k + 1) ^ 3) := ⟨m + 1, ⟨0, by positivity⟩⟩
    refine ⟨p q' + b, Set.add_mem_add ⟨q', rfl⟩ hb,
      0, (ProperCone.rotatedSecondOrderCone ℝ).zero_mem, ?_⟩
    dsimp only
    rw [add_zero]
    have hj_real : (j.1 : ℝ) + 1 = ((m : ℝ) + 1) ^ 3 := by exact_mod_cast hj_eq
    have hm3_ne : ((m : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    refine rot_ext (by simp [p, q', b]) ?_ ?_
    · simp only [p, q', b, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        Nat.cast_zero, add_zero, Finset.sum_range_succ]
      push_cast
      linarith
    · simp only [p, q', b, WithLp.add_snd, WithLp.toLp_snd, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero, zero_div, add_zero]
      have hj_val : (j.1 : ℝ) = ((m : ℝ) + 1) ^ 3 - 1 := by linarith
      rw [hj_val]
      field_simp
      ring

/-- `errataA` is not contained in
`convexHull ℝ errataBBdd + ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem not_errataA_subset_convexHull_errataBBdd_add_cone :
    ¬ errataA ⊆ convexHull ℝ errataBBdd + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
  intro hsub
  have h0 : (0 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ∈
      errataBBdd + (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
    rw [← convex_errataBBdd.convexHull_eq]
    exact hsub rfl
  obtain ⟨b, hb, k, hk, hbk⟩ := Set.mem_add.mp h0
  have hk_eq : k = -b := eq_neg_of_add_eq_zero_right hbk
  rw [hk_eq, SetLike.mem_coe, ProperCone.mem_rotatedSecondOrderCone_iff] at hk
  simp only [mem_errataBBdd_iff] at hb
  simp only [WithLp.neg_fst, WithLp.neg_snd, hb.1, neg_zero, mul_zero, zero_mul, norm_neg,
    Real.norm_eq_abs, sq_abs] at hk
  have hb1_0 : b.snd = 0 := by nlinarith [hk.2.2]
  linarith [hb.2.2.1]

/-- Combined counterexample showing `ProperCone.rotatedSecondOrderCone ℝ`-sequential compactness
alone does not yield finite-dimensional conic cancellation even for bounded convex `B`. -/
theorem pr_Rad_finit_counterexample_bounded :
    (ProperCone.rotatedSecondOrderCone ℝ).IsRegular ∧
      errataA.Nonempty ∧ errataBBdd.Nonempty ∧
      Bornology.IsBounded errataBBdd ∧ Convex ℝ errataBBdd ∧
      (ProperCone.rotatedSecondOrderCone ℝ).IsKCompact errataCBdd ∧
      (ProperCone.rotatedSecondOrderCone ℝ).IsKSeqCompact errataCBdd ∧
      errataA + errataCBdd ⊆
        errataCBdd + errataBBdd + (ProperCone.rotatedSecondOrderCone ℝ : Set _) ∧
      ¬ errataA ⊆ convexHull ℝ errataBBdd + (ProperCone.rotatedSecondOrderCone ℝ : Set _) :=
  ⟨ProperCone.isRegular_rotatedSecondOrderCone, errataA_nonempty, errataBBdd_nonempty,
    isBounded_errataBBdd, convex_errataBBdd, isKCompact_errataCBdd,
    isKSeqCompact_errataCBdd, errataA_add_errataCBdd_subset,
    not_errataA_subset_convexHull_errataBBdd_add_cone⟩

end Papers.arxiv_2307_07185
