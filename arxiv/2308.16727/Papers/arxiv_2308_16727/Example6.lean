module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import Papers.arxiv_2308_16727.PiecewiseLinearHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Example 6 ($\mathcal{L} \cap \mathcal{S}^c \cap \mathcal{A}$) for `arXiv:2308.16727`

Constructs the positive-half probability density $f \in \mathcal{L} \cap \mathcal{S}^c \cap
\mathcal{A}$ from Section 3 (Example 6) of Muneya Matsui and Toshiro Watanabe, *On convolution
closure properties of subexponentiality approaching from densities* (`arXiv:2308.16727`), showing
that even strong monotonicity ($\mathcal{A} \subseteq \mathcal{D}$) does not force
subexponentiality within the long-tailed class $\mathcal{L}$.

## Main declarations

* **Grid and piecewise-linear density**: `ex6A`, `ex6B`, `ex6Val`, `ex6Raw`, `ex6F` together with
  their `_def` lemmas, interval and endpoint evaluation lemmas (`ex6Raw_of_neg`,
  `ex6Raw_of_mem_Icc_zero_exp`, `ex6Raw_of_mem_Icc_AB`, `ex6Raw_of_mem_Ioc_AB`,
  `ex6Raw_of_mem_Icc_BA`, `ex6Raw_of_mem_Ioc_BA`, `ex6Raw_ex6A`, `ex6Raw_ex6B`), monotonicity
  (`antitoneOn_ex6Raw`, `antitoneOn_ex6F`), and measurability (`measurable_ex6Raw`).
* **Exact block integrals and density verification**: `setIntegral_ex6Raw_Icc_init`,
  `setIntegral_ex6Raw_Ioc_AB`, `setIntegral_ex6Raw_Ioc_BA`, `setIntegral_ex6Raw_Ioc`,
  `integrable_ex6Raw`, `integral_ex6Raw_pos`, `isPosProbDensity_ex6F`.
* **Tail-class membership and headline result**: `isAsymptoticNonIncreasing_ex6F`,
  `isAlmostDecreasing_ex6F`, `isLongTailedFn_ex6Raw`, `isLongTailedFn_ex6F`,
  `not_isSubexpDensity_ex6F`, and the combined theorem `example6`.

## Source correspondence

Corresponds to Section 3, Example 6 (, lines 1445–1541) of
`main.tex` (`arXiv:2308.16727`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Grid Sequences, Values, and Piecewise-Linear Raw Function -/

section Definition

/-- Left block endpoint sequence `a_n = exp (n^2)`. -/
noncomputable def ex6A (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) ^ 2)

theorem ex6A_def (n : ℕ) : ex6A n = Real.exp ((n : ℝ) ^ 2) := by rfl

/-- Intermediate transition point sequence `b_n = exp (n^2) + exp (3 * n)`. -/
noncomputable def ex6B (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) ^ 2) + Real.exp (3 * (n : ℝ))

theorem ex6B_def (n : ℕ) : ex6B n = Real.exp ((n : ℝ) ^ 2) + Real.exp (3 * (n : ℝ)) := by rfl

/-- Block value sequence `v_n = exp (-n^2) * (n^4)⁻¹`. -/
noncomputable def ex6Val (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 2)) * ((n : ℝ) ^ 4)⁻¹

theorem ex6Val_def (n : ℕ) : ex6Val n = Real.exp (-((n : ℝ) ^ 2)) * ((n : ℝ) ^ 4)⁻¹ := by rfl

/-- `ex6A 1 = exp 1`. -/
theorem ex6A_one : ex6A 1 = Real.exp 1 := by simp [ex6A_def]

/-- `ex6A n` is strictly positive for every `n`. -/
theorem ex6A_pos (n : ℕ) : 0 < ex6A n := by rw [ex6A_def]; exact Real.exp_pos _

/-- Exact width of the affine sub-block `(a_n, b_n]`. -/
theorem ex6B_sub_ex6A (n : ℕ) : ex6B n - ex6A n = Real.exp (3 * (n : ℝ)) := by
  rw [ex6B_def, ex6A_def]; ring

/-- `ex6A n < ex6B n` for every `n`. -/
theorem ex6A_lt_ex6B (n : ℕ) : ex6A n < ex6B n := by
  rw [ex6A_def, ex6B_def]; linarith [Real.exp_pos (3 * (n : ℝ))]

private lemma nat_le_sq_real (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hcast : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_self n)
  simpa only [Nat.cast_mul, sq] using hcast

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]

private lemma ex6A_sub_ex6B_lb (n : ℕ) :
    (Real.exp 1 - 2) * Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) ≤ ex6A (n + 1) - ex6B n := by
  have h1 : Real.exp ((n : ℝ) ^ 2) ≤ Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : Real.exp (3 * (n : ℝ)) ≤ Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [nat_le_sq_real n])
  have hsucc : ex6A (n + 1) = Real.exp 1 * Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) := by
    rw [ex6A_def, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hsucc, ex6B_def]; linarith

/-- `ex6B n < ex6A (n + 1)` for every `n`. -/
theorem ex6B_lt_ex6A_succ (n : ℕ) : ex6B n < ex6A (n + 1) := by
  have hpos : 0 < (Real.exp 1 - 2) * Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) :=
    mul_pos (sub_pos.mpr two_lt_exp_one) (Real.exp_pos _)
  linarith [ex6A_sub_ex6B_lb n]

/-- `ex6A` is strictly increasing on `ℕ`. -/
theorem strictMono_ex6A : StrictMono ex6A :=
  strictMono_nat_of_lt_succ fun n ↦ (ex6A_lt_ex6B n).trans (ex6B_lt_ex6A_succ n)

/-- `ex6A n → ∞` as `n → ∞`. -/
theorem tendsto_ex6A_atTop : Tendsto ex6A atTop atTop :=
  tendsto_atTop_mono
    (fun n ↦ by rw [ex6A_def]; linarith [Real.add_one_le_exp ((n : ℝ) ^ 2), nat_le_sq_real n])
    tendsto_natCast_atTop_atTop

/-- `ex6Val 1 = exp (-1)`. -/
theorem ex6Val_one : ex6Val 1 = Real.exp (-1) := by simp [ex6Val_def]

/-- `ex6Val n` is strictly positive for `1 ≤ n`. -/
theorem ex6Val_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ex6Val n := by
  rw [ex6Val_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- `ex6Val n` is nonnegative for every `n`. -/
theorem ex6Val_nonneg (n : ℕ) : 0 ≤ ex6Val n := by rw [ex6Val_def]; positivity

/-- `ex6Val` is antitone on `n ≥ 1`. -/
theorem ex6Val_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ex6Val n ≤ ex6Val m := by
  rw [ex6Val_def, ex6Val_def]
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_le_mul
    (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hm_pos.le hcast 2)))
    (inv_anti₀ (pow_pos hm_pos 4) (pow_le_pow_left₀ hm_pos.le hcast 4))
    (by positivity) (Real.exp_pos _).le

/-- Unnormalized piecewise-linear function on `[0, ∞)` taking value `exp (-1)` on `[0, e]`,
linearly interpolating from `ex6Val n` to `ex6Val (n + 1)` on `(a_n, b_n]`, and staying constant
at `ex6Val (n + 1)` on `(b_n, a_{n+1}]`. -/
noncomputable def ex6Raw (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ Real.exp 1 then Real.exp (-1)
  else
    let n := Nat.floor (Real.sqrt (Real.log x))
    if x ≤ ex6B n then segLerp (ex6A n) (ex6B n) (ex6Val n) (ex6Val (n + 1)) x
    else ex6Val (n + 1)

theorem ex6Raw_def (x : ℝ) :
    ex6Raw x =
      if x < 0 then 0
      else if x ≤ Real.exp 1 then Real.exp (-1)
      else
        let n := Nat.floor (Real.sqrt (Real.log x))
        if x ≤ ex6B n then segLerp (ex6A n) (ex6B n) (ex6Val n) (ex6Val (n + 1)) x
        else ex6Val (n + 1) := by rfl

/-- Normalized probability density `ex6F := normalizeDensity ex6Raw` on `[0, ∞)`. -/
noncomputable def ex6F (x : ℝ) : ℝ :=
  normalizeDensity ex6Raw x

theorem ex6F_def (x : ℝ) : ex6F x = normalizeDensity ex6Raw x := by rfl

/-- `ex6Raw` vanishes on `(-∞, 0)`. -/
theorem ex6Raw_of_neg {x : ℝ} (hx : x < 0) : ex6Raw x = 0 := by
  rw [ex6Raw_def, ite_eq_left hx]

/-- `ex6Raw` equals `exp (-1)` on `[0, e]`. -/
theorem ex6Raw_of_mem_Icc_zero_exp {x : ℝ} (hx : x ∈ Icc 0 (Real.exp 1)) :
    ex6Raw x = Real.exp (-1) := by
  rw [ex6Raw_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private lemma floor_sqrt_log_eq_of_mem_Ico {n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (ex6A n) (ex6A (n + 1))) :
    Nat.floor (Real.sqrt (Real.log x)) = n := by
  have hx_pos : 0 < x := (ex6A_pos n).trans_le hx.1
  have hlog_ge : (n : ℝ) ^ 2 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (by simpa only [ex6A_def] using hx.1)
  have hlog_lt : Real.log x < (((n + 1 : ℕ) : ℝ)) ^ 2 :=
    (Real.log_lt_iff_lt_exp hx_pos).mpr (by simpa only [ex6A_def] using hx.2)
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  refine ⟨?_, ?_⟩
  · calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog_ge
  · rw [Real.sqrt_lt' (by positivity)]
    simpa only [Nat.cast_add, Nat.cast_one] using hlog_lt

/-- On `[a_n, b_n]` (`n ≥ 1`), `ex6Raw` agrees with `segLerp` from `ex6Val n` to
`ex6Val (n + 1)`. -/
theorem ex6Raw_of_mem_Icc_AB {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (ex6A n) (ex6B n)) :
    ex6Raw x = segLerp (ex6A n) (ex6B n) (ex6Val n) (ex6Val (n + 1)) x := by
  have hx_pos : 0 < x := (ex6A_pos n).trans_le hx.1
  rw [ex6Raw_def, ite_eq_right (not_lt.mpr hx_pos.le)]
  by_cases hle : x ≤ Real.exp 1
  · rw [ite_eq_left hle]
    have ha1_le : Real.exp 1 ≤ ex6A n := ex6A_one ▸ strictMono_ex6A.monotone hn
    have hxa : x = ex6A n := le_antisymm (hle.trans ha1_le) hx.1
    have hn1 : n = 1 := strictMono_ex6A.injective
      (le_antisymm (hx.1.trans (hle.trans ex6A_one.symm.le)) (strictMono_ex6A.monotone hn))
    rw [hxa, segLerp_left, hn1, ex6Val_one]
  · rw [ite_eq_right hle]
    dsimp only
    rw [floor_sqrt_log_eq_of_mem_Ico ⟨hx.1, hx.2.trans_lt (ex6B_lt_ex6A_succ n)⟩,
      ite_eq_left hx.2]

/-- On `(a_n, b_n]` (`n ≥ 1`), `ex6Raw` agrees with `segLerp` from `ex6Val n` to
`ex6Val (n + 1)`. -/
theorem ex6Raw_of_mem_Ioc_AB {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ioc (ex6A n) (ex6B n)) :
    ex6Raw x = segLerp (ex6A n) (ex6B n) (ex6Val n) (ex6Val (n + 1)) x :=
  ex6Raw_of_mem_Icc_AB hn (Ioc_subset_Icc_self hx)

/-- On `[b_n, a_{n+1}]` (`n ≥ 1`), `ex6Raw` is constant with value `ex6Val (n + 1)`. -/
theorem ex6Raw_of_mem_Icc_BA {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (ex6B n) (ex6A (n + 1))) :
    ex6Raw x = ex6Val (n + 1) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hbx
  · rw [ex6Raw_of_mem_Icc_AB hn ⟨(ex6A_lt_ex6B n).le, le_rfl⟩,
      segLerp_right (ex6A_lt_ex6B n).ne]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxa
    · rw [ex6Raw_of_mem_Icc_AB (by omega : 1 ≤ n + 1) ⟨le_rfl, (ex6A_lt_ex6B (n + 1)).le⟩,
        segLerp_left]
    · have hexp_lt : Real.exp 1 < x :=
        (ex6A_one ▸ strictMono_ex6A.monotone hn).trans_lt ((ex6A_lt_ex6B n).trans hbx)
      rw [ex6Raw_def, ite_eq_right (not_lt.mpr ((Real.exp_pos 1).trans hexp_lt).le),
        ite_eq_right (not_le.mpr hexp_lt)]
      dsimp only
      rw [floor_sqrt_log_eq_of_mem_Ico ⟨(ex6A_lt_ex6B n).le.trans hbx.le, hxa⟩,
        ite_eq_right (not_le.mpr hbx)]

/-- On `(b_n, a_{n+1}]` (`n ≥ 1`), `ex6Raw` is constant with value `ex6Val (n + 1)`. -/
theorem ex6Raw_of_mem_Ioc_BA {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ioc (ex6B n) (ex6A (n + 1))) :
    ex6Raw x = ex6Val (n + 1) :=
  ex6Raw_of_mem_Icc_BA hn (Ioc_subset_Icc_self hx)

/-- Evaluation of `ex6Raw` at left block endpoints `a_n` (`n ≥ 1`). -/
theorem ex6Raw_ex6A {n : ℕ} (hn : 1 ≤ n) : ex6Raw (ex6A n) = ex6Val n := by
  rw [ex6Raw_of_mem_Icc_AB hn ⟨le_rfl, (ex6A_lt_ex6B n).le⟩, segLerp_left]

/-- Evaluation of `ex6Raw` at intermediate endpoints `b_n` (`n ≥ 1`). -/
theorem ex6Raw_ex6B {n : ℕ} (hn : 1 ≤ n) : ex6Raw (ex6B n) = ex6Val (n + 1) :=
  ex6Raw_of_mem_Icc_BA hn ⟨le_rfl, (ex6B_lt_ex6A_succ n).le⟩

private lemma ex6Raw_bounds_on_block {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex6A n) (ex6A (n + 1))) :
    ex6Val (n + 1) ≤ ex6Raw x ∧ ex6Raw x ≤ ex6Val n := by
  have hanti : ex6Val (n + 1) ≤ ex6Val n := ex6Val_anti hn (Nat.le_succ n)
  rcases le_total x (ex6B n) with hle | hge
  · rw [ex6Raw_of_mem_Icc_AB hn ⟨hx.1, hle⟩]
    exact ⟨by simpa only [min_eq_right hanti] using
        segLerp_ge_min (ex6A_lt_ex6B n) (va := ex6Val n) (vb := ex6Val (n + 1)) ⟨hx.1, hle⟩,
      by simpa only [max_eq_left hanti] using
        segLerp_le_max (ex6A_lt_ex6B n) (va := ex6Val n) (vb := ex6Val (n + 1)) ⟨hx.1, hle⟩⟩
  · rw [ex6Raw_of_mem_Icc_BA hn ⟨hge, hx.2⟩]; exact ⟨le_rfl, hanti⟩

private lemma ex6Raw_antitoneOn_block {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn ex6Raw (Icc (ex6A n) (ex6A (n + 1))) := by
  intro x hx y hy hxy
  rcases le_total y (ex6B n) with hyb | hby
  · rw [ex6Raw_of_mem_Icc_AB hn ⟨hx.1, hxy.trans hyb⟩, ex6Raw_of_mem_Icc_AB hn ⟨hy.1, hyb⟩]
    exact segLerp_antitoneOn (ex6A_lt_ex6B n) (ex6Val_anti hn (Nat.le_succ n))
      ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rw [ex6Raw_of_mem_Icc_BA hn ⟨hby, hy.2⟩]; exact (ex6Raw_bounds_on_block hn hx).1

/-- `ex6Raw` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ex6Raw : AntitoneOn ex6Raw (Ici 0) := by
  intro x hx y hy hxy
  by_cases hxe : x ≤ Real.exp 1
  · rw [ex6Raw_of_mem_Icc_zero_exp ⟨hx, hxe⟩, ← ex6Val_one]
    by_cases hye : y ≤ Real.exp 1
    · rw [ex6Raw_of_mem_Icc_zero_exp ⟨hy, hye⟩, ← ex6Val_one]
    · push Not at hye
      obtain ⟨n, hn, hyn⟩ :=
        exists_block_mem_Ioc strictMono_ex6A tendsto_ex6A_atTop 1 (ex6A_one.symm ▸ hye)
      exact (ex6Raw_bounds_on_block hn (Ioc_subset_Icc_self hyn)).2.trans (ex6Val_anti le_rfl hn)
  · push Not at hxe
    rw [← ex6A_one] at hxe
    obtain ⟨m, hm, hxm⟩ := exists_block_mem_Ioc strictMono_ex6A tendsto_ex6A_atTop 1 hxe
    obtain ⟨n, hn, hyn⟩ :=
      exists_block_mem_Ioc strictMono_ex6A tendsto_ex6A_atTop 1 (hxe.trans_le hxy)
    have hmn : m ≤ n := by
      by_contra! hlt
      linarith [strictMono_ex6A.monotone hlt, hxm.1, hyn.2]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ex6Raw_antitoneOn_block hm (Ioc_subset_Icc_self hxm) (Ioc_subset_Icc_self hyn) hxy
    · exact ((ex6Raw_bounds_on_block hn (Ioc_subset_Icc_self hyn)).2.trans
        (ex6Val_anti (by omega) hlt)).trans (ex6Raw_bounds_on_block hm (Ioc_subset_Icc_self hxm)).1

/-- `ex6Raw x` is strictly positive for all `x ≥ 0`. -/
theorem ex6Raw_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ex6Raw x := by
  by_cases hle : x ≤ Real.exp 1
  · rw [ex6Raw_of_mem_Icc_zero_exp ⟨hx, hle⟩]; exact Real.exp_pos _
  · push Not at hle
    obtain ⟨n, hn, hxn⟩ :=
      exists_block_mem_Ioc strictMono_ex6A tendsto_ex6A_atTop 1 (ex6A_one.symm ▸ hle)
    exact (ex6Val_pos (by omega)).trans_le (ex6Raw_bounds_on_block hn (Ioc_subset_Icc_self hxn)).1

/-- `ex6Raw` is pointwise nonnegative on `ℝ`. -/
theorem ex6Raw_nonneg (x : ℝ) : 0 ≤ ex6Raw x := by
  by_cases hx : x < 0
  · rw [ex6Raw_of_neg hx]
  · exact (ex6Raw_pos (not_lt.mp hx)).le

/-- `ex6Raw` is Borel measurable on `ℝ`. -/
theorem measurable_ex6Raw : Measurable ex6Raw := by
  have hanti : Antitone (fun x : ℝ ↦ ex6Raw (max 0 x)) := fun x y hxy ↦
    antitoneOn_ex6Raw (le_max_left 0 x) (le_max_left 0 y) (max_le_max_left 0 hxy)
  have heq : ex6Raw = fun x ↦ if x < 0 then 0 else ex6Raw (max 0 x) := by
    ext x
    by_cases hx : x < 0
    · rw [ite_eq_left hx, ex6Raw_of_neg hx]
    · rw [ite_eq_right hx, max_eq_right (not_lt.mp hx)]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const hanti.measurable

end Definition

/-! ### 2. Exact Block Integrals, Summability, and Probability Density -/

section Integrals

/-- `ex6Raw` is integrable on the initial segment `[0, e]`. -/
theorem integrableOn_ex6Raw_Icc_init : IntegrableOn ex6Raw (Icc 0 (ex6A 1)) volume :=
  (integrableOn_const (C := Real.exp (-1)) (hs := measure_Icc_lt_top.ne)).congr_fun
    (fun _ hx ↦ (ex6Raw_of_mem_Icc_zero_exp (ex6A_one ▸ hx)).symm) measurableSet_Icc

/-- Exact integral of `ex6Raw` on the initial segment `[0, e]`. -/
theorem setIntegral_ex6Raw_Icc_init : ∫ x in Icc 0 (ex6A 1), ex6Raw x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦
        ex6Raw_of_mem_Icc_zero_exp (ex6A_one ▸ hx)),
    setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ex6A_one,
    ENNReal.toReal_ofReal (Real.exp_pos 1).le, smul_eq_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]

/-- `ex6Raw` is integrable on `(a_n, b_n]` (`n ≥ 1`). -/
theorem integrableOn_ex6Raw_Ioc_AB {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn ex6Raw (Ioc (ex6A n) (ex6B n)) volume :=
  (integrableOn_segLerp_Ioc (ex6A n) (ex6B n) (ex6Val n) (ex6Val (n + 1))).congr_fun
    (fun _ hx ↦ (ex6Raw_of_mem_Ioc_AB hn hx).symm) measurableSet_Ioc

/-- `ex6Raw` is integrable on `(b_n, a_{n+1}]` (`n ≥ 1`). -/
theorem integrableOn_ex6Raw_Ioc_BA {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn ex6Raw (Ioc (ex6B n) (ex6A (n + 1))) volume :=
  (integrableOn_const (C := ex6Val (n + 1)) (hs := measure_Ioc_lt_top.ne)).congr_fun
    (fun _ hx ↦ (ex6Raw_of_mem_Ioc_BA hn hx).symm) measurableSet_Ioc

/-- `ex6Raw` is integrable on each block `(a_n, a_{n+1}]` (`n ≥ 1`). -/
theorem integrableOn_ex6Raw_Ioc {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn ex6Raw (Ioc (ex6A n) (ex6A (n + 1))) volume := by
  rw [← Ioc_union_Ioc_eq_Ioc (ex6A_lt_ex6B n).le (ex6B_lt_ex6A_succ n).le]
  exact (integrableOn_ex6Raw_Ioc_AB hn).union (integrableOn_ex6Raw_Ioc_BA hn)

/-- Exact trapezoid integral of `ex6Raw` over `(a_n, b_n]` (`n ≥ 1`). -/
theorem setIntegral_ex6Raw_Ioc_AB {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioc (ex6A n) (ex6B n), ex6Raw x =
      (ex6Val n + ex6Val (n + 1)) * (ex6B n - ex6A n) / 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hx ↦ ex6Raw_of_mem_Ioc_AB hn hx),
    setIntegral_Ioc_segLerp (ex6A_lt_ex6B n)]

/-- Exact constant integral of `ex6Raw` over `(b_n, a_{n+1}]` (`n ≥ 1`). -/
theorem setIntegral_ex6Raw_Ioc_BA {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioc (ex6B n) (ex6A (n + 1)), ex6Raw x =
      ex6Val (n + 1) * (ex6A (n + 1) - ex6B n) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hx ↦ ex6Raw_of_mem_Ioc_BA hn hx),
    setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ex6B_lt_ex6A_succ n).le), smul_eq_mul, mul_comm]

/-- Exact block integral of `ex6Raw` over `(a_n, a_{n+1}]` (`n ≥ 1`). -/
theorem setIntegral_ex6Raw_Ioc {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioc (ex6A n) (ex6A (n + 1)), ex6Raw x =
      (ex6Val n + ex6Val (n + 1)) * (ex6B n - ex6A n) / 2 +
        ex6Val (n + 1) * (ex6A (n + 1) - ex6B n) := by
  rw [← Ioc_union_Ioc_eq_Ioc (ex6A_lt_ex6B n).le (ex6B_lt_ex6A_succ n).le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_ex6Raw_Ioc_AB hn) (integrableOn_ex6Raw_Ioc_BA hn),
    setIntegral_ex6Raw_Ioc_AB hn, setIntegral_ex6Raw_Ioc_BA hn]

private lemma setIntegral_ex6Raw_Ioc_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioc (ex6A n) (ex6A (n + 1)), ex6Raw x ≤ (Real.exp 3 + 1) * ((n : ℝ) ^ 4)⁻¹ := by
  rw [setIntegral_ex6Raw_Ioc hn, ex6B_sub_ex6A]
  have h1 : (ex6Val n + ex6Val (n + 1)) * Real.exp (3 * (n : ℝ)) / 2 ≤
      Real.exp 3 * ((n : ℝ) ^ 4)⁻¹ := by
    have hmul : (ex6Val n + ex6Val (n + 1)) * Real.exp (3 * (n : ℝ)) / 2 ≤
        ex6Val n * Real.exp (3 * (n : ℝ)) := by
      nlinarith [ex6Val_anti hn (Nat.le_succ n), Real.exp_pos (3 * (n : ℝ))]
    have hexp_le : Real.exp (-((n : ℝ) ^ 2) + 3 * (n : ℝ)) ≤ Real.exp 3 :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n : ℝ) - 3 / 2)])
    calc (ex6Val n + ex6Val (n + 1)) * Real.exp (3 * (n : ℝ)) / 2
        ≤ ex6Val n * Real.exp (3 * (n : ℝ)) := hmul
      _ = Real.exp (-((n : ℝ) ^ 2) + 3 * (n : ℝ)) * ((n : ℝ) ^ 4)⁻¹ := by
          rw [ex6Val_def, Real.exp_add]; ring
      _ ≤ Real.exp 3 * ((n : ℝ) ^ 4)⁻¹ := by gcongr
  have h2 : ex6Val (n + 1) * (ex6A (n + 1) - ex6B n) ≤ ((n : ℝ) ^ 4)⁻¹ := by
    have hb_pos : 0 < ex6B n := (ex6A_pos n).trans (ex6A_lt_ex6B n)
    have hprod : ex6Val (n + 1) * ex6A (n + 1) = (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
      rw [ex6Val_def, ex6A_def, mul_right_comm, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ex6Val (n + 1) * (ex6A (n + 1) - ex6B n)
        ≤ ex6Val (n + 1) * ex6A (n + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (ex6Val_nonneg (n + 1))
      _ = (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := hprod
      _ ≤ ((n : ℝ) ^ 4)⁻¹ := inv_anti₀ (pow_pos hn_pos 4)
          (pow_le_pow_left₀ hn_pos.le (Nat.cast_le.mpr (Nat.le_succ n)) 4)
  linarith

private lemma summable_ex6Raw_blocks :
    Summable (fun n : ℕ ↦ ∫ x in Ioc (ex6A (n + 1)) (ex6A (n + 1 + 1)), ex6Raw x) := by
  have hdom : Summable (fun n : ℕ ↦ (Real.exp 3 + 1) * (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)).comp_injective
      Nat.succ_injective).mul_left (Real.exp 3 + 1)
  exact Summable.of_nonneg_of_le
    (fun n ↦ setIntegral_nonneg measurableSet_Ioc fun x _ ↦ ex6Raw_nonneg x)
    (fun n ↦ setIntegral_ex6Raw_Ioc_le (Nat.succ_le_succ (Nat.zero_le n))) hdom

/-- `ex6Raw` is Lebesgue integrable on `ℝ`. -/
theorem integrable_ex6Raw : Integrable ex6Raw volume :=
  integrable_of_block_sum measurable_ex6Raw ex6Raw_nonneg (fun _ h ↦ ex6Raw_of_neg h)
    strictMono_ex6A tendsto_ex6A_atTop (ex6A_pos 1).le integrableOn_ex6Raw_Icc_init
    (fun _ hn ↦ integrableOn_ex6Raw_Ioc hn) summable_ex6Raw_blocks

/-- The total integral `∫ t, ex6Raw t` is strictly positive (in fact `≥ 1`). -/
theorem integral_ex6Raw_pos : 0 < ∫ t, ex6Raw t := by
  have hge : 1 ≤ ∫ t, ex6Raw t := by
    rw [← setIntegral_ex6Raw_Icc_init]
    exact setIntegral_le_integral integrable_ex6Raw (Eventually.of_forall ex6Raw_nonneg)
  linarith

/-- `ex6F` is a positive-half probability density on `[0, ∞)`. -/
theorem isPosProbDensity_ex6F : IsPosProbDensity ex6F := by
  have hinit_pos : 0 < ∫ x in Icc 0 (ex6A 1), ex6Raw x :=
    setIntegral_ex6Raw_Icc_init.symm ▸ zero_lt_one
  exact isProbDensity_of_block_sum measurable_ex6Raw ex6Raw_nonneg (fun _ h ↦ ex6Raw_of_neg h)
    strictMono_ex6A tendsto_ex6A_atTop (ex6A_pos 1).le integrableOn_ex6Raw_Icc_init hinit_pos
    (fun _ hn ↦ integrableOn_ex6Raw_Ioc hn) summable_ex6Raw_blocks

end Integrals

/-! ### 3. Monotonicity Classes ($\mathcal{A}$ and $\mathcal{D}$) -/

section Monotonicity

/-- `ex6F` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ex6F : AntitoneOn ex6F (Ici 0) := by
  intro x hx y hy hxy
  rw [ex6F_def, ex6F_def, normalizeDensity_def, normalizeDensity_def]
  exact mul_le_mul_of_nonneg_left (antitoneOn_ex6Raw hx hy hxy)
    (inv_nonneg.mpr integral_ex6Raw_pos.le)

/-- `ex6F x` is strictly positive for all `x ≥ 0`. -/
theorem ex6F_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ex6F x := by
  rw [ex6F_def]; exact normalizeDensity_pos integral_ex6Raw_pos (ex6Raw_pos hx)

/-- `ex6F` belongs to the asymptotically non-increasing class `𝒜`. -/
theorem isAsymptoticNonIncreasing_ex6F : IsAsymptoticNonIncreasing ex6F :=
  IsAsymptoticNonIncreasing.of_antitoneOn isPosProbDensity_ex6F.isProbDensity.nonneg zero_lt_one
    (fun _ hx ↦ ex6F_pos (zero_le_one.trans hx))
    (antitoneOn_ex6F.mono (Ici_subset_Ici.mpr zero_le_one))

/-- `ex6F` belongs to the almost decreasing class `𝒟`. -/
theorem isAlmostDecreasing_ex6F : IsAlmostDecreasing ex6F :=
  isAsymptoticNonIncreasing_ex6F.isAlmostDecreasing

end Monotonicity

/-! ### 4. Long-Tailed Property ($\mathcal{L}$) -/

section LongTailed

private noncomputable def ex6Knot (k : ℕ) : ℝ :=
  if k % 2 = 0 then ex6A (k / 2) else ex6B (k / 2)

private lemma ex6Knot_two_mul (n : ℕ) : ex6Knot (2 * n) = ex6A n := by simp [ex6Knot]

private lemma ex6Knot_two_mul_add_one (n : ℕ) : ex6Knot (2 * n + 1) = ex6B n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [ex6Knot, hdiv]

private lemma strictMono_ex6Knot : StrictMono ex6Knot :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n = 2 * n by omega, ex6Knot_two_mul, ex6Knot_two_mul_add_one]
      exact ex6A_lt_ex6B n
    · rw [ex6Knot_two_mul_add_one, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ex6Knot_two_mul]
      exact ex6B_lt_ex6A_succ n

private lemma tendsto_div_two_atTop : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩

private lemma tendsto_ex6Knot_atTop : Tendsto ex6Knot atTop atTop :=
  tendsto_atTop_mono
    (fun k ↦ by dsimp only [ex6Knot]; split_ifs; exacts [le_rfl, (ex6A_lt_ex6B _).le])
    (tendsto_ex6A_atTop.comp tendsto_div_two_atTop)

private lemma tendsto_ex6Knot_gap :
    Tendsto (fun k : ℕ ↦ ex6Knot (k + 1) - ex6Knot k) atTop atTop := by
  have hlb : ∀ k : ℕ, (1 / 2 : ℝ) * Real.exp ((k / 2 : ℕ) : ℝ) ≤
      ex6Knot (k + 1) - ex6Knot k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show (n + n) / 2 = n by omega, show n + n = 2 * n by omega, ex6Knot_two_mul,
        ex6Knot_two_mul_add_one, ex6B_sub_ex6A]
      have h1 : Real.exp (n : ℝ) ≤ Real.exp (3 * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [Real.exp_pos (n : ℝ)]
    · rw [show (2 * n + 1) / 2 = n by omega, ex6Knot_two_mul_add_one,
        show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ex6Knot_two_mul]
      have hexp : Real.exp (n : ℝ) ≤ Real.exp ((n : ℝ) ^ 2 + 2 * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hcoef : (1 / 2 : ℝ) ≤ Real.exp 1 - 2 := by linarith [Real.exp_one_gt_d9]
      exact (mul_le_mul hcoef hexp (Real.exp_pos _).le (by linarith)).trans (ex6A_sub_ex6B_lb n)
  exact tendsto_atTop_mono hlb
    (Filter.Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_div_two_atTop)))

private lemma ex6Raw_lipschitz_AB {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC : ex6Val m * Real.exp (-(3 * (m : ℝ))) ≤ C) :
    ∀ u ∈ Icc (ex6A m) (ex6B m), ∀ v ∈ Icc (ex6A m) (ex6B m),
      |ex6Raw u - ex6Raw v| ≤ C * |u - v| := by
  intro u hu v hv
  rw [ex6Raw_of_mem_Icc_AB hm hu, ex6Raw_of_mem_Icc_AB hm hv]
  refine (abs_segLerp_sub_le (ex6A m) (ex6B m) (ex6Val m) (ex6Val (m + 1)) u v).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [ex6B_sub_ex6A, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (sub_nonpos.mpr (ex6Val_anti hm (Nat.le_succ m))), neg_sub]
  calc (ex6Val m - ex6Val (m + 1)) / Real.exp (3 * (m : ℝ))
      ≤ ex6Val m / Real.exp (3 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith [ex6Val_nonneg (m + 1)]) (Real.exp_pos _).le
    _ = ex6Val m * Real.exp (-(3 * (m : ℝ))) := by rw [div_eq_mul_inv, Real.exp_neg]
    _ ≤ C := hC

private lemma ex6Raw_lipschitz_BA {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) :
    ∀ u ∈ Icc (ex6B m) (ex6A (m + 1)), ∀ v ∈ Icc (ex6B m) (ex6A (m + 1)),
      |ex6Raw u - ex6Raw v| ≤ C * |u - v| := by
  intro u hu v hv
  rw [ex6Raw_of_mem_Icc_BA hm hu, ex6Raw_of_mem_Icc_BA hm hv, sub_self, abs_zero]
  exact mul_nonneg hC (abs_nonneg _)

private lemma ex6Raw_lipschitz_window {k : ℕ} (hk : 4 ≤ k) :
    ∀ u ∈ Icc (ex6Knot (k - 1)) (ex6Knot (k + 2)),
      ∀ v ∈ Icc (ex6Knot (k - 1)) (ex6Knot (k + 2)),
        |ex6Raw u - ex6Raw v| ≤
          (ex6Val (k / 2) * Real.exp (-(3 * ((k / 2 : ℕ) : ℝ)))) * |u - v| := by
  set n : ℕ := k / 2
  set C : ℝ := ex6Val n * Real.exp (-(3 * (n : ℝ)))
  have hn2 : 2 ≤ n := by omega
  have hC_nn : 0 ≤ C := mul_nonneg (ex6Val_nonneg n) (Real.exp_pos _).le
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmn : m = n := by omega
    subst hmn
    have hk1 : k - 1 = 2 * (n - 1) + 1 := by omega
    have hk2 : k + 2 = 2 * (n + 1) := by omega
    have hba : ex6B (n - 1) ≤ ex6A n := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using (ex6B_lt_ex6A_succ (n - 1)).le
    rw [hk1, hk2, ex6Knot_two_mul_add_one, ex6Knot_two_mul]
    have h12 := abs_sub_le_of_Icc_union (b := ex6A n) hba (ex6A_lt_ex6B n).le
      (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        ex6Raw_lipschitz_BA (m := n - 1) (by omega) hC_nn)
      (ex6Raw_lipschitz_AB (m := n) (by omega) le_rfl)
    exact abs_sub_le_of_Icc_union (b := ex6B n) (hba.trans (ex6A_lt_ex6B n).le)
      (ex6B_lt_ex6A_succ n).le h12 (ex6Raw_lipschitz_BA (m := n) (by omega) hC_nn)
  · have hmn : m = n := by omega
    subst hmn
    have hk1 : k - 1 = 2 * n := by omega
    have hk2 : k + 2 = 2 * (n + 1) + 1 := by omega
    rw [hk1, hk2, ex6Knot_two_mul, ex6Knot_two_mul_add_one]
    have hC_succ : ex6Val (n + 1) * Real.exp (-(3 * ((n + 1 : ℕ) : ℝ))) ≤ C :=
      mul_le_mul (ex6Val_anti (by omega) (Nat.le_succ n))
        (Real.exp_le_exp.mpr (by push_cast; linarith)) (Real.exp_pos _).le (ex6Val_nonneg n)
    have h12 := abs_sub_le_of_Icc_union (b := ex6B n)
      (ex6A_lt_ex6B n).le (ex6B_lt_ex6A_succ n).le
      (ex6Raw_lipschitz_AB (m := n) (by omega) le_rfl)
      (ex6Raw_lipschitz_BA (m := n) (by omega) hC_nn)
    exact abs_sub_le_of_Icc_union (b := ex6A (n + 1))
      ((ex6A_lt_ex6B n).le.trans (ex6B_lt_ex6A_succ n).le) (ex6A_lt_ex6B (n + 1)).le
      h12 (ex6Raw_lipschitz_AB (m := n + 1) (by omega) hC_succ)

private lemma tendsto_ex6_slope_ratio :
    Tendsto
      (fun k : ℕ ↦ (ex6Val (k / 2) * Real.exp (-(3 * ((k / 2 : ℕ) : ℝ)))) /
        ex6Val (k / 2 + 1))
      atTop (𝓝 0) := by
  have hub : ∀ᶠ k : ℕ in atTop,
      (ex6Val (k / 2) * Real.exp (-(3 * ((k / 2 : ℕ) : ℝ)))) / ex6Val (k / 2 + 1) ≤
        16 * Real.exp 1 * (Real.exp (-1)) ^ (k / 2) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    set n : ℕ := k / 2
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (ex6Val n * Real.exp (-(3 * (n : ℝ)))) / ex6Val (n + 1) =
        Real.exp (1 - (n : ℝ)) * ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4) := by
      rw [ex6Val_def, ex6Val_def]
      have hexp_eq :
          Real.exp (-((n : ℝ) ^ 2)) * Real.exp (-(3 * (n : ℝ))) /
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2)) = Real.exp (1 - (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; push_cast; ring
      rw [div_pow, ← hexp_eq]
      field_simp [pow_ne_zero 4 hn_pos.ne',
        pow_ne_zero 4 (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    have hfrac : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4 ≤ 16 := by
      have h1 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        push_cast; linarith
      calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = 16 := by norm_num
    have hexp_split : Real.exp (1 - (n : ℝ)) = Real.exp 1 * (Real.exp (-1)) ^ n := by
      rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
    rw [hratio, hexp_split]
    calc Real.exp 1 * (Real.exp (-1)) ^ n * ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4)
        ≤ Real.exp 1 * (Real.exp (-1)) ^ n * 16 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 16 * Real.exp 1 * (Real.exp (-1)) ^ n := by ring
  have hzero : Tendsto (fun k : ℕ ↦ 16 * Real.exp 1 * (Real.exp (-1)) ^ (k / 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (Real.exp (-1)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa only [Function.comp_def, mul_zero] using
      (hpow.comp tendsto_div_two_atTop).const_mul (16 * Real.exp 1)
  exact squeeze_zero' (Eventually.of_forall fun k ↦
    div_nonneg (mul_nonneg (ex6Val_nonneg _) (Real.exp_pos _).le) (ex6Val_nonneg _)) hub hzero

/-- `ex6Raw` belongs to the long-tailed function class `ℒ`. -/
theorem isLongTailedFn_ex6Raw : IsLongTailedFn ex6Raw := by
  refine isLongTailedFn_of_block_lipschitz
    (a := ex6Knot)
    (L := fun k ↦ ex6Val (k / 2) * Real.exp (-(3 * ((k / 2 : ℕ) : ℝ))))
    (m := fun k ↦ ex6Val (k / 2 + 1))
    measurable_ex6Raw ex6Raw_nonneg strictMono_ex6Knot tendsto_ex6Knot_atTop tendsto_ex6Knot_gap
    (Eventually.of_forall fun k ↦ ex6Val_pos (Nat.succ_le_succ (Nat.zero_le _)))
    tendsto_ex6_slope_ratio ?_
    (eventually_atTop.mpr ⟨4, fun _ hk ↦ ex6Raw_lipschitz_window hk⟩)
  filter_upwards [eventually_ge_atTop 2] with k hk x hx
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show (n + n) / 2 = n by omega]
    rw [show n + n = 2 * n by omega, ex6Knot_two_mul, ex6Knot_two_mul_add_one] at hx
    exact (ex6Raw_bounds_on_block (by omega : 1 ≤ n)
      ⟨hx.1.le, hx.2.trans (ex6B_lt_ex6A_succ n).le⟩).1
  · rw [show (2 * n + 1) / 2 = n by omega]
    rw [ex6Knot_two_mul_add_one, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ex6Knot_two_mul] at hx
    rw [ex6Raw_of_mem_Ioc_BA (by omega : 1 ≤ n) hx]

/-- `ex6F` belongs to the long-tailed function class `ℒ`. -/
theorem isLongTailedFn_ex6F : IsLongTailedFn ex6F := by
  have h : ex6F = normalizeDensity ex6Raw := funext ex6F_def
  rw [h, isLongTailedFn_normalizeDensity_iff integral_ex6Raw_pos]
  exact isLongTailedFn_ex6Raw

end LongTailed

/-! ### 5. Non-Subexponentiality ($\mathcal{S}^c$) and Main Theorem -/

section NonSubexponential

private lemma setIntegral_ex6Raw_Ioc_lb {m : ℕ} (hm : 1 ≤ m) :
    (Real.exp 1 - 2) * Real.exp (-1) * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
      ∫ y in Ioc (ex6A m) (ex6A (m + 1)), ex6Raw y := by
  rw [setIntegral_ex6Raw_Ioc hm]
  have hfirst_nn : 0 ≤ (ex6Val m + ex6Val (m + 1)) * (ex6B m - ex6A m) / 2 :=
    div_nonneg (mul_nonneg (add_nonneg (ex6Val_nonneg m) (ex6Val_nonneg (m + 1)))
      (sub_nonneg.mpr (ex6A_lt_ex6B m).le)) (by norm_num)
  have hsecond : (Real.exp 1 - 2) * Real.exp (-1) * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
      ex6Val (m + 1) * (ex6A (m + 1) - ex6B m) := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (ex6A_sub_ex6B_lb m) (ex6Val_nonneg (m + 1)))
    rw [ex6Val_def]
    have hexp_eq :
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)) * Real.exp ((m : ℝ) ^ 2 + 2 * (m : ℝ)) =
          Real.exp (-1) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [← hexp_eq]; ring
  linarith

private lemma ex6_subinterval_le_ex6A {k : ℕ} (hk : 3 ≤ k) :
    ex6A (2 * k + 1) + ex6B (k ^ 2 - 1) ≤ ex6A (k ^ 2) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk4 : 9 * (k : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by nlinarith
  have hn_cast : ((k ^ 2 - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k ^ 2), Nat.cast_pow, Nat.cast_one]
  have he1 : (((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ ((k ^ 2 : ℕ) : ℝ) ^ 2 - 2 := by
    push_cast; nlinarith
  have he2 : (((k ^ 2 - 1 : ℕ) : ℝ) ^ 2) ≤ ((k ^ 2 : ℕ) : ℝ) ^ 2 - 2 := by
    rw [hn_cast, Nat.cast_pow]; nlinarith
  have he3 : 3 * ((k ^ 2 - 1 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ 2 - 2 := by
    rw [hn_cast, Nat.cast_pow]; nlinarith
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [two_lt_exp_one]
  rw [ex6A_def, ex6B_def, ex6A_def]
  calc Real.exp (((2 * k + 1 : ℕ) : ℝ) ^ 2) +
        (Real.exp (((k ^ 2 - 1 : ℕ) : ℝ) ^ 2) + Real.exp (3 * ((k ^ 2 - 1 : ℕ) : ℝ)))
      ≤ 3 * Real.exp (((k ^ 2 : ℕ) : ℝ) ^ 2 - 2) := by
        linarith [Real.exp_le_exp.mpr he1, Real.exp_le_exp.mpr he2, Real.exp_le_exp.mpr he3]
    _ ≤ Real.exp 2 * Real.exp (((k ^ 2 : ℕ) : ℝ) ^ 2 - 2) :=
        mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = Real.exp (((k ^ 2 : ℕ) : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma ex6_ratio_lb {k : ℕ} (hk : 3 ≤ k) {y : ℝ}
    (hy : y ∈ Icc (ex6A (2 * k)) (ex6A (2 * k + 1))) :
    Real.exp (2 * (k : ℝ) ^ 2 + 1) * ex6F (ex6B (k ^ 2)) ≤ ex6F (ex6B (k ^ 2) - y) := by
  have hk2_ge : 2 ≤ k ^ 2 := by nlinarith
  have hlow : ex6B (k ^ 2 - 1) ≤ ex6B (k ^ 2) - y := by
    linarith [ex6_subinterval_le_ex6A hk, ex6A_lt_ex6B (k ^ 2), hy.2]
  have hhigh : ex6B (k ^ 2) - y ≤ ex6A (k ^ 2) := by
    have hsub : ex6B (k ^ 2) - ex6A (k ^ 2) ≤ ex6A (2 * k) := by
      rw [ex6B_sub_ex6A, ex6A_def]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    linarith [hy.1]
  have hshift_eq : ex6Raw (ex6B (k ^ 2) - y) = ex6Val (k ^ 2) := by
    have hmem : ex6B (k ^ 2) - y ∈ Icc (ex6B (k ^ 2 - 1)) (ex6A ((k ^ 2 - 1) + 1)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k ^ 2)]; exact ⟨hlow, hhigh⟩
    rw [ex6Raw_of_mem_Icc_BA (by omega : 1 ≤ k ^ 2 - 1) hmem,
      Nat.sub_add_cancel (by omega : 1 ≤ k ^ 2)]
  rw [ex6F_def, ex6F_def, normalizeDensity_def, normalizeDensity_def, hshift_eq,
    ex6Raw_ex6B (by omega : 1 ≤ k ^ 2), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr integral_ex6Raw_pos.le)
  rw [ex6Val_def, ex6Val_def, ← mul_assoc]
  have hexp_eq :
      Real.exp (2 * (k : ℝ) ^ 2 + 1) * Real.exp (-(((k ^ 2 + 1 : ℕ) : ℝ) ^ 2)) =
        Real.exp (-(((k ^ 2 : ℕ) : ℝ) ^ 2)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hpos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos hpos 4) (pow_le_pow_left₀ hpos.le (Nat.cast_le.mpr (Nat.le_succ _)) 4))
    (Real.exp_pos _).le

private lemma tendsto_ex6_subinterval_prod_atTop :
    Tendsto
      (fun k : ℕ ↦
        Real.exp (2 * (k : ℝ) ^ 2 + 1) * ∫ y in Icc (ex6A (2 * k)) (ex6A (2 * k + 1)), ex6F y)
      atTop atTop := by
  let κ : ℝ := (∫ t, ex6Raw t)⁻¹ * ((Real.exp 1 - 2) * Real.exp (-1))
  have hκ_pos : 0 < κ :=
    mul_pos (inv_pos.mpr integral_ex6Raw_pos)
      (mul_pos (sub_pos.mpr two_lt_exp_one) (Real.exp_pos _))
  refine tendsto_atTop_mono' atTop ?_
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < κ / 2187) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hint_lb : κ * (((2 * k + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
      ∫ y in Icc (ex6A (2 * k)) (ex6A (2 * k + 1)), ex6F y := by
    rw [integral_Icc_eq_integral_Ioc]
    simp_rw [ex6F_def, normalizeDensity_def]
    rw [integral_const_mul]
    dsimp only [κ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (setIntegral_ex6Raw_Ioc_lb (by omega : 1 ≤ 2 * k))
      (inv_nonneg.mpr integral_ex6Raw_pos.le)
  have hexp_lb : (k : ℝ) ^ 6 / 27 ≤ Real.exp (2 * (k : ℝ) ^ 2 + 1) := by
    have hcube : ((k : ℝ) ^ 2 / 3) ^ 3 ≤ (Real.exp ((k : ℝ) ^ 2 / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / 3)]) 3
    have hexp_cube : (Real.exp ((k : ℝ) ^ 2 / 3)) ^ 3 = Real.exp ((k : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (k : ℝ) ^ 6 / 27 = ((k : ℝ) ^ 2 / 3) ^ 3 := by ring
      _ ≤ Real.exp ((k : ℝ) ^ 2) := hexp_cube ▸ hcube
      _ ≤ Real.exp (2 * (k : ℝ) ^ 2 + 1) := Real.exp_le_exp.mpr (by nlinarith)
  have hinv_lb : (81 * (k : ℝ) ^ 4)⁻¹ ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have hle : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by push_cast; linarith
    calc (((2 * k + 1 : ℕ) : ℝ) ^ 4) ≤ (3 * (k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hle 4
      _ = 81 * (k : ℝ) ^ 4 := by ring
  have h1 : (κ / 2187) * (k : ℝ) ≤ κ * ((k : ℝ) ^ 6 / 27 * (81 * (k : ℝ) ^ 4)⁻¹) := by
    have heq : (k : ℝ) ^ 6 / 27 * (81 * (k : ℝ) ^ 4)⁻¹ = (k : ℝ) ^ 2 / 2187 := by
      field_simp [hk_pos.ne']; ring
    rw [heq]; nlinarith [hκ_pos, nat_le_sq_real k]
  calc (κ / 2187) * (k : ℝ)
      ≤ κ * ((k : ℝ) ^ 6 / 27 * (81 * (k : ℝ) ^ 4)⁻¹) := h1
    _ ≤ κ * (Real.exp (2 * (k : ℝ) ^ 2 + 1) * (((2 * k + 1 : ℕ) : ℝ) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hexp_lb hinv_lb (by positivity) (Real.exp_pos _).le) hκ_pos.le
    _ = Real.exp (2 * (k : ℝ) ^ 2 + 1) * (κ * (((2 * k + 1 : ℕ) : ℝ) ^ 4)⁻¹) := by ring
    _ ≤ Real.exp (2 * (k : ℝ) ^ 2 + 1) *
          ∫ y in Icc (ex6A (2 * k)) (ex6A (2 * k + 1)), ex6F y :=
        mul_le_mul_of_nonneg_left hint_lb (Real.exp_pos _).le

/-- `ex6F` is not subexponential (`ex6F ∉ 𝒮`). -/
theorem not_isSubexpDensity_ex6F : ¬ IsSubexpDensity ex6F := by
  have hsq_top : Tendsto (fun k : ℕ ↦ k ^ 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ hk.trans (by rw [sq]; exact Nat.le_mul_self k)⟩
  have hx_top : Tendsto (fun k : ℕ ↦ ex6B (k ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (ex6A_lt_ex6B (k ^ 2)).le) (tendsto_ex6A_atTop.comp hsq_top)
  refine not_isSubexpDensity_of_subinterval_lb isPosProbDensity_ex6F hx_top ?_ ?_ ?_
    tendsto_ex6_subinterval_prod_atTop
  · filter_upwards [eventually_ge_atTop 3] with k hk
    refine ⟨(ex6A_pos _).le, strictMono_ex6A.monotone (Nat.le_succ _), ?_⟩
    have hb_pos : 0 < ex6B (k ^ 2 - 1) := (ex6A_pos _).trans (ex6A_lt_ex6B _)
    linarith [ex6_subinterval_le_ex6A hk, ex6A_lt_ex6B (k ^ 2)]
  · exact Eventually.of_forall fun k ↦ ex6F_pos ((ex6A_pos _).trans (ex6A_lt_ex6B _)).le
  · filter_upwards [eventually_ge_atTop 3] with k hk y hy
    exact ex6_ratio_lb hk hy

/-- Combined Example 6 headline theorem: `ex6F` is a positive-half probability density belonging
to `ℒ ∩ 𝒮^c ∩ 𝒜`. -/
theorem example6 :
    IsPosProbDensity ex6F ∧ IsLongTailedFn ex6F ∧ ¬ IsSubexpDensity ex6F ∧
      IsAsymptoticNonIncreasing ex6F :=
  ⟨isPosProbDensity_ex6F, isLongTailedFn_ex6F, not_isSubexpDensity_ex6F,
    isAsymptoticNonIncreasing_ex6F⟩

end NonSubexponential

end Papers.arxiv_2308_16727
