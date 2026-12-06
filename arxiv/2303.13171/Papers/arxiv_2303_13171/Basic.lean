module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Preliminaries, Regularity Hypotheses, and Riemann-Sum Estimates

This module formalizes Section 2, Remark 2, and the deterministic Riemann-sum approximation of
Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23):

1. **Sequence space $\ell^2(\mathbb{R})$ and coordinate projections**: defines `SeqL2` as
   `lp (fun _ : ℕ ↦ ℝ) 2` and finite-rank coordinate truncation `projL2 k` keeping the first `k`
   coordinates (`0, ..., k - 1` in zero-based indexing), proving orthogonality, Pythagoras
   `‖v - projL2 k v‖ ^ 2 + ‖projL2 k v‖ ^ 2 = ‖v‖ ^ 2`, norm monotonicity, and `ℓ²` norm formulas.
2. **Asymptotic relations, generalized inverse, and admissible truncation classes**: formalizes
   `AsympLe` (`a ≲ b`), `AsympEq` (`a ≈ b`), `LittleO`, `BigOmega`, decay sequences `IsDecaySeq`,
   generalized inverse `decayInv`, and the admissible truncation class `admissibleTruncations δ`
   (`\mathcal{G}_\delta`), proving nonemptiness (`exists_mem_admissibleTruncations`) and
   antitonicity in `δ` (`admissibleTruncations_anti`).
3. **Model regularity hypotheses `(A1)`–`(A4)` and `(S1)`–`(S3)`**: defines `DriftHypotheses` and
   `DiffusionHypotheses`, derives uniform first- and second-order spatial derivative bounds
   (`DriftHypotheses.abs_deriv_le`, `DriftHypotheses.abs_deriv2_le`), defines asymptotic constants
   `constNoneq` ($\mathcal{C}_{noneq}$) and `constEq` ($\mathcal{C}_{eq}$), proves
   `0 ≤ constNoneq T σ ≤ constEq T σ`, and proves the deterministic Riemann-sum convergence bounds
   for `‖projL2 M (σ (t j))‖` and `‖projL2 M (σ (t j))‖ ^ 2`.

## Main declarations

* `Papers.arxiv_2303_13171.SeqL2`, `Papers.arxiv_2303_13171.projL2`,
  `Papers.arxiv_2303_13171.projL2_apply`, `Papers.arxiv_2303_13171.norm_projL2_sq`,
  `Papers.arxiv_2303_13171.norm_sub_projL2_sq_add_norm_projL2_sq`,
  `Papers.arxiv_2303_13171.norm_projL2_le`, `Papers.arxiv_2303_13171.norm_sub_projL2_le`,
  `Papers.arxiv_2303_13171.norm_projL2_mono`: coordinate truncations on $\ell^2(\mathbb{R})$.
* `Papers.arxiv_2303_13171.AsympLe`, `Papers.arxiv_2303_13171.AsympEq`,
  `Papers.arxiv_2303_13171.LittleO`, `Papers.arxiv_2303_13171.BigOmega`,
  `Papers.arxiv_2303_13171.IsDecaySeq`, `Papers.arxiv_2303_13171.decayInv`,
  `Papers.arxiv_2303_13171.admissibleTruncations`,
  `Papers.arxiv_2303_13171.exists_mem_admissibleTruncations`,
  `Papers.arxiv_2303_13171.admissibleTruncations_anti`: asymptotic relations and truncation
  sequence class $\mathcal{G}_\delta$.
* `Papers.arxiv_2303_13171.DriftHypotheses`,
  `Papers.arxiv_2303_13171.DriftHypotheses.abs_deriv_le`,
  `Papers.arxiv_2303_13171.DriftHypotheses.abs_deriv2_le`,
  `Papers.arxiv_2303_13171.DiffusionHypotheses`, `Papers.arxiv_2303_13171.constNoneq`,
  `Papers.arxiv_2303_13171.constEq`, `Papers.arxiv_2303_13171.constNoneq_le_constEq`,
  `Papers.arxiv_2303_13171.norm_sum_projL2_sub_integral_le`,
  `Papers.arxiv_2303_13171.norm_sq_sum_projL2_sub_integral_le`: model regularity, asymptotic
  constants, and Riemann-sum error bounds.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Section 2, Eq. (11) (Remark 2):
    `SeqL2`, `projL2`, `AsympLe`, `AsympEq`, `IsDecaySeq`, `decayInv`, `admissibleTruncations`,
    `exists_mem_admissibleTruncations`, `admissibleTruncations_anti`, `DriftHypotheses`,
    `DriftHypotheses.abs_deriv_le`, `DriftHypotheses.abs_deriv2_le`, `DiffusionHypotheses`,
    `constNoneq`, `constEq`, `constNoneq_le_constEq`.
  * Fact 2, Eq. (59): `norm_sum_projL2_sub_integral_le`,
    `norm_sq_sum_projL2_sub_integral_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Sequence space $\ell^2(\mathbb{R})$ and coordinate projections -/

section SequenceSpace

/-- The real Hilbert space $\ell^2(\mathbb{R})$ of square-summable real sequences indexed by
`ℕ`. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Finite-rank coordinate projection $P_k : \ell^2(\mathbb{R}) \to \ell^2(\mathbb{R})$ retaining
the first `k` coordinates (`0, ..., k - 1`) and zeroing coordinates `≥ k`. -/
noncomputable def projL2 (k : ℕ) (v : SeqL2) : SeqL2 :=
  ∑ i ∈ range k, lp.single 2 i (v i)

/-- Definitional expansion of `projL2`. -/
theorem projL2_def (k : ℕ) :
    projL2 k = fun v : SeqL2 ↦ ∑ i ∈ range k, lp.single 2 i (v i) := by
  ext v
  rfl

/-- Coordinate evaluation of `projL2 k v`. -/
@[simp, grind =]
theorem projL2_apply (k : ℕ) (v : SeqL2) (j : ℕ) :
    projL2 k v j = if j < k then v j else 0 := by
  simp only [projL2, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  split_ifs with hjk
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (mem_range.mpr hjk) hj
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : j ≠ i := fun h ↦ hjk (h ▸ mem_range.mp hi)
    simp [Pi.single_eq_of_ne hij]

/-- Zero-coordinate projection vanishes identically. -/
@[simp, grind =]
theorem projL2_zero (v : SeqL2) : projL2 0 v = 0 := by
  simp [projL2]

/-- Step relation `projL2 (k + 1) v = projL2 k v + lp.single 2 k (v k)`. -/
theorem projL2_succ (k : ℕ) (v : SeqL2) :
    projL2 (k + 1) v = projL2 k v + lp.single 2 k (v k) := by
  simp [projL2, Finset.sum_range_succ]

/-- `projL2 k` is additive. -/
@[simp, grind =]
theorem projL2_add (k : ℕ) (u v : SeqL2) :
    projL2 k (u + v) = projL2 k u + projL2 k v := by
  ext j
  simp only [projL2_apply, lp.coeFn_add, Pi.add_apply]
  split_ifs <;> ring

/-- `projL2 k` is homogeneous. -/
@[simp, grind =]
theorem projL2_smul (k : ℕ) (c : ℝ) (v : SeqL2) :
    projL2 k (c • v) = c • projL2 k v := by
  ext j
  simp only [projL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `projL2 k` commutes with subtraction. -/
@[simp, grind =]
theorem projL2_sub (k : ℕ) (u v : SeqL2) :
    projL2 k (u - v) = projL2 k u - projL2 k v := by
  ext j
  simp only [projL2_apply, lp.coeFn_sub, Pi.sub_apply]
  split_ifs <;> ring

/-- `projL2 k` is idempotent. -/
@[simp, grind =]
theorem projL2_idem (k : ℕ) (v : SeqL2) :
    projL2 k (projL2 k v) = projL2 k v := by
  ext j
  simp only [projL2_apply]
  split_ifs <;> rfl

/-- Inner product of `projL2 k u` with any `v : SeqL2` is the finite coordinate inner product. -/
theorem inner_projL2_left (k : ℕ) (u v : SeqL2) :
    ⟪projL2 k u, v⟫_ℝ = ∑ i ∈ range k, u i * v i := by
  simp only [projL2, sum_inner, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Orthogonality of the residual `v - projL2 k v` and the projection `projL2 k w`. -/
theorem inner_sub_projL2_projL2 (k : ℕ) (v w : SeqL2) :
    ⟪v - projL2 k v, projL2 k w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_projL2_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp [projL2_apply, mem_range.mp hi]

/-- Exact finite-sum formula `‖projL2 k v‖ ^ 2 = ∑ i ∈ range k, (v i) ^ 2`. -/
theorem norm_projL2_sq (k : ℕ) (v : SeqL2) :
    ‖projL2 k v‖ ^ 2 = ∑ i ∈ range k, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_projL2_left]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [projL2_apply, mem_range.mp hi, sq]

/-- Pythagorean identity `‖v - projL2 k v‖ ^ 2 + ‖projL2 k v‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem norm_sub_projL2_sq_add_norm_projL2_sq (k : ℕ) (v : SeqL2) :
    ‖v - projL2 k v‖ ^ 2 + ‖projL2 k v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : ⟪v - projL2 k v, projL2 k v⟫_ℝ = 0 := inner_sub_projL2_projL2 k v v
  have hsum : (v - projL2 k v) + projL2 k v = v := sub_add_cancel v _
  have hpyth := norm_add_sq_real (v - projL2 k v) (projL2 k v)
  rw [hsum, horth] at hpyth
  linarith

/-- Contraction bound `‖projL2 k v‖ ≤ ‖v‖`. -/
theorem norm_projL2_le (k : ℕ) (v : SeqL2) : ‖projL2 k v‖ ≤ ‖v‖ := by
  have hsq : ‖projL2 k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hpyth := norm_sub_projL2_sq_add_norm_projL2_sq k v
    linarith [sq_nonneg ‖v - projL2 k v‖]
  nlinarith [norm_nonneg (projL2 k v), norm_nonneg v]

/-- Residual contraction bound `‖v - projL2 k v‖ ≤ ‖v‖`. -/
theorem norm_sub_projL2_le (k : ℕ) (v : SeqL2) : ‖v - projL2 k v‖ ≤ ‖v‖ := by
  have hsq : ‖v - projL2 k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hpyth := norm_sub_projL2_sq_add_norm_projL2_sq k v
    linarith [sq_nonneg ‖projL2 k v‖]
  nlinarith [norm_nonneg (v - projL2 k v), norm_nonneg v]

/-- Difference contraction bound `‖projL2 k u - projL2 k v‖ ≤ ‖u - v‖`. -/
theorem norm_projL2_sub_projL2_le (k : ℕ) (u v : SeqL2) :
    ‖projL2 k u - projL2 k v‖ ≤ ‖u - v‖ := by
  rw [← projL2_sub]
  exact norm_projL2_le k (u - v)

/-- Monotonicity of projected norms `‖projL2 k v‖ ≤ ‖projL2 m v‖` for `k ≤ m`. -/
theorem norm_projL2_mono {k m : ℕ} (hkm : k ≤ m) (v : SeqL2) :
    ‖projL2 k v‖ ≤ ‖projL2 m v‖ := by
  have hsq : ‖projL2 k v‖ ^ 2 ≤ ‖projL2 m v‖ ^ 2 := by
    rw [norm_projL2_sq, norm_projL2_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) fun _ _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (projL2 k v), norm_nonneg (projL2 m v)]

end SequenceSpace

/-! ### Section 2: Asymptotic relations, generalized inverse, and truncation classes -/

section Asymptotics

/-- Asymptotic upper bound $a_n \lessapprox b_n$ (`n → +∞`), meaning $b_n > 0$ eventually,
$a_n / b_n$ is eventually bounded above, and $\limsup_{n \to \infty} a_n / b_n \le 1$. -/
def AsympLe (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < b n) ∧ IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a n / b n) ∧
    limsup (fun n ↦ a n / b n) atTop ≤ 1

/-- Asymptotic equivalence $a_n \approx b_n$ (`n → +∞`), meaning $b_n > 0$ eventually and
$\lim_{n \to \infty} a_n / b_n = 1$. -/
def AsympEq (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ a n / b n) atTop (𝓝 1)

/-- Little-$o$ relation $a_n = o(b_n)$ (`n → +∞`) for eventually positive `b`. -/
def LittleO (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ a n / b n) atTop (𝓝 0)

/-- Big-$\Omega$ lower-bound relation $a_n = \Omega(b_n)$ (`n → +∞`). -/
def BigOmega (a b : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ n in atTop, C * b n ≤ a n

/-- Definitional unfolding of `AsympLe`. -/
theorem asympLe_def (a b : ℕ → ℝ) :
    AsympLe a b =
      ((∀ᶠ n in atTop, 0 < b n) ∧ IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a n / b n) ∧
        limsup (fun n ↦ a n / b n) atTop ≤ 1) := by
  simp [AsympLe]

/-- Definitional unfolding of `AsympEq`. -/
theorem asympEq_def (a b : ℕ → ℝ) :
    AsympEq a b = ((∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ a n / b n) atTop (𝓝 1)) := by
  simp [AsympEq]

/-- Characterization of `AsympLe`. -/
@[grind =]
theorem asympLe_iff {a b : ℕ → ℝ} :
    AsympLe a b ↔
      (∀ᶠ n in atTop, 0 < b n) ∧ IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a n / b n) ∧
        limsup (fun n ↦ a n / b n) atTop ≤ 1 :=
  Iff.rfl

/-- Characterization of `AsympEq`. -/
@[grind =]
theorem asympEq_iff {a b : ℕ → ℝ} :
    AsympEq a b ↔ (∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ a n / b n) atTop (𝓝 1) :=
  Iff.rfl

/-- Asymptotic equivalence implies `AsympLe`. -/
theorem AsympEq.asympLe {a b : ℕ → ℝ} (h : AsympEq a b) : AsympLe a b :=
  ⟨h.1, h.2.isBoundedUnder_le, h.2.limsup_eq.le⟩

/-- Characterization of `AsympLe` via eventual strict upper bounds above `1`. -/
theorem asympLe_iff_eventually_lt {a b : ℕ → ℝ} :
    AsympLe a b ↔ (∀ᶠ n in atTop, 0 < b n) ∧ ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, a n / b n < c := by
  rw [asympLe_iff]
  refine ⟨fun ⟨hb, hbdd, hls⟩ ↦ ⟨hb, fun c hc ↦ eventually_lt_of_limsup_lt (hls.trans_lt hc) hbdd⟩,
    fun ⟨hb, hall⟩ ↦ ⟨hb, ⟨2, eventually_map.mpr ((hall 2 one_lt_two).mono fun _ h ↦ h.le)⟩, ?_⟩⟩
  rw [Filter.limsup_eq]
  by_cases h0 : ∀ᶠ n in atTop, a n / b n ≤ 0
  · exact (Real.sInf_nonpos' ⟨0, h0, le_rfl⟩).trans zero_le_one
  · have hbb : BddBelow {d : ℝ | ∀ᶠ n in atTop, a n / b n ≤ d} := by
      refine ⟨0, fun d hd ↦ ?_⟩
      by_contra! hd0
      exact h0 (hd.mono fun n hn ↦ hn.trans hd0.le)
    exact le_of_forall_gt_imp_ge_of_dense fun c hc ↦
      csInf_le hbb ((hall c hc).mono fun _ h ↦ h.le)

/-- Symmetry of asymptotic equivalence `AsympEq`. -/
theorem AsympEq.symm {a b : ℕ → ℝ} (h : AsympEq b a) : AsympEq a b := by
  have hb_pos : ∀ᶠ n in atTop, 0 < b n := by
    have hgt : ∀ᶠ n in atTop, (1 / 2 : ℝ) < b n / a n :=
      h.2.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [h.1, hgt] with n ha hq
    exact (div_pos_iff_of_pos_right ha).mp (by linarith)
  refine ⟨hb_pos, ?_⟩
  have hinv : Tendsto (fun n ↦ (b n / a n)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
    h.2.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [h.1, hb_pos] with n ha hb
  rw [inv_div]

/-- Reciprocal `liminf` criterion for `AsympLe`: if `0 < a n`, `0 < b n` eventually and every
`r < 1` satisfies `r < b n / a n` eventually, then `AsympLe a b`. -/
theorem asympLe_of_forall_lt_one_eventually_lt_div {a b : ℕ → ℝ}
    (ha_pos : ∀ᶠ n in atTop, 0 < a n) (hb_pos : ∀ᶠ n in atTop, 0 < b n)
    (hlim : ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop, r < b n / a n) :
    AsympLe a b := by
  rw [asympLe_iff_eventually_lt]
  refine ⟨hb_pos, fun c hc ↦ ?_⟩
  have hc_pos : 0 < c := zero_lt_one.trans hc
  filter_upwards [ha_pos, hb_pos, hlim c⁻¹ (inv_lt_one_of_one_lt₀ hc)] with n ha hb hq
  have h1 : a n * c⁻¹ < b n := by simpa [mul_comm] using (lt_div_iff₀ ha).mp hq
  have h2 : a n < c * b n := by
    calc a n = (a n * c⁻¹) * c := by field_simp
      _ < b n * c := mul_lt_mul_of_pos_right h1 hc_pos
      _ = c * b n := mul_comm _ _
  exact (div_lt_iff₀ hb).mpr h2

/-- If `|a n - b n| / c n → 0` and `b n / c n → L > 0`, then `a ≈ b`. -/
theorem asympEq_of_abs_sub_div_tendsto_zero {a b c : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc_pos : ∀ᶠ n in atTop, 0 < c n)
    (hb : Tendsto (fun n ↦ b n / c n) atTop (𝓝 L))
    (hdiff : Tendsto (fun n ↦ |a n - b n| / c n) atTop (𝓝 0)) :
    AsympEq a b := by
  have hb_pos : ∀ᶠ n in atTop, 0 < b n := by
    have hgt : ∀ᶠ n in atTop, L / 2 < b n / c n := hb.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hc_pos, hgt] with n hc hq
    exact (div_pos_iff_of_pos_right hc).mp (by linarith)
  refine ⟨hb_pos, ?_⟩
  have h0 : Tendsto (fun n ↦ (a n - b n) / c n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hdiff.congr' ?_
    filter_upwards [hc_pos] with n hc
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc]
  have hquot : Tendsto (fun n ↦ ((a n - b n) / c n) / (b n / c n) + 1) atTop (𝓝 (0 / L + 1)) :=
    (h0.div hb hL.ne').add tendsto_const_nhds
  rw [zero_div, zero_add] at hquot
  refine hquot.congr' ?_
  filter_upwards [hc_pos, hb_pos] with n hc hb
  have hc0 : c n ≠ 0 := hc.ne'
  have hb0 : b n ≠ 0 := hb.ne'
  field_simp
  ring

/-- Characterization of `LittleO`. -/
@[grind =]
theorem littleO_iff {a b : ℕ → ℝ} :
    LittleO a b ↔ (∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ a n / b n) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `BigOmega`. -/
@[grind =]
theorem bigOmega_iff {a b : ℕ → ℝ} :
    BigOmega a b ↔ ∃ C > 0, ∀ᶠ n in atTop, C * b n ≤ a n :=
  Iff.rfl

/-- A decay sequence `δ : ℕ → ℝ` is positive, strictly decreasing, and vanishes at infinity. -/
def IsDecaySeq (δ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < δ k) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝 0)

/-- Every term of a decay sequence is strictly positive. -/
theorem IsDecaySeq.pos {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) (k : ℕ) : 0 < δ k :=
  hδ.1 k

/-- A decay sequence is strictly decreasing. -/
theorem IsDecaySeq.strictAnti {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) : StrictAnti δ :=
  hδ.2.1

/-- A decay sequence tends to `0` at infinity. -/
theorem IsDecaySeq.tendsto {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) : Tendsto δ atTop (𝓝 0) :=
  hδ.2.2

/-- Characterization of `IsDecaySeq`. -/
@[grind =]
theorem isDecaySeq_iff {δ : ℕ → ℝ} :
    IsDecaySeq δ ↔ (∀ k : ℕ, 0 < δ k) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝 0) :=
  Iff.rfl

/-- Generalized inverse
$\delta^{-1}(\varepsilon) = \sup \{m \in \mathbb{N} \mid \varepsilon < \delta(m)\}$
for $\varepsilon > 0$. -/
noncomputable def decayInv (δ : ℕ → ℝ) (ε : ℝ) : ℕ :=
  sSup {m : ℕ | ε < δ m}

/-- Definitional expansion of `decayInv`. -/
theorem decayInv_def (δ : ℕ → ℝ) (ε : ℝ) :
    decayInv δ ε = sSup {m : ℕ | ε < δ m} := by
  rw [decayInv]

/-- Admissible truncation level class $\mathcal{G}_\delta$ of non-decreasing sequences
`G : ℕ → ℕ` diverging to infinity with $n^{1/2} \delta(G(n)) \to 0$. -/
def admissibleTruncations (δ : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {G : ℕ → ℕ | Monotone G ∧ Tendsto G atTop atTop ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (G n)) atTop (𝓝 0)}

/-- Characterization of membership in `admissibleTruncations δ`. -/
@[grind =]
theorem mem_admissibleTruncations_iff {δ : ℕ → ℝ} {G : ℕ → ℕ} :
    G ∈ admissibleTruncations δ ↔
      Monotone G ∧ Tendsto G atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (G n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Any index strictly above `decayInv δ ε` satisfies `δ m ≤ ε` whenever `δ` is a decay sequence
and `ε > 0`. -/
theorem le_of_decayInv_lt {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : decayInv δ ε < m) :
    δ m ≤ ε := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.2.2.eventually (Iio_mem_nhds hε))
  have hbdd : BddAbove {k : ℕ | ε < δ k} := by
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra hkn
    push Not at hkn
    linarith [hN k hkn.le, show ε < δ k from hk]
  exact hm.not_ge (le_csSup hbdd hlt)

/-- Every sequence `G ∈ admissibleTruncations δ` satisfies `decayInv δ (n ^ (-1/2)) ≤ G n` for all
sufficiently large `n`. -/
theorem decayInv_le_of_mem_admissibleTruncations {δ : ℕ → ℝ} (hδ : IsDecaySeq δ)
    {G : ℕ → ℕ} (hG : G ∈ admissibleTruncations δ) :
    ∀ᶠ n : ℕ in atTop, decayInv δ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ G n := by
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * δ (G n) < 1 :=
    hG.2.2.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev1, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hδ_lt : δ (G n) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : δ (G n) < (Real.sqrt (n : ℝ))⁻¹ := by
      calc δ (G n) = (Real.sqrt (n : ℝ) * δ (G n)) * (Real.sqrt (n : ℝ))⁻¹ := by
            field_simp
        _ < 1 * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_lt_mul_of_pos_right hn (inv_pos.mpr hsqrt_pos)
        _ = (Real.sqrt (n : ℝ))⁻¹ := one_mul _
    have h2 : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    rwa [h2] at h1
  rcases Set.eq_empty_or_nonempty {m : ℕ | (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ m} with hemp | hne
  · rw [decayInv, hemp]
    simp
  · refine csSup_le hne fun m hm ↦ ?_
    by_contra hgm
    push Not at hgm
    have hlt : δ m < δ (G n) := hδ.2.1 hgm
    have hm' : (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ m := hm
    linarith

/-- Remark 2: For every decay sequence `δ`, the class $\mathcal{G}_\delta$ is nonempty. -/
theorem exists_mem_admissibleTruncations {δ : ℕ → ℝ} (hδ : IsDecaySeq δ) :
    (admissibleTruncations δ).Nonempty := by
  have hex : ∀ n : ℕ, ∃ k : ℕ, δ k < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hδ.2.2.eventually (Iio_mem_nhds hpos))
    exact ⟨k, hk k le_rfl⟩
  choose k₀ hk₀ using hex
  let G : ℕ → ℕ := Nat.rec (max 0 (k₀ 0)) fun n prev ↦ max prev (max (n + 1) (k₀ (n + 1)))
  have hG_mono : Monotone G := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hG_ge_self : ∀ n : ℕ, n ≤ G n := by
    intro n
    cases n with
    | zero => exact Nat.zero_le _
    | succ m => exact (le_max_left _ _).trans (le_max_right _ _)
  have hG_ge_k₀ : ∀ n : ℕ, k₀ n ≤ G n := by
    intro n
    cases n with
    | zero => exact le_max_right _ _
    | succ m => exact (le_max_right _ _).trans (le_max_right _ _)
  have hG_top : Tendsto G atTop atTop :=
    tendsto_atTop_mono hG_ge_self tendsto_id
  have hlim0 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ (G n)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (hδ.1 _).le) (fun n ↦ ?_) ?_
    · have h1 : δ (G n) ≤ δ (k₀ n) := hδ.2.1.antitone (hG_ge_k₀ n)
      calc Real.sqrt (n : ℝ) * δ (G n) ≤ Real.sqrt (n : ℝ) * δ (k₀ n) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hk₀ n).le (Real.sqrt_nonneg _)
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
              rw [Real.sqrt_eq_rpow]
              have hle1 : (n : ℝ) ^ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
                  (n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ)) := by
                gcongr
                linarith
              have heq2 : (n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [one_div (n : ℝ), ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnpos]
                norm_num
              linarith
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
  exact ⟨G, hG_mono, hG_top, hlim0⟩

/-- Remark 2: Sharper decay bounds `δ' ≤ δ` enlarge the admissible truncation class
`admissibleTruncations δ ⊆ admissibleTruncations δ'`. -/
theorem admissibleTruncations_anti {δ δ' : ℕ → ℝ} (hδ' : ∀ k, 0 < δ' k) (hle : ∀ k, δ' k ≤ δ k) :
    admissibleTruncations δ ⊆ admissibleTruncations δ' := by
  intro G hG
  refine ⟨hG.1, hG.2.1, ?_⟩
  refine squeeze_zero (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (hδ' _).le) (fun n ↦ ?_) hG.2.2
  exact mul_le_mul_of_nonneg_left (hle (G n)) (Real.sqrt_nonneg _)

end Asymptotics

/-! ### Section 3: Drift `(A1)`–`(A4)` and diffusion `(S1)`–`(S3)` regularity hypotheses -/

section RegularityAndConstants

/-- Regularity assumptions `(A1)`–`(A4)` on the drift coefficient `a : ℝ → ℝ → ℝ` over `[0, T] × ℝ`
with Lipschitz/growth constant `C₁ > 0`. -/
structure DriftHypotheses (T C₁ : ℝ) (a : ℝ → ℝ → ℝ) : Prop where
  pos_T : 0 < T
  pos_C₁ : 0 < C₁
  cont_uncurry : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ)
  contDiff_x : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (a t)
  cont_deriv_x : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (a p.1) p.2) (Icc 0 T ×ˢ univ)
  cont_deriv2_x : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (a p.1)) p.2) (Icc 0 T ×ˢ univ)
  a1 : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x : ℝ, |a t x - a s x| ≤ C₁ * (1 + |x|) * |t - s|
  a2 : ∀ t ∈ Icc 0 T, |a t 0| ≤ C₁
  a3 : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |a t x - a t y| ≤ C₁ * |x - y|
  a4 : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |deriv (a t) x - deriv (a t) y| ≤ C₁ * |x - y|

/-- Remark 2: `(A3)` implies `|∂_x a(t, x)| ≤ C₁` for all
`(t, x) ∈ [0, T] × ℝ`. -/
theorem DriftHypotheses.abs_deriv_le {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |deriv (a t) x| ≤ C₁ := by
  have hdiff : DifferentiableAt ℝ (a t) x := (ha.contDiff_x t ht).differentiable (by decide) x
  have hlim : Tendsto (fun h : ℝ ↦ |h⁻¹ * (a t (x + h) - a t x)|) (𝓝[≠] 0) (𝓝 |deriv (a t) x|) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [abs_mul, abs_inv]
  have hlip := ha.a3 t ht (x + h) x
  rw [add_sub_cancel_left] at hlip
  calc |h|⁻¹ * |a t (x + h) - a t x| ≤ |h|⁻¹ * (C₁ * |h|) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg h))
    _ = C₁ := by
        have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
        field_simp

/-- Remark 2: `(A4)` implies `|∂_{xx} a(t, x)| ≤ C₁` for all
`(t, x) ∈ [0, T] × ℝ`. -/
theorem DriftHypotheses.abs_deriv2_le {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |deriv (deriv (a t)) x| ≤ C₁ := by
  have hdiff : DifferentiableAt ℝ (deriv (a t)) x :=
    (ha.contDiff_x t ht).differentiable_deriv_two x
  have hlim : Tendsto (fun h : ℝ ↦ |h⁻¹ * (deriv (a t) (x + h) - deriv (a t) x)|)
      (𝓝[≠] 0) (𝓝 |deriv (deriv (a t)) x|) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [abs_mul, abs_inv]
  have hlip := ha.a4 t ht (x + h) x
  rw [add_sub_cancel_left] at hlip
  calc |h|⁻¹ * |deriv (a t) (x + h) - deriv (a t) x| ≤ |h|⁻¹ * (C₁ * |h|) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg h))
    _ = C₁ := by
        have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
        field_simp

/-- Linear growth bound `|a t x| ≤ C₁ * (1 + |x|)` on `[0, T] × ℝ` from `(A2)` and `(A3)`. -/
theorem DriftHypotheses.abs_le {T C₁ : ℝ} {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |a t x| ≤ C₁ * (1 + |x|) := by
  have h1 := ha.a3 t ht x 0
  simp only [sub_zero] at h1
  have h2 : |a t x| - |a t 0| ≤ |a t x - a t 0| := abs_sub_abs_le_abs_sub _ _
  linarith [ha.a2 t ht]

/-- Regularity and coordinate-decay assumptions `(S1)`–`(S3)` on the diffusion coefficient
`σ : ℝ → SeqL2` over `[0, T]` with constant `C₂ > 0` and decay sequence `δ`. -/
structure DiffusionHypotheses (T C₂ : ℝ) (δ : ℕ → ℝ) (σ : ℝ → SeqL2) : Prop where
  pos_T : 0 < T
  pos_C₂ : 0 < C₂
  decay : IsDecaySeq δ
  s1 : ‖σ 0‖ ≤ C₂
  s2 : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖σ t - σ s‖ ≤ C₂ * |t - s|
  s3 : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖σ t - projL2 k (σ t)‖ ≤ C₂ * δ k

/-- Uniform norm bound `‖σ t‖ ≤ C₂ * (1 + T)` on `[0, T]` under `(S1)`–`(S2)`. -/
theorem DiffusionHypotheses.norm_le {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖σ t‖ ≤ C₂ * (1 + T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hσ.pos_T.le⟩
  have h1 := hσ.s2 t ht 0 h0
  rw [sub_zero, abs_of_nonneg ht.1] at h1
  have h2 : ‖σ t‖ - ‖σ 0‖ ≤ ‖σ t - σ 0‖ := norm_sub_norm_le _ _
  have h3 : C₂ * t ≤ C₂ * T := mul_le_mul_of_nonneg_left ht.2 hσ.pos_C₂.le
  linarith [hσ.s1]

/-- Continuity of `σ` on `[0, T]` under `(S2)`. -/
theorem DiffusionHypotheses.continuousOn {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    ContinuousOn σ (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / C₂, div_pos hε hσ.pos_C₂, fun s hs hst ↦ ?_⟩
  rw [dist_eq_norm] at hst ⊢
  calc ‖σ s - σ t‖ ≤ C₂ * |s - t| := hσ.s2 s hs t ht
    _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left hst hσ.pos_C₂
    _ = ε := mul_div_cancel₀ ε hσ.pos_C₂.ne'

/-- Asymptotic constant
$\mathcal{C}_{noneq} = \frac{1}{\sqrt{6}} \int_0^T \|\sigma(t)\|_{\ell^2}\,\mathrm{d}t$
for non-equidistant (adaptive) methods. -/
noncomputable def constNoneq (T : ℝ) (σ : ℝ → SeqL2) : ℝ :=
  (1 / Real.sqrt 6) * ∫ t in (0 : ℝ)..T, ‖σ t‖

/-- Asymptotic constant
$\mathcal{C}_{eq} = \sqrt{T / 6} \left(\int_0^T \|\sigma(t)\|_{\ell^2}^2\,\mathrm{d}t\right)^{1/2}$
for equidistant methods. -/
noncomputable def constEq (T : ℝ) (σ : ℝ → SeqL2) : ℝ :=
  Real.sqrt (T / 6) * Real.sqrt (∫ t in (0 : ℝ)..T, ‖σ t‖ ^ 2)

/-- Definitional expansion of `constNoneq`. -/
theorem constNoneq_def (T : ℝ) (σ : ℝ → SeqL2) :
    constNoneq T σ = (1 / Real.sqrt 6) * ∫ t in (0 : ℝ)..T, ‖σ t‖ := by
  simp [constNoneq]

/-- Definitional expansion of `constEq`. -/
theorem constEq_def (T : ℝ) (σ : ℝ → SeqL2) :
    constEq T σ = Real.sqrt (T / 6) * Real.sqrt (∫ t in (0 : ℝ)..T, ‖σ t‖ ^ 2) := by
  simp [constEq]

/-- Nonnegativity of `constNoneq` for `0 ≤ T`. -/
theorem constNoneq_nonneg {T : ℝ} (hT : 0 ≤ T) (σ : ℝ → SeqL2) :
    0 ≤ constNoneq T σ := by
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `constEq`. -/
theorem constEq_nonneg (T : ℝ) (σ : ℝ → SeqL2) :
    0 ≤ constEq T σ :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Cauchy–Schwarz comparison `constNoneq T σ ≤ constEq T σ` on `[0, T]`. -/
theorem constNoneq_le_constEq {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    constNoneq T σ ≤ constEq T σ := by
  have hT : 0 < T := hσ.pos_T
  have hcont : ContinuousOn (fun t ↦ ‖σ t‖) (Icc 0 T) := hσ.continuousOn.norm
  have hint1 : IntervalIntegrable (fun t ↦ ‖σ t‖) volume 0 T :=
    hcont.intervalIntegrable_of_Icc hT.le
  have hint2 : IntervalIntegrable (fun t ↦ ‖σ t‖ ^ 2) volume 0 T :=
    (hcont.pow 2).intervalIntegrable_of_Icc hT.le
  let I1 : ℝ := ∫ t in (0 : ℝ)..T, ‖σ t‖
  let I2 : ℝ := ∫ t in (0 : ℝ)..T, ‖σ t‖ ^ 2
  let c : ℝ := I1 / T
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (‖σ t‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..T, (‖σ t‖ - c) ^ 2 = I2 - 2 * c * I1 + c ^ 2 * T := by
    have hfun : (fun t ↦ (‖σ t‖ - c) ^ 2) =
        fun t ↦ (‖σ t‖ ^ 2 - (2 * c) * ‖σ t‖) + c ^ 2 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c)))
      intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [I1, I2]
    ring
  have hcs : I1 ^ 2 ≤ T * I2 := by
    have h1 : 0 ≤ I2 - 2 * c * I1 + c ^ 2 * T := by linarith [hnonneg, hexp]
    have hT0 : T ≠ 0 := hT.ne'
    have h2 : I1 ^ 2 / T ≤ I2 := by
      have hid : I2 - (I2 - 2 * (I1 / T) * I1 + (I1 / T) ^ 2 * T) = I1 ^ 2 / T := by
        field_simp; ring
      dsimp only [c] at h1
      linarith
    have h3 : I1 ^ 2 ≤ I2 * T := (div_le_iff₀ hT).mp h2
    linarith [mul_comm I2 T]
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  rw [constNoneq, constEq]
  change (1 / Real.sqrt 6) * I1 ≤ Real.sqrt (T / 6) * Real.sqrt I2
  have hsq_le : ((1 / Real.sqrt 6) * I1) ^ 2 ≤ (Real.sqrt (T / 6) * Real.sqrt I2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI2_nn,
      one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have : I1 ^ 2 / 6 ≤ T / 6 * I2 := by linarith
    simpa [div_eq_inv_mul] using this
  have hlhs_nn : 0 ≤ (1 / Real.sqrt 6) * I1 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (T / 6) * Real.sqrt I2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Fact 2: Riemann-sum approximation of
$\int_0^T \|\sigma(t)\|_{\ell^2}\,\mathrm{d}t$ by truncated norms $\|\sigma^M(t_j)\|_{\ell^2}$ on an
arbitrary partition `0 = t 0 ≤ t 1 ≤ ... ≤ t k = T`. -/
theorem norm_sum_projL2_sub_integral_le {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {k : ℕ} {t : ℕ → ℝ}
    (ht0 : t 0 = 0) (htk : t k = T) (ht_mono : MonotoneOn t (Set.Iic k))
    {hmax : ℝ} (hhmax : ∀ j < k, t (j + 1) - t j ≤ hmax) (M : ℕ) :
    |(∑ j ∈ range k, ‖projL2 M (σ (t j))‖ * (t (j + 1) - t j)) - ∫ s in (0 : ℝ)..T, ‖σ s‖| ≤
      C₂ * T * (hmax + δ M) := by
  have ht_mem : ∀ j ≤ k, t j ∈ Icc 0 T := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [← ht0]; exact ht_mono (Nat.zero_le k) hj (Nat.zero_le j)
    · rw [← htk]; exact ht_mono hj (Set.mem_Iic.mpr le_rfl) hj
  have hcont_norm : ContinuousOn (fun s ↦ ‖σ s‖) (Icc 0 T) := hσ.continuousOn.norm
  have hint_split : ∫ s in (0 : ℝ)..T, ‖σ s‖ =
      ∑ j ∈ range k, ∫ s in (t j)..(t (j + 1)), ‖σ s‖ := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := t) (f := fun s ↦ ‖σ s‖) (n := k) fun j hj ↦ by
        refine (hcont_norm.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (ht_mono (Nat.le_of_lt hj) (Nat.succ_le_of_lt hj) (Nat.le_succ j))]
        exact Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1
          (ht_mem (j + 1) (Nat.succ_le_of_lt hj)).2
    rw [ht0, htk] at hsum
    exact hsum.symm
  have htelesc : ∑ j ∈ range k, (t (j + 1) - t j) = T := by
    rw [Finset.sum_range_sub t k, htk, ht0, sub_zero]
  rw [hint_split, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ range k, (‖projL2 M (σ (t j))‖ * (t (j + 1) - t j) -
          ∫ s in (t j)..(t (j + 1)), ‖σ s‖)|
      ≤ ∑ j ∈ range k, |‖projL2 M (σ (t j))‖ * (t (j + 1) - t j) -
          ∫ s in (t j)..(t (j + 1)), ‖σ s‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, (C₂ * (hmax + δ M)) * (t (j + 1) - t j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := mem_range.mp hj
        have hdt : 0 ≤ t (j + 1) - t j :=
          sub_nonneg.mpr (ht_mono (Nat.le_of_lt hjk) (Nat.succ_le_of_lt hjk) (Nat.le_succ j))
        have hconst_int : ‖projL2 M (σ (t j))‖ * (t (j + 1) - t j) =
            ∫ _ in (t j)..(t (j + 1)), ‖projL2 M (σ (t j))‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hi1 : IntervalIntegrable (fun _ ↦ ‖projL2 M (σ (t j))‖) volume (t j) (t (j + 1)) :=
          intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun s ↦ ‖σ s‖) volume (t j) (t (j + 1)) := by
          refine (hcont_norm.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjk)).1
            (ht_mem (j + 1) (Nat.succ_le_of_lt hjk)).2
        rw [hconst_int, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
        have hbd : ∀ s ∈ Set.Ioc (t j) (t (j + 1)),
            ‖‖projL2 M (σ (t j))‖ - ‖σ s‖‖ ≤ C₂ * (hmax + δ M) := by
          intro s hs
          have hsT : s ∈ Icc 0 T :=
            ⟨(ht_mem j (Nat.le_of_lt hjk)).1.trans hs.1.le,
              hs.2.trans (ht_mem (j + 1) (Nat.succ_le_of_lt hjk)).2⟩
          rw [Real.norm_eq_abs]
          have htri : |‖projL2 M (σ (t j))‖ - ‖σ s‖| ≤
              |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| + |‖σ (t j)‖ - ‖σ s‖| := by
            calc |‖projL2 M (σ (t j))‖ - ‖σ s‖|
                = |(‖projL2 M (σ (t j))‖ - ‖σ (t j)‖) + (‖σ (t j)‖ - ‖σ s‖)| := by
                    congr 1; ring
              _ ≤ |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| + |‖σ (t j)‖ - ‖σ s‖| := abs_add_le _ _
          have hb1 : |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| ≤ C₂ * δ M :=
            (abs_norm_sub_norm_le _ _).trans
              (by rw [norm_sub_rev]; exact hσ.s3 M (t j) (ht_mem j (Nat.le_of_lt hjk)))
          have hb2 : |‖σ (t j)‖ - ‖σ s‖| ≤ C₂ * hmax := by
            refine (abs_norm_sub_norm_le _ _).trans ?_
            refine (hσ.s2 (t j) (ht_mem j (Nat.le_of_lt hjk)) s hsT).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hσ.pos_C₂.le
            rw [abs_of_nonpos (by linarith [hs.1]), neg_sub]
            linarith [hs.2, hhmax j hjk]
          linarith
        refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ C₂ * (hmax + δ M))
          (by linarith) (.of_forall hbd) intervalIntegrable_const).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ = C₂ * T * (hmax + δ M) := by
        rw [← Finset.mul_sum, htelesc]
        ring

/-- Squared Riemann-sum approximation of $\int_0^T \|\sigma(t)\|_{\ell^2}^2\,\mathrm{d}t$ by
$\|\sigma^M(t_j)\|_{\ell^2}^2$ on an arbitrary partition `0 = t 0 ≤ t 1 ≤ ... ≤ t k = T`. -/
theorem norm_sq_sum_projL2_sub_integral_le {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {k : ℕ} {t : ℕ → ℝ}
    (ht0 : t 0 = 0) (htk : t k = T) (ht_mono : MonotoneOn t (Set.Iic k))
    {hmax : ℝ} (hhmax : ∀ j < k, t (j + 1) - t j ≤ hmax) (M : ℕ) :
    |(∑ j ∈ range k, ‖projL2 M (σ (t j))‖ ^ 2 * (t (j + 1) - t j)) -
        ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2| ≤
      2 * C₂ ^ 2 * (1 + T) * T * (hmax + δ M) := by
  have ht_mem : ∀ j ≤ k, t j ∈ Icc 0 T := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [← ht0]; exact ht_mono (Nat.zero_le k) hj (Nat.zero_le j)
    · rw [← htk]; exact ht_mono hj (Set.mem_Iic.mpr le_rfl) hj
  have hcont_sq : ContinuousOn (fun s ↦ ‖σ s‖ ^ 2) (Icc 0 T) := hσ.continuousOn.norm.pow 2
  have hint_split : ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2 =
      ∑ j ∈ range k, ∫ s in (t j)..(t (j + 1)), ‖σ s‖ ^ 2 := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := t) (f := fun s ↦ ‖σ s‖ ^ 2) (n := k) fun j hj ↦ by
        refine (hcont_sq.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (ht_mono (Nat.le_of_lt hj) (Nat.succ_le_of_lt hj) (Nat.le_succ j))]
        exact Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1
          (ht_mem (j + 1) (Nat.succ_le_of_lt hj)).2
    rw [ht0, htk] at hsum
    exact hsum.symm
  have htelesc : ∑ j ∈ range k, (t (j + 1) - t j) = T := by
    rw [Finset.sum_range_sub t k, htk, ht0, sub_zero]
  rw [hint_split, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ range k, (‖projL2 M (σ (t j))‖ ^ 2 * (t (j + 1) - t j) -
          ∫ s in (t j)..(t (j + 1)), ‖σ s‖ ^ 2)|
      ≤ ∑ j ∈ range k, |‖projL2 M (σ (t j))‖ ^ 2 * (t (j + 1) - t j) -
          ∫ s in (t j)..(t (j + 1)), ‖σ s‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, (2 * C₂ ^ 2 * (1 + T) * (hmax + δ M)) * (t (j + 1) - t j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := mem_range.mp hj
        have hdt : 0 ≤ t (j + 1) - t j :=
          sub_nonneg.mpr (ht_mono (Nat.le_of_lt hjk) (Nat.succ_le_of_lt hjk) (Nat.le_succ j))
        have hconst_int : ‖projL2 M (σ (t j))‖ ^ 2 * (t (j + 1) - t j) =
            ∫ _ in (t j)..(t (j + 1)), ‖projL2 M (σ (t j))‖ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hi1 : IntervalIntegrable (fun _ ↦ ‖projL2 M (σ (t j))‖ ^ 2) volume (t j) (t (j + 1)) :=
          intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun s ↦ ‖σ s‖ ^ 2) volume (t j) (t (j + 1)) := by
          refine (hcont_sq.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjk)).1
            (ht_mem (j + 1) (Nat.succ_le_of_lt hjk)).2
        rw [hconst_int, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
        have hbd : ∀ s ∈ Set.Ioc (t j) (t (j + 1)),
            ‖‖projL2 M (σ (t j))‖ ^ 2 - ‖σ s‖ ^ 2‖ ≤
              2 * C₂ ^ 2 * (1 + T) * (hmax + δ M) := by
          intro s hs
          have hsT : s ∈ Icc 0 T :=
            ⟨(ht_mem j (Nat.le_of_lt hjk)).1.trans hs.1.le,
              hs.2.trans (ht_mem (j + 1) (Nat.succ_le_of_lt hjk)).2⟩
          rw [Real.norm_eq_abs]
          have hdiff_fac : ‖projL2 M (σ (t j))‖ ^ 2 - ‖σ s‖ ^ 2 =
              (‖projL2 M (σ (t j))‖ + ‖σ s‖) * (‖projL2 M (σ (t j))‖ - ‖σ s‖) := by ring
          rw [hdiff_fac, abs_mul]
          have hsum_bd : |‖projL2 M (σ (t j))‖ + ‖σ s‖| ≤ 2 * (C₂ * (1 + T)) := by
            rw [abs_of_nonneg (by positivity)]
            have htj := ht_mem j (Nat.le_of_lt hjk)
            have h1 : ‖projL2 M (σ (t j))‖ ≤ C₂ * (1 + T) :=
              (norm_projL2_le M (σ (t j))).trans (hσ.norm_le htj)
            have h2 : ‖σ s‖ ≤ C₂ * (1 + T) := hσ.norm_le hsT
            linarith
          have hdiff_bd : |‖projL2 M (σ (t j))‖ - ‖σ s‖| ≤ C₂ * (hmax + δ M) := by
            have htri : |‖projL2 M (σ (t j))‖ - ‖σ s‖| ≤
                |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| + |‖σ (t j)‖ - ‖σ s‖| := by
              calc |‖projL2 M (σ (t j))‖ - ‖σ s‖|
                  = |(‖projL2 M (σ (t j))‖ - ‖σ (t j)‖) + (‖σ (t j)‖ - ‖σ s‖)| := by
                      congr 1; ring
                _ ≤ |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| + |‖σ (t j)‖ - ‖σ s‖| := abs_add_le _ _
            have hb1 : |‖projL2 M (σ (t j))‖ - ‖σ (t j)‖| ≤ C₂ * δ M :=
              (abs_norm_sub_norm_le _ _).trans
                (by rw [norm_sub_rev]; exact hσ.s3 M (t j) (ht_mem j (Nat.le_of_lt hjk)))
            have hb2 : |‖σ (t j)‖ - ‖σ s‖| ≤ C₂ * hmax := by
              refine (abs_norm_sub_norm_le _ _).trans ?_
              refine (hσ.s2 (t j) (ht_mem j (Nat.le_of_lt hjk)) s hsT).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ hσ.pos_C₂.le
              rw [abs_of_nonpos (by linarith [hs.1]), neg_sub]
              linarith [hs.2, hhmax j hjk]
            linarith
          have hlhs_nn : 0 ≤ 2 * (C₂ * (1 + T)) := (abs_nonneg _).trans hsum_bd
          calc |‖projL2 M (σ (t j))‖ + ‖σ s‖| * |‖projL2 M (σ (t j))‖ - ‖σ s‖|
              ≤ (2 * (C₂ * (1 + T))) * (C₂ * (hmax + δ M)) :=
                mul_le_mul hsum_bd hdiff_bd (abs_nonneg _) hlhs_nn
            _ = 2 * C₂ ^ 2 * (1 + T) * (hmax + δ M) := by ring
        refine (intervalIntegral.norm_integral_le_of_norm_le
          (g := fun _ ↦ 2 * C₂ ^ 2 * (1 + T) * (hmax + δ M))
          (by linarith) (.of_forall hbd) intervalIntegrable_const).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ = 2 * C₂ ^ 2 * (1 + T) * T * (hmax + δ M) := by
        rw [← Finset.mul_sum, htelesc]
        ring

end RegularityAndConstants

end Papers.arxiv_2303_13171
