module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2301_08655.AnnulusOperators
public import Papers.arxiv_2301_08655.CombinatorialBounds
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Schmidt Kernel Estimates for the Parametrix Operators `Q_n`

Formalizes the Hilbert–Schmidt norm estimates and decay as `n → ±∞` for the Fourier parametrix
components `Q_n` in Section 4.1 (`Theorem \ref{compact_inverse}`, lines 507–676 and Figure 1) of
*Implementations of Derivations on the Quantum Annulus* (`arXiv:2301.08655`).

## Main declarations

* `Papers.«arxiv-2301.08655».betaStd`
* `Papers.«arxiv-2301.08655».qKernelPosEntry`
* `Papers.«arxiv-2301.08655».qKernelEntry`
* `Papers.«arxiv-2301.08655».qKernelEntry_neg`
* `Papers.«arxiv-2301.08655».summable_qKernelPosEntry_sq`
* `Papers.«arxiv-2301.08655».tendsto_tsum_qKernelPosEntry_sq`
* `Papers.«arxiv-2301.08655».qKernelCol`
* `Papers.«arxiv-2301.08655».qKernelCols`
* `Papers.«arxiv-2301.08655».qKernelOp`
* `Papers.«arxiv-2301.08655».inner_basisE_qKernelOp`
* `Papers.«arxiv-2301.08655».isCompactOperator_qKernelOp`
* `Papers.«arxiv-2301.08655».hilbertSchmidtNorm_qKernelOp_sq`
* `Papers.«arxiv-2301.08655».tendsto_hilbertSchmidtNorm_qKernelOp_atTop`
* `Papers.«arxiv-2301.08655».tendsto_hilbertSchmidtNorm_qKernelOp_atBot`
* `Papers.«arxiv-2301.08655».tendsto_norm_qKernelOp_cofinite`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 4.1, lines 507–676):
  * Exact matrix kernel entries for `Q_n` conjugated by `w(l) = e^{-a|l|}`, `w'(j) = e^{-b|j|}`,
    `μ(l) = e^{-γl/2}`, `β(k) = k + 1/2`: `betaStd`, `qKernelPosEntry`, `qKernelEntry`.
  * Symmetry `j ↦ -l, l ↦ -j, n ↦ -n - 1` (line 534): `qKernelEntry_neg`.
  * Eight-region Hilbert–Schmidt decomposition (`A, B, C1, C2, C3, D1, D2, D3`, lines 539–676
    and `figure1.eps.png`): `summable_qKernelPosEntry_sq`, `tendsto_tsum_qKernelPosEntry_sq`.
  * Compactness and `‖Q_n‖_{HS} → 0` as `n → ±∞` (`\label{compact_inverse}`): `qKernelOp`,
    `isCompactOperator_qKernelOp`, `tendsto_hilbertSchmidtNorm_qKernelOp_atTop`,
    `tendsto_hilbertSchmidtNorm_qKernelOp_atBot`.

## Formalization notes

* In `\label{compact_inverse}` (line 510), the paper states
  `exp(-(a - b)/2) + exp(-(γ + a)/2) < 1`; the `C2` and `D1` bounds require the factor-2
  condition `exp(-(a - b)/2) + 2 * exp(-(γ + a)/2) < 1` for `n ≥ 0`, and the `n < 0` symmetry
  swaps `(a, b)` to `(-b, -a)`, requiring `exp(-(a - b)/2) + 2 * exp(-(γ - b)/2) < 1`.
* In sub-region `D3` (lines 663–671), the paper pulls `(j/2 - n - 1/3)^{-2}` outside the `j`-sum;
  using `1 / (j' - n - 1/2)^2 ≤ 1 / (n + 1/2 - l')^2` and `qProd_div_qProd_le` avoids this slip.
-/

public section

open Filter Finset Real Topology
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2301_08655

section KernelDefinition

/-- Standard linear coefficient sequence `β(k) = k + 1/2` of Section 4 (line 461). -/
noncomputable def betaStd (k : ℤ) : ℝ := (k : ℝ) + 1 / 2

/-- Definitional formula for `betaStd`. -/
theorem betaStd_def : betaStd = fun k : ℤ ↦ (k : ℝ) + 1 / 2 := by rfl

/-- Evaluation of `betaStd`. -/
@[simp]
theorem betaStd_apply (k : ℤ) : betaStd k = (k : ℝ) + 1 / 2 := by rfl

/-- `betaStd k` is never zero for any integer `k`. -/
theorem betaStd_ne_zero (k : ℤ) : betaStd k ≠ 0 := by
  rw [betaStd_apply]; intro h
  exact absurd (Int.cast_eq_zero.mp (by push_cast; linarith : ((2 * k + 1 : ℤ) : ℝ) = 0))
    (by omega)

/-- Reflection identity `β(-1 - k) = -β(k)`. -/
theorem betaStd_neg_sub_one (k : ℤ) : betaStd (-1 - k) = -betaStd k := by
  simp only [betaStd_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring

/-- Matrix entry `(l, j)` of the `n`-th kernel operator `Q_n` (`n : ℕ`, `n ≥ 0`) on `ℓ²(ℤ, ℂ)`
after unitary conjugation by `√w(l) = e^{-(a/2)|l|}` and `√w'(j) = e^{-(b/2)|j|}` (line 520). -/
noncomputable def qKernelPosEntry (a b γ : ℝ) (n : ℕ) (l j : ℤ) : ℝ :=
  if l ≤ j then
    ((∏ r ∈ range n, ((l : ℝ) + (r : ℝ) + 1 / 2)) /
      (∏ r ∈ range (n + 1), ((j : ℝ) + (r : ℝ) + 1 / 2))) *
      Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|)
  else 0

/-- Definitional formula for `qKernelPosEntry`. -/
theorem qKernelPosEntry_def (a b γ : ℝ) (n : ℕ) (l j : ℤ) :
    qKernelPosEntry a b γ n l j =
      if l ≤ j then
        ((∏ r ∈ range n, ((l : ℝ) + (r : ℝ) + 1 / 2)) /
          (∏ r ∈ range (n + 1), ((j : ℝ) + (r : ℝ) + 1 / 2))) *
          Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|)
      else 0 := by rfl

/-- Off-triangular entries (`j < l`) of `qKernelPosEntry` vanish. -/
@[simp]
theorem qKernelPosEntry_of_lt (a b γ : ℝ) (n : ℕ) {l j : ℤ} (h : j < l) :
    qKernelPosEntry a b γ n l j = 0 := by
  rw [qKernelPosEntry_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

/-- Explicit formula for `qKernelPosEntry` when `l ≤ j`. -/
theorem qKernelPosEntry_of_le (a b γ : ℝ) (n : ℕ) {l j : ℤ} (h : l ≤ j) :
    qKernelPosEntry a b γ n l j =
      ((∏ r ∈ range n, ((l : ℝ) + (r : ℝ) + 1 / 2)) /
        (∏ r ∈ range (n + 1), ((j : ℝ) + (r : ℝ) + 1 / 2))) *
        Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|) := by
  rw [qKernelPosEntry_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Squared kernel entry formula for `qKernelPosEntry` when `l ≤ j` (line 537). -/
theorem qKernelPosEntry_sq (a b γ : ℝ) (n : ℕ) {l j : ℤ} (h : l ≤ j) :
    qKernelPosEntry a b γ n l j ^ 2 =
      (∏ r ∈ range n, ((l : ℝ) + (r : ℝ) + 1 / 2) ^ 2 / ((j : ℝ) + (r : ℝ) + 1 / 2) ^ 2) *
        (Real.exp (-γ * ((j - l : ℤ) : ℝ) - a * |(l : ℝ)| + b * |(j : ℝ)|) /
          ((j : ℝ) + (n : ℝ) + 1 / 2) ^ 2) := by
  rw [qKernelPosEntry_of_le a b γ n h, mul_pow, div_pow, prod_range_succ, mul_pow,
    ← Real.exp_nat_mul, ← prod_pow, ← prod_pow, prod_div_distrib, ← div_div,
    show ((2 : ℕ) : ℝ) * (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| +
      (b / 2) * |(j : ℝ)|) = -γ * ((j - l : ℤ) : ℝ) - a * |(l : ℝ)| + b * |(j : ℝ)| by
      push_cast; ring]
  ring

/-- Matrix entry `(l, j)` of the `n`-th kernel operator `Q_n` for arbitrary `n : ℤ` on `ℓ²(ℤ, ℂ)`
after unitary conjugation by `√w` and `√w'` (lines 518–524). -/
noncomputable def qKernelEntry (a b γ : ℝ) (n l j : ℤ) : ℝ :=
  if 0 ≤ n then
    qKernelPosEntry a b γ n.toNat l j
  else if l ≤ j then
    ((∏ k ∈ Finset.Ico (j + n + 1) j, betaStd k) /
      (∏ k ∈ Finset.Ico (l + n) l, betaStd k)) *
      Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|)
  else 0

/-- Definitional formula for `qKernelEntry`. -/
theorem qKernelEntry_def (a b γ : ℝ) (n l j : ℤ) :
    qKernelEntry a b γ n l j =
      if 0 ≤ n then
        qKernelPosEntry a b γ n.toNat l j
      else if l ≤ j then
        ((∏ k ∈ Finset.Ico (j + n + 1) j, betaStd k) /
          (∏ k ∈ Finset.Ico (l + n) l, betaStd k)) *
          Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|)
      else 0 := by rfl

/-- For `n = (m : ℤ) ≥ 0`, `qKernelEntry` agrees with `qKernelPosEntry`. -/
@[simp]
theorem qKernelEntry_natCast (a b γ : ℝ) (m : ℕ) (l j : ℤ) :
    qKernelEntry a b γ (m : ℤ) l j = qKernelPosEntry a b γ m l j := by
  rw [qKernelEntry_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg m) h,
    Int.toNat_natCast]

/-- Off-triangular entries (`j < l`) of `qKernelEntry` vanish. -/
@[simp]
theorem qKernelEntry_of_lt (a b γ : ℝ) (n : ℤ) {l j : ℤ} (h : j < l) :
    qKernelEntry a b γ n l j = 0 := by
  rw [qKernelEntry_def]; split_ifs with hn hl
  exacts [qKernelPosEntry_of_lt a b γ n.toNat h, absurd hl (not_le.mpr h), rfl]

/-- Explicit formula for `qKernelEntry` when `n = -(m : ℤ) - 1 < 0` and `l ≤ j`. -/
theorem qKernelEntry_neg_succ (a b γ : ℝ) (m : ℕ) {l j : ℤ} (h : l ≤ j) :
    qKernelEntry a b γ (-(m : ℤ) - 1) l j =
      ((∏ k ∈ Finset.Ico (j - (m : ℤ)) j, betaStd k) /
        (∏ k ∈ Finset.Ico (l - (m : ℤ) - 1) l, betaStd k)) *
        Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|) := by
  rw [qKernelEntry_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp (by omega),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
    show j + (-(m : ℤ) - 1) + 1 = j - (m : ℤ) by ring,
    show l + (-(m : ℤ) - 1) = l - (m : ℤ) - 1 by ring]

private theorem prod_Ico_betaStd_eq (x : ℤ) (k : ℕ) :
    ∏ i ∈ Finset.Ico (x - (k : ℤ)) x, betaStd i =
      (-1 : ℝ) ^ k * ∏ r ∈ range k, ((-x : ℝ) + (r : ℝ) + 1 / 2) := by
  have hbij : ∏ i ∈ Finset.Ico (x - (k : ℤ)) x, betaStd i =
      ∏ r ∈ range k, (-((-x : ℝ) + (r : ℝ) + 1 / 2)) := by
    symm; refine Finset.prod_bij (fun r _ ↦ x - 1 - (r : ℤ))
      (fun _ hr ↦ Finset.mem_Ico.mpr (by have := mem_range.mp hr; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨(x - 1 - i).toNat, mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
        by have := Finset.mem_Ico.mp hi; omega⟩)
      (fun r _ ↦ by
        rw [show x - 1 - (r : ℤ) = -1 - (-x + (r : ℤ)) by ring, betaStd_neg_sub_one,
          betaStd_apply]; push_cast; ring)
  rw [hbij, prod_neg, card_range]

/-- **Exact `n < 0` symmetry** (line 534): substituting `j ↦ -l`, `l ↦ -j`, `n ↦ -n - 1` maps
`qKernelEntry a b γ (-m - 1) l j` to `-qKernelPosEntry (-b) (-a) γ m (-j) (-l)`. -/
theorem qKernelEntry_neg (a b γ : ℝ) (m : ℕ) (l j : ℤ) :
    qKernelEntry a b γ (-(m : ℤ) - 1) l j = -qKernelPosEntry (-b) (-a) γ m (-j) (-l) := by
  by_cases h : l ≤ j
  · rw [qKernelEntry_neg_succ a b γ m h, qKernelPosEntry_of_le (-b) (-a) γ m (neg_le_neg h),
      prod_Ico_betaStd_eq j m,
      show l - (m : ℤ) - 1 = l - ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      prod_Ico_betaStd_eq l (m + 1), pow_succ',
      show (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| + (b / 2) * |(j : ℝ)|) =
        -(γ / 2) * ((-l - -j : ℤ) : ℝ) - (-b / 2) * |((-j : ℤ) : ℝ)| +
          (-a / 2) * |((-l : ℤ) : ℝ)| by simp only [Int.cast_sub, Int.cast_neg, abs_neg]; ring]
    simp_rw [show ∀ (z : ℤ) (r : ℕ), ((-z : ℝ) + (r : ℝ) + 1 / 2) =
      (((-z : ℤ) : ℝ) + (r : ℝ) + 1 / 2) from fun _ _ ↦ by push_cast; rfl]
    field_simp [pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  · rw [qKernelEntry_of_lt a b γ (-(m : ℤ) - 1) (not_le.mp h),
      qKernelPosEntry_of_lt (-b) (-a) γ m (neg_lt_neg (not_le.mp h)), neg_zero]

/-- Squared `n < 0` symmetry:
`qKernelEntry a b γ (-m - 1) l j ^ 2 = qKernelPosEntry (-b) (-a) γ m (-j) (-l) ^ 2`. -/
theorem qKernelEntry_neg_sq (a b γ : ℝ) (m : ℕ) (l j : ℤ) :
    qKernelEntry a b γ (-(m : ℤ) - 1) l j ^ 2 =
      qKernelPosEntry (-b) (-a) γ m (-j) (-l) ^ 2 := by rw [qKernelEntry_neg, neg_sq]

end KernelDefinition

section CoverAndLimitHelpers

private theorem summable_and_tsum_le_of_cover {α β : Type*} {m : ℕ} [Nonempty β] [NeZero m]
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (φ : Fin m → β → α) (h : Fin m → β → ℝ)
    (hh_nn : ∀ i b, 0 ≤ h i b) (hh_sum : ∀ i, Summable (h i))
    (hcov : ∀ a, f a ≠ 0 → ∃ i b, φ i b = a ∧ f a ≤ h i b) :
    Summable f ∧ ∑' a, f a ≤ ∑ i, ∑' b, h i b := by
  classical
  have hfin : ∀ u : Finset α, ∑ a ∈ u, f a ≤ ∑ i, ∑' b, h i b := fun u ↦ by
    let u' := u.filter (fun a ↦ f a ≠ 0)
    have hsum_u := sum_filter_add_sum_filter_not u (fun a ↦ f a ≠ 0) (f := f)
    rw [sum_eq_zero fun a ha ↦ not_not.mp (mem_filter.mp ha).2, add_zero] at hsum_u
    have hch : ∀ a ∈ u', ∃ i b, φ i b = a ∧ f a ≤ h i b := fun a ha ↦ hcov a (mem_filter.mp ha).2
    let ci : α → Fin m := fun a ↦ if ha : a ∈ u' then (hch a ha).choose else 0
    let cb : α → β := fun a ↦
      if ha : a ∈ u' then (hch a ha).choose_spec.choose else Classical.arbitrary β
    have hspec : ∀ a (ha : a ∈ u'), φ (ci a) (cb a) = a ∧ f a ≤ h (ci a) (cb a) :=
      fun a ha ↦ by simpa [ci, cb, ha] using (hch a ha).choose_spec.choose_spec
    rw [← hsum_u, ← sum_fiberwise u' ci f]; refine sum_le_sum fun i _ ↦ ?_
    let s := u'.filter (fun a ↦ ci a = i)
    have hinj : Set.InjOn cb s := fun a₁ ha₁ a₂ ha₂ hcb ↦ by
      have h1 := mem_filter.mp ha₁; have h2 := mem_filter.mp ha₂
      rw [← (hspec a₁ h1.1).1, ← (hspec a₂ h2.1).1, h1.2, h2.2, hcb]
    have hs_le : ∑ a ∈ s, f a ≤ ∑ a ∈ s, h i (cb a) := sum_le_sum fun a ha ↦ by
      have ha' := mem_filter.mp ha; simpa [ha'.2] using (hspec a ha'.1).2
    rw [← sum_image fun _ ha₁ _ ha₂ hcb ↦ hinj ha₁ ha₂ hcb] at hs_le
    exact hs_le.trans ((hh_sum i).sum_le_tsum (s.image cb) fun b _ ↦ hh_nn i b)
  exact ⟨summable_of_sum_le hf hfin, Real.tsum_le_of_sum_le hf hfin⟩

private theorem one_sub_exp_pos (x : ℝ) (hx : x < 0) : 0 < 1 - Real.exp x :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)

private theorem summable_exp_neg_nat {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-c * (n : ℝ)) := by
  simpa only [mul_comm (-c), Real.exp_nat_mul] using
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))

private theorem tsum_exp_neg_nat {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, Real.exp (-c * (n : ℝ))) = (1 - Real.exp (-c))⁻¹ := by
  simpa only [mul_comm (-c), Real.exp_nat_mul] using
    tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))

private theorem summable_exp_prod {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Summable fun p : ℕ × ℕ ↦ Real.exp (-c₁ * (p.1 : ℝ)) * Real.exp (-c₂ * (p.2 : ℝ)) :=
  (summable_exp_neg_nat hc₁).mul_of_nonneg (summable_exp_neg_nat hc₂)
    (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)

private theorem tsum_exp_prod {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∑' p : ℕ × ℕ, Real.exp (-c₁ * (p.1 : ℝ)) * Real.exp (-c₂ * (p.2 : ℝ))) =
      (1 - Real.exp (-c₁))⁻¹ * (1 - Real.exp (-c₂))⁻¹ := by
  rw [(summable_exp_prod hc₁ hc₂).tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right, tsum_exp_neg_nat hc₁, tsum_exp_neg_nat hc₂]

private noncomputable def jTerm (γ' : ℝ) (n j k : ℕ) : ℝ :=
  (∏ r ∈ range n, ((k : ℝ) + (j : ℝ) + (r : ℝ) + 1 / 2) /
    ((j : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-γ' * (k : ℝ))

private theorem summable_and_tsum_jSum_weighted {γ' : ℝ} (hγ' : 0 < γ') (n : ℕ)
    {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) :
    Summable (fun p : ℕ × ℕ ↦ w p.1 * jTerm γ' n p.1 p.2) ∧
    (∑' p : ℕ × ℕ, w p.1 * jTerm γ' n p.1 p.2) ≤
      ((2 * (n : ℝ) + 1) / (1 - Real.exp (-(γ' / 2))) ^ (2 * n + 1)) * ∑' j : ℕ, w j := by
  have hrow : ∀ j, ∑' k : ℕ, w j * jTerm γ' n j k = w j * jSum γ' n j := fun j ↦ by
    simp only [jTerm, tsum_mul_left, jSum_def]
  let C := (2 * (n : ℝ) + 1) / (1 - Real.exp (-(γ' / 2))) ^ (2 * n + 1)
  have hrow_le : ∀ j, w j * jSum γ' n j ≤ C * w j := fun j ↦
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (jSum_le hγ' n j) (hw_nn j))
  have hsum_rows : Summable fun j ↦ ∑' k : ℕ, w j * jTerm γ' n j k := by
    simp_rw [hrow]; exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j)
      (by rw [jSum_def]; exact tsum_nonneg fun _ ↦ by positivity)) hrow_le (hw_sum.mul_left C)
  have hsum : Summable (fun p : ℕ × ℕ ↦ w p.1 * jTerm γ' n p.1 p.2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hw_nn p.1) (by dsimp [jTerm]; positivity)).mpr
      ⟨fun j ↦ (summable_jSum hγ' n j).mul_left (w j), hsum_rows⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]; simp_rw [hrow]
  exact ((hsum_rows.congr hrow).tsum_le_tsum hrow_le (hw_sum.mul_left C)).trans_eq tsum_mul_left

private theorem tendsto_inv_add_half_sq_mul (C : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1 / 2) ^ 2) * C) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [one_div, sq, mul_inv] using (h2.mul h2).mul tendsto_const_nhds

private theorem tendsto_two_mul_add_one_sq_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 2 * q ^ (2 * n)) atTop (𝓝 0) := by
  have hk := fun d ↦ (summable_pow_mul_geometric_of_norm_lt_one d
    (by rwa [Real.norm_of_nonneg hq0] : ‖q‖ < 1)).tendsto_atTop_zero.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩ : Tendsto (2 * ·) atTop atTop)
  simpa [show ∀ n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * q ^ (2 * n) = ((2 * n : ℕ) : ℝ) ^ 2 * q ^ (2 * n)
    + 2 * (((2 * n : ℕ) : ℝ) ^ 1 * q ^ (2 * n)) + ((2 * n : ℕ) : ℝ) ^ 0 * q ^ (2 * n) by
      intro n; push_cast; ring] using ((hk 2).add ((hk 1).const_mul 2)).add (hk 0)

private theorem tendsto_two_mul_add_one_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * q ^ (2 * n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_two_mul_add_one_sq_mul_pow hq0 hq1)
    (fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hq0 _))
    (fun _ ↦ mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq0 _))

private theorem prod_sq_div_sq (n : ℕ) (f g : ℕ → ℝ) :
    (∏ r ∈ range n, f r ^ 2 / g r ^ 2) = (∏ r ∈ range n, f r / g r) ^ 2 := by
  rw [prod_div_distrib, prod_div_distrib, div_pow, prod_pow, prod_pow]

private theorem prod_neg_add_sq (m n : ℕ) :
    ∏ r ∈ range n, (-((m : ℝ) + (n : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 =
      ∏ r ∈ range n, ((m : ℝ) + (r : ℝ) + 1 / 2) ^ 2 := by
  rw [← prod_range_reflect (fun r : ℕ ↦ ((m : ℝ) + (r : ℝ) + 1 / 2) ^ 2) n]
  refine prod_congr rfl fun r hr ↦ ?_
  have := mem_range.mp hr
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring

private theorem prod_neg_add3_sq (a b n : ℕ) :
    ∏ r ∈ range n, (-((a : ℝ) + (b : ℝ) + (n : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 =
      ∏ r ∈ range n, ((b : ℝ) + (a : ℝ) + (r : ℝ) + 1 / 2) ^ 2 := by
  rw [show (a : ℝ) + (b : ℝ) = ((a + b : ℕ) : ℝ) by push_cast; ring, prod_neg_add_sq]
  exact prod_congr rfl fun _ _ ↦ by push_cast; ring

private theorem prod_neg_nat_eq_sub (k n : ℕ) :
    ∏ r ∈ range n, (-(k : ℝ) + (r : ℝ) + 1 / 2) ^ 2 =
      ∏ r ∈ range n, ((k : ℝ) - (r : ℝ) - 1 / 2) ^ 2 :=
  prod_congr rfl fun _ _ ↦ by ring

private theorem prod_sub_half_sq_pos (k n : ℕ) :
    0 < ∏ r ∈ range n, ((k : ℝ) - (r : ℝ) - 1 / 2) ^ 2 :=
  prod_pos fun r _ ↦ sq_pos_iff.mpr <| by
    rw [show (k : ℝ) - (r : ℝ) - 1 / 2 = (((k : ℤ) - (r : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 by
      push_cast; ring, ← betaStd_apply]
    exact betaStd_ne_zero _

private theorem one_div_sq_le_four {x : ℝ} (hx : (1 / 2 : ℝ) ≤ |x|) : 1 / x ^ 2 ≤ 4 := by
  have : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith [sq_abs x]
  rw [div_le_iff₀ (by positivity)]; linarith

private theorem exp_mul_nat_eq (x : ℝ) (n : ℕ) :
    Real.exp (x * (n : ℝ)) = Real.exp (x / 2) ^ (2 * n) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem sum_choose_even_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ range (n + 1), (Nat.choose (2 * n) (2 * j) : ℝ) * x ^ (2 * j) ≤ (x + 1) ^ (2 * n) := by
  have hsub : (range (n + 1)).image (fun j : ℕ ↦ 2 * j) ⊆ range (2 * n + 1) := fun k hk ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  have h1 := (sum_image (f := fun k ↦ (Nat.choose (2 * n) k : ℝ) * x ^ k)
    (s := range (n + 1)) fun _ _ _ _ h ↦ Nat.mul_left_cancel (by omega : 0 < 2) h).symm
  have h2 := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (Nat.choose (2 * n) k : ℝ) * x ^ k)
    hsub fun _ _ _ ↦ by positivity
  rw [add_pow]
  exact h1.trans_le (h2.trans_eq (sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]))

private theorem exp_mul_sum_choose_even_le (a₀ b₀ γ : ℝ) (m : ℕ) :
    Real.exp (-(γ + a₀) * (m : ℝ)) * ∑ j ∈ range (m + 1),
      (Nat.choose (2 * m) (2 * j) : ℝ) * Real.exp ((γ + b₀) / 2) ^ (2 * j) ≤
      (Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)) ^ (2 * m) := by
  calc _ ≤ Real.exp (-(γ + a₀) * (m : ℝ)) * (Real.exp ((γ + b₀) / 2) + 1) ^ (2 * m) := by
        gcongr; exact sum_choose_even_le m (Real.exp_nonneg _)
    _ = _ := by
      rw [exp_mul_nat_eq (-(γ + a₀)) m, ← mul_pow]; congr 1
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring

end CoverAndLimitHelpers

section RegionBounds

private noncomputable def hExp (c₁ c₂ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1 / 2) ^ 2) * (Real.exp (-c₁ * (p.1 : ℝ)) * Real.exp (-c₂ * (p.2 : ℝ)))

private theorem tsum_hExp {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (n : ℕ) :
    (∑' p : ℕ × ℕ, hExp c₁ c₂ n p) = (1 / ((n : ℝ) + 1 / 2) ^ 2) *
      ((1 - Real.exp (-c₁))⁻¹ * (1 - Real.exp (-c₂))⁻¹) := by
  simp_rw [hExp, tsum_mul_left, tsum_exp_prod hc₁ hc₂]

private noncomputable def hC2 (a₀ b₀ γ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((1 / ((n : ℝ) + 1 / 2) ^ 2) * Real.exp (-(γ + a₀) * (n : ℝ)) *
    Real.exp (-((γ + a₀) + (γ - b₀)) * (p.1 : ℝ))) * jTerm (γ + a₀) n p.1 p.2

private noncomputable def hD1 (a₀ b₀ γ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (if p.1 ≤ n then
    4 * (2 * (n : ℝ) + 1) * Real.exp (-(γ + a₀) * (n : ℝ)) *
      ((Nat.choose (2 * n) (2 * p.1) : ℝ) * Real.exp ((γ + b₀) / 2) ^ (2 * p.1))
  else 0) * jTerm (γ + a₀) n 0 p.2

private noncomputable def hD2 (a₀ b₀ γ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (4 * Real.exp (-(a₀ - b₀) * (n : ℝ)) * Real.exp (-(a₀ - b₀) * (p.1 : ℝ))) *
    jTerm (γ + a₀) n p.1 p.2

private noncomputable def hD3 (a₀ b₀ γ : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  if p.2 ≤ p.1 ∧ p.1 ≤ n then
    ((2 * (p.1 : ℝ) + 1) / ((n : ℝ) + 1 / 2 - (p.1 : ℝ)) ^ 2) *
      Real.exp (-(γ + a₀) * (p.1 : ℝ)) *
      ((Nat.choose (2 * p.1) (2 * p.2) : ℝ) * Real.exp ((γ + b₀) / 2) ^ (2 * p.2))
  else 0

private theorem mul_div_sq_le {P E : ℝ} (D : ℝ) (n : ℕ) (hP1 : P ≤ 1) (hE : 0 ≤ E)
    (hD : ((n : ℝ) + 1 / 2) ^ 2 ≤ D) : P * (E / D) ≤ (1 / ((n : ℝ) + 1 / 2) ^ 2) * E :=
  calc P * (E / D) ≤ 1 * (E / ((n : ℝ) + 1 / 2) ^ 2) := mul_le_mul hP1
        (div_le_div_of_nonneg_left hE (by positivity) hD)
        (div_nonneg hE ((by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2).trans hD)) zero_le_one
    _ = _ := by ring

private theorem regionA_le (a₀ b₀ γ : ℝ) (n l k : ℕ) :
    qKernelPosEntry a₀ b₀ γ n (l : ℤ) ((l + k : ℕ) : ℤ) ^ 2 ≤
      hExp (a₀ - b₀) (γ - b₀) n (l, k) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hExp]; push_cast
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    show -γ * ((l : ℝ) + (k : ℝ) - (l : ℝ)) - a₀ * (l : ℝ) + b₀ * ((l : ℝ) + (k : ℝ)) =
      -(a₀ - b₀) * (l : ℝ) + -(γ - b₀) * (k : ℝ) by ring, Real.exp_add]
  exact mul_div_sq_le _ n (Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun _ _ ↦
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity) (by linarith) 2))
    (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

private theorem regionB_le (a₀ b₀ γ : ℝ) (n l' j : ℕ) (hlj : l' ≤ j) :
    qKernelPosEntry a₀ b₀ γ n (-(l' : ℤ)) (j : ℤ) ^ 2 ≤
      hExp (γ + a₀) (γ - b₀) n (l', j) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hExp]; push_cast
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    show -γ * ((j : ℝ) - -(l' : ℝ)) - a₀ * (l' : ℝ) + b₀ * (j : ℝ) =
      -(γ + a₀) * (l' : ℝ) + -(γ - b₀) * (j : ℝ) by ring, Real.exp_add]
  have hprod : ∏ r ∈ range n, (-(l' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 /
      ((j : ℝ) + (r : ℝ) + 1 / 2) ^ 2 ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
    fun r _ ↦ by
      rw [div_le_one (by positivity), sq_le_sq,
        abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + (r : ℝ) + 1 / 2 by positivity), abs_le]
      constructor <;> linarith [(show (l' : ℝ) ≤ j by exact_mod_cast hlj)]
  exact mul_div_sq_le _ n hprod (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

private theorem regionC1_le (a₀ b₀ γ : ℝ) (n l' j : ℕ) (hln : l' ≤ n) :
    qKernelPosEntry a₀ b₀ γ n (-(l' : ℤ)) (j : ℤ) ^ 2 ≤
      hExp (γ + a₀) (γ - b₀) n (l', j) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hExp]; push_cast
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    show -γ * ((j : ℝ) - -(l' : ℝ)) - a₀ * (l' : ℝ) + b₀ * (j : ℝ) =
      -(γ + a₀) * (l' : ℝ) + -(γ - b₀) * (j : ℝ) by ring, Real.exp_add]
  have hprod : ∏ r ∈ range n, (-(l' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 /
      ((j : ℝ) + (r : ℝ) + 1 / 2) ^ 2 ≤ 1 := by
    rw [prod_div_distrib, prod_neg_nat_eq_sub]
    calc _ ≤ (∏ r ∈ range n, ((l' : ℝ) - (r : ℝ) - 1 / 2) ^ 2) /
            (∏ r ∈ range n, ((r : ℝ) + 1 / 2) ^ 2) := div_le_div_of_nonneg_left
          (prod_sub_half_sq_pos l' n).le (prod_pos fun _ _ ↦ by positivity)
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦
            pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = (qProd n l')⁻¹ := by rw [qProd_def, prod_div_distrib, inv_div]
      _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_qProd hln)
  exact mul_div_sq_le _ n hprod (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

private theorem regionC2_le (a₀ b₀ γ : ℝ) (n j k : ℕ) :
    qKernelPosEntry a₀ b₀ γ n (-((j + k + n : ℕ) : ℤ)) (j : ℤ) ^ 2 ≤ hC2 a₀ b₀ γ n (j, k) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hC2, jTerm]; push_cast
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    prod_div_distrib, prod_neg_add3_sq j k n, ← prod_div_distrib, prod_sq_div_sq,
    show -γ * ((j : ℝ) - -((j : ℝ) + (k : ℝ) + (n : ℝ))) -
      a₀ * ((j : ℝ) + (k : ℝ) + (n : ℝ)) + b₀ * (j : ℝ) =
      -(γ + a₀) * (n : ℝ) + (-((γ + a₀) + (γ - b₀)) * (j : ℝ) + -(γ + a₀) * (k : ℝ)) by ring,
    Real.exp_add, Real.exp_add]
  have hden : ((n : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + (n : ℝ) + 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    (by positivity)).trans_eq (by ring)

private theorem regionC3_le {a₀ b₀ γ : ℝ} (hγa₀ : 0 < γ + a₀) (n l'' j : ℕ) (hlj : l'' ≤ j) :
    qKernelPosEntry a₀ b₀ γ n (-((l'' + n : ℕ) : ℤ)) (j : ℤ) ^ 2 ≤
      hExp (γ + a₀) (γ - b₀) n (l'', j) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hExp]; push_cast
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hprod : ∏ r ∈ range n, (-((l'' : ℝ) + (n : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 /
      ((j : ℝ) + (r : ℝ) + 1 / 2) ^ 2 ≤ 1 := by
    rw [prod_div_distrib, prod_neg_add_sq l'' n, ← prod_div_distrib]
    exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun _ _ ↦
      (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity)
        (by linarith [(show (l'' : ℝ) ≤ j by exact_mod_cast hlj)]) 2)
  have hexp : -γ * ((j : ℝ) - -((l'' : ℝ) + (n : ℝ))) - a₀ * ((l'' : ℝ) + (n : ℝ)) +
      b₀ * (j : ℝ) ≤ -(γ + a₀) * (l'' : ℝ) + -(γ - b₀) * (j : ℝ) := by
    linarith [mul_nonneg hγa₀.le (Nat.cast_nonneg (α := ℝ) n)]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)) (by positivity))
    (prod_nonneg fun _ _ ↦ by positivity)).trans
    (mul_div_sq_le _ n hprod (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))

private theorem regionD1_le (a₀ b₀ γ : ℝ) (n j' l'' : ℕ) (hj' : j' ≤ n) :
    qKernelPosEntry a₀ b₀ γ n (-((l'' + n : ℕ) : ℤ)) (-(j' : ℤ)) ^ 2 ≤
      hD1 a₀ b₀ γ n (j', l'') := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hD1, jTerm,
    ite_eq_left_iff.mpr fun h ↦ absurd hj' h]
  push_cast; rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hprod_id :
      ∏ r ∈ range n, (-((l'' : ℝ) + (n : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 /
        (-(j' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 = qProd n j' *
        (∏ r ∈ range n, ((l'' : ℝ) + 0 + (r : ℝ) + 1 / 2) / (0 + (r : ℝ) + 1 / 2)) ^ 2 := by
    rw [prod_div_distrib, prod_neg_add_sq l'' n, prod_neg_nat_eq_sub j' n, ← prod_sq_div_sq]
    simp only [add_zero, zero_add, prod_div_distrib, qProd_def]
    symm; rw [mul_comm, div_mul_div_cancel₀ (prod_pos fun _ _ ↦ by positivity).ne']
  have hq_le : qProd n j' ≤ (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) (2 * j') : ℝ) :=
    (qProd_le_max_one_two_mul_choose hj').trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show max 1 (2 * j') ≤ 2 * n + 1 by omega)) (Nat.cast_nonneg _))
  have hden_le : 1 / (-(j' : ℝ) + (n : ℝ) + 1 / 2) ^ 2 ≤ 4 :=
    one_div_sq_le_four ((by linarith [(show (j' : ℝ) ≤ n by exact_mod_cast hj')] :
      (1 / 2 : ℝ) ≤ -(j' : ℝ) + (n : ℝ) + 1 / 2).trans (le_abs_self _))
  rw [hprod_id, show -γ * (-(j' : ℝ) - -((l'' : ℝ) + (n : ℝ))) -
      a₀ * ((l'' : ℝ) + (n : ℝ)) + b₀ * (j' : ℝ) = -(γ + a₀) * (n : ℝ) +
      (γ + b₀) * (j' : ℝ) + -(γ + a₀) * (l'' : ℝ) by ring,
    Real.exp_add, Real.exp_add, exp_mul_nat_eq (γ + b₀) j']
  calc _ = (qProd n j' * (1 / (-(j' : ℝ) + (n : ℝ) + 1 / 2) ^ 2)) *
        (Real.exp (-(γ + a₀) * (n : ℝ)) * Real.exp ((γ + b₀) / 2) ^ (2 * j') *
          (∏ r ∈ range n, ((l'' : ℝ) + 0 + (r : ℝ) + 1 / 2) / (0 + (r : ℝ) + 1 / 2)) ^ 2 *
          Real.exp (-(γ + a₀) * (l'' : ℝ))) := by ring
    _ ≤ ((2 * (n : ℝ) + 1) * (Nat.choose (2 * n) (2 * j') : ℝ) * 4) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hq_le hden_le (by positivity) (by positivity))
          (by positivity)
    _ = _ := by ring

private theorem regionD2_le (a₀ b₀ γ : ℝ) (n j'' k : ℕ) :
    qKernelPosEntry a₀ b₀ γ n (-((j'' + k + n : ℕ) : ℤ)) (-((j'' + n : ℕ) : ℤ)) ^ 2 ≤
      hD2 a₀ b₀ γ n (j'', k) := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hD2, jTerm]; push_cast
  rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    prod_div_distrib, prod_neg_add3_sq j'' k n, prod_neg_add_sq j'' n, ← prod_div_distrib,
    prod_sq_div_sq, show -γ * (-((j'' : ℝ) + (n : ℝ)) - -((j'' : ℝ) + (k : ℝ) + (n : ℝ))) -
      a₀ * ((j'' : ℝ) + (k : ℝ) + (n : ℝ)) + b₀ * ((j'' : ℝ) + (n : ℝ)) =
      -(a₀ - b₀) * (n : ℝ) + -(a₀ - b₀) * (j'' : ℝ) + -(γ + a₀) * (k : ℝ) by ring,
    Real.exp_add, Real.exp_add]
  have hden_le : 1 / (-((j'' : ℝ) + (n : ℝ)) + (n : ℝ) + 1 / 2) ^ 2 ≤ 4 := by
    rw [show -((j'' : ℝ) + (n : ℝ)) + (n : ℝ) + 1 / 2 = -((j'' : ℝ) - 1 / 2) by ring, neg_sq]
    refine one_div_sq_le_four (by cases j'' with | zero => norm_num | succ m =>
      exact (by push_cast; linarith :
        (1 / 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 / 2).trans (le_abs_self _))
  let J := (∏ r ∈ range n, ((k : ℝ) + (j'' : ℝ) + (r : ℝ) + 1 / 2) /
    ((j'' : ℝ) + (r : ℝ) + 1 / 2)) ^ 2 * Real.exp (-(γ + a₀) * (k : ℝ))
  calc _ = (1 / (-((j'' : ℝ) + (n : ℝ)) + (n : ℝ) + 1 / 2) ^ 2) *
          Real.exp (-(a₀ - b₀) * (n : ℝ)) * Real.exp (-(a₀ - b₀) * (j'' : ℝ)) * J := by
        dsimp [J]; ring
    _ ≤ 4 * Real.exp (-(a₀ - b₀) * (n : ℝ)) * Real.exp (-(a₀ - b₀) * (j'' : ℝ)) * J := by gcongr

private theorem regionD3_le (a₀ b₀ γ : ℝ) (n l' j' : ℕ) (hjl : j' ≤ l') (hln : l' ≤ n) :
    qKernelPosEntry a₀ b₀ γ n (-(l' : ℤ)) (-(j' : ℤ)) ^ 2 ≤ hD3 a₀ b₀ γ n (l', j') := by
  rw [qKernelPosEntry_sq a₀ b₀ γ n (by omega), hD3,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hjl, hln⟩ h]; push_cast
  rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    show -γ * (-(j' : ℝ) - -(l' : ℝ)) - a₀ * (l' : ℝ) + b₀ * (j' : ℝ) =
      -(γ + a₀) * (l' : ℝ) + (γ + b₀) * (j' : ℝ) by ring,
    Real.exp_add, exp_mul_nat_eq (γ + b₀) j']
  have hprod_le : ∏ r ∈ range n, (-(l' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 /
      (-(j' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 ≤
      (2 * (l' : ℝ) + 1) * (Nat.choose (2 * l') (2 * j') : ℝ) := by
    have hq_ratio : (∏ r ∈ range n, ((l' : ℝ) - (r : ℝ) - 1 / 2) ^ 2) /
        (∏ r ∈ range n, ((j' : ℝ) - (r : ℝ) - 1 / 2) ^ 2) = qProd n j' / qProd n l' := by
      rw [qProd_def, qProd_def, prod_div_distrib, prod_div_distrib]
      symm; rw [div_eq_mul_inv, inv_div, mul_comm,
        div_mul_div_cancel₀ (prod_pos fun _ _ ↦ by positivity).ne']
    rw [prod_div_distrib, prod_neg_nat_eq_sub l' n, prod_neg_nat_eq_sub j' n, hq_ratio]
    exact (qProd_div_qProd_le hjl hln).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show max 1 (2 * j') ≤ 2 * l' + 1 by omega)) (Nat.cast_nonneg _))
  have hden_le : 1 / (-(j' : ℝ) + (n : ℝ) + 1 / 2) ^ 2 ≤
      1 / ((n : ℝ) + 1 / 2 - (l' : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one
      (pow_pos (by linarith [(show (l' : ℝ) ≤ n by exact_mod_cast hln)]) 2)
      (pow_le_pow_left₀ (by linarith [(show (l' : ℝ) ≤ n by exact_mod_cast hln)])
        (by linarith [(show (j' : ℝ) ≤ l' by exact_mod_cast hjl)]) 2)
  calc _ = (∏ r ∈ range n, (-(l' : ℝ) + (r : ℝ) + 1 / 2) ^ 2 /
          (-(j' : ℝ) + (r : ℝ) + 1 / 2) ^ 2) * (1 / (-(j' : ℝ) + (n : ℝ) + 1 / 2) ^ 2) *
        (Real.exp (-(γ + a₀) * (l' : ℝ)) * Real.exp ((γ + b₀) / 2) ^ (2 * j')) := by ring
    _ ≤ ((2 * (l' : ℝ) + 1) * (Nat.choose (2 * l') (2 * j') : ℝ)) *
        (1 / ((n : ℝ) + 1 / 2 - (l' : ℝ)) ^ 2) * _ := by gcongr
    _ = _ := by ring

private noncomputable def coverPhi (n : ℕ) : Fin 8 → ℕ × ℕ → ℤ × ℤ
  | 0 => fun p ↦ ((p.1 : ℤ), (p.1 + p.2 : ℤ))
  | 1 => fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ))
  | 2 => fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ))
  | 3 => fun p ↦ (-((p.1 + p.2 + n : ℕ) : ℤ), (p.1 : ℤ))
  | 4 => fun p ↦ (-((p.1 + n : ℕ) : ℤ), (p.2 : ℤ))
  | 5 => fun p ↦ (-((p.2 + n : ℕ) : ℤ), -(p.1 : ℤ))
  | 6 => fun p ↦ (-((p.1 + p.2 + n : ℕ) : ℤ), -((p.1 + n : ℕ) : ℤ))
  | 7 => fun p ↦ (-(p.1 : ℤ), -(p.2 : ℤ))

private noncomputable def coverH (a₀ b₀ γ : ℝ) (n : ℕ) : Fin 8 → ℕ × ℕ → ℝ
  | 0 => hExp (a₀ - b₀) (γ - b₀) n | 1 => hExp (γ + a₀) (γ - b₀) n
  | 2 => hExp (γ + a₀) (γ - b₀) n | 3 => hC2 a₀ b₀ γ n | 4 => hExp (γ + a₀) (γ - b₀) n
  | 5 => hD1 a₀ b₀ γ n | 6 => hD2 a₀ b₀ γ n | 7 => hD3 a₀ b₀ γ n

private theorem coverH_nonneg (a₀ b₀ γ : ℝ) (n : ℕ) (i : Fin 8) (p : ℕ × ℕ) :
    0 ≤ coverH a₀ b₀ γ n i p := by
  fin_cases i <;> dsimp [coverH, hExp, hC2, hD1, hD2, hD3, jTerm] <;>
    (try split_ifs) <;> positivity

private theorem cover_exists {a₀ b₀ γ : ℝ} (hγa₀ : 0 < γ + a₀) (n : ℕ) (p : ℤ × ℤ)
    (hp : qKernelPosEntry a₀ b₀ γ n p.1 p.2 ^ 2 ≠ 0) :
    ∃ (i : Fin 8) (q : ℕ × ℕ), coverPhi n i q = p ∧
      qKernelPosEntry a₀ b₀ γ n p.1 p.2 ^ 2 ≤ coverH a₀ b₀ γ n i q := by
  rcases p with ⟨l, j⟩
  have hle : l ≤ j :=
    not_lt.mp fun hlt ↦ hp <| by rw [qKernelPosEntry_of_lt a₀ b₀ γ n hlt]; norm_num
  by_cases hj0 : 0 ≤ j
  · set jN := j.toNat; have hj_eq : (jN : ℤ) = j := Int.toNat_of_nonneg hj0
    by_cases hl0 : 0 ≤ l
    · set lN := l.toNat; exact ⟨0, (lN, jN - lN), by simp [coverPhi]; omega, by
        rw [← (by omega : (lN : ℤ) = l), ← (by omega : ((lN + (jN - lN) : ℕ) : ℤ) = j)]
        exact regionA_le a₀ b₀ γ n lN (jN - lN)⟩
    · set lN := (-l).toNat; have hl_eq : -(lN : ℤ) = l := by omega
      by_cases hlj : lN ≤ jN
      · exact ⟨1, (lN, jN), by simp [coverPhi]; omega,
          hl_eq ▸ hj_eq ▸ regionB_le a₀ b₀ γ n lN jN hlj⟩
      · by_cases hln : lN ≤ n
        · exact ⟨2, (lN, jN), by simp [coverPhi]; omega,
            hl_eq ▸ hj_eq ▸ regionC1_le a₀ b₀ γ n lN jN hln⟩
        · set l'' := lN - n; by_cases hjl'' : jN ≤ l''
          · exact ⟨3, (jN, l'' - jN), by simp [coverPhi]; omega, by
              rw [← (by omega : -((jN + (l'' - jN) + n : ℕ) : ℤ) = l), ← hj_eq]
              exact regionC2_le a₀ b₀ γ n jN (l'' - jN)⟩
          · exact ⟨4, (l'', jN), by simp [coverPhi]; omega, by
              rw [← (by omega : -((l'' + n : ℕ) : ℤ) = l), ← hj_eq]
              exact regionC3_le hγa₀ n l'' jN (by omega)⟩
  · set jN := (-j).toNat; set lN := (-l).toNat
    have ⟨hj_eq, hl_eq⟩ : -(jN : ℤ) = j ∧ -(lN : ℤ) = l := ⟨by omega, by omega⟩
    by_cases hjn : n ≤ jN
    · set j'' := jN - n; set l'' := lN - n
      exact ⟨6, (j'', l'' - j''), by simp [coverPhi]; omega, by
        rw [← (by omega : -((j'' + (l'' - j'') + n : ℕ) : ℤ) = l),
          ← (by omega : -((j'' + n : ℕ) : ℤ) = j)]
        exact regionD2_le a₀ b₀ γ n j'' (l'' - j'')⟩
    · by_cases hnl : n ≤ lN
      · exact ⟨5, (jN, lN - n), by simp [coverPhi]; omega, by
          rw [← (by omega : -(((lN - n) + n : ℕ) : ℤ) = l), ← hj_eq]
          exact regionD1_le a₀ b₀ γ n jN (lN - n) (by omega)⟩
      · exact ⟨7, (lN, jN), by simp [coverPhi]; omega,
          hl_eq ▸ hj_eq ▸ regionD3_le a₀ b₀ γ n lN jN (by omega) (by omega)⟩

private theorem summable_and_tsum_hC2 {a₀ b₀ γ : ℝ} (hγa₀ : 0 < γ + a₀) (hγb₀ : 0 < γ - b₀)
    (n : ℕ) :
    Summable (hC2 a₀ b₀ γ n) ∧ (∑' p : ℕ × ℕ, hC2 a₀ b₀ γ n p) ≤
      (4 * (1 - Real.exp (-((γ + a₀) + (γ - b₀))))⁻¹ /
        (1 - Real.exp (-(γ + a₀) / 2))) * ((2 * (n : ℝ) + 1) *
          (Real.exp (-(γ + a₀) / 2) / (1 - Real.exp (-(γ + a₀) / 2))) ^ (2 * n)) := by
  let w : ℕ → ℝ := fun j ↦ (1 / ((n : ℝ) + 1 / 2) ^ 2) * Real.exp (-(γ + a₀) * (n : ℝ)) *
    Real.exp (-((γ + a₀) + (γ - b₀)) * (j : ℝ))
  have hgen := summable_and_tsum_jSum_weighted hγa₀ n (w := w) (fun _ ↦ by positivity)
    ((summable_exp_neg_nat (add_pos hγa₀ hγb₀)).mul_left _)
  refine ⟨hgen.1, hgen.2.trans ?_⟩
  have hinv4 : 1 / ((n : ℝ) + 1 / 2) ^ 2 ≤ 4 := one_div_sq_le_four ((by
    linarith [Nat.cast_nonneg (α := ℝ) n] : (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2).trans (le_abs_self _))
  have h1 : 0 < 1 - Real.exp (-(γ + a₀) / 2) := one_sub_exp_pos (-(γ + a₀) / 2) (by linarith)
  have h2 : 0 < 1 - Real.exp (-((γ + a₀) + (γ - b₀))) :=
    one_sub_exp_pos (-((γ + a₀) + (γ - b₀))) (by linarith)
  simp only [w, tsum_mul_left, tsum_exp_neg_nat (add_pos hγa₀ hγb₀)]
  rw [show -((γ + a₀) / 2) = -(γ + a₀) / 2 by ring, exp_mul_nat_eq (-(γ + a₀)) n,
    pow_succ, div_pow]
  calc _ ≤ ((2 * (n : ℝ) + 1) / ((1 - Real.exp (-(γ + a₀) / 2)) ^ (2 * n) *
          (1 - Real.exp (-(γ + a₀) / 2)))) * (4 * Real.exp (-(γ + a₀) / 2) ^ (2 * n) *
          (1 - Real.exp (-((γ + a₀) + (γ - b₀))))⁻¹) := by gcongr
    _ = _ := by field_simp [h1.ne', h2.ne']

private theorem summable_and_tsum_hD1 {a₀ b₀ γ : ℝ} (hγa₀ : 0 < γ + a₀) (n : ℕ) :
    Summable (hD1 a₀ b₀ γ n) ∧ (∑' p : ℕ × ℕ, hD1 a₀ b₀ γ n p) ≤
      (4 / (1 - Real.exp (-(γ + a₀) / 2))) * ((2 * (n : ℝ) + 1) ^ 2 *
        ((Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)) /
          (1 - Real.exp (-(γ + a₀) / 2))) ^ (2 * n)) := by
  let f : ℕ → ℝ := fun j' ↦ if j' ≤ n then
    4 * (2 * (n : ℝ) + 1) * Real.exp (-(γ + a₀) * (n : ℝ)) *
      ((Nat.choose (2 * n) (2 * j') : ℝ) * Real.exp ((γ + b₀) / 2) ^ (2 * j')) else 0
  have hf0 : ∀ j' ∉ range (n + 1), f j' = 0 := fun j' hj' ↦ by
    dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mpr (by omega)) hj'
  have hsum : Summable (hD1 a₀ b₀ γ n) := (summable_of_ne_finset_zero hf0).mul_of_nonneg
    ((summable_jSum hγa₀ n 0).congr fun _ ↦ by simp [jTerm])
    (fun _ ↦ by dsimp [f]; split_ifs <;> positivity) (fun _ ↦ by dsimp [jTerm]; positivity)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, show (∑' j' : ℕ, ∑' l'' : ℕ, hD1 a₀ b₀ γ n (j', l'')) =
      (∑' j' : ℕ, f j') * jSum (γ + a₀) n 0 by
    simp_rw [hD1]; change (∑' j', ∑' l'', f j' * jTerm (γ + a₀) n 0 l'') = _
    simp_rw [tsum_mul_left, tsum_mul_right, jSum_def, jTerm]]
  rw [tsum_eq_sum hf0, show ∑ j' ∈ range (n + 1), f j' = 4 * (2 * (n : ℝ) + 1) *
      (Real.exp (-(γ + a₀) * (n : ℝ)) * ∑ j' ∈ range (n + 1),
        (Nat.choose (2 * n) (2 * j') : ℝ) * Real.exp ((γ + b₀) / 2) ^ (2 * j')) by
    rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun j' hj' ↦ by
      dsimp [f]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (mem_range.mp hj')) h]
  calc _ ≤ (4 * (2 * (n : ℝ) + 1) *
          (Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)) ^ (2 * n)) *
        ((2 * (n : ℝ) + 1) / (1 - Real.exp (-((γ + a₀) / 2))) ^ (2 * n + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (exp_mul_sum_choose_even_le a₀ b₀ γ n)
          (by positivity)) (jSum_le hγa₀ n 0)
          (by rw [jSum_def]; exact tsum_nonneg fun _ ↦ by positivity) (by positivity)
    _ = _ := by
      rw [show -((γ + a₀) / 2) = -(γ + a₀) / 2 by ring, pow_succ, div_pow]
      field_simp [(one_sub_exp_pos (-(γ + a₀) / 2) (by linarith)).ne']

private theorem summable_and_tsum_hD2 {a₀ b₀ γ : ℝ} (ha₀b₀ : b₀ < a₀) (hγa₀ : 0 < γ + a₀)
    (n : ℕ) :
    Summable (hD2 a₀ b₀ γ n) ∧ (∑' p : ℕ × ℕ, hD2 a₀ b₀ γ n p) ≤
      (4 * (1 - Real.exp (-(a₀ - b₀)))⁻¹ / (1 - Real.exp (-(γ + a₀) / 2))) *
        ((2 * (n : ℝ) + 1) *
          (Real.exp (-(a₀ - b₀) / 2) / (1 - Real.exp (-(γ + a₀) / 2))) ^ (2 * n)) := by
  let w : ℕ → ℝ := fun j'' ↦ 4 * Real.exp (-(a₀ - b₀) * (n : ℝ)) *
    Real.exp (-(a₀ - b₀) * (j'' : ℝ))
  have hgen := summable_and_tsum_jSum_weighted hγa₀ n (w := w) (fun _ ↦ by positivity)
    ((summable_exp_neg_nat (sub_pos.mpr ha₀b₀)).mul_left _)
  refine ⟨hgen.1, hgen.2.trans_eq ?_⟩
  simp only [w, tsum_mul_left, tsum_exp_neg_nat (sub_pos.mpr ha₀b₀)]
  rw [show -((γ + a₀) / 2) = -(γ + a₀) / 2 by ring, exp_mul_nat_eq (-(a₀ - b₀)) n,
    pow_succ, div_pow]
  field_simp [(one_sub_exp_pos (-(γ + a₀) / 2) (by linarith)).ne',
    (one_sub_exp_pos (-(a₀ - b₀)) (by linarith)).ne']

private theorem summable_hD3 (a₀ b₀ γ : ℝ) (n : ℕ) : Summable (hD3 a₀ b₀ γ n) :=
  summable_of_ne_finset_zero (s := range (n + 1) ×ˢ range (n + 1)) fun p hp ↦ by
    simp [hD3, show ¬ (p.2 ≤ p.1 ∧ p.1 ≤ n) from fun ⟨h1, h2⟩ ↦
      hp (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)]

private noncomputable def hD3Majorant (a₀ b₀ γ : ℝ) (n l' : ℕ) : ℝ :=
  if l' ≤ n then
    ((2 * (l' : ℝ) + 1) / ((n : ℝ) + 1 / 2 - (l' : ℝ)) ^ 2) *
      (Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)) ^ (2 * l')
  else 0

private theorem tsum_hD3_le (a₀ b₀ γ : ℝ) (n : ℕ) :
    (∑' p : ℕ × ℕ, hD3 a₀ b₀ γ n p) ≤ ∑' l' : ℕ, hD3Majorant a₀ b₀ γ n l' := by
  rw [(summable_hD3 a₀ b₀ γ n).tsum_prod,
    tsum_eq_sum (s := range (n + 1)) fun l' hl' ↦ by
      simp [hD3, show ¬l' ≤ n from fun h ↦ hl' (mem_range.mpr (by omega))],
    tsum_eq_sum (s := range (n + 1)) fun l' hl' ↦ by
      simp [hD3Majorant, show ¬l' ≤ n from fun h ↦ hl' (mem_range.mpr (by omega))]]
  refine sum_le_sum fun l' hl' ↦ ?_
  have hln : l' ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl')
  dsimp [hD3Majorant]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hln h]
  rw [tsum_eq_sum (s := range (l' + 1)) fun j' hj' ↦ by
    dsimp [hD3]; exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mpr (by omega)) hj']
  rw [show ∑ j' ∈ range (l' + 1), hD3 a₀ b₀ γ n (l', j') =
      ((2 * (l' : ℝ) + 1) / ((n : ℝ) + 1 / 2 - (l' : ℝ)) ^ 2) * (Real.exp (-(γ + a₀) * (l' : ℝ)) *
        ∑ j' ∈ range (l' + 1), (Nat.choose (2 * l') (2 * j') : ℝ) *
          Real.exp ((γ + b₀) / 2) ^ (2 * j')) by
    rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun j' hj' ↦ by
      dsimp [hD3]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.lt_succ_iff.mp (mem_range.mp hj'), hln⟩ h]
  gcongr; exact exp_mul_sum_choose_even_le a₀ b₀ γ l'

private theorem tendsto_tsum_hD3Majorant {a₀ b₀ γ : ℝ}
    (hcond : Real.exp (-(a₀ - b₀) / 2) + 2 * Real.exp (-(γ + a₀) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ ∑' l' : ℕ, hD3Majorant a₀ b₀ γ n l') atTop (𝓝 0) := by
  set r := Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)
  have hnorm : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]
    have : r < 1 := by linarith [Real.exp_pos (-(γ + a₀) / 2)]
    nlinarith [show 0 ≤ r by positivity]
  let bound : ℕ → ℝ := fun l' ↦ 4 * (2 * (l' : ℝ) + 1) * r ^ (2 * l')
  have hsum_bound : Summable bound := by
    rw [show bound = fun l' : ℕ ↦ 8 * ((l' : ℝ) ^ 1 * (r ^ 2) ^ l') +
        4 * ((l' : ℝ) ^ 0 * (r ^ 2) ^ l') by ext l'; dsimp [bound]; rw [pow_mul]; ring]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left 8).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hnorm).mul_left 4)
  have hpt : ∀ l' : ℕ, Tendsto (fun n : ℕ ↦ hD3Majorant a₀ b₀ γ n l') atTop (𝓝 0) := fun l' ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (1 / 2 - (l' : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun n : ℕ ↦ ((2 * (l' : ℝ) + 1) * r ^ (2 * l')) *
        (((n : ℝ) + (1 / 2 - (l' : ℝ)))⁻¹ * ((n : ℝ) + (1 / 2 - (l' : ℝ)))⁻¹))
        atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := (2 * (l' : ℝ) + 1) * r ^ (2 * l'))).mul (hinv.mul hinv)
    refine ht.congr' (eventually_atTop.mpr ⟨l', fun n hn ↦ ?_⟩)
    dsimp [hD3Majorant, r]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    rw [show (n : ℝ) + (1 / 2 - (l' : ℝ)) = (n : ℝ) + 1 / 2 - (l' : ℝ) by ring,
      div_eq_mul_inv, ← sq, inv_pow]; ring
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ l' : ℕ, ‖hD3Majorant a₀ b₀ γ n l'‖ ≤ bound l' :=
    Eventually.of_forall fun n l' ↦ by
      rw [Real.norm_of_nonneg (by dsimp [hD3Majorant]; split_ifs <;> positivity)]
      dsimp [hD3Majorant, bound]; split_ifs with hln
      · have hdiv := one_div_sq_le_four
          ((by linarith [(show (l' : ℝ) ≤ n by exact_mod_cast hln)] :
            (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2 - (l' : ℝ)).trans (le_abs_self _))
        calc _ = (1 / ((n : ℝ) + 1 / 2 - (l' : ℝ)) ^ 2) *
              ((2 * (l' : ℝ) + 1) * r ^ (2 * l')) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by ring)
      · positivity
  simpa using tendsto_tsum_of_dominated_convergence hsum_bound hpt hdom

private theorem coverH_summable {a₀ b₀ γ : ℝ} (ha₀b₀ : b₀ < a₀) (hγa₀ : 0 < γ + a₀)
    (hγb₀ : 0 < γ - b₀) (n : ℕ) (i : Fin 8) : Summable (coverH a₀ b₀ γ n i) := by
  fin_cases i
  · exact (summable_exp_prod (sub_pos.mpr ha₀b₀) hγb₀).mul_left _
  · exact (summable_exp_prod hγa₀ hγb₀).mul_left _
  · exact (summable_exp_prod hγa₀ hγb₀).mul_left _
  · exact (summable_and_tsum_hC2 hγa₀ hγb₀ n).1
  · exact (summable_exp_prod hγa₀ hγb₀).mul_left _
  · exact (summable_and_tsum_hD1 hγa₀ n).1
  · exact (summable_and_tsum_hD2 ha₀b₀ hγa₀ n).1
  · exact summable_hD3 a₀ b₀ γ n

/-- **Summability of squared kernel entries for `n ≥ 0`** (valid for arbitrary `a₀, b₀, γ` with
`b₀ < a₀`, `0 < γ + a₀`, and `0 < γ - b₀`). -/
theorem summable_qKernelPosEntry_sq {a₀ b₀ γ : ℝ}
    (ha₀b₀ : b₀ < a₀) (hγa₀ : 0 < γ + a₀) (hγb₀ : 0 < γ - b₀) (n : ℕ) :
    Summable fun p : ℤ × ℤ ↦ qKernelPosEntry a₀ b₀ γ n p.1 p.2 ^ 2 :=
  (summable_and_tsum_le_of_cover (fun _ ↦ sq_nonneg _) (coverPhi n) (coverH a₀ b₀ γ n)
    (coverH_nonneg a₀ b₀ γ n) (coverH_summable ha₀b₀ hγa₀ hγb₀ n) (cover_exists hγa₀ n)).1

/-- **Generalized `n ≥ 0` Hilbert–Schmidt decay** (`Theorem \ref{compact_inverse}`, repaired):
for arbitrary real `a₀, b₀, γ` with `b₀ < a₀`, `0 < γ + a₀`, `0 < γ - b₀`, and
`exp(-(a₀ - b₀)/2) + 2 * exp(-(γ + a₀)/2) < 1`, the squared Hilbert–Schmidt sum of
`qKernelPosEntry a₀ b₀ γ n` tends to `0` as `n → ∞`. -/
theorem tendsto_tsum_qKernelPosEntry_sq {a₀ b₀ γ : ℝ}
    (ha₀b₀ : b₀ < a₀) (hγa₀ : 0 < γ + a₀) (hγb₀ : 0 < γ - b₀)
    (hcond : Real.exp (-(a₀ - b₀) / 2) + 2 * Real.exp (-(γ + a₀) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ ∑' p : ℤ × ℤ, qKernelPosEntry a₀ b₀ γ n p.1 p.2 ^ 2)
      atTop (𝓝 0) := by
  let cA := (1 - Real.exp (-(a₀ - b₀)))⁻¹ * (1 - Real.exp (-(γ - b₀)))⁻¹
  let cB := (1 - Real.exp (-(γ + a₀)))⁻¹ * (1 - Real.exp (-(γ - b₀)))⁻¹
  let cC2 := 4 * (1 - Real.exp (-((γ + a₀) + (γ - b₀))))⁻¹ / (1 - Real.exp (-(γ + a₀) / 2))
  let cD1 := 4 / (1 - Real.exp (-(γ + a₀) / 2))
  let cD2 := 4 * (1 - Real.exp (-(a₀ - b₀)))⁻¹ / (1 - Real.exp (-(γ + a₀) / 2))
  let qC2 := Real.exp (-(γ + a₀) / 2) / (1 - Real.exp (-(γ + a₀) / 2))
  let qD1 := (Real.exp (-(a₀ - b₀) / 2) + Real.exp (-(γ + a₀) / 2)) /
    (1 - Real.exp (-(γ + a₀) / 2))
  let qD2 := Real.exp (-(a₀ - b₀) / 2) / (1 - Real.exp (-(γ + a₀) / 2))
  let U : ℕ → ℝ := fun n ↦
    (1 / ((n : ℝ) + 1 / 2) ^ 2) * cA + 3 * ((1 / ((n : ℝ) + 1 / 2) ^ 2) * cB) +
    cC2 * ((2 * (n : ℝ) + 1) * qC2 ^ (2 * n)) + cD1 * ((2 * (n : ℝ) + 1) ^ 2 * qD1 ^ (2 * n)) +
    cD2 * ((2 * (n : ℝ) + 1) * qD2 ^ (2 * n)) + ∑' l' : ℕ, hD3Majorant a₀ b₀ γ n l'
  have hle : ∀ n : ℕ, (∑' p : ℤ × ℤ, qKernelPosEntry a₀ b₀ γ n p.1 p.2 ^ 2) ≤ U n := fun n ↦ by
    have hcov := (summable_and_tsum_le_of_cover (fun _ ↦ sq_nonneg _) (coverPhi n)
      (coverH a₀ b₀ γ n) (coverH_nonneg a₀ b₀ γ n)
      (coverH_summable ha₀b₀ hγa₀ hγb₀ n) (cover_exists hγa₀ n)).2
    rw [show ∑ i : Fin 8, ∑' p : ℕ × ℕ, coverH a₀ b₀ γ n i p =
        (∑' p, hExp (a₀ - b₀) (γ - b₀) n p) + 3 * (∑' p, hExp (γ + a₀) (γ - b₀) n p) +
          (∑' p, hC2 a₀ b₀ γ n p) + (∑' p, hD1 a₀ b₀ γ n p) +
          (∑' p, hD2 a₀ b₀ γ n p) + (∑' p, hD3 a₀ b₀ γ n p) by
      simp [Fin.sum_univ_eight, coverH]; ring,
      tsum_hExp (sub_pos.mpr ha₀b₀) hγb₀ n, tsum_hExp hγa₀ hγb₀ n] at hcov
    refine hcov.trans ?_; dsimp [U, cA, cB, cC2, cD1, cD2, qC2, qD1, qD2]
    linarith [(summable_and_tsum_hC2 hγa₀ hγb₀ n).2, (@summable_and_tsum_hD1 a₀ b₀ γ hγa₀ n).2,
      (summable_and_tsum_hD2 ha₀b₀ hγa₀ n).2, tsum_hD3_le a₀ b₀ γ n]
  have h1m : 0 < 1 - Real.exp (-(γ + a₀) / 2) := one_sub_exp_pos (-(γ + a₀) / 2) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [U] using ((((((tendsto_inv_add_half_sq_mul cA).add
      ((tendsto_inv_add_half_sq_mul cB).const_mul 3)).add
      ((tendsto_two_mul_add_one_mul_pow (by positivity)
        (by rw [div_lt_one h1m]; linarith [Real.exp_pos (-(a₀ - b₀) / 2)])).const_mul cC2)).add
      ((tendsto_two_mul_add_one_sq_mul_pow (by positivity)
        (by rw [div_lt_one h1m]; linarith)).const_mul cD1)).add
      ((tendsto_two_mul_add_one_mul_pow (by positivity)
        (by rw [div_lt_one h1m]; linarith [Real.exp_pos (-(γ + a₀) / 2)])).const_mul cD2)).add
      (tendsto_tsum_hD3Majorant hcond)))
    (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hle

end RegionBounds

section KernelOperator

/-- Summability of squared kernel entries `qKernelEntry a b γ n l j ^ 2` on `ℤ × ℤ` for all
`n : ℤ`, whenever `b < a`, `0 < γ + a`, and `0 < γ - b`. -/
theorem summable_qKernelEntry_sq {a b γ : ℝ} (hab : b < a) (hγa : 0 < γ + a) (hγb : 0 < γ - b)
    (n : ℤ) : Summable fun p : ℤ × ℤ ↦ qKernelEntry a b γ n p.1 p.2 ^ 2 := by
  cases n with
  | ofNat m => simpa [qKernelEntry_natCast] using summable_qKernelPosEntry_sq hab hγa hγb m
  | negSucc m =>
    let e := (Equiv.prodComm ℤ ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
    refine (e.summable_iff.mpr (@summable_qKernelPosEntry_sq (-b) (-a) γ
      (by linarith) (by linarith) (by linarith) m)).congr fun p ↦ ?_
    rw [show Int.negSucc m = -(m : ℤ) - 1 by omega, qKernelEntry_neg_sq]; rfl

/-- Each column `l ↦ (qKernelEntry a b γ n l j : ℂ)` lies in `ℓ²(ℤ, ℂ)`. -/
theorem memℓp_qKernelCol {a b γ : ℝ} (hab : b < a) (hγa : 0 < γ + a) (hγb : 0 < γ - b)
    (n j : ℤ) : Memℓp (fun l : ℤ ↦ (qKernelEntry a b γ n l j : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
    (summable_qKernelEntry_sq hab hγa hγb n).prod_symm.prod_factor j

/-- The `j`-th column `qKernelCol ... n j` of `Q_n` in `ℓ²(ℤ, ℂ)`. -/
noncomputable def qKernelCol (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n j : ℤ) : L2Z :=
  ⟨fun l : ℤ ↦ (qKernelEntry a b γ n l j : ℂ),
    memℓp_qKernelCol hab (by linarith) (by linarith) n j⟩

/-- Coordinate evaluation of `qKernelCol`. -/
@[simp]
theorem qKernelCol_apply (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n j l : ℤ) :
    qKernelCol a b γ hγ hab hb n j l = (qKernelEntry a b γ n l j : ℂ) := by rfl

/-- Squared norm of `qKernelCol ... n j`. -/
theorem norm_qKernelCol_sq (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n j : ℤ) :
    ‖qKernelCol a b γ hγ hab hb n j‖ ^ 2 = ∑' l : ℤ, qKernelEntry a b γ n l j ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (qKernelCol a b γ hγ hab hb n j)

/-- The column family `j ↦ qKernelCol ... n j` is square-summable (`Memℓp ... 2`). -/
theorem memℓp_qKernelCols (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    Memℓp (fun j : ℤ ↦ qKernelCol a b γ hγ hab hb n j) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [Real.rpow_two, ← norm_qKernelCol_sq a b γ hγ hab hb n] using
    (summable_qKernelEntry_sq (γ := γ) hab (by linarith) (by linarith) n).prod_symm.prod

/-- The `ℓ²`-family of columns `qKernelCols ... n` in `ℓ²(ℤ, L2Z)`. -/
noncomputable def qKernelCols (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    lp (fun _ : ℤ ↦ L2Z) 2 :=
  ⟨fun j : ℤ ↦ qKernelCol a b γ hγ hab hb n j, memℓp_qKernelCols a b γ hγ hab hb n⟩

/-- Column evaluation of `qKernelCols`. -/
@[simp]
theorem qKernelCols_apply (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n j : ℤ) :
    qKernelCols a b γ hγ hab hb n j = qKernelCol a b γ hγ hab hb n j := by rfl

/-- The Hilbert–Schmidt kernel operator `Q_n : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)` (conjugate-unitary
representation of `Q_n : ℓ²_{w'} → ℓ²_w`), constructed via `hilbertBasisL2Z.columnOperator`. -/
noncomputable def qKernelOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    L2Z →L[ℂ] L2Z := hilbertBasisL2Z.columnOperator (qKernelCols a b γ hγ hab hb n)

/-- Definitional formula for `qKernelOp`. -/
theorem qKernelOp_def (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    qKernelOp a b γ hγ hab hb n =
      hilbertBasisL2Z.columnOperator (qKernelCols a b γ hγ hab hb n) := by rfl

/-- Action of `qKernelOp` on the basis vector `E_j`. -/
@[simp]
theorem qKernelOp_basisE (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n j : ℤ) :
    qKernelOp a b γ hγ hab hb n (basisE j) = qKernelCol a b γ hγ hab hb n j := by
  rw [qKernelOp_def, ← hilbertBasisL2Z_apply, hilbertBasisL2Z.columnOperator_apply_self,
    qKernelCols_apply]

/-- Matrix entries of `qKernelOp` in the standard basis `{E_l}` equal `qKernelEntry`. -/
theorem inner_basisE_qKernelOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n l j : ℤ) :
    ⟪basisE l, qKernelOp a b γ hγ hab hb n (basisE j)⟫_ℂ = (qKernelEntry a b γ n l j : ℂ) := by
  rw [qKernelOp_basisE, basisE_def, lp.inner_single_left]; simp

/-- Every `qKernelOp ... n` is a compact operator on `ℓ²(ℤ, ℂ)`. -/
theorem isCompactOperator_qKernelOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    IsCompactOperator (qKernelOp a b γ hγ hab hb n) := by
  rw [qKernelOp_def]; exact hilbertBasisL2Z.isCompactOperator_columnOperator _

/-- Every `qKernelOp ... n` has finite Hilbert–Schmidt energy. -/
theorem hilbertSchmidtEnergy_qKernelOp_ne_top (a b γ : ℝ) (hγ : a < γ) (hab : b < a)
    (hb : 0 < b) (n : ℤ) :
    (qKernelOp a b γ hγ hab hb n).hilbertSchmidtEnergy hilbertBasisL2Z ≠ ∞ := by
  rw [qKernelOp_def, hilbertBasisL2Z.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Exact Hilbert–Schmidt norm identity:
`‖qKernelOp ... n‖_HS ^ 2 = ∑' j : ℤ, ∑' l : ℤ, qKernelEntry a b γ n l j ^ 2`. -/
theorem hilbertSchmidtNorm_qKernelOp_sq (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n : ℤ) :
    (qKernelOp a b γ hγ hab hb n).hilbertSchmidtNorm ^ 2 =
      ∑' j : ℤ, ∑' l : ℤ, qKernelEntry a b γ n l j ^ 2 := by
  rw [qKernelOp_def, hilbertBasisL2Z.hilbertSchmidtNorm_columnOperator]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, qKernelCols_apply, norm_qKernelCol_sq] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (qKernelCols a b γ hγ hab hb n)

/-- Operator norm of `qKernelOp ... n` is bounded by its Hilbert–Schmidt norm. -/
theorem norm_qKernelOp_le_hilbertSchmidtNorm (a b γ : ℝ) (hγ : a < γ) (hab : b < a)
    (hb : 0 < b) (n : ℤ) :
    ‖qKernelOp a b γ hγ hab hb n‖ ≤ (qKernelOp a b γ hγ hab hb n).hilbertSchmidtNorm :=
  (qKernelOp a b γ hγ hab hb n).norm_le_hilbertSchmidtNorm hilbertBasisL2Z
    (hilbertSchmidtEnergy_qKernelOp_ne_top a b γ hγ hab hb n)

private theorem tendsto_hsNorm_of_sq {f : ℕ → L2Z →L[ℂ] L2Z}
    (hsq : Tendsto (fun n : ℕ ↦ (f n).hilbertSchmidtNorm ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (f n).hilbertSchmidtNorm) atTop (𝓝 0) :=
  Tendsto.congr (fun _ ↦ Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    (by simpa [Real.sqrt_zero] using hsq.sqrt)

/-- **`n → +∞` Hilbert–Schmidt decay** (`Theorem \ref{compact_inverse}`, repaired):
under `0 < b < a < γ` and `exp(-(a - b)/2) + 2 * exp(-(γ + a)/2) < 1`,
`‖Q_n‖_{HS} → 0` as `n → +∞`. -/
theorem tendsto_hilbertSchmidtNorm_qKernelOp_atTop {a b γ : ℝ}
    (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ (qKernelOp a b γ hγ hab hb (n : ℤ)).hilbertSchmidtNorm) atTop (𝓝 0) := by
  refine tendsto_hsNorm_of_sq ?_
  rw [show (fun n : ℕ ↦ (qKernelOp a b γ hγ hab hb (n : ℤ)).hilbertSchmidtNorm ^ 2) =
      fun n : ℕ ↦ ∑' p : ℤ × ℤ, qKernelPosEntry a b γ n p.1 p.2 ^ 2 from funext fun n ↦ by
    have hs := summable_qKernelPosEntry_sq (γ := γ) hab (by linarith) (by linarith) n
    simpa [hilbertSchmidtNorm_qKernelOp_sq, qKernelEntry_natCast] using
      (Summable.tsum_comm hs).trans hs.tsum_prod.symm]
  exact tendsto_tsum_qKernelPosEntry_sq hab (by linarith) (by linarith) hcond_pos

/-- **`n → -∞` Hilbert–Schmidt decay** (`Theorem \ref{compact_inverse}`, repaired):
under `0 < b < a < γ` and `exp(-(a - b)/2) + 2 * exp(-(γ - b)/2) < 1`,
`‖Q_{-n-1}‖_{HS} → 0` as `n → +∞`. -/
theorem tendsto_hilbertSchmidtNorm_qKernelOp_atBot {a b γ : ℝ}
    (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ (qKernelOp a b γ hγ hab hb (-(n : ℤ) - 1)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  refine tendsto_hsNorm_of_sq ?_
  rw [show (fun n : ℕ ↦ (qKernelOp a b γ hγ hab hb (-(n : ℤ) - 1)).hilbertSchmidtNorm ^ 2) =
      fun n : ℕ ↦ ∑' p : ℤ × ℤ, qKernelPosEntry (-b) (-a) γ n p.1 p.2 ^ 2
        from funext fun n ↦ by
    have hs : Summable fun p : ℤ × ℤ ↦ qKernelEntry a b γ (-(n : ℤ) - 1) p.2 p.1 ^ 2 :=
      (summable_qKernelEntry_sq (γ := γ) hab
        (by linarith) (by linarith) (-(n : ℤ) - 1)).prod_symm
    rw [hilbertSchmidtNorm_qKernelOp_sq, ← hs.tsum_prod,
      ← (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)).tsum_eq
        (fun p : ℤ × ℤ ↦ qKernelPosEntry (-b) (-a) γ n p.1 p.2 ^ 2)]
    exact tsum_congr fun p ↦ qKernelEntry_neg_sq a b γ n p.2 p.1]
  refine @tendsto_tsum_qKernelPosEntry_sq (-b) (-a) γ (by linarith) (by linarith)
    (by linarith) ?_
  simpa only [show -(-b - -a) / 2 = -(a - b) / 2 by ring,
    show -(γ + -b) / 2 = -(γ - b) / 2 by ring] using hcond_neg

private theorem tendsto_cofinite_of_atTop_and_neg {f : ℤ → ℝ}
    (htop : Tendsto (fun n : ℕ ↦ f (n : ℤ)) atTop (𝓝 0))
    (hbot : Tendsto (fun n : ℕ ↦ f (-(n : ℤ) - 1)) atTop (𝓝 0)) : Tendsto f cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds] at htop hbot ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htop ε hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hbot ε hε)
  refine eventually_cofinite.mpr
    ((Finset.Ico (-(N₂ : ℤ)) (N₁ : ℤ)).finite_toSet.subset fun k hk ↦ ?_)
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico] at hk ⊢; by_contra hnot
  rcases le_or_gt (0 : ℤ) k with hk0 | hk0
  · exact hk (Int.toNat_of_nonneg hk0 ▸ hN₁ k.toNat (by omega))
  · exact hk ((by omega : -((-k - 1).toNat : ℤ) - 1 = k) ▸ hN₂ (-k - 1).toNat (by omega))

/-- Combined `n → ±∞` Hilbert–Schmidt norm decay (`Tendsto ... cofinite (𝓝 0)`). -/
theorem tendsto_hilbertSchmidtNorm_qKernelOp_cofinite {a b γ : ℝ}
    (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    Tendsto (fun n : ℤ ↦ (qKernelOp a b γ hγ hab hb n).hilbertSchmidtNorm) cofinite (𝓝 0) :=
  tendsto_cofinite_of_atTop_and_neg
    (tendsto_hilbertSchmidtNorm_qKernelOp_atTop hγ hab hb hcond_pos)
    (tendsto_hilbertSchmidtNorm_qKernelOp_atBot hγ hab hb hcond_neg)

/-- Operator norm decay `‖Q_n‖ → 0` as `n → +∞`. -/
theorem tendsto_norm_qKernelOp_atTop {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ ‖qKernelOp a b γ hγ hab hb (n : ℤ)‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_hilbertSchmidtNorm_qKernelOp_atTop hγ hab hb hcond_pos) (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_qKernelOp_le_hilbertSchmidtNorm a b γ hγ hab hb (n : ℤ))

/-- Operator norm decay `‖Q_{-n-1}‖ → 0` as `n → +∞`. -/
theorem tendsto_norm_qKernelOp_atBot {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    Tendsto (fun n : ℕ ↦ ‖qKernelOp a b γ hγ hab hb (-(n : ℤ) - 1)‖) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_hilbertSchmidtNorm_qKernelOp_atBot hγ hab hb hcond_neg) (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_qKernelOp_le_hilbertSchmidtNorm a b γ hγ hab hb (-(n : ℤ) - 1))

/-- Combined `n → ±∞` operator norm decay (`Tendsto (fun n ↦ ‖Q_n‖) cofinite (𝓝 0)`), showing
that the block-diagonal operator `Q = ⊕_n Q_n` is the norm limit of finite direct sums of
compact operators. -/
theorem tendsto_norm_qKernelOp_cofinite {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    Tendsto (fun n : ℤ ↦ ‖qKernelOp a b γ hγ hab hb n‖) cofinite (𝓝 0) :=
  tendsto_cofinite_of_atTop_and_neg (tendsto_norm_qKernelOp_atTop hγ hab hb hcond_pos)
    (tendsto_norm_qKernelOp_atBot hγ hab hb hcond_neg)

/-- Uniform operator-norm bound `∃ C, ∀ n : ℤ, ‖qKernelOp ... n‖ ≤ C` under the convergence
hypotheses. -/
theorem exists_norm_qKernelOp_le {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (hcond_pos : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1)
    (hcond_neg : Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ - b) / 2) < 1) :
    ∃ C : ℝ, ∀ n : ℤ, ‖qKernelOp a b γ hγ hab hb n‖ ≤ C := by
  have hfin : {n : ℤ | ¬ dist ‖qKernelOp a b γ hγ hab hb n‖ 0 < 1}.Finite :=
    eventually_cofinite.mp ((Metric.tendsto_nhds.mp
      (tendsto_norm_qKernelOp_cofinite hγ hab hb hcond_pos hcond_neg)) 1 zero_lt_one)
  refine ⟨max 1 (∑ n ∈ hfin.toFinset, ‖qKernelOp a b γ hγ hab hb n‖), fun n ↦ ?_⟩
  by_cases hn : n ∈ hfin.toFinset
  · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hn).trans (le_max_right _ _)
  · exact (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
      not_not.mp fun hc ↦ hn (hfin.mem_toFinset.mpr hc) :
        ‖qKernelOp a b γ hγ hab hb n‖ < 1).le.trans (le_max_left _ _)

end KernelOperator

end Papers.arxiv_2301_08655
