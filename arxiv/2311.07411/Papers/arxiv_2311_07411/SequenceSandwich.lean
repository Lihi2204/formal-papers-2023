module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v1,
   https://arxiv.org/abs/2311.07411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.SpectralSchedule

/-!
# Bajovic Sequence Sandwich Bounds and Dual Vector Growth Estimates

This module formalizes Bajovic et al. (2023) Lemma 2 upper and lower sandwich bounds for linear
step products $\prod_{j=\ell}^k (1 - \alpha_j u + \alpha_j^2 v)$ and applies them to bound the
Step 0 dual vector norms $\|\zeta_n\|_2$ and $\eta_n \|\zeta_{n+1}\|_2$ from Jongeneel, Kuhn, and
Li, *A Large Deviations Perspective on Policy Gradient Algorithms* (`arXiv:2311.07411v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.seq_prod_upper_bound`,
  `Papers.arxiv_2311_07411.seq_prod_lower_bound`.
- `Papers.arxiv_2311_07411.norm_hessStepDualVec_le`,
  `Papers.arxiv_2311_07411.norm_hessStepDualVec_zero_le`,
  `Papers.arxiv_2311_07411.spgStepSize_mul_norm_hessStepDualVec_succ_le`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 Step 0
  (`\label{lem:cumulant:LMGF}`, lines 484–491) citing Bajovic et al. (2023) Lemma 2 (line 487).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Bajovic et al. (2023) Lemma 2 Sequence Sandwich Bounds -/

section BajovicSequenceBounds

private lemma sum_Icc_inv_add_ge_log {b : ℝ} (hb : 1 ≤ b) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    Real.log (((k : ℝ) + b + 1) / ((l : ℝ) + b)) ≤
      ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ := by
  induction k, hlk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hlb : 0 < (l : ℝ) + b := by positivity
    have h1 : (((l : ℝ) + b + 1) / ((l : ℝ) + b)) = 1 + ((l : ℝ) + b)⁻¹ := by
      field_simp [hlb.ne']
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  | succ k hlk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk)]
    have hk0 : 0 < (k : ℝ) + 1 + b := by positivity
    have hk1 : 0 < (k : ℝ) + b + 1 := by positivity
    have hlb : 0 < (l : ℝ) + b := by positivity
    have hstep : Real.log ((((k + 1 : ℕ) : ℝ) + b + 1) / ((k : ℝ) + b + 1)) ≤
        (((k + 1 : ℕ) : ℝ) + b)⁻¹ := by
      push_cast
      have heq : ((k : ℝ) + 1 + b + 1) / ((k : ℝ) + b + 1) = 1 + ((k : ℝ) + 1 + b)⁻¹ := by
        field_simp [hk0.ne']; ring
      rw [heq]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hsplit : Real.log ((((k + 1 : ℕ) : ℝ) + b + 1) / ((l : ℝ) + b)) =
        Real.log (((k : ℝ) + b + 1) / ((l : ℝ) + b)) +
          Real.log ((((k + 1 : ℕ) : ℝ) + b + 1) / ((k : ℝ) + b + 1)) := by
      rw [← Real.log_mul (div_pos hk1 hlb).ne' (div_pos (by push_cast; positivity) hk1).ne']
      congr 1; field_simp [hk1.ne', hlb.ne']
    rw [hsplit]
    exact add_le_add ih hstep

private lemma sum_Icc_inv_add_le_log {b : ℝ} (hb : 1 ≤ b) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ ≤
      Real.log (((k : ℝ) + b) / ((l : ℝ) + b - 1)) := by
  have hlb1 : 0 < (l : ℝ) + b - 1 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    linarith
  induction k, hlk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hlb : 0 < (l : ℝ) + b := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hlb1 hlb)
    rw [Real.log_div hlb1.ne' hlb.ne'] at hlog
    rw [Real.log_div hlb.ne' hlb1.ne']
    have heq : ((l : ℝ) + b - 1) / ((l : ℝ) + b) - 1 = -((l : ℝ) + b)⁻¹ := by
      field_simp [hlb.ne']; ring
    linarith
  | succ k hlk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk)]
    have hk0 : 0 < (k : ℝ) + b := by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
      have : (l : ℝ) ≤ k := Nat.cast_le.mpr hlk
      linarith
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) + b := by push_cast; linarith
    have hstep : (((k + 1 : ℕ) : ℝ) + b)⁻¹ ≤
        Real.log ((((k + 1 : ℕ) : ℝ) + b) / ((k : ℝ) + b)) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
      rw [Real.log_div hk0.ne' hk1.ne'] at hlog
      rw [Real.log_div hk1.ne' hk0.ne']
      have heq : ((k : ℝ) + b) / (((k + 1 : ℕ) : ℝ) + b) - 1 = -(((k + 1 : ℕ) : ℝ) + b)⁻¹ := by
        push_cast; field_simp [hk1.ne']; ring
      linarith
    have hsplit : Real.log ((((k + 1 : ℕ) : ℝ) + b) / ((l : ℝ) + b - 1)) =
        Real.log (((k : ℝ) + b) / ((l : ℝ) + b - 1)) +
          Real.log ((((k + 1 : ℕ) : ℝ) + b) / ((k : ℝ) + b)) := by
      rw [← Real.log_mul (div_pos hk0 hlb1).ne' (div_pos hk1 hk0).ne']
      congr 1; field_simp [hk0.ne', hlb1.ne']
    rw [hsplit]
    exact add_le_add ih hstep

private lemma sum_Icc_inv_add_sq_le {b : ℝ} (hb : 1 ≤ b) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ ≤
      ((l : ℝ) + b - 1)⁻¹ - ((k : ℝ) + b)⁻¹ := by
  have hlb1 : 0 < (l : ℝ) + b - 1 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    linarith
  induction k, hlk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hlb : 0 < (l : ℝ) + b := by positivity
    have heq : ((l : ℝ) + b - 1)⁻¹ - ((l : ℝ) + b)⁻¹ = (((l : ℝ) + b - 1) * ((l : ℝ) + b))⁻¹ := by
      field_simp [hlb1.ne', hlb.ne']; ring
    rw [heq]
    exact inv_anti₀ (mul_pos hlb1 hlb)
      (mul_le_mul_of_nonneg_right (by linarith) hlb.le |>.trans_eq (sq _).symm)
  | succ k hlk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk)]
    have hk0 : 0 < (k : ℝ) + b := by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
      have : (l : ℝ) ≤ k := Nat.cast_le.mpr hlk
      linarith
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) + b := by push_cast; linarith
    have hstep : ((((k + 1 : ℕ) : ℝ) + b) ^ 2)⁻¹ ≤
        ((k : ℝ) + b)⁻¹ - (((k + 1 : ℕ) : ℝ) + b)⁻¹ := by
      have heq : ((k : ℝ) + b)⁻¹ - (((k + 1 : ℕ) : ℝ) + b)⁻¹ =
          (((k : ℝ) + b) * (((k + 1 : ℕ) : ℝ) + b))⁻¹ := by
        push_cast; field_simp [hk0.ne', hk1.ne']; ring
      rw [heq]
      exact inv_anti₀ (mul_pos hk0 hk1)
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hk1.le |>.trans_eq (sq _).symm)
    linarith

private lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (-1 / (1 - t) + 1 + 2 * t) (Set.Icc 0 (1 / 2)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd : HasDerivAt φ (-1 / (1 - t) + 1 + 2 * t) t := by
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t :=
        ((hasDerivAt_id' t).const_sub 1).log h1t |>.congr_deriv (by ring)
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hlog.add (hasDerivAt_id' t)).add hpow
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn φ (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) (continuousOn_pow 2)
      exact (continuousOn_const.sub continuousOn_id).log fun t ht ↦ by
        simp only [Pi.sub_apply, id_eq]; linarith [ht.2]
    · have ht' := interior_subset ht
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      have heq : -1 / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [heq]
      exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) h1t.le
  have h0x := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx₀, hx₁⟩ hx₀
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0x
  have h1x : 0 < 1 - x := by linarith
  exact (Real.le_log_iff_exp_le h1x).mp (by dsimp [φ] at h0x; linarith)

/-- Bajovic et al. (2023) Lemma 2(i) upper bound on $\prod_{j=\ell}^k (1 - \alpha_j u +
\alpha_j^2 v)$ for $\alpha_j = a / (j + b)$ with $b \ge 1$. -/
theorem seq_prod_upper_bound {a b u v : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hnn : ∀ j ∈ Finset.Icc l k,
      0 ≤ 1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) :
    ∏ j ∈ Finset.Icc l k, (1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) ≤
      (((l : ℝ) + b) / ((k : ℝ) + b + 1)) ^ (a * u) *
        Real.exp (a ^ 2 * v / ((l : ℝ) + b - 1)) := by
  have hlb : 0 < (l : ℝ) + b := by positivity
  have hkb1 : 0 < (k : ℝ) + b + 1 := by positivity
  have hlb1 : 0 < (l : ℝ) + b - 1 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    linarith
  have hprod :
      ∏ j ∈ Finset.Icc l k, (1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) ≤
        ∏ j ∈ Finset.Icc l k,
          Real.exp (-(a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) := by
    refine Finset.prod_le_prod₀ hnn fun j _ ↦ ?_
    linarith [Real.add_one_le_exp (-(a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v)]
  rw [← Real.exp_sum] at hprod
  have hsum : ∑ j ∈ Finset.Icc l k,
      (-(a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) =
      -(a * u) * ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ +
        (a ^ 2 * v) * ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ := by
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [div_eq_mul_inv]; ring
    · rw [div_pow, div_eq_mul_inv]; ring
  have hsum1 := sum_Icc_inv_add_ge_log hb hl hlk
  have hsum2 : ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ ≤ ((l : ℝ) + b - 1)⁻¹ := by
    refine (sum_Icc_inv_add_sq_le hb hl hlk).trans ?_
    have : 0 ≤ ((k : ℝ) + b)⁻¹ := by positivity
    linarith
  have hexp_le : ∑ j ∈ Finset.Icc l k,
        (-(a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) ≤
      (a * u) * Real.log (((l : ℝ) + b) / ((k : ℝ) + b + 1)) +
        a ^ 2 * v / ((l : ℝ) + b - 1) := by
    rw [hsum]
    have hlog_inv : -Real.log (((k : ℝ) + b + 1) / ((l : ℝ) + b)) =
        Real.log (((l : ℝ) + b) / ((k : ℝ) + b + 1)) := by
      rw [Real.log_div hkb1.ne' hlb.ne', Real.log_div hlb.ne' hkb1.ne']; ring
    have hterm1 : -(a * u) * ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ ≤
        (a * u) * Real.log (((l : ℝ) + b) / ((k : ℝ) + b + 1)) := by
      rw [← hlog_inv, mul_neg, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hsum1 (mul_nonneg ha hu)
    have hterm2 : (a ^ 2 * v) * ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ ≤
        a ^ 2 * v / ((l : ℝ) + b - 1) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (sq_nonneg a) hv)
    linarith
  refine hprod.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq ?_)
  rw [Real.exp_add, mul_comm (a * u) _, ← Real.rpow_def_of_pos (div_pos hlb hkb1)]

/-- Bajovic et al. (2023) Lemma 2(ii) lower bound on $\prod_{j=\ell}^k (1 - \alpha_j u +
\alpha_j^2 v)$ for $\alpha_j = a / (j + b)$ with $b \ge 1$ and $2 a u \le \ell + b$. -/
theorem seq_prod_lower_bound {a b u v : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hstep : 2 * a * u ≤ (l : ℝ) + b) :
    (((l : ℝ) + b - 1) / ((k : ℝ) + b)) ^ (a * u) *
        Real.exp (-(a ^ 2 * u ^ 2 / ((l : ℝ) + b - 1))) ≤
      ∏ j ∈ Finset.Icc l k, (1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) := by
  have hlb1 : 0 < (l : ℝ) + b - 1 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    linarith
  have hkb : 0 < (k : ℝ) + b := by positivity
  have hfac : ∀ j ∈ Finset.Icc l k,
      Real.exp (-((a / ((j : ℝ) + b)) * u) - ((a / ((j : ℝ) + b)) * u) ^ 2) ≤
        1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v := fun j hj ↦ by
    have hlj : (l : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1
    have hjb : 0 < (j : ℝ) + b := by positivity
    have hx₀ : 0 ≤ (a / ((j : ℝ) + b)) * u := by positivity
    have hx₁ : (a / ((j : ℝ) + b)) * u ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hjb zero_lt_two]
      linarith
    have hsq_nn : 0 ≤ (a / ((j : ℝ) + b)) ^ 2 * v := by positivity
    linarith [exp_neg_sub_sq_le_one_sub hx₀ hx₁]
  have hprod :
      ∏ j ∈ Finset.Icc l k,
          Real.exp (-((a / ((j : ℝ) + b)) * u) - ((a / ((j : ℝ) + b)) * u) ^ 2) ≤
        ∏ j ∈ Finset.Icc l k, (1 - (a / ((j : ℝ) + b)) * u + (a / ((j : ℝ) + b)) ^ 2 * v) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac
  rw [← Real.exp_sum] at hprod
  have hsum : ∑ j ∈ Finset.Icc l k,
      (-((a / ((j : ℝ) + b)) * u) - ((a / ((j : ℝ) + b)) * u) ^ 2) =
      -(a * u) * ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ -
        (a ^ 2 * u ^ 2) * ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [div_eq_mul_inv]; ring
    · rw [mul_pow, div_pow, div_eq_mul_inv]; ring
  have hsum1 := sum_Icc_inv_add_le_log hb hl hlk
  have hsum2 : ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ ≤ ((l : ℝ) + b - 1)⁻¹ := by
    refine (sum_Icc_inv_add_sq_le hb hl hlk).trans ?_
    have : 0 ≤ ((k : ℝ) + b)⁻¹ := by positivity
    linarith
  have hexp_ge :
      (a * u) * Real.log (((l : ℝ) + b - 1) / ((k : ℝ) + b)) -
          a ^ 2 * u ^ 2 / ((l : ℝ) + b - 1) ≤
        ∑ j ∈ Finset.Icc l k,
          (-((a / ((j : ℝ) + b)) * u) - ((a / ((j : ℝ) + b)) * u) ^ 2) := by
    rw [hsum]
    have hlog_inv : -Real.log (((k : ℝ) + b) / ((l : ℝ) + b - 1)) =
        Real.log (((l : ℝ) + b - 1) / ((k : ℝ) + b)) := by
      rw [Real.log_div hkb.ne' hlb1.ne', Real.log_div hlb1.ne' hkb.ne']; ring
    have hterm1 : (a * u) * Real.log (((l : ℝ) + b - 1) / ((k : ℝ) + b)) ≤
        -(a * u) * ∑ j ∈ Finset.Icc l k, ((j : ℝ) + b)⁻¹ := by
      rw [← hlog_inv, mul_neg, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hsum1 (mul_nonneg ha hu)
    have hterm2 : (a ^ 2 * u ^ 2) * ∑ j ∈ Finset.Icc l k, (((j : ℝ) + b) ^ 2)⁻¹ ≤
        a ^ 2 * u ^ 2 / ((l : ℝ) + b - 1) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (sq_nonneg a) (sq_nonneg u))
    linarith
  refine le_trans (le_of_eq ?_) ((Real.exp_le_exp.mpr hexp_ge).trans hprod)
  rw [Real.rpow_def_of_pos (div_pos hlb1 hkb), ← Real.exp_add]
  congr 1; ring

/-! ### 2. Step 0 Dual Vector Norm Growth Bounds -/

section DualVecNormBounds
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

private lemma spgStepSize_eq_div_succ (η t₀ : ℝ) (k : ℕ) :
    spgStepSize η t₀ k = η / (((k + 1 : ℕ) : ℝ) + (t₀ + 1)) := by
  rw [spgStepSize_apply]; push_cast; ring

private lemma prod_Ico_spgStepSize_eq_Icc (η t₀ u : ℝ) (n t : ℕ) :
    ∏ k ∈ Finset.Ico n t, (1 - spgStepSize η t₀ k * u) =
      ∏ j ∈ Finset.Icc (n + 1) t, (1 - (η / ((j : ℝ) + (t₀ + 1))) * u) := by
  simp_rw [spgStepSize_eq_div_succ]
  have h1 : ∏ x ∈ Finset.Ico n t, (1 - η / ((↑(x + 1) : ℝ) + (t₀ + 1)) * u) =
      ∏ x ∈ Finset.Ico (n + 1) (t + 1), (1 - η / ((x : ℝ) + (t₀ + 1)) * u) :=
    Finset.prod_Ico_add' (fun j : ℕ ↦ 1 - (η / ((j : ℝ) + (t₀ + 1))) * u) n t 1
  rw [h1, Finset.Ico_add_one_right_eq_Icc]

private lemma spgStepSize_antitone {η t₀ : ℝ} (hη : 0 ≤ η) (ht₀ : 0 ≤ t₀)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    spgStepSize η t₀ k₂ ≤ spgStepSize η t₀ k₁ := by
  rw [spgStepSize_apply, spgStepSize_apply]
  exact div_le_div_of_nonneg_left hη (by positivity) (by gcongr)

private lemma one_sub_spgStepSize_mul_eigen_nonneg {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (k : ℕ) (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    0 ≤ 1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  have hspg_le : spgStepSize η t₀ k ≤ (L₁ : ℝ)⁻¹ :=
    (spgStepSize_antitone hη.le ht₀ (Nat.zero_le k)).trans hη₀
  have heig_nn : 0 ≤ rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i :=
    rowCenterHessianEigenvalues_nonneg P c hγ₀ hγ₁ hτ ρ i
  have heig_le : rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ L₁ :=
    rowCenterHessianEigenvalues_le_lipschitz P c hγ₀ hγ₁ hτ ρ hL i
  have hmul : spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ 1 :=
    (mul_le_mul hspg_le heig_le heig_nn (inv_nonneg.mpr hL₁.le)).trans_eq
      (inv_mul_cancel₀ hL₁.ne')
  linarith

/-- Step 0 growth bound $\|\zeta_n\|_2 \le (n + 1 + t_0 + 1) \|P_0 \lambda\|_2$
(`mainVDec9.tex` line 490, shifted to 0-indexed $n$). -/
theorem norm_hessStepDualVec_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (t n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam‖ ≤
      ((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
  by_cases hnt : n < t
  · have hsq : ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam‖ ^ 2 ≤
        (((n : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖) ^ 2 := by
      rw [norm_sq_hessStepDualVec_eq P c hγ₀ hγ₁ hτ ρ η t₀ hnt.le lam, mul_pow,
        norm_sq_rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hfac_nn : 0 ≤ ∏ k ∈ Finset.Ico n t,
          (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) :=
        Finset.prod_nonneg fun k _ ↦
          one_sub_spgStepSize_mul_eigen_nonneg P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ k i
      have hup : ∏ k ∈ Finset.Ico n t,
            (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ≤
          (((n + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1) := by
        rw [prod_Ico_spgStepSize_eq_Icc]
        have hb : 1 ≤ t₀ + 1 := by linarith
        have hnn : ∀ j ∈ Finset.Icc (n + 1) t,
            0 ≤ 1 - (η / ((j : ℝ) + (t₀ + 1))) *
                rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i +
              (η / ((j : ℝ) + (t₀ + 1))) ^ 2 * 0 := fun j hj ↦ by
          rw [mul_zero, add_zero]
          have hjk : 1 ≤ j := (Nat.succ_pos n).trans_le (Finset.mem_Icc.mp hj).1
          have h := one_sub_spgStepSize_mul_eigen_nonneg P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀
            (j - 1) i
          rwa [spgStepSize_eq_div_succ, Nat.sub_add_cancel hjk] at h
        have hba := seq_prod_upper_bound hη.le hb
          (rowCenterHessianEigenvalues_nonneg P c hγ₀ hγ₁ hτ ρ i) le_rfl (Nat.succ_pos n) hnt hnn
        simp only [mul_zero, zero_div, Real.exp_zero, mul_one, add_zero] at hba
        have hr₀ : 0 ≤ (((n + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1) := by positivity
        have hr₁ : (((n + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : ((n + 1 : ℕ) : ℝ) ≤ t := Nat.cast_le.mpr hnt
          linarith
        exact hba.trans (Real.rpow_le_self_of_le_one hr₀ hr₁ (hη_eig i))
      have hmul_nn : 0 ≤ (t : ℝ) * ∏ k ∈ Finset.Ico n t,
          (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) :=
        mul_nonneg (Nat.cast_nonneg t) hfac_nn
      have hmul_le : (t : ℝ) * ∏ k ∈ Finset.Ico n t,
            (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ≤
          (n : ℝ) + 1 + t₀ + 1 := by
        have h1 : (t : ℝ) * ((((n + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1)) ≤
            (n : ℝ) + 1 + t₀ + 1 := by
          have heq : (((n + 1 : ℕ) : ℝ) + (t₀ + 1)) = (n : ℝ) + 1 + t₀ + 1 := by push_cast; ring
          rw [heq, mul_div_assoc', div_le_iff₀ (by positivity)]
          have htn : (t : ℝ) ≤ (t : ℝ) + (t₀ + 1) + 1 := by linarith
          rw [mul_comm (t : ℝ)]
          exact mul_le_mul_of_nonneg_left htn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 + t₀ + 1)
        exact (mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg t)).trans h1
      exact pow_le_pow_left₀ hmul_nn hmul_le 2
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact hsq
  · rcases eq_or_lt_of_le (not_lt.mp hnt) with rfl | hgt
    · rw [hessStepDualVec_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · rw [hessStepDualVec_of_gt P c hγ₀ hγ₁ hτ ρ η t₀ hgt, norm_zero]
      positivity

theorem norm_hessStepDualVec_zero_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (t : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t 0 lam‖ ≤
      (t₀ + 2) * ‖rowCenterLogits lam‖ := by
  have h := norm_hessStepDualVec_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hη_eig t 0 lam
  simpa using h.trans_eq (by ring)

theorem spgStepSize_mul_norm_hessStepDualVec_succ_le {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    {t n : ℕ} (_hnt : n < t) (lam : EuclideanSpace ℝ (S × A)) :
    spgStepSize η t₀ n * ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam‖ ≤
      2 * η * ‖rowCenterLogits lam‖ := by
  have hbound := norm_hessStepDualVec_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hη_eig t (n + 1) lam
  have hspg_nn : 0 ≤ spgStepSize η t₀ n := (spgStepSize_pos hη ht₀ n).le
  have h1 := mul_le_mul_of_nonneg_left hbound hspg_nn
  have hden : 0 < (n : ℝ) + 1 + t₀ + 1 := by positivity
  have hratio : spgStepSize η t₀ n * (((n + 1 : ℕ) : ℝ) + 1 + t₀ + 1) ≤ 2 * η := by
    rw [spgStepSize_apply, div_mul_eq_mul_div, div_le_iff₀ hden]
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc spgStepSize η t₀ n * ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam‖
      ≤ spgStepSize η t₀ n * (((n + 1 : ℕ) : ℝ) + 1 + t₀ + 1) * ‖rowCenterLogits lam‖ := by
        simpa [mul_assoc] using h1
    _ ≤ (2 * η) * ‖rowCenterLogits lam‖ :=
        mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    _ = 2 * η * ‖rowCenterLogits lam‖ := by ring

end DualVecNormBounds
end BajovicSequenceBounds

end Papers.arxiv_2311_07411

end
end
