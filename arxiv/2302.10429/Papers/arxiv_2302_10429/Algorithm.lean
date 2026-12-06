module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v1), https://arxiv.org/abs/2302.10429v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# FedSpeed Algorithm, Prox-Decay Weights, and Auxiliary Sequence Identities

Formalization of the FedSpeed federated optimization algorithm, exponential prox-decay weights,
deterministic standing assumptions, local offset and prox-correction recurrences, virtual local
observations, and momentum-eliminated auxiliary sequence identities from `arXiv:2302.10429v1`
(`text/methodology.tex`, `text/convergence_analysis.tex`, and `text/appendix.tex`).

## Main declarations
* `IsSmoothClientFamily`, `HasBoundedHeterogeneity`: smoothness and bounded inter-client gradient
  heterogeneity for `TauCeti.finiteSumObj` on `EuclideanSpace ℝ (Fin d)`.
* `proxWeight`, `proxWeightSum`, `proxWeightSum_eq`, `one_sub_proxWeightSum_le_exp_neg_one`,
  `half_lt_proxWeightSum`, `sum_proxWeight_div_sq_le`: prox-decay weights `γ_k` and `γ` bounds.
* `quasiGrad`, `localLoop`, `fedSpeedPartialRound`, `fedSpeedPartialRun`, `fedSpeedGlobal`,
  `fedSpeedProxControl`, `fedSpeedLocal`, `fedSpeedExtraPoint`, `fedSpeedAmended`, `oracleGrad1`,
  `oracleGrad2`: partial-participation, full-participation, and oracle-closed FedSpeed dynamics.
* `localLoop_sub_init_eq`, `fedSpeedLocal_offset_normalized_eq`,
  `fedSpeedProxControl_succ_normalized_eq`, `fedSpeedPartialRun_offset_eq`,
  `fedSpeedPartialRun_offset_normalized_eq`, `fedSpeedPartialRun_proxControl_succ_eq_of_mem`,
  `fedSpeedPartialRun_proxControl_succ_normalized_eq_of_mem`,
  `fedSpeedPartialRun_proxControl_succ_of_notMem`, `uSeq`, `uSeq_succ_eq`, `uVirtual`, `zSeq`,
  `zSeq_succ_eq`, `fedSpeedGlobal_sub_zSeq_eq`, `fedSpeedPartialRound_univ_fixedPoint`: local
  offset, `ĝ_i^t` momentum (full and partial participation), auxiliary sequences `u^t`,
  `u_{i,k}^t`, `z^t`, and zero-drift point.

## Source correspondence
* Eq. (1) (`text/methodology.tex:8`), Assumption 4.3 (`text/convergence_analysis.tex:12-14`):
  `TauCeti.finiteSumObj`, `IsSmoothClientFamily`, `HasBoundedHeterogeneity`.
* Algorithm 1 (`text/methodology.tex:18-47`): `quasiGrad`, `localLoop`, `fedSpeedPartialRound`,
  `fedSpeedPartialRun`, `fedSpeedGlobal`, `fedSpeedProxControl`, `fedSpeedLocal`,
  `fedSpeedExtraPoint`, `fedSpeedAmended`, `oracleGrad1`, `oracleGrad2`.
* Eq. (2) (`text/methodology.tex:55`), Eq. (3) (`text/methodology.tex:61`), Lemma C.1–C.2:
  `proxWeight`, `proxWeightSum`, `proxWeightSum_eq`, `localLoop_sub_init_eq`,
  `fedSpeedLocal_offset_eq`, `fedSpeedLocal_offset_normalized_eq`, `fedSpeedProxControl_succ_eq`,
  `fedSpeedProxControl_succ_normalized_eq`, `fedSpeedPartialRun_offset_eq`,
  `fedSpeedPartialRun_offset_normalized_eq`, `fedSpeedPartialRun_proxControl_succ_eq_of_mem`,
  `fedSpeedPartialRun_proxControl_succ_normalized_eq_of_mem`,
  `fedSpeedPartialRun_proxControl_succ_of_notMem`.
* Eq. (4) (`text/convergence_analysis.tex:20`), Eq. (5) (`text/convergence_analysis.tex:24`),
  Lemma C.3: `uSeq`, `uSeq_succ_eq`, `uVirtual`,
  `fedSpeedProxControl_succ_eq_neg_inv_smul_uVirtual_sub`, `zSeq`, `zSeq_succ_eq`,
  `fedSpeedGlobal_sub_zSeq_eq`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2302_10429

open scoped RealInnerProductSpace

/-! ### Finite-sum global objective and deterministic standing assumptions -/

section Objective
variable {d m : ℕ} {L σ_g : ℝ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform clientwise `L`-smoothness across all `m` client objectives. -/
@[expose] def IsSmoothClientFamily (L : ℝ) (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (F_loc i) (gradient (F_loc i))
theorem isSmoothClientFamily_def (L : ℝ) (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothClientFamily L F_loc =
      (0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (F_loc i) (gradient (F_loc i))) := rfl
@[simp, grind =] theorem isSmoothClientFamily_iff : IsSmoothClientFamily L F_loc ↔
    0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (F_loc i) (gradient (F_loc i)) := Iff.rfl
/-- Nonnegativity of `L` under `IsSmoothClientFamily`. -/
theorem IsSmoothClientFamily.nonneg (h : IsSmoothClientFamily L F_loc) : 0 ≤ L := h.1
/-- `L`-smoothness of client `i` under `IsSmoothClientFamily`. -/
theorem IsSmoothClientFamily.client (h : IsSmoothClientFamily L F_loc) (i : Fin m) :
    TauCeti.HasLipschitzGrad L (F_loc i) (gradient (F_loc i)) := h.2 i
/-- Induced `L`-smoothness of the global average objective `TauCeti.finiteSumObj F_loc`. -/
theorem IsSmoothClientFamily.hasLipschitzGrad_finiteSumObj (h : IsSmoothClientFamily L F_loc) :
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj F_loc)
      (gradient (TauCeti.finiteSumObj F_loc)) :=
  PaperLib.Optimization.hasLipschitzGrad_avg h.1 h.2
/-- Global gradient equals the uniform average of client gradients under `IsSmoothClientFamily`. -/
theorem IsSmoothClientFamily.gradient_finiteSumObj (h : IsSmoothClientFamily L F_loc)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (TauCeti.finiteSumObj F_loc) x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (F_loc i) x :=
  PaperLib.Optimization.gradient_avg F_loc fun i ↦
    PaperLib.Optimization.HasLipschitzGrad.differentiable (h.2 i) x

/-- Bounded inter-client gradient heterogeneity `m⁻¹ ∑_i ‖∇F_i(x) - ∇F(x)‖^2 ≤ σ_g^2`. -/
@[expose] def HasBoundedHeterogeneity (σ_g : ℝ)
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d), (m : ℝ)⁻¹ *
    ∑ i : Fin m, ‖gradient (F_loc i) x - gradient (TauCeti.finiteSumObj F_loc) x‖ ^ 2 ≤ σ_g ^ 2
theorem hasBoundedHeterogeneity_def (σ_g : ℝ) (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedHeterogeneity σ_g F_loc = (0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d), (m : ℝ)⁻¹ *
      ∑ i : Fin m,
        ‖gradient (F_loc i) x - gradient (TauCeti.finiteSumObj F_loc) x‖ ^ 2 ≤ σ_g ^ 2) := rfl
@[simp, grind =] theorem hasBoundedHeterogeneity_iff : HasBoundedHeterogeneity σ_g F_loc ↔
    0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d), (m : ℝ)⁻¹ *
      ∑ i : Fin m,
        ‖gradient (F_loc i) x - gradient (TauCeti.finiteSumObj F_loc) x‖ ^ 2 ≤ σ_g ^ 2 := Iff.rfl
/-- Nonnegativity of `σ_g` under `HasBoundedHeterogeneity`. -/
theorem HasBoundedHeterogeneity.nonneg (h : HasBoundedHeterogeneity σ_g F_loc) : 0 ≤ σ_g := h.1
/-- Mean-squared client gradient deviation bound at `x` under `HasBoundedHeterogeneity`. -/
theorem HasBoundedHeterogeneity.bound (h : HasBoundedHeterogeneity σ_g F_loc)
    (x : EuclideanSpace ℝ (Fin d)) : (m : ℝ)⁻¹ *
      ∑ i : Fin m,
        ‖gradient (F_loc i) x - gradient (TauCeti.finiteSumObj F_loc) x‖ ^ 2 ≤ σ_g ^ 2 := h.2 x

/-- Pointwise deviation `‖∇F_i(x) - ∇F(x)‖ ≤ σ_g` implies `HasBoundedHeterogeneity σ_g F_loc`. -/
theorem hasBoundedHeterogeneity_of_pointwise (hσ : 0 ≤ σ_g)
    (hpw : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
      ‖gradient (F_loc i) x - gradient (TauCeti.finiteSumObj F_loc) x‖ ≤ σ_g) :
    HasBoundedHeterogeneity σ_g F_loc := by
  refine ⟨hσ, fun x ↦ ?_⟩; rcases eq_or_ne m 0 with rfl | hm
  · simp [sq_nonneg σ_g]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hpw i x) 2) (inv_nonneg.2 hm_pos.le)).trans_eq ?_
    simp [inv_mul_cancel_left₀ hm_pos.ne']
end Objective

/-! ### Exponential prox-decay weights `γ_k` and total weight `γ` -/

/-- Local step weight `γ_k = (η_l / λ) (1 - η_l / λ)^{K - 1 - k}` in a `K`-step local stage. -/
@[expose] noncomputable def proxWeight (η_l lam : ℝ) (K k : ℕ) : ℝ :=
  (η_l / lam) * (1 - η_l / lam) ^ (K - 1 - k)
theorem proxWeight_def (η_l lam : ℝ) (K k : ℕ) :
    proxWeight η_l lam K k = (η_l / lam) * (1 - η_l / lam) ^ (K - 1 - k) := rfl
@[simp, grind =] theorem proxWeight_succ_self (η_l lam : ℝ) (K : ℕ) :
    proxWeight η_l lam (K + 1) K = η_l / lam := by simp [proxWeight]
private lemma proxWeight_succ_of_lt {K k : ℕ} (hk : k < K) (η_l lam : ℝ) :
    proxWeight η_l lam (K + 1) k = (1 - η_l / lam) * proxWeight η_l lam K k := by
  have hexp : K - k = K - 1 - k + 1 := by omega
  simp only [proxWeight, Nat.add_sub_cancel, hexp, pow_succ]; ring

/-- Total prox-decay weight `γ = ∑_{k=0}^{K-1} γ_k` across `K` local steps. -/
@[expose] noncomputable def proxWeightSum (η_l lam : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, proxWeight η_l lam K k
theorem proxWeightSum_def (η_l lam : ℝ) (K : ℕ) :
    proxWeightSum η_l lam K = ∑ k ∈ Finset.range K, proxWeight η_l lam K k := rfl
@[simp, grind =] theorem proxWeightSum_zero (η_l lam : ℝ) : proxWeightSum η_l lam 0 = 0 := by
  simp [proxWeightSum]
/-- Telescoping closed form `∑_{k=0}^{K-1} γ_k = 1 - (1 - η_l / λ)^K` for all `η_l`, `lam`, `K`. -/
theorem proxWeightSum_eq (η_l lam : ℝ) (K : ℕ) :
    proxWeightSum η_l lam K = 1 - (1 - η_l / lam) ^ K := by
  induction K with
  | zero => simp [proxWeightSum]
  | succ K ih =>
    rw [proxWeightSum_def, Finset.sum_range_succ, proxWeight_succ_self]
    have hcongr : ∑ k ∈ Finset.range K, proxWeight η_l lam (K + 1) k =
        (1 - η_l / lam) * proxWeightSum η_l lam K := by
      rw [proxWeightSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ proxWeight_succ_of_lt (Finset.mem_range.1 hk) η_l lam
    rw [hcongr, ih, pow_succ]; ring

section WeightBounds
variable {η_l lam : ℝ} {K : ℕ}

/-- Nonnegativity of `proxWeight` when `0 ≤ η_l ≤ lam` and `0 < lam`. -/
theorem proxWeight_nonneg (hη : 0 ≤ η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (K k : ℕ) :
    0 ≤ proxWeight η_l lam K k :=
  mul_nonneg (div_nonneg hη hlam.le) (pow_nonneg (sub_nonneg.2 ((div_le_one hlam).2 hle)) _)
/-- Strict positivity of `proxWeightSum` when `0 < η_l ≤ lam` and `0 < K`. -/
theorem proxWeightSum_pos (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K) :
    0 < proxWeightSum η_l lam K := by
  rw [proxWeightSum_eq, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.2 ((div_le_one hlam).2 hle)) (by linarith [div_pos hη hlam]) hK.ne'
/-- Upper bound `proxWeightSum η_l lam K ≤ 1` whenever `0 < lam` and `η_l ≤ lam`. -/
theorem proxWeightSum_le_one (hlam : 0 < lam) (hle : η_l ≤ lam) (K : ℕ) :
    proxWeightSum η_l lam K ≤ 1 := by
  rw [proxWeightSum_eq]; linarith [pow_nonneg (sub_nonneg.2 ((div_le_one hlam).2 hle)) K]
/-- Normalization identity `∑_{k=0}^{K-1} (γ_k / γ) = 1` whenever `γ ≠ 0`. -/
theorem sum_proxWeight_div_eq_one (hγ : proxWeightSum η_l lam K ≠ 0) :
    ∑ k ∈ Finset.range K, proxWeight η_l lam K k / proxWeightSum η_l lam K = 1 := by
  rw [← Finset.sum_div, ← proxWeightSum_def, div_self hγ]

/-- Exponential decay bound `1 - γ ≤ exp(-1)` when `0 < η_l ≤ lam` and `lam / η_l ≤ K`. -/
theorem one_sub_proxWeightSum_le_exp_neg_one (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) : 1 - proxWeightSum η_l lam K ≤ Real.exp (-1) := by
  rw [proxWeightSum_eq, sub_sub_cancel]
  have hpow : (1 - η_l / lam) ^ K ≤ Real.exp ((K : ℝ) * -(η_l / lam)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hlam).2 hle))
      (by linarith [Real.add_one_le_exp (-(η_l / lam))]) K
  have hmul := mul_le_mul_of_nonneg_right hK (div_pos hη hlam).le
  have hcancel : lam / η_l * (η_l / lam) = 1 := by field_simp [hη.ne', hlam.ne']
  exact hpow.trans (Real.exp_le_exp.2 (by linarith))

private lemma exp_neg_one_lt_two_fifths : Real.exp (-1) < 2 / 5 := by
  rw [Real.exp_neg]
  have hgt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 2) hgt
  norm_num at hinv ⊢; exact hinv

/-- Lower bound `1 / 2 < γ` when `0 < η_l ≤ lam` and `lam / η_l ≤ K`. -/
theorem half_lt_proxWeightSum (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) : (1 / 2 : ℝ) < proxWeightSum η_l lam K := by
  linarith [one_sub_proxWeightSum_le_exp_neg_one hη hlam hle hK, exp_neg_one_lt_two_fifths]
/-- Contraction bound `2 (1 - γ)^2 ≤ 1 / 2` when `0 < η_l ≤ lam` and `lam / η_l ≤ K`. -/
theorem two_mul_one_sub_proxWeightSum_sq_le_half (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) : 2 * (1 - proxWeightSum η_l lam K) ^ 2 ≤ 1 / 2 := by
  have hnn : 0 ≤ 1 - proxWeightSum η_l lam K := sub_nonneg.2 (proxWeightSum_le_one hlam hle K)
  have hub : 1 - proxWeightSum η_l lam K ≤ 2 / 5 :=
    (one_sub_proxWeightSum_le_exp_neg_one hη hlam hle hK).trans exp_neg_one_lt_two_fifths.le
  linarith [pow_le_pow_left₀ hnn hub 2]
/-- Reciprocal bound `γ⁻¹ < 2` when `0 < η_l ≤ lam` and `lam / η_l ≤ K`. -/
theorem inv_proxWeightSum_lt_two (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) : (proxWeightSum η_l lam K)⁻¹ < 2 := by
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (half_lt_proxWeightSum hη hlam hle hK)
  norm_num at hinv; exact hinv
/-- Tracking-factor bound `((1 - 2 γ) / γ)^2 ≤ 1` when `0 < η_l ≤ lam` and `lam / η_l ≤ K`. -/
theorem one_sub_two_mul_proxWeightSum_div_sq_le_one (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) :
    ((1 - 2 * proxWeightSum η_l lam K) / proxWeightSum η_l lam K) ^ 2 ≤ 1 := by
  have hhalf := half_lt_proxWeightSum hη hlam hle hK
  have hle1 := proxWeightSum_le_one hlam hle K
  have hγ_pos : 0 < proxWeightSum η_l lam K := by linarith
  rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos, abs_le]
  constructor <;> linarith

/-- Quadratic sum bound `∑_{k=0}^{K-1} γ_k^2 ≤ η_l / lam` when `0 ≤ η_l ≤ lam` and `0 < lam`. -/
theorem sum_proxWeight_sq_le (hη : 0 ≤ η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (K : ℕ) :
    ∑ k ∈ Finset.range K, (proxWeight η_l lam K k) ^ 2 ≤ η_l / lam := by
  set r := η_l / lam
  have hr0 : 0 ≤ r := div_nonneg hη hlam.le
  have hr1 : 0 ≤ 1 - r := sub_nonneg.2 ((div_le_one hlam).2 hle)
  induction K with
  | zero => simp [hr0]
  | succ K ih =>
    rw [Finset.sum_range_succ, proxWeight_succ_self]
    have hcongr : ∑ k ∈ Finset.range K, (proxWeight η_l lam (K + 1) k) ^ 2 =
        (1 - r) ^ 2 * ∑ k ∈ Finset.range K, (proxWeight η_l lam K k) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [proxWeight_succ_of_lt (Finset.mem_range.1 hk) η_l lam]; ring
    rw [hcongr]
    nlinarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - r)), mul_nonneg (sq_nonneg r) hr1]

/-- Normalized quadratic weight bound `∑ (γ_k / γ)^2 ≤ 4 (η_l / lam)` for `lam / η_l ≤ K`. -/
theorem sum_proxWeight_div_sq_le (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) :
    ∑ k ∈ Finset.range K, (proxWeight η_l lam K k / proxWeightSum η_l lam K) ^ 2 ≤
      4 * (η_l / lam) := by
  set γ := proxWeightSum η_l lam K
  have hγ_pos : 0 < γ := by linarith [half_lt_proxWeightSum hη hlam hle hK]
  have hinv_sq : (γ⁻¹) ^ 2 ≤ 4 := by
    linarith [pow_le_pow_left₀ (inv_nonneg.2 hγ_pos.le)
      (inv_proxWeightSum_lt_two hη hlam hle hK).le 2]
  have hfac : ∑ k ∈ Finset.range K, (proxWeight η_l lam K k / γ) ^ 2 =
      (γ⁻¹) ^ 2 * ∑ k ∈ Finset.range K, (proxWeight η_l lam K k) ^ 2 := by
    simp_rw [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, mul_comm _ (γ⁻¹ ^ 2)]
  rw [hfac]
  exact mul_le_mul hinv_sq (sum_proxWeight_sq_le hη.le hlam hle K)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
end WeightBounds

/-! ### Partial-participation, full-participation, and oracle-closed FedSpeed dynamics -/

section Dynamics
variable {d m : ℕ}

section QuasiGrad
variable (α : ℝ) (g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
/-- Perturbed local quasi-gradient `g̃_{i,k}^t = (1 - α) g_{i,k,1}^t + α g_{i,k,2}^t`. -/
@[expose] noncomputable def quasiGrad (t : ℕ) (i : Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 - α) • g1 t i k + α • g2 t i k
theorem quasiGrad_def (t : ℕ) (i : Fin m) (k : ℕ) :
    quasiGrad α g1 g2 t i k = (1 - α) • g1 t i k + α • g2 t i k := rfl
@[simp, grind =] theorem quasiGrad_apply (t : ℕ) (i : Fin m) (k : ℕ) :
    quasiGrad α g1 g2 t i k = (1 - α) • g1 t i k + α • g2 t i k := rfl
/-- Perturbation-difference form `g̃_{i,k}^t = g_{i,k,1}^t + α (g_{i,k,2}^t - g_{i,k,1}^t)`. -/
theorem quasiGrad_eq_add_smul_sub (t : ℕ) (i : Fin m) (k : ℕ) :
    quasiGrad α g1 g2 t i k = g1 t i k + α • (g2 t i k - g1 t i k) := by
  rw [quasiGrad_def, sub_smul, one_smul, smul_sub]; abel
end QuasiGrad

section LocalLoop
variable (η_l lam : ℝ) (x_init g_hat : EuclideanSpace ℝ (Fin d))
/-- Single-round local prox-corrected gradient loop initialized at `x_init`. -/
@[expose] noncomputable def localLoop (g_tilde : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x_init
  | k + 1 =>
      let x_k := localLoop g_tilde k
      x_k - η_l • (g_tilde k - g_hat + lam⁻¹ • (x_k - x_init))
@[simp, grind =] theorem localLoop_zero (g_tilde : ℕ → EuclideanSpace ℝ (Fin d)) :
    localLoop η_l lam x_init g_hat g_tilde 0 = x_init := rfl
@[simp, grind =] theorem localLoop_succ (g_tilde : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    localLoop η_l lam x_init g_hat g_tilde (k + 1) = localLoop η_l lam x_init g_hat g_tilde k -
      η_l • (g_tilde k - g_hat + lam⁻¹ • (localLoop η_l lam x_init g_hat g_tilde k - x_init)) := rfl
/-- One-step affine contraction for the local offset `x_{k+1} - x_init` in `localLoop`. -/
theorem localLoop_sub_init_succ (g_tilde : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    localLoop η_l lam x_init g_hat g_tilde (k + 1) - x_init =
      (1 - η_l / lam) • (localLoop η_l lam x_init g_hat g_tilde k - x_init) -
        η_l • (g_tilde k - g_hat) := by
  rw [localLoop_succ, smul_add, smul_smul, ← div_eq_mul_inv, sub_smul, one_smul]; abel
/-- Closed-form local offset `x_k - x_init = -η_l ∑_{j < k} (1 - η_l / λ)^{k-1-j} (g̃_j - ĝ)`. -/
theorem localLoop_sub_init_eq (g_tilde : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    localLoop η_l lam x_init g_hat g_tilde k - x_init =
      -η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g_tilde j - g_hat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [localLoop_sub_init_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_smul, smul_comm (1 - η_l / lam) (-η_l), Finset.smul_sum]
    have hsum : ∑ j ∈ Finset.range k,
        (1 - η_l / lam) • ((1 - η_l / lam) ^ (k - 1 - j) • (g_tilde j - g_hat)) =
        ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - j) • (g_tilde j - g_hat) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hexp : k - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
        rw [hexp, pow_succ', smul_smul]
    rw [hsum, neg_smul, neg_smul, smul_add]; abel
/-- Whenever `g_tilde k = g_hat` for all `k`, `localLoop` stays identically at `x_init`. -/
theorem localLoop_eq_init_of_eq {g_tilde : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ k : ℕ, g_tilde k = g_hat) (k : ℕ) :
    localLoop η_l lam x_init g_hat g_tilde k = x_init := by
  induction k with | zero => rfl | succ k ih => simp [localLoop_succ, ih, hg k]
end LocalLoop

section PartialRound
variable (η_l lam : ℝ) (K : ℕ) (S : Finset (Fin m))
  (g_tilde_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
  (xh : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)))
/-- One communication round of partial-participation FedSpeed on active client subset `S`. -/
@[expose] noncomputable def fedSpeedPartialRound :
    EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
  let x_end := fun i ↦ localLoop η_l lam xh.1 (xh.2 i) (g_tilde_t i) K
  let g_next := fun i ↦ if i ∈ S then xh.2 i - lam⁻¹ • (x_end i - xh.1) else xh.2 i
  ((S.card : ℝ)⁻¹ • ∑ i ∈ S, (x_end i - lam • g_next i), g_next)
theorem fedSpeedPartialRound_def : fedSpeedPartialRound η_l lam K S g_tilde_t xh =
    let x_end := fun i ↦ localLoop η_l lam xh.1 (xh.2 i) (g_tilde_t i) K
    let g_next := fun i ↦ if i ∈ S then xh.2 i - lam⁻¹ • (x_end i - xh.1) else xh.2 i
    ((S.card : ℝ)⁻¹ • ∑ i ∈ S, (x_end i - lam • g_next i), g_next) := rfl
@[simp, grind =] theorem fedSpeedPartialRound_snd (i : Fin m) :
    (fedSpeedPartialRound η_l lam K S g_tilde_t xh).2 i =
      if i ∈ S then xh.2 i - lam⁻¹ • (localLoop η_l lam xh.1 (xh.2 i) (g_tilde_t i) K - xh.1)
      else xh.2 i := rfl
end PartialRound

section PartialRun
variable (η_l lam α : ℝ) (K : ℕ) (active : ℕ → Finset (Fin m)) (x0 : EuclideanSpace ℝ (Fin d))
  (g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
/-- Multi-round partial-participation FedSpeed trajectory initialized at `(x0, 0)`. -/
@[expose] noncomputable def fedSpeedPartialRun :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d))
  | 0 => (x0, 0)
  | t + 1 => fedSpeedPartialRound η_l lam K (active t) (quasiGrad α g1 g2 t)
      (fedSpeedPartialRun t)
@[simp, grind =] theorem fedSpeedPartialRun_zero :
    fedSpeedPartialRun η_l lam α K active x0 g1 g2 0 = (x0, 0) := rfl
@[simp, grind =] theorem fedSpeedPartialRun_succ (t : ℕ) :
    fedSpeedPartialRun η_l lam α K active x0 g1 g2 (t + 1) =
      fedSpeedPartialRound η_l lam K (active t) (quasiGrad α g1 g2 t)
        (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t) := rfl
end PartialRun

section FullTrajectory
variable (η_l lam α : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d))
  (g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
/-- Global server model sequence `x^t` under full-participation FedSpeed. -/
@[expose] noncomputable def fedSpeedGlobal (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (fedSpeedPartialRun η_l lam α K (fun _ ↦ Finset.univ) x0 g1 g2 t).1
/-- Local prox-correction `ĝ_i^{t-1}` at round `t` (`ĝ_i^{-1} = 0` at `t = 0`, `ĝ_i^t` at `t+1`). -/
@[expose] noncomputable def fedSpeedProxControl (t : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  (fedSpeedPartialRun η_l lam α K (fun _ ↦ Finset.univ) x0 g1 g2 t).2 i
/-- Local client iterate `x_{i,k}^t` at round `t`, client `i`, and local step `k`. -/
@[expose] noncomputable def fedSpeedLocal (t : ℕ) (i : Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  localLoop η_l lam (fedSpeedGlobal η_l lam α K x0 g1 g2 t)
    (fedSpeedProxControl η_l lam α K x0 g1 g2 t i) (quasiGrad α g1 g2 t i) k
/-- Amended client model `x̂_i^t = x_{i,K}^t - λ ĝ_i^t` communicated at the end of round `t`. -/
@[expose] noncomputable def fedSpeedAmended (t : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  fedSpeedLocal η_l lam α K x0 g1 g2 t i K -
    lam • fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i

@[simp, grind =] theorem fedSpeedGlobal_zero : fedSpeedGlobal η_l lam α K x0 g1 g2 0 = x0 := rfl
@[simp, grind =] theorem fedSpeedProxControl_zero (i : Fin m) :
    fedSpeedProxControl η_l lam α K x0 g1 g2 0 i = 0 := rfl
@[simp, grind =] theorem fedSpeedProxControl_succ_raw (t : ℕ) (i : Fin m) :
    fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      fedSpeedProxControl η_l lam α K x0 g1 g2 t i -
        lam⁻¹ • (fedSpeedLocal η_l lam α K x0 g1 g2 t i K -
          fedSpeedGlobal η_l lam α K x0 g1 g2 t) := by
  simp [fedSpeedProxControl, fedSpeedLocal, fedSpeedGlobal]
@[simp, grind =] theorem fedSpeedGlobal_succ (t : ℕ) : fedSpeedGlobal η_l lam α K x0 g1 g2 (t + 1) =
    (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedAmended η_l lam α K x0 g1 g2 t i := by
  simp [fedSpeedGlobal, fedSpeedPartialRound_def, fedSpeedAmended, fedSpeedProxControl,
    fedSpeedLocal]
theorem fedSpeedLocal_def (t : ℕ) (i : Fin m) (k : ℕ) : fedSpeedLocal η_l lam α K x0 g1 g2 t i k =
    localLoop η_l lam (fedSpeedGlobal η_l lam α K x0 g1 g2 t)
      (fedSpeedProxControl η_l lam α K x0 g1 g2 t i) (quasiGrad α g1 g2 t i) k := rfl
@[simp, grind =] theorem fedSpeedLocal_zero (t : ℕ) (i : Fin m) :
    fedSpeedLocal η_l lam α K x0 g1 g2 t i 0 = fedSpeedGlobal η_l lam α K x0 g1 g2 t := rfl
@[simp, grind =] theorem fedSpeedLocal_succ (t : ℕ) (i : Fin m) (k : ℕ) :
    fedSpeedLocal η_l lam α K x0 g1 g2 t i (k + 1) = fedSpeedLocal η_l lam α K x0 g1 g2 t i k -
      η_l • (quasiGrad α g1 g2 t i k - fedSpeedProxControl η_l lam α K x0 g1 g2 t i +
        lam⁻¹ • (fedSpeedLocal η_l lam α K x0 g1 g2 t i k -
          fedSpeedGlobal η_l lam α K x0 g1 g2 t)) := rfl
theorem fedSpeedAmended_def (t : ℕ) (i : Fin m) : fedSpeedAmended η_l lam α K x0 g1 g2 t i =
    fedSpeedLocal η_l lam α K x0 g1 g2 t i K -
      lam • fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i := rfl
@[simp, grind =] theorem fedSpeedAmended_apply (t : ℕ) (i : Fin m) :
    fedSpeedAmended η_l lam α K x0 g1 g2 t i = fedSpeedLocal η_l lam α K x0 g1 g2 t i K -
      lam • fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i := rfl
/-- Full participation (`active t = Finset.univ`) specializes `fedSpeedPartialRun` identically. -/
theorem fedSpeedPartialRun_univ_eq (t : ℕ) :
    fedSpeedPartialRun η_l lam α K (fun _ ↦ Finset.univ) x0 g1 g2 t =
      (fedSpeedGlobal η_l lam α K x0 g1 g2 t, fedSpeedProxControl η_l lam α K x0 g1 g2 t) := rfl
end FullTrajectory

section ExtraPoint
variable (η_l lam α ρ : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d))
  (g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
/-- Extra-gradient ascent evaluation point `x̆_{i,k}^t = x_{i,k}^t + ρ g_{i,k,1}^t`. -/
@[expose] noncomputable def fedSpeedExtraPoint (t : ℕ) (i : Fin m) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) := fedSpeedLocal η_l lam α K x0 g1 g2 t i k + ρ • g1 t i k
theorem fedSpeedExtraPoint_def (t : ℕ) (i : Fin m) (k : ℕ) :
    fedSpeedExtraPoint η_l lam α ρ K x0 g1 g2 t i k =
      fedSpeedLocal η_l lam α K x0 g1 g2 t i k + ρ • g1 t i k := rfl
@[simp, grind =] theorem fedSpeedExtraPoint_apply (t : ℕ) (i : Fin m) (k : ℕ) :
    fedSpeedExtraPoint η_l lam α ρ K x0 g1 g2 t i k =
      fedSpeedLocal η_l lam α K x0 g1 g2 t i k + ρ • g1 t i k := rfl
end ExtraPoint

private noncomputable def localOracleIter (η_l lam α ρ : ℝ)
    (x_init g_hat : EuclideanSpace ℝ (Fin d))
    (G1_s G2_s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x_init
  | k + 1 =>
      let x_k := localOracleIter η_l lam α ρ x_init g_hat G1_s G2_s k
      let v1 := G1_s k x_k
      x_k - η_l • (((1 - α) • v1 + α • G2_s k (x_k + ρ • v1)) - g_hat + lam⁻¹ • (x_k - x_init))

section Oracle
variable (η_l lam α ρ : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d))
  (G1 G2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
private noncomputable def oracleRoundState :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d))
  | 0 => (x0, 0)
  | t + 1 =>
      let prev := oracleRoundState t
      fedSpeedPartialRound η_l lam K Finset.univ (fun i k ↦
        let x_k := localOracleIter η_l lam α ρ prev.1 (prev.2 i) (G1 t i) (G2 t i) k
        (1 - α) • G1 t i k x_k + α • G2 t i k (x_k + ρ • G1 t i k x_k)) prev

/-- Realized base-point gradient sequence `g_{i,k,1}^t = G1 t i k (x_{i,k}^t)` from `G1`, `G2`. -/
noncomputable def oracleGrad1 (t : ℕ) (i : Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let prev := oracleRoundState η_l lam α ρ K x0 G1 G2 t
  G1 t i k (localOracleIter η_l lam α ρ prev.1 (prev.2 i) (G1 t i) (G2 t i) k)
/-- Realized perturbed-point gradient `g_{i,k,2}^t = G2 t i k (x̆_{i,k}^t)` from `G1`, `G2`. -/
noncomputable def oracleGrad2 (t : ℕ) (i : Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let prev := oracleRoundState η_l lam α ρ K x0 G1 G2 t
  let x_k := localOracleIter η_l lam α ρ prev.1 (prev.2 i) (G1 t i) (G2 t i) k
  G2 t i k (x_k + ρ • G1 t i k x_k)

private lemma localLoop_oracle_eq (t : ℕ) (i : Fin m) (k : ℕ) :
    localLoop η_l lam (oracleRoundState η_l lam α ρ K x0 G1 G2 t).1
      ((oracleRoundState η_l lam α ρ K x0 G1 G2 t).2 i)
      (quasiGrad α (oracleGrad1 η_l lam α ρ K x0 G1 G2)
        (oracleGrad2 η_l lam α ρ K x0 G1 G2) t i) k =
      localOracleIter η_l lam α ρ (oracleRoundState η_l lam α ρ K x0 G1 G2 t).1
        ((oracleRoundState η_l lam α ρ K x0 G1 G2 t).2 i) (G1 t i) (G2 t i) k := by
  induction k with | zero => rfl | succ k ih => rw [localLoop_succ, ih]; rfl

private lemma partialRun_oracle_eq (t : ℕ) :
    fedSpeedPartialRun η_l lam α K (fun _ ↦ Finset.univ) x0 (oracleGrad1 η_l lam α ρ K x0 G1 G2)
      (oracleGrad2 η_l lam α ρ K x0 G1 G2) t = oracleRoundState η_l lam α ρ K x0 G1 G2 t := by
  induction t with | zero => rfl | succ t ih => rw [fedSpeedPartialRun_succ, ih]; rfl

/-- Closed-loop evaluation identity `oracleGrad1 ... t i k = G1 t i k (fedSpeedLocal ... t i k)`. -/
theorem oracleGrad1_def (t : ℕ) (i : Fin m) (k : ℕ) :
    oracleGrad1 η_l lam α ρ K x0 G1 G2 t i k =
      G1 t i k (fedSpeedLocal η_l lam α K x0 (oracleGrad1 η_l lam α ρ K x0 G1 G2)
        (oracleGrad2 η_l lam α ρ K x0 G1 G2) t i k) := by
  rw [fedSpeedLocal_def, fedSpeedGlobal, fedSpeedProxControl, partialRun_oracle_eq,
    localLoop_oracle_eq, oracleGrad1]
/-- Closed-loop identity `oracleGrad2 ... t i k = G2 t i k (fedSpeedExtraPoint ... t i k)`. -/
theorem oracleGrad2_def (t : ℕ) (i : Fin m) (k : ℕ) :
    oracleGrad2 η_l lam α ρ K x0 G1 G2 t i k =
      G2 t i k (fedSpeedExtraPoint η_l lam α ρ K x0 (oracleGrad1 η_l lam α ρ K x0 G1 G2)
        (oracleGrad2 η_l lam α ρ K x0 G1 G2) t i k) := by
  rw [fedSpeedExtraPoint_def, fedSpeedLocal_def, fedSpeedGlobal, fedSpeedProxControl,
    partialRun_oracle_eq, localLoop_oracle_eq, oracleGrad1, oracleGrad2]
end Oracle
end Dynamics

/-! ### Local offset closed form, prox-correction momentum, and auxiliary sequences -/

section Sequences
variable {d m : ℕ}

section SeqDefs
variable (η_l lam α : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d))
  (g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
/-- Division-free momentum recurrence `ĝ_i^t = (1 - γ) ĝ_i^{t-1} + ∑_{k < K} γ_k g̃_{i,k}^t`. -/
theorem fedSpeedProxControl_succ_eq (t : ℕ) (i : Fin m) :
    fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i +
        ∑ k ∈ Finset.range K, proxWeight η_l lam K k • quasiGrad α g1 g2 t i k := by
  rw [fedSpeedProxControl_succ_raw, fedSpeedLocal_def, localLoop_sub_init_eq,
    neg_smul, smul_neg, sub_neg_eq_add, Finset.smul_sum, Finset.smul_sum]
  simp_rw [smul_smul, ← mul_assoc, ← div_eq_inv_mul, ← proxWeight_def, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul, ← proxWeightSum_def, sub_smul, one_smul]
  abel

/-- Mean end-of-round local parameter sequence `u^t` (`u^0 = x0`, `u^{t+1} = m⁻¹ ∑_i x_{i,K}^t`). -/
@[expose] noncomputable def uSeq : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | t + 1 => (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedLocal η_l lam α K x0 g1 g2 t i K
@[simp, grind =] theorem uSeq_zero : uSeq η_l lam α K x0 g1 g2 0 = x0 := rfl
@[simp, grind =] theorem uSeq_succ (t : ℕ) : uSeq η_l lam α K x0 g1 g2 (t + 1) =
    (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedLocal η_l lam α K x0 g1 g2 t i K := rfl
/-- Exact decomposition `x^t = u^t - λ (m⁻¹ ∑_i ĝ_i^{t-1})` for all rounds `t : ℕ`. -/
theorem fedSpeedGlobal_eq_uSeq_sub (t : ℕ) :
    fedSpeedGlobal η_l lam α K x0 g1 g2 t = uSeq η_l lam α K x0 g1 g2 t -
      lam • ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 t i) := by
  cases t with
  | zero => simp
  | succ t => simp only [fedSpeedGlobal_succ, fedSpeedAmended_apply, Finset.sum_sub_distrib,
      smul_sub, ← Finset.smul_sum, smul_comm (m : ℝ)⁻¹ lam, uSeq_succ]

/-- Virtual local observation sequence `u_{i,k}^t` initialized at `u_{i,0}^t = u^t`. -/
@[expose] noncomputable def uVirtual (t : ℕ) (i : Fin m) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => uSeq η_l lam α K x0 g1 g2 t
  | k + 1 => uVirtual t i k - lam • ((proxWeight η_l lam K k / proxWeightSum η_l lam K) •
      (proxWeightSum η_l lam K • quasiGrad α g1 g2 t i k +
        (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i))
@[simp, grind =] theorem uVirtual_zero (t : ℕ) (i : Fin m) :
    uVirtual η_l lam α K x0 g1 g2 t i 0 = uSeq η_l lam α K x0 g1 g2 t := rfl
@[simp, grind =] theorem uVirtual_succ (t : ℕ) (i : Fin m) (k : ℕ) :
    uVirtual η_l lam α K x0 g1 g2 t i (k + 1) = uVirtual η_l lam α K x0 g1 g2 t i k -
      lam • ((proxWeight η_l lam K k / proxWeightSum η_l lam K) •
        (proxWeightSum η_l lam K • quasiGrad α g1 g2 t i k +
          (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i)) := rfl

/-- Momentum-eliminated auxiliary sequence `z^t` (`z^0 = x0`, `z^{t+1} = u^{t+1} + ((1-γ)/γ) Δ`). -/
@[expose] noncomputable def zSeq : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | t + 1 => uSeq η_l lam α K x0 g1 g2 (t + 1) +
      ((1 - proxWeightSum η_l lam K) / proxWeightSum η_l lam K) •
        (uSeq η_l lam α K x0 g1 g2 (t + 1) - uSeq η_l lam α K x0 g1 g2 t)
@[simp, grind =] theorem zSeq_zero : zSeq η_l lam α K x0 g1 g2 0 = x0 := rfl
@[simp, grind =] theorem zSeq_succ (t : ℕ) : zSeq η_l lam α K x0 g1 g2 (t + 1) =
    uSeq η_l lam α K x0 g1 g2 (t + 1) +
      ((1 - proxWeightSum η_l lam K) / proxWeightSum η_l lam K) •
        (uSeq η_l lam α K x0 g1 g2 (t + 1) - uSeq η_l lam α K x0 g1 g2 t) := rfl
end SeqDefs

section SeqProps
variable {η_l lam α : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)}

/-- Unnormalized closed form of the round-`t` local offset `x_{i,K}^t - x^t` when `lam ≠ 0`. -/
theorem fedSpeedLocal_offset_eq (hlam : lam ≠ 0) (t : ℕ) (i : Fin m) :
    fedSpeedLocal η_l lam α K x0 g1 g2 t i K - fedSpeedGlobal η_l lam α K x0 g1 g2 t =
      -lam • (∑ k ∈ Finset.range K, proxWeight η_l lam K k • quasiGrad α g1 g2 t i k) +
        (proxWeightSum η_l lam K * lam) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i := by
  have hη : -η_l = -lam * (η_l / lam) := by field_simp [hlam]
  rw [fedSpeedLocal_def, localLoop_sub_init_eq, hη, mul_smul (-lam), Finset.smul_sum]
  simp_rw [smul_smul, ← proxWeight_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← proxWeightSum_def, neg_smul, smul_sub, smul_smul, mul_comm lam]
  abel

/-- Normalized closed form of the round-`t` local offset `x_{i,K}^t - x^t` for `lam ≠ 0, γ ≠ 0`. -/
theorem fedSpeedLocal_offset_normalized_eq (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (i : Fin m) :
    fedSpeedLocal η_l lam α K x0 g1 g2 t i K - fedSpeedGlobal η_l lam α K x0 g1 g2 t =
      -(proxWeightSum η_l lam K * lam) • (∑ k ∈ Finset.range K,
          (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k) +
        (proxWeightSum η_l lam K * lam) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i := by
  rw [fedSpeedLocal_offset_eq hlam]; congr 1
  rw [neg_smul, neg_smul, neg_inj, mul_comm _ lam, mul_smul]; congr 1
  rw [Finset.smul_sum]; simp_rw [smul_smul, mul_div_cancel₀ _ hγ]

/-- Normalized recurrence `ĝ_i^t = (1 - γ) ĝ_i^{t-1} + γ ∑_{k < K} (γ_k / γ) g̃_{i,k}^t`. -/
theorem fedSpeedProxControl_succ_normalized_eq (hγ : proxWeightSum η_l lam K ≠ 0)
    (t : ℕ) (i : Fin m) :
    fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i +
        proxWeightSum η_l lam K • ∑ k ∈ Finset.range K,
          (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k := by
  rw [fedSpeedProxControl_succ_eq, Finset.smul_sum]
  simp_rw [smul_smul, mul_div_cancel₀ _ hγ]

private lemma sum_normalized_momentum_eq (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (i : Fin m) :
    ∑ k ∈ Finset.range K, (proxWeight η_l lam K k / proxWeightSum η_l lam K) •
        (proxWeightSum η_l lam K • quasiGrad α g1 g2 t i k +
          (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i) =
      fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i := by
  simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, div_mul_cancel₀ _ hγ, ← smul_smul,
    ← Finset.sum_smul, sum_proxWeight_div_eq_one hγ, one_smul, fedSpeedProxControl_succ_eq]
  exact add_comm _ _

/-- One-round difference identity `u^{t+1} - u^t = -λ (m⁻¹ ∑_i ĝ_i^t)` when `0 < m`, `lam ≠ 0`. -/
theorem uSeq_succ_sub_uSeq_eq_neg_avg_proxControl (hm : 0 < m) (hlam : lam ≠ 0) (t : ℕ) :
    uSeq η_l lam α K x0 g1 g2 (t + 1) - uSeq η_l lam α K x0 g1 g2 t =
      -lam • ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpt : ∀ i : Fin m, -lam • fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      fedSpeedLocal η_l lam α K x0 g1 g2 t i K - fedSpeedGlobal η_l lam α K x0 g1 g2 t -
        lam • fedSpeedProxControl η_l lam α K x0 g1 g2 t i := fun i ↦ by
    rw [fedSpeedProxControl_succ_raw, neg_smul, smul_sub, smul_smul, mul_inv_cancel₀ hlam,
      one_smul]; abel
  rw [smul_comm (-lam) (m : ℝ)⁻¹, Finset.smul_sum]; simp_rw [hpt, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Finset.smul_sum, smul_sub, smul_smul, inv_mul_cancel₀ hmR, one_smul, mul_comm (m : ℝ)⁻¹ lam,
    ← smul_smul, fedSpeedGlobal_eq_uSeq_sub, uSeq_succ]
  abel

/-- Momentum-form recurrence for `u^{t+1}` when `0 < m`, `lam ≠ 0`, and `γ ≠ 0`. -/
theorem uSeq_succ_eq (hm : 0 < m) (hlam : lam ≠ 0) (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) :
    uSeq η_l lam α K x0 g1 g2 (t + 1) = uSeq η_l lam α K x0 g1 g2 t -
      lam • ((m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) •
          (proxWeightSum η_l lam K • quasiGrad α g1 g2 t i k +
            (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i)) := by
  have hsub := uSeq_succ_sub_uSeq_eq_neg_avg_proxControl
    (η_l := η_l) (α := α) (K := K) (x0 := x0) (g1 := g1) (g2 := g2) hm hlam t
  simp_rw [sum_normalized_momentum_eq hγ]; rw [neg_smul] at hsub
  exact (sub_eq_iff_eq_add.1 hsub).trans (by abel)

/-- Virtual-offset identity `ĝ_i^t = -λ⁻¹ (u_{i,K}^t - u_{i,0}^t)` when `lam ≠ 0` and `γ ≠ 0`. -/
theorem fedSpeedProxControl_succ_eq_neg_inv_smul_uVirtual_sub (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (i : Fin m) :
    fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      -lam⁻¹ • (uVirtual η_l lam α K x0 g1 g2 t i K - uVirtual η_l lam α K x0 g1 g2 t i 0) := by
  have htele : ∀ k : ℕ, uVirtual η_l lam α K x0 g1 g2 t i k - uVirtual η_l lam α K x0 g1 g2 t i 0 =
      -(lam • ∑ j ∈ Finset.range k, (proxWeight η_l lam K j / proxWeightSum η_l lam K) •
        (proxWeightSum η_l lam K • quasiGrad α g1 g2 t i j +
          (1 - proxWeightSum η_l lam K) • fedSpeedProxControl η_l lam α K x0 g1 g2 t i)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [uVirtual_succ, sub_right_comm, ih, Finset.sum_range_succ,
        smul_add lam (∑ j ∈ Finset.range k, _), neg_add]; abel
  rw [htele K, sum_normalized_momentum_eq hγ, neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ hlam, one_smul]

private lemma zSeq_eq_uSeq_sub (hm : 0 < m) (hlam : lam ≠ 0) (s : ℕ) :
    zSeq η_l lam α K x0 g1 g2 s = uSeq η_l lam α K x0 g1 g2 s -
      ((1 - proxWeightSum η_l lam K) / proxWeightSum η_l lam K * lam) •
        ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 s i) := by
  cases s with
  | zero => simp
  | succ s => rw [zSeq_succ, uSeq_succ_sub_uSeq_eq_neg_avg_proxControl hm hlam, neg_smul, smul_neg,
      smul_smul, ← sub_eq_add_neg]

/-- Pure quasi-gradient recurrence `z^{t+1} = z^t - λ (m⁻¹ ∑_i ∑_k (γ_k / γ) g̃_{i,k}^t)`. -/
theorem zSeq_succ_eq (hm : 0 < m) (hlam : lam ≠ 0) (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) :
    zSeq η_l lam α K x0 g1 g2 (t + 1) = zSeq η_l lam α K x0 g1 g2 t -
      lam • ((m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k) := by
  rw [zSeq_eq_uSeq_sub hm hlam (t + 1), zSeq_eq_uSeq_sub hm hlam t]
  have hdiff := uSeq_succ_sub_uSeq_eq_neg_avg_proxControl
    (η_l := η_l) (α := α) (K := K) (x0 := x0) (g1 := g1) (g2 := g2) hm hlam t
  have hu : uSeq η_l lam α K x0 g1 g2 (t + 1) = uSeq η_l lam α K x0 g1 g2 t -
      lam • ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i) := by
    rw [neg_smul] at hdiff; exact (sub_eq_iff_eq_add.1 hdiff).trans (by abel)
  have hA1 : (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i =
      (1 - proxWeightSum η_l lam K) •
        ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 t i) +
      proxWeightSum η_l lam K • ((m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k) := by
    simp_rw [fedSpeedProxControl_succ_normalized_eq hγ, Finset.sum_add_distrib, ← Finset.smul_sum,
      smul_add, smul_comm (m : ℝ)⁻¹]
  set γ := proxWeightSum η_l lam K
  set A1 := (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 (t + 1) i
  have hcomb : lam • A1 + ((1 - γ) / γ * lam) • A1 = (lam / γ) • A1 := by
    rw [← add_smul]; congr 1; field_simp [hγ]; ring
  have hrew : uSeq η_l lam α K x0 g1 g2 t - lam • A1 - ((1 - γ) / γ * lam) • A1 =
      uSeq η_l lam α K x0 g1 g2 t - (lam / γ) • A1 := by rw [← hcomb]; abel
  rw [hu, hrew, hA1, smul_add, smul_smul (lam / γ) (1 - γ), smul_smul (lam / γ) γ,
    show lam / γ * (1 - γ) = (1 - γ) / γ * lam by ring, div_mul_cancel₀ lam hγ]
  abel

/-- Tracking difference `x^t - z^t = ((1 - 2 γ) / γ * λ) (m⁻¹ ∑_i ĝ_i^{t-1})` for `0 < m`. -/
theorem fedSpeedGlobal_sub_zSeq_eq (hm : 0 < m) (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) :
    fedSpeedGlobal η_l lam α K x0 g1 g2 t - zSeq η_l lam α K x0 g1 g2 t =
      ((1 - 2 * proxWeightSum η_l lam K) / proxWeightSum η_l lam K * lam) •
        ((m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 t i) := by
  rw [fedSpeedGlobal_eq_uSeq_sub, zSeq_eq_uSeq_sub hm hlam t]
  set avg := (m : ℝ)⁻¹ • ∑ i : Fin m, fedSpeedProxControl η_l lam α K x0 g1 g2 t i
  have hsimp : (uSeq η_l lam α K x0 g1 g2 t - lam • avg) - (uSeq η_l lam α K x0 g1 g2 t -
        ((1 - proxWeightSum η_l lam K) / proxWeightSum η_l lam K * lam) • avg) =
      ((1 - proxWeightSum η_l lam K) / proxWeightSum η_l lam K * lam - lam) • avg := by
    rw [sub_smul]; abel
  rw [hsimp]; congr 1; field_simp [hγ]; ring
end SeqProps

/-- At any stationary point `xStar` of `TauCeti.finiteSumObj F_loc` (`∇F(xStar) = 0`),
full-participation FedSpeed with prox-controllers `ĝ_i = ∇F_i(xStar)` and exact client gradients
is an exact fixed point for every local interval `K : ℕ`, eliminating client drift despite nonzero
`∇F_i(xStar)`. -/
theorem fedSpeedPartialRound_univ_fixedPoint {L : ℝ}
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hm : 0 < m)
    (hsmooth : IsSmoothClientFamily L F_loc) {xStar : EuclideanSpace ℝ (Fin d)}
    (hstat : gradient (TauCeti.finiteSumObj F_loc) xStar = 0) (η_l lam : ℝ) (K : ℕ) :
    fedSpeedPartialRound η_l lam K Finset.univ (fun i _ ↦ gradient (F_loc i) xStar)
      (xStar, fun i ↦ gradient (F_loc i) xStar) =
      (xStar, fun i ↦ gradient (F_loc i) xStar) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hloop : ∀ i : Fin m, localLoop η_l lam xStar (gradient (F_loc i) xStar)
      (fun _ ↦ gradient (F_loc i) xStar) K = xStar :=
    fun i ↦ localLoop_eq_init_of_eq η_l lam xStar _ (fun _ ↦ rfl) K
  have hgrad_avg : (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (F_loc i) xStar = 0 := by
    rw [← IsSmoothClientFamily.gradient_finiteSumObj hsmooth xStar, hstat]
  ext1
  · simp only [fedSpeedPartialRound_def, hloop, Finset.mem_univ, ↓reduceIte, sub_self, smul_zero,
      sub_zero, Finset.card_univ, Fintype.card_fin]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_sub, smul_comm (m : ℝ)⁻¹ lam,
      hgrad_avg, smul_zero, sub_zero, smul_smul, inv_mul_cancel₀ hmR, one_smul]
  · ext i; simp [fedSpeedPartialRound_def, hloop i]

section PartialSeqProps
variable {η_l lam α : ℝ} {K : ℕ} {active : ℕ → Finset (Fin m)} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)}

/-- Partial-participation unnormalized closed form of the round-`t` local offset when `lam ≠ 0`. -/
theorem fedSpeedPartialRun_offset_eq (hlam : lam ≠ 0) (t : ℕ) (i : Fin m) :
    localLoop η_l lam (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).1
        ((fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i) (quasiGrad α g1 g2 t i) K -
        (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).1 =
      -lam • (∑ k ∈ Finset.range K, proxWeight η_l lam K k • quasiGrad α g1 g2 t i k) +
        (proxWeightSum η_l lam K * lam) •
          (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i := by
  have hη : -η_l = -lam * (η_l / lam) := by field_simp [hlam]
  rw [localLoop_sub_init_eq, hη, mul_smul (-lam), Finset.smul_sum]
  simp_rw [smul_smul, ← proxWeight_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← proxWeightSum_def, neg_smul, smul_sub, smul_smul, mul_comm lam]
  abel

/-- Partial-participation normalized closed form of the round-`t` local offset for `lam, γ ≠ 0`. -/
theorem fedSpeedPartialRun_offset_normalized_eq (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (i : Fin m) :
    localLoop η_l lam (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).1
        ((fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i) (quasiGrad α g1 g2 t i) K -
        (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).1 =
      -(proxWeightSum η_l lam K * lam) • (∑ k ∈ Finset.range K,
          (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k) +
        (proxWeightSum η_l lam K * lam) •
          (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i := by
  rw [fedSpeedPartialRun_offset_eq hlam]; congr 1
  rw [neg_smul, neg_smul, neg_inj, mul_comm _ lam, mul_smul]; congr 1
  rw [Finset.smul_sum]; simp_rw [smul_smul, mul_div_cancel₀ _ hγ]

/-- Division-free momentum recurrence for active clients `i ∈ active t` in partial participation. -/
theorem fedSpeedPartialRun_proxControl_succ_eq_of_mem {t : ℕ} {i : Fin m} (hi : i ∈ active t) :
    (fedSpeedPartialRun η_l lam α K active x0 g1 g2 (t + 1)).2 i =
      (1 - proxWeightSum η_l lam K) • (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i +
        ∑ k ∈ Finset.range K, proxWeight η_l lam K k • quasiGrad α g1 g2 t i k := by
  rw [fedSpeedPartialRun_succ, fedSpeedPartialRound_snd]
  simp only [hi, ↓reduceIte]
  rw [localLoop_sub_init_eq, neg_smul, smul_neg, sub_neg_eq_add, Finset.smul_sum, Finset.smul_sum]
  simp_rw [smul_smul, ← mul_assoc, ← div_eq_inv_mul, ← proxWeight_def, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul, ← proxWeightSum_def, sub_smul, one_smul]
  abel

/-- Normalized momentum recurrence for active clients `i ∈ active t` in partial participation. -/
theorem fedSpeedPartialRun_proxControl_succ_normalized_eq_of_mem
    (hγ : proxWeightSum η_l lam K ≠ 0) {t : ℕ} {i : Fin m} (hi : i ∈ active t) :
    (fedSpeedPartialRun η_l lam α K active x0 g1 g2 (t + 1)).2 i =
      (1 - proxWeightSum η_l lam K) • (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i +
        proxWeightSum η_l lam K • ∑ k ∈ Finset.range K,
          (proxWeight η_l lam K k / proxWeightSum η_l lam K) • quasiGrad α g1 g2 t i k := by
  rw [fedSpeedPartialRun_proxControl_succ_eq_of_mem hi, Finset.smul_sum]
  simp_rw [smul_smul, mul_div_cancel₀ _ hγ]

/-- Inactive clients `i ∉ active t` keep their previous prox-correction unchanged. -/
theorem fedSpeedPartialRun_proxControl_succ_of_notMem {t : ℕ} {i : Fin m} (hi : i ∉ active t) :
    (fedSpeedPartialRun η_l lam α K active x0 g1 g2 (t + 1)).2 i =
      (fedSpeedPartialRun η_l lam α K active x0 g1 g2 t).2 i := by
  simp [fedSpeedPartialRun_succ, fedSpeedPartialRound_snd, hi]
end PartialSeqProps

end Sequences

end Papers.arxiv_2302_10429
