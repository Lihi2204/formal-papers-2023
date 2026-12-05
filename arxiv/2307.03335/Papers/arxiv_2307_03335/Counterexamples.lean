module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.Operators

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Counterexamples for Statement Discrepancies in RSG-LC and RSG-NC

Formal counterexamples on canonical Euclidean carriers satisfying all standing and local
assumptions of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`), refuting unstated-dependence
probability claims (`L443`, `L460`, Eq. `\label{eq:eig_linear}`, `L480`, `L750`, `L1511`) for
every `C₀ > 0`. The high-probability counterexample to unconstrained initial step sizes
(`L704–L716`, `L1479–L1491`) lives in `Papers.arxiv_2307_03335.StepsizeCounterexample`.

## Main declarations

* `Papers.arxiv_2307_03335.counterexample_row_space_jl_lc1`: counterexample to the row-space
  Johnson–Lindenstrauss step applied to `Z_k M_kᵀ ∇ f(x)` (`L460`).
* `Papers.arxiv_2307_03335.counterexample_prop_dec_obj_lc1`: counterexample to Proposition 1.
* `Papers.arxiv_2307_03335.counterexample_eq_eig_linear`:
  counterexample to `\label{eq:eig_linear}`.
* `Papers.arxiv_2307_03335.counterexample_prop_dec_obj_lc2`: counterexample to Proposition 2.
* `Papers.arxiv_2307_03335.counterexample_kkt_termination_step`: counterexample to `L750`/`L1511`.

## Formalization Notes

Documents and disproves Section 1 of `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

section Helpers

private lemma hasFDerivAt_half_norm_sq_sub {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 / 2)
      (innerSL ℝ (x - c)) x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ)⁻¹ * ‖y - c‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - c))) x :=
    ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)⁻¹
  have hd' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 / 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - c))) x := by
    simpa only [div_eq_inv_mul] using hd
  refine hd'.congr_fderiv ?_
  ext v; simp [nsmul_eq_mul]

private lemma gradient_half_norm_sq_sub {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ ‖y - c‖ ^ 2 / 2) x = x - c := by
  rw [gradient, (hasFDerivAt_half_norm_sq_sub c x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (x - c)

private lemma hasLipschitzGrad_half_norm_sq_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 / 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 / 2)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_half_norm_sq_sub]; exact hasFDerivAt_half_norm_sq_sub c x
  · rw [gradient_half_norm_sq_sub, gradient_half_norm_sq_sub, sub_sub_sub_cancel_right, one_mul]

private lemma isCompact_levelSet_half_norm_sq_sub {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i : Fin m, Continuous (g i))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (levelSet (fun y ↦ ‖y - c‖ ^ 2 / 2) g x) := by
  have hclosed : IsClosed (feasibleSet g) := by
    have heq : feasibleSet g = ⋂ i : Fin m, {y | g i y ≤ 0} := by
      ext y; simp [mem_feasibleSet_iff]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const
  have hsub : levelSet (fun y ↦ ‖y - c‖ ^ 2 / 2) g x =
      feasibleSet g ∩ Metric.closedBall c ‖x - c‖ := by
    ext y
    simp only [mem_levelSet_iff, mem_inter_iff, mem_feasibleSet_iff, Metric.mem_closedBall,
      dist_eq_norm]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith), fun h ↦ by have := pow_le_pow_left₀ (norm_nonneg _) h 2; linarith⟩
  exact hsub ▸ (isCompact_closedBall c ‖x - c‖).inter_left hclosed

private lemma half_norm_sq_add_sub {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ‖x + α • w‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 = α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma isAffineConstraint_coord_sub {n : ℕ} (k : Fin n) (b : ℝ) :
    IsAffineConstraint (fun y : EuclideanSpace ℝ (Fin n) ↦ y k - b) := by
  rw [isAffineConstraint_def]
  exact ⟨EuclideanSpace.single k 1, -b, fun y ↦ by
    simp [EuclideanSpace.inner_single_left, sub_eq_add_neg]⟩

private lemma gradient_coord_sub {n : ℕ} (k : Fin n) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b) y = EuclideanSpace.single k 1 := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b) =
      fun z ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) z - b := by
    ext z; simp [EuclideanSpace.inner_single_left]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - b)
      (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) y :=
    hfun ▸ (innerSL ℝ _).hasFDerivAt.sub_const b
  rw [gradient, hd.fderiv]
  exact (InnerProductSpace.toDual ℝ _).symm_apply_apply _

private lemma hasActiveLICQ_of_single_grad {n m d : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {idx : Fin m → Fin n}
    (hidx : Function.Injective idx) (hmd : m < d) (x : EuclideanSpace ℝ (Fin n))
    (hgrad : ∀ i : Fin m, gradient (g i) x = EuclideanSpace.single (idx i) 1) :
    HasActiveLICQ g 1 d x := by
  rw [hasActiveLICQ_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i₀ ↦ ?_,
    (Finset.card_le_univ _).trans_lt (by simpa using hmd)⟩
  have hsum := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (idx i₀.1)) hc
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.zero_apply, hgrad] at hsum
  have hterm : ∀ i : {j : Fin m // j ∈ activeSet g 1 x},
      c i * (EuclideanSpace.single (idx i.1) (1 : ℝ)) (idx i₀.1) =
        if i = i₀ then c i₀ else 0 := fun i ↦ by
    by_cases hii : i = i₀
    · subst hii; simp
    · have hne : idx i.1 ≠ idx i₀.1 := fun h ↦ hii (Subtype.ext (hidx h))
      simp [hne.symm, hii]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

private lemma sum_subsingleton {κ : Type*} [Fintype κ] [Subsingleton κ] (c₀ : κ) (f : κ → ℝ) :
    ∑ c : κ, f c = f c₀ :=
  Finset.sum_eq_single c₀ (fun c _ hc ↦ absurd (Subsingleton.elim c c₀) hc)
    (fun h ↦ absurd (Finset.mem_univ c₀) h)

private lemma exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (2 / 5 : ℝ) ^ k := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hek : (5 / 2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he1 k
    rwa [← Real.exp_nat_mul, mul_one] at hpow
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) hek).trans_eq (by rw [← inv_pow]; norm_num)

private lemma exists_nat_exp_tail_lt {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ d : ℕ, N ≤ d → 4 * Real.exp (-c * (d : ℝ)) < 1 / 4 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / c)
  refine ⟨max 16 N₀, le_max_left _ _, fun d hd ↦ ?_⟩
  have hd0 : (N₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hd)
  have hlt : 4 < (N₀ : ℝ) * c := (div_lt_iff₀ hc).mp hN₀
  have hexp : Real.exp (-c * (d : ℝ)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
  have h4 : Real.exp (-4) ≤ 16 / 625 := by
    simpa using (exp_neg_nat_le 4).trans_eq (by norm_num)
  linarith

private def splitFirstCol (d m : ℕ) (P : Matrix (Fin d) (Fin (1 + m)) ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ :=
  (WithLp.toLp 2 (fun i : Fin d ↦ P i (Fin.castAdd m 0)), P.submatrix id (Fin.natAdd 1))

private lemma splitFirstCol_mulVec_single_zero {d m : ℕ}
    (P : Matrix (Fin d) (Fin (1 + m)) ℝ) :
    WithLp.toLp 2 (P *ᵥ (EuclideanSpace.single (Fin.castAdd m 0) (1 : ℝ)).ofLp) =
      (splitFirstCol d m P).1 := by
  ext i
  change (P *ᵥ Pi.single (Fin.castAdd m 0) (1 : ℝ)) i = P i (Fin.castAdd m 0)
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma splitFirstCol_transpose_mulVec_norm_sq {d : ℕ}
    (P : Matrix (Fin d) (Fin (1 + d)) ℝ) :
    let a := (splitFirstCol d d P).1
    let B := (splitFirstCol d d P).2
    ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 = ‖a‖ ^ 4 + ‖WithLp.toLp 2 (Bᵀ *ᵥ a.ofLp)‖ ^ 2 := by
  intro a B
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 : ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp) (Fin.castAdd d 0)‖ ^ 2 = ‖a‖ ^ 4 := by
    have hcoord : (Pᵀ *ᵥ a.ofLp) (Fin.castAdd d 0) = ‖a‖ ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]; rfl
    change ‖(Pᵀ *ᵥ a.ofLp) (Fin.castAdd d 0)‖ ^ 2 = ‖a‖ ^ 4
    rw [hcoord, Real.norm_of_nonneg (sq_nonneg _)]; ring
  have htail : ∑ j : Fin d, ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp) (Fin.natAdd 1 j)‖ ^ 2 =
      ‖WithLp.toLp 2 (Bᵀ *ᵥ a.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(Pᵀ *ᵥ a.ofLp) (Fin.natAdd 1 j)‖ ^ 2 = ‖(Bᵀ *ᵥ a.ofLp) j‖ ^ 2
    have hcoord : (Pᵀ *ᵥ a.ofLp) (Fin.natAdd 1 j) = (Bᵀ *ᵥ a.ofLp) j := by
      simp [B, splitFirstCol, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcoord]
  rw [h0, htail]

private lemma splitFirstCol_inner_single_zero_transpose {d m : ℕ}
    (P : Matrix (Fin d) (Fin (1 + m)) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single (Fin.castAdd m 0) (1 : ℝ), WithLp.toLp 2 (Pᵀ *ᵥ v.ofLp)⟫_ℝ =
      ⟪(splitFirstCol d m P).1, v⟫_ℝ := by
  rw [EuclideanSpace.inner_single_left]
  change (1 : ℝ) * (Pᵀ *ᵥ v.ofLp) (Fin.castAdd m 0) = _
  simp only [one_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_sq_transpose_mulVec_unit_scale {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ‖WithLp.toLp 2 (Bᵀ *ᵥ a.ofLp)‖ ^ 2 =
      ‖a‖ ^ 2 * ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have haeq : a.ofLp = ‖a‖ • (‖a‖⁻¹ • a).ofLp := by
    ext i; change a i = ‖a‖ * (‖a‖⁻¹ * a i)
    rw [← mul_assoc, mul_inv_cancel₀ hna, one_mul]
  calc ‖WithLp.toLp 2 (Bᵀ *ᵥ a.ofLp)‖ ^ 2
      = ‖‖a‖ • WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 := by
        rw [haeq, Matrix.mulVec_smul]; rfl
    _ = ‖a‖ ^ 2 * ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]

private lemma stdGaussian_norm_sq_mem_Icc_ge {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - 2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {a : EuclideanSpace ℝ (Fin d) |
          (1 - ε) * (d : ℝ) ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ (1 + ε) * (d : ℝ)} := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let e0 : EuclideanSpace ℝ (Fin (1 + 0)) := EuclideanSpace.single (Fin.castAdd 0 0) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {a | (1 - ε) * (d : ℝ) ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ (1 + ε) * (d : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ ‖a‖ ^ 2) := by fun_prop
    exact ((isClosed_le continuous_const hcont).inter
      (isClosed_le hcont continuous_const)).measurableSet
  have hmp : MeasurePreserving (fun M : Matrix (Fin d) (Fin (1 + 0)) ℝ ↦
      WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd 0 0)))
      (stdGaussianMatrix d (1 + 0)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    measurePreserving_fst.comp (measurePreserving_splitFirstCol_stdGaussianMatrix d 0)
  have hMv : ∀ M : Matrix (Fin d) (Fin (1 + 0)) ℝ,
      WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd 0 0)) =
        WithLp.toLp 2 (M *ᵥ e0.ofLp) := fun M ↦ (splitFirstCol_mulVec_single_zero M).symm
  have hpre :
      (fun M : Matrix (Fin d) (Fin (1 + 0)) ℝ ↦
        WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd 0 0))) ⁻¹' S =
      {M : Matrix (Fin d) (Fin (1 + 0)) ℝ |
        (1 - ε) * ‖e0‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (M *ᵥ e0.ofLp)‖ ^ 2 ∧
          (1 / (d : ℝ)) * ‖WithLp.toLp 2 (M *ᵥ e0.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖e0‖ ^ 2} := by
    ext M
    simp only [S, mem_preimage, hMv M, he0_norm, one_pow, mul_one, one_div,
      le_inv_mul_iff₀ hd_real, inv_mul_le_iff₀ hd_real]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.measureReal_preimage hS_meas.nullMeasurableSet, hpre]
  exact measureReal_norm_sq_mulVec_stdGaussianMatrix_mem_Icc_ge d hε0 hε1 e0

private lemma stdGaussianMatrix_transpose_mulVec_norm_sq_ge {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    1 - 2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (stdGaussianMatrix d d).real
        {B : Matrix (Fin d) (Fin d) ℝ |
          (1 - ε) * (d : ℝ) ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)‖ ^ 2} := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmp : MeasurePreserving (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → _)
      (stdGaussianMatrix d d) (stdGaussianMatrix d d) :=
    ⟨by fun_prop, map_transpose_stdGaussianMatrix d d⟩
  let goodQ : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {Q | (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ∧
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}
  have hsub : Matrix.transpose ⁻¹' goodQ ⊆
      {B : Matrix (Fin d) (Fin d) ℝ |
        (1 - ε) * (d : ℝ) ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)‖ ^ 2} := fun B hB ↦ by
    have hB1 := hB.1
    rw [hu, one_pow, mul_one, one_div, le_inv_mul_iff₀ hd_real] at hB1
    simpa [mul_comm] using hB1
  have hmeas : MeasurableSet goodQ := by
    have hcont : Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ ↦
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2) := by
      have hsq : ∀ Q : Matrix (Fin d) (Fin d) ℝ,
          ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 =
            ∑ i : Fin d, (∑ j : Fin d, Q i j * u j) ^ 2 := fun Q ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [hsq]; fun_prop
    exact ((isClosed_le continuous_const hcont).inter
      (isClosed_le hcont continuous_const)).measurableSet
  calc 1 - 2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ))
      ≤ (stdGaussianMatrix d d).real goodQ :=
        measureReal_norm_sq_mulVec_stdGaussianMatrix_mem_Icc_ge d hε0 hε1 u
    _ = (stdGaussianMatrix d d).real (Matrix.transpose ⁻¹' goodQ) :=
        (hmp.measureReal_preimage hmeas.nullMeasurableSet).symm
    _ ≤ (stdGaussianMatrix d d).real _ := measureReal_mono hsub (measure_ne_top _ _)

private lemma splitFirstCol_good_prob_gt_half {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hrate : 3 ≤ ProbabilityTheory.johnsonConst * δ ^ 2 * (d : ℝ)) :
    let G : Set (Matrix (Fin d) (Fin (1 + d)) ℝ) :=
      {P | (1 - δ) * (d : ℝ) ≤ ‖(splitFirstCol d d P).1‖ ^ 2 ∧
        ‖(splitFirstCol d d P).1‖ ^ 2 ≤ (1 + δ) * (d : ℝ) ∧
        (1 - δ) * (d : ℝ) ≤
          ‖WithLp.toLp 2 ((splitFirstCol d d P).2ᵀ *ᵥ
            (‖(splitFirstCol d d P).1‖⁻¹ • (splitFirstCol d d P).1).ofLp)‖ ^ 2}
    MeasurableSet G ∧ 1 / 2 < (stdGaussianMatrix d (1 + d)).real G := by
  intro G
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {a | (1 - δ) * (d : ℝ) ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ (1 + δ) * (d : ℝ)}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ ‖a‖ ^ 2) := by fun_prop
    exact ((isClosed_le continuous_const hcont).inter
      (isClosed_le hcont continuous_const)).measurableSet
  let pA := 1 - 2 * Real.exp (-ProbabilityTheory.johnsonConst * δ ^ 2 * (d : ℝ))
  have h2exp : 2 * Real.exp (-ProbabilityTheory.johnsonConst * δ ^ 2 * (d : ℝ)) < 1 / 4 := by
    have hexp : Real.exp (-ProbabilityTheory.johnsonConst * δ ^ 2 * (d : ℝ)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-3) ≤ 8 / 125 := by
      simpa using (exp_neg_nat_le 3).trans_eq (by norm_num)
    linarith
  have hpA0 : 0 ≤ pA := by linarith
  have hp_sq : 1 / 2 < pA * pA := by nlinarith
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1 ∈ A ∧
      (1 - δ) * (d : ℝ) ≤ ‖WithLp.toLp 2 (p.2ᵀ *ᵥ (‖p.1‖⁻¹ • p.1).ofLp)‖ ^ 2}
  have hS_meas : MeasurableSet S_pair := by
    have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
        ‖WithLp.toLp 2 (p.2ᵀ *ᵥ (‖p.1‖⁻¹ • p.1).ofLp)‖ ^ 2) := by
      have hsq : ∀ p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ,
          ‖WithLp.toLp 2 (p.2ᵀ *ᵥ (‖p.1‖⁻¹ • p.1).ofLp)‖ ^ 2 =
            ∑ j : Fin d, (∑ i : Fin d, p.2 i j * (‖p.1‖⁻¹ * p.1 i)) ^ 2 := fun p ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [hsq]; fun_prop
    exact (hA_meas.preimage measurable_fst).inter (measurableSet_le measurable_const hnorm)
  have hslice : ∀ a : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ ↦ ENNReal.ofReal pA) a ≤
        (stdGaussianMatrix d d) {B | (a, B) ∈ S_pair} := fun a ↦ by
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
      have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp
        (sq_pos_iff.mp (lt_of_lt_of_le (by positivity) ha.1))
      have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_pos_iff.mpr ha_ne).ne'
      have hset : {B : Matrix (Fin d) (Fin d) ℝ | (a, B) ∈ S_pair} =
          {B | (1 - δ) * (d : ℝ) ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2} := by
        ext B; simp [S_pair, ha]
      rw [hset, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (stdGaussianMatrix_transpose_mulVec_norm_sq_ge hd hδ0 hδ1 hu)
    · rw [Set.indicator_of_notMem ha]; exact bot_le
  have hlint : ENNReal.ofReal (pA * pA) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d d)) S_pair := by
    calc ENNReal.ofReal (pA * pA)
        = ENNReal.ofReal pA * ENNReal.ofReal pA := ENNReal.ofReal_mul hpA0
      _ ≤ ENNReal.ofReal pA * (stdGaussian (EuclideanSpace ℝ (Fin d))) A := by
          gcongr; rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (stdGaussian_norm_sq_mem_Icc_ge hd hδ0 hδ1)
      _ = ∫⁻ a, A.indicator (fun _ ↦ ENNReal.ofReal pA) a
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [lintegral_indicator hA_meas, setLIntegral_const]
      _ ≤ ∫⁻ a, (stdGaussianMatrix d d) {B | (a, B) ∈ S_pair}
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := lintegral_mono hslice
      _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d d)) S_pair :=
          (Measure.prod_apply hS_meas).symm
  have hmp : MeasurePreserving (splitFirstCol d d) (stdGaussianMatrix d (1 + d))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d d)) :=
    measurePreserving_splitFirstCol_stdGaussianMatrix d d
  have hpre : G = splitFirstCol d d ⁻¹' S_pair := by
    ext P
    change ((1 - δ) * (d : ℝ) ≤ ‖(splitFirstCol d d P).1‖ ^ 2 ∧
        ‖(splitFirstCol d d P).1‖ ^ 2 ≤ (1 + δ) * (d : ℝ) ∧ _) ↔
      (((splitFirstCol d d P).1 ∈ {a | _} ∧ _))
    exact and_assoc.symm
  rw [hpre]
  refine ⟨hS_meas.preimage hmp.measurable, ?_⟩
  rw [hmp.measureReal_preimage hS_meas.nullMeasurableSet, measureReal_def]
  have htoReal : pA * pA ≤
      (((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d d)) S_pair).toReal :=
    (ENNReal.toReal_ofReal (mul_nonneg hpA0 hpA0)).symm ▸
      ENNReal.toReal_mono (measure_ne_top _ _) hlint
  linarith

private lemma measureReal_compl_le_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S G : Set Ω} (hG : MeasurableSet G) (hGS : ∀ ω ∈ G, ω ∉ S) :
    μ.real S ≤ 1 - μ.real G := by
  have hsub : S ⊆ Gᶜ := fun ω hω hωG ↦ hGS ω hωG hω
  calc μ.real S ≤ μ.real Gᶜ := measureReal_mono hsub (measure_ne_top _ _)
    _ = 1 - μ.real G := by rw [measureReal_compl hG, probReal_univ]

end Helpers

/-! ### 1. Counterexamples to Proposition 1 and Row-Space JL (`L443`, `L460`) -/

section Prop1Counterexamples

private lemma lc1_empty_simplify {d n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin d) (Fin n) ℝ) :
    projZ g 1 x P = 1 ∧
      dirLC1 f g 1 x P = -((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) := by
  have hlem : ∀ (M : Matrix (Fin n) {i : Fin 0 // i ∈ activeSet g 1 x} ℝ)
      (v : {i : Fin 0 // i ∈ activeSet g 1 x} → ℝ), M *ᵥ v = 0 := fun M v ↦ by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hproj : projZ g 1 x P = 1 := by
    rw [projZ_def]
    have hzero : (sketchMatrix P)ᵀ * activeGradMatrix g 1 x * (projectedGram g 1 x P)⁻¹ *
        (activeGradMatrix g 1 x)ᵀ * sketchMatrix P = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 : ∀ c : {i : Fin 0 // i ∈ activeSet g 1 x}, False := fun c ↦ Fin.elim0 c.1
      simp [Finset.sum_eq_zero (fun c _ ↦ False.elim (h0 c))]
    rw [hzero, sub_zero]
  exact ⟨hproj, by rw [dirLC1_def, hlem, add_zero]⟩

private lemma lc1_good_pair_refutes {d : ℕ} (hd : 6 ≤ d)
    (P : Matrix (Fin d) (Fin (1 + d)) ℝ)
    (ha_low : (3 / 4 : ℝ) * (d : ℝ) ≤ ‖(splitFirstCol d d P).1‖ ^ 2)
    (hB_low : (3 / 4 : ℝ) * (d : ℝ) ≤
      ‖WithLp.toLp 2 ((splitFirstCol d d P).2ᵀ *ᵥ
        (‖(splitFirstCol d d P).1‖⁻¹ • (splitFirstCol d d P).1).ofLp)‖ ^ 2) :
    let n := 1 + d
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ := Fin.elim0
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
    let α : ℝ := 2 * (n : ℝ) / (1 + (1 / 4 : ℝ))
    ((1 + (1 / 4 : ℝ)) / (n : ℝ)) *
        ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 <
      ‖WithLp.toLp 2 (sketchMatrix P *ᵥ
        (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))‖ ^ 2 ∧
    f x - (α - 1 * α ^ 2 * (1 + (1 / 4 : ℝ)) / (2 * (n : ℝ))) *
        ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 <
      f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P)) := by
  intro n f g x α
  set a := (splitFirstCol d d P).1
  set B := (splitFirstCol d d P).2
  have ha_pos : 0 < ‖a‖ ^ 2 := lt_of_lt_of_le (by positivity) ha_low
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp ha_pos)
  have hunit := norm_sq_transpose_mulVec_unit_scale B ha_ne
  have hd_cast : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_cast : (n : ℝ) = 1 + (d : ℝ) := by simp [n]
  have hgap : (1 + (1 / 4 : ℝ)) * (n : ℝ) <
      ‖a‖ ^ 2 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 := by linarith
  have hPTa : (1 + (1 / 4 : ℝ)) * (n : ℝ) * ‖a‖ ^ 2 < ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 := by
    rw [splitFirstCol_transpose_mulVec_norm_sq P, hunit]; nlinarith
  have hgradx : gradient f x = x := by
    simpa only [sub_zero] using gradient_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
  obtain ⟨hZ1, hdir⟩ := lc1_empty_simplify f g x P
  have ha_def : (splitFirstCol d d P).1 = a := rfl
  have hMtx : WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) = (1 / (n : ℝ)) • a := by
    rw [hgradx, sketchMatrix_transpose_mulVec]
    exact congrArg ((1 / (n : ℝ)) • ·) (splitFirstCol_mulVec_single_zero P)
  have hZgrad : WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) =
      (1 / (n : ℝ)) • a := by rw [hZ1, Matrix.one_mulVec, hMtx]
  have hMZgrad : WithLp.toLp 2 (sketchMatrix P *ᵥ
      (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))) =
      (1 / (n : ℝ) ^ 2) • WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp) := by
    have hof : projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) =
        (1 / (n : ℝ)) • a.ofLp := congrArg WithLp.ofLp hZgrad
    rw [hof, sketchMatrix_mulVec, Matrix.mulVec_smul, smul_smul,
      show (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / (n : ℝ) ^ 2 by ring]
    ext j; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hjl : ((1 + (1 / 4 : ℝ)) / (n : ℝ)) *
      ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 <
      ‖WithLp.toLp 2 (sketchMatrix P *ᵥ
        (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))‖ ^ 2 := by
    rw [hZgrad, hMZgrad, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    have hlhs : ((1 + (1 / 4 : ℝ)) / (n : ℝ)) * ((1 / (n : ℝ)) ^ 2 * ‖a‖ ^ 2) =
        ((1 + (1 / 4 : ℝ)) * (n : ℝ) * ‖a‖ ^ 2) / (n : ℝ) ^ 4 := by field_simp
    have hrhs : (1 / (n : ℝ) ^ 2) ^ 2 * ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 / (n : ℝ) ^ 4 := by field_simp
    rw [hlhs, hrhs]; exact div_lt_div_of_pos_right hPTa (pow_pos hn_pos 4)
  refine ⟨hjl, ?_⟩
  rw [show α - 1 * α ^ 2 * (1 + (1 / 4 : ℝ)) / (2 * (n : ℝ)) = 0 by
    dsimp [α]; field_simp; ring, zero_mul, sub_zero]
  have hMtx_of : (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp = (1 / (n : ℝ)) • a.ofLp :=
    congrArg WithLp.ofLp hMtx
  have hMdir : WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P) =
      -((1 / (n : ℝ) ^ 2) • WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)) := by
    rw [hdir, hMtx_of, Matrix.mulVec_neg, sketchMatrix_mulVec, Matrix.mulVec_smul, smul_smul,
      show (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / (n : ℝ) ^ 2 by ring]; rfl
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P)
  have hf_exp : f (x + α • w) - f x = α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 :=
    half_norm_sq_add_sub x w α
  have hxw : ⟪x, w⟫_ℝ = -(1 / (n : ℝ) ^ 2) * ‖a‖ ^ 2 := by
    rw [hMdir, inner_neg_right, inner_smul_right, splitFirstCol_inner_single_zero_transpose,
      ha_def, real_inner_self_eq_norm_sq]; ring
  have hw_sq : ‖w‖ ^ 2 = (1 / (n : ℝ) ^ 4) * ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 := by
    rw [hMdir, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring_nf
  have hdiff : 0 < α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 := by
    rw [hxw, hw_sq, show α * (-(1 / (n : ℝ) ^ 2) * ‖a‖ ^ 2) +
        α ^ 2 / 2 * ((1 / (n : ℝ) ^ 4) * ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2) =
        (4 / (5 * (n : ℝ) ^ 3)) * α *
          (‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 - (1 + (1 / 4 : ℝ)) * (n : ℝ) * ‖a‖ ^ 2) by
      dsimp [α]; field_simp; ring]
    exact mul_pos (mul_pos (by positivity) (by dsimp [α]; positivity)) (sub_pos.mpr hPTa)
  linarith

private lemma lc1_standing (d : ℕ) (hd : 1 ≤ d) :
    let n := 1 + d
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ := Fin.elim0
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
    TauCeti.HasLipschitzGrad 1 f (gradient f) ∧ IsCompact (levelSet f g x) ∧
      x ∈ feasibleSet g ∧ HasActiveLICQ g 1 d x := by
  intro n f g x
  refine ⟨by simpa only [sub_zero] using
      hasLipschitzGrad_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)),
    by simpa only [sub_zero] using isCompact_levelSet_half_norm_sq_sub 0 (fun i ↦ i.elim0) x,
    by rw [mem_feasibleSet_iff]; intro i; exact i.elim0, ?_⟩
  rw [hasActiveLICQ_iff]
  have hcard : (activeSet g 1 x).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0)
  exact ⟨linearIndependent_empty_type, by omega⟩

/-- **Counterexample to Proposition 1's row-space JL step (`L460`)**. -/
theorem counterexample_row_space_jl_lc1 (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      1 ≤ d ∧ d < n ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsCompact (levelSet f g x) ∧
      x ∈ feasibleSet g ∧
      HasActiveLICQ g 1 d x ∧
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ‖WithLp.toLp 2 (sketchMatrix P *ᵥ
            (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))‖ ^ 2 ≤
            ((1 + (1 / 4 : ℝ)) / (n : ℝ)) *
              ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2} <
        1 - 2 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (n : ℝ)) := by
  obtain ⟨N, _, hN⟩ := exists_nat_exp_tail_lt (c := C₀ * (1 / 4 : ℝ) ^ 2) (by positivity)
  let d : ℕ := max 576 N
  let n : ℕ := 1 + d
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ := Fin.elim0
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
  have hd1 : 1 ≤ d := by omega
  have hrate : 3 ≤ ProbabilityTheory.johnsonConst * (1 / 4 : ℝ) ^ 2 * (d : ℝ) := by
    rw [ProbabilityTheory.johnsonConst_def]
    have : (576 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 576 N
    linarith
  obtain ⟨hG_meas, hG_prob⟩ := splitFirstCol_good_prob_gt_half hd1 (δ := 1 / 4)
    (by norm_num) (by norm_num) hrate
  obtain ⟨hfsmooth, hcomp, hfeas, hlicq⟩ := lc1_standing d hd1
  have hcompl := measureReal_compl_le_of_disjoint (μ := stdGaussianMatrix d n) hG_meas (S :=
    {P : Matrix (Fin d) (Fin n) ℝ |
      ‖WithLp.toLp 2 (sketchMatrix P *ᵥ
        (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))‖ ^ 2 ≤
        ((1 + (1 / 4 : ℝ)) / (n : ℝ)) *
          ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2})
    fun P hP hS ↦ not_le_of_gt (lc1_good_pair_refutes (by omega) P
      (by linarith [hP.1]) (by linarith [hP.2.2])).1 hS
  have hN_n : 4 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (n : ℝ)) < 1 / 4 := by
    simpa only [neg_mul] using hN n (by omega)
  refine ⟨d, n, f, g, x, hd1, by omega, hfsmooth, hcomp, hfeas, hlicq, ?_⟩
  linarith

/-- **Counterexample to Proposition 1 (`\label{Proposition:dec_obj}`, `L443`)**. -/
theorem counterexample_prop_dec_obj_lc1 (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ),
      1 ≤ d ∧ d < n ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsCompact (levelSet f g x) ∧
      x ∈ feasibleSet g ∧
      HasActiveLICQ g 1 d x ∧
      0 < α ∧
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P)) ≤
            f x - (α - 1 * α ^ 2 * (1 + (1 / 4 : ℝ)) / (2 * (n : ℝ))) *
              ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2} <
        1 - 2 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (n : ℝ)) := by
  obtain ⟨N, _, hN⟩ := exists_nat_exp_tail_lt (c := C₀ * (1 / 4 : ℝ) ^ 2) (by positivity)
  let d : ℕ := max 576 N
  let n : ℕ := 1 + d
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let g : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ := Fin.elim0
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
  let α : ℝ := 2 * (n : ℝ) / (1 + (1 / 4 : ℝ))
  have hd1 : 1 ≤ d := by omega
  have hrate : 3 ≤ ProbabilityTheory.johnsonConst * (1 / 4 : ℝ) ^ 2 * (d : ℝ) := by
    rw [ProbabilityTheory.johnsonConst_def]
    have : (576 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 576 N
    linarith
  obtain ⟨hG_meas, hG_prob⟩ := splitFirstCol_good_prob_gt_half hd1 (δ := 1 / 4)
    (by norm_num) (by norm_num) hrate
  obtain ⟨hfsmooth, hcomp, hfeas, hlicq⟩ := lc1_standing d hd1
  have hcompl := measureReal_compl_le_of_disjoint (μ := stdGaussianMatrix d n) hG_meas (S :=
    {P : Matrix (Fin d) (Fin n) ℝ |
      f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g 1 x P)) ≤
        f x - (α - 1 * α ^ 2 * (1 + (1 / 4 : ℝ)) / (2 * (n : ℝ))) *
          ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2})
    fun P hP hS ↦ not_le_of_gt (lc1_good_pair_refutes (by omega) P
      (by linarith [hP.1]) (by linarith [hP.2.2])).2 hS
  have hN_n : 4 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (n : ℝ)) < 1 / 4 := by
    simpa only [neg_mul] using hN n (by omega)
  refine ⟨d, n, f, g, x, α, hd1, by omega, hfsmooth, hcomp, hfeas, hlicq,
    by dsimp [α]; positivity, ?_⟩
  linarith

end Prop1Counterexamples

/-! ### 2. Counterexamples to Eq. and Proposition 2 -/

section Prop2Counterexamples

/-- **Counterexample to Eq.**: for every `C₀ > 0`, `m = d - 1`
active affine constraints fail the lower eigenvalue bound at `ε = 1/4` with probability below
`1 - 2 * exp (-C₀ * (1/4)² * d)`. -/
theorem counterexample_eq_eig_linear (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (d n m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
      (x : EuclideanSpace ℝ (Fin n)),
      1 ≤ d ∧ d < n ∧ 1 ≤ m ∧
      (∀ i : Fin m, IsAffineConstraint (g i)) ∧
      x ∈ feasibleSet g ∧
      HasActiveLICQ g 1 d x ∧
      (activeSet g 1 x).Nonempty ∧
      ∀ [Nonempty {i : Fin m // i ∈ activeSet g 1 x}],
        (TauCeti.Probability.stdGaussianMatrix d n).real
          {P : Matrix (Fin d) (Fin n) ℝ |
            ((d : ℝ) * (1 - (1 / 4 : ℝ)) / (n : ℝ) ^ 2) *
                (activeGram_isHermitian g 1 x).minEigenvalue ≤
              (projectedGram_isHermitian g 1 x P).minEigenvalue} <
          1 - 2 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (d : ℝ)) := by
  obtain ⟨N, hN16, hN⟩ := exists_nat_exp_tail_lt (c := C₀ * (1 / 4 : ℝ) ^ 2) (by positivity)
  let d : ℕ := N; let n : ℕ := d + 1; let m : ℕ := d - 1
  let idx : Fin m → Fin n := fun i ↦ ⟨i.1, by omega⟩
  let g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ y (idx i) - 0
  let x : EuclideanSpace ℝ (Fin n) := 0
  have hidx : Function.Injective idx := fun i j h ↦
    Fin.ext (by simpa [idx] using congrArg Fin.val h)
  have haff : ∀ i : Fin m, IsAffineConstraint (g i) := fun i ↦
    isAffineConstraint_coord_sub (idx i) 0
  have hgrad : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
      gradient (g i) y = EuclideanSpace.single (idx i) 1 := fun i y ↦ gradient_coord_sub _ 0 y
  have hfeas : x ∈ feasibleSet g := by rw [mem_feasibleSet_iff]; intro i; simp [g, x]
  have hact_univ : activeSet g 1 x = Finset.univ := by
    ext i; simp [mem_activeSet_iff, g, x]
  have hact_ne : (activeSet g 1 x).Nonempty := by
    rw [hact_univ]; exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlicq : HasActiveLICQ g 1 d x :=
    hasActiveLICQ_of_single_grad hidx (by omega) x fun i ↦ hgrad i x
  refine ⟨d, n, m, g, x, by omega, by omega, by omega, haff, hfeas, hlicq, hact_ne, ?_⟩
  intro instNe
  have hgram_one : activeGram g 1 x = 1 := by
    ext i j; rw [activeGram_def, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, activeGradMatrix_apply, hgrad]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single (idx i.1)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : idx i.1 ≠ idx j.1 := fun h ↦ hij (Subtype.ext (hidx h))
      by_cases hki : k = idx i.1 <;> simp [hki, hne.symm]
  have hmin_one : (activeGram_isHermitian g 1 x).minEigenvalue = 1 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr hgram_one (activeGram_isHermitian g 1 x)
      Matrix.isHermitian_one, Matrix.IsHermitian.minEigenvalue_one]
  let G : Matrix (Fin n) (Fin (d - 1)) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hG_eq : ∀ (r : Fin n) (c : {i : Fin m // i ∈ activeSet g 1 x}),
      activeGradMatrix g 1 x r c = G r c.1 := fun r c ↦ by
    simp only [activeGradMatrix_apply, hgrad, G, Matrix.of_apply, PiLp.single_apply]
    by_cases h : r.1 = c.1.1 <;> simp [h, idx, Fin.ext_iff]
  have hsub :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ((d : ℝ) * (1 - (1 / 4 : ℝ)) / (n : ℝ) ^ 2) *
            (activeGram_isHermitian g 1 x).minEigenvalue ≤
          (projectedGram_isHermitian g 1 x P).minEigenvalue} ⊆
      {P : Matrix (Fin d) (Fin n) ℝ |
        ∀ w : Fin (d - 1) → ℝ,
          (1 / 2 : ℝ) * (d : ℝ) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
            ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2} := by
    intro P hP w
    rw [hmin_one, mul_one] at hP
    let w' : {i : Fin m // i ∈ activeSet g 1 x} → ℝ := fun c ↦ w c.1
    have hquad := (projectedGram_isHermitian g 1 x P).minEigenvalue_mul_dotProduct_le w'
    have hGw : ∀ r : Fin n, (G *ᵥ w) r = if h : r.1 < m then w ⟨r.1, h⟩ else 0 := fun r ↦ by
      simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases hr : r.1 < m
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro j _ hj; simp [show r.1 ≠ j.1 from fun hv ↦ hj (Fin.ext hv.symm)]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      · simp only [hr, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show r.1 ≠ j.1 from fun hv ↦ hr (hv ▸ j.2)]
    have hw'_dot : w' ⬝ᵥ w' = ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 := by
      have hsum_m : w' ⬝ᵥ w' = ∑ j : Fin m, w j ^ 2 := by
        change (∑ c : {i : Fin m // i ∈ activeSet g 1 x}, w c.1 * w c.1) = _
        rw [Finset.sum_coe_sort (activeSet g 1 x) (fun j ↦ w j * w j), hact_univ]
        exact Finset.sum_congr rfl fun j _ ↦ (sq (w j)).symm
      rw [hsum_m, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r.1 < m)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.1 < m), (G *ᵥ w) r ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hnot : ¬ r.1 < m := (Finset.mem_filter.mp hr).2
          simp [hGw r, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        fun r hr ↦ by simp [hGw r, (Finset.mem_filter.mp hr).2]
    have hPGw : w' ⬝ᵥ (projectedGram g 1 x P *ᵥ w') =
        (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 := by
      rw [projectedGram_eq_smul_gram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      have hmul : (P * activeGradMatrix g 1 x) *ᵥ w' = (P * G) *ᵥ w := by
        ext r; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        calc ∑ c : {i : Fin m // i ∈ activeSet g 1 x},
                (∑ k : Fin n, P r k * activeGradMatrix g 1 x k c) * w c.1
            = ∑ j ∈ activeSet g 1 x, (∑ k : Fin n, P r k * G k j) * w j := by
                rw [← Finset.sum_coe_sort (activeSet g 1 x)
                  (fun j ↦ (∑ k : Fin n, P r k * G k j) * w j)]
                exact Finset.sum_congr rfl fun c _ ↦ by
                  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hG_eq k c]
          _ = ∑ j : Fin m, (∑ k : Fin n, P r k * G k j) * w j := by rw [hact_univ]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, hmul, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, ← sq, Real.norm_eq_abs, sq_abs]
    rw [hw'_dot, hPGw] at hquad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlow := (mul_le_mul_of_nonneg_right hP (sq_nonneg _)).trans hquad
    have hmul_n2 := mul_le_mul_of_nonneg_left hlow (pow_nonneg hn_pos.le 2)
    rw [show (n : ℝ) ^ 2 * (((d : ℝ) * (1 - (1 / 4 : ℝ)) / (n : ℝ) ^ 2) *
        ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2) = (3 / 4 : ℝ) * (d : ℝ) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 by
      field_simp; ring, show (n : ℝ) ^ 2 * ((1 / (n : ℝ) ^ 2) *
        ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2) = ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 by
      field_simp] at hmul_n2
    have : 0 ≤ (d : ℝ) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 := by positivity
    linarith
  have hsharp := measureReal_subspace_embedding_sub_one_le (d := d) (n := n) (by omega) (by omega)
  have hmeas_le : (stdGaussianMatrix d n).real _ ≤ 4 / (d : ℝ) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hsharp
  have hd16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hN16
  have h4d : 4 / (d : ℝ) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hN_d : 4 * Real.exp (-C₀ * (1 / 4 : ℝ) ^ 2 * (d : ℝ)) < 1 / 4 := by
    simpa only [neg_mul] using hN d le_rfl
  linarith

private lemma lc2_good_pair_refutes {d : ℕ} (hd : 6 ≤ d)
    (P : Matrix (Fin d) (Fin (1 + d)) ℝ)
    (ha_low : (7 / 8 : ℝ) * (d : ℝ) ≤ ‖(splitFirstCol d d P).1‖ ^ 2)
    (ha_high : ‖(splitFirstCol d d P).1‖ ^ 2 ≤ (9 / 8 : ℝ) * (d : ℝ))
    (hB_low : (7 / 8 : ℝ) * (d : ℝ) ≤
      ‖WithLp.toLp 2 ((splitFirstCol d d P).2ᵀ *ᵥ
        (‖(splitFirstCol d d P).1‖⁻¹ • (splitFirstCol d d P).1).ofLp)‖ ^ 2) :
    let n := 1 + d
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y ↦ y (Fin.castAdd d 0) - 1
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
    let α : ℝ := 2 * (1 - (1 / 5 : ℝ)) / (1 + (1 / 5 : ℝ))
    ∀ [Nonempty {i : Fin 1 // i ∈ activeSet g 1 x}],
      f x - ((d : ℝ) / (n : ℝ)) *
          (α - 1 * α ^ 2 * (1 + (1 / 5 : ℝ)) /
            (2 * (1 - (1 / 5 : ℝ)) * (activeGram_isHermitian g 1 x).minEigenvalue)) *
          ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g 1 x P))‖ ^ 2 <
        f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g 1 x P)) := by
  intro n f g x α instNe
  set a := (splitFirstCol d d P).1; set B := (splitFirstCol d d P).2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : 0 < ‖a‖ ^ 2 := lt_of_lt_of_le (by positivity) ha_low
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp ha_pos)
  have hgradf : gradient f x = x := by
    simpa only [sub_zero] using gradient_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
  have hgradg : ∀ i : Fin 1, ∀ y : EuclideanSpace ℝ (Fin n), gradient (g i) y = x := fun _ y ↦
    gradient_coord_sub (Fin.castAdd d 0) 1 y
  have hact_gram : activeGram g 1 x = 1 := by
    ext i j; have hij := Subsingleton.elim i j; subst hij
    rw [activeGram_def, Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.transpose_apply, activeGradMatrix_apply, hgradg]
    have hx_norm : ‖x‖ ^ 2 = 1 := by simp [x, PiLp.norm_single]
    rw [← hx_norm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
  have hmin_one : (activeGram_isHermitian g 1 x).minEigenvalue = 1 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr hact_gram (activeGram_isHermitian g 1 x)
      Matrix.isHermitian_one, Matrix.IsHermitian.minEigenvalue_one]
  rw [hmin_one, show α - 1 * α ^ 2 * (1 + (1 / 5 : ℝ)) / (2 * (1 - (1 / 5 : ℝ)) * 1) = 0 by
    dsimp [α]; norm_num, mul_zero, zero_mul, sub_zero]
  have hPG_eq : (sketchMatrix P)ᵀ * activeGradMatrix g 1 x =
      Matrix.of fun i _ ↦ (1 / (n : ℝ)) * a i := by
    ext i c
    simp only [Matrix.mul_apply, sketchMatrix_def, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, activeGradMatrix_apply, hgradg, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castAdd d 0)]
    · simp [x, a, splitFirstCol, n]
    · intro k _ hk; simp [x, hk]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hprojGram : projectedGram g 1 x P = Matrix.of fun _ _ ↦ ‖a‖ ^ 2 / (n : ℝ) ^ 2 := by
    ext i j; rw [projectedGram_eq_transpose_mul, Matrix.mul_apply, hPG_eq]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨c0⟩ := instNe
  have ha2 : ‖a‖ ^ 2 ≠ 0 := ha_pos.ne'
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hn_pos 2).ne'
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hprojGram_inv : (projectedGram g 1 x P)⁻¹ =
      Matrix.of fun _ _ ↦ (n : ℝ) ^ 2 / ‖a‖ ^ 2 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [Matrix.mul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, hprojGram,
      sum_subsingleton c0]
    simp only [Matrix.of_apply]; field_simp
  have hlam : lagrangeMultiplier f g 1 x P = fun _ ↦ -1 := by
    ext c
    have hrhs : (((activeGradMatrix g 1 x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ
        (gradient f x).ofLp) = fun _ ↦ ‖a‖ ^ 2 / (n : ℝ) ^ 2 := by
      ext c'; rw [← Matrix.mulVec_mulVec, hgradf, sketchMatrix_transpose_mulVec]
      have hPx : P *ᵥ x.ofLp = a.ofLp := congrArg WithLp.ofLp (splitFirstCol_mulVec_single_zero P)
      have hGtM : (activeGradMatrix g 1 x)ᵀ * sketchMatrix P =
          (Matrix.of fun i _ ↦ (1 / (n : ℝ)) * a i)ᵀ := by
        rw [← hPG_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hPx, hGtM]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [lagrangeMultiplier_def, Pi.neg_apply, hrhs, hprojGram_inv]
    simp only [Matrix.mulVec, dotProduct, sum_subsingleton c0, Matrix.of_apply]; field_simp
  have hposPart : posPartVec (-lagrangeMultiplier f g 1 x P) = fun _ ↦ 1 := by
    ext c; simp [posPartVec_apply, hlam]
  have hdir : dirLC2 f g 1 x P = -(((d : ℝ) / ‖a‖ ^ 2) • a.ofLp) := by
    ext i
    rw [dirLC2_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, hposPart, hPG_eq, hprojGram_inv]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, sum_subsingleton c0, Matrix.of_apply]
    field_simp
  have hMdir : WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g 1 x P) =
      -((d : ℝ) / ((n : ℝ) * ‖a‖ ^ 2)) • WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp) := by
    rw [hdir, Matrix.mulVec_neg, sketchMatrix_mulVec, Matrix.mulVec_smul, smul_smul,
      show (1 / (n : ℝ)) * ((d : ℝ) / ‖a‖ ^ 2) = (d : ℝ) / ((n : ℝ) * ‖a‖ ^ 2) by ring]
    ext j; simp
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g 1 x P)
  have hf_exp : f (x + α • w) - f x = α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 :=
    half_norm_sq_add_sub x w α
  have ha_def : (splitFirstCol d d P).1 = a := rfl
  have hxw : ⟪x, w⟫_ℝ = -(d : ℝ) / (n : ℝ) := by
    rw [hMdir, inner_smul_right, splitFirstCol_inner_single_zero_transpose, ha_def,
      real_inner_self_eq_norm_sq]
    field_simp
  have hw_sq : ‖w‖ ^ 2 = ((d : ℝ) / (n : ℝ)) ^ 2 *
      (1 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 / ‖a‖ ^ 2) := by
    have hsplit_norm : ‖WithLp.toLp 2 (Pᵀ *ᵥ a.ofLp)‖ ^ 2 =
        ‖a‖ ^ 2 * (‖a‖ ^ 2 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2) := by
      rw [splitFirstCol_transpose_mulVec_norm_sq P, norm_sq_transpose_mulVec_unit_scale B ha_ne]
      ring
    rw [hMdir, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), mul_pow,
      hsplit_norm]; field_simp
  have hratio : (3 / 2 : ℝ) < ((d : ℝ) / (n : ℝ)) *
      (1 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 / ‖a‖ ^ 2) := by
    have hdiv : (7 / 9 : ℝ) ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 / ‖a‖ ^ 2 :=
      (le_div_iff₀ ha_pos).mpr (by linarith)
    have hdn : (27 / 32 : ℝ) < (d : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : (n : ℝ) = 1 + (d : ℝ) := by simp [n]
      linarith
    nlinarith
  have hdiff : 0 < α * ⟪x, w⟫_ℝ + α ^ 2 / 2 * ‖w‖ ^ 2 := by
    rw [hxw, hw_sq, show α = 4 / 3 by dsimp [α]; norm_num]
    have hdn_pos : 0 < (d : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
    rw [show (4 / 3 : ℝ) * (-(d : ℝ) / (n : ℝ)) + (4 / 3 : ℝ) ^ 2 / 2 * (((d : ℝ) / (n : ℝ)) ^ 2 *
        (1 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 / ‖a‖ ^ 2)) =
        (4 / 3 : ℝ) * ((d : ℝ) / (n : ℝ)) * (-1 + (2 / 3 : ℝ) * ((d : ℝ) / (n : ℝ)) *
          (1 + ‖WithLp.toLp 2 (Bᵀ *ᵥ (‖a‖⁻¹ • a).ofLp)‖ ^ 2 / ‖a‖ ^ 2)) by ring]
    exact mul_pos (mul_pos (by norm_num) hdn_pos) (by linarith)
  exact sub_pos.mp (hf_exp.symm ▸ hdiff)

/-- **Counterexample to Proposition 2 (`\label{Proposition:obj_dec_2}`, `L480`)**. -/
theorem counterexample_prop_dec_obj_lc2 (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ),
      1 ≤ d ∧ d < n ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsCompact (levelSet f g x) ∧
      (∀ i : Fin 1, IsAffineConstraint (g i)) ∧
      x ∈ feasibleSet g ∧
      HasActiveLICQ g 1 d x ∧
      (activeSet g 1 x).Nonempty ∧
      0 < α ∧
      ∀ [Nonempty {i : Fin 1 // i ∈ activeSet g 1 x}],
        (TauCeti.Probability.stdGaussianMatrix d n).real
          {P : Matrix (Fin d) (Fin n) ℝ |
            f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g 1 x P)) ≤
              f x - ((d : ℝ) / (n : ℝ)) *
                (α - 1 * α ^ 2 * (1 + (1 / 5 : ℝ)) /
                  (2 * (1 - (1 / 5 : ℝ)) * (activeGram_isHermitian g 1 x).minEigenvalue)) *
                ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g 1 x P))‖ ^ 2} <
          1 - 2 * Real.exp (-C₀ * (1 / 5 : ℝ) ^ 2 * (n : ℝ)) -
            2 * Real.exp (-C₀ * (1 / 5 : ℝ) ^ 2 * (d : ℝ)) := by
  obtain ⟨N, _, hN⟩ := exists_nat_exp_tail_lt (c := C₀ * (1 / 5 : ℝ) ^ 2) (by positivity)
  let d : ℕ := max 2304 N; let n : ℕ := 1 + d
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y ↦ y (Fin.castAdd d 0) - 1
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (Fin.castAdd d 0) 1
  let α : ℝ := 2 * (1 - (1 / 5 : ℝ)) / (1 + (1 / 5 : ℝ))
  have hd1 : 1 ≤ d := by omega
  have hfsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    simpa only [sub_zero] using hasLipschitzGrad_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n))
  have haff : ∀ i : Fin 1, IsAffineConstraint (g i) := fun _ ↦
    isAffineConstraint_coord_sub (Fin.castAdd d 0) 1
  have hcont_g : ∀ i : Fin 1, Continuous (g i) := fun _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (Fin.castAdd d 0)).sub continuous_const
  have hcomp : IsCompact (levelSet f g x) := by
    simpa only [sub_zero] using isCompact_levelSet_half_norm_sq_sub 0 hcont_g x
  have hfeas : x ∈ feasibleSet g := by rw [mem_feasibleSet_iff]; intro _; simp [g, x]
  have hgradg : ∀ i : Fin 1, gradient (g i) x = EuclideanSpace.single (Fin.castAdd d 0) 1 :=
    fun _ ↦ gradient_coord_sub (Fin.castAdd d 0) 1 x
  have hact_univ : activeSet g 1 x = Finset.univ := by
    ext i; rw [Fin.eq_zero i]; simp [mem_activeSet_iff, g, x]
  have hact_ne : (activeSet g 1 x).Nonempty := by rw [hact_univ]; exact ⟨0, Finset.mem_univ 0⟩
  have hlicq : HasActiveLICQ g 1 d x :=
    hasActiveLICQ_of_single_grad (fun i j _ ↦ Subsingleton.elim i j) (by omega) x hgradg
  refine ⟨d, n, f, g, x, α, hd1, by omega, hfsmooth, hcomp, haff, hfeas, hlicq, hact_ne,
    by dsimp [α]; norm_num, ?_⟩
  intro instNe
  have hrate : 3 ≤ ProbabilityTheory.johnsonConst * (1 / 8 : ℝ) ^ 2 * (d : ℝ) := by
    rw [ProbabilityTheory.johnsonConst_def]
    have : (2304 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 2304 N
    linarith
  obtain ⟨hG_meas, hG_prob⟩ := splitFirstCol_good_prob_gt_half hd1 (δ := 1 / 8)
    (by norm_num) (by norm_num) hrate
  have hcompl := measureReal_compl_le_of_disjoint (μ := stdGaussianMatrix d n) hG_meas (S :=
    {P : Matrix (Fin d) (Fin n) ℝ |
      f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g 1 x P)) ≤
        f x - ((d : ℝ) / (n : ℝ)) *
          (α - 1 * α ^ 2 * (1 + (1 / 5 : ℝ)) /
            (2 * (1 - (1 / 5 : ℝ)) * (activeGram_isHermitian g 1 x).minEigenvalue)) *
          ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g 1 x P))‖ ^ 2})
    fun P hP hS ↦ not_le_of_gt (lc2_good_pair_refutes (by omega) P
      (by linarith [hP.1]) (by linarith [hP.2.1]) (by linarith [hP.2.2])) hS
  have hN_d : 4 * Real.exp (-C₀ * (1 / 5 : ℝ) ^ 2 * (d : ℝ)) < 1 / 4 := by
    simpa only [neg_mul] using hN d (le_max_right _ _)
  have hN_n : 2 * Real.exp (-C₀ * (1 / 5 : ℝ) ^ 2 * (n : ℝ)) ≤
      2 * Real.exp (-C₀ * (1 / 5 : ℝ) ^ 2 * (d : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
    nlinarith
  linarith

end Prop2Counterexamples

/-! ### 3. Counterexample to the Termination KKT Step (`L750`, `L1511`) -/

section KKTTerminationCounterexample

private lemma injective_mulVec_iff_det_transpose_mul_ne_zero {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (B : Matrix (Fin d) κ ℝ) :
    Function.Injective B.mulVec ↔ (Bᵀ * B).det ≠ 0 := by
  have hker : ∀ v : κ → ℝ, (Bᵀ * B) *ᵥ v = 0 ↔ B *ᵥ v = 0 := fun v ↦ by
    constructor <;> intro hv
    · have hdot : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      have hnorm : ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot.symm.trans
          (by rw [hv, dotProduct_zero])
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    · rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  constructor
  · intro hinj hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hinj (by rw [(hker v).mp hv_zero, Matrix.mulVec_zero]))
  · intro hdet u v huv
    have hdiff : (Bᵀ * B) *ᵥ (u - v) = 0 :=
      (hker (u - v)).mpr (by rw [Matrix.mulVec_sub, huv, sub_self])
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u - v, sub_ne_zero.mpr hne, hdiff⟩)

private lemma starProjection_orthogonal_range_eq {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin d) κ ℝ) (hB : Function.Injective B.mulVec) (c : EuclideanSpace ℝ (Fin d)) :
    ((LinearMap.range B.toEuclideanLin)ᗮ).starProjection c =
      WithLp.toLp 2 ((1 - B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ c.ofLp) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range B.toEuclideanLin
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((1 - B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ c.ofLp)
  have hdet : IsUnit (Bᵀ * B).det :=
    isUnit_iff_ne_zero.mpr ((injective_mulVec_iff_det_transpose_mul_ne_zero B).mp hB)
  have hy_orth : y ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
    have hBy : Bᵀ *ᵥ y.ofLp = 0 := by
      change Bᵀ *ᵥ ((1 - B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ c.ofLp) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mul_assoc B (Bᵀ * B)⁻¹ Bᵀ, ← Matrix.mul_assoc Bᵀ B,
        ← Matrix.mul_assoc (Bᵀ * B) (Bᵀ * B)⁻¹ Bᵀ,
        Matrix.mul_nonsing_inv (Bᵀ * B) hdet, Matrix.one_mul, sub_self]
    have hdot : (B *ᵥ u.ofLp) ⬝ᵥ y.ofLp = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBy,
        dotProduct_comm, dotProduct_zero]
    rw [real_inner_comm]
    change ⟪WithLp.toLp 2 (B *ᵥ u.ofLp), y⟫_ℝ = 0
    rw [PiLp.inner_apply]
    simpa only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot
  have hcy_mem : c - y ∈ W := by
    refine ⟨WithLp.toLp 2 ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ c.ofLp)), ?_⟩; ext i
    change (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ c.ofLp))) i =
      c i - ((1 - B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ c.ofLp) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]; simp [sub_sub_cancel]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_orth fun w hw ↦
    real_inner_comm w (c - y) ▸ (Submodule.mem_orthogonal' W _).mp hw (c - y) hcy_mem

/-- **Counterexample to the KKT termination step (`L750`, `L1511`)**. -/
theorem counterexample_kkt_termination_step (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (d n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      2 ≤ d ∧ d < n ∧ m < d ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsCompact (levelSet f g x) ∧
      (∀ i : Fin m, IsAffineConstraint (g i)) ∧
      x ∈ feasibleSet g ∧
      HasActiveLICQ g 1 d x ∧
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          Real.sqrt ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) *
              ‖gradient f x +
                WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)‖ ≤
            ‖WithLp.toLp 2
              (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖} <
        1 - 2 * Real.exp (-C₀ * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) := by
  obtain ⟨N, hN16, hN⟩ := exists_nat_exp_tail_lt (c := C₀ * (1 / 2 : ℝ) ^ 2) (by positivity)
  let m : ℕ := N - 1; let d : ℕ := 1 + m; let n : ℕ := d + 1
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - e0‖ ^ 2 / 2
  let idx : Fin m → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ y (idx i) - 0
  let x : EuclideanSpace ℝ (Fin n) := 0
  have hidx : Function.Injective idx := fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp only [idx] at this; omega)
  have hfsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) :=
    hasLipschitzGrad_half_norm_sq_sub e0
  have haff : ∀ i : Fin m, IsAffineConstraint (g i) := fun i ↦
    isAffineConstraint_coord_sub (idx i) 0
  have hcont_g : ∀ i : Fin m, Continuous (g i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (idx i)).sub continuous_const
  have hcomp : IsCompact (levelSet f g x) := isCompact_levelSet_half_norm_sq_sub e0 hcont_g x
  have hfeas : x ∈ feasibleSet g := by rw [mem_feasibleSet_iff]; intro i; simp [g, x]
  have hgradf : gradient f x = -e0 := by simpa [f, x] using gradient_half_norm_sq_sub e0 0
  have hgradg : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
      gradient (g i) y = EuclideanSpace.single (idx i) 1 := fun i y ↦ gradient_coord_sub _ 0 y
  have hact_univ : activeSet g 1 x = Finset.univ := by ext i; simp [mem_activeSet_iff, g, x]
  have hlicq : HasActiveLICQ g 1 d x :=
    hasActiveLICQ_of_single_grad hidx (by omega) x fun i ↦ hgradg i x
  refine ⟨d, n, m, f, g, x, by omega, by omega, by omega, hfsmooth, hcomp, haff, hfeas, hlicq, ?_⟩
  let Q : Matrix (Fin n) (Fin (1 + m)) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hQQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨j₁.1, by omega⟩]
      · simp
      · intro r _ hr; simp [show r.1 ≠ j₁.1 from fun hv ↦ hr (Fin.ext hv)]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : r.1 = j₁.1
      · simp [h1, show j₁.1 ≠ j₂.1 from fun h2 ↦ h (Fin.ext h2)]
      · simp [h1]
  let splitSub : Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ :=
    fun P ↦ splitFirstCol d m (P * Q)
  have hPQ_apply : ∀ (P : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin (1 + m)),
      (P * Q) i j = P i ⟨j.1, by omega⟩ := fun P i j ↦ by
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp
    · intro r _ hr; simp [show r.1 ≠ j.1 from fun hv ↦ hr (Fin.ext hv)]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  let projMat (B : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    1 - B * (Bᵀ * B)⁻¹ * Bᵀ
  let E_pair : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ) :=
    {p | Function.Injective p.2.mulVec → 4 ≤ ‖WithLp.toLp 2 (projMat p.2 *ᵥ p.1.ofLp)‖ ^ 2}
  have hE_meas : MeasurableSet E_pair := by
    have hInj : MeasurableSet {B : Matrix (Fin d) (Fin m) ℝ | Function.Injective B.mulVec} := by
      have heq : {B : Matrix (Fin d) (Fin m) ℝ | Function.Injective B.mulVec} =
          {B | (Bᵀ * B).det ≠ 0} := by
        ext B; exact injective_mulVec_iff_det_transpose_mul_ne_zero B
      exact heq ▸
        ((Continuous.matrix_det (by fun_prop)).measurable (measurableSet_singleton 0)).compl
    have hproj_meas : Measurable projMat := by
      have hBt : Measurable (fun B : Matrix (Fin d) (Fin m) ℝ ↦ Bᵀ) :=
        continuous_id.matrix_transpose.measurable
      have hinv : Measurable (fun B : Matrix (Fin d) (Fin m) ℝ ↦ (Bᵀ * B)⁻¹) :=
        TauCeti.measurable_matrix_inv.comp (continuous_id.matrix_transpose.matrix_mul
          continuous_id).measurable
      have hmul2 : Measurable (fun B : Matrix (Fin d) (Fin m) ℝ ↦ B * (Bᵀ * B)⁻¹ * Bᵀ) :=
        TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
          (measurable_id.prodMk hinv)).prodMk hBt)
      exact (continuous_const.sub continuous_id).measurable.comp hmul2
    have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ ↦
        ‖WithLp.toLp 2 (projMat p.2 *ᵥ p.1.ofLp)‖ ^ 2) := by
      have hsq : ∀ p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ,
          ‖WithLp.toLp 2 (projMat p.2 *ᵥ p.1.ofLp)‖ ^ 2 =
            ∑ i : Fin d, (∑ j : Fin d, projMat p.2 i j * p.1 j) ^ 2 := fun p ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [hsq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply.comp (hproj_meas.comp measurable_snd)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
            measurable_fst))).pow_const 2
    have heq : E_pair = (Prod.snd ⁻¹' {B | Function.Injective B.mulVec})ᶜ ∪
        {p | 4 ≤ ‖WithLp.toLp 2 (projMat p.2 *ᵥ p.1.ofLp)‖ ^ 2} := by
      ext p; simp [E_pair, imp_iff_not_or]
    exact heq ▸ (hInj.preimage measurable_snd).compl.union
      (measurableSet_le measurable_const hnorm)
  have hS_sub :
      {P : Matrix (Fin d) (Fin n) ℝ |
        Real.sqrt ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) *
            ‖gradient f x +
              WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)‖ ≤
          ‖WithLp.toLp 2
            (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖} ⊆
      splitSub ⁻¹' E_pair := by
    intro P hP hB_inj
    let c := (splitSub P).1; let B := (splitSub P).2
    change 4 ≤ ‖WithLp.toLp 2 (projMat B *ᵥ c.ofLp)‖ ^ 2
    have hc_eq : c = WithLp.toLp 2 (P *ᵥ e0.ofLp) := by
      ext i
      change (P * Q) i (Fin.castAdd m 0) = (P *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) i
      rw [hPQ_apply, Matrix.mulVec_single_one, Matrix.col_apply]; rfl
    let eAct : Fin m ≃ {i : Fin m // i ∈ activeSet g 1 x} :=
      { toFun := fun k ↦ ⟨k, by simp [hact_univ]⟩, invFun := fun k ↦ k.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let B' : Matrix (Fin d) {i : Fin m // i ∈ activeSet g 1 x} ℝ := P * activeGradMatrix g 1 x
    have hB'_eq : B' = B.submatrix id eAct.symm := by
      ext i k
      simp only [B', Matrix.mul_apply, activeGradMatrix_apply, hgradg, Matrix.submatrix_apply,
        id_eq, eAct, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_eq_single (idx k.1)]
      · simp only [PiLp.ofLp_single, Pi.single_eq_same, mul_one]
        change P i (idx k.1) = (P * Q) i (Fin.natAdd 1 k.1)
        rw [hPQ_apply]
        exact congrArg (P i) (Fin.ext (by simp [idx]; omega))
      · intro r _ hr; simp [hr]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    have hB'_inj : Function.Injective B'.mulVec := fun u v huv ↦ by
      have hu : B *ᵥ (u ∘ eAct) = B *ᵥ (v ∘ eAct) := by
        ext i; have hi := congrFun huv i
        simp only [Matrix.mulVec, dotProduct, hB'_eq, Matrix.submatrix_apply, id_eq] at hi ⊢
        simpa [Function.comp_apply] using
          (Fintype.sum_equiv eAct (fun j ↦ B i j * u (eAct j))
            (fun r : {i : Fin m // i ∈ activeSet g 1 x} ↦ B i r.1 * u r) (fun _ ↦ rfl)).trans
            (hi.trans (Fintype.sum_equiv eAct (fun j ↦ B i j * v (eAct j))
              (fun r : {i : Fin m // i ∈ activeSet g 1 x} ↦ B i r.1 * v r) (fun _ ↦ rfl)).symm)
      ext k; exact congrFun (hB_inj hu) k.1
    have hB'det : IsUnit (B'ᵀ * B').det :=
      isUnit_iff_ne_zero.mpr ((injective_mulVec_iff_det_transpose_mul_ne_zero B').mp hB'_inj)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hPG_inv : (projectedGram g 1 x P)⁻¹ = (n : ℝ) ^ 2 • (B'ᵀ * B')⁻¹ := by
      rw [projectedGram_eq_smul_gram]; refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hB'det,
        show (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = 1 by field_simp, one_smul]
    have hM_G : (sketchMatrix P)ᵀ * activeGradMatrix g 1 x = (1 / (n : ℝ)) • B' := by
      rw [sketchMatrix_def, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul]
    have hG_M : (activeGradMatrix g 1 x)ᵀ * sketchMatrix P = (1 / (n : ℝ)) • B'ᵀ := by
      rw [sketchMatrix_def, Matrix.mul_smul, Matrix.transpose_mul]
    have hprojZ_eq : projZ g 1 x P = 1 - B' * (B'ᵀ * B')⁻¹ * B'ᵀ := by
      rw [projZ_def, Matrix.mul_assoc ((sketchMatrix P)ᵀ * activeGradMatrix g 1 x *
        (projectedGram g 1 x P)⁻¹), hM_G, hG_M, hPG_inv]
      congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      convert one_smul ℝ (B' * (B'ᵀ * B')⁻¹ * B'ᵀ)
      field_simp
    have hMgrad : (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp = -(1 / (n : ℝ)) • c.ofLp := by
      rw [hgradf, sketchMatrix_transpose_mulVec, hc_eq]
      change (1 / (n : ℝ)) • (P *ᵥ (-e0.ofLp)) = -(1 / (n : ℝ)) • (P *ᵥ e0.ofLp)
      rw [Matrix.mulVec_neg, smul_neg, neg_smul]
    have hrange : LinearMap.range B'.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
      ext v; simp only [LinearMap.mem_range, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      constructor <;> rintro ⟨u, hu⟩
      · refine ⟨WithLp.toLp 2 (u.ofLp ∘ eAct), ?_⟩; rw [← hu]; ext i
        simp only [Matrix.mulVec, dotProduct, hB'_eq, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv eAct (fun j ↦ B i j * (u.ofLp ∘ eAct) j)
          (fun r : {i : Fin m // i ∈ activeSet g 1 x} ↦ B i (eAct.symm r) * u.ofLp r)
          (fun j ↦ by simp)
      · refine ⟨WithLp.toLp 2 (u.ofLp ∘ eAct.symm), ?_⟩; rw [← hu]; ext i
        simp only [Matrix.mulVec, dotProduct, hB'_eq, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv eAct.symm
          (fun r : {i : Fin m // i ∈ activeSet g 1 x} ↦
            B i (eAct.symm r) * (u.ofLp ∘ eAct.symm) r)
          (fun j ↦ B i j * u.ofLp j) (fun _ ↦ rfl)
    have hW_eq : WithLp.toLp 2 ((1 - B' * (B'ᵀ * B')⁻¹ * B'ᵀ) *ᵥ c.ofLp) =
        WithLp.toLp 2 (projMat B *ᵥ c.ofLp) := by
      rw [← starProjection_orthogonal_range_eq B' hB'_inj c,
        ← starProjection_orthogonal_range_eq B hB_inj c]
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
      · rw [hrange]; exact Submodule.starProjection_apply_mem _ c
      · rw [hrange] at hw
        exact real_inner_comm w _ ▸ (Submodule.mem_orthogonal' _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal c) w hw
    have hnormZ :
        ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 =
        (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (projMat B *ᵥ c.ofLp)‖ ^ 2 := by
      rw [hprojZ_eq, hMgrad, Matrix.mulVec_smul]
      change ‖(-(1 / (n : ℝ))) •
        WithLp.toLp 2 ((1 - B' * (B'ᵀ * B')⁻¹ * B'ᵀ) *ᵥ c.ofLp)‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), mul_pow, hW_eq]
      ring_nf
    have hgrad_lower : 1 ≤ ‖gradient f x +
        WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)‖ := by
      let v := gradient f x + WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)
      have hv_coord : v ⟨0, by omega⟩ = -1 := by
        have hG0 :
            (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P) ⟨0, by omega⟩ = 0 := by
          simp only [Matrix.mulVec, dotProduct, activeGradMatrix_apply, hgradg]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [PiLp.ofLp_single, Pi.single_apply]
          split_ifs with h
          · exact absurd (congrArg Fin.val h) (by simp [idx])
          · exact zero_mul _
        change (gradient f x) ⟨0, by omega⟩ +
          (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P) ⟨0, by omega⟩ = -1
        rw [hgradf, hG0, add_zero]; simp [e0]
      have hsq : 1 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (by rw [hv_coord]; norm_num : 1 ≤ ‖v ⟨0, by omega⟩‖ ^ 2).trans
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖v i‖)) (Finset.mem_univ _))
      nlinarith [norm_nonneg v]
    have hP_sq : ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) ≤
        ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
      have hP' : Real.sqrt ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) *
          ‖gradient f x +
            WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)‖ ≤
          ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ := hP
      have h1 : Real.sqrt ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) ≤
          ‖WithLp.toLp 2 (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ := by
        linarith [hP', mul_le_mul_of_nonneg_left hgrad_lower
          (Real.sqrt_nonneg ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2))]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [hnormZ] at hP_sq
    have hmul_n2 := mul_le_mul_of_nonneg_left hP_sq (pow_nonneg hn_pos.le 2)
    rw [show (n : ℝ) ^ 2 * ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) = (d : ℝ) / 2 by
        field_simp; ring,
      show (n : ℝ) ^ 2 * ((1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (projMat B *ᵥ c.ofLp)‖ ^ 2) =
        ‖WithLp.toLp 2 (projMat B *ᵥ c.ofLp)‖ ^ 2 by field_simp] at hmul_n2
    have : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 16 ≤ d)
    linarith
  have hB_ae : ∀ᵐ B ∂stdGaussianMatrix d m, Function.Injective B.mulVec := by
    rw [ae_iff]; exact measure_not_injective_mulVec_stdGaussianMatrix_eq_zero (by omega)
  have hslice_ae : ∀ᵐ B ∂stdGaussianMatrix d m,
      (stdGaussian (EuclideanSpace ℝ (Fin d))) {c | (c, B) ∈ E_pair} ≤ ENNReal.ofReal (1 / 4) := by
    filter_upwards [hB_ae] with B hB
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range B.toEuclideanLin
    have hBlin_inj : Function.Injective B.toEuclideanLin := fun u v huv ↦
      WithLp.ofLp_injective 2 (hB (congrArg WithLp.ofLp huv))
    have hW_dim : Module.finrank ℝ W = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
      rwa [LinearMap.ker_eq_bot.mpr hBlin_inj, finrank_bot, add_zero,
        finrank_euclideanSpace_fin] at hrn
    have hWorth_dim : Module.finrank ℝ Wᗮ = 1 := by
      have horth := Submodule.finrank_add_finrank_orthogonal W
      rw [hW_dim, finrank_euclideanSpace_fin] at horth; omega
    have hslice_eq : {c : EuclideanSpace ℝ (Fin d) | (c, B) ∈ E_pair} =
        {c : EuclideanSpace ℝ (Fin d) | 4 ≤ ‖Wᗮ.starProjection c‖ ^ 2} := by
      ext c
      change (Function.Injective B.mulVec → 4 ≤ ‖WithLp.toLp 2 (projMat B *ᵥ c.ofLp)‖ ^ 2) ↔ _
      rw [← starProjection_orthogonal_range_eq B hB c]; exact imp_iff_right hB
    rw [hslice_eq]
    set gfn : EuclideanSpace ℝ (Fin d) → ℝ := fun c ↦ ‖Wᗮ.starProjection c‖ ^ 2
    have hg_meas : Measurable gfn := by fun_prop
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map gfn = chiSquaredMeasure 1 := by
      simpa only [gfn, hWorth_dim, Nat.cast_one] using Wᗮ.map_norm_sq_starProjection_stdGaussian
    have hg_int : Integrable gfn (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hchi : Integrable (fun t : ℝ ↦ t) (chiSquaredMeasure 1) := by
        simpa using (integrable_rpow_chiSquaredMeasure_iff (by norm_num : (0 : ℝ) < 1) 1).mpr
          (by norm_num)
      rw [← hmap] at hchi
      exact (integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mp hchi
    have hg_mean : ∫ c, gfn c ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
      calc ∫ c, gfn c ∂stdGaussian (EuclideanSpace ℝ (Fin d))
          = ∫ t, t ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map gfn :=
            (integral_map hg_meas.aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ t, t ∂chiSquaredMeasure 1 := by rw [hmap]
        _ = 1 := integral_id_chiSquaredMeasure (by norm_num)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (ae_of_all _ fun c ↦ sq_nonneg ‖Wᗮ.starProjection c‖) hg_int 4
    rw [hg_mean] at hmarkov; rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hprod_le : ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) E_pair ≤
      ENNReal.ofReal (1 / 4) := by
    rw [Measure.prod_apply_symm hE_meas]; exact (lintegral_mono_ae hslice_ae).trans_eq (by simp)
  have hmp : MeasurePreserving splitSub (stdGaussianMatrix d n)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) :=
    (measurePreserving_splitFirstCol_stdGaussianMatrix d m).comp
      (measurePreserving_mul_right_stdGaussianMatrix (m := d) hQQ)
  have hreal_le := calc
      (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          Real.sqrt ((d : ℝ) * (1 - (1 / 2 : ℝ)) / (n : ℝ) ^ 2) *
              ‖gradient f x +
                WithLp.toLp 2 (activeGradMatrix g 1 x *ᵥ lagrangeMultiplier f g 1 x P)‖ ≤
            ‖WithLp.toLp 2
              (projZ g 1 x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖}
      ≤ (stdGaussianMatrix d n).real (splitSub ⁻¹' E_pair) :=
        measureReal_mono hS_sub (measure_ne_top _ _)
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)).real E_pair :=
        hmp.measureReal_preimage hE_meas.nullMeasurableSet
    _ ≤ (ENNReal.ofReal (1 / 4 : ℝ)).toReal := by
        rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
    _ = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have hN_d : 4 * Real.exp (-C₀ * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) < 1 / 4 := by
    simpa only [neg_mul] using hN d (by omega)
  linarith

end KKTTerminationCounterexample

end Papers.arxiv_2307_03335
