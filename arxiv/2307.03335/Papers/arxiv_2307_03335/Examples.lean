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

public import Papers.arxiv_2307_03335.NonlinearConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Intended-Domain Non-Vacuity Witnesses for RSG-LC and RSG-NC

Concrete non-degenerate optimization instances on `EuclideanSpace ℝ (Fin n)` verifying that all
standing hypotheses of `theorem_global_convergence_lc`, `theorem_global_convergence_lc_backtrack`,
`theorem_global_convergence_nc`, `theorem_global_convergence_nc_backtrack`, and
`theorem_global_convergence_nc_of_convex` are jointly satisfiable on genuine intended-domain
problems (with active and inactive constraints, non-singleton level sets, curved convex quadratic
constraints, and high-dimensional regimes where the certified termination probability lower bound
exceeds `1 / 2`).

## Main declarations

* `Papers.arxiv_2307_03335.nonvacuity_linear_program_concrete`: `n = 3, d = 2, m = 2` linear-
  constraint witness with one active and one inactive constraint satisfying both
  `theorem_global_convergence_lc` and `theorem_global_convergence_lc_backtrack`.
* `Papers.arxiv_2307_03335.nonvacuity_linear_program_pos_prob`: high-dimensional linear-constraint
  witness where `1 / 2 ≤ 1 - (K + 1) * lcSingleStepFailProb d n 1 (1 / 2)` and the certified
  termination probability of `theorem_global_convergence_lc` is at least `1 / 2`.
* `Papers.arxiv_2307_03335.nonvacuity_nonlinear_program_concrete`: `n = 3, d = 2, m = 2` curved
  convex quadratic ball + inactive affine witness satisfying `theorem_global_convergence_nc`,
  `theorem_global_convergence_nc_backtrack`, and `theorem_global_convergence_nc_of_convex`.
* `Papers.arxiv_2307_03335.nonvacuity_nonlinear_program_pos_prob`: high-dimensional curved convex
  quadratic witness where `1 / 2 ≤ 1 - (K + 1) * ncSingleStepFailProb d n 1 (1 / 2)` and the
  certified termination probability of `theorem_global_convergence_nc` is at least `1 / 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

section CalculusHelpers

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

private lemma hasFDerivAt_quad_ball {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2) (innerSL ℝ x) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2) =
      fun y ↦ ‖y - 0‖ ^ 2 / 2 - r / 2 := by
    ext y; simp [sub_div]
  rw [heq]
  simpa only [sub_zero] using
    (hasFDerivAt_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x).sub_const (r / 2)

private lemma gradient_quad_ball {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2) x = x := by
  rw [gradient, (hasFDerivAt_quad_ball r x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply x

private lemma hasLipschitzGrad_quad_ball {n : ℕ} (r : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quad_ball]; exact hasFDerivAt_quad_ball r x
  · rw [gradient_quad_ball, gradient_quad_ball, one_mul]

private lemma convexOn_quad_ball {n : ℕ} (r : ℝ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 - r) / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy : 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have h0 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0; linarith
  have hnorm : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, mul_pow, mul_pow]
    have hmul : 2 * (a * (b * ⟪x, y⟫_ℝ)) ≤ a * b * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb)
      linarith
    have hquad : a ^ 2 * ‖x‖ ^ 2 + a * b * (‖x‖ ^ 2 + ‖y‖ ^ 2) + b ^ 2 * ‖y‖ ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by ring
    simp only [RCLike.conj_to_real]
    rw [hab, one_mul] at hquad
    linarith
  simp only [smul_eq_mul]
  have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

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

private lemma convexOn_coord_sub {n : ℕ} (k : Fin n) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ y k - b) := by
  refine ⟨convex_univ, fun x _ y _ a b' _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb : a * b + b' * b = b := by rw [← add_mul, hab, one_mul]
  linarith

private lemma hasLipschitzGrad_one_of_zero {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : TauCeti.HasLipschitzGrad 0 h (gradient h)) :
    TauCeti.HasLipschitzGrad 1 h (gradient h) := by
  rw [TauCeti.hasLipschitzGrad_iff] at hh ⊢
  refine ⟨zero_le_one, hh.2.1, fun x y ↦ (hh.2.2 x y).trans ?_⟩
  simp [norm_nonneg]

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

private lemma singleton_active_licq_and_minEig {n m d : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hd : 2 ≤ d) (i₀ : Fin m) (hsub : ∀ i ∈ activeSet g ε₀ x, i = i₀)
    (hnorm : i₀ ∈ activeSet g ε₀ x → 1 ≤ ‖gradient (g i₀) x‖) :
    HasActiveLICQ g ε₀ d x ∧
      (∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
        (1 : ℝ) ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) := by
  have hcard : (activeSet g ε₀ x).card < d := by
    have hle : activeSet g ε₀ x ⊆ {i₀} := fun i hi ↦ Finset.mem_singleton.mpr (hsub i hi)
    have h1 : (activeSet g ε₀ x).card ≤ 1 := (Finset.card_le_card hle).trans (by simp)
    omega
  have hlin : LinearIndependent ℝ (fun c : {i : Fin m // i ∈ activeSet g ε₀ x} ↦
      gradient (g c.1) x) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha c
    have hc_eq : c.1 = i₀ := hsub c.1 c.2
    have hsum : ∑ b : {i : Fin m // i ∈ activeSet g ε₀ x}, a b • gradient (g b.1) x =
        a c • gradient (g c.1) x := by
      refine Finset.sum_eq_single c (fun b _ hbc ↦ ?_) (fun hc' ↦ absurd (Finset.mem_univ c) hc')
      exact False.elim (hbc (Subtype.ext ((hsub b.1 b.2).trans hc_eq.symm)))
    rw [hsum] at ha
    have hne : gradient (g c.1) x ≠ 0 := by
      intro h0
      have h1 : 1 ≤ ‖gradient (g i₀) x‖ := hnorm (hc_eq ▸ c.2)
      rw [← hc_eq, h0, norm_zero] at h1
      linarith
    exact (smul_eq_zero.mp ha).resolve_right hne
  refine ⟨(hasActiveLICQ_iff ..).mpr ⟨hlin, hcard⟩, ?_⟩
  intro hne
  have hA := activeGram_isHermitian g ε₀ x
  have hdiff_herm : (activeGram g ε₀ x - 1).IsHermitian := hA.sub Matrix.isHermitian_one
  have hdiff_psd : (activeGram g ε₀ x - 1).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hdiff_herm, fun v ↦ ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    obtain ⟨c⟩ := hne
    have hc_eq : c.1 = i₀ := hsub c.1 c.2
    have huniq : ∀ b : {i : Fin m // i ∈ activeSet g ε₀ x}, b = c := fun b ↦
      Subtype.ext ((hsub b.1 b.2).trans hc_eq.symm)
    have hdot : star v ⬝ᵥ activeGram g ε₀ x *ᵥ v = ‖gradient (g c.1) x‖ ^ 2 * v c ^ 2 := by
      simp only [activeGram_def, activeGradMatrix_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, star_trivial]
      rw [Finset.sum_eq_single c (fun b _ hbc ↦ absurd (huniq b) hbc)
            (fun hc' ↦ absurd (Finset.mem_univ c) hc'),
        Finset.sum_eq_single c (fun b _ hbc ↦ absurd (huniq b) hbc)
            (fun hc' ↦ absurd (Finset.mem_univ c) hc')]
      have hsq : ∑ k : Fin n, gradient (g c.1) x k * gradient (g c.1) x k =
          ‖gradient (g c.1) x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hsq]; ring
    have hvv : star v ⬝ᵥ v = v c ^ 2 := by
      simp only [dotProduct, star_trivial]
      rw [Finset.sum_eq_single c (fun b _ hbc ↦ absurd (huniq b) hbc)
        (fun hc' ↦ absurd (Finset.mem_univ c) hc'), sq]
    rw [hdot, hvv]
    have h1 : (1 : ℝ) ≤ ‖gradient (g c.1) x‖ ^ 2 := by
      have hgn : 1 ≤ ‖gradient (g c.1) x‖ := hc_eq.symm ▸ hnorm (hc_eq ▸ c.2)
      nlinarith
    nlinarith [sq_nonneg (v c)]
  have h0 : 0 ≤ hdiff_herm.minEigenvalue :=
    hdiff_herm.posSemidef_iff_minEigenvalue_nonneg.mp hdiff_psd
  have hadd := Matrix.isHermitian_one.le_minEigenvalue_add hdiff_herm
  rw [Matrix.IsHermitian.minEigenvalue_one,
    (Matrix.isHermitian_one.add hdiff_herm).minEigenvalue_congr (add_sub_cancel 1 _) hA] at hadd
  linarith

private lemma exp_neg_div_192_le (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (-(d : ℝ) / 192) ≤ (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 ≤ (d : ℝ) / 192 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hcub : ((d : ℝ) / 192) ^ 3 / 6 ≤ Real.exp ((d : ℝ) / 192) := by
    have h1 : 0 ≤ 1 + (d : ℝ) / 192 + ((d : ℝ) / 192) ^ 2 / 2 := by positivity
    norm_num at hsum; linarith
  have heq : -(d : ℝ) / 192 = -((d : ℝ) / 192) := by ring
  rw [heq, Real.exp_neg, le_div_iff₀ (by positivity)]
  calc (Real.exp ((d : ℝ) / 192))⁻¹ * (d : ℝ) ^ 3
      ≤ (((d : ℝ) / 192) ^ 3 / 6)⁻¹ * (d : ℝ) ^ 3 := by
        gcongr
    _ = 6 * (192 : ℝ) ^ 3 := by field_simp [hd_pos.ne']

private lemma nine_pow_mul_exp_500_le (d : ℕ) (hd : 1 ≤ d) :
    (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 *
        ((500 * d : ℕ) : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp5 : (81 : ℝ) < Real.exp 5 := by
    have h5 : (5 / 2 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h5
    norm_num at h5 ⊢; linarith
  have hexp_half : (9 : ℝ) ≤ Real.exp (5 / 2) := by
    refine le_of_lt ((sq_lt_sq₀ (by norm_num) (Real.exp_pos _).le).mp ?_)
    rw [← Real.exp_nat_mul]
    norm_num; exact hexp5
  have hprod1 : (9 : ℝ) ^ d * Real.exp (-(5 / 2 : ℝ) * (d : ℝ)) ≤ 1 := by
    have hbase : (9 : ℝ) * Real.exp (-(5 / 2 : ℝ)) ≤ 1 := by
      rw [Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hexp_half)
    have hpow := pow_le_one₀ (by positivity) hbase (n := d)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    simpa [mul_comm] using hpow
  have hrew : -(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((500 * d : ℕ) : ℝ) =
      -(5 / 2 : ℝ) * (d : ℝ) + -(20 * (d : ℝ) / 192) := by
    rw [ProbabilityTheory.johnsonConst_def, Nat.cast_mul]; push_cast; ring
  rw [hrew, Real.exp_add, ← mul_assoc]
  have hexp_mon : Real.exp (-(20 * (d : ℝ) / 192)) ≤ Real.exp (-(d : ℝ) / 192) :=
    Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
  calc (9 : ℝ) ^ d * Real.exp (-(5 / 2 : ℝ) * (d : ℝ)) * Real.exp (-(20 * (d : ℝ) / 192))
      ≤ 1 * Real.exp (-(d : ℝ) / 192) :=
        mul_le_mul hprod1 hexp_mon (Real.exp_pos _).le zero_le_one
    _ ≤ (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
        simpa only [one_mul] using exp_neg_div_192_le d hd

private lemma lcSingleStepFailProb_500_le (d : ℕ) (hd : 2 ≤ d) :
    lcSingleStepFailProb d (500 * d) 1 (1 / 2) ≤ (166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
  rw [lcSingleStepFailProb_def]
  have h1 := nine_pow_mul_exp_500_le d (by omega)
  have h2 : Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    have heq : -(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ) =
        -(d : ℝ) / 192 := by
      rw [ProbabilityTheory.johnsonConst_def]; ring
    rw [heq]; exact exp_neg_div_192_le d (by omega)
  have h3 : Real.exp (-ProbabilityTheory.johnsonConst * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    have hle : -ProbabilityTheory.johnsonConst * (1 / 2 : ℝ) ^ 2 * (d : ℝ) ≤ -(d : ℝ) / 192 := by
      rw [ProbabilityTheory.johnsonConst_def]
      linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    exact (Real.exp_le_exp.mpr hle).trans (exp_neg_div_192_le d (by omega))
  have hmin : min (1 + 1) d = 2 := min_eq_left hd
  rw [hmin]
  have h1' : 2 * (9 : ℝ) ^ d *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((500 * d : ℕ) : ℝ)) ≤
      2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2' : 2 * (9 : ℝ) ^ 2 *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      162 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
    have hcoeff : 2 * (9 : ℝ) ^ 2 = 162 := by norm_num
    rw [hcoeff]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h3' : 2 * ((1 : ℕ) : ℝ) *
      Real.exp (-ProbabilityTheory.johnsonConst * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
    simp only [Nat.cast_one, mul_one]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  linarith [show 2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) +
      162 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) +
      2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) = (166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 by ring]

private lemma ncSingleStepFailProb_500_le (d : ℕ) (hd : 2 ≤ d) :
    ncSingleStepFailProb d (500 * d) 1 (1 / 2) ≤ (164 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
  rw [ncSingleStepFailProb_def]
  have h1 := nine_pow_mul_exp_500_le d (by omega)
  have h2 : Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      (6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 := by
    have heq : -(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ) =
        -(d : ℝ) / 192 := by
      rw [ProbabilityTheory.johnsonConst_def]; ring
    rw [heq]; exact exp_neg_div_192_le d (by omega)
  have hmin : min (1 + 1) d = 2 := min_eq_left hd
  rw [hmin]
  have h1' : 2 * (9 : ℝ) ^ d *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((500 * d : ℕ) : ℝ)) ≤
      2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2' : 2 * (9 : ℝ) ^ 2 *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * (d : ℝ)) ≤
      162 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
    have hcoeff : 2 * (9 : ℝ) ^ 2 = 162 := by norm_num
    rw [hcoeff]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith [show 2 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) +
      162 * ((6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) = (164 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3 by ring]

end CalculusHelpers

section LinearWitnesses

/-- **Concrete intended-domain non-vacuity witness for RSG-LC** (`n = 3, d = 2, m = 2`):
`f(x) = ‖x‖ ^ 2 / 2`, `g₀(x) = x₀ - 1` (active at `x₀ = e₀ + e₁`), `g₁(x) = x₁ - 3` (inactive at
`x₀`), `ε₀ = 1 / 2`. Both `theorem_global_convergence_lc` and
`theorem_global_convergence_lc_backtrack` apply jointly on this non-singleton feasible level set. -/
theorem nonvacuity_linear_program_concrete :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i x ↦ if i = 0 then x 0 - 1 else x 1 - 3
    let x₀ : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (1 : Fin 3) 1
    let ε₀ : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let ε₁ : ℝ := 1 / 2
    let ε₂ : ℝ := 1 / 2
    let δ₁ := Real.sqrt ((2 : ℝ) * (1 - ε) / (3 : ℝ) ^ 2) * ε₁
    let δ := lcDelta 1 ε₀ ε ε₁ ε₂ 2 1 2 3
    let K := Nat.ceil ((f x₀ - 0) / δ)
    let δ_bt := min (min (1 / 3 : ℝ) ((1 / 2) * ((ε₀ / 2) * ((3 : ℝ) ^ 2 / ((1 + ε) * 2)))) *
        (((2 : ℝ) * (1 - ε)) / (2 * (3 : ℝ) ^ 2)) * ε₁ ^ 2)
      (min (1 / 3 : ℝ) ((1 / 2) * (((3 : ℝ) / 2) * (((1 - ε) * 1) / ((1 + ε) * 2)) * ε₀)) *
        ((2 : ℝ) / (2 * (3 : ℝ))) * ε₂ ^ 2)
    let K_bt := Nat.ceil ((f x₀ - 0) / δ_bt)
    (0 : Fin 2) ∈ activeSet g ε₀ x₀ ∧ (1 : Fin 2) ∉ activeSet g ε₀ x₀ ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ levelSet f g x₀ ∧ x₀ ∈ levelSet f g x₀ ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ≠ x₀ ∧ IsCompact (levelSet f g x₀) ∧
      (0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb 2 3 2 ε ≤
        (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix 2 3).real
          {Ps | ∃ k : Fin (K + 1),
            (∀ j : Fin (K + 1), j < k →
              ¬ lcStopCond f g ε₀ δ₁ ε₂ (runIter (lcStepExact f g 1 ε₀ ε δ₁ ε₂ 2 1) x₀ Ps j.1)
                (Ps j)) ∧
            lcStopCond f g ε₀ δ₁ ε₂ (runIter (lcStepExact f g 1 ε₀ ε δ₁ ε₂ 2 1) x₀ Ps k.1)
              (Ps k) ∧
            IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε 2 1 1)
              (runIter (lcStepExact f g 1 ε₀ ε δ₁ ε₂ 2 1) x₀ Ps k.1)
              (liftMultiplier g ε₀ (runIter (lcStepExact f g 1 ε₀ ε δ₁ ε₂ 2 1) x₀ Ps k.1)
                (lagrangeMultiplier f g ε₀
                  (runIter (lcStepExact f g 1 ε₀ ε δ₁ ε₂ 2 1) x₀ Ps k.1) (Ps k)))}) ∧
      (0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * lcSingleStepFailProb 2 3 2 ε ≤
        (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix 2 3).real
          {Ps | ∃ k : Fin (K_bt + 1),
            (∀ j : Fin (K_bt + 1), j < k →
              ¬ lcStopCond f g ε₀ δ₁ ε₂
                (runIter (lcStepBacktrack f g (1 / 3) (1 / 2) ε₀ δ₁ ε₂) x₀ Ps j.1) (Ps j)) ∧
            lcStopCond f g ε₀ δ₁ ε₂
              (runIter (lcStepBacktrack f g (1 / 3) (1 / 2) ε₀ δ₁ ε₂) x₀ Ps k.1) (Ps k) ∧
            IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε 2 1 1)
              (runIter (lcStepBacktrack f g (1 / 3) (1 / 2) ε₀ δ₁ ε₂) x₀ Ps k.1)
              (liftMultiplier g ε₀
                (runIter (lcStepBacktrack f g (1 / 3) (1 / 2) ε₀ δ₁ ε₂) x₀ Ps k.1)
                (lagrangeMultiplier f g ε₀
                  (runIter (lcStepBacktrack f g (1 / 3) (1 / 2) ε₀ δ₁ ε₂) x₀ Ps k.1)
                  (Ps k)))}) := by
  intro f g x₀ ε₀ ε ε₁ ε₂ δ₁ δ K δ_bt K_bt
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - 0‖ ^ 2 / 2 := by ext x; simp [f]
  have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) :=
    hf_eq ▸ hasLipschitzGrad_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3))
  have hg0_eq : g 0 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 - 1 := by ext x; simp [g]
  have hg1_eq : g 1 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 - 3 := by ext x; simp [g]
  have haff : ∀ i : Fin 2, IsAffineConstraint (g i) := fun i ↦ by
    match i with
    | 0 => rw [hg0_eq]; exact isAffineConstraint_coord_sub (0 : Fin 3) 1
    | 1 => rw [hg1_eq]; exact isAffineConstraint_coord_sub (1 : Fin 3) 3
  have hgrad_g0 : ∀ x, gradient (g 0) x = EuclideanSpace.single (0 : Fin 3) 1 := fun x ↦ by
    rw [hg0_eq]; exact gradient_coord_sub (0 : Fin 3) 1 x
  have hgrad_g1 : ∀ x, gradient (g 1) x = EuclideanSpace.single (1 : Fin 3) 1 := fun x ↦ by
    rw [hg1_eq]; exact gradient_coord_sub (1 : Fin 3) 3 x
  have hx₀_coords : x₀ 0 = 1 ∧ x₀ 1 = 1 ∧ x₀ 2 = 0 := by simp [x₀]
  have hfx₀_val : f x₀ = 1 := by
    simp only [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx₀_coords.1, hx₀_coords.2.1,
      hx₀_coords.2.2, Real.norm_eq_abs, sq_abs]
    norm_num
  have hx₀_feas : x₀ ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; intro i
    match i with
    | 0 => simp [g, hx₀_coords.1]
    | 1 => simp [g, hx₀_coords.2.1]
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 3)) ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; intro i
    match i with
    | 0 => simp [g]
    | 1 => simp [g]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ levelSet f g x₀ := by
    rw [mem_levelSet_iff]
    exact ⟨(mem_feasibleSet_iff g).mp h0_feas, by simp [f, hfx₀_val]⟩
  have hx₀_mem : x₀ ∈ levelSet f g x₀ :=
    (mem_levelSet_iff ..).mpr ⟨(mem_feasibleSet_iff g).mp hx₀_feas, le_rfl⟩
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ x₀ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [hx₀_coords.1] at this
  have hnorm_le : ∀ x ∈ levelSet f g x₀, ‖x‖ ≤ 2 := fun x hx ↦ by
    have hle : ‖x‖ ^ 2 / 2 ≤ 1 := by simpa [f, hfx₀_val] using ((mem_levelSet_iff ..).mp hx).2
    have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
  have hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ 2 := fun x hx ↦ by
    have hgf : gradient f x = x := by
      simpa only [hf_eq, sub_zero] using gradient_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) x
    rw [hgf]; exact hnorm_le x hx
  have hUg : ∀ i : Fin 2, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ 1 := fun i x _ ↦ by
    match i with
    | 0 => rw [hgrad_g0]; simp
    | 1 => rw [hgrad_g1]; simp
  have h1_not_act : ∀ x ∈ levelSet f g x₀, (1 : Fin 2) ∉ activeSet g ε₀ x := fun x hx ↦ by
    rw [mem_activeSet_iff, hgrad_g1, not_le]
    have hx1 : x 1 ≤ 2 := by
      have h1 := PiLp.norm_apply_le x (1 : Fin 3)
      rw [Real.norm_eq_abs] at h1
      linarith [(abs_le.mp (h1.trans (hnorm_le x hx))).2]
    have hg1 : g 1 x ≤ -1 := by simp only [hg1_eq]; linarith
    have hmax : (1 : ℝ) ≤ max 0 (-g 1 x) := le_trans (by linarith) (le_max_right _ _)
    have hgn : ‖(EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp
    rw [hgn]; simp only [ε₀]; linarith
  have h0_act_x₀ : (0 : Fin 2) ∈ activeSet g ε₀ x₀ := by
    rw [mem_activeSet_iff, hgrad_g0]
    have hgn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp
    rw [hgn]; simp only [hg0_eq, hx₀_coords.1, sub_self, neg_zero, max_self, mul_one, ε₀]
    norm_num
  have hlicq_lam : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ 2 x ∧
      (∀ [Nonempty {i : Fin 2 // i ∈ activeSet g ε₀ x}],
        (1 : ℝ) ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) := fun x hx ↦
    singleton_active_licq_and_minEig (by omega) 0
      (fun i hi ↦ match i with | 0 => rfl | 1 => False.elim (h1_not_act x hx hi))
      (fun _ ↦ by rw [hgrad_g0]; simp)
  have hcomp : IsCompact (levelSet f g x₀) :=
    hf_eq ▸ isCompact_levelSet_half_norm_sq_sub 0
      (fun i ↦ (haff i).hasLipschitzGrad_zero.continuous) x₀
  have hlc := theorem_global_convergence_lc (d := 2) (n := 3) (m := 2) (by omega) (by omega)
    (L := 1) (ε₀ := ε₀) (ε := ε) (ε₁ := ε₁) (ε₂ := ε₂) (Uf := 2) (Ug := 1) (lamStar := 1)
    (fStar := 0) (x₀ := x₀) (by norm_num) (by norm_num [ε₀]) (by norm_num [ε]) (by norm_num [ε])
    (by norm_num [ε₁]) (by norm_num [ε₂]) (by norm_num) (by norm_num) (by norm_num)
    hf haff hx₀_feas (fun x _ ↦ by positivity) hUf hUg
    (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
  have hlc_bt := theorem_global_convergence_lc_backtrack (d := 2) (n := 3) (m := 2) (by omega)
    (by omega) (L := 1) (ε₀ := ε₀) (ε := ε) (ε₁ := ε₁) (ε₂ := ε₂) (Uf := 2) (Ug := 1)
    (lamStar := 1) (fStar := 0) (h := 1 / 3) (β := 1 / 2) (x₀ := x₀)
    (by norm_num) (by norm_num [ε₀]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε₁])
    (by norm_num [ε₂]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [ε]; norm_num) hf haff hx₀_feas (fun x _ ↦ by positivity) hUf hUg
    (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
  exact ⟨h0_act_x₀, h1_not_act x₀ hx₀_mem, h0_mem, hx₀_mem, h0_ne, hcomp, hlc, hlc_bt⟩

/-- **High-dimensional positive-probability non-vacuity witness for RSG-LC**: there exist dimensions
`2 ≤ d < n` and a concrete linear-constraint problem where all hypotheses of
`theorem_global_convergence_lc` hold and the certified termination probability lower bound is
strictly at least `1 / 2`. -/
theorem nonvacuity_linear_program_pos_prob :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)),
      2 ≤ d ∧ d < n ∧
      (0 : Fin 1) ∈ activeSet g (1 / 2) x₀ ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ levelSet f g x₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ≠ x₀ ∧
      let δ := lcDelta 1 (1 / 2) (1 / 2) 1 1 1 1 d n
      let K := Nat.ceil ((f x₀ - 0) / δ)
      let δ₁ := Real.sqrt ((d : ℝ) * (1 - 1 / 2) / (n : ℝ) ^ 2) * 1
      let step := lcStepExact f g 1 (1 / 2) (1 / 2) δ₁ 1 1 1
      0 < δ ∧ (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n 1 (1 / 2) ∧
        (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          {Ps | ∃ k : Fin (K + 1),
            (∀ j : Fin (K + 1), j < k →
              ¬ lcStopCond f g (1 / 2) δ₁ 1 (runIter step x₀ Ps j.1) (Ps j)) ∧
            lcStopCond f g (1 / 2) δ₁ 1 (runIter step x₀ Ps k.1) (Ps k) ∧
            IsApproxKKT f g 1 1 (lcComplementarityBound (1 / 2) (1 / 2) 1 1 1)
              (runIter step x₀ Ps k.1)
              (liftMultiplier g (1 / 2) (runIter step x₀ Ps k.1)
                (lagrangeMultiplier f g (1 / 2) (runIter step x₀ Ps k.1) (Ps k)))} := by
  obtain ⟨d, hd, hnum⟩ :
      ∃ d : ℕ, 2 ≤ d ∧
        ((1500 + 1 : ℕ) : ℝ) * ((166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) ≤ 1 / 2 :=
    ⟨10 ^ 5, by norm_num, by norm_num⟩
  let n : ℕ := 500 * d
  have hn : d < n := by omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ x ↦ x ⟨0, by omega⟩ - 1
  let x₀ : EuclideanSpace ℝ (Fin n) := e₀
  refine ⟨d, n, f, g, x₀, hd, hn, ?_, ?_, ?_, ?_⟩
  · rw [mem_activeSet_iff]
    have hgrad : gradient (g 0) x₀ = e₀ := gradient_coord_sub ⟨0, by omega⟩ 1 x₀
    rw [hgrad]; simp [g, x₀, e₀]
  · rw [mem_levelSet_iff]
    refine ⟨fun _ ↦ by simp [g], ?_⟩
    simp [f, x₀, e₀]
  · intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
    simp [x₀, e₀] at this
  · intro δ K δ₁ step
    have hf_eq : f = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - 0‖ ^ 2 / 2 := by ext x; simp [f]
    have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) :=
      hf_eq ▸ hasLipschitzGrad_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n))
    have haff : ∀ i : Fin 1, IsAffineConstraint (g i) := fun _ ↦
      isAffineConstraint_coord_sub ⟨0, by omega⟩ 1
    have hgrad_g : ∀ i : Fin 1, ∀ x, gradient (g i) x = e₀ := fun _ x ↦
      gradient_coord_sub ⟨0, by omega⟩ 1 x
    have hfx₀ : f x₀ = 1 / 2 := by simp [f, x₀, e₀]
    have hx₀_feas : x₀ ∈ feasibleSet g := by
      rw [mem_feasibleSet_iff]; intro _; simp [g, x₀, e₀]
    have hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ 1 := fun x hx ↦ by
      have hgf : gradient f x = x := by
        simpa only [hf_eq, sub_zero] using
          gradient_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
      have hle : ‖x‖ ^ 2 / 2 ≤ 1 / 2 := by simpa [f, hfx₀] using ((mem_levelSet_iff ..).mp hx).2
      rw [hgf]
      exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by linarith)
    have hUg : ∀ i : Fin 1, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ 1 := fun i x _ ↦ by
      rw [hgrad_g i]; simp [e₀]
    have hlicq_lam : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g (1 / 2) d x ∧
        (∀ [Nonempty {i : Fin 1 // i ∈ activeSet g (1 / 2) x}],
          (1 : ℝ) ≤ (activeGram_isHermitian g (1 / 2) x).minEigenvalue) := fun x _ ↦
      singleton_active_licq_and_minEig hd 0 (fun i _ ↦ Fin.eq_zero i)
        (fun _ ↦ by rw [hgrad_g 0]; simp [e₀])
    have hconv := theorem_global_convergence_lc (d := d) (n := n) (m := 1) (by omega) (by omega)
      (L := 1) (ε₀ := 1 / 2) (ε := 1 / 2) (ε₁ := 1) (ε₂ := 1) (Uf := 1) (Ug := 1) (lamStar := 1)
      (fStar := 0) (x₀ := x₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf haff hx₀_feas
      (fun x _ ↦ by positivity) hUf hUg
      (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
    have hδ_eq : δ = 1 / 3000 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_cast : (n : ℝ) = 500 * (d : ℝ) := by simp [n]
      have hlarge := lcDelta_large_n_eq (d := d) (n := n) (by omega) (by omega)
        (L := 1) (ε₀ := 1 / 2) (ε := 1 / 2) (ε₁ := 1) (ε₂ := 1) (Uf := 1) (lamStar := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [hn_cast, div_le_iff₀ (by norm_num)]; linarith)
      rw [show δ = lcDelta 1 (1 / 2) (1 / 2) 1 1 1 1 d n from rfl, hlarge, hn_cast]
      have hrat : (d : ℝ) / (500 * (d : ℝ)) = 1 / 500 := by field_simp [hd_pos.ne']
      rw [hrat]; norm_num
    have hK_eq : K = 1500 := by
      change Nat.ceil ((f x₀ - 0) / δ) = 1500
      rw [hfx₀, hδ_eq]; norm_num
    have hprob_ge : (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n 1 (1 / 2) := by
      have hfail := lcSingleStepFailProb_500_le d hd
      rw [hK_eq]
      have hmul : ((1500 + 1 : ℕ) : ℝ) * lcSingleStepFailProb d (500 * d) 1 (1 / 2) ≤
          ((1500 + 1 : ℕ) : ℝ) * ((166 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) := by
        gcongr
      change (1 / 2 : ℝ) ≤ 1 - ((1500 + 1 : ℕ) : ℝ) * lcSingleStepFailProb d (500 * d) 1 (1 / 2)
      linarith
    exact ⟨hconv.1, hprob_ge, hprob_ge.trans hconv.2⟩

end LinearWitnesses

section NonlinearWitnesses

/-- **Concrete intended-domain non-vacuity witness for RSG-NC** (`n = 3, d = 2, m = 2`):
`f(x) = ‖x - e₀‖ ^ 2 / 2`, curved convex quadratic ball `g₀(x) = (‖x‖ ^ 2 - 4) / 2` (active at
`x₀ = 2 • e₂`), and inactive affine constraint `g₁(x) = x₁ - 3`. All three main RSG-NC convergence
theorems (`theorem_global_convergence_nc`, `theorem_global_convergence_nc_backtrack`, and
`theorem_global_convergence_nc_of_convex`) apply jointly on this non-singleton level set. -/
theorem nonvacuity_nonlinear_program_concrete :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 / 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i x ↦ if i = 0 then (‖x‖ ^ 2 - 4) / 2 else x 1 - 3
    let x₀ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1
    let ε₀ : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let ε₁ : ℝ := 1 / 2
    let ε₂ : ℝ := 1 / 2
    let δ₁ := Real.sqrt ((2 : ℝ) * (1 - ε) / (3 : ℝ) ^ 2) * ε₁
    let δ := ncDelta 1 1 ε ε₁ ε₂ 3 2 1 (-1 / 2) (-5) 1 2 3
    let K := Nat.ceil ((f x₀ - 0) / δ)
    let δ_bt := min
      (min (1 / 12 : ℝ) ((1 / 2) * ncDelta1FeasBound 1 ε 3 2 1 (-1 / 2) (-5) 1 2 3) *
        (((2 : ℝ) * (1 - ε)) / (6 * (3 : ℝ) ^ 2)) * ε₁ ^ 2)
      (min (1 / 12 : ℝ) ((1 / 2) * ncDelta2FeasBound 1 ε ε₂ 3 2 (-1 / 2) (-5) 1 2 3) *
        ((2 : ℝ) / (4 * (3 : ℝ))) * ε₂ ^ 2)
    let K_bt := Nat.ceil ((f x₀ - 0) / δ_bt)
    (0 : Fin 2) ∈ activeSet g ε₀ x₀ ∧ (1 : Fin 2) ∉ activeSet g ε₀ x₀ ∧
      e₀ ∈ levelSet f g x₀ ∧ x₀ ∈ levelSet f g x₀ ∧ e₀ ≠ x₀ ∧
      HasInteriorPoint g ∧ (∀ i : Fin 2, ConvexOn ℝ Set.univ (g i)) ∧
      IsCompact (levelSet f g x₀) ∧
      (0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb 2 3 2 ε ≤
        (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix 2 3).real
          (ncFirstStopKKTEvent f g
            (ncStepExact f g 1 1 ε₀ ε δ₁ ε₂ 3 2 1 (-1 / 2) (-5) 1) x₀ ε₀ δ₁ ε₁ ε₂
            (lcComplementarityBound ε₀ ε 3 2 1) K)) ∧
      (0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * ncSingleStepFailProb 2 3 2 ε ≤
        (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix 2 3).real
          (ncFirstStopKKTEvent f g
            (ncStepBacktrack f g (1 / 12) (1 / 2) ε₀ δ₁ ε₂) x₀ ε₀ δ₁ ε₁ ε₂
            (lcComplementarityBound ε₀ ε 3 2 1) K_bt)) ∧
      (∃ Uf Ug lg ug gStar : ℝ, 0 < Uf ∧ 0 < Ug ∧ 0 < lg ∧ ug < 0 ∧ gStar ≤ ug ∧
        let δc := ncDeltaBacktrack 1 ε ε₁ ε₂ Uf Ug lg ug gStar 1 (1 / 12) (1 / 2) 2 3
        let Kc := Nat.ceil ((f x₀ - 0) / δc)
        0 < δc ∧ 1 - ((Kc + 1 : ℕ) : ℝ) * ncSingleStepFailProb 2 3 2 ε ≤
          (Measure.pi fun _ : Fin (Kc + 1) ↦ stdGaussianMatrix 2 3).real
            (ncFirstStopKKTEvent f g
              (ncStepBacktrack f g (1 / 12) (1 / 2) ε₀ δ₁ ε₂) x₀ ε₀ δ₁ ε₁ ε₂
              (lcComplementarityBound ε₀ ε Uf Ug 1) Kc)) := by
  intro e₀ f g x₀ ε₀ ε ε₁ ε₂ δ₁ δ K δ_bt K_bt
  have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) := hasLipschitzGrad_half_norm_sq_sub e₀
  have hg0_eq : g 0 = fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 2 - 4) / 2 := by ext x; simp [g]
  have hg1_eq : g 1 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 - 3 := by ext x; simp [g]
  have hg : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (g i) (gradient (g i)) := fun i ↦ by
    match i with
    | 0 => rw [hg0_eq]; exact hasLipschitzGrad_quad_ball (n := 3) 4
    | 1 =>
      rw [hg1_eq]
      exact hasLipschitzGrad_one_of_zero
        (isAffineConstraint_coord_sub (1 : Fin 3) 3).hasLipschitzGrad_zero
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (g i) := fun i ↦ by
    match i with
    | 0 => rw [hg0_eq]; exact convexOn_quad_ball (n := 3) 4
    | 1 => rw [hg1_eq]; exact convexOn_coord_sub (1 : Fin 3) 3
  have hint : HasInteriorPoint g := by
    rw [hasInteriorPoint_def]
    refine ⟨0, fun i ↦ ?_⟩
    match i with
    | 0 => rw [hg0_eq]; norm_num
    | 1 => rw [hg1_eq]; norm_num
  have hgrad_g0 : ∀ x, gradient (g 0) x = x := fun x ↦ by
    rw [hg0_eq]; exact gradient_quad_ball 4 x
  have hgrad_g1 : ∀ x, gradient (g 1) x = EuclideanSpace.single (1 : Fin 3) 1 := fun x ↦ by
    rw [hg1_eq]; exact gradient_coord_sub (1 : Fin 3) 3 x
  have hx₀_norm : ‖x₀‖ = 2 := by simp [x₀, norm_smul]
  have hx₀_feas : x₀ ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; intro i
    match i with
    | 0 => rw [hg0_eq]; simp only [hx₀_norm]; norm_num
    | 1 => rw [hg1_eq]; simp [x₀]
  have he₀_feas : e₀ ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; intro i
    match i with
    | 0 => rw [hg0_eq]; dsimp only; simp only [e₀, PiLp.norm_single, norm_one]; norm_num
    | 1 => rw [hg1_eq]; simp [e₀]
  have he₀_mem : e₀ ∈ levelSet f g x₀ := by
    rw [mem_levelSet_iff]
    refine ⟨(mem_feasibleSet_iff g).mp he₀_feas, ?_⟩
    have hfe : f e₀ = 0 := by simp [f]
    rw [hfe]; positivity
  have hx₀_mem : x₀ ∈ levelSet f g x₀ :=
    (mem_levelSet_iff ..).mpr ⟨(mem_feasibleSet_iff g).mp hx₀_feas, le_rfl⟩
  have he₀_ne : e₀ ≠ x₀ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [e₀, x₀] at this
  have hnorm_le2 : ∀ x ∈ levelSet f g x₀, ‖x‖ ≤ 2 := fun x hx ↦ by
    have hg0 : (‖x‖ ^ 2 - 4) / 2 ≤ 0 := by
      simpa only [hg0_eq] using ((mem_levelSet_iff ..).mp hx).1 0
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp (by linarith)
  have hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ 3 := fun x hx ↦ by
    rw [gradient_half_norm_sq_sub]
    calc ‖x - e₀‖ ≤ ‖x‖ + ‖e₀‖ := norm_sub_le x e₀
      _ ≤ 2 + 1 := by
        have h1 : ‖e₀‖ = 1 := by simp [e₀]
        linarith [hnorm_le2 x hx]
      _ = 3 := by norm_num
  have hUg : ∀ i : Fin 2, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ 2 := fun i x hx ↦ by
    match i with
    | 0 => rw [hgrad_g0]; exact hnorm_le2 x hx
    | 1 => rw [hgrad_g1]; simp
  have hlg : ∀ i : Fin 2, ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → 1 ≤ ‖gradient (g i) x‖ := fun i x hx hact ↦ by
    match i with
    | 0 =>
      rw [hgrad_g0] at hact ⊢
      have hg0_le : -((‖x‖ ^ 2 - 4) / 2) ≤ (1 / 2 : ℝ) * ‖x‖ :=
        (le_max_right 0 _).trans (by simpa only [hg0_eq, ε₀] using hact)
      by_contra hlt; push Not at hlt
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      linarith
    | 1 => rw [hgrad_g1]; simp
  have hug : ∀ i : Fin 2, ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ -1 / 2 := fun i x hx hin ↦ by
    match i with
    | 0 =>
      rw [hgrad_g0] at hin
      have hfeas0 : g 0 x ≤ 0 := ((mem_levelSet_iff ..).mp hx).1 0
      rw [max_eq_right (neg_nonneg.mpr hfeas0), hg0_eq] at hin
      rw [hg0_eq]
      by_contra hgt; push Not at hgt
      have hsq : 3 < ‖x‖ ^ 2 := by linarith
      have hnorm_gt : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
      simp only [ε₀] at hin; linarith
    | 1 =>
      have hx1 : x 1 ≤ 2 := by
        have h1 := PiLp.norm_apply_le x (1 : Fin 3)
        rw [Real.norm_eq_abs] at h1
        linarith [(abs_le.mp (h1.trans (hnorm_le2 x hx))).2]
      rw [hg1_eq]; linarith
  have h1_not_act : ∀ x ∈ levelSet f g x₀, (1 : Fin 2) ∉ activeSet g ε₀ x := fun x hx ↦ by
    rw [mem_activeSet_iff, hgrad_g1, not_le]
    have hx1 : x 1 ≤ 2 := by
      have h1 := PiLp.norm_apply_le x (1 : Fin 3)
      rw [Real.norm_eq_abs] at h1
      linarith [(abs_le.mp (h1.trans (hnorm_le2 x hx))).2]
    have hg1 : g 1 x ≤ -1 := by simp only [hg1_eq]; linarith
    have hmax : (1 : ℝ) ≤ max 0 (-g 1 x) := le_trans (by linarith) (le_max_right _ _)
    have hgn : ‖(EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp
    rw [hgn]; simp only [ε₀]; linarith
  have h0_act_x₀ : (0 : Fin 2) ∈ activeSet g ε₀ x₀ := by
    rw [mem_activeSet_iff, hgrad_g0, hx₀_norm, hg0_eq]
    simp only [hx₀_norm, ε₀]; norm_num
  have hlicq_lam : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ 2 x ∧
      (∀ [Nonempty {i : Fin 2 // i ∈ activeSet g ε₀ x}],
        (1 : ℝ) ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) := fun x hx ↦
    singleton_active_licq_and_minEig (by omega) 0
      (fun i hi ↦ match i with | 0 => rfl | 1 => False.elim (h1_not_act x hx hi))
      (fun h0 ↦ hlg 0 x hx ((mem_activeSet_iff ..).mp h0))
  have hcomp : IsCompact (levelSet f g x₀) :=
    isCompact_levelSet_half_norm_sq_sub e₀ (fun i ↦ (hg i).continuous) x₀
  have hnc := theorem_global_convergence_nc (d := 2) (n := 3) (m := 2) (by omega) (by omega)
    (L := 1) (Lg := 1) (ε₀ := ε₀) (ε := ε) (ε₁ := ε₁) (ε₂ := ε₂) (Uf := 3) (Ug := 2) (lg := 1)
    (ug := -1 / 2) (gStar := -5) (lamStar := 1) (fStar := 0) (x₀ := x₀)
    (by norm_num) (by norm_num) (by norm_num [ε₀]) (by norm_num [ε]) (by norm_num [ε])
    (by norm_num [ε₁]) (by norm_num [ε₂]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hf hg hx₀_feas (fun x _ ↦ by positivity)
    hUf hUg hlg hug (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
  have hnc_bt := theorem_global_convergence_nc_backtrack (d := 2) (n := 3) (m := 2) (by omega)
    (by omega) (L := 1) (Lg := 1) (ε₀ := ε₀) (ε := ε) (ε₁ := ε₁) (ε₂ := ε₂) (Uf := 3) (Ug := 2)
    (lg := 1) (ug := -1 / 2) (gStar := -5) (lamStar := 1) (fStar := 0) (h := 1 / 12) (β := 1 / 2)
    (x₀ := x₀) (by norm_num) (by norm_num) (by norm_num [ε₀]) (by norm_num [ε]) (by norm_num [ε])
    (by norm_num [ε₁]) (by norm_num [ε₂]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ε]; norm_num) hf hg hx₀_feas (fun x _ ↦ by positivity)
    hUf hUg hlg hug (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
  have hnc_conv := theorem_global_convergence_nc_of_convex (d := 2) (n := 3) (m := 2) (by omega)
    (by omega) (L := 1) (Lg := 1) (ε₀ := ε₀) (ε := ε) (ε₁ := ε₁) (ε₂ := ε₂) (lamStar := 1)
    (fStar := 0) (h := 1 / 12) (β := 1 / 2) (x₀ := x₀) (by norm_num) (by norm_num)
    (by norm_num [ε₀]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [ε₁]) (by norm_num [ε₂])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp only [ε]; norm_num)
    hf hg hconv hint hx₀_feas (fun x _ ↦ by positivity) hcomp
    (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
  have hnc' : 0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb 2 3 2 ε ≤
      (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix 2 3).real
        (ncFirstStopKKTEvent f g
          (ncStepExact f g 1 1 ε₀ ε δ₁ ε₂ 3 2 1 (-1 / 2) (-5) 1) x₀ ε₀ δ₁ ε₁ ε₂
          (lcComplementarityBound ε₀ ε 3 2 1) K) := by
    rw [ncFirstStopKKTEvent_def]; exact hnc
  have hnc_bt' : 0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * ncSingleStepFailProb 2 3 2 ε ≤
      (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix 2 3).real
        (ncFirstStopKKTEvent f g
          (ncStepBacktrack f g (1 / 12) (1 / 2) ε₀ δ₁ ε₂) x₀ ε₀ δ₁ ε₁ ε₂
          (lcComplementarityBound ε₀ ε 3 2 1) K_bt) := by
    rw [ncFirstStopKKTEvent_def]; exact hnc_bt
  exact ⟨h0_act_x₀, h1_not_act x₀ hx₀_mem, he₀_mem, hx₀_mem, he₀_ne, hint, hconv, hcomp,
    hnc', hnc_bt', hnc_conv⟩

private lemma ncDelta_500_ge (d : ℕ) (hd : 2 ≤ d) :
    (1 : ℝ) / (10 ^ 9 * (d : ℝ) ^ 2) ≤
      ncDelta 1 1 (1 / 2) 1 1 3 2 1 (-1 / 2) (-5) 1 d (500 * d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt14 : Real.sqrt 14 ≤ 4 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hq : (1 / 6 : ℝ) ≤
      (-2 * (-1 / 2 : ℝ)) / (2 + Real.sqrt (2 ^ 2 - 2 * 1 * (-5 : ℝ))) := by
    have hden : 0 < 2 + Real.sqrt (2 ^ 2 - 2 * 1 * (-5 : ℝ)) := by positivity
    rw [le_div_iff₀ hden]
    have h14 : (2 : ℝ) ^ 2 - 2 * 1 * (-5 : ℝ) = 14 := by norm_num
    rw [h14]; linarith
  have hcast : ((500 * d : ℕ) : ℝ) = 500 * (d : ℝ) := by push_cast; ring
  have hstep1 : (1 / 100 : ℝ) ≤
      ncDelta1Step 1 1 (1 / 2) 3 2 1 (-1 / 2) (-5) 1 d (500 * d) := by
    rw [ncDelta1Step_def, ncDelta1FeasBound_def, hcast]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
        (Real.sqrt_le_left hd_pos.le).mpr (by nlinarith)
      have hdiv : (500 : ℝ) ≤ 500 * (d : ℝ) / Real.sqrt (d : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos)]; nlinarith
      have hcoeff : (1 / 100 : ℝ) ≤
          (Real.sqrt 1 * 1 * (1 - 1 / 2)) / (3 * 3 * 2 * 1 * (1 + 1 / 2) ^ 2) * 500 := by
        norm_num
      exact hcoeff.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
    · have hrad : (1 : ℝ) ≤ (500 * (d : ℝ)) ^ 3 / (2 * (d : ℝ) * (1 + 1 / 2) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_pos hd_pos 3]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((500 * (d : ℝ)) ^ 3 / (2 * (d : ℝ) * (1 + 1 / 2) ^ 2)) :=
        Real.le_sqrt_of_sq_le (by linarith)
      calc (1 / 100 : ℝ) ≤ (1 / 3 : ℝ) * 1 * (1 / 6) := by norm_num
        _ ≤ (1 / 3 : ℝ) * Real.sqrt ((500 * (d : ℝ)) ^ 3 / (2 * (d : ℝ) * (1 + 1 / 2) ^ 2)) *
            ((-2 * (-1 / 2 : ℝ)) / (2 + Real.sqrt (2 ^ 2 - 2 * 1 * (-5 : ℝ)))) := by gcongr
  have hstep2 : (1 : ℝ) / (20 * (d : ℝ) ^ 2) ≤
      ncDelta2Step 1 1 (1 / 2) 1 3 2 (-1 / 2) (-5) 1 d (500 * d) := by
    rw [ncDelta2Step_def, ncDelta2FeasBound_def, hcast]
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · have hrad : (1 / (36 * (d : ℝ) ^ 4) : ℝ) ≤
          1 ^ 3 * (1 - 1 / 2) ^ 3 / ((d : ℝ) ^ 3 * (1 + 1 / 2) ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by nlinarith [pow_pos hd_pos 3]
        nlinarith [pow_pos hd_pos 3]
      have hsq : (1 / (6 * (d : ℝ) ^ 2) : ℝ) ≤
          Real.sqrt (1 ^ 3 * (1 - 1 / 2) ^ 3 / ((d : ℝ) ^ 3 * (1 + 1 / 2) ^ 3)) := by
        refine Real.le_sqrt_of_sq_le ?_
        calc (1 / (6 * (d : ℝ) ^ 2)) ^ 2 = 1 / (36 * (d : ℝ) ^ 4) := by ring
          _ ≤ _ := hrad
      calc (1 : ℝ) / (20 * (d : ℝ) ^ 2) ≤ (1 / (3 * 1)) * (1 / (6 * (d : ℝ) ^ 2)) := by
            rw [show (1 / (3 * 1 : ℝ)) * (1 / (6 * (d : ℝ) ^ 2)) = 1 / (18 * (d : ℝ) ^ 2) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_pos_of_pos hd_pos]
        _ ≤ _ := by gcongr
    · have h13 : (1 / 2 : ℝ) ≤ Real.sqrt ((1 - 1 / 2) * 1 / (1 + 1 / 2)) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hnd : (1 / (d : ℝ)) ≤ Real.sqrt (500 * (d : ℝ)) / ((d : ℝ) * 1) := by
        rw [mul_one, div_le_div_iff₀ hd_pos hd_pos]
        have hsq : (1 : ℝ) ≤ Real.sqrt (500 * (d : ℝ)) :=
          Real.le_sqrt_of_sq_le (by linarith)
        nlinarith
      calc (1 : ℝ) / (20 * (d : ℝ) ^ 2) ≤ (1 / 2) * (1 / (d : ℝ)) * (1 / 6) := by
            rw [show (1 / 2 : ℝ) * (1 / (d : ℝ)) * (1 / 6) = 1 / (12 * (d : ℝ)) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ Real.sqrt ((1 - 1 / 2) * 1 / (1 + 1 / 2)) *
              (Real.sqrt (500 * (d : ℝ)) / ((d : ℝ) * 1)) *
              ((-2 * (-1 / 2 : ℝ)) / (2 + Real.sqrt (2 ^ 2 - 2 * 1 * (-5 : ℝ)))) := by gcongr
  rw [ncDelta_def]
  refine le_min ?_ ?_
  · rw [hcast, mul_assoc]
    have hcoeff : ((d : ℝ) * (1 - 1 / 2)) / (6 * (500 * (d : ℝ)) ^ 2) * 1 ^ 2 =
        1 / (3000000 * (d : ℝ)) := by field_simp [hd_pos.ne']; ring
    rw [hcoeff]
    calc (1 : ℝ) / (10 ^ 9 * (d : ℝ) ^ 2) ≤ (1 / 100) * (1 / (3000000 * (d : ℝ))) := by
          rw [show (1 / 100 : ℝ) * (1 / (3000000 * (d : ℝ))) = 1 / (300000000 * (d : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep1 (by positivity)
  · rw [hcast, mul_assoc]
    have hcoeff : (d : ℝ) / (4 * (500 * (d : ℝ))) * 1 ^ 2 = 1 / 2000 := by
      field_simp [hd_pos.ne']; ring
    rw [hcoeff]
    calc (1 : ℝ) / (10 ^ 9 * (d : ℝ) ^ 2) ≤ (1 / (20 * (d : ℝ) ^ 2)) * (1 / 2000) := by
          rw [show (1 / (20 * (d : ℝ) ^ 2)) * (1 / 2000 : ℝ) = 1 / (40000 * (d : ℝ) ^ 2) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hd_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep2 (by positivity)

/-- **High-dimensional positive-probability non-vacuity witness for RSG-NC**: there exist dimensions
`2 ≤ d < n` and a concrete curved convex quadratic program where all hypotheses of
`theorem_global_convergence_nc` hold and the certified termination probability lower bound is
strictly at least `1 / 2`. -/
theorem nonvacuity_nonlinear_program_pos_prob :
    ∃ (d n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)),
      2 ≤ d ∧ d < n ∧
      (0 : Fin 1) ∈ activeSet g (1 / 2) x₀ ∧
      HasInteriorPoint g ∧ (∀ i : Fin 1, ConvexOn ℝ Set.univ (g i)) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ levelSet f g x₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ≠ x₀ ∧
      let δ := ncDelta 1 1 (1 / 2) 1 1 3 2 1 (-1 / 2) (-5) 1 d n
      let K := Nat.ceil ((f x₀ - 0) / δ)
      let δ₁ := Real.sqrt ((d : ℝ) * (1 - 1 / 2) / (n : ℝ) ^ 2) * 1
      let step := ncStepExact f g 1 1 (1 / 2) (1 / 2) δ₁ 1 3 2 1 (-1 / 2) (-5) 1
      0 < δ ∧ (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) ∧
        (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          (ncFirstStopKKTEvent f g step x₀ (1 / 2) δ₁ 1 1
            (lcComplementarityBound (1 / 2) (1 / 2) 3 2 1) K) := by
  obtain ⟨d, hd, hbig, hnum⟩ :
      ∃ d : ℕ, 2 ≤ d ∧ (2 : ℝ) ≤ 10 ^ 9 * (d : ℝ) ^ 2 ∧
        (6 * 10 ^ 9 * (d : ℝ) ^ 2) * ((164 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) ≤ 1 / 2 :=
    ⟨10 ^ 20, by norm_num, by norm_num, by norm_num⟩
  let n : ℕ := 500 * d
  have hn : d < n := by omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 / 2
  let g : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ x ↦ (‖x‖ ^ 2 - 4) / 2
  let x₀ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • e₁
  have hx₀_norm : ‖x₀‖ = 2 := by simp [x₀, e₁, norm_smul]
  have hfx₀_le : f x₀ ≤ 5 := by
    have h1 : ‖x₀ - e₀‖ ≤ 3 := by
      calc ‖x₀ - e₀‖ ≤ ‖x₀‖ + ‖e₀‖ := norm_sub_le x₀ e₀
        _ = 3 := by rw [hx₀_norm]; simp [e₀]; norm_num
    have hsq : ‖x₀ - e₀‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (x₀ - e₀)]
    simp only [f]; linarith
  have hfx₀_ge : (1 / 2 : ℝ) ≤ f x₀ := by
    have h0_coord : (x₀ - e₀) ⟨0, by omega⟩ = -1 := by simp [x₀, e₀, e₁]
    have h1 : (1 : ℝ) ≤ ‖x₀ - e₀‖ := by
      have := PiLp.norm_apply_le (x₀ - e₀) ⟨0, by omega⟩
      rw [h0_coord, Real.norm_eq_abs, abs_neg, abs_one] at this
      exact this
    simp only [f]; nlinarith
  refine ⟨d, n, f, g, x₀, hd, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_activeSet_iff]
    have hgrad : gradient (g 0) x₀ = x₀ := gradient_quad_ball 4 x₀
    rw [hgrad, hx₀_norm]; simp only [g, hx₀_norm]; norm_num
  · rw [hasInteriorPoint_def]; exact ⟨0, fun _ ↦ by simp only [g, norm_zero]; norm_num⟩
  · exact fun _ ↦ convexOn_quad_ball 4
  · rw [mem_levelSet_iff]
    refine ⟨fun _ ↦ by simp only [g, norm_zero]; norm_num, ?_⟩
    have hf0 : f 0 = 1 / 2 := by simp [f, e₀]
    linarith
  · intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨1, by omega⟩) h
    simp [x₀, e₁] at this
  · intro δ K δ₁ step
    have hf : TauCeti.HasLipschitzGrad 1 f (gradient f) := hasLipschitzGrad_half_norm_sq_sub e₀
    have hg : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (g i) (gradient (g i)) := fun _ ↦
      hasLipschitzGrad_quad_ball 4
    have hgrad_g : ∀ i : Fin 1, ∀ x, gradient (g i) x = x := fun _ x ↦ gradient_quad_ball 4 x
    have hx₀_feas : x₀ ∈ feasibleSet g := by
      rw [mem_feasibleSet_iff]; intro _; simp only [g, hx₀_norm]; norm_num
    have hnorm_le2 : ∀ x ∈ levelSet f g x₀, ‖x‖ ≤ 2 := fun x hx ↦ by
      have hg0 : (‖x‖ ^ 2 - 4) / 2 ≤ 0 := ((mem_levelSet_iff ..).mp hx).1 0
      exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp (by linarith)
    have hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ 3 := fun x hx ↦ by
      rw [gradient_half_norm_sq_sub]
      calc ‖x - e₀‖ ≤ ‖x‖ + ‖e₀‖ := norm_sub_le x e₀
        _ ≤ 2 + 1 := by
          have h1 : ‖e₀‖ = 1 := by simp [e₀]
          linarith [hnorm_le2 x hx]
        _ = 3 := by norm_num
    have hUg : ∀ i : Fin 1, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ 2 := fun i x hx ↦ by
      rw [hgrad_g i]; exact hnorm_le2 x hx
    have hlg : ∀ i : Fin 1, ∀ x ∈ levelSet f g x₀,
        max 0 (-g i x) ≤ (1 / 2 : ℝ) * ‖gradient (g i) x‖ → 1 ≤ ‖gradient (g i) x‖ := by
      intro i x _ hact
      rw [hgrad_g i] at hact ⊢
      have hg0_le : -((‖x‖ ^ 2 - 4) / 2) ≤ (1 / 2 : ℝ) * ‖x‖ := (le_max_right 0 _).trans hact
      by_contra hlt; push Not at hlt
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      linarith
    have hug : ∀ i : Fin 1, ∀ x ∈ levelSet f g x₀,
        (1 / 2 : ℝ) * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ -1 / 2 := by
      intro i x hx hin
      rw [hgrad_g i] at hin
      have hfeas0 : g i x ≤ 0 := ((mem_levelSet_iff ..).mp hx).1 i
      rw [max_eq_right (neg_nonneg.mpr hfeas0)] at hin
      simp only [g] at hin ⊢
      by_contra hgt; push Not at hgt
      have hsq : 3 < ‖x‖ ^ 2 := by linarith
      have hnorm_gt : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
      linarith
    have hlicq_lam : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g (1 / 2) d x ∧
        (∀ [Nonempty {i : Fin 1 // i ∈ activeSet g (1 / 2) x}],
          (1 : ℝ) ≤ (activeGram_isHermitian g (1 / 2) x).minEigenvalue) := fun x hx ↦
      singleton_active_licq_and_minEig hd 0 (fun i _ ↦ Fin.eq_zero i)
        (fun h0 ↦ hlg 0 x hx ((mem_activeSet_iff ..).mp h0))
    have hconv := theorem_global_convergence_nc (d := d) (n := n) (m := 1) (by omega) (by omega)
      (L := 1) (Lg := 1) (ε₀ := 1 / 2) (ε := 1 / 2) (ε₁ := 1) (ε₂ := 1) (Uf := 3) (Ug := 2)
      (lg := 1) (ug := -1 / 2) (gStar := -5) (lamStar := 1) (fStar := 0) (x₀ := x₀)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf hg hx₀_feas (fun x _ ↦ by positivity) hUf hUg hlg hug
      (fun x hx ↦ (hlicq_lam x hx).1) (fun x hx _ ↦ (hlicq_lam x hx).2)
    have hδ_pos : 0 < δ := hconv.1
    have hδ_lb : (1 : ℝ) / (10 ^ 9 * (d : ℝ) ^ 2) ≤ δ := ncDelta_500_ge d hd
    have hK_ub : ((K + 1 : ℕ) : ℝ) ≤ 6 * 10 ^ 9 * (d : ℝ) ^ 2 := by
      have hdiv_le : (f x₀ - 0) / δ ≤ 5 * 10 ^ 9 * (d : ℝ) ^ 2 := by
        rw [div_le_iff₀ hδ_pos]
        have h1 : (5 : ℝ) = (5 * 10 ^ 9 * (d : ℝ) ^ 2) * (1 / (10 ^ 9 * (d : ℝ) ^ 2)) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          field_simp [hd_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left hδ_lb
          (by positivity : (0 : ℝ) ≤ 5 * 10 ^ 9 * (d : ℝ) ^ 2)
        linarith
      have hceil : (K : ℝ) < (f x₀ - 0) / δ + 1 := Nat.ceil_lt_add_one
        (div_nonneg (by linarith) hδ_pos.le)
      have hK_cast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      linarith
    have hprob_ge : (1 / 2 : ℝ) ≤ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) := by
      have hfail := ncSingleStepFailProb_500_le d hd
      have hnn : 0 ≤ ncSingleStepFailProb d n 1 (1 / 2) := by
        rw [ncSingleStepFailProb_def]; positivity
      have hprod : ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) ≤
          (6 * 10 ^ 9 * (d : ℝ) ^ 2) * ((164 * 6 * (192 : ℝ) ^ 3) / (d : ℝ) ^ 3) :=
        mul_le_mul hK_ub hfail hnn (by positivity)
      linarith
    have hconv2 : 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n 1 (1 / 2) ≤
        (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
          (ncFirstStopKKTEvent f g step x₀ (1 / 2) δ₁ 1 1
            (lcComplementarityBound (1 / 2) (1 / 2) 3 2 1) K) := by
      rw [ncFirstStopKKTEvent_def]; exact hconv.2
    exact ⟨hδ_pos, hprob_ge, hprob_ge.trans hconv2⟩

end NonlinearWitnesses

end Papers.arxiv_2307_03335
