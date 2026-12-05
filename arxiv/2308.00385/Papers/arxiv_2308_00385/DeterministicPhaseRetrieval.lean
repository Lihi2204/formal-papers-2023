module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import Papers.arxiv_2308_00385.FockEstimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Deterministic Perturbations of Liouville Sets and Sharpness Counterexamples

This module formalizes the deterministic phase-retrieval uniqueness theorem and its sharpness
counterexamples for Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock
space and perturbation of Liouville sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), proved
under standard Lean axioms.

## Main declarations

- Basic properties of Fock Liouville sets: `IsFockLiouvilleSet.unbounded`,
  `IsFockLiouvilleSet.nonempty`, `IsFockLiouvilleSet.diff_closedBall`,
  `IsFockLiouvilleSet.isFockUniquenessSet`.
- Planar triangle geometry and Rolle zero-perturbation step:
  `triMiddleAngle_le_pi_div_two`, `triMiddleAngle_pos_iff`,
  `abs_sin_arg_sub_arg_eq_sin_triVertexAngle`,
  `exists_mem_closedBall_dirDeriv_norm_sq_sub_eq_zero`.
- Deterministic phase retrieval from perturbed Liouville sets:
  `isFockPhaseRetrievalSet_of_isAngleCondition`,
  `isFockPhaseRetrievalSet_of_areUniformlyNoncollinear`.
- Sharpness counterexamples on parallel lines, lattices, and half-dropped hypotheses:
  `not_isFockPhaseRetrievalSet_parallel_lines`, `not_isFockPhaseRetrievalSet_lattice`,
  `not_isFockPhaseRetrievalSet_realMatrixLattice`,
  `exists_isFClose_not_isFockPhaseRetrievalSet_of_lattice`,
  `exists_isAngleCondition_uniformlyClose_not_isFockPhaseRetrievalSet`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 2.2 (`main.tex:250-262`, `\label{thm:Main1}`) and Section 6.1
  (`main.tex:1053-1179`): `isFockPhaseRetrievalSet_of_isAngleCondition`,
  `isFockPhaseRetrievalSet_of_areUniformlyNoncollinear`.
- Section 6.1 (`main.tex:1181-1191`, `\label{rem:sharpness}`):
  `not_isFockPhaseRetrievalSet_parallel_lines`, `not_isFockPhaseRetrievalSet_lattice`,
  `not_isFockPhaseRetrievalSet_realMatrixLattice`,
  `exists_isFClose_not_isFockPhaseRetrievalSet_of_lattice`,
  `exists_isAngleCondition_uniformlyClose_not_isFockPhaseRetrievalSet`.

-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

scoped instance instFactFourMulPos (α : ℝ) [hα : Fact (0 < α)] : Fact (0 < 4 * α) :=
  ⟨by linarith [hα.out]⟩

/-! ### 1. Basic Structural Properties of Fock Liouville Sets -/

/-- Every Fock Liouville set for `BargmannFockSpace α` is unbounded in `ℂ`. -/
theorem IsFockLiouvilleSet.unbounded {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) (R : ℝ) : ∃ z ∈ Λ, R < ‖z‖ := by
  by_contra h
  push Not at h
  have hα_pos : 0 < α := hα.out
  let F : Complex.BargmannFockSpace α := Complex.fockMonomial α 1
  have hF_apply : ∀ z : ℂ, F z = ((Real.sqrt α : ℝ) : ℂ) * z := fun z ↦ by
    dsimp only [F]
    rw [Complex.fockMonomial_apply]
    simp
  have hbdd : ∃ M : ℝ, ∀ z ∈ Λ, ‖F z‖ ≤ M := by
    refine ⟨Real.sqrt α * max R 0, fun z hz ↦ ?_⟩
    rw [hF_apply z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
    exact mul_le_mul_of_nonneg_left ((h z hz).trans (le_max_left R 0)) (Real.sqrt_nonneg α)
  obtain ⟨c, hc⟩ := isFockLiouvilleSet_iff.mp hΛ F hbdd
  have h0 : c = 0 := by simpa [hF_apply 0] using (hc 0).symm
  have h1 : ((Real.sqrt α : ℝ) : ℂ) = c := by simpa [hF_apply 1] using hc 1
  have hne : ((Real.sqrt α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
  exact hne (h1.trans h0)

/-- Every Fock Liouville set for `BargmannFockSpace α` is nonempty. -/
theorem IsFockLiouvilleSet.nonempty {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) : Λ.Nonempty := by
  obtain ⟨z, hz, -⟩ := hΛ.unbounded 0
  exact ⟨z, hz⟩

/-- Removing any closed disk preserves the Fock Liouville property. -/
theorem IsFockLiouvilleSet.diff_closedBall {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) (R : ℝ) :
    IsFockLiouvilleSet α (Λ \ Metric.closedBall 0 R) := by
  have hα_pos : 0 < α := hα.out
  rw [isFockLiouvilleSet_iff] at hΛ ⊢
  intro F ⟨M, hM⟩
  refine hΛ F ⟨max M (Real.exp (α / 2 * max R 0 ^ 2) * ‖F‖), fun z hz ↦ ?_⟩
  by_cases hball : z ∈ Metric.closedBall (0 : ℂ) R
  · have hzR : ‖z‖ ≤ max R 0 := by
      have hd : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
      exact hd.trans (le_max_left R 0)
    have hsq : ‖z‖ ^ 2 ≤ max R 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR 2
    have hle : ‖F z‖ ≤ Real.exp (α / 2 * max R 0 ^ 2) * ‖F‖ :=
      (F.norm_apply_le z).trans (by gcongr)
    exact hle.trans (le_max_right _ _)
  · exact (hM z ⟨hz, hball⟩).trans (le_max_left _ _)

/-- Every Fock Liouville set is a uniqueness set for `BargmannFockSpace α`. -/
theorem IsFockLiouvilleSet.isFockUniquenessSet {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) : Complex.IsFockUniquenessSet α Λ := by
  rw [Complex.isFockUniquenessSet_iff]
  intro F hF0
  obtain ⟨c, hc⟩ := isFockLiouvilleSet_iff.mp hΛ F ⟨0, fun z hz ↦ by simp [hF0 z hz]⟩
  obtain ⟨z₀, hz₀⟩ := hΛ.nonempty
  have hc0 : c = 0 := by rw [← hc z₀, hF0 z₀ hz₀]
  ext z
  simp [hc z, hc0]

/-! ### 2. Triangle Angle Bounds, Argument Sine Formula, and Segment Rolle Lemma -/

private lemma min_triVertexAngle_le_pi_div_two (p q r : ℂ) :
    min (triVertexAngle p q r) (triVertexAngle q r p) ≤ Real.pi / 2 := by
  by_contra hgt
  push Not at hgt
  rw [lt_min_iff] at hgt
  rcases hgt with ⟨h1, h2⟩
  have hp : ¬ (p = q ∨ p = r) := fun hpqr ↦ by
    simp only [triVertexAngle_def, hpqr, ↓reduceIte] at h1
    linarith [Real.pi_pos]
  have hq : ¬ (q = r ∨ q = p) := fun hqrp ↦ by
    simp only [triVertexAngle_def, hqrp, ↓reduceIte] at h2
    linarith [Real.pi_pos]
  simp only [triVertexAngle_def, hp, ↓reduceIte] at h1
  simp only [triVertexAngle_def, hq, ↓reduceIte] at h2
  push Not at hp hq
  have hd1 : 0 < ‖q - p‖ * ‖r - p‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp.1.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2.symm))
  have hd2 : 0 < ‖r - q‖ * ‖p - q‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq.1.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hq.2.symm))
  have hdiv1 : ((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖) < 0 := by
    by_contra hnn
    push Not at hnn
    linarith [Real.arccos_le_pi_div_two.mpr hnn]
  have hdiv2 : ((starRingEnd ℂ (r - q) * (p - q)).re) / (‖r - q‖ * ‖p - q‖) < 0 := by
    by_contra hnn
    push Not at hnn
    linarith [Real.arccos_le_pi_div_two.mpr hnn]
  have hn1 : (starRingEnd ℂ (q - p) * (r - p)).re < 0 := by
    by_contra hnn
    push Not at hnn
    linarith [div_nonneg hnn hd1.le]
  have hn2 : (starRingEnd ℂ (r - q) * (p - q)).re < 0 := by
    by_contra hnn
    push Not at hnn
    linarith [div_nonneg hnn hd2.le]
  have hsum : (starRingEnd ℂ (q - p) * (r - p)).re + (starRingEnd ℂ (r - q) * (p - q)).re =
      ‖q - p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  linarith [sq_nonneg ‖q - p‖]

/-- The middle interior angle `triMiddleAngle a b c` is bounded above by `π / 2`. -/
theorem triMiddleAngle_le_pi_div_two (a b c : ℂ) : triMiddleAngle a b c ≤ Real.pi / 2 := by
  rw [triMiddleAngle_def]
  split_ifs
  · positivity
  · exact max_le (min_triVertexAngle_le_pi_div_two a b c)
      (max_le (min_triVertexAngle_le_pi_div_two b c a) (min_triVertexAngle_le_pi_div_two c a b))

private lemma triVertexAngle_pos_of_im_ne_zero {p q r : ℂ}
    (him : (starRingEnd ℂ (q - p) * (r - p)).im ≠ 0) : 0 < triVertexAngle p q r := by
  have hpq : p ≠ q := fun h ↦ him (by simp [h])
  have hpr : p ≠ r := fun h ↦ him (by simp [h])
  have hp : ¬ (p = q ∨ p = r) := by push Not; exact ⟨hpq, hpr⟩
  simp only [triVertexAngle_def, hp, ↓reduceIte]
  have hnonneg := Real.arccos_nonneg
    (((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖))
  refine lt_of_le_of_ne hnonneg fun hzero ↦ him ?_
  have hge1 : 1 ≤ ((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖) :=
    Real.arccos_eq_zero.mp hzero.symm
  have hcos : ((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖) = 1 :=
    le_antisymm (triVertexAngle_cos_mem_Icc p q r).2 hge1
  have hd : ‖q - p‖ * ‖r - p‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpr.symm))
  have hre : (starRingEnd ℂ (q - p) * (r - p)).re = ‖q - p‖ * ‖r - p‖ :=
    (div_eq_one_iff_eq hd).mp hcos
  have hsq : ((starRingEnd ℂ (q - p) * (r - p)).re) ^ 2 +
      ((starRingEnd ℂ (q - p) * (r - p)).im) ^ 2 = (‖q - p‖ * ‖r - p‖) ^ 2 := by
    have hn : ‖starRingEnd ℂ (q - p) * (r - p)‖ = ‖q - p‖ * ‖r - p‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hn, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hre] at hsq
  nlinarith [sq_nonneg ((starRingEnd ℂ (q - p) * (r - p)).im)]

/-- `triMiddleAngle a b c` is strictly positive if and only if `a, b, c` are noncollinear. -/
theorem triMiddleAngle_pos_iff (a b c : ℂ) :
    0 < triMiddleAngle a b c ↔ ¬ Collinear ℝ ({a, b, c} : Set ℂ) := by
  rw [← im_conj_sub_mul_sub_eq_zero_iff, triMiddleAngle_def]
  split_ifs with h
  · simp only [lt_self_iff_false, h, not_true_eq_false]
  · simp only [h, not_false_eq_true, iff_true]
    have him_bca : (starRingEnd ℂ (c - b) * (a - b)).im ≠ 0 := by
      intro hb
      apply h
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im] at hb ⊢
      linarith
    exact lt_max_of_lt_left (lt_min (triVertexAngle_pos_of_im_ne_zero h)
      (triVertexAngle_pos_of_im_ne_zero him_bca))

/-- For distinct `q ≠ p` and `r ≠ p`, `|sin (arg (q - p) - arg (r - p))|` equals
`sin (triVertexAngle p q r)`. -/
theorem abs_sin_arg_sub_arg_eq_sin_triVertexAngle {p q r : ℂ} (hpq : p ≠ q) (hpr : p ≠ r) :
    |Real.sin (Complex.arg (q - p) - Complex.arg (r - p))| =
      Real.sin (triVertexAngle p q r) := by
  let u : ℂ := q - p
  let v : ℂ := r - p
  have hu : u ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hpr.symm
  have hu_polar : (‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u :=
    Complex.norm_mul_exp_arg_mul_I u
  have hv_polar : (‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I) = v :=
    Complex.norm_mul_exp_arg_mul_I v
  have hconj_u : starRingEnd ℂ u =
      (‖u‖ : ℂ) * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) := by
    conv_lhs => rw [← hu_polar]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_mul]
  have hprod : starRingEnd ℂ u * v =
      ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg v - Complex.arg u : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hconj_u, ← hv_polar]
    rw [Complex.ofReal_mul, show (‖u‖ : ℂ) * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) *
        ((‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I)) =
        (‖u‖ : ℂ) * (‖v‖ : ℂ) * (Complex.exp (-(Complex.arg u : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg v : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre :
      (starRingEnd ℂ u * v).re / (‖u‖ * ‖v‖) = Real.cos (Complex.arg u - Complex.arg v) := by
    have hd : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, mul_div_cancel_left₀ _ hd,
      ← Real.cos_neg, neg_sub]
  have hp : ¬ (p = q ∨ p = r) := by push Not; exact ⟨hpq, hpr⟩
  rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hp)]
  change |Real.sin (Complex.arg u - Complex.arg v)| =
    Real.sin (Real.arccos ((starRingEnd ℂ u * v).re / (‖u‖ * ‖v‖)))
  rw [hre, Real.sin_arccos, show 1 - Real.cos (Complex.arg u - Complex.arg v) ^ 2 =
    Real.sin (Complex.arg u - Complex.arg v) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (Complex.arg u - Complex.arg v)],
    Real.sqrt_sq_eq_abs]

private lemma median_eq_one_of_three (x y z : ℝ) :
    let m := max (min x y) (max (min y z) (min z x))
    m = x ∨ m = y ∨ m = z := by
  intro m
  rcases max_choice (min x y) (max (min y z) (min z x)) with h1 | h1
  · rcases min_choice x y with hx | hy
    · exact Or.inl (h1.trans hx)
    · exact Or.inr (Or.inl (h1.trans hy))
  · rcases max_choice (min y z) (min z x) with h2 | h2
    · rcases min_choice y z with hy | hz
      · exact Or.inr (Or.inl (h1.trans (h2.trans hy)))
      · exact Or.inr (Or.inr (h1.trans (h2.trans hz)))
    · rcases min_choice z x with hz | hx
      · exact Or.inr (Or.inr (h1.trans (h2.trans hz)))
      · exact Or.inl (h1.trans (h2.trans hx))

/-- Rolle's theorem along a segment: if entire functions `F, H` have equal modulus at distinct
points `c ≠ a`, there exists a point `p ∈ closedBall c ‖a - c‖` where the directional derivative
of `‖F‖² - ‖H‖²` in direction `arg (a - c)` vanishes. -/
theorem exists_mem_closedBall_dirDeriv_norm_sq_sub_eq_zero {F H : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hH : Differentiable ℂ H) {a c : ℂ} (hac : a ≠ c)
    (hc : ‖F c‖ = ‖H c‖) (ha : ‖F a‖ = ‖H a‖) :
    ∃ p ∈ Metric.closedBall c ‖a - c‖,
      dirDeriv (Complex.arg (a - c)) (fun z ↦ ‖F z‖ ^ 2 - ‖H z‖ ^ 2) p = 0 := by
  let θ : ℝ := Complex.arg (a - c)
  let e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let r : ℝ := ‖a - c‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hac)
  let Q : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 - ‖H z‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ Q (c + (t : ℂ) * e)
  have hQ_eq : Q = fun z ↦
      ((Complex.reCLM (F z)) ^ 2 + (Complex.imCLM (F z)) ^ 2) -
        ((Complex.reCLM (H z)) ^ 2 + (Complex.imCLM (H z)) ^ 2) := by
    ext z
    dsimp only [Q]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq]
  have hg_diff : Differentiable ℝ g := by
    have hF_real : Differentiable ℝ F := hF.restrictScalars ℝ
    have hH_real : Differentiable ℝ H := hH.restrictScalars ℝ
    have hline : Differentiable ℝ (fun t : ℝ ↦ c + (t : ℂ) * e) :=
      (differentiable_const c).add (Complex.ofRealCLM.differentiable.mul_const e)
    dsimp only [g]
    rw [hQ_eq]
    fun_prop
  have hg0 : g 0 = 0 := by simp [g, Q, hc]
  have hgr : g r = 0 := by
    have hend : c + (r : ℂ) * e = a := by
      dsimp only [r, e, θ]
      rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I (a - c), add_sub_cancel]
    simp [g, hend, Q, ha]
  obtain ⟨t₀, ht₀, hderiv0⟩ := exists_hasDerivAt_eq_zero hr_pos hg_diff.continuous.continuousOn
    (hg0.trans hgr.symm) (fun t _ ↦ (hg_diff t).hasDerivAt)
  let p : ℂ := c + (t₀ : ℂ) * e
  have hp_mem : p ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show p - c = (t₀ : ℂ) * e by dsimp only [p]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.1.le]
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [he_norm, mul_one]
    exact ht₀.2.le
  refine ⟨p, hp_mem, ?_⟩
  rw [dirDeriv_apply]
  have hshift_eq : (fun s : ℝ ↦ Q (p + (s : ℂ) * e)) = fun s : ℝ ↦ g (t₀ + s) := by
    ext s
    dsimp only [p, g]
    congr 1
    push_cast
    ring
  rw [hshift_eq]
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (t₀ + s)) (deriv g t₀ * 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
    have h2 : HasDerivAt g (deriv g t₀) (t₀ + 0) := by
      rw [add_zero]
      exact (hg_diff t₀).hasDerivAt
    exact h2.comp 0 h1
  rw [hcomp.deriv, hderiv0, zero_mul]

/-! ### 3. Deterministic Perturbation of Liouville Sets -/

private lemma exists_permuted_triples {ι : Type*} {a b c z : ι → ℂ} {f : ℂ → ℝ}
    (hf_nn : ∀ w : ℂ, 0 ≤ f w) (hpos : ∀ j : ι, 0 < triMiddleAngle (a j) (b j) (c j))
    (ha : IsFClose a z f) (hb : IsFClose b z f) (hc : IsFClose c z f) :
    ∃ (a' b' c' : ι → ℂ) (K₁ : ℝ), 0 < K₁ ∧
      (Set.range a' ∪ Set.range b' ∪ Set.range c' ⊆
        Set.range a ∪ Set.range b ∪ Set.range c) ∧
      (∀ j : ι, triVertexAngle (c' j) (a' j) (b' j) = triMiddleAngle (a j) (b j) (c j)) ∧
      (∀ j : ι, ‖a' j - z j‖ ≤ K₁ * f (z j) ∧
        ‖b' j - z j‖ ≤ K₁ * f (z j) ∧ ‖c' j - z j‖ ≤ K₁ * f (z j)) := by
  obtain ⟨κa, hκa_pos, hκa⟩ := isFClose_iff.mp ha
  obtain ⟨κb, hκb_pos, hκb⟩ := isFClose_iff.mp hb
  obtain ⟨κc, hκc_pos, hκc⟩ := isFClose_iff.mp hc
  let perm : ι → ℂ × ℂ × ℂ := fun j ↦
    if triMiddleAngle (a j) (b j) (c j) = triVertexAngle (a j) (b j) (c j) then
      (b j, c j, a j)
    else if triMiddleAngle (a j) (b j) (c j) = triVertexAngle (b j) (c j) (a j) then
      (c j, a j, b j)
    else
      (a j, b j, c j)
  let a' : ι → ℂ := fun j ↦ (perm j).1
  let b' : ι → ℂ := fun j ↦ (perm j).2.1
  let c' : ι → ℂ := fun j ↦ (perm j).2.2
  let K₁ : ℝ := max κa (max κb κc)
  refine ⟨a', b', c', K₁, lt_max_of_lt_left hκa_pos, ?_, ?_, ?_⟩
  · rintro u ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;>
      · dsimp only [a', b', c', perm]
        split_ifs
        all_goals first
          | exact Or.inl (Or.inl ⟨j, rfl⟩)
          | exact Or.inl (Or.inr ⟨j, rfl⟩)
          | exact Or.inr ⟨j, rfl⟩
  · intro j
    dsimp only [a', b', c', perm]
    by_cases h1 : triMiddleAngle (a j) (b j) (c j) = triVertexAngle (a j) (b j) (c j)
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : triMiddleAngle (a j) (b j) (c j) = triVertexAngle (b j) (c j) (a j)
      · rw [ite_eq_right_iff.mpr (absurd · h1), ite_eq_left_iff.mpr (absurd h2)]
        exact h2.symm
      · simp only [h1, h2, ↓reduceIte]
        have him_ne : (starRingEnd ℂ (b j - a j) * (c j - a j)).im ≠ 0 := fun him0 ↦ by
          have hp := hpos j
          rw [triMiddleAngle_eq_zero_of_im_eq_zero him0] at hp
          exact lt_irrefl 0 hp
        have hmed := median_eq_one_of_three (triVertexAngle (a j) (b j) (c j))
          (triVertexAngle (b j) (c j) (a j)) (triVertexAngle (c j) (a j) (b j))
        have hm_eq : triMiddleAngle (a j) (b j) (c j) =
            max (min (triVertexAngle (a j) (b j) (c j)) (triVertexAngle (b j) (c j) (a j)))
              (max (min (triVertexAngle (b j) (c j) (a j)) (triVertexAngle (c j) (a j) (b j)))
                (min (triVertexAngle (c j) (a j) (b j)) (triVertexAngle (a j) (b j) (c j)))) := by
          rw [triMiddleAngle_def, ite_eq_right_iff.mpr (absurd · him_ne)]
        rw [← hm_eq] at hmed
        rcases hmed with ha_eq | hb_eq | hc_eq
        · exact absurd ha_eq h1
        · exact absurd hb_eq h2
        · exact hc_eq.symm
  · intro j
    have h1 : ‖a j - z j‖ ≤ K₁ * f (z j) :=
      (hκa j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf_nn (z j)))
    have h2 : ‖b j - z j‖ ≤ K₁ * f (z j) :=
      (hκb j).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (hf_nn (z j)))
    have h3 : ‖c j - z j‖ ≤ K₁ * f (z j) :=
      (hκc j).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (hf_nn (z j)))
    dsimp only [a', b', c', perm]
    split_ifs <;> exact ⟨by assumption, by assumption, by assumption⟩

private lemma norm_sq_diff_and_mutual_close {γ K₁ : ℝ} (hγ : 0 < γ) (hK₁ : 0 < K₁)
    {z a c : ℂ} (hz1 : 1 < ‖z‖) (ha : ‖a - z‖ ≤ K₁ * Real.exp (-γ * ‖z‖ ^ 2))
    (hc : ‖c - z‖ ≤ K₁ * Real.exp (-γ * ‖z‖ ^ 2)) :
    let K₂ := 2 * K₁ / γ + K₁ ^ 2
    |‖c‖ ^ 2 - ‖z‖ ^ 2| ≤ K₂ ∧
      ‖a - c‖ ≤ 2 * K₁ * Real.exp (γ * K₂) * Real.exp (-γ * ‖c‖ ^ 2) ∧
      ‖c‖ ≤ (K₁ + 1) * ‖z‖ := by
  intro K₂
  have hexp_le_one : Real.exp (-γ * ‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
  have hcz_le : ‖c - z‖ ≤ K₁ := hc.trans (by nlinarith)
  have hnorm_cz : ‖c‖ ≤ ‖z‖ + ‖c - z‖ := by
    simpa [add_comm] using norm_add_le (c - z) z
  have habs_sub : |‖c‖ - ‖z‖| ≤ ‖c - z‖ := abs_norm_sub_norm_le c z
  have hz_exp : ‖z‖ * Real.exp (-γ * ‖z‖ ^ 2) ≤ γ⁻¹ := by
    have hsq : γ * ‖z‖ ≤ Real.exp (γ * ‖z‖ ^ 2) := by
      have h1 : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
      have h2 := Real.add_one_le_exp (γ * ‖z‖ ^ 2)
      nlinarith
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc ‖z‖ = γ⁻¹ * (γ * ‖z‖) := by rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
      _ ≤ γ⁻¹ * Real.exp (γ * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdiff : |‖c‖ ^ 2 - ‖z‖ ^ 2| ≤ K₂ := by
    calc |‖c‖ ^ 2 - ‖z‖ ^ 2|
        = (‖c‖ + ‖z‖) * |‖c‖ - ‖z‖| := by
          rw [show ‖c‖ ^ 2 - ‖z‖ ^ 2 = (‖c‖ + ‖z‖) * (‖c‖ - ‖z‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (2 * ‖z‖ + ‖c - z‖) * ‖c - z‖ := by
          refine mul_le_mul ?_ habs_sub (abs_nonneg _) (by positivity)
          linarith
      _ = 2 * ‖z‖ * ‖c - z‖ + ‖c - z‖ ^ 2 := by ring
      _ ≤ 2 * ‖z‖ * (K₁ * Real.exp (-γ * ‖z‖ ^ 2)) + K₁ ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
          exact pow_le_pow_left₀ (norm_nonneg _) hcz_le 2
      _ = 2 * K₁ * (‖z‖ * Real.exp (-γ * ‖z‖ ^ 2)) + K₁ ^ 2 := by ring
      _ ≤ 2 * K₁ * γ⁻¹ + K₁ ^ 2 := by gcongr
      _ = K₂ := by dsimp only [K₂]; ring
  have hexp_shift : Real.exp (-γ * ‖z‖ ^ 2) ≤ Real.exp (γ * K₂) * Real.exp (-γ * ‖c‖ ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hd := (abs_le.mp hdiff).2
    nlinarith
  have hac : ‖a - c‖ ≤ 2 * K₁ * Real.exp (γ * K₂) * Real.exp (-γ * ‖c‖ ^ 2) := by
    calc ‖a - c‖ = ‖(a - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖a - z‖ + ‖z - c‖ := norm_add_le _ _
      _ = ‖a - z‖ + ‖c - z‖ := by rw [norm_sub_rev z c]
      _ ≤ 2 * K₁ * Real.exp (-γ * ‖z‖ ^ 2) := by linarith
      _ ≤ 2 * K₁ * (Real.exp (γ * K₂) * Real.exp (-γ * ‖c‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_shift (by positivity)
      _ = 2 * K₁ * Real.exp (γ * K₂) * Real.exp (-γ * ‖c‖ ^ 2) := by ring
  exact ⟨hdiff, hac, by nlinarith⟩

private lemma wronskian_product_mem_fock_four_mul {α : ℝ} [hα : Fact (0 < α)]
    (F H : Complex.BargmannFockSpace α) :
    ∃ G : Complex.BargmannFockSpace (4 * α), ∀ w : ℂ,
      G w = F w * H w * (F w * deriv (H : ℂ → ℂ) w - deriv (F : ℂ → ℂ) w * H w) := by
  have hα_pos : 0 < α := hα.out
  obtain ⟨W, hW_eq⟩ := wronskian_mem_fock_two_mul F H
  let FH_2α : Complex.BargmannFockSpace (2 * α) :=
    Complex.BargmannFockSpace.mono (α + α) (2 * α) (by linarith)
      (Complex.BargmannFockSpace.mul F H)
  let G : Complex.BargmannFockSpace (4 * α) :=
    Complex.BargmannFockSpace.mono (2 * α + 2 * α) (4 * α) (by linarith)
      (Complex.BargmannFockSpace.mul FH_2α W)
  refine ⟨G, fun w ↦ ?_⟩
  dsimp only [G, FH_2α]
  rw [Complex.BargmannFockSpace.mono_apply, Complex.BargmannFockSpace.mul_apply,
    Complex.BargmannFockSpace.mono_apply, Complex.BargmannFockSpace.mul_apply, hW_eq w]

private lemma norm_wronskian_product_eq {u v u' v' : ℂ} (huv : ‖u‖ = ‖v‖) :
    ‖u * v * (u * v' - u' * v)‖ =
      ‖u‖ ^ 2 * ‖u' * starRingEnd ℂ u - v' * starRingEnd ℂ v‖ := by
  have hid : u * v * (u' * starRingEnd ℂ u - v' * starRingEnd ℂ v) =
      -((‖u‖ ^ 2 : ℝ) : ℂ) * (u * v' - u' * v) := by
    have h1 : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have h2 : v * starRingEnd ℂ v = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul', ← huv, Complex.ofReal_pow]
    calc u * v * (u' * starRingEnd ℂ u - v' * starRingEnd ℂ v)
        = u' * v * (u * starRingEnd ℂ u) - u * v' * (v * starRingEnd ℂ v) := by ring
      _ = -((‖u‖ ^ 2 : ℝ) : ℂ) * (u * v' - u' * v) := by rw [h1, h2]; ring
  have hnorm_id := congrArg norm hid
  rw [norm_mul, norm_mul, ← huv, ← sq, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at hnorm_id
  rw [norm_mul, norm_mul, ← huv, ← sq, ← hnorm_id]

private lemma wronskian_product_pointwise_decay {α γ β ε K₁ K₂ κ L : ℝ} [hα : Fact (0 < α)]
    (hγ_pos : 0 < γ) (hβ_pos : 0 < β) (hε_pos : 0 < ε) (hε_eq : ε = γ - 2 * α - β)
    (hK₁_pos : 0 < K₁) (hκ_pos : 0 < κ) (hL_pos : 0 < L)
    (F H : Complex.BargmannFockSpace α) {z a b c : ℂ}
    (hz1 : 1 < ‖z‖) (hcz1 : 1 < ‖c‖)
    (hr_sqrt : κ * Real.sqrt (2 * α + ε) / γ < ‖c‖)
    (hr_lin : (2 * α + ε) * κ / γ < ‖c‖)
    (hsq_diff : |‖c‖ ^ 2 - ‖z‖ ^ 2| ≤ K₂)
    (hac_η : ‖a - c‖ ≤ κ * Real.exp (-γ * ‖c‖ ^ 2))
    (hbc_η : ‖b - c‖ ≤ κ * Real.exp (-γ * ‖c‖ ^ 2))
    (hcz_div : ‖c‖ ≤ (K₁ + 1) * ‖z‖)
    (hphi : 0 < triVertexAngle c a b) (hphi_le : triVertexAngle c a b ≤ Real.pi / 2)
    (hang_z : ‖z‖ * Real.exp (-β * ‖z‖ ^ 2) ≤ L * triVertexAngle c a b)
    (hFc : ‖F c‖ = ‖H c‖) (hFa : ‖F a‖ = ‖H a‖) (hFb : ‖F b‖ = ‖H b‖) :
    ‖F c * H c * (F c * deriv (H : ℂ → ℂ) c - deriv (F : ℂ → ℂ) c * H c)‖ ≤
      (‖F‖ ^ 2 *
        ((4 * (2 * α + ε) ^ 2 / ε ^ (3 / 2 : ℝ) * (2 * α + ε + 1) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
          Real.pi * κ * L * (K₁ + 1)) * Real.exp (β * K₂)) *
        Real.exp (-(ε / 2) * ‖c‖ ^ 2) := by
  have hα_pos : 0 < α := hα.out
  have h2αε_pos : 0 < 2 * α + ε := by linarith
  have hcz_sq : ‖c‖ ≤ ‖c‖ ^ 2 := by nlinarith
  let η : ℝ := κ * Real.exp (-γ * ‖c‖ ^ 2)
  have hη0 : 0 ≤ η := by dsimp only [η]; positivity
  have hη1 : η ≤ (Real.sqrt (2 * α + ε))⁻¹ := by
    have hr2 : κ * Real.sqrt (2 * α + ε) ≤ γ * ‖c‖ := by
      linarith [(div_lt_iff₀ hγ_pos).mp hr_sqrt]
    have hexp : κ * Real.sqrt (2 * α + ε) ≤ Real.exp (γ * ‖c‖ ^ 2) := by
      have he := Real.add_one_le_exp (γ * ‖c‖ ^ 2)
      nlinarith
    dsimp only [η]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr h2αε_pos)).mpr (by linarith)
  have hη2 : (2 * α + ε) * ‖c‖ * η ≤ 1 := by
    have hr2 : (2 * α + ε) * κ ≤ γ * ‖c‖ := by
      linarith [(div_lt_iff₀ hγ_pos).mp hr_lin]
    have hexp : (2 * α + ε) * ‖c‖ * κ ≤ Real.exp (γ * ‖c‖ ^ 2) := by
      have he := Real.add_one_le_exp (γ * ‖c‖ ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right hr2 (norm_nonneg c)]
    dsimp only [η]
    rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hexp
  have hca_ne : c ≠ a := fun h_eq ↦ by
    rw [h_eq, triVertexAngle_self_left] at hphi
    exact lt_irrefl 0 hphi
  have hcb_ne : c ≠ b := fun h_eq ↦ by
    rw [h_eq, triVertexAngle_self_right] at hphi
    exact lt_irrefl 0 hphi
  let θ₁ : ℝ := Complex.arg (a - c)
  let θ₂ : ℝ := Complex.arg (b - c)
  have hsin_ge : 2 / Real.pi * triVertexAngle c a b ≤ |Real.sin (θ₁ - θ₂)| := by
    rw [abs_sin_arg_sub_arg_eq_sin_triVertexAngle hca_ne hcb_ne]
    exact Real.mul_le_sin hphi.le hphi_le
  have hsin_pos : 0 < |Real.sin (θ₁ - θ₂)| :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) Real.pi_pos) hphi) hsin_ge
  obtain ⟨p₁, hp₁_sub, hd₁⟩ := exists_mem_closedBall_dirDeriv_norm_sq_sub_eq_zero
    F.differentiable H.differentiable hca_ne.symm hFc hFa
  obtain ⟨p₂, hp₂_sub, hd₂⟩ := exists_mem_closedBall_dirDeriv_norm_sq_sub_eq_zero
    F.differentiable H.differentiable hcb_ne.symm hFc hFb
  have hp₁ : p₁ ∈ Metric.closedBall c η :=
    Metric.closedBall_subset_closedBall hac_η hp₁_sub
  have hp₂ : p₂ ∈ Metric.closedBall c η :=
    Metric.closedBall_subset_closedBall hbc_η hp₂_sub
  have hzp := zeroPerturbation_bound hε_pos hη0 hη1 hη2 F H (abs_pos.mp hsin_pos) hp₁ hp₂ hd₁ hd₂
  let M₀ : ℝ :=
    4 * (2 * α + ε) ^ 2 / ε ^ (3 / 2 : ℝ) * (2 * α + ε + 1) * (‖F‖ ^ 2 + ‖H‖ ^ 2)
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hdiv_sin : (|Real.sin (θ₁ - θ₂)|)⁻¹ ≤ Real.pi / (2 * triVertexAngle c a b) := by
    have hpos1 : 0 < 2 / Real.pi * triVertexAngle c a b :=
      mul_pos (div_pos (by norm_num) Real.pi_pos) hphi
    calc (|Real.sin (θ₁ - θ₂)|)⁻¹ ≤ (2 / Real.pi * triVertexAngle c a b)⁻¹ :=
          inv_anti₀ hpos1 hsin_ge
      _ = Real.pi / (2 * triVertexAngle c a b) := by field_simp [Real.pi_pos.ne', hphi.ne']
  have hinv_phi : (triVertexAngle c a b)⁻¹ ≤ L * Real.exp (β * ‖z‖ ^ 2) / ‖z‖ := by
    have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz1
    rw [inv_eq_one_div, div_le_div_iff₀ hphi hz_pos, one_mul]
    calc ‖z‖
        = (‖z‖ * Real.exp (-β * ‖z‖ ^ 2)) * Real.exp (β * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (L * triVertexAngle c a b) * Real.exp (β * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hang_z (Real.exp_pos _).le
      _ = L * Real.exp (β * ‖z‖ ^ 2) * triVertexAngle c a b := by ring
  have hcz_plus_one : ‖c‖ + 1 ≤ 2 * ‖c‖ := by linarith
  have hquot : ‖c‖ / ‖z‖ ≤ K₁ + 1 :=
    (div_le_iff₀ (lt_trans zero_lt_one hz1)).mpr hcz_div
  have hstep1 : ((‖c‖ + 1) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) / |Real.sin (θ₁ - θ₂)|) * η ≤
      Real.pi * κ * (‖c‖ * (triVertexAngle c a b)⁻¹) *
        Real.exp ((α + ε / 2) * ‖c‖ ^ 2) * Real.exp (-γ * ‖c‖ ^ 2) := by
    dsimp only [η]
    rw [div_eq_mul_inv]
    calc (‖c‖ + 1) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) * (|Real.sin (θ₁ - θ₂)|)⁻¹ *
          (κ * Real.exp (-γ * ‖c‖ ^ 2))
        ≤ (2 * ‖c‖) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
            (Real.pi / (2 * triVertexAngle c a b)) * (κ * Real.exp (-γ * ‖c‖ ^ 2)) := by gcongr
      _ = Real.pi * κ * (‖c‖ * (triVertexAngle c a b)⁻¹) *
            Real.exp ((α + ε / 2) * ‖c‖ ^ 2) * Real.exp (-γ * ‖c‖ ^ 2) := by ring
  have hstep2 : ‖c‖ * (triVertexAngle c a b)⁻¹ ≤ L * (K₁ + 1) * Real.exp (β * ‖z‖ ^ 2) := by
    calc ‖c‖ * (triVertexAngle c a b)⁻¹
        ≤ ‖c‖ * (L * Real.exp (β * ‖z‖ ^ 2) / ‖z‖) :=
          mul_le_mul_of_nonneg_left hinv_phi (norm_nonneg c)
      _ = L * (‖c‖ / ‖z‖) * Real.exp (β * ‖z‖ ^ 2) := by ring
      _ ≤ L * (K₁ + 1) * Real.exp (β * ‖z‖ ^ 2) := by gcongr
  have hW_est : ‖deriv (F : ℂ → ℂ) c * starRingEnd ℂ (F c) -
        deriv (H : ℂ → ℂ) c * starRingEnd ℂ (H c)‖ ≤
      (M₀ * Real.pi * κ * L * (K₁ + 1)) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
        Real.exp (-γ * ‖c‖ ^ 2) * Real.exp (β * ‖z‖ ^ 2) := by
    calc ‖deriv (F : ℂ → ℂ) c * starRingEnd ℂ (F c) -
            deriv (H : ℂ → ℂ) c * starRingEnd ℂ (H c)‖
        ≤ M₀ * (((‖c‖ + 1) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) / |Real.sin (θ₁ - θ₂)|) * η) := by
          dsimp only [M₀]; linarith [hzp]
      _ ≤ M₀ * (Real.pi * κ * (‖c‖ * (triVertexAngle c a b)⁻¹) *
            Real.exp ((α + ε / 2) * ‖c‖ ^ 2) * Real.exp (-γ * ‖c‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep1 hM₀_nn
      _ ≤ M₀ * (Real.pi * κ * (L * (K₁ + 1) * Real.exp (β * ‖z‖ ^ 2)) *
            Real.exp ((α + ε / 2) * ‖c‖ ^ 2) * Real.exp (-γ * ‖c‖ ^ 2)) := by gcongr
      _ = (M₀ * Real.pi * κ * L * (K₁ + 1)) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
            Real.exp (-γ * ‖c‖ ^ 2) * Real.exp (β * ‖z‖ ^ 2) := by ring
  have hF_sq : ‖F c‖ ^ 2 ≤ Real.exp (α * ‖c‖ ^ 2) * ‖F‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le c) 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    simpa [show (2 : ℝ) * (α / 2 * ‖c‖ ^ 2) = α * ‖c‖ ^ 2 by ring] using hsq
  have hexp_comb : Real.exp (α * ‖c‖ ^ 2) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
        Real.exp (-γ * ‖c‖ ^ 2) * Real.exp (β * ‖z‖ ^ 2) ≤
      Real.exp (β * K₂) * Real.exp (-(ε / 2) * ‖c‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hd : ‖z‖ ^ 2 - ‖c‖ ^ 2 ≤ K₂ := by linarith [(abs_le.mp hsq_diff).1]
    have hβd : β * (‖z‖ ^ 2 - ‖c‖ ^ 2) ≤ β * K₂ := mul_le_mul_of_nonneg_left hd hβ_pos.le
    have hid_exp : α * ‖c‖ ^ 2 + (α + ε / 2) * ‖c‖ ^ 2 + -γ * ‖c‖ ^ 2 + β * ‖z‖ ^ 2 =
        β * (‖z‖ ^ 2 - ‖c‖ ^ 2) + -(ε / 2) * ‖c‖ ^ 2 := by
      rw [hε_eq]; ring
    linarith [hid_exp, hβd]
  rw [norm_wronskian_product_eq hFc]
  calc ‖F c‖ ^ 2 * ‖deriv (F : ℂ → ℂ) c * starRingEnd ℂ (F c) -
          deriv (H : ℂ → ℂ) c * starRingEnd ℂ (H c)‖
      ≤ (Real.exp (α * ‖c‖ ^ 2) * ‖F‖ ^ 2) *
          ((M₀ * Real.pi * κ * L * (K₁ + 1)) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
            Real.exp (-γ * ‖c‖ ^ 2) * Real.exp (β * ‖z‖ ^ 2)) :=
        mul_le_mul hF_sq hW_est (norm_nonneg _) (by positivity)
    _ = ‖F‖ ^ 2 * (M₀ * Real.pi * κ * L * (K₁ + 1)) *
          (Real.exp (α * ‖c‖ ^ 2) * Real.exp ((α + ε / 2) * ‖c‖ ^ 2) *
            Real.exp (-γ * ‖c‖ ^ 2) * Real.exp (β * ‖z‖ ^ 2)) := by ring
    _ ≤ ‖F‖ ^ 2 * (M₀ * Real.pi * κ * L * (K₁ + 1)) *
          (Real.exp (β * K₂) * Real.exp (-(ε / 2) * ‖c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ = _ := by dsimp only [M₀]; ring

/-- If `Λ` is a Liouville set for `BargmannFockSpace (4 * α)` and sequences `a, b, c : Λ → ℂ` are
`exp (-γ ‖z‖²)`-close to `Λ` (`γ > 2 * α`) and satisfy `IsAngleCondition α γ Λ a b c`, then
`Set.range a ∪ Set.range b ∪ Set.range c` is a uniqueness set for phase retrieval in
`BargmannFockSpace α`. -/
theorem isFockPhaseRetrievalSet_of_isAngleCondition {α γ : ℝ} [hα : Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ : Set ℂ} (hΛ : IsFockLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hang : IsAngleCondition α γ Λ a b c) :
    IsFockPhaseRetrievalSet α (Set.range a ∪ Set.range b ∪ Set.range c) := by
  have hα_pos : 0 < α := hα.out
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨κa, hκa_pos, hκa⟩ := isFClose_iff.mp ha
  obtain ⟨κb, hκb_pos, hκb⟩ := isFClose_iff.mp hb
  obtain ⟨κc, hκc_pos, hκc⟩ := isFClose_iff.mp hc
  obtain ⟨β, ⟨hβ_pos, hβ_lt⟩, L, hL_pos, hangle⟩ := isAngleCondition_iff.mp hang
  let Λ₁ : Set ℂ := Λ \ Metric.closedBall 0 1
  have hΛ₁ : IsFockLiouvilleSet (4 * α) Λ₁ := hΛ.diff_closedBall 1
  let ι : Λ₁ → Λ := fun z ↦ ⟨z.1, z.2.1⟩
  let a₁ : Λ₁ → ℂ := fun z ↦ a (ι z)
  let b₁ : Λ₁ → ℂ := fun z ↦ b (ι z)
  let c₁ : Λ₁ → ℂ := fun z ↦ c (ι z)
  have hnorm_gt_one : ∀ z : Λ₁, 1 < ‖(z : ℂ)‖ := fun z ↦ by
    have hz := z.2.2
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  have hphi_pos : ∀ z : Λ₁, 0 < triMiddleAngle (a₁ z) (b₁ z) (c₁ z) := fun z ↦ by
    have hz1 := hnorm_gt_one z
    have hpos_lhs : 0 < ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) :=
      mul_pos (by linarith) (Real.exp_pos _)
    have hle : ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤
      L * triMiddleAngle (a₁ z) (b₁ z) (c₁ z) := hangle (ι z)
    nlinarith
  have ha₁ : IsFClose a₁ Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) :=
    isFClose_iff.mpr ⟨κa, hκa_pos, fun z ↦ hκa (ι z)⟩
  have hb₁ : IsFClose b₁ Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) :=
    isFClose_iff.mpr ⟨κb, hκb_pos, fun z ↦ hκb (ι z)⟩
  have hc₁ : IsFClose c₁ Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) :=
    isFClose_iff.mpr ⟨κc, hκc_pos, fun z ↦ hκc (ι z)⟩
  obtain ⟨a', b', c', K₁, hK₁_pos, hperm_sub, hperm_angle, hclose'⟩ :=
    exists_permuted_triples (fun _ ↦ (Real.exp_pos _).le) hphi_pos ha₁ hb₁ hc₁
  have hsub_all : Set.range a' ∪ Set.range b' ∪ Set.range c' ⊆
      Set.range a ∪ Set.range b ∪ Set.range c := by
    refine hperm_sub.trans ?_
    rintro u ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩)
    · exact Or.inl (Or.inl ⟨ι z, rfl⟩)
    · exact Or.inl (Or.inr ⟨ι z, rfl⟩)
    · exact Or.inr ⟨ι z, rfl⟩
  refine IsFockPhaseRetrievalSet.mono hsub_all ?_
  have hc'_fclose : IsFClose c' Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) :=
    isFClose_iff.mpr ⟨K₁, hK₁_pos, fun z ↦ (hclose' z).2.2⟩
  have hC_liouv : IsFockLiouvilleSet (4 * α) (Set.range c') :=
    isFockLiouvilleSet_of_isFClose hΛ₁ (by linarith : (4 * α) / 2 < γ) hc'_fclose
  have hC_uniq : Complex.IsFockUniquenessSet α (Set.range c') :=
    hC_liouv.isFockUniquenessSet.anti_weight (by linarith : α ≤ 4 * α)
  rw [isFockPhaseRetrievalSet_iff]
  intro F H hFH
  refine phaseEquiv_of_wronskian_product_eq_zero hC_uniq (fun u hu ↦ hFH u (Or.inr hu)) ?_
  obtain ⟨G, hG_apply⟩ := wronskian_product_mem_fock_four_mul F H
  let K₂ : ℝ := 2 * K₁ / γ + K₁ ^ 2
  let κ : ℝ := 2 * K₁ * Real.exp (γ * K₂)
  have hκ_pos : 0 < κ := by positivity
  let ε : ℝ := γ - 2 * α - β
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let R₀ : ℝ := max 1 (max (κ * Real.sqrt (2 * α + ε) / γ) ((2 * α + ε) * κ / γ))
  let K₆ : ℝ := ‖F‖ ^ 2 *
    ((4 * (2 * α + ε) ^ 2 / ε ^ (3 / 2 : ℝ) * (2 * α + ε + 1) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
      Real.pi * κ * L * (K₁ + 1)) * Real.exp (β * K₂)
  have hK₆_nn : 0 ≤ K₆ := by dsimp only [K₆]; positivity
  have hG_decay : ∀ z : Λ₁, R₀ < ‖c' z‖ →
      ‖G (c' z)‖ ≤ K₆ * Real.exp (-(ε / 2) * ‖c' z‖ ^ 2) := fun z hR₀ ↦ by
    have ha_est := norm_sq_diff_and_mutual_close hγ_pos hK₁_pos (hnorm_gt_one z)
      (hclose' z).1 (hclose' z).2.2
    have hb_est := norm_sq_diff_and_mutual_close hγ_pos hK₁_pos (hnorm_gt_one z)
      (hclose' z).2.1 (hclose' z).2.2
    have hphi_v : 0 < triVertexAngle (c' z) (a' z) (b' z) := by
      rw [hperm_angle z]; exact hphi_pos z
    have hphi_le : triVertexAngle (c' z) (a' z) (b' z) ≤ Real.pi / 2 := by
      rw [hperm_angle z]; exact triMiddleAngle_le_pi_div_two _ _ _
    have hang_z : ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤
        L * triVertexAngle (c' z) (a' z) (b' z) := by
      rw [hperm_angle z]; exact hangle (ι z)
    rw [hG_apply (c' z)]
    exact wronskian_product_pointwise_decay hγ_pos hβ_pos hε_pos rfl hK₁_pos hκ_pos hL_pos F H
      (hnorm_gt_one z) (lt_of_le_of_lt (le_max_left _ _) hR₀)
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR₀)
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hR₀)
      ha_est.1 ha_est.2.1 hb_est.2.1 ha_est.2.2 hphi_v hphi_le hang_z
      (hFH (c' z) (Or.inr ⟨z, rfl⟩)) (hFH (a' z) (Or.inl (Or.inl ⟨z, rfl⟩)))
      (hFH (b' z) (Or.inl (Or.inr ⟨z, rfl⟩)))
  have hG_bdd : ∃ M : ℝ, ∀ u ∈ Set.range c', ‖G u‖ ≤ M := by
    refine ⟨max (Real.exp (2 * α * R₀ ^ 2) * ‖G‖) K₆, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hR : ‖c' z‖ ≤ R₀
    · have hsq : ‖c' z‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      have hle : ‖G (c' z)‖ ≤ Real.exp (2 * α * R₀ ^ 2) * ‖G‖ := by
        calc ‖G (c' z)‖ ≤ Real.exp ((4 * α) / 2 * ‖c' z‖ ^ 2) * ‖G‖ := G.norm_apply_le (c' z)
          _ = Real.exp (2 * α * ‖c' z‖ ^ 2) * ‖G‖ := by ring_nf
          _ ≤ Real.exp (2 * α * R₀ ^ 2) * ‖G‖ := by gcongr
      exact hle.trans (le_max_left _ _)
    · push Not at hR
      have hexp1 : Real.exp (-(ε / 2) * ‖c' z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖c' z‖])
      exact ((hG_decay z hR).trans (by nlinarith)).trans (le_max_right _ _)
  obtain ⟨c₀, hc₀⟩ := isFockLiouvilleSet_iff.mp hC_liouv G hG_bdd
  have hc₀_zero : c₀ = 0 := by
    by_contra hne
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hne
    let R₁ : ℝ := max R₀ (max 1 (2 * (K₆ + 1) / (ε * ‖c₀‖)))
    obtain ⟨_, ⟨z, rfl⟩, hR₁⟩ := hC_liouv.unbounded R₁
    have hR₀_lt : R₀ < ‖c' z‖ := lt_of_le_of_lt (le_max_left _ _) hR₁
    have h1_lt : 1 < ‖c' z‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR₁
    have hbig_lt : 2 * (K₆ + 1) / (ε * ‖c₀‖) < ‖c' z‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hR₁
    have hdec := hG_decay z hR₀_lt
    rw [hc₀ (c' z)] at hdec
    have hmul_le : ‖c₀‖ * Real.exp ((ε / 2) * ‖c' z‖ ^ 2) ≤ K₆ := by
      calc ‖c₀‖ * Real.exp ((ε / 2) * ‖c' z‖ ^ 2)
          ≤ K₆ * Real.exp (-(ε / 2) * ‖c' z‖ ^ 2) * Real.exp ((ε / 2) * ‖c' z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le
        _ = K₆ := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hcz_sq : ‖c' z‖ ≤ ‖c' z‖ ^ 2 := by nlinarith
    have hlin : K₆ + 1 < ‖c₀‖ * ((ε / 2) * ‖c' z‖ ^ 2) := by
      have h1 := (div_lt_iff₀ (mul_pos hε_pos hc₀_pos)).mp hbig_lt
      nlinarith
    have hexp_ge := Real.add_one_le_exp ((ε / 2) * ‖c' z‖ ^ 2)
    nlinarith
  intro w
  rw [← hG_apply w, hc₀ w, hc₀_zero]

/-- Uniformly noncollinear perturbations `a, b, c` that are `exp (-γ ‖z‖²)`-close (`γ > 2 * α`) to
a `BargmannFockSpace (4 * α)` Liouville set `Λ` form a uniqueness set for phase retrieval in
`BargmannFockSpace α`. -/
theorem isFockPhaseRetrievalSet_of_areUniformlyNoncollinear {α γ : ℝ} [Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ : Set ℂ} (hΛ : IsFockLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (huc : AreUniformlyNoncollinear a b c) :
    IsFockPhaseRetrievalSet α (Set.range a ∪ Set.range b ∪ Set.range c) :=
  isFockPhaseRetrievalSet_of_isAngleCondition hγ hΛ ha hb hc (huc.isAngleCondition hγ)

/-! ### 4. Sharpness Counterexamples on Parallel Lines and Lattices -/

/-- No union of equidistant parallel lines `e^{iθ} (ℝ + i ν ℤ)` (`ν > 0`) is a uniqueness set for
phase retrieval in `BargmannFockSpace α`. -/
theorem not_isFockPhaseRetrievalSet_parallel_lines {α : ℝ} [hα : Fact (0 < α)] {ν : ℝ}
    (hν : 0 < ν) (θ : ℝ) :
    ¬ IsFockPhaseRetrievalSet α
        {z : ℂ | ∃ (x : ℝ) (k : ℤ),
          z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I)} := by
  intro hPR
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.out.ne'
  let β : ℂ := ((Real.pi / ν : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let w : ℂ := starRingEnd ℂ (β / (α : ℂ))
  let F : Complex.BargmannFockSpace α :=
    Complex.fockKernel α 0 + Complex.I • Complex.fockKernel α w
  let H : Complex.BargmannFockSpace α :=
    Complex.fockKernel α 0 - Complex.I • Complex.fockKernel α w
  have hw_mul : ∀ z : ℂ, (α : ℂ) * starRingEnd ℂ w * z = β * z := fun z ↦ by
    dsimp only [w]
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_div_cancel₀ _ hα_ne]
  have hF_eval : ∀ z : ℂ, F z = 1 + Complex.I * Complex.exp (β * z) := fun z ↦ by
    dsimp only [F]
    simp [Complex.fockKernel_apply, hw_mul z]
  have hH_eval : ∀ z : ℂ, H z = 1 - Complex.I * Complex.exp (β * z) := fun z ↦ by
    dsimp only [H]
    simp [Complex.fockKernel_apply, hw_mul z]
  have heq_mod : ∀ z ∈ {z : ℂ | ∃ (x : ℝ) (k : ℤ),
      z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I)},
      ‖F z‖ = ‖H z‖ := by
    rintro z ⟨x, k, rfl⟩
    have hβz : β * (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I)) =
        ((Real.pi * x / ν : ℝ) : ℂ) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [β]
      have hexp_one :
          Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
          Complex.exp_zero]
      have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
      calc ((Real.pi / ν : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I))
          = ((Real.pi / ν : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) *
              ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I) := by ring
        _ = ((Real.pi / ν : ℝ) : ℂ) * ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I) := by
            rw [hexp_one, mul_one]
        _ = ((Real.pi * x / ν : ℝ) : ℂ) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
            push_cast
            field_simp [hν_ne]
    let r : ℝ := Real.exp (Real.pi * x / ν) * (-1 : ℝ) ^ k
    have hexp_real : Complex.exp (β * (Complex.exp (Complex.I * (θ : ℂ)) *
        ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I))) = (r : ℂ) := by
      rw [hβz, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      dsimp only [r]
      push_cast
      rfl
    have hconj : starRingEnd ℂ (F (Complex.exp (Complex.I * (θ : ℂ)) *
        ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I))) =
        H (Complex.exp (Complex.I * (θ : ℂ)) *
          ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I)) := by
      rw [hF_eval, hH_eval, hexp_real, map_add, map_one, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, sub_eq_add_neg]
    rw [← Complex.norm_conj, hconj]
  have hpe := isFockPhaseRetrievalSet_iff.mp hPR F H heq_mod
  obtain ⟨φ, hφ⟩ := Gabor.phaseEquiv_iff.mp hpe
  let z₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (((ν / 2 : ℝ) : ℂ) * Complex.I)
  have hβz₁ : β * z₁ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [β, z₁]
    have hexp_one :
        Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    calc ((Real.pi / ν : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) * (((ν / 2 : ℝ) : ℂ) * Complex.I))
        = ((Real.pi / ν : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) *
            (((ν / 2 : ℝ) : ℂ) * Complex.I) := by ring
      _ = ((Real.pi / ν : ℝ) : ℂ) * (((ν / 2 : ℝ) : ℂ) * Complex.I) := by rw [hexp_one, mul_one]
      _ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast
          field_simp [hν_ne]
  have hexp_z₁ : Complex.exp (β * z₁) = Complex.I := by
    rw [hβz₁, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hFz₁ : F z₁ = 0 := by
    rw [hF_eval, hexp_z₁, Complex.I_mul_I, add_neg_cancel]
  have hHz₁ : H z₁ = 2 := by
    rw [hH_eval, hexp_z₁, Complex.I_mul_I, sub_neg_eq_add]
    norm_num
  have heval := hφ z₁
  rw [hFz₁, hHz₁] at heval
  have hnorm := congrArg norm heval
  rw [norm_zero, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] at hnorm
  norm_num at hnorm

private lemma lattice_subset_parallel_lines {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    let θ := Complex.arg ω₁
    let ν := |(Complex.exp (-Complex.I * (θ : ℂ)) * ω₂).im|
    0 < ν ∧ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ⊆
      {z : ℂ | ∃ (x : ℝ) (k : ℤ),
        z = Complex.exp (Complex.I * (θ : ℂ)) * ((x : ℂ) + (k : ℂ) * (ν : ℂ) * Complex.I)} := by
  intro θ ν
  let w₂ : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * ω₂
  have hω₁_polar : ω₁ = Complex.exp (Complex.I * (θ : ℂ)) * (‖ω₁‖ : ℂ) := by
    dsimp only [θ]
    rw [mul_comm (Complex.exp _), mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I ω₁).symm
  have hω₂_eq : ω₂ = Complex.exp (Complex.I * (θ : ℂ)) * w₂ := by
    dsimp only [w₂]
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hw₂_im_ne : w₂.im ≠ 0 := by
    intro him0
    apply hω
    have hconj : starRingEnd ℂ ω₁ = (‖ω₁‖ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      conv_lhs => rw [hω₁_polar]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, mul_comm]
    rw [hconj, mul_assoc, Complex.im_ofReal_mul]
    exact mul_eq_zero_of_right ‖ω₁‖ him0
  refine ⟨abs_pos.mpr hw₂_im_ne, fun z hz ↦ ?_⟩
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hz
  let s : ℤ := if 0 ≤ w₂.im then 1 else -1
  have hs_mul : (s : ℝ) * ν = w₂.im := by
    change (s : ℝ) * |w₂.im| = w₂.im
    dsimp only [s]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn]; simp
    · push Not at hnn
      rw [abs_of_neg hnn]; simp
  have hw₂_decomp : w₂ = (w₂.re : ℂ) + ((s : ℂ) * (ν : ℂ)) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w₂, ← hs_mul]
    push_cast
    ring
  refine ⟨(m : ℝ) * ‖ω₁‖ + (n : ℝ) * w₂.re, n * s, ?_⟩
  calc m • ω₁ + n • ω₂
      = (m : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (‖ω₁‖ : ℂ)) +
          (n : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) *
            ((w₂.re : ℂ) + ((s : ℂ) * (ν : ℂ)) * Complex.I)) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, ← hω₁_polar, ← hw₂_decomp, ← hω₂_eq]
    _ = Complex.exp (Complex.I * (θ : ℂ)) *
          ((((m : ℝ) * ‖ω₁‖ + (n : ℝ) * w₂.re : ℝ) : ℂ) +
            ((n * s : ℤ) : ℂ) * (ν : ℂ) * Complex.I) := by
        push_cast; ring

/-- No planar lattice `span_ℤ {ω₁, ω₂}` (`(conj ω₁ * ω₂).im ≠ 0`) is a uniqueness set for phase
retrieval in `BargmannFockSpace α`. -/
theorem not_isFockPhaseRetrievalSet_lattice {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    ¬ IsFockPhaseRetrievalSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
  obtain ⟨hν, hsub⟩ := lattice_subset_parallel_lines hω
  exact fun hPR ↦ not_isFockPhaseRetrievalSet_parallel_lines hν _ (hPR.mono hsub)

/-- No invertible real matrix lattice `Complex.realMatrixLattice A` (`A.det ≠ 0`) is a uniqueness
set for phase retrieval in `BargmannFockSpace α`. -/
theorem not_isFockPhaseRetrievalSet_realMatrixLattice {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ¬ IsFockPhaseRetrievalSet α (Complex.realMatrixLattice A) := by
  rw [Complex.realMatrixLattice_eq_span_int_pair]
  refine not_isFockPhaseRetrievalSet_lattice ?_
  have him : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
    rw [Matrix.det_fin_two]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  rwa [him]

/-- Dropping `IsAngleCondition` while keeping `exp (-γ ‖z‖²)`-closeness to any planar lattice `Λ`
fails phase retrieval: there exist pairwise distinct sequences `a, b, c : Λ → ℂ`, each
`exp (-γ ‖z‖²)`-close to `Λ`, whose union is not a phase-retrieval uniqueness set in
`BargmannFockSpace α`. -/
theorem exists_isFClose_not_isFockPhaseRetrievalSet_of_lattice {α : ℝ} [Fact (0 < α)] (γ : ℝ)
    {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    let Λ : Set ℂ := (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)
    ∃ a b c : Λ → ℂ,
      (∀ z : Λ, a z ≠ b z ∧ b z ≠ c z ∧ a z ≠ c z) ∧
      IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      ¬ IsFockPhaseRetrievalSet α (Set.range a ∪ Set.range b ∪ Set.range c) := by
  intro Λ
  let θ : ℝ := Complex.arg ω₁
  let ν : ℝ := |(Complex.exp (-Complex.I * (θ : ℂ)) * ω₂).im|
  obtain ⟨hν, hsub⟩ := lattice_subset_parallel_lines hω
  let eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have heθ_norm : ‖eθ‖ = 1 := by
    dsimp only [eθ]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have heθ_ne : eθ ≠ 0 := Complex.exp_ne_zero _
  let δ : Λ → ℝ := fun z ↦ Real.exp (-γ * ‖(z : ℂ)‖ ^ 2)
  let a : Λ → ℂ := fun z ↦ (z : ℂ)
  let b : Λ → ℂ := fun z ↦ (z : ℂ) + eθ * (δ z : ℂ)
  let c : Λ → ℂ := fun z ↦ (z : ℂ) - eθ * (δ z : ℂ)
  refine ⟨a, b, c, fun z ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hδ_pos : 0 < δ z := Real.exp_pos _
    have hstep_ne : eθ * (δ z : ℂ) ≠ 0 :=
      mul_ne_zero heθ_ne (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
    refine ⟨fun h ↦ hstep_ne ?_, fun h ↦ hstep_ne ?_, fun h ↦ hstep_ne ?_⟩
    · dsimp only [a, b] at h
      linear_combination -h
    · dsimp only [b, c] at h
      have h2 : (2 : ℂ) * (eθ * (δ z : ℂ)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · dsimp only [a, c] at h
      linear_combination h
  · exact isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ by
      dsimp only [a]; rw [sub_self, norm_zero]; positivity⟩
  · refine isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ ?_⟩
    dsimp only [b, δ]
    rw [add_sub_cancel_left, norm_mul, heθ_norm, one_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · refine isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ ?_⟩
    dsimp only [c, δ]
    rw [sub_sub_cancel_left, norm_neg, norm_mul, heθ_norm, one_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · intro hPR
    refine not_isFockPhaseRetrievalSet_parallel_lines hν θ (hPR.mono ?_)
    rintro u ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩)
    · exact hsub z.2
    · obtain ⟨x, k, hzx⟩ := hsub z.2
      refine ⟨x + δ z, k, ?_⟩
      dsimp only [b, eθ]
      rw [hzx]
      push_cast
      ring
    · obtain ⟨x, k, hzx⟩ := hsub z.2
      refine ⟨x - δ z, k, ?_⟩
      dsimp only [c, eθ]
      rw [hzx]
      push_cast
      ring

private lemma triMiddleAngle_zero_one_I : triMiddleAngle 0 1 Complex.I = Real.pi / 4 := by
  have him : (starRingEnd ℂ ((1 : ℂ) - 0) * (Complex.I - 0)).im ≠ 0 := by simp
  have hne0 : ¬ ((0 : ℂ) = 1 ∨ (0 : ℂ) = Complex.I) := by
    rintro (h | h)
    · norm_num at h
    · have := congrArg Complex.im h; simp at this
  have hv0 : triVertexAngle 0 1 Complex.I = Real.pi / 2 := by
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hne0)]
    have hre : (starRingEnd ℂ ((1 : ℂ) - 0) * (Complex.I - 0)).re = 0 := by simp
    rw [hre, zero_div, Real.arccos_zero]
  have hnorm_sub : ‖Complex.I - (1 : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hnorm_one_sub : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [norm_sub_rev, hnorm_sub]
  have hcos_pi4 : (1 : ℝ) / Real.sqrt 2 = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, div_eq_div_iff (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero,
      one_mul, Real.mul_self_sqrt zero_le_two]
  have hv1 : triVertexAngle 1 Complex.I 0 = Real.pi / 4 := by
    have hne1 : ¬ ((1 : ℂ) = Complex.I ∨ (1 : ℂ) = 0) := by
      rintro (h | h)
      · have := congrArg Complex.im h; simp at this
      · norm_num at h
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hne1)]
    have hre : (starRingEnd ℂ (Complex.I - 1) * ((0 : ℂ) - 1)).re = 1 := by simp
    rw [hre, hnorm_sub, show ‖(0 : ℂ) - 1‖ = 1 by simp, mul_one, hcos_pi4]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hvI : triVertexAngle Complex.I 0 1 = Real.pi / 4 := by
    have hneI : ¬ (Complex.I = 0 ∨ Complex.I = 1) := by
      rintro (h | h) <;> { have := congrArg Complex.im h; simp at this }
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hneI)]
    have hre : (starRingEnd ℂ ((0 : ℂ) - Complex.I) * (1 - Complex.I)).re = 1 := by simp
    rw [hre, show ‖(0 : ℂ) - Complex.I‖ = 1 by simp, one_mul, hnorm_one_sub, hcos_pi4]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  rw [triMiddleAngle_def, ite_eq_right_iff.mpr (absurd · him), hv0, hv1, hvI]
  have hle : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp [min_eq_right hle, min_eq_left hle]

/-- Dropping `exp (-γ ‖z‖²)`-closeness while keeping uniform closeness and `IsAngleCondition`
fails phase retrieval: on the lattice `Λ = span_ℤ {2v, 2iv}` (`v > 0`), the uniformly noncollinear
`v`-close shifts `a z = z`, `b z = z + v`, `c z = z + i v` satisfy `IsAngleCondition α γ Λ a b c`
(`γ > 2 * α`) and `IsUniformlyClose`, yet their union lies in the refined lattice `span_ℤ {v, iv}`
and is not a phase-retrieval uniqueness set in `BargmannFockSpace α`. -/
theorem exists_isAngleCondition_uniformlyClose_not_isFockPhaseRetrievalSet
    {α γ v : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ) (hv : 0 < v) :
    let Λ : Set ℂ :=
      (Submodule.span ℤ ({(2 * v : ℂ), Complex.I * (2 * v : ℂ)} : Set ℂ) : Set ℂ)
    ∃ a b c : Λ → ℂ,
      AreUniformlyNoncollinear a b c ∧
      IsAngleCondition α γ Λ a b c ∧
      IsDeltaUniformlyClose v a Subtype.val ∧
      IsDeltaUniformlyClose v b Subtype.val ∧
      IsDeltaUniformlyClose v c Subtype.val ∧
      IsUniformlyClose (Set.range a) Λ ∧
      IsUniformlyClose (Set.range b) Λ ∧
      IsUniformlyClose (Set.range c) Λ ∧
      ¬ IsFockPhaseRetrievalSet α (Set.range a ∪ Set.range b ∪ Set.range c) := by
  intro Λ
  let a : Λ → ℂ := fun z ↦ (z : ℂ)
  let b : Λ → ℂ := fun z ↦ (z : ℂ) + (v : ℂ)
  let c : Λ → ℂ := fun z ↦ (z : ℂ) + Complex.I * (v : ℂ)
  have huc : AreUniformlyNoncollinear a b c := by
    rw [areUniformlyNoncollinear_iff]
    refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, fun z ↦ ?_⟩
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hang_eq : triMiddleAngle (a z) (b z) (c z) = Real.pi / 4 := by
      dsimp only [a, b, c]
      calc triMiddleAngle (z : ℂ) ((z : ℂ) + (v : ℂ)) ((z : ℂ) + Complex.I * (v : ℂ))
          = triMiddleAngle (0 + (z : ℂ)) ((v : ℂ) + (z : ℂ))
              (Complex.I * (v : ℂ) + (z : ℂ)) := by simp [add_comm]
        _ = triMiddleAngle 0 (v : ℂ) (Complex.I * (v : ℂ)) :=
            triMiddleAngle_add_const 0 (v : ℂ) (Complex.I * (v : ℂ)) (z : ℂ)
        _ = triMiddleAngle ((v : ℂ) * 0) ((v : ℂ) * 1) ((v : ℂ) * Complex.I) := by
            simp [mul_comm]
        _ = triMiddleAngle 0 1 Complex.I := triMiddleAngle_const_mul 0 1 Complex.I hv_ne
        _ = Real.pi / 4 := triMiddleAngle_zero_one_I
    rw [hang_eq]
  have ha_inj : Function.Injective a := fun z₁ z₂ h ↦ Subtype.ext h
  have hb_inj : Function.Injective b := fun z₁ z₂ h ↦ Subtype.ext (add_right_cancel h)
  have hc_inj : Function.Injective c := fun z₁ z₂ h ↦ Subtype.ext (add_right_cancel h)
  refine ⟨a, b, c, huc, huc.isAngleCondition hγ,
    isDeltaUniformlyClose_iff.mpr ⟨hv.le, fun z ↦ by simp [a, hv.le]⟩,
    isDeltaUniformlyClose_iff.mpr ⟨hv.le, fun z ↦ by
      dsimp only [b]
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hv.le]⟩,
    isDeltaUniformlyClose_iff.mpr ⟨hv.le, fun z ↦ by
      dsimp only [c]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hv.le]⟩,
    isUniformlyClose_iff.mpr ⟨Λ, Equiv.ofInjective a ha_inj, Equiv.refl Λ, v, hv.le, fun z ↦ by
      simp [Equiv.ofInjective_apply, a, hv.le]⟩,
    isUniformlyClose_iff.mpr ⟨Λ, Equiv.ofInjective b hb_inj, Equiv.refl Λ, v, hv.le, fun z ↦ by
      simp only [Equiv.ofInjective_apply, Equiv.refl_apply, b, add_sub_cancel_left,
        Complex.norm_real, Real.norm_of_nonneg hv.le, le_rfl]⟩,
    isUniformlyClose_iff.mpr ⟨Λ, Equiv.ofInjective c hc_inj, Equiv.refl Λ, v, hv.le, fun z ↦ by
      simp only [Equiv.ofInjective_apply, Equiv.refl_apply, c, add_sub_cancel_left, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hv.le, le_rfl]⟩,
    ?_⟩
  let ΓSub : Submodule ℤ ℂ := Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ)
  have hv_mem : (v : ℂ) ∈ ΓSub := Submodule.subset_span (by simp)
  have hiv_mem : Complex.I * (v : ℂ) ∈ ΓSub := Submodule.subset_span (by simp)
  have hΛ_sub_Γ : Λ ⊆ (ΓSub : Set ℂ) := by
    dsimp only [Λ]
    exact Submodule.span_le.mpr (by
      rintro w (rfl | rfl)
      · simpa [two_zsmul, two_mul] using ΓSub.add_mem hv_mem hv_mem
      · simpa [two_zsmul, two_mul, mul_add] using ΓSub.add_mem hiv_mem hiv_mem)
  have hU_sub_Γ : Set.range a ∪ Set.range b ∪ Set.range c ⊆ (ΓSub : Set ℂ) := by
    rintro u ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩)
    · exact hΛ_sub_Γ z.2
    · exact ΓSub.add_mem (hΛ_sub_Γ z.2) hv_mem
    · exact ΓSub.add_mem (hΛ_sub_Γ z.2) hiv_mem
  have him_Γ : (starRingEnd ℂ (v : ℂ) * (Complex.I * (v : ℂ))).im ≠ 0 := by
    have heq : (starRingEnd ℂ (v : ℂ) * (Complex.I * (v : ℂ))).im = v ^ 2 := by
      simp [Complex.mul_im, Complex.conj_ofReal, sq]
    rw [heq]
    positivity
  exact fun hPR ↦ not_isFockPhaseRetrievalSet_lattice him_Γ (hPR.mono hU_sub_Γ)

end Papers.arxiv_2308_00385
