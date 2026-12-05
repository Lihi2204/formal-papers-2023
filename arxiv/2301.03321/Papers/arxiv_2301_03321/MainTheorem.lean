module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03321.DistortionAndInterleaving
public import Papers.arxiv_2301_03321.MultiscaleRFF

/-!
# Random Fourier Features Dimensionality Reduction for Gaussian Kernel Persistent Homology

Formalization of Sections 4.1 and 5 of Boissonnat and Dutta (`arXiv:2301.03321v1`) in Lean with
standard axioms:

* Recomputed image weights (`recomputedWeight`, `recomputedWeight_def`, `recomputedWeight_nonpos`)
  and their additive/tightened-relative stability bounds
  (`recomputedWeight_abs_sub_le_of_pair_abs_le`, `recomputedWeight_abs_sub_le_of_pair_rel`,
  `recomputedWeight_rel_distortion_of_tight`).
* Erratum 3 counterexamples to multiplicative relative weight preservation under pairwise `(1 ± ε)`
  squared-distance distortion (`not_epsDistortWts_multiplicative` deterministic;
  `not_rff_multiplicative_weight_distortion` positive-probability `m = 1` RFF event).
* Repaired Theorem 13: unconditional additive-multiplicative squared-radius stability
  (`gaussKernDimred_add_mult_finite`, `gaussKernDimred_add_mult_bounded_diam`), conditional and
  `w_min`-tightened multiplicative `(1 - ε)⁻¹`-interleaving and logarithmic diagram distance bounds
  (`gaussKernDimred_mult_of_relWeight`, `gaussKernDimred_mult_finite`,
  `gaussKernDimred_mult_bounded_diam`), RFF evaluation operation bound (`rffEvalOps`,
  `rffEvalOps_le`), and a joint non-vacuity witness in `ℝ²` (`mainTheorem_nonvacuity_witness`).

## Formalization Notes

* In `arXiv:2301.03321v1`, Section 4.1 and Section 5 assert that pairwise `(1 ± ε)`
  squared-distance distortion
  implies relative `ε`-distortion of `recomputedWeight` and hence multiplicative
  `((1 - ε)⁻¹ + o(1))`-interleaving under the dimension bounds of Theorem 9. Because
  `recomputedWeight` subtracts two averages of squared distances, relative `ε`-perturbation of
  pairwise distances does not preserve relative `ε`-accuracy when `|gaussianKernelWeight σ P p|`
  is small (`not_epsDistortWts_multiplicative`, `not_rff_multiplicative_weight_distortion`).
  Unconditionally, `recomputedWeight` satisfies additive `(3 / 2) * ε` stability, while
  multiplicative `(1 - ε)⁻¹`-interleaving holds when pairwise `(1 ± ε)` squared-distance
  distortion is combined with pairwise additive error at most `(2 / 3) * ε * min 1 w_min`.
-/

public section

open CategoryTheory MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2301_03321

/-! ### Section 4.1: Recomputed Image Weights and Stability Bounds -/

section RecomputedWeights

private noncomputable def mapCentroidWeight {E H : Type*} [NormedAddCommGroup H]
    (P : Finset E) (f : E → H) (p : E) : ℝ :=
  -((1 / (P.card : ℝ)) * ∑ y ∈ P, ‖f p - f y‖ ^ 2 -
    (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, ‖f x - f y‖ ^ 2)

private lemma mapCentroidWeight_eq_neg_dist_sq {E H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Finset E} (hP : P.Nonempty) (f : E → H) (p : E) :
    mapCentroidWeight P f p = -‖f p - (1 / (P.card : ℝ)) • ∑ y ∈ P, f y‖ ^ 2 := by
  have hn : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  let c : H := (1 / (P.card : ℝ)) • ∑ y ∈ P, f y
  have h1 : ∑ y ∈ P, ‖f p - f y‖ ^ 2 =
      (P.card : ℝ) * ‖f p‖ ^ 2 - 2 * ∑ y ∈ P, ⟪f p, f y⟫_ℝ + ∑ y ∈ P, ‖f y‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h2 : ∑ x ∈ P, ∑ y ∈ P, ‖f x - f y‖ ^ 2 =
      2 * (P.card : ℝ) * ∑ y ∈ P, ‖f y‖ ^ 2 - 2 * ∑ x ∈ P, ∑ y ∈ P, ⟪f x, f y⟫_ℝ := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hfirst : ∑ x ∈ P, ∑ _ ∈ P, ‖f x‖ ^ 2 = (P.card : ℝ) * ∑ y ∈ P, ‖f y‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hlast : ∑ _ ∈ P, ∑ y ∈ P, ‖f y‖ ^ 2 = (P.card : ℝ) * ∑ y ∈ P, ‖f y‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ P, ∑ y ∈ P, 2 * ⟪f x, f y⟫_ℝ = 2 * ∑ x ∈ P, ∑ y ∈ P, ⟪f x, f y⟫_ℝ := by
      simp_rw [← Finset.mul_sum]
    rw [hfirst, hlast, hmid]; ring
  have hpc : ⟪f p, c⟫_ℝ = (1 / (P.card : ℝ)) * ∑ y ∈ P, ⟪f p, f y⟫_ℝ := by
    dsimp [c]; rw [real_inner_smul_right, inner_sum]
  have hcc : ‖c‖ ^ 2 = (1 / (P.card : ℝ) ^ 2) * ∑ x ∈ P, ∑ y ∈ P, ⟪f x, f y⟫_ℝ := by
    dsimp [c]; rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      sum_inner, Finset.sum_congr rfl fun x _ ↦ inner_sum P f (f x)]; ring
  rw [mapCentroidWeight, h1, h2, norm_sub_sq_real, hpc, hcc]; field_simp; ring

/-- Recomputed image weight `w_t(p)` (`\label{eqn:recomp-wts-rt}`, Section 4.1) of `p` relative
to `P` under the Random Fourier Features map `rffMap m ω`. -/
noncomputable def recomputedWeight {D m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (ω : Fin m → EuclideanSpace ℝ (Fin D)) (p : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -((1 / (P.card : ℝ)) * ∑ y ∈ P, ‖rffMap m ω p - rffMap m ω y‖ ^ 2 -
    (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, ‖rffMap m ω x - rffMap m ω y‖ ^ 2)

/-- Unfolding formula for `recomputedWeight`. -/
theorem recomputedWeight_def {D m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (ω : Fin m → EuclideanSpace ℝ (Fin D)) (p : EuclideanSpace ℝ (Fin D)) :
    recomputedWeight P ω p =
      -((1 / (P.card : ℝ)) * ∑ y ∈ P, ‖rffMap m ω p - rffMap m ω y‖ ^ 2 -
        (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, ‖rffMap m ω x - rffMap m ω y‖ ^ 2) := by
  unfold recomputedWeight; rfl

/-- `recomputedWeight P ω p` is always nonpositive, since `-recomputedWeight P ω p` equals the
squared Euclidean distance from `rffMap m ω p` to `(1 / |P|) • ∑ y ∈ P, rffMap m ω y`. -/
theorem recomputedWeight_nonpos {D m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (ω : Fin m → EuclideanSpace ℝ (Fin D)) (p : EuclideanSpace ℝ (Fin D)) :
    recomputedWeight P ω p ≤ 0 := by
  by_cases hP : P.Nonempty
  · have heq : recomputedWeight P ω p = mapCentroidWeight P (rffMap m ω) p := rfl
    rw [heq, mapCentroidWeight_eq_neg_dist_sq hP]; exact neg_nonpos.mpr (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, recomputedWeight]; simp

/-- **Additive weight stability**: if `rffMap m ω` approximates all pairwise squared Gaussian
kernel distances on `P` within additive error `t ≥ 0`, then `recomputedWeight P ω p` approximates
`gaussianKernelWeight σ P p` within `(3 / 2) * t` for every `p ∈ P`. -/
theorem recomputedWeight_abs_sub_le_of_pair_abs_le {D m : ℕ} {σ t : ℝ} (ht : 0 ≤ t)
    (P : Finset (EuclideanSpace ℝ (Fin D))) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (hpair : ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t)
    (p : EuclideanSpace ℝ (Fin D)) (hp : p ∈ P) :
    |recomputedWeight P ω p - gaussianKernelWeight σ P p| ≤ (3 / 2 : ℝ) * t := by
  have _ := ht
  have hn_pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p, hp⟩)
  have hn_ne : (P.card : ℝ) ≠ 0 := hn_pos.ne'
  let Δ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ := fun x y ↦
    ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y
  have hdiff : recomputedWeight P ω p - gaussianKernelWeight σ P p =
      -(1 / (P.card : ℝ)) * ∑ y ∈ P, Δ p y +
        (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, Δ x y := by
    rw [recomputedWeight_def, gaussianKernelWeight_def]; simp only [Δ, Finset.sum_sub_distrib]; ring
  have hsum1 : |∑ y ∈ P, Δ p y| ≤ (P.card : ℝ) * t :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun y hy ↦ hpair p hp y hy).trans_eq (by simp [nsmul_eq_mul]))
  have hsum2 : |∑ x ∈ P, ∑ y ∈ P, Δ x y| ≤ (P.card : ℝ) ^ 2 * t :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x hx ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y hy ↦ hpair x hx y hy)).trans_eq
          (by simp [nsmul_eq_mul]; ring))
  have hterm1 : |-(1 / (P.card : ℝ)) * ∑ y ∈ P, Δ p y| ≤ t := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by field_simp)
  have hterm2 : |(1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, Δ x y| ≤ (1 / 2 : ℝ) * t := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by field_simp)
  rw [hdiff]
  exact (abs_add_le _ _).trans (by linarith [add_le_add hterm1 hterm2])

/-- **Additive weight stability under relative pairwise distortion**: if `ε ≥ 0` and `rffMap m ω`
is a pairwise `(1 ± ε)` squared-distance distortion map on `P`, then `recomputedWeight P ω p`
approximates `gaussianKernelWeight σ P p` within `3 * ε` for every `p ∈ P`. -/
theorem recomputedWeight_abs_sub_le_of_pair_rel {D m : ℕ} {σ ε : ℝ} (hε : 0 ≤ ε)
    (P : Finset (EuclideanSpace ℝ (Fin D))) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (hrel : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2)
      (P : Set (EuclideanSpace ℝ (Fin D))) (rffMap m ω) ε)
    (p : EuclideanSpace ℝ (Fin D)) (hp : p ∈ P) :
    |recomputedWeight P ω p - gaussianKernelWeight σ P p| ≤ 3 * ε := by
  have hpair : ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ 2 * ε := by
    intro x hx y hy
    obtain ⟨hlo, hhi⟩ := hrel x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)
    have hdk_nonneg : 0 ≤ gaussianKernelDistSq σ x y := gaussianKernelDistSq_nonneg σ x y
    have hdk_le : gaussianKernelDistSq σ x y ≤ 2 := (gaussianKernelDistSq_lt_two σ x y).le
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> nlinarith
  have hbound :=
    recomputedWeight_abs_sub_le_of_pair_abs_le (by positivity : 0 ≤ 2 * ε) P ω hpair p hp
  linarith

/-- **Tightened relative weight distortion**: if `w_min ≤ |gaussianKernelWeight σ P p|` for all
`p ∈ P` (`w_min > 0`) and all pairwise squared distances are approximated within
`(2 / 3) * ε * w_min` (`ε ≥ 0`), then `recomputedWeight P ω` satisfies relative `ε`-distortion. -/
theorem recomputedWeight_rel_distortion_of_tight {D m : ℕ} {σ ε w_min : ℝ}
    (hε : 0 ≤ ε) (hw0 : 0 < w_min) (P : Finset (EuclideanSpace ℝ (Fin D)))
    (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (hw : ∀ p ∈ P, w_min ≤ |gaussianKernelWeight σ P p|)
    (hpair : ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤
        (2 / 3 : ℝ) * ε * w_min) :
    IsWeightRelDistortion (P : Set (EuclideanSpace ℝ (Fin D)))
      (gaussianKernelWeight σ P) (recomputedWeight P ω) id ε := by
  intro p hp
  have hpP : p ∈ P := Finset.mem_coe.mp hp
  have habs := recomputedWeight_abs_sub_le_of_pair_abs_le (by positivity) P ω hpair p hpP
  have hw_le : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * ε * w_min) ≤ ε * |gaussianKernelWeight σ P p| := by
    have hmul := mul_le_mul_of_nonneg_left (hw p hpP) hε; linarith
  simpa using habs.trans hw_le

end RecomputedWeights

/-! ### Erratum 3 Counterexamples -/

section Erratum3Counterexamples

private lemma sum_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : α → ℝ) :
    ∑ x ∈ ({a, b, c} : Finset α), g x = g a + g b + g c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring

private lemma sum_triple_symm {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : α → α → ℝ)
    (hdiag : ∀ x, g x x = 0) (hsym : ∀ x y, g y x = g x y) :
    ∑ x ∈ ({a, b, c} : Finset α), ∑ y ∈ ({a, b, c} : Finset α), g x y =
      2 * g a b + 2 * g a c + 2 * g b c := by
  simp_rw [sum_triple hab hac hbc]
  rw [hdiag a, hdiag b, hdiag c, hsym b a, hsym c a, hsym c b]; ring

private lemma triple_weight_at_first {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : α → α → ℝ)
    (hdiag : ∀ x, g x x = 0) (hsym : ∀ x y, g y x = g x y) :
    -((1 / (({a, b, c} : Finset α).card : ℝ)) * ∑ y ∈ ({a, b, c} : Finset α), g a y -
      (1 / (2 * (({a, b, c} : Finset α).card : ℝ) ^ 2)) *
        ∑ x ∈ ({a, b, c} : Finset α), ∑ y ∈ ({a, b, c} : Finset α), g x y) =
      -(2 * g a b + 2 * g a c - g b c) / 9 := by
  have hcard : ({a, b, c} : Finset α).card = 3 := by simp [hab, hac, hbc]
  rw [hcard, sum_triple_symm hab hac hbc g hdiag hsym, sum_triple hab hac hbc, hdiag a]
  norm_num; ring

private lemma exp_neg_half_lt_two_thirds : Real.exp (-1 / 2) < 2 / 3 := by
  have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hinv : (Real.exp (1 / 2))⁻¹ < 2 / 3 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
  have heq : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [heq]; exact hinv

private lemma four_mul_dk0_gt_dk1 :
    2 * (1 - Real.exp (-2)) < 4 * (2 * (1 - Real.exp (-1 / 2))) := by
  have hu0 : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have hu1 : Real.exp (-1 / 2) < 2 / 3 := exp_neg_half_lt_two_thirds
  have hexp2 : Real.exp (-2) = (Real.exp (-1 / 2)) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp2]
  set u : ℝ := Real.exp (-1 / 2)
  have hpoly : 0 < 2 * (1 - u) * (3 - u - u ^ 2 - u ^ 3) := by
    have h1 : 0 < 2 * (1 - u) := by linarith
    have h2 : u ^ 2 < 4 / 9 := by nlinarith
    have h3 : u ^ 3 < 8 / 27 := by nlinarith
    exact mul_pos h1 (by linarith)
  linarith [show 4 * (2 * (1 - u)) - 2 * (1 - u ^ 4) =
    2 * (1 - u) * (3 - u - u ^ 2 - u ^ 3) by ring]

private lemma triple_1d_dk_vals :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let q₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    (q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₁ ≠ q₂) ∧
    gaussianKernelDistSq 1 q₀ q₁ = 2 * (1 - Real.exp (-1 / 2)) ∧
    gaussianKernelDistSq 1 q₀ q₂ = 2 * (1 - Real.exp (-1 / 2)) ∧
    gaussianKernelDistSq 1 q₁ q₂ = 2 * (1 - Real.exp (-2)) := by
  intro q₀ q₁ q₂
  have h01 : q₀ ≠ q₁ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [q₀, q₁] at h0
  have h02 : q₀ ≠ q₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [q₀, q₂] at h0
  have h12 : q₁ ≠ q₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [q₁, q₂] at h0
  have hnorm01 : ‖q₀ - q₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [q₀, q₁]
  have hnorm02 : ‖q₀ - q₂‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [q₀, q₂]
  have hnorm12 : ‖q₁ - q₂‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [q₁, q₂]; norm_num
  refine ⟨⟨h01, h02, h12⟩, ?_, ?_, ?_⟩
  · rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm01]; norm_num
  · rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm02]; norm_num
  · rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm12]; norm_num

/-- **Erratum 3 deterministic counterexample**: for `σ = 1`,
`P = {0, 1, -1} ⊂ ℝ¹`, and every `ε ∈ (0, 1 / 2)`, there exists `f : ℝ¹ → ℝ²` preserving all
pairwise squared Gaussian kernel distances on `P` within `(1 ± ε)` whose recomputed weight `w_f`
violates relative `ε`-distortion at `0`. -/
theorem not_epsDistortWts_multiplicative :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let q₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {q₀, q₁, q₂}
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
        IsPairwiseSqDistortion (gaussianKernelDistSq 1) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set _) f ε ∧
        let w_f : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
          -((1 / (P.card : ℝ)) * ∑ y ∈ P, ‖f p - f y‖ ^ 2 -
            (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, ‖f x - f y‖ ^ 2)
        ¬ IsWeightRelDistortion (P : Set _) (gaussianKernelWeight 1 P) w_f id ε := by
  intro q₀ q₁ q₂ P ε hε0 hε1
  obtain ⟨⟨h01, h02, h12⟩, hd₀_eq, hd02_raw, hd₁_eq⟩ := triple_1d_dk_vals
  let d₀ : ℝ := gaussianKernelDistSq 1 q₀ q₁
  let d₁ : ℝ := gaussianKernelDistSq 1 q₁ q₂
  have hd02_eq : gaussianKernelDistSq 1 q₀ q₂ = d₀ := hd02_raw.trans hd₀_eq.symm
  have hd₀_pos : 0 < d₀ := by
    dsimp only [d₀]; rw [hd₀_eq]
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  have hd₁_pos : 0 < d₁ := by
    dsimp only [d₁]; rw [hd₁_eq]
    have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  have h4d₀_gt : d₁ < 4 * d₀ := by
    dsimp only [d₀, d₁]; rw [hd₀_eq, hd₁_eq]; exact four_mul_dk0_gt_dk1
  have ha_nonneg : 0 ≤ (1 - ε) * d₁ / 4 := by nlinarith
  have hb_nonneg : 0 ≤ (1 + ε) * d₀ - (1 - ε) * d₁ / 4 := by nlinarith
  let a : ℝ := Real.sqrt ((1 - ε) * d₁ / 4)
  let b : ℝ := Real.sqrt ((1 + ε) * d₀ - (1 - ε) * d₁ / 4)
  have ha_sq : a ^ 2 = (1 - ε) * d₁ / 4 := Real.sq_sqrt ha_nonneg
  have hb_sq : b ^ 2 = (1 + ε) * d₀ - (1 - ε) * d₁ / 4 := Real.sq_sqrt hb_nonneg
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      if x 0 = 1 then (if i = 0 then a else b)
      else if x 0 = -1 then (if i = 0 then -a else b) else 0
  have hf01 : ‖f q₀ - f q₁‖ ^ 2 = (1 + ε) * d₀ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, q₀, q₁]; linarith
  have hf02 : ‖f q₀ - f q₂‖ ^ 2 = (1 + ε) * d₀ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, q₀, q₂]; linarith
  have hf12 : ‖f q₁ - f q₂‖ ^ 2 = (1 - ε) * d₁ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, q₁, q₂]; norm_num; linarith
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy; dsimp only
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · rw [hf01]; exact ⟨by nlinarith, le_rfl⟩
    · rw [hf02, hd02_eq]; exact ⟨by nlinarith, le_rfl⟩
    · rw [norm_sub_rev, hf01, gaussianKernelDistSq_comm]; exact ⟨by nlinarith, le_rfl⟩
    · simp
    · rw [hf12]; exact ⟨le_rfl, by nlinarith⟩
    · rw [norm_sub_rev, hf02, gaussianKernelDistSq_comm, hd02_eq]; exact ⟨by nlinarith, le_rfl⟩
    · rw [norm_sub_rev, hf12, gaussianKernelDistSq_comm]; exact ⟨le_rfl, by nlinarith⟩
    · simp
  · intro w_f hw_rel
    have hw0_dk : gaussianKernelWeight 1 P q₀ = -(4 * d₀ - d₁) / 9 := by
      rw [gaussianKernelWeight_def, triple_weight_at_first h01 h02 h12 (gaussianKernelDistSq 1)
        (gaussianKernelDistSq_self 1) (fun x y ↦ gaussianKernelDistSq_comm 1 y x), hd02_eq]
      dsimp [d₀, d₁]; ring
    have hw0_f : w_f q₀ = -(4 * ((1 + ε) * d₀) - (1 - ε) * d₁) / 9 := by
      dsimp [w_f]; rw [triple_weight_at_first h01 h02 h12 (fun x y ↦ ‖f x - f y‖ ^ 2)
        (fun _ ↦ by simp) (fun _ _ ↦ by rw [norm_sub_rev]), hf01, hf02, hf12]; ring
    have hrel0 := hw_rel q₀ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    simp only [id_eq] at hrel0
    rw [hw0_f, hw0_dk, abs_of_neg (by linarith : -(4 * d₀ - d₁) / 9 < 0)] at hrel0
    have hdiff_eq :
        -(4 * ((1 + ε) * d₀) - (1 - ε) * d₁) / 9 - -(4 * d₀ - d₁) / 9 =
          -(ε * (4 * d₀ + d₁) / 9) := by ring
    rw [hdiff_eq, abs_neg, abs_of_pos (by positivity)] at hrel0; nlinarith

private lemma cos_bounds_on_interval {θ : ℝ} (hlo : 76 / 100 < θ) (hhi : θ < 78 / 100) :
    676 / 1000 < Real.cos θ ∧ Real.cos θ < 731 / 1000 ∧ Real.cos (2 * θ) < 69 / 1000 := by
  have habs_le : |θ| ≤ 78 / 100 := by rw [abs_of_pos (by linarith)]; exact hhi.le
  have hcb := Real.cos_bound (by linarith : |θ| ≤ 1); rw [abs_le] at hcb
  have hsq_lo : (76 / 100 : ℝ) ^ 2 ≤ θ ^ 2 := by nlinarith
  have hsq_hi : θ ^ 2 ≤ (78 / 100 : ℝ) ^ 2 := by nlinarith
  have hpow4 : |θ| ^ 4 ≤ (78 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs_le 4
  have hcos_gt : 676 / 1000 < Real.cos θ := by linarith [hcb.1]
  have hcos_lt : Real.cos θ < 731 / 1000 := by linarith [hcb.2]
  exact ⟨hcos_gt, hcos_lt, by rw [Real.cos_two_mul]; nlinarith⟩

/-- **Erratum 3 positive-probability RFF counterexample**:
for `σ = 1`, `P = {0, 1, -1} ⊂ ℝ¹`, `m = 1`, and `ε = 1 / 4`, the event where `recomputedWeight`
violates relative `ε`-distortion has strictly positive probability under `rffMeasure 1 1 1`. -/
theorem not_rff_multiplicative_weight_distortion :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let q₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {q₀, q₁, q₂}
    0 < (rffMeasure 1 1 1).real
      {ω : Fin 1 → EuclideanSpace ℝ (Fin 1) |
        ¬ IsWeightRelDistortion (P : Set _) (gaussianKernelWeight 1 P)
          (recomputedWeight P ω) id (1 / 4)} := by
  intro q₀ q₁ q₂ P
  obtain ⟨⟨h01, h02, h12⟩, hd₀_eq, hd02_raw, hd₁_eq⟩ := triple_1d_dk_vals
  let d₀ : ℝ := gaussianKernelDistSq 1 q₀ q₁
  let d₁ : ℝ := gaussianKernelDistSq 1 q₁ q₂
  have hd02_eq : gaussianKernelDistSq 1 q₀ q₂ = d₀ := hd02_raw.trans hd₀_eq.symm
  have hd₀_ge : 18 / 25 ≤ d₀ := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h2 : (25 / 16 : ℝ) ≤ Real.exp (1 / 2) := by
      have heq : Real.exp (1 / 2) = (Real.exp (1 / 4)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      rw [heq]; nlinarith
    have hinv : Real.exp (-1 / 2) ≤ 16 / 25 := by
      have heq : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
      rw [heq, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
    dsimp only [d₀]; rw [hd₀_eq]; linarith
  have hd₁_le : d₁ ≤ 15 / 8 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : (1 / 16 : ℝ) ≤ Real.exp (-1 / 2) ^ 4 := by
      have hp := pow_le_pow_left₀ (by norm_num) h1 4; linarith only [hp]
    have heq : Real.exp (-2) = Real.exp (-1 / 2) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
    dsimp only [d₁]; linarith only [hd₁_eq, heq, h2]
  have hw0_dk : gaussianKernelWeight 1 P q₀ = -(4 * d₀ - d₁) / 9 := by
    rw [gaussianKernelWeight_def, triple_weight_at_first h01 h02 h12 (gaussianKernelDistSq 1)
      (gaussianKernelDistSq_self 1) (fun x y ↦ gaussianKernelDistSq_comm 1 y x), hd02_eq]
    dsimp [d₀, d₁]; ring
  let I : Set ℝ := Set.Ioo (76 / 100 : ℝ) (78 / 100 : ℝ)
  let U : Set (Fin 1 → EuclideanSpace ℝ (Fin 1)) := {ω | ω 0 0 ∈ I}
  have hsub : U ⊆
      {ω : Fin 1 → EuclideanSpace ℝ (Fin 1) |
        ¬ IsWeightRelDistortion (P : Set _) (gaussianKernelWeight 1 P)
          (recomputedWeight P ω) id (1 / 4)} := by
    intro ω hω hrel
    obtain ⟨hlo, hhi⟩ := hω
    obtain ⟨hcos_gt, _, hcos2_lt⟩ := cos_bounds_on_interval hlo hhi
    set θ : ℝ := ω 0 0
    have hin01 : ⟪ω 0, q₀ - q₁⟫_ℝ = -θ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [q₀, q₁, θ]
    have hin02 : ⟪ω 0, q₀ - q₂⟫_ℝ = θ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [q₀, q₂, θ]
    have hin12 : ⟪ω 0, q₁ - q₂⟫_ℝ = 2 * θ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp only [star_trivial, PiLp.sub_apply, q₁, q₂, θ]; ring
    let c₁ : ℝ := 2 * (1 - Real.cos θ)
    let c₂ : ℝ := 2 * (1 - Real.cos (2 * θ))
    have hr01 : ‖rffMap 1 ω q₀ - rffMap 1 ω q₁‖ ^ 2 = c₁ := by
      rw [norm_sq_rffMap_sub, Fin.sum_univ_one, hin01, Real.cos_neg]; norm_num [c₁]
    have hr02 : ‖rffMap 1 ω q₀ - rffMap 1 ω q₂‖ ^ 2 = c₁ := by
      rw [norm_sq_rffMap_sub, Fin.sum_univ_one, hin02]; norm_num [c₁]
    have hr12 : ‖rffMap 1 ω q₁ - rffMap 1 ω q₂‖ ^ 2 = c₂ := by
      rw [norm_sq_rffMap_sub, Fin.sum_univ_one, hin12]; norm_num [c₂]
    have hw0_r : recomputedWeight P ω q₀ = -(4 * c₁ - c₂) / 9 := by
      rw [recomputedWeight_def, triple_weight_at_first h01 h02 h12
        (fun x y ↦ ‖rffMap 1 ω x - rffMap 1 ω y‖ ^ 2) (fun _ ↦ by simp)
        (fun _ _ ↦ by rw [norm_sub_rev]), hr01, hr02, hr12]
      ring
    have hrel0 := hrel q₀ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    simp only [id_eq] at hrel0
    have hneg_dk : -(4 * d₀ - d₁) / 9 < 0 := by linarith only [hd₀_ge, hd₁_le]
    rw [hw0_r, hw0_dk, abs_of_neg hneg_dk] at hrel0
    obtain ⟨_, habs_hi⟩ := abs_le.mp hrel0
    ring_nf at habs_hi
    have h4c : 4 * c₁ - c₂ < 73 / 100 := by dsimp only [c₁, c₂]; linarith only [hcos_gt, hcos2_lt]
    have h4d : 201 / 200 ≤ 4 * d₀ - d₁ := by linarith only [hd₀_ge, hd₁_le]
    linarith only [habs_hi, h4c, h4d]
  have hU_eq : (rffMeasure 1 1 1).real U = (gaussianReal 0 1).real I := by
    have hmeas_eval : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 := by
      have heq : (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) =
          fun v ↦ ⟪EuclideanSpace.single 0 1, v⟫_ℝ := by
        ext v; simp [EuclideanSpace.inner_eq_star_dotProduct]
      rw [heq]; fun_prop
    have h1 : (rffMeasure 1 1 1).real U =
        (rffFreqLaw 1 1).real {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ I} := by
      have hpre : (Function.eval (0 : Fin 1)) ⁻¹'
          {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ I} = U := rfl
      rw [rffMeasure_def, ← hpre]
      exact ((measurePreserving_eval (fun _ : Fin 1 ↦ rffFreqLaw 1 1) 0).map_eq ▸
        map_measureReal_apply (measurable_pi_apply (0 : Fin 1))
          (measurableSet_Ioo.preimage hmeas_eval)).symm
    have hfreq : rffFreqLaw 1 1 = stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
      rw [rffFreqLaw_def]
      have hid : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)⁻¹ • z) = id := by ext z; simp
      rw [hid, Measure.map_id]
    have h2 : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ I} =
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real {w : Fin 1 → ℝ | w 0 ∈ I} := by
      have hpre2 : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹'
          {v | v 0 ∈ I} = {w : Fin 1 → ℝ | w 0 ∈ I} := rfl
      rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ← hpre2]
      exact map_measureReal_apply (by fun_prop) (measurableSet_Ioo.preimage hmeas_eval)
    have h3 : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real {w : Fin 1 → ℝ | w 0 ∈ I} =
        (gaussianReal 0 1).real I :=
      ((measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq ▸
        map_measureReal_apply (measurable_pi_apply (0 : Fin 1)) measurableSet_Ioo).symm
    rw [h1, hfreq, h2, h3]
  have hI_pos : 0 < (gaussianReal 0 1).real I := by
    rw [Measure.real]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [gaussianReal_apply 0 one_ne_zero I]
    refine ((setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).mpr ?_).ne'
    have hsupp : Function.support (gaussianPDF 0 1) = Set.univ := by ext x; simp
    rw [hsupp, Set.univ_inter]; dsimp [I]; rw [Real.volume_Ioo]; simp; norm_num
  exact (by linarith : 0 < (rffMeasure 1 1 1).real U).trans_le
    (measureReal_mono hsub (measure_ne_top _ _))

end Erratum3Counterexamples

/-! ### Section 5: Repaired Main Theorem -/

section MainTheorem

private noncomputable def rffFlatMap {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin (m * 2)) :=
  WithLp.toLp 2 fun j : Fin (m * 2) ↦ rffMap m ω x (finProdFinEquiv.symm j)

private lemma norm_sq_rffFlatMap_sub {D : ℕ} (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖rffFlatMap m ω x - rffFlatMap m ω y‖ ^ 2 = ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [rffFlatMap, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact finProdFinEquiv.symm.sum_comp fun p : Fin m × Fin 2 ↦
    (rffMap m ω x p - rffMap m ω y p) ^ 2

private lemma mebPowerRadSq_add_bound_of_pair_abs_le {D m : ℕ} {σ ε : ℝ} (hε0 : 0 < ε)
    (P : Finset (EuclideanSpace ℝ (Fin D))) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    (hgood : ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ ε) :
    (∀ p ∈ P, |recomputedWeight P ω p - gaussianKernelWeight σ P p| ≤ (3 / 2 : ℝ) * ε) ∧
    ∀ (s : Finset P) (hs : s.Nonempty),
      liftedGKPDRadSq σ P Subtype.val s hs - 4 * ε ≤
        mebPowerRadSq (fun p : P ↦ rffMap m ω p.1) (fun p : P ↦ recomputedWeight P ω p.1) s hs ∧
      mebPowerRadSq (fun p : P ↦ rffMap m ω p.1) (fun p : P ↦ recomputedWeight P ω p.1) s hs ≤
        liftedGKPDRadSq σ P Subtype.val s hs + 4 * ε := by
  have hw_add := recomputedWeight_abs_sub_le_of_pair_abs_le hε0.le P ω hgood
  refine ⟨hw_add, fun s hs ↦ ?_⟩
  let p₁ : P → GaussianRKHS σ (EuclideanSpace ℝ (Fin D)) := fun p ↦ gaussianFeatureMap σ p.1
  let w₁ : P → ℝ := fun p ↦ gaussianKernelWeight σ P p.1
  let p₂ : P → EuclideanSpace ℝ (Fin m × Fin 2) := fun p ↦ rffMap m ω p.1
  let w₂ : P → ℝ := fun p ↦ recomputedWeight P ω p.1
  have hpower : ∀ u ∈ s, ∀ v ∈ s,
      powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v) - 4 * ε ≤
        powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ∧
      powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ≤
        powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v) + 4 * ε := by
    intro u _ v _
    obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp (hgood u.1 u.2 v.1 v.2)
    obtain ⟨hwu_lo, hwu_hi⟩ := abs_le.mp (hw_add u.1 u.2)
    obtain ⟨hwv_lo, hwv_hi⟩ := abs_le.mp (hw_add v.1 v.2)
    simp only [p₁, w₁, p₂, w₂, powerDist_def, norm_sub_sq_gaussianFeatureMap]
    refine ⟨?_, ?_⟩ <;> linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, hlam0, hlam1, _⟩ := liftedGKPDRadSq_decomposition σ P Subtype.val s hs
    have hmin₂ := half_sum_powerDist_le_mebPowerRadSq p₂ w₂ s hs lam (fun u _ ↦ hlam0 u) hlam1
    have hsum_lam : ∑ u ∈ s, ∑ v ∈ s, lam u * lam v = 1 := by
      simp_rw [← Finset.mul_sum, hlam1, mul_one]; exact hlam1
    have hle := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hpower u hu v hv).1 (mul_nonneg (hlam0 u) (hlam0 v))
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_lam, one_mul] at hle
    simp only [p₁, w₁, p₂, w₂, powerDist_def, norm_sub_sq_gaussianFeatureMap] at hle hmin₂
    linarith
  · obtain ⟨mu, hmu0, _, hmu1, hrad₂⟩ := mebPowerRadSq_eq_half_sum_powerDist p₂ w₂ s hs
    have hmin₁ := liftedGKPDRadSq_minimax_dual σ P Subtype.val s hs mu (fun u _ ↦ hmu0 u) hmu1
    have hsum_mu : ∑ u ∈ s, ∑ v ∈ s, mu u * mu v = 1 := by
      simp_rw [← Finset.mul_sum, hmu1, mul_one]; exact hmu1
    have hle := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hpower u hu v hv).2 (mul_nonneg (hmu0 u) (hmu0 v))
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_mu, one_mul] at hle
    simp only [p₁, w₁, p₂, w₂, powerDist_def, norm_sub_sq_gaussianFeatureMap] at hle hrad₂
    linarith

/-- **Repaired Theorem 13, Case (i) (unconditional additive-multiplicative squared-radius
stability)**: with `rffMeasure D m σ`-probability at least
`1 - δ`, `recomputedWeight` approximates `gaussianKernelWeight σ P` within `(3 / 2) * ε` and
every simplex's squared minimum enclosing power ball radius is preserved within `± 4 * ε`. -/
theorem gaussKernDimred_add_mult_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm_bound : ⌈8 * Real.log ((P.card : ℝ) ^ 2 / δ) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | (∀ p ∈ P, |recomputedWeight P ω p - gaussianKernelWeight σ P p| ≤ (3 / 2 : ℝ) * ε) ∧
        ∀ (s : Finset P) (hs : s.Nonempty),
          let r_rff := mebPowerRadSq (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1) s hs
          liftedGKPDRadSq σ P Subtype.val s hs - 4 * ε ≤ r_rff ∧
            r_rff ≤ liftedGKPDRadSq σ P Subtype.val s hs + 4 * ε} := by
  have _ := hε1
  exact (rffMap_additive_approx_finite hm hσ P hε0 hδ0 hm_bound).trans
    (measureReal_mono (fun ω ↦ mebPowerRadSq_add_bound_of_pair_abs_le hε0 P ω)
      (measure_ne_top _ _))

/-- **Repaired Theorem 13, Case (ii) (unconditional additive-multiplicative squared-radius
stability on bounded-diameter sets)**: on sets with normalized
diameter `‖x - y‖ / σ ≤ r`, with `rffMeasure D m σ`-probability at least `1 - δ`,
`recomputedWeight` approximates `gaussianKernelWeight σ P` within `(3 / 2) * ε` and every
simplex's squared minimum enclosing power ball radius is preserved within `± 4 * ε`. -/
theorem gaussKernDimred_add_mult_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r ε δ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Finset (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hm_bound : ⌈512 * (D : ℝ) * Real.log (4 * (D : ℝ) * (r + 1) / (ε * δ)) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | (∀ p ∈ P, |recomputedWeight P ω p - gaussianKernelWeight σ P p| ≤ (3 / 2 : ℝ) * ε) ∧
        ∀ (s : Finset P) (hs : s.Nonempty),
          let r_rff := mebPowerRadSq (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1) s hs
          liftedGKPDRadSq σ P Subtype.val s hs - 4 * ε ≤ r_rff ∧
            r_rff ≤ liftedGKPDRadSq σ P Subtype.val s hs + 4 * ε} := by
  have hadd := rffMap_uniform_additive_diam hD hσ hr hε0 hε1 hδ0 hδ1
    (P : Set (EuclideanSpace ℝ (Fin D))) hdiam hm_bound
  refine hadd.trans (measureReal_mono (fun ω hgood ↦ ?_) (measure_ne_top _ _))
  exact mebPowerRadSq_add_bound_of_pair_abs_le hε0 P ω fun x hx y hy ↦
    hgood x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)

/-- **Conditional multiplicative `(1 - ε)⁻¹`-interleaving of Theorem 13**: when `rffMap m ω`
satisfies both pairwise squared-distance `ε`-distortion and relative `ε`-distortion of
`recomputedWeight` (`0 < ε < 1`), `rkhsCechComplex σ P` and the image weighted Čech filtration
are multiplicatively `(1 - ε)⁻¹`-interleaved and their logarithmic persistent homology diagrams
in every degree `k` have interleaving distance at most `ENNReal.ofReal (Real.log ((1 - ε)⁻¹))`. -/
theorem gaussKernDimred_mult_of_relWeight {D m : ℕ} (σ : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin D))) (ω : Fin m → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2)
      (P : Set (EuclideanSpace ℝ (Fin D))) (rffMap m ω) ε)
    (hw : IsWeightRelDistortion (P : Set (EuclideanSpace ℝ (Fin D)))
      (gaussianKernelWeight σ P) (recomputedWeight P ω) id ε) :
    IsMultInterleaved (rkhsCechComplex σ P)
      (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
        (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - ε)⁻¹) ∧
    ∀ k : ℕ,
      CategoryTheory.realInterleavingDist
        (logScalePHDiagram (rkhsCechComplex σ P)
          (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
        (logScalePHDiagram
          (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1))
          (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
        ENNReal.ofReal (Real.log ((1 - ε)⁻¹)) := by
  let wY : EuclideanSpace ℝ (Fin (m * 2)) → ℝ := fun z ↦
    -((1 / (P.card : ℝ)) * ∑ y ∈ P, ‖z - rffFlatMap m ω y‖ ^ 2 -
      (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, ‖rffFlatMap m ω x - rffFlatMap m ω y‖ ^ 2)
  have hwY_eq : ∀ p : EuclideanSpace ℝ (Fin D), wY (rffFlatMap m ω p) = recomputedWeight P ω p := by
    intro p; dsimp [wY]; simp_rw [norm_sq_rffFlatMap_sub]; rfl
  have hG' : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2)
      (P : Set (EuclideanSpace ℝ (Fin D))) (rffFlatMap m ω) ε := by
    intro x hx y hy; dsimp only; rw [norm_sq_rffFlatMap_sub]; exact hG x hx y hy
  have hwY : IsWeightRelDistortion (P : Set (EuclideanSpace ℝ (Fin D)))
      (gaussianKernelWeight σ P) wY (rffFlatMap m ω) ε := by
    intro p hp; rw [hwY_eq]; exact hw p hp
  have hcech :
      weightedCechComplex (fun p : P ↦ rffFlatMap m ω p.1)
        (fun p : P ↦ wY (rffFlatMap m ω p.1)) =
      weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
        (fun p : P ↦ recomputedWeight P ω p.1) := by
    ext α s; simp only [hwY_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · refine ⟨WithLp.toLp 2 fun p : Fin m × Fin 2 ↦ z (finProdFinEquiv p), fun v hv ↦ ?_⟩
      have hnorm : ‖(WithLp.toLp 2 fun p : Fin m × Fin 2 ↦ z (finProdFinEquiv p)) -
          rffMap m ω v.1‖ ^ 2 = ‖z - rffFlatMap m ω v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [rffFlatMap, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        simpa using finProdFinEquiv.sum_comp fun q : Fin (m * 2) ↦
          (z q - rffMap m ω v.1 (finProdFinEquiv.symm q)) ^ 2
      rw [hnorm]; exact hz v hv
    · refine ⟨WithLp.toLp 2 fun q : Fin (m * 2) ↦ z (finProdFinEquiv.symm q), fun v hv ↦ ?_⟩
      have hnorm : ‖(WithLp.toLp 2 fun q : Fin (m * 2) ↦ z (finProdFinEquiv.symm q)) -
          rffFlatMap m ω v.1‖ ^ 2 = ‖z - rffMap m ω v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [rffFlatMap, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        exact finProdFinEquiv.symm.sum_comp fun p : Fin m × Fin 2 ↦ (z p - rffMap m ω v.1 p) ^ 2
      rw [hnorm]; exact hz v hv
  have hinter := innerProdDimredGaussKern_lifted σ P (rffFlatMap m ω) wY hε0 hε1 hG' hwY
  have hdist := realInterleavingDist_rkhs_euclidean_le σ P (rffFlatMap m ω) wY hε0 hε1 hG' hwY
  simp only [hcech] at hinter hdist
  exact ⟨hinter, hdist⟩

private lemma measurable_pair_norm_sq {D : ℕ} (m : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    Measurable fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := by
  have heq : (fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦ ‖rffMap m ω x - rffMap m ω y‖ ^ 2) =
      fun ω ↦ (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - y⟫_ℝ) :=
    funext fun ω ↦ norm_sq_rffMap_sub m ω x y
  rw [heq]
  fun_prop

private lemma measurableSet_rel_distortion {D m : ℕ} (σ ε : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin D))) :
    MeasurableSet {ω : Fin m → EuclideanSpace ℝ (Fin D) |
      ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} := by
  have heq : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
      ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} =
      ⋂ x ∈ P, ⋂ y ∈ P,
        ({ω | (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2} ∩
         {ω | ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}) := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.biInter P.countable_toSet fun x _ ↦
    MeasurableSet.biInter P.countable_toSet fun y _ ↦ ?_
  exact (measurableSet_le measurable_const (measurable_pair_norm_sq m x y)).inter
    (measurableSet_le (measurable_pair_norm_sq m x y) measurable_const)

private lemma measurableSet_add_distortion {D m : ℕ} (σ t : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin D))) :
    MeasurableSet {ω : Fin m → EuclideanSpace ℝ (Fin D) |
      ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
  have heq : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
      ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} =
      ⋂ x ∈ P, ⋂ y ∈ P,
        {ω | |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.biInter P.countable_toSet fun x _ ↦
    MeasurableSet.biInter P.countable_toSet fun y _ ↦ ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pair_norm_sq m x y).sub measurable_const))
    measurable_const

private lemma probReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E₁ E₂ G : Set Ω} {δ₁ δ₂ : ℝ}
    (hE₁_meas : MeasurableSet E₁) (hE₂_meas : MeasurableSet E₂)
    (h₁ : 1 - δ₁ ≤ μ.real E₁) (h₂ : 1 - δ₂ ≤ μ.real E₂) (hsub : E₁ ∩ E₂ ⊆ G) :
    1 - (δ₁ + δ₂) ≤ μ.real G := by
  have hc₁ : μ.real E₁ᶜ ≤ δ₁ := by
    have hs := probReal_add_probReal_compl (μ := μ) hE₁_meas
    linarith
  have hc₂ : μ.real E₂ᶜ ≤ δ₂ := by
    have hs := probReal_add_probReal_compl (μ := μ) hE₂_meas
    linarith
  have hcompl_sub : (E₁ ∩ E₂)ᶜ ⊆ E₁ᶜ ∪ E₂ᶜ := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hω
    exact hω
  have hc_inter : μ.real (E₁ ∩ E₂)ᶜ ≤ δ₁ + δ₂ :=
    (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans
      ((measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hc₁ hc₂))
  have hs_inter := probReal_add_probReal_compl (μ := μ) (hE₁_meas.inter hE₂_meas)
  have hinter : 1 - (δ₁ + δ₂) ≤ μ.real (E₁ ∩ E₂) := by linarith
  exact hinter.trans (measureReal_mono hsub (measure_ne_top μ _))

private lemma mult_interleaved_of_rel_and_tight_add {D m : ℕ} {σ ε w_min : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hw0 : 0 < w_min)
    (P : Finset (EuclideanSpace ℝ (Fin D)))
    (hw : ∀ p ∈ P, w_min ≤ |gaussianKernelWeight σ P p|)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)}
    (hrel : ∀ x ∈ P, ∀ y ∈ P,
      (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y)
    (hadd : ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤
        (2 / 3 : ℝ) * ε * min 1 w_min) :
    IsMultInterleaved (rkhsCechComplex σ P)
      (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
        (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - ε)⁻¹) ∧
    ∀ k : ℕ,
      CategoryTheory.realInterleavingDist
        (logScalePHDiagram (rkhsCechComplex σ P)
          (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
        (logScalePHDiagram
          (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1))
          (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
        ENNReal.ofReal (Real.log ((1 - ε)⁻¹)) := by
  have hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2)
      (P : Set (EuclideanSpace ℝ (Fin D))) (rffMap m ω) ε :=
    fun x hx y hy ↦ hrel x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  have hw_rel : IsWeightRelDistortion (P : Set (EuclideanSpace ℝ (Fin D)))
      (gaussianKernelWeight σ P) (recomputedWeight P ω) id ε :=
    recomputedWeight_rel_distortion_of_tight hε0.le hw0 P ω hw fun x hx y hy ↦
      (hadd x hx y hy).trans (mul_le_mul_of_nonneg_left (min_le_right 1 w_min) (by positivity))
  exact gaussKernDimred_mult_of_relWeight σ P ω hε0 hε1 hG hw_rel

private lemma finite_mult_sample_bounds {m n : ℕ} {ε δ w_min : ℝ}
    (hn : n ≠ 0) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hw0 : 0 < w_min)
    (hm_bound : ⌈1152 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (ε * min 1 w_min) ^ 2⌉₊ ≤ m) :
    ⌈1152 * Real.log ((n : ℝ) ^ 2 / (δ / 2)) / ε ^ 2⌉₊ ≤ m ∧
    ⌈8 * Real.log ((n : ℝ) ^ 2 / (δ / 2)) / ((2 / 3 : ℝ) * ε * min 1 w_min) ^ 2⌉₊ ≤ m := by
  let w₀ : ℝ := min 1 w_min
  have hw₀_pos : 0 < w₀ := lt_min zero_lt_one hw0
  have hw₀_le1 : w₀ ≤ 1 := min_le_left 1 w_min
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have harg_eq : (n : ℝ) ^ 2 / (δ / 2) = 2 * (n : ℝ) ^ 2 / δ := by field_simp
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) ^ 2 / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    nlinarith only [hn_ge1, hδ0, hδ1]
  have hew_le : (ε * w₀) ^ 2 ≤ ε ^ 2 := by
    have hp := pow_le_pow_left₀ hw₀_pos.le hw₀_le1 2
    calc (ε * w₀) ^ 2 = ε ^ 2 * w₀ ^ 2 := mul_pow ε w₀ 2
      _ ≤ ε ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left hp (sq_nonneg ε)
      _ = ε ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · refine (Nat.ceil_mono ?_).trans hm_bound
    rw [harg_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hew_le
  · refine (Nat.ceil_mono ?_).trans hm_bound
    rw [harg_eq]
    have ht_eq : 8 * Real.log (2 * (n : ℝ) ^ 2 / δ) / ((2 / 3 : ℝ) * ε * w₀) ^ 2 =
        18 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (ε * w₀) ^ 2 := by
      have hne : ε * w₀ ≠ 0 := by positivity
      field_simp; ring
    rw [ht_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Repaired Theorem 13, Case (i) (`w_min`-tightened multiplicative interleaving)**: for any
finite `P ⊂ ℝ^D` with `w_min > 0` bounding
`|gaussianKernelWeight σ P p|` from below on `P`, choosing
`m ≥ ⌈1152 * Real.log (2 * (P.card : ℝ) ^ 2 / δ) / (ε * min 1 w_min) ^ 2⌉₊` guarantees that
`rkhsCechComplex σ P` and the image weighted Čech filtration are multiplicatively
`(1 - ε)⁻¹`-interleaved with probability at least `1 - δ`. -/
theorem gaussKernDimred_mult_finite {D m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) {ε δ w_min : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hw0 : 0 < w_min)
    (hw : ∀ p ∈ P, w_min ≤ |gaussianKernelWeight σ P p|)
    (hm_bound : ⌈1152 * Real.log (2 * (P.card : ℝ) ^ 2 / δ) /
      (ε * min 1 w_min) ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | IsMultInterleaved (rkhsCechComplex σ P)
          (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - ε)⁻¹) ∧
        ∀ k : ℕ, CategoryTheory.realInterleavingDist
          (logScalePHDiagram (rkhsCechComplex σ P)
            (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
          (logScalePHDiagram
            (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1))
            (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
          ENNReal.ofReal (Real.log ((1 - ε)⁻¹))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · push Not at hδ1
    by_cases hcard0 : P.card = 0
    · have hP_empty : P = ∅ := Finset.card_eq_zero.mp hcard0
      have huniv_sub : (Set.univ : Set (Fin m → EuclideanSpace ℝ (Fin D))) ⊆
          {ω | IsMultInterleaved (rkhsCechComplex σ P)
            (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - ε)⁻¹) ∧
          ∀ k : ℕ, CategoryTheory.realInterleavingDist
            (logScalePHDiagram (rkhsCechComplex σ P)
              (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
            (logScalePHDiagram
              (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
                (fun p : P ↦ recomputedWeight P ω p.1))
              (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
            ENNReal.ofReal (Real.log ((1 - ε)⁻¹))} := by
        intro ω _
        refine mult_interleaved_of_rel_and_tight_add hε0 hε1 hw0 P hw ?_ ?_
        · simp [hP_empty]
        · simp [hP_empty]
      have hprob := measureReal_mono huniv_sub (measure_ne_top (rffMeasure D m σ) _)
      rw [probReal_univ] at hprob
      linarith
    · obtain ⟨hm_rel, hm_add⟩ := finite_mult_sample_bounds hcard0 hε0 hδ0 hδ1 hw0 hm_bound
      have ht_pos : 0 < (2 / 3 : ℝ) * ε * min 1 w_min :=
        mul_pos (by positivity) (lt_min zero_lt_one hw0)
      have hrel := chenPhillips_dimred_finite hm hσ P hε0 hε1 (half_pos hδ0) hm_rel
      have hadd := rffMap_additive_approx_finite hm hσ P ht_pos (half_pos hδ0) hm_add
      refine (by linarith : 1 - δ ≤ 1 - (δ / 2 + δ / 2)).trans
        (probReal_inter_ge (rffMeasure D m σ)
          (measurableSet_rel_distortion σ ε P)
          (measurableSet_add_distortion σ ((2 / 3 : ℝ) * ε * min 1 w_min) P)
          hrel hadd fun _ ⟨hr, ha⟩ ↦ mult_interleaved_of_rel_and_tight_add hε0 hε1 hw0 P hw hr ha)

private lemma diam_mult_sample_bounds {D m : ℕ} (hD : 0 < D) {r ε δ w_min : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hw0 : 0 < w_min)
    (hm_bound : ⌈1048576 * (D : ℝ) * Real.log (32 * (D : ℝ) * (r + 1) /
      (ε * min 1 w_min * δ)) / (ε * min 1 w_min) ^ 2⌉₊ ≤ m) :
    ⌈1048576 * (D : ℝ) * Real.log (16 * (D : ℝ) * (r + 1) / (ε * (δ / 2))) / ε ^ 2⌉₊ ≤ m ∧
    ⌈512 * (D : ℝ) * Real.log (4 * (D : ℝ) * (r + 1) /
      (((2 / 3 : ℝ) * ε * min 1 w_min) * (δ / 2))) /
      ((2 / 3 : ℝ) * ε * min 1 w_min) ^ 2⌉₊ ≤ m := by
  let w₀ : ℝ := min 1 w_min
  have hw₀_pos : 0 < w₀ := lt_min zero_lt_one hw0
  have hw₀_le1 : w₀ ≤ 1 := min_le_left 1 w_min
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hed_lt1 : ε * δ < 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
  have hewd_lt1 : ε * w₀ * δ < 1 := by nlinarith only [hw₀_pos, hw₀_le1, hδ0, hed_lt1]
  have harg1_eq : 16 * (D : ℝ) * (r + 1) / (ε * (δ / 2)) =
      32 * (D : ℝ) * (r + 1) / (ε * δ) := by field_simp; ring
  have harg1_gt1 : 1 < 32 * (D : ℝ) * (r + 1) / (ε * δ) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hD_ge1, hr, hed_lt1]
  have hlog1_pos : 0 < Real.log (32 * (D : ℝ) * (r + 1) / (ε * δ)) := Real.log_pos harg1_gt1
  have hlog1_le : Real.log (32 * (D : ℝ) * (r + 1) / (ε * δ)) ≤
      Real.log (32 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) := by
    refine Real.log_le_log (by positivity) ?_
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hw₀_le1 hε0.le).trans_eq (mul_one ε)) hδ0.le
  have hlog1w_pos : 0 < Real.log (32 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) :=
    hlog1_pos.trans_le hlog1_le
  have hew_le : (ε * w₀) ^ 2 ≤ ε ^ 2 := by
    have hp := pow_le_pow_left₀ hw₀_pos.le hw₀_le1 2
    calc (ε * w₀) ^ 2 = ε ^ 2 * w₀ ^ 2 := mul_pow ε w₀ 2
      _ ≤ ε ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left hp (sq_nonneg ε)
      _ = ε ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · refine (Nat.ceil_mono ?_).trans hm_bound
    rw [harg1_eq]
    have hnum_le : 1048576 * (D : ℝ) * Real.log (32 * (D : ℝ) * (r + 1) / (ε * δ)) ≤
        1048576 * (D : ℝ) * Real.log (32 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) :=
      mul_le_mul_of_nonneg_left hlog1_le (by positivity)
    exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg ε)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hew_le)
  · refine (Nat.ceil_mono ?_).trans hm_bound
    have harg2_eq : 4 * (D : ℝ) * (r + 1) / (((2 / 3 : ℝ) * ε * w₀) * (δ / 2)) =
        12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ) := by field_simp; ring
    have harg2_gt1 : 1 < 12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hD_ge1, hr, hewd_lt1]
    have hlog2_pos : 0 < Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) :=
      Real.log_pos harg2_gt1
    have hlog2_le : Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) ≤
        Real.log (32 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) := by
      refine Real.log_le_log (by positivity) ?_
      exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hr]) (by positivity)
    have houter_eq : 512 * (D : ℝ) * Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) /
        ((2 / 3 : ℝ) * ε * w₀) ^ 2 =
        1152 * (D : ℝ) * Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) / (ε * w₀) ^ 2 := by
      have hne : ε * w₀ ≠ 0 := by positivity
      field_simp; ring
    rw [harg2_eq, houter_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 1152 * (D : ℝ) * Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ))
        ≤ 1048576 * (D : ℝ) * Real.log (12 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) := by
          nlinarith only [hD_ge1, hlog2_pos]
      _ ≤ 1048576 * (D : ℝ) * Real.log (32 * (D : ℝ) * (r + 1) / (ε * w₀ * δ)) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)

/-- **Repaired Theorem 13, Case (ii) (`w_min`-tightened multiplicative interleaving on
bounded-diameter sets)**: on sets with normalized diameter at
most `r > 0` and minimum weight magnitude `w_min > 0`, choosing
`m ≥ ⌈1048576 * D * Real.log (32 * D * (r + 1) / (ε * min 1 w_min * δ)) / (ε * min 1 w_min) ^ 2⌉₊`
guarantees multiplicative `(1 - ε)⁻¹`-interleaving and logarithmic diagram distance at most
`ENNReal.ofReal (Real.log ((1 - ε)⁻¹))` with probability at least `1 - δ`, independent of `|P|`. -/
theorem gaussKernDimred_mult_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r ε δ w_min : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hw0 : 0 < w_min)
    (P : Finset (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hw : ∀ p ∈ P, w_min ≤ |gaussianKernelWeight σ P p|)
    (hm_bound : ⌈1048576 * (D : ℝ) * Real.log (32 * (D : ℝ) * (r + 1) /
      (ε * min 1 w_min * δ)) / (ε * min 1 w_min) ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | IsMultInterleaved (rkhsCechComplex σ P)
          (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
            (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - ε)⁻¹) ∧
        ∀ k : ℕ, CategoryTheory.realInterleavingDist
          (logScalePHDiagram (rkhsCechComplex σ P)
            (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
          (logScalePHDiagram
            (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1))
            (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
          ENNReal.ofReal (Real.log ((1 - ε)⁻¹))} := by
  obtain ⟨hm_rel, hm_add⟩ := diam_mult_sample_bounds hD hr hε0 hε1 hδ0 hδ1 hw0 hm_bound
  let t : ℝ := (2 / 3 : ℝ) * ε * min 1 w_min
  have ht0 : 0 < t := mul_pos (by positivity) (lt_min zero_lt_one hw0)
  have ht1 : t < 1 := by
    have hw_le1 : min 1 w_min ≤ 1 := min_le_left 1 w_min
    dsimp [t]
    nlinarith only [hε0, hε1, hw_le1]
  have hδ'1 : δ / 2 < 1 := by linarith
  have hdiam' : ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin D))),
      ∀ y ∈ (P : Set (EuclideanSpace ℝ (Fin D))), ‖x - y‖ / σ ≤ r :=
    fun x hx y hy ↦ hdiam x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  have hrel_set := chenPhillips_dimred_bounded_diam hD hσ hr hε0 hε1 (half_pos hδ0) hδ'1
    (P : Set (EuclideanSpace ℝ (Fin D))) hdiam' hm_rel
  have hadd_set := rffMap_uniform_additive_diam hD hσ hr ht0 ht1 (half_pos hδ0) hδ'1
    (P : Set (EuclideanSpace ℝ (Fin D))) hdiam' hm_add
  simp only [Finset.mem_coe] at hrel_set hadd_set
  refine (by linarith : 1 - δ ≤ 1 - (δ / 2 + δ / 2)).trans
    (probReal_inter_ge (rffMeasure D m σ)
      (measurableSet_rel_distortion σ ε P) (measurableSet_add_distortion σ t P)
      hrel_set hadd_set fun _ ⟨hr_ω, ha_ω⟩ ↦
        mult_interleaved_of_rel_and_tight_add hε0 hε1 hw0 P hw hr_ω ha_ω)

/-! ### RFF Evaluation Operation Count and Joint Non-Vacuity Witness -/

/-- Arithmetic operation count for evaluating `rffMap m ω` across `n` points in `ℝ^D`
(`2 * D` inner-product operations plus `cos` and `sin` per frequency `i ∈ Fin m`). -/
def rffEvalOps (n D m : ℕ) : ℕ :=
  n * m * (2 * D + 2)

/-- Linear `O(n t)` upper bound on `rffEvalOps n D m` in terms of `n` and `t = 2 * m`. -/
theorem rffEvalOps_le (n D m : ℕ) :
    rffEvalOps n D m ≤ (D + 1) * (n * (2 * m)) := by
  dsimp [rffEvalOps]; linarith

/-- **Joint non-vacuity witness for Theorem 13**: on the non-collinear triangle
`P = {(0, 0), (1, 0), (0, 1)} ⊂ ℝ²` with `σ = 1`, `ε = 1 / 4`, and `δ = 1 / 4`, all hypotheses of
`gaussKernDimred_add_mult_finite` and `gaussKernDimred_mult_finite` hold simultaneously with
`w_min > 0`, and for every `m` above the sample-complexity threshold the joint success event has
probability at least `3 / 4 > 0` (and is nonempty). -/
theorem mainTheorem_nonvacuity_witness :
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁, q₂}
    let w_min : ℝ := (2 / 9 : ℝ) * (1 - Real.exp (-1 / 2))
    (q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₁ ≠ q₂) ∧
    LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀] ∧
    0 < w_min ∧
    (∀ p ∈ P, w_min ≤ |gaussianKernelWeight 1 P p|) ∧
    ∀ m : ℕ, ⌈1152 * Real.log (2 * (P.card : ℝ) ^ 2 / (1 / 4 : ℝ)) /
        ((1 / 4 : ℝ) * min 1 w_min) ^ 2⌉₊ ≤ m →
      let E_joint : Set (Fin m → EuclideanSpace ℝ (Fin 2)) :=
        {ω | (∀ p ∈ P, |recomputedWeight P ω p - gaussianKernelWeight 1 P p| ≤
              (3 / 2 : ℝ) * (1 / 4 : ℝ)) ∧
          (∀ (s : Finset P) (hs : s.Nonempty),
            let r_rff := mebPowerRadSq (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1) s hs
            liftedGKPDRadSq 1 P Subtype.val s hs - 4 * (1 / 4 : ℝ) ≤ r_rff ∧
              r_rff ≤ liftedGKPDRadSq 1 P Subtype.val s hs + 4 * (1 / 4 : ℝ)) ∧
          IsMultInterleaved (rkhsCechComplex 1 P)
            (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - (1 / 4 : ℝ))⁻¹) ∧
          ∀ k : ℕ,
            CategoryTheory.realInterleavingDist
              (logScalePHDiagram (rkhsCechComplex 1 P)
                (fun h0 hle ↦ rkhsCechComplex_mono 1 P h0.le hle) k)
              (logScalePHDiagram
                (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
                  (fun p : P ↦ recomputedWeight P ω p.1))
                (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
              ENNReal.ofReal (Real.log ((1 - (1 / 4 : ℝ))⁻¹))}
      (3 / 4 : ℝ) ≤ (rffMeasure 2 m 1).real E_joint ∧ E_joint.Nonempty := by
  intro q₀ q₁ q₂ P w_min
  have h01 : q₀ ≠ q₁ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [q₀, q₁] at h0
  have h02 : q₀ ≠ q₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num [q₀, q₂] at h0
  have h12 : q₁ ≠ q₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [q₁, q₂] at h0
  have hli : LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [q₀, q₁, q₂, Fin.sum_univ_two] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    · simpa [q₀, q₁, q₂, Fin.sum_univ_two] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let s₀ : ℝ := 1 - Real.exp (-1 / 2)
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; linarith
  have hw_pos : 0 < w_min := by dsimp [w_min]; linarith
  have hcard : P.card = 3 := by simp [P, h01, h02, h12]
  have hnorm01 : ‖q₀ - q₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₀, q₁]
  have hnorm02 : ‖q₀ - q₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₀, q₂]
  have hnorm12 : ‖q₁ - q₂‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₁, q₂]; norm_num
  let d₀ : ℝ := gaussianKernelDistSq 1 q₀ q₁
  let d₁ : ℝ := gaussianKernelDistSq 1 q₁ q₂
  have hd₀_def : gaussianKernelDistSq 1 q₀ q₁ = d₀ := rfl
  have hd₁_def : gaussianKernelDistSq 1 q₁ q₂ = d₁ := rfl
  have hd₀_eq : d₀ = 2 * s₀ := by
    dsimp [d₀, s₀]; rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm01]; norm_num
  have hd02_eq : gaussianKernelDistSq 1 q₀ q₂ = d₀ := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm02, hd₀_eq]; dsimp [s₀]; norm_num
  have hd₁_eq : d₁ = 2 * (1 - Real.exp (-1)) := by
    dsimp [d₁]; rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm12]; norm_num
  have hd₁_gt : d₀ < d₁ := by
    rw [hd₀_eq, hd₁_eq]; dsimp [s₀]
    have hexp_lt : Real.exp (-1) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hd₁_lt : d₁ < 2 * d₀ := by
    have hexp1_eq : Real.exp (-1) = (Real.exp (-1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hd₁_eq, hd₀_eq, hexp1_eq]; dsimp [s₀]; nlinarith
  clear_value d₀ d₁
  have hw_bound : ∀ p ∈ P, w_min ≤ |gaussianKernelWeight 1 P p| := by
    have hw12_pos : w_min ≤ (d₀ + 2 * d₁) / 9 := by
      dsimp only [w_min, s₀] at *; linarith only [hd₀_eq, hd₁_gt, hs₀_pos]
    have hneg12 : -(d₀ + 2 * d₁) / 9 < 0 := by linarith only [hw_pos, hw12_pos]
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · have hw0_eq : gaussianKernelWeight 1 P q₀ = -(4 * d₀ - d₁) / 9 := by
        rw [gaussianKernelWeight_def, triple_weight_at_first h01 h02 h12 (gaussianKernelDistSq 1)
          (gaussianKernelDistSq_self 1) (fun x y ↦ gaussianKernelDistSq_comm 1 y x),
          hd₀_def, hd₁_def, hd02_eq]
        ring
      have hw0_pos : w_min ≤ (4 * d₀ - d₁) / 9 := by
        dsimp only [w_min, s₀] at *; linarith only [hd₀_eq, hd₁_lt, hs₀_pos]
      have hneg0 : -(4 * d₀ - d₁) / 9 < 0 := by linarith only [hw_pos, hw0_pos]
      rw [hw0_eq, abs_of_neg hneg0]; linarith only [hw0_pos]
    · have hw1_eq : gaussianKernelWeight 1 P q₁ = -(d₀ + 2 * d₁) / 9 := by
        have hP1 : P = {q₁, q₀, q₂} := by
          ext x; simp only [P, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [gaussianKernelWeight_def, hP1, triple_weight_at_first h01.symm h12 h02
          (gaussianKernelDistSq 1) (gaussianKernelDistSq_self 1)
          (fun x y ↦ gaussianKernelDistSq_comm 1 y x),
          gaussianKernelDistSq_comm 1 q₁ q₀, hd₀_def, hd₁_def, hd02_eq]
        ring
      rw [hw1_eq, abs_of_neg hneg12]; linarith only [hw12_pos]
    · have hw2_eq : gaussianKernelWeight 1 P q₂ = -(d₀ + 2 * d₁) / 9 := by
        have hP2 : P = {q₂, q₀, q₁} := by
          ext x; simp only [P, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [gaussianKernelWeight_def, hP2, triple_weight_at_first h02.symm h12.symm h01
          (gaussianKernelDistSq 1) (gaussianKernelDistSq_self 1)
          (fun x y ↦ gaussianKernelDistSq_comm 1 y x),
          gaussianKernelDistSq_comm 1 q₂ q₀, gaussianKernelDistSq_comm 1 q₂ q₁,
          hd₀_def, hd₁_def, hd02_eq]
        ring
      rw [hw2_eq, abs_of_neg hneg12]; linarith only [hw12_pos]
  refine ⟨⟨h01, h02, h12⟩, hli, hw_pos, hw_bound, fun m hm_bound ↦ ?_⟩
  let w₀ : ℝ := min 1 w_min
  have hw₀_pos : 0 < w₀ := lt_min zero_lt_one hw_pos
  have hw₀_le1 : w₀ ≤ 1 := min_le_left 1 w_min
  let t : ℝ := (2 / 3 : ℝ) * (1 / 4 : ℝ) * w₀
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le_eps : t ≤ (1 / 4 : ℝ) := by dsimp [t]; linarith
  have hm_pos : 0 < m := by
    have hlog_pos : 0 < Real.log (2 * (P.card : ℝ) ^ 2 / (1 / 4 : ℝ)) := by
      rw [hcard]; refine Real.log_pos ?_; norm_num
    have hden_pos : 0 < ((1 / 4 : ℝ) * min 1 w_min) ^ 2 := by
      have hp : 0 < (1 / 4 : ℝ) * min 1 w_min := mul_pos (by norm_num) hw₀_pos
      exact sq_pos_of_pos hp
    exact (Nat.ceil_pos.mpr (by positivity)).trans_le hm_bound
  obtain ⟨hm_rel, hm_tight⟩ := finite_mult_sample_bounds
    (by omega : P.card ≠ 0) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hw_pos hm_bound
  have hrel := chenPhillips_dimred_finite hm_pos one_ne_zero P
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) / 2) hm_rel
  have htight := rffMap_additive_approx_finite hm_pos one_ne_zero P ht_pos
    (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) / 2) hm_tight
  dsimp only
  have hprob :
      (3 / 4 : ℝ) ≤ (rffMeasure 2 m 1).real
        {ω | (∀ p ∈ P, |recomputedWeight P ω p - gaussianKernelWeight 1 P p| ≤
              (3 / 2 : ℝ) * (1 / 4 : ℝ)) ∧
          (∀ (s : Finset P) (hs : s.Nonempty),
            liftedGKPDRadSq 1 P Subtype.val s hs - 4 * (1 / 4 : ℝ) ≤
              mebPowerRadSq (fun p : P ↦ rffMap m ω p.1)
                (fun p : P ↦ recomputedWeight P ω p.1) s hs ∧
            mebPowerRadSq (fun p : P ↦ rffMap m ω p.1)
                (fun p : P ↦ recomputedWeight P ω p.1) s hs ≤
              liftedGKPDRadSq 1 P Subtype.val s hs + 4 * (1 / 4 : ℝ)) ∧
          IsMultInterleaved (rkhsCechComplex 1 P)
            (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
              (fun p : P ↦ recomputedWeight P ω p.1)) ((1 - (1 / 4 : ℝ))⁻¹) ∧
          ∀ k : ℕ,
            CategoryTheory.realInterleavingDist
              (logScalePHDiagram (rkhsCechComplex 1 P)
                (fun h0 hle ↦ rkhsCechComplex_mono 1 P h0.le hle) k)
              (logScalePHDiagram
                (weightedCechComplex (fun p : P ↦ rffMap m ω p.1)
                  (fun p : P ↦ recomputedWeight P ω p.1))
                (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
              ENNReal.ofReal (Real.log ((1 - (1 / 4 : ℝ))⁻¹))} := by
    refine (by norm_num : (3 / 4 : ℝ) ≤ 1 - ((1 / 4 : ℝ) / 2 + (1 / 4 : ℝ) / 2)).trans
      (probReal_inter_ge (rffMeasure 2 m 1)
        (measurableSet_rel_distortion 1 (1 / 4) P) (measurableSet_add_distortion 1 t P)
        hrel htight fun ω ⟨hr_ω, ha_ω⟩ ↦ ?_)
    have hgood_eps : ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq 1 x y| ≤ (1 / 4 : ℝ) :=
      fun x hx y hy ↦ (ha_ω x hx y hy).trans ht_le_eps
    obtain ⟨h1, h2⟩ := mebPowerRadSq_add_bound_of_pair_abs_le (by norm_num) P ω hgood_eps
    obtain ⟨h3, h4⟩ := mult_interleaved_of_rel_and_tight_add
      (by norm_num) (by norm_num) hw_pos P hw_bound hr_ω ha_ω
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨hprob, ?_⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, measureReal_empty] at hprob
  norm_num at hprob

end MainTheorem

end Papers.arxiv_2301_03321
