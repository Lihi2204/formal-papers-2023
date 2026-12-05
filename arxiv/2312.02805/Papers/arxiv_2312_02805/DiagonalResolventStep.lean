module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.ResolventFunctionals

import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Diagonal Resolvent Bessel–Khorunzhy Expansion (`Proposition 4.5`)

Schur-complement leave-one-out decoupling, Bessel–Khorunzhy integral representation, and
Lindeberg/product-difference interpolation for the canonical Bernoulli-law expected diagonal
resolvent exponential in sparse inhomogeneous Erdős–Rényi random graphs (`arXiv:2312.02805v1`),
proved under standard Lean axioms. See `Papers/arxiv-2312.02805/DiagonalResolventApprox.lean` for
`prop_analyticStep1_exact_rate`, `prop_analyticStep1_sparse`, and the averaged recursion
corollaries.

## Main declarations

* `Papers.«arxiv-2312.02805».canonical_expected_exp_matResolvent_approx`: canonical Bernoulli-law
  diagonal resolvent Bessel–Khorunzhy expansion with explicit off-diagonal, diagonal, and product-
  to-exponential remainder bounds.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 4.1:
* Proposition 4.5 (`\label{pap1-analyticstep1}`, `\label{pap1-expBesselinterpolated}`), Eq. (4.17)
  (`\label{pap1-initialrecursion}`), and Eq. (4.31) (`\label{pap1-eq:G_N}`). See
  `Papers/arxiv-2312.02805/DiagonalResolventRate.lean` for
  `analyticStep1_missing_iu_counterexample` and `analyticStep1_slow_scaling_rate_counterexample`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Edge-incidence splitting and canonical single-diagonal helpers -/

private abbrev IncidentEdge {N : ℕ} (j : Fin N) (e : UpperTriIndex N) : Prop :=
  e.1.1 = j ∨ e.1.2 = j

private lemma incident_upperTriOfPair {N : ℕ} (j k : Fin N) :
    IncidentEdge j (upperTriOfPair k j) := by
  rw [IncidentEdge, upperTriOfPair_def]; split_ifs <;> simp

private lemma otherVertex_upperTriOfPair {N : ℕ} {j k : Fin N} (hk : k ≠ j) :
    (if (upperTriOfPair k j).1.1 = j then (upperTriOfPair k j).1.2
      else (upperTriOfPair k j).1.1) = k := by
  rw [upperTriOfPair_def]
  by_cases hjk : j ≤ k
  · simp [hjk, hk]
  · simp [hjk]

private lemma upperTriOfPair_inj_of_ne {N : ℕ} {j k₁ k₂ : Fin N} (hk₁ : k₁ ≠ j) (hk₂ : k₂ ≠ j)
    (heq : upperTriOfPair k₁ j = upperTriOfPair k₂ j) : k₁ = k₂ := by
  have h1 := otherVertex_upperTriOfPair hk₁
  have h2 := otherVertex_upperTriOfPair hk₂
  exact h1.symm.trans (by rwa [heq])

private def zeroSingleDiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ if a = j ∧ b = j then 0 else A a b

private lemma zeroSingleDiag_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (j : Fin N) : (zeroSingleDiag A j).IsSymm := by
  ext a b; simp only [zeroSingleDiag, Matrix.transpose_apply, Matrix.of_apply, and_comm]
  split_ifs <;> [rfl; exact hA.apply a b]

private lemma zeroRowCol_zeroSingleDiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    zeroRowCol (zeroSingleDiag A j) j = zeroRowCol A j := by
  ext a b; simp only [zeroRowCol_def, zeroSingleDiag, Matrix.of_apply]
  by_cases h : a = j ∨ b = j
  · simp [h]
  · push Not at h; simp [h.1, h.2]

private lemma continuous_finset_sum_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℂ} (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  have h := Finset.sum_induction (s := s) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k hk ↦ hF k hk
  have hfn : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rwa [hfn]

private lemma integral_finset_sum_local {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X} (s : Finset ι)
    {F : ι → X → E} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    ∫ x, ∑ i ∈ s, F i x ∂ν = ∑ i ∈ s, ∫ x, F i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (F a) ν := hF a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, F i x) ν := by
      have h := Finset.sum_induction (s := t) F (fun g ↦ Integrable g ν)
        (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _)
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x ↦ ∑ i ∈ t, F i x) = ∑ i ∈ t, F i := by ext x; simp
      rwa [hfn]
    have hcongr : (fun x ↦ ∑ i ∈ insert a t, F i x) =
        fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, integral_add ha ht, Finset.sum_insert hat,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-! ### Section 2: Canonical diagonal resolvent Bessel–Khorunzhy expansion -/

/-- Canonical Bernoulli-law diagonal resolvent Bessel–Khorunzhy expansion (`Proposition 4.5` core):
decoupling incident edges at vertex `j`, dropping off-diagonal quadratic-form terms via
Ward–Cauchy–Schwarz, replacing the product over neighbors with an exponential, and reinstating
the `j`-th row/column inside the inner resolvent. -/
theorem canonical_expected_exp_matResolvent_approx {N : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {p : Fin N → Fin N → ℝ}
    (hp : ∀ a b, p a b = p b a ∧ 0 ≤ p a b ∧ p a b ≤ 1) {p_max : ℝ} (hp_max : 0 ≤ p_max)
    (hp_le : ∀ a b, p a b ≤ p_max) {z : ℂ} (hz : 0 < z.im) (j : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    let μ := canonicalBernoulliMeasure p
    let A := fun σ : canonicalBernoulliSpace N ↦ sparseScaledAdj lam (canonicalBernoulliMatrix N σ)
    ‖(∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) ∂μ) -
      (1 - besselTransform z (fun v ↦ ∫ σ, Complex.exp (∑ k : Fin N,
        (p k j : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z k k) -
          1)) ∂μ) u)‖ ≤
      (2 * p j j / Real.sqrt z.im +
        (2 * p j j + 4 * (N : ℝ) * Real.sqrt N * p_max ^ 2 +
          4 * (N : ℝ) * p_max ^ 2 + 4 * p_max) / (lam * z.im ^ 2 * Real.sqrt z.im)) *
        Real.sqrt u := by
  classical
  intro μ A
  have hA_symm (σ : canonicalBernoulliSpace N) : (A σ).IsSymm := by
    ext a b
    simp [A, sparseScaledAdj_def, ((isSymmetricBernoulliMatrix_canonical hp).isSymm σ).apply a b]
  let A₀ := fun σ : canonicalBernoulliSpace N ↦ zeroSingleDiag (A σ) j
  have hA₀_symm (σ) : (A₀ σ).IsSymm := zeroSingleDiag_isSymm (hA_symm σ) j
  let B := fun σ : canonicalBernoulliSpace N ↦ zeroRowCol (A σ) j
  have hB_symm (σ) : (B σ).IsSymm := zeroRowCol_isSymm (hA_symm σ) j
  -- Step 1: Remove self-loop at `(j, j)`
  have hstep0 : ‖(∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) ∂μ) -
      ∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j) ∂μ‖ ≤
      (2 * p j j / Real.sqrt z.im) * Real.sqrt u := by
    rw [← integral_sub (integrable_of_fintype_discrete μ _) (integrable_of_fintype_discrete μ _)]
    have hind_le2 (σ : canonicalBernoulliSpace N) :
        ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) -
          Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j)‖ ≤
          if σ (upperTriOfPair j j) then (2 / Real.sqrt z.im) * Real.sqrt u else 0 := by
      by_cases hσ : σ (upperTriOfPair j j) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
        by_cases huz : u ≤ z.im
        · have h1 := norm_exp_I_mul_sub_le hu (im_matResolvent_self_pos (hA_symm σ) hz j)
            (im_matResolvent_self_pos (hA₀_symm σ) hz j)
          rw [show (u : ℂ) * Complex.I = Complex.I * (u : ℂ) by ring] at h1
          have hr : ‖matResolvent (A σ) z j j - matResolvent (A₀ σ) z j j‖ ≤ 2 / z.im :=
            ((norm_sub_le _ _).trans (add_le_add (norm_matResolvent_apply_le (hA_symm σ) hz j j)
              (norm_matResolvent_apply_le (hA₀_symm σ) hz j j))).trans_eq (by ring)
          have hrt : u / z.im ≤ Real.sqrt (u / z.im) := by
            have h01 : Real.sqrt (u / z.im) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hz).mpr huz)
            calc u / z.im = Real.sqrt (u / z.im) * Real.sqrt (u / z.im) :=
                  (Real.mul_self_sqrt (div_nonneg hu hz.le)).symm
              _ ≤ Real.sqrt (u / z.im) * 1 := mul_le_mul_of_nonneg_left h01 (Real.sqrt_nonneg _)
              _ = Real.sqrt (u / z.im) := mul_one _
          exact (h1.trans ((mul_le_mul_of_nonneg_left hr hu).trans_eq (by ring))).trans
            ((mul_le_mul_of_nonneg_left hrt two_pos.le).trans_eq
              (by rw [Real.sqrt_div hu]; ring))
        · push Not at huz
          have h1 : ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) -
              Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j)‖ ≤ 2 :=
            ((norm_sub_le _ _).trans (add_le_add
              (norm_exp_I_mul_le_one hu (im_matResolvent_self_pos (hA_symm σ) hz j).le)
              (norm_exp_I_mul_le_one hu (im_matResolvent_self_pos (hA₀_symm σ) hz j).le))).trans_eq
              (by norm_num)
          have hrt : (1 : ℝ) ≤ Real.sqrt u / Real.sqrt z.im :=
            (one_le_div (Real.sqrt_pos.mpr hz)).mpr (Real.sqrt_le_sqrt huz.le)
          exact h1.trans ((le_mul_of_one_le_right two_pos.le hrt).trans_eq (by ring))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
        have h0 : A₀ σ = A σ := by
          ext a b; simp only [A₀, zeroSingleDiag, Matrix.of_apply]
          split_ifs with hab
          · rcases hab with ⟨rfl, rfl⟩
            simp [A, sparseScaledAdj_apply, canonicalBernoulliMatrix_def, hσ]
          · rfl
        simp [h0]
    refine (norm_integral_le_of_norm_le (integrable_of_fintype_discrete μ _)
      (Filter.Eventually.of_forall hind_le2)).trans_eq ?_
    let μ_c := fun e : UpperTriIndex N ↦
      bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2))
    let e₀ := upperTriOfPair j j
    have heq_p : p e₀.1.1 e₀.1.2 = p j j := by simp [e₀, upperTriOfPair_def]
    have hmp := measurePreserving_eval μ_c e₀
    have hint_ind : ∫ σ, (if σ e₀ then (2 / Real.sqrt z.im) * Real.sqrt u else 0) ∂μ =
        ∫ b : Bool, (if b then (2 / Real.sqrt z.im) * Real.sqrt u else 0) ∂(μ_c e₀) := by
      have h1 : ∫ σ, (if σ e₀ then (2 / Real.sqrt z.im) * Real.sqrt u else 0) ∂μ =
          ∫ σ, (fun b : Bool ↦ if b then (2 / Real.sqrt z.im) * Real.sqrt u else 0)
            (Function.eval e₀ σ) ∂(Measure.pi μ_c) := by
        rw [show μ = Measure.pi μ_c from canonicalBernoulliMeasure_def p]
      rw [h1, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
    rw [hint_ind, bernoulli_integral_bool_real]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, heq_p,
      coe_clampUnitInterval_of_mem (hp j j).2.1 (hp j j).2.2]
    ring
  -- Step 2: Bessel-Khorunzhy identity on `A₀ σ`
  let Q₁ : canonicalBernoulliSpace N → ℂ := fun σ ↦
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
      matResolvent (B σ) z k l * (A σ j k : ℂ) * (A σ j l : ℂ)
  let H₁ : canonicalBernoulliSpace N → ℝ → ℂ := fun σ v ↦
    Complex.exp (Complex.I * (v : ℂ) * Q₁ σ)
  have hQ₁_im (σ : canonicalBernoulliSpace N) : 0 ≤ (Q₁ σ).im := by
    let xv : Fin N → ℝ := fun k ↦ if k = j then 0 else A σ j k
    have heq : Q₁ σ = ∑ k : Fin N, ∑ l : Fin N,
        matResolvent (B σ) z k l * (xv k : ℂ) * (xv l : ℂ) := by
      dsimp only [Q₁]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        show (∑ l : Fin N, matResolvent (B σ) z j l * (xv j : ℂ) * (xv l : ℂ)) = 0 by
          simp [xv], zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        show matResolvent (B σ) z k j * (xv k : ℂ) * (xv j : ℂ) = 0 by simp [xv], zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [xv, hkj, hlj]
    rw [heq]; exact im_quadForm_matResolvent_nonneg (hB_symm σ) hz xv
  have hH₁_norm (σ : canonicalBernoulliSpace N) {v : ℝ} (hv : 0 ≤ v) : ‖H₁ σ v‖ ≤ 1 := by
    refine norm_exp_le_one_of_re_nonpos ?_
    have hre : (Complex.I * (v : ℂ) * Q₁ σ).re = -v * (Q₁ σ).im := by simp [Complex.mul_re]
    rw [hre]; nlinarith [hQ₁_im σ]
  have hbessel_A₀ : ∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j) ∂μ =
      1 - besselTransform z (fun v ↦ ∫ σ, H₁ σ v ∂μ) u := by
    have hpt (σ : canonicalBernoulliSpace N) :
        Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j) =
          1 - besselTransform z (H₁ σ) u := by
      have hdiag : A₀ σ j j = 0 := by simp [A₀, zeroSingleDiag]
      have hinv := inv_matResolvent_self_eq (hA₀_symm σ) hz j hdiag
      have hQeq : ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
          matResolvent (zeroRowCol (A₀ σ) j) z k l * (A₀ σ k j : ℂ) * (A₀ σ l j : ℂ) = Q₁ σ := by
        rw [zeroRowCol_zeroSingleDiag]
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hkj := (Finset.mem_erase.mp hk).1
        have hlj := (Finset.mem_erase.mp hl).1
        rw [(hA₀_symm σ).apply j k, (hA₀_symm σ).apply j l]
        simp [A₀, B, zeroSingleDiag, hkj, hlj]
      rw [hQeq] at hinv
      rw [exp_I_mul_eq_sub_besselJ_integral (im_matResolvent_self_pos (hA₀_symm σ) hz j) hu,
        besselTransform_def, hinv]
      congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [H₁]
      rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2; ring
    simp_rw [hpt, integral_sub (integrable_const (1 : ℂ)) (integrable_of_fintype_discrete μ _)]
    rw [integral_const]; simp only [probReal_univ, one_smul]
    congr 1
    exact besselTransform_fintype_integral_comm μ hz
      (fun σ ↦ (by dsimp [H₁]; fun_prop : Continuous fun v : ℝ ↦ H₁ σ v).aestronglyMeasurable)
      (fun σ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH₁_norm σ hv.le) u
  -- Step 3: Decompose `canonicalBernoulliSpace N` into incident edges at `j` vs non-incident edges
  let H₂ : canonicalBernoulliSpace N → ℝ → ℂ := fun σ v ↦
    Complex.exp (Complex.I * (v : ℂ) *
      ∑ k ∈ Finset.univ.erase j, matResolvent (B σ) z k k * ((A σ j k) ^ 2 : ℝ))
  have hH₂_norm (σ : canonicalBernoulliSpace N) {v : ℝ} (hv : 0 ≤ v) : ‖H₂ σ v‖ ≤ 1 := by
    refine norm_exp_le_one_of_re_nonpos ?_
    have him_sum : 0 ≤ (∑ k ∈ Finset.univ.erase j,
        matResolvent (B σ) z k k * ((A σ j k) ^ 2 : ℝ)).im := by
      rw [Complex.im_sum]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re]
      exact mul_nonneg (im_matResolvent_self_pos (hB_symm σ) hz k).le (sq_nonneg _)
    have hre : (Complex.I * (v : ℂ) * ∑ k ∈ Finset.univ.erase j,
        matResolvent (B σ) z k k * ((A σ j k) ^ 2 : ℝ)).re =
        -v * (∑ k ∈ Finset.univ.erase j,
          matResolvent (B σ) z k k * ((A σ j k) ^ 2 : ℝ)).im := by
      simp [Complex.mul_re]
    rw [hre]; nlinarith
  let μ_c := fun e : UpperTriIndex N ↦
    bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2))
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIndex N ↦ Bool) (IncidentEdge j)
  have hmp_split := measurePreserving_piEquivPiSubtypeProd (μ := μ_c) (IncidentEdge j)
  let μ_inc := Measure.pi (fun e : {e : UpperTriIndex N // IncidentEdge j e} ↦ μ_c e.1)
  let μ_non := Measure.pi (fun e : {e : UpperTriIndex N // ¬ IncidentEdge j e} ↦ μ_c e.1)
  have hFubini (F : canonicalBernoulliSpace N → ℝ) :
      ∫ σ, F σ ∂μ = ∫ τ, ∫ η, F (eqv.symm (η, τ)) ∂μ_inc ∂μ_non := by
    have h1 : ∫ σ, F σ ∂μ = ∫ x, F (eqv.symm x) ∂(μ_inc.prod μ_non) := by
      have h2 := (hmp_split.symm eqv).integral_comp' F
      dsimp only [μ]; rw [canonicalBernoulliMeasure_def p]; exact h2.symm
    rw [h1, MeasureTheory.integral_prod _ (integrable_of_fintype_discrete _ _),
      MeasureTheory.integral_integral_swap (integrable_of_fintype_discrete _ _)]
  have hFubini_complex (F : canonicalBernoulliSpace N → ℂ) :
      ∫ σ, F σ ∂μ = ∫ τ, ∫ η, F (eqv.symm (η, τ)) ∂μ_inc ∂μ_non := by
    have h1 : ∫ σ, F σ ∂μ = ∫ x, F (eqv.symm x) ∂(μ_inc.prod μ_non) := by
      have h2 := (hmp_split.symm eqv).integral_comp' F
      dsimp only [μ]; rw [canonicalBernoulliMeasure_def p]; exact h2.symm
    rw [h1, MeasureTheory.integral_prod _ (integrable_of_fintype_discrete _ _),
      MeasureTheory.integral_integral_swap (integrable_of_fintype_discrete _ _)]
  have hB_indep (η : {e : UpperTriIndex N // IncidentEdge j e} → Bool)
      (τ : {e : UpperTriIndex N // ¬ IncidentEdge j e} → Bool) :
      B (eqv.symm (η, τ)) = B (eqv.symm (fun _ ↦ false, τ)) := by
    ext a b
    by_cases hab : a = j ∨ b = j
    · simp [B, zeroRowCol_def, hab]
    · push Not at hab
      have hnot : ¬ IncidentEdge j (upperTriOfPair a b) := by
        rw [IncidentEdge, upperTriOfPair_def]; split_ifs <;> simp [hab.1, hab.2]
      have hval : eqv.symm (η, τ) (upperTriOfPair a b) =
          eqv.symm (fun _ ↦ false, τ) (upperTriOfPair a b) := by
        dsimp only [eqv, MeasurableEquiv.piEquivPiSubtypeProd]
        simp [hnot]
      simp [B, hab.1, hab.2, A, sparseScaledAdj_apply, canonicalBernoulliMatrix_def, hval]
  have hA_inc {k : Fin N} (_hk : k ≠ j)
      (η : {e : UpperTriIndex N // IncidentEdge j e} → Bool)
      (τ : {e : UpperTriIndex N // ¬ IncidentEdge j e} → Bool) :
      A (eqv.symm (η, τ)) j k =
        if η ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ then (Real.sqrt lam)⁻¹ else 0 := by
    dsimp only [A, eqv]
    rw [sparseScaledAdj_apply, canonicalBernoulliMatrix_def, Matrix.of_apply, upperTriOfPair_symm,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    simp [incident_upperTriOfPair j k]
  -- Off-diagonal quadratic form error `‖∫ H₁ - ∫ H₂‖`
  have hstep1 {v : ℝ} (hv : 0 ≤ v) :
      ‖(∫ σ, H₁ σ v ∂μ) - ∫ σ, H₂ σ v ∂μ‖ ≤
        (2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / (lam * z.im)) * v := by
    rw [← integral_sub (integrable_of_fintype_discrete μ _) (integrable_of_fintype_discrete μ _),
      hFubini_complex]
    refine (norm_integral_le_of_norm_le
      (integrable_const ((2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / (lam * z.im)) * v))
      (Filter.Eventually.of_forall fun τ ↦ ?_)).trans_eq (by simp)
    let B₀ := B (eqv.symm (fun _ ↦ false, τ))
    have hB₀ : B₀.IsSymm := hB_symm _
    let X : Fin N → ({e : UpperTriIndex N // IncidentEdge j e} → Bool) → ℝ := fun k η ↦
      if η ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ then 1 else 0
    have hpt_η (η) : ‖H₁ (eqv.symm (η, τ)) v - H₂ (eqv.symm (η, τ)) v‖ ≤
        (v / lam) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
          (if k = l then 0 else ‖matResolvent B₀ z k l‖ * X k η * X l η) := by
      have hre1 : (Complex.I * (v : ℂ) * Q₁ (eqv.symm (η, τ))).re ≤ 0 := by
        have hre : (Complex.I * (v : ℂ) * Q₁ (eqv.symm (η, τ))).re =
            -v * (Q₁ (eqv.symm (η, τ))).im := by simp [Complex.mul_re]
        rw [hre]; nlinarith [hQ₁_im (eqv.symm (η, τ))]
      have hre2 : (Complex.I * (v : ℂ) * ∑ k ∈ Finset.univ.erase j,
          matResolvent (B (eqv.symm (η, τ))) z k k *
            ((A (eqv.symm (η, τ)) j k) ^ 2 : ℝ)).re ≤ 0 := by
        have := hH₂_norm (eqv.symm (η, τ)) hv
        rwa [Complex.norm_exp, Real.exp_le_one_iff] at this
      refine (norm_exp_sub_exp_le_of_re_nonpos hre1 hre2).trans ?_
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hv]
      have hdiff_eq : Q₁ (eqv.symm (η, τ)) -
          ∑ k ∈ Finset.univ.erase j,
            matResolvent (B (eqv.symm (η, τ))) z k k * ((A (eqv.symm (η, τ)) j k) ^ 2 : ℝ) =
          ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
            if k = l then 0 else
              matResolvent B₀ z k l * (((lam⁻¹ * X k η * X l η : ℝ)) : ℂ) := by
        dsimp only [Q₁]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj := (Finset.mem_erase.mp hk).1
        rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hk,
          ← Finset.add_sum_erase (Finset.univ.erase j) (fun l ↦ if k = l then (0 : ℂ) else _) hk]
        simp only [↓reduceIte, zero_add]
        have hdiag_cancel : matResolvent (B (eqv.symm (η, τ))) z k k *
            (A (eqv.symm (η, τ)) j k : ℂ) * (A (eqv.symm (η, τ)) j k : ℂ) -
            matResolvent (B (eqv.symm (η, τ))) z k k *
              ((A (eqv.symm (η, τ)) j k) ^ 2 : ℝ) = 0 := by
          push_cast; ring
        have hswap : (matResolvent (B (eqv.symm (η, τ))) z k k *
              (A (eqv.symm (η, τ)) j k : ℂ) * (A (eqv.symm (η, τ)) j k : ℂ) +
              ∑ l ∈ (Finset.univ.erase j).erase k,
                matResolvent (B (eqv.symm (η, τ))) z k l *
                  (A (eqv.symm (η, τ)) j k : ℂ) * (A (eqv.symm (η, τ)) j l : ℂ)) -
            matResolvent (B (eqv.symm (η, τ))) z k k *
              ((A (eqv.symm (η, τ)) j k) ^ 2 : ℝ) =
            ∑ l ∈ (Finset.univ.erase j).erase k,
              matResolvent (B (eqv.symm (η, τ))) z k l *
                (A (eqv.symm (η, τ)) j k : ℂ) * (A (eqv.symm (η, τ)) j l : ℂ) := by
          linear_combination hdiag_cancel
        rw [hswap]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlk.symm), hB_indep η τ, hA_inc hkj η τ,
          hA_inc hlj η τ]
        dsimp only [B₀, X]
        by_cases hηk : η ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = true
        · by_cases hηl : η ⟨upperTriOfPair l j, incident_upperTriOfPair j l⟩ = true
          · simp only [hηk, hηl, ↓reduceIte, Complex.ofReal_inv, mul_one]
            have hsq :
                ((Real.sqrt lam : ℂ)⁻¹) * ((Real.sqrt lam : ℂ)⁻¹) = (lam : ℂ)⁻¹ := by
              rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hlam.le]
            rw [mul_assoc, hsq]
          · simp only [hηk, hηl, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero, mul_zero]
        · simp only [hηk, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero, mul_zero, zero_mul]
      rw [hdiff_eq]
      have hsum_le : ‖∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
          if k = l then 0 else
            matResolvent B₀ z k l * (((lam⁻¹ * X k η * X l η : ℝ)) : ℂ)‖ ≤
          lam⁻¹ * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
            (if k = l then 0 else ‖matResolvent B₀ z k l‖ * X k η * X l η) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        split_ifs
        · simp
        · have hXnn : 0 ≤ X k η * X l η := by dsimp [X]; split_ifs <;> norm_num
          have hnn : 0 ≤ lam⁻¹ * X k η * X l η := by
            rw [mul_assoc]; exact mul_nonneg (inv_nonneg.mpr hlam.le) hXnn
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          ring_nf; exact le_rfl
      calc v * ‖_‖ ≤ v * (lam⁻¹ * _) := mul_le_mul_of_nonneg_left hsum_le hv
        _ = (v / lam) * _ := by rw [div_eq_mul_inv]; ring
    refine (norm_integral_le_of_norm_le (integrable_of_fintype_discrete μ_inc _)
      (Filter.Eventually.of_forall hpt_η)).trans ?_
    rw [integral_const_mul]
    have hint_sum : ∫ η, (∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
        if k = l then 0 else ‖matResolvent B₀ z k l‖ * X k η * X l η) ∂μ_inc ≤
        2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / z.im := by
      rw [integral_finset_sum_local _ fun k _ ↦ integrable_of_fintype_discrete μ_inc _]
      simp_rw [integral_finset_sum_local _ fun l _ ↦ integrable_of_fintype_discrete μ_inc _]
      have hterm_le (k : Fin N) (hk : k ∈ Finset.univ.erase j) (l : Fin N)
          (hl : l ∈ Finset.univ.erase j) :
          (∫ η, (if k = l then 0 else ‖matResolvent B₀ z k l‖ * X k η * X l η) ∂μ_inc) ≤
            ‖matResolvent B₀ z k l‖ * p_max ^ 2 := by
        by_cases hkl : k = l
        · subst hkl; simp [mul_nonneg (norm_nonneg _) (sq_nonneg p_max)]
        · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]
          have hkj := (Finset.mem_erase.mp hk).1
          have hlj := (Finset.mem_erase.mp hl).1
          let ek : {e : UpperTriIndex N // IncidentEdge j e} :=
            ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩
          let el : {e : UpperTriIndex N // IncidentEdge j e} :=
            ⟨upperTriOfPair l j, incident_upperTriOfPair j l⟩
          have hekl : ek ≠ el :=
            fun h ↦ hkl (upperTriOfPair_inj_of_ne hkj hlj (congrArg Subtype.val h))
          let g : ({e : UpperTriIndex N // IncidentEdge j e}) → Bool → ℝ := fun e b ↦
            if e = ek ∨ e = el then (if b then 1 else 0) else 1
          have hprod_eq (η) : X k η * X l η = ∏ e, g e (η e) := by
            rw [← Finset.prod_subset (s₁ := {ek, el}) (Finset.subset_univ _)
              (fun e _ he ↦ by simp [g, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)]
            rw [Finset.prod_pair hekl]; simp [g, X, ek, el, hekl, Ne.symm hekl]
          have hint_prod : ∫ η, X k η * X l η ∂μ_inc = p k j * p l j := by
            simp_rw [hprod_eq]; dsimp only [μ_inc]
            rw [MeasureTheory.integral_fintype_prod_eq_prod g,
              ← Finset.prod_subset (s₁ := {ek, el}) (Finset.subset_univ _)
                (fun e _ he ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
                  simp [g, he.1, he.2, μ_c]), Finset.prod_pair hekl]
            have hge (e : {e : UpperTriIndex N // IncidentEdge j e}) (he : e = ek ∨ e = el) :
                ∫ b, g e b ∂(μ_c e.1) = p e.1.1.1 e.1.1.2 := by
              have hg_eq : g e = fun b ↦ if b then 1 else 0 := funext fun b ↦ by simp [g, he]
              rw [hg_eq, bernoulli_integral_bool_real]
              simp [coe_clampUnitInterval_of_mem (hp _ _).2.1 (hp _ _).2.2]
            rw [hge ek (Or.inl rfl), hge el (Or.inr rfl)]
            have hek_p : p ek.1.1.1 ek.1.1.2 = p k j := by
              change p (upperTriOfPair k j).1.1 (upperTriOfPair k j).1.2 = p k j
              rw [upperTriOfPair_def]
              split_ifs
              · rfl
              · exact (hp k j).1.symm
            have hel_p : p el.1.1.1 el.1.1.2 = p l j := by
              change p (upperTriOfPair l j).1.1 (upperTriOfPair l j).1.2 = p l j
              rw [upperTriOfPair_def]
              split_ifs
              · rfl
              · exact (hp l j).1.symm
            rw [hek_p, hel_p]
          simp_rw [mul_assoc]; rw [integral_const_mul, hint_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [sq]; exact mul_le_mul (hp_le k j) (hp_le l j) (hp l j).2.1 hp_max
      calc ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j, _
          ≤ ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
              ‖matResolvent B₀ z k l‖ * p_max ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm_le k hk l hl
        _ ≤ ∑ k : Fin N, ∑ l : Fin N, ‖matResolvent B₀ z k l‖ * p_max ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.erase j)
              (t := Finset.univ) (f := fun k ↦ ∑ l ∈ Finset.univ.erase j, _)
              (Finset.erase_subset _ _)
              (fun k _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
            |>.trans (Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.erase j)
                (t := Finset.univ) (f := fun l ↦ ‖matResolvent B₀ z k l‖ * p_max ^ 2)
                (Finset.erase_subset _ _)
                (fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))
        _ = (∑ k : Fin N, ∑ l : Fin N, ‖matResolvent B₀ z l k‖) * p_max ^ 2 := by
            simp_rw [← Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ ((N : ℝ) * Real.sqrt N / z.im) * p_max ^ 2 :=
            mul_le_mul_of_nonneg_right (sum_sum_norm_matResolvent_le hB₀ hz) (sq_nonneg p_max)
        _ ≤ 2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / z.im := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hz]
            nlinarith [show 0 ≤ (N : ℝ) * Real.sqrt N * p_max ^ 2 by positivity]
    calc (v / lam) * ∫ η, _ ∂μ_inc
        ≤ (v / lam) * (2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / z.im) :=
          mul_le_mul_of_nonneg_left hint_sum (div_nonneg hv hlam.le)
      _ = (2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / (lam * z.im)) * v := by ring
  -- Step 4: Integrate `H₂` over incident edges `η`
  let H₃ : canonicalBernoulliSpace N → ℝ → ℂ := fun σ v ↦
    ∏ k ∈ Finset.univ.erase j,
      (1 + (p k j : ℂ) *
        (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) - 1))
  have hH₂_eq_H₃ (v : ℝ) : ∫ σ, H₂ σ v ∂μ = ∫ σ, H₃ σ v ∂μ := by
    rw [hFubini_complex (fun σ ↦ H₂ σ v), hFubini_complex (fun σ ↦ H₃ σ v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    let B₀ := B (eqv.symm (fun _ ↦ false, τ))
    have hH3_const : ∫ η, H₃ (eqv.symm (η, τ)) v ∂μ_inc =
        ∏ k ∈ Finset.univ.erase j,
          (1 + (p k j : ℂ) *
            (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent B₀ z k k) - 1)) := by
      have hconst (η) : H₃ (eqv.symm (η, τ)) v =
          ∏ k ∈ Finset.univ.erase j,
            (1 + (p k j : ℂ) *
              (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent B₀ z k k) - 1)) := by
        dsimp only [H₃, B₀]; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [hB_indep η τ]
      simp_rw [hconst, integral_const]; simp [μ_inc]
    change (∫ η, H₂ (eqv.symm (η, τ)) v ∂μ_inc) = ∫ η, H₃ (eqv.symm (η, τ)) v ∂μ_inc
    rw [hH3_const]
    let otherV : {e : UpperTriIndex N // IncidentEdge j e} → Fin N := fun e ↦
      if e.1.1.1 = j then e.1.1.2 else e.1.1.1
    let g_inc : {e : UpperTriIndex N // IncidentEdge j e} → Bool → ℂ := fun e b ↦
      if otherV e = j then 1
      else if b then
        Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent B₀ z (otherV e) (otherV e))
      else 1
    have hbij_surj (e : {e : UpperTriIndex N // IncidentEdge j e}) (hej : otherV e ≠ j) :
        (⟨upperTriOfPair (otherV e) j, incident_upperTriOfPair j (otherV e)⟩ :
          {e : UpperTriIndex N // IncidentEdge j e}) = e := by
      apply Subtype.ext; apply Subtype.ext; dsimp only [otherV]
      rcases e.2 with h1 | h2
      · have hle : e.1.1.2 ≤ j := e.1.2.trans h1.le
        have hne_j : e.1.1.2 ≠ j := fun heq ↦ hej (by dsimp [otherV]; simp [h1, heq])
        have hnot_le : ¬ j ≤ e.1.1.2 := fun hge ↦ hne_j (le_antisymm hle hge)
        simp only [h1, ↓reduceIte, upperTriOfPair_def, hnot_le, ↓reduceDIte]
        exact Prod.ext h1.symm rfl
      · have hne_j : e.1.1.1 ≠ j := fun h1 ↦ hej (by dsimp [otherV]; simp [h1, h2])
        have hle : j ≤ e.1.1.1 := h2.symm.le.trans e.1.2
        simp only [hne_j, ↓reduceIte, upperTriOfPair_def, hle, ↓reduceDIte]
        exact Prod.ext rfl h2.symm
    have hbij_mem (k : Fin N) (hk : k ∈ Finset.univ.erase j) :
        (⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ :
          {e : UpperTriIndex N // IncidentEdge j e}) ∈
          Finset.univ.filter (fun e ↦ otherV e ≠ j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hov : otherV ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = k :=
        otherVertex_upperTriOfPair (Finset.mem_erase.mp hk).1
      rw [hov]; exact (Finset.mem_erase.mp hk).1
    have hH2_prod (η) : H₂ (eqv.symm (η, τ)) v = ∏ e, g_inc e (η e) := by
      dsimp only [H₂]; rw [Finset.mul_sum, Complex.exp_sum]
      have hfactor (k : Fin N) (hk : k ∈ Finset.univ.erase j) :
          Complex.exp (Complex.I * (v : ℂ) *
            (matResolvent (B (eqv.symm (η, τ))) z k k * ((A (eqv.symm (η, τ)) j k) ^ 2 : ℝ))) =
          g_inc ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩
            (η ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩) := by
        have hkj := (Finset.mem_erase.mp hk).1
        have hov : otherV ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = k :=
          otherVertex_upperTriOfPair hkj
        rw [hB_indep η τ, hA_inc hkj η τ]
        dsimp only [g_inc, B₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hov ▸ h) hkj), hov]
        by_cases hη : η ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = true
        · simp only [hη, ↓reduceIte]
          have hsq : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by rw [inv_pow, Real.sq_sqrt hlam.le]
          rw [hsq]; congr 1; push_cast; ring
        · simp [hη]
      rw [Finset.prod_congr rfl hfactor]
      have hsub_one : ∀ e : {e : UpperTriIndex N // IncidentEdge j e},
          e ∉ (Finset.univ.filter fun e ↦ otherV e ≠ j) → g_inc e (η e) = 1 := fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at he
        simp [g_inc, he]
      rw [← Finset.prod_subset (Finset.filter_subset (fun e ↦ otherV e ≠ j) Finset.univ)
        (fun e _ he ↦ hsub_one e he)]
      exact Finset.prod_bij (fun k _ ↦ ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩)
        hbij_mem
        (fun k₁ hk₁ k₂ hk₂ heq ↦ upperTriOfPair_inj_of_ne (Finset.mem_erase.mp hk₁).1
          (Finset.mem_erase.mp hk₂).1 (congrArg Subtype.val heq))
        (fun e he ↦ by
          have hej := (Finset.mem_filter.mp he).2
          exact ⟨otherV e, Finset.mem_erase.mpr ⟨hej, Finset.mem_univ _⟩, hbij_surj e hej⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hH2_prod]; dsimp only [μ_inc]
    rw [MeasureTheory.integral_fintype_prod_eq_prod g_inc]
    have hint_sub_one : ∀ e : {e : UpperTriIndex N // IncidentEdge j e},
        e ∉ (Finset.univ.filter fun e ↦ otherV e ≠ j) → ∫ b, g_inc e b ∂(μ_c e.1) = 1 :=
      fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at he
        have hg1 : g_inc e = fun _ ↦ 1 := funext fun b ↦ by simp [g_inc, he]
        rw [hg1, bernoulli_integral_bool]
        push_cast; ring
    rw [← Finset.prod_subset (Finset.filter_subset (fun e ↦ otherV e ≠ j) Finset.univ)
      (fun e _ he ↦ hint_sub_one e he)]
    refine (Finset.prod_bij (fun k _ ↦ ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩)
      hbij_mem
      (fun k₁ hk₁ k₂ hk₂ heq ↦ upperTriOfPair_inj_of_ne (Finset.mem_erase.mp hk₁).1
        (Finset.mem_erase.mp hk₂).1 (congrArg Subtype.val heq))
      (fun e he ↦ by
        have hej := (Finset.mem_filter.mp he).2
        exact ⟨otherV e, Finset.mem_erase.mpr ⟨hej, Finset.mem_univ _⟩, hbij_surj e hej⟩)
      (fun k hk ↦ ?_)).symm
    have hkj := (Finset.mem_erase.mp hk).1
    have hov : otherV ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = k :=
      otherVertex_upperTriOfPair hkj
    have hg_eq : g_inc ⟨upperTriOfPair k j, incident_upperTriOfPair j k⟩ = fun b ↦
        if b then Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent B₀ z k k) else 1 :=
      funext fun b ↦ by
        dsimp only [g_inc]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hov ▸ h) hkj), hov]
    rw [hg_eq, bernoulli_integral_bool]
    have hep : p (upperTriOfPair k j).1.1 (upperTriOfPair k j).1.2 = p k j := by
      rw [upperTriOfPair_def]
      split_ifs
      · rfl
      · exact (hp k j).1.symm
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hep,
      coe_clampUnitInterval_of_mem (hp k j).2.1 (hp k j).2.2]
    push_cast; ring
  -- Step 5: Replace `∏_{k ≠ j} (1 + w_k)` with `exp(∑_{k ≠ j} w_k)` and `B` with `A`
  let H₄ : canonicalBernoulliSpace N → ℝ → ℂ := fun σ v ↦
    Complex.exp (∑ k : Fin N,
      (p k j : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z k k) - 1))
  have hH₄_norm (σ : canonicalBernoulliSpace N) {v : ℝ} (hv : 0 ≤ v) : ‖H₄ σ v‖ ≤ 1 := by
    refine norm_exp_le_one_of_re_nonpos ?_
    rw [Complex.re_sum]; refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (hp k j).2.1 ?_
    rw [Complex.sub_re, Complex.one_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans
      (norm_exp_I_mul_le_one (div_nonneg hv hlam.le) (im_matResolvent_self_pos (hA_symm σ) hz k).le)
  have hH₃_sub_H₄ (σ : canonicalBernoulliSpace N) {v : ℝ} (hv : 0 ≤ v) :
      ‖H₃ σ v - H₄ σ v‖ ≤
        (p j j / (lam * z.im) +
          (2 * (N : ℝ) * p_max ^ 2 / lam + 2 * p_max / lam) / z.im) * v := by
    let wB : Fin N → ℂ := fun k ↦
      (p k j : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) - 1)
    let wA : Fin N → ℂ := fun k ↦
      (p k j : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z k k) - 1)
    have hwB_re (k : Fin N) : (wB k).re ≤ 0 := by
      dsimp only [wB]; rw [Complex.re_ofReal_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (hp k j).2.1 ?_
      rw [Complex.sub_re, Complex.one_re, sub_nonpos]
      exact (Complex.re_le_norm _).trans
        (norm_exp_I_mul_le_one (div_nonneg hv hlam.le)
          (im_matResolvent_self_pos (hB_symm σ) hz k).le)
    have hwA_re (k : Fin N) : (wA k).re ≤ 0 := by
      dsimp only [wA]; rw [Complex.re_ofReal_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (hp k j).2.1 ?_
      rw [Complex.sub_re, Complex.one_re, sub_nonpos]
      exact (Complex.re_le_norm _).trans
        (norm_exp_I_mul_le_one (div_nonneg hv hlam.le)
          (im_matResolvent_self_pos (hA_symm σ) hz k).le)
    have hwB_norm_two (k : Fin N) : ‖wB k‖ ≤ 2 * p_max := by
      dsimp only [wB]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp k j).2.1]
      have h1 : ‖Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) - 1‖ ≤
          2 :=
        ((norm_sub_le _ _).trans (add_le_add
          (norm_exp_I_mul_le_one (div_nonneg hv hlam.le)
            (im_matResolvent_self_pos (hB_symm σ) hz k).le)
          (norm_one.le : ‖(1 : ℂ)‖ ≤ 1))).trans_eq (by norm_num)
      exact (mul_le_mul (hp_le k j) h1 (norm_nonneg _) hp_max).trans_eq (by ring)
    have hwB_norm_lin (k : Fin N) : ‖wB k‖ ≤ p_max * (v / (lam * z.im)) := by
      dsimp only [wB]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp k j).2.1]
      have hre : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k).re ≤ 0 := by
        have hre_eq : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k).re =
            -(v / lam) * (matResolvent (B σ) z k k).im := by simp [Complex.mul_re]
        rw [hre_eq]; nlinarith [div_nonneg hv hlam.le, im_matResolvent_self_pos (hB_symm σ) hz k]
      have h1 : ‖Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) - 1‖ ≤
          v / (lam * z.im) :=
        (norm_exp_sub_one_le_of_re_nonpos hre).trans
          (by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hv hlam.le)]
              exact (mul_le_mul_of_nonneg_left (norm_matResolvent_apply_le (hB_symm σ) hz k k)
                (div_nonneg hv hlam.le)).trans_eq (by ring))
      exact mul_le_mul (hp_le k j) h1 (norm_nonneg _) hp_max
    have h1w_norm (k : Fin N) : ‖1 + wB k‖ ≤ 1 := by
      dsimp only [wB]
      have hp0 := (hp k j).2.1; have hp1 := (hp k j).2.2
      rw [show 1 + (p k j : ℂ) *
          (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) - 1) =
        ((1 - p k j : ℝ) : ℂ) * 1 + (p k j : ℂ) *
          Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (B σ) z k k) by
        push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hp1), Real.norm_of_nonneg hp0]
      nlinarith [norm_exp_I_mul_le_one (div_nonneg hv hlam.le)
        (im_matResolvent_self_pos (hB_symm σ) hz k).le]
    have hprod_sub : ‖H₃ σ v - Complex.exp (∑ k ∈ Finset.univ.erase j, wB k)‖ ≤
        (2 * (N : ℝ) * p_max ^ 2 / (lam * z.im)) * v := by
      rw [Complex.exp_sum]
      refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.univ.erase j)
        (fun k _ ↦ h1w_norm k) (fun k _ ↦ norm_exp_le_one_of_re_nonpos (hwB_re k))).trans ?_
      have hterm (k : Fin N) : ‖(1 + wB k) - Complex.exp (wB k)‖ ≤
          (2 * p_max ^ 2 / (lam * z.im)) * v := by
        rw [norm_sub_rev]
        refine (norm_exp_sub_one_sub_le_sq_of_re_nonpos (hwB_re k)).trans ?_
        rw [sq]
        exact (mul_le_mul (hwB_norm_two k) (hwB_norm_lin k) (norm_nonneg _)
          (mul_nonneg two_pos.le hp_max)).trans_eq (by ring)
      calc ∑ k ∈ Finset.univ.erase j, ‖(1 + wB k) - Complex.exp (wB k)‖
          ≤ ∑ _k ∈ Finset.univ.erase j, ((2 * p_max ^ 2 / (lam * z.im)) * v) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ ≤ ∑ _k : Fin N, ((2 * p_max ^ 2 / (lam * z.im)) * v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ = (2 * (N : ℝ) * p_max ^ 2 / (lam * z.im)) * v := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexp_sub : ‖Complex.exp (∑ k ∈ Finset.univ.erase j, wB k) - H₄ σ v‖ ≤
        (p j j / (lam * z.im) + 2 * p_max / (lam * z.im)) * v := by
      dsimp only [H₄]; change ‖Complex.exp (∑ k ∈ Finset.univ.erase j, wB k) -
        Complex.exp (∑ k : Fin N, wA k)‖ ≤ _
      refine (norm_exp_sub_exp_le_of_re_nonpos
        (by rw [Complex.re_sum]; exact Finset.sum_nonpos fun k _ ↦ hwB_re k)
        (by rw [Complex.re_sum]; exact Finset.sum_nonpos fun k _ ↦ hwA_re k)).trans ?_
      rw [← Finset.add_sum_erase Finset.univ wA (Finset.mem_univ j),
        show (∑ k ∈ Finset.univ.erase j, wB k) - (wA j + ∑ k ∈ Finset.univ.erase j, wA k) =
          -wA j + (∑ k ∈ Finset.univ.erase j, wB k - ∑ k ∈ Finset.univ.erase j, wA k) by ring,
        ← Finset.sum_sub_distrib]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have hwAj : ‖wA j‖ ≤ (p j j / (lam * z.im)) * v := by
        dsimp only [wA]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp j j).2.1]
        have hre : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z j j).re ≤ 0 := by
          have hre_eq : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z j j).re =
              -(v / lam) * (matResolvent (A σ) z j j).im := by simp [Complex.mul_re]
          rw [hre_eq]; nlinarith [div_nonneg hv hlam.le, im_matResolvent_self_pos (hA_symm σ) hz j]
        have h1 : ‖Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z j j) - 1‖ ≤
            v / (lam * z.im) :=
          (norm_exp_sub_one_le_of_re_nonpos hre).trans
            (by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hv hlam.le)]
                exact (mul_le_mul_of_nonneg_left (norm_matResolvent_apply_le (hA_symm σ) hz j j)
                  (div_nonneg hv hlam.le)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left h1 (hp j j).2.1).trans_eq (by ring)
      have hsum_BA : ‖∑ k ∈ Finset.univ.erase j, (wB k - wA k)‖ ≤
          (2 * p_max / (lam * z.im)) * v := by
        refine (norm_sum_le _ _).trans ?_
        have hterm (k : Fin N) : ‖wB k - wA k‖ ≤
            (p_max * (v / lam)) * ‖matResolvent (B σ) z k k - matResolvent (A σ) z k k‖ := by
          dsimp only [wB, wA]; rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hp k j).2.1]
          have hexp_d := norm_exp_I_mul_sub_le (div_nonneg hv hlam.le)
            (im_matResolvent_self_pos (hB_symm σ) hz k)
            (im_matResolvent_self_pos (hA_symm σ) hz k)
          rw [show (((v / lam : ℝ) : ℂ)) * Complex.I = Complex.I * ((v / lam : ℝ) : ℂ) by ring]
            at hexp_d
          exact (mul_le_mul (hp_le k j) hexp_d (norm_nonneg _) hp_max).trans_eq (by ring)
        calc ∑ k ∈ Finset.univ.erase j, ‖wB k - wA k‖
            ≤ ∑ k ∈ Finset.univ.erase j,
                (p_max * (v / lam)) * ‖matResolvent (B σ) z k k - matResolvent (A σ) z k k‖ :=
              Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (p_max * (v / lam)) * ∑ k ∈ Finset.univ.erase j,
                ‖matResolvent (A σ) z k k - matResolvent (B σ) z k k‖ := by
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ norm_sub_rev _ _
          _ ≤ (p_max * (v / lam)) * (2 / z.im) :=
              mul_le_mul_of_nonneg_left (sum_norm_matResolvent_sub_zeroRowCol_le (hA_symm σ) hz j)
                (by positivity)
          _ = (2 * p_max / (lam * z.im)) * v := by
              have hz0 : z.im ≠ 0 := hz.ne'; have hlam0 : lam ≠ 0 := hlam.ne'
              field_simp [hz0, hlam0]
      exact ((add_le_add hwAj hsum_BA).trans_eq (by ring))
    calc ‖H₃ σ v - H₄ σ v‖
        ≤ ‖H₃ σ v - Complex.exp (∑ k ∈ Finset.univ.erase j, wB k)‖ +
          ‖Complex.exp (∑ k ∈ Finset.univ.erase j, wB k) - H₄ σ v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2 * (N : ℝ) * p_max ^ 2 / (lam * z.im)) * v +
          (p j j / (lam * z.im) + 2 * p_max / (lam * z.im)) * v := add_le_add hprod_sub hexp_sub
      _ = (p j j / (lam * z.im) +
          (2 * (N : ℝ) * p_max ^ 2 / lam + 2 * p_max / lam) / z.im) * v := by
          have hz0 : z.im ≠ 0 := hz.ne'; have hlam0 : lam ≠ 0 := hlam.ne'; field_simp [hz0, hlam0]
          ring
  -- Step 6: Combine via `besselTransform_sub_of_bdd` and `norm_besselTransform_le_of_linear`
  let L_all : ℝ := p j j / (lam * z.im) +
    (2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / lam +
      2 * (N : ℝ) * p_max ^ 2 / lam + 2 * p_max / lam) / z.im
  have hL_all : 0 ≤ L_all := by
    dsimp [L_all]
    have hpjj : 0 ≤ p j j := (hp j j).2.1
    positivity
  have hH_diff_lin : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(∫ σ, H₁ σ v ∂μ) - ∫ σ, H₄ σ v ∂μ‖ ≤ L_all * v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 ≤ v := hv.le
    have h23 : ‖(∫ σ, H₂ σ v ∂μ) - ∫ σ, H₄ σ v ∂μ‖ ≤
        (p j j / (lam * z.im) +
          (2 * (N : ℝ) * p_max ^ 2 / lam + 2 * p_max / lam) / z.im) * v := by
      rw [hH₂_eq_H₃ v, ← integral_sub (integrable_of_fintype_discrete μ _)
        (integrable_of_fintype_discrete μ _)]
      refine (norm_integral_le_of_norm_le (integrable_const _)
        (Filter.Eventually.of_forall fun σ ↦ hH₃_sub_H₄ σ hv0)).trans_eq (by simp)
    calc ‖(∫ σ, H₁ σ v ∂μ) - ∫ σ, H₄ σ v ∂μ‖
        ≤ ‖(∫ σ, H₁ σ v ∂μ) - ∫ σ, H₂ σ v ∂μ‖ +
          ‖(∫ σ, H₂ σ v ∂μ) - ∫ σ, H₄ σ v ∂μ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2 * (N : ℝ) * Real.sqrt N * p_max ^ 2 / (lam * z.im)) * v +
          (p j j / (lam * z.im) +
            (2 * (N : ℝ) * p_max ^ 2 / lam + 2 * p_max / lam) / z.im) * v :=
          add_le_add (hstep1 hv0) h23
      _ = L_all * v := by
          dsimp [L_all]; have hz0 : z.im ≠ 0 := hz.ne'; have hlam0 : lam ≠ 0 := hlam.ne'
          field_simp [hz0, hlam0]; ring
  have hbessel_err : ‖besselTransform z (fun v ↦ ∫ σ, H₁ σ v ∂μ) u -
      besselTransform z (fun v ↦ ∫ σ, H₄ σ v ∂μ) u‖ ≤
      ((2 * p j j + 4 * (N : ℝ) * Real.sqrt N * p_max ^ 2 +
        4 * (N : ℝ) * p_max ^ 2 + 4 * p_max) / (lam * z.im ^ 2 * Real.sqrt z.im)) *
        Real.sqrt u := by
    have hm1 : AEStronglyMeasurable (fun v : ℝ ↦ ∫ σ, H₁ σ v ∂μ)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hc : Continuous fun v : ℝ ↦ ∑ σ : canonicalBernoulliSpace N, μ.real {σ} • H₁ σ v := by
        refine continuous_finset_sum_local Finset.univ fun σ _ ↦ ?_
        dsimp only [H₁]; fun_prop
      exact hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun v ↦
        (integral_fintype (integrable_of_fintype_discrete μ fun σ ↦ H₁ σ v)).symm)
    have hm4 : AEStronglyMeasurable (fun v : ℝ ↦ ∫ σ, H₄ σ v ∂μ)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hc : Continuous fun v : ℝ ↦ ∑ σ : canonicalBernoulliSpace N, μ.real {σ} • H₄ σ v := by
        refine continuous_finset_sum_local Finset.univ fun σ _ ↦ ?_
        dsimp only [H₄]; fun_prop
      exact hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun v ↦
        (integral_fintype (integrable_of_fintype_discrete μ fun σ ↦ H₄ σ v)).symm)
    have hb1 : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖∫ σ, H₁ σ v ∂μ‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ hH₁_norm σ hv.le)).trans_eq (by simp)
    have hb4 : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖∫ σ, H₄ σ v ∂μ‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ hH₄_norm σ hv.le)).trans_eq (by simp)
    rw [besselTransform_sub_of_bdd hz hm1 hm4 hb1 hb4 u]
    refine (norm_besselTransform_le_of_linear hz hL_all hH_diff_lin u).trans_eq ?_
    dsimp [L_all]; have hz0 : z.im ≠ 0 := hz.ne'; have hlam0 : lam ≠ 0 := hlam.ne'
    have hsqz : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    field_simp [hz0, hlam0, hsqz]; ring
  have htot : (∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) ∂μ) -
      (1 - besselTransform z (fun v ↦ ∫ σ, H₄ σ v ∂μ) u) =
      ((∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A σ) z j j) ∂μ) -
        ∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A₀ σ) z j j) ∂μ) -
      (besselTransform z (fun v ↦ ∫ σ, H₁ σ v ∂μ) u -
        besselTransform z (fun v ↦ ∫ σ, H₄ σ v ∂μ) u) := by
    rw [hbessel_A₀]; ring
  rw [htot]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (2 * p j j / Real.sqrt z.im) * Real.sqrt u + _ := add_le_add hstep0 hbessel_err
    _ = _ := by ring


end Papers.arxiv_2312_02805

end
