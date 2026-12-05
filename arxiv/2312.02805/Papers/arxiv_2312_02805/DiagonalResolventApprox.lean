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


public import Papers.arxiv_2312_02805.DiagonalResolventStep

/-!
# Proposition 4.5 Rate Bounds and Averaged Recursion Corollaries

Ensemble-level Proposition 4.5 diagonal resolvent Bessel–Khorunzhy expansion under exact scaling
`ε_N = λ / N` and general `IsSparseScaling`, together with the averaged recursions `Eq. (4.17)` and
`Eq. (4.31)` (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».prop_analyticStep1_exact_rate`: Proposition 4.5
  (`\label{pap1-analyticstep1}`, `\label{pap1-expBesselinterpolated}`) under exact scaling
  `ε_N = λ / N`, with `O(√u / √N)` error.
* `Papers.«arxiv-2312.02805».prop_analyticStep1_sparse`: Proposition 4.5 under general
  `IsSparseScaling ε lam`, with explicit `O(√u * ((N + 1)^{-1/2} + |(N + 1) ε_{N+1} - λ|))`
  remainder.
* `Papers.«arxiv-2312.02805».expected_weightedResolventFunctional_approx`: averaged kernel-weighted
  recursion corollary (`Eq. (4.17)`, `\label{pap1-initialrecursion}`).
* `Papers.«arxiv-2312.02805».expected_resolventFunctionalG_approx`: averaged diagonal resolvent
  functional corollary (`Eq. (4.31)`, `\label{pap1-eq:G_N}`).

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


/-! ### Section 3: Proposition 4.5 for exact `λ / N` and general sparse scalings -/

private abbrev diagBesselGap {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (M : Ω → Matrix (Fin N) (Fin N) ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (lam : ℝ) (z : ℂ) (j : Fin N) (u : ℝ) : ℂ :=
  let A := fun ω : Ω ↦ sparseScaledAdj lam (M ω)
  (∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) -
    (1 - (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
      besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u)

private lemma sparse_exp_matResolvent_bound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {f : ℝ → ℝ → ℝ} {ε_N lam C_f : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε_N) (hf : IsIERKernel f) (hCf : 0 < C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsSymmetricBernoulliMatrix P M (fun a b ↦ ierEdgeProb ε_N f (w N) a.val b.val))
    (hsmall : ε_N * C_f ≤ 1 ∧ (lam / (N : ℝ)) * C_f ≤ 1)
    {z : ℂ} (hz : 0 < z.im) (j : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    ‖diagBesselGap P M f w lam z j u‖ ≤
      (2 * ierEdgeProb ε_N f (w N) j.val j.val / Real.sqrt z.im +
        (2 * ierEdgeProb ε_N f (w N) j.val j.val +
          4 * (N : ℝ) * Real.sqrt N * (ε_N * C_f) ^ 2 +
          4 * (N : ℝ) * (ε_N * C_f) ^ 2 + 4 * (ε_N * C_f)) /
          (lam * z.im ^ 2 * Real.sqrt z.im) +
        (2 * C_f / (lam * z.im ^ 2 * Real.sqrt z.im)) * |(N : ℝ) * ε_N - lam|) *
        Real.sqrt u := by
  dsimp only [diagBesselGap]
  set A := fun ω : Ω ↦ sparseScaledAdj lam (M ω)
  have hP : IsProbabilityMeasure P := (isSymmetricBernoulliMatrix_def P M _ ▸ hM).1
  let p : Fin N → Fin N → ℝ := fun a b ↦ ierEdgeProb ε_N f (w N) a.val b.val
  have hp : ∀ a b, p a b = p b a ∧ 0 ≤ p a b ∧ p a b ≤ 1 := fun a b ↦
    ⟨by simp [p, ierEdgeProb_def, hf.symm (hw a) (hw b)],
      (ierEdgeProb_mem_Icc _ _ _ _ _).1, (ierEdgeProb_mem_Icc _ _ _ _ _).2⟩
  have hp_le (a b : Fin N) : p a b ≤ ε_N * C_f :=
    (ierEdgeProb_le_mul hε hf (hw a) (hw b)).trans
      (mul_le_mul_of_nonneg_left (hf_bdd (hw a) (hw b)) hε)
  let μ := canonicalBernoulliMeasure p
  let A_can :=
    fun σ : canonicalBernoulliSpace N ↦ sparseScaledAdj lam (canonicalBernoulliMatrix N σ)
  have hA_can_symm (σ) : (A_can σ).IsSymm := by
    ext a b; simp [A_can, sparseScaledAdj_def,
      ((isSymmetricBernoulliMatrix_canonical hp).isSymm σ).apply a b]
  have htransfer1 : ∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P =
      ∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A_can σ) z j j) ∂μ :=
    integral_eq_canonicalBernoulli hM fun B ↦
      Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam B.1) z j j)
  have htransfer2 (v : ℝ) :
      (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
        (∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) =
      ∫ σ, Complex.exp (-(lam : ℂ) * empiricalDegree f w N j +
        (lam : ℂ) * weightedResolventFunctional f w (A_can σ) z (w N j) (v / lam)) ∂μ := by
    rw [← integral_const_mul, integral_eq_canonicalBernoulli hM fun B ↦
      (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
        Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (w N j) (v / lam))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [A_can]
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  let H_p : ℝ → ℂ := fun v ↦ ∫ σ, Complex.exp (∑ k : Fin N,
    (p k j : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) -
      1)) ∂μ
  let H_lam : ℝ → ℂ := fun v ↦ ∫ σ, Complex.exp (-(lam : ℂ) * empiricalDegree f w N j +
    (lam : ℂ) * weightedResolventFunctional f w (A_can σ) z (w N j) (v / lam)) ∂μ
  have hH_lam_eq : (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
      besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u =
      besselTransform z H_lam u := by
    rw [besselTransform_def, besselTransform_def, ← mul_assoc, mul_comm _ (Real.sqrt u : ℂ),
      mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hv := htransfer2 v
    change ((Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
        (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) *
          ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P)) =
      (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H_lam v)
    calc _ = (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z)) *
          ((Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
            ∫ ω, Complex.exp ((lam : ℂ) *
              weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) := by ring
      _ = _ := by rw [hv]
  rw [htransfer1, hH_lam_eq]
  have hcore :=
    canonical_expected_exp_matResolvent_approx hlam hp (mul_nonneg hε hCf.le) hp_le hz j hu
  have hdiff_H : ‖besselTransform z H_p u - besselTransform z H_lam u‖ ≤
      ((2 * C_f / (lam * z.im ^ 2 * Real.sqrt z.im)) * |(N : ℝ) * ε_N - lam|) * Real.sqrt u := by
    have hm_p : AEStronglyMeasurable H_p (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hc : Continuous fun v : ℝ ↦ ∑ σ : canonicalBernoulliSpace N, μ.real {σ} •
          Complex.exp (∑ k : Fin N, (p k j : ℂ) *
            (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) *
              matResolvent (A_can σ) z k k) - 1)) :=
        continuous_finset_sum_local Finset.univ fun σ _ ↦ by fun_prop
      exact hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun v ↦
        (integral_fintype (integrable_of_fintype_discrete μ _)).symm)
    have hm_lam : AEStronglyMeasurable H_lam (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hc : Continuous fun v : ℝ ↦ ∑ σ : canonicalBernoulliSpace N, μ.real {σ} •
          Complex.exp (-(lam : ℂ) * empiricalDegree f w N j +
            (lam : ℂ) * weightedResolventFunctional f w (A_can σ) z (w N j) (v / lam)) :=
        continuous_finset_sum_local Finset.univ fun σ _ ↦ by
          simp only [weightedResolventFunctional_apply]
          fun_prop
      exact hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun v ↦
        (integral_fintype (integrable_of_fintype_discrete μ _)).symm)
    have hb_p : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H_p v‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ norm_exp_le_one_of_re_nonpos (by
            rw [Complex.re_sum]; refine Finset.sum_nonpos fun k _ ↦ ?_
            rw [Complex.re_ofReal_mul]
            refine mul_nonpos_of_nonneg_of_nonpos (hp k j).2.1 ?_
            rw [Complex.sub_re, Complex.one_re, sub_nonpos]
            exact (Complex.re_le_norm _).trans (norm_exp_I_mul_le_one
              (div_nonneg hv.le hlam.le)
              (im_matResolvent_self_pos (hA_can_symm σ) hz k).le)))).trans_eq (by simp)
    have hb_lam : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H_lam v‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ by
            simpa [empiricalDegree_apply] using norm_exp_neg_lam_degree_add_weighted_le_one
              hf hw (hA_can_symm σ) hz hlam (hw j) (div_nonneg hv.le hlam.le))).trans_eq (by simp)
    have hlin : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖H_p v - H_lam v‖ ≤ ((C_f / (lam * z.im)) * |(N : ℝ) * ε_N - lam|) * v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 ≤ v := hv.le
      dsimp only [H_p, H_lam]
      rw [← integral_sub (integrable_of_fintype_discrete μ _) (integrable_of_fintype_discrete μ _)]
      refine (norm_integral_le_of_norm_le
        (integrable_const (((C_f / (lam * z.im)) * |(N : ℝ) * ε_N - lam|) * v))
        (Filter.Eventually.of_forall fun σ ↦ ?_)).trans_eq (by simp)
      have hre_p : (∑ k : Fin N, (p k j : ℂ) *
          (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) - 1)).re ≤
          0 := by
        rw [Complex.re_sum]; refine Finset.sum_nonpos fun k _ ↦ ?_
        rw [Complex.re_ofReal_mul]
        refine mul_nonpos_of_nonneg_of_nonpos (hp k j).2.1 ?_
        rw [Complex.sub_re, Complex.one_re, sub_nonpos]
        exact (Complex.re_le_norm _).trans (norm_exp_I_mul_le_one
          (div_nonneg hv0 hlam.le) (im_matResolvent_self_pos (hA_can_symm σ) hz k).le)
      have hre_lam : (-(lam : ℂ) * empiricalDegree f w N j +
          (lam : ℂ) * weightedResolventFunctional f w (A_can σ) z (w N j) (v / lam)).re ≤ 0 := by
        have := norm_exp_neg_lam_degree_add_weighted_le_one hf hw (hA_can_symm σ) hz hlam
          (hw j) (div_nonneg hv0 hlam.le)
        rw [empiricalDegree_apply]
        rw [Complex.norm_exp, Real.exp_le_one_iff] at this; push_cast at this ⊢; exact this
      refine (norm_exp_sub_exp_le_of_re_nonpos hre_p hre_lam).trans ?_
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have harg_eq : (∑ k : Fin N, (p k j : ℂ) *
            (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) - 1)) -
          (-(lam : ℂ) * empiricalDegree f w N j +
            (lam : ℂ) * weightedResolventFunctional f w (A_can σ) z (w N j) (v / lam)) =
          ∑ k : Fin N, ((p k j - (lam / (N : ℝ)) * f (w N j) (w N k) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) - 1) := by
        rw [empiricalDegree_apply, weightedResolventFunctional_apply]
        push_cast; simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        field_simp [hN_c]; ring
      rw [harg_eq]
      have hdiff_pk (k : Fin N) : |p k j - (lam / (N : ℝ)) * f (w N j) (w N k)| ≤
          |(N : ℝ) * ε_N - lam| * ((N : ℝ))⁻¹ * f (w N j) (w N k) := by
        have hpk_eq : p k j = ε_N * f (w N j) (w N k) := by
          have hs : p k j = ierEdgeProb ε_N f (w N) j.val k.val := by
            simp [p, ierEdgeProb_def, hf.symm (hw k) (hw j)]
          rw [hs]; exact ierEdgeProb_eq_mul_of_le_one
            (mul_nonneg hε (hf.nonneg (hw j) (hw k)))
            ((mul_le_mul_of_nonneg_left (hf_bdd (hw j) (hw k)) hε).trans hsmall.1)
        have hfac : p k j - (lam / (N : ℝ)) * f (w N j) (w N k) =
            ((N : ℝ) * ε_N - lam) * (((N : ℝ))⁻¹ * f (w N j) (w N k)) := by
          rw [hpk_eq]; field_simp [hN_ne]
        rw [hfac, abs_mul, abs_of_nonneg
          (mul_nonneg (inv_nonneg.mpr hN_pos.le) (hf.nonneg (hw j) (hw k)))]
        ring_nf; exact le_rfl
      have hterm_le (k : Fin N) :
          ‖((p k j - (lam / (N : ℝ)) * f (w N j) (w N k) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) - 1)‖ ≤
          (|(N : ℝ) * ε_N - lam| * ((N : ℝ))⁻¹ * f (w N j) (w N k)) * (v / (lam * z.im)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hre : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k).re ≤ 0 := by
          have hre_eq : (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k).re =
              -(v / lam) * (matResolvent (A_can σ) z k k).im := by simp [Complex.mul_re]
          rw [hre_eq]
          nlinarith [div_nonneg hv0 hlam.le, im_matResolvent_self_pos (hA_can_symm σ) hz k]
        have h1 : ‖Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A_can σ) z k k) -
            1‖ ≤ v / (lam * z.im) :=
          (norm_exp_sub_one_le_of_re_nonpos hre).trans
            (by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hv0 hlam.le)]
                exact (mul_le_mul_of_nonneg_left
                  (norm_matResolvent_apply_le (hA_can_symm σ) hz k k)
                  (div_nonneg hv0 hlam.le)).trans_eq (by ring))
        exact mul_le_mul (hdiff_pk k) h1 (norm_nonneg _)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hN_pos.le))
            (hf.nonneg (hw j) (hw k)))
      calc ‖∑ k : Fin N, _‖ ≤ ∑ k : Fin N, _ := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hterm_le k)
        _ = |(N : ℝ) * ε_N - lam| * (v / (lam * z.im)) *
            (((N : ℝ))⁻¹ * ∑ k : Fin N, f (w N j) (w N k)) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ |(N : ℝ) * ε_N - lam| * (v / (lam * z.im)) * C_f := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hf_bdd (hw j) (hw k))
              (inv_nonneg.mpr hN_pos.le)).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp)
        _ = ((C_f / (lam * z.im)) * |(N : ℝ) * ε_N - lam|) * v := by ring
    rw [besselTransform_sub_of_bdd hz hm_p hm_lam hb_p hb_lam u]
    refine (norm_besselTransform_le_of_linear hz (by positivity) hlin u).trans_eq ?_
    have hz0 : z.im ≠ 0 := hz.ne'; have hlam0 : lam ≠ 0 := hlam.ne'
    have hsqz : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    field_simp [hz0, hlam0, hsqz]
  calc ‖(∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A_can σ) z j j) ∂μ) -
        (1 - besselTransform z H_lam u)‖
      ≤ ‖(∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A_can σ) z j j) ∂μ) -
          (1 - besselTransform z H_p u)‖ +
        ‖(1 - besselTransform z H_p u) - (1 - besselTransform z H_lam u)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(∫ σ, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A_can σ) z j j) ∂μ) -
          (1 - besselTransform z H_p u)‖ +
        ‖besselTransform z H_p u - besselTransform z H_lam u‖ := by
          rw [sub_sub_sub_cancel_left]; congr 1; exact norm_sub_rev _ _
    _ ≤ _ := add_le_add hcore hdiff_H
    _ = _ := by ring

private lemma sparse_exp_matResolvent_triv {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    {f : ℝ → ℝ → ℝ} (hM : IsSymmetricBernoulliMatrix P M p) {lam : ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i) {z : ℂ} (hz : 0 < z.im)
    (hlam : 0 < lam) (j : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    ‖diagBesselGap P M f w lam z j u‖ ≤ (5 / Real.sqrt z.im) * Real.sqrt u := by
  dsimp only [diagBesselGap]
  set A := fun ω : Ω ↦ sparseScaledAdj lam (M ω)
  have hP : IsProbabilityMeasure P := (isSymmetricBernoulliMatrix_def P M _ ▸ hM).1
  have hA_symm (ω : Ω) : (A ω).IsSymm := by
    ext a b; simp [A, sparseScaledAdj_def, (hM.isSymm ω).apply a b]
  have h1 : ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) - 1‖ ≤
      (2 / Real.sqrt z.im) * Real.sqrt u := by
    have h1eq : (1 : ℂ) = ∫ _ω : Ω, (1 : ℂ) ∂P := by simp
    rw [h1eq, ← integral_sub
      (integrable_of_symmBernoulli hM fun B ↦
        Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam B.1) z j j))
      (integrable_const (1 : ℂ))]
    exact (norm_integral_le_of_norm_le (integrable_const _)
      (Filter.Eventually.of_forall fun ω ↦
        norm_exp_I_mul_matResolvent_sub_one_le_sqrt (hA_symm ω) hz j hu)).trans_eq (by simp)
  have h2 : ‖(Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
      besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u‖ ≤
      (3 / Real.sqrt z.im) * Real.sqrt u := by
    have heq : (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
        besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u =
        besselTransform z (fun v ↦ ∫ ω, Complex.exp (-(lam : ℂ) * empiricalDegree f w N j +
          (lam : ℂ) * weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u := by
      rw [besselTransform_def, besselTransform_def, ← mul_assoc, mul_comm _ (Real.sqrt u : ℂ),
        mul_assoc, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      have hv : (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
          ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P =
          ∫ ω, Complex.exp (-(lam : ℂ) * empiricalDegree f w N j +
            (lam : ℂ) * weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
            (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * z) *
              ∫ ω, Complex.exp ((lam : ℂ) *
                weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P))
          = (((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * z)) *
              ((Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
                ∫ ω, Complex.exp ((lam : ℂ) *
                  weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) := by ring
        _ = _ := by rw [hv]
    rw [heq]
    refine (norm_besselTransform_le_sqrt hz zero_le_one
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_) u).trans_eq (by ring)
    refine (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    simpa [empiricalDegree_apply] using norm_exp_neg_lam_degree_add_weighted_le_one hf hw
      (hA_symm ω) hz hlam (hw j) (div_nonneg hv.le hlam.le)
  calc ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) -
        (1 - (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u)‖
      ≤ ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) - 1‖ +
        ‖(Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u‖ := by
          rw [show (∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) -
              (1 - (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
                besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
                  weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u) =
              ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) - 1) +
                (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
                  besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
                    weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u by ring]
          exact norm_add_le _ _
    _ ≤ (2 / Real.sqrt z.im) * Real.sqrt u + (3 / Real.sqrt z.im) * Real.sqrt u :=
          add_le_add h1 h2
    _ = (5 / Real.sqrt z.im) * Real.sqrt u := by ring

/-- **Proposition 4.5 (Exact `ε_N = λ / N` rate)**: diagonal resolvent Bessel–Khorunzhy expansion
for `ε_N = lam / N` with explicit `O(√u / √N)` error bound. -/
theorem prop_analyticStep1_exact_rate {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {f : ℝ → ℝ → ℝ} {lam C_f : ℝ}
    (hlam : 0 < lam) (hf : IsIERKernel f) (hCf : 0 < C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsSymmetricBernoulliMatrix P M
      (fun a b ↦ ierEdgeProb (lam / (N : ℝ)) f (w N) a.val b.val))
    {z : ℂ} (hz : 0 < z.im) (j : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    let A := fun ω : Ω ↦ sparseScaledAdj lam (M ω)
    ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂P) -
      (1 - (Real.exp (-lam * empiricalDegree f w N j) : ℂ) *
        besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w (A ω) z (w N j) (v / lam)) ∂P) u)‖ ≤
      (5 * lam * C_f / Real.sqrt z.im +
        (8 * lam * C_f ^ 2 + 6 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) *
        (Real.sqrt u / Real.sqrt (N : ℝ)) := by
  intro A
  have hP : IsProbabilityMeasure P := (isSymmetricBernoulliMatrix_def P M _ ▸ hM).1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsqz : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr hz
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hN_le_sqrt : ((N : ℝ))⁻¹ ≤ (Real.sqrt (N : ℝ))⁻¹ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos N)
    nth_rw 1 [show (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) from
      (Real.mul_self_sqrt hN_pos.le).symm]
    rw [mul_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hsqN.le) (inv_le_one_of_one_le₀ h1)
  by_cases hsmall : (lam / (N : ℝ)) * C_f ≤ 1
  · have hb := sparse_exp_matResolvent_bound hlam (div_nonneg hlam.le hN_pos.le) hf hCf hf_bdd hw hM
      ⟨hsmall, hsmall⟩ hz j hu
    have hdiag : ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val ≤ lam * C_f / (N : ℝ) :=
      ((ierEdgeProb_le_mul (div_nonneg hlam.le hN_pos.le) hf (hw j) (hw j)).trans
        (mul_le_mul_of_nonneg_left (hf_bdd (hw j) (hw j)) (div_nonneg hlam.le hN_pos.le))).trans_eq
        (by ring)
    have hcancel : (N : ℝ) * (lam / (N : ℝ)) - lam = 0 := by field_simp [hN_ne]; ring
    refine hb.trans ?_
    rw [hcancel, abs_zero, mul_zero, add_zero]
    have hterm1 : 2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val / Real.sqrt z.im ≤
        (5 * lam * C_f / Real.sqrt z.im) / Real.sqrt (N : ℝ) := by
      calc 2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val / Real.sqrt z.im
          ≤ 2 * (lam * C_f / (N : ℝ)) / Real.sqrt z.im := by gcongr
        _ = (2 * lam * C_f / Real.sqrt z.im) * ((N : ℝ))⁻¹ := by ring
        _ ≤ (2 * lam * C_f / Real.sqrt z.im) * (Real.sqrt (N : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hN_le_sqrt (by positivity)
        _ = (2 * lam * C_f / Real.sqrt z.im) / Real.sqrt (N : ℝ) := by ring
        _ ≤ (5 * lam * C_f / Real.sqrt z.im) / Real.sqrt (N : ℝ) := by gcongr; norm_num
    have hterm2 : 2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val /
        (lam * z.im ^ 2 * Real.sqrt z.im) ≤
        (2 * C_f / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) := by
      calc 2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val /
            (lam * z.im ^ 2 * Real.sqrt z.im)
          ≤ 2 * (lam * C_f / (N : ℝ)) / (lam * z.im ^ 2 * Real.sqrt z.im) := by gcongr
        _ = (2 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * ((N : ℝ))⁻¹ := by
            field_simp [hlam.ne', hz.ne', hsqz.ne', hN_ne]
        _ ≤ (2 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt (N : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hN_le_sqrt (by positivity)
        _ = (2 * C_f / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) := by ring
    have hterm3 : (4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 +
        4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 +
        4 * ((lam / (N : ℝ)) * C_f)) / (lam * z.im ^ 2 * Real.sqrt z.im) ≤
        ((8 * lam * C_f ^ 2 + 4 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) := by
      have hnum1 : 4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 / lam =
          (4 * lam * C_f ^ 2) / Real.sqrt (N : ℝ) := by
        have hNsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          (Real.mul_self_sqrt hN_pos.le).symm
        calc 4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 / lam
            = 4 * lam * C_f ^ 2 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by
              field_simp [hlam.ne', hN_ne]
          _ = 4 * lam * C_f ^ 2 *
                (Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) := by
              rw [← hNsq]
          _ = (4 * lam * C_f ^ 2) / Real.sqrt (N : ℝ) := by field_simp [hsqN.ne']
      have hnum2 : 4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 / lam ≤
          (4 * lam * C_f ^ 2) / Real.sqrt (N : ℝ) := by
        have heq : 4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 / lam =
            (4 * lam * C_f ^ 2) * ((N : ℝ))⁻¹ := by field_simp [hlam.ne', hN_ne]
        rw [heq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hN_le_sqrt (by positivity)
      have hnum3 : 4 * ((lam / (N : ℝ)) * C_f) / lam ≤ (4 * C_f) / Real.sqrt (N : ℝ) := by
        have heq : 4 * ((lam / (N : ℝ)) * C_f) / lam = (4 * C_f) * ((N : ℝ))⁻¹ := by
          field_simp [hlam.ne', hN_ne]
        rw [heq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hN_le_sqrt (by positivity)
      have hsum_num : 4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 / lam +
          4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 / lam +
          4 * ((lam / (N : ℝ)) * C_f) / lam ≤
          (8 * lam * C_f ^ 2 + 4 * C_f) / Real.sqrt (N : ℝ) := by
        calc _ ≤ (4 * lam * C_f ^ 2) / Real.sqrt (N : ℝ) +
              (4 * lam * C_f ^ 2) / Real.sqrt (N : ℝ) + (4 * C_f) / Real.sqrt (N : ℝ) := by
              linarith
          _ = _ := by ring
      rw [show (4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 +
          4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 + 4 * ((lam / (N : ℝ)) * C_f)) /
            (lam * z.im ^ 2 * Real.sqrt z.im) =
          (4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 / lam +
            4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 / lam +
            4 * ((lam / (N : ℝ)) * C_f) / lam) / (z.im ^ 2 * Real.sqrt z.im) by ring]
      exact (div_le_div_of_nonneg_right hsum_num (by positivity)).trans_eq (by ring)
    have hcoeff : 2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val / Real.sqrt z.im +
        (2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val +
          4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 +
          4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 +
          4 * ((lam / (N : ℝ)) * C_f)) / (lam * z.im ^ 2 * Real.sqrt z.im) ≤
        (5 * lam * C_f / Real.sqrt z.im +
          (8 * lam * C_f ^ 2 + 6 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) := by
      rw [show (2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val +
          4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 +
          4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 + 4 * ((lam / (N : ℝ)) * C_f)) /
            (lam * z.im ^ 2 * Real.sqrt z.im) =
          2 * ierEdgeProb (lam / (N : ℝ)) f (w N) j.val j.val / (lam * z.im ^ 2 * Real.sqrt z.im) +
            (4 * (N : ℝ) * Real.sqrt N * ((lam / (N : ℝ)) * C_f) ^ 2 +
              4 * (N : ℝ) * ((lam / (N : ℝ)) * C_f) ^ 2 + 4 * ((lam / (N : ℝ)) * C_f)) /
              (lam * z.im ^ 2 * Real.sqrt z.im) by ring,
        show (5 * lam * C_f / Real.sqrt z.im +
          (8 * lam * C_f ^ 2 + 6 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) =
          (5 * lam * C_f / Real.sqrt z.im) / Real.sqrt (N : ℝ) +
            ((2 * C_f / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ) +
              ((8 * lam * C_f ^ 2 + 4 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) / Real.sqrt (N : ℝ)) by
          ring]
      exact add_le_add hterm1 (add_le_add hterm2 hterm3)
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg u)).trans_eq (by ring)
  · push Not at hsmall
    have hsqrtN_le : Real.sqrt (N : ℝ) ≤ lam * C_f := by
      have hN_lt : (N : ℝ) < lam * C_f := by
        rw [div_mul_eq_mul_div, one_lt_div hN_pos] at hsmall; exact hsmall
      have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos N)
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            le_mul_of_one_le_right hsqN.le h1
        _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        _ ≤ lam * C_f := hN_lt.le
    refine (sparse_exp_matResolvent_triv hM hf hw hz hlam j hu).trans ?_
    have h1 : (5 / Real.sqrt z.im) * Real.sqrt u ≤
        (5 * lam * C_f / Real.sqrt z.im) * (Real.sqrt u / Real.sqrt (N : ℝ)) := by
      rw [show (5 * lam * C_f / Real.sqrt z.im) * (Real.sqrt u / Real.sqrt (N : ℝ)) =
        ((5 / Real.sqrt z.im) * Real.sqrt u) * (lam * C_f / Real.sqrt (N : ℝ)) by ring]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hsqN).mpr hsqrtN_le)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ (8 * lam * C_f ^ 2 + 6 * C_f) / (z.im ^ 2 * Real.sqrt z.im) := by positivity
    linarith

/-- **Proposition 4.5 (General sparse scaling `N * ε_N → λ`)**: uniform-in-`(j, u)` diagonal
resolvent expansion with explicit `O(√u * ((N + 1)^{-1/2} + |(N + 1) * ε_{N+1} - lam|))` error. -/
theorem prop_analyticStep1_sparse {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) (hf : IsIERKernel f)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (j : Fin (N + 1)) {u : ℝ}, 0 ≤ u →
      let A := fun ω : Ω (N + 1) ↦ sparseScaledAdj lam (M (N + 1) ω)
      ‖(∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂(P (N + 1))) -
        (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1))) u)‖ ≤
        C * Real.sqrt u *
          ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) := by
  rw [isSparseScaling_def] at hε
  obtain ⟨hlam, hε_nn, hε_lim⟩ := hε
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.exists_pos_bound
  have hsqz : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr hz
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hε_lim.eventually (Metric.ball_mem_nhds lam hlam))
  let C_main : ℝ := 4 * lam * C_f / Real.sqrt z.im +
    (32 * lam * C_f ^ 2 + 12 * C_f + 2 * C_f / lam) / (z.im ^ 2 * Real.sqrt z.im) + 1
  let K₀ : ℝ := max (2 * lam * C_f) (lam * C_f)
  let C : ℝ := C_main + (5 / Real.sqrt z.im) * Real.sqrt (max 1 (max (N₀ : ℝ) K₀))
  refine ⟨C, by positivity, fun N j {u} hu ↦ ?_⟩
  intro A
  have hP : IsProbabilityMeasure (P (N + 1)) :=
    (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hM.symmBernoulli (N + 1)).1
  set nR : ℝ := ((N + 1 : ℕ) : ℝ)
  have hn_pos : 0 < nR := by positivity
  have hn_ne : nR ≠ 0 := hn_pos.ne'
  have hsqn : 0 < Real.sqrt nR := Real.sqrt_pos.mpr hn_pos
  have hn_le_sqrt : nR⁻¹ ≤ (Real.sqrt nR)⁻¹ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt nR :=
      Real.one_le_sqrt.mpr (by dsimp [nR]; exact_mod_cast Nat.succ_pos N)
    nth_rw 1 [show nR = Real.sqrt nR * Real.sqrt nR from (Real.mul_self_sqrt hn_pos.le).symm]
    rw [mul_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hsqn.le) (inv_le_one_of_one_le₀ h1)
  by_cases hbig : N₀ ≤ N + 1 ∧ K₀ ≤ nR
  · have hball := hN₀ (N + 1) hbig.1
    rw [Real.dist_eq, abs_lt] at hball
    have hne_le : nR * ε (N + 1) ≤ 2 * lam := by dsimp [nR]; linarith
    have heps_le : ε (N + 1) ≤ 2 * lam / nR := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hsmall1 : ε (N + 1) * C_f ≤ 1 := by
      calc ε (N + 1) * C_f ≤ (2 * lam / nR) * C_f := mul_le_mul_of_nonneg_right heps_le hCf.le
        _ = (2 * lam * C_f) / nR := by ring
        _ ≤ 1 := (div_le_one hn_pos).mpr ((le_max_left _ _).trans hbig.2)
    have hsmall2 : (lam / nR) * C_f ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hn_pos]; exact (le_max_right _ _).trans hbig.2
    have hb := sparse_exp_matResolvent_bound hlam (hε_nn (N + 1)) hf hCf hf_bdd (hw (N + 1))
      (hM.symmBernoulli (N + 1)) ⟨hsmall1, hsmall2⟩ hz j hu
    have hdiag : ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val ≤ 2 * lam * C_f / nR :=
      ((ierEdgeProb_le_mul (hε_nn (N + 1)) hf (hw (N + 1) j) (hw (N + 1) j)).trans
        (mul_le_mul heps_le (hf_bdd (hw (N + 1) j) (hw (N + 1) j))
          (hf.nonneg (hw (N + 1) j) (hw (N + 1) j)) (by positivity))).trans_eq (by ring)
    have hcoeff1 : 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val / Real.sqrt z.im +
        (2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val +
          4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
          4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
          (lam * z.im ^ 2 * Real.sqrt z.im) ≤ C_main * nR⁻¹.sqrt := by
      rw [Real.sqrt_inv]
      have hec_nn : 0 ≤ ε (N + 1) * C_f := mul_nonneg (hε_nn (N + 1)) hCf.le
      have h1 : 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val / Real.sqrt z.im ≤
          (4 * lam * C_f / Real.sqrt z.im) * (Real.sqrt nR)⁻¹ := by
        calc 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val / Real.sqrt z.im
            ≤ 2 * (2 * lam * C_f / nR) / Real.sqrt z.im := by gcongr
          _ = (4 * lam * C_f / Real.sqrt z.im) * nR⁻¹ := by ring
          _ ≤ (4 * lam * C_f / Real.sqrt z.im) * (Real.sqrt nR)⁻¹ :=
              mul_le_mul_of_nonneg_left hn_le_sqrt (by positivity)
      have h2 : 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val /
          (lam * z.im ^ 2 * Real.sqrt z.im) ≤
          (4 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ := by
        calc 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val /
              (lam * z.im ^ 2 * Real.sqrt z.im)
            ≤ 2 * (2 * lam * C_f / nR) / (lam * z.im ^ 2 * Real.sqrt z.im) := by gcongr
          _ = (4 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * nR⁻¹ := by
              field_simp [hlam.ne', hz.ne', hsqz.ne', hn_ne]; ring
          _ ≤ (4 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ :=
              mul_le_mul_of_nonneg_left hn_le_sqrt (by positivity)
      have hec : ε (N + 1) * C_f ≤ 2 * lam * C_f / nR :=
        (mul_le_mul_of_nonneg_right heps_le hCf.le).trans_eq (by ring)
      have h3a : 4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 / lam ≤
          (16 * lam * C_f ^ 2) * (Real.sqrt nR)⁻¹ := by
        have hnsq : nR = Real.sqrt nR * Real.sqrt nR := (Real.mul_self_sqrt hn_pos.le).symm
        calc 4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 / lam
            ≤ 4 * nR * Real.sqrt nR * (2 * lam * C_f / nR) ^ 2 / lam := by gcongr
          _ = (16 * lam * C_f ^ 2) * (Real.sqrt nR / nR) := by field_simp [hlam.ne', hn_ne]; ring
          _ = (16 * lam * C_f ^ 2) * (Real.sqrt nR / (Real.sqrt nR * Real.sqrt nR)) := by
              rw [← hnsq]
          _ = (16 * lam * C_f ^ 2) * (Real.sqrt nR)⁻¹ := by field_simp [hsqn.ne']
      have h3b : 4 * nR * (ε (N + 1) * C_f) ^ 2 / lam ≤
          (16 * lam * C_f ^ 2) * (Real.sqrt nR)⁻¹ := by
        calc 4 * nR * (ε (N + 1) * C_f) ^ 2 / lam
            ≤ 4 * nR * (2 * lam * C_f / nR) ^ 2 / lam := by gcongr
          _ = (16 * lam * C_f ^ 2) * nR⁻¹ := by field_simp [hlam.ne', hn_ne]; ring
          _ ≤ (16 * lam * C_f ^ 2) * (Real.sqrt nR)⁻¹ :=
              mul_le_mul_of_nonneg_left hn_le_sqrt (by positivity)
      have h3c : 4 * (ε (N + 1) * C_f) / lam ≤ (8 * C_f) * (Real.sqrt nR)⁻¹ := by
        calc 4 * (ε (N + 1) * C_f) / lam
            ≤ 4 * (2 * lam * C_f / nR) / lam := by gcongr
          _ = (8 * C_f) * nR⁻¹ := by field_simp [hlam.ne', hn_ne]; ring
          _ ≤ (8 * C_f) * (Real.sqrt nR)⁻¹ := mul_le_mul_of_nonneg_left hn_le_sqrt (by positivity)
      have h3 : (4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
          4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
          (lam * z.im ^ 2 * Real.sqrt z.im) ≤
          ((32 * lam * C_f ^ 2 + 8 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ := by
        have hsum3 : 4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 / lam +
            4 * nR * (ε (N + 1) * C_f) ^ 2 / lam + 4 * (ε (N + 1) * C_f) / lam ≤
            (32 * lam * C_f ^ 2 + 8 * C_f) * (Real.sqrt nR)⁻¹ := by linarith
        rw [show (4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
            4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
              (lam * z.im ^ 2 * Real.sqrt z.im) =
            (4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 / lam +
              4 * nR * (ε (N + 1) * C_f) ^ 2 / lam + 4 * (ε (N + 1) * C_f) / lam) /
              (z.im ^ 2 * Real.sqrt z.im) by ring]
        exact (div_le_div_of_nonneg_right hsum3 (by positivity)).trans_eq (by ring)
      have hC_ge : 4 * lam * C_f / Real.sqrt z.im +
          (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im) ≤ C_main := by
        dsimp [C_main]
        rw [show (32 * lam * C_f ^ 2 + 12 * C_f + 2 * C_f / lam) / (z.im ^ 2 * Real.sqrt z.im) =
            (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im) +
              (2 * C_f / lam) / (z.im ^ 2 * Real.sqrt z.im) by ring]
        linarith [show 0 ≤ (2 * C_f / lam) / (z.im ^ 2 * Real.sqrt z.im) + 1 by positivity]
      have hsum_mid : 2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val / Real.sqrt z.im +
          (2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val +
            4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
            4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
            (lam * z.im ^ 2 * Real.sqrt z.im) ≤
          (4 * lam * C_f / Real.sqrt z.im +
            (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ := by
        rw [show (2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val +
            4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
            4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
              (lam * z.im ^ 2 * Real.sqrt z.im) =
            2 * ierEdgeProb (ε (N + 1)) f (w (N + 1)) j.val j.val /
                (lam * z.im ^ 2 * Real.sqrt z.im) +
              (4 * nR * Real.sqrt nR * (ε (N + 1) * C_f) ^ 2 +
                4 * nR * (ε (N + 1) * C_f) ^ 2 + 4 * (ε (N + 1) * C_f)) /
                (lam * z.im ^ 2 * Real.sqrt z.im) by ring,
          show (4 * lam * C_f / Real.sqrt z.im +
            (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ =
            (4 * lam * C_f / Real.sqrt z.im) * (Real.sqrt nR)⁻¹ +
              ((4 * C_f / (z.im ^ 2 * Real.sqrt z.im)) * (Real.sqrt nR)⁻¹ +
                ((32 * lam * C_f ^ 2 + 8 * C_f) / (z.im ^ 2 * Real.sqrt z.im)) *
                  (Real.sqrt nR)⁻¹) by ring]
        exact add_le_add h1 (add_le_add h2 h3)
      exact hsum_mid.trans (mul_le_mul_of_nonneg_right hC_ge (inv_nonneg.mpr hsqn.le))
    have hcoeff2 : 2 * C_f / (lam * z.im ^ 2 * Real.sqrt z.im) ≤ C_main := by
      dsimp [C_main]
      rw [show (32 * lam * C_f ^ 2 + 12 * C_f + 2 * C_f / lam) / (z.im ^ 2 * Real.sqrt z.im) =
          (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im) +
            2 * C_f / (lam * z.im ^ 2 * Real.sqrt z.im) by ring]
      linarith [show 0 ≤ 4 * lam * C_f / Real.sqrt z.im +
        (32 * lam * C_f ^ 2 + 12 * C_f) / (z.im ^ 2 * Real.sqrt z.im) + 1 by positivity]
    refine hb.trans ?_
    have hC_le : C_main ≤ C := by
      dsimp [C]
      linarith [show 0 ≤ (5 / Real.sqrt z.im) * Real.sqrt (max 1 (max (N₀ : ℝ) K₀)) by positivity]
    calc _ ≤ (C_main * nR⁻¹.sqrt + C_main * |nR * ε (N + 1) - lam|) * Real.sqrt u := by
          gcongr
      _ = C_main * Real.sqrt u * (nR⁻¹.sqrt + |nR * ε (N + 1) - lam|) := by ring
      _ ≤ C * Real.sqrt u * (nR⁻¹.sqrt + |nR * ε (N + 1) - lam|) := by gcongr
  · have hn_le_M : nR ≤ max 1 (max (N₀ : ℝ) K₀) := by
      by_cases h1 : N₀ ≤ N + 1
      · have h2 : nR < K₀ := not_le.mp fun hk ↦ hbig ⟨h1, hk⟩
        exact h2.le.trans ((le_max_right _ _).trans (le_max_right _ _))
      · push Not at h1
        have h1' : nR ≤ (N₀ : ℝ) := by dsimp [nR]; exact_mod_cast h1.le
        exact h1'.trans ((le_max_left _ _).trans (le_max_right _ _))
    refine (sparse_exp_matResolvent_triv (hM.symmBernoulli (N + 1))
      hf (hw (N + 1)) hz hlam j hu).trans ?_
    have h1 : (5 / Real.sqrt z.im) * Real.sqrt u ≤
        ((5 / Real.sqrt z.im) * Real.sqrt (max 1 (max (N₀ : ℝ) K₀))) * Real.sqrt u * nR⁻¹.sqrt := by
      have hrt : 1 ≤ Real.sqrt (max 1 (max (N₀ : ℝ) K₀)) * nR⁻¹.sqrt := by
        rw [Real.sqrt_inv, ← div_eq_mul_inv, one_le_div hsqn]
        exact Real.sqrt_le_sqrt hn_le_M
      calc (5 / Real.sqrt z.im) * Real.sqrt u
          ≤ ((5 / Real.sqrt z.im) * Real.sqrt u) *
              (Real.sqrt (max 1 (max (N₀ : ℝ) K₀)) * nR⁻¹.sqrt) :=
            le_mul_of_one_le_right (by positivity) hrt
        _ = _ := by ring
    refine h1.trans ?_
    have hC1 : (5 / Real.sqrt z.im) * Real.sqrt (max 1 (max (N₀ : ℝ) K₀)) ≤ C := by
      dsimp [C]; linarith [show 0 ≤ C_main by dsimp [C_main]; positivity]
    have hsum_ge : nR⁻¹.sqrt ≤ nR⁻¹.sqrt + |nR * ε (N + 1) - lam| :=
      le_add_of_nonneg_right (abs_nonneg _)
    calc _ ≤ C * Real.sqrt u * nR⁻¹.sqrt := by gcongr
      _ ≤ C * Real.sqrt u * (nR⁻¹.sqrt + |nR * ε (N + 1) - lam|) := by gcongr

/-! ### Section 4: Averaged recursion corollaries (Eqs. (4.17) and (4.31)) -/

/-- Averaged kernel-weighted resolvent recursion (`Eq. (4.17)`, `\label{pap1-initialrecursion}`):
multiplying Proposition 4.5 by `f x (w (N + 1) j)` and averaging over `j : Fin (N + 1)`. -/
theorem expected_weightedResolventFunctional_approx {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) (hf : IsIERKernel f)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {x u : ℝ}, 0 ≤ x → 0 ≤ u →
      let A := fun ω : Ω (N + 1) ↦ sparseScaledAdj lam (M (N + 1) ω)
      ‖(∫ ω, weightedResolventFunctional f w (A ω) z x u ∂(P (N + 1))) -
        ((((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f x (w (N + 1) j) : ℂ) *
          (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
            besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
              weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
              u))‖ ≤
        C * Real.sqrt u *
          ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  obtain ⟨C₀, hC₀, hprop⟩ := prop_analyticStep1_sparse hε hf hw hM hz
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.exists_pos_bound
  refine ⟨C_f * C₀, mul_pos hCf hC₀, fun N {x u} hx hu ↦ ?_⟩
  intro A
  let Φ : Fin (N + 1) → Ω (N + 1) → ℂ := fun j ω ↦
    (f x (w (N + 1) j) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j)
  have hΦ_int (j : Fin (N + 1)) : Integrable (Φ j) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      (f x (w (N + 1) j) : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam B.1) z j j)
  have hL : ∫ ω, weightedResolventFunctional f w (A ω) z x u ∂(P (N + 1)) =
      (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f x (w (N + 1) j) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂(P (N + 1)) := by
    simp_rw [weightedResolventFunctional_apply, integral_const_mul]
    congr 1
    rw [integral_finset_sum_local Finset.univ (fun j _ ↦ hΦ_int j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_const_mul _ _
  rw [hL, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hn_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  set err : ℝ := C₀ * Real.sqrt u *
    ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|)
  have hterm (j : Fin (N + 1)) :
      ‖(f x (w (N + 1) j) : ℂ) *
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂(P (N + 1))) -
        (f x (w (N + 1) j) : ℂ) * (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1))) u)‖ ≤
        C_f * err := by
    rw [← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hf.nonneg hx (hw (N + 1) j))]
    exact mul_le_mul (hf_bdd hx (hw (N + 1) j)) (hprop N j hu) (norm_nonneg _) hCf.le
  calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ j : Fin (N + 1), _‖
      ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ _j : Fin (N + 1), (C_f * err) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
          (inv_nonneg.mpr hn_pos.le)
    _ = C_f * err := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
    _ = (C_f * C₀) * Real.sqrt u *
          ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) := by
        dsimp [err]; ring

/-- Averaged diagonal resolvent expansion (`Eq. (4.31)`, `\label{pap1-eq:G_N}`): averaging
Proposition 4.5 over `j : Fin (N + 1)`. -/
theorem expected_resolventFunctionalG_approx {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) (hf : IsIERKernel f)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {u : ℝ}, 0 ≤ u →
      let A := fun ω : Ω (N + 1) ↦ sparseScaledAdj lam (M (N + 1) ω)
      ‖(∫ ω, resolventFunctionalG (A ω) u z ∂(P (N + 1))) -
        (1 - (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
          (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
            besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
              weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
              u)‖ ≤
        C * Real.sqrt u *
          ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  obtain ⟨C₀, hC₀, hprop⟩ := prop_analyticStep1_sparse hε hf hw hM hz
  refine ⟨C₀, hC₀, fun N {u} hu ↦ ?_⟩
  intro A
  have hΦ_int (j : Fin (N + 1)) :
      Integrable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j))
        (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam B.1) z j j)
  have hL : ∫ ω, resolventFunctionalG (A ω) u z ∂(P (N + 1)) =
      (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
        ∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent (A ω) z j j) ∂(P (N + 1)) := by
    simp_rw [resolventFunctionalG_apply, integral_const_mul]
    congr 1
    exact integral_finset_sum_local Finset.univ (fun j _ ↦ hΦ_int j)
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hn_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  have hNc : (((N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hR : 1 - (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
        (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1))) u =
      (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
        (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w (N + 1) j) (v / lam)) ∂(P (N + 1))) u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, mul_one, inv_mul_cancel₀ hNc]
  rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  set err : ℝ := C₀ * Real.sqrt u *
    ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|)
  calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ j : Fin (N + 1), _‖
      ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ _j : Fin (N + 1), err :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hprop N j hu))
          (inv_nonneg.mpr hn_pos.le)
    _ = err := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]

end Papers.arxiv_2312_02805

end
