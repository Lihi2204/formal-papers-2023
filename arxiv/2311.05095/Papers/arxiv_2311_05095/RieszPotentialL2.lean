module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.SchwartzRieszPotentials

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# $L^2$ Riesz Potential Identity `(3.5)`–`(3.7)` and `(3.9)`–`(3.10)`

This module completes Theorem 3.1 `(iv)` and equations `(3.9)`–`(3.10)` from
Section 3 of Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the
Riesz Composition Formula"* (`arXiv:2311.05095v1`, `main.tex`) under
standard Lean axioms.

## Main declarations

* Critical exponent `rieszCriticalExp` (`p(α, n, 2) = 2n / (n + 4α)`):
  `rieszCriticalExp_def`, `rieszCriticalExp_gt_one`, `rieszCriticalExp_lt_two`,
  `inv_two_eq_inv_rieszCriticalExp_sub`.
* Theorem 3.1 `(iv)` (`(3.5)`–`(3.7)`):
  `laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq`,
  `memLp_laplacianNegPowSymbol_mul_bochnerFourierLp`,
  `bochnerPlancherelEquiv_symm_laplacianNegPowSymbol_mul`.
* Equations `(3.9)`–`(3.10)` (`L^{p(α,n,2)} ∩ L² ⊆ dom(H₀^{-α})` and `H₀^{-α} f = R_{α,n} f`):
  `mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp`,
  `freeLaplacianNegPow_eq_rieszPotentialOp`, `freeLaplacianNegPow_ae_eq_rieszPotentialIntegral`,
  `mem_freeLaplacianNegPow_domain_of_testFunction`,
  `freeLaplacianNegPow_testFunction_ae_eq_rieszPotentialIntegral`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 3, Theorem 3.1 `(iv)` (eqs. `(3.5)`–`(3.7)`, lines 902–914):
  `rieszCriticalExp`, `laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq`,
  `memLp_laplacianNegPowSymbol_mul_bochnerFourierLp`,
  `bochnerPlancherelEquiv_symm_laplacianNegPowSymbol_mul`.
* Section 3, eqs. `(3.9)`–`(3.10)` (lines 926–937):
  `mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp`,
  `freeLaplacianNegPow_eq_rieszPotentialOp`, `freeLaplacianNegPow_ae_eq_rieszPotentialIntegral`,
  `mem_freeLaplacianNegPow_domain_of_testFunction`,
  `freeLaplacianNegPow_testFunction_ae_eq_rieszPotentialIntegral`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform LinearPMap
open scoped NNReal Real SchwartzMap

namespace Papers.arxiv_2311_05095

section RieszTheorem31Part4

/-- The critical `L^2`-mapping exponent `p(α, n, 2) = 2n / (n + 4α)` from Theorem 3.1 `(iv)`. -/
def rieszCriticalExp (α : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨max (2 * (n : ℝ) / ((n : ℝ) + 4 * α)) 0, le_max_right _ _⟩

/-- Definitional unfolding of `rieszCriticalExp` for `0 ≤ α` and `0 < n`. -/
theorem rieszCriticalExp_def {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) :
    (rieszCriticalExp α n : ℝ) = 2 * (n : ℝ) / ((n : ℝ) + 4 * α) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact max_eq_left (by positivity)

/-- For `0 < n` and `0 ≤ α < n / 4`, `1 < rieszCriticalExp α n`. -/
theorem rieszCriticalExp_gt_one {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hαn : α < (n : ℝ) / 4) :
    1 < rieszCriticalExp α n := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, rieszCriticalExp_def hα0 hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_lt_div (by linarith)]
  linarith

/-- For `0 < n` and `0 < α`, `rieszCriticalExp α n < 2`. -/
theorem rieszCriticalExp_lt_two {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) :
    rieszCriticalExp α n < 2 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_ofNat, rieszCriticalExp_def hα0.le hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Hardy–Littlewood–Sobolev exponent identity `(2)⁻¹ = (rieszCriticalExp α n)⁻¹ - 2α / n`. -/
theorem inv_two_eq_inv_rieszCriticalExp_sub {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) :
    (2 : ℝ)⁻¹ = (rieszCriticalExp α n : ℝ)⁻¹ - 2 * α / (n : ℝ) := by
  rw [rieszCriticalExp_def hα0 hn]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn0]
  ring

/-- **Theorem 3.1 `(iv)`, eq. `(3.6)`**: for `0 < n`, `0 < α.re < n / 4`,
`p = rieszCriticalExp α.re n`, and `f ∈ L^p(ℝⁿ)`,
`|ξ|^{-2α} (bochnerFourierLp f)(ξ) = (bochnerPlancherelEquiv (R_{α,n} f))(ξ)` a.e. -/
theorem laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4)
    (f : Lp ℂ (rieszCriticalExp α.re n : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      laplacianNegPowSymbol n α ξ *
        (@bochnerFourierLp n (rieszCriticalExp α.re n : ℝ≥0∞)
          ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩
          (by exact_mod_cast (rieszCriticalExp_lt_two hn hα0).le) f : _ → ℂ) ξ) =ᵐ[volume]
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (@rieszPotentialOp n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
          ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
          (rieszCriticalExp_gt_one hn hα0.le hαn)
          (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
          (by norm_num) f) : EuclideanSpace ℝ (Fin n) → ℂ) := by
  let : Fact ((1 : ℝ≥0∞) ≤ (rieszCriticalExp α.re n : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩
  have hp₂ : (rieszCriticalExp α.re n : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (rieszCriticalExp_lt_two hn hα0).le
  let E := EuclideanSpace ℝ (Fin n)
  let p_val := rieszCriticalExp α.re n
  let hp1 : 1 < p_val := rieszCriticalExp_gt_one hn hα0.le hαn
  let hpq : ((2 : ℝ≥0) : ℝ)⁻¹ = (p_val : ℝ)⁻¹ - 2 * α.re / n := by
    simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le
  let Rop : Lp ℂ (p_val : ℝ≥0∞) volume →L[ℂ] Lp ℂ 2 volume :=
    @rieszPotentialOp n hn α hα0 (by linarith) p_val 2 _ ⟨by norm_num⟩ hp1 hpq (by norm_num)
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  have h_schwartz : ∀ φ : 𝓢(E, ℂ),
      (fun ξ : E ↦ laplacianNegPowSymbol n α ξ *
          (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂ (φ.toLp (p_val : ℝ≥0∞) volume) : E → ℂ) ξ)
        =ᵐ[volume] (U (Rop (φ.toLp (p_val : ℝ≥0∞) volume)) : E → ℂ) := by
    intro φ
    let G := fun ξ : E ↦ laplacianNegPowSymbol n α ξ * MeasureTheory.bochnerFourier (φ : E → ℂ) ξ
    have hG_int : Integrable G volume :=
      integrable_laplacianNegPowSymbol_mul_bochnerFourier_schwartz hn hα0 (by linarith) φ
    have hG_two : MemLp G 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hG_int.aestronglyMeasurable]
      let F := bochnerFourierSchwartzCLM n φ
      have hG_eq : G = fun ξ ↦ laplacianNegPowSymbol n α ξ * F ξ := by
        ext ξ; simp only [G, F, bochnerFourierSchwartzCLM_apply]
      rw [hG_eq]
      have hmeas : AEStronglyMeasurable
          (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2) volume :=
        ((hG_int.aestronglyMeasurable.congr
          (.of_forall fun ξ ↦ by simp only [G, F, bochnerFourierSchwartzCLM_apply])).norm.pow 2)
      set M : ℝ := SchwartzMap.seminorm ℝ 0 0 F
      have hball : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
          (Metric.ball 0 1) volume := by
        have hs : -(Module.finrank ℝ E : ℝ) < -4 * α.re := by
          rw [finrank_euclideanSpace_fin]; linarith
        refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs).const_mul (M ^ 2)).mono'
          hmeas.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        by_cases hξ : ξ = 0
        · subst hξ
          have hne : -α ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
          simp only [laplacianNegPowSymbol_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, Complex.ofReal_zero, Complex.zero_cpow hne, zero_mul]
          positivity
        · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          have hnsym : ‖laplacianNegPowSymbol n α ξ‖ ^ 2 = ‖ξ‖ ^ (-4 * α.re) := by
            rw [laplacianNegPowSymbol_apply, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hξ0 2),
              Complex.neg_re, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξ0.le,
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ0.le]
            congr 1; push_cast; ring
          rw [hnsym, mul_comm (M ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (F.norm_le_seminorm ℝ ξ) 2)
            (Real.rpow_nonneg hξ0.le _)
      have hcompl : IntegrableOn (fun ξ : E ↦ ‖laplacianNegPowSymbol n α ξ * F ξ‖ ^ 2)
          (Metric.closedBall (0 : E) (1 / 2))ᶜ volume := by
        have hF2 : Integrable (fun ξ : E ↦ ‖F ξ‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2 volume)
        refine (hF2.integrableOn.const_mul ((1 / 2 : ℝ) ^ (-4 * α.re))).mono'
          hmeas.restrict ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
        have hξ12 : 1 / 2 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        have hξ0 : 0 < ‖ξ‖ := by linarith
        have hnsym : ‖laplacianNegPowSymbol n α ξ‖ ^ 2 = ‖ξ‖ ^ (-4 * α.re) := by
          rw [laplacianNegPowSymbol_apply, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hξ0 2),
            Complex.neg_re, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξ0.le,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ0.le]
          congr 1; push_cast; ring
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, hnsym]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hξ12.le (by linarith)) (sq_nonneg _)
      have huniv : (Metric.ball (0 : E) 1 ∪ (Metric.closedBall (0 : E) (1 / 2))ᶜ) = Set.univ := by
        ext ξ; simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
          dist_zero_right, not_le, Set.mem_univ, iff_true]
        exact (lt_or_ge ‖ξ‖ 1).elim Or.inl (fun h ↦ Or.inr (by linarith))
      rw [← integrableOn_univ, ← huniv]
      exact hball.union hcompl
    have hinv_ae : (U.symm (hG_two.toLp G) : E → ℂ) =ᵐ[volume]
        (Rop (φ.toLp (p_val : ℝ≥0∞) volume) : E → ℂ) := by
      have h1 := hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_two
      have h2 : MeasureTheory.bochnerFourierInv G = rieszPotentialIntegral n α φ := by
        ext x; exact bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz hn hα0 (by linarith) φ x
      have h3 := @rieszPotentialOp_apply_ae n hn α hα0 (by linarith) p_val 2 _ ⟨by norm_num⟩
        hp1 hpq (by norm_num) (φ.toLp (p_val : ℝ≥0∞) volume)
      change (Rop (φ.toLp (p_val : ℝ≥0∞) volume) : E → ℂ) =ᵐ[volume]
        rieszPotentialIntegral n α (φ.toLp (p_val : ℝ≥0∞) volume) at h3
      have h4 : rieszPotentialIntegral n α (φ.toLp (p_val : ℝ≥0∞) volume) =
          rieszPotentialIntegral n α (φ : E → ℂ) := by
        ext x; rw [rieszPotentialIntegral_def, rieszPotentialIntegral_def]
        exact integral_congr_ae ((φ.coeFn_toLp (p_val : ℝ≥0∞) volume).mono
          fun y hy ↦ by dsimp only; rw [hy])
      filter_upwards [h1, h3] with x hx1 hx3
      rw [hx1, h2, hx3]
      exact (congrFun h4 x).symm
    have hU_eq : U (Rop (φ.toLp (p_val : ℝ≥0∞) volume)) = hG_two.toLp G := by
      have hsym : U.symm (hG_two.toLp G) = Rop (φ.toLp (p_val : ℝ≥0∞) volume) := Lp.ext hinv_ae
      rw [← hsym, U.apply_symm_apply]
    have hB_ae :
        (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂ (φ.toLp (p_val : ℝ≥0∞) volume) : E → ℂ) =ᵐ[volume]
          (bochnerFourierSchwartzCLM n φ : E → ℂ) := by
      dsimp only [p_val]
      rw [bochnerFourierLp_toLp_schwartz]
      exact (bochnerFourierSchwartzCLM n φ).coeFn_toLp (p_val : ℝ≥0∞).conjExponent volume
    filter_upwards [hG_two.coeFn_toLp, hB_ae] with ξ h1 h2
    rw [hU_eq, h1, h2]
    dsimp only [G]
    rw [bochnerFourierSchwartzCLM_apply]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ (p_val : ℝ≥0∞) volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.coe_ne_top
  have hseq : ∀ k : ℕ, ∃ φ : 𝓢(E, ℂ),
      dist (φ.toLp (p_val : ℝ≥0∞) volume) f < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hdense f) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨φ, by simpa [dist_comm] using hd⟩
  choose φ hφ using hseq
  have hlim_f : Tendsto (fun k ↦ (φ k).toLp (p_val : ℝ≥0∞) volume) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hφ k).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
      hN.le
  have hlim_U : TendstoInMeasure volume
      (fun k ↦ (U (Rop ((φ k).toLp (p_val : ℝ≥0∞) volume)) : E → ℂ)) atTop
      (U (Rop f) : E → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp ((U.continuous.comp Rop.continuous).tendsto f |>.comp hlim_f)
  have hlim_F : TendstoInMeasure volume
      (fun k ↦ (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂
        ((φ k).toLp (p_val : ℝ≥0∞) volume) : E → ℂ))
      atTop (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂ f : E → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp
      ((bochnerFourierLp n (p_val : ℝ≥0∞) hp₂).continuous.tendsto f |>.comp hlim_f)
  obtain ⟨ns, hns_mono, hns_U⟩ := hlim_U.exists_seq_tendsto_ae'
  obtain ⟨ns', hns'_mono, hns'_F⟩ := (hlim_F.comp hns_mono).exists_seq_tendsto_ae'
  have hns_U' : ∀ᵐ ξ : E ∂volume,
      Tendsto (fun k ↦ (U (Rop ((φ (ns (ns' k))).toLp (p_val : ℝ≥0∞) volume)) : E → ℂ) ξ)
        atTop (𝓝 ((U (Rop f) : E → ℂ) ξ)) :=
    hns_U.mono fun ξ hξ ↦ hξ.comp hns'_mono
  have h_all_sch : ∀ᵐ ξ : E ∂volume, ∀ k : ℕ,
      laplacianNegPowSymbol n α ξ *
        (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂
          ((φ (ns (ns' k))).toLp (p_val : ℝ≥0∞) volume) : E → ℂ) ξ =
        (U (Rop ((φ (ns (ns' k))).toLp (p_val : ℝ≥0∞) volume)) : E → ℂ) ξ :=
    ae_all_iff.mpr fun k ↦ h_schwartz (φ (ns (ns' k)))
  filter_upwards [hns_U', hns'_F, h_all_sch] with ξ h1 h2 h3
  have hmul : Tendsto (fun k ↦ laplacianNegPowSymbol n α ξ *
      (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂
        ((φ (ns (ns' k))).toLp (p_val : ℝ≥0∞) volume) : E → ℂ) ξ)
      atTop (𝓝 (laplacianNegPowSymbol n α ξ *
        (bochnerFourierLp n (p_val : ℝ≥0∞) hp₂ f : E → ℂ) ξ)) :=
    h2.const_mul _
  exact tendsto_nhds_unique (hmul.congr fun k ↦ h3 k) h1

/-- **Theorem 3.1 `(iv)`, eqs. `(3.5)` and `(3.7)`**: `|·|^{-2α} f^∧` lies in `L²(ℝⁿ)`. -/
theorem memLp_laplacianNegPowSymbol_mul_bochnerFourierLp {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4)
    (f : Lp ℂ (rieszCriticalExp α.re n : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      laplacianNegPowSymbol n α ξ *
        (@bochnerFourierLp n (rieszCriticalExp α.re n : ℝ≥0∞)
          ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩
          (by exact_mod_cast (rieszCriticalExp_lt_two hn hα0).le) f : _ → ℂ) ξ) 2 volume := by
  have hae := laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq hn hα0 hαn f
  exact (Lp.memLp _).ae_eq hae.symm

/-- **Theorem 3.1 `(iv)`, eq. `(3.7)`**: `bochnerPlancherelEquiv.symm` applied to
`|·|^{-2α} bochnerFourierLp f` equals `rieszPotentialOp f`. -/
theorem bochnerPlancherelEquiv_symm_laplacianNegPowSymbol_mul {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4)
    (f : Lp ℂ (rieszCriticalExp α.re n : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        ((memLp_laplacianNegPowSymbol_mul_bochnerFourierLp hn hα0 hαn f).toLp _) =
      @rieszPotentialOp n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
        ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
        (rieszCriticalExp_gt_one hn hα0.le hαn)
        (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
        (by norm_num) f := by
  have hae := laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq hn hα0 hαn f
  have hmem := memLp_laplacianNegPowSymbol_mul_bochnerFourierLp hn hα0 hαn f
  have htoLp : hmem.toLp _ =
      MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (@rieszPotentialOp n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
          ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
          (rieszCriticalExp_gt_one hn hα0.le hαn)
          (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
          (by norm_num) f) :=
    Lp.ext (hmem.coeFn_toLp.trans hae)
  rw [htoLp]
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- **Equations `(3.9)`–`(3.10)`**: if `f ∈ L^{p(α,n,2)} ∩ L²` for `0 < α.re < n / 4`, then
`f ∈ dom(H₀^{-α})`. -/
theorem mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hfp : MemLp f (rieszCriticalExp α.re n : ℝ≥0∞) volume) (hf₂ : MemLp f 2 volume) :
    hf₂.toLp f ∈ (freeLaplacianNegPow n α).domain := by
  have hp1 : (1 : ℝ≥0∞) ≤ (rieszCriticalExp α.re n : ℝ≥0∞) := by
    exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le
  have hp₂ : (rieszCriticalExp α.re n : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (rieszCriticalExp_lt_two hn hα0).le
  have hF_ae :=
    @bochnerFourierLp_eq_bochnerPlancherelEquiv_of_memLp_two n _ ⟨hp1⟩ hp₂ f hfp hf₂
  have hmem := memLp_laplacianNegPowSymbol_mul_bochnerFourierLp hn hα0 hαn (hfp.toLp f)
  rw [freeLaplacianNegPow_def, LinearPMap.mem_unitaryConj_domain_iff, l2MultOp_domain,
    mem_l2MultOpDomain_iff, LinearIsometryEquiv.symm_symm]
  exact hmem.ae_eq (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-- **Equations `(3.9)`–`(3.10)` (operator identity)**: for `f ∈ L^{p(α,n,2)} ∩ L²`,
`H₀^{-α} f = R_{α,n} f`. -/
theorem freeLaplacianNegPow_eq_rieszPotentialOp {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hfp : MemLp f (rieszCriticalExp α.re n : ℝ≥0∞) volume) (hf₂ : MemLp f 2 volume) :
    freeLaplacianNegPow n α
        ⟨hf₂.toLp f, mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp hn hα0 hαn hfp hf₂⟩ =
      @rieszPotentialOp n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
        ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
        (rieszCriticalExp_gt_one hn hα0.le hαn)
        (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
        (by norm_num) (hfp.toLp f) := by
  have hp1 : (1 : ℝ≥0∞) ≤ (rieszCriticalExp α.re n : ℝ≥0∞) := by
    exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le
  have hp₂ : (rieszCriticalExp α.re n : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (rieszCriticalExp_lt_two hn hα0).le
  have hF_ae :=
    @bochnerFourierLp_eq_bochnerPlancherelEquiv_of_memLp_two n _ ⟨hp1⟩ hp₂ f hfp hf₂
  have hae := laplacianNegPowSymbol_mul_bochnerFourierLp_ae_eq hn hα0 hαn (hfp.toLp f)
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  have hdom : hf₂.toLp f ∈ (freeLaplacianNegPow n α).domain :=
    mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp hn hα0 hαn hfp hf₂
  let rhs : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    @rieszPotentialOp n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
      ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
      (rieszCriticalExp_gt_one hn hα0.le hαn)
      (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
      (by norm_num) (hfp.toLp f)
  change freeLaplacianNegPow n α ⟨hf₂.toLp f, hdom⟩ = rhs
  apply U.injective
  let x_in : (LinearPMap.unitaryConj U.symm
      (MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α))).domain :=
    ⟨hf₂.toLp f, hdom⟩
  change U (LinearPMap.unitaryConj U.symm
      (MeasureTheory.l2MultOp volume (laplacianNegPowSymbol n α)) x_in) = U rhs
  rw [LinearPMap.unitaryConj_apply, U.apply_symm_apply]
  apply Lp.ext
  have hM := l2MultOp_apply_ae volume (laplacianNegPowSymbol n α)
    ⟨U.symm.symm (x_in : Lp ℂ 2 volume), LinearPMap.mem_unitaryConj_domain_iff.mp x_in.2⟩
  have hU_eq : U.symm.symm (x_in : Lp ℂ 2 volume) = U (hf₂.toLp f) := by
    rw [LinearIsometryEquiv.symm_symm]
  filter_upwards [hM, hF_ae, hae] with ξ h1 h2 h3
  rw [h1, hU_eq, ← h2]
  exact h3

/-- **Equation `(3.10)` (a.e. pointwise identity)**: for `0 < α.re < n / 4` and
`f ∈ L^{p(α,n,2)} ∩ L²`, `(H₀^{-α} f)(x) = γ_{α,n}⁻¹ ∫ ‖x - y‖^{2α - n} f(y) dy` a.e. -/
theorem freeLaplacianNegPow_ae_eq_rieszPotentialIntegral {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hfp : MemLp f (rieszCriticalExp α.re n : ℝ≥0∞) volume) (hf₂ : MemLp f 2 volume) :
    ((freeLaplacianNegPow n α
        ⟨hf₂.toLp f, mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp hn hα0 hαn hfp hf₂⟩ :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      rieszPotentialIntegral n α f := by
  have hop := freeLaplacianNegPow_eq_rieszPotentialOp hn hα0 hαn hfp hf₂
  have h3 := @rieszPotentialOp_apply_ae n hn α hα0 (by linarith) (rieszCriticalExp α.re n) 2
    ⟨by exact_mod_cast (rieszCriticalExp_gt_one hn hα0.le hαn).le⟩ ⟨by norm_num⟩
    (rieszCriticalExp_gt_one hn hα0.le hαn)
    (by simpa using inv_two_eq_inv_rieszCriticalExp_sub hn hα0.le)
    (by norm_num) (hfp.toLp f)
  change (_ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
    rieszPotentialIntegral n α (hfp.toLp f) at h3
  rw [hop]
  filter_upwards [h3] with x hx
  rw [hx, rieszPotentialIntegral_def, rieszPotentialIntegral_def]
  exact integral_congr_ae (hfp.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])

/-- **Equation `(3.9)` on `C₀^∞(ℝⁿ)`**: every `φ ∈ 𝓓(⊤, ℂ)` belongs to `dom(H₀^{-α})` for
`0 < α.re < n / 4`. -/
theorem mem_freeLaplacianNegPow_domain_of_testFunction {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : _ → ℂ) ∈
      (freeLaplacianNegPow n α).domain :=
  mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp hn hα0 hαn
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

/-- **Equation `(3.10)` on `C₀^∞(ℝⁿ)`**: for `0 < α.re < n / 4` and `φ ∈ 𝓓(⊤, ℂ)`,
`H₀^{-α} φ` agrees almost everywhere with `rieszPotentialIntegral n α φ`. -/
theorem freeLaplacianNegPow_testFunction_ae_eq_rieszPotentialIntegral {n : ℕ} (hn : 0 < n)
    {α : ℂ} (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 4)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    ((freeLaplacianNegPow n α
        ⟨(φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : _ → ℂ),
          mem_freeLaplacianNegPow_domain_of_testFunction hn hα0 hαn φ⟩ :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      rieszPotentialIntegral n α φ :=
  freeLaplacianNegPow_ae_eq_rieszPotentialIntegral hn hα0 hαn
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

end RieszTheorem31Part4

end Papers.arxiv_2311_05095

end
