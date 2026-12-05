module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.IterationBounds

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Uniform A Priori Higher Integrability Estimates

Nested cutoff exhaustion and uniform a priori higher integrability (`Theorem 2.1`)
for regular local minimizers of general splitting-type variational problems on bounded subsets
$V \Subset D \subset \mathbb{R}^n$, with exponent $\gamma > -1/2$, cutoff power $k \ge 1$, and
constant $C > 0$ depending only on the structural data, $V, D, \eta, c_\eta, r$, the $L^\infty$
bound $M_0$, and the energy bound $E_0$ (uniform over all regular local minimizers $u$).

## Main declarations

* `Papers.arxiv_2301_01072.exists_weakLineDeriv_sobolev_of_w22`: extracts a `W^{1,2}` weak
  partial derivative representative from a `W^{2,2}` function on an open set of finite measure.
* `Papers.arxiv_2301_01072.exists_enlarged_opens_with_cutoff`: single compact-exhaustion step
  producing $W \Subset W' \Subset D$ and a smooth cutoff $\eta' \in C_c^\infty(W')$ with
  $\eta' \equiv 1$ on $W$.
* `Papers.arxiv_2301_01072.integrableOn_weighted_grad_cutoff`: integrability of weighted
  gradient integrands on compactly contained subdomains for regular Sobolev functions.
* `Papers.arxiv_2301_01072.higher_integrability_general_apriori`: uniform a priori
  $n$-component higher integrability under `IsRegularGrowthComponent` and
  `IsAdmissibleExponentGap`.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 2 (`Theorem \ref{main 2}`, `(\ref{pre 6})`) and Section 5
    (`(\ref{iter 8})`–`(\ref{iter 16})`): `higher_integrability_general_apriori`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section ExhaustionAndHelpers

private lemma continuous_piLp_apply_ap {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp_ap {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

/-- Extract a `W^{1,2}(W)` representative `di` for the `i`-th partial derivative of a
`W^{2,2}(W)` function `u22`. -/
theorem exists_weakLineDeriv_sobolev_of_w22 {n : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin n))}
    (hWfin : volume (W : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (u22 : Wkp volume W 2 2) (i : Fin n) :
    ∃ di : W1p volume W 2,
      HasWeakLineDerivOn volume W (Wkp.value 2 u22) (W1p.value di)
        (EuclideanSpace.single i 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ws : Set E := W
  have : IsFiniteMeasure (volume.restrict Ws) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hWfin⟩
  let u1 : W1p volume W 2 := Wkp.lowerOrder 1 u22
  let H2 := Wkp.iteratedGradient 1 u22
  have hweak_grad : HasWeakFDerivOn volume W (W1p.gradient u1) H2 := by
    simpa only [Wkp.iteratedGradient_zero] using Wkp.hasWeakFDerivOn_iteratedGradient 0 u22
  let pr_i : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i
  have hu_i_mem : MemLp (fun x ↦ pr_i (W1p.gradient u1 x)) 2 (volume.restrict Ws) := by
    refine (Lp.memLp (W1p.gradient u1)).of_le
      (pr_i.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u1)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_norm_piLp_ap (W1p.gradient u1 x) i
  have hD_i_mem : MemLp (fun x ↦ pr_i.comp (H2 x)) 2 (volume.restrict Ws) := by
    refine (Lp.memLp H2).of_le
      (((ContinuousLinearMap.compL ℝ E E ℝ pr_i).continuous).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable H2))
      (Eventually.of_forall fun x ↦ ?_)
    calc
      ‖pr_i.comp (H2 x)‖ ≤ ‖pr_i‖ * ‖H2 x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖H2 x‖ :=
          mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z ↦ by
              rw [one_mul, Real.norm_eq_abs]
              exact abs_le_norm_piLp_ap Z i)
            (norm_nonneg _)
      _ = ‖H2 x‖ := one_mul _
  have hweak_i : HasWeakFDerivOn volume W (fun x ↦ pr_i (W1p.gradient u1 x))
      (fun x ↦ pr_i.comp (H2 x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    rw [hasWeakLineDerivOn_iff_testFunction]
    have hv_all := hasWeakLineDerivOn_iff_testFunction.mp ((hasWeakFDerivOn_iff.mp hweak_grad) v)
    have hD_iv_mem : MemLp (fun x ↦ (pr_i.comp (H2 x)) v) 2 (volume.restrict Ws) := by
      refine ((hD_i_mem.const_smul ‖v‖).of_le
        (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          ((hD_i_mem.aestronglyMeasurable).prodMk continuous_const.aestronglyMeasurable)))
        (Eventually.of_forall fun x ↦ ?_))
      dsimp only [Pi.smul_apply]
      rw [norm_smul, norm_norm, mul_comm]
      exact ContinuousLinearMap.le_opNorm _ _
    refine ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hu_i_mem.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hD_iv_mem.integrable one_le_two), fun φ ↦ ?_⟩
    have hv := hv_all.2.2.2 φ
    have hφ_c1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by decide)
    have hld_eq : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) =
        fun x ↦ fderiv ℝ (φ : E → ℝ) x v :=
      funext fun x ↦ (hφ_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    have hl_int_on : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • W1p.gradient u1 x)
        Ws volume := by
      have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) := by
        rw [hld_eq]
        exact (hφ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hld_cpt : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) := by
        rw [hld_eq]
        exact (φ.hasCompactSupport.fderiv ℝ).comp_left
          (map_zero (ContinuousLinearMap.apply ℝ ℝ v))
      obtain ⟨Mφ, hMφ⟩ := hld_cont.norm.bddAbove_range_of_hasCompactSupport hld_cpt.norm
      have hu1_int : Integrable (fun x ↦ W1p.gradient u1 x) (volume.restrict Ws) :=
        (Lp.memLp (W1p.gradient u1)).integrable one_le_two
      refine (hu1_int.norm.const_mul (max Mφ 0)).mono'
        (hld_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (W1p.gradient u1))) ?_
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((hMφ (mem_range_self x)).trans (le_max_left _ _)) (norm_nonneg _)
    have hl_int : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • W1p.gradient u1 x) volume := by
      refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp hl_int_on
      by_contra hxW
      have hx_not_tsupp : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxW (φ.tsupport_subset h)
      have h_ev : (φ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hx_not_tsupp
      have hfd0 : fderiv ℝ (φ : E → ℝ) x = 0 := by
        rw [h_ev.fderiv_eq]
        simp
      have hld0 : lineDeriv ℝ (φ : E → ℝ) x v = 0 := by
        rw [congrFun hld_eq x, hfd0, zero_apply]
      exact hx (by simp [hld0])
    have hr_int_on : IntegrableOn (fun x ↦ (φ : E → ℝ) x • H2 x v) Ws volume := by
      obtain ⟨Mφ, hMφ⟩ :=
        (φ.contDiff.continuous.norm.bddAbove_range_of_hasCompactSupport
          φ.hasCompactSupport.norm)
      have hH2v : MemLp (fun x ↦ H2 x v) 2 (volume.restrict Ws) := by
        refine ((Lp.memLp H2).const_smul ‖v‖).of_le
          (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable H2).prodMk continuous_const.aestronglyMeasurable)))
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.smul_apply]
        rw [norm_smul, norm_norm, mul_comm]
        exact ContinuousLinearMap.le_opNorm _ _
      have hH2v_int : Integrable (fun x ↦ H2 x v) (volume.restrict Ws) :=
        hH2v.integrable one_le_two
      refine (hH2v_int.norm.const_mul (max Mφ 0)).mono'
        (φ.contDiff.continuous.aestronglyMeasurable.smul
          ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable H2).prodMk continuous_const.aestronglyMeasurable))) ?_
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((hMφ (mem_range_self x)).trans (le_max_left _ _)) (norm_nonneg _)
    have hr_int : Integrable (fun x ↦ (φ : E → ℝ) x • H2 x v) volume := by
      refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp hr_int_on
      by_contra hxW
      have hx_not_tsupp : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxW (φ.tsupport_subset h)
      have hφ0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx_not_tsupp
      exact hx (by simp [hφ0])
    have hcomm1 := pr_i.integral_comp_comm hl_int
    have hcomm2 := pr_i.integral_comp_comm hr_int
    simp only [map_smul, smul_eq_mul] at hcomm1 hcomm2
    calc
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * pr_i (W1p.gradient u1 x)
        = pr_i (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • W1p.gradient u1 x) := hcomm1
      _ = pr_i (-∫ x, (φ : E → ℝ) x • H2 x v) := by rw [hv]
      _ = -pr_i (∫ x, (φ : E → ℝ) x • H2 x v) := map_neg pr_i _
      _ = -∫ x, (φ : E → ℝ) x * pr_i (H2 x v) := by rw [hcomm2.symm]
  obtain ⟨di, hdi_val, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_i_mem hD_i_mem hweak_i
  have hu1_line : HasWeakLineDerivOn volume W (Wkp.value 2 u22)
      (fun x ↦ pr_i (W1p.gradient u1 x)) (EuclideanSpace.single i 1) := by
    have hval_eq : (W1p.value u1 : E → ℝ) = (Wkp.value 2 u22 : E → ℝ) :=
      congrArg (fun f : Lp ℝ 2 (volume.restrict W) ↦ (f : E → ℝ))
        (Wkp.value_lowerOrder_one u22)
    have hw := ((W1p.hasWeakFDerivOn u1).congr_ae
      (Filter.EventuallyEq.of_eq hval_eq)).hasWeakLineDerivOn (EuclideanSpace.single i 1)
    refine hw.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp [pr_i]
    rfl
  exact ⟨di, hu1_line.congr_ae_deriv hdi_val.symm⟩

/-- Single enlargement step for compactly contained open sets: given an open set `W` whose
closure is compact and contained in `D`, produce a larger open set `W'` with compact closure
contained in `D` and a smooth cutoff `η' ∈ 𝓓(W', ℝ)` satisfying `0 ≤ η' ≤ 1`,
`‖∇η'‖ ≤ M' / 1`, and `η' ≡ 1` on `W`. -/
theorem exists_enlarged_opens_with_cutoff {n : ℕ}
    {D W : Opens (EuclideanSpace ℝ (Fin n))}
    (hWcpt : IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hWD : closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ D) :
    ∃ (W' : Opens (EuclideanSpace ℝ (Fin n))) (η' : 𝓓(W', ℝ)) (M' : ℝ),
      IsCompact (closure (W' : Set (EuclideanSpace ℝ (Fin n)))) ∧
      closure (W' : Set (EuclideanSpace ℝ (Fin n))) ⊆ D ∧
      0 < M' ∧ (∀ x, 0 ≤ η' x) ∧ (∀ x, η' x ≤ 1) ∧
      (∀ x, ‖gradient (η' : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ M' / 1) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), η' x = 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨ψ₁, _, _, _, hW_int, hcpt₁, htsupp₁, _, _, _⟩ :=
    hWcpt.exists_contDiff_cutoff_with_bounds D.isOpen hWD
  let W' : Opens E := ⟨interior (ψ₁ ⁻¹' {1}), isOpen_interior⟩
  have hW'_sub_tsupp : closure (W' : Set E) ⊆ tsupport ψ₁ := by
    refine closure_minimal (fun x hx ↦ subset_tsupport ψ₁ ?_) (isClosed_tsupport ψ₁)
    have h1 : ψ₁ x = 1 := interior_subset hx
    rw [Function.mem_support, h1]
    exact one_ne_zero
  have hW'_cpt : IsCompact (closure (W' : Set E)) :=
    hcpt₁.isCompact.of_isClosed_subset isClosed_closure hW'_sub_tsupp
  have hW'_sub_D : closure (W' : Set E) ⊆ D := hW'_sub_tsupp.trans htsupp₁
  obtain ⟨ψ₂, M₂, hψ₂, hrange₂, hW2_int, hcpt₂, htsupp₂, _, _, hgrad₂⟩ :=
    hWcpt.exists_contDiff_cutoff_with_bounds W'.isOpen hW_int
  let η' : 𝓓(W', ℝ) := ⟨ψ₂, hψ₂, hcpt₂, htsupp₂⟩
  let M' : ℝ := max M₂ 1
  have hM'0 : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨W', η', M', hW'_cpt, hW'_sub_D, hM'0,
    fun x ↦ (hrange₂ (mem_range_self x)).1,
    fun x ↦ (hrange₂ (mem_range_self x)).2,
    fun x ↦ ?_,
    fun x hxW ↦ ?_⟩
  · rw [div_one]
    exact (hgrad₂ x).trans (le_max_left _ _)
  · exact interior_subset (hW2_int (subset_closure hxW))

/-- Integrability of `fi (∂_j u) * Γ(|∂_j u|)^p * (η x)^m` on a compactly contained open subset
`W Subset D` of finite measure for any regular Sobolev function `u`. -/
theorem integrableOn_weighted_grad_cutoff {n : ℕ}
    {fi : ℝ → ℝ} (hfi0 : ∀ t, 0 ≤ fi t) (hficont : Continuous fi)
    {D W : Opens (EuclideanSpace ℝ (Fin n))}
    (hWD : closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hWfin : volume (W : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u : W1p volume D 1} (hreg : IsRegularSobolevFun D u)
    (j : Fin n) (p : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hηcont : Continuous η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (m : ℕ) :
    IntegrableOn
      (fun x ↦ fi (W1p.gradient u x j) * gammaWeight |W1p.gradient u x j| ^ p * (η x) ^ m)
      (W : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ws : Set E := W
  obtain ⟨Mu, _, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hWD
  obtain ⟨Mfi, hMfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hficont.continuousOn
  let Mfi0 : ℝ := max Mfi 0
  have hmeas : AEStronglyMeasurable
      (fun x ↦ fi (W1p.gradient u x j) * gammaWeight |W1p.gradient u x j| ^ p * (η x) ^ m)
      (volume.restrict Ws) := by
    have hgrad_aem : AEMeasurable (fun x ↦ W1p.gradient u x j) (volume.restrict Ws) :=
      (continuous_piLp_apply_ap j).measurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono (subset_closure.trans hWD) le_rfl)).aemeasurable
    have h1 := hficont.aestronglyMeasurable.comp_aemeasurable hgrad_aem
    have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x j| ^ p)
        (volume.restrict Ws) :=
      (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
        fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable hgrad_aem
    have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ m) (volume.restrict Ws) :=
      (hηcont.pow m).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  refine (integrableOn_const (C := Mfi0 * gammaWeight Mu ^ max p 0)
    (hs := hWfin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
  filter_upwards [hgrad_u_bound] with x hux
  have hj_abs : |W1p.gradient u x j| ≤ Mu := (abs_le_norm_piLp_ap (W1p.gradient u x) j).trans hux
  have hj_mem : W1p.gradient u x j ∈ Icc (-Mu) Mu := abs_le.mp hj_abs
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le)
    (pow_nonneg (hη0 x) _))]
  have hgam_le : gammaWeight |W1p.gradient u x j| ^ p ≤ gammaWeight Mu ^ max p 0 := by
    have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left p 0) |W1p.gradient u x j|
    have h2 : gammaWeight |W1p.gradient u x j| ≤ gammaWeight Mu := by
      rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
      nlinarith [sq_abs (W1p.gradient u x j), abs_nonneg (W1p.gradient u x j)]
    exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right _ _))
  refine (mul_le_of_le_one_right (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le)
    (pow_le_one₀ (hη0 x) (hη1 x))).trans ?_
  dsimp [Mfi0]
  exact mul_le_mul ((Real.le_norm_self _).trans ((hMfi _ hj_mem).trans (le_max_left _ _)))
    hgam_le (gammaWeight_rpow_pos _ _).le (le_max_right _ _)

end ExhaustionAndHelpers

/-! ### Uniform A Priori Higher Integrability (General Growth) -/

section UniformApriori

/-- **Uniform a priori higher integrability for general asymmetrical growth.**
Under `IsRegularGrowthComponent` and `IsAdmissibleExponentGap`, fix compactly contained open sets
$V \Subset D$, a smooth cutoff $\eta \in C_c^\infty(V)$ ($0 \le \eta \le 1$,
$\|\nabla \eta\| \le c_\eta / r$), and uniform $L^\infty$ and energy bounds $M_0, E_0 \ge 0$.
Then there exist $\gamma > -1/2$, an integer $k \ge 1$, and a uniform constant $C > 0$ such that
for every regular local minimizer $u$ on $D$ with $\|u\|_{L^\infty(D)} \le M_0$ and
$J[u, D] \le E_0$, and every component $i \in \mathrm{Fin}\,n$,
$$\int_V f_i(\partial_i u) \Gamma^{1+\gamma}(|\partial_i u|) \eta^{2k}\,dx \le C.$$ -/
theorem higher_integrability_general_apriori {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta)
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVcpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume D 1},
        IsRegularSobolevFun D u →
        IsLocalMinimizer f D u →
        (∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0) →
        splittingEnergy f D u ≤ E0 →
        ∀ i : Fin n,
          (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
              (η x) ^ (2 * k)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  -- Step 1: Build nested compactly contained open sets `W_0 = V ⊆ W_1 ⊆ ... ⊆ W_n Subset D`
  -- with cutoffs `η_m ∈ 𝓓(W_{m+1}, ℝ)` satisfying `η_m ≡ 1` on `W_m`.
  let StepData (W : Opens E) :=
    { p : Σ (W' : Opens E), 𝓓(W', ℝ) × ℝ //
      IsCompact (closure (p.1 : Set E)) ∧ closure (p.1 : Set E) ⊆ D ∧
      0 < p.2.2 ∧ (∀ x, 0 ≤ p.2.1 x) ∧ (∀ x, p.2.1 x ≤ 1) ∧
      (∀ x, ‖gradient (p.2.1 : E → ℝ) x‖ ≤ p.2.2 / 1) ∧
      (∀ x ∈ (W : Set E), p.2.1 x = 1) }
  let mkStep : ∀ (W : Opens E), IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ D →
      StepData W := fun W hWc hWD' ↦
    let h := exists_enlarged_opens_with_cutoff hWc hWD'
    ⟨⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))⟩,
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))⟩
  let seq : ℕ → { W : Opens E // IsCompact (closure (W : Set E)) ∧ closure (W : Set E) ⊆ D } :=
    Nat.rec ⟨V, hVcpt, hVD⟩ fun _ prev ↦
      let s := mkStep prev.1 prev.2.1 prev.2.2
      ⟨s.1.1, s.2.1, s.2.2.1⟩
  let η_m : ∀ m : ℕ, 𝓓((seq (m + 1)).1, ℝ) := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).1.2.1
  let M_m : ℕ → ℝ := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).1.2.2
  have hM_pos : ∀ m : ℕ, 0 < M_m m := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).2.2.2.1
  have hηm_0 : ∀ m : ℕ, ∀ x, 0 ≤ η_m m x := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).2.2.2.2.1
  have hηm_1 : ∀ m : ℕ, ∀ x, η_m m x ≤ 1 := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).2.2.2.2.2.1
  have hηm_grad : ∀ m : ℕ, ∀ x, ‖gradient (η_m m : E → ℝ) x‖ ≤ M_m m / 1 := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).2.2.2.2.2.2.1
  have hηm_one : ∀ m : ℕ, ∀ x ∈ ((seq m).1 : Set E), η_m m x = 1 := fun m ↦
    (mkStep (seq m).1 (seq m).2.1 (seq m).2.2).2.2.2.2.2.2.2
  have hseq_sub : ∀ m : ℕ, ((seq m).1 : Set E) ⊆ ((seq (m + 1)).1 : Set E) := fun m x hx ↦ by
    have h1 : η_m m x = 1 := hηm_one m x hx
    exact (η_m m).tsupport_subset
      (subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero))
  -- Step 2: Uniform finite induction over `m ≤ n` producing `B_m > 0` independent of `u`.
  have hind : ∀ m : ℕ, m ≤ n →
      ∃ B_m > (0 : ℝ),
        ∀ {u : W1p volume D 1}, IsRegularSobolevFun D u → IsLocalMinimizer f D u →
          (∀ᵐ x ∂volume.restrict (D : Set E), |W1p.value u x| ≤ M0) →
          splittingEnergy f D u ≤ E0 →
          ∀ j : Fin n, j.1 < m →
            (∫ x in ((seq (n - m)).1 : Set E),
              f j (W1p.gradient u x j) *
                gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) ≤ B_m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨1, zero_lt_one, fun _ _ _ _ j hj ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨B_prev, hB_prev_pos, hB_prev⟩ := ih (by omega)
      let Wm : Opens E := (seq (n - m)).1
      let Wm1 : Opens E := (seq (n - (m + 1))).1
      have hidx_eq : n - (m + 1) + 1 = n - m := by omega
      have hWm1_sub_Wm : (Wm1 : Set E) ⊆ (Wm : Set E) := by
        have hsub := hseq_sub (n - (m + 1))
        simpa only [Wm, Wm1, hidx_eq] using hsub
      have hWm_cpt : IsCompact (closure (Wm : Set E)) := (seq (n - m)).2.1
      have hWm_sub_D : closure (Wm : Set E) ⊆ D := (seq (n - m)).2.2
      have hWm_fin : volume (Wm : Set E) < ⊤ :=
        (measure_mono subset_closure).trans_lt hWm_cpt.measure_lt_top
      let η0_raw := η_m (n - (m + 1))
      have hη0_tsupp : tsupport (η0_raw : E → ℝ) ⊆ (Wm : Set E) := by
        have hsub := η0_raw.tsupport_subset
        simpa only [Wm, hidx_eq] using hsub
      let η' : 𝓓(Wm, ℝ) :=
        ⟨(η0_raw : E → ℝ), η0_raw.contDiff, η0_raw.hasCompactSupport, hη0_tsupp⟩
      have hη'0 : ∀ x, 0 ≤ η' x := hηm_0 (n - (m + 1))
      have hη'1 : ∀ x, η' x ≤ 1 := hηm_1 (n - (m + 1))
      have hη'grad : ∀ x, ‖gradient (η' : E → ℝ) x‖ ≤ M_m (n - (m + 1)) / 1 :=
        hηm_grad (n - (m + 1))
      have hη'one : ∀ x ∈ (Wm1 : Set E), η' x = 1 := hηm_one (n - (m + 1))
      let j_cur : Fin n := ⟨m, by omega⟩
      obtain ⟨gamma_m, hgamma_m, k_m, _, C_step, hC_step, hstep_all⟩ :=
        iteration_step_integral_bound hf hgap hWm_sub_D hWm_fin j_cur
          η' hη'0 hη'1 (hM_pos (n - (m + 1))).le zero_lt_one hη'grad hM0 hE0 hB_prev_pos.le
      refine ⟨max B_prev C_step, lt_of_lt_of_le hB_prev_pos (le_max_left _ _),
        fun {u} hreg hmin hu_linf hu_energy j hj ↦ ?_⟩
      by_cases hjm : j.1 < m
      · have hint_prev : IntegrableOn
            (fun x ↦ f j (W1p.gradient u x j) *
              gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) (Wm : Set E) volume := by
          simpa only [one_pow, mul_one] using
            integrableOn_weighted_grad_cutoff ((hf j).nonneg) (hf j).contDiff.continuous
              hWm_sub_D hWm_fin hreg j ((1 : ℝ) / 2) (fun _ ↦ 1) continuous_const
              (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
        exact ((setIntegral_mono_set hint_prev
          (Eventually.of_forall fun x ↦ mul_nonneg ((hf j).nonneg _)
            (gammaWeight_rpow_pos _ _).le)
          (Eventually.of_forall fun x hx ↦ hWm1_sub_Wm hx)).trans
          (hB_prev hreg hmin hu_linf hu_energy j hjm)).trans (le_max_left _ _)
      · have hjeq : j = j_cur := Fin.ext (by dsimp [j_cur]; omega)
        subst hjeq
        obtain ⟨_, ⟨u22, hu22⟩⟩ := ((isRegularSobolevFun_def D u).mp hreg).2 Wm hWm_sub_D
        obtain ⟨dj, hdj⟩ := exists_weakLineDeriv_sobolev_of_w22 hWm_fin u22 j_cur
        have hstep_bound := hstep_all hreg hmin hu_linf hu_energy
          (fun j' hj' ↦ hB_prev hreg hmin hu_linf hu_energy j' hj') hu22 hdj
        have htheta_nn : 0 ≤ theta j_cur :=
          ((isRegularGrowthComponent_def (f j_cur) (delta j_cur) (theta j_cur)
            (qPos j_cur) (qNeg j_cur)).mp (hf j_cur)).2.2.2.2.2.2.2.2.2.1
        have hexp_half : (1 : ℝ) / 2 ≤ 1 + gamma_m := by linarith
        have hint_Wm_high : IntegrableOn
            (fun x ↦ f j_cur (W1p.gradient u x j_cur) *
              gammaWeight |W1p.gradient u x j_cur| ^ (1 + gamma_m) * (η' x) ^ (2 * k_m))
            (Wm : Set E) volume :=
          integrableOn_weighted_grad_cutoff ((hf j_cur).nonneg) (hf j_cur).contDiff.continuous
            hWm_sub_D hWm_fin hreg j_cur (1 + gamma_m) (η' : E → ℝ) η'.contDiff.continuous
            hη'0 hη'1 (2 * k_m)
        have hWm1_fin : volume (Wm1 : Set E) < ⊤ :=
          (measure_mono hWm1_sub_Wm).trans_lt hWm_fin
        have hint_Wm1 : IntegrableOn
            (fun x ↦ f j_cur (W1p.gradient u x j_cur) *
              gammaWeight |W1p.gradient u x j_cur| ^ ((1 : ℝ) / 2)) (Wm1 : Set E) volume := by
          simpa only [one_pow, mul_one] using
            integrableOn_weighted_grad_cutoff ((hf j_cur).nonneg) (hf j_cur).contDiff.continuous
              (seq (n - (m + 1))).2.2 hWm1_fin hreg j_cur ((1 : ℝ) / 2) (fun _ ↦ 1)
              continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1
        have hdom_Wm1 : ∀ x ∈ (Wm1 : Set E),
            f j_cur (W1p.gradient u x j_cur) *
                gammaWeight |W1p.gradient u x j_cur| ^ ((1 : ℝ) / 2) ≤
              f j_cur (W1p.gradient u x j_cur) *
                gammaWeight |W1p.gradient u x j_cur| ^ (1 + gamma_m) * (η' x) ^ (2 * k_m) := by
          intro x hx
          rw [hη'one x hx, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left
            (gammaWeight_rpow_le_gammaWeight_rpow hexp_half _) ((hf j_cur).nonneg _)
        calc
          ∫ x in (Wm1 : Set E),
              f j_cur (W1p.gradient u x j_cur) *
                gammaWeight |W1p.gradient u x j_cur| ^ ((1 : ℝ) / 2)
            ≤ ∫ x in (Wm1 : Set E),
                f j_cur (W1p.gradient u x j_cur) *
                  gammaWeight |W1p.gradient u x j_cur| ^ (1 + gamma_m) * (η' x) ^ (2 * k_m) :=
              setIntegral_mono_on hint_Wm1 (hint_Wm_high.mono_set hWm1_sub_Wm)
                Wm1.isOpen.measurableSet hdom_Wm1
          _ ≤ ∫ x in (Wm : Set E),
                f j_cur (W1p.gradient u x j_cur) *
                  gammaWeight |W1p.gradient u x j_cur| ^ (1 + gamma_m) * (η' x) ^ (2 * k_m) :=
              setIntegral_mono_set hint_Wm_high
                (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg ((hf j_cur).nonneg _)
                  (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη'0 x) _))
                (Eventually.of_forall fun x hx ↦ hWm1_sub_Wm hx)
          _ ≤ C_step := hstep_bound
          _ ≤ max B_prev C_step := le_max_right _ _
  -- Step 3: At `m = n`, `(seq (n - n)).1 = V`, giving a uniform `Γ^{1/2}` bound `B_all` on `V`.
  obtain ⟨B_all, hB_all_pos, hB_all⟩ := hind n le_rfl
  have hB_V : ∀ {u : W1p volume D 1}, IsRegularSobolevFun D u → IsLocalMinimizer f D u →
      (∀ᵐ x ∂volume.restrict (D : Set E), |W1p.value u x| ≤ M0) →
      splittingEnergy f D u ≤ E0 →
      ∀ j : Fin n,
        (∫ x in Vs, f j (W1p.gradient u x j) *
          gammaWeight |W1p.gradient u x j| ^ ((1 : ℝ) / 2)) ≤ B_all := by
    intro u hreg hmin hu_linf hu_energy j
    have h := hB_all hreg hmin hu_linf hu_energy j j.2
    simpa only [Nat.sub_self, seq, Nat.rec_zero] using h
  have hV_fin : volume Vs < ⊤ := (measure_mono subset_closure).trans_lt hVcpt.measure_lt_top
  rcases n with _ | m
  · exact ⟨0, by norm_num, 1, le_rfl, 1, zero_lt_one, fun _ _ _ _ i ↦ i.elim0⟩
  · have hper_i : ∀ i : Fin (m + 1), ∃ gamma_i : ℝ, -(1 / 2 : ℝ) + theta i < gamma_i ∧
        ∃ k_i : ℕ, 1 ≤ k_i ∧ ∃ C_i > (0 : ℝ),
          ∀ {u : W1p volume D 1}, IsRegularSobolevFun D u → IsLocalMinimizer f D u →
            (∀ᵐ x ∂volume.restrict (D : Set E), |W1p.value u x| ≤ M0) →
            splittingEnergy f D u ≤ E0 →
            (∫ x in Vs, f i (W1p.gradient u x i) *
              gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k_i)) ≤ C_i := by
      intro i
      obtain ⟨gamma_i, hgamma_i, k_i, hk_i, C_i, hC_i, hstep_i⟩ :=
        iteration_step_integral_bound hf hgap hVD hV_fin i η hη0 hη1 hcη hr hgradη
          hM0 hE0 hB_all_pos.le
      refine ⟨gamma_i, hgamma_i, k_i, hk_i, C_i, hC_i, fun {u} hreg hmin hu_linf hu_energy ↦ ?_⟩
      obtain ⟨_, ⟨u22_V, hu22_V⟩⟩ := ((isRegularSobolevFun_def D u).mp hreg).2 V hVD
      obtain ⟨di, hdi⟩ := exists_weakLineDeriv_sobolev_of_w22 hV_fin u22_V i
      exact hstep_i hreg hmin hu_linf hu_energy
        (fun j _ ↦ hB_V hreg hmin hu_linf hu_energy j) hu22_V hdi
    choose gamma_i hgamma_i k_i hk_i C_i hC_i hbound_i using hper_i
    let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ gamma_i i)
    have hγ_gt : -(1 / 2 : ℝ) < γ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have htheta_nn : 0 ≤ theta i :=
        ((isRegularGrowthComponent_def (f i) (delta i) (theta i) (qPos i) (qNeg i)).mp
          (hf i)).2.2.2.2.2.2.2.2.2.1
      linarith [hgamma_i i]
    let k : ℕ := Finset.univ.sup (fun i : Fin (m + 1) ↦ k_i i) + 1
    have hk_ge1 : 1 ≤ k := Nat.le_add_left 1 _
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ C_i i)
    have hC_pos : 0 < C := lt_of_lt_of_le (hC_i 0) (Finset.le_sup' C_i (Finset.mem_univ 0))
    refine ⟨γ, hγ_gt, k, hk_ge1, C, hC_pos, fun {u} hreg hmin hu_linf hu_energy i ↦ ?_⟩
    have hγ_le_i : γ ≤ gamma_i i := Finset.inf'_le gamma_i (Finset.mem_univ i)
    have hk_le_i : k_i i ≤ k :=
      (Finset.le_sup (f := k_i) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hC_le_i : C_i i ≤ C := Finset.le_sup' C_i (Finset.mem_univ i)
    have hint_lower : IntegrableOn
        (fun x ↦ f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) Vs volume :=
      integrableOn_weighted_grad_cutoff ((hf i).nonneg) (hf i).contDiff.continuous
        hVD hV_fin hreg i (1 + γ) (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k)
    have hint_upper : IntegrableOn
        (fun x ↦ f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i i) * (η x) ^ (2 * k_i i)) Vs volume :=
      integrableOn_weighted_grad_cutoff ((hf i).nonneg) (hf i).contDiff.continuous
        hVD hV_fin hreg i (1 + gamma_i i) (η : E → ℝ) η.contDiff.continuous hη0 hη1 (2 * k_i i)
    have hpt : ∀ x, f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k) ≤
        f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i i) * (η x) ^ (2 * k_i i) := fun x ↦
      mul_le_mul
        (mul_le_mul_of_nonneg_left
          (gammaWeight_rpow_le_gammaWeight_rpow (by linarith) _) ((hf i).nonneg _))
        (pow_le_pow_of_le_one (hη0 x) (hη1 x) (by omega))
        (pow_nonneg (hη0 x) _)
        (mul_nonneg ((hf i).nonneg _) (gammaWeight_rpow_pos _ _).le)
    exact ((integral_mono hint_lower hint_upper hpt).trans
      (hbound_i i hreg hmin hu_linf hu_energy)).trans hC_le_i

end UniformApriori

end Papers.arxiv_2301_01072
