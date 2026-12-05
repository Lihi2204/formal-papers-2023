module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.SubSigma
public import PaperLib.Probability.Concentration.SequentialChernoff
public import PaperLib.Probability.Martingale.Concentration
public import Papers.arxiv_2311_12176.DivergenceTools

import PaperLib.Probability.Concentration.Bennett
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Sequential KL Chain Rule, Marginal Averaging, and Concentration Wrappers

This module formalizes the sequential variational KL chain rule on `zLaw`, the Wang–Wornell–Zheng
(2016) eq. (13) averaged-marginal inequality on Willie's observation sequence, and Bernstein /
Freedman specialization wrappers used throughout Sections 6–9 of Chang–Bloch (`arXiv:2311.12176v1`).

## Main declarations

* `Papers.«arxiv-2311.12176».klDiv_zLaw_succ_le`: one-step variational KL chain rule bounding
  `klDiv (zLaw π ν q (r + 2)) (nullProdZ (q 0) (r + 2))`.
* `Papers.«arxiv-2311.12176».card_mul_klDiv_avgMarginal_zLaw_le`: Wang–Wornell–Zheng (2016)
  eq. (13) specialized to `zLaw`.
* `Papers.«arxiv-2311.12176».zLaw_eval_eq_sum_action_prob`: round-`j` marginal law of `Z_j` as an
  action-weighted mixture `∑ x, P(X_j = x) • q x`.
* `Papers.«arxiv-2311.12176».bernstein_sum_ge_le`,
  `Papers.«arxiv-2311.12176».bernstein_sum_le_neg_le`: two-sided Bernstein bounds for bounded
  independent zero-mean sums.
* `Papers.«arxiv-2311.12176».freedman_supermartingale_ge_le`,
  `Papers.«arxiv-2311.12176».freedman_martingale_abs_ge_le`: Freedman concentration wrappers.

## Source correspondence

* `\label{sec:math_tool}` (`(471)–(494)`): Bernstein's and Freedman's inequalities.
* Wang–Wornell–Zheng (2016) eq. (13) (`(828)`, `(1348)`).
* Sequential chain rule (`(694)–(698)`, `(1199)–(1203)`).
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section MarginalAndChainRule

private lemma klDiv_map_compProd_le_add_integral {H W 𝒵 : Type*}
    [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace 𝒵]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (pZ : H → W) (hpZ : Measurable pZ)
    (Q_W : Measure W) [IsProbabilityMeasure Q_W]
    (κ : Kernel H 𝒵) [IsMarkovKernel κ]
    (q₀ : Measure 𝒵) [IsProbabilityMeasure q₀]
    (B : H → ℝ) (hB_nn : ∀ h, 0 ≤ B h) (hB_int : Integrable B μ)
    (hB_bound : ∀ h, klDiv (κ h) q₀ ≤ ENNReal.ofReal (B h)) :
    klDiv ((μ ⊗ₘ κ).map (fun p ↦ (pZ p.1, p.2))) (Q_W.prod q₀) ≤
      klDiv (μ.map pZ) Q_W + ENNReal.ofReal (∫ h, B h ∂μ) := by
  have : IsProbabilityMeasure (μ.map pZ) :=
    (Measure.isProbabilityMeasure_map_iff hpZ.aemeasurable).mpr inferInstance
  have hΦ : Measurable (fun p : H × 𝒵 ↦ (pZ p.1, p.2)) :=
    (hpZ.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure ((μ ⊗ₘ κ).map (fun p ↦ (pZ p.1, p.2))) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  by_cases hkl_W : klDiv (μ.map pZ) Q_W = ∞
  · simp [hkl_W]
  have hB_int_nn : 0 ≤ ∫ h, B h ∂μ := integral_nonneg hB_nn
  rw [← ENNReal.ofReal_toReal hkl_W, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hB_int_nn]
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  let Z : W → ℝ := fun w ↦ ∫ z, Real.exp (f (w, z)) ∂q₀
  have hZ_meas : Measurable Z := by
    have hsm : StronglyMeasurable (fun p : W × 𝒵 ↦ Real.exp (f p)) :=
      hf.exp.stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hZ_lo : ∀ w, Real.exp (-|C|) ≤ Z w := fun w ↦ by
    have hint : Integrable (fun z ↦ Real.exp (f (w, z))) q₀ :=
      Integrable.of_bound (hf.exp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Real.exp |C|) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((hC (w, z)).trans (le_abs_self C))))
    calc Real.exp (-|C|) = ∫ _, Real.exp (-|C|) ∂q₀ := by simp
      _ ≤ ∫ z, Real.exp (f (w, z)) ∂q₀ := integral_mono (integrable_const _) hint fun z ↦
          Real.exp_le_exp.mpr (by linarith [neg_abs_le (f (w, z)), hC (w, z), le_abs_self C])
  have hZ_hi : ∀ w, Z w ≤ Real.exp |C| := fun w ↦ by
    have hint : Integrable (fun z ↦ Real.exp (f (w, z))) q₀ :=
      Integrable.of_bound (hf.exp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Real.exp |C|) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((hC (w, z)).trans (le_abs_self C))))
    calc ∫ z, Real.exp (f (w, z)) ∂q₀ ≤ ∫ _, Real.exp |C| ∂q₀ :=
          integral_mono hint (integrable_const _) fun z ↦
            Real.exp_le_exp.mpr ((le_abs_self _).trans ((hC (w, z)).trans (le_abs_self C)))
      _ = Real.exp |C| := by simp
  let g : W → ℝ := fun w ↦ Real.log (Z w)
  have hg_meas : Measurable g := Real.measurable_log.comp hZ_meas
  have hg_bdd : ∀ w, |g w| ≤ |C| := fun w ↦ abs_le.mpr
    ⟨by
       dsimp only [g]
       rw [← Real.log_exp (-|C|)]
       exact Real.log_le_log (Real.exp_pos _) (hZ_lo w),
     by
       dsimp only [g]
       rw [← Real.log_exp |C|]
       exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (hZ_lo w)) (hZ_hi w)⟩
  have hf_int_P : Integrable (fun q : W × 𝒵 ↦ f q) ((μ ⊗ₘ κ).map (fun p ↦ (pZ p.1, p.2))) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hf_int_prod : Integrable (fun p : H × 𝒵 ↦ f (pZ p.1, p.2)) (μ ⊗ₘ κ) :=
    (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).mp hf_int_P
  have h_pt : ∀ h : H, (∫ z, f (pZ h, z) ∂(κ h)) - g (pZ h) ≤ B h := fun h ↦ by
    have h_f_h : Integrable (fun z ↦ f (pZ h, z)) (κ h) :=
      Integrable.of_bound (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (ae_of_all _ fun z ↦ hC _)
    have h_ef_h : Integrable (fun z ↦ Real.exp (f (pZ h, z))) q₀ :=
      Integrable.of_bound (hf.exp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Real.exp |C|) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((hC (pZ h, z)).trans (le_abs_self C))))
    have hdv_h := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := κ h) (ν := q₀)
      h_f_h h_ef_h
    have hfin_h : klDiv (κ h) q₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_bound h)
    have hreal_h := (ENNReal.ofReal_le_iff_le_toReal hfin_h).mp hdv_h
    exact hreal_h.trans (ENNReal.toReal_le_of_le_ofReal (hB_nn h) (hB_bound h))
  have h_int_slice : Integrable (fun h : H ↦ ∫ z, f (pZ h, z) ∂(κ h)) μ :=
    hf_int_prod.integral_compProd
  have h_int_gH : Integrable (fun h : H ↦ g (pZ h)) μ :=
    Integrable.of_bound (hg_meas.comp hpZ).aestronglyMeasurable |C| (ae_of_all _ fun h ↦ hg_bdd _)
  have h_int_sub :
      ∫ h, ((∫ z, f (pZ h, z) ∂(κ h)) - g (pZ h)) ∂μ ≤ ∫ h, B h ∂μ :=
    integral_mono (h_int_slice.sub h_int_gH) hB_int h_pt
  rw [integral_sub h_int_slice h_int_gH, ← Measure.integral_compProd hf_int_prod,
    ← integral_map hΦ.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hpZ.aemeasurable hg_meas.aestronglyMeasurable] at h_int_sub
  have hg_int_W : Integrable g (μ.map pZ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable |C| (ae_of_all _ hg_bdd)
  have heg_int_W : Integrable (fun w ↦ Real.exp (g w)) Q_W :=
    Integrable.of_bound hg_meas.exp.aestronglyMeasurable (Real.exp |C|) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bdd w)))
  have hdv_W := (ENNReal.ofReal_le_iff_le_toReal hkl_W).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ.map pZ) (ν := Q_W)
      hg_int_W heg_int_W)
  have hef_prod_int : Integrable (fun q : W × 𝒵 ↦ Real.exp (f q)) (Q_W.prod q₀) :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp |C|) (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((hC q).trans (le_abs_self C))))
  have hexp_eq : ∫ w, Real.exp (g w) ∂Q_W = ∫ q, Real.exp (f q) ∂(Q_W.prod q₀) := by
    rw [integral_prod _ hef_prod_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [g]
    exact Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (hZ_lo w))
  rw [hexp_eq] at hdv_W
  linarith

/-- One-step chain-rule KL bound for `zLaw`: bounds
`klDiv (zLaw π ν q (r + 2)) (nullProdZ (q 0) (r + 2))` by
`klDiv (zLaw π ν q (r + 1)) (nullProdZ (q 0) (r + 1))` plus `ENNReal.ofReal (∫ h, B h ∂μ_r)`
whenever `B ≥ 0` dominates the conditional one-step `𝒵`-mixture divergence for every prefix
history `h`. -/
theorem klDiv_zLaw_succ_le {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] (r : ℕ)
    (B : (Iic r → StepCoord K 𝒴 𝒵) → ℝ)
    (hB_nn : ∀ h, 0 ≤ B h)
    (hB_int : Integrable B ((trajLaw π ν q).map (frestrictLe r)))
    (hB_bound : ∀ h : Iic r → StepCoord K 𝒴 𝒵,
      klDiv (∑ x : Fin (K + 1),
        (((π.effectiveCtrl r (alicePrefix r h)) {x}).toNNReal) • q x) (q 0) ≤
        ENNReal.ofReal (B h)) :
    klDiv (zLaw π ν q (r + 2)) (nullProdZ (q 0) (r + 2)) ≤
      klDiv (zLaw π ν q (r + 1)) (nullProdZ (q 0) (r + 1)) +
        ENNReal.ofReal (∫ h, B h ∂((trajLaw π ν q).map (frestrictLe r))) := by
  let μr : Measure (Iic r → StepCoord K 𝒴 𝒵) := (trajLaw π ν q).map (frestrictLe r)
  let pZ : (Iic r → StepCoord K 𝒴 𝒵) → (Fin (r + 1) → 𝒵) :=
    fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2
  have hpZ : Measurable pZ :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
  have hz_prefix : μr.map pZ = zLaw π ν q (r + 1) := by
    rw [zLaw_def, Measure.map_map hpZ (measurable_frestrictLe r)]
    rfl
  let w_ctrl : (Iic r → StepCoord K 𝒴 𝒵) → Fin (K + 1) → ℝ≥0 := fun h x ↦
    ((π.effectiveCtrl r (alicePrefix r h)) {x}).toNNReal
  have hw_meas : ∀ x, Measurable (fun h ↦ ((w_ctrl h x : ℝ≥0∞))) := fun x ↦ by
    have h1 : Measurable (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
        π.effectiveCtrl r (alicePrefix r h) {x}) :=
      (Kernel.measurable_coe (π.effectiveCtrl r) (measurableSet_singleton x)).comp
        (measurable_alicePrefix r)
    simpa [w_ctrl, ENNReal.coe_toNNReal (measure_ne_top _ _)] using h1
  let κ_mix : Kernel (Iic r → StepCoord K 𝒴 𝒵) 𝒵 :=
    { toFun := fun h ↦ ∑ x : Fin (K + 1), w_ctrl h x • q x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [FunLike.coe_sum, Finset.sum_apply, ← Measure.coe_nnreal_smul, smul_apply,
          smul_eq_mul]
        exact Finset.measurable_sum _ fun x _ ↦ (hw_meas x).mul_const (q x s) }
  have : IsMarkovKernel κ_mix := ⟨fun h ↦ by
    refine ⟨?_⟩
    change (∑ x : Fin (K + 1), w_ctrl h x • q x) Set.univ = 1
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hsum : (∑ x : Fin (K + 1), ((w_ctrl h x : ℝ≥0) : ℝ≥0∞)) =
        ∑ x : Fin (K + 1), π.effectiveCtrl r (alicePrefix r h) {x} :=
      Finset.sum_congr rfl fun x _ ↦ ENNReal.coe_toNNReal (measure_ne_top _ _)
    have hpart :
        (∑ x : Fin (K + 1), π.effectiveCtrl r (alicePrefix r h) {x}) =
          π.effectiveCtrl r (alicePrefix r h) Set.univ := by
      have huniv : (⋃ b : Fin (K + 1), ({b} : Set (Fin (K + 1)))) = Set.univ := by ext b; simp
      rw [← measure_biUnion_finset (s := (Finset.univ : Finset (Fin (K + 1))))
        (f := fun x : Fin (K + 1) ↦ ({x} : Set (Fin (K + 1))))
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun x _ ↦ measurableSet_singleton x)]
      simp [huniv]
    rw [hsum, hpart]
    exact measure_univ⟩
  let snoc : (Fin (r + 1) → 𝒵) × 𝒵 → (Fin (r + 2) → 𝒵) :=
    fun p i ↦ if hi : i.1 < r + 1 then p.1 ⟨i.1, hi⟩ else p.2
  have hsnoc_meas : Measurable snoc := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i.1 < r + 1
    · simp only [snoc, hi, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [snoc, hi, ↓reduceDIte]; exact measurable_snd
  let unSnoc : (Fin (r + 2) → 𝒵) → (Fin (r + 1) → 𝒵) × 𝒵 :=
    fun w ↦ (fun j : Fin (r + 1) ↦ w j.castSucc, w (Fin.last (r + 1)))
  have hunSnoc_meas : Measurable unSnoc :=
    Measurable.prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)
      (measurable_pi_apply (Fin.last (r + 1)))
  let e : (Fin (r + 1) → 𝒵) × 𝒵 ≃ᵐ (Fin (r + 2) → 𝒵) :=
    { toFun := snoc
      invFun := unSnoc
      left_inv := fun p ↦ Prod.ext (funext fun j ↦ by
        dsimp only [snoc, unSnoc]
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]) (by dsimp only [snoc, unSnoc]; simp)
      right_inv := fun w ↦ funext fun i ↦ by
        by_cases hi : i.1 < r + 1
        · dsimp only [snoc, unSnoc]
          simp only [hi, ↓reduceDIte]; rfl
        · have hi_eq : i = Fin.last (r + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hi_eq; simp [snoc, unSnoc]
      measurable_toFun := hsnoc_meas
      measurable_invFun := hunSnoc_meas }
  let pZ_pair : (Iic r → StepCoord K 𝒴 𝒵) × 𝒵 → (Fin (r + 1) → 𝒵) × 𝒵 :=
    fun p ↦ (pZ p.1, p.2)
  have hpZ_pair : Measurable pZ_pair := (hpZ.comp measurable_fst).prodMk measurable_snd
  have hz_r2 : zLaw π ν q (r + 2) = (μr ⊗ₘ κ_mix).map (e ∘ pZ_pair) := by
    let g_step : (Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵 →
        (Iic (r + 1) → StepCoord K 𝒴 𝒵) :=
      prefixStepEquiv r (StepCoord K 𝒴 𝒵)
    let pZ_full : (Iic (r + 1) → StepCoord K 𝒴 𝒵) → (Fin (r + 2) → 𝒵) :=
      fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2
    have hpZ_full : Measurable pZ_full :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    have hcomp_full : zLaw π ν q (r + 2) =
        (μr ⊗ₘ stepKernel π ν q r).map (pZ_full ∘ g_step) := by
      rw [zLaw_def,
        show zProj (r + 2) (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) = pZ_full ∘ frestrictLe (r + 1) from rfl,
        ← Measure.map_map hpZ_full (measurable_frestrictLe (r + 1)),
        trajLaw_map_frestrictLe_succ, Measure.map_map hpZ_full (prefixStepEquiv r _).measurable]
    let proj_snd : (Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵 →
        (Iic r → StepCoord K 𝒴 𝒵) × 𝒵 := fun p ↦ (p.1, p.2.2.2)
    have hproj_snd : Measurable proj_snd :=
      measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hcomp_eq : pZ_full ∘ g_step = (e ∘ pZ_pair) ∘ proj_snd := by
      ext ⟨h, s⟩ j
      by_cases hj : j.1 < r + 1
      · simp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, snoc, hj,
          ↓reduceDIte, pZ_full, pZ, g_step, pZ_pair, proj_snd]
        exact congrArg (fun f : StepCoord K 𝒴 𝒵 ↦ f.2.2)
          (prefixStepEquiv_apply_of_le (r := r) (h, s)
            (i := ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩) (Nat.lt_succ_iff.mp hj))
      · have hj_eq : j = Fin.last (r + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hj_eq
        simp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, snoc,
          Fin.val_last, lt_self_iff_false, ↓reduceDIte, pZ_full, g_step, pZ_pair, proj_snd]
        exact congrArg (fun f : StepCoord K 𝒴 𝒵 ↦ f.2.2)
          (prefixStepEquiv_apply_last (r := r) (h, s))
    have hmap_snd : (μr ⊗ₘ stepKernel π ν q r).map proj_snd = μr ⊗ₘ κ_mix := by
      ext S hS
      rw [Measure.map_apply hproj_snd hS, Measure.compProd_apply (hproj_snd hS),
        Measure.compProd_apply hS]
      refine lintegral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      have hslice : ((stepKernel π ν q r h).map (fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2))
            (Prod.mk h ⁻¹' S) =
          κ_mix h (Prod.mk h ⁻¹' S) := by
        let A : Set 𝒵 := Prod.mk h ⁻¹' S
        have hA : MeasurableSet A := measurable_prodMk_left hS
        rw [Measure.map_apply (by fun_prop) hA, stepKernel_def, Kernel.compProd_apply
          ((by fun_prop : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) hA),
          Kernel.comap_apply]
        rw [lintegral_fintype]
        change ∑ x : Fin (K + 1),
            (((obsKernel ν q).comap Prod.snd measurable_snd) (h, x))
              (Prod.mk x ⁻¹' ((fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) ⁻¹' A)) *
              (π.effectiveCtrl r (alicePrefix r h)) {x} =
          (∑ x : Fin (K + 1), w_ctrl h x • q x) A
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx_obs :
            (obsKernel ν q x) (Prod.mk x ⁻¹' ((fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) ⁻¹' A)) =
              q x A := by
          rw [obsKernel_apply]
          have hpre : Prod.mk x ⁻¹' ((fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) ⁻¹' A) = Prod.snd ⁻¹' A :=
            rfl
          rw [hpre, Measure.prod_apply (measurable_snd hA)]
          simp_rw [show ∀ y : 𝒴, Prod.mk y ⁻¹' (Prod.snd ⁻¹' A) = A from fun _ ↦ rfl]
          simp [lintegral_const]
        change (obsKernel ν q x)
            (Prod.mk x ⁻¹' ((fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) ⁻¹' A)) *
            (π.effectiveCtrl r (alicePrefix r h)) {x} =
          (w_ctrl h x • q x) A
        rw [hx_obs, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, mul_comm]
        dsimp only [w_ctrl]
        rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
      have hset_eq : Prod.mk h ⁻¹' (proj_snd ⁻¹' S) =
          (fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2) ⁻¹' (Prod.mk h ⁻¹' S) := rfl
      rw [hset_eq, ← Measure.map_apply (by fun_prop : Measurable fun s : StepCoord K 𝒴 𝒵 ↦ s.2.2)
        (measurable_prodMk_left hS)]
      exact hslice
    rw [hcomp_full, hcomp_eq, ← Measure.map_map (e.measurable.comp hpZ_pair) hproj_snd, hmap_snd]
  have hnull_r2 : nullProdZ (q 0) (r + 2) = ((nullProdZ (q 0) (r + 1)).prod (q 0)).map e := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun j : Fin (r + 1) ↦ s j.castSucc)) ×ˢ (s (Fin.last (r + 1))) := by
      ext ⟨w, z⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, snoc]
      constructor
      · intro H
        refine ⟨fun j ↦ ?_, ?_⟩
        · simpa [j.isLt] using H j.castSucc
        · simpa using H (Fin.last (r + 1))
      · rintro ⟨H₁, H₂⟩ i
        by_cases hi : i.1 < r + 1
        · simpa [hi] using H₁ ⟨i.1, hi⟩
        · have hi_eq : i = Fin.last (r + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst hi_eq; simpa using H₂
    rw [hpre, Measure.prod_prod, nullProdZ_def, Measure.pi_pi]
    conv_rhs => rw [Fin.prod_univ_castSucc]
  rw [hz_r2, hnull_r2, ← Measure.map_map e.measurable hpZ_pair, klDiv_map_equiv]
  have hchain := klDiv_map_compProd_le_add_integral μr pZ hpZ (nullProdZ (q 0) (r + 1))
    κ_mix (q 0) B hB_nn hB_int hB_bound
  simpa only [hz_prefix] using hchain

/-- **Wang–Wornell–Zheng (2016) eq. (13)** specialized to `zLaw`:
`m * klDiv (avgMarginal (zLaw π ν q m)) (q 0) ≤ klDiv (zLaw π ν q m) (nullProdZ (q 0) m)`. -/
theorem card_mul_klDiv_avgMarginal_zLaw_le {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {m : ℕ} (hm : 0 < m) :
    (m : ℝ≥0∞) * klDiv (avgMarginal (zLaw π ν q m)) (q 0) ≤
      klDiv (zLaw π ν q m) (nullProdZ (q 0) m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa [nullProdZ_def] using
    card_mul_klDiv_avgMarginal_le_klDiv_pi (zLaw π ν q m) (q 0)

/-- Marginal distribution of Willie's observation `Z_r` at round `r : ℕ` (`r < m`) equals the
action-weighted mixture `∑ x, P(X_r = x) • q x`. -/
theorem zLaw_eval_eq_sum_action_prob {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {m : ℕ} (j : Fin m) :
    (zLaw π ν q m).map (Function.eval j) =
      ∑ x : Fin (K + 1), (((trajLaw π ν q) {ω | (ω j.1).1 = x}).toNNReal) • q x := by
  have heval_map : (zLaw π ν q m).map (Function.eval j) =
      (trajLaw π ν q).map (fun ω ↦ (ω j.1).2.2) := by
    rw [zLaw_def, Measure.map_map (measurable_pi_apply j) (measurable_zProj m)]
    rfl
  rw [heval_map]
  cases hr : j.1 with
  | zero =>
    let p₀ : (Iic 0 → StepCoord K 𝒴 𝒵) → 𝒵 :=
      fun h ↦ (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2
    have hp₀ : Measurable p₀ :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    have hfac : (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (ω 0).2.2) = p₀ ∘ frestrictLe 0 := rfl
    have heq0 : ((trajLaw π ν q).map (frestrictLe 0)).map p₀ =
        (initStepMeasure π ν q).map (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) := by
      rw [trajLaw_map_frestrictLe_zero,
        Measure.map_map hp₀ (MeasurableEquiv.piUnique _).symm.measurable]
      rfl
    rw [hfac, ← Measure.map_map hp₀ (measurable_frestrictLe 0), heq0]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, initStepMeasure_def,
      Measure.compProd_apply ((by fun_prop : Measurable fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) hs),
      lintegral_fintype, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hobs : (obsKernel ν q x) (Prod.mk x ⁻¹' ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s)) =
        q x s := by
      rw [obsKernel_apply]
      have hpre : Prod.mk x ⁻¹' ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s) = Prod.snd ⁻¹' s := rfl
      rw [hpre, Measure.prod_apply (measurable_snd hs)]
      simp_rw [show ∀ y : 𝒴, Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]
      simp [lintegral_const]
    rw [hobs, trajLaw_action_prob_eq_init, ← Measure.coe_nnreal_smul, smul_apply,
      smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), mul_comm]
  | succ r =>
    let μr : Measure (Iic r → StepCoord K 𝒴 𝒵) := (trajLaw π ν q).map (frestrictLe r)
    let p_last : (Iic (r + 1) → StepCoord K 𝒴 𝒵) → 𝒵 :=
      fun h ↦ (h ⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩).2.2
    have hp_last : Measurable p_last :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    have hfac : (fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (ω (r + 1)).2.2) =
        p_last ∘ frestrictLe (r + 1) := rfl
    rw [hfac, ← Measure.map_map hp_last (measurable_frestrictLe (r + 1)),
      trajLaw_map_frestrictLe_succ, Measure.map_map hp_last (prefixStepEquiv r _).measurable]
    let proj_z : ((Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵) → 𝒵 := fun p ↦ p.2.2.2
    have hcomp_eq : p_last ∘ prefixStepEquiv r (StepCoord K 𝒴 𝒵) = proj_z := by
      ext ⟨h, s⟩; exact congrArg (fun f : StepCoord K 𝒴 𝒵 ↦ f.2.2)
        (prefixStepEquiv_apply_last (r := r) (h, s))
    rw [hcomp_eq]
    ext s hs
    have hproj_z : Measurable proj_z := measurable_snd.comp (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply hproj_z hs, Measure.compProd_apply (hproj_z hs)]
    have h_ae : (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
        (stepKernel π ν q r h) (Prod.mk h ⁻¹' (proj_z ⁻¹' s))) =
        fun h ↦ ∑ x : Fin (K + 1),
          ((π.effectiveCtrl r (alicePrefix r h)) {x}) * q x s := by
      funext h
      rw [stepKernel_def, Kernel.compProd_apply (measurable_prodMk_left (hproj_z hs)),
        Kernel.comap_apply, lintegral_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (obsKernel ν q x) (Prod.mk x ⁻¹' (Prod.mk h ⁻¹' (proj_z ⁻¹' s))) *
          (π.effectiveCtrl r (alicePrefix r h)) {x} = _
      rw [mul_comm, obsKernel_apply]
      have hpre : Prod.mk x ⁻¹' (Prod.mk h ⁻¹' (proj_z ⁻¹' s)) = Prod.snd ⁻¹' s := rfl
      rw [hpre, Measure.prod_apply (measurable_snd hs)]
      simp_rw [show ∀ y : 𝒴, Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]
      simp [lintegral_const]
    have hm_ctrl : ∀ x : Fin (K + 1), Measurable (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
        π.effectiveCtrl r (alicePrefix r h) {x}) := fun x ↦
      (Kernel.measurable_coe (π.effectiveCtrl r) (measurableSet_singleton x)).comp
        (measurable_alicePrefix r)
    rw [h_ae, lintegral_finsetSum _ fun x _ ↦ (hm_ctrl x).mul_const (q x s)]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [lintegral_mul_const (q x s) (hm_ctrl x)]
    have hprob_x : (∫⁻ h, π.effectiveCtrl r (alicePrefix r h) {x} ∂μr) =
        (trajLaw π ν q) {ω | (ω (r + 1)).1 = x} := by
      rw [trajLaw_action_prob_eq_step π ν q r x,
        show {p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x} =
          Prod.snd ⁻¹' {x} from rfl,
        Measure.compProd_apply (measurable_snd (measurableSet_singleton x))]
      refine lintegral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [Kernel.comap_apply]
      rfl
    rw [hprob_x, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      ENNReal.coe_toNNReal (measure_ne_top _ _)]

end MarginalAndChainRule

section ConcentrationWrappers

/-- **Bernstein's inequality (upper tail)** (`(474)`): for mutually independent zero-mean
variables `U i` (`i ∈ s`) with `|U i ω| ≤ M` a.e. (`0 < M`) and `∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P ≤ V`,
`P.real {ω | μ ≤ ∑ i ∈ s, U i ω} ≤ Real.exp (-μ ^ 2 / (2 * (V + M * μ / 3)))`
for every `0 ≤ μ`. -/
theorem bernstein_sum_ge_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ι → Ω → ℝ} {s : Finset ι} {M V μ : ℝ}
    (h_indep : iIndepFun U P) (hU : ∀ i ∈ s, AEMeasurable (U i) P)
    (hmean : ∀ i ∈ s, P[U i] = 0) (hM_pos : 0 < M) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, |U i ω| ≤ M)
    (hvar : ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P ≤ V) (hμ : 0 ≤ μ) :
    P.real {ω | μ ≤ ∑ i ∈ s, U i ω} ≤ Real.exp (-μ ^ 2 / (2 * (V + M * μ / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact measureReal_le_one
  let v := ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL2 : ∀ i ∈ s, MemLp (U i) 2 P := fun i hi ↦
    MemLp.of_bound (hU i hi).aestronglyMeasurable M (by simpa using hb i hi)
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm hμ_pos]
    exact (Real.exp_pos _).le
  · have hup : ∀ i ∈ s, ∀ᵐ ω ∂P, U i ω ≤ M := fun i hi ↦ by
      filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
    have hben := h_indep.measureReal_sum_ge_le_exp_bennettRate hL2 hmean hup hM_pos hv_pos hμ
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hM_pos hv_pos hμ
    have hmono : Real.exp (-μ ^ 2 / (2 * (v + M * μ / 3))) ≤
        Real.exp (-μ ^ 2 / (2 * (V + M * μ / 3))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) ?_
      linarith
    exact hben.trans (hbern.trans hmono)

/-- **Bernstein's inequality (lower tail)** obtained from `bernstein_sum_ge_le` via `-U`. -/
theorem bernstein_sum_le_neg_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ι → Ω → ℝ} {s : Finset ι} {M V μ : ℝ}
    (h_indep : iIndepFun U P) (hU : ∀ i ∈ s, AEMeasurable (U i) P)
    (hmean : ∀ i ∈ s, P[U i] = 0) (hM_pos : 0 < M) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, |U i ω| ≤ M)
    (hvar : ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P ≤ V) (hμ : 0 ≤ μ) :
    P.real {ω | ∑ i ∈ s, U i ω ≤ -μ} ≤ Real.exp (-μ ^ 2 / (2 * (V + M * μ / 3))) := by
  have hneg_indep : iIndepFun (fun i ω ↦ -U i ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg_meas : ∀ i ∈ s, AEMeasurable (fun ω ↦ -U i ω) P := fun i hi ↦ (hU i hi).neg
  have hneg_mean : ∀ i ∈ s, P[fun ω ↦ -U i ω] = 0 := fun i hi ↦ by
    change ∫ ω, -(U i ω) ∂P = 0
    rw [integral_neg, show ∫ ω, U i ω ∂P = P[U i] from rfl, hmean i hi, neg_zero]
  have hneg_b : ∀ i ∈ s, ∀ᵐ ω ∂P, |-U i ω| ≤ M := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω; simpa using hω
  have hneg_var : ∑ i ∈ s, ∫ ω, (-U i ω) ^ 2 ∂P ≤ V := by
    simpa only [neg_sq] using hvar
  have hset : {ω | ∑ i ∈ s, U i ω ≤ -μ} = {ω | μ ≤ ∑ i ∈ s, (-U i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact bernstein_sum_ge_le hneg_indep hneg_meas hneg_mean hM_pos hneg_b hneg_var hμ

/-- **Freedman's supermartingale inequality** (corrected factor `2` in denominator relative to
`(490)`): wraps `Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`. -/
theorem freedman_supermartingale_ge_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (hL2 : ∀ n, MemLp (M n) 2 P) {C δ v : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ C) (hδ : 0 ≤ δ) (hv : 0 < v) :
    P.real {ω | ∃ n : ℕ, δ ≤ M n ω ∧ predictableQuadVariation M ℱ P n ω ≤ v} ≤
      Real.exp (-δ ^ 2 / (2 * (v + C * δ / 3))) :=
  hM.measureReal_exists_ge_and_predictableQuadVariation_le hM0 hL2 hC0 hC hδ hv

/-- **Freedman's two-sided martingale inequality**: wraps
`Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le`. -/
theorem freedman_martingale_abs_ge_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    {C δ v : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ C)
    (hδ : 0 ≤ δ) (hv : 0 < v) :
    P.real {ω | ∃ n : ℕ, δ ≤ |M n ω| ∧ predictableQuadVariation M ℱ P n ω ≤ v} ≤
      2 * Real.exp (-δ ^ 2 / (2 * (v + C * δ / 3))) :=
  hM.measureReal_exists_abs_ge_and_predictableQuadVariation_le hM0 hC0 hC hδ hv

end ConcentrationWrappers

end Papers.arxiv_2311_12176
