module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.Compressibility

import PaperLib.Probability.Moments.SquaredSubgaussianMGF
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Moments.Basic

/-!
# Variable-Size Compressibility Witnesses and Covering Counterexample

Non-vacuity witness for Section 2 (`th:compressibility`, repaired `th:covering`, `def:varComp`,
`def:compressOld`) and the counterexample disproving the subtracted-KL covering condition of
`\label{th:covering}` (`eq:ConditionRenyiSimp`, `main.tex` l. 178 & Appendix C.2 ll. 807–861).

## Main declarations

* `Papers.«arxiv-2303.05369».exists_nontrivial_compressibility_witness`.
* `Papers.«arxiv-2303.05369».erratum_covering_sub_kl_counterexample`.
-/

public section

namespace Papers.arxiv_2303_05369

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

section Witness

/-- Active `[Nontrivial Bool]` non-vacuity witness jointly satisfying
`prob_genError_le_of_isVarCompressible` (`\label{th:compressibility}`),
`isVarCompressible_of_covering` (repaired `\label{th:covering}`),
`isVarCompressible_const_iff_isFixedSizeCompressible`, `prior_kl_condition_eq`, `avgDistortion`,
`oldDistortion`, and `sqGenDistortion`. -/
theorem exists_nontrivial_compressibility_witness :
    Nontrivial Bool ∧
      (let μ : Measure Bool := uniformBoolMeasure
       let ℓ : Bool → Bool → ℝ := fun z w ↦ if w then (if z then 0 else 1) else 0
       let P : Measure ((Fin 1 → Bool) × Bool) :=
         (Measure.pi fun _ : Fin 1 ↦ μ).map (fun s ↦ (s, s 0))
       let Wh : Set Bool := Set.univ
       let R : (Fin 1 → Bool) → Bool → ℝ := fun _ w ↦ if w then Real.log 3 else Real.log (3 / 2)
       let R' : (Fin 1 → Bool) → Bool → ℝ := fun s w ↦ R s w + 1 / 4
       let Rmax' : ℝ :=
         Finset.univ.sup' Finset.univ_nonempty (fun p : (Fin 1 → Bool) × Bool ↦ R p.1 p.2) + 1 / 4
       let δ : ℝ := 1 / 2
       let ε' : ℝ := 1 / 4
       let σ : ℝ≥0 := 1 / 2
       IsVarCompressible P (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Bool))
         R' Rmax' ε' δ ∧
       P {p | Real.sqrt (4 * (σ : ℝ) ^ 2 *
           (R' p.1 p.2 + Real.log (Real.sqrt (2 * (1 : ℝ)) / δ)) / (2 * (1 : ℝ) - 1) + ε') <
           genError μ ℓ p.1 p.2} ≤ ENNReal.ofReal δ ∧
       1 - δ ≤ P.real {p | genError μ ℓ p.1 p.2 ≤
         Real.sqrt (4 * (σ : ℝ) ^ 2 *
           (R' p.1 p.2 + Real.log (Real.sqrt (2 * (1 : ℝ)) / δ)) / (2 * (1 : ℝ) - 1) + ε')} ∧
       IsFixedSizeCompressible P (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Bool))
         Rmax' ε' δ ∧
       oldDistortion μ ℓ (fun _ : Fin 1 ↦ true) true false = 1 / 2 ∧
       avgDistortion (S := Fin 1 → Bool) (fun s w wh ↦ oldDistortion μ ℓ s w wh) 1
         (fun _ _ ↦ true) (fun _ ↦ true) (fun _ ↦ false) = 1 / 2 ∧
       (klDiv (P.fst ⊗ₘ P.condKernel) (P.fst.prod μ)).toReal -
         (klDiv P (P.fst ⊗ₘ P.condKernel)).toReal =
         ∫ p, Real.log ((P.condKernel p.1).rnDeriv μ p.2).toReal ∂P) := by
  refine ⟨inferInstance, ?_⟩
  intro μ ℓ P Wh R R' Rmax' δ ε' σ
  let f : (Fin 1 → Bool) → (Fin 1 → Bool) × Bool := fun s ↦ (s, s 0)
  have hf_meas : Measurable f := measurable_id.prodMk (measurable_pi_apply 0)
  have hP_fst : P.fst = Measure.pi (fun _ : Fin 1 ↦ μ) := by
    rw [Measure.fst, show P = (Measure.pi fun _ : Fin 1 ↦ μ).map f from rfl,
      Measure.map_map measurable_fst hf_meas]
    exact Measure.map_id
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      ← Measure.fst, hP_fst, measure_univ]⟩
  have hℓ_meas : ∀ w : Bool, Measurable (fun z : Bool ↦ ℓ z w) := fun _ ↦ .of_discrete
  have hℓ_Icc : ∀ (w z : Bool), ℓ z w ∈ Set.Icc (0 : ℝ) 1 := fun w z ↦ by
    cases w <;> cases z <;> simp [ℓ]
  have hsubG : ∀ w : Bool, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ :=
    fun w ↦ by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hℓ_meas w).aemeasurable
        (ae_of_all _ (hℓ_Icc w))
      have hσ_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = σ ^ 2 := by
        dsimp [σ]; ext; push_cast; norm_num
      simp_rw [popRisk_def]; rwa [hσ_eq] at h
  have hR_nn : ∀ s w, 0 ≤ R s w := fun _ w ↦ by
    cases w <;> simp only [R, ↓reduceIte] <;> exact Real.log_nonneg (by norm_num)
  let q_base : Measure Bool := bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩
  let toWh : Bool → ↥Wh := fun b ↦ ⟨b, Set.mem_univ b⟩
  let q : Measure ↥Wh := q_base.map toWh
  have hq_prob : IsProbabilityMeasure q := ⟨by
    rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let p : Kernel (Fin 1 → Bool) ↥Wh :=
    Kernel.deterministic (fun s : Fin 1 → Bool ↦ toWh (s 0)) (Measurable.of_discrete)
  have hcov : ∀ ν ∈ gDeltaSet P δ,
      ⨅ (p' : Kernel (Fin 1 → Bool) ↥Wh) (_ : IsMarkovKernel p')
        (_ : ∫ z, sqGenDistortion μ ℓ z.1.1 z.1.2 (z.2 : Bool)
          ∂(ν ⊗ₘ (p'.comap Prod.fst measurable_fst)) ≤ (0 : ℝ))
        (q' : Measure ↥Wh) (_ : IsProbabilityMeasure q'),
        klDiv (ν.fst ⊗ₘ p') (ν.fst.prod q') ≤ ENNReal.ofReal (∫ x, R x.1 x.2 ∂ν) := by
    intro ν hν
    have : IsProbabilityMeasure ν := isProbabilityMeasure_of_mem_gDeltaSet hν
    have hν_ac : ν ≪ P := ac_of_mem_gDeltaSet hν
    have hae_diag : ∀ᵐ a ∂ν, a.2 = a.1 0 := by
      refine hν_ac.ae_le ?_
      change P {a : (Fin 1 → Bool) × Bool | a.2 = a.1 0}ᶜ = 0
      rw [show P = (Measure.pi fun _ : Fin 1 ↦ μ).map f from rfl,
        Measure.map_apply hf_meas .of_discrete]
      simp [f]
    have hdist_le : ∫ z, sqGenDistortion μ ℓ z.1.1 z.1.2 (z.2 : Bool)
        ∂(ν ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ 0 := by
      rw [Measure.integral_compProd Integrable.of_finite, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (by filter_upwards [hae_diag] with a ha
            dsimp only [p]
            rw [Kernel.comap_apply, Kernel.deterministic_apply, integral_dirac]
            simp [toWh, ha, sqGenDistortion_self])]
      simp
    have hkl_le : klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) ≤ ENNReal.ofReal (∫ x, R x.1 x.2 ∂ν) := by
      rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
      have hq_true : q {toWh true} = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
        rw [Measure.map_apply .of_discrete .of_discrete]
        have hpre : toWh ⁻¹' {toWh true} = {true} := by ext b; simp [toWh]
        rw [hpre]
        dsimp only [q_base]
        exact bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false)
          ⟨1 / 3, by norm_num, by norm_num⟩ (measurableSet_singleton true) rfl (by simp)
      have hq_false : q {toWh false} = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
        rw [Measure.map_apply .of_discrete .of_discrete]
        have hpre : toWh ⁻¹' {toWh false} = {false} := by ext b; simp [toWh]
        rw [hpre]
        dsimp only [q_base]
        have h := bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false)
          (⟨1 / 3, by norm_num, by norm_num⟩ : unitInterval)
          (measurableSet_singleton false) (by simp) rfl
        refine h.trans ?_
        congr 1
        apply NNReal.eq
        simp [unitInterval.coe_symm_eq]
        norm_num
      have hkl_s : ∀ s : Fin 1 → Bool,
          klDiv (p s) q = ENNReal.ofReal (if s 0 then Real.log 3 else Real.log (3 / 2)) := by
        intro s
        have hq_ne0 : ∀ c : ↥Wh, q {c} ≠ 0 := by
          rintro ⟨_ | _, _⟩
          · rw [show (⟨false, _⟩ : ↥Wh) = toWh false from rfl, hq_false]; simp
          · rw [show (⟨true, _⟩ : ↥Wh) = toWh true from rfl, hq_true]; simp
        rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_ne0]
        simp only [probReal_univ, add_sub_cancel_right]
        have hsum_dirac : (∑ x : ↥Wh, (p s).real {x} * Real.log ((p s).real {x} / q.real {x})) =
            Real.log (1 / q.real {toWh (s 0)}) := by
          have hdir : p s = Measure.dirac (toWh (s 0)) := by simp [p, Kernel.deterministic_apply]
          rw [hdir]
          rw [Finset.sum_eq_single (toWh (s 0))]
          · simp [measureReal_def]
          · intro b _ hb
            simp [measureReal_def, Measure.dirac_apply' _ .of_discrete, hb]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_dirac]
        cases hs0 : s 0
        · have hqr : q.real {toWh false} = 2 / 3 := by
            rw [measureReal_def, hq_false]; norm_num
          rw [hqr]; congr 1; norm_num
        · have hqr : q.real {toWh true} = 1 / 3 := by
            rw [measureReal_def, hq_true]; norm_num
          rw [hqr]; congr 1; norm_num
      have hlint : ∫⁻ s, klDiv (p s) (Kernel.const _ q s) ∂ν.fst =
          ENNReal.ofReal (∫ s, (if s 0 then Real.log 3 else Real.log (3 / 2)) ∂ν.fst) := by
        simp_rw [Kernel.const_apply, hkl_s]
        rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (ae_of_all _ fun s ↦ by cases s 0 <;> exact Real.log_nonneg (by norm_num))]
      rw [hlint]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Measure.fst, integral_map measurable_fst.aemeasurable .of_discrete]
      refine integral_congr_ae ?_
      filter_upwards [hae_diag] with x hx
      simp [R, hx]
    refine le_trans (iInf_le_of_le p (iInf_le_of_le (inferInstance : IsMarkovKernel p)
      (iInf_le_of_le hdist_le (iInf_le_of_le q (iInf_le_of_le hq_prob le_rfl))))) hkl_le
  have hcomp := isVarCompressible_of_covering (n := 1) le_rfl μ ℓ Wh ⟨true, Set.mem_univ _⟩
    hR_nn (δ := δ) (ν₁ := 1 / 4) (ν₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hcov
  have hcomp' : IsVarCompressible P (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Bool))
      R' Rmax' ε' δ := by
    simpa [R', Rmax', ε', show (0 : ℝ) + 1 / 4 = 1 / 4 by norm_num] using hcomp
  obtain ⟨htail1, htail2⟩ := prob_genError_le_of_isVarCompressible (n := 1) le_rfl hP_fst hℓ_meas
    hsubG hcomp'
  have hfixed : IsFixedSizeCompressible P
      (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Bool)) Rmax' ε' δ := by
    rw [← isVarCompressible_const_iff_isFixedSizeCompressible]
    obtain ⟨hδ_pos, -, -, book, hbook⟩ := isVarCompressible_iff.mp hcomp'
    rw [isVarCompressible_iff]
    refine ⟨hδ_pos, fun _ _ ↦ ?_, fun _ _ ↦ le_rfl, book, fun ν hν ↦ ?_⟩
    · dsimp only [Rmax']
      calc (0 : ℝ) ≤ R (fun _ ↦ false) false + 1 / 4 := by linarith [hR_nn (fun _ ↦ false) false]
        _ ≤ _ := by
          gcongr
          exact Finset.le_sup' (fun p : (Fin 1 → Bool) × Bool ↦ R p.1 p.2)
            (Finset.mem_univ ((fun _ ↦ false), false))
    · filter_upwards [hbook ν hν] with m hm
      refine (measure_mono fun x hx ↦ ?_).trans hm
      intro j hj1 hje1 hje2
      refine hx j hj1 ?_ hje2
      refine hje1.trans (Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ ?_))
      dsimp only [R', Rmax']
      gcongr
      exact Finset.le_sup' (fun p : (Fin 1 → Bool) × Bool ↦ R p.1 p.2) (Finset.mem_univ (x i))
  have hpop_true : popRisk μ ℓ true = 1 / 2 := by
    rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [ℓ, μ, Measure.real, smul_eq_mul]
  have hpop_false : popRisk μ ℓ false = 0 := by
    rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [ℓ, μ, Measure.real, smul_eq_mul]
  have hold : oldDistortion μ ℓ (fun _ : Fin 1 ↦ true) true false = 1 / 2 := by
    rw [oldDistortion_def, genError_def, genError_def, hpop_true, hpop_false]
    simp [empRisk_def, ℓ]
  have havg : avgDistortion (S := Fin 1 → Bool) (fun s w wh ↦ oldDistortion μ ℓ s w wh) 1
      (fun _ _ ↦ true) (fun _ ↦ true) (fun _ ↦ false) = 1 / 2 := by
    rw [avgDistortion_def]
    simp [hold]
  have hP_ac : ∀ s : Fin 1 → Bool, P.condKernel s ≪ μ := fun s ↦
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
      cases b <;> simp [μ]
  have hprior := prior_kl_condition_eq hP_ac
    (self_mem_gDeltaSet P (δ := δ) (by norm_num) (by norm_num))
  exact ⟨hcomp', by simpa using htail1, by simpa using htail2, hfixed, hold, havg, hprior⟩

/-- **Erratum counterexample for `\label{th:covering}` eq. `(7)` (`\label{eq:ConditionRenyiSimp}`,
`main.tex` l. 178 & Appendix C.2 ll. 807–861)**: subtracting `D_{KL}(ν_{S,W} ‖ P_{W|S} ν_S)` on the
left-hand side of the covering-rate inequality allows both the exact distortion constraint
(`eq:tailDistortionSimp`, `≤ 0`) and the subtracted KL inequality (`eq:ConditionRenyiSimp`, `≤ 0`)
to hold at `R ≡ 0, ε = 0` on the same alphabet `Wh = Set.univ : Set (Fin 3)` for an independent
`Fin 3` product distribution `P = μ^{⊗ 1} ⊗ Unif(Fin 3)`, while failing `(1/20, 1/100, 1/100)`-
variable-size compressibility (`R + ν₁, ε + ν₂, δ` with `ν₁ = 1/20, ν₂ = 1/100`). -/
theorem erratum_covering_sub_kl_counterexample :
    let μ : Measure (Fin 3) :=
      (1 / 3 : ℝ≥0) • Measure.dirac 0 + (1 / 3 : ℝ≥0) • Measure.dirac 1 +
        (1 / 3 : ℝ≥0) • Measure.dirac 2
    let ℓ : Fin 3 → Fin 3 → ℝ := fun z w ↦ if z = w then 1 else 0
    let P : Measure ((Fin 1 → Fin 3) × Fin 3) := (Measure.pi fun _ : Fin 1 ↦ μ).prod μ
    let Wh : Set (Fin 3) := Set.univ
    (∀ ν ∈ gDeltaSet P (1 / 100), ∀ [IsFiniteMeasure ν],
      ∃ (p : Kernel (Fin 1 → Fin 3) ↥Wh) (q : Measure ↥Wh),
        IsMarkovKernel p ∧ IsProbabilityMeasure q ∧
        ∫ z, sqGenDistortion μ ℓ z.1.1 z.1.2 (z.2 : Fin 3)
          ∂(ν ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ 0 ∧
        klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) ≠ ⊤ ∧
        klDiv ν (ν.fst ⊗ₘ P.condKernel) ≠ ⊤ ∧
        ((klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) : ℝ≥0∞) : EReal) -
          ((klDiv ν (ν.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) ≤ 0) ∧
    ¬ IsVarCompressible P
        (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Fin 3))
        (fun _ _ ↦ 1 / 20) (1 / 20) (1 / 100) (1 / 100) := by
  intro μ ℓ P Wh
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, measure_univ, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    norm_cast; norm_num⟩
  have hμ_sing : ∀ a : Fin 3, μ {a} = (1 / 3 : ℝ≥0∞) := fun a ↦ by
    fin_cases a <;> simp [μ, ENNReal.smul_def, smul_eq_mul]
  let P_S : Measure (Fin 1 → Fin 3) := Measure.pi fun _ : Fin 1 ↦ μ
  have hP_fst : P.fst = P_S := Measure.fst_prod
  have hP_comp : P = P.fst ⊗ₘ Kernel.const (Fin 1 → Fin 3) μ := by
    rw [Measure.compProd_const, hP_fst]
  refine ⟨fun ν hν _ ↦ ?_, fun hcomp ↦ ?_⟩
  · have : IsProbabilityMeasure ν := isProbabilityMeasure_of_mem_gDeltaSet hν
    let eEquiv : Fin 3 ≃ᵐ ↥Wh := (MeasurableEquiv.Set.univ (Fin 3)).symm
    let p : Kernel (Fin 1 → Fin 3) ↥Wh := ν.condKernel.map eEquiv
    let q : Measure ↥Wh := μ.map eEquiv
    have hp_mk : IsMarkovKernel p := ⟨fun _ ↦ ⟨by
      rw [Kernel.map_apply _ eEquiv.measurable,
        Measure.map_apply eEquiv.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
    have hq_prob : IsProbabilityMeasure q := ⟨by
      rw [Measure.map_apply eEquiv.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_comp : ν = ν.fst ⊗ₘ ν.condKernel := (ν.disintegrate ν.condKernel).symm
    let pComap : Kernel ((Fin 1 → Fin 3) × Fin 3) ↥Wh := p.comap Prod.fst measurable_fst
    have hdist : ∫ z, sqGenDistortion μ ℓ z.1.1 z.1.2 (z.2 : Fin 3)
        ∂(ν ⊗ₘ pComap) = 0 := by
      simp_rw [sqGenDistortion_def, Measure.integral_compProd Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite]
      have hfib : ∀ x : (Fin 1 → Fin 3) × Fin 3,
          ∫ wh : ↥Wh, genError μ ℓ x.1 (wh : Fin 3) ^ 2 ∂(pComap x) =
            ∫ w : Fin 3, genError μ ℓ x.1 w ^ 2 ∂(ν.condKernel x.1) := fun x ↦ by
        dsimp only [pComap]
        rw [Kernel.comap_apply, Kernel.map_apply _ eEquiv.measurable,
          MeasureTheory.integral_map_equiv eEquiv]; rfl
      simp only [integral_const, probReal_univ, one_smul, hfib]
      nth_rw 1 2 [hν_comp]
      simp only [Measure.integral_compProd Integrable.of_finite, integral_const, probReal_univ,
        one_smul, sub_self]
    have hcond_eq : klDiv ν (ν.fst ⊗ₘ P.condKernel) = klDiv ν (ν.fst.prod μ) := by
      have h1 : klDiv ν (ν.fst ⊗ₘ P.condKernel) =
          ∫⁻ s, klDiv (ν.condKernel s) (P.condKernel s) ∂ν.fst := by
        nth_rw 1 [hν_comp]; rw [TauCeti.klDiv_compProd_right]
      have h2 : klDiv ν (ν.fst.prod μ) = ∫⁻ s, klDiv (ν.condKernel s) μ ∂ν.fst := by
        nth_rw 1 [hν_comp]; rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
        simp [Kernel.const_apply]
      rw [h1, h2]; refine lintegral_congr_ae ?_
      have hP_cond : ∀ᵐ s ∂P.fst, P.condKernel s = μ := by
        filter_upwards [eq_condKernel_of_measure_eq_compProd (Kernel.const (Fin 1 → Fin 3) μ)
          hP_comp] with s hs; rw [← hs, Kernel.const_apply]
      filter_upwards [(ac_of_mem_gDeltaSet hν).map measurable_fst hP_cond] with s hs; rw [hs]
    have hkl_le : klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) ≤ klDiv ν (ν.fst ⊗ₘ P.condKernel) := by
      rw [hcond_eq, show klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) = ∫⁻ s, klDiv (p s) q ∂ν.fst by
        rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]; simp [Kernel.const_apply],
        show klDiv ν (ν.fst.prod μ) = ∫⁻ s, klDiv (ν.condKernel s) μ ∂ν.fst by
          nth_rw 1 [hν_comp]; rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
          simp [Kernel.const_apply]]
      refine lintegral_mono fun s ↦ ?_
      rw [Kernel.map_apply _ eEquiv.measurable]
      exact klDiv_map_le (ν.condKernel s) μ eEquiv.measurable
    have hν_ac_prod : ν ≪ ν.fst.prod μ := fun A hA0 ↦ by
      classical
      conv_lhs => rw [show A = ⋃ x ∈ A.toFinset, ({x} : Set _) from by ext x; simp]
      rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        fun x _ ↦ MeasurableSet.singleton x]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hprod0 : (ν.fst.prod μ) {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hx)) hA0
      have hfst0 : ν.fst {x.1} = 0 := by
        rw [show ({x} : Set ((Fin 1 → Fin 3) × Fin 3)) = {x.1} ×ˢ {x.2} from by ext y; simp,
          Measure.prod_prod, hμ_sing, mul_eq_zero] at hprod0
        exact hprod0.resolve_right (by norm_num)
      refine measure_mono_null (fun y hy ↦ ?_)
        (by rwa [← Measure.map_apply measurable_fst (.singleton x.1)])
      rw [Set.mem_singleton_iff] at hy
      exact Set.mem_preimage.mpr (by rw [hy]; rfl)
    have hkl_right_ne_top : klDiv ν (ν.fst ⊗ₘ P.condKernel) ≠ ⊤ := by
      rw [hcond_eq]; exact klDiv_ne_top hν_ac_prod Integrable.of_finite
    have hkl_left_ne_top : klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) ≠ ⊤ :=
      ne_top_of_le_ne_top hkl_right_ne_top hkl_le
    refine ⟨p, q, hp_mk, hq_prob, hdist.le, hkl_left_ne_top, hkl_right_ne_top, ?_⟩
    rw [← EReal.coe_ennreal_toReal hkl_left_ne_top, ← EReal.coe_ennreal_toReal hkl_right_ne_top,
      ← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos]
    exact ENNReal.toReal_mono hkl_right_ne_top hkl_le
  · classical
    obtain ⟨-, -, -, book, hbook⟩ := isVarCompressible_iff.mp hcomp
    have hpop : ∀ w : Fin 3, popRisk μ ℓ w = 1 / 3 := fun w ↦ by
      rw [popRisk_def, integral_fintype Integrable.of_finite]
      fin_cases w <;> simp [ℓ, μ, Measure.real, smul_eq_mul]
    have hsq : ∀ (s : Fin 1 → Fin 3) (w wh : Fin 3), sqGenDistortion μ ℓ s w wh =
        (if s 0 = w then 4 / 9 else 1 / 9) - (if s 0 = wh then 4 / 9 else 1 / 9) := by
      intro s w wh
      rw [sqGenDistortion_def, genError_def, genError_def, hpop w, hpop wh]
      simp only [empRisk_def, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, ℓ]; split_ifs <;> norm_num
    obtain ⟨m, hm_le, hm100⟩ := ((hbook 1 zero_lt_one).and (Filter.eventually_ge_atTop 100)).exists
    let qN : ℕ := m / 10
    have hqN10 : 10 ≤ qN := by omega
    let Qm : Measure (Fin m → (Fin 1 → Fin 3) × Fin 3) := Measure.pi fun _ : Fin m ↦ P
    let E_all : Set (Fin m → (Fin 1 → Fin 3) × Fin 3) := {x | ∀ i : Fin m, (x i).2 = (x i).1 0}
    have hQm_card : ∀ S : Set (Fin m → (Fin 1 → Fin 3) × Fin 3),
        Qm S = (S.toFinset.card : ℝ≥0∞) * (1 / 9 : ℝ≥0∞) ^ m := fun S ↦ by
      have hsing : ∀ x : Fin m → (Fin 1 → Fin 3) × Fin 3, Qm {x} = (1 / 9 : ℝ≥0∞) ^ m := fun x ↦ by
        rw [Measure.pi_singleton]
        have hP1 : ∀ y : (Fin 1 → Fin 3) × Fin 3, P {y} = (1 / 9 : ℝ≥0∞) := fun y ↦ by
          rw [show ({y} : Set _) = {y.1} ×ˢ {y.2} from by ext z; simp]
          dsimp only [P]; rw [Measure.prod_prod, hμ_sing]
          rw [show P_S {y.1} = 1 / 3 by
            rw [show ({y.1} : Set (Fin 1 → Fin 3)) = Set.univ.pi fun i ↦ {y.1 i} from by
              ext z; simp [funext_iff], Measure.pi_pi, Fin.prod_univ_one, hμ_sing]]
          rw [show (1 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) = (1 / 9 : ℝ≥0∞) by
            rw [show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) from by
                rw [ENNReal.ofReal_div_of_pos (by norm_num),
                  ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
              ← ENNReal.ofReal_mul (by norm_num), show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num,
              ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
        simp [hP1]
      conv_lhs => rw [show S = ⋃ x ∈ S.toFinset, ({x} : Set _) from by ext x; simp]
      rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        fun x _ ↦ MeasurableSet.singleton x]; simp [hsing]
    have hE_card : E_all.toFinset.card = 3 ^ m := by
      rw [show (3 ^ m : ℕ) = (Finset.univ : Finset (Fin m → Fin 3)).card by simp]
      refine Finset.card_bij (fun x _ i ↦ (x i).1 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ h12
        simp only [Set.mem_toFinset, E_all, Set.mem_ofPred_eq] at hx₁ hx₂
        exact funext fun i ↦
          let hi : (x₁ i).1 0 = (x₂ i).1 0 := congrFun h12 i
          Prod.ext (funext fun j ↦ by fin_cases j; exact hi)
            ((hx₁ i).trans (hi.trans (hx₂ i).symm))
      · intro s _; exact ⟨fun i ↦ (fun _ ↦ s i, s i), by simp [E_all], rfl⟩
    let covSet : ℕ → Set (Fin m → (Fin 1 → Fin 3) × Fin 3) := fun j ↦
      {x | avgDistortion (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Fin 3))
        m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j) ≤ 1 / 100}
    have hcov_card : ∀ j : ℕ,
        (E_all ∩ covSet j).toFinset.card * 100 ^ (9 * qN) ≤ 102 ^ 9 * (102 ^ 10) ^ qN := by
      intro j
      let filt := Finset.univ.filter fun s : Fin m → Fin 3 ↦
        9 * qN ≤ (Finset.univ.filter fun i : Fin m ↦ s i = (book m j i : Fin 3)).card
      have hinj : (E_all ∩ covSet j).toFinset.card ≤ filt.card := by
        refine Finset.card_le_card_of_injOn (fun x i ↦ (x i).1 0) (fun x hx ↦ ?_) ?_
        · simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_inter_iff, E_all, covSet,
            Set.mem_ofPred_eq] at hx ⊢
          rw [avgDistortion_def] at hx
          let k : ℕ := (Finset.univ.filter fun i : Fin m ↦ (x i).1 0 = (book m j i : Fin 3)).card
          have hsum_eq : ∑ i : Fin m, sqGenDistortion μ ℓ (x i).1 (x i).2 (book m j i : Fin 3) =
              (m : ℝ) / 3 - (1 / 3 : ℝ) * (k : ℝ) := by
            have hterm : ∀ i : Fin m, sqGenDistortion μ ℓ (x i).1 (x i).2 (book m j i : Fin 3) =
                1 / 3 - (1 / 3 : ℝ) * if (x i).1 0 = (book m j i : Fin 3) then 1 else 0 :=
              fun i ↦ by rw [hsq, (hx.1 i).symm]; simp only [↓reduceIte]; split_ifs <;> norm_num
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, k]; ring
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_left (hsum_eq ▸ hx.2) hm_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
          have hk_nat : 90 * qN ≤ 10 * k := by
            have hkr : (90 * qN : ℝ) ≤ 10 * (k : ℝ) := by
              have hmq : (10 * qN : ℝ) ≤ m := by exact_mod_cast (by omega : 10 * qN ≤ m)
              linarith
            exact_mod_cast hkr
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 9 * qN ≤ k; omega⟩)
        · intro x₁ hx₁ x₂ hx₂ h12
          simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_inter_iff, E_all,
            Set.mem_ofPred_eq] at hx₁ hx₂
          exact funext fun i ↦
            let hi : (x₁ i).1 0 = (x₂ i).1 0 := congrFun h12 i
            Prod.ext (funext fun r ↦ by fin_cases r; exact hi)
              ((hx₁.1 i).trans (hi.trans (hx₂.1 i).symm))
      have hwt : filt.card * 100 ^ (9 * qN) ≤ 102 ^ m := by
        have hsum_wt : (∑ s : Fin m → Fin 3,
            ∏ i : Fin m, (if s i = (book m j i : Fin 3) then (100 : ℕ) else 1)) = 102 ^ m := by
          rw [← Fintype.prod_sum (fun i c ↦ if c = (book m j i : Fin 3) then (100 : ℕ) else 1)]
          have hc : ∀ w : Fin 3, (∑ c : Fin 3, (if c = w then (100 : ℕ) else 1)) = 102 :=
            fun w ↦ by fin_cases w <;> decide
          simp [hc]
        calc filt.card * 100 ^ (9 * qN)
            = ∑ _ ∈ filt, 100 ^ (9 * qN) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ s ∈ filt, 100 ^ (Finset.univ.filter fun i : Fin m ↦
                s i = (book m j i : Fin 3)).card := Finset.sum_le_sum fun s hs ↦
              Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hs).2
          _ ≤ ∑ s : Fin m → Fin 3,
                ∏ i : Fin m, (if s i = (book m j i : Fin 3) then (100 : ℕ) else 1) := by
              have hprod_eq : ∀ s : Fin m → Fin 3,
                  (∏ i : Fin m, if s i = (book m j i : Fin 3) then (100 : ℕ) else 1) =
                    100 ^ (Finset.univ.filter fun i : Fin m ↦
                      s i = (book m j i : Fin 3)).card := fun s ↦ by
                simp [Finset.prod_ite]
              simp_rw [hprod_eq]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = 102 ^ m := hsum_wt
      calc (E_all ∩ covSet j).toFinset.card * 100 ^ (9 * qN)
          ≤ filt.card * 100 ^ (9 * qN) := Nat.mul_le_mul_right _ hinj
        _ ≤ 102 ^ m := hwt
        _ ≤ 102 ^ (10 * qN + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 102 ^ 9 * (102 ^ 10) ^ qN := by rw [pow_add, pow_mul]; ring
    let N : ℕ := Nat.floor (Real.exp ((m : ℝ) * (1 / 20)))
    let U_bad : Set (Fin m → (Fin 1 → Fin 3) × Fin 3) :=
      ⋃ j ∈ Finset.Icc 1 N, (E_all ∩ covSet j)
    have hU_card : 2 * U_bad.toFinset.card ≤ 3 ^ m := by
      have hN_le : N ≤ 2 ^ (qN + 1) := by
        have hm' : (m : ℝ) ≤ 10 * ((qN + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m ≤ 10 * (qN + 1))
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have h2 := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp h1
          simpa using h2
        have hN_r : (N : ℝ) ≤ ((2 ^ (qN + 1) : ℕ) : ℝ) := by
          calc (N : ℝ) ≤ Real.exp ((m : ℝ) * (1 / 20)) := Nat.floor_le (Real.exp_pos _).le
            _ ≤ Real.exp (((qN + 1 : ℕ) : ℝ) * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (1 / 2)) ^ (qN + 1) := by
                rw [mul_comm, ← Real.exp_nat_mul]; simp [mul_comm]
            _ ≤ (2 : ℝ) ^ (qN + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half _
            _ = ((2 ^ (qN + 1) : ℕ) : ℝ) := by push_cast; rfl
        exact_mod_cast hN_r
      have hU_bi :
          U_bad.toFinset.card ≤ ∑ j ∈ Finset.Icc 1 N, (E_all ∩ covSet j).toFinset.card := by
        rw [show U_bad.toFinset =
              (Finset.Icc 1 N).biUnion fun j ↦ (E_all ∩ covSet j).toFinset from by
          ext x
          simp only [Set.mem_toFinset, U_bad, Set.mem_iUnion, Finset.mem_biUnion,
            Finset.mem_Icc, Set.mem_inter_iff, exists_prop]]
        exact Finset.card_biUnion_le
      have hmul_le : 2 * U_bad.toFinset.card * 100 ^ (9 * qN) ≤ 3 ^ m * 100 ^ (9 * qN) := by
        have h200 : 4 * 102 ^ 9 ≤ 200 ^ qN :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hqN10)
        calc 2 * U_bad.toFinset.card * 100 ^ (9 * qN)
            ≤ 2 * (∑ j ∈ Finset.Icc 1 N, (E_all ∩ covSet j).toFinset.card) * 100 ^ (9 * qN) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hU_bi)
          _ = ∑ j ∈ Finset.Icc 1 N, 2 * ((E_all ∩ covSet j).toFinset.card * 100 ^ (9 * qN)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ N * (2 * (102 ^ 9 * (102 ^ 10) ^ qN)) := by
              refine (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left 2 (hcov_card j)).trans_eq ?_
              simp [Nat.card_Icc]
          _ ≤ 2 ^ (qN + 1) * (2 * (102 ^ 9 * (102 ^ 10) ^ qN)) := Nat.mul_le_mul_right _ hN_le
          _ = (4 * 102 ^ 9) * (2 * 102 ^ 10) ^ qN := by rw [pow_succ', mul_pow]; ring
          _ ≤ 200 ^ qN * (2 * 102 ^ 10) ^ qN := Nat.mul_le_mul_right _ h200
          _ = (200 * (2 * 102 ^ 10)) ^ qN := (mul_pow _ _ _).symm
          _ ≤ (3 ^ 10 * 100 ^ 9) ^ qN := Nat.pow_le_pow_left (by norm_num) qN
          _ = 3 ^ (10 * qN) * 100 ^ (9 * qN) := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ 3 ^ m * 100 ^ (9 * qN) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)
    have hrem_card : 3 ^ m ≤ 2 * (E_all \ U_bad).toFinset.card := by
      have h1 := Finset.card_sdiff_add_card_inter E_all.toFinset U_bad.toFinset
      have h2 : E_all.toFinset \ U_bad.toFinset = (E_all \ U_bad).toFinset := by ext x; simp
      have h3 : (E_all.toFinset ∩ U_bad.toFinset).card ≤ U_bad.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [h2] at h1; omega
    have hrem_sub : E_all \ U_bad ⊆ {x : Fin m → (Fin 1 → Fin 3) × Fin 3 | ∀ j : ℕ, 1 ≤ j →
        (j : ℝ) ≤ Real.exp (∑ i : Fin m, (1 / 20 : ℝ)) →
        (j : ℝ) ≤ Real.exp ((m : ℝ) * (1 / 20)) →
        (1 / 100 : ℝ) < avgDistortion
          (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : Fin 3))
          m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)} := by
      rintro x ⟨hxE, hxU⟩ j hj1 _ hj_exp; by_contra hnot; push Not at hnot
      exact hxU (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hj1, Nat.le_floor hj_exp⟩) ⟨hxE, hnot⟩)
    have htail_le : ENNReal.ofReal (((E_all \ U_bad).toFinset.card : ℝ) * (1 / 9 : ℝ) ^ m) ≤
        ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / (1 / 100)) - 1)))) := by
      have h19 : (1 / 9 : ℝ≥0∞) = ENNReal.ofReal (1 / 9) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h19_eq : ENNReal.ofReal (((E_all \ U_bad).toFinset.card : ℝ) * (1 / 9 : ℝ) ^ m) =
          Qm (E_all \ U_bad) := by
        rw [hQm_card, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ← h19]
        convert rfl
      exact h19_eq ▸ (measure_mono hrem_sub).trans hm_le
    have hreal_le : ((E_all \ U_bad).toFinset.card : ℝ) * (1 / 9 : ℝ) ^ m ≤
        (Real.exp 1 / 100) ^ m := by
      have hle' := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1 htail_le
      refine hle'.trans_eq ?_
      rw [show (1 / (1 / 100 : ℝ)) = 100 by norm_num,
        show -((m : ℝ) * (Real.log 100 - 1)) = (m : ℝ) * -(Real.log 100 - 1) by ring,
        Real.exp_nat_mul, neg_sub, Real.exp_sub, Real.exp_log (by norm_num)]
    have hexp1_le : Real.exp 1 ≤ 4 := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).mp
      (calc (4 : ℝ)⁻¹ = (1 / 2) ^ 2 := by norm_num
        _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
          gcongr; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_nat_mul]; norm_num [Real.exp_neg])
    have hpow25 : (Real.exp 1 / 100) ^ m ≤ (1 / 25 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have h3m_le : (1 / 3 : ℝ) ^ m ≤ 2 * (1 / 25 : ℝ) ^ m := by
      have hrem_r : ((3 : ℝ) ^ m) ≤ 2 * ((E_all \ U_bad).toFinset.card : ℝ) := by
        exact_mod_cast hrem_card
      calc (1 / 3 : ℝ) ^ m = (3 : ℝ) ^ m * (1 / 9 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ 2 * (((E_all \ U_bad).toFinset.card : ℝ) * (1 / 9 : ℝ) ^ m) := by
            have : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ m := by positivity
            linarith [mul_le_mul_of_nonneg_right hrem_r this]
        _ ≤ 2 * (1 / 25 : ℝ) ^ m := by linarith
    have hpow2 : 2 * (1 / 25 : ℝ) ^ m < (1 / 3 : ℝ) ^ m := by
      rw [show m = (m - 1) + 1 by omega, pow_succ', pow_succ']
      have h1 : (1 / 25 : ℝ) ^ (m - 1) ≤ (1 / 3 : ℝ) ^ (m - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (m - 1)
      have h2 : (0 : ℝ) < (1 / 3 : ℝ) ^ (m - 1) := by positivity
      linarith
    linarith

end Witness

end Papers.arxiv_2303_05369
