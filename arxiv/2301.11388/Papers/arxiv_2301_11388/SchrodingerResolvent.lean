module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.SchrodingerOperator
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Integral Resolvents, Krein Formula, and Resolvent Set

Constructs the bounded Dirichlet and Krein resolvent integral operators on `HalfLineL2` and
`TwoEdgeL2` via `TauCeti.integralOperatorLp`, proves `LinearPMap.IsResolventAt` for both
`schrodingerOpD` and `schrodingerOpA`, and establishes the full upper-half-plane resolvent-set
characterization `mem_resolventSet_schrodingerOpA_iff`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2301_11388

/-! ### Section 3: Bounded Integral Resolvents, Krein Formula, and Resolvent Set -/
private lemma lintegral_exp_neg_abs_le {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-α * |x - y|)) ∂halfLineMeasure ≤ ENNReal.ofReal (2 / α) := by
  have h1I : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * (x - y))) (Ioc 0 x) volume :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-α * (x - y))).integrableOn_Ioc
  have h1 : ∫ y in Ioc 0 x, Real.exp (-α * (x - y)) ≤ 1 / α := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (-α * (x - t)) / α) (fun y _ ↦
        (((Real.hasDerivAt_exp _).comp y (((hasDerivAt_const y x).sub
          (hasDerivAt_id y)).const_mul (-α))).div_const α).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; field_simp [hα.ne']; ring))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr h1I)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    linarith [div_nonneg (Real.exp_nonneg (-α * x)) hα.le]
  have hrew : (fun y : ℝ ↦ Real.exp (-α * (y - x))) =
      fun y ↦ Real.exp (α * x) * Real.exp ((-α) * y) :=
    funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
  have h2I : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * (y - x))) (Ioi x) volume :=
    hrew ▸ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) x).const_mul _
  have h2 : ∫ y in Ioi x, Real.exp (-α * (y - x)) = 1 / α := by
    rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) x,
      show Real.exp (α * x) * (-Real.exp (-α * x) / -α) =
        (Real.exp (α * x) * Real.exp (-α * x)) / α by ring, ← Real.exp_add]; simp
  have hu : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
  have ha1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * |x - y|)) (Ioc 0 x) volume :=
    h1I.congr_fun (fun _ hy ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]) measurableSet_Ioc
  have ha2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * |x - y|)) (Ioi x) volume :=
    h2I.congr_fun (fun _ hy ↦ by rw [abs_of_neg (sub_neg.mpr hy), neg_sub]) measurableSet_Ioi
  rw [halfLineMeasure_def, ← ofReal_integral_eq_lintegral_ofReal (hu ▸ ha1.union ha2)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hu, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ha1 ha2,
    setIntegral_congr_fun measurableSet_Ioc fun _ hy ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hy.2)],
    setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ by rw [abs_of_neg (sub_neg.mpr hy), neg_sub],
    h2]; linarith [h1, show 1 / α + 1 / α = 2 / α by ring]
private structure GreenBaseSol (V : ℝ → ℝ) (ζ : ℂ) (φ φ' : ℝ → ℂ) : Prop where
  sol : CaratheodorySol V (ζ ^ 2) φ φ'
  ex_bound : ∃ C ≥ 0, ∀ x, 0 ≤ x → ‖φ x‖ ≤ C * Real.exp (ζ.im * x)
  wronskian_ne : wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0 ≠ 0
private lemma greenKernel_aestronglyMeasurable {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ}
    (hV : IsL1Potential V) (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') :
    let W := wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0
    AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
      dirichletKernel (halfLineJost V ζ) φ W x y • ContinuousLinearMap.id ℂ ℂ)
      (halfLineMeasure.prod halfLineMeasure) := by
  dsimp only; set θ := halfLineJost V ζ; set W := wronskian θ (halfLineJostDeriv V ζ) φ φ' 0
  have hms : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hθC := continuousOn_halfLineJost hV hζ
  have hsm : Continuous fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ ℂ :=
    continuous_id.smul continuous_const
  refine hsm.comp_aestronglyMeasurable ?_; rw [halfLineMeasure_def, Measure.prod_restrict]
  refine (AEStronglyMeasurable.piecewise
    (measurableSet_le measurable_fst measurable_snd).nullMeasurableSet
    ((((hφ.sol.cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le).mul
      (hθC.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)).div_const
      W).aestronglyMeasurable hms).restrict
    ((((hθC.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le).mul
      (hφ.sol.cont.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦
        hp.2.le)).div_const W).aestronglyMeasurable hms).restrict).congr (ae_of_all _ fun p ↦ by
        by_cases h : p.1 ≤ p.2 <;> simp [Set.piecewise, dirichletKernel_def, h, θ])
private lemma greenKernel_schur {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') :
    let W := wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0
    let K := fun x y : ℝ ↦ dirichletKernel (halfLineJost V ζ) φ W x y • ContinuousLinearMap.id ℂ ℂ
    ∃ A : ℝ≥0, (∀ᵐ x ∂halfLineMeasure, ∫⁻ y, ‖K x y‖ₑ ∂halfLineMeasure ≤ A) ∧
      (∀ᵐ y ∂halfLineMeasure, ∫⁻ x, ‖K x y‖ₑ ∂halfLineMeasure ≤ A) := by
  dsimp only; set θ := halfLineJost V ζ; set W := wronskian θ (halfLineJostDeriv V ζ) φ φ' 0
  obtain ⟨Cφ, hCφ, hφ_bd⟩ := hφ.ex_bound
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hζ ((le_abs_self _).trans (Complex.abs_im_le_norm ζ))
  set Cθ := Real.exp (tailL1 V 0 / ‖ζ‖); set M := Cφ * Cθ / ‖W‖; have hM : 0 ≤ M := by positivity
  have hk_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      ‖dirichletKernel θ φ W x y‖ ≤ M * Real.exp (-ζ.im * |x - y|) := by
    have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
        ‖dirichletKernel θ φ W x y‖ ≤ M * Real.exp (-ζ.im * (y - x)) := fun {x y} hx hxy ↦ by
      rw [dirichletKernel_of_le θ φ W hxy, norm_div, norm_mul]
      have hθy : ‖θ y‖ ≤ Cθ * Real.exp (-ζ.im * y) := by
        rw [mul_comm]; exact (norm_halfLineJost_le hV hζ (le_trans hx hxy)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (tailL1_antitone hV le_rfl (le_trans hx hxy)) hζ_pos.le)) (Real.exp_nonneg _))
      exact (div_le_div_of_nonneg_right (mul_le_mul (hφ_bd x hx) hθy (norm_nonneg _)
        (by positivity)) (norm_nonneg W)).trans_eq (by
          rw [show Real.exp (-ζ.im * (y - x)) = Real.exp (ζ.im * x) * Real.exp (-ζ.im * y) by
            rw [← Real.exp_add]; congr 1; ring]; ring)
    intro x y hx hy; rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle hx hxy
    · rw [dirichletKernel_symm, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle hy hyx
  set A : ℝ≥0 := ⟨M * (2 / ζ.im), by positivity⟩
  have hrow : ∀ᵐ x ∂halfLineMeasure,
      ∫⁻ y, ‖dirichletKernel θ φ W x y • ContinuousLinearMap.id ℂ ℂ‖ₑ ∂halfLineMeasure ≤ A := by
    rw [halfLineMeasure_def, ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    refine (lintegral_mono_ae
      (g := fun y ↦ ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-ζ.im * |x - y|))) ?_).trans ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with y hy
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; exact hk_le hx.le hy.le)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hli : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ζ.im * |x - y|)) ∂volume ≤
          ENNReal.ofReal (2 / ζ.im) := by
        simpa only [halfLineMeasure_def] using lintegral_exp_neg_abs_le hζ hx.le
      exact (mul_le_mul_of_nonneg_left hli zero_le).trans_eq
        (by rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl)
  exact ⟨A, hrow,
    hrow.mono fun _ hy ↦ (lintegral_congr fun _ ↦ by rw [dirichletKernel_symm]).trans_le hy⟩
private noncomputable def greenOpAux {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') : HalfLineL2 →L[ℂ] HalfLineL2 :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let hS := (greenKernel_schur hV hζ hφ).choose_spec
  TauCeti.integralOperatorLp (fun x y : ℝ ↦ dirichletKernel (halfLineJost V ζ) φ
    (wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0) x y •
    ContinuousLinearMap.id ℂ ℂ) 2 (greenKernel_aestronglyMeasurable hV hζ hφ) hS.1 hS.2
private lemma greenOpAux_ae_eq {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') (f : HalfLineL2) :
    (greenOpAux hV hζ hφ f : ℝ → ℂ) =ᵐ[halfLineMeasure] dirichletIntegral (halfLineJost V ζ) φ
      (wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0) (f : ℝ → ℂ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hS := (greenKernel_schur hV hζ hφ).choose_spec
  have hcoe := TauCeti.coeFn_integralOperatorLp (p := 2)
    (hK := greenKernel_aestronglyMeasurable hV hζ hφ) (hA := hS.1) (hB := hS.2) f
  have hθf : IntegrableOn (fun y ↦ halfLineJost V ζ y * (f : ℝ → ℂ) y) (Ioi 0) volume :=
    (memLp_halfLineJost hV hζ).integrable_mul (Lp.memLp f)
  filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioi] with x hx hpos
  have hφf := integrableOn_cont_mul (hφ.sol.cont.mono fun _ ht ↦ ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le).mp
      (intervalIntegrable_coe_halfLineL2 f le_rfl hpos.le))
  exact (by rw [greenOpAux]; exact hx.trans (by
    simp only [halfLineMeasure_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]) :
    (greenOpAux hV hζ hφ f : ℝ → ℂ) x = ∫ y in Ioi (0 : ℝ), dirichletKernel (halfLineJost V ζ) φ
      (wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0) x y * (f : ℝ → ℂ) y).trans
    (integral_dirichletKernel_eq_dirichletIntegral hpos.le hφf
      (hθf.mono_set (Ioi_subset_Ioi hpos.le)))
private lemma greenOpAux_domProp {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') (f : HalfLineL2) :
    let W := wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0
    let u := greenOpAux hV hζ hφ f
    HalfLineDomProp V u (ζ ^ 2 • u + f) (dirichletIntegral (halfLineJost V ζ) φ W (f : ℝ → ℂ))
      (dirichletIntegralDeriv (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' W (f : ℝ → ℂ)) := by
  dsimp only; set θ := halfLineJost V ζ; set θ' := halfLineJostDeriv V ζ
  set W := wronskian θ θ' φ φ' 0; set u := greenOpAux hV hζ hφ f
  set A : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, φ y * (f : ℝ → ℂ) y
  set B : ℝ → ℂ := fun x ↦ ∫ y in Ioi x, θ y * (f : ℝ → ℂ) y
  have hθs := caratheodorySol_halfLineJost hV hζ
  have hθf : IntegrableOn (fun y ↦ θ y * (f : ℝ → ℂ) y) (Ioi 0) volume :=
    (memLp_halfLineJost hV hζ).integrable_mul (Lp.memLp f)
  have hφf : ∀ R ≥ 0, IntegrableOn (fun y ↦ φ y * (f : ℝ → ℂ) y) (Ioc 0 R) volume := fun R hR ↦
    integrableOn_cont_mul (hφ.sol.cont.mono fun _ ht ↦ ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
        (intervalIntegrable_coe_halfLineL2 f le_rfl hR))
  have hB_eq : ∀ x ≥ 0, B x = (∫ y in Ioi (0 : ℝ), θ y * (f : ℝ → ℂ) y) -
      ∫ y in (0 : ℝ)..x, θ y * (f : ℝ → ℂ) y := fun x hx ↦ by
    have hsp := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hθf.mono_set Ioc_subset_Ioi_self) (hθf.mono_set (Ioi_subset_Ioi hx))
    rw [Set.Ioc_union_Ioi_eq_Ioi hx, ← intervalIntegral.integral_of_le hx] at hsp
    linear_combination hsp.symm
  have hPrimC : ∀ (g : ℝ → ℂ), (∀ R ≥ 0, IntegrableOn g (Ioc 0 R) volume) →
      ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (Ici 0) := fun g hg x (hx : 0 ≤ x) ↦
    (intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := 0) (b := x + 1)
      (by rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
          exact hg _ (by linarith))
      x (by rw [uIcc_of_le (by linarith)]; exact ⟨hx, by linarith⟩)).mono_of_mem_nhdsWithin
      (by rw [uIcc_of_le (by linarith), mem_nhdsWithin]
          exact ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun _ ht ↦ ⟨ht.2, ht.1.le⟩⟩)
  have hAC : ContinuousOn A (Ici 0) := hPrimC _ hφf
  have hBC : ContinuousOn B (Ici 0) :=
    (continuousOn_const.sub (hPrimC _ fun _ _ ↦ hθf.mono_set Ioc_subset_Ioi_self)).congr hB_eq
  have hA_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → A b - A a = ∫ t in a..b, φ t * (f : ℝ → ℂ) t :=
    fun {a b} ha hab ↦ by
      linear_combination (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hφf a ha))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          ((hφf b (le_trans ha hab)).mono_set (Ioc_subset_Ioc_left ha)))).symm
  have hB_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → B b - B a = ∫ t in a..b, -(θ t * (f : ℝ → ℂ) t) :=
    fun {a b} ha hab ↦ by
      rw [hB_eq b (le_trans ha hab), hB_eq a ha, intervalIntegral.integral_neg]
      linear_combination intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hθf.mono_set Ioc_subset_Ioi_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (hθf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))))
  rw [halfLineDomProp_iff]
  refine ⟨(((hθs.cont.div_const W).mul hAC).add ((hφ.sol.cont.div_const W).mul hBC)).congr
      fun _ _ ↦ dirichletIntegral_def ..,
    (((hθs.contDeriv.div_const W).mul hAC).add ((hφ.sol.contDeriv.div_const W).mul hBC)).congr
      fun _ _ ↦ dirichletIntegralDeriv_def .., greenOpAux_ae_eq hV hζ hφ f,
    fun _ _ ha hb ↦ sub_eq_integral_of_le_symm (fun {a b} ha hab ↦ ?_) ha hb,
    fun _ _ ha hb ↦ sub_eq_integral_of_le_symm (fun {a b} ha hab ↦ ?_) ha hb⟩
  · have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ le_trans ha ht.1
    simp only [dirichletIntegral_def, dirichletIntegralDeriv_def]
    rw [caratheodory_ibp_pair hab ((hθs.cont.mono hsub).div_const W)
      ((hφ.sol.cont.mono hsub).div_const W) (hAC.mono hsub) (hBC.mono hsub)
      (((hθs.contDeriv.mono hsub).div_const W).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((hφ.sol.contDeriv.mono hsub).div_const W).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hφf b (le_trans ha hab)).mono_set (Ioc_subset_Ioc_left ha))
      ((hθf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))).neg)
      (fun y hy ↦ by rw [← sub_div, hθs.eq_int a y ha (hsub hy), intervalIntegral.integral_div])
      (fun y hy ↦ by rw [← sub_div, hφ.sol.eq_int a y ha (hsub hy), intervalIntegral.integral_div])
      (fun _ hy ↦ hA_sub ha hy.1) (fun _ hy ↦ hB_sub ha hy.1)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.neg_apply, A, B, θ, θ']; ring
  · have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ le_trans ha ht.1
    simp only [dirichletIntegralDeriv_def]
    rw [caratheodory_ibp_pair hab ((hθs.contDeriv.mono hsub).div_const W)
      ((hφ.sol.contDeriv.mono hsub).div_const W) (hAC.mono hsub) (hBC.mono hsub)
      ((integrableOn_V_sub_const_mul hV (ζ ^ 2) ha hab hθs.cont).div_const W)
      ((integrableOn_V_sub_const_mul hV (ζ ^ 2) ha hab hφ.sol.cont).div_const W)
      ((hφf b (le_trans ha hab)).mono_set (Ioc_subset_Ioc_left ha))
      ((hθf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))).neg)
      (fun y hy ↦ by
        rw [← sub_div, hθs.deriv_eq_int a y ha (hsub hy), intervalIntegral.integral_div])
      (fun y hy ↦ by
        rw [← sub_div, hφ.sol.deriv_eq_int a y ha (hsub hy), intervalIntegral.integral_div])
      (fun _ hy ↦ hA_sub ha hy.1) (fun _ hy ↦ hB_sub ha hy.1)]
    have hae_rhs : ((ζ ^ 2 • u + f : HalfLineL2) : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun t ↦ ζ ^ 2 * dirichletIntegral θ φ W (f : ℝ → ℂ) t + (f : ℝ → ℂ) t :=
      (Lp.coeFn_add (ζ ^ 2 • u) f).trans (((Lp.coeFn_smul (ζ ^ 2) u).trans
        ((greenOpAux_ae_eq hV hζ hφ f).const_smul (ζ ^ 2))).add .rfl)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_eq_on_uIoc_of_ae_eq_halfLine hae_rhs ha (le_trans ha hab)] with t ht hmem
    rw [ht hmem]; rw [uIoc_of_le hab] at hmem
    have hWt := wronskian_caratheodory_const hV hθs hφ.sol (le_trans ha hmem.1.le)
    rw [wronskian_apply] at hWt
    simp only [dirichletIntegral_def, Pi.neg_apply, A, B, θ, θ', W, div_eq_mul_inv] at hWt ⊢
    linear_combination -(f : ℝ → ℂ) t *
      (wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0)⁻¹ * hWt -
      (f : ℝ → ℂ) t * mul_inv_cancel₀ hφ.wronskian_ne
private lemma greenBaseSol_halfLineReg {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (hw : halfLineJost V ζ 0 ≠ 0) : GreenBaseSol V ζ (halfLineReg V ζ) (halfLineRegDeriv V ζ) :=
  ⟨caratheodorySol_halfLineReg hV hζ, ⟨Real.exp (tailL1 V 0 / ‖ζ‖) / ‖ζ‖, by positivity,
    fun x hx ↦ (norm_halfLineReg_le hV hζ hx).trans_eq (by ring)⟩,
    by rwa [wronskian_halfLineJost_halfLineReg_eq hV hζ le_rfl]⟩
private lemma isResolventAt_of_graph_ker_eq_zero {T : TwoEdgeL2 →ₗ.[ℂ] TwoEdgeL2}
    {S : TwoEdgeL2 →L[ℂ] TwoEdgeL2} {z : ℂ}
    (hmem : ∀ f : TwoEdgeL2, (S f, z • S f + f) ∈ T.graph)
    (hker : ∀ u : TwoEdgeL2, (u, z • u) ∈ T.graph → u = 0) : LinearPMap.IsResolventAt T z (-S) := by
  have hmem' : ∀ y : TwoEdgeL2, ((-S) y, z • (-S) y - y) ∈ T.graph := fun y ↦ by
    simpa only [neg_apply, map_neg, smul_neg, sub_eq_add_neg] using hmem (-y)
  refine LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨hmem', fun p hp ↦ sub_eq_zero.mp
    (hker _ (by convert T.graph.sub_mem (hmem' (z • p.1 - p.2)) hp using 1
                ext1 <;> [rfl; (simp only [Prod.snd_sub, smul_sub]; abel)]))⟩
/-- Bounded single-edge Dirichlet resolvent integral operator `R_V^D(\zeta^2)` on `HalfLineL2`. -/
noncomputable def dirichletResOp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 →L[ℂ] HalfLineL2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im ∧ halfLineJost V ζ 0 ≠ 0 then
    greenOpAux h.1 h.2.1 (greenBaseSol_halfLineReg h.1 h.2.1 h.2.2) else 0
private lemma dirichletResOp_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (hw : halfLineJost V ζ 0 ≠ 0) :
    dirichletResOp V ζ = greenOpAux hV hζ (greenBaseSol_halfLineReg hV hζ hw) := by
  rw [dirichletResOp, dite_eq_left]; exact ⟨hV, hζ, hw⟩
private noncomputable def decoupledOpCLM (T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ WithLp.toLp 2 (T₁ (WithLp.ofLp u).1, T₂ (WithLp.ofLp u).2),
      fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)⟩, fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)⟩
    (max ‖T₁‖ ‖T₂‖) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg T₁) (le_max_left _ _))
        (norm_nonneg u)), WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [WithLp.fst, WithLp.snd]
      have hle : ∀ (T : HalfLineL2 →L[ℂ] HalfLineL2) (v : HalfLineL2), ‖T‖ ≤ max ‖T₁‖ ‖T₂‖ →
          ‖T v‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖v‖ ^ 2 := fun T v hT ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
          ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))) 2
      linarith [hle T₁ (WithLp.ofLp u).1 (le_max_left _ _),
        hle T₂ (WithLp.ofLp u).2 (le_max_right _ _)]
/-- Bounded decoupled two-edge Dirichlet resolvent operator on `TwoEdgeL2`. -/
noncomputable def decoupledDirichletResOp (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  decoupledOpCLM (dirichletResOp V₁ ζ) (dirichletResOp V₂ ζ)
theorem dirichletResOp_ae_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (hw : halfLineJost V ζ 0 ≠ 0) (f : HalfLineL2) :
    (dirichletResOp V ζ f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      dirichletIntegral (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) (f : ℝ → ℂ) := by
  rw [dirichletResOp_eq hV hζ hw]; simpa only [wronskian_halfLineJost_halfLineReg_eq hV hζ le_rfl]
    using greenOpAux_ae_eq hV hζ (greenBaseSol_halfLineReg hV hζ hw) f
theorem dirichletResOp_maps_to_dom {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (hw : halfLineJost V ζ 0 ≠ 0) (f : HalfLineL2) :
    let ψ := dirichletIntegral (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) (f : ℝ → ℂ)
    let ψ' := dirichletIntegralDeriv (halfLineJost V ζ) (halfLineJostDeriv V ζ)
      (halfLineReg V ζ) (halfLineRegDeriv V ζ) (halfLineJost V ζ 0) (f : ℝ → ℂ)
    HalfLineDomProp V (dirichletResOp V ζ f) (ζ ^ 2 • dirichletResOp V ζ f + f) ψ ψ' ∧ ψ 0 = 0 := by
  dsimp only; rw [dirichletResOp_eq hV hζ hw]
  exact ⟨by simpa only [wronskian_halfLineJost_halfLineReg_eq hV hζ le_rfl] using
      greenOpAux_domProp hV hζ (greenBaseSol_halfLineReg hV hζ hw) f,
    dirichletIntegral_zero (halfLineReg_zero V ζ) _ _⟩
/-- Decoupled Dirichlet resolvent identity: whenever `w_1(\zeta) \neq 0` and `w_2(\zeta) \neq 0`,
`-decoupledDirichletResOp V₁ V₂ ζ` is the `LinearPMap` resolvent of `H_V^D` at `\zeta^2`. -/
theorem isResolventAt_schrodingerOpD {V₁ V₂ : ℝ → ℝ} {ζ : ℂ} (hV₁ : IsL1Potential V₁)
    (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    LinearPMap.IsResolventAt (schrodingerOpD V₁ V₂) (ζ ^ 2) (-decoupledDirichletResOp V₁ V₂ ζ) ∧
      ζ ^ 2 ∈ (schrodingerOpD V₁ V₂).resolventSet ∧
      resolventD V₁ V₂ (ζ ^ 2) = decoupledDirichletResOp V₁ V₂ ζ := by
  have hres : LinearPMap.IsResolventAt (schrodingerOpD V₁ V₂) (ζ ^ 2)
      (-decoupledDirichletResOp V₁ V₂ ζ) := isResolventAt_of_graph_ker_eq_zero (fun f ↦ by
    have h1 := dirichletResOp_maps_to_dom hV₁ hζ hw₁ (WithLp.ofLp f).1
    have h2 := dirichletResOp_maps_to_dom hV₂ hζ hw₂ (WithLp.ofLp f).2
    exact (mem_schrodingerOpD_graph_iff hV₁ hV₂).mpr ⟨_, _, _, _,
      by simpa [decoupledDirichletResOp, decoupledOpCLM] using h1.1,
      by simpa [decoupledDirichletResOp, decoupledOpCLM] using h2.1, h1.2, h2.2⟩) (fun u hu ↦ by
    rcases (mem_schrodingerOpD_graph_iff hV₁ hV₂).mp hu with ⟨_, _, _, _, h1, h2, hb1, hb2⟩
    obtain ⟨c₁, hu1, h10, _⟩ := eq_smul_jostToLp_of_mem_ker hV₁ hζ h1
    obtain ⟨c₂, hu2, h20, _⟩ := eq_smul_jostToLp_of_mem_ker hV₂ hζ h2
    exact WithLp.ofLp_injective 2 (Prod.ext
      (by rw [hu1, (mul_eq_zero.mp (h10.symm.trans hb1)).resolve_right hw₁, zero_smul]; rfl)
      (by rw [hu2, (mul_eq_zero.mp (h20.symm.trans hb2)).resolve_right hw₂, zero_smul]; rfl)))
  exact ⟨hres, hres.mem_resolventSet, by
    rw [resolventD_def, LinearPMap.resolvent_eq_of_isResolventAt hres, neg_neg]⟩
private lemma memLp_halfLineJost_conj {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    MemLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x)) 2 halfLineMeasure :=
  (memLp_halfLineJost hV hζ).mono (Complex.continuous_conj.comp_aestronglyMeasurable
    (memLp_halfLineJost hV hζ).aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp)
/-- The `L^2([0, \infty))` class of the half-line Jost solution `\theta(\cdot, \zeta)`. -/
noncomputable def jostLp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_halfLineJost h.1 h.2).toLp (halfLineJost V ζ) else 0
private lemma jostLp_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    jostLp V ζ = (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ) := by
  simp only [jostLp, hV, hζ, and_self, ↓reduceDIte]
/-- The `L^2([0, \infty))` class of the conjugate Jost solution `\overline{\theta(\cdot,\zeta)}`. -/
noncomputable def jostStarLp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_halfLineJost_conj h.1 h.2).toLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x)) else 0
private lemma inner_jostStarLp_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (f : HalfLineL2) :
    inner ℂ (jostStarLp V ζ) f = ∫ y in Ioi (0 : ℝ), halfLineJost V ζ y * (f : ℝ → ℂ) y := by
  have hj : jostStarLp V ζ =
      (memLp_halfLineJost_conj hV hζ).toLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x)) := by
    simp only [jostStarLp, hV, hζ, and_self, ↓reduceDIte]
  rw [hj, MeasureTheory.L2.inner_def]; set g : ℝ → ℂ := (f : ℝ → ℂ)
  exact (integral_congr_ae ((memLp_halfLineJost_conj hV hζ).coeFn_toLp.mono fun y hy ↦ by
    dsimp only; rw [hy]; simp only [RCLike.inner_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]) : ∫ y, inner ℂ _ (g y) ∂halfLineMeasure =
      ∫ y, halfLineJost V ζ y * g y ∂halfLineMeasure).trans (by rw [halfLineMeasure_def])
private noncomputable def rankTwoFromMatrix (M : Matrix (Fin 2) (Fin 2) ℂ)
    (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  let e1 : HalfLineL2 → TwoEdgeL2 := fun v ↦ WithLp.toLp 2 (v, (0 : HalfLineL2))
  let e2 : HalfLineL2 → TwoEdgeL2 := fun v ↦ WithLp.toLp 2 ((0 : HalfLineL2), v)
  M 0 0 • InnerProductSpace.rankOne ℂ (e1 (jostLp V₁ ζ)) (e1 (jostStarLp V₁ ζ)) +
  M 0 1 • InnerProductSpace.rankOne ℂ (e1 (jostLp V₁ ζ)) (e2 (jostStarLp V₂ ζ)) +
  M 1 0 • InnerProductSpace.rankOne ℂ (e2 (jostLp V₂ ζ)) (e1 (jostStarLp V₁ ζ)) +
  M 1 1 • InnerProductSpace.rankOne ℂ (e2 (jostLp V₂ ζ)) (e2 (jostStarLp V₂ ζ))
/-- The Krein rank-two correction operator on `TwoEdgeL2` with coefficient matrix `\Lambda`. -/
noncomputable def kreinRankTwoOp (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  rankTwoFromMatrix (kreinCoeffMatrix ϕ a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
    (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) V₁ V₂ ζ
/-- The Krein resolvent operator `R_V^D(\zeta^2) + K_V^{\mathcal{A}}(\zeta)` on `TwoEdgeL2`. -/
noncomputable def kreinResOp (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  decoupledDirichletResOp V₁ V₂ ζ + kreinRankTwoOp ϕ a b c d V₁ V₂ ζ
theorem kreinResOp_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    kreinResOp ϕ a b c d V₁ V₂ ζ =
      decoupledDirichletResOp V₁ V₂ ζ + kreinRankTwoOp ϕ a b c d V₁ V₂ ζ := by rw [kreinResOp]
private lemma greenOpAux_add_smul_domProp {V : ℝ → ℝ} {ζ : ℂ} {φ φ' : ℝ → ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hφ : GreenBaseSol V ζ φ φ') (g : HalfLineL2) (k : ℂ) :
    let W := wronskian (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' 0
    HalfLineDomProp V (greenOpAux hV hζ hφ g + k • jostLp V ζ)
      (ζ ^ 2 • (greenOpAux hV hζ hφ g + k • jostLp V ζ) + g)
      (dirichletIntegral (halfLineJost V ζ) φ W (g : ℝ → ℂ) + k • halfLineJost V ζ)
      (dirichletIntegralDeriv (halfLineJost V ζ) (halfLineJostDeriv V ζ) φ φ' W (g : ℝ → ℂ) +
        k • halfLineJostDeriv V ζ) := by
  dsimp only
  have hd := (greenOpAux_domProp hV hζ hφ g).add ((halfLineJost_domProp hV hζ).smul k)
    (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
      (halfLineDomProp_iff.mp (greenOpAux_domProp hV hζ hφ g)).1 ha hb)
    (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
      ((continuousOn_halfLineJost hV hζ).const_smul k) ha hb)
  rw [jostLp_eq hV hζ, smul_add, smul_comm (ζ ^ 2) k, add_right_comm]; exact hd
private lemma isResolventAt_schrodingerOpA_of_green {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    {φ₁ φ₁' φ₂ φ₂' : ℝ → ℂ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im)
    (hdet : a * d - b * c = -1)
    (hN : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0)
    (hφ₁ : GreenBaseSol V₁ ζ φ₁ φ₁') (hφ₂ : GreenBaseSol V₂ ζ φ₂ φ₂') (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hBC : ∀ f₁ f₂ : HalfLineL2,
      let W₁ := wronskian (halfLineJost V₁ ζ) (halfLineJostDeriv V₁ ζ) φ₁ φ₁' 0
      let W₂ := wronskian (halfLineJost V₂ ζ) (halfLineJostDeriv V₂ ζ) φ₂ φ₂' 0
      let I₁ := ∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y * (f₁ : ℝ → ℂ) y
      let I₂ := ∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y * (f₂ : ℝ → ℂ) y
      PointInteractionBC ϕ a b c d
        (φ₁ 0 / W₁ * I₁ + (M 0 0 * I₁ + M 0 1 * I₂) * halfLineJost V₁ ζ 0)
        (φ₁' 0 / W₁ * I₁ + (M 0 0 * I₁ + M 0 1 * I₂) * halfLineJostDeriv V₁ ζ 0)
        (φ₂ 0 / W₂ * I₂ + (M 1 0 * I₁ + M 1 1 * I₂) * halfLineJost V₂ ζ 0)
        (φ₂' 0 / W₂ * I₂ + (M 1 0 * I₁ + M 1 1 * I₂) * halfLineJostDeriv V₂ ζ 0)) :
    LinearPMap.IsResolventAt (schrodingerOpA ϕ a b c d V₁ V₂) (ζ ^ 2)
      (-(decoupledOpCLM (greenOpAux hV₁ hζ hφ₁) (greenOpAux hV₂ hζ hφ₂) +
        rankTwoFromMatrix M V₁ V₂ ζ)) := by
  set G₁ := greenOpAux hV₁ hζ hφ₁; set G₂ := greenOpAux hV₂ hζ hφ₂
  set S := decoupledOpCLM G₁ G₂ + rankTwoFromMatrix M V₁ V₂ ζ
  refine isResolventAt_of_graph_ker_eq_zero (fun f ↦ ?_) (fun u hu ↦ by
    by_contra hne; exact hN ((isEigenvalue_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp ⟨u, hne, hu⟩))
  rw [mem_schrodingerOpA_graph_iff hV₁ hV₂]
  set f₁ := (WithLp.ofLp f).1; set f₂ := (WithLp.ofLp f).2
  set I₁ := ∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y * (f₁ : ℝ → ℂ) y
  set I₂ := ∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y * (f₂ : ℝ → ℂ) y
  have hSf : (WithLp.ofLp (S f)).1 = G₁ f₁ + (M 0 0 * I₁ + M 0 1 * I₂) • jostLp V₁ ζ ∧
      (WithLp.ofLp (S f)).2 = G₂ f₂ + (M 1 0 * I₁ + M 1 1 * I₂) • jostLp V₂ ζ := by
    constructor <;>
    · simp only [S, decoupledOpCLM, rankTwoFromMatrix, add_apply, smul_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        InnerProductSpace.rankOne_apply, WithLp.prod_inner_apply, inner_zero_left, add_zero,
        zero_add, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd, smul_zero, inner_jostStarLp_eq hV₁ hζ, inner_jostStarLp_eq hV₂ hζ, smul_smul]
      rw [add_smul]
  exact ⟨_, _, _, _,
    by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, hSf.1] using
      greenOpAux_add_smul_domProp hV₁ hζ hφ₁ f₁ (M 0 0 * I₁ + M 0 1 * I₂),
    by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, hSf.2] using
      greenOpAux_add_smul_domProp hV₂ hζ hφ₂ f₂ (M 1 0 * I₁ + M 1 1 * I₂),
    by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirichletIntegral_def,
      dirichletIntegralDeriv_def, intervalIntegral.integral_same, mul_zero, zero_add] using
      hBC f₁ f₂⟩
/-- Krein's resolvent identity for `H_V^{\mathcal{A}}`: whenever `w_1(\zeta) \neq 0`,
`w_2(\zeta) \neq 0`, and `N(\zeta) \neq 0`, `-kreinResOp` is the `LinearPMap` resolvent of
`H_V^{\mathcal{A}}` at `\zeta^2`. -/
theorem isResolventAt_schrodingerOpA_of_krein {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1) (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0)
    (hN : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0) :
    LinearPMap.IsResolventAt (schrodingerOpA ϕ a b c d V₁ V₂) (ζ ^ 2)
      (-kreinResOp ϕ a b c d V₁ V₂ ζ) ∧ ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) = kreinResOp ϕ a b c d V₁ V₂ ζ := by
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  have hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0 := fun h0 ↦ hN (by
    rw [← charFuncL_mul_eq_charNumN hw₁ hw₂, h0, zero_mul, zero_mul])
  have hres := isResolventAt_schrodingerOpA_of_green (ϕ := ϕ) hV₁ hV₂ hζ hdet hN
    (greenBaseSol_halfLineReg hV₁ hζ hw₁) (greenBaseSol_halfLineReg hV₂ hζ hw₂)
    (kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂') fun f₁ f₂ ↦ by
    simpa only [wronskian_halfLineJost_halfLineReg_eq hV₁ hζ le_rfl,
      wronskian_halfLineJost_halfLineReg_eq hV₂ hζ le_rfl, kreinIntegral_def,
      kreinIntegralDeriv_def, dirichletIntegral_def, dirichletIntegralDeriv_def,
      intervalIntegral.integral_same, mul_zero, zero_add, ite_true, ite_false,
      show ((1 : Fin 2) = 0) ↔ False by decide, mul_comm (halfLineJost _ _ 0),
      mul_comm (halfLineJostDeriv _ _ 0)] using
      kreinIntegral_satisfies_pointInteractionBC (ϕ := ϕ) (a := a) (b := b) (c := c) (d := d)
        (halfLineReg_zero V₁ ζ) (halfLineRegDeriv_zero V₁ ζ) rfl rfl (halfLineReg_zero V₂ ζ)
        (halfLineRegDeriv_zero V₂ ζ) rfl rfl hw₁ hw₂ hL (f₁ : ℝ → ℂ) (f₂ : ℝ → ℂ)
  rw [show decoupledOpCLM (greenOpAux hV₁ hζ (greenBaseSol_halfLineReg hV₁ hζ hw₁))
      (greenOpAux hV₂ hζ (greenBaseSol_halfLineReg hV₂ hζ hw₂)) +
      rankTwoFromMatrix (kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂') V₁ V₂ ζ =
      kreinResOp ϕ a b c d V₁ V₂ ζ by
    simp only [kreinResOp_def, decoupledDirichletResOp, kreinRankTwoOp,
      dirichletResOp_eq hV₁ hζ hw₁, dirichletResOp_eq hV₂ hζ hw₂, w₁, w₁', w₂, w₂']] at hres
  exact ⟨hres, hres.mem_resolventSet, by
    rw [resolventA_def, LinearPMap.resolvent_eq_of_isResolventAt hres, neg_neg]⟩
private lemma greenBaseSol_halfLineShiftReg {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hw0 : halfLineJost V ζ 0 = 0) :
    GreenBaseSol V ζ (fun x ↦ halfLineReg (shiftedPot V) ζ (x + 1))
      (fun x ↦ halfLineRegDeriv (shiftedPot V) ζ (x + 1)) := by
  rcases halfLineShiftReg_caratheodory hV hζ with ⟨hsol, h0⟩
  refine ⟨hsol, ⟨Real.exp ζ.im * (Real.exp (tailL1 (shiftedPot V) 0 / ‖ζ‖) / ‖ζ‖), by positivity,
    fun x hx ↦ (norm_halfLineReg_le (isL1Potential_shiftedPot hV) hζ (by linarith)).trans_eq (by
      rw [show Real.exp (ζ.im * (x + 1)) = Real.exp ζ.im * Real.exp (ζ.im * x) by
        rw [mul_add, mul_one, Real.exp_add, mul_comm]]; ring)⟩, ?_⟩
  rw [wronskian_apply, hw0, zero_mul, zero_sub, zero_add, h0]
  exact neg_ne_zero.mpr (mul_ne_zero
    ((halfLineJost_and_deriv_zero_ne_zero hV hζ).resolve_left (not_not.mpr hw0))
    (sin_div_ne_zero_of_im_pos hζ))
/-- Full resolvent-set characterization for `H_V^{\mathcal{A}}` on the upper half-plane
`\mathrm{Im}\,\zeta > 0` (including Dirichlet eigenvalues where `w_1(\zeta) = 0` or
`w_2(\zeta) = 0`). -/
theorem mem_resolventSet_schrodingerOpA_iff {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1)
    (hζ : 0 < ζ.im) :
    ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ↔
      charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0 := by
  constructor
  · intro hmem hN
    obtain ⟨u, hu_ne, hu_mem⟩ := (isEigenvalue_schrodingerOpA_iff (ϕ := ϕ) hV₁ hV₂ hdet hζ).mpr hN
    obtain ⟨R, hR⟩ := LinearPMap.mem_resolventSet_iff.mp hmem
    have h0 := (LinearPMap.isResolventAt_iff_forall_mem_graph.mp hR).2 _ hu_mem
    rw [sub_self, map_zero] at h0; exact hu_ne h0.symm
  · intro hN
    classical
    have hex : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V), ∃ φ φ' : ℝ → ℂ, GreenBaseSol V ζ φ φ' :=
      fun hV ↦ if hw : halfLineJost _ ζ 0 = 0 then ⟨_, _, greenBaseSol_halfLineShiftReg hV hζ hw⟩
        else ⟨_, _, greenBaseSol_halfLineReg hV hζ hw⟩
    obtain ⟨φ₁, φ₁', hφ₁⟩ := hex hV₁; obtain ⟨φ₂, φ₂', hφ₂⟩ := hex hV₂
    set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
    set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
    set W₁ := wronskian (halfLineJost V₁ ζ) (halfLineJostDeriv V₁ ζ) φ₁ φ₁' 0
    set W₂ := wronskian (halfLineJost V₂ ζ) (halfLineJostDeriv V₂ ζ) φ₂ φ₂' 0
    set E := exp (I * (ϕ : ℂ))
    set v₁ := E * ((a : ℂ) * w₂ + (b : ℂ) * w₂'); set v₂ := E * ((c : ℂ) * w₂ + (d : ℂ) * w₂')
    set Δ := E * charNumN a b c d w₁ w₁' w₂ w₂'
    have hΔ : Δ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hN
    set α₁₁ := -(φ₁ 0 / W₁); set α₁₂ := E * ((a : ℂ) * (φ₂ 0 / W₂) + (b : ℂ) * (φ₂' 0 / W₂))
    set α₂₁ := -(φ₁' 0 / W₁); set α₂₂ := E * ((c : ℂ) * (φ₂ 0 / W₂) + (d : ℂ) * (φ₂' 0 / W₂))
    set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (-v₂ * α₁₁ + v₁ * α₂₁) / Δ | 0, 1 => (-v₂ * α₁₂ + v₁ * α₂₂) / Δ
      | 1, 0 => (-w₁' * α₁₁ + w₁ * α₂₁) / Δ | 1, 1 => (-w₁' * α₁₂ + w₁ * α₂₂) / Δ
    have hcramer : ∀ (x₁ x₁' y₁ y₂ D r₁ r₂ : ℂ), x₁' * y₁ - x₁ * y₂ = D → D ≠ 0 →
        ((-y₂ * r₁ + y₁ * r₂) / D) * x₁ - ((-x₁' * r₁ + x₁ * r₂) / D) * y₁ = r₁ ∧
        ((-y₂ * r₁ + y₁ * r₂) / D) * x₁' - ((-x₁' * r₁ + x₁ * r₂) / D) * y₂ = r₂ :=
      fun _ _ _ _ _ r₁ r₂ hD hD0 ↦ ⟨by field_simp [hD0]; linear_combination r₁ * hD,
        by field_simp [hD0]; linear_combination r₂ * hD⟩
    have hΔ_eq : w₁' * v₁ - w₁ * v₂ = Δ := by simp only [Δ, v₁, v₂, charNumN_def]; ring
    refine (isResolventAt_schrodingerOpA_of_green (ϕ := ϕ) hV₁ hV₂ hζ hdet hN hφ₁ hφ₂ M
      fun f₁ f₂ ↦ ?_).mem_resolventSet
    rw [pointInteractionBC_iff]; simp only [M, Matrix.of_apply]
    set I₁ := ∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y * (f₁ : ℝ → ℂ) y
    set I₂ := ∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y * (f₂ : ℝ → ℂ) y
    have hc := hcramer w₁ w₁' v₁ v₂ Δ (α₁₁ * I₁ + α₁₂ * I₂) (α₂₁ * I₁ + α₂₂ * I₂) hΔ_eq hΔ
    exact ⟨by linear_combination hc.1, by linear_combination hc.2⟩

end Papers.arxiv_2301_11388
