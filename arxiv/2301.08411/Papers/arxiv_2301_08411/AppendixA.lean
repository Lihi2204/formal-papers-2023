module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import PaperLib.Analysis.FredholmDeterminant.KernelSeries
public import Papers.arxiv_2301_08411.ChannelModel

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Appendix A: Extension of Lemma 2 to 2D Integral Operators

This module formalizes Appendix A (Extension of Lemma 2) of Wan–Zhu–Dai (`arXiv:2301.08411v1`)
under standard Lean axioms:

1. **2D rectangle measure and integral operators** (`rectMeasure`, `rectKernelL2`,
   `rectIntegralOp`, `rectFieldOp`, `rectAutocorrOp`): Lebesgue product measure on
   $[a, b] \times [c, d]$, Hilbert–Schmidt integral operators, and trace-class diagonal formulas.
2. **4D discrete tensor and exterior-power trace** (`tensor4D`, `wedgeExteriorEntry`,
   `discreteExteriorTrace`, `orderedDiscreteExteriorTrace`): exterior determinant series,
   lexicographic ordered trace identity (eq. (51)), and 4D discrete trace formulas (eq. (52)).
3. **2D compound kernel and antisymmetric operator trace** (`compoundKernel`,
   `antisymmetrizerL2`, `orthoAntisymmetrizerL2`, `tensorPowerOp`, `kernel2DExteriorTrace_eq`,
   `operatorTrace_antisymmetrizer_tensorPowerOp_eq`): self-adjointness of $Q_n$, identification of
   $Q_n \Lambda^n(T) Q_n$ with the compound-kernel integral operator, and eq. (56).
4. **Compound kernel positivity** (`compoundKernel_posSemidef_matrix`,
   `compoundKernel_posSemidef_of_factorized`, `compoundKernel_L2PD`, `rectCompoundKernel_L2PD`,
   `rectCompoundKernelOp_isPositive`): direct proof of finite-matrix PSD and $L^2$-positivity via
   Gram factorization and the $n!$ permutation determinant identity, without assuming the false
   pointwise claim $K_n(\mathbf{x}, \mathbf{y}) \ge 0$ for off-diagonal
   $\mathbf{x} \ne \mathbf{y}$.
5. **2D Nyström Fredholm determinant comparison**
   (`appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum`,
   `appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum_exterior`,
   `appendixA_fredholmDet_sub_nystrom2DDet_factorized_eq_tsum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter Finset Function MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. 2D Rectangle Measure and Continuous / Factorized Integral Operators -/

section RectIntegralOp

/-- Canonical Lebesgue product measure on the 2D rectangle `Set.Icc a b × Set.Icc c d`. -/
def rectMeasure (a b c d : ℝ) : Measure (Set.Icc a b × Set.Icc c d) :=
  (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
    (Measure.comap (Subtype.val : Set.Icc c d → ℝ) volume)

theorem rectMeasure_def (a b c d : ℝ) :
    rectMeasure a b c d = (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
      (Measure.comap (Subtype.val : Set.Icc c d → ℝ) volume) := by rw [rectMeasure]

instance instIsFiniteMeasureRectMeasure (a b c d : ℝ) :
    IsFiniteMeasure (rectMeasure a b c d) := by
  have := MeasureTheory.instIsFiniteMeasureComapSubtypeIcc a b
  have := MeasureTheory.instIsFiniteMeasureComapSubtypeIcc c d
  rw [rectMeasure_def]; infer_instance

theorem integral_rectMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : Set.Icc a b × Set.Icc c d → E} {g' : ℝ → ℝ → E}
    (hg_int : Integrable g (rectMeasure a b c d))
    (hg : ∀ x : Set.Icc a b, ∀ y : Set.Icc c d, g (x, y) = g' x.1 y.1) :
    ∫ p, g p ∂(rectMeasure a b c d) = ∫ x in a..b, ∫ y in c..d, g' x y := by
  rw [rectMeasure_def] at hg_int ⊢; rw [integral_prod _ hg_int]
  have hinner (x : Set.Icc a b) :
      (∫ y : Set.Icc c d, g (x, y)
          ∂(Measure.comap (Subtype.val : Set.Icc c d → ℝ) volume)) =
        ∫ y in c..d, g' x.1 y :=
    MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hcd
      (g := fun y ↦ g (x, y)) (g' := fun y ↦ g' x.1 y) fun y ↦ hg x y
  simp_rw [hinner]; exact MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hab
    (g' := fun x ↦ ∫ y in c..d, g' x y) fun _ ↦ rfl

private lemma rectVal_continuous (a b c d : ℝ) :
    Continuous (fun x : Set.Icc a b × Set.Icc c d ↦ (x.1.1, x.2.1)) :=
  continuous_subtype_val.prodMap continuous_subtype_val

theorem memLp_rectKernel_of_bounded_measurable (a b c d : ℝ) {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) :
    MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d)) := by
  obtain ⟨C, hC⟩ := hK_bd
  have hm := hK_meas.comp (((rectVal_continuous a b c d).measurable.comp measurable_fst).prodMk
    ((rectVal_continuous a b c d).measurable.comp measurable_snd))
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC _ _)

theorem memLp_rectKernel_of_continuous (a b c d : ℝ) {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2)) :
    MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d)) :=
  ContinuousMap.memLp ((rectMeasure a b c d).prod (rectMeasure a b c d)) ℂ
    ⟨fun p ↦ K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1),
      hK_cont.comp (((rectVal_continuous a b c d).comp continuous_fst).prodMk
        ((rectVal_continuous a b c d).comp continuous_snd))⟩

/-- Square-integrable 2D kernel on `([a, b] × [c, d])²`. -/
def rectKernelL2 (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hK : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    Lp ℂ 2 ((rectMeasure a b c d).prod (rectMeasure a b c d)) := hK.toLp _

theorem rectKernelL2_def (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hK : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    rectKernelL2 a b c d K hK = hK.toLp _ := by rw [rectKernelL2]

theorem coeFn_rectKernelL2 (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hK : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    rectKernelL2 a b c d K hK =ᵐ[(rectMeasure a b c d).prod (rectMeasure a b c d)]
      fun p ↦ K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1) := by
  rw [rectKernelL2_def]; exact hK.coeFn_toLp

/-- Generalized 2D integral operator
$T\phi(x_1, x_2) = \int_a^b \int_c^d K(x_1, x_2, y_1, y_2) \phi(y_1, y_2)\,dy_1\,dy_2$
on `L²([a, b] × [c, d])`. -/
def rectIntegralOp (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hK : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    Lp ℂ 2 (rectMeasure a b c d) →L[ℂ] Lp ℂ 2 (rectMeasure a b c d) :=
  hilbertSchmidtIntegralCLM (rectKernelL2 a b c d K hK)

theorem rectIntegralOp_def (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hK : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    rectIntegralOp a b c d K hK =
      hilbertSchmidtIntegralCLM (rectKernelL2 a b c d K hK) := by rw [rectIntegralOp]

/-- Field operator $T_E : L^2(\Omega, \nu) \to L^2([a, b] \times [c, d])$. -/
def rectFieldOp {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (rectMeasure a b c d) :=
  hilbertSchmidtIntegralCLM E_Lp

theorem rectFieldOp_def {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    rectFieldOp E_Lp = hilbertSchmidtIntegralCLM E_Lp := by rw [rectFieldOp]

/-- Factorized 2D autocorrelation operator $T = T_E \circ T_E^\dagger$ on
$L^2([a, b] \times [c, d])$. -/
def rectAutocorrOp {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    Lp ℂ 2 (rectMeasure a b c d) →L[ℂ] Lp ℂ 2 (rectMeasure a b c d) :=
  rectFieldOp E_Lp ∘L ContinuousLinearMap.adjoint (rectFieldOp E_Lp)

theorem rectAutocorrOp_def {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    rectAutocorrOp E_Lp =
      rectFieldOp E_Lp ∘L ContinuousLinearMap.adjoint (rectFieldOp E_Lp) := by rw [rectAutocorrOp]

theorem rectAutocorrOp_isPositive {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    (rectAutocorrOp E_Lp).IsPositive :=
  rectAutocorrOp_def E_Lp ▸ ContinuousLinearMap.isPositive_self_comp_adjoint _

theorem rectAutocorrOp_isSelfAdjoint {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    IsSelfAdjoint (rectAutocorrOp E_Lp) :=
  (rectAutocorrOp_isPositive E_Lp).isSelfAdjoint

theorem rectAutocorrOp_nuclearENorm_lt_top {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν)) :
    (rectAutocorrOp E_Lp).nuclearENorm < ⊤ :=
  rectAutocorrOp_def E_Lp ▸ rectFieldOp_def E_Lp ▸
    (MeasureTheory.operatorTrace_comp_adjoint_hilbertSchmidtIntegralCLM E_Lp).1

theorem rectAutocorrOp_operatorTrace_eq_integral_diag {a b c d : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν))
    {E : (ℝ × ℝ) → Ω → ℂ} {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hE_ae : (E_Lp : (Set.Icc a b × Set.Icc c d) × Ω → ℂ) =ᵐ[(rectMeasure a b c d).prod ν]
      fun q ↦ E (q.1.1.1, q.1.2.1) q.2)
    (hK_diag : ∀ x : Set.Icc a b × Set.Icc c d,
      K (x.1.1, x.2.1) (x.1.1, x.2.1) =
        ∫ ω, E (x.1.1, x.2.1) ω * starRingEnd ℂ (E (x.1.1, x.2.1) ω) ∂ν) :
    (rectAutocorrOp E_Lp).operatorTrace =
      ∫ x : Set.Icc a b × Set.Icc c d,
        K (x.1.1, x.2.1) (x.1.1, x.2.1) ∂(rectMeasure a b c d) := by
  rw [rectAutocorrOp_def, rectFieldOp_def]
  exact (MeasureTheory.operatorTrace_comp_adjoint_eq_integral_diag E_Lp hE_ae
    (K := fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
      K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
    (.of_forall fun x ↦ hK_diag x)).2

private lemma compKernelL2_adjoint_eq_of_ae {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    (E_Lp : Lp ℂ 2 (μ.prod ν)) {E : X → Ω → ℂ}
    (hE_ae : (E_Lp : X × Ω → ℂ) =ᵐ[μ.prod ν] fun q ↦ E q.1 q.2)
    {K : X → X → ℂ} (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν)
    (K_Lp : Lp ℂ 2 (μ.prod μ)) (hK_ae : (K_Lp : X × X → ℂ) =ᵐ[μ.prod μ] fun p ↦ K p.1 p.2) :
    compKernelL2 E_Lp (adjointKernelL2 E_Lp) = K_Lp := by
  refine compKernelL2_eq_iff.2 ?_
  have hAdj : (adjointKernelL2 E_Lp : Ω × X → ℂ) =ᵐ[ν.prod μ]
      fun q ↦ starRingEnd ℂ (E q.2 q.1) := by
    filter_upwards [coeFn_adjointKernelL2 E_Lp,
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        hE_ae] with q hq1 hq2; rw [hq1]; exact congrArg (starRingEnd ℂ) hq2
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod hE_ae)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp hAdj)
  filter_upwards [h1, h2, hK_ae] with q hq1 hq2 hqK
  rw [hqK, hK_eq q.1 q.2]; refine integral_congr_ae ?_
  filter_upwards [hq1, hq2] with ω hω1 hω2
  rw [hω1, show adjointKernelL2 E_Lp (ω, q.2) = starRingEnd ℂ (E q.2 ω) from hω2]

theorem compKernelL2_eq_rectKernelL2 {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν))
    {E : (ℝ × ℝ) → Ω → ℂ} {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hE_ae : (E_Lp : (Set.Icc a b × Set.Icc c d) × Ω → ℂ) =ᵐ[(rectMeasure a b c d).prod ν]
      fun q ↦ E (q.1.1.1, q.1.2.1) q.2)
    (hK_eq : ∀ x y : Set.Icc a b × Set.Icc c d,
      K (x.1.1, x.2.1) (y.1.1, y.2.1) =
        ∫ ω, E (x.1.1, x.2.1) ω * starRingEnd ℂ (E (y.1.1, y.2.1) ω) ∂ν)
    (hK_mem : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    compKernelL2 E_Lp (adjointKernelL2 E_Lp) = rectKernelL2 a b c d K hK_mem :=
  compKernelL2_adjoint_eq_of_ae E_Lp hE_ae hK_eq (rectKernelL2 a b c d K hK_mem)
    (coeFn_rectKernelL2 a b c d K hK_mem)

theorem rectAutocorrOp_eq_rectIntegralOp {a b c d : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν))
    {E : (ℝ × ℝ) → Ω → ℂ} {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hE_ae : (E_Lp : (Set.Icc a b × Set.Icc c d) × Ω → ℂ) =ᵐ[(rectMeasure a b c d).prod ν]
      fun q ↦ E (q.1.1.1, q.1.2.1) q.2)
    (hK_eq : ∀ x y : Set.Icc a b × Set.Icc c d,
      K (x.1.1, x.2.1) (y.1.1, y.2.1) =
        ∫ ω, E (x.1.1, x.2.1) ω * starRingEnd ℂ (E (y.1.1, y.2.1) ω) ∂ν)
    (hK_mem : MemLp (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
        K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
      2 ((rectMeasure a b c d).prod (rectMeasure a b c d))) :
    rectAutocorrOp E_Lp = rectIntegralOp a b c d K hK_mem := by
  rw [rectAutocorrOp_def, rectFieldOp_def, adjoint_hilbertSchmidtIntegralCLM,
    ← hilbertSchmidtIntegralCLM_compKernelL2,
    compKernelL2_eq_rectKernelL2 E_Lp hE_ae hK_eq hK_mem, rectIntegralOp_def]

end RectIntegralOp

/-! ### 2. 4D Discrete Tensor and Exterior-Power Trace Identities (eqs. (50)–(52)) -/

section DiscreteExteriorTrace

private lemma det_eq_sum_perm_row {n : ℕ} (M : Fin n → Fin n → ℂ) :
    (Matrix.of M).det =
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * ∏ i : Fin n, M i (π i) := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv]
  exact congrArg _ (Fintype.prod_equiv π _ _ fun i ↦ by simp)

private lemma sum_perm_mul_perm_eq {n : ℕ} (M : Fin n → Fin n → ℂ) :
    ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin n, M (ρ j) (σ j) =
      (n.factorial : ℂ) * (Matrix.of M).det := by
  have hinner (ρ : Equiv.Perm (Fin n)) :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin n, M (ρ j) (σ j)) = (Matrix.of M).det := by
    rw [det_eq_sum_perm_row]
    refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun σ ↦ ?_
    have hsign : (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) =
        (Equiv.Perm.sign (σ * ρ⁻¹) : ℂ) := by
      rw [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]
    rw [Equiv.coe_mulRight, hsign, Fintype.prod_equiv ρ (fun j ↦ M (ρ j) (σ j))
      (fun i ↦ M i ((σ * ρ⁻¹) i)) fun j ↦ by simp]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- 4D discrete kernel tensor $\mathbf{K}_{i_1, j_1, i_2, j_2} = w_{i_2} w'_{j_2}
K(r_{i_1}, r'_{j_1}, r_{i_2}, r'_{j_2})$ on `Fin m × Fin m'`. -/
def tensor4D {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (w : Fin m → ℂ) (w' : Fin m' → ℂ)
    (r : Fin m → ℝ) (r' : Fin m' → ℝ) (p q : Fin m × Fin m') : ℂ :=
  w q.1 * w' q.2 * K (r p.1, r' p.2) (r q.1, r' q.2)

@[simp]
theorem tensor4D_apply {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (w : Fin m → ℂ) (w' : Fin m' → ℂ)
    (r : Fin m → ℝ) (r' : Fin m' → ℝ) (p q : Fin m × Fin m') :
    tensor4D K w w' r r' p q =
      w q.1 * w' q.2 * K (r p.1, r' p.2) (r q.1, r' q.2) := by rw [tensor4D]

theorem tensor4D_def {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (w : Fin m → ℂ) (w' : Fin m' → ℂ)
    (r : Fin m → ℝ) (r' : Fin m' → ℝ) :
    tensor4D K w w' r r' =
      fun p q ↦ w q.1 * w' q.2 * K (r p.1, r' p.2) (r q.1, r' q.2) := by
  ext p q; rw [tensor4D_apply]

/-- Wedge-basis diagonal matrix element
$\langle e_{f(0)} \wedge \cdots \wedge e_{f(n-1)} \mid \Lambda^n(A)
(e_{f(0)} \wedge \cdots \wedge e_{f(n-1)}) \rangle$ from eqs. (51)–(52). -/
def wedgeExteriorEntry {α : Type*} (A : α → α → ℂ) {n : ℕ} (f : Fin n → α) : ℂ :=
  (n.factorial : ℂ)⁻¹ *
    ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π₁ : ℂ) * (Equiv.Perm.sign π₂ : ℂ) *
        ∏ k : Fin n, A (f (π₁ k)) (f (π₂ k))

theorem wedgeExteriorEntry_def {α : Type*} (A : α → α → ℂ) {n : ℕ} (f : Fin n → α) :
    wedgeExteriorEntry A f = (n.factorial : ℂ)⁻¹ *
      ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π₁ : ℂ) * (Equiv.Perm.sign π₂ : ℂ) *
          ∏ k : Fin n, A (f (π₁ k)) (f (π₂ k)) := by rw [wedgeExteriorEntry]

theorem wedgeExteriorEntry_eq_det {α : Type*} (A : α → α → ℂ) {n : ℕ} (f : Fin n → α) :
    wedgeExteriorEntry A f = (Matrix.of fun a b ↦ A (f a) (f b)).det := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [wedgeExteriorEntry_def, sum_perm_mul_perm_eq (fun a b ↦ A (f a) (f b)), ← mul_assoc,
    inv_mul_cancel₀ hfac, one_mul]

theorem wedgeExteriorEntry_eq_sum_perm {α : Type*} (A : α → α → ℂ) {n : ℕ} (f : Fin n → α) :
    wedgeExteriorEntry A f =
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * ∏ k : Fin n, A (f k) (f (π k)) := by
  rw [wedgeExteriorEntry_eq_det, det_eq_sum_perm_row]

/-- Symmetrized $n$-th exterior-power trace $\frac{1}{n!} \sum_f \det(A(f(a), f(b)))$. -/
def discreteExteriorTrace {α : Type*} [Fintype α] (A : α → α → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ *
    ∑ f : Fin n → α, ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℂ) * ∏ k : Fin n, A (f k) (f (π k))

theorem discreteExteriorTrace_def {α : Type*} [Fintype α] (A : α → α → ℂ) (n : ℕ) :
    discreteExteriorTrace A n = (n.factorial : ℂ)⁻¹ *
      ∑ f : Fin n → α, ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) * ∏ k : Fin n, A (f k) (f (π k)) := by rw [discreteExteriorTrace]

theorem discreteExteriorTrace_eq_sum_det {α : Type*} [Fintype α] (A : α → α → ℂ) (n : ℕ) :
    discreteExteriorTrace A n =
      (n.factorial : ℂ)⁻¹ * ∑ f : Fin n → α, (Matrix.of fun a b ↦ A (f a) (f b)).det := by
  rw [discreteExteriorTrace_def]; congr 1; exact Finset.sum_congr rfl fun f _ ↦ by
    rw [← wedgeExteriorEntry_eq_sum_perm, wedgeExteriorEntry_eq_det]

theorem discreteExteriorTrace_eq_sum_wedgeExteriorEntry {α : Type*} [Fintype α]
    (A : α → α → ℂ) (n : ℕ) :
    discreteExteriorTrace A n =
      (n.factorial : ℂ)⁻¹ * ∑ f : Fin n → α, wedgeExteriorEntry A f := by
  simp_rw [wedgeExteriorEntry_eq_det, discreteExteriorTrace_eq_sum_det]

/-- Ordered $n$-th exterior-power trace $\sum_{i_1 < \cdots < i_n}
\langle e_{i_1} \wedge \cdots \wedge e_{i_n} \mid \Lambda^n(A)
(e_{i_1} \wedge \cdots \wedge e_{i_n}) \rangle$ from eq. (51). -/
def orderedDiscreteExteriorTrace {α : Type*} [Fintype α] [LinearOrder α]
    (A : α → α → ℂ) (n : ℕ) : ℂ :=
  ∑ f : { f : Fin n → α // StrictMono f }, wedgeExteriorEntry A f.1

theorem orderedDiscreteExteriorTrace_def {α : Type*} [Fintype α] [LinearOrder α]
    (A : α → α → ℂ) (n : ℕ) :
    orderedDiscreteExteriorTrace A n = ∑ f : { f : Fin n → α // StrictMono f },
      wedgeExteriorEntry A f.1 := by rw [orderedDiscreteExteriorTrace]

private def strictMonoPermEquivInj {α : Type*} [LinearOrder α] (n : ℕ) :
    ({ g : Fin n → α // StrictMono g } × Equiv.Perm (Fin n)) ≃
      { f : Fin n → α // Function.Injective f } where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun f :=
    ⟨⟨f.1 ∘ Tuple.sort f.1,
      (Tuple.monotone_sort f.1).strictMono_of_injective (f.2.comp (Tuple.sort f.1).injective)⟩,
      (Tuple.sort f.1)⁻¹⟩
  left_inv p := by
    rcases p with ⟨⟨g, hg⟩, π⟩
    have hsort : (g ∘ π) ∘ Tuple.sort (g ∘ π) = g := by
      rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
        (Tuple.sort_eq_refl_iff_monotone).2 hg.monotone, Equiv.coe_refl, Function.comp_id]
    have hπ : Tuple.sort (g ∘ π) = π⁻¹ := by
      ext i; exact congrArg Fin.val (π.eq_symm_apply.2 (hg.injective (congrFun hsort i)))
    exact Prod.ext (Subtype.ext hsort) (by dsimp only; rw [hπ, inv_inv])
  right_inv f := by ext i; simp [Function.comp_apply]

/-- Eq. (51): ordered wedge-basis trace equals the symmetrized `n!` permutation trace. -/
theorem orderedDiscreteExteriorTrace_eq_discreteExteriorTrace {α : Type*} [Fintype α]
    [LinearOrder α] (A : α → α → ℂ) (n : ℕ) :
    orderedDiscreteExteriorTrace A n = discreteExteriorTrace A n := by
  classical
  rw [orderedDiscreteExteriorTrace_def, discreteExteriorTrace_eq_sum_det]
  have hfilt : ∑ f : Fin n → α, (Matrix.of fun a b ↦ A (f a) (f b)).det =
      ∑ f : { f : Fin n → α // Function.Injective f },
        (Matrix.of fun a b ↦ A (f.1 a) (f.1 b)).det := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (Function.Injective : (Fin n → α) → Prop)]
    have hzero : ∑ f ∈ Finset.univ.filter (fun g : Fin n → α ↦ ¬ Function.Injective g),
        (Matrix.of fun a b ↦ A (f a) (f b)).det = 0 := by
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hnot := (Finset.mem_filter.1 hf).2; rw [Function.Injective] at hnot; push Not at hnot
      obtain ⟨a, b, hfab, hab⟩ := hnot
      exact Matrix.det_zero_of_row_eq hab (funext fun c ↦ by simp [hfab])
    rw [hzero, add_zero]
    exact (Finset.sum_coe_sort (Finset.univ.filter (Function.Injective : (Fin n → α) → Prop))
      fun f ↦ (Matrix.of fun a b ↦ A (f a) (f b)).det).symm.trans
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl)
  rw [hfilt, ← Fintype.sum_equiv (strictMonoPermEquivInj n) _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type]
  have hconst (g : { g : Fin n → α // StrictMono g }) (π : Equiv.Perm (Fin n)) :
      (Matrix.of fun a b ↦ A ((strictMonoPermEquivInj n (g, π)).1 a)
          ((strictMonoPermEquivInj n (g, π)).1 b)).det = wedgeExteriorEntry A g.1 := by
    rw [wedgeExteriorEntry_eq_det]
    exact Matrix.det_submatrix_equiv_self π (Matrix.of fun a b ↦ A (g.1 a) (g.1 b))
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private def arrowProdEquiv {n m m' : ℕ} :
    (Fin n → Fin m × Fin m') ≃ (Fin n → Fin m) × (Fin n → Fin m') where
  toFun f := (fun k ↦ (f k).1, fun k ↦ (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Eq. (52): 4D tensor exterior trace expansion. -/
theorem discreteExteriorTrace_tensor4D_eq_sum_ij {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ) (n : ℕ) :
    discreteExteriorTrace (tensor4D K w w' r r') n =
      (n.factorial : ℂ)⁻¹ *
        ∑ i : Fin n → Fin m, ∑ j : Fin n → Fin m', ∑ π : Equiv.Perm (Fin n),
          (Equiv.Perm.sign π : ℂ) *
            ∏ k : Fin n, tensor4D K w w' r r' (i k, j k) (i (π k), j (π k)) := by
  rw [discreteExteriorTrace_def]; congr 1; exact (Fintype.sum_equiv arrowProdEquiv
    (fun f : Fin n → Fin m × Fin m' ↦ ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
      ∏ k : Fin n, tensor4D K w w' r r' (f k) (f (π k)))
    (fun p : (Fin n → Fin m) × (Fin n → Fin m') ↦ ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℂ) *
        ∏ k : Fin n, tensor4D K w w' r r' (p.1 k, p.2 k) (p.1 (π k), p.2 (π k)))
    fun _ ↦ rfl).trans (Fintype.sum_prod_type _)

theorem discreteExteriorTrace_tensor4D_eq_sum_det {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ) (n : ℕ) :
    discreteExteriorTrace (tensor4D K w w' r r') n =
      (n.factorial : ℂ)⁻¹ * ∑ f : Fin n → Fin m × Fin m',
        (∏ k : Fin n, w (f k).1 * w' (f k).2) *
          (Matrix.of fun a b ↦
            K (r (f a).1, r' (f a).2) (r (f b).1, r' (f b).2)).det := by
  rw [discreteExteriorTrace_eq_sum_det]; congr 1
  exact Finset.sum_congr rfl fun f _ ↦ Matrix.det_mul_row (fun b ↦ w (f b).1 * w' (f b).2)
    (Matrix.of fun a b ↦ K (r (f a).1, r' (f a).2) (r (f b).1, r' (f b).2))

theorem orderedDiscreteExteriorTrace_tensor4D_eq {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ) (n : ℕ) :
    orderedDiscreteExteriorTrace
        (fun p q : Fin m ×ₗ Fin m' ↦ tensor4D K w w' r r' (ofLex p) (ofLex q)) n =
      discreteExteriorTrace (tensor4D K w w' r r') n := by
  rw [orderedDiscreteExteriorTrace_eq_discreteExteriorTrace, discreteExteriorTrace_def,
    discreteExteriorTrace_def]; congr 1

/-- Eq. (50) for the 4D discrete tensor `tensor4D`. -/
theorem det_one_add_smul_tensor4D_eq_tsum {m m' : ℕ} (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ) (z : ℂ) :
    (1 + z • Matrix.of (tensor4D K w w' r r')).det =
      1 + ∑' n : ℕ, z ^ (n + 1) * discreteExteriorTrace (tensor4D K w w' r r') (n + 1) := by
  have hmat : Matrix.of (tensor4D K w w' r r') =
      Matrix.of fun p q : Fin m × Fin m' ↦
        (w q.1 * w' q.2) * K (r p.1, r' p.2) (r q.1, r' q.2) := by
    ext p q; simp [tensor4D_apply]
  rw [hmat, Matrix.det_one_add_smul_mul_col_eq_tsum (fun q : Fin m × Fin m' ↦ w q.1 * w' q.2)
    (fun p q ↦ K (r p.1, r' p.2) (r q.1, r' q.2)) z]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [discreteExteriorTrace_tensor4D_eq_sum_det]; ring

end DiscreteExteriorTrace

/-! ### 3. 2D Compound Kernel, Antisymmetrizer $Q_n$, and Exterior Trace (eq. (56)) -/

section CompoundKernelAndTrace

/-- $n$-th compound kernel $K_n(\mathbf{x}, \mathbf{y}) = \det(K(x_i, y_j))_{i,j=0}^{n-1}$. -/
def compoundKernel {α : Type*} (K : α → α → ℂ) (n : ℕ) (x y : Fin n → α) : ℂ :=
  (Matrix.of fun i j ↦ K (x i) (y j)).det

theorem compoundKernel_def {α : Type*} (K : α → α → ℂ) (n : ℕ) (x y : Fin n → α) :
    compoundKernel K n x y =
      (Matrix.of fun i j ↦ K (x i) (y j)).det := by rw [compoundKernel]

theorem compoundKernel_conj_symm {α : Type*} {K : α → α → ℂ}
    (hK_symm : ∀ x y, starRingEnd ℂ (K y x) = K x y) (n : ℕ) (x y : Fin n → α) :
    starRingEnd ℂ (compoundKernel K n y x) = compoundKernel K n x y := by
  rw [compoundKernel_def, compoundKernel_def, RingHom.map_det, ← Matrix.det_transpose]
  congr 1; ext i j; simp [hK_symm]

/-- Antisymmetrization operator
$Q_n \Psi(\mathbf{x}) = (n!)^{-1/2} \sum_{\pi \in S_n} \mathrm{sgn}(\pi)
\Psi(\mathbf{x} \circ \pi)$ on $L^2(X^n, \mu^n)$ from lines 1243–1260. -/
def antisymmetrizerL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) •
      (Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π⁻¹)
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ)
          π⁻¹)).toContinuousLinearMap

theorem antisymmetrizerL2_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) :
    antisymmetrizerL2 μ n = ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) •
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) •
        (Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π⁻¹)
          (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ)
            π⁻¹)).toContinuousLinearMap := by rw [antisymmetrizerL2]

private lemma piCongrLeft_inv_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (x : Fin n → X) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π⁻¹ x = x ∘ π := by
  ext i; rw [MeasurableEquiv.coe_piCongrLeft]
  conv_lhs => rw [← Equiv.apply_symm_apply π⁻¹ i]
  exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n ↦ X) π⁻¹ x (π i)

private lemma coeFn_sum_lp {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    (s : Finset ι) (u : ι → Lp ℂ 2 μ) :
    ⇑(∑ i ∈ s, u i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx; exact hx.trans (Pi.zero_apply x)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

theorem coeFn_antisymmetrizerL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) (u : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    (antisymmetrizerL2 μ n u : (Fin n → X) → ℂ) =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      fun x ↦ (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * u (x ∘ π) := by
  let U : Equiv.Perm (Fin n) →
      Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
    fun π ↦ (Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π⁻¹)
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ)
        π⁻¹)).toContinuousLinearMap
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ π : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign π : ℂ) • U π) u) x = (Equiv.Perm.sign π : ℂ) * u (x ∘ π) := by
    rw [Filter.eventually_all]; intro π
    filter_upwards [Lp.coeFn_smul (Equiv.Perm.sign π : ℂ) (U π u),
      Lp.coeFn_compMeasurePreserving u
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π⁻¹)] with x hsmul hperm
    change ((Equiv.Perm.sign π : ℂ) • U π u) x = _
    rw [hsmul, Pi.smul_apply, smul_eq_mul]; congr 1
    change (Lp.compMeasurePreserving _ _ u) x = u (x ∘ π)
    rw [hperm, Function.comp_apply, piCongrLeft_inv_apply]
  have hclm : antisymmetrizerL2 μ n u = ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) •
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℂ) • U π) u := by
    rw [antisymmetrizerL2_def]; simp [U]
  rw [hclm]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹)
    (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℂ) • U π) u),
    coeFn_sum_lp Finset.univ (fun π : Equiv.Perm (Fin n) ↦ ((Equiv.Perm.sign π : ℂ) • U π) u),
    hall] with x hx1 hx2 hx3; rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ hx3 π)

/-- Self-adjointness $\langle Q_n \phi, \psi \rangle = \langle \phi, Q_n \psi \rangle$
from lines 1245–1260. -/
theorem antisymmetrizerL2_isSelfAdjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) : IsSelfAdjoint (antisymmetrizerL2 μ n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ; simp only [ContinuousLinearMap.coe_coe]
  have hinner (u v : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ)) :
      ⟪antisymmetrizerL2 μ n u, v⟫_ℂ = (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
          ∫ x : Fin n → X, starRingEnd ℂ (u (x ∘ π)) * v x ∂(Measure.pi fun _ ↦ μ) := by
    rw [L2.inner_def]
    have hint_all (π : Equiv.Perm (Fin n)) : Integrable
        (fun x : Fin n → X ↦ starRingEnd ℂ (u (x ∘ π)) * v x) (Measure.pi fun _ ↦ μ) :=
      memLp_one_iff_integrable.1 ((MemLp.ae_eq
        (.of_forall fun x ↦ by simp [piCongrLeft_inv_apply, RCLike.star_def])
        ((Lp.memLp u).comp_measurePreserving
          (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π⁻¹)).star).mul
        (Lp.memLp v))
    have hcoe : (fun x : Fin n → X ↦ ⟪(antisymmetrizerL2 μ n u) x, v x⟫_ℂ) =ᵐ[
        Measure.pi fun _ ↦ μ] fun x ↦ (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            (Equiv.Perm.sign π : ℂ) * (starRingEnd ℂ (u (x ∘ π)) * v x) := by
      filter_upwards [coeFn_antisymmetrizerL2 μ n u] with x hx
      rw [hx, RCLike.inner_apply, map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal, map_sum,
        mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun π _ ↦ by rw [map_mul, map_intCast]; ring
    rw [integral_congr_ae hcoe, integral_const_mul,
      integral_finsetSum Finset.univ fun π _ ↦ (hint_all π).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun π _ ↦ integral_const_mul _ _
  rw [hinner φ ψ, ← inner_conj_symm, hinner ψ φ, map_mul, ← Complex.ofReal_inv,
    Complex.conj_ofReal, map_sum]
  congr 1; refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_
  rw [Equiv.inv_apply, map_mul, map_intCast, Equiv.Perm.sign_inv]; congr 1
  have hconj (σ : Equiv.Perm (Fin n)) : starRingEnd ℂ
      (∫ x : Fin n → X, starRingEnd ℂ (ψ (x ∘ σ)) * φ x ∂(Measure.pi fun _ ↦ μ)) =
      ∫ x : Fin n → X, starRingEnd ℂ (φ x) * ψ (x ∘ σ) ∂(Measure.pi fun _ ↦ μ) := by
    rw [← integral_conj]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [hconj π⁻¹,
    ← (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π).integral_comp']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hx1 : MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π x = x ∘ ⇑(π⁻¹) := by
    simpa only [inv_inv] using piCongrLeft_inv_apply (π := π⁻¹) x
  dsimp only; rw [hx1, show (x ∘ ⇑(π⁻¹)) ∘ ⇑π = x from funext fun i ↦ by simp]

/-- Genuine orthogonal projection onto antisymmetric functions: $P_n = (n!)^{-1/2} Q_n$. -/
def orthoAntisymmetrizerL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) • antisymmetrizerL2 μ n

theorem orthoAntisymmetrizerL2_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) :
    orthoAntisymmetrizerL2 μ n =
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) • antisymmetrizerL2 μ n := by
  rw [orthoAntisymmetrizerL2]

private lemma memLp_fin_prod_of_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {n : ℕ} {f : Fin n → α → ℂ} (hf_m : ∀ k, Measurable (f k))
    {C : ℝ} (hf_bd : ∀ k x, ‖f k x‖ ≤ C) :
    MemLp (fun x ↦ ∏ k : Fin n, f k x) 2 ν :=
  MemLp.of_bound (Finset.measurable_prod Finset.univ fun k _ ↦ hf_m k).aestronglyMeasurable
    (C ^ n) (ae_of_all _ fun x ↦ by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hf_bd k x).trans_eq
        (by simp))

private lemma measurable_pi_coord_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {K : X → Y → Z} (hK : Measurable (fun p : X × Y ↦ K p.1 p.2))
    {n : ℕ} (i j : Fin n) :
    Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ K (p.1 i) (p.2 j)) := by
  have hp : Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ (p.1 i, p.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact hK.comp hp

/-- $n$-fold tensor kernel $(x, y) \mapsto \prod_{k=0}^{n-1} K(x_k, y_k)$ on $L^2((X^n)^2)$. -/
def tensorKernelL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    Lp ℂ 2 ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  (memLp_fin_prod_of_bound (f := fun k (p : (Fin n → X) × (Fin n → X)) ↦ K (p.1 k) (p.2 k))
    (fun k ↦ measurable_pi_coord_comp hK_meas k k)
    (fun k p ↦ hK_bd.choose_spec (p.1 k) (p.2 k))).toLp _

theorem tensorKernelL2_def {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    (tensorKernelL2 μ hK_meas hK_bd n : (Fin n → X) × (Fin n → X) → ℂ) =ᵐ[
        (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)]
      fun p ↦ ∏ k : Fin n, K (p.1 k) (p.2 k) := by rw [tensorKernelL2]; exact MemLp.coeFn_toLp _

/-- $n$-fold tensor power operator $\Lambda^n(T)$ on $L^2(X^n, \mu^n)$. -/
def tensorPowerOp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  hilbertSchmidtIntegralCLM (tensorKernelL2 μ hK_meas hK_bd n)

theorem tensorPowerOp_def {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    tensorPowerOp μ hK_meas hK_bd n =
      hilbertSchmidtIntegralCLM (tensorKernelL2 μ hK_meas hK_bd n) := by rw [tensorPowerOp]

private lemma measurable_compoundKernel {X : Type*} [MeasurableSpace X] {K : X → X → ℂ}
    (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2)) (n : ℕ) :
    Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ compoundKernel K n p.1 p.2) := by
  simp_rw [compoundKernel_def, Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_sum Finset.univ fun π _ ↦ measurable_const.mul
    (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_coord_comp hK_meas (π j) j)

/-- Square-integrable compound kernel $K_n(\mathbf{x}, \mathbf{y}) = \det(K(x_i, y_j))$ on
$L^2((X^n)^2)$. -/
def compoundKernelL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    Lp ℂ 2 ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  (MemLp.of_bound (measurable_compoundKernel hK_meas n).aestronglyMeasurable
    ((n : ℝ) ^ ((n : ℝ) / 2) * (max hK_bd.choose 0) ^ n) (ae_of_all _ fun p ↦ by
      rw [compoundKernel_def]; exact Matrix.norm_det_le_rpow_of_le (le_max_right _ _) fun i j ↦
        (hK_bd.choose_spec _ _).trans (le_max_left _ _))).toLp _

theorem coeFn_compoundKernelL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    (compoundKernelL2 μ hK_meas hK_bd n : (Fin n → X) × (Fin n → X) → ℂ) =ᵐ[
        (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)]
      fun p ↦ compoundKernel K n p.1 p.2 := by rw [compoundKernelL2]; exact MemLp.coeFn_toLp _

/-- Exact operator kernel identity for $Q_n \Lambda^n(T) Q_n$ (lines 1266–1302):
$Q_n \Lambda^n(T) Q_n = \mathcal{T}_{K_n}$. -/
theorem antisymmetrizer_comp_tensorPowerOp_comp_antisymmetrizer_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_meas : Measurable (fun p : X × X ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C) (n : ℕ) :
    antisymmetrizerL2 μ n ∘L tensorPowerOp μ hK_meas hK_bd n ∘L antisymmetrizerL2 μ n =
      hilbertSchmidtIntegralCLM (compoundKernelL2 μ hK_meas hK_bd n) := by
  let μn := Measure.pi fun _ : Fin n ↦ μ
  let T_n := tensorPowerOp μ hK_meas hK_bd n
  ext1 u; refine Lp.ext ?_
  have hQ₁ := coeFn_antisymmetrizerL2 μ n u
  have hT_coe := coeFn_hilbertSchmidtIntegralCLM (tensorKernelL2 μ hK_meas hK_bd n)
    (antisymmetrizerL2 μ n u)
  have hK_fst := Measure.ae_ae_of_ae_prod (tensorKernelL2_def μ hK_meas hK_bd n)
  have hT_all : ∀ᵐ x ∂μn, ∀ π₂ : Equiv.Perm (Fin n), (T_n (antisymmetrizerL2 μ n u)) (x ∘ π₂) =
      ∫ y : Fin n → X, (tensorKernelL2 μ hK_meas hK_bd n) (x ∘ π₂, y) *
        (antisymmetrizerL2 μ n u) y ∂μn := by
    rw [Filter.eventually_all]; intro π₂
    filter_upwards [(MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ)
        π₂⁻¹).quasiMeasurePreserving.ae_eq_comp hT_coe] with x hx
    change _ = ∫ y, (tensorKernelL2 μ hK_meas hK_bd n) (x ∘ π₂, y) * _ ∂μn
    simpa [T_n, tensorPowerOp_def, Function.comp_apply, piCongrLeft_inv_apply] using hx
  have hK_all : ∀ᵐ x ∂μn, ∀ π₂ : Equiv.Perm (Fin n), ∀ᵐ y ∂μn,
      (tensorKernelL2 μ hK_meas hK_bd n) (x ∘ π₂, y) = ∏ k : Fin n, K (x (π₂ k)) (y k) := by
    rw [Filter.eventually_all]; intro π₂
    filter_upwards [(MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ)
        π₂⁻¹).quasiMeasurePreserving.ae_eq_comp hK_fst] with x hx
    filter_upwards [hx] with y hy
    simpa [Function.comp_apply, piCongrLeft_inv_apply] using hy
  filter_upwards [coeFn_antisymmetrizerL2 μ n (T_n (antisymmetrizerL2 μ n u)), hT_all, hK_all,
    coeFn_hilbertSchmidtIntegralCLM (compoundKernelL2 μ hK_meas hK_bd n) u,
    Measure.ae_ae_of_ae_prod (coeFn_compoundKernelL2 μ hK_meas hK_bd n)] with
    x hxQ₂ hxT hxK hxC hxCfst
  change (antisymmetrizerL2 μ n (T_n (antisymmetrizerL2 μ n u))) x =
    (hilbertSchmidtIntegralCLM (compoundKernelL2 μ hK_meas hK_bd n) u) x
  rw [hxQ₂, hxC, integral_congr_ae (hxCfst.mono fun y hy ↦ congrArg (· * u y) hy)]
  have hint_z (π : Equiv.Perm (Fin n)) : Integrable
      (fun z : Fin n → X ↦ (∏ j : Fin n, K (x j) (z (π j))) * u z) μn :=
    memLp_one_iff_integrable.1 ((memLp_fin_prod_of_bound (ν := μn)
      (f := fun j (z : Fin n → X) ↦ K (x j) (z (π j)))
      (fun j ↦ hK_meas.comp (measurable_const.prodMk (measurable_pi_apply (π j))))
      (fun j z ↦ hK_bd.choose_spec _ _)).mul (Lp.memLp u))
  have hterm (π₂ : Equiv.Perm (Fin n)) : (T_n (antisymmetrizerL2 μ n u)) (x ∘ π₂) =
      (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * ∑ π₁ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π₁ : ℂ) *
          ∫ z : Fin n → X, (∏ j : Fin n, K (x j) (z ((π₂ * π₁)⁻¹ j))) * u z ∂μn := by
    rw [hxT π₂]
    have hae_eq : (fun y : Fin n → X ↦ (tensorKernelL2 μ hK_meas hK_bd n) (x ∘ π₂, y) *
          (antisymmetrizerL2 μ n u) y) =ᵐ[μn] fun y ↦ (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
          ∑ π₁ : Equiv.Perm (Fin n), (Equiv.Perm.sign π₁ : ℂ) *
            ((∏ k : Fin n, K (x (π₂ k)) (y k)) * u (y ∘ π₁)) := by
      filter_upwards [hxK π₂, hQ₁] with y hyK hyQ; rw [hyK, hyQ, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_pi (π₁ : Equiv.Perm (Fin n)) : Integrable (fun y : Fin n → X ↦
        (Equiv.Perm.sign π₁ : ℂ) * ((∏ k : Fin n, K (x (π₂ k)) (y k)) * u (y ∘ π₁))) μn := by
      have hu_mp : MemLp (fun y : Fin n → X ↦ u (y ∘ π₁)) 2 μn :=
        MemLp.ae_eq (.of_forall fun y ↦ by simp [piCongrLeft_inv_apply])
          ((Lp.memLp u).comp_measurePreserving
            (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π₁⁻¹))
      have hprod_mem := (memLp_fin_prod_of_bound (ν := μn)
        (f := fun k (y : Fin n → X) ↦ K (x (π₂ k)) (y k))
        (fun k ↦ hK_meas.comp (measurable_const.prodMk (measurable_pi_apply k)))
        (fun k y ↦ hK_bd.choose_spec _ _)).const_mul (Equiv.Perm.sign π₁ : ℂ)
      exact (memLp_one_iff_integrable.1 (hprod_mem.mul hu_mp)).congr
        (.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
    rw [integral_congr_ae hae_eq, integral_const_mul,
      integral_finsetSum Finset.univ fun π₁ _ ↦ hint_pi π₁]
    congr 1; refine Finset.sum_congr rfl fun π₁ _ ↦ ?_; rw [integral_const_mul]; congr 1
    rw [← (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π₁).integral_comp']
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hz1 : MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) π₁ z = z ∘ ⇑(π₁⁻¹) := by
      simpa only [inv_inv] using piCongrLeft_inv_apply (π := π₁⁻¹) z
    change (∏ k : Fin n, K (x (π₂ k)) (MeasurableEquiv.piCongrLeft (fun _ ↦ X) π₁ z k)) *
        u ((MeasurableEquiv.piCongrLeft (fun _ ↦ X) π₁ z) ∘ π₁) = _
    rw [hz1, show (z ∘ ⇑(π₁⁻¹)) ∘ ⇑π₁ = z from funext fun i ↦ by simp]
    dsimp only [Function.comp_apply]
    rw [Fintype.prod_equiv π₂ (fun k ↦ K (x (π₂ k)) (z (π₁⁻¹ k)))
      (fun j ↦ K (x j) (z ((π₂ * π₁)⁻¹ j))) fun k ↦ by simp [mul_inv_rev]]
  simp_rw [hterm]
  have hreidx_sum (π₂ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign π₂ : ℂ) *
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * ∑ π₁ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π₁ : ℂ) *
          ∫ z : Fin n → X, (∏ j : Fin n, K (x j) (z ((π₂ * π₁)⁻¹ j))) * u z ∂μn)) =
      (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) *
          ∫ z : Fin n → X, (∏ j : Fin n, K (x j) (z (π j))) * u z ∂μn := by
    rw [← mul_left_comm, Finset.mul_sum]; congr 1
    refine Fintype.sum_equiv ((Equiv.mulLeft π₂).trans (Equiv.inv _)) _ _ fun π₁ ↦ ?_
    change (Equiv.Perm.sign π₂ : ℂ) * ((Equiv.Perm.sign π₁ : ℂ) * _) = _
    rw [← mul_assoc, show (Equiv.Perm.sign π₂ : ℂ) * (Equiv.Perm.sign π₁ : ℂ) =
      (Equiv.Perm.sign ((π₂ * π₁)⁻¹) : ℂ) by
        rw [Equiv.Perm.sign_inv, map_mul, Units.val_mul, Int.cast_mul]]; rfl
  simp_rw [hreidx_sum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hsq : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hsqrt : (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
      ((n.factorial : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) = 1 := by
    rw [← mul_assoc, mul_comm _ (n.factorial : ℂ), mul_assoc, ← mul_inv, hsq,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  rw [← mul_assoc (n.factorial : ℂ) _ _, ← mul_assoc _ _ (∑ π : Equiv.Perm (Fin n), _),
    hsqrt, one_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun π _ ↦ (hint_z π).const_mul _]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, compoundKernel_def, det_eq_sum_perm_row]

/-- Eq. (56): integral identity relating the antisymmetrized
diagonal integral to `MeasureTheory.kernelDetIntegral`. -/
theorem kernel2DExteriorTrace_eq (a b c d : ℝ) (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ *
        ∫ x : Fin n → (Set.Icc a b × Set.Icc c d),
          (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
            ∏ k : Fin n, K ((x k).1.1, (x k).2.1) ((x (π k)).1.1, (x (π k)).2.1))
          ∂(Measure.pi fun _ ↦ rectMeasure a b c d) =
      (n.factorial : ℂ)⁻¹ *
        MeasureTheory.kernelDetIntegral
          (fun p ↦ K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1)) (rectMeasure a b c d) n := by
  congr 1; rw [MeasureTheory.kernelDetIntegral_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact (det_eq_sum_perm_row fun i j ↦ K ((x i).1.1, (x i).2.1) ((x j).1.1, (x j).2.1)).symm

theorem factorized_kernel_measurable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {E : X → Ω → ℂ}
    (hE_meas : Measurable (fun q : X × Ω ↦ E q.1 q.2))
    {K : X → X → ℂ} (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν) :
    Measurable (fun p : X × X ↦ K p.1 p.2) := by
  have hm : StronglyMeasurable (fun q : (X × X) × Ω ↦
      E q.1.1 q.2 * starRingEnd ℂ (E q.1.2 q.2)) :=
    ((hE_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (Complex.conjCLE.continuous.measurable.comp
        (hE_meas.comp (measurable_fst.snd.prodMk measurable_snd)))).stronglyMeasurable
  rw [show (fun p : X × X ↦ K p.1 p.2) =
      fun p ↦ ∫ ω, E p.1 ω * starRingEnd ℂ (E p.2 ω) ∂ν from funext fun p ↦ hK_eq p.1 p.2]
  exact hm.integral_prod_right'.measurable

theorem factorized_kernel_norm_le {X Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {E : X → Ω → ℂ} {B : ℝ} (hE_bd : ∀ x ω, ‖E x ω‖ ≤ B)
    {K : X → X → ℂ} (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν)
    (x y : X) : ‖K x y‖ ≤ (max B 0) ^ 2 * ν.real Set.univ := by
  rw [hK_eq x y]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul ((hE_bd x ω).trans (le_max_left _ _)) ((hE_bd y ω).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- Exact operator-trace identity for eq. (56) when $K(x, y) = \int_\Omega E(x, \omega)
E^*(y, \omega)\,d\nu(\omega)$. -/
theorem operatorTrace_antisymmetrizer_tensorPowerOp_eq
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Ω) [IsFiniteMeasure ν]
    {E : X → Ω → ℂ} (hE_meas : Measurable (fun q : X × Ω ↦ E q.1 q.2))
    {B : ℝ} (hE_bd : ∀ x ω, ‖E x ω‖ ≤ B)
    {K : X → X → ℂ} (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν) (n : ℕ) :
    let Q := antisymmetrizerL2 μ n
    let T_n := tensorPowerOp μ (factorized_kernel_measurable ν hE_meas hK_eq)
      ⟨(max B 0) ^ 2 * ν.real Set.univ, fun x y ↦ factorized_kernel_norm_le ν hE_bd hK_eq x y⟩ n
    (Q ∘L T_n ∘L Q).nuclearENorm < ⊤ ∧
      (Q ∘L T_n ∘L Q).operatorTrace =
        MeasureTheory.kernelDetIntegral (fun p : X × X ↦ K p.1 p.2) μ n ∧
      (orthoAntisymmetrizerL2 μ n ∘L T_n ∘L orthoAntisymmetrizerL2 μ n).operatorTrace =
        (n.factorial : ℂ)⁻¹ *
          MeasureTheory.kernelDetIntegral (fun p : X × X ↦ K p.1 p.2) μ n := by
  intro Q T_n
  let μn := Measure.pi fun _ : Fin n ↦ μ
  let νn := Measure.pi fun _ : Fin n ↦ ν
  let hK_meas := factorized_kernel_measurable ν hE_meas hK_eq
  let hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C :=
    ⟨(max B 0) ^ 2 * ν.real Set.univ, fun x y ↦ factorized_kernel_norm_le ν hE_bd hK_eq x y⟩
  let G_n : (Fin n → X) × (Fin n → Ω) → ℂ := fun p ↦
    ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) * (Matrix.of fun i j ↦ E (p.1 i) (p.2 j)).det
  have hG_meas : Measurable G_n := by
    refine measurable_const.mul ?_
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun π _ ↦ measurable_const.mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_coord_comp hE_meas (π j) j)
  have hG_mem : MemLp G_n 2 (μn.prod νn) := MemLp.of_bound hG_meas.aestronglyMeasurable
    (‖((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹)‖ * ((n : ℝ) ^ ((n : ℝ) / 2) * (max B 0) ^ n))
    (ae_of_all _ fun p ↦ by
      dsimp only [G_n]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_det_le_rpow_of_le (le_max_right _ _) fun i j ↦
        (hE_bd _ _).trans (le_max_left _ _)) (norm_nonneg _))
  let G_n_Lp : Lp ℂ 2 (μn.prod νn) := hG_mem.toLp G_n
  have hG_ae : (G_n_Lp : (Fin n → X) × (Fin n → Ω) → ℂ) =ᵐ[μn.prod νn] G_n := hG_mem.coeFn_toLp
  have hcomp_eq (x y : Fin n → X) :
      compoundKernel K n x y = ∫ s : Fin n → Ω, G_n (x, s) * starRingEnd ℂ (G_n (y, s)) ∂νn := by
    have hsqrt : ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) *
        starRingEnd ℂ ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) = (n.factorial : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    have hint_prod (ρ σ : Equiv.Perm (Fin n)) : Integrable
        (fun s : Fin n → Ω ↦ (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin n, E (x (ρ j)) (s j) * starRingEnd ℂ (E (y (σ j)) (s j))) νn := by
      have hm := (memLp_fin_prod_of_bound (ν := νn)
        (f := fun j (s : Fin n → Ω) ↦ E (x (ρ j)) (s j) * starRingEnd ℂ (E (y (σ j)) (s j)))
        (fun j ↦ (hE_meas.comp (measurable_const.prodMk (measurable_pi_apply j))).mul
          (Complex.conjCLE.continuous.measurable.comp
            (hE_meas.comp (measurable_const.prodMk (measurable_pi_apply j)))))
        (C := (max B 0) ^ 2) fun j s ↦ by
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul ((hE_bd _ _).trans (le_max_left _ _))
            ((hE_bd _ _).trans (le_max_left _ _)) (norm_nonneg _)
            (le_max_right _ _)).const_mul ((Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ))
      exact (hm.integrable one_le_two).congr (.of_forall fun _ ↦ rfl)
    have hexp : (fun s : Fin n → Ω ↦ G_n (x, s) * starRingEnd ℂ (G_n (y, s))) =
        fun s ↦ (n.factorial : ℂ)⁻¹ * ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
            ∏ j : Fin n, E (x (ρ j)) (s j) * starRingEnd ℂ (E (y (σ j)) (s j)) := by
      ext s; dsimp only [G_n]; rw [map_mul, RingHom.map_det, Matrix.det_apply', Matrix.det_apply']
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [mul_mul_mul_comm, hsqrt, Finset.sum_mul_sum]; congr 1
      exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun ρ _ ↦
      integrable_finsetSum Finset.univ fun σ _ ↦ hint_prod ρ σ]
    have hsum_eq : (∑ ρ : Equiv.Perm (Fin n), ∫ s : Fin n → Ω, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin n, E (x (ρ j)) (s j) * starRingEnd ℂ (E (y (σ j)) (s j)) ∂νn) =
        ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
            ∏ j : Fin n, K (x (ρ j)) (y (σ j)) := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun σ _ ↦ hint_prod ρ σ]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
        (fun j s ↦ E (x (ρ j)) s * starRingEnd ℂ (E (y (σ j)) s))]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ (hK_eq _ _).symm)
    rw [hsum_eq, sum_perm_mul_perm_eq (fun i j ↦ K (x i) (y j)), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), one_mul, compoundKernel_def]
  have hop_eq : Q ∘L T_n ∘L Q =
      hilbertSchmidtIntegralCLM G_n_Lp ∘L
        ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM G_n_Lp) := by
    rw [antisymmetrizer_comp_tensorPowerOp_comp_antisymmetrizer_eq μ hK_meas hK_bd n,
      adjoint_hilbertSchmidtIntegralCLM, ← hilbertSchmidtIntegralCLM_compKernelL2,
      compKernelL2_adjoint_eq_of_ae G_n_Lp hG_ae hcomp_eq (compoundKernelL2 μ hK_meas hK_bd n)
        (coeFn_compoundKernelL2 μ hK_meas hK_bd n)]
  obtain ⟨htc, htr⟩ := MeasureTheory.operatorTrace_comp_adjoint_eq_integral_diag G_n_Lp hG_ae
    (K := fun p : (Fin n → X) × (Fin n → X) ↦ compoundKernel K n p.1 p.2)
    (.of_forall fun x ↦ hcomp_eq x x)
  rw [← hop_eq] at htc htr
  have htr_eq : (Q ∘L T_n ∘L Q).operatorTrace =
      MeasureTheory.kernelDetIntegral (fun p : X × X ↦ K p.1 p.2) μ n := by
    rw [htr, MeasureTheory.kernelDetIntegral_def]
    exact integral_congr_ae (.of_forall fun _ ↦ rfl)
  have hortho : orthoAntisymmetrizerL2 μ n ∘L T_n ∘L orthoAntisymmetrizerL2 μ n =
      (n.factorial : ℂ)⁻¹ • (Q ∘L T_n ∘L Q) := by
    rw [orthoAntisymmetrizerL2_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul, smul_smul, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [Complex.ofReal_natCast]; rfl
  refine ⟨htc, htr_eq, ?_⟩; rw [hortho, ContinuousLinearMap.operatorTrace_smul, htr_eq]

end CompoundKernelAndTrace

/-! ### 4. Compound Kernel Positivity (`compoundKernel_posSemidef_matrix`, `compoundKernel_L2PD`)
-/

section CompoundPositivity

private lemma det_gram_eq_inv_factorial_sum_det_mul_conj {n : ℕ} {ι : Type*} [Fintype ι]
    (X Y : Fin n → ι → ℂ) :
    (Matrix.of fun i j ↦ ∑ r : ι, X i r * starRingEnd ℂ (Y j r)).det =
      (n.factorial : ℂ)⁻¹ * ∑ α : Fin n → ι,
        (Matrix.of fun i j ↦ X i (α j)).det *
          starRingEnd ℂ (Matrix.of fun i j ↦ Y i (α j)).det := by
  have hterm (α : Fin n → ι) :
      (Matrix.of fun i j ↦ X i (α j)).det * starRingEnd ℂ (Matrix.of fun i j ↦ Y i (α j)).det =
        ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
            ∏ j : Fin n, X (ρ j) (α j) * starRingEnd ℂ (Y (σ j) (α j)) := by
    rw [RingHom.map_det, Matrix.det_apply', Matrix.det_apply']
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  simp_rw [hterm]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ι))) (t := Finset.univ)]
  have hinner (ρ σ : Equiv.Perm (Fin n)) :
      (∑ α : Fin n → ι, (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin n, X (ρ j) (α j) * starRingEnd ℂ (Y (σ j) (α j))) =
        (Equiv.Perm.sign (σ * ρ⁻¹) : ℂ) *
          ∏ i : Fin n, ∑ r : ι, X i r * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) r) := by
    rw [← Finset.mul_sum, show (Equiv.Perm.sign ρ : ℂ) * (Equiv.Perm.sign σ : ℂ) =
        (Equiv.Perm.sign (σ * ρ⁻¹) : ℂ) by
      rw [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]]
    congr 1
    rw [Fintype.sum_equiv (Equiv.arrowCongr ρ (Equiv.refl ι)) _
      (fun α' : Fin n → ι ↦ ∏ i : Fin n, X i (α' i) * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) (α' i)))
      fun α ↦ Fintype.prod_equiv ρ (fun j ↦ X (ρ j) (α j) * starRingEnd ℂ (Y (σ j) (α j)))
        (fun i ↦ X i (α (ρ⁻¹ i)) * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) (α (ρ⁻¹ i))))
        fun j ↦ by simp]
    exact (Fintype.prod_sum fun i r ↦ X i r * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) r)).symm
  simp_rw [hinner]
  have hsum_ρ (ρ : Equiv.Perm (Fin n)) :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign (σ * ρ⁻¹) : ℂ) *
          ∏ i : Fin n, ∑ r : ι, X i r * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) r)) =
        (Matrix.of fun i j ↦ ∑ r : ι, X i r * starRingEnd ℂ (Y j r)).det := by
    have he := Fintype.sum_equiv (Equiv.mulRight ρ⁻¹)
      (fun σ : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign (σ * ρ⁻¹) : ℂ) *
        ∏ i : Fin n, ∑ r : ι, X i r * starRingEnd ℂ (Y ((σ * ρ⁻¹) i) r))
      (fun π : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign π : ℂ) *
        ∏ i : Fin n, ∑ r : ι, X i r * starRingEnd ℂ (Y (π i) r)) fun _ ↦ rfl
    rw [he, det_eq_sum_perm_row]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  simp_rw [hsum_ρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- **Compound kernel finite-matrix positive semidefiniteness**: if every finite sample matrix
of `K` is positive semidefinite, then for every `n : ℕ` and sample `u : Fin M → (Fin n → X)`,
the compound Gram matrix `(compoundKernel K n (u a) (u b))_{a, b}` is positive semidefinite. -/
theorem compoundKernel_posSemidef_matrix {X : Type*} {K : X → X → ℂ}
    (hK_psd : ∀ (N : ℕ) (z : Fin N → X), (Matrix.of fun i j ↦ K (z i) (z j)).PosSemidef)
    (n M : ℕ) (u : Fin M → (Fin n → X)) :
    (Matrix.of fun a b ↦ compoundKernel K n (u a) (u b)).PosSemidef := by
  let ι := Fin M × Fin n
  let z : Fin (M * n) → X := fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hG_psd : (Matrix.of fun p q : ι ↦ K (u p.1 p.2) (u q.1 q.2)).PosSemidef := by
    have hsub : (Matrix.of fun p q : ι ↦ K (u p.1 p.2) (u q.1 q.2)) =
        (Matrix.of fun i j ↦ K (z i) (z j)).submatrix finProdFinEquiv finProdFinEquiv := by
      ext p q; simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, z]
    exact hsub ▸ (hK_psd (M * n) z).submatrix finProdFinEquiv
  obtain ⟨B₀, hB₀⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG_psd.nonneg
  let B : Matrix ι ι ℂ := B₀ᴴ
  have hB : B * Bᴴ = Matrix.of fun p q : ι ↦ K (u p.1 p.2) (u q.1 q.2) := by
    simpa [B, Matrix.star_eq_conjTranspose] using hB₀.symm
  have hK_gram (a b : Fin M) (i j : Fin n) :
      K (u a i) (u b j) = ∑ r : ι, B (a, i) r * starRingEnd ℂ (B (b, j) r) := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using
      (congrFun (congrFun hB (a, i)) (b, j)).symm
  have hcomp_gram (a b : Fin M) :
      compoundKernel K n (u a) (u b) = (n.factorial : ℂ)⁻¹ * ∑ α : Fin n → ι,
        (Matrix.of fun i j ↦ B (a, i) (α j)).det *
          starRingEnd ℂ (Matrix.of fun i j ↦ B (b, i) (α j)).det := by
    rw [compoundKernel_def]; simp_rw [hK_gram]
    exact det_gram_eq_inv_factorial_sum_det_mul_conj _ _
  have hK_symm (x y : X) : starRingEnd ℂ (K y x) = K x y := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hK_psd 2 ![x, y]).isHermitian 0) 1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    exact compoundKernel_conj_symm hK_symm n (u a) (u b)
  let D : Fin M → (Fin n → ι) → ℂ := fun a α ↦ (Matrix.of fun i j ↦ B (a, i) (α j)).det
  have hdot : star c ⬝ᵥ ((Matrix.of fun a b ↦ compoundKernel K n (u a) (u b)) *ᵥ c) =
      (((n.factorial : ℝ)⁻¹ * ∑ α : Fin n → ι,
        ‖∑ a : Fin M, c a * starRingEnd ℂ (D a α)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      hcomp_gram]
    have hrearr : (∑ a : Fin M, starRingEnd ℂ (c a) * ∑ b : Fin M,
        ((n.factorial : ℂ)⁻¹ * ∑ α : Fin n → ι, D a α * starRingEnd ℂ (D b α)) * c b) =
        (n.factorial : ℂ)⁻¹ * ∑ α : Fin n → ι,
          (∑ a : Fin M, starRingEnd ℂ (c a) * D a α) *
            (∑ b : Fin M, c b * starRingEnd ℂ (D b α)) := by
      calc _ = ∑ a : Fin M, ∑ b : Fin M, ∑ α : Fin n → ι, (n.factorial : ℂ)⁻¹ *
            ((starRingEnd ℂ (c a) * D a α) * (c b * starRingEnd ℂ (D b α))) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ a : Fin M, ∑ α : Fin n → ι, ∑ b : Fin M, (n.factorial : ℂ)⁻¹ *
            ((starRingEnd ℂ (c a) * D a α) * (c b * starRingEnd ℂ (D b α))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ α : Fin n → ι, ∑ a : Fin M, ∑ b : Fin M, (n.factorial : ℂ)⁻¹ *
            ((starRingEnd ℂ (c a) * D a α) * (c b * starRingEnd ℂ (D b α))) := Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    rw [hrearr]; push_cast; congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hconj : starRingEnd ℂ (∑ a : Fin M, c a * starRingEnd ℂ (D a α)) =
        ∑ a : Fin M, starRingEnd ℂ (c a) * D a α := by
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [← hconj, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hdot]; exact Complex.zero_le_real.2
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Any factorized autocorrelation kernel $K(x, y) = \int_\Omega E(x, \omega)
E^*(y, \omega)\,d\nu(\omega)$ has positive semidefinite evaluation matrices and compound kernels.
-/
theorem compoundKernel_posSemidef_of_factorized {X Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {E : X → Ω → ℂ} (hE_int : ∀ x y, Integrable (fun ω ↦ E x ω *
      starRingEnd ℂ (E y ω)) ν)
    {K : X → X → ℂ} (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν) :
    (∀ (N : ℕ) (z : Fin N → X), (Matrix.of fun i j ↦ K (z i) (z j)).PosSemidef) ∧
      ∀ (n M : ℕ) (u : Fin M → (Fin n → X)),
        (Matrix.of fun a b ↦ compoundKernel K n (u a) (u b)).PosSemidef := by
  have hK_psd : ∀ (N : ℕ) (z : Fin N → X), (Matrix.of fun i j ↦ K (z i) (z j)).PosSemidef := by
    intro N z; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, hK_eq]
      rw [← integral_conj]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hint (i j : Fin N) : Integrable (fun ω ↦ (star (c i) * E (z i) ω) *
        (c j * starRingEnd ℂ (E (z j) ω))) ν :=
      ((hE_int (z i) (z j)).const_mul (star (c i) * c j)).congr
        (.of_forall fun ω ↦ by dsimp only; ring)
    have hdot : star c ⬝ᵥ ((Matrix.of fun i j ↦ K (z i) (z j)) *ᵥ c) =
        ((∫ ω, ‖∑ i : Fin N, star (c i) * E (z i) ω‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, hK_eq, Finset.mul_sum]
      calc _ = ∑ i : Fin N, ∑ j : Fin N, ∫ ω,
            (star (c i) * E (z i) ω) * (c j * starRingEnd ℂ (E (z j) ω)) ∂ν := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm _ (c j), ← mul_assoc, ← integral_const_mul]
            exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
        _ = ∫ ω, (∑ i : Fin N, star (c i) * E (z i) ω) *
              (∑ j : Fin N, c j * starRingEnd ℂ (E (z j) ω)) ∂ν := by
            have hinner (i : Fin N) := (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
            simp_rw [hinner, ← integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
        _ = _ := by
            rw [← integral_complex_ofReal]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            have hconj : starRingEnd ℂ (∑ i : Fin N, star (c i) * E (z i) ω) =
                ∑ j : Fin N, c j * starRingEnd ℂ (E (z j) ω) := by
              simp only [map_sum, map_mul, starRingEnd_apply, star_star]
            dsimp only; rw [← hconj, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hdot]; exact Complex.zero_le_real.2 (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨hK_psd, fun n M u ↦ compoundKernel_posSemidef_matrix hK_psd n M u⟩

private lemma exists_measurable_partition_diam_lt (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → Set Y),
      (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧ (⋃ k, E k) = Set.univ ∧
      ∀ k, ∀ y ∈ E k, ∀ y' ∈ E k, dist y y' < δ := by
  obtain ⟨t, ht_univ⟩ := CompactSpace.elim_nhds_subcover (fun x : Y ↦ Metric.ball x (δ / 2))
    fun x ↦ Metric.ball_mem_nhds x (half_pos hδ)
  let e : t ≃ Fin t.card := t.equivFin
  let B : Fin t.card → Set Y := fun k ↦ Metric.ball (e.symm k : Y) (δ / 2)
  refine ⟨t.card, disjointed B,
    fun _ ↦ disjointedRec (fun _ _ ht ↦ ht.diff measurableSet_ball) measurableSet_ball,
    disjoint_disjointed B, ?_, fun k y hy y' hy' ↦ ?_⟩
  · rw [iUnion_disjointed]; ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ (⊤ : Set Y) := trivial
    rw [← ht_univ, Set.mem_iUnion₂] at hx; obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨e ⟨c, hc⟩, by simpa [B] using hxc⟩
  · have hyB := Metric.mem_ball.1 (disjointed_subset B k hy)
    have hy'B := Metric.mem_ball.1 (disjointed_subset B k hy')
    linarith [dist_triangle y (e.symm k : Y) y', dist_comm (e.symm k : Y) y']

/-- **Compound kernel $L^2$-positive definiteness (`L²PD`)**: for any continuous Hermitian PSD
kernel `K` on a compact metric Borel space `(X, μ)` with finite measure `μ`, the compound kernel
`compoundKernel K n` satisfies
$0 \le \int (\int K_n(\mathbf{x}, \mathbf{y}) f(\mathbf{y})\,d\mu^n(\mathbf{y}))
f^*(\mathbf{x})\,d\mu^n(\mathbf{x})$ for all integrable $f$. -/
theorem compoundKernel_L2PD {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℂ} (hK_cont : Continuous (fun p : X × X ↦ K p.1 p.2))
    (hK_psd : ∀ (N : ℕ) (z : Fin N → X), (Matrix.of fun i j ↦ K (z i) (z j)).PosSemidef)
    (n : ℕ) {f : (Fin n → X) → ℂ} (hf : Integrable f (Measure.pi fun _ : Fin n ↦ μ)) :
    0 ≤ ∫ x : Fin n → X,
      (∫ y : Fin n → X, compoundKernel K n x y * f y ∂(Measure.pi fun _ : Fin n ↦ μ)) *
        starRingEnd ℂ (f x) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let μn := Measure.pi fun _ : Fin n ↦ μ
  let Kn : C((Fin n → X) × (Fin n → X), ℂ) :=
    ⟨fun p ↦ compoundKernel K n p.1 p.2, by
      simp_rw [compoundKernel_def, Matrix.det_apply', Matrix.of_apply]
      refine continuous_finsetSum Finset.univ fun π _ ↦ continuous_const.mul
        (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
      have hp : Continuous (fun p : (Fin n → X) × (Fin n → X) ↦ (p.1 (π j), p.2 j)) :=
        ((continuous_apply (π j)).comp continuous_fst).prodMk
          ((continuous_apply j).comp continuous_snd)
      exact hK_cont.comp hp⟩
  let F : (Fin n → X) × (Fin n → X) → ℂ := fun p ↦ starRingEnd ℂ (f p.1) * Kn p * f p.2
  have hK_symm (x y : X) : starRingEnd ℂ (K y x) = K x y := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hK_psd 2 ![x, y]).isHermitian 0) 1
  have hff_int : Integrable (fun p : (Fin n → X) × (Fin n → X) ↦
      starRingEnd ℂ (f p.1) * f p.2) (μn.prod μn) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf).mul_prod hf
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : (Fin n → X) × (Fin n → X) ↦ Kn p) Kn.continuous.continuousOn
  have hprod_int : Integrable F (μn.prod μn) :=
    (hff_int.bdd_mul Kn.continuous.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hB p (Set.mem_univ p))).congr
        (.of_forall fun p ↦ by dsimp only [F]; ring)
  have hI_eq : (∫ x : Fin n → X,
      (∫ y : Fin n → X, compoundKernel K n x y * f y ∂μn) * starRingEnd ℂ (f x) ∂μn) =
      ∫ p, F p ∂(μn.prod μn) := by
    rw [integral_prod _ hprod_int]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [mul_comm _ (starRingEnd ℂ (f x)), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [F, Kn, ContinuousMap.coe_mk]; ring)
  rw [hI_eq]
  have him : (∫ p, F p ∂(μn.prod μn)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← integral_conj, ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [F, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Prod.fst_swap,
      Prod.snd_swap, Kn, ContinuousMap.coe_mk]
    rw [compoundKernel_conj_symm hK_symm n p.1 p.2]; ring
  refine Complex.nonneg_iff.2 ⟨?_, him.symm⟩
  by_cases hne : Nonempty (Fin n → X)
  · classical
    obtain ⟨x₀⟩ := hne
    set J : ℝ := ∫ x : Fin n → X, ‖f x‖ ∂μn
    have hJ_pos : 0 < J ^ 2 + 1 := by positivity
    suffices hneg : -(∫ p, F p ∂(μn.prod μn)).re ≤ 0 by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous Kn.continuous)) (ε / (J ^ 2 + 1))
      (div_pos hε hJ_pos)
    obtain ⟨m, E, hE_meas, hE_disj, hE_univ, hE_diam⟩ :=
      exists_measurable_partition_diam_lt (Fin n → X) hδ_pos
    let pt (k : Fin m) : Fin n → X := if hk : (E k).Nonempty then hk.choose else x₀
    let w (k : Fin m) : ℂ := ∫ x in E k, f x ∂μn
    have hmat_nn : 0 ≤ (∑ j : Fin m, ∑ k : Fin m, star (w j) * Kn (pt j, pt k) * w k).re :=
      ((compoundKernel_posSemidef_matrix hK_psd n m pt).re_dotProduct_nonneg w).trans_eq <| by
        simp only [RCLike.re_to_complex, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Pi.star_apply, Finset.mul_sum]
        exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by simp only [Kn, ContinuousMap.coe_mk]; ring)
    let C (p : Fin m × Fin m) : Set ((Fin n → X) × (Fin n → X)) := E p.1 ×ˢ E p.2
    have hcell_pair : Pairwise (Disjoint on C) := fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne' ↦
      Set.disjoint_prod.2 (if hj : j₁ = j₂ then
        Or.inr (hE_disj fun hk ↦ hne' (Prod.ext hj hk)) else Or.inl (hE_disj hj))
    have hcell_univ : (⋃ p : Fin m × Fin m, C p) = Set.univ := by
      ext ⟨x, y⟩; simp only [C, Set.mem_iUnion, Set.mem_prod, Prod.exists, Set.mem_univ, iff_true]
      have hx := Set.mem_iUnion.1 (hE_univ.symm ▸ Set.mem_univ x)
      have hy := Set.mem_iUnion.1 (hE_univ.symm ▸ Set.mem_univ y)
      exact ⟨hx.choose, hy.choose, hx.choose_spec, hy.choose_spec⟩
    have hnorm_prod_int : Integrable (fun p : (Fin n → X) × (Fin n → X) ↦
        ‖f p.1‖ * ‖f p.2‖) (μn.prod μn) := hf.norm.mul_prod hf.norm
    have hI_decomp : ∫ p, F p ∂(μn.prod μn) =
        ∑ j : Fin m, ∑ k : Fin m, ∫ p in E j ×ˢ E k, F p ∂(μn.prod μn) := by
      rw [← setIntegral_univ, ← hcell_univ,
        integral_iUnion_fintype (fun p : Fin m × Fin m ↦ (hE_meas p.1).prod (hE_meas p.2))
          hcell_pair (fun _ ↦ hprod_int.integrableOn), Fintype.sum_prod_type]
    have hw_prod (j k : Fin m) : star (w j) * Kn (pt j, pt k) * w k =
        ∫ p in E j ×ˢ E k, starRingEnd ℂ (f p.1) * Kn (pt j, pt k) * f p.2 ∂(μn.prod μn) := by
      rw [show (fun p : (Fin n → X) × (Fin n → X) ↦
            starRingEnd ℂ (f p.1) * Kn (pt j, pt k) * f p.2) =
          fun p ↦ (Kn (pt j, pt k) * starRingEnd ℂ (f p.1)) * f p.2 by ext p; ring,
        setIntegral_prod_mul (fun x ↦ Kn (pt j, pt k) * starRingEnd ℂ (f x)) f,
        integral_const_mul, integral_conj]
      simp only [w, RCLike.star_def]; ring
    have hcell_bound (j k : Fin m) :
        ‖star (w j) * Kn (pt j, pt k) * w k - ∫ p in E j ×ˢ E k, F p ∂(μn.prod μn)‖ ≤
          (ε / (J ^ 2 + 1)) * ∫ p in E j ×ˢ E k, ‖f p.1‖ * ‖f p.2‖ ∂(μn.prod μn) := by
      rcases (E j).eq_empty_or_nonempty with hj0 | hj_ne; · simp [w, hj0]
      rcases (E k).eq_empty_or_nonempty with hk0 | hk_ne; · simp [w, hk0]
      have hconst_int : IntegrableOn (fun p : (Fin n → X) × (Fin n → X) ↦
          starRingEnd ℂ (f p.1) * Kn (pt j, pt k) * f p.2) (E j ×ˢ E k) (μn.prod μn) :=
        ((hff_int.const_mul (Kn (pt j, pt k))).congr
          (.of_forall fun p ↦ by dsimp only; ring)).integrableOn
      rw [hw_prod, ← integral_sub hconst_int hprod_int.integrableOn, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hconst_int.sub hprod_int.integrableOn).norm (hnorm_prod_int.const_mul _).integrableOn
        ((hE_meas j).prod (hE_meas k)) fun p hp ↦ ?_)
      have hdist : dist (pt j, pt k) p < δ := by
        rw [Prod.dist_eq]
        exact max_lt (hE_diam j (pt j) (by simp [pt, hj_ne, hj_ne.choose_spec]) p.1 hp.1)
          (hE_diam k (pt k) (by simp [pt, hk_ne, hk_ne.choose_spec]) p.2 hp.2)
      have hK_diff : ‖Kn (pt j, pt k) - Kn p‖ ≤ ε / (J ^ 2 + 1) :=
        (dist_eq_norm (Kn (pt j, pt k)) (Kn p) ▸ hδ_uc hdist).le
      rw [show starRingEnd ℂ (f p.1) * Kn (pt j, pt k) * f p.2 - F p =
          (Kn (pt j, pt k) - Kn p) * (starRingEnd ℂ (f p.1) * f p.2) by dsimp only [F]; ring,
        norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hK_diff (by positivity)
    have hnorm_total : (∑ j : Fin m, ∑ k : Fin m,
        ∫ p in E j ×ˢ E k, ‖f p.1‖ * ‖f p.2‖ ∂(μn.prod μn)) = J ^ 2 := by
      rw [← Fintype.sum_prod_type' (f := fun j k ↦
          ∫ p in E j ×ˢ E k, ‖f p.1‖ * ‖f p.2‖ ∂(μn.prod μn)),
        ← integral_iUnion_fintype (fun p : Fin m × Fin m ↦ (hE_meas p.1).prod (hE_meas p.2))
          hcell_pair (fun _ ↦ hnorm_prod_int.integrableOn),
        hcell_univ, setIntegral_univ, integral_prod_mul (fun x ↦ ‖f x‖) (fun y ↦ ‖f y‖)]
      simp [J, sq]
    have hsum_diff : ‖(∑ j : Fin m, ∑ k : Fin m, star (w j) * Kn (pt j, pt k) * w k) -
          ∫ p, F p ∂(μn.prod μn)‖ ≤ (ε / (J ^ 2 + 1)) * J ^ 2 := by
      rw [hI_decomp, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j : Fin m, ‖∑ k : Fin m, (star (w j) * Kn (pt j, pt k) * w k -
              ∫ p in E j ×ˢ E k, F p ∂(μn.prod μn))‖ :=
            (norm_sum_le _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib])
        _ ≤ ∑ j : Fin m, ∑ k : Fin m, ‖star (w j) * Kn (pt j, pt k) * w k -
              ∫ p in E j ×ˢ E k, F p ∂(μn.prod μn)‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ∑ k : Fin m, (ε / (J ^ 2 + 1)) *
              ∫ p in E j ×ˢ E k, ‖f p.1‖ * ‖f p.2‖ ∂(μn.prod μn) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcell_bound j k
        _ = (ε / (J ^ 2 + 1)) * J ^ 2 := by simp_rw [← Finset.mul_sum]; rw [hnorm_total]
    have h1 := (Complex.re_le_norm _).trans hsum_diff; rw [Complex.sub_re] at h1
    linarith [show (ε / (J ^ 2 + 1)) * J ^ 2 ≤ ε by
      rw [div_mul_eq_mul_div, div_le_iff₀ hJ_pos]; nlinarith]
  · have : IsEmpty ((Fin n → X) × (Fin n → X)) := ⟨fun p ↦ (not_nonempty_iff.1 hne).false p.1⟩
    rw [integral_of_isEmpty (μ := μn.prod μn) (f := F) (α := (Fin n → X) × (Fin n → X)),
      Complex.zero_re]

/-- Specialization of `compoundKernel_L2PD` to `Set.Icc a b × Set.Icc c d` with
`rectMeasure a b c d` (line 1304 of Appendix A). -/
theorem rectCompoundKernel_L2PD (a b c d : ℝ) {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2))
    (hK_psd : ∀ (N : ℕ) (z : Fin N → Set.Icc a b × Set.Icc c d),
      (Matrix.of fun i j ↦ K ((z i).1.1, (z i).2.1) ((z j).1.1, (z j).2.1)).PosSemidef)
    (n : ℕ) {f : (Fin n → Set.Icc a b × Set.Icc c d) → ℂ}
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ rectMeasure a b c d)) :
    0 ≤ ∫ x : Fin n → Set.Icc a b × Set.Icc c d,
      (∫ y : Fin n → Set.Icc a b × Set.Icc c d,
        compoundKernel (fun p q : Set.Icc a b × Set.Icc c d ↦
          K (p.1.1, p.2.1) (q.1.1, q.2.1)) n x y * f y
        ∂(Measure.pi fun _ : Fin n ↦ rectMeasure a b c d)) *
      starRingEnd ℂ (f x) ∂(Measure.pi fun _ : Fin n ↦ rectMeasure a b c d) :=
  compoundKernel_L2PD (X := Set.Icc a b × Set.Icc c d)
    (K := fun p q : Set.Icc a b × Set.Icc c d ↦ K (p.1.1, p.2.1) (q.1.1, q.2.1))
    (hK_cont.comp (((rectVal_continuous a b c d).comp continuous_fst).prodMk
      ((rectVal_continuous a b c d).comp continuous_snd)))
    hK_psd n hf

/-- Operator positivity on `L²(([a, b] × [c, d])^n)` induced by the 2D compound kernel `K_n`. -/
theorem rectCompoundKernelOp_isPositive (a b c d : ℝ) {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2))
    (hK_psd : ∀ (N : ℕ) (z : Fin N → Set.Icc a b × Set.Icc c d),
      (Matrix.of fun i j ↦ K ((z i).1.1, (z i).2.1) ((z j).1.1, (z j).2.1)).PosSemidef)
    (n : ℕ) :
    have hcont : Continuous (fun p : (Set.Icc a b × Set.Icc c d) ×
        (Set.Icc a b × Set.Icc c d) ↦ K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1)) :=
      hK_cont.comp ((((continuous_subtype_val.prodMap continuous_subtype_val).comp
        continuous_fst)).prodMk
        ((continuous_subtype_val.prodMap continuous_subtype_val).comp continuous_snd))
    have hbd : ∃ C : ℝ, ∀ x y : Set.Icc a b × Set.Icc c d,
        ‖K (x.1.1, x.2.1) (y.1.1, y.2.1)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (f := fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
          K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1)) hcont.continuousOn
      exact ⟨C, fun x y ↦ hC (x, y) (Set.mem_univ _)⟩
    (hilbertSchmidtIntegralCLM
      (compoundKernelL2 (rectMeasure a b c d) hcont.measurable hbd n)).IsPositive := by
  intro hcont hbd
  let μ := rectMeasure a b c d; let μn := Measure.pi fun _ : Fin n ↦ μ
  let Kr : (Set.Icc a b × Set.Icc c d) → (Set.Icc a b × Set.Icc c d) → ℂ :=
    fun p q ↦ K (p.1.1, p.2.1) (q.1.1, q.2.1)
  have hKr_symm (x y : Set.Icc a b × Set.Icc c d) : starRingEnd ℂ (Kr y x) = Kr x y := by
    simpa [Kr, Matrix.conjTranspose_apply] using
      congrFun (congrFun (hK_psd 2 ![x, y]).isHermitian 0) 1
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun u ↦ ?_⟩
  · refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
      (adjointKernelL2_eq_iff.2 ?_)
    filter_upwards [coeFn_compoundKernelL2 μ hcont.measurable hbd n,
      (Measure.measurePreserving_swap (μ := μn) (ν := μn)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_compoundKernelL2 μ hcont.measurable hbd n)] with p hp hpswap
    rw [show (compoundKernelL2 μ hcont.measurable hbd n) p.swap = compoundKernel Kr n p.2 p.1
      from hpswap, hp]; exact compoundKernel_conj_symm hKr_symm n p.1 p.2
  · rw [← inner_conj_symm, ← RCLike.star_def, star_nonneg_iff,
      inner_hilbertSchmidtIntegralCLM_right]
    have hae : (fun p : (Fin n → Set.Icc a b × Set.Icc c d) ×
          (Fin n → Set.Icc a b × Set.Icc c d) ↦
          starRingEnd ℂ (u p.1) * (compoundKernelL2 μ hcont.measurable hbd n) p * u p.2) =ᵐ[
        μn.prod μn] fun p ↦ starRingEnd ℂ (u p.1) * compoundKernel Kr n p.1 p.2 * u p.2 := by
      filter_upwards [coeFn_compoundKernelL2 μ hcont.measurable hbd n] with p hp; rw [hp]
    rw [integral_congr_ae hae, integral_prod _
      ((integrable_conj_mul_kernel_mul (compoundKernelL2 μ hcont.measurable hbd n) u u).congr
        hae)]
    have heq : (∫ x, ∫ y, starRingEnd ℂ (u x) * compoundKernel Kr n x y * u y ∂μn ∂μn) =
        ∫ x, (∫ y, compoundKernel Kr n x y * u y ∂μn) * starRingEnd ℂ (u x) ∂μn := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
    rw [heq]
    exact rectCompoundKernel_L2PD a b c d hK_cont hK_psd n ((Lp.memLp u).integrable one_le_two)

end CompoundPositivity

/-! ### 5. 2D Extension of Lemma 2 (Line 1321) -/

section Lemma2Extension2D

/-- **Appendix A (2D Extension of Lemma 2)**: Nyström Fredholm determinant difference on
`[a, b] × [c, d]` with product quadrature grid `(r_i, r'_j)` and weights `w_i w'_j`,
specializing `MeasureTheory.fredholmDet_sub_nystromDet_eq_tsum`. -/
theorem appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum {a b c d : ℝ}
    {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C)
    (hT_tc : (rectIntegralOp a b c d K
      (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).nuclearENorm < ⊤)
    (hT_tr : (rectIntegralOp a b c d K
      (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).operatorTrace =
        ∫ x : Set.Icc a b × Set.Icc c d,
          K (x.1.1, x.2.1) (x.1.1, x.2.1) ∂(rectMeasure a b c d))
    {m m' : ℕ} (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc a b) (hr' : ∀ j, r' j ∈ Set.Icc c d) (z : ℂ) :
    (z • rectIntegralOp a b c d K
        (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).fredholmDet -
      (1 + z • Matrix.of (tensor4D K w w' r r')).det =
        ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
          (MeasureTheory.kernelDetIntegral
            (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
              K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
            (rectMeasure a b c d) (n + 1) -
           ∑ f : Fin (n + 1) → Fin m × Fin m', (∏ k : Fin (n + 1), w (f k).1 * w' (f k).2) *
             compoundKernel K (n + 1)
               (fun k ↦ (r (f k).1, r' (f k).2)) (fun k ↦ (r (f k).1, r' (f k).2))) := by
  let Kr : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) → ℂ :=
    fun p ↦ K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1)
  have hKr_meas : Measurable Kr := hK_meas.comp
    (((rectVal_continuous a b c d).measurable.comp measurable_fst).prodMk
      ((rectVal_continuous a b c d).measurable.comp measurable_snd))
  have hKr_bd : ∃ C : ℝ, ∀ p, ‖Kr p‖ ≤ C := ⟨hK_bd.choose, fun p ↦ hK_bd.choose_spec _ _⟩
  let nodes : Fin (m * m') → Set.Icc a b × Set.Icc c d := fun k ↦
    (⟨r (finProdFinEquiv.symm k).1, hr _⟩, ⟨r' (finProdFinEquiv.symm k).2, hr' _⟩)
  let weights : Fin (m * m') → ℂ :=
    fun k ↦ w (finProdFinEquiv.symm k).1 * w' (finProdFinEquiv.symm k).2
  have hsub := MeasureTheory.fredholmDet_sub_nystromDet_eq_tsum hKr_meas hKr_bd
    (rectKernelL2 a b c d K (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd))
    (coeFn_rectKernelL2 a b c d K (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd))
    hT_tc hT_tr nodes weights z
  have hdet_eq :
      (1 + z • Matrix.of fun i j : Fin (m * m') ↦ weights j * Kr (nodes i, nodes j)).det =
        (1 + z • Matrix.of (tensor4D K w w' r r')).det := by
    rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv
      (1 + z • Matrix.of fun i j : Fin (m * m') ↦ weights j * Kr (nodes i, nodes j))]
    congr 1; ext p q
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Equiv.symm_apply_apply, finProdFinEquiv.apply_eq_iff_eq,
      nodes, weights, Kr, tensor4D_apply]
  rw [rectIntegralOp_def, ← hdet_eq, hsub]
  refine tsum_congr fun n ↦ ?_; congr 2
  let e : (Fin (n + 1) → Fin m × Fin m') ≃ (Fin (n + 1) → Fin (m * m')) :=
    Equiv.arrowCongr (Equiv.refl (Fin (n + 1))) finProdFinEquiv
  refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
  have hfk (k : Fin (n + 1)) : finProdFinEquiv.symm (e f k) = f k :=
    finProdFinEquiv.symm_apply_apply (f k)
  congr 1
  · exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [weights]; rw [hfk k]
  · rw [compoundKernel_def]; congr 2; ext p q; dsimp only [nodes, Kr]; rw [hfk p, hfk q]

/-- Exterior-power series form of `appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum`
combining eq. (50), eq. (52), and eq. (56) (line 1321). -/
theorem appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum_exterior {a b c d : ℝ}
    {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K p.1 p.2))
    (hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C)
    (hT_tc : (rectIntegralOp a b c d K
      (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).nuclearENorm < ⊤)
    (hT_tr : (rectIntegralOp a b c d K
      (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).operatorTrace =
        ∫ x : Set.Icc a b × Set.Icc c d,
          K (x.1.1, x.2.1) (x.1.1, x.2.1) ∂(rectMeasure a b c d))
    {m m' : ℕ} (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc a b) (hr' : ∀ j, r' j ∈ Set.Icc c d) (z : ℂ) :
    (z • rectIntegralOp a b c d K
        (memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd)).fredholmDet -
      (1 + z • Matrix.of (tensor4D K w w' r r')).det =
        ∑' n : ℕ, z ^ (n + 1) *
          (((n + 1).factorial : ℂ)⁻¹ *
            MeasureTheory.kernelDetIntegral
              (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
                K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
              (rectMeasure a b c d) (n + 1) -
            discreteExteriorTrace (tensor4D K w w' r r') (n + 1)) := by
  rw [appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum hK_meas hK_bd hT_tc hT_tr w w' r r' hr hr' z]
  refine tsum_congr fun n ↦ ?_
  rw [discreteExteriorTrace_tensor4D_eq_sum_det]; simp only [compoundKernel_def]; ring

/-- **Appendix A (2D Extension of Lemma 2) for factorized autocorrelation kernels**
$K(x, y) = \int_\Omega E(x, \omega) E^*(y, \omega)\,d\nu(\omega)$. -/
theorem appendixA_fredholmDet_sub_nystrom2DDet_factorized_eq_tsum {a b c d : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {E : (ℝ × ℝ) → Ω → ℂ} (hE_meas : Measurable (fun q : (ℝ × ℝ) × Ω ↦ E q.1 q.2))
    {B : ℝ} (hE_bd : ∀ x ω, ‖E x ω‖ ≤ B)
    (E_Lp : Lp ℂ 2 ((rectMeasure a b c d).prod ν))
    (hE_ae : (E_Lp : (Set.Icc a b × Set.Icc c d) × Ω → ℂ) =ᵐ[(rectMeasure a b c d).prod ν]
      fun q ↦ E (q.1.1.1, q.1.2.1) q.2)
    {K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hK_eq : ∀ x y, K x y = ∫ ω, E x ω * starRingEnd ℂ (E y ω) ∂ν)
    {m m' : ℕ} (w : Fin m → ℂ) (w' : Fin m' → ℂ) (r : Fin m → ℝ) (r' : Fin m' → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc a b) (hr' : ∀ j, r' j ∈ Set.Icc c d) (z : ℂ) :
    (z • rectAutocorrOp E_Lp).fredholmDet - (1 + z • Matrix.of (tensor4D K w w' r r')).det =
      ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (MeasureTheory.kernelDetIntegral
          (fun p : (Set.Icc a b × Set.Icc c d) × (Set.Icc a b × Set.Icc c d) ↦
            K (p.1.1.1, p.1.2.1) (p.2.1.1, p.2.2.1))
          (rectMeasure a b c d) (n + 1) -
         ∑ f : Fin (n + 1) → Fin m × Fin m', (∏ k : Fin (n + 1), w (f k).1 * w' (f k).2) *
           compoundKernel K (n + 1)
             (fun k ↦ (r (f k).1, r' (f k).2)) (fun k ↦ (r (f k).1, r' (f k).2))) := by
  let hK_meas := factorized_kernel_measurable ν hE_meas hK_eq
  let hK_bd : ∃ C : ℝ, ∀ x y, ‖K x y‖ ≤ C :=
    ⟨(max B 0) ^ 2 * ν.real Set.univ, fun x y ↦ factorized_kernel_norm_le ν hE_bd hK_eq x y⟩
  let hK_mem := memLp_rectKernel_of_bounded_measurable a b c d hK_meas hK_bd
  have hop_eq : rectAutocorrOp E_Lp = rectIntegralOp a b c d K hK_mem :=
    rectAutocorrOp_eq_rectIntegralOp E_Lp hE_ae (fun x y ↦ hK_eq _ _) hK_mem
  rw [hop_eq]; exact appendixA_fredholmDet_sub_nystrom2DDet_eq_tsum hK_meas hK_bd
    (hop_eq ▸ rectAutocorrOp_nuclearENorm_lt_top E_Lp)
    (hop_eq ▸ rectAutocorrOp_operatorTrace_eq_integral_diag E_Lp hE_ae fun x ↦ hK_eq _ _)
    w w' r r' hr hr' z

end Lemma2Extension2D

end Papers.arxiv_2301_08411
