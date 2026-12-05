module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2305_01281.LeastSquares
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Vector-Valued RKHS Hypothesis and Covariance Operators

Formalizes Hypothesis 1 (`\label{hyp1}`) of Caponnetto–De Vito (2007) as used in Appendix A
(`\label{sec:method}`) of `arXiv:2305.01281v1`, together with the pointwise evaluation operators
`T_x = K_x K_x^*`, the population covariance operator `T_{q_X}`, the empirical operators
`T_{x'}`, `T_{x, β}`, and `g_{x, y, β}`, their Hilbert–Schmidt and trace bounds, and the
RKHS representations of excess risk, population Gram data, and empirical Gram data.

## Main declarations
- `IsRKHSModelSpace`: Hypothesis 1 (`\label{hyp1}`, `\label{reproducing_property}`,
  `\label{hyp1.2}`, `\label{hyp1.3}`).
- `pointwiseOp`, `pointwiseHSOp`: `T_x = K_x K_x^*` (`\label{Tx_form}`) and its lift into
  `TauCeti.HilbertSchmidtOp ℝ H H`, with norm chain `\label{kk_norm}`.
- `popCovOp`, `popCovHSOp`, `popRhsElem`: `T_{q_X}` and `g` with trace/Hilbert–Schmidt/operator
  norm chain `\label{Tt_norm}`, normal equation `T_{q_X} f_q = g`, and excess-risk identity
  `\label{eq:target_risk}`.
- `empTargetCovOp`, `empIwCovOp`, `empIwRhsElem`: empirical operators `T_{x'}`, `T_{x, β}`, and
  `g_{x, y, β}`, together with RKHS inner-product formulas for `G`, `ḡ`, `G̃`, and `g̃`.

## Source correspondence
- Appendix A (`\label{sec:method}`): Hypothesis 1 (`\label{hyp1}`), Eqs.
  `\label{reproducing_property}`, `\label{hyp1.2}`, `\label{hyp1.3}`, `\label{Tx_form}`,
  `\label{kk_norm}`, `\label{Tt_norm}`, `\label{eq:target_risk}`.
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set Submodule TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

public section

section PettisHelpers

private lemma stronglyMeasurable_of_forall_inner {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SeparableSpace E]
    {h : α → E} (hh : ∀ v : E, Measurable fun t ↦ ⟪v, h t⟫_ℝ) :
    StronglyMeasurable h := by
  obtain ⟨d, hd⟩ := exists_dense_seq E
  set U : ℕ → Submodule ℝ E := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
  have hU : Monotone U :=
    fun _ _ hmn ↦ Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 hmn))
  have : ∀ n, FiniteDimensional ℝ (U n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
  have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (hd x)
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨n, Set.self_mem_Iic, rfl⟩)
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun t ↦ Submodule.starProjection_tendsto_self U hU (h t) hdense)
  let b := stdOrthonormalBasis ℝ (U n)
  have hsum : (fun t ↦ (U n).starProjection (h t)) =
      fun t ↦ ∑ i, ⟪(b i : E), h t⟫_ℝ • (b i : E) := by
    funext t
    rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hh (b i : E)).stronglyMeasurable.smul_const _

private lemma measurable_inner_of_dense_span {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hdense : Dense (Submodule.span ℝ S : Set E))
    {h : α → E} (hS : ∀ s ∈ S, Measurable fun t ↦ ⟪s, h t⟫_ℝ) (v : E) :
    Measurable fun t ↦ ⟪v, h t⟫_ℝ := by
  have hspan : ∀ u ∈ Submodule.span ℝ S, Measurable fun t ↦ ⟪u, h t⟫_ℝ := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ Measurable fun t ↦ ⟪u, h t⟫_ℝ)
      hS ?_ ?_ ?_ hu
    · simp only [inner_zero_left]
      exact measurable_const
    · intro x y _ _ hx hy
      have h_eq : (fun t ↦ ⟪x + y, h t⟫_ℝ) = fun t ↦ ⟪x, h t⟫_ℝ + ⟪y, h t⟫_ℝ := by
        funext t
        exact inner_add_left x y (h t)
      rw [h_eq]
      exact hx.add hy
    · intro a x _ hx
      simpa only [real_inner_smul_left] using hx.const_mul a
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense v)
  refine measurable_of_tendsto_metrizable (fun n ↦ hspan (u n) (hu_mem n)) ?_
  rw [tendsto_pi_nhds]
  intro t
  exact hu_lim.inner tendsto_const_nhds

private noncomputable def hsToCLM (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    TauCeti.HilbertSchmidtOp ℝ E F →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.toContinuousLinearMap
      map_add' := fun S T ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add S T
      map_smul' := fun c T ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul c T }
    1
    (fun T ↦ by
      rw [one_mul, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
      exact T.toContinuousLinearMap.norm_le_hilbertSchmidtNorm
        (exists_hilbertBasis ℝ E).choose_spec.choose
        T.isHilbertSchmidt_toContinuousLinearMap)

private lemma hsToCLM_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : TauCeti.HilbertSchmidtOp ℝ E F) :
    hsToCLM E F T = T.toContinuousLinearMap :=
  rfl

private lemma operatorTrace_adjoint_comp_eq_sq_hsNorm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    (adjoint T ∘L T).operatorTrace = T.hilbertSchmidtNorm ^ 2 := by
  have hsq : T.hilbertSchmidtInner T = T.hilbertSchmidtNorm ^ 2 := by
    simpa using T.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
  rw [operatorTrace_def, ← hsq, hilbertSchmidtInner_def]
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, adjoint_inner_right]

private lemma countable_of_hilbertBasis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeparableSpace E] (b : HilbertBasis ι ℝ E) :
    Countable ι := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ι ↦ Metric.ball (b i) (1 / 2 : ℝ)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
      ring
    have hge : (1 : ℝ) ≤ ‖b i - b j‖ := by
      nlinarith [norm_nonneg (b i - b j)]
    rw [dist_eq_norm]
    linarith
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma hilbertSchmidtInner_adjoint_real {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S T : E →L[ℝ] F} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (adjoint S).hilbertSchmidtInner (adjoint T) = S.hilbertSchmidtInner T := by
  let uS : TauCeti.HilbertSchmidtOp ℝ E F := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt S hS
  let uT : TauCeti.HilbertSchmidtOp ℝ E F := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt T hT
  let vS : TauCeti.HilbertSchmidtOp ℝ F E :=
    TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (adjoint S) hS.adjoint
  let vT : TauCeti.HilbertSchmidtOp ℝ F E :=
    TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (adjoint T) hT.adjoint
  have h_add : ‖vS + vT‖ = ‖uS + uT‖ := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    have h1 : (vS + vT).toContinuousLinearMap = adjoint (S + T) := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, map_add]
      rfl
    have h2 : (uS + uT).toContinuousLinearMap = S + T := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
      rfl
    rw [h1, h2, hilbertSchmidtNorm_adjoint]
  have h_sub : ‖vS - vT‖ = ‖uS - uT‖ := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    have h1 : (vS - vT).toContinuousLinearMap = adjoint (S - T) := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
      rfl
    have h2 : (uS - uT).toContinuousLinearMap = S - T := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
      rfl
    rw [h1, h2, hilbertSchmidtNorm_adjoint]
  have hp1 := norm_add_sq_real uS uT
  have hp2 := norm_sub_sq_real uS uT
  have hp3 := norm_add_sq_real vS vT
  have hp4 := norm_sub_sq_real vS vT
  rw [h_add] at hp3
  rw [h_sub] at hp4
  have h_inner : ⟪vS, vT⟫_ℝ = ⟪uS, uT⟫_ℝ := by linarith
  exact h_inner

end PettisHelpers

section PointwiseOp

variable {X Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X Y]

/-- **Reproducing property (`\label{reproducing_property}`)**: `f x = K_x^* f` for all `f : H`
and `x : X`. -/
theorem reproducing_property (f : H) (x : X) :
    f x = (RKHS.kerFun H x).adjoint f :=
  (RKHS.adjoint_kerFun x f).symm

/-- Pointwise evaluation covariance operator `T_x = K_x K_x^* : H →L[ℝ] H` (`\label{Tx_form}`). -/
noncomputable def pointwiseOp (x : X) : H →L[ℝ] H :=
  RKHS.kerFun H x ∘L (RKHS.kerFun H x).adjoint

theorem pointwiseOp_def (x : X) :
    pointwiseOp H x = RKHS.kerFun H x ∘L (RKHS.kerFun H x).adjoint := by
  rw [pointwiseOp]

@[simp, grind =]
theorem pointwiseOp_apply (x : X) (f : H) :
    pointwiseOp H x f = RKHS.kerFun H x (f x) := by
  rw [pointwiseOp_def, comp_apply, RKHS.adjoint_kerFun]

/-- Inner product identity `⟪T_x f, g⟫_H = ⟪f x, g x⟫_Y`. -/
theorem inner_pointwiseOp_eq (x : X) (f g : H) :
    ⟪pointwiseOp H x f, g⟫_ℝ = ⟪f x, g x⟫_ℝ := by
  rw [pointwiseOp_apply, RKHS.kerFun_inner]

/-- `pointwiseOp H x` is a positive operator (`0 ≤ T_x`). -/
theorem pointwiseOp_nonneg (x : X) : 0 ≤ pointwiseOp H x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, pointwiseOp_def]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (RKHS.kerFun H x)

/-- `pointwiseOp H x` is self-adjoint (`(T_x)^* = T_x`). -/
theorem isSelfAdjoint_pointwiseOp (x : X) : IsSelfAdjoint (pointwiseOp H x) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (pointwiseOp_nonneg H x)).isSelfAdjoint

end PointwiseOp

section Hypothesis1

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X Y]

/-- **Hypothesis 1 (`\label{hyp1}`, Caponnetto–De Vito 2007)**:
`H` is a vector-valued RKHS of functions `X → Y` such that `K_x = RKHS.kerFun H x : Y →L[ℝ] H` is
Hilbert–Schmidt for every `x`, `(x, t) ↦ ⟪K_t v, K_x w⟫_H` is measurable on `X × X` for all
`v, w : Y`, and `Tr(K_x^* K_x) ≤ κ` for all `x : X` with `κ > 0`. -/
def IsRKHSModelSpace (κ : ℝ) : Prop :=
  0 < κ ∧
    (∀ x : X, (RKHS.kerFun H x).IsHilbertSchmidt) ∧
    (∀ v w : Y, Measurable fun p : X × X ↦ ⟪RKHS.kerFun H p.2 v, RKHS.kerFun H p.1 w⟫_ℝ) ∧
    (∀ x : X, ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).operatorTrace ≤ κ)

@[simp, grind =]
theorem isRKHSModelSpace_iff (κ : ℝ) :
    IsRKHSModelSpace H κ ↔
      0 < κ ∧
        (∀ x : X, (RKHS.kerFun H x).IsHilbertSchmidt) ∧
        (∀ v w : Y, Measurable fun p : X × X ↦ ⟪RKHS.kerFun H p.2 v, RKHS.kerFun H p.1 w⟫_ℝ) ∧
        (∀ x : X, ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).operatorTrace ≤ κ) :=
  Iff.rfl

variable {H}

/-- Under `IsRKHSModelSpace H κ`, every kernel block `K(t, x) = K_t^* K_x` is Hilbert–Schmidt
(Appendix A, `K_t^* K_x = K(t, x)`). -/
theorem IsRKHSModelSpace.isHilbertSchmidt_kernel {κ : ℝ} (hH : IsRKHSModelSpace H κ) (t x : X) :
    (RKHS.kernel H t x).IsHilbertSchmidt := by
  rw [RKHS.kernel_apply]
  exact (hH.2.1 x).comp_left _

/-- Under `IsRKHSModelSpace H κ`, `‖K_x‖_{HS}^2 = Tr(K_x^* K_x) ≤ κ`. -/
theorem IsRKHSModelSpace.hilbertSchmidtNorm_kerFun_sq_le {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (x : X) :
    (RKHS.kerFun H x).hilbertSchmidtNorm ^ 2 ≤ κ := by
  rw [← operatorTrace_adjoint_comp_eq_sq_hsNorm]
  exact hH.2.2.2 x

/-- Under `IsRKHSModelSpace H κ`, `‖K_x‖ ≤ √κ` (Appendix A, proof of Lemma 1). -/
theorem IsRKHSModelSpace.norm_kerFun_le_sqrt {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    ‖RKHS.kerFun H x‖ ≤ Real.sqrt κ := by
  have hle : ‖RKHS.kerFun H x‖ ≤ (RKHS.kerFun H x).hilbertSchmidtNorm :=
    (RKHS.kerFun H x).norm_le_hilbertSchmidtNorm (exists_hilbertBasis ℝ Y).choose_spec.choose
      (hH.2.1 x)
  exact hle.trans (Real.le_sqrt_of_sq_le (hH.hilbertSchmidtNorm_kerFun_sq_le x))

/-- Under `IsRKHSModelSpace H κ`, `‖f x‖ ≤ √κ * ‖f‖` for every `f : H` and `x : X`. -/
theorem IsRKHSModelSpace.norm_eval_le {κ : ℝ} (hH : IsRKHSModelSpace H κ) (f : H) (x : X) :
    ‖f x‖ ≤ Real.sqrt κ * ‖f‖ := by
  rw [reproducing_property H f x]
  calc
    ‖(RKHS.kerFun H x).adjoint f‖ ≤ ‖(RKHS.kerFun H x).adjoint‖ * ‖f‖ := le_opNorm _ _
    _ = ‖RKHS.kerFun H x‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ Real.sqrt κ * ‖f‖ := mul_le_mul_of_nonneg_right (hH.norm_kerFun_le_sqrt x) (norm_nonneg f)

/-- Under `IsRKHSModelSpace H κ`, `pointwiseOp H x` is Hilbert–Schmidt (`\label{Tx_form}`). -/
theorem IsRKHSModelSpace.isHilbertSchmidt_pointwiseOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    (pointwiseOp H x).IsHilbertSchmidt := by
  rw [pointwiseOp_def]
  exact (hH.2.1 x).adjoint.comp_left _

/-- Lift of `pointwiseOp H x` into the Hilbert space `TauCeti.HilbertSchmidtOp ℝ H H`. -/
noncomputable def pointwiseHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (pointwiseOp H x) (hH.isHilbertSchmidt_pointwiseOp x)

theorem pointwiseHSOp_def {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    pointwiseHSOp hH x =
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (pointwiseOp H x)
        (hH.isHilbertSchmidt_pointwiseOp x) := by
  rw [pointwiseHSOp]

@[simp, grind =]
theorem toContinuousLinearMap_pointwiseHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    (pointwiseHSOp hH x).toContinuousLinearMap = pointwiseOp H x := by
  rw [pointwiseHSOp_def, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]

/-- **Pointwise operator norm and Hilbert–Schmidt norm chain (`\label{kk_norm}`)**:
`‖T_x‖ ≤ ‖T_x‖_{HS} = ‖K(x, x)‖_{HS} ≤ κ`, and `Tr(T_x) = Tr(K_x^* K_x) ≤ κ`. -/
theorem IsRKHSModelSpace.pointwiseOp_norm_chain {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    ‖pointwiseOp H x‖ ≤ (pointwiseOp H x).hilbertSchmidtNorm ∧
      (pointwiseOp H x).hilbertSchmidtNorm = (RKHS.kernel H x x).hilbertSchmidtNorm ∧
      (RKHS.kernel H x x).hilbertSchmidtNorm ≤ κ ∧
      (pointwiseOp H x).operatorTrace =
        ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).operatorTrace ∧
      (pointwiseOp H x).operatorTrace ≤ κ := by
  let Kx := RKHS.kerFun H x
  have hKx : Kx.IsHilbertSchmidt := hH.2.1 x
  have hTx : (pointwiseOp H x).IsHilbertSchmidt := hH.isHilbertSchmidt_pointwiseOp x
  have h1 : ‖pointwiseOp H x‖ ≤ (pointwiseOp H x).hilbertSchmidtNorm :=
    (pointwiseOp H x).norm_le_hilbertSchmidtNorm (exists_hilbertBasis ℝ H).choose_spec.choose hTx
  have h_hs_eq : (pointwiseOp H x).hilbertSchmidtNorm = (RKHS.kernel H x x).hilbertSchmidtNorm := by
    let R : Y →L[ℝ] H := Kx ∘L (Kx.adjoint ∘L Kx)
    have hR : R.IsHilbertSchmidt := (hKx.comp_left Kx.adjoint).comp_left Kx
    have hadj_R : adjoint R = (Kx.adjoint ∘L Kx) ∘L Kx.adjoint := by
      dsimp only [R]
      rw [adjoint_comp, adjoint_comp, adjoint_adjoint]
    have h_pol := hilbertSchmidtInner_adjoint_real hKx hR
    rw [hadj_R] at h_pol
    let bY := (exists_hilbertBasis ℝ Y).choose_spec.choose
    let bH := (exists_hilbertBasis ℝ H).choose_spec.choose
    have h_rhs : Kx.hilbertSchmidtInner R = (RKHS.kernel H x x).hilbertSchmidtNorm ^ 2 := by
      rw [hilbertSchmidtInner_eq_tsum hKx hR bY,
        ← (hH.isHilbertSchmidt_kernel x x).tsum_norm_sq_apply bY]
      refine tsum_congr fun i ↦ ?_
      change ⟪RKHS.kerFun H x (bY i),
        RKHS.kerFun H x (((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x) (bY i))⟫_ℝ =
        ‖(RKHS.kernel H x x) (bY i)‖ ^ 2
      rw [← adjoint_inner_left (RKHS.kerFun H x), RKHS.kernel_apply, comp_apply,
        real_inner_self_eq_norm_sq]
    have h_lhs :
        (adjoint Kx).hilbertSchmidtInner ((Kx.adjoint ∘L Kx) ∘L Kx.adjoint) =
          (pointwiseOp H x).hilbertSchmidtNorm ^ 2 := by
      have hR' : ((Kx.adjoint ∘L Kx) ∘L Kx.adjoint).IsHilbertSchmidt := by
        rw [← hadj_R]
        exact hR.adjoint
      rw [hilbertSchmidtInner_eq_tsum hKx.adjoint hR' bH, ← hTx.tsum_norm_sq_apply bH]
      refine tsum_congr fun i ↦ ?_
      change ⟪Kx.adjoint (bH i), Kx.adjoint (Kx (Kx.adjoint (bH i)))⟫_ℝ =
        ‖pointwiseOp H x (bH i)‖ ^ 2
      rw [adjoint_inner_right Kx, pointwiseOp_def, comp_apply, real_inner_self_eq_norm_sq]
    rw [h_lhs, h_rhs] at h_pol
    exact (sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)).mp h_pol
  have h_kxx_le : (RKHS.kernel H x x).hilbertSchmidtNorm ≤ κ := by
    rw [RKHS.kernel_apply]
    have h_comp :
        ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).hilbertSchmidtNorm ≤
          ‖(RKHS.kerFun H x).adjoint‖ * (RKHS.kerFun H x).hilbertSchmidtNorm := by
      have h_id := hilbertSchmidtNorm_comp_comp_le (RKHS.kerFun H x).adjoint (RKHS.kerFun H x)
        (ContinuousLinearMap.id ℝ Y) (exists_hilbertBasis ℝ Y).choose_spec.choose hKx
      simpa using h_id.trans (mul_le_mul_of_nonneg_left norm_id_le
        (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)))
    have h_adj_le : ‖(RKHS.kerFun H x).adjoint‖ ≤ (RKHS.kerFun H x).hilbertSchmidtNorm := by
      rw [LinearIsometryEquiv.norm_map]
      exact (RKHS.kerFun H x).norm_le_hilbertSchmidtNorm
        (exists_hilbertBasis ℝ Y).choose_spec.choose hKx
    calc
      ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).hilbertSchmidtNorm
          ≤ (RKHS.kerFun H x).hilbertSchmidtNorm * (RKHS.kerFun H x).hilbertSchmidtNorm :=
        h_comp.trans (mul_le_mul_of_nonneg_right h_adj_le (hilbertSchmidtNorm_nonneg _))
      _ = (RKHS.kerFun H x).hilbertSchmidtNorm ^ 2 := (sq _).symm
      _ ≤ κ := hH.hilbertSchmidtNorm_kerFun_sq_le x
  have h_tr_eq :
      (pointwiseOp H x).operatorTrace =
        ((RKHS.kerFun H x).adjoint ∘L RKHS.kerFun H x).operatorTrace := by
    rw [pointwiseOp_def, operatorTrace_adjoint_comp_eq_sq_hsNorm]
    have h1' :
        (RKHS.kerFun H x ∘L (RKHS.kerFun H x).adjoint).operatorTrace =
          ((RKHS.kerFun H x).adjoint).hilbertSchmidtNorm ^ 2 := by
      have h_dd := operatorTrace_adjoint_comp_eq_sq_hsNorm (RKHS.kerFun H x).adjoint
      rwa [adjoint_adjoint] at h_dd
    rw [h1', hilbertSchmidtNorm_adjoint]
  exact ⟨h1, h_hs_eq, h_kxx_le, h_tr_eq, h_tr_eq ▸ hH.2.2.2 x⟩

/-- Norm bound `‖pointwiseHSOp hH x‖ ≤ κ` in `HilbertSchmidtOp ℝ H H`. -/
theorem IsRKHSModelSpace.norm_pointwiseHSOp_le {κ : ℝ} (hH : IsRKHSModelSpace H κ) (x : X) :
    ‖pointwiseHSOp hH x‖ ≤ κ := by
  rcases hH.pointwiseOp_norm_chain x with ⟨_, h_eq, h_le, _, _⟩
  rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, toContinuousLinearMap_pointwiseHSOp,
    h_eq]
  exact h_le

end Hypothesis1

section PopCovDefs

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X Y]

/-- Population covariance operator `T_{q_X} = ∫ x, T_x ∂q_X : H →L[ℝ] H` (Appendix A). -/
noncomputable def popCovOp (qX : Measure X) : H →L[ℝ] H :=
  ∫ x, pointwiseOp H x ∂qX

theorem popCovOp_def (qX : Measure X) :
    popCovOp H qX = ∫ x, pointwiseOp H x ∂qX := by
  rw [popCovOp]

/-- Population right-hand side element `g = ∫ x, K_x (f_q x) ∂q_X : H` (Appendix A). -/
noncomputable def popRhsElem (qX : Measure X) (f_q : X → Y) : H :=
  ∫ x, RKHS.kerFun H x (f_q x) ∂qX

theorem popRhsElem_def (qX : Measure X) (f_q : X → Y) :
    popRhsElem H qX f_q = ∫ x, RKHS.kerFun H x (f_q x) ∂qX := by
  rw [popRhsElem]

variable {H}

/-- Population covariance operator in the Hilbert–Schmidt Hilbert space
`TauCeti.HilbertSchmidtOp ℝ H H`. -/
noncomputable def popCovHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) (qX : Measure X) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  ∫ x, pointwiseHSOp hH x ∂qX

theorem popCovHSOp_def {κ : ℝ} (hH : IsRKHSModelSpace H κ) (qX : Measure X) :
    popCovHSOp hH qX = ∫ x, pointwiseHSOp hH x ∂qX := by
  rw [popCovHSOp]

end PopCovDefs

section MeasurabilityAndPopCovOp

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℝ H X Y]

omit [SeparableSpace H] in
/-- Under Hypothesis 1 (`\label{hyp1}`), every `f : H` is strongly measurable as a map `X → Y`. -/
theorem IsRKHSModelSpace.stronglyMeasurable_eval {κ : ℝ} (hH : IsRKHSModelSpace H κ) (f : H) :
    StronglyMeasurable (fun x : X ↦ f x) := by
  refine stronglyMeasurable_of_forall_inner fun w ↦ ?_
  have h_inner_eq : (fun x : X ↦ ⟪w, f x⟫_ℝ) = fun x : X ↦ ⟪f, RKHS.kerFun H x w⟫_ℝ := by
    funext x
    rw [RKHS.inner_kerFun, real_inner_comm]
  rw [h_inner_eq]
  let S : Set H := {u : H | ∃ (t : X) (v : Y), u = RKHS.kerFun H t v}
  have hdense : Dense (Submodule.span ℝ S : Set H) := by
    have htop := RKHS.kerFun_dense (𝕜 := ℝ) (H := H)
    have htop' : (Submodule.span ℝ S).topologicalClosure = ⊤ := by
      convert htop using 2
      ext u
      simp [S, eq_comm]
    intro u
    rw [← Submodule.topologicalClosure_coe, htop']
    trivial
  exact measurable_inner_of_dense_span hdense
    (by
      rintro u ⟨t, v, rfl⟩
      have hpair : Measurable fun x : X ↦ (x, t) := measurable_id.prodMk measurable_const
      exact (hH.2.2.1 v w).comp hpair)
    f

omit [SeparableSpace H] in
/-- Under Hypothesis 1, every `f : H` is square-integrable with respect to any finite measure on
`X`. -/
theorem IsRKHSModelSpace.integrable_norm_sq {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (μ : Measure X) [IsFiniteMeasure μ] (f : H) :
    Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ := by
  refine Integrable.of_bound ((hH.stronglyMeasurable_eval f).norm.pow 2).aestronglyMeasurable
    ((Real.sqrt κ * ‖f‖) ^ 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hH.norm_eval_le f x) 2

/-- Under Hypothesis 1 and `[BorelSpace Y]`, `(x, y) ↦ K_x y` is strongly measurable on `X × Y`. -/
theorem IsRKHSModelSpace.stronglyMeasurable_kerFun_uncurry [MeasurableSpace Y] [BorelSpace Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ) :
    StronglyMeasurable (fun z : X × Y ↦ RKHS.kerFun H z.1 z.2) := by
  refine stronglyMeasurable_of_forall_inner fun f ↦ ?_
  have h_eq : (fun z : X × Y ↦ ⟪f, RKHS.kerFun H z.1 z.2⟫_ℝ) =
      fun z : X × Y ↦ ⟪f z.1, z.2⟫_ℝ := by
    funext z
    exact RKHS.inner_kerFun z.1 z.2 f
  rw [h_eq]
  have hf_fst : StronglyMeasurable (fun z : X × Y ↦ f z.1) :=
    (hH.stronglyMeasurable_eval f).comp_measurable measurable_fst
  have hy_snd : StronglyMeasurable (fun z : X × Y ↦ z.2) :=
    measurable_snd.stronglyMeasurable
  exact (hf_fst.inner hy_snd).measurable

/-- Under Hypothesis 1, `x ↦ K_x (u x)` is `AEStronglyMeasurable` whenever `u : X → Y` is. -/
theorem IsRKHSModelSpace.aestronglyMeasurable_kerFun_comp {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {μ : Measure X} {u : X → Y} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x : X ↦ RKHS.kerFun H x (u x)) μ := by
  rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
  intro f
  have h_eq : (fun x : X ↦ ⟪f, RKHS.kerFun H x (u x)⟫_ℝ) = fun x : X ↦ ⟪f x, u x⟫_ℝ := by
    funext x
    exact RKHS.inner_kerFun x (u x) f
  rw [h_eq]
  exact (hH.stronglyMeasurable_eval f).aestronglyMeasurable.inner hu

/-- Under Hypothesis 1, `x ↦ pointwiseHSOp hH x` is strongly measurable into
`TauCeti.HilbertSchmidtOp ℝ H H`. -/
theorem IsRKHSModelSpace.stronglyMeasurable_pointwiseHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) :
    StronglyMeasurable (pointwiseHSOp hH) := by
  refine stronglyMeasurable_of_forall_inner fun S ↦ ?_
  refine measurable_inner_of_dense_span TauCeti.HilbertSchmidtOp.dense_span_rankOne ?_ S
  rintro T ⟨h₁, h₂, rfl⟩
  have h_rank_inner (x : X) :
      ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) h₁ h₂, pointwiseHSOp hH x⟫_ℝ =
        ⟪h₂ x, h₁ x⟫_ℝ := by
    let b := (exists_hilbertBasis ℝ H).choose_spec.choose
    rw [TauCeti.HilbertSchmidtOp.inner_eq_tsum _ _ b]
    have h_sym : ∀ u v : H, ⟪pointwiseOp H x u, v⟫_ℝ = ⟪u, pointwiseOp H x v⟫_ℝ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (pointwiseOp_nonneg H x)).inner_left_eq_inner_right
    have h_term (i) :
        ⟪(TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) h₁ h₂).toContinuousLinearMap (b i),
            (pointwiseHSOp hH x).toContinuousLinearMap (b i)⟫_ℝ =
          ⟪b i, h₁⟫_ℝ * ⟪pointwiseOp H x h₂, b i⟫_ℝ := by
      rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
        toContinuousLinearMap_pointwiseHSOp, smulRight_apply, innerSL_apply_apply,
        real_inner_smul_left, ← h_sym h₂ (b i), real_inner_comm h₁ (b i)]
    simp_rw [h_term]
    have h_parseval :
        HasSum (fun i ↦ ⟪b i, h₁⟫_ℝ * ⟪pointwiseOp H x h₂, b i⟫_ℝ)
          ⟪pointwiseOp H x h₂, h₁⟫_ℝ := by
      simpa only [RCLike.conj_to_real, mul_comm] using
        b.hasSum_inner_mul_inner (pointwiseOp H x h₂) h₁
    rw [h_parseval.tsum_eq, inner_pointwiseOp_eq]
  simp_rw [h_rank_inner]
  exact ((hH.stronglyMeasurable_eval h₂).inner (hH.stronglyMeasurable_eval h₁)).measurable

/-- Under Hypothesis 1, `x ↦ pointwiseOp H x` is strongly measurable into `H →L[ℝ] H`. -/
theorem IsRKHSModelSpace.stronglyMeasurable_pointwiseOp {κ : ℝ} (hH : IsRKHSModelSpace H κ) :
    StronglyMeasurable (pointwiseOp H) := by
  have h_eq : pointwiseOp H = fun x ↦ hsToCLM H H (pointwiseHSOp hH x) := by
    funext x
    rw [hsToCLM_apply, toContinuousLinearMap_pointwiseHSOp]
  rw [h_eq]
  exact (hsToCLM H H).continuous.comp_stronglyMeasurable hH.stronglyMeasurable_pointwiseHSOp

/-- Bochner integrability of `pointwiseHSOp hH` under any finite measure on `X`. -/
theorem IsRKHSModelSpace.integrable_pointwiseHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] :
    Integrable (pointwiseHSOp hH) qX :=
  Integrable.of_bound hH.stronglyMeasurable_pointwiseHSOp.aestronglyMeasurable κ
    (ae_of_all _ fun x ↦ hH.norm_pointwiseHSOp_le x)

/-- Bochner integrability of `pointwiseOp H` under any finite measure on `X`. -/
theorem IsRKHSModelSpace.integrable_pointwiseOp {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] :
    Integrable (pointwiseOp H) qX := by
  have h_eq : pointwiseOp H = fun x ↦ hsToCLM H H (pointwiseHSOp hH x) := by
    funext x
    rw [hsToCLM_apply, toContinuousLinearMap_pointwiseHSOp]
  rw [h_eq]
  exact (hsToCLM H H).integrable_comp (hH.integrable_pointwiseHSOp qX)

/-- The Hilbert–Schmidt Bochner integral `popCovHSOp hH qX` projects to `popCovOp H qX`. -/
@[simp, grind =]
theorem toContinuousLinearMap_popCovHSOp {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] :
    (popCovHSOp hH qX).toContinuousLinearMap = popCovOp H qX := by
  have hcomm := (hsToCLM H H).integral_comp_comm (hH.integrable_pointwiseHSOp qX)
  rw [← hsToCLM_apply, popCovHSOp_def, popCovOp_def, ← hcomm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hsToCLM_apply, toContinuousLinearMap_pointwiseHSOp]

/-- Inner product formula `⟪popCovOp H qX u, v⟫_H = ∫ x, ⟪u x, v x⟫_Y ∂qX`. -/
theorem IsRKHSModelSpace.inner_popCovOp_eq {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] (u v : H) :
    ⟪popCovOp H qX u, v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ ∂qX := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H u)
  have hL := L.integral_comp_comm (hH.integrable_pointwiseOp qX)
  dsimp only [L] at hL
  rw [popCovOp_def]
  calc
    ⟪(∫ x, pointwiseOp H x ∂qX) u, v⟫_ℝ = ⟪v, (∫ x, pointwiseOp H x ∂qX) u⟫_ℝ :=
      real_inner_comm _ _
    _ = ∫ x, ⟪v, pointwiseOp H x u⟫_ℝ ∂qX := hL.symm
    _ = ∫ x, ⟪u x, v x⟫_ℝ ∂qX := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm, inner_pointwiseOp_eq]

/-- `popCovOp H qX` is self-adjoint under Hypothesis 1. -/
theorem IsRKHSModelSpace.isSelfAdjoint_popCovOp {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] :
    IsSelfAdjoint (popCovOp H qX) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪popCovOp H qX u, v⟫_ℝ = ⟪u, popCovOp H qX v⟫_ℝ
  rw [hH.inner_popCovOp_eq qX u v, real_inner_comm (popCovOp H qX v) u,
    hH.inner_popCovOp_eq qX v u]
  exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm (v x) (u x))

/-- `popCovOp H qX` is a positive operator (`0 ≤ popCovOp H qX`) under Hypothesis 1. -/
theorem IsRKHSModelSpace.popCovOp_nonneg {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] :
    0 ≤ popCovOp H qX := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨hH.isSelfAdjoint_popCovOp qX, fun u ↦ ?_⟩
  rw [hH.inner_popCovOp_eq qX u u]
  exact integral_nonneg fun x ↦ by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Identity `⟪√T_{q_X} u, √T_{q_X} v⟫_H = ∫ x, ⟪u x, v x⟫_Y ∂q_X`. -/
theorem IsRKHSModelSpace.inner_sqrt_popCovOp_eq {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] (u v : H) :
    ⟪CFC.sqrt (popCovOp H qX) u, CFC.sqrt (popCovOp H qX) v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ ∂qX := by
  rw [ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner (hH.popCovOp_nonneg qX),
    hH.inner_popCovOp_eq qX]

/-- Norm-squared identity `‖√T_{q_X} u‖_H^2 = ∫ x, ‖u x‖_Y^2 ∂q_X`. -/
theorem IsRKHSModelSpace.norm_sqrt_popCovOp_sq {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] (u : H) :
    ‖CFC.sqrt (popCovOp H qX) u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂qX := by
  rw [← real_inner_self_eq_norm_sq, hH.inner_sqrt_popCovOp_eq qX u u]
  exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq (u x))

/-- **Population covariance norm and trace chain (`\label{Tt_norm}`)**:
`‖T_{q_X}‖ ≤ ‖T_{q_X}‖_{HS} ≤ Tr(T_{q_X}) = ∫ x, Tr(T_x) ∂q_X ≤ κ`, and `‖√T_{q_X}‖ ≤ √κ`. -/
theorem IsRKHSModelSpace.popCovOp_norm_chain {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsProbabilityMeasure qX] :
    (popCovOp H qX).IsHilbertSchmidt ∧
      (popCovOp H qX).HasSummableDiagonalTrace (exists_hilbertBasis ℝ H).choose_spec.choose ∧
      ‖popCovOp H qX‖ ≤ (popCovOp H qX).hilbertSchmidtNorm ∧
      (popCovOp H qX).hilbertSchmidtNorm ≤ (popCovOp H qX).operatorTrace ∧
      (popCovOp H qX).operatorTrace = ∫ x, (pointwiseOp H x).operatorTrace ∂qX ∧
      (popCovOp H qX).operatorTrace ≤ κ ∧
      ‖CFC.sqrt (popCovOp H qX)‖ ≤ Real.sqrt κ := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have : Countable (exists_hilbertBasis ℝ H).choose := countable_of_hilbertBasis b
  let S := popCovOp H qX
  have hS_pos : 0 ≤ S := hH.popCovOp_nonneg qX
  have hS_hs : S.IsHilbertSchmidt := by
    rw [show S = (popCovHSOp hH qX).toContinuousLinearMap from
      (toContinuousLinearMap_popCovHSOp hH qX).symm]
    exact (popCovHSOp hH qX).isHilbertSchmidt_toContinuousLinearMap
  have h_op_le_hs : ‖S‖ ≤ S.hilbertSchmidtNorm := S.norm_le_hilbertSchmidtNorm b hS_hs
  have h_diag (i) : ⟪b i, S (b i)⟫_ℝ = ∫ x, ‖(b i) x‖ ^ 2 ∂qX := by
    rw [real_inner_comm, hH.inner_popCovOp_eq qX (b i) (b i)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq ((b i) x))
  have h_pt_tsum (x : X) : (∑' i, ‖(b i) x‖ ^ 2) = (pointwiseOp H x).operatorTrace := by
    rw [operatorTrace_def]
    refine tsum_congr fun i ↦ ?_
    rw [real_inner_comm, inner_pointwiseOp_eq, real_inner_self_eq_norm_sq]
  have h_lint_pt (x : X) :
      (∑' i, ENNReal.ofReal (‖(b i) x‖ ^ 2)) =
        ENNReal.ofReal ((pointwiseOp H x).operatorTrace) := by
    have h_summ : Summable (fun i ↦ ‖(b i) x‖ ^ 2) := by
      have h_sq_eq : (fun i ↦ ‖(b i) x‖ ^ 2) =
          fun i ↦ ‖(RKHS.kerFun H x).adjoint (b i)‖ ^ 2 := by
        funext i
        rw [RKHS.adjoint_kerFun]
      rw [h_sq_eq]
      exact (hH.2.1 x).adjoint.summable_norm_sq_apply b
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h_summ, h_pt_tsum]
  have h_aem (i) : AEMeasurable (fun x : X ↦ ENNReal.ofReal (‖(b i) x‖ ^ 2)) qX :=
    ((hH.stronglyMeasurable_eval (b i)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
  have h_lint_swap :
      (∑' i, ∫⁻ x, ENNReal.ofReal (‖(b i) x‖ ^ 2) ∂qX) =
        ∫⁻ x, ENNReal.ofReal ((pointwiseOp H x).operatorTrace) ∂qX := by
    rw [← lintegral_tsum h_aem]
    exact lintegral_congr h_lint_pt
  have h_lint_bound :
      (∫⁻ x, ENNReal.ofReal ((pointwiseOp H x).operatorTrace) ∂qX) ≤ ENNReal.ofReal κ := by
    calc
      (∫⁻ x, ENNReal.ofReal ((pointwiseOp H x).operatorTrace) ∂qX)
          ≤ ∫⁻ _ : X, ENNReal.ofReal κ ∂qX :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hH.pointwiseOp_norm_chain x).2.2.2.2
      _ = ENNReal.ofReal κ := by simp
  have h_sum_lt_top : (∑' i, ∫⁻ x, ENNReal.ofReal (‖(b i) x‖ ^ 2) ∂qX) < ∞ := by
    rw [h_lint_swap]
    exact h_lint_bound.trans_lt ENNReal.ofReal_lt_top
  have h_each_eq (i) :
      ∫⁻ x, ENNReal.ofReal (‖(b i) x‖ ^ 2) ∂qX = ENNReal.ofReal ⟪b i, S (b i)⟫_ℝ := by
    rw [h_diag i,
      ← ofReal_integral_eq_lintegral_ofReal (hH.integrable_norm_sq qX (b i))
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have h_diag_nonneg (i) : 0 ≤ ⟪b i, S (b i)⟫_ℝ := by
    rw [h_diag i]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have h_summ_diag : Summable (fun i ↦ ⟪b i, S (b i)⟫_ℝ) := by
    have h_enn : (∑' i, ENNReal.ofReal ⟪b i, S (b i)⟫_ℝ) ≠ ∞ := by
      simp_rw [← h_each_eq]
      exact h_sum_lt_top.ne
    have h_nn : Summable (fun i ↦ Real.toNNReal ⟪b i, S (b i)⟫_ℝ) := by
      refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
      simpa only [ENNReal.ofReal] using h_enn
    exact (NNReal.summable_coe.mpr h_nn).congr fun i ↦ Real.coe_toNNReal _ (h_diag_nonneg i)
  have hS_trace_class : S.HasSummableDiagonalTrace b :=
    (S.hasSummableDiagonalTrace_iff b).2 h_summ_diag
  have h_nonneg_pt : ∀ x : X, 0 ≤ (pointwiseOp H x).operatorTrace := fun x ↦ by
    rw [← h_pt_tsum x]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  have h_tr_meas : AEStronglyMeasurable (fun x : X ↦ (pointwiseOp H x).operatorTrace) qX := by
    have h_enn_meas :
        AEMeasurable (fun x : X ↦ ENNReal.ofReal ((pointwiseOp H x).operatorTrace)) qX := by
      simp_rw [← h_lint_pt]
      exact AEMeasurable.tsum h_aem
    have h_eq_toReal :
        (fun x : X ↦ (pointwiseOp H x).operatorTrace) =
          fun x : X ↦ (ENNReal.ofReal ((pointwiseOp H x).operatorTrace)).toReal := by
      funext x
      exact (ENNReal.toReal_ofReal (h_nonneg_pt x)).symm
    rw [h_eq_toReal]
    exact h_enn_meas.ennreal_toReal.aestronglyMeasurable
  have h_tr_int : Integrable (fun x : X ↦ (pointwiseOp H x).operatorTrace) qX :=
    Integrable.of_bound h_tr_meas κ (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (h_nonneg_pt x)]
      exact (hH.pointwiseOp_norm_chain x).2.2.2.2)
  have h_tr_eq : S.operatorTrace = ∫ x, (pointwiseOp H x).operatorTrace ∂qX := by
    have h_enn_eq :
        ENNReal.ofReal S.operatorTrace =
          ENNReal.ofReal (∫ x, (pointwiseOp H x).operatorTrace ∂qX) := by
      rw [operatorTrace_def, ENNReal.ofReal_tsum_of_nonneg h_diag_nonneg h_summ_diag]
      simp_rw [← h_each_eq]
      rw [h_lint_swap,
        ofReal_integral_eq_lintegral_ofReal h_tr_int (ae_of_all _ h_nonneg_pt)]
    have h1_nn : 0 ≤ S.operatorTrace := by
      rw [operatorTrace_def]
      exact tsum_nonneg h_diag_nonneg
    have h2_nn : 0 ≤ ∫ x, (pointwiseOp H x).operatorTrace ∂qX := integral_nonneg h_nonneg_pt
    have := congrArg ENNReal.toReal h_enn_eq
    rwa [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal h2_nn] at this
  have h_tr_le : S.operatorTrace ≤ κ := by
    rw [h_tr_eq]
    calc
      (∫ x, (pointwiseOp H x).operatorTrace ∂qX) ≤ ∫ _ : X, κ ∂qX :=
        integral_mono_of_nonneg (ae_of_all _ h_nonneg_pt) (integrable_const κ)
          (ae_of_all _ fun x ↦ (hH.pointwiseOp_norm_chain x).2.2.2.2)
      _ = κ := by simp
  let R := CFC.sqrt S
  have hR_norm_sq : ∀ i, ‖R (b i)‖ ^ 2 = ⟪b i, S (b i)⟫_ℝ := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq,
      ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hS_pos, real_inner_comm]
  have hR_summ : Summable (fun i ↦ ‖R (b i)‖ ^ 2) :=
    h_summ_diag.congr fun i ↦ (hR_norm_sq i).symm
  have hR_hs : R.IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top R b, hilbertSchmidtEnergy_def]
    have h_eq_ofReal :
        (fun i ↦ ‖R (b i)‖ₑ ^ 2) = fun i ↦ ENNReal.ofReal (‖R (b i)‖ ^ 2) := by
      funext i
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hR_summ]
    exact ENNReal.ofReal_ne_top
  have hR_hs_sq : R.hilbertSchmidtNorm ^ 2 = S.operatorTrace := by
    rw [← hR_hs.tsum_norm_sq_apply b, operatorTrace_def]
    exact tsum_congr hR_norm_sq
  have hS_eq_RR : S = R ∘L R := by
    have hmul := (CFC.sqrt_mul_sqrt_self S hS_pos).symm
    rwa [ContinuousLinearMap.mul_def] at hmul
  have h_hs_le_tr : S.hilbertSchmidtNorm ≤ S.operatorTrace := by
    have h_comp : (R ∘L R).hilbertSchmidtNorm ≤ ‖R‖ * R.hilbertSchmidtNorm := by
      have h_id := hilbertSchmidtNorm_comp_comp_le R R (ContinuousLinearMap.id ℝ H) b hR_hs
      simpa using h_id.trans (mul_le_mul_of_nonneg_left norm_id_le
        (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)))
    have hR_op_le_hs : ‖R‖ ≤ R.hilbertSchmidtNorm := R.norm_le_hilbertSchmidtNorm b hR_hs
    calc
      S.hilbertSchmidtNorm = (R ∘L R).hilbertSchmidtNorm := by rw [← hS_eq_RR]
      _ ≤ R.hilbertSchmidtNorm * R.hilbertSchmidtNorm :=
        h_comp.trans (mul_le_mul_of_nonneg_right hR_op_le_hs (hilbertSchmidtNorm_nonneg _))
      _ = R.hilbertSchmidtNorm ^ 2 := (sq _).symm
      _ = S.operatorTrace := hR_hs_sq
  have h_sqrt_le : ‖R‖ ≤ Real.sqrt κ := by
    have hR_le : ‖R‖ ^ 2 ≤ S.operatorTrace := by
      calc
        ‖R‖ ^ 2 ≤ R.hilbertSchmidtNorm ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg R) (R.norm_le_hilbertSchmidtNorm b hR_hs) 2
        _ = S.operatorTrace := hR_hs_sq
    exact Real.le_sqrt_of_sq_le (hR_le.trans h_tr_le)
  exact ⟨hS_hs, hS_trace_class, h_op_le_hs, h_hs_le_tr, h_tr_eq, h_tr_le, h_sqrt_le⟩

/-- **RKHS excess-risk identity (`\label{eq:target_risk}`)**:
for any `f, fReg : H` with `fReg =ᵐ[q.fst] targetRegressionFn q`,
`targetRisk q f - targetRisk q (targetRegressionFn q) = ‖CFC.sqrt (popCovOp H q.fst) (f - fReg)‖^2`.
-/
theorem IsRKHSModelSpace.targetRisk_sub_eq_norm_sqrt_popCovOp_sq
    [MeasurableSpace Y] [BorelSpace Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {q : Measure (X × Y)} [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (f : H) {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    targetRisk q (fun x ↦ f x) - targetRisk q (targetRegressionFn q) =
      ‖CFC.sqrt (popCovOp H q.fst) (f - fReg)‖ ^ 2 := by
  rw [targetRisk_sub_eq_integral_sq hbl (hH.stronglyMeasurable_eval f).aestronglyMeasurable
      (hH.integrable_norm_sq q.fst f),
    hH.norm_sqrt_popCovOp_sq q.fst (f - fReg)]
  refine integral_congr_ae ?_
  filter_upwards [hfReg] with x hx
  rw [RKHS.coe_sub, Pi.sub_apply, hx]

/-- **Population normal equation (`T_{q_X} f_q = g`, Appendix A, Caponnetto–De Vito Prop. 1)**:
when `fReg : H` agrees `q.fst`-a.e. with `targetRegressionFn q`, `popCovOp H q.fst fReg` equals
`popRhsElem H q.fst (targetRegressionFn q)`. -/
theorem IsRKHSModelSpace.popCovOp_apply_eq_popRhsElem
    [MeasurableSpace Y] [BorelSpace Y]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {q : Measure (X × Y)} [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    popCovOp H q.fst fReg = popRhsElem H q.fst (targetRegressionFn q) := by
  have hy_int : Integrable (fun z : X × Y ↦ z.2) q := integrable_snd_of_hasBoundedLabels hbl
  have hreg_eq : (fun x ↦ ∫ y, y ∂(q.condKernel x)) = targetRegressionFn q :=
    funext fun x ↦ (targetRegressionFn_def q x ▸ regressionFn_def q x).symm
  have hfq_meas : AEStronglyMeasurable (targetRegressionFn q) q.fst :=
    hreg_eq ▸ hy_int.integral_condKernel.aestronglyMeasurable
  have h_rhs_int : Integrable (fun x : X ↦ RKHS.kerFun H x (targetRegressionFn q x)) q.fst := by
    refine Integrable.of_bound (hH.aestronglyMeasurable_kerFun_comp hfq_meas)
      (Real.sqrt κ * max y₀ 0) ?_
    filter_upwards [hbl.ae_norm_regressionFn_le] with x hx
    rw [← targetRegressionFn_def] at hx
    calc
      ‖RKHS.kerFun H x (targetRegressionFn q x)‖
          ≤ ‖RKHS.kerFun H x‖ * ‖targetRegressionFn q x‖ := le_opNorm _ _
      _ ≤ Real.sqrt κ * max y₀ 0 :=
        mul_le_mul (hH.norm_kerFun_le_sqrt x) (hx.trans (le_max_left _ _))
          (norm_nonneg _) (Real.sqrt_nonneg _)
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [hH.inner_popCovOp_eq q.fst fReg u, popRhsElem_def]
  have h_in :
      (∫ x, ⟪u, RKHS.kerFun H x (targetRegressionFn q x)⟫_ℝ ∂q.fst) =
        ⟪u, ∫ x, RKHS.kerFun H x (targetRegressionFn q x) ∂q.fst⟫_ℝ :=
    (innerSL ℝ u).integral_comp_comm h_rhs_int
  rw [real_inner_comm u (∫ x, RKHS.kerFun H x (targetRegressionFn q x) ∂q.fst), ← h_in]
  refine integral_congr_ae ?_
  filter_upwards [hfReg] with x hx
  rw [RKHS.inner_kerFun, real_inner_comm, hx]

end MeasurabilityAndPopCovOp

section EmpiricalOperatorsAndGramIdentities

variable {X Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X Y]

/-- Empirical target covariance operator `T_{x'} = m⁻¹ • ∑ j, T_{x'_j}` (Appendix A). -/
noncomputable def empTargetCovOp {m : ℕ} (x' : Fin m → X) : H →L[ℝ] H :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, pointwiseOp H (x' j)

theorem empTargetCovOp_def {m : ℕ} (x' : Fin m → X) :
    empTargetCovOp H x' = (m : ℝ)⁻¹ • ∑ j : Fin m, pointwiseOp H (x' j) := by
  rw [empTargetCovOp]

@[simp, grind =]
theorem empTargetCovOp_apply {m : ℕ} (x' : Fin m → X) (f : H) :
    empTargetCovOp H x' f = (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun H (x' j) (f (x' j)) := by
  rw [empTargetCovOp_def, smul_apply, sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ pointwiseOp_apply H (x' j) f

/-- Empirical importance-weighted source covariance operator
`T_{x, β} = n⁻¹ • ∑ i, β(x_i) • T_{x_i}` (Appendix A). -/
noncomputable def empIwCovOp {n : ℕ} (β : X → ℝ) (x : Fin n → X) : H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, β (x i) • pointwiseOp H (x i)

theorem empIwCovOp_def {n : ℕ} (β : X → ℝ) (x : Fin n → X) :
    empIwCovOp H β x = (n : ℝ)⁻¹ • ∑ i : Fin n, β (x i) • pointwiseOp H (x i) := by
  rw [empIwCovOp]

@[simp, grind =]
theorem empIwCovOp_apply {n : ℕ} (β : X → ℝ) (x : Fin n → X) (f : H) :
    empIwCovOp H β x f = (n : ℝ)⁻¹ • ∑ i : Fin n, β (x i) • RKHS.kerFun H (x i) (f (x i)) := by
  rw [empIwCovOp_def, smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, pointwiseOp_apply]

/-- Empirical importance-weighted right-hand side element
`g_{x, y, β} = n⁻¹ • ∑ i, β(x_i) • K_{x_i} y_i : H` (Appendix A). -/
noncomputable def empIwRhsElem {n : ℕ} (β : X → ℝ) (x : Fin n → X) (y : Fin n → Y) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, β (x i) • RKHS.kerFun H (x i) (y i)

theorem empIwRhsElem_def {n : ℕ} (β : X → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    empIwRhsElem H β x y = (n : ℝ)⁻¹ • ∑ i : Fin n, β (x i) • RKHS.kerFun H (x i) (y i) := by
  rw [empIwRhsElem]

/-- Empirical Gram matrix entry as an RKHS inner product:
`empGramMatrix (fun k z ↦ f k z) x' k u = ⟪empTargetCovOp H x' (f k), f u⟫_ℝ`
(Appendix A, Lemma 5 proof). -/
theorem empGramMatrix_eq_inner_empTargetCovOp {l m : ℕ} (f : Fin l → H) (x' : Fin m → X)
    (k u : Fin l) :
    empGramMatrix (fun i z ↦ f i z) x' k u = ⟪empTargetCovOp H x' (f k), f u⟫_ℝ := by
  rw [empGramMatrix_apply, empTargetCovOp_apply, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RKHS.kerFun_inner]

/-- Empirical right-hand side entry as an RKHS inner product:
`empRhsVector (fun k z ↦ f k z) β x y k = ⟪f k, empIwRhsElem H β x y⟫_ℝ`
(Appendix A, Lemma 5 proof). -/
theorem empRhsVector_eq_inner_empIwRhsElem {l n : ℕ} (f : Fin l → H) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (k : Fin l) :
    empRhsVector (fun i z ↦ f i z) β x y k = ⟪f k, empIwRhsElem H β x y⟫_ℝ := by
  rw [empRhsVector_apply, empIwRhsElem_def, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, RKHS.inner_kerFun, real_inner_comm]

variable {H}

/-- Population Gram matrix entry as an RKHS inner product (Appendix A, Section A.5):
`popGramMatrix qX (fun k z ↦ f k z) k u` equals
`⟪CFC.sqrt (popCovOp H qX) (f k), CFC.sqrt (popCovOp H qX) (f u)⟫_ℝ`. -/
theorem IsRKHSModelSpace.popGramMatrix_eq_inner_sqrt [MeasurableSpace X]
    [SeparableSpace Y] [SeparableSpace H] {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    (qX : Measure X) [IsFiniteMeasure qX] {l : ℕ} (f : Fin l → H) (k u : Fin l) :
    popGramMatrix qX (fun i z ↦ f i z) k u =
      ⟪CFC.sqrt (popCovOp H qX) (f k), CFC.sqrt (popCovOp H qX) (f u)⟫_ℝ := by
  rw [popGramMatrix_apply, hH.inner_sqrt_popCovOp_eq qX (f k) (f u)]

/-- Population right-hand side entry as an RKHS inner product under covariate shift and bounded
density ratio: `popRhsVector p.fst β (fun k z ↦ f k z) (sourceRegressionFn p) k` equals
`⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ`. -/
theorem IsRKHSModelSpace.popRhsVector_eq_inner_sqrt [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] [SeparableSpace Y] [SeparableSpace H]
    {κ : ℝ} (hH : IsRKHSModelSpace H κ)
    {p q : Measure (X × Y)} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → H) {fReg : H} (hfReg : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x)
    (k : Fin l) :
    popRhsVector p.fst β (fun i z ↦ f i z) (sourceRegressionFn p) k =
      ⟪CFC.sqrt (popCovOp H q.fst) (f k), CFC.sqrt (popCovOp H q.fst) fReg⟫_ℝ := by
  rw [popRhsVector_eq_target hcs hbdr (fun i z ↦ f i z) k,
    hH.inner_sqrt_popCovOp_eq q.fst (f k) fReg]
  refine integral_congr_ae ?_
  filter_upwards [hfReg] with x hx
  rw [hx, real_inner_comm]

end EmpiricalOperatorsAndGramIdentities

end

end Papers.arxiv_2305_01281
