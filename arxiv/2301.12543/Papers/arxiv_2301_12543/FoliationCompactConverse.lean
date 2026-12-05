module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.FoliationConverse

/-!
# Logarithmic Coefficient Identity and Compact-Manifold Foliation Converse (Proposition 7.3)

This module completes the formalization of Section 7 of Massimo Marino and Doriano Brogioli,
`arXiv:2301.12543v2` (`lyapunov.tex`), under standard Lean axioms:

* **Logarithmic coefficient identity** (`\label{eq:foliation_ci}`, lines 1419–1438 of
  `arXiv:2301.12543v2`):
  `Papers.arxiv_2301_12543.eq_foliation_ci`,
  `Papers.arxiv_2301_12543.eq_foliation_ci_of_hasFlowLieDerivAt`,
  `Papers.arxiv_2301_12543.eq_foliation_ci_of_foliation`.
* **Nowhere-vanishing vector field as a global `0`-CLF on compact manifolds** (lines 1269–1275 of
  `arXiv:2301.12543v2`):
  `Papers.arxiv_2301_12543.isCovariantLyapunovField_self_zero_of_compactSpace_univ`.
* **Proposition 7.3** (`\label{prop:geo:foliation:CLF2}`, lines 1443–1463 of `arXiv:2301.12543v2`):
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_of_compactSpace`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_of_compactSpace_of_distinct_le`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_of_compactSpace_univ`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le`.

## Source correspondence

* Section 7 (`\label{eq:foliation_ci}`, lines 1419–1438 of `arXiv:2301.12543v2`):
  `eq_foliation_ci`, `eq_foliation_ci_of_hasFlowLieDerivAt`, `eq_foliation_ci_of_foliation`.
* Section 7 (`\label{prop:geo:foliation:CLF2}`, lines 1269–1275 and 1443–1463 of
  `arXiv:2301.12543v2`): `isCovariantLyapunovField_self_zero_of_compactSpace_univ`,
  `prop_foliation_is_clf_foliation_of_compactSpace`,
  `prop_foliation_is_clf_foliation_of_compactSpace_of_distinct_le`,
  `prop_foliation_is_clf_foliation_of_compactSpace_univ`,
  `prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le`.

## Formalization notes

In `arXiv:2301.12543v2`, deriving `<b> = <c> = λ` and `∫_X 𝓛_F (ln |c|) dμ = 0` in
`\label{eq:foliation_ci}` requires `𝓛_F (ln ‖v‖)` and `β` (or `b`) to be `μ`-integrable in
addition to `ln ‖v‖`, and Proposition 7.3 omits `μ.IsOpenPosMeasure` and linear independence of
`(F, v₀, ..., v_{k-1})`; see `Papers/arxiv_2301_12543/FoliationMeasureCounterexamples.lean` and
`Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle CovariantDerivative Filter Function MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Logarithmic coefficient identity -/

section LogarithmicCoefficientIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]
  [MeasurableSpace X] [BorelSpace X]

/-- Logarithmic coefficient identity: if `c(x) v(x)` has unit norm on `D` (`μ Dᶜ = 0`) and
`β(x) = (1 / 2) (𝓛_F g)_x(c(x) v(x), c(x) v(x))`, then on `D` we have `ln |c| = -ln ‖v‖` and
`𝓛_F (ln |c|) = b - β` where `b = clfExponentField I F v`, `ln |c| ∈ L¹(μ)` iff `ln ‖v‖ ∈ L¹(μ)`,
`<β> = lam` when `β ∈ L¹(μ)`, and when `β`, `ln ‖v‖`, and `𝓛_F (ln ‖v‖)` are `μ`-integrable,
`b, 𝓛_F (ln |c|) ∈ L¹(μ)`, `<b> = lam`, `<b - β> = 0`, and `∫_X 𝓛_F (ln |c|) dμ = 0`. -/
theorem eq_foliation_ci {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {c β : X → ℝ} (hc_unit : ∀ x ∈ D, ‖c x • v x‖ = 1)
    (hβ_eq : ∀ x ∈ D, β x = (1 / 2 : ℝ) * metricLieDeriv I F x (c x • v x) (c x • v x)) :
    (∀ x ∈ D, c x ≠ 0 ∧ Real.log |c x| = -Real.log ‖v x‖) ∧
    (∀ x ∈ D, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x =
      clfExponentField I F v x - β x) ∧
    (Integrable (fun x ↦ Real.log |c x|) μ ↔ Integrable (fun x ↦ Real.log ‖v x‖) μ) ∧
    (Integrable β μ → ⨍ x, β x ∂μ = lam) ∧
    (Integrable β μ → Integrable (fun x ↦ Real.log ‖v x‖) μ →
      Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖)) μ →
      Integrable (clfExponentField I F v) μ ∧
        Integrable (flowScalarLieDeriv F (fun y ↦ Real.log |c y|)) μ ∧
        ⨍ x, clfExponentField I F v x ∂μ = lam ∧
        ⨍ x, (clfExponentField I F v x - β x) ∂μ = 0 ∧
        ∫ x, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x ∂μ = 0) := by
  have hc_log (x : X) (hx : x ∈ D) : c x ≠ 0 ∧ Real.log |c x| = -Real.log ‖v x‖ := by
    have hnorm := hc_unit x hx
    rw [norm_smul, Real.norm_eq_abs] at hnorm
    have hcx : c x ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, zero_mul] at hnorm
      exact zero_ne_one hnorm
    have hv_pos := hv.norm_pos hx
    have hinv : |c x| = ‖v x‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm
    exact ⟨hcx, by rw [hinv, Real.log_inv]⟩
  have hLlog_neg (x : X) (hx : x ∈ D) :
      flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x =
        -flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x := by
    rw [flowScalarLieDeriv_apply, flowScalarLieDeriv_apply]
    have hfun : (fun t : ℝ ↦ Real.log |c (TauCeti.flowOf F t x)|) =
        fun t : ℝ ↦ -Real.log ‖v (TauCeti.flowOf F t x)‖ := funext fun t ↦
      (hc_log (TauCeti.flowOf F t x) (isFlowInvariant_iff.mp hv.isFlowInvariant x hx t)).2
    rw [hfun]
    exact deriv.neg
  have hβ_norm (x : X) (hx : x ∈ D) :
      β x = clfExponentField I F (normalizeVectorField v) x := by
    let w := normalizeVectorField v
    have hnv : ‖v x‖ ≠ 0 := (hv.norm_pos hx).ne'
    have hs_abs : |c x * ‖v x‖| = 1 := by
      have h1 := hc_unit x hx
      rwa [norm_smul, Real.norm_eq_abs, ← abs_of_pos (hv.norm_pos hx), ← abs_mul] at h1
    have hs_sq : (c x * ‖v x‖) ^ 2 = 1 := by
      rw [← sq_abs, hs_abs, one_pow]
    have hcv_eq : c x • v x = (c x * ‖v x‖) • w x := by
      dsimp only [w]
      rw [normalizeVectorField_apply, smul_smul, mul_assoc, mul_inv_cancel₀ hnv, mul_one]
    have hunit_w : ∀ y ∈ D, ‖w y‖ = 1 := fun y hy ↦ norm_normalizeVectorField (hv.ne_zero hy)
    have hprop := (prop_normalized_clf_equation hF hcomp hv.normalizeVectorField hnondeg
      hunit_w).2.1 x hx
    rw [hβ_eq x hx, hcv_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    calc (1 / 2 : ℝ) * ((c x * ‖v x‖) * ((c x * ‖v x‖) * metricLieDeriv I F x (w x) (w x)))
        = (c x * ‖v x‖) ^ 2 * ((1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x)) := by ring
      _ = clfExponentField I F w x := by rw [hs_sq, one_mul, ← hprop]
  have hlie_eq (x : X) (hx : x ∈ D) :
      flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x = clfExponentField I F v x - β x := by
    rw [hLlog_neg x hx, hβ_norm x hx, clfExponentField_normalizeVectorField hF hcomp hv hnondeg hx]
    ring
  have hint_iff :
      Integrable (fun x ↦ Real.log |c x|) μ ↔ Integrable (fun x ↦ Real.log ‖v x‖) μ := by
    have hae : (fun x ↦ Real.log |c x|) =ᵐ[μ] fun x ↦ -Real.log ‖v x‖ := by
      filter_upwards [mem_ae_iff.mpr hD] with x hx using (hc_log x hx).2
    exact (integrable_congr hae).trans integrable_neg_iff
  have hβ_avg (hβ_int : Integrable β μ) : ⨍ x, β x ∂μ = lam := by
    have hae : β =ᵐ[μ] clfExponentField I F (normalizeVectorField v) := by
      filter_upwards [mem_ae_iff.mpr hD] with x hx using hβ_norm x hx
    have hnorm := prop_global_equation_average_normalized hF hcomp hmp herg hD hv hnondeg
      (hβ_int.congr hae)
    rw [average_eq, integral_congr_ae hae, ← average_eq]
    exact hnorm.1.symm
  refine ⟨hc_log, hlie_eq, hint_iff, hβ_avg, fun hβ_int hlog_int hLlog_int ↦ ?_⟩
  have hae_β : β =ᵐ[μ] clfExponentField I F (normalizeVectorField v) := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx using hβ_norm x hx
  have havg := prop_global_equation_average hF hcomp hmp herg hD hv hnondeg hlog_int hLlog_int
    (hβ_int.congr hae_β)
  have hae_L : flowScalarLieDeriv F (fun y ↦ Real.log |c y|) =ᵐ[μ]
      fun x ↦ -flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx using hLlog_neg x hx
  have hLc_int : Integrable (flowScalarLieDeriv F (fun y ↦ Real.log |c y|)) μ :=
    hLlog_int.neg.congr hae_L.symm
  have havg_diff : ⨍ x, (clfExponentField I F v x - β x) ∂μ = 0 := by
    rw [average_eq, integral_sub havg.1 hβ_int, smul_sub, ← average_eq, ← average_eq,
      ← havg.2.1, hβ_avg hβ_int, sub_self]
  have hae_diff : flowScalarLieDeriv F (fun y ↦ Real.log |c y|) =ᵐ[μ]
      fun x ↦ clfExponentField I F v x - β x := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx using hlie_eq x hx
  have hμ_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ Set.univ)
  have hint_zero : ∫ x, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x ∂μ = 0 := by
    rw [integral_congr_ae hae_diff]
    have h0 : (μ.real Set.univ)⁻¹ * ∫ x, (clfExponentField I F v x - β x) ∂μ = 0 := by
      rw [← smul_eq_mul, ← average_eq]
      exact havg_diff
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hμ_pos.ne')
  exact ⟨havg.1, hLc_int, havg.2.1.symm, havg_diff, hint_zero⟩

/-- Corollary of `eq_foliation_ci` assuming the unit-vector PDE `(𝓛_F (c v))_x = -β(x) c(x) v(x)`
directly on `D` rather than `β(x) = (1 / 2) (𝓛_F g)_x(c(x) v(x), c(x) v(x))`. -/
theorem eq_foliation_ci_of_hasFlowLieDerivAt {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {c β : X → ℝ} (hc_unit : ∀ x ∈ D, ‖c x • v x‖ = 1)
    (hW_lie : ∀ x ∈ D, HasFlowLieDerivAt I F (fun y ↦ c y • v y) x (-β x • (c x • v x))) :
    (∀ x ∈ D, c x ≠ 0 ∧ Real.log |c x| = -Real.log ‖v x‖) ∧
    (∀ x ∈ D, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x =
      clfExponentField I F v x - β x) ∧
    (Integrable (fun x ↦ Real.log |c x|) μ ↔ Integrable (fun x ↦ Real.log ‖v x‖) μ) ∧
    (Integrable β μ → ⨍ x, β x ∂μ = lam) ∧
    (Integrable β μ → Integrable (fun x ↦ Real.log ‖v x‖) μ →
      Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖)) μ →
      Integrable (clfExponentField I F v) μ ∧
        Integrable (flowScalarLieDeriv F (fun y ↦ Real.log |c y|)) μ ∧
        ⨍ x, clfExponentField I F v x ∂μ = lam ∧
        ⨍ x, (clfExponentField I F v x - β x) ∂μ = 0 ∧
        ∫ x, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x ∂μ = 0) :=
  eq_foliation_ci hF hcomp hmp herg hD hv hnondeg hc_unit fun x hx ↦
    eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on hF hv.isFlowInvariant hc_unit hx
      (hW_lie x hx)

/-- Foliation-converse form of the logarithmic coefficient identity: when a rank-2 foliation `Φ` on
an invariant full-measure open domain `U` satisfies `Φ.distribution x = span (F x, v i₀ x)`, its
canonical unit intersection vector `foliationLineUnitVector` equals `c x • v i₀ x` on `U` with
unit norm, and the scalar `c` satisfies all identities of `eq_foliation_ci` with
`β = (U : Set X).indicator (foliationLineBeta Φ hk hmem hli)`. -/
theorem eq_foliation_ci_of_foliation {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {m : ℕ∞ω} [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X}
    (Φ : TauCeti.Foliation I m U 2) {k : ℕ} (hk : Module.finrank ℝ E = k + 1)
    {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    (hU_full : μ (U : Set X)ᶜ = 0)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    {i₀ : Fin k}
    (hspan : ∀ x : U, Φ.distribution x =
      Submodule.span ℝ (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x])) :
    ∃ c : X → ℝ,
      (∀ x : U, foliationLineUnitVector Φ hk hmem hli x = c x • v i₀ (x : X)) ∧
      (∀ x ∈ (U : Set X), c x ≠ 0 ∧ Real.log |c x| = -Real.log ‖v i₀ x‖) ∧
      (∀ x ∈ (U : Set X), flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x =
        clfExponentField I F (v i₀) x - foliationLineBeta Φ hk hmem hli x) ∧
      (Integrable (fun x ↦ Real.log |c x|) μ ↔ Integrable (fun x ↦ Real.log ‖v i₀ x‖) μ) ∧
      ⨍ x, (U : Set X).indicator (foliationLineBeta Φ hk hmem hli) x ∂μ = lam i₀ ∧
      (Integrable (fun x ↦ Real.log ‖v i₀ x‖) μ →
        Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v i₀ y‖)) μ →
        Integrable (clfExponentField I F (v i₀)) μ ∧
          Integrable (flowScalarLieDeriv F (fun y ↦ Real.log |c y|)) μ ∧
          ⨍ x, clfExponentField I F (v i₀) x ∂μ = lam i₀ ∧
          ⨍ x, (clfExponentField I F (v i₀) x -
            (U : Set X).indicator (foliationLineBeta Φ hk hmem hli) x) ∂μ = 0 ∧
          ∫ x, flowScalarLieDeriv F (fun y ↦ Real.log |c y|) x ∂μ = 0) := by
  let W := foliationLineUnitVector Φ hk hmem hli
  let _ := Classical.propDecidable
  let c : X → ℝ := fun x ↦
    if hx : x ∈ (U : Set X) then inner ℝ (W ⟨x, hx⟩) (v i₀ x) / ‖v i₀ x‖ ^ 2 else 0
  have hW_eq (x : U) : W x = c x • v i₀ (x : X) := by
    have hmem_W := foliationLineUnitVector_mem Φ hk hmem hli x
    have hmem_D := hmem_W.1
    rw [hspan x, Submodule.map_span, ← Set.range_comp] at hmem_D
    have h0 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap
        (restrictVectorField U F x) = F (x : X) := by
      rw [restrictVectorField_apply]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply _
    have h1 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap
        (restrictVectorField U (v i₀) x) = v i₀ (x : X) := by
      rw [restrictVectorField_apply]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply _
    have hrange_D : Set.range ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ∘
        ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) =
        {F (x : X), v i₀ (x : X)} := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact Or.inl h0
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
    rw [hrange_D, SetLike.mem_coe, Submodule.mem_span_pair] at hmem_D
    obtain ⟨a, d, had⟩ := hmem_D
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_W.2
    have hzero : a • F (x : X) + d • v i₀ (x : X) - ∑ j : Fin k, e j • v j (x : X) = 0 := by
      rw [had, ← he, sub_self]
    let coef : Fin (k + 1) → ℝ := Fin.cons a fun j ↦ (if j = i₀ then d else 0) - e j
    let basis : Fin (k + 1) → TangentSpace I (x : X) :=
      Fin.cons (F (x : X)) (fun j ↦ v j (x : X))
    have hsum : ∑ t : Fin (k + 1), coef t • basis t = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [coef, basis, Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← add_sub_assoc]; exact hzero
    have ha0 : a = 0 := by
      simpa [coef] using Fintype.linearIndependent_iff.mp (hli x.1 x.2) coef hsum 0
    have hWd : W x = d • v i₀ (x : X) := by
      dsimp only [W]; rw [← had, ha0, zero_smul, zero_add]
    have hnsq : ‖v i₀ (x : X)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ((hnondeg i₀).1.ne_zero x.2))
    have hc_eq : c (x : X) = d := by
      dsimp only [c]
      split_ifs with hmem_x
      · rw [hWd, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnsq]
      · exact absurd x.2 hmem_x
    rw [hc_eq, hWd]
  let β : X → ℝ := (U : Set X).indicator (foliationLineBeta Φ hk hmem hli)
  have hc_unit : ∀ x ∈ (U : Set X), ‖c x • v i₀ x‖ = 1 := fun x hx ↦ by
    rw [← hW_eq ⟨x, hx⟩]
    exact norm_foliationLineUnitVector Φ hk hmem hli ⟨x, hx⟩
  have hβ_eq : ∀ x ∈ (U : Set X), β x = (1 / 2 : ℝ) * metricLieDeriv I F x (c x • v i₀ x)
      (c x • v i₀ x) := fun x hx ↦ by
    dsimp only [β]
    rw [Set.indicator_of_mem hx, ← hW_eq ⟨x, hx⟩]
    exact foliationLineBeta_eq_of_unit Φ hk hmem hli ⟨x, hx⟩
      (foliationLineUnitVector_mem Φ hk hmem hli ⟨x, hx⟩)
      (norm_foliationLineUnitVector Φ hk hmem hli ⟨x, hx⟩)
  have hβ_cont : ContinuousOn (foliationLineBeta Φ hk hmem hli) (U : Set X) :=
    continuousOn_foliationLineBeta Φ hk hF (fun i ↦ (hnondeg i).1.continuousOn) hmem hli
  have hβ_meas : AEStronglyMeasurable β μ :=
    (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr
      (hβ_cont.aestronglyMeasurable U.isOpen.measurableSet)
  have hβ_int : Integrable β μ := (hHS.const_mul (1 / 2 : ℝ)).mono' hβ_meas
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [β]
      by_cases hx : x ∈ (U : Set X)
      · rw [Set.indicator_of_mem hx]
        exact abs_foliationLineBeta_le Φ hk hmem hli x
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact mul_nonneg (by positivity) (hilbertSchmidtNorm_nonneg _))
  obtain ⟨hc_log, hlie_eq, hint_iff, hβ_avg, hfinal⟩ :=
    eq_foliation_ci hF hcomp hmp herg hU_full (hnondeg i₀).1 (hnondeg i₀).2 hc_unit hβ_eq
  refine ⟨c, hW_eq, hc_log, fun x hx ↦ ?_, hint_iff, hβ_avg hβ_int, fun hlog hLlog ↦
    hfinal hβ_int hlog hLlog⟩
  have hL := hlie_eq x hx
  dsimp only [β] at hL
  rwa [Set.indicator_of_mem hx] at hL

end LogarithmicCoefficientIdentity

/-! ### 2. Nowhere-vanishing `F` as global `0`-CLF and Proposition 7.3 on compact manifolds -/

section CompactConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]

omit [T2Space X] in
private lemma integrable_hilbertSchmidtNorm_metricLieDeriv_of_compactSpace [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F)) :
    Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ := by
  have hcont_hs := continuous_hilbertSchmidtNorm_metricLieDeriv hF
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont_hs.norm.continuousOn
  exact Integrable.of_bound hcont_hs.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC (mem_image_of_mem _ (mem_univ x)))

/-- On a compact Riemannian manifold `X`, every nowhere-vanishing smooth vector field `F` is
unconditionally a covariant Lyapunov field with Lyapunov exponent `0` on all of `Set.univ`. -/
theorem isCovariantLyapunovField_self_zero_of_compactSpace_univ [CompactSpace X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hF_ne : ∀ x : X, F x ≠ 0) :
    IsCovariantLyapunovField I F Set.univ F 0 := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have hcomp := TauCeti.isCompleteVectorField_of_compactSpace hF₁
  have hcont_norm : Continuous (fun x : X ↦ ‖F x‖) := by
    let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
    exact (Real.continuous_sqrt.comp
      (hF.continuous.inner_bundle (F := E) hF.continuous)).congr fun x ↦
        (norm_eq_sqrt_real_inner (F x)).symm
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ F, hF.continuous.continuousOn,
      contDiff_norm_flowOf_of_contMDiffOn hF₁ hcomp (isFlowInvariant_univ F) isOpen_univ
        subset_rfl hF₁.contMDiffOn fun x _ ↦ hF_ne x,
      fun x _ ↦ ?_⟩
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ hcont_norm.continuousOn
  obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hcont_norm.continuousOn
  have hm : 0 < ‖F xmin‖ := norm_pos_iff.mpr (hF_ne xmin)
  have hM : 0 < ‖F xmax‖ := hm.trans_le (hmin (mem_univ xmax))
  have hbdd (t : ℝ) :
      ‖F xmin‖ ≤ ‖mfderiv I I (TauCeti.flowOf F t) x (F x)‖ ∧
      ‖mfderiv I I (TauCeti.flowOf F t) x (F x)‖ ≤ ‖F xmax‖ := by
    rw [TauCeti.mfderiv_flowOf_apply_self hF₁ (hcomp.mem_flowDomain t x)]
    exact ⟨hmin (mem_univ _), hmax (mem_univ _)⟩
  exact isCovariantLyapunovVector_iff.mpr ⟨hF_ne x,
    tendsto_log_div_atTop_of_bdd ⟨‖F xmin‖, hm, ‖F xmax‖, hM, hbdd⟩,
    tendsto_log_div_atBot_of_bdd ⟨‖F xmin‖, hm, ‖F xmax‖, hM, hbdd⟩⟩

variable [I.Boundaryless] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Compact-manifold foliation-to-CLF converse: on a compact Riemannian manifold `X` with an
ergodic finite invariant measure `μ` positive on nonempty open sets (`μ.IsOpenPosMeasure`), any
rank-2 foliation `Φ` of a nonempty open domain `U` whose leaves contain whole trajectories of a
smooth vector field `F` is generated by `(F, v i₀)` for some `i₀ : Fin k` whenever
`(F, v₀, ..., v_{k-1})` is linearly independent on `U` (completeness of `F` and integrability of
`‖𝓛_F g‖_HS` follow from compactness). -/
theorem prop_foliation_is_clf_foliation_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {m : ℕ∞ω} [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X}
    (hU_ne : (U : Set X).Nonempty) (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∃ i₀ : Fin k, ∀ x : U, Φ.distribution x =
      Submodule.span ℝ
        (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact prop_foliation_is_clf_foliation hU_ne Φ hk hF
    (TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))) hmp herg
    (integrable_hilbertSchmidtNorm_metricLieDeriv_of_compactSpace hF) hnondeg hli hleaf

/-- Compact-manifold foliation-to-CLF converse on compact `X` assuming `F` is a `0`-CLF on `U`
and the Lyapunov exponents `lam i` are pairwise distinct and nonzero. -/
theorem prop_foliation_is_clf_foliation_of_compactSpace_of_distinct_le [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {m : ℕ∞ω} [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X}
    (hU_ne : (U : Set X).Nonempty) (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hF_clf : IsCovariantLyapunovField I F (U : Set X) F 0)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin k, lam i ≠ 0)
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∃ i₀ : Fin k, ∀ x : U, Φ.distribution x =
      Submodule.span ℝ
        (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact prop_foliation_is_clf_foliation_of_distinct_le hU_ne Φ hk hF
    (TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))) hmp herg
    (integrable_hilbertSchmidtNorm_metricLieDeriv_of_compactSpace hF) hF_clf hlam_inj hlam_ne
    hnondeg hleaf

/-- Global manifold specialization (`U = ⊤`) of the compact-manifold foliation-to-CLF converse
on a compact Riemannian manifold `X`. -/
theorem prop_foliation_is_clf_foliation_of_compactSpace_univ [Nonempty X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {m : ℕ∞ω} [IsManifold I (m + 1) X] (Φ : TauCeti.Foliation I m X 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F Set.univ (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F Set.univ (lam i))
    (hli : ∀ x : X, LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (hleaf : ∀ (x : X) (t : ℝ), Φ.SameLeaf x (TauCeti.flowOf F t x)) :
    ∃ i₀ : Fin k, ∀ x : X, Φ.distribution x = Submodule.span ℝ (Set.range ![F x, v i₀ x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact prop_foliation_is_clf_foliation_univ Φ hk hF
    (TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))) hmp herg
    (integrable_hilbertSchmidtNorm_metricLieDeriv_of_compactSpace hF) hnondeg hli hleaf

/-- Global manifold specialization (`U = ⊤`) of the compact-manifold foliation-to-CLF converse
on a compact Riemannian manifold `X` with `F` nowhere vanishing and pairwise distinct nonzero
Lyapunov exponents `lam i`. -/
theorem prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le [Nonempty X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {m : ℕ∞ω} [IsManifold I (m + 1) X] (Φ : TauCeti.Foliation I m X 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hF_ne : ∀ x : X, F x ≠ 0)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin k, lam i ≠ 0)
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F Set.univ (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F Set.univ (lam i))
    (hleaf : ∀ (x : X) (t : ℝ), Φ.SameLeaf x (TauCeti.flowOf F t x)) :
    ∃ i₀ : Fin k, ∀ x : X, Φ.distribution x = Submodule.span ℝ (Set.range ![F x, v i₀ x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact prop_foliation_is_clf_foliation_univ_of_distinct_le Φ hk hF
    (TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))) hmp herg
    (integrable_hilbertSchmidtNorm_metricLieDeriv_of_compactSpace hF)
    (isCovariantLyapunovField_self_zero_of_compactSpace_univ hF hF_ne)
    hlam_inj hlam_ne hnondeg hleaf

end CompactConverse

end Papers.arxiv_2301_12543
