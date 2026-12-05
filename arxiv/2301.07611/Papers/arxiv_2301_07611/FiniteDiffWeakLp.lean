module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07611.FiniteDiff

import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Weak $L^p$ Convergence of Sobolev Difference Quotients

This module complements `Papers.arxiv_2301_07611.FiniteDiff` (`lemma:fin_diff`, item 5,
`JMFM_resubmission.tex:1769–1776`, `arXiv:2301.07611v2`) by establishing local weak $L^p$
convergence of coordinate difference quotients for $W^{1,p}(\Omega)$ functions ($1 < p < \infty$):
$\frac{1}{h} \Delta_h^i u \rightharpoonup \partial_i u$ in $L^p_{\mathrm{loc}}(\Omega)$ as
$h \to 0$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma abs_lpPairing_mul_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (F : Lp ℝ p μ) (H : Lp ℝ q μ) :
    |(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q F H| ≤ ‖F‖ * ‖H‖ := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral, ← Real.norm_eq_abs, ← toReal_eNorm,
    Lp.norm_def F, Lp.norm_def H, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top F) (Lp.eLpNorm_ne_top H)) ?_
  simpa only [smul_eq_mul] using TauCeti.enorm_integral_smul_le (p := p) (q := q)
    (a := (F : EuclideanSpace ℝ (Fin 3) → ℝ)) (f := (H : EuclideanSpace ℝ (Fin 3) → ℝ))

private lemma lpPairing_mul_extendByZero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {S V : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : MeasurableSet S) (hSV : S ⊆ V)
    (F : Lp ℝ p (volume.restrict V)) (g : Lp ℝ q (volume.restrict S)) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict V) p q F
        (TauCeti.extendByZeroLpₗᵢ ℝ volume hS.nullMeasurableSet hSV g) =
      ∫ x in S, F x * g x := by
  have hae :
      (fun x ↦ F x * TauCeti.extendByZeroLpₗᵢ ℝ volume hS.nullMeasurableSet hSV g x) =ᵐ[
        volume.restrict V] S.indicator (fun x ↦ F x * g x) :=
    (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hS.nullMeasurableSet hSV g).mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral, integral_congr_ae hae,
    setIntegral_indicator hS, inter_eq_self_of_subset_right hSV]

private lemma lpPairing_mul_ambientToLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (F : Lp ℝ p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))))
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : (F : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (V : Set _)] F₀)
    (φ : 𝓓(V, ℝ)) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))) p q F
        (TestFunction.ambientToLp q (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))) φ) =
      ∫ x, F₀ x * φ x := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral, integral_congr_ae (by
      filter_upwards [hF, TestFunction.coeFn_ambientToLp (n := ⊤) (p := q)
        (ν := volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))) φ] with x hxF hxφ
      rw [hxF, hxφ]),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx ↦ hxV (φ.tsupport_subset hx), mul_zero]]

private lemma comapSubtypeEquiv_ambientToLp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    [(volume.comap (Subtype.val : V → EuclideanSpace ℝ (Fin 3))).Regular] (φ : 𝓓(V, ℝ)) :
    Lp.comapSubtypeEquivₗᵢ ℝ volume V.isOpen.measurableSet
        (TestFunction.ambientToLp q (volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))) φ) =
      TestFunction.toLp q (volume.comap (Subtype.val : V → EuclideanSpace ℝ (Fin 3))) φ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) (μ := volume) (p := q)
      V.isOpen.measurableSet (TestFunction.ambientToLp q (volume.restrict (V : Set _)) φ),
    (ae_restrict_iff_subtype V.isOpen.measurableSet).1 (TestFunction.coeFn_ambientToLp
      (n := ⊤) (p := q) (ν := volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3)))) φ),
    (TestFunction.coeFn_toLp (n := ⊤) (p := q)
      (μ := volume.comap (Subtype.val : V → EuclideanSpace ℝ (Fin 3))) φ)] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private lemma finDiff_ae_eq_value_on_compact
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : TauCeti.W1p volume Omega p)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hUval : TauCeti.W1p.value U =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] u)
    (i : Fin 3) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    {δ : ℝ} (hδO : cthickening δ S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    {h : ℝ} (hh : |h| ≤ δ) :
    (fun x ↦ h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) =ᵐ[
      volume.restrict S]
      fun x ↦ h⁻¹ * (TauCeti.W1p.value U (x + h • EuclideanSpace.single i (1 : ℝ)) -
        TauCeti.W1p.value U x) := by
  let e_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let N : Set (EuclideanSpace ℝ (Fin 3)) :=
    (Omega : Set (EuclideanSpace ℝ (Fin 3))) ∩ {y | TauCeti.W1p.value U y ≠ u y}
  have hN : volume N = 0 := by
    have hae := (ae_restrict_iff' Omega.isOpen.measurableSet).1 hUval
    rw [ae_iff] at hae; convert hae using 2; ext y; simp [N]
  have hN_shift : volume ((fun y ↦ y + h • e_i) ⁻¹' N) = 0 :=
    (measurePreserving_add_right volume (h • e_i)).quasiMeasurePreserving.preimage_null hN
  rw [EventuallyEq, ae_restrict_iff' hS.measurableSet]
  filter_upwards [compl_mem_ae_iff.2 hN, compl_mem_ae_iff.2 hN_shift] with x hx0 hx1 hxS
  rw [not_not.1 fun hne ↦ hx0 ⟨hδO (self_subset_cthickening S hxS), hne⟩,
    show u (x + h • e_i) = TauCeti.W1p.value U (x + h • e_i) from
      (not_not.1 fun hne ↦ hx1 ⟨hδO (mem_cthickening_of_dist_le _ x δ _ hxS (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e_i‖ = 1 from by
          dsimp only [e_i]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one], mul_one]
        exact hh)), hne⟩).symm]

/-- Weak $L^p_{\mathrm{loc}}(\Omega)$ convergence of coordinate difference quotients for
$U \in W^{1,p}(\Omega)$ with $1 < p < \infty$: for every compact $S \subseteq \Omega$ and
$g \in L^{p'}(S)$,
$\int_S h^{-1}(u(x + h e_i) - u(x)) g(x)\,dx \to \int_S \partial_i U(x) g(x)\,dx$ as
$h \to 0$ ($h \neq 0$). -/
theorem w1p_finDiff_tendsto_weak_lp
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (U : TauCeti.W1p volume Omega p) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hUval : TauCeti.W1p.value U =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] u)
    (i : Fin 3) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hSO : S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (hS : IsCompact S)
    (g : Lp ℝ p.conjExponent (volume.restrict S)) :
    Tendsto (fun h : ℝ ↦
        ∫ x in S, (h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) * g x)
      (𝓝[≠] 0) (𝓝 (∫ x in S, TauCeti.W1p.gradient U x i * g x)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e_i : E := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e_i‖ = 1 := by
    dsimp only [e_i]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hinner_ei (v : E) : ⟪v, e_i⟫_ℝ = v i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [e_i, EuclideanSpace.single, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [e_i, EuclideanSpace.single]
  let q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq_ge : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  obtain ⟨δ, hδ, hδO⟩ := hS.exists_cthickening_subset_open Omega.isOpen hSO
  let V : TopologicalSpace.Opens E := ⟨thickening (δ / 2) S, isOpen_thickening⟩
  have hSV : S ⊆ (V : Set E) := self_subset_thickening (half_pos hδ) S
  have hVO : V ≤ Omega := (thickening_subset_cthickening (δ / 2) S).trans
    ((cthickening_mono (half_le_self hδ.le) S).trans hδO)
  have hMaps : ∀ {h : ℝ}, |h| ≤ δ / 2 → MapsTo (· + h • e_i) V Omega := by
    intro h hh x hxV
    obtain ⟨y, hyS, hxy⟩ := Metric.mem_thickening_iff.1 hxV
    refine hδO (thickening_subset_cthickening δ S (Metric.mem_thickening_iff.2 ⟨y, hyS, ?_⟩))
    refine (dist_triangle _ x y).trans_lt ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]; linarith
  let M : ℝ := ‖TauCeti.W1p.gradient U‖
  have hgrad_inner : eLpNorm (fun x ↦ ⟪e_i, TauCeti.W1p.gradient U x⟫_ℝ) p
      (volume.restrict (Omega : Set E)) ≤
      eLpNorm (TauCeti.W1p.gradient U : E → E) p (volume.restrict (Omega : Set E)) :=
    eLpNorm_mono_ae ((innerSL ℝ e_i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient U))) (Eventually.of_forall fun x ↦ by
        rw [real_inner_comm, hinner_ei, Real.norm_eq_abs]
        exact PiLp.norm_apply_le (TauCeti.W1p.gradient U x) i)
  have hle_M (F : Lp ℝ p (volume.restrict (V : Set E)))
      (hF : eLpNorm (F : E → ℝ) p (volume.restrict (V : Set E)) ≤
        eLpNorm (TauCeti.W1p.gradient U : E → E) p (volume.restrict (Omega : Set E))) :
      ‖F‖ ≤ M := by
    change (eLpNorm (F : E → ℝ) p (volume.restrict (V : Set E))).toReal ≤ ‖TauCeti.W1p.gradient U‖
    rw [Lp.norm_def (TauCeti.W1p.gradient U)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hF
  let G_Lp : Lp ℝ p (volume.restrict (V : Set E)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).compLp
      (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hVO U))
  have hG_ae : (G_Lp : E → ℝ) =ᵐ[volume.restrict (V : Set E)]
      fun x ↦ TauCeti.W1p.gradient U x i := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).coeFn_compLp
      (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hVO U)),
      TauCeti.W1p.gradient_restrictL_ae hVO U] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hG_norm : ‖G_Lp‖ ≤ M := hle_M G_Lp ((eLpNorm_congr_ae hG_ae).trans_le
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hVO le_rfl)).trans (by
      rw [show (fun x ↦ TauCeti.W1p.gradient U x i) =
        fun x ↦ ⟪e_i, TauCeti.W1p.gradient U x⟫_ℝ from funext fun x ↦ by rw [real_inner_comm,
          hinner_ei]]
      exact hgrad_inner)))
  let g_V : Lp ℝ q (volume.restrict (V : Set E)) :=
    TauCeti.extendByZeroLpₗᵢ ℝ volume hS.measurableSet.nullMeasurableSet hSV g
  let μ_V : Measure V := volume.comap (Subtype.val : V → E)
  have hμ_reg : μ_V.Regular := Measure.Regular.comap' volume V.isOpen.isOpenEmbedding_subtypeVal
  let e : Lp ℝ q (volume.restrict (V : Set E)) ≃ₗᵢ[ℝ] Lp ℝ q μ_V :=
    Lp.comapSubtypeEquivₗᵢ ℝ volume V.isOpen.measurableSet
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := (ε / 3) / (M + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨φ, hφ_dist⟩ := Metric.denseRange_iff.1
    (TestFunction.denseRange_toLp hq_top : DenseRange (TestFunction.toLp q μ_V : 𝓓(V, ℝ) →L[ℝ] _))
    (e g_V) η hη
  let φ_Lp : Lp ℝ q (volume.restrict (V : Set E)) :=
    TestFunction.ambientToLp q (volume.restrict (V : Set E)) φ
  have herr_norm : ‖g_V - φ_Lp‖ < η := by
    rw [← e.norm_map, map_sub, comapSubtypeEquiv_ambientToLp, ← dist_eq_norm]; exact hφ_dist
  let φ_Omega : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVO⟩
  have hv_loc : LocallyIntegrableOn (TauCeti.W1p.value U) Omega volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (TauCeti.W1p.value U)).locallyIntegrable Fact.out)
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (V : Set E)) p q
  have hlim_phi_V : Tendsto (fun h : ℝ ↦
      ∫ x, h⁻¹ * (TauCeti.W1p.value U (x + h • e_i) - TauCeti.W1p.value U x) * φ x)
      (𝓝[≠] 0) (𝓝 (B G_Lp φ_Lp)) := by
    rw [lpPairing_mul_ambientToLp hpq G_Lp hG_ae φ]
    have hweak := ((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn
      e_i).integral_lineDeriv_smul_eq_neg_integral_smul φ_Omega
    have hneg : -∫ x, lineDeriv ℝ (φ_Omega : E → ℝ) x e_i * TauCeti.W1p.value U x =
        ∫ x, TauCeti.W1p.gradient U x i * φ x := by
      simp only [smul_eq_mul] at hweak; rw [hweak, neg_neg]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [innerSL_apply_apply, hinner_ei, mul_comm]; rfl)
    have hlim := TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul
      hv_loc φ_Omega e_i
    rwa [hneg] at hlim
  filter_upwards [nhdsWithin_le_nhds
      (TauCeti.W1p.eventually_eLpNorm_inv_mul_value_comp_add_smul_sub_le hp_top U e_i
        hS.cthickening ((cthickening_mono (half_le_self hδ.le) S).trans hδO)),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)),
    (Metric.tendsto_nhds.1 hlim_phi_V) (ε / 3) (by positivity)] with h hbd hh hphi
  have hh' : |h| ≤ δ / 2 := by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh
  let D_h : Lp ℝ p (volume.restrict (V : Set E)) :=
    TauCeti.W1p.value (TauCeti.W1p.differenceQuotient hVO e_i h (hMaps hh') U)
  have hD_ae : (D_h : E → ℝ) =ᵐ[volume.restrict (V : Set E)]
      fun x ↦ h⁻¹ * (TauCeti.W1p.value U (x + h • e_i) - TauCeti.W1p.value U x) :=
    TauCeti.W1p.value_differenceQuotient_ae hVO e_i h (hMaps hh') U
  have hD_norm : ‖D_h‖ ≤ M := hle_M D_h ((eLpNorm_congr_ae hD_ae).trans_le
    ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (thickening_subset_cthickening (δ / 2) S) le_rfl)).trans (hbd.trans hgrad_inner)))
  have hint_S {F : Lp ℝ p (volume.restrict (V : Set E))} {F₀ : E → ℝ}
      (hF : (F : E → ℝ) =ᵐ[volume.restrict S] F₀) : ∫ x in S, F₀ x * g x = B F g_V :=
    (lpPairing_mul_extendByZero hpq hS.measurableSet hSV F g).symm ▸
      integral_congr_ae (hF.mono fun x hx ↦ by dsimp only; rw [hx])
  have hLHS := hint_S ((hD_ae.filter_mono (ae_mono (Measure.restrict_mono hSV le_rfl))).trans
    (finDiff_ae_eq_value_on_compact U hUval i hS hδO (hh'.trans (half_le_self hδ.le))).symm)
  have hRHS := hint_S (hG_ae.filter_mono (ae_mono (Measure.restrict_mono hSV le_rfl)))
  have herr_pair (F : Lp ℝ p (volume.restrict (V : Set E))) (hF : ‖F‖ ≤ M) :
      |B F (g_V - φ_Lp)| < ε / 3 :=
    (abs_lpPairing_mul_le hpq F _).trans_lt ((mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left herr_norm (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))))
  rw [Real.dist_eq, hLHS, hRHS, show B D_h g_V - B G_Lp g_V =
    (B D_h φ_Lp - B G_Lp φ_Lp) + B D_h (g_V - φ_Lp) - B G_Lp (g_V - φ_Lp) from by
      simp only [map_sub]; ring]
  have hphi' : |B D_h φ_Lp - B G_Lp φ_Lp| < ε / 3 := by
    simpa only [Real.dist_eq, ← lpPairing_mul_ambientToLp hpq D_h hD_ae φ] using hphi
  linarith [abs_sub ((B D_h φ_Lp - B G_Lp φ_Lp) + B D_h (g_V - φ_Lp)) (B G_Lp (g_V - φ_Lp)),
    abs_add_le (B D_h φ_Lp - B G_Lp φ_Lp) (B D_h (g_V - φ_Lp)),
    herr_pair D_h hD_norm, herr_pair G_Lp hG_norm]

/-- $W^{1,p}$ sufficiency on open domains $\Omega \subseteq \mathbb{R}^3$ for $1 < p < \infty$
(`lemma:fin_diff`, item 5, `JMFM_resubmission.tex:1769–1776`): frequent uniform $L^p$-bounds on all
three coordinate difference quotients yield $U \in W^{1,p}(\Omega)$ with
$\|\partial_i U\|_{L^p(\Omega)} \le K_i$ and local weak $L^p$ convergence
$h^{-1} \Delta_h^i u \rightharpoonup \partial_i U$ as $h \to 0$. -/
theorem w1p_of_frequently_eLpNorm_finDiff_le_with_weak_tendsto
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (K : Fin 3 → ℝ) (hK0 : ∀ i : Fin 3, 0 ≤ K i)
    (hbound : ∀ i : Fin 3, ∀ S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3))), IsCompact S →
      ∃ᶠ h in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x ↦ h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) p
          (volume.restrict S) ≤ ENNReal.ofReal (K i)) :
    ∃ U : TauCeti.W1p volume Omega p,
      TauCeti.W1p.value U =ᵐ[volume.restrict Omega] u ∧
      (∀ i : Fin 3, eLpNorm (fun x ↦ TauCeti.W1p.gradient U x i) p (volume.restrict Omega) ≤
        ENNReal.ofReal (K i)) ∧
      (∀ (i : Fin 3) (S : Set (EuclideanSpace ℝ (Fin 3))),
        S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3))) → IsCompact S →
        ∀ g : Lp ℝ p.conjExponent (volume.restrict S),
          Tendsto (fun h : ℝ ↦
              ∫ x in S, (h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) * g x)
            (𝓝[≠] 0)
            (𝓝 (∫ x in S, TauCeti.W1p.gradient U x i * g x))) := by
  obtain ⟨U, hUval, hUgrad⟩ := w1p_of_frequently_eLpNorm_finDiff_le hp1 hp_top hu K hK0 hbound
  exact ⟨U, hUval, hUgrad, fun i S hSO hS g ↦
    w1p_finDiff_tendsto_weak_lp hp1 hp_top U hUval i hSO hS g⟩

end Papers.arxiv_2301_07611
