module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import PaperLib.Analysis.InvariantSubspace.Universal
public import Papers.arxiv_2309_03427.PolydiscToeplitz

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.IsolatedSingularity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Polydisc Hardy-Toeplitz Universality and Rudin's Non-Beurling Subspace

This module develops under standard Lean axioms the Ferreira-Noor Caradus universality
characterization for adjoint analytic Toeplitz operators on $H^2(\mathbb{D}^n)$ ($n > 1$),
universality of the backward coordinate shifts $T_{z_i}^*$, the bidisk range-invariance
equivalence, and Rudin's non-Beurling invariant subspace $[z - w]$ from Sections 1 and 2 of
J. M. R. do Carmo and M. S. Ferreira, *On the invariant subspace problem via universal Toeplitz
operators on the Hardy space $H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`). It also publicly
re-exports `PolydiscHardySpace` and `PolydiscToeplitz` so downstream modules importing
`PolydiscHardyToeplitz` receive the complete polydisc Hardy-Toeplitz API.

## Main declarations

- `Papers.«arxiv-2309.03427».surjective_adjoint_polydiscToeplitz_iff_isUnit`,
  `Papers.«arxiv-2309.03427».isClosed_range_and_ne_bot_polydiscToeplitz_iff_isUnit`
- `Papers.«arxiv-2309.03427».inCaradusClass_adjoint_polydiscToeplitz_iff`,
  `Papers.«arxiv-2309.03427».inCaradusClass_adjoint_coordToeplitz`,
  `Papers.«arxiv-2309.03427».isUniversal_adjoint_coordToeplitz`
-
  `Papers.«arxiv-2309.03427».
    inCaradusClass_adjoint_bidiskToeplitz_iff_isProperNonzeroClosedInvariant_range`
- `Papers.«arxiv-2309.03427».bidiskPolyToHardy`, `Papers.«arxiv-2309.03427».rudinDiagSubspace`,
  `Papers.«arxiv-2309.03427».rudinDiagSubspace_ne_range_polydiscToeplitz_of_isInner`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.03427`):
- Section 1 (Theorem 4, lines 78-85): `inCaradusClass_adjoint_polydiscToeplitz_iff`,
  `inCaradusClass_adjoint_coordToeplitz`, `isUniversal_adjoint_coordToeplitz`.
- Section 2.2 (Proposition 5, lines 150-174): `rudinDiagSubspace`,
  `rudinDiagSubspace_ne_range_polydiscToeplitz_of_isInner`,
  `inCaradusClass_adjoint_bidiskToeplitz_iff_isProperNonzeroClosedInvariant_range`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Submodule
  TopologicalSpace Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2309_03427

open scoped Papers.arxiv_2309_03427

/-! ### Section 4: Ferreira-Noor Caradus Universality Criterion on $H^2(\mathbb{D}^n)$ ($n > 1$) -/

private lemma isUnit_boundaryLp_iff_boundedBelow {n : ℕ} (φ : PolydiscHInfty n) :
    IsUnit φ.boundaryLp ↔ ∃ c > 0, ∀ f : PolydiscHardySpace n,
      c * ‖f‖ ≤ ‖polydiscToeplitz n φ.boundaryLp f‖ := by
  constructor
  · rintro ⟨u, hu⟩
    have hinv_ne : ‖(u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val‖ ≠ 0 := fun h0 ↦ by
      have h1 : (1 : Lp ℂ ∞ (torusHaar n)) = 0 := by
        calc
          (1 : Lp ℂ ∞ (torusHaar n)) = (u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val * u.val := u.inv_mul.symm
          _ = 0 * u.val := by rw [norm_eq_zero.mp h0]
          _ = 0 := zero_mul _
      have hnorm1 : ‖(1 : Lp ℂ ∞ (torusHaar n))‖ = 1 := norm_one
      rw [h1, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    have hpos : 0 < ‖(u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val‖ :=
      lt_of_le_of_ne (norm_nonneg _) hinv_ne.symm
    refine ⟨‖(u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val‖⁻¹, inv_pos.mpr hpos, fun f ↦ ?_⟩
    have hcoe : (f : Lp ℂ 2 (torusHaar n)) =
        Lp.multiplicationOperator (u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val
          (polydiscToeplitz n φ.boundaryLp f : Lp ℂ 2 (torusHaar n)) := by
      rw [coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra
        φ.boundaryLp_mem_polydiscMultiplierAlgebra, ← comp_apply,
        Lp.multiplicationOperator_comp_multiplicationOperator, ← hu, Units.inv_mul,
        show (1 : Lp ℂ ∞ (torusHaar n)) = algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) 1 from
          (map_one _).symm, Lp.multiplicationOperator_algebraMap, one_smul, id_apply]
    have hle : ‖f‖ ≤ ‖(u⁻¹ : (Lp ℂ ∞ (torusHaar n))ˣ).val‖ *
        ‖polydiscToeplitz n φ.boundaryLp f‖ := by
      rw [← Submodule.norm_coe f, ← Submodule.norm_coe (polydiscToeplitz n φ.boundaryLp f), hcoe]
      exact Lp.norm_multiplicationOperator_apply_le _ _
    exact (inv_mul_le_iff₀ hpos).mpr hle
  · rintro ⟨c, hc, hbd⟩
    have hspan_bd : ∀ g ∈ Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))),
        c * ‖g‖ ≤ ‖Lp.multiplicationOperator φ.boundaryLp g‖ := by
      intro g hg
      obtain ⟨N, hN⟩ := (eventually_mFourierLp_smul_mem_polydiscHardySubmodule hg).exists
      set eN : Lp ℂ ∞ (torusHaar n) := mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ))
      have hu := ae_norm_mFourierLp_eq_one ∞ (fun _ : Fin n ↦ (N : ℤ))
      have hcomm := congrArg (· g) (Lp.commute_multiplicationOperator (E := ℂ) eN φ.boundaryLp).eq
      simp only [mul_apply_eq_comp, Lp.multiplicationOperator_apply] at hcomm
      have h1 : ‖(⟨eN • g, hN⟩ : PolydiscHardySpace n)‖ = ‖g‖ := by
        rw [← Submodule.norm_coe, Submodule.coe_mk, ← Lp.multiplicationOperator_apply,
          Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu]
      have h2 : ‖polydiscToeplitz n φ.boundaryLp ⟨eN • g, hN⟩‖ =
          ‖Lp.multiplicationOperator φ.boundaryLp g‖ := by
        rw [← Submodule.norm_coe, coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra
          φ.boundaryLp_mem_polydiscMultiplierAlgebra, Submodule.coe_mk,
          Lp.multiplicationOperator_apply, ← hcomm, ← Lp.multiplicationOperator_apply,
          Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu,
          Lp.multiplicationOperator_apply]
      simpa only [h1, h2] using hbd ⟨eN • g, hN⟩
    have hD : Dense (Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))) :
        Set (Lp ℂ 2 (torusHaar n))) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 mFourierBasis.dense_span
    have hall : ∀ g : Lp ℂ 2 (torusHaar n), c * ‖g‖ ≤ ‖Lp.multiplicationOperator φ.boundaryLp g‖ :=
      hD.induction (fun g hg ↦ hspan_bd g hg) (isClosed_le (by fun_prop) (by fun_prop))
    have hae_ge : ∀ᵐ θ ∂torusHaar n, c / 2 ≤ ‖φ.boundaryLp θ‖ := by
      let s : Set (UnitAddTorus (Fin n)) := {θ | ‖φ.boundaryLp θ‖ < c / 2}
      have hs : MeasurableSet s :=
        measurableSet_lt (Lp.stronglyMeasurable φ.boundaryLp).norm.measurable measurable_const
      have hμs : torusHaar n s = 0 := by
        by_contra hne
        have hpos : 0 < (torusHaar n).real s :=
          ENNReal.toReal_pos hne (measure_ne_top (torusHaar n) s)
        let ind : Lp ℂ 2 (torusHaar n) :=
          indicatorConstLp 2 hs (measure_ne_top (torusHaar n) s) (1 : ℂ)
        have hind_pos : 0 < ‖ind‖ := by
          simp only [ind, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
          positivity
        have hup : ‖Lp.multiplicationOperator φ.boundaryLp ind‖ ≤ (c / 2) * ‖ind‖ := by
          have hsm : ‖(((c / 2 : ℝ) : ℂ) • ind : Lp ℂ 2 (torusHaar n))‖ = (c / 2) * ‖ind‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [← hsm]
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [Lp.multiplicationOperator_ae φ.boundaryLp ind,
            Lp.coeFn_smul ((c / 2 : ℝ) : ℂ) ind,
            indicatorConstLp_coeFn (p := 2) (hs := hs)
              (hμs := measure_ne_top (torusHaar n) s) (c := (1 : ℂ))] with θ h1 hsθ h2
          rw [h1, hsθ, Pi.smul_apply, h2, norm_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ c / 2)]
          by_cases hθ : θ ∈ s
          · exact mul_le_mul_of_nonneg_right (le_of_lt hθ) (norm_nonneg _)
          · simp [Set.indicator_of_notMem hθ]
        have hlo := hall ind
        nlinarith
      exact (measure_eq_zero_iff_ae_notMem.mp hμs).mono fun _ h ↦ not_lt.mp h
    have hmem : MemLp (fun θ ↦ (φ.boundaryLp θ)⁻¹) ∞ (torusHaar n) :=
      memLp_top_of_bound
        (aestronglyMeasurable_iff_aemeasurable.mpr
          (Lp.aestronglyMeasurable φ.boundaryLp).aemeasurable.inv)
        (c / 2)⁻¹
        (hae_ge.mono fun θ hθ ↦ by rw [norm_inv]; exact inv_anti₀ (by positivity) hθ)
    let b : Lp ℂ ∞ (torusHaar n) := hmem.toLp _
    have hmul : φ.boundaryLp * b = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul φ.boundaryLp b, hmem.coeFn_toLp,
        Lp.coeFn_one (E := ℂ) (μ := torusHaar n), hae_ge] with θ h1 h2 h3 hge
      have hnz : φ.boundaryLp θ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
      rw [h1, Pi.mul_apply, h2, h3, Pi.one_apply, mul_inv_cancel₀ hnz]
    exact ⟨⟨φ.boundaryLp, b, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

/-- `T_φ†` is surjective iff `φ.boundaryLp` is invertible in $L^\infty(\mathbb{T}^n)$. -/
theorem surjective_adjoint_polydiscToeplitz_iff_isUnit {n : ℕ} (φ : PolydiscHInfty n) :
    Function.Surjective ((polydiscToeplitz n φ.boundaryLp)†) ↔ IsUnit φ.boundaryLp := by
  let T := polydiscToeplitz n φ.boundaryLp
  rw [isUnit_boundaryLp_iff_boundedBelow]
  constructor
  · intro hsurj
    have hT_closed : IsClosed (LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ]
        PolydiscHardySpace n) : Set (PolydiscHardySpace n)) := by
      rw [← T.isClosed_range_adjoint_iff, LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ
    have hT_ker : LinearMap.ker (T : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊥ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.ker _),
        ← T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT_closed,
        LinearMap.range_eq_top.mpr hsurj, Submodule.top_orthogonal_eq_bot]
    have : CompleteSpace (LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n)) :=
      hT_closed.completeSpace_coe
    let e := ContinuousLinearEquiv.ofBijective T.rangeRestrict
      (LinearMap.ker_eq_bot.mpr fun x y hxy ↦
        (LinearMap.ker_eq_bot.mp hT_ker) (congrArg Subtype.val hxy))
      (LinearMap.range_eq_top.mpr Set.rangeFactorization_surjective)
    have hinv_ne : ‖e.symm.toContinuousLinearMap‖ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun S ↦ S (e (polydiscHardyBasis n 0))) (norm_eq_zero.mp h0)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        zero_apply] at h1
      have hn1 := (polydiscHardyBasis n).orthonormal.1 0
      rw [h1, norm_zero] at hn1; exact zero_ne_one hn1
    have hpos : 0 < ‖e.symm.toContinuousLinearMap‖ :=
      lt_of_le_of_ne (norm_nonneg _) hinv_ne.symm
    refine ⟨‖e.symm.toContinuousLinearMap‖⁻¹, inv_pos.mpr hpos, fun f ↦ ?_⟩
    refine (inv_mul_le_iff₀ hpos).mpr ?_
    have hf : f = e.symm.toContinuousLinearMap (e f) := (e.symm_apply_apply f).symm
    have hle := e.symm.toContinuousLinearMap.le_opNorm (e f)
    rwa [← hf] at hle
  · rintro ⟨c, hc, hbd⟩
    have hT_ker : LinearMap.ker (T : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun x y hxy ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
        le_antisymm (by
          have h := hbd (x - y)
          have hxy' : polydiscToeplitz n φ.boundaryLp x = polydiscToeplitz n φ.boundaryLp y := hxy
          rw [map_sub, hxy', sub_self, norm_zero] at h
          nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
    have hT_closed : IsClosed (LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ]
        PolydiscHardySpace n) : Set (PolydiscHardySpace n)) :=
      (AddMonoidHomClass.antilipschitz_of_bound T (K := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩) fun x ↦ by
        change ‖x‖ ≤ c⁻¹ * ‖T x‖; exact (le_inv_mul_iff₀ hc).mpr (hbd x)).isClosed_range
        T.uniformContinuous
    have htop : LinearMap.range (T† : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊤ := by
      rw [T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT_closed, hT_ker,
        Submodule.bot_orthogonal_eq_top]
    exact LinearMap.range_eq_top.mp htop

/-- For `φ : PolydiscHInfty n`, `range T_φ` is closed and nonzero iff `φ.boundaryLp` is a unit in
$L^\infty(\mathbb{T}^n)$. -/
theorem isClosed_range_and_ne_bot_polydiscToeplitz_iff_isUnit {n : ℕ} (φ : PolydiscHInfty n) :
    (IsClosed (LinearMap.range (polydiscToeplitz n φ.boundaryLp :
        PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) : Set (PolydiscHardySpace n)) ∧
      LinearMap.range (polydiscToeplitz n φ.boundaryLp :
        PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) ≠ ⊥) ↔ IsUnit φ.boundaryLp := by
  let T := polydiscToeplitz n φ.boundaryLp
  constructor
  · rintro ⟨hclosed, hne⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hne <| by
      rw [eq_bot_iff]; rintro _ ⟨f, rfl⟩; simp [h0]
    have hT_inj : Function.Injective T := fun f g hfg ↦ by
      have hdiff : ∀ z ∈ unitPolydisc n, φ z * (f - g).diskFunction z = 0 := fun z hz ↦ by
        have h := congrArg (fun u : PolydiscHardySpace n ↦ u.diskFunction z)
          (sub_eq_zero.mpr hfg)
        rwa [← map_sub, PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_apply φ _ hz,
          PolydiscHardySpace.diskFunction_zero] at h
      obtain ⟨z₀, hz₀, hφz₀⟩ : ∃ z₀ ∈ unitPolydisc n, φ z₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ_ne (PolydiscHInfty.ext hall)
      have hopen : IsOpen {z ∈ unitPolydisc n | φ z ≠ 0} := by
        have hEq : {z ∈ unitPolydisc n | φ z ≠ 0} = unitPolydisc n ∩ φ ⁻¹' {0}ᶜ := by ext z; simp
        rw [hEq]
        exact φ.differentiableOn.continuousOn.isOpen_inter_preimage (isOpen_unitPolydisc n)
          isClosed_singleton.isOpen_compl
      have hev : (f - g).diskFunction =ᶠ[𝓝 z₀] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hz₀, hφz₀⟩] with z hz
        exact (mul_eq_zero.mp (hdiff z hz.1)).resolve_left hz.2
      have hconv : Convex ℝ (unitPolydisc n) := fun x hx y hy a b ha hb hab ↦
        mem_unitPolydisc_iff.mpr fun i ↦ by
          calc
            ‖(a • x + b • y) i‖ ≤ a * ‖x i‖ + b * ‖y i‖ := by
              simpa [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
                norm_add_le (a • x i) (b • y i)
            _ < a * 1 + b * 1 := by
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · have hb_pos : 0 < b := by linarith
                simpa using mul_lt_mul_of_pos_left (mem_unitPolydisc_iff.mp hy i) hb_pos
              · exact add_lt_add_of_lt_of_le
                  (mul_lt_mul_of_pos_left (mem_unitPolydisc_iff.mp hx i) ha_pos)
                  (mul_le_mul_of_nonneg_left (mem_unitPolydisc_iff.mp hy i).le hb)
            _ = 1 := by linarith
      have hzero_all :=
        (f - g).analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          hconv.isPreconnected hz₀ hev
      exact sub_eq_zero.mp (PolydiscHardySpace.ext_diskFunction fun z hz ↦ by
        rw [PolydiscHardySpace.diskFunction_zero]; exact hzero_all hz)
    have htop : LinearMap.range (T† : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊤ := by
      rw [T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hclosed,
        LinearMap.ker_eq_bot.mpr hT_inj, Submodule.bot_orthogonal_eq_top]
    exact (surjective_adjoint_polydiscToeplitz_iff_isUnit φ).mp (LinearMap.range_eq_top.mp htop)
  · intro hunit
    refine ⟨?_, ?_⟩
    · rw [← T.isClosed_range_adjoint_iff,
        LinearMap.range_eq_top.mpr ((surjective_adjoint_polydiscToeplitz_iff_isUnit φ).mpr hunit)]
      exact isClosed_univ
    · intro hbot
      obtain ⟨c, hc, hbd⟩ := (isUnit_boundaryLp_iff_boundedBelow φ).mp hunit
      have h0 := hbd (polydiscHardyBasis n 0)
      have hmem : T (polydiscHardyBasis n 0) ∈
          LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) :=
        ⟨polydiscHardyBasis n 0, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      rw [hmem, norm_zero, (polydiscHardyBasis n).orthonormal.1 0, mul_one] at h0
      linarith

private lemma isUnit_polydiscHInfty_iff_forall_ge {n : ℕ} (φ : PolydiscHInfty n) :
    IsUnit φ ↔ ∃ δ > 0, ∀ z ∈ unitPolydisc n, δ ≤ ‖φ z‖ := by
  constructor
  · rintro ⟨u, hu⟩
    have hne : ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val‖ ≠ 0 := fun h0 ↦ by
      have h0' : (u⁻¹ : (PolydiscHInfty n)ˣ).val 0 = 0 :=
        norm_eq_zero.mp (le_antisymm
          (((u⁻¹ : (PolydiscHInfty n)ˣ).val.norm_apply_le (zero_mem_unitPolydisc n)).trans_eq h0)
          (norm_nonneg _))
      have h1 : (1 : PolydiscHInfty n) 0 = 0 := by
        rw [← DFunLike.congr_fun u.inv_mul 0, PolydiscHInfty.mul_apply, h0', zero_mul]
      rw [PolydiscHInfty.one_apply_of_mem (zero_mem_unitPolydisc n)] at h1
      exact one_ne_zero h1
    have hpos : 0 < ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val‖ :=
      lt_of_le_of_ne (PolydiscHInfty.norm_nonneg _) hne.symm
    refine ⟨‖(u⁻¹ : (PolydiscHInfty n)ˣ).val‖⁻¹, inv_pos.mpr hpos, fun z hz ↦ ?_⟩
    have h1 : (u⁻¹ : (PolydiscHInfty n)ˣ).val z * φ z = 1 := by
      have := DFunLike.congr_fun u.inv_mul z
      rwa [hu, PolydiscHInfty.mul_apply, PolydiscHInfty.one_apply_of_mem hz] at this
    have hle : 1 ≤ ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val‖ * ‖φ z‖ := by
      calc
        (1 : ℝ) = ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val z * φ z‖ := by rw [h1, norm_one]
        _ = ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val z‖ * ‖φ z‖ := norm_mul _ _
        _ ≤ ‖(u⁻¹ : (PolydiscHInfty n)ˣ).val‖ * ‖φ z‖ :=
          mul_le_mul_of_nonneg_right ((u⁻¹ : (PolydiscHInfty n)ˣ).val.norm_apply_le hz)
            (norm_nonneg _)
    exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
  · rintro ⟨δ, hδ, hge⟩
    have hne (z : Fin n → ℂ) (hz : z ∈ unitPolydisc n) : φ z ≠ 0 := fun h0 ↦ by
      have := hge z hz; rw [h0, norm_zero] at this; linarith
    let ψ : PolydiscHInfty n :=
      ⟨fun z ↦ if z ∈ unitPolydisc n then (φ z)⁻¹ else 0,
       (φ.differentiableOn.inv hne).congr fun _ hz ↦ ite_eq_left hz,
       ⟨δ⁻¹, fun z hz ↦ by rw [ite_eq_left hz, norm_inv]; exact inv_anti₀ hδ (hge z hz)⟩,
       fun _ hz ↦ ite_eq_right hz⟩
    have hmul : φ * ψ = 1 := PolydiscHInfty.ext fun z hz ↦ by
      rw [PolydiscHInfty.mul_apply, PolydiscHInfty.one_apply_of_mem hz]
      change φ z * (if z ∈ unitPolydisc n then (φ z)⁻¹ else 0) = 1
      rw [ite_eq_left hz, mul_inv_cancel₀ (hne z hz)]
    exact ⟨⟨φ, ψ, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

private lemma isUnit_polydiscHInfty_iff_bijective_polydiscToeplitz {n : ℕ} (φ : PolydiscHInfty n) :
    IsUnit φ ↔ Function.Bijective (polydiscToeplitz n φ.boundaryLp) := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul1 : (polydiscToeplitz n (u⁻¹ : (PolydiscHInfty n)ˣ).val.boundaryLp).comp
        (polydiscToeplitz n φ.boundaryLp) = ContinuousLinearMap.id ℂ (PolydiscHardySpace n) := by
      rw [← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
        φ.boundaryLp_mem_polydiscMultiplierAlgebra, ← PolydiscHInfty.boundaryLp_mul, ← hu,
        u.inv_mul, PolydiscHInfty.boundaryLp_one,
        show (1 : Lp ℂ ∞ (torusHaar n)) = algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) 1 from
          (map_one _).symm, polydiscToeplitz_algebraMap, one_smul]
    have hmul2 : (polydiscToeplitz n φ.boundaryLp).comp
        (polydiscToeplitz n (u⁻¹ : (PolydiscHInfty n)ˣ).val.boundaryLp) =
        ContinuousLinearMap.id ℂ (PolydiscHardySpace n) := by
      rw [← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
        (u⁻¹ : (PolydiscHInfty n)ˣ).val.boundaryLp_mem_polydiscMultiplierAlgebra,
        ← PolydiscHInfty.boundaryLp_mul, ← hu, u.mul_inv, PolydiscHInfty.boundaryLp_one,
        show (1 : Lp ℂ ∞ (torusHaar n)) = algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) 1 from
          (map_one _).symm, polydiscToeplitz_algebraMap, one_smul]
    exact ⟨fun x y hxy ↦ by
      have := congrArg (polydiscToeplitz n (u⁻¹ : (PolydiscHInfty n)ˣ).val.boundaryLp) hxy
      simpa [← comp_apply, hmul1] using this,
      fun y ↦ ⟨polydiscToeplitz n (u⁻¹ : (PolydiscHInfty n)ˣ).val.boundaryLp y, by
        simp [← comp_apply, hmul2]⟩⟩
  · intro hbij
    let e : PolydiscHardySpace n ≃L[ℂ] PolydiscHardySpace n :=
      ContinuousLinearEquiv.ofBijective (polydiscToeplitz n φ.boundaryLp)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hnorm_pos : 0 < ‖e.symm.toContinuousLinearMap‖ := by
      by_contra hle; push Not at hle
      have h0 : e.symm.toContinuousLinearMap = 0 :=
        norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have h1 := congrArg (fun S ↦ S (e (polydiscHardyBasis n 0))) h0
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        zero_apply] at h1
      have hn1 := (polydiscHardyBasis n).orthonormal.1 0
      rw [h1, norm_zero] at hn1; exact zero_ne_one hn1
    refine (isUnit_polydiscHInfty_iff_forall_ge φ).mpr
      ⟨‖e.symm.toContinuousLinearMap‖⁻¹, inv_pos.mpr hnorm_pos, fun z hz ↦ ?_⟩
    have hker := adjoint_polydiscToeplitz_polydiscReproducingKernel
      φ.boundaryLp_mem_polydiscMultiplierAlgebra ⟨z, hz⟩
    rw [PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_zero] at hker
    have h1 : ((e.symm.toContinuousLinearMap)†)
        (((polydiscToeplitz n φ.boundaryLp)†) (polydiscReproducingKernel ⟨z, hz⟩)) =
        polydiscReproducingKernel ⟨z, hz⟩ := by
      have hcomp : (polydiscToeplitz n φ.boundaryLp).comp e.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ (PolydiscHardySpace n) :=
        ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
      have hadj := congrArg ContinuousLinearMap.adjoint hcomp
      rw [adjoint_comp, adjoint_id] at hadj
      exact DFunLike.congr_fun hadj (polydiscReproducingKernel ⟨z, hz⟩)
    have hle_k : ‖polydiscReproducingKernel ⟨z, hz⟩‖ ≤
        ‖e.symm.toContinuousLinearMap‖ * ‖φ z‖ * ‖polydiscReproducingKernel ⟨z, hz⟩‖ := by
      calc
        ‖polydiscReproducingKernel ⟨z, hz⟩‖
            = ‖((e.symm.toContinuousLinearMap)†)
                (((polydiscToeplitz n φ.boundaryLp)†) (polydiscReproducingKernel ⟨z, hz⟩))‖ := by
              rw [h1]
        _ ≤ ‖(e.symm.toContinuousLinearMap)†‖ *
              ‖((polydiscToeplitz n φ.boundaryLp)†) (polydiscReproducingKernel ⟨z, hz⟩)‖ :=
            le_opNorm _ _
        _ = ‖e.symm.toContinuousLinearMap‖ *
              (‖φ z‖ * ‖polydiscReproducingKernel ⟨z, hz⟩‖) := by
            rw [LinearIsometryEquiv.norm_map, hker, norm_smul, RCLike.norm_conj]
        _ = ‖e.symm.toContinuousLinearMap‖ * ‖φ z‖ * ‖polydiscReproducingKernel ⟨z, hz⟩‖ := by ring
    have h1le : 1 ≤ ‖e.symm.toContinuousLinearMap‖ * ‖φ z‖ :=
      le_of_mul_le_mul_right (by simpa using hle_k)
        (norm_pos_iff.mpr (polydiscReproducingKernel_ne_zero ⟨z, hz⟩))
    exact (inv_le_iff_one_le_mul₀ hnorm_pos).mpr (by linarith)

private lemma exists_zero_of_finiteDimensional_ker_and_not_isUnit {n : ℕ} {φ : PolydiscHInfty n}
    (hunit : IsUnit φ.boundaryLp) (hnonunit : ¬ IsUnit φ)
    (hfin : FiniteDimensional ℂ
      (LinearMap.ker ((polydiscToeplitz n φ.boundaryLp)† :
        PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n))) :
    ∃ w ∈ unitPolydisc n, φ w = 0 := by
  let T := polydiscToeplitz n φ.boundaryLp
  let K := LinearMap.ker (T† : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n)
  have hclosed_ne := (isClosed_range_and_ne_bot_polydiscToeplitz_iff_isUnit φ).mpr hunit
  have hT_inj : Function.Injective T := fun x y hxy ↦ by
    obtain ⟨c, hc, hbd⟩ := (isUnit_boundaryLp_iff_boundedBelow φ).mp hunit
    have h0 := hbd (x - y); rw [map_sub, hxy, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x - y)])
      (norm_nonneg _)))
  have hR_ne_top : LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) ≠ ⊤ :=
    fun htop ↦ hnonunit ((isUnit_polydiscHInfty_iff_bijective_polydiscToeplitz φ).mpr
      ⟨hT_inj, LinearMap.range_eq_top.mp htop⟩)
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
    have hbot' : LinearMap.ker (T† : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊥ := hbot
    have htop : (LinearMap.range (T : PolydiscHardySpace n →ₗ[ℂ]
        PolydiscHardySpace n)).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, T.orthogonal_range, hbot',
        Submodule.bot_orthogonal_eq_top]
    rw [hclosed_ne.1.submodule_topologicalClosure_eq] at htop
    exact hR_ne_top htop
  have hS_pres (i : Fin n) {x : PolydiscHardySpace n} (hx : x ∈ K) :
      ((polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp)†) x ∈ K := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hT_comm : (polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp).comp T =
        T.comp (polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp) := by
      rw [← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
        φ.boundaryLp_mem_polydiscMultiplierAlgebra, mul_comm,
        polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
          (PolydiscHInfty.coord n i).boundaryLp_mem_polydiscMultiplierAlgebra]
    have hadj := congrArg ContinuousLinearMap.adjoint hT_comm
    rw [adjoint_comp, adjoint_comp] at hadj
    have hcx := DFunLike.congr_fun hadj x
    rw [comp_apply, comp_apply] at hcx
    rw [hcx, hx, map_zero]
  let S_K (i : Fin n) : Module.End ℂ K :=
    { toFun := fun x ↦ ⟨((polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp)†) x.1,
        hS_pres i x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  have hS_K_comm (i j : Fin n) : Commute (S_K i) (S_K j) :=
    LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      have hcomm : (polydiscToeplitz n (PolydiscHInfty.coord n j).boundaryLp).comp
          (polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp) =
          (polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp).comp
          (polydiscToeplitz n (PolydiscHInfty.coord n j).boundaryLp) := by
        rw [← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
          (PolydiscHInfty.coord n i).boundaryLp_mem_polydiscMultiplierAlgebra, mul_comm,
          polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
            (PolydiscHInfty.coord n j).boundaryLp_mem_polydiscMultiplierAlgebra]
      have hadj := congrArg ContinuousLinearMap.adjoint hcomm
      rw [adjoint_comp, adjoint_comp] at hadj
      exact DFunLike.congr_fun hadj x
  have hcommon : ∀ m : ℕ, m ≤ n →
      ∃ (V : Submodule ℂ K), V ≠ ⊥ ∧ (∀ j : Fin n, ∀ v ∈ V, S_K j v ∈ V) ∧
        ∃ μ : Fin n → ℂ, ∀ i : Fin n, i.1 < m → ∀ v ∈ V, S_K i v = μ i • v := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⊤, fun h ↦ hK_ne_bot (eq_bot_iff.mpr fun x hx ↦ by
          have hmem : (⟨x, hx⟩ : K) ∈ (⊥ : Submodule ℂ K) := h ▸ (trivial : (⟨x, hx⟩ : K) ∈ ⊤)
          exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hmem)),
        fun _ _ _ ↦ trivial, 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨V, hV_ne, hV_inv, μ, hμ⟩ := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin n := ⟨m, hm⟩
      have : Nontrivial V := by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
        exact ⟨⟨⟨v, hv⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
      let f₀ : Module.End ℂ V :=
        { toFun := fun v ↦ ⟨S_K i₀ v.1, hV_inv i₀ v.1 v.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue f₀
      let W : Submodule ℂ K := (f₀.eigenspace c₀).map V.subtype
      have hW_ne : W ≠ ⊥ := fun hbot ↦ hc₀ <| eq_bot_iff.mpr fun v hv ↦ Subtype.ext <|
        (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_map_of_mem hv)
      have hW_inv : ∀ j : Fin n, ∀ v ∈ W, S_K j v ∈ W := by
        rintro j _ ⟨⟨v, hvV⟩, hvE, rfl⟩
        refine ⟨⟨S_K j v, hV_inv j v hvV⟩, ?_, rfl⟩
        have hvE' : S_K i₀ v = c₀ • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hvE)
        refine Module.End.mem_eigenspace_iff.mpr (Subtype.ext ?_)
        change S_K i₀ (S_K j v) = c₀ • S_K j v
        calc
          S_K i₀ (S_K j v) = S_K j (S_K i₀ v) := DFunLike.congr_fun (hS_K_comm i₀ j).eq v
          _ = S_K j (c₀ • v) := by rw [hvE']
          _ = c₀ • S_K j v := map_smul _ c₀ v
      classical
      refine ⟨W, hW_ne, hW_inv, Function.update μ i₀ c₀, fun i hi v hvW ↦ ?_⟩
      rcases Submodule.mem_map.mp hvW with ⟨⟨u, huV⟩, huE, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl m hlt)]
        exact hμ i hlt u huV
      · have hi_eq : i = i₀ := Fin.ext heq
        subst hi_eq; rw [Function.update_self]
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp huE)
  obtain ⟨V, hV_ne, _, μ, hμ⟩ := hcommon n le_rfl
  obtain ⟨⟨v, hvK⟩, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have heig (i : Fin n) :
      ((polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp)†) v = μ i • v :=
    congrArg Subtype.val (hμ i i.2 ⟨v, hvK⟩ hvV)
  have hrepr_step (k : Fin n → ℕ) (i : Fin n) :
      (polydiscHardyBasis n).repr v (k + Pi.single (M := fun _ : Fin n ↦ ℕ) i 1) =
        μ i * (polydiscHardyBasis n).repr v k := by
    classical
    have hstep : k + Pi.single (M := fun _ : Fin n ↦ ℕ) i 1 =
        Pi.single (M := fun _ : Fin n ↦ ℕ) i 1 + k := add_comm _ _
    have hsym : mFourierLp ∞ (fun j ↦ ((Pi.single (M := fun _ : Fin n ↦ ℕ) i 1) j : ℤ)) =
        (PolydiscHInfty.coord n i).boundaryLp := by
      rw [PolydiscHInfty.boundaryLp_coord]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
    rw [HilbertBasis.repr_apply_apply, hstep, ← polydiscToeplitz_mFourierLp_natCast_basis, hsym,
      ← adjoint_inner_right, heig i, inner_smul_right (𝕜 := ℂ) (E := PolydiscHardySpace n),
      ← HilbertBasis.repr_apply_apply]
  have hrepr_all (k : Fin n → ℕ) :
      (polydiscHardyBasis n).repr v k =
        (∏ i : Fin n, μ i ^ k i) * (polydiscHardyBasis n).repr v 0 := by
    classical
    have hind : ∀ s : Finset (Fin n), ∀ k : Fin n → ℕ, (∀ i ∉ s, k i = 0) →
        (polydiscHardyBasis n).repr v k =
          (∏ i ∈ s, μ i ^ k i) * (polydiscHardyBasis n).repr v 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro k hk
        have hk0 : k = 0 := funext fun i ↦ hk i (Finset.notMem_empty i)
        rw [hk0, Finset.prod_empty, one_mul]
      | insert a s has ih =>
        intro k hk
        let k' : Fin n → ℕ := Function.update k a 0
        have hk'_supp : ∀ i ∉ s, k' i = 0 := fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; exact Function.update_self i 0 k
          · dsimp only [k']; rw [Function.update_of_ne hia]
            exact hk i (fun h ↦ hi ((Finset.mem_insert.mp h).resolve_left hia))
        have hstep_m : ∀ m : ℕ,
            (polydiscHardyBasis n).repr v (k' + Pi.single (M := fun _ : Fin n ↦ ℕ) a m) =
              μ a ^ m * (polydiscHardyBasis n).repr v k' := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hadd : k' + Pi.single (M := fun _ : Fin n ↦ ℕ) a (m + 1) =
                (k' + Pi.single (M := fun _ : Fin n ↦ ℕ) a m) +
                  Pi.single (M := fun _ : Fin n ↦ ℕ) a 1 := by
              ext j; by_cases hj : j = a <;> simp [hj, add_assoc]
            rw [hadd, hrepr_step, ihm, pow_succ', mul_assoc]
        have hk_eq : k = k' + Pi.single (M := fun _ : Fin n ↦ ℕ) a (k a) := by
          ext j; by_cases hj : j = a <;> simp [k', hj]
        have hprod_k' : (∏ i ∈ s, μ i ^ k' i) = ∏ i ∈ s, μ i ^ k i :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ has (h ▸ hi)
            rw [show k' i = k i from Function.update_of_ne hia 0 k]
        calc
          (polydiscHardyBasis n).repr v k
              = (polydiscHardyBasis n).repr v (k' + Pi.single (M := fun _ : Fin n ↦ ℕ) a (k a)) :=
                congrArg _ hk_eq
          _ = μ a ^ k a * (polydiscHardyBasis n).repr v k' := hstep_m (k a)
          _ = μ a ^ k a * ((∏ i ∈ s, μ i ^ k' i) * (polydiscHardyBasis n).repr v 0) := by
                rw [ih k' hk'_supp]
          _ = (∏ i ∈ insert a s, μ i ^ k i) * (polydiscHardyBasis n).repr v 0 := by
                rw [hprod_k', Finset.prod_insert has, mul_assoc]
    exact hind Finset.univ k (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  have hv0_ne : (polydiscHardyBasis n).repr v 0 ≠ 0 := fun h0 ↦ hv_ne <|
    (polydiscHardyBasis n).repr.injective <| lp.ext <| funext fun k ↦ by
      rw [hrepr_all k, h0, mul_zero, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hμ_lt (i : Fin n) : ‖μ i‖ < 1 := by
    classical
    by_contra hge; push Not at hge
    have hinj : Function.Injective (fun m : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℕ) i m) :=
      fun a b hab ↦ by simpa [Pi.single_eq_same] using congr_fun hab i
    have hsum : Summable (fun m : ℕ ↦ ‖(polydiscHardyBasis n).repr v
        (Pi.single (M := fun _ : Fin n ↦ ℕ) i m)‖ ^ (2 : ℝ)) := by
      have h0 : Summable (fun k : Fin n → ℕ ↦ ‖(polydiscHardyBasis n).repr v k‖ ^ (2 : ℝ)) := by
        simpa only [ENNReal.toReal_ofNat] using
          (lp.memℓp ((polydiscHardyBasis n).repr v)).summable (by norm_num)
      exact h0.comp_injective hinj
    have htend : Tendsto (fun m : ℕ ↦ ‖(polydiscHardyBasis n).repr v
        (Pi.single (M := fun _ : Fin n ↦ ℕ) i m)‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hge_c : ∀ m : ℕ, ‖(polydiscHardyBasis n).repr v 0‖ ^ (2 : ℝ) ≤
        ‖(polydiscHardyBasis n).repr v (Pi.single (M := fun _ : Fin n ↦ ℕ) i m)‖ ^ (2 : ℝ) := by
      intro m
      rw [hrepr_all (Pi.single (M := fun _ : Fin n ↦ ℕ) i m),
        Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same, norm_mul, norm_pow,
        Real.rpow_two, Real.rpow_two, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hge))
    have hle0 := ge_of_tendsto htend (Eventually.of_forall hge_c)
    rw [Real.rpow_two] at hle0
    exact hv0_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))
  let w : Fin n → ℂ := fun i ↦ conj (μ i)
  have hw_mem : w ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
    simpa [w, RCLike.norm_conj] using hμ_lt i
  have hv_eq : v = (polydiscHardyBasis n).repr v 0 • polydiscReproducingKernel ⟨w, hw_mem⟩ :=
    (polydiscHardyBasis n).repr.injective <| lp.ext <| funext fun k ↦ by
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        polydiscHardyBasis_repr_polydiscReproducingKernel, hrepr_all k, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by simp [w]
  have hker_zero :
      ((polydiscToeplitz n φ.boundaryLp)†) (polydiscReproducingKernel ⟨w, hw_mem⟩) = 0 := by
    have h0 : (T†) v = 0 := LinearMap.mem_ker.mp hvK
    rw [hv_eq, map_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hv0_ne
  rw [adjoint_polydiscToeplitz_polydiscReproducingKernel φ.boundaryLp_mem_polydiscMultiplierAlgebra
      ⟨w, hw_mem⟩, PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_zero] at hker_zero
  exact ⟨w, hw_mem, (map_eq_zero (starRingEnd ℂ)).mp
    ((smul_eq_zero.mp hker_zero).resolve_right (polydiscReproducingKernel_ne_zero ⟨w, hw_mem⟩))⟩

/-- **Ferreira-Noor Caradus universality criterion on $H^2(\mathbb{D}^n)$ ($n > 1$).**
For $n > 1$ and $\varphi \in H^\infty(\mathbb{D}^n)$, the adjoint Toeplitz operator $T_\varphi^*$
satisfies the Caradus criterion (`InCaradusClass`) if and only if $\varphi$ is invertible in
$L^\infty(\mathbb{T}^n)$ (`IsUnit φ.boundaryLp`) and non-invertible in $H^\infty(\mathbb{D}^n)$
(`¬ IsUnit φ`). -/
theorem inCaradusClass_adjoint_polydiscToeplitz_iff {n : ℕ} (hn : 1 < n) (φ : PolydiscHInfty n) :
    InCaradusClass ((polydiscToeplitz n φ.boundaryLp)†) ↔ IsUnit φ.boundaryLp ∧ ¬ IsUnit φ := by
  rw [inCaradusClass_iff, surjective_adjoint_polydiscToeplitz_iff_isUnit]
  constructor
  · rintro ⟨hunit, hinf⟩
    refine ⟨hunit, fun hφ_unit ↦ hinf ?_⟩
    have hbij := (isUnit_polydiscHInfty_iff_bijective_polydiscToeplitz φ).mp hφ_unit
    have hker_bot : LinearMap.ker ((polydiscToeplitz n φ.boundaryLp)† :
        PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) = ⊥ := by
      rw [← (polydiscToeplitz n φ.boundaryLp).orthogonal_range, LinearMap.range_eq_top.mpr hbij.2,
        Submodule.top_orthogonal_eq_bot]
    rw [hker_bot]; infer_instance
  · rintro ⟨hunit, hnonunit⟩
    refine ⟨hunit, fun hfin ↦ ?_⟩
    obtain ⟨w, hw, hφw⟩ := exists_zero_of_finiteDimensional_ker_and_not_isUnit hunit hnonunit hfin
    have hinf_z : Set.Infinite {z : unitPolydisc n | φ z.1 = 0} := by
      intro hfin_z
      classical
      refine Complex.not_exists_nhds_forall_ne_zero (by omega : 2 ≤ n)
        (isOpen_unitPolydisc n) hw φ.differentiableOn hφw ?_
      let S : Set (Fin n → ℂ) := (Subtype.val '' {z : unitPolydisc n | φ z.1 = 0}) \ {w}
      have hS_closed : IsClosed S := ((hfin_z.image Subtype.val).subset sdiff_subset).isClosed
      refine ⟨Sᶜ, hS_closed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl), fun z hz hfz ↦ ?_⟩
      exact hz.1.1 ⟨⟨⟨z, hz.1.2⟩, hfz, rfl⟩, hz.2⟩
    have : Infinite {z : unitPolydisc n | φ z.1 = 0} := hinf_z.to_subtype
    let v : {z : unitPolydisc n | φ z.1 = 0} →
        LinearMap.ker ((polydiscToeplitz n φ.boundaryLp)† :
          PolydiscHardySpace n →ₗ[ℂ] PolydiscHardySpace n) := fun z ↦
      ⟨polydiscReproducingKernel z.1, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          adjoint_polydiscToeplitz_polydiscReproducingKernel
            φ.boundaryLp_mem_polydiscMultiplierAlgebra z.1,
          PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_zero, z.2, map_zero, zero_smul]⟩
    have hli : LinearIndependent ℂ v := LinearIndependent.of_comp (LinearMap.ker _).subtype <|
      (linearIndependent_polydiscReproducingKernel n).comp Subtype.val Subtype.val_injective
    exact Module.Finite.not_linearIndependent_of_infinite v hli

/-- For $n > 1$ and every coordinate $i : \mathrm{Fin}\ n$, the backward coordinate shift
$T_{z_i}^*$ satisfies the Caradus criterion on $H^2(\mathbb{D}^n)$. -/
theorem inCaradusClass_adjoint_coordToeplitz {n : ℕ} (hn : 1 < n) (i : Fin n) :
    InCaradusClass ((polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp)†) := by
  rw [inCaradusClass_adjoint_polydiscToeplitz_iff hn]
  refine ⟨?_, ?_⟩
  · refine (isUnit_boundaryLp_iff_boundedBelow _).mpr ⟨1, zero_lt_one, fun f ↦ ?_⟩
    rw [one_mul, (PolydiscHInfty.isInner_coord n i).norm_polydiscToeplitz_apply]
  · intro hunit
    obtain ⟨δ, hδ, hge⟩ := (isUnit_polydiscHInfty_iff_forall_ge _).mp hunit
    have h0 := hge 0 (zero_mem_unitPolydisc n)
    rw [PolydiscHInfty.coord_apply_of_mem n i (zero_mem_unitPolydisc n), Pi.zero_apply,
      norm_zero] at h0
    linarith

/-- For $n > 1$ and every coordinate $i : \mathrm{Fin}\ n$, the backward coordinate shift
$T_{z_i}^*$ is universal in the sense of Rota (`IsUniversal`) on $H^2(\mathbb{D}^n)$. -/
theorem isUniversal_adjoint_coordToeplitz {n : ℕ} (hn : 1 < n) (i : Fin n) :
    IsUniversal ((polydiscToeplitz n (PolydiscHInfty.coord n i).boundaryLp)†) :=
  (inCaradusClass_adjoint_coordToeplitz hn i).isUniversal
    (not_finiteDimensional_polydiscHardySpace (by omega))

/-! ### Section 5: Bidisk Range-Invariance Equivalence & Rudin's Non-Beurling Subspace $[z - w]$ -/

/-- **Bidisk range-invariance characterization of Caradus universality.** For $\varphi \in
H^\infty(\mathbb{D}^2)$, $T_\varphi^*$ satisfies the Caradus criterion if and only if
$\varphi H^2(\mathbb{D}^2)$ is a proper nonzero closed $T_{z_0}$- and $T_{z_1}$-invariant subspace
of $H^2(\mathbb{D}^2)$. -/
theorem inCaradusClass_adjoint_bidiskToeplitz_iff_isProperNonzeroClosedInvariant_range
    (φ : PolydiscHInfty 2) :
    InCaradusClass ((polydiscToeplitz 2 φ.boundaryLp)†) ↔
      let M := LinearMap.range (polydiscToeplitz 2 φ.boundaryLp :
        BidiskHardySpace →ₗ[ℂ] BidiskHardySpace)
      IsClosed (M : Set BidiskHardySpace) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        (∀ i : Fin 2, ∀ f ∈ M,
          polydiscToeplitz 2 (PolydiscHInfty.coord 2 i).boundaryLp f ∈ M) := by
  dsimp only
  let T := polydiscToeplitz 2 φ.boundaryLp
  rw [inCaradusClass_adjoint_polydiscToeplitz_iff (by norm_num : 1 < 2) φ]
  constructor
  · rintro ⟨hunit, hnonunit⟩
    obtain ⟨hclosed, hne_bot⟩ := (isClosed_range_and_ne_bot_polydiscToeplitz_iff_isUnit φ).mpr hunit
    refine ⟨hclosed, hne_bot, ?_, ?_⟩
    · intro htop
      have hT_inj : Function.Injective T := fun x y hxy ↦ by
        obtain ⟨c, hc, hbd⟩ := (isUnit_boundaryLp_iff_boundedBelow φ).mp hunit
        have h0 := hbd (x - y); rw [map_sub, hxy, sub_self, norm_zero] at h0
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x - y)])
          (norm_nonneg _)))
      exact hnonunit ((isUnit_polydiscHInfty_iff_bijective_polydiscToeplitz φ).mpr
        ⟨hT_inj, LinearMap.range_eq_top.mp htop⟩)
    · rintro i _ ⟨g, rfl⟩
      refine ⟨polydiscToeplitz 2 (PolydiscHInfty.coord 2 i).boundaryLp g, ?_⟩
      change T (polydiscToeplitz 2 (PolydiscHInfty.coord 2 i).boundaryLp g) =
        polydiscToeplitz 2 (PolydiscHInfty.coord 2 i).boundaryLp (T g)
      rw [← comp_apply, ← comp_apply,
        ← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
          (PolydiscHInfty.coord 2 i).boundaryLp_mem_polydiscMultiplierAlgebra, mul_comm,
        polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _
          φ.boundaryLp_mem_polydiscMultiplierAlgebra]
  · rintro ⟨hclosed, hne_bot, hne_top, _⟩
    have hunit := (isClosed_range_and_ne_bot_polydiscToeplitz_iff_isUnit φ).mp ⟨hclosed, hne_bot⟩
    refine ⟨hunit, fun hφ_unit ↦ hne_top ?_⟩
    exact LinearMap.range_eq_top.mpr ((isUnit_polydiscHInfty_iff_bijective_polydiscToeplitz φ).mp
      hφ_unit).2

/-- Evaluation of a bivariate polynomial `p : MvPolynomial (Fin 2) ℂ` as an element of
`BidiskHardySpace` via `polydiscHardyBasis 2`. -/
def bidiskPolyToHardy (p : MvPolynomial (Fin 2) ℂ) : BidiskHardySpace :=
  ∑ α ∈ p.support, p.coeff α • polydiscHardyBasis 2 (fun i : Fin 2 ↦ α i)

/-- Definitional unfolding of `bidiskPolyToHardy`. -/
theorem bidiskPolyToHardy_def (p : MvPolynomial (Fin 2) ℂ) :
    bidiskPolyToHardy p =
      ∑ α ∈ p.support, p.coeff α • polydiscHardyBasis 2 (fun i : Fin 2 ↦ α i) := by rfl

/-- The disk function of `bidiskPolyToHardy p` on `unitPolydisc 2` equals
`MvPolynomial.eval z p`. -/
@[simp↓, grind =]
theorem diskFunction_bidiskPolyToHardy (p : MvPolynomial (Fin 2) ℂ) {z : Fin 2 → ℂ}
    (hz : z ∈ unitPolydisc 2) :
    (bidiskPolyToHardy p).diskFunction z = MvPolynomial.eval z p := by
  rw [bidiskPolyToHardy_def, MvPolynomial.eval_eq']
  induction p.support using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, PolydiscHardySpace.diskFunction_add,
      PolydiscHardySpace.diskFunction_smul, PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz,
      ih]

/-- Rudin's closed invariant subspace $[z - w] = \overline{\{(z - w) p : p \in \mathbb{C}[z, w]\}}$
in `BidiskHardySpace`. -/
def rudinDiagSubspace : Submodule ℂ BidiskHardySpace :=
  (Submodule.span ℂ
    (Set.range fun p : MvPolynomial (Fin 2) ℂ ↦
      bidiskPolyToHardy ((MvPolynomial.X 0 - MvPolynomial.X 1) * p))).topologicalClosure

/-- Definitional unfolding of `rudinDiagSubspace`. -/
theorem rudinDiagSubspace_def :
    rudinDiagSubspace =
      (Submodule.span ℂ
        (Set.range fun p : MvPolynomial (Fin 2) ℂ ↦
          bidiskPolyToHardy ((MvPolynomial.X 0 - MvPolynomial.X 1) * p))).topologicalClosure := by
  rfl

/-- `rudinDiagSubspace` is closed in `BidiskHardySpace`. -/
theorem isClosed_rudinDiagSubspace : IsClosed (rudinDiagSubspace : Set BidiskHardySpace) :=
  Submodule.isClosed_topologicalClosure _

/-- Every `f ∈ rudinDiagSubspace` vanishes on the diagonal `{(w, w) | ‖w‖ < 1}` of the bidisk. -/
theorem diskFunction_eq_zero_on_diag_of_mem_rudinDiagSubspace {f : BidiskHardySpace}
    (hf : f ∈ rudinDiagSubspace) {w : ℂ} (hw : ‖w‖ < 1) :
    f.diskFunction (fun _ : Fin 2 ↦ w) = 0 := by
  have hw_mem : (fun _ : Fin 2 ↦ w) ∈ unitPolydisc 2 := mem_unitPolydisc_iff.mpr fun _ ↦ hw
  let c := innerSL ℂ (polydiscReproducingKernel ⟨fun _ : Fin 2 ↦ w, hw_mem⟩)
  have hle : rudinDiagSubspace ≤ c.ker := by
    rw [rudinDiagSubspace_def]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      change ⟪polydiscReproducingKernel ⟨fun _ : Fin 2 ↦ w, hw_mem⟩,
        bidiskPolyToHardy ((MvPolynomial.X 0 - MvPolynomial.X 1) * p)⟫_ℂ = 0
      rw [inner_polydiscReproducingKernel, diskFunction_bidiskPolyToHardy _ hw_mem]
      simp
    · exact c.isClosed_ker
  have hker : c f = 0 := hle hf
  simpa only [c, innerSL_apply_apply, inner_polydiscReproducingKernel] using hker

/-- The coordinate difference `e_{(1, 0)} - e_{(0, 1)}` belongs to `rudinDiagSubspace`. -/
theorem diagGenerator_mem_rudinDiagSubspace :
    polydiscHardyBasis 2 ![1, 0] - polydiscHardyBasis 2 ![0, 1] ∈ rudinDiagSubspace := by
  have hgen : polydiscHardyBasis 2 ![1, 0] - polydiscHardyBasis 2 ![0, 1] =
      bidiskPolyToHardy ((MvPolynomial.X 0 - MvPolynomial.X 1) * 1) :=
    PolydiscHardySpace.ext_diskFunction fun z hz ↦ by
      rw [PolydiscHardySpace.diskFunction_sub,
        PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz,
        PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz,
        diskFunction_bidiskPolyToHardy _ hz, mul_one, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_X, Fin.prod_univ_two, Fin.prod_univ_two]
      simp
  rw [hgen, rudinDiagSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩)

/-- **Rudin's non-Beurling counterexample on the bidisk.** The closed invariant subspace
`rudinDiagSubspace` ($[z - w]$) is not of the form $\varphi H^2(\mathbb{D}^2)$ for any inner
function $\varphi \in H^\infty(\mathbb{D}^2)$. -/
theorem rudinDiagSubspace_ne_range_polydiscToeplitz_of_isInner {φ : PolydiscHInfty 2}
    (hφ : φ.IsInner) :
    rudinDiagSubspace ≠
      LinearMap.range (polydiscToeplitz 2 φ.boundaryLp :
        BidiskHardySpace →ₗ[ℂ] BidiskHardySpace) := by
  intro heq
  have hmem : polydiscHardyBasis 2 ![1, 0] - polydiscHardyBasis 2 ![0, 1] ∈
      LinearMap.range (polydiscToeplitz 2 φ.boundaryLp :
        BidiskHardySpace →ₗ[ℂ] BidiskHardySpace) := heq ▸ diagGenerator_mem_rudinDiagSubspace
  obtain ⟨g, hg⟩ := hmem
  have hg' : polydiscToeplitz 2 φ.boundaryLp g =
      polydiscHardyBasis 2 ![1, 0] - polydiscHardyBasis 2 ![0, 1] := hg
  have hnorm_g_sq : ‖g‖ ^ 2 = 2 := by
    have hnorm_eq : ‖g‖ = ‖polydiscHardyBasis 2 ![1, 0] - polydiscHardyBasis 2 ![0, 1]‖ := by
      rw [← hφ.norm_polydiscToeplitz_apply g]
      exact congrArg norm hg'
    rw [hnorm_eq, norm_sub_sq (𝕜 := ℂ)]
    have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
      have := congr_fun h 0; simp at this
    have h1 := (polydiscHardyBasis 2).orthonormal.1 ![1, 0]
    have h2 := (polydiscHardyBasis 2).orthonormal.1 ![0, 1]
    have horth : ⟪polydiscHardyBasis 2 ![1, 0], polydiscHardyBasis 2 ![0, 1]⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp (polydiscHardyBasis 2).orthonormal _ _).trans (ite_eq_right hne)
    rw [h1, h2, horth]; norm_num
  have hφ_diag (w : ℂ) (hw : ‖w‖ < 1) : φ (fun _ : Fin 2 ↦ w) = 0 := by
    have hmem0 : polydiscToeplitz 2 φ.boundaryLp (polydiscHardyBasis 2 0) ∈ rudinDiagSubspace := by
      rw [heq]; exact ⟨polydiscHardyBasis 2 0, rfl⟩
    have h0 := diskFunction_eq_zero_on_diag_of_mem_rudinDiagSubspace hmem0 hw
    rwa [PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_zero] at h0
  have hprod_eq (z : Fin 2 → ℂ) (hz : z ∈ unitPolydisc 2) :
      φ z * g.diskFunction z = z 0 - z 1 := by
    have h := congrArg (fun u : BidiskHardySpace ↦ u.diskFunction z) hg'
    rw [PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_apply φ g hz,
      PolydiscHardySpace.diskFunction_sub,
      PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz,
      PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz,
      Fin.prod_univ_two, Fin.prod_univ_two] at h
    simpa using h
  have h1 : ∀ t : ℂ, ‖t‖ < 1 → φ ![t, -t] * g.diskFunction ![t, -t] = 2 * t := fun t ht ↦ by
    have hmem_t : (![t, -t] : Fin 2 → ℂ) ∈ unitPolydisc 2 := mem_unitPolydisc_iff.mpr fun i ↦ by
      fin_cases i <;> simp [ht]
    simpa [two_mul, sub_eq_add_neg] using hprod_eq ![t, -t] hmem_t
  have hschwarz : ∀ t : ℂ, ‖t‖ < 1 → ‖φ ![t, -t]‖ ≤ ‖t‖ := by
    let h : ℂ → ℂ := fun t ↦ φ ![t, -t]
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
      have hmap : Differentiable ℂ (fun t : ℂ ↦ (![t, -t] : Fin 2 → ℂ)) :=
        differentiable_pi.mpr fun i ↦ by
          fin_cases i
          · exact differentiable_id
          · exact differentiable_neg
      exact φ.differentiableOn.comp hmap.differentiableOn fun t ht ↦
        mem_unitPolydisc_iff.mpr fun i ↦ by fin_cases i <;> simpa [Metric.mem_ball] using ht
    have hh0 : h 0 = 0 := by
      have h0eq : (![(0 : ℂ), -0] : Fin 2 → ℂ) = fun _ : Fin 2 ↦ 0 := by
        ext i; fin_cases i <;> simp
      change φ ![0, -0] = 0; rw [h0eq]; exact hφ_diag 0 (by simp)
    have hh_le : ∀ t ∈ Metric.ball (0 : ℂ) 1, ‖h t‖ ≤ 1 := fun t ht ↦ by
      have hmem_t : (![t, -t] : Fin 2 → ℂ) ∈ unitPolydisc 2 := mem_unitPolydisc_iff.mpr fun i ↦ by
        fin_cases i <;> simpa [Metric.mem_ball] using ht
      exact (φ.norm_apply_le hmem_t).trans_eq hφ.norm_eq_one
    intro t ht
    exact Complex.norm_le_norm_of_mapsTo_ball hh_diff
      (fun w hw ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hh_le w hw) hh0 ht
  have hg_ge : ∀ r : ℝ, 0 < r → r < 1 → 2 ≤ ‖g.diskFunction ![(r : ℂ), -(r : ℂ)]‖ := by
    intro r hr0 hr1
    have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hprod_r := congrArg norm (h1 (r : ℂ) (by rwa [hr_norm]))
    rw [norm_mul, norm_mul, norm_ofNat, hr_norm] at hprod_r
    have hle := mul_le_mul_of_nonneg_right (hschwarz (r : ℂ) (by rwa [hr_norm]))
      (norm_nonneg (g.diskFunction ![(r : ℂ), -(r : ℂ)]))
    rw [hr_norm, hprod_r] at hle
    exact le_of_mul_le_mul_left (by linarith) hr0
  have hcont_g : ContinuousAt (fun r : ℝ ↦ ‖g.diskFunction ![(r : ℂ), -(r : ℂ)]‖) 0 := by
    let γ : ℝ → Fin 2 → ℂ := fun r ↦ ![(r : ℂ), -(r : ℂ)]
    have hγ_cont : Continuous γ := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
    have hg0_cont : ContinuousAt g.diskFunction (γ 0) := by
      rw [hγ0]
      exact g.differentiableOn_diskFunction.continuousOn.continuousAt
        ((isOpen_unitPolydisc 2).mem_nhds (zero_mem_unitPolydisc 2))
    exact ContinuousAt.norm (hg0_cont.comp hγ_cont.continuousAt)
  have hlim_g : Tendsto (fun r : ℝ ↦ ‖g.diskFunction ![(r : ℂ), -(r : ℂ)]‖) (𝓝[>] 0)
      (𝓝 ‖g.diskFunction 0‖) := by
    have h0eq : (![(0 : ℂ), -(0 : ℂ)] : Fin 2 → ℂ) = 0 := by ext i; fin_cases i <;> simp
    have ht := hcont_g.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [h0eq] using ht
  have h2_le_g0 : 2 ≤ ‖g.diskFunction 0‖ :=
    ge_of_tendsto hlim_g <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact hg_ge r hr.1 hr.2
  have hg0_le : ‖g.diskFunction 0‖ ≤ ‖g‖ := by
    simpa using g.norm_diskFunction_le (zero_mem_unitPolydisc 2)
  have h2_le_norm : 2 ≤ ‖g‖ := h2_le_g0.trans hg0_le
  nlinarith

end Papers.arxiv_2309_03427

end
