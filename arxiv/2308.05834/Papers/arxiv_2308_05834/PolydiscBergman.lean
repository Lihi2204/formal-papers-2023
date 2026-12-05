module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Topology.Covering.Basic
public import Papers.arxiv_2308_05834.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Polydisc Bergman Kernels, Removable Singularities, and Finite-Covering Integrals

Bergman kernel evaluations on the planar unit disc $\mathbb{D}$, the punctured unit disc
$\mathbb{D}^* = \mathbb{D} \setminus \{0\}$ (via removable $L^2$ singularities), the open unit
polydisc $\mathbb{D}^n$, and mixed products $\Omega = U_1 \times \dots \times U_n$ of discs and
punctured discs in `EuclideanSpace ℂ (Fin n)`, together with Lebesgue nullity of the coordinate
hyperplane arrangement $\mathbb{C}^n \setminus (\mathbb{C}^*)^n$ and the holomorphic finite
deck-covering integral change-of-variables formulas used in Bell's transformation argument.

## Main declarations

* `piLpMeasure_volume_eq_volume`: identification of `Complex.piLpMeasure` of planar
  Lebesgue `volume` with the canonical inner-product-space `volume` on `EuclideanSpace ℂ (Fin n)`.
* `bergmanKernel_ball_unit`: planar unit-disc Bergman kernel
  $K_{\mathbb{D}}(z, w) = \frac{1}{\pi (1 - z \overline{w})^2}$.
* `exists_differentiableOn_ball_of_punctured_memLp`, `bergmanKernel_punctured_ball_unit`:
  removable $L^2$ singularity extension across the origin on $\mathbb{D} \setminus \{0\}$ and
  equality $K_{\mathbb{D} \setminus \{0\}}(z, w) = \frac{1}{\pi (1 - z \overline{w})^2}$.
* `unitPolydisc`, `monomialPolyhedron_one_eq_unitPolydisc`, `bergmanKernel_unitPolydisc`,
  `bergmanKernel_mixedPolydisc`, `bergmanKernel_mixedPolydisc_eq_unitPolydisc`: the open unit
  polydisc $\mathbb{D}^n$, its Bergman kernel
  $\frac{1}{\pi^n} \prod_{j=1}^n \frac{1}{(1 - z_j \overline{w_j})^2}$, and agreement
  $K_\Omega = K_{\mathbb{D}^n}$ on any product $\Omega$ of discs and punctured discs.
* `volume_compl_complexTorus`, `volume_restrict_inter_complexTorus`, `setLIntegral_covering_eq`,
  `integrableOn_covering_iff`, `setIntegral_covering_eq`, `memLp_pullback_covering`: nullity of
  $(\mathbb{C}^*)^n$-complements and Lebesgue, Bochner, and $L^2$-pullback change-of-variables
  formulas for holomorphic regular finite coverings.

## Source correspondence

In `main.tex`:

* Eqs. (3.10), (4.2) ($K_\Omega = K_{\mathbb{D}^n}$ and polydisc kernel formula):
  `piLpMeasure_volume_eq_volume`, `bergmanKernel_ball_unit`,
  `exists_differentiableOn_ball_of_punctured_memLp`, `bergmanKernel_punctured_ball_unit`,
  `unitPolydisc`, `monomialPolyhedron_one_eq_unitPolydisc`, `bergmanKernel_unitPolydisc`,
  `bergmanKernel_mixedPolydisc`, `bergmanKernel_mixedPolydisc_eq_unitPolydisc`.
* Proposition 3.8, Eq. (4.2) (removal of coordinate hyperplanes and finite-sheeted holomorphic
  covering integral identities): `volume_compl_complexTorus`,
  `volume_restrict_inter_complexTorus`, `setLIntegral_covering_eq`, `integrableOn_covering_iff`,
  `setIntegral_covering_eq`, `memLp_pullback_covering`.
-/

public section

open Asymptotics Complex Filter Function MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2308_05834

/-! ### 1. `PiLp 2` volume identification on `EuclideanSpace ℂ (Fin n)` -/

section VolumePiLp

private noncomputable def euclideanSuccLinearIsometryEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin n ↦ x (Fin.succ j))
  invFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 p.ofLp.2.ofLp)
  map_add' _ _ := by apply (WithLp.equiv 2 _).injective; ext1 <;> [rfl; (ext; rfl)]
  map_smul' _ _ := by apply (WithLp.equiv 2 _).injective; ext1 <;> [rfl; (ext; rfl)]
  left_inv x := by ext i; cases i using Fin.cases <;> rfl
  right_inv _ := by apply (WithLp.equiv 2 _).injective; ext1 <;> [rfl; (ext; rfl)]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; rfl

/-- On `EuclideanSpace ℂ (Fin n)`, the `PiLp 2` product measure of planar Lebesgue `volume`
coincides with the canonical inner-product-space Lebesgue `volume`. -/
theorem piLpMeasure_volume_eq_volume (n : ℕ) :
    piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)) =
      (volume : Measure (EuclideanSpace ℂ (Fin n))) := by
  induction n with
  | zero =>
    have hpi : piLpMeasure (fun _ : Fin 0 ↦ (volume : Measure ℂ)) univ = 1 := by
      rw [piLpMeasure_def]
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ)).map
        (MeasurableEquiv.toLp 2 (Fin 0 → ℂ)) univ) = 1
      rw [(MeasurableEquiv.toLp 2 (Fin 0 → ℂ)).map_apply univ, preimage_univ, Measure.pi_of_empty]
      simp
    have hvol : (volume : Measure (EuclideanSpace ℂ (Fin 0))) univ = 1 := by
      let e0 : EuclideanSpace ℂ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
        { toFun := 0, invFun := 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
          left_inv := fun x ↦ Subsingleton.elim _ x, right_inv := fun y ↦ Subsingleton.elim _ y,
          norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
      calc (volume : Measure (EuclideanSpace ℂ (Fin 0))) univ
          = volume (e0 ⁻¹' univ) := by rw [preimage_univ]
        _ = (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ :=
            e0.measurePreserving.measure_preimage MeasurableSet.univ.nullMeasurableSet
        _ = 1 := by rw [volume_euclideanSpace_eq_dirac]; simp
    refine Measure.ext fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hs, hpi, hvol]
  | succ n ih =>
    let μ : Fin (n + 1) → Measure ℂ := fun _ ↦ volume
    let μ' : Fin n → Measure ℂ := fun _ ↦ volume
    let e := euclideanSuccLinearIsometryEquiv n
    let eM : EuclideanSpace ℂ (Fin (n + 1)) ≃ᵐ WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) :=
      e.toMeasurableEquiv
    have hmp_vol : MeasurePreserving eM volume volume := e.measurePreserving
    let eOut : (ℂ × (Fin n → ℂ)) ≃ᵐ WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) :=
      ((MeasurableEquiv.refl ℂ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℂ))).trans
        (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin n)))
    have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin n)))
        ((volume : Measure ℂ).prod (volume : Measure (EuclideanSpace ℂ (Fin n)))) volume :=
      WithLp.volume_preserving_toLp ℂ (EuclideanSpace ℂ (Fin n))
    have hmp_out : MeasurePreserving eOut ((volume : Measure ℂ).prod (Measure.pi μ')) volume := by
      have h1 : MeasurePreserving
          ((MeasurableEquiv.refl ℂ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℂ)))
          ((volume : Measure ℂ).prod (Measure.pi μ'))
          ((volume : Measure ℂ).prod (volume : Measure (EuclideanSpace ℂ (Fin n)))) := by
        rw [← ih]
        exact (MeasurePreserving.id (volume : Measure ℂ)).prod
          ⟨WithLp.measurable_toLp 2 (Fin n → ℂ), (piLpMeasure_def _).symm⟩
      exact hmp_toLp.comp h1
    have heM_eq : (eM : EuclideanSpace ℂ (Fin (n + 1)) →
        WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n))) =
        eOut ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0 ∘
          (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℂ)).symm := by
      ext x; apply (WithLp.equiv 2 _).injective; ext1 <;> [rfl; (ext; rfl)]
    have hmp_pi : MeasurePreserving eM (piLpMeasure μ) volume := by
      refine ⟨eM.measurable, ?_⟩
      have hcomp := hmp_out.comp ((measurePreserving_piFinSuccAbove μ 0).comp
        (MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℂ))
          ⟨WithLp.measurable_toLp 2 _, rfl⟩))
      rw [← heM_eq] at hcomp; rw [piLpMeasure_def]; exact hcomp.map_eq
    calc piLpMeasure μ
        = ((piLpMeasure μ).map eM).map eM.symm := (eM.map_measurableEquiv_injective.eq_iff.mp
            (by rw [Measure.map_map eM.measurable eM.symm.measurable,
              MeasurableEquiv.self_comp_symm, Measure.map_id])).symm
      _ = (volume.map eM).map eM.symm := by rw [hmp_pi.map_eq, hmp_vol.map_eq]
      _ = volume := by
            rw [Measure.map_map eM.symm.measurable eM.measurable,
              MeasurableEquiv.symm_comp_self, Measure.map_id]

end VolumePiLp

/-! ### 2. Planar unit-disc Bergman kernel -/

section PlanarUnitDisc

private lemma det_fderiv_of_hasDerivAt {f : ℂ → ℂ} {z d : ℂ} (hd : HasDerivAt f d z) :
    LinearMap.det (fderiv ℂ f z).toLinearMap = d := by
  rw [hd.hasFDerivAt.fderiv]
  have hlin : (ContinuousLinearMap.toSpanSingleton ℂ d).toLinearMap =
      d • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    ext
    simp
  rw [hlin, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

/-- **Planar unit-disc Bergman kernel**: for all $z, w \in \mathbb{D} = B(0, 1) \subset \mathbb{C}$,
$K_{\mathbb{D}}(z, w) = \frac{1}{\pi (1 - z \overline{w})^2}$. -/
theorem bergmanKernel_ball_unit {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    bergmanKernel volume (Metric.ball (0 : ℂ) 1) z w =
      1 / ((Real.pi : ℂ) * (1 - z * conj w) ^ 2) := by
  have hvol : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hbal : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ∀ c : ℂ, ‖c‖ ≤ 1 → c • ζ ∈ Metric.ball (0 : ℂ) 1 := by
    intro ζ hζ c hc
    rw [mem_ball_zero_iff] at hζ ⊢
    exact (norm_smul c ζ).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg ζ)) |>.trans_lt
      (by linarith)
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnw_norm : ‖-w‖ < 1 := by simpa using hw_norm
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - w) / (1 - conj w * ζ)
  let ψ : ℂ → ℂ := fun ζ ↦ (ζ - (-w)) / (1 - conj (-w) * ζ)
  have hφ_maps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hψ_maps : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm
  have hleft : LeftInvOn ψ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hright : RightInvOn ψ φ (Metric.ball (0 : ℂ) 1) := by
    intro ζ hζ
    have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm hζ
    simpa [φ, ψ] using h
  have hφ_bihol : IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    IsBiholomorphicOn.of_inv hφ_diff hψ_diff hφ_maps hψ_maps hleft hright
  have hden_ne : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 → 1 - conj w * ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 : conj w * ζ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖conj w * ζ‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg w, norm_nonneg ζ]
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hdet_z : LinearMap.det (fderiv ℂ φ z).toLinearMap =
      (1 - conj w * w) / (1 - conj w * z) ^ 2 :=
    det_fderiv_of_hasDerivAt (TauCeti.hasDerivAt_unitDiscMoebiusFormula w z (hden_ne hz))
  have hdet_w : LinearMap.det (fderiv ℂ φ w).toLinearMap =
      (1 - conj w * w) / (1 - conj w * w) ^ 2 :=
    det_fderiv_of_hasDerivAt (TauCeti.hasDerivAt_unitDiscMoebiusFormula w w (hden_ne hw))
  have hww_ne : 1 - conj w * w ≠ 0 := hden_ne hw
  have hconj_ww : conj (1 - conj w * w) = 1 - conj w * w := by
    simp [mul_comm]
  have hφw : φ w = 0 := by simp [φ]
  have hk0 : bergmanKernel volume (Metric.ball (0 : ℂ) 1) (φ z) 0 = (Real.pi : ℂ)⁻¹ := by
    rw [bergmanKernel_zero_right isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hbal
      (hφ_maps hz), hvol]
  rw [bergmanKernel_of_automorphism isOpen_ball hφ_bihol hz hw, hφw, hk0, hdet_z, hdet_w]
  simp only [map_div₀, map_pow, hconj_ww]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzw_ne : 1 - z * conj w ≠ 0 := by
    rw [mul_comm]
    exact hden_ne hz
  have hcomm : 1 - conj w * z = 1 - z * conj w := by ring
  rw [hcomm]
  field_simp [hpi_ne, hww_ne, hzw_ne]

end PlanarUnitDisc

/-! ### 3. Planar punctured unit-disc Bergman kernel via removable $L^2$ singularity -/

section PuncturedUnitDisc

private lemma volume_restrict_punctured_ball_unit :
    volume.restrict (Metric.ball (0 : ℂ) 1 \ {0}) = volume.restrict (Metric.ball (0 : ℂ) 1) := by
  have hadd := Measure.restrict_inter_add_sdiff (μ := (volume : Measure ℂ))
    (Metric.ball (0 : ℂ) 1) (measurableSet_singleton (0 : ℂ)).compl
  have hsdiff : Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)ᶜ = {0} := by
    ext x
    refine ⟨fun hx ↦ by_contra fun hne ↦ hx.2 hne, fun hx ↦ ?_⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨mem_ball_self zero_lt_one, fun h0 ↦ h0 (mem_singleton 0)⟩
  have hzero : (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)ᶜ) = 0 := by
    rw [hsdiff]
    exact Measure.restrict_zero_set (measure_singleton (0 : ℂ))
  rw [hzero, add_zero] at hadd
  exact hadd

private lemma tendsto_norm_mul_nhdsWithin_zero_of_punctured_memLp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1 \ {0}))
    (hfm : MemLp f 2 (volume.restrict (Metric.ball (0 : ℂ) 1 \ {0}))) :
    Tendsto (fun ζ : ℂ ↦ ‖ζ‖ * ‖f ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hsq_int : IntegrableOn (fun u : ℂ ↦ ‖f u‖ ^ 2) U₀ volume :=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  let A : ℕ → Set ℂ := fun k ↦ Metric.ball (0 : ℂ) (1 / ((k : ℝ) + 2)) \ {0}
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    fun _ ↦ measurableSet_ball.diff (measurableSet_singleton 0)
  have hA_sub : ∀ k, A k ⊆ U₀ := by
    intro k u hu
    refine ⟨mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu.1).trans ?_), hu.2⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_lt_one (by linarith) |>.mpr (by linarith)
  have hlim_seq : Tendsto (fun k : ℕ ↦ ∫ u in A k, ‖f u‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, ∫ u in A k, ‖f u‖ ^ 2 ∂volume =
        ∫ u in U₀, (A k).indicator (fun x ↦ ‖f x‖ ^ 2) u ∂volume := by
      intro k
      rw [integral_indicator (hA_meas k), Measure.restrict_restrict (hA_meas k),
        inter_eq_self_of_subset_left (hA_sub k)]
    simp_rw [heq]
    have hzero_int : (0 : ℝ) = ∫ _u in U₀, (0 : ℝ) ∂volume := by simp
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖f u‖ ^ 2)
      (fun k ↦ (hsq_int.aestronglyMeasurable.indicator (hA_meas k))) hsq_int
      (fun k ↦ Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · by_cases hu : u ∈ A k <;> simp [hu]
    · refine tendsto_const_nhds.congr' ?_
      by_cases hu0 : u = 0
      · subst hu0
        exact Eventually.of_forall fun k ↦ by simp [A]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖u‖)
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have hnot : u ∉ A k := by
          intro hmem
          have hlt : ‖u‖ < 1 / ((k : ℝ) + 2) := mem_ball_zero_iff.mp hmem.1
          have h1 : 1 / ‖u‖ < (k : ℝ) + 2 := by
            have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
            linarith
          have h2 : 1 < ((k : ℝ) + 2) * ‖u‖ := (div_lt_iff₀ hu_pos).mp h1
          have h3 : ‖u‖ * ((k : ℝ) + 2) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
          nlinarith
        simp [hnot]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ε / 2
  have hM_pos : 0 < M := half_pos hε
  have htarget_pos : 0 < Real.pi * M * (ε / 2) := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_seq _ htarget_pos)
  have hint_K : ∫ u in A K, ‖f u‖ ^ 2 ∂volume < Real.pi * M * (ε / 2) := by
    have hdist := hK K le_rfl
    have hnn : 0 ≤ ∫ u in A K, ‖f u‖ ^ 2 ∂volume := setIntegral_nonneg (hA_meas K) fun _ _ ↦
      sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist
  let ρ : ℝ := 1 / (2 * ((K : ℝ) + 2))
  have hρ_pos : 0 < ρ := by positivity
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨ρ, hρ_pos, ?_⟩)
  intro ζ hζ_dist hζ_ne
  rw [dist_zero_right] at hζ_dist
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
  let r : ℝ := ‖ζ‖ / 2
  have hr_pos : 0 < r := half_pos hζ_pos
  have hcb_AK : Metric.closedBall ζ r ⊆ A K := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    dsimp only [r] at hu
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · have hnorm_u : ‖u‖ ≤ 3 / 2 * ‖ζ‖ := by
        calc ‖u‖ = ‖(u - ζ) + ζ‖ := by ring_nf
          _ ≤ ‖u - ζ‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ ‖ζ‖ / 2 + ‖ζ‖ := by linarith
          _ = 3 / 2 * ‖ζ‖ := by ring
      have h2ζ : 2 * ‖ζ‖ < 1 / ((K : ℝ) + 2) := by
        have h : ‖ζ‖ < 1 / (2 * ((K : ℝ) + 2)) := hζ_dist
        have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
        rw [lt_div_iff₀ (by positivity)] at h
        rw [lt_div_iff₀ hK2]
        linarith
      linarith
    · intro hu0
      subst hu0
      rw [zero_sub, norm_neg] at hu
      linarith
  have hcb_U₀ : Metric.closedBall ζ r ⊆ U₀ := hcb_AK.trans (hA_sub K)
  have hf_cont_cb : ContinuousOn f (Metric.closedBall ζ r) := hf.continuousOn.mono hcb_U₀
  have hint_norm : IntegrableOn (fun u ↦ ‖f u‖) (Metric.ball ζ r) volume :=
    (hf_cont_cb.norm.integrableOn_compact (isCompact_closedBall ζ r)).mono_set
      ball_subset_closedBall
  have hint_sq_ball : IntegrableOn (fun u ↦ ‖f u‖ ^ 2) (Metric.ball ζ r) volume :=
    hsq_int.mono_set (ball_subset_closedBall.trans hcb_U₀)
  have hvol_ball : volume.real (Metric.ball ζ r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr_pos.le,
      ENNReal.toReal_ofReal (sq_nonneg r), ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hmv : (Real.pi * r ^ 2) * ‖f ζ‖ ≤ ∫ u in Metric.ball ζ r, ‖f u‖ ∂volume := by
    have hpos : 0 < volume.real (Metric.ball ζ r) := by rw [hvol_ball]; positivity
    have heq := integral_ball_eq_measureReal_smul volume hf hcb_U₀
    have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hvol_ball] at hnorm
    exact hnorm.symm.trans_le (norm_integral_le_integral_norm _)
  have hpt_amgm : ∀ u : ℂ, r * ‖f u‖ ≤ M / 2 + (r ^ 2 / (2 * M)) * ‖f u‖ ^ 2 := by
    intro u
    have hsq : 0 ≤ (M - r * ‖f u‖) ^ 2 / (2 * M) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : M / 2 + (r ^ 2 / (2 * M)) * ‖f u‖ ^ 2 - r * ‖f u‖ =
        (M - r * ‖f u‖) ^ 2 / (2 * M) := by
      field_simp [hM_pos.ne']
      ring
    linarith
  have : IsFiniteMeasure (volume.restrict (Metric.ball ζ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint_rhs : IntegrableOn (fun u ↦ M / 2 + (r ^ 2 / (2 * M)) * ‖f u‖ ^ 2)
      (Metric.ball ζ r) volume :=
    (integrable_const (M / 2)).add (hint_sq_ball.const_mul _)
  have hint_le : r * ∫ u in Metric.ball ζ r, ‖f u‖ ∂volume ≤
      (Real.pi * r ^ 2) * (M / 2) +
        (r ^ 2 / (2 * M)) * ∫ u in Metric.ball ζ r, ‖f u‖ ^ 2 ∂volume := by
    calc r * ∫ u in Metric.ball ζ r, ‖f u‖ ∂volume
        = ∫ u in Metric.ball ζ r, r * ‖f u‖ ∂volume := (integral_const_mul r _).symm
      _ ≤ ∫ u in Metric.ball ζ r, (M / 2 + (r ^ 2 / (2 * M)) * ‖f u‖ ^ 2) ∂volume :=
          integral_mono (hint_norm.const_mul r) hint_rhs hpt_amgm
      _ = (∫ _u in Metric.ball ζ r, (M / 2) ∂volume) +
            (r ^ 2 / (2 * M)) * ∫ u in Metric.ball ζ r, ‖f u‖ ^ 2 ∂volume := by
          rw [integral_add (integrable_const _) (hint_sq_ball.const_mul _), integral_const_mul]
      _ = (Real.pi * r ^ 2) * (M / 2) +
            (r ^ 2 / (2 * M)) * ∫ u in Metric.ball ζ r, ‖f u‖ ^ 2 ∂volume := by
          rw [setIntegral_const, smul_eq_mul, hvol_ball]
  have hmono_AK : ∫ u in Metric.ball ζ r, ‖f u‖ ^ 2 ∂volume ≤ ∫ u in A K, ‖f u‖ ^ 2 ∂volume :=
    setIntegral_mono_set (hsq_int.mono_set (hA_sub K))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hu ↦ hcb_AK (ball_subset_closedBall hu))
  have hpir2_pos : 0 < Real.pi * r ^ 2 := by positivity
  have hcoeff_nn : 0 ≤ r ^ 2 / (2 * M) := div_nonneg (sq_nonneg r) (by positivity)
  have hr_f : r * ‖f ζ‖ ≤ M / 2 + (1 / (2 * Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume := by
    have h1 : (Real.pi * r ^ 2) * (r * ‖f ζ‖) ≤
        (Real.pi * r ^ 2) * (M / 2 + (1 / (2 * Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume) := by
      calc (Real.pi * r ^ 2) * (r * ‖f ζ‖)
          = r * ((Real.pi * r ^ 2) * ‖f ζ‖) := by ring
        _ ≤ r * ∫ u in Metric.ball ζ r, ‖f u‖ ∂volume :=
            mul_le_mul_of_nonneg_left hmv hr_pos.le
        _ ≤ (Real.pi * r ^ 2) * (M / 2) +
              (r ^ 2 / (2 * M)) * ∫ u in Metric.ball ζ r, ‖f u‖ ^ 2 ∂volume := hint_le
        _ ≤ (Real.pi * r ^ 2) * (M / 2) +
              (r ^ 2 / (2 * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume :=
            add_le_add_right (mul_le_mul_of_nonneg_left hmono_AK hcoeff_nn) _
        _ = (Real.pi * r ^ 2) *
              (M / 2 + (1 / (2 * Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume) := by
            field_simp [Real.pi_pos.ne', hM_pos.ne']
    exact le_of_mul_le_mul_left h1 hpir2_pos
  have h2r : ‖ζ‖ * ‖f ζ‖ < ε := by
    have h2 : ‖ζ‖ * ‖f ζ‖ = 2 * (r * ‖f ζ‖) := by simp [r]; ring
    have hbound : (1 / (Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume < ε / 2 := by
      rw [one_div_mul_eq_div, div_lt_iff₀' (by positivity)]
      exact hint_K
    calc ‖ζ‖ * ‖f ζ‖ = 2 * (r * ‖f ζ‖) := h2
      _ ≤ 2 * (M / 2 + (1 / (2 * Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_left hr_f zero_le_two
      _ = M + (1 / (Real.pi * M)) * ∫ u in A K, ‖f u‖ ^ 2 ∂volume := by
          field_simp [Real.pi_pos.ne', hM_pos.ne']
      _ < ε / 2 + ε / 2 := by dsimp only [M]; linarith
      _ = ε := add_halves ε
  simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h2r

/-- **Removable $L^2$ singularity on the punctured unit disc**: every holomorphic $L^2$ function on
$\mathbb{D} \setminus \{0\}$ extends across $0$ to a holomorphic $L^2$ function on $\mathbb{D}$. -/
theorem exists_differentiableOn_ball_of_punctured_memLp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1 \ {0}))
    (hfm : MemLp f 2 (volume.restrict (Metric.ball (0 : ℂ) 1 \ {0}))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      MemLp F 2 (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, F ζ = f ζ := by
  let F : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hlim := tendsto_norm_mul_nhdsWithin_zero_of_punctured_memLp hf hfm
  have hlim0 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ * ‖f 0‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using
      (((continuous_norm (E := ℂ)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).mul_const ‖f 0‖
  have hsum : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ * ‖f ζ‖ + ‖ζ‖ * ‖f 0‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using hlim.add hlim0
  have ho : (fun ζ : ℂ ↦ f ζ - f 0) =o[𝓝[≠] (0 : ℂ)] (fun ζ : ℂ ↦ (ζ - 0)⁻¹) := by
    rw [isLittleO_iff]
    intro c hc
    have hlt := (Tendsto.eventually_lt_const hc hsum)
    filter_upwards [hlt, self_mem_nhdsWithin] with ζ hζ hζ_ne
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    rw [sub_zero, norm_inv]
    have hprod : ‖ζ‖ * ‖f ζ - f 0‖ ≤ c :=
      calc ‖ζ‖ * ‖f ζ - f 0‖ ≤ ‖ζ‖ * (‖f ζ‖ + ‖f 0‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hζ_pos.le
        _ = ‖ζ‖ * ‖f ζ‖ + ‖ζ‖ * ‖f 0‖ := mul_add _ _ _
        _ ≤ c := hζ.le
    calc ‖f ζ - f 0‖ = (‖ζ‖ * ‖f ζ - f 0‖) * ‖ζ‖⁻¹ := by field_simp [hζ_pos.ne']
      _ ≤ c * ‖ζ‖⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hζ_pos.le)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_update_limUnder_of_isLittleO
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hf ho
  have hF_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, F ζ = f ζ :=
    fun ζ hζ ↦ Function.update_of_ne hζ.2 _ _
  have hF_memLp : MemLp F 2 (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    rw [← volume_restrict_punctured_ball_unit]
    refine hfm.ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton 0))] with
      ζ hζ using (hF_eq ζ hζ).symm
  exact ⟨F, hF_diff, hF_memLp, hF_eq⟩

/-- **Planar punctured unit-disc Bergman kernel**: for all
$z, w \in \mathbb{D} \setminus \{0\} = B(0, 1) \setminus \{0\} \subset \mathbb{C}$,
$K_{\mathbb{D} \setminus \{0\}}(z, w) = \frac{1}{\pi (1 - z \overline{w})^2}$. -/
theorem bergmanKernel_punctured_ball_unit {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) (hw : w ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    bergmanKernel volume (Metric.ball (0 : ℂ) 1 \ {0}) z w =
      1 / ((Real.pi : ℂ) * (1 - z * conj w) ^ 2) := by
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hU₀ : IsOpen U₀ := isOpen_ball.sdiff isClosed_singleton
  let g : ℂ → ℂ := fun ζ ↦ bergmanKernel volume (Metric.ball (0 : ℂ) 1) ζ w
  have hg_diff : DifferentiableOn ℂ g U₀ :=
    (differentiableOn_bergmanKernel_left (μ := volume) isOpen_ball hw.1).mono sdiff_subset
  have hg_memLp : MemLp g 2 (volume.restrict U₀) := by
    rw [volume_restrict_punctured_ball_unit]
    exact memLp_bergmanKernel_left (μ := volume) isOpen_ball hw.1
  have heq := eq_bergmanKernel_of_reproducing hU₀ hw hg_diff hg_memLp
    (fun f hf hfm ↦ by
      obtain ⟨F, hF_diff, hF_memLp, hF_eq⟩ := exists_differentiableOn_ball_of_punctured_memLp hf hfm
      have hcongr : ∫ x in U₀, conj (g x) * f x ∂volume =
          ∫ x in U₀, bergmanKernel volume (Metric.ball (0 : ℂ) 1) w x * F x ∂volume :=
        setIntegral_congr_fun hU₀.measurableSet fun x hx ↦ by
          dsimp only [g]
          rw [← bergmanKernel_conj_symm, hF_eq x hx]
      rw [hcongr]
      change ∫ x, bergmanKernel volume (Metric.ball (0 : ℂ) 1) w x * F x ∂(volume.restrict U₀) =
        f w
      rw [volume_restrict_punctured_ball_unit,
        integral_bergmanKernel_mul_eq isOpen_ball hw.1 hF_diff hF_memLp, hF_eq w hw])
    z hz
  rw [heq]
  exact bergmanKernel_ball_unit hz.1 hw.1

end PuncturedUnitDisc

/-! ### 4. Unit polydisc and mixed disc/punctured-disc product Bergman kernels -/

section PolydiscBergman

/-- The open unit polydisc $\mathbb{D}^n = \{z \in \mathbb{C}^n : \forall j,\; \|z_j\| < 1\}$ in
`EuclideanSpace ℂ (Fin n)`. -/
def unitPolydisc (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ j, ‖z j‖ < 1}

theorem unitPolydisc_def (n : ℕ) : unitPolydisc n = {z | ∀ j, ‖z j‖ < 1} := by rfl

@[simp, grind =]
theorem mem_unitPolydisc_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ unitPolydisc n ↔ ∀ j, ‖z j‖ < 1 := by rfl

/-- The open unit polydisc `unitPolydisc n` is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_unitPolydisc (n : ℕ) : IsOpen (unitPolydisc n) := by
  have heq : unitPolydisc n = ⋂ j : Fin n, (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) ⁻¹'
      Metric.ball (0 : ℂ) 1 := by ext z; simp [mem_unitPolydisc_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ball.preimage (PiLp.continuous_apply 2 _ j)

/-- For the identity matrix $I_n$, $\mathcal{U}_{I_n}$ coincides with `unitPolydisc n`. -/
theorem monomialPolyhedron_one_eq_unitPolydisc (n : ℕ) :
    monomialPolyhedron (1 : Matrix (Fin n) (Fin n) ℤ) = unitPolydisc n := by
  rw [monomialPolyhedron_one, unitPolydisc_def]

/-- **Mixed disc / punctured-disc product Bergman kernel**: for any family `U : Fin n → Set ℂ`
whose factors are each either $\mathbb{D}$ or $\mathbb{D} \setminus \{0\}$, the Bergman kernel of
$\Omega = \{x \in \mathbb{C}^n : \forall j,\; x_j \in U_j\}$ is given by
$\frac{1}{\pi^n} \prod_{j=1}^n \frac{1}{(1 - z_j \overline{w_j})^2}$. -/
theorem bergmanKernel_mixedPolydisc {n : ℕ} {U : Fin n → Set ℂ}
    (hU : ∀ j, U j = Metric.ball (0 : ℂ) 1 ∨ U j = Metric.ball (0 : ℂ) 1 \ {0})
    {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j})
    (hw : w ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j}) :
    bergmanKernel volume {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j} z w =
      (1 / (Real.pi : ℂ) ^ n) * ∏ j : Fin n, (1 / (1 - z j * conj (w j)) ^ 2) := by
  have hU_open : ∀ j, IsOpen (U j) := fun j ↦ by
    rcases hU j with hj | hj <;> rw [hj]
    exacts [isOpen_ball, isOpen_ball.sdiff isClosed_singleton]
  rw [← piLpMeasure_volume_eq_volume n,
    bergmanKernel_piLp (fun _ : Fin n ↦ (volume : Measure ℂ)) hU_open hz hw]
  have hfac : ∀ j : Fin n, bergmanKernel volume (U j) (z j) (w j) =
      (1 / (Real.pi : ℂ)) * (1 / (1 - z j * conj (w j)) ^ 2) := fun j ↦ by
    have hval : bergmanKernel volume (U j) (z j) (w j) =
        1 / ((Real.pi : ℂ) * (1 - z j * conj (w j)) ^ 2) := by
      rcases hU j with hj | hj
      · exact (congrArg (fun S ↦ bergmanKernel volume S (z j) (w j)) hj).trans
          (bergmanKernel_ball_unit (hj ▸ hz j) (hj ▸ hw j))
      · exact (congrArg (fun S ↦ bergmanKernel volume S (z j) (w j)) hj).trans
          (bergmanKernel_punctured_ball_unit (hj ▸ hz j) (hj ▸ hw j))
    rw [hval, one_div_mul_one_div]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div_pow]

/-- **Unit-polydisc Bergman kernel**: for all $z, w \in \mathbb{D}^n$,
$K_{\mathbb{D}^n}(z, w) = \frac{1}{\pi^n} \prod_{j=1}^n \frac{1}{(1 - z_j \overline{w_j})^2}$. -/
theorem bergmanKernel_unitPolydisc {n : ℕ} {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    bergmanKernel volume (unitPolydisc n) z w =
      (1 / (Real.pi : ℂ) ^ n) * ∏ j : Fin n, (1 / (1 - z j * conj (w j)) ^ 2) := by
  have hset : {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ Metric.ball (0 : ℂ) 1} =
      unitPolydisc n := by ext x; simp [mem_unitPolydisc_iff]
  rw [← hset]
  exact bergmanKernel_mixedPolydisc (fun _ ↦ Or.inl rfl)
    (fun j ↦ mem_ball_zero_iff.mpr (hz j)) (fun j ↦ mem_ball_zero_iff.mpr (hw j))

/-- On any product $\Omega = U_1 \times \dots \times U_n$ of unit discs and punctured unit discs,
$K_\Omega(z, w) = K_{\mathbb{D}^n}(z, w)$ for all $z, w \in \Omega$. -/
theorem bergmanKernel_mixedPolydisc_eq_unitPolydisc {n : ℕ} {U : Fin n → Set ℂ}
    (hU : ∀ j, U j = Metric.ball (0 : ℂ) 1 ∨ U j = Metric.ball (0 : ℂ) 1 \ {0})
    {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j})
    (hw : w ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j}) :
    bergmanKernel volume {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ U j} z w =
      bergmanKernel volume (unitPolydisc n) z w := by
  have hz_poly : z ∈ unitPolydisc n := fun j ↦ (hU j).elim
    (fun hj ↦ mem_ball_zero_iff.mp (hj ▸ hz j)) (fun hj ↦ mem_ball_zero_iff.mp (hj ▸ hz j).1)
  have hw_poly : w ∈ unitPolydisc n := fun j ↦ (hU j).elim
    (fun hj ↦ mem_ball_zero_iff.mp (hj ▸ hw j)) (fun hj ↦ mem_ball_zero_iff.mp (hj ▸ hw j).1)
  rw [bergmanKernel_mixedPolydisc hU hz hw, bergmanKernel_unitPolydisc hz_poly hw_poly]

end PolydiscBergman

/-! ### 5. Null coordinate hyperplanes and holomorphic finite-covering integrals -/

section CoveringIntegral

/-- The complement $\mathbb{C}^n \setminus (\mathbb{C}^*)^n$ of the complex algebraic torus has
Lebesgue measure zero in `EuclideanSpace ℂ (Fin n)`. -/
theorem volume_compl_complexTorus (n : ℕ) :
    volume ((complexTorus n)ᶜ : Set (EuclideanSpace ℂ (Fin n))) = 0 := by
  have hcompl : ((complexTorus n)ᶜ : Set (EuclideanSpace ℂ (Fin n))) =
      ⋃ k : Fin n, {z : EuclideanSpace ℂ (Fin n) | z k = 0} := by
    ext z
    simp [mem_complexTorus_iff, not_forall]
  rw [hcompl, measure_iUnion_null_iff]
  intro k
  rw [← piLpMeasure_volume_eq_volume n, piLpMeasure_def]
  change ((Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ)).map
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)) {z : EuclideanSpace ℂ (Fin n) | z k = 0}) = 0
  rw [(MeasurableEquiv.toLp 2 (Fin n → ℂ)).map_apply]
  have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℂ)) ⁻¹' {z : EuclideanSpace ℂ (Fin n) | z k = 0} =
      Set.pi univ (fun j : Fin n ↦ if j = k then ({0} : Set ℂ) else univ) := by
    ext x
    simp only [mem_preimage, MeasurableEquiv.toLp_apply, mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx k⟩
    by_cases hjk : j = k <;> simp [hjk, hx]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Restricting Lebesgue `volume` on `EuclideanSpace ℂ (Fin n)` to `S ∩ complexTorus n` coincides
with restricting to `S`. -/
theorem volume_restrict_inter_complexTorus {n : ℕ} (S : Set (EuclideanSpace ℂ (Fin n))) :
    volume.restrict (S ∩ complexTorus n) = volume.restrict S := by
  have hT_null : NullMeasurableSet (complexTorus n) volume := by
    rw [← compl_compl (complexTorus n)]
    exact (NullMeasurableSet.of_null (volume_compl_complexTorus n)).compl
  have hadd := Measure.restrict_inter_add_sdiff₀ S hT_null
  have hsdiff_null : volume (S \ complexTorus n) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (volume_compl_complexTorus n)
  rw [Measure.restrict_zero_set hsdiff_null, add_zero] at hadd
  exact hadd

private lemma exists_countable_sheet_decomposition {n : ℕ}
    {U' V' : Set (EuclideanSpace ℂ (Fin n))} (hU' : IsOpen U') (hV' : IsOpen V')
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ U') (hmaps : MapsTo φ U' V') (hsurj : SurjOn φ U' V')
    (hcov : IsCoveringMap hmaps.restrict)
    (G : Type*) [Group G] [MulAction G (EuclideanSpace ℂ (Fin n))]
    (hcont : ∀ g : G, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ g • x))
    (hG_maps : ∀ g : G, MapsTo (g • ·) U' U')
    (hfib : ∀ x ∈ U', ∀ y ∈ U', φ x = φ y ↔ ∃ g : G, y = g • x)
    (hfree : ∀ g : G, ∀ x ∈ U', g • x = x → g = 1) :
    ∃ (E : ℕ → Set (EuclideanSpace ℂ (Fin n)))
      (S : ℕ → G → Set (EuclideanSpace ℂ (Fin n))),
      (∀ m, MeasurableSet (E m)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ m, E m) = V' ∧
      (∀ m g, MeasurableSet (S m g)) ∧
      (∀ m g, S m g ⊆ U') ∧
      (∀ m g, InjOn φ (S m g)) ∧
      (∀ m g, φ '' S m g = E m) ∧
      (∀ m, Pairwise (Disjoint on S m)) ∧
      Pairwise (Disjoint on fun m ↦ ⋃ g, S m g) ∧
      (⋃ m, ⋃ g, S m g) = U' := by
  let p : U' → V' := hmaps.restrict
  have hlocal : ∀ y : V', ∃ (W O : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen W ∧ IsOpen O ∧ W ⊆ U' ∧ O ⊆ V' ∧ y.1 ∈ O ∧ InjOn φ W ∧ φ '' W = O := by
    intro y
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hsurj y.2
    let u₀ : U' := ⟨x₀, hx₀⟩
    obtain ⟨e, hu₀, hp_eq⟩ := hcov.isLocalHomeomorph u₀
    refine ⟨Subtype.val '' e.source, Subtype.val '' e.target,
      hU'.isOpenMap_subtype_val _ e.open_source,
      hV'.isOpenMap_subtype_val _ e.open_target,
      Subtype.coe_image_subset U' e.source,
      Subtype.coe_image_subset V' e.target, ?_, ?_, ?_⟩
    · refine ⟨e u₀, e.map_source hu₀, ?_⟩
      have hpe : p u₀ = e u₀ := congrFun hp_eq u₀
      exact (congrArg Subtype.val hpe).symm.trans hx₀_eq
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
      have hp12 : e z₁ = e z₂ := by
        rw [← hp_eq]
        exact Subtype.ext heq
      exact congrArg Subtype.val (e.injOn hz₁ hz₂ hp12)
    · ext w
      simp only [mem_image, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, haU, ha_src, rfl⟩, rfl⟩
        have hpa : (⟨φ a, hmaps haU⟩ : V') = e ⟨a, haU⟩ := congrFun hp_eq ⟨a, haU⟩
        have hmem_tgt : (⟨φ a, hmaps haU⟩ : V') ∈ e.target := hpa.symm ▸ e.map_source ha_src
        exact ⟨φ a, hmaps haU, hmem_tgt, rfl⟩
      · rintro ⟨b, hbV, hb_tgt, rfl⟩
        let z : U' := e.symm ⟨b, hbV⟩
        have hz_src : z ∈ e.source := e.map_target hb_tgt
        have hpz : p z = ⟨b, hbV⟩ := (congrFun hp_eq z).trans (e.right_inv hb_tgt)
        exact ⟨z.1, ⟨z.1, z.2, hz_src, rfl⟩, congrArg Subtype.val hpz⟩
  choose W_loc O_loc hW_loc_open hO_loc_open hW_loc_sub hO_loc_sub hy_mem hW_loc_inj hW_loc_img
    using hlocal
  have hO_union : (⋃ y : V', O_loc y) = V' :=
    (iUnion_subset fun y ↦ hO_loc_sub y).antisymm fun v hv ↦
      mem_iUnion.mpr ⟨⟨v, hv⟩, hy_mem ⟨v, hv⟩⟩
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable O_loc hO_loc_open
  have hseq : ∃ (W_seq B : ℕ → Set (EuclideanSpace ℂ (Fin n))),
      (∀ m, IsOpen (W_seq m)) ∧ (∀ m, IsOpen (B m)) ∧
      (∀ m, W_seq m ⊆ U') ∧ (∀ m, B m ⊆ V') ∧
      (∀ m, InjOn φ (W_seq m)) ∧ (∀ m, φ '' W_seq m = B m) ∧
      (⋃ m, B m) = V' := by
    rcases T.eq_empty_or_nonempty with rfl | hT_ne
    · have hV_empty : V' = ∅ := by simpa [hO_union] using hT_union.symm
      exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ isOpen_empty,
        fun _ ↦ empty_subset _, fun _ ↦ empty_subset _, fun _ ↦ injOn_empty _,
        fun _ ↦ image_empty _, by simp [hV_empty]⟩
    · obtain ⟨idx, hidx⟩ := hT_count.exists_eq_range hT_ne
      refine ⟨fun m ↦ W_loc (idx m), fun m ↦ O_loc (idx m),
        fun m ↦ hW_loc_open (idx m), fun m ↦ hO_loc_open (idx m),
        fun m ↦ hW_loc_sub (idx m), fun m ↦ hO_loc_sub (idx m),
        fun m ↦ hW_loc_inj (idx m), fun m ↦ hW_loc_img (idx m), ?_⟩
      rw [← hO_union, ← hT_union, hidx, biUnion_range]
  obtain ⟨W_seq, B, hW_open, hB_open, hW_sub, hB_sub, hW_inj, hW_img, hB_union⟩ := hseq
  let E : ℕ → Set (EuclideanSpace ℂ (Fin n)) := disjointed B
  have hE_meas : ∀ m, MeasurableSet (E m) :=
    MeasurableSet.disjointed fun m ↦ (hB_open m).measurableSet
  have hE_disj : Pairwise (Disjoint on E) := disjoint_disjointed B
  have hE_union : (⋃ m, E m) = V' := iUnion_disjointed.trans hB_union
  have hE_sub_B : ∀ m, E m ⊆ B m := fun m ↦ disjointed_subset B m
  have hφ_smul : ∀ g : G, ∀ x ∈ U', φ (g • x) = φ x := fun g x hx ↦
    ((hfib x hx (g • x) (hG_maps g hx)).mpr ⟨g, rfl⟩).symm
  let S : ℕ → G → Set (EuclideanSpace ℂ (Fin n)) :=
    fun m g ↦ ((g⁻¹ • ·) ⁻¹' W_seq m) ∩ (U' ∩ φ ⁻¹' E m)
  have hU_pre_meas : ∀ m, MeasurableSet (U' ∩ φ ⁻¹' E m) := by
    intro m
    let φU : U' → EuclideanSpace ℂ (Fin n) := U'.domRestrict φ
    have hφU_cont : Continuous φU := hφ.continuousOn.domRestrict
    have hpre_eq : Subtype.val '' (φU ⁻¹' E m) = U' ∩ φ ⁻¹' E m := by
      ext x
      simp only [mem_image, Subtype.exists, mem_preimage, mem_inter_iff, φU]
      exact ⟨fun ⟨a, haU, haE, hax⟩ ↦ hax ▸ ⟨haU, haE⟩, fun ⟨hxU, hxE⟩ ↦ ⟨x, hxU, hxE, rfl⟩⟩
    rw [← hpre_eq]
    exact (MeasurableEmbedding.subtype_coe hU'.measurableSet).measurableSet_image.mpr
      ((hE_meas m).preimage hφU_cont.measurable)
  have hS_meas : ∀ m g, MeasurableSet (S m g) := fun m g ↦
    ((hW_open m).preimage (hcont g⁻¹)).measurableSet.inter (hU_pre_meas m)
  have hS_sub : ∀ m g, S m g ⊆ U' := fun _ _ _ hx ↦ hx.2.1
  have hS_inj : ∀ m g, InjOn φ (S m g) := by
    intro m g x₁ hx₁ x₂ hx₂ heq
    have hs₁ : g⁻¹ • x₁ ∈ W_seq m := hx₁.1
    have hs₂ : g⁻¹ • x₂ ∈ W_seq m := hx₂.1
    have heq' : φ (g⁻¹ • x₁) = φ (g⁻¹ • x₂) := by
      rw [hφ_smul g⁻¹ x₁ hx₁.2.1, hφ_smul g⁻¹ x₂ hx₂.2.1, heq]
    have hsmul_eq : g⁻¹ • x₁ = g⁻¹ • x₂ := hW_inj m hs₁ hs₂ heq'
    calc x₁ = g • (g⁻¹ • x₁) := (smul_inv_smul g x₁).symm
      _ = g • (g⁻¹ • x₂) := by rw [hsmul_eq]
      _ = x₂ := smul_inv_smul g x₂
  have hS_img : ∀ m g, φ '' S m g = E m := by
    intro m g
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2) fun y hy ↦ ?_
    have hyB : y ∈ φ '' W_seq m := by rw [hW_img m]; exact hE_sub_B m hy
    obtain ⟨s, hsW, rfl⟩ := hyB
    have hsU : s ∈ U' := hW_sub m hsW
    refine ⟨g • s, ⟨by simp [inv_smul_smul, hsW], hG_maps g hsU, ?_⟩, hφ_smul g s hsU⟩
    change φ (g • s) ∈ E m
    rw [hφ_smul g s hsU]
    exact hy
  have hS_disj_G : ∀ m, Pairwise (Disjoint on S m) := by
    intro m g₁ g₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hs₁ : g₁⁻¹ • x ∈ W_seq m := hx₁.1
    have hs₂ : g₂⁻¹ • x ∈ W_seq m := hx₂.1
    have heq' : φ (g₁⁻¹ • x) = φ (g₂⁻¹ • x) := by
      rw [hφ_smul g₁⁻¹ x hx₁.2.1, hφ_smul g₂⁻¹ x hx₂.2.1]
    have hsmul_eq : g₁⁻¹ • x = g₂⁻¹ • x := hW_inj m hs₁ hs₂ heq'
    have hfix : (g₂ * g₁⁻¹) • x = x := by
      rw [mul_smul, hsmul_eq, smul_inv_smul]
    exact (mul_inv_eq_one.mp (hfree (g₂ * g₁⁻¹) x hx₁.2.1 hfix)).symm
  have hS_disj_N : Pairwise (Disjoint on fun m ↦ ⋃ g, S m g) := by
    intro m₁ m₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨g₁, hg₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨g₂, hg₂⟩ := mem_iUnion.mp hx₂
    exact disjoint_left.mp (hE_disj hne) hg₁.2.2 hg₂.2.2
  have hS_union : (⋃ m, ⋃ g, S m g) = U' := by
    refine (iUnion_subset fun m ↦ iUnion_subset fun g ↦ hS_sub m g).antisymm fun x hx ↦ ?_
    have hφx : φ x ∈ ⋃ m, E m := by rw [hE_union]; exact hmaps hx
    obtain ⟨m, hmE⟩ := mem_iUnion.mp hφx
    have hφxB : φ x ∈ φ '' W_seq m := by rw [hW_img m]; exact hE_sub_B m hmE
    obtain ⟨s, hsW, hs_eq⟩ := hφxB
    obtain ⟨g, rfl⟩ := (hfib s (hW_sub m hsW) x hx).mp hs_eq
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨g, ⟨by simp [inv_smul_smul, hsW], hx, hmE⟩⟩⟩
  exact ⟨E, S, hE_meas, hE_disj, hE_union, hS_meas, hS_sub, hS_inj, hS_img,
    hS_disj_G, hS_disj_N, hS_union⟩

private lemma abs_det_fderiv_real_eq_norm_sq' {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {x : EuclideanSpace ℂ (Fin n)} (hd : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ φ x).det| = ‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- **Holomorphic finite-covering Lebesgue integral formula**: if $\varphi : U' \to V'$ is a
surjective holomorphic covering map between open subsets of `EuclideanSpace ℂ (Fin n)` whose fibers
are the orbits of a free continuous action of a finite group $G$ on $U'$, then for every
$F : \mathbb{C}^n \to [0, \infty]$,
$|G| \int_{V'} F(y)\, dy = \int_{U'} \|\det d\varphi_x\|^2 F(\varphi(x))\, dx$. -/
theorem setLIntegral_covering_eq {n : ℕ} {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU' : IsOpen U') (hV' : IsOpen V')
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ U') (hmaps : MapsTo φ U' V') (hsurj : SurjOn φ U' V')
    (hcov : IsCoveringMap hmaps.restrict)
    (G : Type*) [Group G] [Fintype G] [MulAction G (EuclideanSpace ℂ (Fin n))]
    (hcont : ∀ g : G, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ g • x))
    (hG_maps : ∀ g : G, MapsTo (g • ·) U' U')
    (hfib : ∀ x ∈ U', ∀ y ∈ U', φ x = φ y ↔ ∃ g : G, y = g • x)
    (hfree : ∀ g : G, ∀ x ∈ U', g • x = x → g = 1)
    (F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    (Fintype.card G : ℝ≥0∞) * ∫⁻ y in V', F y ∂volume =
      ∫⁻ x in U', ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2) * F (φ x)
        ∂volume := by
  obtain ⟨E, S, hE_meas, hE_disj, hE_union, hS_meas, hS_sub, hS_inj, hS_img,
    hS_disj_G, hS_disj_N, hS_union⟩ :=
    exists_countable_sheet_decomposition hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree
  have hsheet : ∀ (m : ℕ) (g : G),
      ∫⁻ x in S m g,
          ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2) * F (φ x) ∂volume =
        ∫⁻ y in E m, F y ∂volume := by
    intro m g
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hS_meas m g)
      (fun x hx ↦ ((hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx))).restrictScalars ℝ
        |>.hasFDerivAt.hasFDerivWithinAt)) (hS_inj m g) F
    rw [hS_img m g] at hjac
    rw [hjac]
    refine setLIntegral_congr_fun (hS_meas m g) fun x hx ↦ ?_
    rw [abs_det_fderiv_real_eq_norm_sq' (hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx)))]
  have hUm_meas : ∀ m, MeasurableSet (⋃ g, S m g) :=
    fun m ↦ MeasurableSet.iUnion fun g ↦ hS_meas m g
  rw [← hS_union, lintegral_iUnion hUm_meas hS_disj_N]
  have hsum_G : ∀ m : ℕ,
      ∫⁻ x in ⋃ g, S m g,
          ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2) * F (φ x) ∂volume =
        (Fintype.card G : ℝ≥0∞) * ∫⁻ y in E m, F y ∂volume := by
    intro m
    rw [lintegral_iUnion (hS_meas m) (hS_disj_G m), tsum_fintype]
    simp_rw [hsheet m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsum_G, ENNReal.tsum_mul_left, ← lintegral_iUnion hE_meas hE_disj, hE_union]

/-- **Holomorphic finite-covering integrability equivalence**: under the hypotheses of
`setLIntegral_covering_eq`, `H : EuclideanSpace ℂ (Fin n) → ℂ` is integrable on `V'` if and
only if `x ↦ (‖det dφ_x‖^2 : ℂ) * H (φ x)` is integrable on `U'`. -/
theorem integrableOn_covering_iff {n : ℕ} {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU' : IsOpen U') (hV' : IsOpen V')
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ U') (hmaps : MapsTo φ U' V') (hsurj : SurjOn φ U' V')
    (hcov : IsCoveringMap hmaps.restrict)
    (G : Type*) [Group G] [Finite G] [MulAction G (EuclideanSpace ℂ (Fin n))]
    (hcont : ∀ g : G, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ g • x))
    (hG_maps : ∀ g : G, MapsTo (g • ·) U' U')
    (hfib : ∀ x ∈ U', ∀ y ∈ U', φ x = φ y ↔ ∃ g : G, y = g • x)
    (hfree : ∀ g : G, ∀ x ∈ U', g • x = x → g = 1)
    (H : EuclideanSpace ℂ (Fin n) → ℂ) :
    IntegrableOn H V' volume ↔
      IntegrableOn
        (fun x ↦ ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) * H (φ x))
        U' volume := by
  let _ := Fintype.ofFinite G
  let P : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun x ↦ ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) * H (φ x)
  obtain ⟨E, S, hE_meas, _, hE_union, hS_meas, hS_sub, hS_inj, hS_img, _, _, hS_union⟩ :=
    exists_countable_sheet_decomposition hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree
  have hsheet_iff : ∀ (m : ℕ) (g : G),
      IntegrableOn H (E m) volume ↔ IntegrableOn P (S m g) volume :=
    fun m g ↦ by
      have hjac := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hS_meas m g)
        (fun x hx ↦ ((hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx))).restrictScalars ℝ
          |>.hasFDerivAt.hasFDerivWithinAt)) (hS_inj m g) H
      rw [hS_img m g] at hjac
      refine hjac.trans (integrableOn_congr_fun (fun x hx ↦ ?_) (hS_meas m g))
      dsimp only [P]
      rw [abs_det_fderiv_real_eq_norm_sq' (hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx))),
        real_smul]
  have hlin : (Fintype.card G : ℝ≥0∞) * ∫⁻ y in V', ‖H y‖ₑ ∂volume =
      ∫⁻ x in U', ‖P x‖ₑ ∂volume := by
    rw [setLIntegral_covering_eq hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree
      (fun y ↦ ‖H y‖ₑ)]
    refine setLIntegral_congr_fun hU'.measurableSet fun x _ ↦ ?_
    calc ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2) * ‖H (φ x)‖ₑ
        = ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2) *
            ENNReal.ofReal ‖H (φ x)‖ := by rw [ofReal_norm]
      _ = ENNReal.ofReal (‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 * ‖H (φ x)‖) :=
            (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ = ENNReal.ofReal ‖P x‖ := by
            dsimp only [P]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖P x‖ₑ := ofReal_norm (P x)
  have hfin_iff : HasFiniteIntegral H (volume.restrict V') ↔
      HasFiniteIntegral P (volume.restrict U') := by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · change ∫⁻ x in U', ‖P x‖ₑ ∂volume < ⊤
      rw [← hlin]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h1
    · change ∫⁻ y in V', ‖H y‖ₑ ∂volume < ⊤
      have h1le : (1 : ℝ≥0∞) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
      calc ∫⁻ y in V', ‖H y‖ₑ ∂volume
          = 1 * ∫⁻ y in V', ‖H y‖ₑ ∂volume := (one_mul _).symm
        _ ≤ (Fintype.card G : ℝ≥0∞) * ∫⁻ y in V', ‖H y‖ₑ ∂volume := by gcongr
        _ = ∫⁻ x in U', ‖P x‖ₑ ∂volume := hlin
        _ < ⊤ := h2
  refine ⟨fun hH ↦ ⟨?_, hfin_iff.mp hH.2⟩, fun hP ↦ ⟨?_, hfin_iff.mpr hP.2⟩⟩
  · have hmeas_S : ∀ p : ℕ × G, AEStronglyMeasurable P (volume.restrict (S p.1 p.2)) := fun p ↦ by
      have hEm : IntegrableOn H (E p.1) volume :=
        hH.mono_set (hE_union ▸ subset_iUnion E p.1)
      exact ((hsheet_iff p.1 p.2).mp hEm).1
    have hU_eq : U' = ⋃ p : ℕ × G, S p.1 p.2 := by
      rw [← hS_union]
      ext x
      simp [Prod.exists]
    rw [hU_eq]
    exact AEStronglyMeasurable.iUnion hmeas_S
  · have hmeas_E : ∀ m : ℕ, AEStronglyMeasurable H (volume.restrict (E m)) := fun m ↦ by
      have hSm : IntegrableOn P (S m 1) volume := hP.mono_set (hS_sub m 1)
      exact ((hsheet_iff m 1).mpr hSm).1
    rw [← hE_union]
    exact AEStronglyMeasurable.iUnion hmeas_E

/-- **Holomorphic finite-covering Bochner integral formula**: under the hypotheses of
`setLIntegral_covering_eq`, for every `H : EuclideanSpace ℂ (Fin n) → ℂ` integrable on `V'`,
$|G| \int_{V'} H(y)\, dy = \int_{U'} \|\det d\varphi_x\|^2 H(\varphi(x))\, dx$. -/
theorem setIntegral_covering_eq {n : ℕ} {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU' : IsOpen U') (hV' : IsOpen V')
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ U') (hmaps : MapsTo φ U' V') (hsurj : SurjOn φ U' V')
    (hcov : IsCoveringMap hmaps.restrict)
    (G : Type*) [Group G] [Fintype G] [MulAction G (EuclideanSpace ℂ (Fin n))]
    (hcont : ∀ g : G, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ g • x))
    (hG_maps : ∀ g : G, MapsTo (g • ·) U' U')
    (hfib : ∀ x ∈ U', ∀ y ∈ U', φ x = φ y ↔ ∃ g : G, y = g • x)
    (hfree : ∀ g : G, ∀ x ∈ U', g • x = x → g = 1)
    {H : EuclideanSpace ℂ (Fin n) → ℂ} (hH : IntegrableOn H V' volume) :
    (Fintype.card G : ℂ) * ∫ y in V', H y ∂volume =
      ∫ x in U', ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) * H (φ x)
        ∂volume := by
  let P : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun x ↦ ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) * H (φ x)
  have hP : IntegrableOn P U' volume :=
    (integrableOn_covering_iff hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree H).mp hH
  obtain ⟨E, S, hE_meas, hE_disj, hE_union, hS_meas, hS_sub, hS_inj, hS_img,
    hS_disj_G, hS_disj_N, hS_union⟩ :=
    exists_countable_sheet_decomposition hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree
  have hsheet : ∀ (m : ℕ) (g : G), ∫ x in S m g, P x ∂volume = ∫ y in E m, H y ∂volume :=
    fun m g ↦ by
      have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume (hS_meas m g)
        (fun x hx ↦ ((hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx))).restrictScalars ℝ
          |>.hasFDerivAt.hasFDerivWithinAt)) (hS_inj m g) H
      rw [hS_img m g] at hjac; rw [hjac]
      refine setIntegral_congr_fun (hS_meas m g) fun x hx ↦ ?_
      dsimp only [P]
      rw [abs_det_fderiv_real_eq_norm_sq' (hφ.differentiableAt (hU'.mem_nhds (hS_sub m g hx))),
        real_smul]
  have hUm_meas : ∀ m, MeasurableSet (⋃ g, S m g) :=
    fun m ↦ MeasurableSet.iUnion fun g ↦ hS_meas m g
  have hsum_G : ∀ m : ℕ,
      ∫ x in ⋃ g, S m g, P x ∂volume = (Fintype.card G : ℂ) * ∫ y in E m, H y ∂volume := fun m ↦ by
    rw [integral_iUnion_fintype (hS_meas m) (hS_disj_G m) (fun g ↦ hP.mono_set (hS_sub m g))]
    simp_rw [hsheet m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hhasSum_E : HasSum (fun m : ℕ ↦ ∫ y in E m, H y ∂volume) (∫ y in V', H y ∂volume) :=
    hE_union ▸ hasSum_integral_iUnion hE_meas hE_disj (hE_union.symm ▸ hH)
  have hhasSum_U : HasSum (fun m : ℕ ↦ ∫ x in ⋃ g, S m g, P x ∂volume) (∫ x in U', P x ∂volume) :=
    hS_union ▸ hasSum_integral_iUnion hUm_meas hS_disj_N (hS_union.symm ▸ hP)
  have hhasSum_mul : HasSum (fun m : ℕ ↦ (Fintype.card G : ℂ) * ∫ y in E m, H y ∂volume)
      ((Fintype.card G : ℂ) * ∫ y in V', H y ∂volume) := hhasSum_E.mul_left (Fintype.card G : ℂ)
  simp_rw [← hsum_G] at hhasSum_mul
  exact hhasSum_mul.unique hhasSum_U

/-- **Holomorphic finite-covering $L^2$ pullback**: under the hypotheses of
`setLIntegral_covering_eq`, if $h : \mathbb{C}^n \to \mathbb{C}$ is holomorphic and $L^2$ on
$V'$, then $x \mapsto h(\varphi(x)) \det d\varphi_x$ belongs to $L^2(\mathrm{volume}|_{U'})$. -/
theorem memLp_pullback_covering {n : ℕ} {U' V' : Set (EuclideanSpace ℂ (Fin n))}
    (hU' : IsOpen U') (hV' : IsOpen V')
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ U') (hmaps : MapsTo φ U' V') (hsurj : SurjOn φ U' V')
    (hcov : IsCoveringMap hmaps.restrict)
    (G : Type*) [Group G] [Finite G] [MulAction G (EuclideanSpace ℂ (Fin n))]
    (hcont : ∀ g : G, Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ g • x))
    (hG_maps : ∀ g : G, MapsTo (g • ·) U' U')
    (hfib : ∀ x ∈ U', ∀ y ∈ U', φ x = φ y ↔ ∃ g : G, y = g • x)
    (hfree : ∀ g : G, ∀ x ∈ U', g • x = x → g = 1)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : DifferentiableOn ℂ h V')
    (hm : MemLp h 2 (volume.restrict V')) :
    MemLp (fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap) 2
      (volume.restrict U') := by
  let J : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap
  have hJd : DifferentiableOn ℂ J U' := fun x hx ↦ by
    have hc2 : ContDiffAt ℂ 2 φ x :=
      (hφ.contDiffOn_of_finiteDimensional hU').contDiffAt (hU'.mem_nhds hx)
    exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))
      (r := 1)).differentiable one_ne_zero (fderiv ℂ φ x)).comp x
      ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)).differentiableWithinAt
  let P : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ h (φ x) * J x
  have hPm : AEStronglyMeasurable P (volume.restrict U') :=
    ((hh.comp hφ hmaps).mul hJd).continuousOn.aestronglyMeasurable hU'.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hPm]
  have hsq_V : IntegrableOn (fun y ↦ ((‖h y‖ ^ 2 : ℝ) : ℂ)) V' volume :=
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).ofReal
  have hsq_U := (integrableOn_covering_iff hU' hV' hφ hmaps hsurj hcov G hcont hG_maps hfib hfree
    (fun y ↦ ((‖h y‖ ^ 2 : ℝ) : ℂ))).mp hsq_V
  have hre : IntegrableOn
      (fun x ↦ Complex.reCLM ((((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) *
        ((‖h (φ x)‖ ^ 2 : ℝ) : ℂ)))) U' volume := Complex.reCLM.integrable_comp hsq_U
  refine hre.congr_fun (fun x _ ↦ ?_) hU'.measurableSet
  dsimp only [P, J]; rw [Complex.reCLM_apply, ← ofReal_mul, ofReal_re, norm_mul, mul_pow, mul_comm]

end CoveringIntegral

end Papers.arxiv_2308_05834
