module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Formalization Notes Counterexamples for DSM-DL (`arXiv:2305.00250`)

Formalizes counterexamples under standard Lean axioms for two discrepancies in
`dl_dsm27april23.tex` (`arXiv:2305.00250`):

1. **Boundary single-layer potential non-injectivity at Dirichlet eigenvalues** (Theorem 1 proof,
   `dl_dsm27april23.tex:176-180`): we prove Archimedes' hat-box theorem on `𝕊² ⊂ ℝ³`
   (`integral_uniformSphereMeasure_three_coord`), sphere-transitive Householder reflections
   (`exists_linearIsometryEquiv_sphere_eq`), and an exact formula for the constant-density
   single-layer integral on `∂B(0, R) ⊂ ℝ³` (`integral_star_freeSpaceGreen_three_sphere`),
   exhibiting nonzero `1 ∈ L²(∂B(0, π / k))` in the boundary kernel of both `dsmOperator` and
   `dsmOperatorOutgoing` (`boundary_single_layer_not_injective_dirichlet_eigenvalue`).
2. **3D Green's function sign discrepancy vs. Eqs. (14)–(16)** (`dl_dsm27april23.tex:112,205`):
   the literal Eq. (4) `ℝ³` kernel `freeSpaceGreen 3` carries `-i k |x - y|` rather than the
   outgoing `+i k |x - y|` phase. We refute the stated `O(1 / R²)` outgoing asymptotic
   (`freeSpaceGreen_three_not_outgoing_asymptotic`) and show that for
   `us(y) = (exp(i ‖y‖) / ‖y‖)(1 + i ŷ₀)` at `k = 1`, `Φ^R(±x₀)` converges to the reflected
   far-field limit `Φ^∞(∓x₀)` rather than `C₃ Φ^∞(±x₀)` for any `C₃ : ℝ`
   (`nearFieldIndex_three_not_converge_to_farFieldIndex`).

## Main declarations

* `Papers.arxiv_2305_00250.exists_linearIsometryEquiv_sphere_eq`: Householder reflection
  transitivity on `∂B(0, R) ⊂ ℝ^N`.
* `Papers.arxiv_2305_00250.integral_uniformSphereMeasure_three_coord`: Archimedes' hat-box
  theorem on `𝕊² ⊂ ℝ³`.
* `Papers.arxiv_2305_00250.integral_star_freeSpaceGreen_three_sphere`: exact boundary integral
  of `star (freeSpaceGreen 3 k x ·)` over `∂B(0, R) ⊂ ℝ³`.
* `Papers.arxiv_2305_00250.boundary_single_layer_not_injective_dirichlet_eigenvalue`: failure of
  boundary single-layer potential injectivity on `∂B(0, π / k) ⊂ ℝ³`.
* `Papers.arxiv_2305_00250.freeSpaceGreen_three_not_outgoing_asymptotic`: refutation of the
  outgoing asymptotic expansion for `freeSpaceGreen 3`.
* `Papers.arxiv_2305_00250.nearFieldIndex_three_not_converge_to_farFieldIndex`: refutation of
  `Φ^R(x) → C₃ Φ^∞(x)` for `freeSpaceGreen 3`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`), lines 112, 176–180,
  205, 210–213.

## Formalization Notes

Formalizes both discrepancies documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Sphere-transitive Householder reflections in `ℝ^N` -/

/-- Any two points `v, x ∈ ∂B(0, R) ⊂ ℝ^N` are related by a linear isometry equivalence
`T : Euc N ≃ₗᵢ[ℝ] Euc N` with `T v = x` (Householder reflection across `(v - x)ᗮ`). -/
theorem exists_linearIsometryEquiv_sphere_eq {N : ℕ} {R : ℝ}
    {x v : Euc N} (hx : x ∈ sphere (0 : Euc N) R) (hv : v ∈ sphere (0 : Euc N) R) :
    ∃ T : Euc N ≃ₗᵢ[ℝ] Euc N, T v = x :=
  ⟨Submodule.reflection (ℝ ∙ (v - x))ᗮ, Submodule.reflection_sub
    (by rw [mem_sphere_zero_iff_norm.mp hv, mem_sphere_zero_iff_norm.mp hx])⟩

/-! ### Archimedes' hat-box theorem on `𝕊² ⊂ ℝ³` -/

/-- Linear isometric splitting `Euc 3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc 2)` separating coordinate `0`. -/
private def eucThreeSplit : Euc 3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc 2) where
  toFun x := WithLp.toLp 2 (x 0, !₂[x 1, x 2])
  invFun p := !₂[p.fst, p.snd 0, p.snd 1]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext1 <;> [simp; (ext i; fin_cases i <;> simp)]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext1 <;> [simp; (ext i; fin_cases i <;> simp)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext1 <;> [simp; (ext i; fin_cases i <;> simp)]
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, (!₂[x 1, x 2] : Euc 2))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring

private def eucThreeProdEquiv : Euc 3 ≃ᵐ ℝ × Euc 2 :=
  eucThreeSplit.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ℝ × Euc 2)).symm

private lemma eucThreeProdEquiv_fst (x : Euc 3) : (eucThreeProdEquiv x).1 = x 0 := rfl

private lemma eucThreeProdEquiv_norm_sq (x : Euc 3) :
    ‖x‖ ^ 2 = (eucThreeProdEquiv x).1 ^ 2 + ‖(eucThreeProdEquiv x).2‖ ^ 2 := by
  have h : ‖eucThreeSplit x‖ ^ 2 = ‖x‖ ^ 2 := by rw [eucThreeSplit.norm_map]
  rw [← h, WithLp.prod_norm_sq_eq_of_L2]
  simp [eucThreeProdEquiv, eucThreeSplit, Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_eucThreeProdEquiv :
    MeasurePreserving eucThreeProdEquiv volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp ℝ (Euc 2)).comp eucThreeSplit.measurePreserving

/-- Inner radial change of variables `u = √(x₀² + r²)` on the cylindrical slice at height `x₀`. -/
private lemma inner_cylinder_integral_eq {s : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    (∫ p : Euc 2,
        ({p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧ x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧
          x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s}).indicator (fun _ ↦ (1 : ℝ)) p) =
      (2 * Real.pi) *
        ∫ u in Ioo |x₀| 1, u * s.indicator (fun _ ↦ (1 : ℝ)) (x₀ / u) := by
  let fRad : ℝ → ℝ := fun r ↦
    ({r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧ x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s}).indicator
      (fun _ ↦ (1 : ℝ)) r
  have hae : (fun p : Euc 2 ↦
        ({p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧ x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧
          x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s}).indicator (fun _ ↦ (1 : ℝ)) p) =ᵐ[volume]
      fun p : Euc 2 ↦ fRad ‖p‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc 2))] with p hp
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hnsq_pos : 0 < x₀ ^ 2 + ‖p‖ ^ 2 := by positivity
    have hsqrt_lt : ‖p‖ < √(1 - x₀ ^ 2) ↔ x₀ ^ 2 + ‖p‖ ^ 2 < 1 := by
      rw [Real.lt_sqrt (norm_nonneg p), lt_sub_iff_add_lt']
    dsimp only [fRad]
    by_cases hlt : ‖p‖ < √(1 - x₀ ^ 2)
    · by_cases hs : x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s
      · rw [Set.indicator_of_mem (show p ∈ {p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧
              x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧ x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s} from
            ⟨hnsq_pos, hsqrt_lt.mp hlt, hs⟩),
          Set.indicator_of_mem (show ‖p‖ ∈ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
            x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} from ⟨hp_pos, hlt, hs⟩)]
      · rw [Set.indicator_of_notMem (show p ∉ {p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧
              x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧ x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s} from fun h ↦ hs h.2.2),
          Set.indicator_of_notMem (show ‖p‖ ∉ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
            x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} from fun h ↦ hs h.2.2)]
    · rw [Set.indicator_of_notMem (show p ∉ {p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧
            x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧ x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s} from
          fun h ↦ hlt (hsqrt_lt.mpr h.2.1)),
        Set.indicator_of_notMem (show ‖p‖ ∉ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
          x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} from fun h ↦ hlt h.2.1)]
  rw [integral_congr_ae hae, integral_fun_norm_addHaar (volume : Measure (Euc 2)) fRad]
  have hdim : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
  have hvol : (volume : Measure (Euc 2)).real (ball 0 1) = Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hdim, hvol, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, ← mul_assoc]
  congr 1
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  have h1_sub : 0 < 1 - x₀ ^ 2 := by
    have hpos := mul_pos (sub_pos.mpr hx₀.2) (by linarith [hx₀.1] : 0 < 1 + x₀)
    linarith
  have hsqrt_pos : 0 < √(1 - x₀ ^ 2) := Real.sqrt_pos.mpr h1_sub
  let H : ℝ → ℝ := fun r ↦
    (r / √(x₀ ^ 2 + r ^ 2)) •
      (√(x₀ ^ 2 + r ^ 2) * s.indicator (fun _ ↦ (1 : ℝ)) (x₀ / √(x₀ ^ 2 + r ^ 2)))
  have hIoi_eq : (∫ r in Ioi (0 : ℝ), r * fRad r) = ∫ r in (0 : ℝ)..√(1 - x₀ ^ 2), H r := by
    have hind : ∀ r ∈ Ioi (0 : ℝ), r * fRad r = (Ioo 0 (√(1 - x₀ ^ 2))).indicator H r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hden : 0 < √(x₀ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      by_cases hlt : r < √(1 - x₀ ^ 2)
      · have hmem : r ∈ Ioo 0 (√(1 - x₀ ^ 2)) := ⟨hr_pos, hlt⟩
        rw [Set.indicator_of_mem hmem]
        dsimp only [fRad, H]
        by_cases hsm : x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s
        · rw [Set.indicator_of_mem hsm,
            Set.indicator_of_mem (show r ∈ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
              x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} from ⟨hr_pos, hlt, hsm⟩),
            smul_eq_mul, mul_one, mul_one]
          exact (div_mul_cancel₀ r hden.ne').symm
        · rw [Set.indicator_of_notMem hsm,
            Set.indicator_of_notMem (show r ∉ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
              x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} from fun h ↦ hsm h.2.2),
            smul_eq_mul, mul_zero, mul_zero, mul_zero]
      · have hnot : r ∉ Ioo 0 (√(1 - x₀ ^ 2)) := fun h ↦ hlt h.2
        have hnotf : r ∉ {r : ℝ | 0 < r ∧ r < √(1 - x₀ ^ 2) ∧
            x₀ / √(x₀ ^ 2 + r ^ 2) ∈ s} := fun h ↦ hlt h.2.1
        dsimp only [fRad]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotf, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hsqrt_pos.le]
  rw [hIoi_eq]
  let φ : ℝ → ℝ := fun r ↦ √(x₀ ^ 2 + r ^ 2)
  have hφ_cont : ContinuousOn φ (uIcc 0 (√(1 - x₀ ^ 2))) := by fun_prop
  have hφ_deriv : ∀ r ∈ Ioo (min 0 (√(1 - x₀ ^ 2))) (max 0 (√(1 - x₀ ^ 2))),
      HasDerivAt φ (r / √(x₀ ^ 2 + r ^ 2)) r := by
    intro r hr
    rw [min_eq_left hsqrt_pos.le, max_eq_right hsqrt_pos.le] at hr
    have hpos : x₀ ^ 2 + r ^ 2 ≠ 0 := by have := hr.1; positivity
    convert ((hasDerivAt_pow 2 r).const_add (x₀ ^ 2)).sqrt hpos using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have hφ_nonneg : ∀ r ∈ Ioo (min 0 (√(1 - x₀ ^ 2))) (max 0 (√(1 - x₀ ^ 2))),
      0 ≤ r / √(x₀ ^ 2 + r ^ 2) := by
    intro r hr
    rw [min_eq_left hsqrt_pos.le, max_eq_right hsqrt_pos.le] at hr
    exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun u ↦ u * s.indicator (fun _ ↦ (1 : ℝ)) (x₀ / u)) hφ_cont hφ_deriv hφ_nonneg
  have hφ0 : φ 0 = |x₀| := by simp [φ, Real.sqrt_sq_eq_abs]
  have hφ1 : φ (√(1 - x₀ ^ 2)) = 1 := by
    simp only [φ, Real.sq_sqrt h1_sub.le]
    ring_nf
    exact Real.sqrt_one
  rw [hφ0, hφ1] at hsub
  rw [show (∫ r in (0 : ℝ)..√(1 - x₀ ^ 2), H r) =
      ∫ u in |x₀|..1, u * s.indicator (fun _ ↦ (1 : ℝ)) (x₀ / u) from hsub,
    intervalIntegral.integral_of_le (abs_lt.mpr hx₀).le, integral_Ioc_eq_integral_Ioo]

/-- Real volume of the radial sector `{x ∈ B(0, 1) \ {0} | x 0 / ‖x‖ ∈ s}` in `ℝ³`. -/
private lemma volume_real_sphereSector_three {s : Set ℝ} (hs : MeasurableSet s) :
    volume.real {x : Euc 3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x 0 / ‖x‖ ∈ s} =
      (2 * Real.pi / 3) * volume.real (s ∩ Ioc (-1 : ℝ) 1) := by
  let E : Set (Euc 3) := {x : Euc 3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x 0 / ‖x‖ ∈ s}
  have hE_meas : MeasurableSet E := by
    simp only [E, Set.ofPred_and]
    exact (measurableSet_lt measurable_const (continuous_norm (E := Euc 3)).measurable).inter
      ((measurableSet_lt (continuous_norm (E := Euc 3)).measurable measurable_const).inter
        (hs.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.div
          (continuous_norm (E := Euc 3)).measurable)))
  have hE_sub : E ⊆ ball (0 : Euc 3) 1 := fun _ hx ↦ by simpa [mem_ball_zero_iff] using hx.2.1
  let S : Set (ℝ × Euc 2) := {q | 0 < q.1 ^ 2 + ‖q.2‖ ^ 2 ∧
    q.1 ^ 2 + ‖q.2‖ ^ 2 < 1 ∧ q.1 / √(q.1 ^ 2 + ‖q.2‖ ^ 2) ∈ s}
  have hnorm2 : Measurable (fun q : ℝ × Euc 2 ↦ q.1 ^ 2 + ‖q.2‖ ^ 2) :=
    (measurable_fst.pow_const 2).add
      (((continuous_norm (E := Euc 2)).measurable.comp measurable_snd).pow_const 2)
  have hS_meas : MeasurableSet S := by
    simp only [S, Set.ofPred_and]
    exact (measurableSet_lt measurable_const hnorm2).inter
      ((measurableSet_lt hnorm2 measurable_const).inter
        (hs.preimage (measurable_fst.div (Real.continuous_sqrt.measurable.comp hnorm2))))
  let φ : ℝ × Euc 2 → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hφ_comp : ∀ x : Euc 3, E.indicator (fun _ ↦ (1 : ℝ)) x = φ (eucThreeProdEquiv x) := by
    intro x
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + ‖(eucThreeProdEquiv x).2‖ ^ 2 := by
      simpa [eucThreeProdEquiv_fst] using eucThreeProdEquiv_norm_sq x
    have hnorm : ‖x‖ = √(x 0 ^ 2 + ‖(eucThreeProdEquiv x).2‖ ^ 2) := by
      rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
    have hiff : x ∈ E ↔ eucThreeProdEquiv x ∈ S := by
      simp only [E, S, Set.mem_ofPred_eq, eucThreeProdEquiv_fst]
      rw [← hnorm, ← hnsq]
      refine and_congr ?_ (and_congr ?_ Iff.rfl)
      · exact ⟨fun h ↦ sq_pos_of_pos h,
          fun h ↦ norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp h))⟩
      · exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
    by_cases hx : x ∈ E
    · simp [φ, hx, hiff.mp hx]
    · simp [φ, hx, mt hiff.mpr hx]
  have hφ_int : Integrable φ (volume.prod volume) := by
    rw [← measurePreserving_eucThreeProdEquiv.integrable_comp_emb
      eucThreeProdEquiv.measurableEmbedding]
    have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs :=
        (measure_mono hE_sub |>.trans_lt measure_ball_lt_top).ne)).integrable_indicator hE_meas
    simpa only [Function.comp_def, ← hφ_comp] using hE_int
  let A : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2 ∈ Ioo |q.1| 1 ∧ q.1 / q.2 ∈ s}
  let F : ℝ × ℝ → ℝ := A.indicator (fun q ↦ q.2)
  have hF_meas : Measurable F := by
    have hset : MeasurableSet A := by
      simp only [A, Set.ofPred_and]
      exact (measurableSet_Ioo.preimage measurable_fst).inter
        (((measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)).inter
          (hs.preimage (measurable_fst.div measurable_snd)))
    exact measurable_snd.indicator hset
  have hF_int : Integrable F (volume.prod volume) := by
    have hbox : (volume.prod volume) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hdom : Integrable ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)))
        (volume.prod volume) :=
      (integrableOn_const (hs := hbox.ne)).integrable_indicator
        (measurableSet_Ioo.prod measurableSet_Ioo)
    refine hdom.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    dsimp only [F]
    by_cases hq : q ∈ A
    · have hq2 : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨(abs_nonneg _).trans_lt hq.2.1.1, hq.2.1.2⟩
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mk_mem_prod hq.1 hq2),
        Real.norm_eq_abs, abs_of_pos hq2.1]
      exact hq2.2.le
    · rw [Set.indicator_of_notMem hq, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q
  have hx₀_eq : ∀ x₀ : ℝ, (∫ p : Euc 2, φ (x₀, p)) = (2 * Real.pi) * ∫ u : ℝ, F (x₀, u) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1
    · change (∫ p : Euc 2, ({p : Euc 2 | 0 < x₀ ^ 2 + ‖p‖ ^ 2 ∧ x₀ ^ 2 + ‖p‖ ^ 2 < 1 ∧
        x₀ / √(x₀ ^ 2 + ‖p‖ ^ 2) ∈ s}).indicator (fun _ ↦ (1 : ℝ)) p) = _
      rw [inner_cylinder_integral_eq hx₀]
      congr 1
      rw [← integral_indicator measurableSet_Ioo]
      congr 1
      ext u
      dsimp only [F]
      by_cases hu : u ∈ Ioo |x₀| 1
      · by_cases hus : x₀ / u ∈ s
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hus, mul_one,
            Set.indicator_of_mem (show (x₀, u) ∈ A from ⟨hx₀, hu, hus⟩)]
        · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem hus, mul_zero,
            Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦ hus h.2.2)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦ hu h.2.1)]
    · have h0 : ∀ p : Euc 2, φ (x₀, p) = 0 := fun p ↦ by
        dsimp only [φ]
        rw [Set.indicator_of_notMem (show (x₀, p) ∉ S from fun hmem ↦ by
          have hlt : |x₀| ^ 2 < 1 := by rw [sq_abs]; linarith [hmem.2.1, sq_nonneg ‖p‖]
          exact hx₀ (abs_lt.mp ((sq_lt_one_iff₀ (abs_nonneg x₀)).mp hlt)))]
      have hF0 : ∀ u : ℝ, F (x₀, u) = 0 := fun u ↦ by
        dsimp only [F]
        rw [Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦ hx₀ h.1)]
      simp [h0, hF0]
  have hright : (∫ u : ℝ, ∫ x₀ : ℝ, F (x₀, u)) =
      (∫ u in Ioo (0 : ℝ) 1, u ^ 2) * volume.real (s ∩ Ioc (-1 : ℝ) 1) := by
    rw [← integral_mul_const, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have hFu : (fun x₀ : ℝ ↦ F (x₀, u)) =
          (Ioo (-u) u).indicator (fun x₀ ↦ u * s.indicator (fun _ ↦ (1 : ℝ)) (x₀ / u)) := by
        ext x₀
        dsimp only [F]
        have hiff : (x₀ ∈ Ioo (-1 : ℝ) 1 ∧ u ∈ Ioo |x₀| 1) ↔ x₀ ∈ Ioo (-u) u :=
          ⟨fun ⟨_, h1, _⟩ ↦ abs_lt.mp h1,
            fun h ↦ ⟨abs_lt.mp ((abs_lt.mpr h).trans hu.2), abs_lt.mpr h, hu.2⟩⟩
        by_cases hmem : x₀ ∈ Ioo (-u) u
        · by_cases hus : x₀ / u ∈ s
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hus, mul_one,
              Set.indicator_of_mem (show (x₀, u) ∈ A from
                ⟨(hiff.mpr hmem).1, (hiff.mpr hmem).2, hus⟩)]
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hus, mul_zero,
              Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦ hus h.2.2)]
        · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦ hmem (hiff.mp ⟨h.1, h.2.1⟩))]
      rw [hFu, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hu.1]),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) t) hu.1.ne',
        smul_eq_mul, neg_div, div_self hu.1.ne',
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        setIntegral_indicator hs, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
      ring
    · rw [Set.indicator_of_notMem hu]
      have hF0 : ∀ x₀ : ℝ, F (x₀, u) = 0 := fun x₀ ↦ by
        dsimp only [F]
        rw [Set.indicator_of_notMem (show (x₀, u) ∉ A from fun h ↦
          hu ⟨(abs_nonneg x₀).trans_lt h.2.1.1, h.2.1.2⟩)]
      simp [hF0]
  calc volume.real E
      = ∫ x : Euc 3, E.indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x : Euc 3, φ (eucThreeProdEquiv x) := by simp_rw [hφ_comp]
    _ = ∫ x₀ : ℝ, ∫ p : Euc 2, φ (x₀, p) := by
          rw [measurePreserving_eucThreeProdEquiv.integral_comp' φ,
            MeasureTheory.integral_prod φ hφ_int]
    _ = (2 * Real.pi) * ∫ x₀ : ℝ, ∫ u : ℝ, F (x₀, u) := by
          simp_rw [hx₀_eq, integral_const_mul]
    _ = (2 * Real.pi) * ∫ u : ℝ, ∫ x₀ : ℝ, F (x₀, u) := by
          rw [MeasureTheory.integral_integral_swap (f := fun x₀ u ↦ F (x₀, u)) hF_int]
    _ = (2 * Real.pi) * ((∫ u in Ioo (0 : ℝ) 1, u ^ 2) * volume.real (s ∩ Ioc (-1 : ℝ) 1)) := by
          rw [hright]
    _ = (2 * Real.pi / 3) * volume.real (s ∩ Ioc (-1 : ℝ) 1) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_pow]
          norm_num
          ring

/-- Pushforward of `uniformSphereMeasure (Euc 3)` along the first coordinate projection equals
`(1 / 2) • volume.restrict (Ioc (-1) 1)`. -/
theorem map_coord_uniformSphereMeasure_three :
    (TauCeti.Probability.uniformSphereMeasure (Euc 3)).map
      (fun yHat : sphere (0 : Euc 3) 1 ↦ (yHat : Euc 3) 0) =
      ENNReal.ofReal (1 / 2) • volume.restrict (Ioc (-1 : ℝ) 1) := by
  let π₀ : sphere (0 : Euc 3) 1 → ℝ := fun yHat ↦ (yHat : Euc 3) 0
  have hπ₀_meas : Measurable π₀ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).measurable
  have htoSphere :
      ((volume : Measure (Euc 3)).toSphere).map π₀ =
        ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioc (-1 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply hπ₀_meas hs,
      Measure.toSphere_apply' (volume : Measure (Euc 3)) (hπ₀_meas hs),
      _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hcone :
        Ioo (0 : ℝ) 1 • (((↑) '' (π₀ ⁻¹' s)) : Set (Euc 3)) =
          {x : Euc 3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x 0 / ‖x‖ ∈ s} := by
      ext x
      constructor
      · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
        have hz_norm : ‖(z : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
        have hnorm : ‖r • (z : Euc 3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, hz_norm, mul_one]
        refine ⟨by rw [hnorm]; exact hr.1, by rw [hnorm]; exact hr.2, ?_⟩
        simpa [π₀, hnorm, mul_div_cancel_left₀ _ hr.1.ne'] using hz
      · rintro ⟨hx0, hx1, hxs⟩
        let z : sphere (0 : Euc 3) 1 := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']⟩
        refine ⟨‖x‖, ⟨hx0, hx1⟩, (z : Euc 3), ⟨z, ?_, rfl⟩, ?_⟩
        · simpa [π₀, z, div_eq_inv_mul] using hxs
        · simp [z, smul_smul, mul_inv_cancel₀ hx0.ne']
    have hEsub : {x : Euc 3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x 0 / ‖x‖ ∈ s} ⊆ ball (0 : Euc 3) 1 :=
      fun _ hx ↦ by simpa [mem_ball_zero_iff] using hx.2.1
    have hfinE : volume {x : Euc 3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x 0 / ‖x‖ ∈ s} ≠ ⊤ :=
      ((measure_mono hEsub).trans_lt measure_ball_lt_top).ne
    have hfinS : volume (s ∩ Ioc (-1 : ℝ) 1) ≠ ⊤ :=
      (measure_mono inter_subset_right |>.trans_lt measure_Ioc_lt_top).ne
    rw [hcone, finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hfinE,
      ← Measure.real_def, volume_real_sphereSector_three hs, ← ENNReal.ofReal_toReal hfinS,
      ← Measure.real_def, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [TauCeti.Probability.uniformSphereMeasure_def, Measure.map_smul _ hπ₀_meas.aemeasurable,
    htoSphere, smul_smul, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have h4pi : 2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
    have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    rw [hG, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
    ring
  simp only [Nat.cast_ofNat]
  rw [h4pi, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  norm_num

/-- **Archimedes' hat-box theorem on `𝕊² ⊂ ℝ³`**: for any `g : ℝ → ℂ` interval integrable on
`[-1, 1]`, `∫_{𝕊²} g(ŷ₀) dμ_{unif}(ŷ) = (1 / 2) * ∫_{-1}^1 g(s) ds`. -/
theorem integral_uniformSphereMeasure_three_coord {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    ∫ yHat : sphere (0 : Euc 3) 1, g ((yHat : Euc 3) 0)
        ∂TauCeti.Probability.uniformSphereMeasure (Euc 3) =
      (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, g s := by
  let π₀ : sphere (0 : Euc 3) 1 → ℝ := fun yHat ↦ (yHat : Euc 3) 0
  have hπ₀_meas : Measurable π₀ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).measurable
  have hIntOn : IntegrableOn g (Ioc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg
  have hae : AEStronglyMeasurable g
      ((TauCeti.Probability.uniformSphereMeasure (Euc 3)).map π₀) := by
    rw [map_coord_uniformSphereMeasure_three]
    exact hIntOn.aestronglyMeasurable.smul_measure _
  change ∫ yHat : sphere (0 : Euc 3) 1, g (π₀ yHat)
      ∂TauCeti.Probability.uniformSphereMeasure (Euc 3) = _
  rw [← integral_map hπ₀_meas.aemeasurable hae, map_coord_uniformSphereMeasure_three,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), Complex.real_smul,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  push_cast
  rfl

/-! ### Boundary single-layer potential at radial Dirichlet eigenvalues (Theorem 1 proof note) -/

/-- Exact boundary single-layer integral of the constant density `1` on `S = ∂B(0, R) ⊂ ℝ³`
for `k > 0`, `R > 0`, and `x ∈ S`:
`∫_S star (G(x, y)) dS(y) = (exp(2 i k R) - 1) / (2 i k)`. -/
theorem integral_star_freeSpaceGreen_three_sphere {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {x : Euc 3} (hx : x ∈ sphere (0 : Euc 3) R) :
    ∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))
        ∂sphereSurfaceMeasure 3 R =
      (Complex.exp (2 * Complex.I * ((k * R : ℝ) : ℂ)) - 1) / (2 * Complex.I * (k : ℂ)) := by
  let e₀ : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let v : Euc 3 := R • e₀
  have hv : v ∈ sphere (0 : Euc 3) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le, he₀_norm, mul_one]
  obtain ⟨T, hTv⟩ := exists_linearIsometryEquiv_sphere_eq hx hv
  let eT : sphere (0 : Euc 3) R → sphere (0 : Euc 3) R :=
    Subtype.map T fun y hy ↦ by simpa [mem_sphere_zero_iff_norm, T.norm_map] using hy
  have hrot :
      (∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))
          ∂sphereSurfaceMeasure 3 R) =
        ∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k v (y : Euc 3))
          ∂sphereSurfaceMeasure 3 R := by
    have hGm : Measurable (fun y : sphere (0 : Euc 3) R ↦
        (1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))) :=
      measurable_const.mul (continuous_star.measurable.comp (measurable_freeSpaceGreen_sphere hk x))
    calc _ = ∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))
              ∂((sphereSurfaceMeasure 3 R).map eT) := by
            rw [linearIsometryEquiv_map_sphereSurfaceMeasure (N := 3) R T]
      _ = ∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k x (T (y : Euc 3)))
              ∂sphereSurfaceMeasure 3 R :=
            integral_map (T.continuous.measurable.subtype_map _).aemeasurable
              hGm.aestronglyMeasurable
      _ = _ := by
            congr 1; ext y; rw [← hTv, freeSpaceGreen_linearIsometryEquiv]
  rw [hrot]
  have hGv_meas : Measurable (fun y : sphere (0 : Euc 3) R ↦
      (1 : ℂ) * star (freeSpaceGreen 3 k v (y : Euc 3))) :=
    measurable_const.mul (continuous_star.measurable.comp (measurable_freeSpaceGreen_sphere hk v))
  rw [integral_sphereSurfaceMeasure hR hGv_meas, unitSphereArea_three]
  simp only [Nat.reduceSub, ← integral_const_mul]
  let g : ℝ → ℂ := fun s ↦
    if s = 1 then 0
    else ((R : ℂ) * Complex.exp (Complex.I * ((k * R * √(2 - 2 * s) : ℝ) : ℂ))) /
      ((√(2 - 2 * s) : ℝ) : ℂ)
  have hintegrand : ∀ yHat : sphere (0 : Euc 3) 1,
      ((4 * Real.pi * R ^ 2 : ℝ) : ℂ) *
          ((1 : ℂ) * star (freeSpaceGreen 3 k v (unitToSphere R hR yHat : Euc 3))) =
        g ((yHat : Euc 3) 0) := by
    intro yHat
    rw [coe_unitToSphere, one_mul]
    have hyHat_norm : ‖(yHat : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
    have hdiff_sq : ‖e₀ - (yHat : Euc 3)‖ ^ 2 = 2 - 2 * (yHat : Euc 3) 0 := by
      rw [norm_sub_sq_real, he₀_norm, hyHat_norm,
        show ⟪e₀, (yHat : Euc 3)⟫_ℝ = (yHat : Euc 3) 0 by
          simp [e₀, EuclideanSpace.inner_single_left]]
      ring
    have hnonneg : 0 ≤ 2 - 2 * (yHat : Euc 3) 0 := hdiff_sq ▸ sq_nonneg _
    have hdist : ‖v - R • (yHat : Euc 3)‖ = R * √(2 - 2 * (yHat : Euc 3) 0) := by
      rw [show v - R • (yHat : Euc 3) = R • (e₀ - (yHat : Euc 3)) from (smul_sub R e₀ _).symm,
        norm_smul, Real.norm_of_nonneg hR.le, ← hdiff_sq, Real.sqrt_sq (norm_nonneg _)]
    by_cases hs1 : (yHat : Euc 3) 0 = 1
    · have heq : v = R • (yHat : Euc 3) := sub_eq_zero.mp (norm_eq_zero.mp (by simp [hdist, hs1]))
      simp [g, hs1, heq]
    · have hpos2 : 0 < 2 - 2 * (yHat : Euc 3) 0 :=
        lt_of_le_of_ne hnonneg (fun h0 ↦ hs1 (by linarith))
      have hne : v ≠ R • (yHat : Euc 3) := sub_ne_zero.mp (norm_pos_iff.mp (by
        rw [hdist]; exact mul_pos hR (Real.sqrt_pos.mpr hpos2)))
      rw [freeSpaceGreen_three hne, hdist]
      simp only [g, hs1, ↓reduceIte, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hsq_ne : (√(2 - 2 * (yHat : Euc 3) 0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos2).ne'
      push_cast; field_simp [hpi_ne, hR_ne, hsq_ne]
  simp_rw [hintegrand]
  have hsqrt_deriv : ∀ s : ℝ, s < 1 →
      HasDerivAt (fun t : ℝ ↦ √(2 - 2 * t)) (-1 / √(2 - 2 * s)) s := by
    intro s hs
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 2
    convert hlin.sqrt (by linarith : 2 - 2 * s ≠ 0) using 1
    field_simp
  let F : ℝ → ℂ := fun s ↦
    -(Complex.exp (Complex.I * ((k * R * √(2 - 2 * s) : ℝ) : ℂ)) / (Complex.I * (k : ℂ)))
  have hF_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (g s) s := by
    intro s hs
    have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((k * R * √(2 - 2 * t) : ℝ) : ℂ))
        (Complex.I * (((k * R : ℝ) : ℂ) * ((-1 / √(2 - 2 * s) : ℝ) : ℂ))) s := by
      simpa [Complex.ofReal_mul] using
        (((hsqrt_deriv s hs.2).ofReal_comp).const_mul ((k * R : ℝ) : ℂ)).const_mul Complex.I
    have hd : HasDerivAt F
        (-(Complex.exp (Complex.I * ((k * R * √(2 - 2 * s) : ℝ) : ℂ)) *
            (Complex.I * (((k * R : ℝ) : ℂ) * ((-1 / √(2 - 2 * s) : ℝ) : ℂ))) /
          (Complex.I * (k : ℂ)))) s :=
      (((Complex.hasDerivAt_exp _).comp s harg).div_const (Complex.I * (k : ℂ))).neg
    refine hd.congr_deriv ?_
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hsq_ne : (√(2 - 2 * s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
    dsimp only [g]
    split_ifs with hs1
    · exact absurd hs1 hs.2.ne
    · push_cast; field_simp
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    let hNorm : ℝ → ℝ := fun s ↦ -R * √(2 - 2 * s)
    let hNorm' : ℝ → ℝ := fun s ↦ R / √(2 - 2 * s)
    have hh_deriv : ∀ s ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt hNorm (hNorm' s) s := by
      intro s hs
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hs
      convert (hsqrt_deriv s hs.2).const_mul (-R) using 1
      dsimp [hNorm']; ring
    have hh'_int : IntervalIntegrable hNorm' volume (-1) 1 :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg (by fun_prop) hh_deriv
        (fun s _ ↦ div_nonneg hR.le (Real.sqrt_nonneg _))
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        (by fun_prop)
    refine hh'_int.mono_fun' hg_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (by norm_num)] at hs
    by_cases hs1 : s = 1
    · simp only [g, hs1, ↓reduceIte, norm_zero, hNorm']; exact div_nonneg hR.le (Real.sqrt_nonneg _)
    · have hsqrt_pos : 0 < √(2 - 2 * s) :=
        Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne hs.2 hs1])
      simp only [g, hs1, ↓reduceIte, hNorm', norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hsqrt_pos.le,
        show Complex.I * ((k * R * √(2 - 2 * s) : ℝ) : ℂ) =
          ((k * R * √(2 - 2 * s) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  rw [integral_uniformSphereMeasure_three_coord hg_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) (by fun_prop) hF_deriv
      hg_int]
  have hF1 : F 1 = -(1 / (Complex.I * (k : ℂ))) := by simp [F]
  have hFm1 : F (-1) = -(Complex.exp (2 * Complex.I * ((k * R : ℝ) : ℂ)) /
      (Complex.I * (k : ℂ))) := by
    have h4 : √(2 - 2 * (-1 : ℝ)) = 2 := by
      rw [show (2 - 2 * (-1 : ℝ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [F, h4]
    congr 2; push_cast; ring
  rw [hF1, hFm1]
  ring

/-- **Failure of boundary single-layer potential injectivity at Dirichlet eigenvalues**
(Theorem 1 proof discrepancy, `dl_dsm27april23.tex:176-180`): for every `k > 0` and
`R := π / k`, `u := 1 ∈ L²(∂B(0, R))` is nonzero yet both `dsmOperator 3 k R (u : ...) x` and
`dsmOperatorOutgoing 3 k R (u : ...) x` vanish for every `x ∈ ∂B(0, R)`. -/
theorem boundary_single_layer_not_injective_dirichlet_eigenvalue {k : ℝ} (hk : 0 < k) :
    let R : ℝ := Real.pi / k
    let u : Lp ℂ 2 (sphereSurfaceMeasure 3 R) :=
      MeasureTheory.Lp.const 2 (sphereSurfaceMeasure 3 R) (1 : ℂ)
    0 < R ∧ u ≠ 0 ∧
      ∀ x ∈ sphere (0 : Euc 3) R,
        dsmOperator 3 k R (u : sphere (0 : Euc 3) R → ℂ) x = 0 ∧
        dsmOperatorOutgoing 3 k R (u : sphere (0 : Euc 3) R → ℂ) x = 0 := by
  intro R u
  have hR : 0 < R := div_pos Real.pi_pos hk
  have hkR : k * R = Real.pi := mul_div_cancel₀ Real.pi hk.ne'
  have hexp : Complex.exp (2 * Complex.I * (Real.pi : ℂ)) = 1 := by
    simpa [mul_right_comm] using Complex.exp_two_pi_mul_I
  refine ⟨hR, ?_, fun x hx ↦ ?_⟩
  · intro hu0
    have hcoe : (fun _ : sphere (0 : Euc 3) R ↦ (1 : ℂ)) =ᵐ[sphereSurfaceMeasure 3 R] 0 := by
      refine (MeasureTheory.Lp.coeFn_const 2 (sphereSurfaceMeasure 3 R) (1 : ℂ)).symm.trans ?_
      have h0' : (u : sphere (0 : Euc 3) R → ℂ) =ᵐ[sphereSurfaceMeasure 3 R] 0 := by
        rw [hu0]
        exact MeasureTheory.Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure 3 R)
      exact h0'
    have h0 : sphereSurfaceMeasure 3 R Set.univ = 0 := by simpa using ae_iff.mp hcoe
    have hpos := sphereSurfaceMeasure_real_univ_pos (N := 3) hR
    rw [Measure.real_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hu_ae : (u : sphere (0 : Euc 3) R → ℂ) =ᵐ[sphereSurfaceMeasure 3 R] fun _ ↦ (1 : ℂ) :=
      MeasureTheory.Lp.coeFn_const 2 (sphereSurfaceMeasure 3 R) (1 : ℂ)
    have hdsm : dsmOperator 3 k R (u : sphere (0 : Euc 3) R → ℂ) x = 0 := by
      rw [dsmOperator_def]
      have hcongr :
          ∫ y : sphere (0 : Euc 3) R,
              (u : sphere (0 : Euc 3) R → ℂ) y * star (freeSpaceGreen 3 k x (y : Euc 3))
              ∂sphereSurfaceMeasure 3 R =
            ∫ y : sphere (0 : Euc 3) R, (1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))
              ∂sphereSurfaceMeasure 3 R :=
        integral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hcongr, integral_star_freeSpaceGreen_three_sphere hk hR hx, hkR, hexp, sub_self, zero_div]
    have hdsm_out : dsmOperatorOutgoing 3 k R (u : sphere (0 : Euc 3) R → ℂ) x = 0 := by
      rw [dsmOperatorOutgoing_def]
      have hae : (fun y : sphere (0 : Euc 3) R ↦
            (u : sphere (0 : Euc 3) R → ℂ) y * star (freeSpaceGreenOutgoing 3 k x (y : Euc 3))) =ᵐ[
          sphereSurfaceMeasure 3 R]
          fun y : sphere (0 : Euc 3) R ↦
            starRingEnd ℂ ((1 : ℂ) * star (freeSpaceGreen 3 k x (y : Euc 3))) :=
        hu_ae.mono fun y hy ↦ by
          dsimp only
          rw [hy, freeSpaceGreenOutgoing_three_eq_star, ← RCLike.star_def]
          simp only [one_mul, star_star]
      rw [integral_congr_ae hae, integral_conj,
        integral_star_freeSpaceGreen_three_sphere hk hR hx, hkR, hexp, sub_self, zero_div, map_zero]
    exact ⟨hdsm, hdsm_out⟩

/-! ### 3D Green's function sign discrepancy vs. Eqs. (15)–(16) (`dl_dsm27april23.tex:112,205`) -/

/-- **Refutation of the outgoing asymptotic for the literal Eq. (4) `ℝ³` Green's function**:
for every `k > 0`, `R₀ : ℝ`, and `C_G : ℝ`, there exist `R ≥ R₀` (`0 < R`) and `yHat ∈ 𝕊²` such
that `‖freeSpaceGreen 3 k 0 (R • yHat) - (exp(i k R) / R) * farFieldGreen 3 k 0 yHat‖` exceeds
`(C_G / R) / R`. -/
theorem freeSpaceGreen_three_not_outgoing_asymptotic {k : ℝ} (hk : 0 < k) (R₀ C_G : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∃ yHat : sphere (0 : Euc 3) 1,
      ‖freeSpaceGreen 3 k 0 (R • (yHat : Euc 3)) -
        (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ)) *
          farFieldGreen 3 k 0 yHat‖ > (C_G / R) / R := by
  let B : ℝ := max R₀ (max 1 (2 * Real.pi * C_G + 1))
  obtain ⟨m, hm⟩ := exists_nat_gt (B * k / (2 * Real.pi))
  let R : ℝ := (2 * (m : ℝ) + 1 / 2) * Real.pi / k
  have hRB : B < R := by
    have h1 : B < 2 * (m : ℝ) * Real.pi / k := by
      have : B < (m : ℝ) * (2 * Real.pi / k) := by
        rw [← div_lt_iff₀ (div_pos Real.two_pi_pos hk)]
        calc B / (2 * Real.pi / k) = B * k / (2 * Real.pi) := by
              field_simp [hk.ne', Real.pi_ne_zero]
          _ < m := hm
      linarith [show (m : ℝ) * (2 * Real.pi / k) = 2 * (m : ℝ) * Real.pi / k by ring]
    have : 0 < Real.pi / (2 * k) := div_pos Real.pi_pos (by positivity)
    linarith [show R = 2 * (m : ℝ) * Real.pi / k + Real.pi / (2 * k) by dsimp only [R]; ring]
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans hRB.le
  have hR_pos : 0 < R := zero_lt_one.trans_le (((le_max_left _ _).trans (le_max_right _ _)).trans
    hRB.le)
  have hR_gt_CG : 2 * Real.pi * C_G < R :=
    (by linarith : 2 * Real.pi * C_G < 2 * Real.pi * C_G + 1).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hRB)
  let yHat : sphere (0 : Euc 3) 1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  refine ⟨R, hR_pos, hR_ge_R₀, yHat, ?_⟩
  have hnorm_diff : ‖(0 : Euc 3) - R • (yHat : Euc 3)‖ = R := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le,
      mem_sphere_zero_iff_norm.mp yHat.2, mul_one]
  have hne : (0 : Euc 3) ≠ R • (yHat : Euc 3) := fun h ↦ by
    have := congrArg norm h
    rw [norm_zero, norm_smul, Real.norm_of_nonneg hR_pos.le,
      mem_sphere_zero_iff_norm.mp yHat.2, mul_one] at this
    linarith
  rw [freeSpaceGreen_three hne, farFieldGreen_three, hnorm_diff]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hkR : k * R = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
    dsimp only [R]; field_simp [hk.ne']; ring
  have hsin : Real.sin (k * R) = 1 := by
    rw [hkR, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (k * R) = 0 := by
    rw [hkR, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have h1 : Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((k * R : ℝ) : ℂ) = ((-(k * R) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg, hcos, hsin]
  have h2 : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) = Complex.I := by
    rw [show Complex.I * (k : ℂ) * (R : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [hcos, hsin]
  have hdiff_eq :
      Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)) / ((4 * Real.pi * R : ℝ) : ℂ) -
          (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ)) * ((1 / (4 * Real.pi) : ℝ) : ℂ) =
        (-2 * Complex.I) / ((4 * Real.pi * R : ℝ) : ℂ) := by
    rw [h1, h2]; push_cast; ring
  rw [hdiff_eq, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (C_G / R) / R = C_G / (R * R) := by rw [div_div]
    _ < (R / (2 * Real.pi)) / (R * R) := by
      gcongr; exact (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith)
    _ = 2 * 1 / (4 * Real.pi * R) := by
      field_simp [hR_pos.ne', Real.pi_ne_zero]; ring

/-- Lipschitz bound `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real phases `a, b`. -/
private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfact : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> [push_cast; skip] <;> ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  set t : ℝ := a - b
  have hexp : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, ← Real.cos_sq_add_sin_sq (t / 2)] at this
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsq_eq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    have h1 : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 2 * (1 - Real.cos t) := by
      nlinarith [Real.cos_sq_add_sin_sq t]
    rw [h1, hcos, mul_pow, sq_abs]; ring
  rw [hsq_eq]
  have hsin : 2 * |Real.sin (t / 2)| ≤ |t| := by
    calc 2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = |t| := by rw [abs_div, abs_two]; ring
  exact pow_le_pow_left₀ (by positivity) hsin 2

/-- Explicit evaluation of `farFieldIndex 3 1` at `x₀ = e₀` and `-x₀` for
`uInf(yHat) = 1 + i yHat₀`. -/
private lemma farFieldIndex_counterexample_values :
    let x₀ : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let uInf : sphere (0 : Euc 3) 1 → ℂ :=
      fun yHat ↦ (1 : ℂ) + Complex.I * ((yHat : Euc 3) 0 : ℂ)
    farFieldIndex 3 1 uInf x₀ = Real.cos 1 ∧
      farFieldIndex 3 1 uInf (-x₀) = 2 * Real.sin 1 - Real.cos 1 ∧
      0 < Real.cos 1 ∧ Real.cos 1 < Real.sin 1 := by
  intro x₀ uInf
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
  have hcos_lt_sin : Real.cos 1 < Real.sin 1 := by
    have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
    have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
    have hc := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨zero_le_one, by linarith [Real.pi_pos]⟩ hpi4
    have hs := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hpi2.le⟩ hpi4
    rw [Real.cos_pi_div_four] at hc; rw [Real.sin_pi_div_four] at hs
    exact hc.trans hs
  have hfar_eval : ∀ x : Euc 3, ∀ σ : ℝ,
      (∀ yHat : sphere (0 : Euc 3) 1, ⟪x, (yHat : Euc 3)⟫_ℝ = σ * (yHat : Euc 3) 0) →
      farFieldIndex 3 1 uInf x =
        ‖(1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1,
            (1 + Complex.I * (s : ℂ)) * Complex.exp (Complex.I * ((σ * s : ℝ) : ℂ))‖ := by
    intro x σ hinner
    have hu_m : Measurable uInf :=
      measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp measurable_subtype_coe)))
    have hm_far : Measurable (fun yHat : sphere (0 : Euc 3) 1 ↦
        uInf yHat * star (farFieldGreen 3 1 x yHat)) :=
      hu_m.mul (continuous_star.measurable.comp (measurable_farFieldGreen 3 1 x))
    rw [farFieldIndex_def, integral_sphereSurfaceMeasure zero_lt_one hm_far]
    have hunit : ∀ yHat : sphere (0 : Euc 3) 1, unitToSphere 1 zero_lt_one yHat = yHat :=
      fun yHat ↦ Subtype.ext (by simp)
    rw [unitSphereArea_three]
    simp only [Nat.reduceSub, one_pow, mul_one, ← integral_const_mul, hunit]
    have heq : ∀ yHat : sphere (0 : Euc 3) 1,
        ((4 * Real.pi : ℝ) : ℂ) * (uInf yHat * star (farFieldGreen 3 1 x yHat)) =
          (1 + Complex.I * ((yHat : Euc 3) 0 : ℂ)) *
            Complex.exp (Complex.I * ((σ * (yHat : Euc 3) 0 : ℝ) : ℂ)) := by
      intro yHat
      rw [farFieldGreen_three, hinner yHat]
      simp only [uInf, star_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
    simp_rw [heq]
    have hg_cont : Continuous (fun s : ℝ ↦
        (1 + Complex.I * (s : ℂ)) * Complex.exp (Complex.I * ((σ * s : ℝ) : ℂ))) := by fun_prop
    rw [integral_uniformSphereMeasure_three_coord (hg_cont.intervalIntegrable (-1) 1)]
  have hexp1 : Complex.exp Complex.I = (Real.cos 1 : ℂ) + (Real.sin 1 : ℂ) * Complex.I := by
    simpa using Complex.exp_ofReal_mul_I 1
  have hexpm1 : Complex.exp (-Complex.I) = (Real.cos 1 : ℂ) - (Real.sin 1 : ℂ) * Complex.I := by
    have h := Complex.exp_ofReal_mul_I (-1)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Real.cos_neg,
      Real.sin_neg] at h
    rw [h, sub_eq_add_neg]
    push_cast; ring
  have hval_pos : farFieldIndex 3 1 uInf x₀ = Real.cos 1 := by
    rw [hfar_eval x₀ 1 (fun yHat ↦ by simp [x₀, EuclideanSpace.inner_single_left])]
    let g₁ : ℝ → ℂ :=
      fun s ↦ (1 + Complex.I * (s : ℂ)) * Complex.exp (Complex.I * ((1 * s : ℝ) : ℂ))
    let F₁ : ℝ → ℂ := fun s ↦ (s : ℂ) * Complex.exp (Complex.I * (s : ℂ))
    have hF₁ : ∀ s ∈ uIcc (-1 : ℝ) 1, HasDerivAt F₁ (g₁ s) s := by
      intro s _
      have hs : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
        simpa only [mul_one] using hs.const_mul Complex.I
      have hd : HasDerivAt F₁ (1 * Complex.exp (Complex.I * (s : ℂ)) +
          (s : ℂ) * (Complex.exp (Complex.I * (s : ℂ)) * Complex.I)) s :=
        hs.mul ((Complex.hasDerivAt_exp _).comp s harg)
      exact hd.congr_deriv (by dsimp only [g₁]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsum : F₁ 1 - F₁ (-1) = 2 * (Real.cos 1 : ℂ) := by
      simp only [F₁, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
        mul_one]
      rw [show Complex.I * (-1 : ℂ) = -Complex.I by ring, hexp1, hexpm1]
      ring
    rw [hsum, show (1 / 2 : ℂ) * (2 * (Real.cos 1 : ℂ)) = (Real.cos 1 : ℂ) by ring,
      Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
  have hval_neg : farFieldIndex 3 1 uInf (-x₀) = 2 * Real.sin 1 - Real.cos 1 := by
    rw [hfar_eval (-x₀) (-1) (fun yHat ↦ by
      simp [x₀, inner_neg_left, EuclideanSpace.inner_single_left])]
    let g₂ : ℝ → ℂ := fun s ↦
      (1 + Complex.I * (s : ℂ)) * Complex.exp (Complex.I * ((-1 * s : ℝ) : ℂ))
    let F₂ : ℝ → ℂ := fun s ↦ (-(s : ℂ) + 2 * Complex.I) * Complex.exp (-Complex.I * (s : ℂ))
    have hF₂ : ∀ s ∈ uIcc (-1 : ℝ) 1, HasDerivAt F₂ (g₂ s) s := by
      intro s _
      have hs : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) + 2 * Complex.I) (-1) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).neg.add_const (2 * Complex.I)
      have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) s := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
      have hd : HasDerivAt F₂ ((-1) * Complex.exp (-Complex.I * (s : ℂ)) +
          (-(s : ℂ) + 2 * Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) * (-Complex.I))) s :=
        hs.mul ((Complex.hasDerivAt_exp _).comp s harg)
      exact hd.congr_deriv (by
        dsimp only [g₂]; push_cast
        have h1 : Complex.I * (-1 * (s : ℂ)) = -Complex.I * (s : ℂ) := by ring
        rw [h1]; ring_nf; rw [Complex.I_sq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsum : F₂ 1 - F₂ (-1) = ((4 * Real.sin 1 - 2 * Real.cos 1 : ℝ) : ℂ) := by
      simp only [F₂, Complex.ofReal_one, Complex.ofReal_neg, neg_neg,
        show -Complex.I * (-1 : ℂ) = Complex.I by ring,
        show -Complex.I * (1 : ℂ) = -Complex.I by ring]
      rw [hexp1, hexpm1]
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hsum, show (1 / 2 : ℂ) * ((4 * Real.sin 1 - 2 * Real.cos 1 : ℝ) : ℂ) =
        ((2 * Real.sin 1 - Real.cos 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨hval_pos, hval_neg, hcos_pos, hcos_lt_sin⟩

/-- Uniform `O(1 / (R - 1))` convergence `nearFieldIndex 3 1 R us x → farFieldIndex 3 1 uInf (-x)`
for `‖x‖ = 1`, `uInf(yHat) = 1 + i yHat₀`, and `us(y) = (exp(i ‖y‖) / ‖y‖) uInf(y / ‖y‖)`. -/
private lemma nearFieldIndex_three_tendsto_reflected {x : Euc 3} (hx : ‖x‖ = 1) :
    let uInf : sphere (0 : Euc 3) 1 → ℂ :=
      fun yHat ↦ (1 : ℂ) + Complex.I * ((yHat : Euc 3) 0 : ℂ)
    let us : Euc 3 → ℂ := fun y ↦
      if hy : y = 0 then 0
      else (Complex.exp (Complex.I * (‖y‖ : ℂ)) / (‖y‖ : ℂ)) *
        uInf ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    Tendsto (fun R : ℝ ↦ nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x)
      atTop (𝓝 (farFieldIndex 3 1 uInf (-x))) := by
  intro uInf us
  set μS := TauCeti.Probability.uniformSphereMeasure (Euc 3)
  have hbound : ∀ R : ℝ, 2 ≤ R →
      |nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x -
        farFieldIndex 3 1 uInf (-x)| ≤ 3 / (R - 1) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hdist_lb : ∀ yHat : sphere (0 : Euc 3) 1, R - 1 ≤ ‖x - R • (yHat : Euc 3)‖ := by
      intro yHat
      have := norm_sub_norm_le (R • (yHat : Euc 3)) x
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hRpos.le,
        mem_sphere_zero_iff_norm.mp yHat.2, mul_one, hx] at this
      linarith
    have hus_meas : Measurable (fun y : sphere (0 : Euc 3) R ↦
        us (y : Euc 3) * star (freeSpaceGreen 3 1 x (y : Euc 3))) := by
      have hus_eq : (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) =
          fun y : sphere (0 : Euc 3) R ↦ (Complex.exp (Complex.I * (R : ℂ)) / (R : ℂ)) *
            ((1 : ℂ) + Complex.I * ((R⁻¹ * (y : Euc 3) 0 : ℝ) : ℂ)) := by
        ext y
        have hy_norm : ‖(y : Euc 3)‖ = R := mem_sphere_zero_iff_norm.mp y.2
        have hy_ne : (y : Euc 3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact hRpos.ne')
        simp [us, hy_ne, hy_norm, uInf]
      have hus_m : Measurable (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) := by
        rw [hus_eq]
        exact measurable_const.mul (measurable_const.add (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp
              measurable_subtype_coe)))))
      exact hus_m.mul (continuous_star.measurable.comp
        (continuous_freeSpaceGreen_sphere zero_lt_one (by linarith)).measurable)
    let f₁ : sphere (0 : Euc 3) 1 → ℂ := fun yHat ↦
      ((R / ‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ) * uInf yHat *
        Complex.exp (Complex.I * ((‖x - R • (yHat : Euc 3)‖ - R : ℝ) : ℂ))
    let f₂ : sphere (0 : Euc 3) 1 → ℂ := fun yHat ↦
      uInf yHat * Complex.exp (-Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ))
    have hnear_eq :
        nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x =
          ‖∫ yHat : sphere (0 : Euc 3) 1, f₁ yHat ∂μS‖ := by
      rw [nearFieldIndex_def, dsmOperator_def, integral_sphereSurfaceMeasure hRpos hus_meas,
        unitSphereArea_three]
      simp only [Nat.reduceSub]
      have hfactor : ∀ yHat : sphere (0 : Euc 3) 1,
          us (unitToSphere R hRpos yHat : Euc 3) *
              star (freeSpaceGreen 3 1 x (unitToSphere R hRpos yHat : Euc 3)) =
            Complex.exp (2 * Complex.I * (R : ℂ)) *
              (((4 * Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹ * f₁ yHat) := by
        intro yHat
        rw [coe_unitToSphere]
        have hyHat_norm : ‖(yHat : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
        have hRy_norm : ‖R • (yHat : Euc 3)‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hRpos.le, hyHat_norm, mul_one]
        have hRy_ne : R • (yHat : Euc 3) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hRy_norm]; exact hRpos.ne')
        have hus_val : us (R • (yHat : Euc 3)) =
            (Complex.exp (Complex.I * (R : ℂ)) / (R : ℂ)) * uInf yHat := by
          dsimp only [us]
          split_ifs with hy0
          · exact absurd hy0 hRy_ne
          · have hpt : (⟨‖R • (yHat : Euc 3)‖⁻¹ • (R • (yHat : Euc 3)), by
                rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                  inv_mul_cancel₀ (norm_ne_zero_iff.mpr hRy_ne)]⟩ :
                sphere (0 : Euc 3) 1) = yHat :=
              Subtype.ext (by simp [hRy_norm, smul_smul, inv_mul_cancel₀ hRpos.ne'])
            rw [hpt, hRy_norm]
        have hdist_pos : 0 < ‖x - R • (yHat : Euc 3)‖ := by linarith [hdist_lb yHat]
        have hne : x ≠ R • (yHat : Euc 3) := sub_ne_zero.mp (norm_pos_iff.mp hdist_pos)
        rw [hus_val, freeSpaceGreen_three hne]
        simp only [f₁, one_mul, star_div₀, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, map_neg, Complex.conj_I, neg_neg]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
        have hd_ne : (‖x - R • (yHat : Euc 3)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hdist_pos.ne'
        have hexp_split :
            Complex.exp (Complex.I * (R : ℂ)) *
                Complex.exp (Complex.I * ((‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ)) =
              Complex.exp (2 * Complex.I * (R : ℂ)) *
                Complex.exp (Complex.I * ((‖x - R • (yHat : Euc 3)‖ - R : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc (Complex.exp (Complex.I * (R : ℂ)) / (R : ℂ)) * uInf yHat *
              (Complex.exp (Complex.I * ((‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ)) /
                ((4 * Real.pi * ‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ))
            = (Complex.exp (Complex.I * (R : ℂ)) *
                Complex.exp (Complex.I * ((‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ))) * uInf yHat /
                ((R : ℂ) * ((4 * Real.pi * ‖x - R • (yHat : Euc 3)‖ : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hexp_split]; push_cast; field_simp [hpi_ne, hR_ne, hd_ne]
      simp_rw [hfactor, integral_const_mul]
      have hne : ((4 * Real.pi * R ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hc : ((4 * Real.pi * R ^ 2 : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * (R : ℂ)) *
            (((4 * Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹ *
              ∫ yHat : sphere (0 : Euc 3) 1, f₁ yHat ∂μS)) =
          Complex.exp (2 * Complex.I * (R : ℂ)) *
            ∫ yHat : sphere (0 : Euc 3) 1, f₁ yHat ∂μS := by
        field_simp [hne]
      rw [hc, norm_mul,
        show 2 * Complex.I * (R : ℂ) = ((2 * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hfar_eq :
        farFieldIndex 3 1 uInf (-x) = ‖∫ yHat : sphere (0 : Euc 3) 1, f₂ yHat ∂μS‖ := by
      have hu_m : Measurable uInf :=
        measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp measurable_subtype_coe)))
      have hm_far : Measurable (fun yHat : sphere (0 : Euc 3) 1 ↦
          uInf yHat * star (farFieldGreen 3 1 (-x) yHat)) :=
        hu_m.mul (continuous_star.measurable.comp (measurable_farFieldGreen 3 1 (-x)))
      rw [farFieldIndex_def, integral_sphereSurfaceMeasure zero_lt_one hm_far]
      have hunit : ∀ yHat : sphere (0 : Euc 3) 1, unitToSphere 1 zero_lt_one yHat = yHat :=
        fun yHat ↦ Subtype.ext (by simp)
      rw [unitSphereArea_three]
      simp only [Nat.reduceSub, one_pow, mul_one, ← integral_const_mul, hunit]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun yHat ↦ ?_)
      dsimp only [f₂]
      rw [farFieldGreen_three]
      simp only [inner_neg_left, Complex.ofReal_neg, Complex.ofReal_one, mul_one,
        star_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [map_mul, map_neg, map_neg, Complex.conj_I, Complex.conj_ofReal]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
    have huInf_cont : Continuous uInf :=
      continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val)))
    have hf₁_cont : Continuous f₁ :=
      (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun yHat ↦ by
        linarith [hdist_lb yHat])).mul huInf_cont |>.mul (by fun_prop)
    have hf₂_cont : Continuous f₂ := huInf_cont.mul (by fun_prop)
    have hf₁_int : Integrable f₁ μS :=
      hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf₂_int : Integrable f₂ μS :=
      hf₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hnear_eq, hfar_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← integral_sub hf₁_int hf₂_int]
    calc ‖∫ yHat, (f₁ yHat - f₂ yHat) ∂μS‖
        ≤ ∫ yHat, ‖f₁ yHat - f₂ yHat‖ ∂μS := norm_integral_le_integral_norm _
      _ ≤ ∫ _yHat : sphere (0 : Euc 3) 1, 3 / (R - 1) ∂μS := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun yHat ↦ ?_)
          dsimp only
          have hyHat_norm : ‖(yHat : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
          have hRy_norm : ‖R • (yHat : Euc 3)‖ = R := by
            rw [norm_smul, Real.norm_of_nonneg hRpos.le, hyHat_norm, mul_one]
          set a : ℝ := ‖x - R • (yHat : Euc 3)‖
          have ha_lb : R - 1 ≤ a := hdist_lb yHat
          have ha_pos : 0 < a := by linarith
          have ha_ub : a ≤ R + 1 :=
            (norm_sub_le _ _).trans_eq (by rw [hx, hRy_norm, add_comm])
          have hratio : |R / a - 1| ≤ 1 / (R - 1) := by
            rw [div_sub_one ha_pos.ne', abs_div, abs_of_pos ha_pos, abs_sub_comm]
            exact div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith, by linarith⟩)
              (by linarith) ha_lb
          have hinner_abs : |⟪x, (yHat : Euc 3)⟫_ℝ| ≤ 1 := by
            simpa [hx, hyHat_norm] using abs_real_inner_le_norm x (yHat : Euc 3)
          have hphase_diff : |(a - R) - (-⟪x, (yHat : Euc 3)⟫_ℝ)| ≤ 1 / (2 * (R - 1)) := by
            set b : ℝ := R - ⟪x, (yHat : Euc 3)⟫_ℝ
            have hb_lb : R - 1 ≤ b := by linarith [(abs_le.mp hinner_abs).2]
            have ha_sq : a ^ 2 = R ^ 2 - 2 * R * ⟪x, (yHat : Euc 3)⟫_ℝ + 1 := by
              dsimp [a]; rw [norm_sub_sq_real, hx, hRy_norm, real_inner_smul_right]; ring
            have hsq_diff : a ^ 2 - b ^ 2 = 1 - ⟪x, (yHat : Euc 3)⟫_ℝ ^ 2 := by
              rw [ha_sq]; dsimp [b]; ring
            have hinner_sq : ⟪x, (yHat : Euc 3)⟫_ℝ ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg ⟪x, (yHat : Euc 3)⟫_ℝ, hinner_abs]
            have hmul_nn : 0 ≤ (a - b) * (a + b) := by
              rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
              linarith
            have ha_ge_b : 0 ≤ a - b :=
              nonneg_of_mul_nonneg_left hmul_nn (by linarith)
            have habs_ab : |a - b| ≤ 1 / (2 * (R - 1)) := by
              rw [abs_of_nonneg ha_ge_b, le_div_iff₀ (by linarith)]
              calc (a - b) * (2 * (R - 1)) ≤ (a - b) * (a + b) :=
                    mul_le_mul_of_nonneg_left (by linarith) ha_ge_b
                _ = a ^ 2 - b ^ 2 := by ring
                _ ≤ 1 := by linarith [sq_nonneg ⟪x, (yHat : Euc 3)⟫_ℝ]
            rwa [show (a - R) - -⟪x, (yHat : Euc 3)⟫_ℝ = a - b by dsimp [b]; ring]
          have hu_bound : ‖uInf yHat‖ ≤ 2 := by
            have hy0 : |(yHat : Euc 3) 0| ≤ 1 := by
              calc |(yHat : Euc 3) 0| = ‖(yHat : Euc 3) 0‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖(yHat : Euc 3)‖ := PiLp.norm_apply_le (yHat : Euc 3) 0
                _ = 1 := hyHat_norm
            calc ‖(1 : ℂ) + Complex.I * ((yHat : Euc 3) 0 : ℂ)‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((yHat : Euc 3) 0 : ℂ)‖ := norm_add_le _ _
              _ ≤ 1 + 1 := by
                simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, add_le_add_iff_left, hy0]
              _ = 2 := by norm_num
          have hphase_norm :
              ‖Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) -
                  Complex.exp (-Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ))‖ ≤ 1 / (2 * (R - 1)) := by
            rw [show -Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ) =
                Complex.I * ((-⟪x, (yHat : Euc 3)⟫_ℝ : ℝ) : ℂ) by push_cast; ring]
            exact (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans hphase_diff
          have hsplit : f₁ yHat - f₂ yHat = uInf yHat *
              ((((R / a : ℝ) : ℂ) - 1) * Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) +
              (Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) -
                Complex.exp (-Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ)))) := by
            dsimp [f₁, f₂, a]; ring
          have hnorm_e1 : ‖Complex.exp (Complex.I * ((a - R : ℝ) : ℂ))‖ = 1 := by
            rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          have hnorm_r1 : ‖((R / a : ℝ) : ℂ) - 1‖ = |R / a - 1| := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [hsplit, norm_mul]
          calc ‖uInf yHat‖ *
                ‖(((R / a : ℝ) : ℂ) - 1) * Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) +
                  (Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) -
                    Complex.exp (-Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ)))‖
              ≤ ‖uInf yHat‖ *
                  (‖(((R / a : ℝ) : ℂ) - 1) * Complex.exp (Complex.I * ((a - R : ℝ) : ℂ))‖ +
                    ‖Complex.exp (Complex.I * ((a - R : ℝ) : ℂ)) -
                      Complex.exp (-Complex.I * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ))‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
            _ ≤ 2 * (1 / (R - 1) + 1 / (2 * (R - 1))) := by
                rw [norm_mul, hnorm_e1, mul_one, hnorm_r1]
                exact mul_le_mul hu_bound (add_le_add hratio hphase_norm)
                  (by positivity) zero_le_two
            _ = 3 / (R - 1) := by
                have hR1 : R - 1 ≠ 0 := by linarith
                field_simp [hR1]
                ring
      _ = 3 / (R - 1) := by rw [integral_const, probReal_univ, one_smul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (3 / ε + 2), fun R hR ↦ ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hR1_pos : 0 < R - 1 := by linarith
  calc dist (nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x)
        (farFieldIndex 3 1 uInf (-x))
      = |nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x -
          farFieldIndex 3 1 uInf (-x)| := Real.dist_eq _ _
    _ ≤ 3 / (R - 1) := hbound R hR2
    _ < ε := by
      rw [div_lt_iff₀ hR1_pos]
      have hdiv : 3 / ε < R - 1 := by linarith [le_trans (le_max_right _ _) hR]
      linarith [(div_lt_iff₀ hε).mp hdiv]

/-- **Refutation of `Φ^R(x) → C₃ Φ^∞(x)` for the literal Eq. (4) `ℝ³` Green's function**:
at `k = 1`, `x₀ = e₀`, `uInf(yHat) = 1 + i yHat₀`, and `us(y) = (exp(i ‖y‖) / ‖y‖) uInf(y / ‖y‖)`,
`Φ^∞(x₀) ≠ Φ^∞(-x₀)` while `Φ^R(x₀) → Φ^∞(-x₀)` and `Φ^R(-x₀) → Φ^∞(x₀)`. Hence no `C₃ : ℝ`
gives both `|Φ^R(x₀) - C₃ Φ^∞(x₀)| → 0` and `|Φ^R(-x₀) - C₃ Φ^∞(-x₀)| → 0` as `R → ∞`. -/
theorem nearFieldIndex_three_not_converge_to_farFieldIndex :
    let x₀ : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let uInf : sphere (0 : Euc 3) 1 → ℂ :=
      fun yHat ↦ (1 : ℂ) + Complex.I * ((yHat : Euc 3) 0 : ℂ)
    let us : Euc 3 → ℂ := fun y ↦
      if hy : y = 0 then 0
      else (Complex.exp (Complex.I * (‖y‖ : ℂ)) / (‖y‖ : ℂ)) *
        uInf ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    farFieldIndex 3 1 uInf x₀ ≠ farFieldIndex 3 1 uInf (-x₀) ∧
      Tendsto (fun R : ℝ ↦ nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x₀)
        atTop (𝓝 (farFieldIndex 3 1 uInf (-x₀))) ∧
      Tendsto
        (fun R : ℝ ↦ nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) (-x₀))
        atTop (𝓝 (farFieldIndex 3 1 uInf x₀)) ∧
      ¬ ∃ C₃ : ℝ,
        Tendsto
          (fun R : ℝ ↦
            |nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x₀ -
              C₃ * farFieldIndex 3 1 uInf x₀|)
          atTop (𝓝 0) ∧
        Tendsto
          (fun R : ℝ ↦
            |nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) (-x₀) -
              C₃ * farFieldIndex 3 1 uInf (-x₀)|)
          atTop (𝓝 0) := by
  intro x₀ uInf us
  obtain ⟨hpos, hneg, hcos_pos, hcos_lt_sin⟩ := farFieldIndex_counterexample_values
  have hne : farFieldIndex 3 1 uInf x₀ ≠ farFieldIndex 3 1 uInf (-x₀) := by
    rw [hpos, hneg]; linarith
  have htend₁ :
      Tendsto (fun R : ℝ ↦ nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) x₀)
        atTop (𝓝 (farFieldIndex 3 1 uInf (-x₀))) :=
    nearFieldIndex_three_tendsto_reflected (by simp [x₀])
  have htend₂ :
      Tendsto
        (fun R : ℝ ↦ nearFieldIndex 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us (y : Euc 3)) (-x₀))
        atTop (𝓝 (farFieldIndex 3 1 uInf x₀)) := by
    have h := nearFieldIndex_three_tendsto_reflected (x := -x₀) (by simp [x₀])
    rw [neg_neg] at h
    exact h
  refine ⟨hne, htend₁, htend₂, ?_⟩
  rintro ⟨C₃, hlim₁, hlim₂⟩
  have hlim_eq : ∀ {f : ℝ → ℝ} {L₁ L₂ : ℝ},
      Tendsto f atTop (𝓝 L₁) → Tendsto (fun R ↦ |f R - L₂|) atTop (𝓝 0) → L₂ = L₁ := by
    intro f L₁ L₂ hf hdiff
    have h0 : Tendsto (fun R ↦ f R - L₂) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
    have hf2 : Tendsto f atTop (𝓝 L₂) := by simpa using h0.add_const L₂
    exact (tendsto_nhds_unique hf hf2).symm
  have heq₁ : C₃ * farFieldIndex 3 1 uInf x₀ = farFieldIndex 3 1 uInf (-x₀) := hlim_eq htend₁ hlim₁
  have heq₂ : C₃ * farFieldIndex 3 1 uInf (-x₀) = farFieldIndex 3 1 uInf x₀ := hlim_eq htend₂ hlim₂
  have hsq : C₃ ^ 2 = 1 := by
    have hmul : (C₃ ^ 2 - 1) * farFieldIndex 3 1 uInf x₀ = 0 := by
      calc (C₃ ^ 2 - 1) * farFieldIndex 3 1 uInf x₀
          = C₃ * (C₃ * farFieldIndex 3 1 uInf x₀) - farFieldIndex 3 1 uInf x₀ := by ring
        _ = C₃ * farFieldIndex 3 1 uInf (-x₀) - farFieldIndex 3 1 uInf x₀ := by rw [heq₁]
        _ = 0 := sub_eq_zero.mpr heq₂
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h (by linarith : 0 < farFieldIndex 3 1 uInf x₀).ne'
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · rw [one_mul] at heq₁; exact hne heq₁
  · linarith

end Papers.arxiv_2305_00250
