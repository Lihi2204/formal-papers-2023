module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2304_04633.ConstitutiveTheory

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.Matrix

/-!
# Regularity Formulations and Constitutive Specializations (Sections 4.2–4.5)

This module formalizes the $L^\infty$ / $L^2$ regularity formulations of Section 4.2 and the
point-wise dissipation comparisons and limiting specializations of Sections 4.3–4.5 of Rajagopal
and Rodriguez (`arXiv:2304.04633v1`), building on `Papers.arxiv_2304_04633.ConstitutiveTheory`:

* **$L^\infty$ / $L^2$ formulations of Propositions 4.1–4.2**: `prop_maxdiss_of_bounded` and
  `prop_maxdissuniform_of_bounded`, establishing $L^2([0, L]; (\mathbb{R}^3)^4)$ and
  $(\mathbb{R}^3)^2 \times L^2([0, L]; (\mathbb{R}^3)^2)$ membership and uniqueness under uniform
  entrywise bounds and Loewner coercivity on $(\mathfrak{M}, \mathfrak{N}, \mathfrak{M}_d,
  \mathfrak{N}_d)$.
* **Point-wise dissipation rate comparison (Section 4.3)**: point-wise non-negativity for the
  local evolution model versus a concrete end-to-end quadratic-energy witness (`eq:quadenergy` with
  $u(s) = 1 - s$ on $[0, 3]$) showing $\xi(0, t) < 0$ for the homogeneous-natural-configuration
  model while $\int_0^3 \xi\,ds \ge 0$.
* **Limiting specializations (Sections 4.4–4.5)**: Kelvin–Voigt viscoelastic rods when $\psi$ is
  independent of $(\mathfrak{u}_d, \mathfrak{v}_d)$, hyperelastic rods as $\mathfrak{M},
  \mathfrak{N} \to 0$, and constrained maximization theorems for unshearable and
  inextensible-unshearable rods (`eq:mfmequ`–`eq:dotmfupeqinu`) with indeterminate shear/contact
  forces.

## Main declarations

* `prop_maxdiss_of_bounded`, `prop_maxdissuniform_of_bounded`: $L^\infty$ / $L^2$ regularity forms
  of Proposition 4.1 and Proposition 4.2.
* `local_model_pointwise_dissipation_nonneg`, `uniform_model_pointwise_dissipation_neg_example`,
  `uniform_model_pointwise_dissipation_neg_witness`: Section 4.3 point-wise vs. global comparison.
* `kelvinVoigt_constitutive_reduction`, `kelvinVoigt_of_independent_energy`,
  `hyperelastic_constitutive_reduction`: Section 4.4 Kelvin–Voigt and hyperelastic reductions.
* `unshearablePointwiseDissipation`, `unshearableTotalDissipation`,
  `unshearableDissipationSupply`, `unshearable_constitutive_reduction`: Section 4.5 unshearable
  variational maximization (`eq:constun`–`eq:dotmfvpequ`) with indeterminate shear forces
  $n_1, n_2$.
* `inextUnshPointwiseDissipation`, `inextUnshTotalDissipation`, `inextUnshDissipationSupply`,
  `inextensible_unshearable_constitutive_reduction`,
  `inextensible_unshearable_maxdiss_reduction`: Section 4.5 inextensible-unshearable maximization
  (`eq:constinun`–`eq:dotmfupeqinu`) with indeterminate contact force $\mathfrak{n}$.

## Source correspondence

* Section 4.2 (`Proposition 4.1` / `p:maxdiss`, `Proposition 4.2` / `p:maxdissuniform`,
  $L^\infty$ / $L^2$ setting): `prop_maxdiss_of_bounded`, `prop_maxdissuniform_of_bounded`.
* Section 4.3: `local_model_pointwise_dissipation_nonneg`,
  `uniform_model_pointwise_dissipation_neg_example`,
  `uniform_model_pointwise_dissipation_neg_witness`.
* Section 4.4 (`eq:4.42`–`eq:4.45`): `kelvinVoigt_constitutive_reduction`,
  `kelvinVoigt_of_independent_energy`, `hyperelastic_constitutive_reduction`.
* Section 4.5 (`eq:unshconst`–`eq:dotmfupeqinu`): `unshearable_constitutive_reduction`,
  `inextensible_unshearable_constitutive_reduction`, `inextensible_unshearable_maxdiss_reduction`.

## Formalization Notes

* See `Papers/arxiv_2304_04633/README.md` (`## Formalization Notes`) for the length scaling $L$ in
  Proposition 4.2 and typographical notes on Section 4.3 ($M_{d,33}$) and Section 4.5
  ($\partial_t v_3, \partial_t v_{d,3}$).
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix MeasureTheory intervalIntegral

section RegularityLp

private lemma abs_dotProduct_fin3_le {u v : Fin 3 → ℝ} : |u ⬝ᵥ v| ≤ 3 * ‖u‖ * ‖v‖ := by
  have hle : |u ⬝ᵥ v| ≤ ∑ i : Fin 3, |u i * v i| := by
    simpa only [dotProduct] using Finset.abs_sum_le_sum_abs (fun i ↦ u i * v i) Finset.univ
  have hterm : ∀ i : Fin 3, |u i * v i| ≤ ‖u‖ * ‖v‖ := fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
  calc
    |u ⬝ᵥ v| ≤ ∑ i : Fin 3, |u i * v i| := hle
    _ ≤ ∑ _i : Fin 3, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 3 * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

private lemma norm_matrix_mulVec_fin3_le {A : Matrix (Fin 3) (Fin 3) ℝ} (v : Fin 3 → ℝ)
    {C : ℝ} (hC : ∀ i j, |A i j| ≤ C) : ‖A *ᵥ v‖ ≤ 3 * C * ‖v‖ := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (A 0 0)) (hC 0 0)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Matrix.mulVec_apply, Real.norm_eq_abs]
  have h1 : |A.row i ⬝ᵥ v| ≤ ∑ j : Fin 3, |A i j * v j| := by
    simpa only [dotProduct, Matrix.row_apply] using
      Finset.abs_sum_le_sum_abs (fun j ↦ A i j * v j) Finset.univ
  have h2 : ∀ j : Fin 3, |A i j * v j| ≤ C * ‖v‖ := fun j ↦ by
    rw [abs_mul]
    exact mul_le_mul (hC i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
      (abs_nonneg _) hC0
  calc
    |A.row i ⬝ᵥ v| ≤ ∑ j : Fin 3, |A i j * v j| := h1
    _ ≤ ∑ _j : Fin 3, C * ‖v‖ := Finset.sum_le_sum fun j _ ↦ h2 j
    _ = 3 * C * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

private lemma abs_quadForm_fin3_le {A : Matrix (Fin 3) (Fin 3) ℝ} (v : Fin 3 → ℝ)
    {C : ℝ} (hC : ∀ i j, |A i j| ≤ C) : |v ⬝ᵥ (A *ᵥ v)| ≤ 9 * C * ‖v‖ ^ 2 := by
  have h1 := abs_dotProduct_fin3_le (u := v) (v := A *ᵥ v)
  have h2 := norm_matrix_mulVec_fin3_le v hC
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  calc
    |v ⬝ᵥ (A *ᵥ v)| ≤ 3 * ‖v‖ * ‖A *ᵥ v‖ := h1
    _ ≤ 3 * ‖v‖ * (3 * C * ‖v‖) := by gcongr
    _ = 9 * C * ‖v‖ ^ 2 := by ring

private lemma aestronglyMeasurable_matrix_mulVec_fin3
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ} {μ : Measure ℝ}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun s ↦ A s *ᵥ v s) μ :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)

private lemma aestronglyMeasurable_dotProduct_fin3
    {u v : ℝ → Fin 3 → ℝ} {μ : Measure ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun s ↦ u s ⬝ᵥ v s) μ :=
  (continuous_fst.dotProduct continuous_snd).comp_aestronglyMeasurable (hu.prodMk hv)

private lemma aestronglyMeasurable_matrix_inv_posDef
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {μ : Measure ℝ}
    (hA_meas : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun s ↦ (A s)⁻¹) μ := by
  have hdet_meas : AEStronglyMeasurable (fun s ↦ (A s).det) μ :=
    continuous_id.matrix_det.comp_aestronglyMeasurable hA_meas
  have hadj_meas : AEStronglyMeasurable (fun s ↦ (A s).adjugate) μ :=
    continuous_id.matrix_adjugate.comp_aestronglyMeasurable hA_meas
  have hinv_eq : (fun s ↦ (A s)⁻¹) = fun s ↦ ((A s).det)⁻¹ • (A s).adjugate := by
    ext s i j
    have h := congrFun (congrFun (Matrix.inv_def (A s)) i) j
    rwa [Ring.inverse_eq_inv] at h
  rw [hinv_eq]
  exact hdet_meas.inv₀.smul hadj_meas

private lemma inv_entry_bound_of_posDef_loewner
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∀ i j : Fin 3, |(A⁻¹) i j| ≤ c⁻¹ := by
  have hex_bound : ∀ v : Fin 3 → ℝ, ‖A⁻¹ *ᵥ v‖ ≤ c⁻¹ * Real.sqrt (v ⬝ᵥ v) := by
    intro v
    set y := A⁻¹ *ᵥ v
    have hy_nn : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_self_star_nonneg y
    have hv_nn : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_self_star_nonneg v
    have hy_dot : y ⬝ᵥ (A *ᵥ y) = v ⬝ᵥ y := by rw [posDef_mulVec_inv_mulVec hA, dotProduct_comm]
    have hcs : v ⬝ᵥ y ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (y ⬝ᵥ y) := by
      have hsq : (v ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ v) * (y ⬝ᵥ y) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
      calc
        v ⬝ᵥ y ≤ |v ⬝ᵥ y| := le_abs_self _
        _ = Real.sqrt ((v ⬝ᵥ y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((v ⬝ᵥ v) * (y ⬝ᵥ y)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (v ⬝ᵥ v) * Real.sqrt (y ⬝ᵥ y) := Real.sqrt_mul hv_nn _
    have hcy : c * (y ⬝ᵥ y) ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (y ⬝ᵥ y) :=
      (hlo y).trans (hy_dot ▸ hcs)
    have hsqrt_y : Real.sqrt (y ⬝ᵥ y) ≤ c⁻¹ * Real.sqrt (v ⬝ᵥ v) := by
      by_cases hy0 : y ⬝ᵥ y = 0
      · rw [hy0, Real.sqrt_zero]; positivity
      · have hsqrt_pos : 0 < Real.sqrt (y ⬝ᵥ y) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne hy_nn (Ne.symm hy0))
        have hsq' : y ⬝ᵥ y = Real.sqrt (y ⬝ᵥ y) * Real.sqrt (y ⬝ᵥ y) :=
          (Real.mul_self_sqrt hy_nn).symm
        have hcy' : (c * Real.sqrt (y ⬝ᵥ y)) * Real.sqrt (y ⬝ᵥ y) ≤
            Real.sqrt (v ⬝ᵥ v) * Real.sqrt (y ⬝ᵥ y) := by
          calc
            (c * Real.sqrt (y ⬝ᵥ y)) * Real.sqrt (y ⬝ᵥ y) = c * (y ⬝ᵥ y) := by
              rw [mul_assoc, ← hsq']
            _ ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (y ⬝ᵥ y) := hcy
        have h1 : c * Real.sqrt (y ⬝ᵥ y) ≤ Real.sqrt (v ⬝ᵥ v) :=
          le_of_mul_le_mul_right hcy' hsqrt_pos
        calc
          Real.sqrt (y ⬝ᵥ y) = c⁻¹ * (c * Real.sqrt (y ⬝ᵥ y)) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * Real.sqrt (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg _))]
    intro k
    have hk_sq : (y k) ^ 2 ≤ y ⬝ᵥ y := by
      simpa only [dotProduct, sq] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ k)
    have hk_abs : |y k| ≤ Real.sqrt (y ⬝ᵥ y) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hk_sq
    simpa [Real.norm_eq_abs] using hk_abs.trans hsqrt_y
  intro i j
  have hdot : stdBasis j ⬝ᵥ stdBasis j = 1 := by
    fin_cases j <;> simp [stdBasis_apply, dotProduct]
  have hcol := hex_bound (stdBasis j)
  rw [hdot, Real.sqrt_one, mul_one] at hcol
  have hij : (A⁻¹ *ᵥ stdBasis j) i = (A⁻¹) i j := by
    rw [show stdBasis j = Pi.single j 1 from funext fun k ↦ by
      simp [stdBasis_apply, Pi.single_apply]]
    rw [Matrix.mulVec_single]
    simp
  have hi_le : |(A⁻¹ *ᵥ stdBasis j) i| ≤ c⁻¹ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (A⁻¹ *ᵥ stdBasis j) i).trans hcol
  rwa [hij] at hi_le

private lemma intervalIntegrable_Icc_iff {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable f volume 0 L ↔ Integrable f (volume.restrict (Set.Icc 0 L)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL, IntegrableOn,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma intervalIntegrable_fin3_Icc_iff {f : ℝ → Fin 3 → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable f volume 0 L ↔ Integrable f (volume.restrict (Set.Icc 0 L)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL, IntegrableOn,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrable_quadForm_of_memLp_bounded
    {L : ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → Fin 3 → ℝ} {CA : ℝ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 L)))
    (hA_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |A s i j| ≤ CA)
    (hv_lp : MemLp v 2 (volume.restrict (Set.Icc 0 L))) :
    Integrable (fun s ↦ v s ⬝ᵥ (A s *ᵥ v s)) (volume.restrict (Set.Icc 0 L)) := by
  have hv_meas := hv_lp.aestronglyMeasurable
  have hq_meas := aestronglyMeasurable_dotProduct_fin3 hv_meas
    (aestronglyMeasurable_matrix_mulVec_fin3 hA_meas hv_meas)
  refine ((hv_lp.norm.integrable_sq).const_mul (9 * CA)).mono' hq_meas ?_
  filter_upwards [hA_bdd] with s hs
  simpa [Real.norm_eq_abs, mul_assoc] using abs_quadForm_fin3_le (v s) hs

private lemma integrable_dotProduct_of_linfty_memLp
    {L : ℝ} {f v : ℝ → Fin 3 → ℝ} {Cf : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 L)))
    (hf_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖f s‖ ≤ Cf)
    (hv_lp : MemLp v 2 (volume.restrict (Set.Icc 0 L))) :
    Integrable (fun s ↦ f s ⬝ᵥ v s) (volume.restrict (Set.Icc 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 L)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Icc_lt_top.ne
  have hd_meas := aestronglyMeasurable_dotProduct_fin3 hf_meas hv_lp.aestronglyMeasurable
  refine ((hv_lp.integrable (by norm_num)).norm.const_mul (3 * max Cf 0)).mono' hd_meas ?_
  filter_upwards [hf_bdd] with s hs
  have hcf : ‖f s‖ ≤ max Cf 0 := hs.trans (le_max_left _ _)
  have h3 : 0 ≤ 3 * ‖v s‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  calc
    ‖f s ⬝ᵥ v s‖ = |f s ⬝ᵥ v s| := Real.norm_eq_abs _
    _ ≤ 3 * ‖f s‖ * ‖v s‖ := abs_dotProduct_fin3_le
    _ = (3 * ‖v s‖) * ‖f s‖ := by ring
    _ ≤ (3 * ‖v s‖) * max Cf 0 := mul_le_mul_of_nonneg_left hcf h3
    _ = (3 * max Cf 0) * ‖v s‖ := by ring

private lemma memLp_inv_mulVec_of_bounded
    {L : ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ s, (A s).PosDef)
    {c Cf : ℝ} (hc : 0 < c)
    (hA_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A s *ᵥ x))
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 L)))
    {f : ℝ → Fin 3 → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 L)))
    (hf_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖f s‖ ≤ Cf) :
    MemLp (fun s ↦ (A s)⁻¹ *ᵥ f s) 2 (volume.restrict (Set.Icc 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 L)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Icc_lt_top.ne
  refine MemLp.of_bound
    (aestronglyMeasurable_matrix_mulVec_fin3 (aestronglyMeasurable_matrix_inv_posDef hA_meas)
      hf_meas) (3 * c⁻¹ * max Cf 0) ?_
  filter_upwards [hA_lo, hf_bdd] with s hs_lo hs_f
  calc
    ‖(A s)⁻¹ *ᵥ f s‖ ≤ 3 * c⁻¹ * ‖f s‖ :=
      norm_matrix_mulVec_fin3_le (f s) (inv_entry_bound_of_posDef_loewner (hA s) hc hs_lo)
    _ ≤ 3 * c⁻¹ * max Cf 0 :=
      mul_le_mul_of_nonneg_left (hs_f.trans (le_max_left _ _)) (by positivity)

private lemma integrable_inv_quad_of_bounded
    {L : ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ s, (A s).PosDef)
    {c Cf : ℝ} (hc : 0 < c)
    (hA_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A s *ᵥ x))
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 L)))
    {f : ℝ → Fin 3 → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 L)))
    (hf_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖f s‖ ≤ Cf) :
    Integrable (fun s ↦ ((A s)⁻¹ *ᵥ f s) ⬝ᵥ (A s *ᵥ ((A s)⁻¹ *ᵥ f s)))
      (volume.restrict (Set.Icc 0 L)) := by
  have hstar_lp := memLp_inv_mulVec_of_bounded hA hc hA_lo hA_meas hf_meas hf_bdd
  have hq_eq : (fun s ↦ ((A s)⁻¹ *ᵥ f s) ⬝ᵥ (A s *ᵥ ((A s)⁻¹ *ᵥ f s))) =
      fun s ↦ f s ⬝ᵥ ((A s)⁻¹ *ᵥ f s) := by
    ext s; exact posDef_inv_quad_eq (hA s) (f s)
  rw [hq_eq]
  exact integrable_dotProduct_of_linfty_memLp hf_meas hf_bdd hstar_lp

end RegularityLp

/-- **Proposition 4.1 (`\label{p:maxdiss}`, `L^∞` / `L^2` regularity form)**:
assuming `0 ≤ L`, `AEStronglyMeasurable` and `L^∞`-bounded fields `m_eff, n_eff, neg_grad_ud,
neg_grad_vd` on `[0, L]`, uniformly positive definite measurable viscosity matrices `M, N, Md, Nd`
bounded above in entries and coercive below by `c > 0`, the unique optimal rate tuple
`(dud_star, dvd_star, du_star, dv_star)` belongs to `L^2([0, L]; (ℝ³)^4)`, achieves the
maximum dissipation, and beats every `L^2([0, L]; (ℝ³)^4)` competitor `(ad, bd, a, b)` satisfying
the global dissipation balance constraint, with `a.e.` uniqueness on `Set.Ioc 0 L`. -/
theorem prop_maxdiss_of_bounded {L : ℝ} (hL : 0 ≤ L)
    {M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    (hMd : ∀ s, (Md s).PosDef) (hNd : ∀ s, (Nd s).PosDef)
    {c Cmat Cvec : ℝ} (hc : 0 < c) (_ : 0 ≤ Cmat)
    (hM_meas : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 L)))
    (hN_meas : AEStronglyMeasurable N (volume.restrict (Set.Icc 0 L)))
    (hMd_meas : AEStronglyMeasurable Md (volume.restrict (Set.Icc 0 L)))
    (hNd_meas : AEStronglyMeasurable Nd (volume.restrict (Set.Icc 0 L)))
    (hM_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |M s i j| ≤ Cmat)
    (hN_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |N s i j| ≤ Cmat)
    (hMd_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |Md s i j| ≤ Cmat)
    (hNd_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |Nd s i j| ≤ Cmat)
    (hM_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M s *ᵥ x))
    (hN_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (N s *ᵥ x))
    (hMd_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L),
      ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Md s *ᵥ x))
    (hNd_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L),
      ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Nd s *ᵥ x))
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hm_meas : AEStronglyMeasurable m_eff (volume.restrict (Set.Icc 0 L)))
    (hn_meas : AEStronglyMeasurable n_eff (volume.restrict (Set.Icc 0 L)))
    (hud_meas : AEStronglyMeasurable neg_grad_ud (volume.restrict (Set.Icc 0 L)))
    (hvd_meas : AEStronglyMeasurable neg_grad_vd (volume.restrict (Set.Icc 0 L)))
    (hm_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖m_eff s‖ ≤ Cvec)
    (hn_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖n_eff s‖ ≤ Cvec)
    (hud_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖neg_grad_ud s‖ ≤ Cvec)
    (hvd_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖neg_grad_vd s‖ ≤ Cvec) :
    let dud_star : ℝ → Fin 3 → ℝ := fun s ↦ (Md s)⁻¹ *ᵥ neg_grad_ud s
    let dvd_star : ℝ → Fin 3 → ℝ := fun s ↦ (Nd s)⁻¹ *ᵥ neg_grad_vd s
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
    (MemLp dud_star 2 (volume.restrict (Set.Icc 0 L)) ∧
      MemLp dvd_star 2 (volume.restrict (Set.Icc 0 L)) ∧
      MemLp du_star 2 (volume.restrict (Set.Icc 0 L)) ∧
      MemLp dv_star 2 (volume.restrict (Set.Icc 0 L))) ∧
    (∀ s, M s *ᵥ du_star s = m_eff s ∧ N s *ᵥ dv_star s = n_eff s ∧
      Md s *ᵥ dud_star s = neg_grad_ud s ∧ Nd s *ᵥ dvd_star s = neg_grad_vd s) ∧
    totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
        dud_star dvd_star du_star dv_star ∧
    ∀ (ad bd a b : ℝ → Fin 3 → ℝ),
      MemLp ad 2 (volume.restrict (Set.Icc 0 L)) →
      MemLp bd 2 (volume.restrict (Set.Icc 0 L)) →
      MemLp a 2 (volume.restrict (Set.Icc 0 L)) →
      MemLp b 2 (volume.restrict (Set.Icc 0 L)) →
      totalDissipation L M N Md Nd ad bd a b =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd ad bd a b →
      totalDissipation L M N Md Nd ad bd a b ≤
        totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star ∧
      (totalDissipation L M N Md Nd ad bd a b =
        totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star →
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
          ad s = dud_star s ∧ bd s = dvd_star s ∧ a s = du_star s ∧ b s = dv_star s) := by
  intro dud_star dvd_star du_star dv_star
  have hint_star : IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        (dud_star s) (dvd_star s) (du_star s) (dv_star s)) volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL]
    exact (((integrable_inv_quad_of_bounded hM hc hM_lo hM_meas hm_meas hm_bdd).add
      (integrable_inv_quad_of_bounded hN hc hN_lo hN_meas hn_meas hn_bdd)).add
      (integrable_inv_quad_of_bounded hMd hc hMd_lo hMd_meas hud_meas hud_bdd)).add
      (integrable_inv_quad_of_bounded hNd hc hNd_lo hNd_meas hvd_meas hvd_bdd)
  obtain ⟨heq_star, hsup_star, _, hopt⟩ :=
    prop_maxdiss hL hM hN hMd hNd m_eff n_eff neg_grad_ud neg_grad_vd hint_star
  refine ⟨⟨memLp_inv_mulVec_of_bounded hMd hc hMd_lo hMd_meas hud_meas hud_bdd,
      memLp_inv_mulVec_of_bounded hNd hc hNd_lo hNd_meas hvd_meas hvd_bdd,
      memLp_inv_mulVec_of_bounded hM hc hM_lo hM_meas hm_meas hm_bdd,
      memLp_inv_mulVec_of_bounded hN hc hN_lo hN_meas hn_meas hn_bdd⟩,
    heq_star, hsup_star, fun ad bd a b had hbd ha hb hconstr ↦ ?_⟩
  have hint_q : IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (ad s) (bd s) (a s) (b s))
      volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL]
    exact (((integrable_quadForm_of_memLp_bounded hM_meas hM_bdd ha).add
      (integrable_quadForm_of_memLp_bounded hN_meas hN_bdd hb)).add
      (integrable_quadForm_of_memLp_bounded hMd_meas hMd_bdd had)).add
      (integrable_quadForm_of_memLp_bounded hNd_meas hNd_bdd hbd)
  have hint_l : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s)
      volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL]
    exact (((integrable_dotProduct_of_linfty_memLp hm_meas hm_bdd ha).add
      (integrable_dotProduct_of_linfty_memLp hn_meas hn_bdd hb)).add
      (integrable_dotProduct_of_linfty_memLp hud_meas hud_bdd had)).add
      (integrable_dotProduct_of_linfty_memLp hvd_meas hvd_bdd hbd)
  exact hopt ad bd a b hint_q hint_l hconstr

/-- **Proposition 4.2 (`\label{p:maxdissuniform}`, `L^∞` / `L^2` regularity form)**:
assuming `0 < L`, `AEStronglyMeasurable` and `L^∞`-bounded fields on `[0, L]`, uniformly positive
definite measurable viscosity matrices `M, N`, and constant positive definite `Md, Nd`, the
length-scaled uniform rate `(dud_star, dvd_star, du_star, dv_star)` belongs to
`(ℝ³)^2 × L^2([0, L]; (ℝ³)^2)` and uniquely maximizes total dissipation among all
`(ℝ³)^2 × L^2([0, L]; (ℝ³)^2)` competitors satisfying the constraint. -/
theorem prop_maxdissuniform_of_bounded {L : ℝ} (hL : 0 < L)
    {M N : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    {Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hMd : Md.PosDef) (hNd : Nd.PosDef)
    {c Cmat Cvec : ℝ} (hc : 0 < c) (_ : 0 ≤ Cmat)
    (hM_meas : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 L)))
    (hN_meas : AEStronglyMeasurable N (volume.restrict (Set.Icc 0 L)))
    (hM_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |M s i j| ≤ Cmat)
    (hN_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ i j : Fin 3, |N s i j| ≤ Cmat)
    (hM_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M s *ᵥ x))
    (hN_lo : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ∀ x : Fin 3 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (N s *ᵥ x))
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hm_meas : AEStronglyMeasurable m_eff (volume.restrict (Set.Icc 0 L)))
    (hn_meas : AEStronglyMeasurable n_eff (volume.restrict (Set.Icc 0 L)))
    (hud_meas : AEStronglyMeasurable neg_grad_ud (volume.restrict (Set.Icc 0 L)))
    (hvd_meas : AEStronglyMeasurable neg_grad_vd (volume.restrict (Set.Icc 0 L)))
    (hm_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖m_eff s‖ ≤ Cvec)
    (hn_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖n_eff s‖ ≤ Cvec)
    (hud_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖neg_grad_ud s‖ ≤ Cvec)
    (hvd_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 L), ‖neg_grad_vd s‖ ≤ Cvec) :
    let int_ud : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_ud s
    let int_vd : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_vd s
    let dud_star : Fin 3 → ℝ := (L⁻¹) • (Md⁻¹ *ᵥ int_ud)
    let dvd_star : Fin 3 → ℝ := (L⁻¹) • (Nd⁻¹ *ᵥ int_vd)
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
    (MemLp du_star 2 (volume.restrict (Set.Icc 0 L)) ∧
      MemLp dv_star 2 (volume.restrict (Set.Icc 0 L))) ∧
    ((∀ s, M s *ᵥ du_star s = m_eff s ∧ N s *ᵥ dv_star s = n_eff s) ∧
      L • (Md *ᵥ dud_star) = int_ud ∧ L • (Nd *ᵥ dvd_star) = int_vd) ∧
    totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
        (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
        (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star ∧
    ∀ (ad bd : Fin 3 → ℝ) (a b : ℝ → Fin 3 → ℝ),
      MemLp a 2 (volume.restrict (Set.Icc 0 L)) →
      MemLp b 2 (volume.restrict (Set.Icc 0 L)) →
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          (fun _ ↦ ad) (fun _ ↦ bd) a b →
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b ≤
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star ∧
      (totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b =
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star →
        ad = dud_star ∧ bd = dvd_star ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), a s = du_star s ∧ b s = dv_star s) := by
  intro int_ud int_vd dud_star dvd_star du_star dv_star
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 L)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Icc_lt_top.ne
  have hint_ud : IntervalIntegrable neg_grad_ud volume 0 L :=
    (intervalIntegrable_fin3_Icc_iff hL.le).mpr (Integrable.of_bound hud_meas Cvec hud_bdd)
  have hint_vd : IntervalIntegrable neg_grad_vd volume 0 L :=
    (intervalIntegrable_fin3_Icc_iff hL.le).mpr (Integrable.of_bound hvd_meas Cvec hvd_bdd)
  have hint_uv : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL.le]
    have hfun : (fun s ↦ m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) =
        fun s ↦ ((M s)⁻¹ *ᵥ m_eff s) ⬝ᵥ (M s *ᵥ ((M s)⁻¹ *ᵥ m_eff s)) +
          ((N s)⁻¹ *ᵥ n_eff s) ⬝ᵥ (N s *ᵥ ((N s)⁻¹ *ᵥ n_eff s)) := by
      ext s; rw [posDef_inv_quad_eq (hM s), posDef_inv_quad_eq (hN s)]
    rw [hfun]
    exact (integrable_inv_quad_of_bounded hM hc hM_lo hM_meas hm_meas hm_bdd).add
      (integrable_inv_quad_of_bounded hN hc hN_lo hN_meas hn_meas hn_bdd)
  obtain ⟨heq_star, hsup_star, _, hopt⟩ := prop_maxdissuniform hL hM hN hMd hNd
    m_eff n_eff neg_grad_ud neg_grad_vd hint_ud hint_vd hint_uv
  refine ⟨⟨memLp_inv_mulVec_of_bounded hM hc hM_lo hM_meas hm_meas hm_bdd,
      memLp_inv_mulVec_of_bounded hN hc hN_lo hN_meas hn_meas hn_bdd⟩,
    heq_star, hsup_star, fun ad bd a b ha hb hconstr ↦ ?_⟩
  have hint_q : IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) Md Nd ad bd (a s) (b s)) volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL.le]
    exact (((integrable_quadForm_of_memLp_bounded hM_meas hM_bdd ha).add
      (integrable_quadForm_of_memLp_bounded hN_meas hN_bdd hb)).add
      (integrable_const _)).add (integrable_const _)
  have hint_l : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd)
      volume 0 L := by
    rw [intervalIntegrable_Icc_iff hL.le]
    exact (((integrable_dotProduct_of_linfty_memLp hm_meas hm_bdd ha).add
      (integrable_dotProduct_of_linfty_memLp hn_meas hn_bdd hb)).add
      (integrable_dotProduct_of_linfty_memLp hud_meas hud_bdd (memLp_const ad))).add
      (integrable_dotProduct_of_linfty_memLp hvd_meas hvd_bdd (memLp_const bd))
  exact hopt ad bd a b hint_q hint_l hconstr

/-! ### Point-wise dissipation rates and limiting specializations (Sections 4.3–4.5) -/

/-- Section 4.3 (`eq:4.36`): under the inhomogeneous constitutive and evolution equations
`(4.11)`–`(4.14)`, the point-wise dissipation rate `ξ` equals
`∂_t 𝔲 · 𝔐 ∂_t 𝔲 + ∂_t 𝔳 · 𝔑 ∂_t 𝔳 + ∂_t 𝔲_d · 𝔐_d ∂_t 𝔲_d + ∂_t 𝔳_d · 𝔑_d ∂_t 𝔳_d ≥ 0`. -/
theorem local_model_pointwise_dissipation_nonneg
    {M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hMd : Md.PosDef) (hNd : Nd.PosDef)
    {m n grad_u grad_v grad_ud grad_vd du dv dud dvd : Fin 3 → ℝ}
    (hm : m = grad_u + M *ᵥ du)
    (hn : n = grad_v + N *ᵥ dv)
    (hud : Md *ᵥ dud = -grad_ud)
    (hvd : Nd *ᵥ dvd = -grad_vd) :
    0 ≤ (m - grad_u) ⬝ᵥ du + (n - grad_v) ⬝ᵥ dv - grad_ud ⬝ᵥ dud - grad_vd ⬝ᵥ dvd := by
  have heq : (m - grad_u) ⬝ᵥ du + (n - grad_v) ⬝ᵥ dv - grad_ud ⬝ᵥ dud - grad_vd ⬝ᵥ dvd =
      pointwiseQuadDissipation M N Md Nd dud dvd du dv := by
    have hm' : m - grad_u = M *ᵥ du := by rw [hm, add_sub_cancel_left]
    have hn' : n - grad_v = N *ᵥ dv := by rw [hn, add_sub_cancel_left]
    have hud' : -grad_ud = Md *ᵥ dud := hud.symm
    have hvd' : -grad_vd = Nd *ᵥ dvd := hvd.symm
    rw [pointwiseQuadDissipation_def, hm', hn', sub_eq_add_neg, sub_eq_add_neg,
      ← neg_dotProduct, ← neg_dotProduct, hud', hvd', dotProduct_comm du, dotProduct_comm dv,
      dotProduct_comm dud, dotProduct_comm dvd]
  rw [heq]
  exact pointwiseQuadDissipation_nonneg hM hN hMd hNd dud dvd du dv

/-- Section 4.3 (`eq:4.41`): for the homogeneous-natural-configuration model with quadratic
energy `(4.38)` and diagonal viscosity `M_d`, at a point `s₀` where `u(s₀) > 0` and
`∫_0^L u(s) ds < 0` (with `∂_t 𝔲 = ∂_t 𝔳 = 0`, `𝔲_d = 0`, `𝔳 = 𝔳_d = e_3`, `𝔲(s) = u(s) e_3`),
the point-wise dissipation rate satisfies `ξ(s₀) = (A_{33}² / M_{d,33}) u(s₀) ∫_0^L u(s) ds < 0`. -/
theorem uniform_model_pointwise_dissipation_neg_example
    {L A33 Md33 : ℝ} (hA : 0 < A33) (hMd : 0 < Md33)
    {u : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < u s₀) (hint : ∫ s in (0 : ℝ)..L, u s < 0) :
    let grad_ud : ℝ → Fin 3 → ℝ := fun s ↦ ![0, 0, -A33 * u s]
    let dud : Fin 3 → ℝ := ![0, 0, (A33 / Md33) * ∫ s in (0 : ℝ)..L, u s]
    (-grad_ud s₀) ⬝ᵥ dud = (A33 ^ 2 / Md33) * u s₀ * (∫ s in (0 : ℝ)..L, u s) ∧
    (-grad_ud s₀) ⬝ᵥ dud < 0 := by
  intro grad_ud dud
  have heq : (-grad_ud s₀) ⬝ᵥ dud = (A33 ^ 2 / Md33) * u s₀ * (∫ s in (0 : ℝ)..L, u s) := by
    simp only [grad_ud, dud, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < (A33 ^ 2 / Md33) * u s₀ := mul_pos (div_pos (sq_pos_of_pos hA) hMd) hs₀
  exact mul_neg_of_pos_of_neg hpos hint

/-- Section 4.3 (`EvolvingNatConfigSCRod.tex:1067-1082`, `eq:quadenergy` + Proposition 4.2):
end-to-end instantiation on `[0, 3]` with `quadraticFreeEnergy` (positive diagonal
`A, B, A_d, B_d`), `M = N = 1`, positive diagonal `Md, Nd`, `du = dv = 0`, `u_d = 0`,
`v = v_d = e_3`, `u(s) = 1 - s`, and `s₀ = 0`, verifying all constitutive/evolution laws of
`prop_maxdissuniform`, global non-negativity `0 ≤ ∫ s in 0..3, xi s`, and negative pointwise
dissipation `xi 0 = (A33^2 / (3 * Md33)) * 1 * (-3 / 2) < 0`. -/
theorem uniform_model_pointwise_dissipation_neg_witness
    {A11 A22 A33 B11 B22 B33 Ad11 Ad22 Ad33 Bd11 Bd22 Bd33 Md11 Md22 Md33 Nd11 Nd22 Nd33 : ℝ}
    (hA33 : 0 < A33) (hMd11 : 0 < Md11) (hMd22 : 0 < Md22) (hMd33 : 0 < Md33)
    (hNd11 : 0 < Nd11) (hNd22 : 0 < Nd22) (hNd33 : 0 < Nd33) :
    let L : ℝ := 3
    let A := Matrix.diagonal ![A11, A22, A33]
    let B := Matrix.diagonal ![B11, B22, B33]
    let Ad := Matrix.diagonal ![Ad11, Ad22, Ad33]
    let Bd := Matrix.diagonal ![Bd11, Bd22, Bd33]
    let Md := Matrix.diagonal ![Md11, Md22, Md33]
    let Nd := Matrix.diagonal ![Nd11, Nd22, Nd33]
    let e3 : Fin 3 → ℝ := ![0, 0, 1]
    let psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun ud vd ↦
      (1 / 2 : ℝ) * (ud ⬝ᵥ (Ad *ᵥ ud)) + (1 / 2 : ℝ) * ((vd - e3) ⬝ᵥ (Bd *ᵥ (vd - e3)))
    let psi := quadraticFreeEnergy A B psi_d
    let u : ℝ → ℝ := fun s ↦ 1 - s
    let u_vec : ℝ → Fin 3 → ℝ := fun s ↦ ![0, 0, u s]
    let grad_u : ℝ → Fin 3 → ℝ := fun s ↦
      gradVec (fderiv ℝ (fun z ↦ psi 0 e3 z e3) (u_vec s))
    let grad_v : ℝ → Fin 3 → ℝ := fun s ↦
      gradVec (fderiv ℝ (fun z ↦ psi 0 e3 (u_vec s) z) e3)
    let grad_ud : ℝ → Fin 3 → ℝ := fun s ↦
      gradVec (fderiv ℝ (fun z ↦ psi z e3 (u_vec s) e3) 0)
    let grad_vd : ℝ → Fin 3 → ℝ := fun s ↦
      gradVec (fderiv ℝ (fun z ↦ psi 0 z (u_vec s) e3) e3)
    let m : ℝ → Fin 3 → ℝ := grad_u
    let n : ℝ → Fin 3 → ℝ := grad_v
    let dud : Fin 3 → ℝ := (L⁻¹) • (Md⁻¹ *ᵥ ∫ s in (0 : ℝ)..L, (-grad_ud s))
    let dvd : Fin 3 → ℝ := (L⁻¹) • (Nd⁻¹ *ᵥ ∫ s in (0 : ℝ)..L, (-grad_vd s))
    let xi : ℝ → ℝ := fun s ↦
      (m s - grad_u s) ⬝ᵥ 0 + (n s - grad_v s) ⬝ᵥ 0 - grad_ud s ⬝ᵥ dud - grad_vd s ⬝ᵥ dvd
    (∀ s, (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (0 : Fin 3 → ℝ) = m s - grad_u s ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (0 : Fin 3 → ℝ) = n s - grad_v s ∧
      L • (Md *ᵥ dud) = ∫ s in (0 : ℝ)..L, (-grad_ud s) ∧
      L • (Nd *ᵥ dvd) = ∫ s in (0 : ℝ)..L, (-grad_vd s)) ∧
    0 ≤ ∫ s in (0 : ℝ)..L, xi s ∧
    xi 0 = (A33 ^ 2 / (3 * Md33)) * 1 * (-(3 / 2 : ℝ)) ∧
    xi 0 < 0 := by
  intro L A B Ad Bd Md Nd e3 psi_d psi u u_vec grad_u grad_v grad_ud grad_vd m n dud dvd xi
  have hAs : A.IsSymm := Matrix.isSymm_diagonal _
  have hBs : B.IsSymm := Matrix.isSymm_diagonal _
  have hAds : Ad.IsSymm := Matrix.isSymm_diagonal _
  have hBds : Bd.IsSymm := Matrix.isSymm_diagonal _
  have hMd_pd : Md.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have hNd_pd : Nd.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have hneg_quad : ∀ (K : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
      (b - a) ⬝ᵥ (K *ᵥ (b - a)) = (a - b) ⬝ᵥ (K *ᵥ (a - b)) := fun K a b ↦ by
    rw [show b - a = -(a - b) by abel, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hpsi_swap : ∀ s, (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ psi p.1 p.2 (u_vec s) e3) =
      (fun p ↦ quadraticFreeEnergy A B (fun _ _ ↦ 0) (u_vec s) e3 p.1 p.2) +
        (fun p ↦ quadraticFreeEnergy Ad Bd (fun _ _ ↦ 0) 0 e3 p.1 p.2) := fun s ↦ by
    ext ⟨ud, vd⟩
    simp only [Pi.add_apply, psi, quadraticFreeEnergy_def, psi_d, hneg_quad A (u_vec s) ud,
      hneg_quad B e3 vd, sub_zero]
    ring
  have hfd_udvd : ∀ s, HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ psi p.1 p.2 (u_vec s) e3)
      ((dotProductCLM (-(A *ᵥ u_vec s))).comp (ContinuousLinearMap.fst ℝ _ _) +
        (dotProductCLM 0).comp (ContinuousLinearMap.snd ℝ _ _)) (0, e3) := fun s ↦ by
    have h1 := hasFDerivAt_quadraticFreeEnergy_uv hAs hBs (fun _ _ ↦ 0) (u_vec s) e3 0 e3
    have h2 := hasFDerivAt_quadraticFreeEnergy_uv hAds hBds (fun _ _ ↦ 0) 0 e3 0 e3
    have hsum := hpsi_swap s ▸ h1.add h2
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp [Matrix.mulVec_neg]
  have hud_grad : ∀ s : ℝ, grad_ud s = -(A *ᵥ u_vec s) := fun s ↦ by
    have hc := (hfd_udvd s).comp (0 : Fin 3 → ℝ)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 3 → ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) e3 _))
    have hder : HasFDerivAt (fun z ↦ psi z e3 (u_vec s) e3)
        (dotProductCLM (-(A *ᵥ u_vec s))) 0 :=
      hc.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp)
    simp [grad_ud, hder.fderiv]
  have hvd_grad : ∀ s : ℝ, grad_vd s = 0 := fun s ↦ by
    have hc := (hfd_udvd s).comp e3
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : Fin 3 → ℝ) e3).prodMk (hasFDerivAt_id (𝕜 := ℝ) e3))
    have hder : HasFDerivAt (fun z ↦ psi 0 z (u_vec s) e3) (dotProductCLM 0) e3 :=
      hc.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp)
    simp [grad_vd, hder.fderiv]
  have hu_int : ∫ s in (0 : ℝ)..L, u s = -(3 / 2 : ℝ) := by
    have hsub : ∫ s in (0 : ℝ)..L, ((1 : ℝ) - s) =
        (∫ _ in (0 : ℝ)..L, (1 : ℝ)) - ∫ s in (0 : ℝ)..L, s :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 L)
    rw [show (fun s ↦ u s) = fun s ↦ (1 : ℝ) - s from rfl, hsub,
      intervalIntegral.integral_const, integral_id]
    norm_num [L]
  have hneg_ud : ∀ s : ℝ, -grad_ud s = ![0, 0, A33 * u s] := fun s ↦ by
    rw [hud_grad s, neg_neg]
    ext i; fin_cases i <;> simp [A, u_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hint_ud : ∫ s in (0 : ℝ)..L, (-grad_ud s) = ![0, 0, A33 * (-(3 / 2 : ℝ))] := by
    have hfn : (fun s : ℝ ↦ -grad_ud s) = fun s ↦ (u s) • ![0, 0, A33] := by
      ext s i; rw [hneg_ud s]; fin_cases i <;> simp [mul_comm]
    rw [hfn, intervalIntegral.integral_smul_const, hu_int]
    ext i; fin_cases i <;> simp [mul_comm]
  have hint_vd : ∫ s in (0 : ℝ)..L, (-grad_vd s) = 0 := by simp [hvd_grad]
  have hdud_eq : dud = ![0, 0, (A33 / (3 * Md33)) * (-(3 / 2 : ℝ))] := by
    let x : Fin 3 → ℝ := ![0, 0, (A33 / (3 * Md33)) * (-(3 / 2 : ℝ))]
    have hx_mul : Md *ᵥ x = (L⁻¹) • ∫ s in (0 : ℝ)..L, (-grad_ud s) := by
      rw [hint_ud]
      ext i; fin_cases i <;> simp [Md, L, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hMd33.ne']
    calc
      dud = Md⁻¹ *ᵥ ((L⁻¹) • ∫ s in (0 : ℝ)..L, (-grad_ud s)) := by
        simp only [dud, Matrix.mulVec_smul]
      _ = Md⁻¹ *ᵥ (Md *ᵥ x) := by rw [hx_mul]
      _ = x := posDef_inv_mulVec_mulVec hMd_pd x
  have hxi_simp : ∀ s : ℝ, xi s = (-grad_ud s) ⬝ᵥ dud := fun s ↦ by
    simp [xi, m, n, hvd_grad, show dvd = 0 by simp [dvd, hint_vd], sub_self, neg_dotProduct]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..L, xi s := by
    have hint_neg_ud : IntervalIntegrable (fun s ↦ -grad_ud s) volume 0 L := by
      rw [show (fun s : ℝ ↦ -grad_ud s) = fun s ↦ (u s) • ![0, 0, A33] from
        funext fun s ↦ by ext i; rw [hneg_ud s]; fin_cases i <;> simp [mul_comm]]
      exact ((continuous_const.sub continuous_id).smul continuous_const).intervalIntegrable 0 L
    have hcomm : ∫ s in (0 : ℝ)..L, (-grad_ud s) ⬝ᵥ dud =
        (∫ s in (0 : ℝ)..L, (-grad_ud s)) ⬝ᵥ dud := by
      simpa only [dotProductCLM_apply, dotProduct_comm] using
        (dotProductCLM dud).intervalIntegral_comp_comm hint_neg_ud
    rw [funext hxi_simp, hcomm, hint_ud, hdud_eq]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hpos_val : 0 ≤ (A33 * -(3 / 2 : ℝ)) * (A33 / (3 * Md33) * -(3 / 2 : ℝ)) := by
      rw [show (A33 * -(3 / 2 : ℝ)) * (A33 / (3 * Md33) * -(3 / 2 : ℝ)) =
        (9 / 4 : ℝ) * (A33 ^ 2 / (3 * Md33)) by ring]
      positivity
    linarith
  have hxi0 : xi 0 = (A33 ^ 2 / (3 * Md33)) * 1 * (-(3 / 2 : ℝ)) := by
    rw [hxi_simp 0, hneg_ud 0, hdud_eq]
    simp only [u, sub_zero, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hxi0_neg : xi 0 < 0 := by
    rw [hxi0]
    have hpos : 0 < (A33 ^ 2 / (3 * Md33)) * 1 := by positivity
    linarith
  have hL0 : L ≠ 0 := by norm_num [L]
  refine ⟨fun s ↦ ⟨by simp [m], by simp [n], ?_, ?_⟩, hint_nonneg, hxi0, hxi0_neg⟩
  · simp only [dud, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hMd_pd, smul_smul,
      mul_inv_cancel₀ hL0, one_smul]
  · simp only [dvd, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hNd_pd, smul_smul,
      mul_inv_cancel₀ hL0, one_smul]

/-- Section 4.4 (`eq:4.42`–`eq:4.45`): when `ψ` is independent of `(𝔲_d, 𝔳_d)` so that
`∂_{𝔲_d} ψ = 0` and `∂_{𝔳_d} ψ = 0`, the evolution equations `(4.13)`–`(4.14)` yield
`∂_t 𝔲_d = 0` and `∂_t 𝔳_d = 0` (constant natural configuration, classical Kelvin–Voigt model). -/
theorem kelvinVoigt_constitutive_reduction
    {Md Nd : Matrix (Fin 3) (Fin 3) ℝ} (hMd : Md.PosDef) (hNd : Nd.PosDef)
    {dud dvd : Fin 3 → ℝ} (hud : Md *ᵥ dud = 0) (hvd : Nd *ᵥ dvd = 0) :
    dud = 0 ∧ dvd = 0 :=
  ⟨by rw [← posDef_inv_mulVec_mulVec hMd dud, hud, Matrix.mulVec_zero],
   by rw [← posDef_inv_mulVec_mulVec hNd dvd, hvd, Matrix.mulVec_zero]⟩

/-- Section 4.4 (`eq:4.42`–`eq:4.43`): if `ψ` is independent of `(u_d, v_d)` (`ψ u_d v_d u v =
ψ_uv u v`), its partial derivatives in `u_d` and `v_d` vanish identically, so the Proposition 4.1
equations force `dud = 0`, `dvd = 0`, and the Kelvin–Voigt laws `m = ∂_u ψ_uv + M u̇`,
`n = ∂_v ψ_uv + N v̇`. -/
theorem kelvinVoigt_of_independent_energy
    {M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (ψ_uv : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (u_d v_d u v m n dud dvd du dv : Fin 3 → ℝ)
    (hm : m = gradVec (fderiv ℝ (fun z ↦ ψ_uv z v) u) + M *ᵥ du)
    (hn : n = gradVec (fderiv ℝ (fun z ↦ ψ_uv u z) v) + N *ᵥ dv)
    (hud : Md *ᵥ dud = -gradVec (fderiv ℝ (fun _ : Fin 3 → ℝ ↦ ψ_uv u v) u_d))
    (hvd : Nd *ᵥ dvd = -gradVec (fderiv ℝ (fun _ : Fin 3 → ℝ ↦ ψ_uv u v) v_d)) :
    dud = 0 ∧ dvd = 0 ∧
    m = gradVec (fderiv ℝ (fun z ↦ ψ_uv z v) u) + M *ᵥ du ∧
    n = gradVec (fderiv ℝ (fun z ↦ ψ_uv u z) v) + N *ᵥ dv := by
  have hud0 : Md *ᵥ dud = 0 := by
    rw [hud, fderiv_const_apply, (gradVec_eq_zero_iff _).mpr rfl, neg_zero]
  have hvd0 : Nd *ᵥ dvd = 0 := by
    rw [hvd, fderiv_const_apply, (gradVec_eq_zero_iff _).mpr rfl, neg_zero]
  exact ⟨(kelvinVoigt_constitutive_reduction hMd hNd hud0 hvd0).1,
    (kelvinVoigt_constitutive_reduction hMd hNd hud0 hvd0).2, hm, hn⟩

/-- Section 4.4 (`eq:4.44`–`eq:4.45`): setting `M = 0` and `N = 0` in the Kelvin–Voigt relations
yields the classical hyperelastic constitutive equations `m = ∂_u ψ` and `n = ∂_v ψ`. -/
theorem hyperelastic_constitutive_reduction
    {m n grad_u grad_v du dv : Fin 3 → ℝ}
    (M N : Matrix (Fin 3) (Fin 3) ℝ) (hM0 : M = 0) (hN0 : N = 0)
    (hm : m = grad_u + M *ᵥ du) (hn : n = grad_v + N *ᵥ dv) :
    m = grad_u ∧ n = grad_v := by
  subst hM0; subst hN0; simpa only [Matrix.zero_mulVec, add_zero] using And.intro hm hn

/-! ### Unshearable and inextensible-unshearable reductions (Section 4.5) -/

/-- Point-wise dissipation rate `(4.48)` for an unshearable rod
(`v_1 = v_2 = v_{d,1} = v_{d,2} = 0`):
`∂_t 𝔲 · 𝔐 ∂_t 𝔲 + M_{33} (∂_t v_3)^2 + ∂_t 𝔲_d · 𝔐_d ∂_t 𝔲_d + M_{d,33} (∂_t v_{d,3})^2`. -/
def unshearablePointwiseDissipation
    (M Md : Matrix (Fin 3) (Fin 3) ℝ) (M33 Md33 : ℝ)
    (dud du : Fin 3 → ℝ) (dvd3 dv3 : ℝ) : ℝ :=
  du ⬝ᵥ (M *ᵥ du) + M33 * dv3 ^ 2 + dud ⬝ᵥ (Md *ᵥ dud) + Md33 * dvd3 ^ 2

/-- Integrated total dissipation rate `(4.48)` for an unshearable rod on `[0, L]`. -/
noncomputable def unshearableTotalDissipation (L : ℝ)
    (M Md : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (M33 Md33 : ℝ → ℝ)
    (dud du : ℝ → Fin 3 → ℝ) (dvd3 dv3 : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, unshearablePointwiseDissipation (M s) (Md s) (M33 s) (Md33 s)
    (dud s) (du s) (dvd3 s) (dv3 s)

/-- Global dissipation supply `(4.50)` (`eq:constun`) for an unshearable rod on `[0, L]`:
`∫_0^L [(𝔪 - ∂_𝔲 ψ) · ȧ + (n_3 - ∂_{v_3} ψ) b_3 - ∂_{𝔲_d} ψ · ȧ_d - (∂_{v_{d,3}} ψ) b_{d,3}] ds`. -/
noncomputable def unshearableDissipationSupply (L : ℝ)
    (m_eff neg_grad_ud : ℝ → Fin 3 → ℝ) (n3_eff neg_grad_vd3 : ℝ → ℝ)
    (ad a : ℝ → Fin 3 → ℝ) (bd3 b3 : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L,
    (m_eff s ⬝ᵥ a s + n3_eff s * b3 s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd3 s * bd3 s)

private lemma unshearable_diag_inv {c : ℝ} (hc : 0 < c) (y : ℝ) :
    (Matrix.diagonal ![1, 1, c])⁻¹ *ᵥ ![0, 0, y] = ![0, 0, c⁻¹ * y] := by
  have hpos : (Matrix.diagonal ![1, 1, c]).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> [norm_num; norm_num; exact hc]
  have hmul : Matrix.diagonal ![1, 1, c] *ᵥ ![0, 0, c⁻¹ * y] = ![0, 0, y] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_inv_cancel_left₀ hc.ne']
  rw [← hmul, posDef_inv_mulVec_mulVec hpos]

private lemma unshearable_diag_quad (c y : ℝ) :
    (![0, 0, y] : Fin 3 → ℝ) ⬝ᵥ (Matrix.diagonal ![1, 1, c] *ᵥ ![0, 0, y]) = c * y ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma unshearable_dot_e3 (x y : ℝ) :
    (![0, 0, x] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, y] = x * y := by
  simp only [dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Section 4.5 (`eq:unshconst`–`eq:dotmfvpequ`): variational maximization of the unshearable
dissipation rate `(4.48)` subject to the constraint `(4.50)` (`eq:constun`), proving existence,
optimality, and `a.e.` uniqueness of `(du*, dv3*, dud*, dvd3*)` satisfying `(4.51)–(4.54)` while
leaving transverse shear forces `n_1, n_2 : ℝ` completely indeterminate. -/
theorem unshearable_constitutive_reduction {L : ℝ} (hL : 0 ≤ L)
    {M Md : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ s, (M s).PosDef) (hMd : ∀ s, (Md s).PosDef)
    {M33 Md33 : ℝ → ℝ} (hM33 : ∀ s, 0 < M33 s) (hMd33 : ∀ s, 0 < Md33 s)
    (m_eff neg_grad_ud : ℝ → Fin 3 → ℝ) (n3_eff neg_grad_vd3 : ℝ → ℝ)
    (hint_star : IntervalIntegrable (fun s ↦
      unshearablePointwiseDissipation (M s) (Md s) (M33 s) (Md33 s)
        ((Md s)⁻¹ *ᵥ neg_grad_ud s) ((M s)⁻¹ *ᵥ m_eff s)
        ((Md33 s)⁻¹ * neg_grad_vd3 s) ((M33 s)⁻¹ * n3_eff s)) volume 0 L) :
    let dud_star : ℝ → Fin 3 → ℝ := fun s ↦ (Md s)⁻¹ *ᵥ neg_grad_ud s
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    let dvd3_star : ℝ → ℝ := fun s ↦ (Md33 s)⁻¹ * neg_grad_vd3 s
    let dv3_star : ℝ → ℝ := fun s ↦ (M33 s)⁻¹ * n3_eff s
    (∀ s, M s *ᵥ du_star s = m_eff s ∧ M33 s * dv3_star s = n3_eff s ∧
      Md s *ᵥ dud_star s = neg_grad_ud s ∧ Md33 s * dvd3_star s = neg_grad_vd3 s) ∧
    unshearableTotalDissipation L M Md M33 Md33 dud_star du_star dvd3_star dv3_star =
      unshearableDissipationSupply L m_eff neg_grad_ud n3_eff neg_grad_vd3
        dud_star du_star dvd3_star dv3_star ∧
    (∀ _n1 _n2 : ℝ, unshearableTotalDissipation L M Md M33 Md33
        dud_star du_star dvd3_star dv3_star =
      unshearableDissipationSupply L m_eff neg_grad_ud n3_eff neg_grad_vd3
        dud_star du_star dvd3_star dv3_star) ∧
    ∀ (ad a : ℝ → Fin 3 → ℝ) (bd3 b3 : ℝ → ℝ),
      IntervalIntegrable (fun s ↦
        unshearablePointwiseDissipation (M s) (Md s) (M33 s) (Md33 s)
          (ad s) (a s) (bd3 s) (b3 s)) volume 0 L →
      IntervalIntegrable (fun s ↦
        m_eff s ⬝ᵥ a s + n3_eff s * b3 s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd3 s * bd3 s)
        volume 0 L →
      unshearableTotalDissipation L M Md M33 Md33 ad a bd3 b3 =
        unshearableDissipationSupply L m_eff neg_grad_ud n3_eff neg_grad_vd3 ad a bd3 b3 →
      unshearableTotalDissipation L M Md M33 Md33 ad a bd3 b3 ≤
        unshearableTotalDissipation L M Md M33 Md33 dud_star du_star dvd3_star dv3_star ∧
      (unshearableTotalDissipation L M Md M33 Md33 ad a bd3 b3 =
        unshearableTotalDissipation L M Md M33 Md33 dud_star du_star dvd3_star dv3_star →
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
          ad s = dud_star s ∧ a s = du_star s ∧ bd3 s = dvd3_star s ∧ b3 s = dv3_star s) := by
  intro dud_star du_star dvd3_star dv3_star
  let N : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Matrix.diagonal ![1, 1, M33 s]
  let Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Matrix.diagonal ![1, 1, Md33 s]
  have hN : ∀ s, (N s).PosDef := fun s ↦
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> [norm_num; norm_num; exact hM33 s]
  have hNd : ∀ s, (Nd s).PosDef := fun s ↦
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> [norm_num; norm_num; exact hMd33 s]
  let bds : ℝ → Fin 3 → ℝ := fun s ↦ (Nd s)⁻¹ *ᵥ ![0, 0, neg_grad_vd3 s]
  let bs : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ ![0, 0, n3_eff s]
  have hbds : bds = fun s ↦ ![0, 0, dvd3_star s] :=
    funext fun s ↦ unshearable_diag_inv (hMd33 s) _
  have hbs : bs = fun s ↦ ![0, 0, dv3_star s] :=
    funext fun s ↦ unshearable_diag_inv (hM33 s) _
  have hq_fn : ∀ (ad a : ℝ → Fin 3 → ℝ) (bd3 b3 : ℝ → ℝ),
      (fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        (ad s) ![0, 0, bd3 s] (a s) ![0, 0, b3 s]) =
      fun s ↦ unshearablePointwiseDissipation (M s) (Md s) (M33 s) (Md33 s)
        (ad s) (a s) (bd3 s) (b3 s) := fun ad a bd3 b3 ↦ funext fun s ↦ by
    simp only [pointwiseQuadDissipation_def, unshearablePointwiseDissipation, N, Nd,
      unshearable_diag_quad]
  have hl_fn : ∀ (ad a : ℝ → Fin 3 → ℝ) (bd3 b3 : ℝ → ℝ),
      (fun s ↦ m_eff s ⬝ᵥ a s + ![0, 0, n3_eff s] ⬝ᵥ ![0, 0, b3 s] +
        neg_grad_ud s ⬝ᵥ ad s + ![0, 0, neg_grad_vd3 s] ⬝ᵥ ![0, 0, bd3 s]) =
      fun s ↦ m_eff s ⬝ᵥ a s + n3_eff s * b3 s + neg_grad_ud s ⬝ᵥ ad s +
        neg_grad_vd3 s * bd3 s := fun ad a bd3 b3 ↦ funext fun s ↦ by
    simp only [unshearable_dot_e3]
  have h1 : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
      ((Md s)⁻¹ *ᵥ neg_grad_ud s) (bds s) ((M s)⁻¹ *ᵥ m_eff s) (bs s)) volume 0 L := by
    change IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
      (dud_star s) (bds s) (du_star s) (bs s)) volume 0 L
    rw [hbds, hbs, hq_fn]; exact hint_star
  obtain ⟨heq, hsup, _, hopt⟩ := prop_maxdiss hL hM hN hMd hNd m_eff
    (fun s ↦ ![0, 0, n3_eff s]) neg_grad_ud (fun s ↦ ![0, 0, neg_grad_vd3 s]) h1
  have htot_star : totalDissipation L M N Md Nd dud_star bds du_star bs =
      unshearableTotalDissipation L M Md M33 Md33 dud_star du_star dvd3_star dv3_star := by
    rw [totalDissipation_def]
    unfold unshearableTotalDissipation
    rw [hbds, hbs, hq_fn]
  have hsup_star : dissipationSupply L m_eff (fun s ↦ ![0, 0, n3_eff s]) neg_grad_ud
      (fun s ↦ ![0, 0, neg_grad_vd3 s]) dud_star bds du_star bs =
      unshearableDissipationSupply L m_eff neg_grad_ud n3_eff neg_grad_vd3
        dud_star du_star dvd3_star dv3_star := by
    rw [dissipationSupply_def]
    unfold unshearableDissipationSupply
    rw [hbds, hbs, hl_fn]
  have hsup' : unshearableTotalDissipation L M Md M33 Md33 dud_star du_star dvd3_star dv3_star =
      unshearableDissipationSupply L m_eff neg_grad_ud n3_eff neg_grad_vd3
        dud_star du_star dvd3_star dv3_star := by
    rw [← htot_star, ← hsup_star]; exact hsup
  refine ⟨fun s ↦ ⟨(heq s).1, mul_inv_cancel_left₀ (hM33 s).ne' (n3_eff s), (heq s).2.2.1,
      mul_inv_cancel_left₀ (hMd33 s).ne' (neg_grad_vd3 s)⟩, hsup', fun _ _ ↦ hsup',
    fun ad a bd3 b3 hint_q hint_l hconstr ↦ ?_⟩
  have hconstr' : totalDissipation L M N Md Nd ad (fun s ↦ ![0, 0, bd3 s]) a
      (fun s ↦ ![0, 0, b3 s]) = dissipationSupply L m_eff (fun s ↦ ![0, 0, n3_eff s])
      neg_grad_ud (fun s ↦ ![0, 0, neg_grad_vd3 s]) ad (fun s ↦ ![0, 0, bd3 s]) a
      (fun s ↦ ![0, 0, b3 s]) := by
    rw [totalDissipation_def, dissipationSupply_def, hq_fn, hl_fn]
    exact hconstr
  obtain ⟨hle, huniq⟩ := hopt ad (fun s ↦ ![0, 0, bd3 s]) a (fun s ↦ ![0, 0, b3 s])
    (hq_fn ad a bd3 b3 ▸ hint_q) (hl_fn ad a bd3 b3 ▸ hint_l) hconstr'
  have had_tot : totalDissipation L M N Md Nd ad (fun s ↦ ![0, 0, bd3 s]) a
      (fun s ↦ ![0, 0, b3 s]) = unshearableTotalDissipation L M Md M33 Md33 ad a bd3 b3 := by
    rw [totalDissipation_def]
    unfold unshearableTotalDissipation
    rw [hq_fn]
  refine ⟨by rw [← had_tot, ← htot_star]; exact hle, fun heq_u ↦ ?_⟩
  filter_upwards [huniq (by rw [had_tot, htot_star]; exact heq_u)] with s hs
  refine ⟨hs.1, hs.2.2.1, ?_, ?_⟩
  · have h1 := congrFun hs.2.1 2
    simpa only [Nd, unshearable_diag_inv (hMd33 s), Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons] using h1
  · have h2 := congrFun hs.2.2.2 2
    simpa only [N, unshearable_diag_inv (hM33 s), Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons] using h2

/-- Point-wise dissipation rate `(4.55)` for an inextensible and unshearable rod (`v = v_d = e_3`):
`∂_t 𝔲 · 𝔐 ∂_t 𝔲 + ∂_t 𝔲_d · 𝔐_d ∂_t 𝔲_d`. -/
def inextUnshPointwiseDissipation (M Md : Matrix (Fin 3) (Fin 3) ℝ) (dud du : Fin 3 → ℝ) : ℝ :=
  du ⬝ᵥ (M *ᵥ du) + dud ⬝ᵥ (Md *ᵥ dud)

/-- Integrated total dissipation rate `(4.55)` for an inextensible and unshearable rod on
`[0, L]`. -/
noncomputable def inextUnshTotalDissipation (L : ℝ) (M Md : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (dud du : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, inextUnshPointwiseDissipation (M s) (Md s) (dud s) (du s)

/-- Global dissipation supply `(4.57)` (`eq:constinun`) for an inextensible and unshearable rod:
`∫_0^L [(𝔪 - ∂_𝔲 ψ) · ȧ - ∂_{𝔲_d} ψ · ȧ_d] ds`. -/
noncomputable def inextUnshDissipationSupply (L : ℝ) (m_eff neg_grad_ud : ℝ → Fin 3 → ℝ)
    (ad a : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, (m_eff s ⬝ᵥ a s + neg_grad_ud s ⬝ᵥ ad s)

/-- Section 4.5 (`eq:mfmequ`–`eq:dotmfvpeqinu`): point-wise constitutive relations for
inextensible-unshearable rods (`𝔳 = 𝔳_d = e_3`). -/
theorem inextensible_unshearable_constitutive_reduction
    {M Md : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) (hMd : Md.PosDef)
    (m neg_grad_u neg_grad_ud : Fin 3 → ℝ) :
    let du : Fin 3 → ℝ := M⁻¹ *ᵥ (m + neg_grad_u)
    let dud : Fin 3 → ℝ := Md⁻¹ *ᵥ neg_grad_ud
    m = -neg_grad_u + M *ᵥ du ∧ Md *ᵥ dud = neg_grad_ud := by
  intro du dud
  refine ⟨?_, posDef_mulVec_inv_mulVec hMd neg_grad_ud⟩
  have h1 : M *ᵥ du = m + neg_grad_u := posDef_mulVec_inv_mulVec hM (m + neg_grad_u)
  rw [h1]
  abel

/-- Section 4.5 (`eq:constinun`–`eq:dotmfupeqinu`): variational maximization of the
inextensible-unshearable dissipation rate `(4.55)` subject to the constraint `(4.57)` on `[0, L]`,
proving existence, optimality, and `a.e.` uniqueness of `(du*, dud*)` satisfying
`m = ∂_u ψ + M u̇` and `M_d u̇_d = -∂_{u_d} ψ`, independent of any indeterminate contact force
`n : Fin 3 → ℝ`. -/
theorem inextensible_unshearable_maxdiss_reduction {L : ℝ} (hL : 0 ≤ L)
    {M Md : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ s, (M s).PosDef) (hMd : ∀ s, (Md s).PosDef)
    (m_eff neg_grad_ud : ℝ → Fin 3 → ℝ)
    (hint_star : IntervalIntegrable (fun s ↦
      inextUnshPointwiseDissipation (M s) (Md s)
        ((Md s)⁻¹ *ᵥ neg_grad_ud s) ((M s)⁻¹ *ᵥ m_eff s)) volume 0 L) :
    let dud_star : ℝ → Fin 3 → ℝ := fun s ↦ (Md s)⁻¹ *ᵥ neg_grad_ud s
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    (∀ s, M s *ᵥ du_star s = m_eff s ∧ Md s *ᵥ dud_star s = neg_grad_ud s) ∧
    inextUnshTotalDissipation L M Md dud_star du_star =
      inextUnshDissipationSupply L m_eff neg_grad_ud dud_star du_star ∧
    (∀ _n : Fin 3 → ℝ, inextUnshTotalDissipation L M Md dud_star du_star =
      inextUnshDissipationSupply L m_eff neg_grad_ud dud_star du_star) ∧
    ∀ (ad a : ℝ → Fin 3 → ℝ),
      IntervalIntegrable (fun s ↦
        inextUnshPointwiseDissipation (M s) (Md s) (ad s) (a s)) volume 0 L →
      IntervalIntegrable (fun s ↦ m_eff s ⬝ᵥ a s + neg_grad_ud s ⬝ᵥ ad s) volume 0 L →
      inextUnshTotalDissipation L M Md ad a =
        inextUnshDissipationSupply L m_eff neg_grad_ud ad a →
      inextUnshTotalDissipation L M Md ad a ≤
        inextUnshTotalDissipation L M Md dud_star du_star ∧
      (inextUnshTotalDissipation L M Md ad a =
        inextUnshTotalDissipation L M Md dud_star du_star →
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), ad s = dud_star s ∧ a s = du_star s) := by
  intro dud_star du_star
  have hq_fn : ∀ ad a : ℝ → Fin 3 → ℝ,
      (fun s ↦ pointwiseQuadDissipation (M s) 1 (Md s) 1 (ad s) 0 (a s) 0) =
      fun s ↦ inextUnshPointwiseDissipation (M s) (Md s) (ad s) (a s) := fun ad a ↦ funext fun s ↦
    by simp [pointwiseQuadDissipation_def, inextUnshPointwiseDissipation]
  have hl_fn : ∀ ad a : ℝ → Fin 3 → ℝ,
      (fun s ↦ m_eff s ⬝ᵥ a s + (0 : Fin 3 → ℝ) ⬝ᵥ 0 + neg_grad_ud s ⬝ᵥ ad s +
        (0 : Fin 3 → ℝ) ⬝ᵥ 0) =
      fun s ↦ m_eff s ⬝ᵥ a s + neg_grad_ud s ⬝ᵥ ad s := fun ad a ↦ funext fun s ↦ by simp
  have h1 : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) 1 (Md s) 1
      ((Md s)⁻¹ *ᵥ neg_grad_ud s) ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0)
      ((M s)⁻¹ *ᵥ m_eff s) ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0)) volume 0 L := by
    simp only [Matrix.mulVec_zero]
    change IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) 1 (Md s) 1
      (dud_star s) 0 (du_star s) 0) volume 0 L
    rw [hq_fn]; exact hint_star
  obtain ⟨heq, hsup, _, hopt⟩ := prop_maxdiss hL hM (fun _ ↦ Matrix.PosDef.one) hMd
    (fun _ ↦ Matrix.PosDef.one) m_eff (fun _ ↦ 0) neg_grad_ud (fun _ ↦ 0) h1
  have htot_star : totalDissipation L M (fun _ ↦ 1) Md (fun _ ↦ 1) dud_star
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0) du_star
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0) =
      inextUnshTotalDissipation L M Md dud_star du_star := by
    rw [totalDissipation_def]
    unfold inextUnshTotalDissipation
    simp only [Matrix.mulVec_zero, hq_fn]
  have hsup_star : dissipationSupply L m_eff (fun _ ↦ 0) neg_grad_ud (fun _ ↦ 0) dud_star
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0) du_star
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ 0) =
      inextUnshDissipationSupply L m_eff neg_grad_ud dud_star du_star := by
    rw [dissipationSupply_def]
    unfold inextUnshDissipationSupply
    simp only [Matrix.mulVec_zero, hl_fn]
  have hsup' : inextUnshTotalDissipation L M Md dud_star du_star =
      inextUnshDissipationSupply L m_eff neg_grad_ud dud_star du_star := by
    rw [← htot_star, ← hsup_star]; exact hsup
  refine ⟨fun s ↦ ⟨(heq s).1, (heq s).2.2.1⟩, hsup', fun _ ↦ hsup',
    fun ad a hint_q hint_l hconstr ↦ ?_⟩
  have hconstr' : totalDissipation L M (fun _ ↦ 1) Md (fun _ ↦ 1) ad (fun _ ↦ 0) a (fun _ ↦ 0) =
      dissipationSupply L m_eff (fun _ ↦ 0) neg_grad_ud (fun _ ↦ 0)
        ad (fun _ ↦ 0) a (fun _ ↦ 0) := by
    rw [totalDissipation_def, dissipationSupply_def, hq_fn, hl_fn]
    exact hconstr
  obtain ⟨hle, huniq⟩ := hopt ad (fun _ ↦ 0) a (fun _ ↦ 0)
    (hq_fn ad a ▸ hint_q) (hl_fn ad a ▸ hint_l) hconstr'
  have had_tot : totalDissipation L M (fun _ ↦ 1) Md (fun _ ↦ 1) ad (fun _ ↦ 0) a (fun _ ↦ 0) =
      inextUnshTotalDissipation L M Md ad a := by
    rw [totalDissipation_def]
    unfold inextUnshTotalDissipation
    rw [hq_fn]
  refine ⟨by rw [← had_tot, ← htot_star]; exact hle, fun heq_in ↦ ?_⟩
  filter_upwards [huniq (by rw [had_tot, htot_star]; exact heq_in)] with s hs
  exact ⟨hs.1, hs.2.2.1⟩

end Papers.arxiv_2304_04633
