module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BoseEinsteinAsymptotics
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Papers.arxiv_2312_16585.QuantumBGK

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2312_16585.PolylogQuadrature

/-!
# Nonlinear $(z, T)$ Moment System, Bose–Fermi Monotonicity, Sommerfeld Limit, and Pauli Bound

Formalization of Section 4.2 of Li, Lu, and Wang (`arXiv:2312.16585v1`):
the general-$D$ polylogarithm nonlinear system `\eqref{eq:newsystem}`, equivalence with
`MatchesMacroMoments` on `quantumMaxwellian`, the $D = 3$ reduction `\eqref{eq:equation-z}`,
monotonicity, continuity, limits, and derivatives of $\mathcal{B}(y)$ and $\mathcal{F}(y)$,
Sommerfeld's $y \to -\infty$ limit `\eqref{eq:limF}`, unique $(z, T)$ solvability and BEC
threshold, the Pauli-exclusion saturation bound (Lemma 1) yielding unique
$(z, T)$ solvability for every continuous Pauli-bounded distribution, and the scalar Newton
iteration step and stopping criterion `\eqref{eq:stop_criterion}`.

## Source correspondence

* `article_model.tex`, Section 4.2 (`\label{sec:solve}`, L433–576): `\label{eq:newsystem}`,
  `\label{eq:stop_criterion}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: General-$D$ Nonlinear System and $D = 3$ Reduction -/

/-- General-$D$ polylogarithm nonlinear system for macroscopic density $\rho$, specific internal
energy $e_0$, quantum parameter $\theta_0 \ne 0$, and equilibrium parameters $(z, T)$. -/
def SatisfiesNonlinearSystem (D : ℕ) (ρ e₀ θ₀ z T : ℝ) : Prop :=
  ρ = -(1 / θ₀) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
      Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) ∧
    ρ * e₀ = -((D : ℝ) / (2 * θ₀)) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
      T ^ (((2 + D : ℕ) : ℝ) / 2) *
      Real.boseEinsteinIntegral (((2 + D : ℕ) : ℝ) / 2) (-z * θ₀)

/-- Definitional unfolding of `SatisfiesNonlinearSystem`. -/
theorem satisfiesNonlinearSystem_def (D : ℕ) (ρ e₀ θ₀ z T : ℝ) :
    SatisfiesNonlinearSystem D ρ e₀ θ₀ z T ↔
      ρ = -(1 / θ₀) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
          Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) ∧
        ρ * e₀ = -((D : ℝ) / (2 * θ₀)) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
          T ^ (((2 + D : ℕ) : ℝ) / 2) *
          Real.boseEinsteinIntegral (((2 + D : ℕ) : ℝ) / 2) (-z * θ₀) := by
  exact Iff.rfl

@[simp, grind =]
lemma satisfiesNonlinearSystem_iff (D : ℕ) (ρ e₀ θ₀ z T : ℝ) :
    SatisfiesNonlinearSystem D ρ e₀ θ₀ z T ↔
      ρ = -θ₀⁻¹ * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
          Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) ∧
        ρ * e₀ = -((D : ℝ) / (2 * θ₀)) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
          T ^ ((2 + (D : ℝ)) / 2) *
          Real.boseEinsteinIntegral ((2 + (D : ℝ)) / 2) (-z * θ₀) := by
  simp [satisfiesNonlinearSystem_def]

private lemma macroDensity_polylog_rhs_pos {D : ℕ} {θ₀ z T : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)) :
    0 < -(1 / θ₀) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
      Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) := by
  have hpow : 0 < (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  rcases hdom with ⟨hsub, hD⟩ | ⟨hcrit, hD3⟩
  · have hD2 : (0 : ℝ) < (D : ℝ) / 2 := by positivity
    rcases lt_or_gt_of_ne hθ with hθn | hθp
    · have hli := Real.boseEinsteinIntegral_pos_of_mem_Ioo hD2 (y := -z * θ₀)
        ⟨by nlinarith, by linarith⟩
      exact mul_pos (by nlinarith [div_neg_of_pos_of_neg one_pos hθn]) hli
    · have hli := Real.boseEinsteinIntegral_neg_of_neg hD2 (x := -z * θ₀) (by nlinarith)
      have h1 : 0 < -(1 / θ₀) * Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) :=
        mul_pos_of_neg_of_neg (neg_neg_iff_pos.mpr (div_pos one_pos hθp)) hli
      nlinarith
  · have hθn : θ₀ < 0 := by nlinarith
    have hD2 : (1 : ℝ) < (D : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD3
      linarith
    have hli : 0 < Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) := by
      rw [show -z * θ₀ = 1 by linarith]
      exact Real.boseEinsteinIntegral_one_right_pos hD2
    exact mul_pos (by nlinarith [div_neg_of_pos_of_neg one_pos hθn]) hli

private lemma macroVelocity_quantumMaxwellian_full {D : ℕ} {z T θ₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin D)) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)) :
    macroVelocity (quantumMaxwellian z u T θ₀) = u := by
  have hρ_ne : macroDensity (quantumMaxwellian z u T θ₀) ≠ 0 :=
    ((macroDensity_quantumMaxwellian_eq_polylog u hz hT hθ hdom).symm ▸
      macroDensity_polylog_rhs_pos hz hT hθ hdom).ne'
  rcases hdom with ⟨hsub, _⟩ | ⟨hcrit, hD3⟩
  · have hθz : 0 < z⁻¹ + θ₀ := by
      have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      nlinarith
    exact macroVelocity_quantumMaxwellian hz hT hθz u
  · have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
      Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
    have h0 : Integrable (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin D)) T θ₀) := by
      simpa [velocityMonomial_zero] using
        integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical (D := D) (α := 0)
          hz hT hcrit (by simp; omega)
    have hM : Integrable (quantumMaxwellian z u T θ₀) := by
      have hsh : quantumMaxwellian z u T θ₀ = fun v ↦ quantumMaxwellian z 0 T θ₀ (v - u) := by
        ext v; simp [quantumMaxwellian_def]
      rw [hsh]; exact h0.comp_sub_right u
    have hsq_k : ∀ k : Fin D, Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
        quantumMaxwellian z 0 T θ₀ w * (w k) ^ 2) := fun k ↦ by
      have hsum : (∑ d : Fin D, Pi.single k 2 d) = 2 := by
        rw [Finset.sum_eq_single k (fun _ _ h ↦ Pi.single_eq_of_ne h 2) (by simp),
          Pi.single_eq_same]
      simpa [velocityMonomial_single] using
        integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical (D := D)
          (α := Pi.single k 2) hz hT hcrit (by rw [hsum]; omega)
    have hsq : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
        ∑ k : Fin D, quantumMaxwellian z 0 T θ₀ w * (w k) ^ 2) := by
      have : ∀ s : Finset (Fin D), Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
          ∑ k ∈ s, quantumMaxwellian z 0 T θ₀ w * (w k) ^ 2) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hks ih => simp_rw [Finset.sum_insert hks]; exact (hsq_k k).add ih
      exact this Finset.univ
    have h0_meas : Measurable (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin D)) T θ₀) := by
      rw [funext (quantumMaxwellian_def z 0 T θ₀)]; fun_prop
    have h0_smul : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
        quantumMaxwellian z 0 T θ₀ w • w) := by
      refine (h0.add hsq).mono' (h0_meas.smul measurable_id).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin D)))]
        with w hw
      have hpos : 0 ≤ quantumMaxwellian z 0 T θ₀ w :=
        (quantumMaxwellian_pos_of_bose_critical hz hT hcrit 0 hw).le
      dsimp only [Pi.add_apply]
      rw [norm_smul, Real.norm_of_nonneg hpos, ← Finset.mul_sum,
        show ∑ k : Fin D, (w k) ^ 2 = ‖w‖ ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]]
      nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
    have hMv : Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v) := by
      have heq : (fun v ↦ quantumMaxwellian z u T θ₀ v • v) =
          fun v ↦ quantumMaxwellian z 0 T θ₀ (v - u) • (v - u) +
            quantumMaxwellian z u T θ₀ v • u := by
        ext v i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
          quantumMaxwellian_def, sub_zero]
        ring
      rw [heq]; exact (h0_smul.comp_sub_right u).add (hM.smul_const u)
    exact macroVelocity_quantumMaxwellian_of_integrable hM hMv hρ_ne

/-- Equivalence between `MatchesMacroMoments` for `quantumMaxwellian z (macroVelocity f) T θ₀`
and `SatisfiesNonlinearSystem` across `(-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)`. -/
theorem matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem
    {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ₀ z T : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)) :
    MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f ↔
      SatisfiesNonlinearSystem D (macroDensity f) (macroInternalEnergy f) θ₀ z T := by
  have hd_eq := macroDensity_quantumMaxwellian_eq_polylog (macroVelocity f) hz hT hθ hdom
  have he_eq := integral_norm_sub_sq_quantumMaxwellian_eq_polylog (macroVelocity f) hz hT hθ hdom
  have hrhs_pos := macroDensity_polylog_rhs_pos hz hT hθ hdom
  rw [matchesMacroMoments_iff, satisfiesNonlinearSystem_def]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hρ : macroDensity f = -(1 / θ₀) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
        Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) := by
      rw [macroDensity_def, ← h1, ← macroDensity_def, hd_eq]
    have hρ_ne : macroDensity f ≠ 0 := (hρ ▸ hrhs_pos).ne'
    refine ⟨hρ, ?_⟩; rw [macroInternalEnergy_def, ← he_eq, ← h3]; field_simp [hρ_ne]
  · have hρ_ne : macroDensity f ≠ 0 := (h1 ▸ hrhs_pos).ne'
    have h1' : (∫ v, quantumMaxwellian z (macroVelocity f) T θ₀ v) = ∫ v, f v := by
      rw [← macroDensity_def, hd_eq, ← h1, macroDensity_def]
    refine ⟨h1', ?_, ?_⟩
    · have huM := macroVelocity_quantumMaxwellian_full (macroVelocity f) hz hT hθ hdom
      have hρM_ne : macroDensity (quantumMaxwellian z (macroVelocity f) T θ₀) ≠ 0 := by
        rw [macroDensity_def, h1', ← macroDensity_def]; exact hρ_ne
      calc (∫ v, quantumMaxwellian z (macroVelocity f) T θ₀ v • v)
          = macroDensity (quantumMaxwellian z (macroVelocity f) T θ₀) •
              macroVelocity (quantumMaxwellian z (macroVelocity f) T θ₀) := by
            rw [macroVelocity_def (quantumMaxwellian z (macroVelocity f) T θ₀), smul_smul,
              mul_inv_cancel₀ hρM_ne, one_smul]
        _ = macroDensity f • macroVelocity f := by
            rw [huM, macroDensity_def, h1', ← macroDensity_def]
        _ = ∫ v, f v • v := by
            rw [macroVelocity_def f, smul_smul, mul_inv_cancel₀ hρ_ne, one_smul]
    · have hhalf : (1 / 2 : ℝ) * ∫ v, ‖v - macroVelocity f‖ ^ 2 *
          quantumMaxwellian z (macroVelocity f) T θ₀ v = macroDensity f * macroInternalEnergy f :=
        he_eq.trans h2.symm
      rw [macroInternalEnergy_def] at hhalf
      have : (1 / 2 : ℝ) * ∫ v, ‖v - macroVelocity f‖ ^ 2 *
          quantumMaxwellian z (macroVelocity f) T θ₀ v =
          (1 / 2 : ℝ) * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
        rw [hhalf]; field_simp [hρ_ne]
      linarith

private lemma polylog_three_halves_five_halves_sign {θ₀ z : ℝ} (hz : 0 < z) (hθ : θ₀ ≠ 0)
    (hdom : -1 ≤ z * θ₀) :
    let L₃ := Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)
    let L₅ := Real.boseEinsteinIntegral (5 / 2) (-z * θ₀)
    0 < |L₃| ∧ 0 < |L₅| ∧ -(1 / θ₀) * L₃ = |L₃| / |θ₀| ∧ -(1 / θ₀) * L₅ = |L₅| / |θ₀| ∧
      L₃ / L₅ = |L₃| / |L₅| := by
  intro L₃ L₅
  rcases lt_or_gt_of_ne hθ with hθn | hθp
  · have hy : -z * θ₀ ∈ Set.Ioc 0 1 := ⟨by nlinarith, by linarith⟩
    have h3 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy
    have h5 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy
    rw [abs_of_pos h3, abs_of_pos h5, abs_of_neg hθn]; exact ⟨h3, h5, by ring, by ring, rfl⟩
  · have hy : -z * θ₀ < 0 := by nlinarith
    have h3 := Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy
    have h5 := Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy
    rw [abs_of_neg h3, abs_of_neg h5, abs_of_pos hθp]
    exact ⟨neg_pos.mpr h3, neg_pos.mpr h5, by ring, by ring, (neg_div_neg_eq _ _).symm⟩

private lemma three_dim_system_equiv {ρ e₀ θ₀ T L₃ L₅ : ℝ} (he₀ : 0 < e₀) (hT : 0 < T)
    (hθ : θ₀ ≠ 0) (h3 : 0 < |L₃|) (h5 : 0 < |L₅|) (hL3 : -(1 / θ₀) * L₃ = |L₃| / |θ₀|)
    (hL5 : -(1 / θ₀) * L₅ = |L₅| / |θ₀|) (hrat_eq : L₃ / L₅ = |L₃| / |L₅|) :
    (ρ = -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * L₃ ∧
      ρ * e₀ = -(3 / (2 * θ₀)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (5 / 2 : ℝ) * L₅) ↔
    (|L₃| ^ (5 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ) =
        |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) ∧
      T = (2 * e₀ / 3) * (L₃ / L₅)) := by
  have hT_rpow : T ^ (5 / 2 : ℝ) = T ^ (3 / 2 : ℝ) * T := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hT, Real.rpow_one]
  have hL3_pow : |L₃| * |L₃| ^ (3 / 2 : ℝ) = |L₃| ^ (5 / 2 : ℝ) := by
    conv_rhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add h3, Real.rpow_one]
  have hpi_T : (2 * Real.pi) ^ (3 / 2 : ℝ) * ((2 * e₀ / 3) * (|L₃| / |L₅|)) ^ (3 / 2 : ℝ) =
      (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) * (|L₃| ^ (3 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (div_nonneg h3.le h5.le), Real.div_rpow h3.le h5.le,
      ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; ring
  have hinv_rpow : (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
      (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (4 * Real.pi * e₀ / 3) * (3 / (4 * Real.pi * e₀)) = 1 by
        field_simp [Real.pi_pos.ne', he₀.ne'], Real.one_rpow]
  have hθa : |θ₀| ≠ 0 := abs_ne_zero.mpr hθ
  set C := (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) / |θ₀|
  have hC : C ≠ 0 := by positivity
  have h1_rw : -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * L₃ = C * |L₃| := by
    dsimp [C]; linear_combination (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * hL3
  have h2_rw : -(3 / (2 * θ₀)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (5 / 2 : ℝ) * L₅ =
      (3 / 2 : ℝ) * C * |L₅| * T := by
    rw [hT_rpow]; dsimp [C]
    linear_combination (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (T ^ (3 / 2 : ℝ) * T) * hL5
  rw [h1_rw, h2_rw]
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : C * (|L₃| * e₀) = C * ((3 / 2 : ℝ) * |L₅| * T) := by
      calc C * (|L₃| * e₀) = ρ * e₀ := by rw [← mul_assoc, ← h1]
        _ = C * ((3 / 2 : ℝ) * |L₅| * T) := by rw [h2]; ring
    have hT_abs : T = (2 * e₀ / 3) * (|L₃| / |L₅|) := by
      have hm := mul_left_cancel₀ hC hmul
      field_simp [h5.ne']; linarith
    have h1' : ρ = |θ₀|⁻¹ * (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
        (|L₃| ^ (5 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ)) := by
      rw [h1, show C * |L₃| = (|L₃| / |θ₀|) * ((2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ)) by
          dsimp [C]; ring, hT_abs, hpi_T, ← hL3_pow]; ring
    refine ⟨?_, by rwa [hrat_eq]⟩
    have hm := congrArg (|θ₀| * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) * ·) h1'
    calc |L₃| ^ (5 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ)
        = (|θ₀| * |θ₀|⁻¹) * ((3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) *
            (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ)) *
              (|L₃| ^ (5 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ)) := by
          rw [mul_inv_cancel₀ hθa, mul_comm ((3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)), hinv_rpow]
          ring
      _ = |θ₀| * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) *
            (|θ₀|⁻¹ * (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
              (|L₃| ^ (5 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ))) := by ring
      _ = _ := by rw [← hm]; ring
  · rintro ⟨hrat, hT_eq⟩
    have hT_abs : T = (2 * e₀ / 3) * (|L₃| / |L₅|) := by rwa [← hrat_eq]
    have h1 : ρ = C * |L₃| := by
      have hm := congrArg (|θ₀|⁻¹ * (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) * ·) hrat
      have hLHS : |θ₀|⁻¹ * (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
          (|θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)) = ρ := by
        calc _ = (|θ₀|⁻¹ * |θ₀|) * ((4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
              (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)) * ρ := by ring
          _ = ρ := by rw [inv_mul_cancel₀ hθa, hinv_rpow]; ring
      rw [← hLHS, ← hm, ← hL3_pow, show |θ₀|⁻¹ * (4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
          (|L₃| * |L₃| ^ (3 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ)) =
          (|L₃| / |θ₀|) * ((4 * Real.pi * e₀ / 3) ^ (3 / 2 : ℝ) *
            (|L₃| ^ (3 / 2 : ℝ) / |L₅| ^ (3 / 2 : ℝ))) by ring, ← hpi_T, ← hT_abs]
      dsimp [C]; ring
    refine ⟨h1, ?_⟩
    nth_rw 1 [h1]; rw [hT_abs]; field_simp [h5.ne']

/-- Three-dimensional ($D = 3$) reduction of `SatisfiesNonlinearSystem`. -/
theorem satisfiesNonlinearSystem_three_iff {ρ e₀ θ₀ z T : ℝ}
    (he₀ : 0 < e₀) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0) (hdom : -1 ≤ z * θ₀) :
    SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z T ↔
      |Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)| ^ (5 / 2 : ℝ) /
          |Real.boseEinsteinIntegral (5 / 2) (-z * θ₀)| ^ (3 / 2 : ℝ) =
        |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) ∧
      T = (2 * e₀ / 3) *
        (Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) /
          Real.boseEinsteinIntegral (5 / 2) (-z * θ₀)) := by
  obtain ⟨h3, h5, hL3, hL5, hrat⟩ := polylog_three_halves_five_halves_sign hz hθ hdom
  rw [satisfiesNonlinearSystem_def, show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num,
    show (((2 + 3 : ℕ) : ℝ) / 2) = (5 / 2 : ℝ) by norm_num]
  exact three_dim_system_equiv he₀ hT hθ h3 h5 hL3 hL5 hrat

/-! ### Section 2: Shared Calculus Helpers and Bose–Einstein Function $\mathcal{B}(y)$ -/

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_five_halves_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (5 / 2 : ℝ)) ^ 2 = x ^ 5 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma tendsto_signedPolylogRatio_zero {σ : ℝ} (l : Filter ℝ)
    (hl_ne : l ≤ nhdsWithin 0 {0}ᶜ) (hσ_pos : ∀ᶠ y in l, 0 < σ * y)
    (h3_pos : ∀ᶠ y in l, 0 < (σ * Real.boseEinsteinIntegral (3 / 2) y) / (σ * y))
    (h5_pos : ∀ᶠ y in l, 0 < (σ * Real.boseEinsteinIntegral (5 / 2) y) / (σ * y))
    (hσ_ne : σ ≠ 0) :
    Tendsto (fun y : ℝ ↦
      (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
        (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ))
      l (nhds 0) := by
  have hslope : ∀ s : ℝ, 0 < s →
      Tendsto (fun y : ℝ ↦ Real.boseEinsteinIntegral s y / y) l (nhds 1) :=
    fun s hs ↦ ((hasDerivAt_iff_tendsto_slope_zero.mp
      (Real.hasDerivAt_boseEinsteinIntegral_zero hs)).mono_left hl_ne).congr'
      (Eventually.of_forall fun y ↦ by simp [smul_eq_mul, div_eq_inv_mul])
  have h0 : Tendsto (fun y : ℝ ↦ σ * y) l (nhds 0) := by
    simpa using (tendsto_id.mono_left (hl_ne.trans nhdsWithin_le_nhds)).const_mul σ
  have hlim : Tendsto (fun y : ℝ ↦ (σ * y) *
      ((Real.boseEinsteinIntegral (3 / 2) y / y) ^ (5 / 2 : ℝ) /
        (Real.boseEinsteinIntegral (5 / 2) y / y) ^ (3 / 2 : ℝ)))
      l (nhds 0) := by
    simpa using h0.mul (((hslope (3 / 2) (by norm_num)).rpow_const (Or.inr (by norm_num))).div
      ((hslope (5 / 2) (by norm_num)).rpow_const (Or.inr (by norm_num))) (by norm_num))
  refine hlim.congr' ?_
  filter_upwards [hσ_pos, h3_pos, h5_pos, hl_ne (self_mem_nhdsWithin)] with y hsy h3 h5 hy0
  have hy_ne : y ≠ 0 := mem_compl_singleton_iff.mp hy0
  have h3' : 0 ≤ Real.boseEinsteinIntegral (3 / 2) y / y :=
    (mul_div_mul_left _ _ hσ_ne ▸ h3).le
  have h5' : 0 ≤ Real.boseEinsteinIntegral (5 / 2) y / y :=
    (mul_div_mul_left _ _ hσ_ne ▸ h5).le
  rw [show (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) =
      (σ * y) ^ (5 / 2 : ℝ) * (Real.boseEinsteinIntegral (3 / 2) y / y) ^ (5 / 2 : ℝ) by
      rw [← Real.mul_rpow hsy.le h3', mul_assoc, mul_div_cancel₀ _ hy_ne],
    show (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) =
      (σ * y) ^ (3 / 2 : ℝ) * (Real.boseEinsteinIntegral (5 / 2) y / y) ^ (3 / 2 : ℝ) by
      rw [← Real.mul_rpow hsy.le h5', mul_assoc, mul_div_cancel₀ _ hy_ne],
    mul_div_mul_comm, show (σ * y) ^ (5 / 2 : ℝ) / (σ * y) ^ (3 / 2 : ℝ) = σ * y by
      rw [← Real.rpow_sub hsy]; norm_num]

private lemma hasDerivAt_signedPolylogRatio {σ y : ℝ} (hσ2 : σ ^ 2 = 1) (hy1 : y < 1)
    (hy0 : y ≠ 0) (hL3 : 0 < σ * Real.boseEinsteinIntegral (3 / 2) y)
    (hL5 : 0 < σ * Real.boseEinsteinIntegral (5 / 2) y) :
    HasDerivAt (fun t : ℝ ↦
        (σ * Real.boseEinsteinIntegral (3 / 2) t) ^ (5 / 2 : ℝ) /
          (σ * Real.boseEinsteinIntegral (5 / 2) t) ^ (3 / 2 : ℝ))
      ((σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
          (5 * Real.boseEinsteinIntegral (1 / 2) y * Real.boseEinsteinIntegral (5 / 2) y -
            3 * (Real.boseEinsteinIntegral (3 / 2) y) ^ 2) /
        (2 * y * (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (5 / 2 : ℝ))) y := by
  have hd3 : HasDerivAt (fun t ↦ σ * Real.boseEinsteinIntegral (3 / 2) t)
      (σ * (Real.boseEinsteinIntegral (1 / 2) y / y)) y := by
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      (Real.hasDerivAt_boseEinsteinIntegral (by norm_num : (1 : ℝ) < 3 / 2) hy1 hy0).const_mul σ
  have hd5 : HasDerivAt (fun t ↦ σ * Real.boseEinsteinIntegral (5 / 2) t)
      (σ * (Real.boseEinsteinIntegral (3 / 2) y / y)) y := by
    simpa [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
      (Real.hasDerivAt_boseEinsteinIntegral (by norm_num : (1 : ℝ) < 5 / 2) hy1 hy0).const_mul σ
  have hr3 := (Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hL3.ne')).comp y hd3
  have hr5 := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hL5.ne')).comp y hd5
  refine (hr3.div hr5 (Real.rpow_pos_of_pos hL5 _).ne').congr_deriv ?_
  dsimp only [Function.comp_def]
  have h5_sq : (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
      (σ * Real.boseEinsteinIntegral (5 / 2) y) =
      (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) := by
    conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hL5, Real.rpow_one]
  have h3_pow : (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) *
      (σ * Real.boseEinsteinIntegral (3 / 2) y) =
      (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
        (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ 2 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hL3, Real.rpow_one]; ring
  have hden_pow : ((σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ)) ^ 2 =
      (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
        (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL5.le, ← Real.rpow_add hL5]; congr 1; norm_num
  have h5_ne : (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hL5 _).ne'
  have h55_ne : (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hL5 _).ne'
  rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
    hden_pow, ← h5_sq]
  have hnum : (5 / 2 : ℝ) * (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
        (σ * (Real.boseEinsteinIntegral (1 / 2) y / y)) *
        ((σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
          (σ * Real.boseEinsteinIntegral (5 / 2) y)) -
      (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) *
        ((3 / 2 : ℝ) * (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
          (σ * (Real.boseEinsteinIntegral (3 / 2) y / y))) =
      (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
        ((σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
          (5 * σ ^ 2 * Real.boseEinsteinIntegral (1 / 2) y * Real.boseEinsteinIntegral (5 / 2) y -
            3 * σ ^ 2 * (Real.boseEinsteinIntegral (3 / 2) y) ^ 2)) / (2 * y) := by
    calc _ = (5 / 2 : ℝ) * (σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
          (σ * (Real.boseEinsteinIntegral (1 / 2) y / y)) *
          ((σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
            (σ * Real.boseEinsteinIntegral (5 / 2) y)) -
          (3 / 2 : ℝ) * (σ * Real.boseEinsteinIntegral (5 / 2) y) ^ (1 / 2 : ℝ) *
          ((σ * Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) *
            (σ * Real.boseEinsteinIntegral (3 / 2) y)) / y := by
          ring
      _ = _ := by rw [h3_pow]; field_simp [hy0]
  rw [hnum, hσ2]; field_simp [hy0, h5_ne, h55_ne]

/-- Bose–Einstein moment ratio
$\mathcal{B}(y) = \mathrm{Li}_{3/2}(y)^{5/2} / \mathrm{Li}_{5/2}(y)^{3/2}$ on $(0, 1]$. -/
noncomputable def boseRatio (y : ℝ) : ℝ :=
  (Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
    (Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `boseRatio`. -/
theorem boseRatio_def (y : ℝ) :
    boseRatio y =
      (Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
        (Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma boseRatio_apply (y : ℝ) :
    boseRatio y =
      (Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
        (Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) := by rfl

/-- Strict positivity $\mathcal{B}(y) > 0$ for every $y \in (0, 1]$. -/
theorem boseRatio_pos {y : ℝ} (hy : y ∈ Set.Ioc 0 1) : 0 < boseRatio y := by
  rw [boseRatio_def]
  exact div_pos
    (Real.rpow_pos_of_pos
      (Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy) _)
    (Real.rpow_pos_of_pos
      (Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy) _)

/-- Continuity of $\mathcal{B}(y)$ on $(0, 1]$, including the boundary point $y = 1$. -/
theorem continuousOn_boseRatio : ContinuousOn boseRatio (Set.Ioc 0 1) := by
  have hc : ∀ s : ℝ, 1 < s → ∀ p : ℝ, 0 ≤ p →
      ContinuousOn (fun y : ℝ ↦ (Real.boseEinsteinIntegral s y) ^ p) (Set.Ioc 0 1) :=
    fun s hs p hp ↦
      ((Real.continuousOn_boseEinsteinIntegral_Iic hs).mono Ioc_subset_Iic_self).rpow_const
        fun _ _ ↦ Or.inr hp
  refine ((hc (3 / 2) (by norm_num) (5 / 2) (by norm_num)).div
    (hc (5 / 2) (by norm_num) (3 / 2) (by norm_num)) fun y hy ↦ ?_).congr
    (fun _ _ ↦ (boseRatio_def _).symm)
  exact (Real.rpow_pos_of_pos
    (Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy) _).ne'

/-- Right-hand zero limit $\lim_{y \to 0^+} \mathcal{B}(y) = 0$. -/
theorem tendsto_boseRatio_nhdsWithin_zero :
    Filter.Tendsto boseRatio (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim := tendsto_signedPolylogRatio_zero (σ := 1) (nhdsWithin 0 (Set.Ioi 0))
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simpa using hy)
    (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
        simpa using div_pos
          (Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 3 / 2) (by norm_num) hy) hy.1)
    (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
        simpa using div_pos
          (Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 5 / 2) (by norm_num) hy) hy.1)
    one_ne_zero
  simpa [funext boseRatio_def] using hlim

/-- Explicit derivative formula for `boseRatio` on $(0, 1)$. -/
theorem hasDerivAt_boseRatio {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    HasDerivAt boseRatio
      ((Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
          (5 * Real.boseEinsteinIntegral (1 / 2) y * Real.boseEinsteinIntegral (5 / 2) y -
            3 * (Real.boseEinsteinIntegral (3 / 2) y) ^ 2) /
        (2 * y * (Real.boseEinsteinIntegral (5 / 2) y) ^ (5 / 2 : ℝ))) y := by
  have h := hasDerivAt_signedPolylogRatio (σ := 1) (one_pow 2) hy.2 hy.1.ne'
    (by simpa using Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 3 / 2) (by norm_num) hy)
    (by simpa using Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 5 / 2) (by norm_num) hy)
  simpa [funext boseRatio_def] using h

/-- Strict positivity of the derivative of `boseRatio` on $(0, 1)$. -/
theorem deriv_boseRatio_pos {y : ℝ} (hy : y ∈ Set.Ioo 0 1) : 0 < deriv boseRatio y := by
  rw [(hasDerivAt_boseRatio hy).deriv]
  have hlog := Real.three_mul_boseEinsteinIntegral_three_halves_sq_lt hy.2 hy.1.ne'
  have hL3 := Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 3 / 2) (by norm_num) hy
  have hL5 := Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 5 / 2) (by norm_num) hy
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hL3 _) (sub_pos.mpr hlog))
    (mul_pos (mul_pos two_pos hy.1) (Real.rpow_pos_of_pos hL5 _))

/-- Nonvanishing Newton derivative of `boseRatio` on $(0, 1)$. -/
theorem deriv_boseRatio_ne_zero {y : ℝ} (hy : y ∈ Set.Ioo 0 1) : deriv boseRatio y ≠ 0 :=
  (deriv_boseRatio_pos hy).ne'

/-- Strict monotonicity of $\mathcal{B}(y)$ on $(0, 1]$. -/
theorem strictMonoOn_boseRatio : StrictMonoOn boseRatio (Set.Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) continuousOn_boseRatio fun y hy ↦ ?_
  rw [interior_Ioc] at hy; exact deriv_boseRatio_pos hy

/-- Existence and uniqueness of $y \in (0, 1]$ solving $\mathcal{B}(y) = c$ whenever
$0 < c \le \mathcal{B}(1)$. -/
theorem existsUnique_boseRatio_eq (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ boseRatio 1) :
    ∃! y : ℝ, y ∈ Set.Ioc 0 1 ∧ boseRatio y = c := by
  have himg := isPreconnected_Ioc.intermediate_value_Ioc (a := (1 : ℝ)) ⟨zero_lt_one, le_rfl⟩
    (le_principal_iff.mpr (Ioc_mem_nhdsGT zero_lt_one)) continuousOn_boseRatio
    tendsto_boseRatio_nhdsWithin_zero
  obtain ⟨y, hy, rfl⟩ := himg ⟨hc0, hc1⟩
  exact ⟨y, ⟨hy, rfl⟩, fun y' ⟨hy', heq⟩ ↦ strictMonoOn_boseRatio.injOn hy' hy heq⟩

/-- Existence and uniqueness of subcritical/critical Bose–Einstein parameters $(z, T)$ with
$0 < z \le -\theta_0^{-1}$ and $0 < T$. -/
theorem existsUnique_sol_bose_nonlinearSystem {θ₀ ρ e₀ : ℝ}
    (hθ : θ₀ < 0) (hρ : 0 < ρ) (he₀ : 0 < e₀)
    (hbound : |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) ≤ boseRatio 1) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -θ₀⁻¹ ∧ 0 < p.2 ∧
      SatisfiesNonlinearSystem 3 ρ e₀ θ₀ p.1 p.2 := by
  set c := |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)
  have hc0 : 0 < c :=
    mul_pos (mul_pos (abs_pos.mpr hθ.ne) hρ) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨y, ⟨hy, hy_eq⟩, hy_uniq⟩ := existsUnique_boseRatio_eq c hc0 hbound
  set z₀ := -y / θ₀
  have hz₀_pos : 0 < z₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr hy.1) hθ
  have hz₀_le : z₀ ≤ -θ₀⁻¹ := by
    calc z₀ = y * (-θ₀)⁻¹ := by dsimp [z₀]; ring
      _ ≤ 1 * (-θ₀)⁻¹ := mul_le_mul_of_nonneg_right hy.2 (inv_pos.mpr (neg_pos.mpr hθ)).le
      _ = -θ₀⁻¹ := by ring
  have hy_val : -z₀ * θ₀ = y := by dsimp [z₀]; field_simp [hθ.ne]
  have hL3 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy
  have hL5 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy
  set T₀ := (2 * e₀ / 3) *
    (Real.boseEinsteinIntegral (3 / 2) y / Real.boseEinsteinIntegral (5 / 2) y)
  have hT₀_pos : 0 < T₀ := mul_pos (by positivity) (div_pos hL3 hL5)
  have hsol : SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z₀ T₀ := by
    rw [satisfiesNonlinearSystem_three_iff he₀ hz₀_pos hT₀_pos hθ.ne (by linarith [hy.2]),
      hy_val, abs_of_pos hL3, abs_of_pos hL5]
    exact ⟨hy_eq, rfl⟩
  refine ⟨(z₀, T₀), ⟨hz₀_pos, hz₀_le, hT₀_pos, hsol⟩, ?_⟩
  rintro ⟨z, T⟩ ⟨hz_pos, hz_le, hT_pos, hsys⟩
  have hdom' : -1 ≤ z * θ₀ := by
    have hmul := mul_le_mul_of_nonneg_right hz_le (neg_pos.mpr hθ).le
    have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθ.ne]
    linarith
  rw [satisfiesNonlinearSystem_three_iff he₀ hz_pos hT_pos hθ.ne hdom'] at hsys
  have hy'_mem : -z * θ₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
  have hL3' := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy'_mem
  have hL5' := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy'_mem
  have hy'_eq : -z * θ₀ = y := hy_uniq (-z * θ₀) ⟨hy'_mem, by
    rw [boseRatio_def, ← abs_of_pos hL3', ← abs_of_pos hL5']; exact hsys.1⟩
  exact Prod.ext (mul_right_cancel₀ hθ.ne (by linarith [hy_val])) (by rw [hsys.2, hy'_eq])

/-- Supercritical Bose–Einstein condensation threshold: when
$|\theta_0| \rho (3 / (4 \pi e_0))^{3/2} > \mathcal{B}(1)$, no $(z, T)$ with $z > 0$, $T > 0$,
and $z \theta_0 \ge -1$ solves the system. -/
theorem not_exists_sol_bose_nonlinearSystem_of_gt {θ₀ ρ e₀ : ℝ}
    (hθ : θ₀ < 0) (he₀ : 0 < e₀)
    (hgt : boseRatio 1 < |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)) :
    ¬ ∃ z T : ℝ, 0 < z ∧ 0 < T ∧ -1 ≤ z * θ₀ ∧
      SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z T := by
  rintro ⟨z, T, hz, hT, hdom, hsys⟩
  rw [satisfiesNonlinearSystem_three_iff he₀ hz hT hθ.ne hdom] at hsys
  have hy_mem : -z * θ₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
  have hL3 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy_mem
  have hL5 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy_mem
  have hB_eq : boseRatio (-z * θ₀) = |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) := by
    rw [boseRatio_def, ← abs_of_pos hL3, ← abs_of_pos hL5]; exact hsys.1
  have hB_le : boseRatio (-z * θ₀) ≤ boseRatio 1 :=
    strictMonoOn_boseRatio.monotoneOn hy_mem ⟨zero_lt_one, le_rfl⟩ hy_mem.2
  linarith

/-! ### Section 3: Fermi–Dirac Function $\mathcal{F}(y)$, Sommerfeld Limit, and Solvability -/

/-- Fermi–Dirac moment ratio
$\mathcal{F}(y) = (-\mathrm{Li}_{3/2}(y))^{5/2} / (-\mathrm{Li}_{5/2}(y))^{3/2}$ on
$(-\infty, 0)$. -/
noncomputable def fermiRatio (y : ℝ) : ℝ :=
  (-Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
    (-Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `fermiRatio`. -/
theorem fermiRatio_def (y : ℝ) :
    fermiRatio y =
      (-Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
        (-Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma fermiRatio_apply (y : ℝ) :
    fermiRatio y =
      (-Real.boseEinsteinIntegral (3 / 2) y) ^ (5 / 2 : ℝ) /
        (-Real.boseEinsteinIntegral (5 / 2) y) ^ (3 / 2 : ℝ) := by rfl

/-- Strict positivity $\mathcal{F}(y) > 0$ for every $y \in (-\infty, 0)$. -/
theorem fermiRatio_pos {y : ℝ} (hy : y ∈ Set.Iio 0) : 0 < fermiRatio y := by
  rw [fermiRatio_def]
  exact div_pos
    (Real.rpow_pos_of_pos
      (neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy)) _)
    (Real.rpow_pos_of_pos
      (neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy)) _)

/-- Continuity of $\mathcal{F}(y)$ on $(-\infty, 0)$. -/
theorem continuousOn_fermiRatio : ContinuousOn fermiRatio (Set.Iio 0) := by
  have hc : ∀ s : ℝ, 0 < s → ∀ p : ℝ, 0 ≤ p →
      ContinuousOn (fun y : ℝ ↦ (-Real.boseEinsteinIntegral s y) ^ p) (Set.Iio 0) :=
    fun s hs p hp y hy ↦
      ((Real.continuousOn_boseEinsteinIntegral_Iio hs y (lt_trans hy zero_lt_one)).mono
        (fun _ h ↦ lt_trans h zero_lt_one)).neg.rpow_const (Or.inr hp)
  refine ((hc (3 / 2) (by norm_num) (5 / 2) (by norm_num)).div
    (hc (5 / 2) (by norm_num) (3 / 2) (by norm_num)) fun y hy ↦ ?_).congr
    (fun _ _ ↦ (fermiRatio_def _).symm)
  exact (Real.rpow_pos_of_pos (neg_pos.mpr
    (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy)) _).ne'

/-- Left-hand zero limit $\lim_{y \to 0^-} \mathcal{F}(y) = 0$. -/
theorem tendsto_fermiRatio_nhdsWithin_zero :
    Filter.Tendsto fermiRatio (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  have hlim := tendsto_signedPolylogRatio_zero (σ := -1) (nhdsWithin 0 (Set.Iio 0))
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0); linarith)
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
        simpa using div_pos_of_neg_of_neg
          (Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy) hy)
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
        simpa using div_pos_of_neg_of_neg
          (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy) hy)
    (by norm_num)
  simpa [funext fermiRatio_def] using hlim

/-- Explicit derivative formula for `fermiRatio` on $(-\infty, 0)$. -/
theorem hasDerivAt_fermiRatio {y : ℝ} (hy : y ∈ Set.Iio 0) :
    HasDerivAt fermiRatio
      ((-Real.boseEinsteinIntegral (3 / 2) y) ^ (3 / 2 : ℝ) *
          (5 * Real.boseEinsteinIntegral (1 / 2) y * Real.boseEinsteinIntegral (5 / 2) y -
            3 * (Real.boseEinsteinIntegral (3 / 2) y) ^ 2) /
        (2 * y * (-Real.boseEinsteinIntegral (5 / 2) y) ^ (5 / 2 : ℝ))) y := by
  have h := hasDerivAt_signedPolylogRatio (σ := -1) (by norm_num) (lt_trans hy zero_lt_one)
    (ne_of_lt hy)
    (by simpa using
      neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy))
    (by simpa using
      neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy))
  simpa [funext fermiRatio_def] using h

/-- Strict negativity of the derivative of `fermiRatio` on $(-\infty, 0)$. -/
theorem deriv_fermiRatio_neg {y : ℝ} (hy : y ∈ Set.Iio 0) : deriv fermiRatio y < 0 := by
  rw [(hasDerivAt_fermiRatio hy).deriv]
  have hy0 : y < 0 := hy
  have hlog :=
    Real.three_mul_boseEinsteinIntegral_three_halves_sq_lt (lt_trans hy0 zero_lt_one) hy0.ne
  have hM3 := neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy0)
  have hM5 := neg_pos.mpr (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy0)
  exact div_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hM3 _) (sub_pos.mpr hlog))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hy0) (Real.rpow_pos_of_pos hM5 _))

/-- Nonvanishing Newton derivative of `fermiRatio` on $(-\infty, 0)$. -/
theorem deriv_fermiRatio_ne_zero {y : ℝ} (hy : y ∈ Set.Iio 0) : deriv fermiRatio y ≠ 0 :=
  (deriv_fermiRatio_neg hy).ne

/-- Strict antitonicity of $\mathcal{F}(y)$ on $(-\infty, 0)$. -/
theorem strictAntiOn_fermiRatio : StrictAntiOn fermiRatio (Set.Iio 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 0) continuousOn_fermiRatio fun y hy ↦ ?_
  rw [isOpen_Iio.interior_eq] at hy; exact deriv_fermiRatio_neg hy

/-- Sommerfeld degenerate asymptotic limit:
$\lim_{y \to -\infty} \mathcal{F}(y) = \frac{5}{3}\sqrt{\frac{10}{\pi}}$. -/
theorem tendsto_fermiRatio_atBot :
    Filter.Tendsto fermiRatio Filter.atBot (nhds ((5 / 3 : ℝ) * Real.sqrt (10 / Real.pi))) := by
  have hΓ52 : Real.Gamma (3 / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hΓ72 : Real.Gamma (5 / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, hΓ52]; ring
  have hlim3 :=
    Real.tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 3 / 2)
  have hlim5 :=
    Real.tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 5 / 2)
  rw [hΓ52] at hlim3; rw [hΓ72] at hlim5
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hval : (1 / ((3 / 4 : ℝ) * Real.sqrt Real.pi)) ^ (5 / 2 : ℝ) /
      (1 / ((15 / 8 : ℝ) * Real.sqrt Real.pi)) ^ (3 / 2 : ℝ) =
      (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, rpow_five_halves_sq (by positivity), rpow_three_halves_sq (by positivity),
      mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) Real.pi_pos.le)]
    field_simp [hsqrt_pi.ne', Real.pi_pos.ne']
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have hratio : Tendsto (fun y : ℝ ↦
      (-Real.boseEinsteinIntegral (3 / 2) y / (Real.log (-y)) ^ (3 / 2 : ℝ)) ^ (5 / 2 : ℝ) /
      (-Real.boseEinsteinIntegral (5 / 2) y / (Real.log (-y)) ^ (5 / 2 : ℝ)) ^ (3 / 2 : ℝ))
      Filter.atBot (nhds ((5 / 3 : ℝ) * Real.sqrt (10 / Real.pi))) := by
    rw [← hval]
    exact (hlim3.rpow_const (Or.inr (by norm_num))).div
      (hlim5.rpow_const (Or.inr (by norm_num))) (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine hratio.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with y hy
  have hlog_pos : 0 < Real.log (-y) := Real.log_pos (by linarith)
  have hM3_nn : 0 ≤ -Real.boseEinsteinIntegral (3 / 2) y :=
    (neg_pos.mpr
      (Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) (by linarith))).le
  have hM5_nn : 0 ≤ -Real.boseEinsteinIntegral (5 / 2) y :=
    (neg_pos.mpr
      (Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) (by linarith))).le
  have hpow3 : ((Real.log (-y)) ^ (3 / 2 : ℝ)) ^ (5 / 2 : ℝ) =
      (Real.log (-y)) ^ (15 / 4 : ℝ) := by rw [← Real.rpow_mul hlog_pos.le]; norm_num
  have hpow5 : ((Real.log (-y)) ^ (5 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
      (Real.log (-y)) ^ (15 / 4 : ℝ) := by rw [← Real.rpow_mul hlog_pos.le]; norm_num
  rw [fermiRatio_def, Real.div_rpow hM3_nn (Real.rpow_pos_of_pos hlog_pos _).le,
    Real.div_rpow hM5_nn (Real.rpow_pos_of_pos hlog_pos _).le, hpow3, hpow5]
  field_simp [(Real.rpow_pos_of_pos hlog_pos (15 / 4 : ℝ)).ne']

/-- Existence and uniqueness of $y \in (-\infty, 0)$ solving $\mathcal{F}(y) = c$ whenever
$0 < c < \frac{5}{3}\sqrt{\frac{10}{\pi}}$. -/
theorem existsUnique_fermiRatio_eq (c : ℝ) (hc0 : 0 < c)
    (hc_lim : c < (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi)) :
    ∃! y : ℝ, y ∈ Set.Iio 0 ∧ fermiRatio y = c := by
  have himg := isPreconnected_Iio.intermediate_value_Ioo
    (l₁ := nhdsWithin 0 (Set.Iio 0)) (l₂ := Filter.atBot)
    (le_principal_iff.mpr self_mem_nhdsWithin) (le_principal_iff.mpr (eventually_lt_atBot 0))
    continuousOn_fermiRatio tendsto_fermiRatio_nhdsWithin_zero tendsto_fermiRatio_atBot
  obtain ⟨y, hy, rfl⟩ := himg ⟨hc0, hc_lim⟩
  exact ⟨y, ⟨hy, rfl⟩, fun y' ⟨hy', heq⟩ ↦ strictAntiOn_fermiRatio.injOn hy' hy heq⟩

/-- Existence and uniqueness of positive Fermi–Dirac parameters $(z, T) \in (0, \infty)^2$ solving
`SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z T`. -/
theorem existsUnique_sol_fermi_nonlinearSystem {θ₀ ρ e₀ : ℝ}
    (hθ : 0 < θ₀) (hρ : 0 < ρ) (he₀ : 0 < e₀)
    (hbound : θ₀ * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) <
      (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesNonlinearSystem 3 ρ e₀ θ₀ p.1 p.2 := by
  set c := |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)
  have hc_eq : c = θ₀ * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ) := by
    dsimp [c]; rw [abs_of_pos hθ]
  obtain ⟨y, ⟨hy, hy_eq⟩, hy_uniq⟩ :=
    existsUnique_fermiRatio_eq c (hc_eq ▸ by positivity) (hc_eq ▸ hbound)
  set z₀ := -y / θ₀
  have hz₀_pos : 0 < z₀ := div_pos (neg_pos.mpr hy) hθ
  have hy_val : -z₀ * θ₀ = y := by dsimp [z₀]; field_simp [hθ.ne']
  have hL3 := Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy
  have hL5 := Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy
  set T₀ := (2 * e₀ / 3) *
    (Real.boseEinsteinIntegral (3 / 2) y / Real.boseEinsteinIntegral (5 / 2) y)
  have hT₀_pos : 0 < T₀ := mul_pos (by positivity) (div_pos_of_neg_of_neg hL3 hL5)
  have hsol : SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z₀ T₀ := by
    rw [satisfiesNonlinearSystem_three_iff he₀ hz₀_pos hT₀_pos hθ.ne'
      (by linarith [mul_pos hz₀_pos hθ]), hy_val, abs_of_neg hL3, abs_of_neg hL5]
    exact ⟨hy_eq, rfl⟩
  refine ⟨(z₀, T₀), ⟨hz₀_pos, hT₀_pos, hsol⟩, ?_⟩
  rintro ⟨z, T⟩ ⟨hz_pos, hT_pos, hsys⟩
  rw [satisfiesNonlinearSystem_three_iff he₀ hz_pos hT_pos hθ.ne'
    (by linarith [mul_pos hz_pos hθ])] at hsys
  have hy'_mem : -z * θ₀ ∈ Set.Iio (0 : ℝ) := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz_pos) hθ
  have hL3' := Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy'_mem
  have hL5' := Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy'_mem
  have hy'_eq : -z * θ₀ = y := hy_uniq (-z * θ₀) ⟨hy'_mem, by
    rw [fermiRatio_def, ← abs_of_neg hL3', ← abs_of_neg hL5']; exact hsys.1⟩
  exact Prod.ext (mul_right_cancel₀ hθ.ne' (by linarith [hy_val])) (by rw [hsys.2, hy'_eq])

/-! ### Section 4: Fermi–Dirac Saturation and Pauli-Exclusion Bound -/

/-- Fermi–Dirac saturation equilibrium $f_0(v) = \theta_0^{-1} \mathbf{1}_{\overline{B}(u, R)}(v)$
on $\mathbb{R}^3$. -/
noncomputable def fermiSaturation (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  Set.indicator (Metric.closedBall u R) (fun _ ↦ θ₀⁻¹)

/-- Definitional unfolding of `fermiSaturation`. -/
theorem fermiSaturation_def (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    fermiSaturation θ₀ u R = Set.indicator (Metric.closedBall u R) (fun _ ↦ θ₀⁻¹) := by rfl

@[simp, grind =]
lemma fermiSaturation_apply (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fermiSaturation θ₀ u R v = Set.indicator (Metric.closedBall u R) (fun _ ↦ θ₀⁻¹) v := by rfl

/-- Bochner integrability of `fermiSaturation θ₀ u R` on $\mathbb{R}^3$. -/
theorem integrable_fermiSaturation (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    Integrable (fermiSaturation θ₀ u R) := by
  rw [fermiSaturation_def, integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const (hs := measure_closedBall_lt_top.ne)

/-- Total mass of `fermiSaturation`:
$\int_{\mathbb{R}^3} f_0(v)\, \mathrm{d}v = \frac{4\pi}{3\theta_0} R^3$ for $R \ge 0$. -/
theorem integral_fermiSaturation (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v, fermiSaturation θ₀ u R v) = (4 * Real.pi / (3 * θ₀)) * R ^ 3 := by
  rw [fermiSaturation_def, integral_indicator measurableSet_closedBall, setIntegral_const,
    smul_eq_mul, Measure.real_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Bochner integrability of $v \mapsto \lVert v - u \rVert^2 f_0(v)$ on $\mathbb{R}^3$. -/
theorem integrable_norm_sub_sq_mul_fermiSaturation (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) : Integrable (fun v ↦ ‖v - u‖ ^ 2 * fermiSaturation θ₀ u R v) := by
  have heq : (fun v ↦ ‖v - u‖ ^ 2 * fermiSaturation θ₀ u R v) =
      Set.indicator (Metric.closedBall u R) (fun v ↦ ‖v - u‖ ^ 2 * θ₀⁻¹) := by
    ext v; rw [fermiSaturation_def]; by_cases hv : v ∈ Metric.closedBall u R <;> simp [hv]
  rw [heq, integrable_indicator_iff measurableSet_closedBall]
  exact ((continuous_id.sub continuous_const).norm.pow 2 |>.mul continuous_const).continuousOn
    |>.integrableOn_compact (isCompact_closedBall u R)

/-- Second centered velocity moment of `fermiSaturation`:
$\frac{1}{2} \int_{\mathbb{R}^3} \lVert v - u \rVert^2 f_0(v)\, \mathrm{d}v =
\frac{2\pi}{5\theta_0} R^5$ for $R \ge 0$. -/
theorem integral_norm_sub_sq_mul_fermiSaturation (θ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * (∫ v, ‖v - u‖ ^ 2 * fermiSaturation θ₀ u R v) =
      (2 * Real.pi / (5 * θ₀)) * R ^ 5 := by
  have hshift : (∫ v, ‖v - u‖ ^ 2 * fermiSaturation θ₀ u R v) =
      ∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ^ 2 * fermiSaturation θ₀ 0 R w := by
    have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * fermiSaturation θ₀ u R v) =
        fun v ↦ ‖v - u‖ ^ 2 * fermiSaturation θ₀ 0 R (v - u) := by
      ext v; rw [fermiSaturation_def, fermiSaturation_def]
      by_cases hv : ‖v - u‖ ≤ R
      · have h1 : v ∈ Metric.closedBall u R := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have h2 : v - u ∈ Metric.closedBall 0 R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hv
        simp [h1, h2]
      · have h1 : v ∉ Metric.closedBall u R := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have h2 : v - u ∉ Metric.closedBall 0 R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hv
        simp [h1, h2]
    rw [hcomp]
    exact integral_sub_right_eq_self
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 * fermiSaturation θ₀ 0 R w) u
  let radial : ℝ → ℝ := fun r ↦ (Set.Iic R).indicator (fun r ↦ r ^ 2 * θ₀⁻¹) r
  have hrad_eq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 * fermiSaturation θ₀ 0 R w) =
      fun w ↦ radial ‖w‖ := by
    ext w; dsimp [radial]; rw [fermiSaturation_def]
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · have hr : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simp [hw, hr]
    · have hr : ¬ ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simp [hw, hr]
  rw [hshift, hrad_eq, integral_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) radial,
    finrank_euclideanSpace_fin, Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hIoi_eq : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • radial r) =
      (∫ r in Set.Ioc (0 : ℝ) R, r ^ 4) * θ₀⁻¹ := by
    have hcongr : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • radial r)
        ((Set.Iic R).indicator (fun r : ℝ ↦ r ^ 4 * θ₀⁻¹)) (Set.Ioi 0) := fun r _ ↦ by
      dsimp [radial]
      by_cases hr : r ≤ R
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hr)]; ring
      · rw [Set.indicator_of_notMem (show r ∉ Set.Iic R from hr),
          Set.indicator_of_notMem (show r ∉ Set.Iic R from hr), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iic,
      Set.Ioi_inter_Iic, integral_mul_const]
  rw [hIoi_eq, ← intervalIntegral.integral_of_le hR, integral_pow,
    zero_pow (by norm_num : 4 + 1 ≠ 0), sub_zero]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma sphere_volume_zero (u : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere u R) = 0 := by
  rw [← Metric.closedBall_sdiff_ball, measure_sdiff Metric.ball_subset_closedBall
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three, tsub_self]

private lemma fermi_moment_gap_integrable_and_eq {θ₀ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hθ : 0 < θ₀) (hpauli : IsPauliBounded θ₀ f) (hf : Integrable f)
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) (hρ : 0 < macroDensity f) :
    let R := ((3 * macroDensity f * θ₀) / (4 * Real.pi)) ^ (1 / 3 : ℝ)
    let f₀ := fermiSaturation θ₀ (macroVelocity f) R
    let g := fun v ↦ (f v - f₀ v) * (‖v - macroVelocity f‖ ^ 2 - R ^ 2)
    0 < R ∧ R ^ 3 = (3 * macroDensity f * θ₀) / (4 * Real.pi) ∧ Integrable g ∧ (∀ v, 0 ≤ g v) ∧
      (1 / 2 : ℝ) * (∫ v, g v) =
        macroDensity f * macroInternalEnergy f - (2 * Real.pi / (5 * θ₀)) * R ^ 5 ∧
      macroDensity f * ((3 / 10 : ℝ) * R ^ 2) = (2 * Real.pi / (5 * θ₀)) * R ^ 5 := by
  intro R f₀ g
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = (3 * macroDensity f * θ₀) / (4 * Real.pi) := by
    dsimp [R]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hf₀_int := integrable_fermiSaturation θ₀ (macroVelocity f) R
  have hf₀2_int := integrable_norm_sub_sq_mul_fermiSaturation θ₀ (macroVelocity f) R
  have hg_eq : g = fun v ↦ (‖v - macroVelocity f‖ ^ 2 * f v -
      ‖v - macroVelocity f‖ ^ 2 * f₀ v) - R ^ 2 * (f v - f₀ v) := by ext v; dsimp [g]; ring
  have hg_int : Integrable g := by
    rw [hg_eq]; exact (hf2.sub hf₀2_int).sub ((hf.sub hf₀_int).const_mul (R ^ 2))
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by
    dsimp [g, f₀]; rw [fermiSaturation_apply]
    by_cases hv : v ∈ Metric.closedBall (macroVelocity f) R
    · rw [Set.indicator_of_mem hv]
      have hd : ‖v - macroVelocity f‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      exact mul_nonneg_of_nonpos_of_nonpos (by simpa [one_div] using sub_nonpos.mpr (hpauli v).2)
        (by nlinarith [norm_nonneg (v - macroVelocity f)])
    · rw [Set.indicator_of_notMem hv]
      have hd : R < ‖v - macroVelocity f‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      exact mul_nonneg (by linarith [(hpauli v).1]) (by nlinarith [hR_pos])
  have hint_f₀ : (∫ v, f₀ v) = macroDensity f := by
    dsimp [f₀]; rw [integral_fermiSaturation θ₀ (macroVelocity f) hR_pos.le, hR3]
    field_simp [Real.pi_pos.ne', hθ.ne']
  have hρ_eq : (1 / 2 : ℝ) * (∫ v, g v) =
      macroDensity f * macroInternalEnergy f - (2 * Real.pi / (5 * θ₀)) * R ^ 5 := by
    have h12 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v -
        ‖v - macroVelocity f‖ ^ 2 * f₀ v) := hf2.sub hf₀2_int
    have h34 : Integrable (fun v ↦ R ^ 2 * (f v - f₀ v)) := (hf.sub hf₀_int).const_mul (R ^ 2)
    rw [hg_eq]; dsimp only
    rw [integral_sub h12 h34, integral_sub hf2 hf₀2_int, integral_const_mul,
      integral_sub hf hf₀_int, hint_f₀, macroDensity_def f, sub_self, mul_zero, sub_zero, mul_sub,
      integral_norm_sub_sq_mul_fermiSaturation θ₀ (macroVelocity f) hR_pos.le,
      macroInternalEnergy_def]
    congr 1; field_simp [hρ.ne']; rw [macroDensity_def f]
  have h_eq : macroDensity f * ((3 / 10 : ℝ) * R ^ 2) = (2 * Real.pi / (5 * θ₀)) * R ^ 5 := by
    have hθρ : macroDensity f * θ₀ = (4 * Real.pi / 3) * R ^ 3 := by
      rw [hR3]; field_simp [Real.pi_pos.ne']
    calc macroDensity f * ((3 / 10 : ℝ) * R ^ 2)
        = (macroDensity f * θ₀) * ((3 / 10 : ℝ) * R ^ 2) / θ₀ := by field_simp [hθ.ne']
      _ = ((4 * Real.pi / 3) * R ^ 3) * ((3 / 10 : ℝ) * R ^ 2) / θ₀ := by rw [hθρ]
      _ = (2 * Real.pi / (5 * θ₀)) * R ^ 5 := by ring
  exact ⟨hR_pos, hR3, hg_int, hg_nn, hρ_eq, h_eq⟩

private lemma pauli_ratio_sq_identities {θ₀ ρ e₀ R : ℝ} (hθ : 0 < θ₀) (he₀ : 0 < e₀)
    (hR : 0 < R) (hR3 : R ^ 3 = (3 * ρ * θ₀) / (4 * Real.pi)) :
    (θ₀ * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)) ^ 2 =
      (3 / (4 * Real.pi)) * R ^ 6 / e₀ ^ 3 ∧
    ((5 / 3 : ℝ) * Real.sqrt (10 / Real.pi)) ^ 2 =
      (3 / (4 * Real.pi)) * R ^ 6 / ((3 / 10 : ℝ) * R ^ 2) ^ 3 := by
  refine ⟨?_, ?_⟩
  · rw [mul_pow, rpow_three_halves_sq (by positivity),
      show θ₀ * ρ = (4 * Real.pi / 3) * R ^ 3 by rw [hR3]; field_simp [Real.pi_pos.ne']]
    field_simp [Real.pi_pos.ne', he₀.ne']
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne', hR.ne']; ring

/-- Fermi–Dirac Pauli-exclusion moment inequality (Lemma 1): for any Pauli-bounded integrable
velocity distribution $f$ on $\mathbb{R}^3$ with $\rho(f) > 0$, $e_0(f) > 0$ and
$\theta_0 \rho(f) (3 / (4\pi e_0(f)))^{3/2} \le \frac{5}{3}\sqrt{\frac{10}{\pi}}$. -/
theorem fermi_pauli_moment_ineq {θ₀ : ℝ} (hθ : 0 < θ₀) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hpauli : IsPauliBounded θ₀ f) (hf : Integrable f)
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) (hρ : 0 < macroDensity f) :
    0 < macroInternalEnergy f ∧
      θ₀ * macroDensity f * (3 / (4 * Real.pi * macroInternalEnergy f)) ^ (3 / 2 : ℝ) ≤
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := by
  obtain ⟨hR_pos, hR3, _, hg_nn, hgap, h_eq⟩ :=
    fermi_moment_gap_integrable_and_eq hθ hpauli hf hf2 hρ
  set R := ((3 * macroDensity f * θ₀) / (4 * Real.pi)) ^ (1 / 3 : ℝ)
  have hg_int_nn : 0 ≤ (1 / 2 : ℝ) * ∫ v, (f v - fermiSaturation θ₀ (macroVelocity f) R v) *
      (‖v - macroVelocity f‖ ^ 2 - R ^ 2) := mul_nonneg (by positivity) (integral_nonneg hg_nn)
  have hprod_le : (2 * Real.pi / (5 * θ₀)) * R ^ 5 ≤ macroDensity f * macroInternalEnergy f := by
    linarith [hgap]
  have he₀_pos : 0 < macroInternalEnergy f :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hprod_le) hρ.le
  have he₀_ge : (3 / 10 : ℝ) * R ^ 2 ≤ macroInternalEnergy f :=
    le_of_mul_le_mul_left (h_eq.trans_le hprod_le) hρ
  obtain ⟨hL_sq, hR_sq⟩ := pauli_ratio_sq_identities hθ he₀_pos hR_pos hR3
  refine ⟨he₀_pos, (sq_le_sq₀ (by positivity) (by positivity)).mp ?_⟩
  rw [hL_sq, hR_sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) he₀_ge 3)

/-- Strict Pauli-exclusion moment inequality whenever $f$ is not a.e. equal to the Fermi–Dirac
saturation equilibrium at radius $R = (3 \rho(f) \theta_0 / (4 \pi))^{1/3}$. -/
theorem fermi_pauli_moment_strict_ineq {θ₀ : ℝ} (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hpauli : IsPauliBounded θ₀ f) (hf : Integrable f)
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) (hρ : 0 < macroDensity f)
    (hne : ¬ f =ᵐ[volume] fermiSaturation θ₀ (macroVelocity f)
      (((3 * macroDensity f * θ₀) / (4 * Real.pi)) ^ (1 / 3 : ℝ))) :
    θ₀ * macroDensity f * (3 / (4 * Real.pi * macroInternalEnergy f)) ^ (3 / 2 : ℝ) <
      (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := by
  obtain ⟨hR_pos, hR3, hg_int, hg_nn, hgap, h_eq⟩ :=
    fermi_moment_gap_integrable_and_eq hθ hpauli hf hf2 hρ
  set R := ((3 * macroDensity f * θ₀) / (4 * Real.pi)) ^ (1 / 3 : ℝ)
  have hg_pos : 0 < ∫ v, (f v - fermiSaturation θ₀ (macroVelocity f) R v) *
      (‖v - macroVelocity f‖ ^ 2 - R ^ 2) := by
    refine lt_of_le_of_ne (integral_nonneg hg_nn) fun h0 ↦ hne ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0.symm
    have hsph : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
        v ∉ Metric.sphere (macroVelocity f) R := by
      rw [ae_iff]; simp only [not_not]; exact sphere_volume_zero (macroVelocity f) R
    filter_upwards [hae0, hsph] with v hv hv_sph
    have hnorm_ne : ‖v - macroVelocity f‖ ≠ R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hv_sph
    have hsq_ne : ‖v - macroVelocity f‖ ^ 2 - R ^ 2 ≠ 0 := fun hsq ↦ hnorm_ne <| by
      nlinarith [norm_nonneg (v - macroVelocity f), hR_pos]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hsq_ne)
  have hprod_lt : (2 * Real.pi / (5 * θ₀)) * R ^ 5 < macroDensity f * macroInternalEnergy f := by
    linarith [hgap]
  have he₀_gt : (3 / 10 : ℝ) * R ^ 2 < macroInternalEnergy f :=
    lt_of_mul_lt_mul_left (h_eq.trans_lt hprod_lt) hρ.le
  have he₀_pos : 0 < macroInternalEnergy f := lt_trans (by positivity) he₀_gt
  obtain ⟨hL_sq, hR_sq⟩ := pauli_ratio_sq_identities hθ he₀_pos hR_pos hR3
  refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
  rw [hL_sq, hR_sq]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ he₀_gt (by positivity) (by norm_num))

/-- Every continuous Pauli-bounded velocity distribution $f$ on $\mathbb{R}^3$ with $\rho(f) > 0$
strictly satisfies
$\theta_0 \rho(f) (3 / (4\pi e_0(f)))^{3/2} < \frac{5}{3}\sqrt{\frac{10}{\pi}}$. -/
theorem fermi_pauli_moment_strict_ineq_of_continuous {θ₀ : ℝ} (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_cont : Continuous f) (hpauli : IsPauliBounded θ₀ f)
    (hf : Integrable f) (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hρ : 0 < macroDensity f) :
    θ₀ * macroDensity f * (3 / (4 * Real.pi * macroInternalEnergy f)) ^ (3 / 2 : ℝ) <
      (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := by
  refine fermi_pauli_moment_strict_ineq hθ hpauli hf hf2 hρ fun hae ↦ ?_
  set R := ((3 * macroDensity f * θ₀) / (4 * Real.pi)) ^ (1 / 3 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  set u := macroVelocity f
  have hzero : volume {w | f w ≠ fermiSaturation θ₀ u R w} = 0 := ae_iff.mp hae
  have hball : ∀ v ∈ Metric.ball u R, f v = θ₀⁻¹ := fun v hv ↦ by
    by_contra hne
    have hpos := (Metric.isOpen_ball.inter
      (isOpen_ne_fun hf_cont continuous_const)).measure_pos volume ⟨v, hv, hne⟩
    have hsub : {w ∈ Metric.ball u R | f w ≠ θ₀⁻¹} ⊆
        {w | f w ≠ fermiSaturation θ₀ u R w} := fun w ⟨hw1, hw2⟩ ↦ by
      simpa [fermiSaturation_def, Metric.ball_subset_closedBall hw1] using hw2
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  have hout : ∀ v ∈ (Metric.closedBall u R)ᶜ, f v = 0 := fun v hv ↦ by
    by_contra hne
    have hpos := (Metric.isClosed_closedBall.isOpen_compl.inter
      (isOpen_ne_fun hf_cont continuous_const)).measure_pos volume ⟨v, hv, hne⟩
    have hsub : {w ∈ (Metric.closedBall u R)ᶜ | f w ≠ 0} ⊆
        {w | f w ≠ fermiSaturation θ₀ u R w} := fun w ⟨hw1, hw2⟩ ↦ by
      simpa [fermiSaturation_def, Set.indicator_of_notMem hw1] using hw2
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hlim (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) :
      Tendsto (fun n : ℕ ↦ f (u + (c n * R) • e₀)) atTop (𝓝 (f (u + R • e₀))) := by
    have h := hf_cont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := u)).add ((hc.mul_const R).smul_const e₀))
    simpa [Function.comp_def] using h
  have hinv (k : ℝ) : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hc1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv 2)
  have hc2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv 1)
  have hin_eq : ∀ n : ℕ, f (u + ((1 - ((n : ℝ) + 2)⁻¹) * R) • e₀) = θ₀⁻¹ := fun n ↦ by
    apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
      mul_one, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (by linarith))) hR_pos.le)]
    nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ from inv_pos.mpr (by positivity)]
  have hout_eq : ∀ n : ℕ, f (u + ((1 + ((n : ℝ) + 1)⁻¹) * R) • e₀) = 0 := fun n ↦ by
    apply hout; rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity), not_le]
    nlinarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.mpr (by positivity)]
  exact (inv_pos.mpr hθ).ne' ((tendsto_nhds_unique (hlim _ hc1) (by simp [hin_eq])).symm.trans
    (tendsto_nhds_unique (hlim _ hc2) (by simp [hout_eq])))

/-- Full existence and uniqueness theorem for the Fermi–Dirac equilibrium matching every
continuous Pauli-bounded distribution $f$ on $\mathbb{R}^3$ with $\rho(f) > 0$. -/
theorem existsUnique_fermi_quantumMaxwellian_of_continuous {θ₀ : ℝ} (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_cont : Continuous f) (hpauli : IsPauliBounded θ₀ f)
    (hf : Integrable f) (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hρ : 0 < macroDensity f) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      MatchesMacroMoments (quantumMaxwellian p.1 (macroVelocity f) p.2 θ₀) f ∧
      SatisfiesNonlinearSystem 3 (macroDensity f) (macroInternalEnergy f) θ₀ p.1 p.2 := by
  obtain ⟨he₀_pos, _⟩ := fermi_pauli_moment_ineq hθ hpauli hf hf2 hρ
  have hlt := fermi_pauli_moment_strict_ineq_of_continuous hθ hf_cont hpauli hf hf2 hρ
  obtain ⟨⟨z₀, T₀⟩, ⟨hz₀, hT₀, hsys₀⟩, huniq⟩ :=
    existsUnique_sol_fermi_nonlinearSystem hθ hρ he₀_pos hlt
  have hdom₀ : (-1 < z₀ * θ₀ ∧ 0 < 3) ∨ (z₀ * θ₀ = -1 ∧ 3 ≤ 3) :=
    Or.inl ⟨by nlinarith, by norm_num⟩
  refine ⟨(z₀, T₀), ⟨hz₀, hT₀,
    (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz₀ hT₀ hθ.ne' hdom₀).mpr
      hsys₀, hsys₀⟩, ?_⟩
  rintro ⟨z, T⟩ ⟨hz, hT, _, hsys⟩; exact huniq (z, T) ⟨hz, hT, hsys⟩

/-! ### Section 5: Polylogarithm Derivative, Newton Iteration, and Non-Vacuity Checks -/

/-- Polylogarithm derivative identity $\frac{\mathrm{d}}{\mathrm{d}y}\mathrm{Li}_s(y) =
\frac{1}{y}\mathrm{Li}_{s - 1}(y)$ for $s > 1$ and $y \in (-\infty, 1) \setminus \{0\}$. -/
theorem deriv_polylog_eq {s y : ℝ} (hs : 1 < s) (hy : y < 1) (hy0 : y ≠ 0) :
    deriv (Real.boseEinsteinIntegral s) y = (1 / y) * Real.boseEinsteinIntegral (s - 1) y := by
  rw [(Real.hasDerivAt_boseEinsteinIntegral hs hy hy0).deriv, one_div_mul_eq_div]

/-- Newton-iteration stopping criterion
$\big|\, |\mathrm{Li}_{3/2}(y)|^{5/2} / |\mathrm{Li}_{5/2}(y)|^{3/2} -
|\theta_0| \rho (3 / (4 \pi e_0))^{3/2} \,\big| \le 10^{-12}$ for the scalar $y$-equation. -/
def SatisfiesPolylogStopCriterion (θ₀ ρ e₀ y : ℝ) : Prop :=
  |(|Real.boseEinsteinIntegral (3 / 2) y| ^ (5 / 2 : ℝ) /
        |Real.boseEinsteinIntegral (5 / 2) y| ^ (3 / 2 : ℝ) -
      |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ))| ≤ (10 : ℝ) ^ (-12 : ℤ)

/-- Definitional unfolding of `SatisfiesPolylogStopCriterion`. -/
theorem satisfiesPolylogStopCriterion_def (θ₀ ρ e₀ y : ℝ) :
    SatisfiesPolylogStopCriterion θ₀ ρ e₀ y ↔
      |(|Real.boseEinsteinIntegral (3 / 2) y| ^ (5 / 2 : ℝ) /
            |Real.boseEinsteinIntegral (5 / 2) y| ^ (3 / 2 : ℝ) -
          |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ))| ≤ (10 : ℝ) ^ (-12 : ℤ) :=
  Iff.rfl

@[simp, grind =]
lemma satisfiesPolylogStopCriterion_iff (θ₀ ρ e₀ y : ℝ) :
    SatisfiesPolylogStopCriterion θ₀ ρ e₀ y ↔
      |(|Real.boseEinsteinIntegral (3 / 2) y| ^ (5 / 2 : ℝ) /
            |Real.boseEinsteinIntegral (5 / 2) y| ^ (3 / 2 : ℝ) -
          |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ))| ≤ (10 : ℝ) ^ (-12 : ℤ) :=
  Iff.rfl

/-- Scalar Newton step fixed-point characterization for $\mathcal{B}(y) = c$ on $(0, 1)$. -/
theorem newtonStep1D_boseRatio_eq_self_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) (c : ℝ) :
    Optimization.newtonStep1D (fun t ↦ boseRatio t - c) (deriv boseRatio) y = y ↔
      boseRatio y = c := by
  rw [Optimization.newtonStep1D_eq_self_iff (deriv_boseRatio_ne_zero hy), sub_eq_zero]

/-- Scalar Newton step fixed-point characterization for $\mathcal{F}(y) = c$ on $(-\infty, 0)$. -/
theorem newtonStep1D_fermiRatio_eq_self_iff {y : ℝ} (hy : y ∈ Set.Iio 0) (c : ℝ) :
    Optimization.newtonStep1D (fun t ↦ fermiRatio t - c) (deriv fermiRatio) y = y ↔
      fermiRatio y = c := by
  rw [Optimization.newtonStep1D_eq_self_iff (deriv_fermiRatio_ne_zero hy), sub_eq_zero]

/-- Every exact solution $(z, T)$ of the three-dimensional nonlinear moment system satisfies
`SatisfiesPolylogStopCriterion θ₀ ρ e₀ (-z * θ₀)`. -/
theorem satisfiesPolylogStopCriterion_of_satisfiesNonlinearSystem {ρ e₀ θ₀ z T : ℝ}
    (he₀ : 0 < e₀) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0) (hdom : -1 ≤ z * θ₀)
    (hsys : SatisfiesNonlinearSystem 3 ρ e₀ θ₀ z T) :
    SatisfiesPolylogStopCriterion θ₀ ρ e₀ (-z * θ₀) := by
  have heq := ((satisfiesNonlinearSystem_three_iff he₀ hz hT hθ hdom).mp hsys).1
  rw [satisfiesPolylogStopCriterion_def, heq, sub_self, abs_zero]
  positivity

/-- Non-vacuity witness for subcritical Bose–Einstein solvability at $\theta_0 = -1$,
$\rho = 1$, $e_0 = 1$. -/
theorem bose_subcritical_nonvacuous :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -((-1 : ℝ)⁻¹) ∧ 0 < p.2 ∧
      SatisfiesNonlinearSystem 3 1 1 (-1) p.1 p.2 := by
  have h52_lt : Real.boseEinsteinIntegral (5 / 2) 1 < 3 := by
    have hs52 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 5 / 2)
    have hs2 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 2)
    have hle : Real.boseEinsteinIntegral (5 / 2) 1 ≤ Real.boseEinsteinIntegral 2 1 := by
      rw [← hs52.tsum_eq, ← hs2.tsum_eq]
      exact hs52.summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_left zero_le_one
        (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (2 : ℝ) ≤ 5 / 2))) hs2.summable
    rw [Real.boseEinsteinIntegral_two_one] at hle; nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h32_gt : 1 < Real.boseEinsteinIntegral (3 / 2) 1 := by
    have hs32 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2)
    have hsum2 := hs32.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
    rw [hs32.tsum_eq] at hsum2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Real.one_rpow, div_one] at hsum2
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (3 / 2 : ℝ) by positivity]
  have hB1_gt : (1 / 6 : ℝ) < boseRatio 1 := by
    rw [boseRatio_def]
    have hnum := Real.one_lt_rpow h32_gt (by positivity : (0 : ℝ) < 5 / 2)
    have h52_pos := Real.boseEinsteinIntegral_one_right_pos (s := 5 / 2) (by norm_num)
    have hden : (Real.boseEinsteinIntegral (5 / 2) 1) ^ (3 / 2 : ℝ) < 6 := by
      have h3_lt : (3 : ℝ) ^ (3 / 2 : ℝ) < 6 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        linarith [show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' (by positivity)]; norm_num]
      exact (Real.rpow_lt_rpow h52_pos.le h52_lt (by positivity)).trans h3_lt
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos h52_pos _)]; nlinarith
  have hbound : |(-1 : ℝ)| * 1 * (3 / (4 * Real.pi * 1)) ^ (3 / 2 : ℝ) ≤ boseRatio 1 := by
    have hlt : 3 / (4 * Real.pi * 1) < (1 / 4 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_gt_three]
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < 3 / 2)
    have h14_eq : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp
        (by rw [rpow_three_halves_sq (by positivity)]; norm_num)
    rw [abs_neg, abs_one, one_mul, one_mul]; linarith
  exact existsUnique_sol_bose_nonlinearSystem (by norm_num) zero_lt_one zero_lt_one hbound

/-- Non-vacuity witness for supercritical Bose–Einstein condensation nonexistence at
$\theta_0 = -1$, $\rho = 400$, $e_0 = 1$. -/
theorem bose_supercritical_nonvacuous :
    ¬ ∃ z T : ℝ, 0 < z ∧ 0 < T ∧ -1 ≤ z * (-1 : ℝ) ∧
      SatisfiesNonlinearSystem 3 400 1 (-1) z T := by
  have h32_le : Real.boseEinsteinIntegral (3 / 2) 1 ≤ 3 := by
    have hs32 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2)
    refine le_of_tendsto hs32.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      have hterm : ∀ k : ℕ, 1 / ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) ≤
          2 / Real.sqrt (k + 1 : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := fun k ↦ by
        set u := Real.sqrt (k + 1 : ℝ)
        set v := Real.sqrt ((k + 1 : ℕ) + 1 : ℝ)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
        have hu_lt : u < v := Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
        have hv2 : v ^ 2 = ((k + 1 : ℕ) + 1 : ℝ) := Real.sq_sqrt (by positivity)
        have hu2 : u ^ 2 = (k + 1 : ℝ) := Real.sq_sqrt (by positivity)
        have hv3 : ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) = v ^ 3 := by
          rw [← hv2, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le,
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hv3, show 2 / u - 2 / v = 2 * (v ^ 2 - u ^ 2) / (u * v * (v + u)) by
            field_simp [hu_pos.ne', hv_pos.ne']; ring,
          show v ^ 2 - u ^ 2 = 1 by rw [hv2, hu2]; push_cast; ring, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_lt_mul_of_pos_right hu_lt (mul_pos hv_pos (add_pos hv_pos hu_pos)),
          show v * v * (v + v) = 2 * v ^ 3 by ring]
      have hsum_le : (∑ k ∈ Finset.range M, 1 / ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ)) ≤
          2 - 2 / Real.sqrt (M + 1 : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.range M,
              (2 / Real.sqrt (k + 1 : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
          _ = 2 - 2 / Real.sqrt (M + 1 : ℝ) := by
            simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 2 / Real.sqrt (k + 1 : ℝ)) M
      linarith [show (0 : ℝ) < 2 / Real.sqrt (M + 1 : ℝ) by positivity]
  have h52_gt : 1 < Real.boseEinsteinIntegral (5 / 2) 1 := by
    have hs52 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 5 / 2)
    have hsum2 := hs52.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
    rw [hs52.tsum_eq] at hsum2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Real.one_rpow, div_one] at hsum2
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (5 / 2 : ℝ) by positivity]
  have hB1_lt : boseRatio 1 < 18 := by
    rw [boseRatio_def]
    have hnum_le : (Real.boseEinsteinIntegral (3 / 2) 1) ^ (5 / 2 : ℝ) < 18 := by
      have h3 : (3 : ℝ) ^ (5 / 2 : ℝ) < 18 := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num, ← Real.sqrt_eq_rpow]
        linarith [show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' (by positivity)]; norm_num]
      exact (Real.rpow_le_rpow
        (Real.boseEinsteinIntegral_one_right_pos (s := 3 / 2) (by norm_num)).le
        h32_le (by positivity)).trans_lt h3
    have hden_gt := Real.one_lt_rpow h52_gt (by positivity : (0 : ℝ) < 3 / 2)
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hgt : boseRatio 1 < |(-1 : ℝ)| * 400 * (3 / (4 * Real.pi * 1)) ^ (3 / 2 : ℝ) := by
    have hpi : (3 / 16 : ℝ) < 3 / (4 * Real.pi * 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_lt_four]
    have hrpow : (1 / 20 : ℝ) < (3 / 16 : ℝ) ^ (3 / 2 : ℝ) := by
      refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
      rw [rpow_three_halves_sq (by positivity)]; norm_num
    have hrpow2 := Real.rpow_lt_rpow (by positivity) hpi (by positivity : (0 : ℝ) < 3 / 2)
    rw [abs_neg, abs_one, one_mul]; linarith
  exact not_exists_sol_bose_nonlinearSystem_of_gt (by norm_num) zero_lt_one hgt

/-- Sharpness witness for Lemma 1: `fermiSaturation 1 0 1` achieves exact equality in the
Pauli moment inequality. -/
theorem fermi_saturation_sharpness :
    let f₀ := fermiSaturation 1 (0 : EuclideanSpace ℝ (Fin 3)) 1
    IsPauliBounded 1 f₀ ∧ 0 < macroDensity f₀ ∧ 0 < macroInternalEnergy f₀ ∧
      1 * macroDensity f₀ * (3 / (4 * Real.pi * macroInternalEnergy f₀)) ^ (3 / 2 : ℝ) =
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := by
  let f₀ := fermiSaturation 1 (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hp : IsPauliBounded 1 f₀ := fun v ↦ by
    dsimp [f₀]; rw [fermiSaturation_apply]
    by_cases hv : v ∈ Metric.closedBall 0 1 <;> simp [hv]
  have hρ : macroDensity f₀ = 4 * Real.pi / 3 := by
    dsimp [f₀]; rw [macroDensity_def, integral_fermiSaturation 1 0 zero_le_one]; ring
  have hu : macroVelocity f₀ = 0 := by
    have hint0 : (∫ v, f₀ v • v) = 0 := by
      have hrefl : (∫ v, f₀ v • v) = -(∫ v, f₀ v • v) := by
        calc (∫ v, f₀ v • v) = ∫ v, f₀ (-v) • (-v) := (integral_neg_eq_self _ _).symm
          _ = ∫ v, -(f₀ v • v) := integral_congr_ae (Eventually.of_forall fun v ↦ by
              dsimp only
              have heven : f₀ (-v) = f₀ v := by
                dsimp [f₀]; rw [fermiSaturation_apply, fermiSaturation_apply]
                by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
                · have hnv : -v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
                    simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hv
                  rw [Set.indicator_of_mem hnv, Set.indicator_of_mem hv]
                · have hnv : -v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
                    simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hv
                  rw [Set.indicator_of_notMem hnv, Set.indicator_of_notMem hv]
              rw [heven, smul_neg])
          _ = -(∫ v, f₀ v • v) := integral_neg _
      have h2 : (2 : ℝ) • (∫ v, f₀ v • v) = 0 := by
        rw [two_smul]; nth_rw 2 [hrefl]; exact add_neg_cancel _
      simpa [smul_eq_zero] using h2
    rw [macroVelocity_def, hint0, smul_zero]
  have he₀ : macroInternalEnergy f₀ = 3 / 10 := by
    have h2 :=
      integral_norm_sub_sq_mul_fermiSaturation 1 (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
    rw [macroInternalEnergy_def, hu, hρ]
    calc (2 * (4 * Real.pi / 3))⁻¹ * ∫ v, ‖v - 0‖ ^ 2 * f₀ v
        = (3 / (4 * Real.pi)) * ((1 / 2 : ℝ) * ∫ v, ‖v - 0‖ ^ 2 * f₀ v) := by ring
      _ = (3 / (4 * Real.pi)) * (2 * Real.pi / 5) := by rw [h2]; ring
      _ = 3 / 10 := by field_simp [Real.pi_pos.ne']; ring
  refine ⟨hp, by rw [hρ]; positivity, by rw [he₀]; positivity, ?_⟩
  rw [hρ, he₀]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, rpow_three_halves_sq (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne']; ring

/-- Intended-domain non-vacuity witness for continuous Fermi–Dirac solvability on
`quantumMaxwellian 1 0 1 1`. -/
theorem fermi_continuous_nonvacuous :
    let f := quantumMaxwellian 1 (0 : EuclideanSpace ℝ (Fin 3)) 1 1
    Continuous f ∧ IsPauliBounded 1 f ∧ Integrable f ∧
      Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v) ∧ 0 < macroDensity f ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (macroVelocity f) p.2 1) f ∧
        SatisfiesNonlinearSystem 3 (macroDensity f) (macroInternalEnergy f) 1 p.1 p.2 := by
  let u₀ : EuclideanSpace ℝ (Fin 3) := 0
  let f := quantumMaxwellian 1 u₀ 1 1
  have hθz : (0 : ℝ) < (1 : ℝ)⁻¹ + 1 := by norm_num
  have hfc := continuous_quantumMaxwellian zero_lt_one zero_lt_one hθz u₀
  have hfp := isPauliBounded_quantumMaxwellian zero_lt_one zero_lt_one zero_lt_one u₀
  have hfi := integrable_quantumMaxwellian zero_lt_one zero_lt_one hθz u₀
  have hu : macroVelocity f = u₀ := macroVelocity_quantumMaxwellian zero_lt_one zero_lt_one hθz u₀
  have hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v) := by
    rw [hu]
    exact integrable_norm_sub_pow_mul_quantumMaxwellian zero_lt_one zero_lt_one hθz u₀ 2
  have hρ := macroDensity_quantumMaxwellian_pos zero_lt_one zero_lt_one hθz u₀
  exact ⟨hfc, hfp, hfi, hf2, hρ,
    existsUnique_fermi_quantumMaxwellian_of_continuous zero_lt_one hfc hfp hfi hf2 hρ⟩

end Papers.arxiv_2312_16585
