module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.EnergyBalance
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import TauCeti.Analysis.ODE.Gronwall

/-!
# Global Strong Existence and Pathwise Uniqueness for Rotor-Chain Langevin Dynamics

This module constructs global strong `L²` solutions to the nonlinear coupled `N`-site rotor-chain
Langevin SDE (`IsRotorLangevinSolution`) for arbitrary `ℱ 0`-strongly measurable `L²` initial data
and establishes pathwise uniqueness up to indistinguishability (`arXiv:2309.03328v1`, Section 2):

1. `PathwiseExistenceHelpers`: global Lipschitz regularity of the coupled rotor drift
   `rotorDriftField`, Bielecki-weighted uniform convergence of shifted Picard iterates
   `picardShift` to `picardShiftLim`, and pathwise Grönwall growth bounds
   (`norm_picardShiftLim_le`).
2. `GlobalRotorExistence`: measurable shifted Picard construction around the additive Brownian
   noise `linearItoSDE`, yielding global strong existence (`exists_isRotorLangevinSolution`) and
   pathwise uniqueness (`isRotorLangevinSolution_indist`).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Pathwise Shifted Picard Iteration and Grönwall Bounds -/

section PathwiseExistenceHelpers

private def rotorDriftField {N : ℕ} (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (ψ : PhaseSpace N) : PhaseSpace N :=
  WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ ψ.ofLp) - nonlinearForceVec lam κ ψ

private lemma rotorDriftField_zero {N : ℕ} (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    rotorDriftField m M ζ lam κ 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext x
  cases x with
  | inl j => simp [rotorDriftField]
  | inr j => simp [rotorDriftField, pairForce_apply]

private lemma norm_phaseSpace_le_of_coord_le {N : ℕ} (w : PhaseSpace N) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i : Fin N ⊕ Fin N, |w.ofLp i| ≤ C) :
    ‖w‖ ≤ Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * C := by
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin N ⊕ Fin N, ‖w.ofLp i‖ ^ 2
          ≤ ∑ _ : Fin N ⊕ Fin N, C ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      _ = (Fintype.card (Fin N ⊕ Fin N) : ℝ) * C ^ 2 := by simp [Finset.card_univ]
      _ = (Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * C) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_contra! hlt
  nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg (Fintype.card (Fin N ⊕ Fin N))) hC]

private lemma rotorDriftField_lipschitz {N : ℕ} (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : PhaseSpace N,
      ‖rotorDriftField m M ζ lam κ x - rotorDriftField m M ζ lam κ y‖ ≤ L * ‖x - y‖ := by
  let Alin : PhaseSpace N →ₗ[ℝ] PhaseSpace N :=
    { toFun := fun v ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_smul] }
  let Aclm : PhaseSpace N →L[ℝ] PhaseSpace N := ⟨Alin, Alin.continuous_of_finiteDimensional⟩
  let Cnf : ℝ := 2 * ∑ j : Fin N, ∑ l : Fin N, |lam j l * κ| * |κ|
  have hCnf : 0 ≤ Cnf := by positivity
  refine ⟨‖Aclm‖ + Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * Cnf, by positivity, fun x y ↦ ?_⟩
  have hlin :
      ‖WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ x.ofLp) -
          WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ y.ofLp)‖ ≤ ‖Aclm‖ * ‖x - y‖ := by
    have heq : WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ x.ofLp) -
        WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ y.ofLp) = Aclm (x - y) :=
      (Aclm.map_sub x y).symm
    rw [heq]
    exact Aclm.le_opNorm (x - y)
  have hnl_coord (i : Fin N ⊕ Fin N) :
      |(nonlinearForceVec lam κ x - nonlinearForceVec lam κ y).ofLp i| ≤ Cnf * ‖x - y‖ := by
    cases i with
    | inl j =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, nonlinearForceVec_apply, ofPosMom_ofLp,
        Sum.elim_inl, Pi.zero_apply, sub_zero, abs_zero]
      exact mul_nonneg hCnf (norm_nonneg _)
    | inr j =>
      simp only [WithLp.ofLp_sub, Pi.sub_apply, nonlinearForceVec_apply, ofPosMom_ofLp,
        Sum.elim_inr, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (l : Fin N) :
          |pairForce lam κ j l (posCoord x j - posCoord x l) -
            pairForce lam κ j l (posCoord y j - posCoord y l)| ≤
            2 * (|lam j l * κ| * |κ|) * ‖x - y‖ := by
        rw [pairForce_apply, pairForce_apply, ← mul_sub, abs_mul]
        have hsin : |Real.sin (κ * (posCoord x j - posCoord x l)) -
            Real.sin (κ * (posCoord y j - posCoord y l))| ≤
            |κ * (posCoord x j - posCoord x l) - κ * (posCoord y j - posCoord y l)| := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
            Real.lipschitzWith_sin.dist_le_mul (κ * (posCoord x j - posCoord x l))
              (κ * (posCoord y j - posCoord y l))
        have hqdiff : |(posCoord x j - posCoord x l) - (posCoord y j - posCoord y l)| ≤
            2 * ‖x - y‖ := by
          have halg : (posCoord x j - posCoord x l) - (posCoord y j - posCoord y l) =
              (x - y).ofLp (Sum.inl j) - (x - y).ofLp (Sum.inl l) := by
            simp only [posCoord_apply, WithLp.ofLp_sub, Pi.sub_apply]; ring
          rw [halg]
          have hj : ‖(x - y).ofLp (Sum.inl j)‖ ≤ ‖x - y‖ :=
            PiLp.norm_apply_le (x - y) (Sum.inl j)
          have hl : ‖(x - y).ofLp (Sum.inl l)‖ ≤ ‖x - y‖ :=
            PiLp.norm_apply_le (x - y) (Sum.inl l)
          rw [Real.norm_eq_abs] at hj hl
          exact (abs_sub _ _).trans (by linarith)
        calc |lam j l * κ| * |Real.sin (κ * (posCoord x j - posCoord x l)) -
              Real.sin (κ * (posCoord y j - posCoord y l))|
            ≤ |lam j l * κ| * (|κ| * |(posCoord x j - posCoord x l) -
                (posCoord y j - posCoord y l)|) := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [← mul_sub, abs_mul] at hsin
                exact hsin
          _ ≤ |lam j l * κ| * (|κ| * (2 * ‖x - y‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqdiff (abs_nonneg _))
                (abs_nonneg _)
          _ = 2 * (|lam j l * κ| * |κ|) * ‖x - y‖ := by ring
      have hrhs :
          ∑ j' : Fin N, ∑ l : Fin N, 2 * (|lam j' l * κ| * |κ|) * ‖x - y‖ = Cnf * ‖x - y‖ := by
        dsimp only [Cnf]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ l ∈ Finset.univ.erase j, |pairForce lam κ j l (posCoord x j - posCoord x l) -
              pairForce lam κ j l (posCoord y j - posCoord y l)|
            ≤ ∑ l ∈ Finset.univ.erase j, 2 * (|lam j l * κ| * |κ|) * ‖x - y‖ :=
              Finset.sum_le_sum fun l _ ↦ hterm l
        _ ≤ ∑ l : Fin N, 2 * (|lam j l * κ| * |κ|) * ‖x - y‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
                positivity
        _ ≤ ∑ j' : Fin N, ∑ l : Fin N, 2 * (|lam j' l * κ| * |κ|) * ‖x - y‖ :=
              Finset.single_le_sum
                (f := fun j' ↦ ∑ l : Fin N, 2 * (|lam j' l * κ| * |κ|) * ‖x - y‖)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
        _ = Cnf * ‖x - y‖ := hrhs
  have hnl :=
    norm_phaseSpace_le_of_coord_le (nonlinearForceVec lam κ x - nonlinearForceVec lam κ y)
      (mul_nonneg hCnf (norm_nonneg _)) hnl_coord
  have hsub : rotorDriftField m M ζ lam κ x - rotorDriftField m M ζ lam κ y =
      (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ x.ofLp) -
        WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ y.ofLp)) -
      (nonlinearForceVec lam κ x - nonlinearForceVec lam κ y) := by
    dsimp only [rotorDriftField]; abel
  rw [hsub]
  calc
    ‖(WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ x.ofLp) -
        WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ y.ofLp)) -
      (nonlinearForceVec lam κ x - nonlinearForceVec lam κ y)‖
        ≤ ‖WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ x.ofLp) -
            WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ y.ofLp)‖ +
          ‖nonlinearForceVec lam κ x - nonlinearForceVec lam κ y‖ := norm_sub_le _ _
    _ ≤ ‖Aclm‖ * ‖x - y‖ +
          Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * (Cnf * ‖x - y‖) := add_le_add hlin hnl
    _ = (‖Aclm‖ + Real.sqrt (Fintype.card (Fin N ⊕ Fin N)) * Cnf) * ‖x - y‖ := by ring

private lemma continuous_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {F : E → E} {K : ℝ} (hK : 0 ≤ K) (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hpos : 0 < K + 1 := by linarith
  refine ⟨ε / (K + 1), div_pos hε hpos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖F y - F x‖ ≤ K * ‖y - x‖ := hF y x
    _ ≤ (K + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private def picardShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y₀ : E) (o : ℝ≥0 → E) : ℕ → ℝ≥0 → E
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦
      y₀ + ∫ s in (0 : ℝ)..(t : ℝ), F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)

private def picardShiftLim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y₀ : E) (o : ℝ≥0 → E) (t : ℝ≥0) : E :=
  limUnder atTop (fun n ↦ picardShift F y₀ o n t)

private lemma continuous_picardShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} (hF : Continuous F) (y₀ : E) {o : ℝ≥0 → E} (ho : Continuous o) :
    ∀ n : ℕ, Continuous (picardShift F y₀ o n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_picardShift hF y₀ ho n
    have hprim : Continuous (fun r : ℝ ↦
        ∫ s in (0 : ℝ)..r, F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) :=
      intervalIntegral.continuous_primitive (fun a c ↦
        (hF.comp ((ih.comp continuous_real_toNNReal).add
          (ho.comp continuous_real_toNNReal))).intervalIntegrable a c) 0
    exact continuous_const.add (hprim.comp NNReal.continuous_coe)

private lemma bielecki_picardShift_step_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) (y₀ : E) {o : ℝ≥0 → E} (ho : Continuous o)
    (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-(K + 1) * (t : ℝ)) *
          ‖picardShift F y₀ o (n + 1) t - picardShift F y₀ o n t‖ ≤
        M * (K / (K + 1)) ^ n := by
  have hF_cont : Continuous F := continuous_of_norm_sub_le hK hF
  let g₀ : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-(K + 1) * (t : ℝ)) * ‖picardShift F y₀ o 1 t - picardShift F y₀ o 0 t‖
  have hg₀_cont : Continuous g₀ :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (((continuous_picardShift hF_cont y₀ ho 1).sub
        (continuous_picardShift hF_cont y₀ ho 0)).norm)
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le) hg₀_cont.continuousOn with
    ⟨s₀, -, hmax⟩
  refine ⟨g₀ s₀, mul_nonneg (Real.exp_nonneg _) (norm_nonneg _), fun n ↦ ?_⟩
  induction n with
  | zero => intro t ht; simpa [g₀] using hmax ht
  | succ n ih =>
    intro t ht
    have hlam_pos : 0 < K + 1 := by linarith
    have hc1 := continuous_picardShift hF_cont y₀ ho (n + 1)
    have hc0 := continuous_picardShift hF_cont y₀ ho n
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ F (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal)) volume 0 (t : ℝ) :=
      (hF_cont.comp ((hc1.comp continuous_real_toNNReal).add
        (ho.comp continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ)
    have hi0 : IntervalIntegrable
        (fun s : ℝ ↦ F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) volume 0 (t : ℝ) :=
      (hF_cont.comp ((hc0.comp continuous_real_toNNReal).add
        (ho.comp continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ)
    have hsub : picardShift F y₀ o (n + 2) t - picardShift F y₀ o (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (F (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal) -
            F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) := by
      change (y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          F (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal)) -
        (y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi0]
    have hnorm_int : ‖picardShift F y₀ o (n + 2) t - picardShift F y₀ o (n + 1) t‖ ≤
        K * (g₀ s₀ * (K / (K + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) := by
      rw [hsub]
      calc ‖∫ s in (0 : ℝ)..(t : ℝ),
            (F (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal) -
              F (picardShift F y₀ o n s.toNNReal + o s.toNNReal))‖
          ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              ‖F (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal) -
                F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              K * (g₀ s₀ * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s) := by
            refine intervalIntegral.integral_mono_on t.coe_nonneg
              (hi1.sub hi0).norm
              ((by fun_prop : Continuous fun s : ℝ ↦
                K * (g₀ s₀ * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s)).intervalIntegrable
                0 (t : ℝ)) fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
              ⟨zero_le, NNReal.coe_le_coe.mp (hs_coe.le.trans (hs.2.trans (NNReal.coe_le_coe.mpr
                ht.2)))⟩
            have hstep := ih s.toNNReal hs_mem
            rw [hs_coe] at hstep
            have hexp_cancel : Real.exp (-(K + 1) * s) * Real.exp ((K + 1) * s) = 1 := by
              rw [← Real.exp_add]; have hz : -(K + 1) * s + (K + 1) * s = 0 := by ring
              rw [hz, Real.exp_zero]
            have hmul_exp := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg ((K + 1) * s))
            have hdiff_le :
                ‖picardShift F y₀ o (n + 1) s.toNNReal - picardShift F y₀ o n s.toNNReal‖ ≤
                  g₀ s₀ * (K / (K + 1)) ^ n * Real.exp ((K + 1) * s) := by
              calc ‖picardShift F y₀ o (n + 1) s.toNNReal - picardShift F y₀ o n s.toNNReal‖
                  = (Real.exp (-(K + 1) * s) *
                      ‖picardShift F y₀ o (n + 1) s.toNNReal -
                        picardShift F y₀ o n s.toNNReal‖) * Real.exp ((K + 1) * s) := by
                      rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, hexp_cancel, one_mul]
                _ ≤ (g₀ s₀ * (K / (K + 1)) ^ n) * Real.exp ((K + 1) * s) := hmul_exp
            have harg : (picardShift F y₀ o (n + 1) s.toNNReal + o s.toNNReal) -
                (picardShift F y₀ o n s.toNNReal + o s.toNNReal) =
                picardShift F y₀ o (n + 1) s.toNNReal - picardShift F y₀ o n s.toNNReal := by abel
            exact (hF _ _).trans (by rw [harg]; simpa [mul_assoc] using
              mul_le_mul_of_nonneg_left hdiff_le hK)
        _ = K * (g₀ s₀ * (K / (K + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) :=
            intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((K + 1) * s) =
        (Real.exp ((K + 1) * (t : ℝ)) - 1) / (K + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne', integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have hmul_w := mul_le_mul_of_nonneg_left hnorm_int (Real.exp_nonneg (-(K + 1) * (t : ℝ)))
    rw [hexp_int] at hmul_w
    have hexp_prod : Real.exp (-(K + 1) * (t : ℝ)) * Real.exp ((K + 1) * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; have hz : -(K + 1) * (t : ℝ) + (K + 1) * (t : ℝ) = 0 := by ring
      rw [hz, Real.exp_zero]
    have h_one_sub : Real.exp (-(K + 1) * (t : ℝ)) * (Real.exp ((K + 1) * (t : ℝ)) - 1) ≤ 1 := by
      nlinarith [hexp_prod, Real.exp_nonneg (-(K + 1) * (t : ℝ))]
    have hcoeff_nn : 0 ≤ K / (K + 1) * (g₀ s₀ * (K / (K + 1)) ^ n) := by positivity
    calc Real.exp (-(K + 1) * (t : ℝ)) *
          ‖picardShift F y₀ o (n + 2) t - picardShift F y₀ o (n + 1) t‖
        ≤ (K / (K + 1) * (g₀ s₀ * (K / (K + 1)) ^ n)) *
            (Real.exp (-(K + 1) * (t : ℝ)) * (Real.exp ((K + 1) * (t : ℝ)) - 1)) := by
          refine hmul_w.trans_eq ?_; field_simp [hlam_pos.ne']
      _ ≤ (K / (K + 1) * (g₀ s₀ * (K / (K + 1)) ^ n)) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub hcoeff_nn
      _ = g₀ s₀ * (K / (K + 1)) ^ (n + 1) := by rw [pow_succ]; ring

private lemma tendstoUniformlyOn_picardShift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) (y₀ : E) {o : ℝ≥0 → E} (ho : Continuous o)
    (T : ℝ≥0) :
    TendstoUniformlyOn (picardShift F y₀ o) (picardShiftLim F y₀ o) atTop (Icc (0 : ℝ≥0) T) := by
  rcases bielecki_picardShift_step_bound hK hF y₀ ho T with ⟨M, hM, hstep⟩
  let r : ℝ := K / (K + 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith : 0 < K + 1)).mpr (by linarith)
  let C : ℝ := Real.exp ((K + 1) * (T : ℝ)) * M
  have hdist_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardShift F y₀ o n t) (picardShift F y₀ o (n + 1) t) ≤ C * r ^ n := fun n t ht ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hstep n t ht) (Real.exp_nonneg ((K + 1) * (T : ℝ)))
    have hexp_ge : 1 ≤ Real.exp ((K + 1) * (T : ℝ)) * Real.exp (-(K + 1) * (t : ℝ)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
      nlinarith
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖picardShift F y₀ o (n + 1) t - picardShift F y₀ o n t‖
        ≤ (Real.exp ((K + 1) * (T : ℝ)) * Real.exp (-(K + 1) * (t : ℝ))) *
            ‖picardShift F y₀ o (n + 1) t - picardShift F y₀ o n t‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hexp_ge
      _ = Real.exp ((K + 1) * (T : ℝ)) * (Real.exp (-(K + 1) * (t : ℝ)) *
            ‖picardShift F y₀ o (n + 1) t - picardShift F y₀ o n t‖) := by ring
      _ ≤ Real.exp ((K + 1) * (T : ℝ)) * (M * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ picardShift F y₀ o n t) atTop (𝓝 (picardShiftLim F y₀ o t)) :=
    fun t ht ↦ (cauchySeq_of_le_geometric r C hr_lt fun n ↦ hdist_step n t ht).tendsto_limUnder
  have htail : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardShift F y₀ o n t) (picardShiftLim F y₀ o t) ≤ C * r ^ n / (1 - r) :=
    fun n t ht ↦ dist_le_of_le_geometric_of_tendsto r C hr_lt
      (fun k ↦ hdist_step k t ht) (hpt t ht) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (htail n t ht).trans_lt hn

private lemma solves_picardShiftLim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {K : ℝ} (hK : 0 ≤ K) (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hF_cont : Continuous F) (y₀ : E) {o : ℝ≥0 → E} (ho : Continuous o) :
    Continuous (picardShiftLim F y₀ o) ∧
      (∀ t : ℝ≥0, Tendsto (fun n ↦ picardShift F y₀ o n t) atTop (𝓝 (picardShiftLim F y₀ o t))) ∧
      ∀ t : ℝ≥0, picardShiftLim F y₀ o t =
        y₀ + ∫ s in (0 : ℝ)..(t : ℝ), F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal) := by
  have hY_contOn (T : ℝ≥0) : ContinuousOn (picardShiftLim F y₀ o) (Icc (0 : ℝ≥0) T) :=
    (tendstoUniformlyOn_picardShift hK hF y₀ ho T).continuousOn
      (Frequently.of_forall fun n ↦ (continuous_picardShift hF_cont y₀ ho n).continuousOn)
  have hY_cont : Continuous (picardShiftLim F y₀ o) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hY_contOn (t + 1)).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨zero_le, le_of_lt hs⟩)
  have hpt (t : ℝ≥0) :
      Tendsto (fun n ↦ picardShift F y₀ o n t) atTop (𝓝 (picardShiftLim F y₀ o t)) :=
    (tendstoUniformlyOn_picardShift hK hF y₀ ho t).tendsto_at ⟨zero_le, le_rfl⟩
  refine ⟨hY_cont, hpt, fun t ↦ ?_⟩
  have hunif := tendstoUniformlyOn_picardShift hK hF y₀ ho t
  have hint_conv : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < (K + 1) * ((t : ℝ) + 1) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / ((K + 1) * ((t : ℝ) + 1))) (div_pos hε hpos)] with n hn
    have hcn := continuous_picardShift hF_cont y₀ ho n
    have hin : IntervalIntegrable
        (fun s : ℝ ↦ F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) volume 0 (t : ℝ) :=
      (hF_cont.comp ((hcn.comp continuous_real_toNNReal).add
        (ho.comp continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ)
    have hiY : IntervalIntegrable
        (fun s : ℝ ↦ F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)) volume 0 (t : ℝ) :=
      (hF_cont.comp ((hY_cont.comp continuous_real_toNNReal).add
        (ho.comp continuous_real_toNNReal))).intervalIntegrable 0 (t : ℝ)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hin hiY]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..(t : ℝ), (F (picardShift F y₀ o n s.toNNReal + o s.toNNReal) -
            F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal))‖ ≤
          K * (ε / ((K + 1) * ((t : ℝ) + 1))) * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
        ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      have hdist_s : ‖picardShift F y₀ o n s.toNNReal - picardShiftLim F y₀ o s.toNNReal‖ ≤
          ε / ((K + 1) * ((t : ℝ) + 1)) := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact (hn s.toNNReal hs_mem).le
      have harg : (picardShift F y₀ o n s.toNNReal + o s.toNNReal) -
          (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal) =
          picardShift F y₀ o n s.toNNReal - picardShiftLim F y₀ o s.toNNReal := by abel
      exact (hF _ _).trans (by rw [harg]; exact mul_le_mul_of_nonneg_left hdist_s hK)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    have hnum : K * (t : ℝ) < (K + 1) * ((t : ℝ) + 1) := by nlinarith [t.coe_nonneg, hK]
    have hstrict : K * (ε / ((K + 1) * ((t : ℝ) + 1))) * (t : ℝ) < ε := by
      calc K * (ε / ((K + 1) * ((t : ℝ) + 1))) * (t : ℝ)
          = ε * ((K * (t : ℝ)) / ((K + 1) * ((t : ℝ) + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    exact hnorm_le.trans_lt hstrict
  have hrhs_conv : Tendsto (fun n ↦ y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        F (picardShift F y₀ o n s.toNNReal + o s.toNNReal)) atTop
      (𝓝 (y₀ + ∫ s in (0 : ℝ)..(t : ℝ), F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal))) :=
    tendsto_const_nhds.add hint_conv
  have hlhs_conv : Tendsto (fun n ↦ picardShift F y₀ o (n + 1) t) atTop
      (𝓝 (picardShiftLim F y₀ o t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hpt t)
  exact tendsto_nhds_unique hlhs_conv hrhs_conv

private lemma norm_picardShiftLim_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {K : ℝ} (hK : 0 ≤ K) (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hF0 : F 0 = 0) (y₀ : E) {o : ℝ≥0 → E} (ho : Continuous o)
    (hY_cont : Continuous (picardShiftLim F y₀ o))
    (hY_eq : ∀ t : ℝ≥0, picardShiftLim F y₀ o t =
      y₀ + ∫ s in (0 : ℝ)..(t : ℝ), F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal))
    {T : ℝ≥0} {Mo : ℝ} (hMo_nn : 0 ≤ Mo) (hMo : ∀ s ≤ T, ‖o s‖ ≤ Mo) :
    ∀ t ≤ T,
      ‖picardShiftLim F y₀ o t‖ ≤ (‖y₀‖ + (T : ℝ) * (K * Mo)) * Real.exp (K * (T : ℝ)) := by
  have hF_cont : Continuous F := continuous_of_norm_sub_le hK hF
  let u (r : ℝ) : ℝ := ‖picardShiftLim F y₀ o r.toNNReal‖
  have hu_cont : Continuous u := hY_cont.norm.comp continuous_real_toNNReal
  have hgron : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      u r ≤ (‖y₀‖ + (T : ℝ) * (K * Mo)) + K * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
    have hF_bd (s : ℝ) (hs : s ∈ Icc 0 r) :
        ‖F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ ≤ K * u s + K * Mo := by
      have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2)
      have h1 : ‖F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ ≤
          K * ‖picardShiftLim F y₀ o s.toNNReal + o s.toNNReal‖ := by
        simpa only [hF0, sub_zero] using hF (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal) 0
      exact h1.trans (by
        have htri := norm_add_le (picardShiftLim F y₀ o s.toNNReal) (o s.toNNReal)
        have ho_s := hMo s.toNNReal hs_le
        nlinarith [hK, htri, ho_s])
    have hiF : IntervalIntegrable
        (fun s : ℝ ↦ ‖F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖) volume 0 r :=
      ((hF_cont.comp ((hY_cont.comp continuous_real_toNNReal).add
        (ho.comp continuous_real_toNNReal))).norm).intervalIntegrable 0 r
    have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ K * u s + K * Mo) volume 0 r :=
      ((continuous_const.mul hu_cont).add continuous_const).intervalIntegrable 0 r
    have hmono : ∫ s in (0 : ℝ)..r, ‖F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ ≤
        ∫ s in (0 : ℝ)..r, (K * u s + K * Mo) :=
      intervalIntegral.integral_mono_on hr.1 hiF hi_rhs fun s hs ↦ hF_bd s hs
    have hrhs_int : ∫ s in (0 : ℝ)..r, (K * u s + K * Mo) =
        K * (∫ s in (0 : ℝ)..r, u s) + r * (K * Mo) := by
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ K * u s) volume 0 r :=
        (continuous_const.mul hu_cont).intervalIntegrable 0 r
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ K * Mo) volume 0 r :=
        continuous_const.intervalIntegrable 0 r
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc u r = ‖picardShiftLim F y₀ o r.toNNReal‖ := rfl
      _ = ‖y₀ + ∫ s in (0 : ℝ)..r, F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ := by
          rw [hY_eq r.toNNReal, hcoe]
      _ ≤ ‖y₀‖ + ‖∫ s in (0 : ℝ)..r, F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ :=
          norm_add_le _ _
      _ ≤ ‖y₀‖ + ∫ s in (0 : ℝ)..r, ‖F (picardShiftLim F y₀ o s.toNNReal + o s.toNNReal)‖ :=
          add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.1)
      _ ≤ ‖y₀‖ + ∫ s in (0 : ℝ)..r, (K * u s + K * Mo) := add_le_add le_rfl hmono
      _ = ‖y₀‖ + (K * (∫ s in (0 : ℝ)..r, u s) + r * (K * Mo)) := by rw [hrhs_int]
      _ ≤ (‖y₀‖ + (T : ℝ) * (K * Mo)) + K * ∫ s in (0 : ℝ)..r, u s := by
          have hKM : 0 ≤ K * Mo := mul_nonneg hK hMo_nn
          nlinarith [hr.2]
  intro t ht
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hgb :=
    TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hK hgron (t : ℝ) ht_mem
  simp only [u, Real.toNNReal_coe, sub_zero] at hgb
  have hexp : Real.exp (K * (t : ℝ)) ≤ Real.exp (K * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK)
  have hc_nn : 0 ≤ ‖y₀‖ + (T : ℝ) * (K * Mo) := by positivity
  exact hgb.trans (mul_le_mul_of_nonneg_left hexp hc_nn)

end PathwiseExistenceHelpers

/-! ### 2. Global Strong Existence and Pathwise Uniqueness (`GlobalRotorExistence`) -/

section GlobalRotorExistence

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g
      (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private def phaseProjCLM {N : ℕ} (i : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

private def diffCol {N : ℕ} (m ζ T : Fin N → ℝ) (k : Fin N) : PhaseSpace N :=
  WithLp.toLp 2 fun x ↦ diffusionMatrix m ζ T x (Sum.inr k)

private def rotorNoiseTerm {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m ζ T : Fin N → ℝ) (φ₀ : Ω → PhaseSpace N) : ℝ≥0 → Ω → PhaseSpace N :=
  linearItoSDE ℱ W P hW 0 0 0 (fun k _ _ ↦ diffCol m ζ T k) φ₀

private lemma isVectorMultiItoProcess_rotorNoiseTerm {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m ζ T : Fin N → ℝ) {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 P) :
    IsVectorMultiItoProcess ℱ W P hW (rotorNoiseTerm ℱ W P hW m ζ T φ₀) φ₀ 0
      (fun k _ _ ↦ diffCol m ζ T k) := by
  have hb0 (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun s ω ↦ ((0 : ℝ≥0 → Ω → PhaseSpace N) s ω).ofLp i) := by
    simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have hσ (k : Fin N) (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun _ _ ↦ (diffCol m ζ T k).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hsol := isLinearItoSDESolution_linearItoSDE hW hW_cont
    (A := (0 : ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) measurable_zero
    (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hb0
    (C := (0 : Fin N → ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))
    (fun _ ↦ measurable_zero) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    hσ hφ₀_meas hφ₀_lp
  have h1 : (fun s ω ↦ WithLp.toLp 2
      ((0 : ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) s *ᵥ
        (rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω).ofLp) +
      (0 : ℝ≥0 → Ω → PhaseSpace N) s ω) = 0 := by
    ext s ω i
    simp [Matrix.zero_mulVec]
  have h2 : (fun k s ω ↦ WithLp.toLp 2
      ((0 : Fin N → ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) k s *ᵥ
        (rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω).ofLp) + diffCol m ζ T k) =
      fun k _ _ ↦ diffCol m ζ T k := by
    ext k s ω i
    simp [Matrix.zero_mulVec]
  have hp := hsol.isVectorMultiItoProcess
  change IsVectorMultiItoProcess ℱ W P hW (rotorNoiseTerm ℱ W P hW m ζ T φ₀) φ₀
    (fun s ω ↦ WithLp.toLp 2
      ((0 : ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) s *ᵥ
        (rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω).ofLp) +
      (0 : ℝ≥0 → Ω → PhaseSpace N) s ω)
    (fun k s ω ↦ WithLp.toLp 2
      ((0 : Fin N → ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) k s *ᵥ
        (rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω).ofLp) + diffCol m ζ T k) at hp
  rw [h1, h2] at hp
  exact hp

private def rotorPicardY {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) : ℕ → ℝ≥0 → Ω → PhaseSpace N
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun t ω ↦ WithLp.toLp 2 fun i ↦
      ∫ s in Set.Ioc 0 t,
        (rotorDriftField m M ζ lam κ
          (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n s ω +
            rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω)).ofLp i ∂nnvolume

private def rotorLangevinPath {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) : ℝ≥0 → Ω → PhaseSpace N :=
  fun t ω ↦
    (∑' n : ℕ,
      (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
        rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω)) +
      rotorNoiseTerm ℱ W P hW m ζ T φ₀ t ω

private lemma isStronglyPredictable_rotorPicardY {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 P) (n : ℕ) :
    IsStronglyPredictable ℱ (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n) := by
  let Z := rotorNoiseTerm ℱ W P hW m ζ T φ₀
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    (isVectorMultiItoProcess_rotorNoiseTerm hW hW_cont m ζ T hφ₀_meas
      hφ₀_lp).isStronglyPredictable
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous (rotorDriftField m M ζ lam κ) := continuous_of_norm_sub_le hL_nn hL
  induction n with
  | zero =>
    change StronglyMeasurable[ℱ.predictable] (0 : ℝ≥0 × Ω → PhaseSpace N)
    exact stronglyMeasurable_zero
  | succ n ih =>
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsum_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n s ω + Z s ω) :=
      ih.add hZ_pred
    have hdrift_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ rotorDriftField m M ζ lam κ
          (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n s ω + Z s ω)) :=
      hF_cont.comp_stronglyMeasurable hsum_pred
    rw [isStronglyPredictable_euclidean_iff] at hdrift_pred ⊢
    intro i
    simpa only [rotorPicardY, WithLp.ofLp_toLp] using
      isStronglyPredictable_integral_Ioc (hdrift_pred i)

private lemma rotorPicardY_eq_picardShift {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) {ω : Ω}
    (hω : Continuous (fun t ↦ rotorNoiseTerm ℱ W P hW m ζ T φ₀ t ω)) :
    ∀ n : ℕ, ∀ t : ℝ≥0,
      rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω =
        picardShift (rotorDriftField m M ζ lam κ) 0
          (fun s ↦ rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω) n t := by
  let Z := rotorNoiseTerm ℱ W P hW m ζ T φ₀
  let F := rotorDriftField m M ζ lam κ
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL_nn hL
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    let g (r : ℝ) : PhaseSpace N :=
      F (picardShift F 0 (fun s ↦ Z s ω) n r.toNNReal + Z r.toNNReal ω)
    have hg_cont : Continuous g :=
      hF_cont.comp (((continuous_picardShift hF_cont 0 hω n).comp continuous_real_toNNReal).add
        (hω.comp continuous_real_toNNReal))
    have hg_int : IntervalIntegrable g volume 0 (t : ℝ) := hg_cont.intervalIntegrable 0 (t : ℝ)
    apply WithLp.ofLp_injective 2
    ext i
    simp only [rotorPicardY, picardShift, zero_add, WithLp.ofLp_toLp]
    have hcomm : (∫ r in (0 : ℝ)..(t : ℝ), g r).ofLp i =
        ∫ r in (0 : ℝ)..(t : ℝ), (g r).ofLp i :=
      ((phaseProjCLM i).intervalIntegral_comp_comm hg_int).symm
    rw [hcomm, ← setIntegral_Ioc_coe_nnvolume (fun r ↦ (g r).ofLp i) t]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [g]
    rw [Real.toNNReal_coe, ih s]

private lemma rotorLangevinPath_eq_picardShiftLim {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) {ω : Ω}
    (hω : Continuous (fun t ↦ rotorNoiseTerm ℱ W P hW m ζ T φ₀ t ω)) (t : ℝ≥0) :
    rotorLangevinPath ℱ W P hW m M ζ T lam κ φ₀ t ω =
      picardShiftLim (rotorDriftField m M ζ lam κ) 0
          (fun s ↦ rotorNoiseTerm ℱ W P hW m ζ T φ₀ s ω) t +
        rotorNoiseTerm ℱ W P hW m ζ T φ₀ t ω := by
  let Z := rotorNoiseTerm ℱ W P hW m ζ T φ₀
  let F := rotorDriftField m M ζ lam κ
  let y : ℕ → ℝ≥0 → PhaseSpace N := picardShift F 0 (fun s ↦ Z s ω)
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL_nn hL
  have hy_eq := rotorPicardY_eq_picardShift hW m M ζ T lam κ φ₀ hω
  rcases bielecki_picardShift_step_bound hL_nn hL 0 hω t with ⟨M₀, hM₀, hstep⟩
  let r : ℝ := L / (L + 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith : 0 < L + 1)).mpr (by linarith)
  let C : ℝ := Real.exp ((L + 1) * (t : ℝ)) * M₀
  have hnorm_le (n : ℕ) :
      ‖rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
          rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω‖ ≤ C * r ^ n := by
    rw [hy_eq (n + 1) t, hy_eq n t]
    have h1 := mul_le_mul_of_nonneg_left (hstep n t ⟨zero_le, le_rfl⟩)
      (Real.exp_nonneg ((L + 1) * (t : ℝ)))
    have hexp_cancel : Real.exp ((L + 1) * (t : ℝ)) * Real.exp (-(L + 1) * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; have hz : (L + 1) * (t : ℝ) + -(L + 1) * (t : ℝ) = 0 := by ring
      rw [hz, Real.exp_zero]
    calc ‖y (n + 1) t - y n t‖
        = (Real.exp ((L + 1) * (t : ℝ)) * Real.exp (-(L + 1) * (t : ℝ))) *
            ‖y (n + 1) t - y n t‖ := by rw [hexp_cancel, one_mul]
      _ = Real.exp ((L + 1) * (t : ℝ)) *
            (Real.exp (-(L + 1) * (t : ℝ)) * ‖y (n + 1) t - y n t‖) := by ring
      _ ≤ Real.exp ((L + 1) * (t : ℝ)) * (M₀ * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ C * r ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left C
  have hsum : Summable (fun n : ℕ ↦
      rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
        rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hgeom)
  have hpart_lim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K,
        (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
          rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω))
      atTop (𝓝 (∑' n : ℕ,
        (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
          rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω))) :=
    hsum.hasSum.tendsto_sum_nat
  have htel : (fun K : ℕ ↦ ∑ n ∈ Finset.range K,
        (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) t ω -
          rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω)) =
      fun K : ℕ ↦ y K t := by
    funext K
    rw [Finset.sum_range_sub (fun n ↦ rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n t ω),
      hy_eq K t]
    change y K t - 0 = y K t
    exact sub_zero _
  have hlim_Y := (solves_picardShiftLim hL_nn hL hF_cont 0 hω).2.1 t
  rw [htel] at hpart_lim
  have htsum_eq := tendsto_nhds_unique hpart_lim hlim_Y
  dsimp only [rotorLangevinPath]
  rw [htsum_eq]

private lemma isStronglyPredictable_rotorLangevinPath {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 P) :
    IsStronglyPredictable ℱ (rotorLangevinPath ℱ W P hW m M ζ T lam κ φ₀) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hZ_pred : IsStronglyPredictable ℱ (rotorNoiseTerm ℱ W P hW m ζ T φ₀) :=
    (isVectorMultiItoProcess_rotorNoiseTerm hW hW_cont m ζ T hφ₀_meas
      hφ₀_lp).isStronglyPredictable
  have hY_pred (n : ℕ) :
      IsStronglyPredictable ℱ (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n) :=
    isStronglyPredictable_rotorPicardY hW hW_cont m M ζ T lam κ hφ₀_meas hφ₀_lp n
  have htsum_pred : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      ∑' n : ℕ, (rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ (n + 1) p.1 p.2 -
        rotorPicardY ℱ W P hW m M ζ T lam κ φ₀ n p.1 p.2)) :=
    StronglyMeasurable.tsum fun n ↦ (hY_pred (n + 1)).sub (hY_pred n)
  exact htsum_pred.add hZ_pred

private lemma memLp_and_ae_continuous_rotorLangevinPath {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 P) :
    let φ := rotorLangevinPath ℱ W P hW m M ζ T lam κ φ₀
    (∀ᵐ ω ∂P, Continuous (fun t ↦ φ t ω)) ∧
      (∀ t : ℝ≥0, MemLp (φ t) 2 P) ∧
      (∀ U : ℝ≥0, MemLp (Function.uncurry φ) 2 ((timeMeasure U).prod P)) := by
  intro φ
  let Z := rotorNoiseTerm ℱ W P hW m ζ T φ₀
  let F := rotorDriftField m M ζ lam κ
  have hZ_proc := isVectorMultiItoProcess_rotorNoiseTerm hW hW_cont m ζ T hφ₀_meas hφ₀_lp
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := hZ_proc.ae_continuous
  have hφ_pred := isStronglyPredictable_rotorLangevinPath hW hW_cont m M ζ T lam κ hφ₀_meas hφ₀_lp
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL_nn hL
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ φ t ω) := by
    filter_upwards [hZ_cont] with ω hω
    have heq : (fun t ↦ φ t ω) =
        fun t ↦ picardShiftLim F 0 (fun s ↦ Z s ω) t + Z t ω :=
      funext fun t ↦ rotorLangevinPath_eq_picardShiftLim hW m M ζ T lam κ φ₀ hω t
    rw [heq]
    exact (solves_picardShiftLim hL_nn hL hF_cont 0 hω).1.add hω
  have hbd (U : ℝ≥0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ s ≤ U,
        ‖φ s ω‖ ≤ C * sSup ((fun r ↦ ‖Z r ω‖) '' Set.Icc 0 U) := by
    refine ⟨(U : ℝ) * L * Real.exp (L * (U : ℝ)) + 1, by positivity, ?_⟩
    filter_upwards [hZ_cont] with ω hω s hs
    let Mo : ℝ := sSup ((fun r ↦ ‖Z r ω‖) '' Set.Icc 0 U)
    have hbdd : BddAbove ((fun r ↦ ‖Z r ω‖) '' Set.Icc 0 U) :=
      (isCompact_Icc.image hω.norm).bddAbove
    have hMo_nn : 0 ≤ Mo :=
      (norm_nonneg (Z 0 ω)).trans (le_csSup hbdd ⟨0, ⟨zero_le, zero_le⟩, rfl⟩)
    have hMo (r : ℝ≥0) (hr : r ≤ U) : ‖Z r ω‖ ≤ Mo := le_csSup hbdd ⟨r, ⟨zero_le, hr⟩, rfl⟩
    have hlim := solves_picardShiftLim hL_nn hL hF_cont 0 hω
    have hnorm := norm_picardShiftLim_le hL_nn hL (rotorDriftField_zero m M ζ lam κ) 0 hω
      hlim.1 hlim.2.2 hMo_nn hMo s hs
    rw [norm_zero, zero_add] at hnorm
    have hZs : ‖Z s ω‖ ≤ Mo := hMo s hs
    dsimp only [φ]
    rw [rotorLangevinPath_eq_picardShiftLim hW m M ζ T lam κ φ₀ hω s]
    calc ‖picardShiftLim F 0 (fun r ↦ Z r ω) s + Z s ω‖
        ≤ ‖picardShiftLim F 0 (fun r ↦ Z r ω) s‖ + ‖Z s ω‖ := norm_add_le _ _
      _ ≤ (U : ℝ) * (L * Mo) * Real.exp (L * (U : ℝ)) + Mo := add_le_add hnorm hZs
      _ = ((U : ℝ) * L * Real.exp (L * (U : ℝ)) + 1) * Mo := by ring
  refine ⟨hcont, fun t ↦ ?_, fun U ↦ ?_⟩
  · obtain ⟨C, _, hae⟩ := hbd t
    have hsup_lp : MemLp (fun ω ↦ sSup ((fun r ↦ ‖Z r ω‖) '' Set.Icc 0 t)) 2 P :=
      hZ_proc.memLp_sSup_norm_Icc hW_cont t
    have hm : AEStronglyMeasurable (φ t) P :=
      ((hφ_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
    refine (hsup_lp.const_mul C).mono hm (hae.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hω t le_rfl).trans (le_abs_self _)
  · obtain ⟨C, _, hae⟩ := hbd U
    have hsup_lp : MemLp (fun ω ↦ sSup ((fun r ↦ ‖Z r ω‖) '' Set.Icc 0 U)) 2 P :=
      hZ_proc.memLp_sSup_norm_Icc hW_cont U
    have hm : AEStronglyMeasurable (Function.uncurry φ) ((timeMeasure U).prod P) :=
      (hφ_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hs_ae : ∀ᵐ s ∂(timeMeasure U), s ≤ U := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
    refine ((hsup_lp.const_mul C).comp_snd (timeMeasure U)).mono hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae] with p hp1 hp2
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
    exact (hp2 p.1 hp1).trans (le_abs_self _)

/-- **Global strong existence** for the coupled `N`-site rotor-chain Langevin SDE:
for any `ℱ 0`-strongly measurable `L²(P)` initial state `φ₀` and arbitrary chain parameters,
there exists a strong `L²` multi-Brownian solution satisfying `IsRotorLangevinSolution`. -/
theorem exists_isRotorLangevinSolution {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀)
    (hφ₀_lp : MemLp φ₀ 2 P) :
    ∃ φ : ℝ≥0 → Ω → PhaseSpace N,
      IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ := by
  let φ := rotorLangevinPath ℱ W P hW m M ζ T lam κ φ₀
  let Z := rotorNoiseTerm ℱ W P hW m ζ T φ₀
  let F := rotorDriftField m M ζ lam κ
  refine ⟨φ, ?_⟩
  rw [isRotorLangevinSolution_iff_isVectorMultiItoProcess, isVectorMultiItoProcess_iff]
  have hZ_proc := isVectorMultiItoProcess_rotorNoiseTerm hW hW_cont m ζ T hφ₀_meas hφ₀_lp
  have hφ_pred := isStronglyPredictable_rotorLangevinPath hW hW_cont m M ζ T lam κ hφ₀_meas hφ₀_lp
  obtain ⟨hφ_cont, hφ_lp, hφ_tm⟩ :=
    memLp_and_ae_continuous_rotorLangevinPath hW hW_cont m M ζ T lam κ hφ₀_meas hφ₀_lp
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL_nn hL
  have hdrift_bi (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun s ω ↦ (F (φ s ω)).ofLp i) := by
    refine (forall_brownianIntegrable_ofLp_iff.mpr ⟨?_, fun U ↦ ?_⟩) i
    · exact hF_cont.comp_stronglyMeasurable hφ_pred
    · have hmeas : AEStronglyMeasurable (Function.uncurry fun s ω ↦ F (φ s ω))
          ((timeMeasure U).prod P) :=
        ((hF_cont.comp_stronglyMeasurable hφ_pred).mono
          ℱ.predictable_le_prod).aestronglyMeasurable
      refine ((hφ_tm U).norm.const_mul L).mono hmeas (.of_forall fun p ↦ ?_)
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        Real.norm_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
      simpa only [rotorDriftField_zero, sub_zero] using hL (φ p.1 p.2) 0
  have hdiff_bi (k : Fin N) (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun _ _ ↦ (diffCol m ζ T k).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  intro i
  rw [isMultiItoProcess_iff]
  refine ⟨(stronglyMeasurable_euclidean_iff.mp hφ₀_meas) i,
    (memLp_two_euclidean_iff.mp hφ₀_lp) i,
    (isStronglyPredictable_euclidean_iff.mp hφ_pred) i,
    (ae_continuous_euclidean_iff.mp hφ_cont) i,
    fun t ↦ (memLp_two_euclidean_iff.mp (hφ_lp t)) i,
    hdrift_bi i, fun k ↦ hdiff_bi k i, fun t ↦ ?_⟩
  filter_upwards [(hZ_proc i).ae_eq t, hZ_proc.ae_continuous] with ω hZeq hω
  have hlim := solves_picardShiftLim hL_nn hL hF_cont 0 hω
  let g (r : ℝ) : PhaseSpace N := F (φ r.toNNReal ω)
  have hg_eq (r : ℝ) :
      g r = F (picardShiftLim F 0 (fun s ↦ Z s ω) r.toNNReal + Z r.toNNReal ω) := by
    dsimp only [g, φ]
    rw [rotorLangevinPath_eq_picardShiftLim hW m M ζ T lam κ φ₀ hω r.toNNReal]
  have hg_cont : Continuous g := by
    have heq : g = fun r : ℝ ↦
        F (picardShiftLim F 0 (fun s ↦ Z s ω) r.toNNReal + Z r.toNNReal ω) :=
      funext hg_eq
    rw [heq]
    exact hF_cont.comp ((hlim.1.comp continuous_real_toNNReal).add
      (hω.comp continuous_real_toNNReal))
  have hg_int : IntervalIntegrable g volume 0 (t : ℝ) := hg_cont.intervalIntegrable 0 (t : ℝ)
  have hpic_eq : (picardShiftLim F 0 (fun s ↦ Z s ω) t).ofLp i =
      ∫ s in Set.Ioc 0 t, (F (φ s ω)).ofLp i ∂nnvolume := by
    have h1 := hlim.2.2 t
    rw [zero_add] at h1
    have h2 : (∫ r in (0 : ℝ)..(t : ℝ), g r).ofLp i =
        ∫ r in (0 : ℝ)..(t : ℝ), (g r).ofLp i :=
      ((phaseProjCLM i).intervalIntegral_comp_comm hg_int).symm
    have h3 : (picardShiftLim F 0 (fun s ↦ Z s ω) t).ofLp i =
        ∫ r in (0 : ℝ)..(t : ℝ), (g r).ofLp i := by
      rw [← h2]; exact congrArg (fun v : PhaseSpace N ↦ v.ofLp i) (h1.trans (by
        congr 1; funext r; exact (hg_eq r).symm))
    rw [h3, ← setIntegral_Ioc_coe_nnvolume (fun r ↦ (g r).ofLp i) t]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [g]; rw [Real.toNNReal_coe]
  have hφ_eq_t : (φ t ω).ofLp i =
      (picardShiftLim F 0 (fun s ↦ Z s ω) t).ofLp i + (Z t ω).ofLp i := by
    have h := congrArg (fun v : PhaseSpace N ↦ v.ofLp i)
      (rotorLangevinPath_eq_picardShiftLim hW m M ζ T lam κ φ₀ hω t)
    simpa only [WithLp.ofLp_add, Pi.add_apply] using h
  simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero] at hZeq
  rw [hφ_eq_t, hpic_eq, hZeq]
  simp only [F, diffCol, rotorDriftField, WithLp.ofLp_toLp]
  ring

/-- **Pathwise uniqueness** up to indistinguishability for the coupled `N`-site rotor-chain
Langevin SDE: any two `IsRotorLangevinSolution`s with `P`-almost-surely equal initial states
`φ₀₁ =ᵐ[P] φ₀₂` satisfy `φ₁ ≡ᵐ[P] φ₂`. -/
theorem isRotorLangevinSolution_indist {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {m M ζ T : Fin N → ℝ} {lam : Fin N → Fin N → ℝ} {κ : ℝ}
    {φ₀₁ φ₀₂ : Ω → PhaseSpace N} {φ₁ φ₂ : ℝ≥0 → Ω → PhaseSpace N}
    (hφ₀ : φ₀₁ =ᵐ[P] φ₀₂)
    (h₁ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀₁ φ₁)
    (h₂ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀₂ φ₂) :
    φ₁ ≡ᵐ[P] φ₂ := by
  let F := rotorDriftField m M ζ lam κ
  obtain ⟨L, hL_nn, hL⟩ := rotorDriftField_lipschitz m M ζ lam κ
  have hF_cont : Continuous F := continuous_of_norm_sub_le hL_nn hL
  have hP₁ := h₁.isVectorMultiItoProcess
  have hP₂ := h₂.isVectorMultiItoProcess
  have hdr : (fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ₁ s ω).ofLp) -
        nonlinearForceVec lam κ (φ₁ s ω)) -
      (fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ₂ s ω).ofLp) -
        nonlinearForceVec lam κ (φ₂ s ω)) =
      fun s ω ↦ F (φ₁ s ω) - F (φ₂ s ω) := rfl
  have hdf : (fun k (_ : ℝ≥0) (_ : Ω) ↦
        WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) -
      (fun k (_ : ℝ≥0) (_ : Ω) ↦
        WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) = 0 :=
    sub_self _
  have hD : IsVectorMultiItoProcess ℱ W P hW (φ₁ - φ₂) (φ₀₁ - φ₀₂)
      (fun s ω ↦ F (φ₁ s ω) - F (φ₂ s ω)) 0 := by
    have hsub := hP₁.sub hW_cont hP₂
    rwa [hdr, hdf] at hsub
  have hcoord (i : Fin N ⊕ Fin N) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (φ₁ t ω - φ₂ t ω).ofLp i =
        (φ₀₁ ω - φ₀₂ ω).ofLp i +
          ∫ s in Set.Ioc 0 t, (F (φ₁ s ω) - F (φ₂ s ω)).ofLp i ∂nnvolume := by
    have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦
        (φ₀₁ ω - φ₀₂ ω).ofLp i +
          ∫ s in Set.Ioc 0 t, (F (φ₁ s ω) - F (φ₂ s ω)).ofLp i ∂nnvolume) := by
      have hbi := (hD i).brownianIntegrable_drift
      have hnat (k : ℕ) : ∀ᵐ ω ∂P, IntegrableOn
          (fun s ↦ (F (φ₁ s ω) - F (φ₂ s ω)).ofLp i) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
        filter_upwards [((hbi.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
          with ω hω
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
          Function.uncurry_apply_pair] using hω
      filter_upwards [ae_all_iff.mpr hnat] with ω hω
      refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun U ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_ge U
      exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
    refine (indist_iff_forall_ae_eq (hD i).ae_continuous_X hY_cont).mpr fun t ↦ ?_
    have hzero (k : Fin N) := ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
    filter_upwards [(hD i).ae_eq t, ae_all_iff.mpr hzero] with ω h1 h2
    have hsum : ∑ k : Fin N, (hW k).itoIntegral
        (fun s ω' ↦ ((0 : Fin N → ℝ≥0 → Ω → PhaseSpace N) k s ω').ofLp i) t ω = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have heq : (fun s ω' ↦ ((0 : Fin N → ℝ≥0 → Ω → PhaseSpace N) k s ω').ofLp i) = 0 := by
        ext s ω'; simp
      rw [heq]
      simpa only [Pi.zero_apply] using h2 k
    dsimp only [Pi.sub_apply] at h1 ⊢
    rw [h1, hsum, add_zero]
  filter_upwards [hφ₀, h₁.ae_continuous, h₂.ae_continuous,
    ae_all_iff.mpr hcoord] with ω h0 hC₁ hC₂ hEq t
  have hdiff_eq (r : ℝ) (hr : 0 ≤ r) :
      φ₁ r.toNNReal ω - φ₂ r.toNNReal ω =
        ∫ s in (0 : ℝ)..r, (F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω)) := by
    let g (s : ℝ) : PhaseSpace N := F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω)
    have hg_cont : Continuous g :=
      (hF_cont.comp (hC₁.comp continuous_real_toNNReal)).sub
        (hF_cont.comp (hC₂.comp continuous_real_toNNReal))
    have hg_int : IntervalIntegrable g volume 0 r := hg_cont.intervalIntegrable 0 r
    apply WithLp.ofLp_injective 2
    ext i
    have h1 := hEq i r.toNNReal
    rw [h0, sub_self, WithLp.ofLp_zero, Pi.zero_apply, zero_add] at h1
    have h2 : (∫ s in (0 : ℝ)..r, g s).ofLp i = ∫ s in (0 : ℝ)..r, (g s).ofLp i :=
      ((phaseProjCLM i).intervalIntegral_comp_comm hg_int).symm
    rw [h1, h2, ← Real.coe_toNNReal r hr, Real.toNNReal_coe,
      ← setIntegral_Ioc_coe_nnvolume (fun s ↦ (g s).ofLp i) r.toNNReal]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [g]; rw [Real.toNNReal_coe]
  let u (r : ℝ) : ℝ := ‖φ₁ r.toNNReal ω - φ₂ r.toNNReal ω‖
  have hu_cont : Continuous u := ((hC₁.comp continuous_real_toNNReal).sub
    (hC₂.comp continuous_real_toNNReal)).norm
  have hgron : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), u r ≤ 0 + L * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    have hg_cont : Continuous (fun s : ℝ ↦ F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω)) :=
      (hF_cont.comp (hC₁.comp continuous_real_toNNReal)).sub
        (hF_cont.comp (hC₂.comp continuous_real_toNNReal))
    have hiF : IntervalIntegrable
        (fun s : ℝ ↦ ‖F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω)‖) volume 0 r :=
      hg_cont.norm.intervalIntegrable 0 r
    have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ L * u s) volume 0 r :=
      (continuous_const.mul hu_cont).intervalIntegrable 0 r
    calc u r = ‖∫ s in (0 : ℝ)..r, (F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω))‖ := by
          dsimp only [u]; rw [hdiff_eq r hr.1]
      _ ≤ ∫ s in (0 : ℝ)..r, ‖F (φ₁ s.toNNReal ω) - F (φ₂ s.toNNReal ω)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, L * u s :=
          intervalIntegral.integral_mono_on hr.1 hiF hi_rhs fun s _ ↦ hL _ _
      _ = 0 + L * ∫ s in (0 : ℝ)..r, u s := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hgb := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hL_nn hgron
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  simp only [u, Real.toNNReal_coe, zero_mul] at hgb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgb)

end GlobalRotorExistence

end

end

end Papers.arxiv_2309_03328
