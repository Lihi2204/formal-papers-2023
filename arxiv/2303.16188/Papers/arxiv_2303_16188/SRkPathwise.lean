module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.SRkLinear

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pathwise Telescoping and Exponent Bounds for `SR-k` Methods

This module formalizes the deterministic pathwise telescoping sums and cumulative exponent bounds
from Appendix D of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188`, under standard Lean axioms. These bounds feed directly into the expected and
greedy ratio decay and two-stage superlinear convergence results in
`Papers.arxiv_2303_16188.SRkMethod`.

## Main declarations

- `Papers.arxiv_2303_16188.init_superlinear_implies_linear`: implication from the local
  superlinear initialization condition to the local linear initialization condition.
- `Papers.arxiv_2303_16188.srkStepCost`, `Papers.arxiv_2303_16188.srkStepCost_def`:
  one-step exponent cost accumulated in the pathwise weight.
- `Papers.arxiv_2303_16188.srkExponentSup`, `Papers.arxiv_2303_16188.srkExponentSup_def`:
  uniform upper bound on cumulative step costs.
- `Papers.arxiv_2303_16188.pathwise_exponent_bounds`: uniform cumulative cost bound and
  exponential prefactor inequality across all direction sequences and horizons.

## Source correspondence

- Appendix D (`proof.tex`, lines 107–208): pathwise telescoping bounds and exponential prefactor
  estimates used in the proof of Theorem 4.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2303_16188

/-! ### Pathwise Telescoping and Exponent Bounds (Appendix D) -/

private lemma exp_bound_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) +
      x ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  rw [abs_of_nonneg hx0] at hb; linarith [(le_abs_self _).trans hb]

private lemma quad_nonpos_of_disc_le {a b c x : ℝ} (ha : a < 0) (hΔ : b ^ 2 ≤ 4 * a * c) :
    a * x ^ 2 + b * x + c ≤ 0 :=
  nonpos_of_mul_nonneg_right ((show 4 * a * (a * x ^ 2 + b * x + c) =
    (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) by ring) ▸
      add_nonneg (sq_nonneg _) (sub_nonneg.mpr hΔ)) (by linarith)

private lemma sq_add_one_le_exp_two {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 2 ≤ Real.exp (2 * r) :=
  (pow_le_pow_left₀ (add_nonneg zero_le_one hr)
    ((add_comm 1 r).le.trans (Real.add_one_le_exp r)) 2).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

/-- The initial Newton decrement condition for local superlinear convergence implies the
initial condition required for local linear convergence. -/
theorem init_superlinear_implies_linear {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ))) :
    M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hϰ_pos : 0 < condNumber L μ := by linarith
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
  have hfrac_le : ((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ) ≤ 1 / (4 * η₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub hk_lt.le]
    nlinarith [sq_nonneg ((d : ℝ) - 2),
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 * η₀) hϰ_ge]
  have hln32 : (0.36 : ℝ) < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := exp_bound_of_le_one (x := (0.36 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by omega)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  exact (hinit.trans (mul_le_mul_of_nonneg_left hfrac_le
    (div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two))).trans
    ((mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9] :
      Real.log 2 / 2 ≤ Real.log (3 / 2)) (by positivity)).trans_eq (by ring))

private lemma srkEtaSeq_le_exp_two_sum {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hSC : IsStronglySelfConcordant f M) (hη₀ : 1 ≤ η₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    srkEtaSeq f M x₀ G₀ U η₀ t ≤
      η₀ * Real.exp (2 * ∑ j ∈ Finset.range t,
        M * localNorm f (randSRkIter f M x₀ G₀ U j)
          (randSRkIter f M x₀ G₀ U (j + 1) - randSRkIter f M x₀ G₀ U j)) := by
  have hnn : ∀ s, 0 ≤ srkEtaSeq f M x₀ G₀ U η₀ s := fun s ↦ by
    induction s with
    | zero => rw [srkEtaSeq_zero]; linarith
    | succ s ih => rw [srkEtaSeq_succ]; exact mul_nonneg (sq_nonneg _) ih
  induction t with
  | zero => simp [srkEtaSeq_zero]
  | succ t ih =>
    let rj : ℕ → ℝ := fun j ↦ M * localNorm f (randSRkIter f M x₀ G₀ U j)
      (randSRkIter f M x₀ G₀ U (j + 1) - randSRkIter f M x₀ G₀ U j)
    have hsq := sq_add_one_le_exp_two (r := rj t) (mul_nonneg hSC.nonneg (localNorm_nonneg f _ _))
    rw [srkEtaSeq_succ]
    calc (1 + rj t) ^ 2 * srkEtaSeq f M x₀ G₀ U η₀ t
        ≤ Real.exp (2 * rj t) * (η₀ * Real.exp (2 * ∑ j ∈ Finset.range t, rj j)) :=
          mul_le_mul hsq ih (hnn t) (Real.exp_nonneg _)
      _ = η₀ * Real.exp (2 * ∑ j ∈ Finset.range (t + 1), rj j) := by
          rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring

/-- One-step exponent cost accumulated in the pathwise weight for `SR-k` iterates. -/
def srkStepCost {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (L μ M : ℝ) (x₀ x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (M * localNorm f x (x' - x)) +
    (2 * (d : ℝ) * condNumber L μ / (1 - (k : ℝ) / (d : ℝ))) *
      (1 + M * newtonDecrement f x₀ / 2) * (M * newtonDecrement f x)

/-- Definitional unfolding of `srkStepCost`. -/
theorem srkStepCost_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (L μ M : ℝ) (x₀ x x' : EuclideanSpace ℝ (Fin d)) :
    srkStepCost f k L μ M x₀ x x' =
      2 * (M * localNorm f x (x' - x)) +
        (2 * (d : ℝ) * condNumber L μ / (1 - (k : ℝ) / (d : ℝ))) *
          (1 + M * newtonDecrement f x₀ / 2) * (M * newtonDecrement f x) := by
  rfl

private def srkTelescopeB {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : ℝ :=
  let lam := newtonDecrement f (randSRkIter f M x₀ G₀ U t)
  let r := localNorm f (randSRkIter f M x₀ G₀ U t)
    (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)
  M * (if lam = 0 then 0 else r ^ 2 / lam - lam / srkEtaSeq f M x₀ G₀ U η₀ t ^ 2)

/-- Uniform upper bound on cumulative `srkStepCost` along any `SR-k` trajectory. -/
def srkExponentSup {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (L μ M η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let L0 := M * newtonDecrement f x₀
  if η₀ ≤ 6 / 5 then
    2 * (2 * η₀ * L0) + (2 * (d : ℝ) * condNumber L μ / (1 - (k : ℝ) / (d : ℝ))) *
      (1 + L0 / 2) * (2 * η₀ * L0)
  else
    Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀

/-- Definitional unfolding of `srkExponentSup`. -/
theorem srkExponentSup_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (L μ M η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    srkExponentSup f k L μ M η₀ x₀ =
      let L0 := M * newtonDecrement f x₀
      if η₀ ≤ 6 / 5 then
        2 * (2 * η₀ * L0) + (2 * (d : ℝ) * condNumber L μ / (1 - (k : ℝ) / (d : ℝ))) *
          (1 + L0 / 2) * (2 * η₀ * L0)
      else
        Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
  rfl

private lemma pathwise_telescoping_sums {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (T : ℕ) :
    let L_seq := fun t ↦ M * newtonDecrement f (randSRkIter f M x₀ G₀ U t)
    let R_seq := fun t ↦ M * localNorm f (randSRkIter f M x₀ G₀ U t)
      (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)
    let A_T := ∑ t ∈ Finset.range T, L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t
    let B_T := ∑ t ∈ Finset.range T, srkTelescopeB f M η₀ x₀ G₀ U t
    let Sr_T := ∑ t ∈ Finset.range T, R_seq t
    let Slam_T := ∑ t ∈ Finset.range T, L_seq t
    Sr_T ≤ 2 * η₀ * (M * newtonDecrement f x₀) ∧
      Slam_T ≤ 2 * η₀ * (M * newtonDecrement f x₀) ∧ 0 ≤ A_T ∧ 0 ≤ B_T ∧
      A_T + (η₀ / (2 * (η₀ + 1))) * B_T ≤ M * newtonDecrement f x₀ +
        (1 + M * newtonDecrement f x₀ / 4) * (M * newtonDecrement f x₀) * Sr_T ∧
      Sr_T ≤ A_T + √(η₀ * Real.exp (2 * Sr_T) * A_T * B_T) ∧
      Slam_T ≤ η₀ * Real.exp (2 * Sr_T) * A_T := by
  intro L_seq R_seq A_T B_T Sr_T Slam_T
  have hf := hL.differentiable
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  have hinv := srkEtaSeq_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi U
  have hcoupled := srkEtaSeq_coupled_bounds hf h2f hμ hSC hη₀ hlin_init hG₀_lo hG₀_hi U
  have hL_nn : ∀ t, 0 ≤ L_seq t := fun t ↦ mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hR_nn : ∀ t, 0 ≤ R_seq t := fun t ↦ mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have hη_ge : ∀ t, η₀ ≤ srkEtaSeq f M x₀ G₀ U η₀ t := fun t ↦ by
    induction t with
    | zero => rw [srkEtaSeq_zero]
    | succ t iht =>
      rw [srkEtaSeq_succ]
      exact iht.trans (le_mul_of_one_le_left (by linarith) (by nlinarith [hR_nn t]))
  have hstep_all : ∀ t, R_seq t ≤ L_seq t ∧
      (0 ≤ srkTelescopeB f M η₀ x₀ G₀ U t ∧
        R_seq t ≤ L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t +
          √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t)) ∧
      L_seq (t + 1) + L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t +
          (η₀ / (2 * (η₀ + 1))) * srkTelescopeB f M η₀ x₀ G₀ U t ≤
        L_seq t + (1 + L_seq 0 / 4) * L_seq 0 * R_seq t := fun t ↦ by
    obtain ⟨hη_t_ge, hlo, hhi, _⟩ := hinv t
    have href := quasiNewton_step_refined_bounds hf h2f hμ hSC hη_t_ge hlo hhi
    dsimp only at href; rw [← randSRkIter_succ] at href
    have hR_le : R_seq t ≤ L_seq t := mul_le_mul_of_nonneg_left href.1.2 hSC.nonneg
    have hL_le_L0 : L_seq t ≤ L_seq 0 := by
      have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
        (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
        (sub_le_self _ (by positivity))
      simpa only [L_seq, randSRkIter_zero] using mul_le_mul_of_nonneg_left
        ((hcoupled t).2.trans (by nlinarith [newtonDecrement_nonneg f x₀])) hSC.nonneg
    have hsqrt := sqrt_eta_diff_le hη_t_ge (localNorm_nonneg f _ _) href.1.1 href.1.2
    dsimp only at hsqrt
    have hb_nn : 0 ≤ srkTelescopeB f M η₀ x₀ G₀ U t := mul_nonneg hSC.nonneg hsqrt.1
    have hR_ub : R_seq t ≤ L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t +
        √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t) := by
      let lam := newtonDecrement f (randSRkIter f M x₀ G₀ U t)
      let r := localNorm f (randSRkIter f M x₀ G₀ U t)
        (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)
      let B0 := if lam = 0 then 0 else r ^ 2 / lam - lam / srkEtaSeq f M x₀ G₀ U η₀ t ^ 2
      have h1 := mul_le_mul_of_nonneg_left hsqrt.2.1 hSC.nonneg
      have hmul_sq : M * √(lam * B0) = √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t) :=
        calc M * √(lam * B0)
            = √(M ^ 2) * √(lam * B0) := by congr 1; exact (Real.sqrt_sq hSC.nonneg).symm
          _ = √(M ^ 2 * (lam * B0)) := (Real.sqrt_mul (sq_nonneg M) (lam * B0)).symm
          _ = √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t) := by
              congr 1; dsimp [L_seq, srkTelescopeB, lam, r, B0]; ring
      change M * r ≤ M * (lam / srkEtaSeq f M x₀ G₀ U η₀ t + √(lam * B0)) at h1
      rw [mul_add, hmul_sq, show M * (lam / srkEtaSeq f M x₀ G₀ U η₀ t) =
        L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t by dsimp [L_seq, lam]; ring] at h1
      exact h1
    have hL_succ_le : L_seq (t + 1) ≤ (1 + R_seq t / 2) *
        ((1 - 1 / srkEtaSeq f M x₀ G₀ U η₀ t) * L_seq t -
          (srkEtaSeq f M x₀ G₀ U η₀ t / (2 * (srkEtaSeq f M x₀ G₀ U η₀ t + 1))) *
            srkTelescopeB f M η₀ x₀ G₀ U t + R_seq t ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left (href.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add hsqrt.2.2 le_rfl)
        (add_nonneg zero_le_one (div_nonneg (hR_nn t) zero_le_two)))) hSC.nonneg).trans_eq
        (by dsimp only [L_seq, R_seq, srkTelescopeB]; ring)
    exact ⟨hR_le, ⟨hb_nn, hR_ub⟩, telescoping_step_scalar (hL_nn t) (hR_nn t) hR_le
      hL_le_L0 hb_nn hη₀ (hη_ge t) hL_succ_le⟩
  have hSlam_coarse : Slam_T ≤ 2 * η₀ * (M * newtonDecrement f x₀) := by
    have h1 : Slam_T ≤ (M * newtonDecrement f x₀) *
        ∑ t ∈ Finset.range T, (1 - 1 / (2 * η₀)) ^ t := by
      dsimp only [Slam_T]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦
        (mul_le_mul_of_nonneg_left (hcoupled t).2 hSC.nonneg).trans_eq (by ring)
    have hgeom : ∑ t ∈ Finset.range T, (1 - 1 / (2 * η₀)) ^ t ≤ 2 * η₀ := by
      have h2η_pos : 0 < 2 * η₀ := by linarith
      have hs := geom_sum_Ico_le_of_lt_one (m := 0) (n := T)
        (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) h2η_pos.le))
        (sub_lt_self _ (one_div_pos.mpr h2η_pos))
      rw [Nat.Ico_zero_eq_range, pow_zero] at hs
      have hr : (1 : ℝ) / (1 - (1 - 1 / (2 * η₀))) = 2 * η₀ := by
        field_simp [h2η_pos.ne']; ring
      linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)))).trans_eq (by ring)
  have hSr_coarse : Sr_T ≤ 2 * η₀ * (M * newtonDecrement f x₀) :=
    (Finset.sum_le_sum fun t _ ↦ (hstep_all t).1).trans hSlam_coarse
  have hA_nn : 0 ≤ A_T := Finset.sum_nonneg fun t _ ↦ div_nonneg (hL_nn t) (by linarith [hη_ge t])
  have hB_nn : 0 ≤ B_T := Finset.sum_nonneg fun t _ ↦ (hstep_all t).2.1.1
  have htel_drop : A_T + (η₀ / (2 * (η₀ + 1))) * B_T ≤ M * newtonDecrement f x₀ +
      (1 + M * newtonDecrement f x₀ / 4) * (M * newtonDecrement f x₀) * Sr_T := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ (hstep_all t).2.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hdiff := Finset.sum_range_sub L_seq T
    rw [Finset.sum_sub_distrib] at hdiff
    have hL0_eq : L_seq 0 = M * newtonDecrement f x₀ := by simp [L_seq]
    change (∑ t ∈ Finset.range T, L_seq (t + 1)) + A_T + (η₀ / (2 * (η₀ + 1))) * B_T ≤
      (∑ t ∈ Finset.range T, L_seq t) + (1 + L_seq 0 / 4) * L_seq 0 * Sr_T at hsum
    rw [hL0_eq] at hsum hdiff; linarith [hL_nn T]
  have hSlam_exp : Slam_T ≤ η₀ * Real.exp (2 * Sr_T) * A_T := by
    dsimp only [Slam_T, A_T]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hη_t_pos : 0 < srkEtaSeq f M x₀ G₀ U η₀ t := by linarith [hη_ge t]
    have hsum_le : ∑ j ∈ Finset.range t, R_seq j ≤ Sr_T := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp ht).le) fun j _ _ ↦ hR_nn j
    have hη_ub : srkEtaSeq f M x₀ G₀ U η₀ t ≤ η₀ * Real.exp (2 * Sr_T) :=
      (srkEtaSeq_le_exp_two_sum hSC hη₀ U t).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith))
    calc L_seq t = srkEtaSeq f M x₀ G₀ U η₀ t * (L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t) := by
          field_simp [hη_t_pos.ne']
      _ ≤ (η₀ * Real.exp (2 * Sr_T)) * (L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t) :=
          mul_le_mul_of_nonneg_right hη_ub (div_nonneg (hL_nn t) hη_t_pos.le)
  have hSr_cs : Sr_T ≤ A_T + √(η₀ * Real.exp (2 * Sr_T) * A_T * B_T) := by
    have hsum_ub : Sr_T ≤ A_T + ∑ t ∈ Finset.range T,
        √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t) := by
      dsimp only [Sr_T, A_T]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ (hstep_all t).2.1.2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
      (fun t ↦ √(L_seq t)) (fun t ↦ √(srkTelescopeB f M η₀ x₀ G₀ U t))
    simp_rw [← Real.sqrt_mul (hL_nn _), Real.sq_sqrt (hL_nn _),
      Real.sq_sqrt (hstep_all _).2.1.1] at hcs
    have hsqrt_cs : ∑ t ∈ Finset.range T, √(L_seq t * srkTelescopeB f M η₀ x₀ G₀ U t) ≤
        √(Slam_T * B_T) :=
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hcs)
    linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hSlam_exp hB_nn)]
  exact ⟨hSr_coarse, hSlam_coarse, hA_nn, hB_nn, htel_drop, hSr_cs, hSlam_exp⟩

private lemma case2_log_reduction {L0 η₀ Sr u : ℝ} (hL0_nn : 0 ≤ L0) (hη₀_pos : 0 < η₀)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1) (hSr_nn : 0 ≤ Sr)
    (hX_le : (1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2) ≤
      1 + ((21 / 5) * Sr + L0 / 2))
    (hcore : (2 + (694 / 1000 * (21 / 5)) * (1 - u)) * (η₀ * Sr) +
        ((694 / 1000 / 2) * (1 - u) + 1 / 2) * (η₀ * L0) + 2 * L0 -
        (693 / 1000) * η₀ * u - 1 ≤ 0) :
    2 * Sr + Real.log 2 * (1 - u) * ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) ≤
      Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
  let E : ℝ := (21 / 5) * Sr + L0 / 2
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hv_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu_le
  have hterm := (mul_le_mul_of_nonneg_left hX_le
    (mul_nonneg (Real.log_nonneg (by norm_num)) hv_nn)).trans_eq (show Real.log 2 * (1 - u) *
      (1 + E) = Real.log 2 * ((1 - u) * (1 + E)) by ring)
  have hln2_split : Real.log 2 * ((1 - u) * (1 + E) - 1) ≤
      (694 / 1000) * ((1 - u) * E) - (693 / 1000) * u := by
    rw [show (1 - u) * (1 + E) - 1 = (1 - u) * E - u by ring, mul_sub]
    exact sub_le_sub
      (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (mul_nonneg hv_nn hE_nn))
      (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hu_nn)
  have hscaled : η₀ * ((694 / 1000) * ((1 - u) * E) - (693 / 1000) * u +
      2 * Sr + L0 / 2 - (1 - 2 * L0) / η₀) ≤ 0 := by
    rw [show η₀ * ((694 / 1000) * ((1 - u) * E) - (693 / 1000) * u + 2 * Sr + L0 / 2 -
        (1 - 2 * L0) / η₀) =
        (2 + (694 / 1000 * (21 / 5)) * (1 - u)) * (η₀ * Sr) +
        ((694 / 1000 / 2) * (1 - u) + 1 / 2) * (η₀ * L0) + 2 * L0 - (693 / 1000) * η₀ * u - 1 by
      dsimp [E]; field_simp [hη₀_pos.ne']; ring]
    exact hcore
  linarith [nonpos_of_mul_nonpos_right hscaled hη₀_pos]

private lemma exponent_sup_case2_interval {L0 η₀ Sr A B S_AB u c_B η_lo η_hi M_rat : ℝ}
    (hL0_nn : 0 ≤ L0) (hη_lo_ge : 6 / 5 ≤ η_lo) (hη₀_lo : η_lo ≤ η₀) (hη₀_hi : η₀ ≤ η_hi)
    (hSr_nn : 0 ≤ Sr) (hL0_le : L0 ≤ (347 / 4000) / η₀)
    (hcB_eq : c_B = η₀ / (2 * (η₀ + 1))) (hu_nn : 0 ≤ u) (hu_le : u ≤ 1)
    (hSAB_pos : 0 < S_AB) (hSAB_le : η₀ * S_AB ≤ 64 / 625)
    (h1mu : A = (1 - u) * S_AB) (hcBB : c_B * B = u * S_AB)
    (hexp_2Sr0 : Real.exp (2 * Sr) ≤ 23 / 16)
    (hX_le : (1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2) ≤
      1 + ((21 / 5) * Sr + L0 / 2))
    (hSr_cs : Sr ≤ A + √(η₀ * Real.exp (2 * Sr) * A * B))
    (hM_nn : 0 ≤ M_rat) (hM_sq : η_hi * (23 / 16) / (η_lo / (2 * (η_lo + 1))) ≤ M_rat ^ 2)
    (hq2_neg : (694 / 1000 * (21 / 5)) * (64 / 625) * (1 + M_rat / 6 - 3 * M_rat / 2) < 0)
    (hΔ : ((64 / 625) * (2 * (1 + M_rat / 6 - 3 * M_rat / 2) +
        (694 / 1000 * (21 / 5)) * (3 * M_rat / 2)) +
        (694 / 1000 / 2) * (347 / 4000) + (693 / 1000) * η_lo) ^ 2 ≤
      4 * ((694 / 1000 * (21 / 5)) * (64 / 625) * (1 + M_rat / 6 - 3 * M_rat / 2)) *
        ((64 / 625) * (3 * M_rat) + (1 / 2) * (347 / 4000) + (347 / 2000) / η_lo -
          (693 / 1000) * η_lo - 1)) :
    2 * Sr + Real.log 2 * (1 - u) * ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) ≤
      Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
  have hη_lo_pos : 0 < η_lo := by linarith
  have hη₀_pos : 0 < η₀ := by linarith
  have hcB_lo : η_lo / (2 * (η_lo + 1)) ≤ c_B := by
    rw [hcB_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hcB_pos : 0 < c_B := lt_of_lt_of_le (by positivity) hcB_lo
  have hL0_mul : η₀ * L0 ≤ 347 / 4000 := (le_div_iff₀' hη₀_pos).mp hL0_le
  let v : ℝ := 1 - u
  have hv_nn : 0 ≤ v := sub_nonneg.mpr hu_le
  have hSr_lin : η₀ * Sr ≤ (64 / 625) * (3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v) := by
    have hK : η₀ * Real.exp (2 * Sr) / c_B ≤ M_rat ^ 2 :=
      (div_le_div₀ (mul_nonneg (by linarith) (by norm_num))
        (mul_le_mul hη₀_hi hexp_2Sr0 (Real.exp_nonneg _) (by linarith))
        (by positivity) hcB_lo).trans hM_sq
    have hamgm : (1 - u) * u ≤ ((3 / 2) * u + (1 / 6) * v) ^ 2 := by
      have hid : (1 - u) * u - ((3 / 2) * u + (1 / 6) * v) ^ 2 =
          -((3 / 2) * u - (1 / 6) * v) ^ 2 := by dsimp [v]; ring
      linarith [sq_nonneg ((3 / 2) * u - (1 / 6) * v)]
    have hAB : η₀ * Real.exp (2 * Sr) * A * B ≤
        (M_rat * ((3 / 2) * u + (1 / 6) * v) * S_AB) ^ 2 := by
      rw [show η₀ * Real.exp (2 * Sr) * A * B = (η₀ * Real.exp (2 * Sr) / c_B) * (A * (c_B * B)) by
          field_simp [hcB_pos.ne'], h1mu, hcBB]
      exact (mul_le_mul_of_nonneg_right hK
        (mul_nonneg (mul_nonneg hv_nn hSAB_pos.le) (mul_nonneg hu_nn hSAB_pos.le))).trans
        (by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm (sq_nonneg M_rat))
            (sq_nonneg S_AB)
          nlinarith [sq_nonneg M_rat, sq_nonneg S_AB])
    have hsqrt_AB := (Real.sqrt_le_sqrt hAB).trans_eq (Real.sqrt_sq (by positivity))
    have hfac_eq : v + M_rat * ((3 / 2) * u + (1 / 6) * v) =
        3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v := by dsimp [v]; ring
    have hSr_SAB : Sr ≤ (3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v) * S_AB := by
      rw [← hfac_eq, h1mu] at *; dsimp [v] at *; linarith
    have hfac_nn : 0 ≤ 3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v := by
      rw [← hfac_eq]; positivity
    exact (mul_le_mul_of_nonneg_left hSr_SAB hη₀_pos.le).trans
      ((by ring_nf : η₀ * ((3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v) * S_AB) =
          (3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v) * (η₀ * S_AB)).symm ▸
        (mul_le_mul_of_nonneg_left hSAB_le hfac_nn).trans_eq (by ring))
  have h2L0_le : 2 * L0 ≤ (347 / 2000) / η_lo :=
    (mul_le_mul_of_nonneg_left
      (hL0_le.trans (div_le_div_of_nonneg_left (by norm_num) hη_lo_pos hη₀_lo))
      zero_le_two).trans_eq (by ring)
  refine case2_log_reduction hL0_nn hη₀_pos hu_nn hu_le hSr_nn hX_le ?_
  have h1 := mul_le_mul_of_nonneg_left hSr_lin (by positivity : 0 ≤ 2 + 694 / 1000 * (21 / 5) * v)
  have h2 := mul_le_mul_of_nonneg_left hL0_mul (by positivity : 0 ≤ 694 / 1000 / 2 * v + 1 / 2)
  have h3 : (693 / 1000) * η_lo * u ≤ (693 / 1000) * η₀ * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη₀_lo (by norm_num)) hu_nn
  have hq := quad_nonpos_of_disc_le hq2_neg hΔ (x := v)
  have hquad_eq : (2 + (694 / 1000 * (21 / 5)) * v) *
        ((64 / 625) * (3 * M_rat / 2 + (1 + M_rat / 6 - 3 * M_rat / 2) * v)) +
      ((694 / 1000 / 2) * v + 1 / 2) * (347 / 4000) + (347 / 2000) / η_lo -
      (693 / 1000) * η_lo * u - 1 =
      (694 / 1000 * (21 / 5)) * (64 / 625) * (1 + M_rat / 6 - 3 * M_rat / 2) * v ^ 2 +
        ((64 / 625) * (2 * (1 + M_rat / 6 - 3 * M_rat / 2) +
          (694 / 1000 * (21 / 5)) * (3 * M_rat / 2)) +
          (694 / 1000 / 2) * (347 / 4000) + (693 / 1000) * η_lo) * v +
        ((64 / 625) * (3 * M_rat) + (1 / 2) * (347 / 4000) + (347 / 2000) / η_lo -
          (693 / 1000) * η_lo - 1) := by dsimp [v]; ring
  dsimp only [v] at h1 h2 hq hquad_eq; linarith

private lemma exponent_sup_case2_large {L0 η₀ Sr A B S_AB u c_B : ℝ}
    (hL0_nn : 0 ≤ L0) (hη₀_ge : 3 ≤ η₀) (hSr_nn : 0 ≤ Sr)
    (hL0_le : L0 ≤ (347 / 4000) / η₀) (hcB_eq : c_B = η₀ / (2 * (η₀ + 1)))
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1) (hSAB_pos : 0 < S_AB) (hSAB_le : η₀ * S_AB ≤ 64 / 625)
    (h1mu : A = (1 - u) * S_AB) (hcBB : c_B * B = u * S_AB)
    (hexp_2Sr0 : Real.exp (2 * Sr) ≤ 23 / 16)
    (hX_le : (1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2) ≤
      1 + ((21 / 5) * Sr + L0 / 2))
    (hSr_cs : Sr ≤ A + √(η₀ * Real.exp (2 * Sr) * A * B)) :
    2 * Sr + Real.log 2 * (1 - u) * ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) ≤
      Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
  have hη₀_pos : 0 < η₀ := by linarith
  have hcB_lo : (3 / 8 : ℝ) ≤ c_B := by
    rw [hcB_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hcB_pos : 0 < c_B := by linarith
  have hL0_mul : η₀ * L0 ≤ 347 / 4000 := (le_div_iff₀' hη₀_pos).mp hL0_le
  let s : ℝ := √(η₀ * u)
  have hs_sq : s ^ 2 = η₀ * u := Real.sq_sqrt (mul_nonneg hη₀_pos.le hu_nn)
  have hSr_quad : η₀ * Sr ≤ (64 / 625) * (1 + (49 / 25) * s) := by
    have hK : η₀ * Real.exp (2 * Sr) / c_B ≤ (49 / 25) ^ 2 * η₀ := by
      rw [div_le_iff₀ hcB_pos]
      nlinarith [mul_le_mul_of_nonneg_left
        (hexp_2Sr0.trans (by norm_num : (23 / 16 : ℝ) ≤ (49 / 25) ^ 2 * (3 / 8))) hη₀_pos.le]
    have hAB : η₀ * Real.exp (2 * Sr) * A * B ≤ ((49 / 25) * s * S_AB) ^ 2 := by
      rw [show η₀ * Real.exp (2 * Sr) * A * B = (η₀ * Real.exp (2 * Sr) / c_B) * (A * (c_B * B)) by
          field_simp [hcB_pos.ne'], h1mu, hcBB]
      have hsub := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu_le) hSAB_pos.le) (mul_nonneg hu_nn hSAB_pos.le))
      have h1u : (1 - u) * u ≤ u := by nlinarith [sq_nonneg u]
      have hsq : ((49 / 25) * s * S_AB) ^ 2 = ((49 / 25) ^ 2 * η₀) * u * S_AB ^ 2 := by
        rw [mul_pow, mul_pow, hs_sq]; ring
      rw [hsq]
      exact hsub.trans (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1u (by positivity))
          (sq_nonneg S_AB)
        nlinarith [sq_nonneg S_AB])
    have hsqrt_AB := (Real.sqrt_le_sqrt hAB).trans_eq (Real.sqrt_sq (by positivity))
    have hSr_SAB : Sr ≤ (1 + (49 / 25) * s) * S_AB := by
      have : A ≤ S_AB := by rw [h1mu]; nlinarith
      linarith
    have h1 := mul_le_mul_of_nonneg_left hSr_SAB hη₀_pos.le
    have h2 := mul_le_mul_of_nonneg_left hSAB_le (by positivity : 0 ≤ 1 + (49 / 25) * s)
    linarith
  have h2L0_le : 2 * L0 ≤ (347 / 2000) / 3 := by
    linarith [hL0_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hη₀_ge)]
  refine case2_log_reduction hL0_nn hη₀_pos hu_nn hu_le hSr_nn hX_le ?_
  have hSr_le_1u : (2 + (694 / 1000 * (21 / 5)) * (1 - u)) * (η₀ * Sr) ≤
      (2 + (694 / 1000 * (21 / 5))) * (η₀ * Sr) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hη₀_pos.le hSr_nn)
  have hL0_le_1u : ((694 / 1000 / 2) * (1 - u) + 1 / 2) * (η₀ * L0) ≤
      (694 / 1000 / 2 + 1 / 2) * (η₀ * L0) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hη₀_pos.le hL0_nn)
  have h1 := mul_le_mul_of_nonneg_left hSr_quad
    (by norm_num : (0 : ℝ) ≤ 2 + 694 / 1000 * (21 / 5))
  have h2 := mul_le_mul_of_nonneg_left hL0_mul
    (by norm_num : (0 : ℝ) ≤ 694 / 1000 * (1 / 2) + 1 / 2)
  have hq := quad_nonpos_of_disc_le (a := -(693 / 1000 : ℝ))
    (b := (2 + (694 / 1000) * (21 / 5)) * (64 / 625) * (49 / 25))
    (c := (2 + (694 / 1000) * (21 / 5)) * (64 / 625) +
      ((694 / 1000) * (1 / 2) + 1 / 2) * (347 / 4000) + (347 / 2000) / 3 - 1)
    (by norm_num) (by norm_num) (x := s)
  rw [mul_assoc (693 / 1000 : ℝ) η₀ u, ← hs_sq]; linarith

private lemma case2_factor_bound {L0 Sr : ℝ} (hSr_nn : 0 ≤ Sr) (hSr_le : Sr ≤ 7 / 40)
    (hL0_nn : 0 ≤ L0) (hL0_le : L0 ≤ 2 / 25) :
    Real.exp (2 * Sr) ≤ 23 / 16 ∧
      (1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2) ≤
        1 + ((21 / 5) * Sr + L0 / 2) := by
  have hb := exp_bound_of_le_one (x := 2 * Sr) (by linarith) (by linarith) (n := 3) (by omega)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hrem : 0 ≤ (2 * Sr) * (1 / 4 - (2 * Sr) / 2 - 2 / 9 * (2 * Sr) ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hexp_lin : Real.exp (2 * Sr) ≤ 1 + (5 / 2) * Sr := by linarith
  have h1 : (1 + (51 / 50) * Sr) * Real.exp (2 * Sr) ≤ 1 + 4 * Sr :=
    (mul_le_mul_of_nonneg_left hexp_lin (by positivity)).trans
      (by nlinarith [mul_nonneg hSr_nn (by linarith : 0 ≤ 24 / 50 - (51 / 20) * Sr)])
  have h2 : (1 + 4 * Sr) * (1 + L0 / 2) ≤ 1 + ((21 / 5) * Sr + L0 / 2) := by
    nlinarith [mul_nonneg hSr_nn (by linarith : 0 ≤ 1 / 5 - 2 * L0)]
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2⟩

/-- Pathwise uniform upper bound on cumulative `srkStepCost` and the associated exponential
prefactor bound for `SR-k` iterates. -/
theorem pathwise_exponent_bounds {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) :
    let L0 := M * newtonDecrement f x₀
    let ϰ := condNumber L μ
    let E_sup := srkExponentSup f k L μ M η₀ x₀
    (1 + L0 / 2) * Real.exp E_sup * ((η₀ - 1) * (d : ℝ) * ϰ + 2 * (d : ℝ) * ϰ * L0) ≤
      2 * (d : ℝ) * ϰ * η₀ ∧
    ∀ (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (T : ℕ),
      ∑ j ∈ Finset.range T, srkStepCost f k L μ M x₀
        (randSRkIter f M x₀ G₀ U j) (randSRkIter f M x₀ G₀ U (j + 1)) ≤ E_sup := by
  intro L0 ϰ E_sup
  let q : ℝ := 1 - (k : ℝ) / (d : ℝ)
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hϰ_ge : 1 ≤ ϰ := (one_le_condNumber hd_pos hL hμ).2
  have hq_pos : 0 < q := by
    dsimp [q]; rw [sub_pos, div_lt_one hd_real_pos]; exact Nat.cast_lt.mpr hk_lt
  have hq_eq : q = ((d - k : ℕ) : ℝ) / (d : ℝ) := by
    dsimp [q]; rw [Nat.cast_sub hk_lt.le]; field_simp [hd_real_pos.ne']
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hη₀_pos : 0 < η₀ := by linarith
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
  have hq_div2_le : q / (2 * (d : ℝ) * ϰ) ≤ 1 / 8 := by
    rw [hq_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub hk_lt.le]
    nlinarith [sq_nonneg ((d : ℝ) - 2),
      le_mul_of_one_le_right (sq_nonneg (d : ℝ)) hϰ_ge]
  have hm_le_ln2 : (2 * (d : ℝ) * ϰ / q) * η₀ * L0 ≤ Real.log 2 := by
    have hinit' : L0 ≤ (Real.log 2 / 2) * (q / (η₀ * (d : ℝ) * ϰ)) := by
      refine hinit.trans_eq ?_; rw [hq_eq]; dsimp [ϰ]
      field_simp [hd_real_pos.ne', hη₀_pos.ne', (by linarith : 0 < condNumber L μ)]
    calc (2 * (d : ℝ) * ϰ / q) * η₀ * L0
        ≤ (2 * (d : ℝ) * ϰ / q) * η₀ * ((Real.log 2 / 2) * (q / (η₀ * (d : ℝ) * ϰ))) :=
          mul_le_mul_of_nonneg_left hinit' (by positivity)
      _ = Real.log 2 := by
          field_simp [hq_pos.ne', hd_real_pos.ne', (by linarith : 0 < ϰ), hη₀_pos.ne']
  have hln2_hi : Real.log 2 ≤ 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hL0_le : L0 ≤ (347 / 4000) / η₀ := by
    rw [show L0 = ((2 * (d : ℝ) * ϰ / q) * η₀ * L0) * (q / (2 * (d : ℝ) * ϰ)) / η₀ by
      field_simp [hq_pos.ne', hd_real_pos.ne', (by linarith : 0 < ϰ), hη₀_pos.ne']]
    exact div_le_div_of_nonneg_right ((mul_le_mul (hm_le_ln2.trans hln2_hi)
      hq_div2_le (by positivity) (by norm_num)).trans_eq (by norm_num)) hη₀_pos.le
  have htel_all := fun U T ↦
    pathwise_telescoping_sums h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi U T
  by_cases hcase : η₀ ≤ 6 / 5
  · have hEsup_eq : E_sup =
        2 * (2 * η₀ * L0) + (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) * (2 * η₀ * L0) := by
      dsimp [E_sup, srkExponentSup]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcase h]
    have hL0_abs : L0 ≤ 347 / 4000 := hL0_le.trans (div_le_self (by norm_num) hη₀)
    have hE_le : E_sup ≤ 9 / 5 := by
      rw [hEsup_eq, show (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) * (2 * η₀ * L0) =
          2 * ((2 * (d : ℝ) * ϰ / q) * η₀ * L0) * (1 + L0 / 2) by ring]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hm_le_ln2.trans hln2_hi) zero_le_two)
        (by linarith : 1 + L0 / 2 ≤ 1 + (347 / 4000) / 2) (by positivity) (by norm_num)
      linarith [show η₀ * L0 ≤ 347 / 4000 from (le_div_iff₀' hη₀_pos).mp hL0_le]
    have hexp_E_le : Real.exp E_sup ≤ 606 / 100 := by
      have hb := exp_bound_of_le_one (x := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
        (n := 5) (by omega)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      have hhalf : Real.exp (9 / 5 : ℝ) = Real.exp (9 / 10) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      exact (Real.exp_le_exp.mpr hE_le).trans
        (hhalf ▸ (by nlinarith [Real.exp_pos (9 / 10 : ℝ)] : Real.exp (9 / 10 : ℝ) ^ 2 ≤ 606 / 100))
    have hprod_le : (1 + L0 / 2) * Real.exp E_sup ≤ 32 / 5 :=
      (mul_le_mul (by linarith : 1 + L0 / 2 ≤ 1 + (347 / 4000) / 2) hexp_E_le
        (Real.exp_nonneg _) (by positivity)).trans (by norm_num)
    refine ⟨?_, fun U T ↦ ?_⟩
    · have hη_fact : (1 + L0 / 2) * Real.exp E_sup * (η₀ - 1 + 2 * L0) ≤ 2 * η₀ := by
        have h1 := mul_le_mul_of_nonneg_right hprod_le (by linarith : 0 ≤ η₀ - 1 + 2 * L0)
        have hrem1 : (η₀ - 1) * (η₀ - 6 / 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h2 : η₀ * ((32 / 5) * (η₀ - 1 + 2 * L0) - 2 * η₀) ≤ 0 := by nlinarith
        nlinarith [hη₀_pos]
      rw [show (1 + L0 / 2) * Real.exp E_sup * ((η₀ - 1) * (d : ℝ) * ϰ + 2 * (d : ℝ) * ϰ * L0) =
          (d : ℝ) * ϰ * ((1 + L0 / 2) * Real.exp E_sup * (η₀ - 1 + 2 * L0)) by ring]
      exact (mul_le_mul_of_nonneg_left hη_fact (by positivity)).trans_eq (by ring)
    · have htel_UT := htel_all U T; dsimp only at htel_UT; simp only [srkStepCost]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)),
        ← Finset.mul_sum (a := (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2)), hEsup_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left htel_UT.1 zero_le_two)
        (mul_le_mul_of_nonneg_left htel_UT.2.1 (by positivity))
  · push Not at hcase
    have hη₀_gt : 6 / 5 ≤ η₀ := hcase.le
    have hEsup_eq : E_sup = Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
      dsimp [E_sup, srkExponentSup]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcase)]
    refine ⟨?_, fun U T ↦ ?_⟩
    · have hexp_1 : 1 + L0 / 2 ≤ Real.exp (L0 / 2) := by linarith [Real.add_one_le_exp (L0 / 2)]
      have hη_exp : η₀ - 1 + 2 * L0 ≤ η₀ * Real.exp (-((1 - 2 * L0) / η₀)) :=
        (show η₀ - 1 + 2 * L0 = η₀ * (1 - (1 - 2 * L0) / η₀) by
            field_simp [hη₀_pos.ne']; ring).symm ▸
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-((1 - 2 * L0) / η₀))])
            hη₀_pos.le
      have hmain : (1 + L0 / 2) * Real.exp E_sup * (η₀ - 1 + 2 * L0) ≤ 2 * η₀ := by
        calc (1 + L0 / 2) * Real.exp E_sup * (η₀ - 1 + 2 * L0)
            ≤ Real.exp (L0 / 2) * Real.exp E_sup *
                (η₀ * Real.exp (-((1 - 2 * L0) / η₀))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hexp_1 (Real.exp_nonneg _)) hη_exp
                (by linarith) (by positivity)
          _ = η₀ * Real.exp (L0 / 2 + E_sup + -((1 - 2 * L0) / η₀)) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ = 2 * η₀ := by
              rw [show L0 / 2 + E_sup + -((1 - 2 * L0) / η₀) = Real.log 2 by rw [hEsup_eq]; ring,
                Real.exp_log (by norm_num)]; ring
      rw [show (1 + L0 / 2) * Real.exp E_sup * ((η₀ - 1) * (d : ℝ) * ϰ + 2 * (d : ℝ) * ϰ * L0) =
          (d : ℝ) * ϰ * ((1 + L0 / 2) * Real.exp E_sup * (η₀ - 1 + 2 * L0)) by ring]
      exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq (by ring)
    · obtain ⟨hSr_c, _, hA_nn, hB_nn, htel_drop, hSr_cs, hSlam_exp⟩ := htel_all U T
      dsimp only at hSr_c hA_nn hB_nn htel_drop hSr_cs hSlam_exp
      let R_seq := fun t ↦ M * localNorm f (randSRkIter f M x₀ G₀ U t)
        (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)
      let L_seq := fun t ↦ M * newtonDecrement f (randSRkIter f M x₀ G₀ U t)
      let A : ℝ := ∑ t ∈ Finset.range T, L_seq t / srkEtaSeq f M x₀ G₀ U η₀ t
      let B : ℝ := ∑ t ∈ Finset.range T, srkTelescopeB f M η₀ x₀ G₀ U t
      let Sr : ℝ := ∑ t ∈ Finset.range T, R_seq t
      let Slam : ℝ := ∑ t ∈ Finset.range T, L_seq t
      have hSr_nn : 0 ≤ Sr :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
      have hSr_le_7_40 : Sr ≤ 7 / 40 := by linarith [(le_div_iff₀' hη₀_pos).mp hL0_le]
      let c_B : ℝ := η₀ / (2 * (η₀ + 1))
      let S_AB : ℝ := A + c_B * B
      have hcB_pos : 0 < c_B := by dsimp [c_B]; positivity
      have hSAB_nn : 0 ≤ S_AB := add_nonneg hA_nn (mul_nonneg hcB_pos.le hB_nn)
      simp only [srkStepCost]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)),
        ← Finset.mul_sum (a := (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2)), hEsup_eq]
      change 2 * Sr + (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) * Slam ≤
        Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀
      rcases hSAB_nn.eq_or_lt with hSAB0 | hSAB_pos
      · have hA0 : A = 0 := by linarith [mul_nonneg hcB_pos.le hB_nn]
        have hB0 : B = 0 := (mul_eq_zero.mp (by linarith : c_B * B = 0)).resolve_left hcB_pos.ne'
        have hSr0 : Sr = 0 := le_antisymm
          (by change Sr ≤ A + √(η₀ * Real.exp (2 * Sr) * A * B) at hSr_cs
              rw [hA0, hB0] at hSr_cs; simpa using hSr_cs) hSr_nn
        have hSlam0 : Slam = 0 := le_antisymm
          (by change Slam ≤ η₀ * Real.exp (2 * Sr) * A at hSlam_exp
              rw [hA0, mul_zero] at hSlam_exp; exact hSlam_exp)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))
        have hL0_2 : 2 * L0 ≤ 2 * (347 / 4000) := by
          linarith [hL0_le.trans (div_le_self (by norm_num) hη₀)]
        have h12 : 0 ≤ (1 - 2 * L0) / η₀ := div_nonneg (by linarith) hη₀_pos.le
        rw [hSr0, hSlam0, mul_zero, mul_zero, add_zero]; linarith [Real.log_two_gt_d9]
      · let u : ℝ := c_B * B / S_AB
        have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hcB_pos.le hB_nn) hSAB_pos.le
        have hu_le : u ≤ 1 := (div_le_one hSAB_pos).mpr (by dsimp [S_AB]; linarith)
        have h1mu : A = (1 - u) * S_AB := by
          have hne : A + c_B * B ≠ 0 := hSAB_pos.ne'; dsimp [u, S_AB]; field_simp [hne]; ring
        have hcBB : c_B * B = u * S_AB := by dsimp [u]; field_simp [hSAB_pos.ne']
        have hL0_12 : L0 ≤ 2 / 25 :=
          (hL0_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hη₀_gt)).trans
            (by norm_num)
        obtain ⟨hexp_2Sr0, hX_le⟩ := case2_factor_bound hSr_nn hSr_le_7_40 hL0_nn hL0_12
        have hSAB_sharp : S_AB ≤ L0 * (1 + (51 / 50) * Sr) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : 1 + L0 / 4 ≤ 51 / 50) hL0_nn) hSr_nn
          dsimp only [S_AB, c_B]; linarith
        have hSAB_le : η₀ * S_AB ≤ 64 / 625 := by
          have h1 : S_AB ≤ (59 / 50) * L0 := hSAB_sharp.trans
            ((mul_le_mul_of_nonneg_left (by linarith : 1 + (51 / 50) * Sr ≤ 59 / 50)
              hL0_nn).trans_eq (by ring))
          linarith [mul_le_mul_of_nonneg_left h1 hη₀_pos.le,
            (le_div_iff₀' hη₀_pos).mp hL0_le]
        have hSlam_sharp : (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) * Slam ≤
            Real.log 2 * (1 - u) * ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) := by
          change Slam ≤ η₀ * Real.exp (2 * Sr) * A at hSlam_exp; rw [h1mu] at hSlam_exp
          have hSlam_ub := hSlam_exp.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSAB_sharp (by linarith))
            (mul_nonneg hη₀_pos.le (Real.exp_nonneg _)))
          calc (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) * Slam
              ≤ (2 * (d : ℝ) * ϰ / q) * (1 + L0 / 2) *
                  (η₀ * Real.exp (2 * Sr) * ((1 - u) * (L0 * (1 + (51 / 50) * Sr)))) :=
                mul_le_mul_of_nonneg_left hSlam_ub (by positivity)
            _ = ((2 * (d : ℝ) * ϰ / q) * η₀ * L0) * (1 - u) *
                  ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) := by ring
            _ ≤ Real.log 2 * (1 - u) *
                  ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le_ln2 (by linarith))
                  (by positivity)
        have hmain : 2 * Sr + Real.log 2 * (1 - u) *
              ((1 + (51 / 50) * Sr) * Real.exp (2 * Sr) * (1 + L0 / 2)) ≤
            Real.log 2 - L0 / 2 + (1 - 2 * L0) / η₀ := by
          by_cases h1 : η₀ ≤ 9 / 5
          · exact exponent_sup_case2_interval hL0_nn le_rfl hη₀_gt h1 hSr_nn hL0_le rfl hu_nn hu_le
              hSAB_pos hSAB_le h1mu hcBB hexp_2Sr0 hX_le hSr_cs (M_rat := 309 / 100)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · by_cases h2 : η₀ ≤ 3
            · exact exponent_sup_case2_interval hL0_nn (by norm_num) (le_of_not_ge h1) h2 hSr_nn
                hL0_le rfl hu_nn hu_le hSAB_pos hSAB_le h1mu hcBB hexp_2Sr0 hX_le hSr_cs
                (M_rat := 367 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · exact exponent_sup_case2_large hL0_nn (le_of_not_ge h2) hSr_nn hL0_le rfl hu_nn hu_le
                hSAB_pos hSAB_le h1mu hcBB hexp_2Sr0 hX_le hSr_cs
        linarith


end Papers.arxiv_2303_16188
