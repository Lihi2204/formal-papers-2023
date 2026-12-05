module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Approx

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Problem 1 Landweber Smoothing Counterexamples and Mittag-Leffler Decay (`arXiv:2309.13617v1`)

Formalizes the `π²`-spectrum smoothing-weight bound (`bounded_piSq_smoothingWeights`), the
counterexamples refuting `lem:smoothing` (`erratum_lem_smoothing_disproof_piSq`,
`erratum_lem_smoothing_disproof_forall_const`, `fracCauchy.tex:441–454`), and the large-argument
Mittag-Leffler decay bound `mittagLefflerOne_neg_le_two_div_Gamma_mul`.

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

section DisproofHelpers

private lemma exp_neg_div_one_sub_le_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp (-x / (1 - x)) ≤ 1 - x := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx1
  have hexp : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    have h := Real.add_one_le_exp (x / (1 - x))
    rw [show x / (1 - x) + 1 = 1 / (1 - x) by field_simp [h1.ne']; ring] at h
    exact h
  rw [neg_div, Real.exp_neg]
  simpa using inv_anti₀ (div_pos zero_lt_one h1) hexp

private lemma log_inv_le_four_rpow {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (1 / δ) ≤ 4 * δ ^ (-1 / 4 : ℝ) := by
  have ht : 0 < (1 / δ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (one_div_pos.mpr hδ0) _
  have hlog : Real.log ((1 / δ) ^ (1 / 4 : ℝ)) ≤ (1 / δ) ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  rw [Real.log_rpow (one_div_pos.mpr hδ0)] at hlog
  have heq : (1 / δ) ^ (1 / 4 : ℝ) = δ ^ (-1 / 4 : ℝ) := by
    rw [one_div, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le]; congr 1; norm_num
  rw [heq] at hlog
  linarith

private lemma lem_smoothing_single_mode_disproof (k : ℕ) {c θ : ℝ}
    (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 7 / 8)
    (hbd : ∃ C, ∀ j : ℕ, |(1 : ℝ) * (((j : ℝ) + 1) ^ 2 * Real.pi ^ 2) ^ (-(1 : ℝ))| ≤ C)
    (hlam_bd : let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
      (lam k)⁻¹ < 1 ∧ (lam k)⁻¹ / (1 - (lam k)⁻¹) ≤ θ / c)
    (iStar : ℝ → ℕ) (hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (iStar δ : ℝ) ≤ c * Real.log (1 / δ))
    (C₁ C₂ : ℝ) :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let A := smoothingOp b lam 1 1 hbd
    let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-√(lam k)) • b k
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖uPlus0 - smoothingIter A uPlus0 (iStar δ)‖ > C₁ * δ ∧
      b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - smoothingIter A uPlus0 (iStar δ)) >
        C₂ * 1⁻¹ * δ * √(Real.log (1 / δ)) := by
  dsimp only
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  set A := smoothingOp b lam 1 1 hbd
  set uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-√(lam k)) • b k
  let c₀ : ℝ := Real.exp (-√(lam k))
  have hc₀ : 0 < c₀ := Real.exp_pos _
  let q : ℝ := 7 / 8 - θ
  have hq : 0 < q := sub_pos.mpr hθ1
  let B := 1 + 2 * max 1 (max C₁ C₂)
  have hB : 0 < B := by positivity
  let δ₀ : ℝ := min 1 ((c₀ / B) ^ (1 / q))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hc₀ hB) _)
  filter_upwards [hi, Ioo_mem_nhdsGT hδ₀] with δ hlog ⟨hδ_pos, hδ_lt⟩
  have hδ1 : δ ≤ 1 := hδ_lt.le.trans (min_le_left _ _)
  have hbase : Real.exp (-(θ / c)) ≤ 1 - 1 * (lam k) ^ (-(1 : ℝ)) := by
    rw [one_mul, Real.rpow_neg (by positivity), Real.rpow_one]
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_div_one_sub_le_one_sub hlam_bd.1)
    rw [neg_div]; exact neg_le_neg hlam_bd.2
  have hpow : δ ^ θ ≤ (1 - 1 * (lam k) ^ (-(1 : ℝ))) ^ (iStar δ) := by
    have h1 : δ ^ θ = Real.exp (-(c * Real.log (1 / δ)) * (θ / c)) := by
      rw [Real.rpow_def_of_pos hδ_pos, one_div, Real.log_inv]; congr 1
      field_simp [hc.ne']
    calc δ ^ θ = Real.exp (-(c * Real.log (1 / δ)) * (θ / c)) := h1
      _ ≤ Real.exp (-(iStar δ : ℝ) * (θ / c)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hθ0.le hc.le))
      _ = (Real.exp (-(θ / c))) ^ (iStar δ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - 1 * (lam k) ^ (-(1 : ℝ))) ^ (iStar δ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have herr_eq : uPlus0 - smoothingIter A uPlus0 (iStar δ) =
      (1 - 1 * (lam k) ^ (-(1 : ℝ))) ^ (iStar δ) • uPlus0 := by
    apply b.repr.injective; ext j
    dsimp only [A]
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_smoothingIter, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, uPlus0, b.repr_self, lp.single_apply, Pi.single_apply]
    by_cases hj : j = k <;> simp [hj]; ring
  have h1sub_nn : 0 ≤ 1 - 1 * (lam k) ^ (-(1 : ℝ)) := by
    rw [one_mul, Real.rpow_neg (by positivity), Real.rpow_one]; linarith [hlam_bd.1]
  have hnorm_ge : c₀ * δ ^ θ ≤ ‖uPlus0 - smoothingIter A uPlus0 (iStar δ)‖ := by
    rw [herr_eq, smul_smul, norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg h1sub_nn _), abs_of_pos hc₀]
    exact (mul_le_mul_of_nonneg_left hpow hc₀.le).trans_eq (mul_comm _ _)
  have hsnorm_ge : c₀ * δ ^ θ ≤
      b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - smoothingIter A uPlus0 (iStar δ)) := by
    rw [herr_eq, smul_smul, b.hilbertScaleNorm_smul, b.hilbertScaleNorm_basis
      (by simp only [eigSqrt_apply]; exact Real.sqrt_nonneg _) 1, eigSqrt_apply, Real.rpow_one]
    have hlamk_ge1 : (1 : ℝ) ≤ √(lam k) := Real.one_le_sqrt.mpr <| by
      dsimp only [lam]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)))
        (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le))
    rw [abs_mul, abs_of_nonneg (pow_nonneg h1sub_nn _), abs_of_pos hc₀]
    calc c₀ * δ ^ θ ≤ c₀ * (1 - 1 * (lam k) ^ (-(1 : ℝ))) ^ (iStar δ) :=
          mul_le_mul_of_nonneg_left hpow hc₀.le
      _ ≤ ((1 - 1 * (lam k) ^ (-(1 : ℝ))) ^ (iStar δ) * c₀) * √(lam k) := by
          rw [mul_comm c₀ _]; exact le_mul_of_one_le_right (by positivity) hlamk_ge1
  have hδ_pow : δ ^ q < c₀ / B := by
    calc δ ^ q < ((c₀ / B) ^ (1 / q)) ^ q :=
          Real.rpow_lt_rpow hδ_pos.le (hδ_lt.trans_le (min_le_right _ _)) hq
      _ = c₀ / B := by rw [← Real.rpow_mul (div_pos hc₀ hB).le, one_div_mul_cancel hq.ne',
          Real.rpow_one]
  have hr1 : C₁ * δ < c₀ * δ ^ θ := by
    have hM : C₁ ≤ B := by
      have h1' := le_max_left C₁ C₂
      have h2' := le_max_right (1 : ℝ) (max C₁ C₂)
      dsimp only [B]; linarith
    have hle := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1
      (by dsimp only [q]; linarith : q ≤ 1 - θ)
    have h1 : C₁ * δ ^ (1 - θ) < c₀ :=
      (mul_le_mul hM hle (Real.rpow_nonneg hδ_pos.le _) hB.le).trans_lt
        ((mul_lt_mul_of_pos_left hδ_pow hB).trans_eq (by field_simp))
    calc C₁ * δ = (C₁ * δ ^ (1 - θ)) * δ ^ θ := by
          rw [mul_assoc, ← Real.rpow_add hδ_pos, sub_add_cancel, Real.rpow_one]
      _ < c₀ * δ ^ θ := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hδ_pos _)
  have hr2 : C₂ * 1⁻¹ * δ * √(Real.log (1 / δ)) < c₀ * δ ^ θ := by
    have hlog_bd : √(Real.log (1 / δ)) ≤ 2 * δ ^ (-1 / 8 : ℝ) := by
      have hrhs : √(4 * δ ^ (-1 / 4 : ℝ)) = 2 * δ ^ (-1 / 8 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le]
        norm_num
      exact hrhs ▸ Real.sqrt_le_sqrt (log_inv_le_four_rpow hδ_pos)
    have hM2 : max 0 C₂ * (2 * δ ^ q) < c₀ := by
      have hle : 2 * max 0 C₂ ≤ B := by
        have h1' : max 0 C₂ ≤ max 1 (max C₁ C₂) :=
          max_le (by positivity) ((le_max_right C₁ C₂).trans (le_max_right _ _))
        dsimp only [B]; linarith
      calc max 0 C₂ * (2 * δ ^ q) = (2 * max 0 C₂) * δ ^ q := by ring
        _ ≤ B * δ ^ q := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hδ_pos.le _)
        _ < B * (c₀ / B) := mul_lt_mul_of_pos_left hδ_pow hB
        _ = c₀ := by field_simp
    have hpow_mul : δ * (2 * δ ^ (-1 / 8 : ℝ)) = (2 * δ ^ q) * δ ^ θ := by
      calc δ * (2 * δ ^ (-1 / 8 : ℝ)) = 2 * (δ ^ (1 : ℝ) * δ ^ (-1 / 8 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (δ ^ q * δ ^ θ) := by
            rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 2; dsimp only [q]; ring
        _ = (2 * δ ^ q) * δ ^ θ := by ring
    calc C₂ * 1⁻¹ * δ * √(Real.log (1 / δ))
        ≤ max 0 C₂ * (δ * (2 * δ ^ (-1 / 8 : ℝ))) := by
          rw [inv_one, mul_one, mul_assoc]
          exact mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left hlog_bd hδ_pos.le)
            (mul_nonneg hδ_pos.le (Real.sqrt_nonneg _)) (le_max_left _ _)
      _ = (max 0 C₂ * (2 * δ ^ q)) * δ ^ θ := by rw [hpow_mul, ← mul_assoc]
      _ < c₀ * δ ^ θ := mul_lt_mul_of_pos_right hM2 (Real.rpow_pos_of_pos hδ_pos _)
  exact ⟨hr1.trans_le hnorm_ge, hr2.trans_le hsnorm_ge⟩

end DisproofHelpers

lemma bounded_piSq_smoothingWeights :
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    ∃ C, ∀ j, |(1 : ℝ) * (lam j) ^ (-(1 : ℝ))| ≤ C :=
  bounded_smoothingWeights (fun n ↦ by positivity) zero_lt_one fun n ↦ by
    rw [Real.rpow_one]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le))

/-- **Counterexample to `lem:smoothing` (`fracCauchy.tex:441–454`) at `λ_n = (n + 1)² π²`:**
on `H = ℓ²(ℕ, ℝ)` with `l = 1, μ = 1, σ̃ = 1, u_{+0} = exp(-π) φ₀` (`M = ‖u_+(1)‖ = 1`) and
noiseless data `u_{+0}^δ = u_{+0}`, for any `i_*(δ) ≤ log(1/δ)` and any `C₁, C₂ > 0`, BOTH
`lem:smoothing` bounds fail for all sufficiently small `δ > 0`. -/
theorem erratum_lem_smoothing_disproof_piSq
    (iStar : ℝ → ℕ) (hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (iStar δ : ℝ) ≤ Real.log (1 / δ))
    (C₁ C₂ : ℝ) :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let hbd := bounded_piSq_smoothingWeights
    let A := smoothingOp b lam 1 1 hbd
    let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖uPlus0 - smoothingIter A uPlus0 (iStar δ)‖ > C₁ * δ ∧
      b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - smoothingIter A uPlus0 (iStar δ)) >
        C₂ * 1⁻¹ * δ * √(Real.log (1 / δ)) := by
  dsimp only
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  let hbd := bounded_piSq_smoothingWeights
  have h0 : (lam 0)⁻¹ < 1 ∧ (lam 0)⁻¹ / (1 - (lam 0)⁻¹) ≤ (1 / 8 : ℝ) / 1 := by
    dsimp only [lam]
    have hx : ((((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)⁻¹ < 1 / 9 := by
      rw [Nat.cast_zero, zero_add, one_pow, one_mul, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith [Real.pi_gt_three])
    refine ⟨by linarith, ?_⟩
    rw [div_one, div_le_iff₀ (by linarith)]; linarith
  have hdis := lem_smoothing_single_mode_disproof 0 zero_lt_one (by norm_num) (by norm_num) hbd h0
    iStar (by simpa using hi) C₁ C₂
  dsimp only at hdis
  have hrt : √((((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) = Real.pi := by
    rw [Nat.cast_zero, zero_add, one_pow, one_mul]; exact Real.sqrt_sq Real.pi_pos.le
  rw [hrt] at hdis
  exact hdis

/-- **Counterexample to `lem:smoothing` for arbitrary rate constant `c > 0`:** for ANY `c > 0`,
picking mode `k = ⌈max 2 (4 c)⌉` shows that `i_*(δ) ≤ c log(M/δ)` violates BOTH `lem:smoothing`
bounds (`≤ C₁ δ` and `≤ C₂ l⁻¹ δ √log(M/δ)`) on noiseless data (`u_{+0}^δ = u_{+0}`). -/
theorem erratum_lem_smoothing_disproof_forall_const (c : ℝ) (hc : 0 < c)
    (iStar : ℝ → ℕ) (hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (iStar δ : ℝ) ≤ c * Real.log (1 / δ))
    (C₁ C₂ : ℝ) :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let hbd := bounded_piSq_smoothingWeights
    let A := smoothingOp b lam 1 1 hbd
    ∃ uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2,
      b.MemHilbertScale (eigSqrt lam) 1 uPlus0 ∧
      ‖Real.exp (√(lam (Nat.ceil (max 2 (4 * c)))) * 1) • uPlus0‖ = 1 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖uPlus0 - smoothingIter A uPlus0 (iStar δ)‖ > C₁ * δ ∧
        b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - smoothingIter A uPlus0 (iStar δ)) >
          C₂ * 1⁻¹ * δ * √(Real.log (1 / δ)) := by
  set k : ℕ := Nat.ceil (max 2 (4 * c))
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  set uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-√(lam k)) • b k
  refine ⟨uPlus0, b.memHilbertScale_smul _ _ _ (b.memHilbertScale_basis _ _ k), ?_, ?_⟩
  · dsimp only [uPlus0, lam]
    rw [smul_smul, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    exact b.orthonormal.1 k
  · have hlamk_ge : max 2 (4 * c) ≤ lam k := by
      have hk1 : max 2 (4 * c) ≤ (k : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
      have hmax_pos : (1 : ℝ) ≤ max 2 (4 * c) := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
      have hk_sq : max 2 (4 * c) ≤ ((k : ℝ) + 1) ^ 2 :=
        calc max 2 (4 * c) ≤ ((k : ℝ) + 1) * 1 := by linarith
          _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((k : ℝ) + 1) ^ 2 := by ring
      dsimp only [lam]
      exact hk_sq.trans (le_mul_of_one_le_right (sq_nonneg _)
        (one_le_pow₀ (by linarith [Real.pi_gt_three])))
    have hk_bd : (lam k)⁻¹ < 1 ∧ (lam k)⁻¹ / (1 - (lam k)⁻¹) ≤ (1 / 2 : ℝ) / c := by
      have hx2 : (lam k)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_left (2 : ℝ) (4 * c)])
      have hxc : (lam k)⁻¹ ≤ 1 / (4 * c) := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right (2 : ℝ) (4 * c)])
      refine ⟨by linarith, ?_⟩
      calc (lam k)⁻¹ / (1 - (lam k)⁻¹) ≤ (1 / (4 * c)) / (1 / 2) :=
            div_le_div₀ (by positivity) hxc (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) / c := by ring
    exact lem_smoothing_single_mode_disproof k hc (by norm_num) (by norm_num) _ hk_bd iStar hi
      C₁ C₂

/-- Large-argument Mittag-Leffler upper bound `E_{α, 1}(-z) ≤ 2 / (Γ(1 - α) * z)` for `α ∈ (0, 1)`
and `z ≥ max 1 (C(α) * Γ(1 - α))`, derived from `Real.mittagLeffler_sub_inv_Gamma` (`β = 1 - α`)
and `Real.exists_abs_mittagLeffler_neg_le_div_one_add`. -/
theorem mittagLefflerOne_neg_le_two_div_Gamma_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ z ≥ max 1 (C * Real.Gamma (1 - α)),
      Real.mittagLefflerOne α (-z) ≤ 2 / (Real.Gamma (1 - α) * z) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 (by linarith) (1 - α)
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hsub := Real.mittagLeffler_sub_inv_Gamma hα0 (1 - α) (-z)
  rw [show α + (1 - α) = 1 by ring, ← Real.mittagLefflerOne_def] at hsub
  have hrem : |Real.mittagLeffler α (1 - α) (-z)| ≤ (Real.Gamma (1 - α))⁻¹ := by
    refine (hC z hz_pos.le).trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hΓ_pos, one_mul]
    have hzC : C * Real.Gamma (1 - α) ≤ z := (le_max_right _ _).trans hz
    linarith
  have hmul : z * Real.mittagLefflerOne α (-z) ≤ 2 * (Real.Gamma (1 - α))⁻¹ := by
    have heq : z * Real.mittagLefflerOne α (-z) =
        (Real.Gamma (1 - α))⁻¹ - Real.mittagLeffler α (1 - α) (-z) := by linarith
    rw [heq]; linarith [neg_abs_le (Real.mittagLeffler α (1 - α) (-z))]
  rw [le_div_iff₀ (mul_pos hΓ_pos hz_pos)]
  calc Real.mittagLefflerOne α (-z) * (Real.Gamma (1 - α) * z)
      = Real.Gamma (1 - α) * (z * Real.mittagLefflerOne α (-z)) := by ring
    _ ≤ Real.Gamma (1 - α) * (2 * (Real.Gamma (1 - α))⁻¹) :=
        mul_le_mul_of_nonneg_left hmul hΓ_pos.le
    _ = 2 := by field_simp [hΓ_pos.ne']

end Papers.arxiv_2309_13617
