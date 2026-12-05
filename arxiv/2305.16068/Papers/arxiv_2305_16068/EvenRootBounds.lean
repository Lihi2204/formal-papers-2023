/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.AsymptoticBounds
public import Papers.arxiv_2305_16068.DegreeOneFormulas
public import Papers.arxiv_2305_16068.EvenBoundaryVanishing

/-!
# Uniform Lower Bounds on OPA Roots for Even Integer Exponents $p > 2$

This module formalizes Theorem `\label{rootsbddevenint}` (`OPAs_ACT_I_FINAL.tex:1002-1289`) of
Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

- `exists_rho_even_opa_one_root_ge`: for any even integer $p = 2m > 2$, there exists $\rho > 0$
  depending only on $p$ such that every linear OPA $q_{1,p}[f](z) = a(z - w)$ of
  $f \in H^p(\mathbb{D})$ with $f(0) \neq 0$ satisfies $|w| \ge \rho$.
- `exists_rho_even_nat_opa_one_root_ge`: natural-parameter formulation for $p = 2m$ ($m \ge 2$).
- `exists_rho_four_opa_one_root_ge`: explicit $p = 4$ case (`OPAs_ACT_I_FINAL.tex:1009-1157`).
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section EvenRootBoundsSection

private lemma complex_norm_sub_one_rpow_two_mul (n : ℕ) (z : ℂ) :
    ((‖z - 1‖ ^ ((2 * n : ℕ) : ℝ) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (r + s) * ((n.choose r * n.choose s : ℕ) : ℂ)) * (z ^ r * star z ^ s) := by
  have hpow : ((‖z - 1‖ ^ ((2 * n : ℕ) : ℝ) : ℝ) : ℂ) = (1 - z) ^ n * (1 - star z) ^ n := by
    rw [Real.rpow_natCast, pow_mul, ← norm_neg (z - 1), neg_sub,
      ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj, ← Complex.star_def,
      star_sub, star_one, mul_pow]
  have hbin : ∀ w : ℂ, (1 - w) ^ n =
      ∑ r ∈ Finset.range (n + 1), ((-1 : ℂ) ^ r * (n.choose r : ℂ)) * w ^ r := fun w ↦ by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  rw [hpow, hbin z, hbin (star z), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_mul, pow_add]; ring

private lemma integrable_boundary_double_term {m : ℕ} (hm : 2 ≤ m) [Fact (1 ≤ (2 * m : ℝ))]
    (f : DiskHardySpace (2 * m : ℝ)) (Q : ℂ[X]) {r s k : ℕ} (hr : r < m) (hs : s < m)
    (hk : k ≤ 2) {g : AddCircle (1 : ℝ) → ℂ} (hg_meas : AEStronglyMeasurable g
      PolydiscHardyCore.unitCircleMeasure)
    (hg_bd : ∀ θ, ‖g θ‖ ≤ ‖(boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k) :
    Integrable (fun θ ↦
      ((Q.eval (circleChar θ) * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) ^ r *
        star (Q.eval (circleChar θ) * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) ^ s) *
        g θ) PolydiscHardyCore.unitCircleMeasure := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ)
  set M_Q : ℝ := ∑ i ∈ Q.support, ‖Q.coeff i‖
  have hMQ_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hp_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hdom : Integrable (fun θ ↦ M_Q ^ (r + s) * (‖v θ‖ ^ (2 * m : ℝ) + 1)) μ :=
    ((integrable_norm_boundaryLp_rpow hp_pos le_rfl f).add (integrable_const 1)).const_mul _
  have hmeas : AEStronglyMeasurable (fun θ ↦
      ((Q.eval (circleChar θ) * v θ) ^ r * star (Q.eval (circleChar θ) * v θ) ^ s) * g θ) μ := by
    have hqv := (Q.continuous.comp continuous_circleChar).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f))
    exact ((hqv.pow r).mul (hqv.star.pow s)).mul hg_meas
  refine hdom.mono' hmeas (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, norm_mul, mul_pow, mul_pow]
  have hQ : ‖Q.eval (circleChar θ)‖ ≤ M_Q :=
    norm_poly_eval_le_sum_coeffs Q (norm_circleChar θ).le
  have hrsk : ((r + s + k : ℕ) : ℝ) ≤ (2 * m : ℝ) := by
    have : r + s + k ≤ 2 * m := by omega
    exact_mod_cast this
  calc ‖Q.eval (circleChar θ)‖ ^ r * ‖v θ‖ ^ r *
        (‖Q.eval (circleChar θ)‖ ^ s * ‖v θ‖ ^ s) * ‖g θ‖
      ≤ ‖Q.eval (circleChar θ)‖ ^ (r + s) * ‖v θ‖ ^ (r + s + k) := by
        have h1 : ‖Q.eval (circleChar θ)‖ ^ r * ‖v θ‖ ^ r *
            (‖Q.eval (circleChar θ)‖ ^ s * ‖v θ‖ ^ s) * ‖g θ‖ =
            ‖Q.eval (circleChar θ)‖ ^ (r + s) * ‖v θ‖ ^ (r + s) * ‖g θ‖ := by
          rw [pow_add, pow_add]; ring
        rw [h1, mul_assoc, pow_add ‖v θ‖ (r + s) k]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg_bd θ) (pow_nonneg (norm_nonneg _) _))
          (pow_nonneg (norm_nonneg _) _)
    _ ≤ M_Q ^ (r + s) * (‖v θ‖ ^ (2 * m : ℝ) + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ _)
          (by rw [← Real.rpow_natCast]
              exact rpow_le_rpow_add_one (norm_nonneg _) (Nat.cast_nonneg _) hrsk)
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg hMQ_nn _)

private lemma integral_norm_double_term_le {m : ℕ} (hm : 2 ≤ m) [Fact (1 ≤ (2 * m : ℝ))]
    {f : DiskHardySpace (2 * m : ℝ)} (hf1 : ‖f‖ = 1) {a w : ℂ} (hw_half : ‖w‖ < 1 / 2)
    (Q : ℂ[X]) (hQ : Q = C a * (X - C w)) {r s k : ℕ} (hr : r < m) (hs : s < m)
    (hk2 : 2 ≤ r + s + k) (hk_le : k ≤ 2) {g : AddCircle (1 : ℝ) → ℂ}
    (hg_meas : AEStronglyMeasurable g PolydiscHardyCore.unitCircleMeasure)
    (hg_bd : ∀ θ, ‖g θ‖ ≤ ‖(boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k) :
    ‖∫ θ, ((Q.eval (circleChar θ) * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) ^ r *
        star (Q.eval (circleChar θ) * (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ) θ) ^ s) *
        g θ ∂PolydiscHardyCore.unitCircleMeasure‖ ≤
      (2 * ‖a‖) ^ (r + s) * opaPhiNorm (2 * m : ℝ) f ^ (2 * (m - 1) + 2 - (r + s + k)) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ)
  have hp2 : (2 : ℝ) < (2 * m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hQ_bd : ∀ θ : AddCircle (1 : ℝ), ‖Q.eval (circleChar θ)‖ ≤ 2 * ‖a‖ := fun θ ↦ by
    rw [hQ]; simp only [eval_mul, eval_sub, eval_C, eval_X, norm_mul]
    have hsub : ‖circleChar θ - w‖ ≤ 2 := by
      calc ‖circleChar θ - w‖ ≤ ‖circleChar θ‖ + ‖w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [norm_circleChar]
        _ ≤ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsub (norm_nonneg a)).trans_eq (mul_comm _ _)
  have hrsk_le : ((r + s + k : ℕ) : ℝ) ≤ (2 * m : ℝ) := by
    have : r + s + k ≤ 2 * m := by omega
    exact_mod_cast this
  have hrsk_pos : (0 : ℝ) < (r + s + k : ℕ) := by exact_mod_cast (show 0 < r + s + k by omega)
  have hint_v : Integrable (fun θ ↦ ‖v θ‖ ^ (r + s + k)) μ := by
    simpa only [Real.rpow_natCast] using integrable_norm_boundaryLp_rpow hrsk_pos hrsk_le f
  have hint_lhs := (integrable_boundary_double_term hm f Q hr hs hk_le hg_meas hg_bd).norm
  calc ‖∫ θ, ((Q.eval (circleChar θ) * v θ) ^ r * star (Q.eval (circleChar θ) * v θ) ^ s) *
          g θ ∂μ‖
      ≤ ∫ θ, ‖((Q.eval (circleChar θ) * v θ) ^ r * star (Q.eval (circleChar θ) * v θ) ^ s) *
          g θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, (2 * ‖a‖) ^ (r + s) * ‖v θ‖ ^ (r + s + k) ∂μ := by
        refine integral_mono hint_lhs (hint_v.const_mul _) fun θ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, norm_mul, mul_pow, mul_pow]
        have h1 : ‖Q.eval (circleChar θ)‖ ^ r * ‖v θ‖ ^ r *
            (‖Q.eval (circleChar θ)‖ ^ s * ‖v θ‖ ^ s) * ‖g θ‖ ≤
            ‖Q.eval (circleChar θ)‖ ^ (r + s) * ‖v θ‖ ^ (r + s + k) := by
          have hl : ‖Q.eval (circleChar θ)‖ ^ r * ‖v θ‖ ^ r *
              (‖Q.eval (circleChar θ)‖ ^ s * ‖v θ‖ ^ s) * ‖g θ‖ =
              ‖Q.eval (circleChar θ)‖ ^ (r + s) * ‖v θ‖ ^ (r + s) * ‖g θ‖ := by
            rw [pow_add, pow_add]; ring
          rw [hl, mul_assoc, pow_add ‖v θ‖ (r + s) k]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hg_bd θ) (pow_nonneg (norm_nonneg _) _))
            (pow_nonneg (norm_nonneg _) _)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hQ_bd θ) _) (pow_nonneg (norm_nonneg _) _))
    _ = (2 * ‖a‖) ^ (r + s) * ∫ θ, ‖v θ‖ ^ (r + s + k) ∂μ := integral_const_mul _ _
    _ ≤ (2 * ‖a‖) ^ (r + s) * opaPhiNorm (2 * m : ℝ) f ^ (2 * (m - 1) + 2 - (r + s + k)) := by
        have hkey := integral_norm_pow_le_phi hp2 hk2 hrsk_le hf1
        have hexp : (2 * m : ℝ) - ((r + s + k : ℕ) : ℝ) =
            ((2 * (m - 1) + 2 - (r + s + k) : ℕ) : ℝ) := by
          have hsub1 : r + s + k ≤ 2 * (m - 1) + 2 := by omega
          have hsub2 : 1 ≤ m := by omega
          rw [Nat.cast_sub hsub1, Nat.cast_add (2 * (m - 1)), Nat.cast_mul, Nat.cast_sub hsub2,
            Nat.cast_ofNat, Nat.cast_one]
          ring
        rw [hexp, Real.rpow_natCast] at hkey
        exact mul_le_mul_of_nonneg_left hkey (by positivity)

private lemma double_sum_split_00 {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℂ) :
    ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, f r s =
      f 0 0 + ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, if r = 0 ∧ s = 0 then 0 else f r s := by
  have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm
  have h00 : f 0 0 = ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      if r = 0 ∧ s = 0 then f r s else 0 := by
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd h0 h),
      Finset.sum_eq_single 0 (fun s _ hs ↦ by simp [hs]) (fun h ↦ absurd h0 h)]
    simp
  rw [h00, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- Core bound for Theorem `\label{rootsbddevenint}`: for `p = 2 * m` (`m ≥ 2`), `‖f‖ = 1`,
`f 0 ≠ 0`, `opa p 1 f = C a * (X - C w)`, and `‖w‖ < 1 / 2`, there exists `C' > 0` depending only
on `m` such that `‖f 0‖ ≤ C' * ‖a‖ ^ (p - 1)`. -/
private lemma exists_const_norm_eval_zero_le_even {m : ℕ} (hm : 2 ≤ m)
    [Fact (1 ≤ (2 * m : ℝ))] :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (f : DiskHardySpace (2 * m : ℝ)) (a w : ℂ),
      ‖f‖ = 1 → f 0 ≠ 0 → opa (2 * m : ℝ) 1 f = C a * (X - C w) → ‖w‖ < 1 / 2 →
        ‖f 0‖ ≤ C' * ‖a‖ ^ ((2 * m : ℝ) - 1) := by
  set n : ℕ := m - 1
  have hm_eq : n + 1 = m := by omega
  have hp2 : (2 : ℝ) < (2 * m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp1 : (1 : ℝ) < (2 * m : ℝ) := by linarith
  have hp2_nat : (2 * m : ℝ) - 2 = ((2 * n : ℕ) : ℝ) := by
    dsimp [n]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
  have hp1_nat : (2 * m : ℝ) - 1 = ((2 * n + 1 : ℕ) : ℝ) := by
    dsimp [n]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
  set Γ : ℝ := ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
    ((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)
  have hΓ_pos : 0 < Γ := by
    have h00 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hterm : (0 : ℝ) < ((n.choose 0 * n.choose 0 : ℕ) : ℝ) * (2 : ℝ) ^ (0 + 0) := by norm_num
    refine lt_of_lt_of_le hterm ?_
    calc ((n.choose 0 * n.choose 0 : ℕ) : ℝ) * (2 : ℝ) ^ (0 + 0)
        ≤ ∑ s ∈ Finset.range m, ((n.choose 0 * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (0 + s) :=
          Finset.single_le_sum
            (f := fun s ↦ ((n.choose 0 * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (0 + s))
            (fun _ _ ↦ by positivity) h00
      _ ≤ Γ := Finset.single_le_sum
            (f := fun r ↦ ∑ s ∈ Finset.range m,
              ((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) h00
  set K₀ : ℝ := 6 * Γ / (m : ℝ)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  set C₀ : ℝ := max 1 (∑ _i : Fin (2 * n), K₀)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
  set C' : ℝ := 3 * Γ * C₀ ^ (2 * n)
  refine ⟨C', by positivity, fun f a w hf1 hf0 hQ hw_half ↦ ?_⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set Q : ℂ[X] := opa (2 * m : ℝ) 1 f
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp (2 * m : ℝ) f : AddCircle (1 : ℝ) → ℂ)
  set q : AddCircle (1 : ℝ) → ℂ := fun θ ↦ Q.eval (circleChar θ) * v θ
  set y : ℝ := opaPhiNorm (2 * m : ℝ) f
  have hy_nn : 0 ≤ y := opaPhiNorm_nonneg f
  have ha_ne : a ≠ 0 := leading_ne_zero_of_opa_one_eq hp1 hf0 hQ
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hw1 : ‖w‖ ≤ 1 := by linarith
  let γ : ℕ → ℕ → ℂ := fun r s ↦ (-1 : ℂ) ^ (r + s) * ((n.choose r * n.choose s : ℕ) : ℂ)
  have hγ_norm : ∀ r s, ‖γ r s‖ = ((n.choose r * n.choose s : ℕ) : ℝ) := fun r s ↦ by
    dsimp only [γ]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  let tA : ℕ → ℕ → ℂ := fun r s ↦ ∫ θ, (q θ ^ r * star (q θ) ^ s) * star (v θ) ∂μ
  let tB : ℕ → ℕ → ℂ := fun r s ↦ ∫ θ, (q θ ^ r * star (q θ) ^ s) * star (circleChar θ * v θ) ∂μ
  let tC : ℕ → ℕ → ℂ := fun r s ↦
    ∫ θ, (q θ ^ r * star (q θ) ^ s) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) ∂μ
  let tD : ℕ → ℕ → ℂ := fun r s ↦
    ∫ θ, (q θ ^ r * star (q θ) ^ s) * (star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) ∂μ
  have hu_ae : (boundaryLp (2 * m : ℝ)
      (polyMulHardy (2 * m : ℝ) f Q - DiskHardySpace.monomial (2 * m : ℝ) 0) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] fun θ ↦ q θ - 1 := by
    filter_upwards [Lp.coeFn_sub (boundaryLp (2 * m : ℝ) (polyMulHardy (2 * m : ℝ) f Q))
        (boundaryLp (2 * m : ℝ) (DiskHardySpace.monomial (2 * m : ℝ) 0)),
      boundaryLp_polyMulHardy_ae_eq f Q, boundaryLp_monomial_zero_ae_eq (p := (2 * m : ℝ))]
      with θ hsub hQθ h1θ
    rw [map_sub, hsub, Pi.sub_apply, hQθ, h1θ]
  have hpow_ae : (fun θ ↦ ((‖(boundaryLp (2 * m : ℝ)
        (polyMulHardy (2 * m : ℝ) f Q - DiskHardySpace.monomial (2 * m : ℝ) 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((2 * m : ℝ) - 2) : ℝ) : ℂ)) =ᵐ[μ]
      fun θ ↦ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * (q θ ^ r * star (q θ) ^ s) := by
    filter_upwards [hu_ae] with θ hθ
    rw [hθ, hp2_nat, complex_norm_sub_one_rpow_two_mul n (q θ), hm_eq]
  have hv_meas := Lp.aestronglyMeasurable (boundaryLp (2 * m : ℝ) f)
  have hv_norm_sq : ∀ θ, ‖(((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))‖ ≤ ‖v θ‖ ^ 2 := fun θ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hv_char_norm_sq : ∀ θ, ‖star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))‖ ≤
      ‖v θ‖ ^ 2 := fun θ ↦ by
    rw [norm_mul, norm_star, norm_circleChar, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hintA : ∀ r ∈ Finset.range m, ∀ s ∈ Finset.range m,
      Integrable (fun θ ↦ γ r s * ((q θ ^ r * star (q θ) ^ s) * star (v θ))) μ := fun r hr s hs ↦
    (integrable_boundary_double_term hm f Q (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
      (by norm_num : 1 ≤ 2) (g := fun θ ↦ star (v θ)) hv_meas.star
      (fun θ ↦ by rw [norm_star, pow_one])).const_mul _
  have hintB : ∀ r ∈ Finset.range m, ∀ s ∈ Finset.range m,
      Integrable (fun θ ↦ γ r s * ((q θ ^ r * star (q θ) ^ s) * star (circleChar θ * v θ))) μ :=
    fun r hr s hs ↦
    (integrable_boundary_double_term hm f Q (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
      (by norm_num : 1 ≤ 2) (g := fun θ ↦ star (circleChar θ * v θ))
      (continuous_circleChar.aestronglyMeasurable.mul hv_meas).star
      (fun θ ↦ by rw [norm_star, norm_mul, norm_circleChar, one_mul, pow_one])).const_mul _
  have hintC : ∀ r ∈ Finset.range m, ∀ s ∈ Finset.range m,
      Integrable (fun θ ↦ γ r s * ((q θ ^ r * star (q θ) ^ s) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))))
        μ := fun r hr s hs ↦
    (integrable_boundary_double_term hm f Q (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
      le_rfl (g := fun θ ↦ (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2))
      hv_norm_sq).const_mul _
  have hintD : ∀ r ∈ Finset.range m, ∀ s ∈ Finset.range m,
      Integrable (fun θ ↦ γ r s * ((q θ ^ r * star (q θ) ^ s) *
        (star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))))) μ := fun r hr s hs ↦
    (integrable_boundary_double_term hm f Q (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
      le_rfl (g := fun θ ↦ star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      (continuous_circleChar.star.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2)))
      hv_char_norm_sq).const_mul _
  have hA_eq : opaOneIntA (2 * m : ℝ) f Q =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tA r s := by
    rw [opaOneIntA_def, show ∫ θ, ((‖(boundaryLp (2 * m : ℝ) (polyMulHardy (2 * m : ℝ) f Q -
          DiskHardySpace.monomial (2 * m : ℝ) 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^
          ((2 * m : ℝ) - 2) : ℝ) : ℂ) * star (v θ) ∂μ =
        ∫ θ, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          γ r s * ((q θ ^ r * star (q θ) ^ s) * star (v θ)) ∂μ from by
      refine integral_congr_ae ?_
      filter_upwards [hpow_ae] with θ hθ
      rw [hθ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun s hs ↦ hintA r hr s hs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun s hs ↦ hintA r hr s hs]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hB_eq : opaOneIntB (2 * m : ℝ) f Q =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tB r s := by
    rw [opaOneIntB_def, show ∫ θ, ((‖(boundaryLp (2 * m : ℝ) (polyMulHardy (2 * m : ℝ) f Q -
          DiskHardySpace.monomial (2 * m : ℝ) 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^
          ((2 * m : ℝ) - 2) : ℝ) : ℂ) * star (circleChar θ * v θ) ∂μ =
        ∫ θ, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          γ r s * ((q θ ^ r * star (q θ) ^ s) * star (circleChar θ * v θ)) ∂μ from by
      refine integral_congr_ae ?_
      filter_upwards [hpow_ae] with θ hθ
      rw [hθ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun s hs ↦ hintB r hr s hs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun s hs ↦ hintB r hr s hs]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hC_eq : opaOneIntC (2 * m : ℝ) f Q =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tC r s := by
    rw [opaOneIntC_def, show ∫ θ, ((‖(boundaryLp (2 * m : ℝ) (polyMulHardy (2 * m : ℝ) f Q -
          DiskHardySpace.monomial (2 * m : ℝ) 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^
          ((2 * m : ℝ) - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) ∂μ =
        ∫ θ, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          γ r s * ((q θ ^ r * star (q θ) ^ s) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) ∂μ from by
      refine integral_congr_ae ?_
      filter_upwards [hpow_ae] with θ hθ
      rw [hθ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun s hs ↦ hintC r hr s hs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun s hs ↦ hintC r hr s hs]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hD_eq : opaOneIntD (2 * m : ℝ) f Q =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tD r s := by
    rw [opaOneIntD_def, show ∫ θ, ((‖(boundaryLp (2 * m : ℝ) (polyMulHardy (2 * m : ℝ) f Q -
          DiskHardySpace.monomial (2 * m : ℝ) 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^
          ((2 * m : ℝ) - 2) : ℝ) : ℂ) * star (circleChar θ) *
          (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) ∂μ =
        ∫ θ, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          γ r s * ((q θ ^ r * star (q θ) ^ s) *
            (star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))) ∂μ from by
      refine integral_congr_ae ?_
      filter_upwards [hpow_ae] with θ hθ
      rw [hθ, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun s hs ↦ hintD r hr s hs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun s hs ↦ hintD r hr s hs]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hnorm_tA : ∀ {r s : ℕ}, r < m → s < m → 1 ≤ r + s →
      ‖tA r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n + 1 - (r + s)) := fun {r s} hr hs hrs ↦ by
    have hbd := integral_norm_double_term_le hm hf1 hw_half Q hQ hr hs (by omega)
      (by norm_num : 1 ≤ 2) (g := fun θ ↦ star (v θ)) hv_meas.star
      (fun θ ↦ by rw [norm_star, pow_one])
    rw [show 2 * (m - 1) + 2 - (r + s + 1) = 2 * n + 1 - (r + s) by omega] at hbd
    exact hbd
  have hnorm_tB : ∀ {r s : ℕ}, r < m → s < m → 2 ≤ r + s →
      ‖tB r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n + 1 - (r + s)) := fun {r s} hr hs hrs ↦ by
    have hbd := integral_norm_double_term_le hm hf1 hw_half Q hQ hr hs (by omega)
      (by norm_num : 1 ≤ 2) (g := fun θ ↦ star (circleChar θ * v θ))
      (continuous_circleChar.aestronglyMeasurable.mul hv_meas).star
      (fun θ ↦ by rw [norm_star, norm_mul, norm_circleChar, one_mul, pow_one])
    rw [show 2 * (m - 1) + 2 - (r + s + 1) = 2 * n + 1 - (r + s) by omega] at hbd
    exact hbd
  have hnorm_tC : ∀ {r s : ℕ}, r < m → s < m →
      ‖tC r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s)) := fun {r s} hr hs ↦ by
    have hbd := integral_norm_double_term_le hm hf1 hw_half Q hQ hr hs (by omega) le_rfl
      (g := fun θ ↦ (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2)) hv_norm_sq
    rw [show 2 * (m - 1) + 2 - (r + s + 2) = 2 * n - (r + s) by omega] at hbd
    exact hbd
  have hnorm_tD : ∀ {r s : ℕ}, r < m → s < m →
      ‖tD r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s)) := fun {r s} hr hs ↦ by
    have hbd := integral_norm_double_term_le hm hf1 hw_half Q hQ hr hs (by omega) le_rfl
      (g := fun θ ↦ star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      (continuous_circleChar.star.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2)))
      hv_char_norm_sq
    rw [show 2 * (m - 1) + 2 - (r + s + 2) = 2 * n - (r + s) by omega] at hbd
    exact hbd
  have htA00 : γ 0 0 * tA 0 0 = star (f 0) := by
    have hγ00 : γ 0 0 = 1 := by simp [γ]
    rw [hγ00, one_mul]
    dsimp only [tA]; simp only [pow_zero, mul_one, one_mul]
    have hconj : ∫ θ, star (v θ) ∂μ = star (∫ θ, v θ ∂μ) := by
      simpa [Complex.conjCLE_apply] using
        ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
          ((Lp.memLp (boundaryLp (2 * m : ℝ) f)).integrable (ENNReal.one_le_ofReal.mpr Fact.out))
    rw [hconj, integral_boundaryLp_zero_eq_eval_zero f]
  have htC00 : γ 0 0 * tC 0 0 = ((y ^ (2 * n) : ℝ) : ℂ) := by
    have hγ00 : γ 0 0 = 1 := by simp [γ]
    rw [hγ00, one_mul]
    dsimp only [tC]; simp only [pow_zero, mul_one, one_mul]
    rw [integral_complex_ofReal]; congr 1
    have hsq := opaPhiNorm_rpow_sub_two_eq_integral_sq hp2 f
    rw [hp2_nat, Real.rpow_natCast] at hsq
    exact hsq.symm
  have htD00_norm : ‖γ 0 0 * tD 0 0‖ ≤ y ^ (2 * n) := by
    have hγ00 : γ 0 0 = 1 := by simp [γ]
    rw [hγ00, one_mul]
    simpa only [add_zero, pow_zero, one_mul, Nat.sub_zero] using
      hnorm_tD (by omega : 0 < m) (by omega : 0 < m)
  have htB0s : ∀ {s : ℕ}, s < m → tB 0 s = 0 := fun {s} hs ↦ by
    dsimp only [tB]
    have h1 : (fun θ ↦ (q θ ^ 0 * star (q θ) ^ s) * star (circleChar θ * v θ)) =
        fun θ ↦ star (circleChar θ * v θ) * star (Q.eval (circleChar θ) * v θ) ^ s :=
      funext fun θ ↦ by simp only [pow_zero, one_mul, mul_comm, q]
    rw [h1]
    exact integral_star_circleChar_mul_pow_eq_zero hm f Q (by omega)
  have htB10 : γ 1 0 * tB 1 0 = -((n : ℕ) : ℂ) * a * ((y ^ (2 * n) : ℝ) : ℂ) +
      ((n : ℕ) : ℂ) * a * w * (γ 0 0 * tD 0 0) := by
    have hγ10 : γ 1 0 = -((n : ℕ) : ℂ) := by simp [γ]
    have hγ00 : γ 0 0 = 1 := by simp [γ]
    rw [hγ10, hγ00, one_mul]
    have htB10_eq : tB 1 0 = a * tC 0 0 - a * w * tD 0 0 := by
      dsimp only [tB, tC, tD]
      have hint_c0 := integrable_boundary_double_term hm f Q (by omega : 0 < m) (by omega : 0 < m)
        le_rfl (g := fun θ ↦ (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2))
        hv_norm_sq
      have hint_d0 := integrable_boundary_double_term hm f Q (by omega : 0 < m) (by omega : 0 < m)
        le_rfl (g := fun θ ↦ star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
        (continuous_circleChar.star.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2)))
        hv_char_norm_sq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint_c0.const_mul a) (hint_d0.const_mul (a * w))]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp only [pow_zero, pow_one, mul_one, one_mul, q, show Q = C a * (X - C w) from hQ,
        eval_mul, eval_sub, eval_C, eval_X, star_mul]
      have hz_mul : circleChar θ * star (circleChar θ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleChar]
        norm_num
      have hv_mul : v θ * star (v θ) = ((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc a * (circleChar θ - w) * v θ * (star (v θ) * star (circleChar θ))
          = a * (circleChar θ * star (circleChar θ) - w * star (circleChar θ)) *
              (v θ * star (v θ)) := by ring
        _ = a * (1 - w * star (circleChar θ)) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) := by
            rw [hz_mul, hv_mul]
        _ = a * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) -
              a * w * (star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) := by ring
    rw [htB10_eq, show tC 0 0 = ((y ^ (2 * n) : ℝ) : ℂ) from by
      simpa only [hγ00, one_mul] using htC00]
    ring
  have hsys := opaOneInt_system hp1 f hQ (integrable_opaOneInt_of_two_le hp2.le f Q)
  set S : ℝ := ∑ i : Fin (2 * n), ‖a‖ ^ (2 * n - i.1) * y ^ i.1
  have hS_ge : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 * n → ‖a‖ ^ k * y ^ (2 * n - k) ≤ S := fun {k} hk1 hk2 ↦ by
    have hidx : 2 * n - k < 2 * n := by omega
    have hterm : ‖a‖ ^ k * y ^ (2 * n - k) =
        ‖a‖ ^ (2 * n - (⟨2 * n - k, hidx⟩ : Fin (2 * n)).1) *
          y ^ (⟨2 * n - k, hidx⟩ : Fin (2 * n)).1 := by
      simp [Nat.sub_sub_self hk2]
    rw [hterm]
    exact Finset.single_le_sum (f := fun i : Fin (2 * n) ↦ ‖a‖ ^ (2 * n - i.1) * y ^ i.1)
      (fun i _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hy_nn _))
      (Finset.mem_univ (⟨2 * n - k, hidx⟩ : Fin (2 * n)))
  let remC : ℂ := ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
    if r = 0 ∧ s = 0 then 0 else γ r s * tC r s
  let remD : ℂ := ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
    if r = 0 ∧ s = 0 then 0 else γ r s * tD r s
  let remB : ℂ := ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
    if r = 0 ∨ (r = 1 ∧ s = 0) then 0 else γ r s * tB r s
  have hC_split : opaOneIntC (2 * m : ℝ) f Q = ((y ^ (2 * n) : ℝ) : ℂ) + remC := by
    rw [hC_eq, double_sum_split_00 (by omega : 0 < m), htC00]
  have hD_split : opaOneIntD (2 * m : ℝ) f Q = γ 0 0 * tD 0 0 + remD := by
    rw [hD_eq, double_sum_split_00 (by omega : 0 < m)]
  have hB_split : opaOneIntB (2 * m : ℝ) f Q = γ 1 0 * tB 1 0 + remB := by
    rw [hB_eq]
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have h1 : (1 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hadd : γ 1 0 * tB 1 0 + remB =
        ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          ((if r = 1 ∧ s = 0 then γ r s * tB r s else 0) +
            (if r = 0 ∨ (r = 1 ∧ s = 0) then 0 else γ r s * tB r s)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single 1 (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd h1 h),
        Finset.sum_eq_single 0 (fun s _ hs ↦ by simp [hs]) (fun h ↦ absurd h0 h)]
      simp
    rw [hadd]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp [htB0s (Finset.mem_range.mp hs)]
    · by_cases h10 : r = 1 ∧ s = 0
      · simp [h10]
      · simp [hr0, h10]
  have hremCD_bd : ∀ (t : ℕ → ℕ → ℂ),
      (∀ {r s}, r < m → s < m → ‖t r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s))) →
      ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        if r = 0 ∧ s = 0 then 0 else γ r s * t r s‖ ≤ Γ * S := fun t ht ↦ by
    calc ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          if r = 0 ∧ s = 0 then 0 else γ r s * t r s‖
        ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ‖if r = 0 ∧ s = 0 then (0 : ℂ) else γ r s * t r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) * S := by
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦ ?_
          split_ifs with h00
          · rw [norm_zero]; exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hy_nn _))
          · have hr' := Finset.mem_range.mp hr
            have hs' := Finset.mem_range.mp hs
            have hrs1 : 1 ≤ r + s := by omega
            have hrs2 : r + s ≤ 2 * n := by omega
            rw [norm_mul, hγ_norm]
            calc ((n.choose r * n.choose s : ℕ) : ℝ) * ‖t r s‖
                ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                    ((2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s))) :=
                  mul_le_mul_of_nonneg_left (ht hr' hs') (by positivity)
              _ = (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                    (‖a‖ ^ (r + s) * y ^ (2 * n - (r + s))) := by rw [mul_pow]; ring
              _ ≤ (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) * S :=
                  mul_le_mul_of_nonneg_left (hS_ge hrs1 hrs2) (by positivity)
      _ = Γ * S := by
          dsimp only [Γ]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hremC_bd : ‖remC‖ ≤ Γ * S := hremCD_bd tC hnorm_tC
  have hremD_bd : ‖remD‖ ≤ Γ * S := hremCD_bd tD hnorm_tD
  have hremB_bd : ‖remB‖ ≤ ‖a‖ * (Γ * S) := by
    calc ‖remB‖
        ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ‖if r = 0 ∨ (r = 1 ∧ s = 0) then (0 : ℂ) else γ r s * tB r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ‖a‖ * ((((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) * S) := by
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦ ?_
          split_ifs with hskip
          · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hy_nn _)))
          · have hr' := Finset.mem_range.mp hr
            have hs' := Finset.mem_range.mp hs
            have hrs2 : 2 ≤ r + s := by omega
            have hrs_sub1 : 1 ≤ r + s - 1 := by omega
            have hrs_sub2 : r + s - 1 ≤ 2 * n := by omega
            have hexp1 : 2 * n + 1 - (r + s) = 2 * n - (r + s - 1) := by omega
            rw [norm_mul, hγ_norm]
            calc ((n.choose r * n.choose s : ℕ) : ℝ) * ‖tB r s‖
                ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                    ((2 * ‖a‖) ^ (r + s) * y ^ (2 * n + 1 - (r + s))) :=
                  mul_le_mul_of_nonneg_left (hnorm_tB hr' hs' hrs2) (by positivity)
              _ = ‖a‖ * ((((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                    (‖a‖ ^ (r + s - 1) * y ^ (2 * n - (r + s - 1)))) := by
                  rw [mul_pow, hexp1,
                    show ‖a‖ ^ (r + s) = ‖a‖ * ‖a‖ ^ (r + s - 1) from by
                      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r + s)]]
                  ring
              _ ≤ ‖a‖ * ((((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) * S) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hS_ge hrs_sub1 hrs_sub2) (by positivity))
                    (norm_nonneg a)
      _ = ‖a‖ * (Γ * S) := by
          simp_rw [← Finset.mul_sum]; dsimp only [Γ]; rw [Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have heq2 : (m : ℂ) * a * ((y ^ (2 * n) : ℝ) : ℂ) =
      (m : ℂ) * a * w * (γ 0 0 * tD 0 0) + a * w * remD - a * remC + remB := by
    have h2 := hsys.2
    rw [hC_split, hD_split, hB_split, htB10] at h2
    have hm_cast : (m : ℂ) = ((n : ℕ) : ℂ) + 1 := by exact_mod_cast hm_eq.symm
    rw [hm_cast]
    linear_combination h2
  have hnorm_eq2 : (m : ℝ) * ‖a‖ * y ^ (2 * n) ≤
      (m : ℝ) * ‖a‖ * ‖w‖ * y ^ (2 * n) + 3 * ‖a‖ * (Γ * S) := by
    have hlhs : ‖(m : ℂ) * a * ((y ^ (2 * n) : ℝ) : ℂ)‖ = (m : ℝ) * ‖a‖ * y ^ (2 * n) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hy_nn _)]
    have h1 : ‖(m : ℂ) * a * w * (γ 0 0 * tD 0 0)‖ ≤ (m : ℝ) * ‖a‖ * ‖w‖ * y ^ (2 * n) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left htD00_norm (by positivity)
    have h2 : ‖a * w * remD‖ ≤ ‖a‖ * (Γ * S) := by
      rw [norm_mul, norm_mul]
      calc ‖a‖ * ‖w‖ * ‖remD‖ ≤ ‖a‖ * 1 * (Γ * S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw1 (norm_nonneg a)) hremD_bd (norm_nonneg _)
              (by positivity)
        _ = ‖a‖ * (Γ * S) := by ring
    have h3 : ‖a * remC‖ ≤ ‖a‖ * (Γ * S) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hremC_bd (norm_nonneg a)
    have htri1 := norm_add_le ((m : ℂ) * a * w * (γ 0 0 * tD 0 0) + a * w * remD - a * remC) remB
    have htri2 := norm_sub_le ((m : ℂ) * a * w * (γ 0 0 * tD 0 0) + a * w * remD) (a * remC)
    have htri3 := norm_add_le ((m : ℂ) * a * w * (γ 0 0 * tD 0 0)) (a * w * remD)
    rw [← heq2, hlhs] at htri1
    linarith
  have hy_poly : y ^ (2 * n) ≤ ∑ i : Fin (2 * n), K₀ * ‖a‖ ^ (2 * n - i.1) * y ^ i.1 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hhalf : ((m : ℝ) / 2) * ‖a‖ * y ^ (2 * n) ≤ (m : ℝ) * (1 - ‖w‖) * ‖a‖ * y ^ (2 * n) := by
      have : (m : ℝ) / 2 ≤ (m : ℝ) * (1 - ‖w‖) := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg a))
        (pow_nonneg hy_nn _)
    have hcancel : ((m : ℝ) / 2) * y ^ (2 * n) ≤ 3 * Γ * S :=
      le_of_mul_le_mul_right (by nlinarith) ha_pos
    have hdiv : y ^ (2 * n) ≤ K₀ * S := by
      dsimp only [K₀]; rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; linarith
    refine hdiv.trans_eq ?_
    dsimp only [S]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hy_le : y ≤ C₀ * ‖a‖ :=
    poly_ineq_le_const_mul (by omega : 1 ≤ 2 * n) (fun _ ↦ hK₀_nn) (norm_nonneg a) hy_nn hy_poly
  let remA : ℂ := ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
    if r = 0 ∧ s = 0 then 0 else γ r s * tA r s
  have hA_split : opaOneIntA (2 * m : ℝ) f Q = star (f 0) + remA := by
    rw [hA_eq, double_sum_split_00 (by omega : 0 < m), htA00]
  have hpow_C₀ : ∀ k : ℕ, k ≤ 2 * n → C₀ ^ k ≤ C₀ ^ (2 * n) := fun k hk ↦
    pow_le_pow_right₀ hC₀_ge1 hk
  have hsum_CD_bd : ∀ (t : ℕ → ℕ → ℂ),
      (∀ {r s}, r < m → s < m → ‖t r s‖ ≤ (2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s))) →
      ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * t r s‖ ≤
        Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n) := fun t ht ↦ by
    calc ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * t r s‖
        ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, ‖γ r s * t r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
              (C₀ ^ (2 * n) * ‖a‖ ^ (2 * n)) := by
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦ ?_
          have hr' := Finset.mem_range.mp hr
          have hs' := Finset.mem_range.mp hs
          have hrs_le : r + s ≤ 2 * n := by omega
          rw [norm_mul, hγ_norm]
          calc ((n.choose r * n.choose s : ℕ) : ℝ) * ‖t r s‖
              ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                  ((2 * ‖a‖) ^ (r + s) * y ^ (2 * n - (r + s))) :=
                mul_le_mul_of_nonneg_left (ht hr' hs') (by positivity)
            _ ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                  ((2 * ‖a‖) ^ (r + s) * (C₀ * ‖a‖) ^ (2 * n - (r + s))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_nn hy_le _) (by positivity))
                  (by positivity)
            _ = (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                  (C₀ ^ (2 * n - (r + s)) * ‖a‖ ^ (2 * n)) := by
                rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hrs_le]; ring
            _ ≤ (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                  (C₀ ^ (2 * n) * ‖a‖ ^ (2 * n)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hpow_C₀ _ (Nat.sub_le _ _)) (by positivity))
                  (by positivity)
      _ = Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n) := by
          dsimp only [Γ]; rw [mul_assoc, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hnorm_C_bd : ‖a * w * opaOneIntC (2 * m : ℝ) f Q‖ ≤
      Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by
    rw [norm_mul, norm_mul, hC_eq]
    calc ‖a‖ * ‖w‖ * ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tC r s‖
        ≤ ‖a‖ * 1 * (Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw1 (norm_nonneg a))
            (hsum_CD_bd tC hnorm_tC) (norm_nonneg _) (by positivity)
      _ = Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by rw [pow_succ]; ring
  have hnorm_D_bd : ‖a * star (opaOneIntD (2 * m : ℝ) f Q)‖ ≤
      Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by
    rw [norm_mul, norm_star, hD_eq]
    calc ‖a‖ * ‖∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, γ r s * tD r s‖
        ≤ ‖a‖ * (Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left (hsum_CD_bd tD hnorm_tD) (norm_nonneg a)
      _ = Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by rw [pow_succ]; ring
  have hremA_bd : ‖remA‖ ≤ Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by
    calc ‖remA‖
        ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ‖if r = 0 ∧ s = 0 then (0 : ℂ) else γ r s * tA r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
              (C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1)) := by
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦ ?_
          split_ifs with h00
          · rw [norm_zero]; positivity
          · have hr' := Finset.mem_range.mp hr
            have hs' := Finset.mem_range.mp hs
            have hrs1 : 1 ≤ r + s := by omega
            have hrs_le : r + s ≤ 2 * n + 1 := by omega
            have hsub_le : 2 * n + 1 - (r + s) ≤ 2 * n := by omega
            rw [norm_mul, hγ_norm]
            calc ((n.choose r * n.choose s : ℕ) : ℝ) * ‖tA r s‖
                ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                    ((2 * ‖a‖) ^ (r + s) * y ^ (2 * n + 1 - (r + s))) :=
                  mul_le_mul_of_nonneg_left (hnorm_tA hr' hs' hrs1) (by positivity)
              _ ≤ ((n.choose r * n.choose s : ℕ) : ℝ) *
                    ((2 * ‖a‖) ^ (r + s) * (C₀ * ‖a‖) ^ (2 * n + 1 - (r + s))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_nn hy_le _) (by positivity))
                    (by positivity)
              _ = (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                    (C₀ ^ (2 * n + 1 - (r + s)) * ‖a‖ ^ (2 * n + 1)) := by
                  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hrs_le]; ring
              _ ≤ (((n.choose r * n.choose s : ℕ) : ℝ) * (2 : ℝ) ^ (r + s)) *
                    (C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hpow_C₀ _ hsub_le) (by positivity))
                    (by positivity)
      _ = Γ * C₀ ^ (2 * n) * ‖a‖ ^ (2 * n + 1) := by
          dsimp only [Γ]; rw [mul_assoc, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have heq1 : star (f 0) =
      a * star (opaOneIntD (2 * m : ℝ) f Q) - a * w * opaOneIntC (2 * m : ℝ) f Q - remA := by
    have h1 := hsys.1
    rw [hA_split] at h1
    linear_combination -h1
  rw [hp1_nat, Real.rpow_natCast]
  have htri1 := norm_sub_le
    (a * star (opaOneIntD (2 * m : ℝ) f Q) - a * w * opaOneIntC (2 * m : ℝ) f Q) remA
  have htri2 := norm_sub_le
    (a * star (opaOneIntD (2 * m : ℝ) f Q)) (a * w * opaOneIntC (2 * m : ℝ) f Q)
  rw [← heq1, norm_star] at htri1
  dsimp only [C']; linarith

/-- **Theorem (`\label{rootsbddevenint}`, `OPAs_ACT_I_FINAL.tex:1002-1289`)**: for any even
integer $p > 2$, there exists $\rho > 0$ depending only on $p$ such that every linear OPA
$q_{1,p}[f](z) = a(z - w)$ of $f \in H^p(\mathbb{D})$ with $f(0) \neq 0$ satisfies $|w| \ge \rho$.
-/
theorem exists_rho_even_opa_one_root_ge {p : ℝ} [Fact (1 ≤ p)]
    (hp : ∃ m : ℕ, 2 ≤ m ∧ p = (2 * m : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace p) (a w : ℂ),
      f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ρ ≤ ‖w‖ := by
  obtain ⟨m, hm, rfl⟩ := hp
  have hp2 : 2 < (2 * m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp1 : 1 < (2 * m : ℝ) := by linarith
  obtain ⟨C', hC'_pos, hC'⟩ := exists_const_norm_eval_zero_le_even hm
  obtain ⟨δ₂, hδ₂_pos, C₁, hC₁_pos, _, _, hred⟩ :=
    exists_delta_root_mul_eval_zero_bounds (p := (2 * m : ℝ)) hp1 hp2.ne'
  refine ⟨min (min (1 / 2) δ₂) (C₁ / C'), by positivity, fun f a w hf0 hQ ↦ ?_⟩
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  set c : ℂ := ((‖f‖ : ℂ))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hfnorm_pos.ne')
  set f₁ : DiskHardySpace (2 * m : ℝ) := c • f
  have hf₁_norm : ‖f₁‖ = 1 := by
    dsimp only [f₁, c]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfnorm_pos.le,
      inv_mul_cancel₀ hfnorm_pos.ne']
  have hf₁_0 : f₁ 0 ≠ 0 := by
    dsimp only [f₁]; rw [DiskHardySpace.smul_apply]; exact mul_ne_zero hc_ne hf0
  set a₁ : ℂ := (‖f‖ : ℂ) * a
  have hQ₁ : opa (2 * m : ℝ) 1 f₁ = C a₁ * (X - C w) := by
    dsimp only [f₁, a₁]
    rw [opa_smul hp1 1 hc_ne f, hQ, show c⁻¹ = (‖f‖ : ℂ) from inv_inv _,
      ← C_mul', ← mul_assoc, ← C_mul]
  have ha₁_ne : a₁ ≠ 0 := leading_ne_zero_of_opa_one_eq hp1 hf₁_0 hQ₁
  have ha₁_rpow_pos : 0 < ‖a₁‖ ^ ((2 * m : ℝ) - 1) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr ha₁_ne) _
  by_contra hw_lt
  push Not at hw_lt
  have hw_half : ‖w‖ < 1 / 2 := hw_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hw_δ₂ : ‖w‖ < δ₂ := hw_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw_ratio : ‖w‖ < C₁ / C' := hw_lt.trans_le (min_le_right _ _)
  have hf₁_bd : ‖f₁ 0‖ ≤ C' * ‖a₁‖ ^ ((2 * m : ℝ) - 1) := hC' f₁ a₁ w hf₁_norm hf₁_0 hQ₁ hw_half
  have hred_lb : C₁ * ‖a₁‖ ^ ((2 * m : ℝ) - 1) ≤ ‖w * f₁ 0‖ :=
    ((hred f₁ a₁ w hf₁_norm hf₁_0 hQ₁ hw_δ₂).2 hp2).1
  have hcomb : C₁ * ‖a₁‖ ^ ((2 * m : ℝ) - 1) ≤ (‖w‖ * C') * ‖a₁‖ ^ ((2 * m : ℝ) - 1) := by
    calc C₁ * ‖a₁‖ ^ ((2 * m : ℝ) - 1)
        ≤ ‖w * f₁ 0‖ := hred_lb
      _ = ‖w‖ * ‖f₁ 0‖ := norm_mul w (f₁ 0)
      _ ≤ ‖w‖ * (C' * ‖a₁‖ ^ ((2 * m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hf₁_bd (norm_nonneg w)
      _ = (‖w‖ * C') * ‖a₁‖ ^ ((2 * m : ℝ) - 1) := by ring
  have hC₁_le : C₁ ≤ ‖w‖ * C' := le_of_mul_le_mul_right hcomb ha₁_rpow_pos
  have hge : C₁ / C' ≤ ‖w‖ := (div_le_iff₀ hC'_pos).mpr hC₁_le
  linarith

/-- Natural-parameter form of Theorem `\label{rootsbddevenint}` for $p = 2 m$ ($m \ge 2$). -/
theorem exists_rho_even_nat_opa_one_root_ge {m : ℕ} (hm : 2 ≤ m) [Fact (1 ≤ (2 * m : ℝ))] :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace (2 * m : ℝ)) (a w : ℂ),
      f 0 ≠ 0 → opa (2 * m : ℝ) 1 f = C a * (X - C w) → ρ ≤ ‖w‖ :=
  exists_rho_even_opa_one_root_ge ⟨m, hm, rfl⟩

local instance instFactOneLeFour_eb : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩

/-- Explicit $p = 4$ case of Theorem `\label{rootsbddevenint}`
(`OPAs_ACT_I_FINAL.tex:1009-1157`). -/
theorem exists_rho_four_opa_one_root_ge :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace 4) (a w : ℂ),
      f 0 ≠ 0 → opa 4 1 f = C a * (X - C w) → ρ ≤ ‖w‖ :=
  exists_rho_even_opa_one_root_ge ⟨2, le_rfl, by norm_num⟩

end EvenRootBoundsSection

end Papers.arxiv_2305_16068
