module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_04186.EquidistributionLambda
public import Papers.arxiv_2309_04186.SmoothedApproximation

/-!
# Short-Interval and Long-Interval Asymptotics for $\Psi_\Gamma^\star(x; p^n, r)$

Formalizes the short-interval and dyadic long-interval asymptotics for the $p$-removed hyperbolic
geodesic sum $\Psi_\Gamma^\star(x; p^n, r)$ uniformly in odd primes $p \ge 3$, $n \ge 1$, and
residue classes $r \pmod{p^n}$:

1. **Nonnegativity of $L^p(1, \delta)$**: proves $0 \le \Re L^p(1, \delta)$ for every prime $p$ and
   positive nonsquare discriminant $\delta \equiv 0, 1 \pmod 4$, enabling direct linearization of
   $\sqrt{t^2 - 4} = t + O(t^{-1})$ without cancellation loss.
2. **Short-interval asymptotic**: approximates $\Psi_\Gamma^\star(x + u; p^n, r) -
   \Psi_\Gamma^\star(x; p^n, r)$ via the smoothed Zagier sum $\Lambda_V^p(t^2 - 4)$ with
   $V = u x^{-1/2 + \theta}$, swaps the finite $t$-sum and $q$-series, applies the uniform
   weighted equidistribution bound `two_mul_sum_weighted_zagierCoeff_Ioc`, and
   evaluates the Möbius main term via `Papers.arxiv_2309_04186.abs_tsum_moebius_exp_sub_one_le`.
3. **Long-interval asymptotic**: deduces $\Psi_\Gamma^\star(x; p^n, r) = x / p^n +
   O_\varepsilon(x^{3/4 + \theta/2 + \varepsilon})$ for all $x \ge 1$ by dyadic induction.

## Main declarations

- `Papers.arxiv_2309_04186.zagierLSeriesRemoved_one_re_nonneg`
- `Papers.arxiv_2309_04186.psiGammaStar_sub_asymptotic`
- `Papers.arxiv_2309_04186.psiGammaStar_asymptotic`

## Source correspondence

- arXiv:2309.04186v1:
  - Proposition 2.2, Eq. (2.5) (lines 248–308):
    `Papers.arxiv_2309_04186.psiGammaStar_sub_asymptotic`.
  - Corollary 2.3, Eq. (2.6) (lines 310–324):
    `Papers.arxiv_2309_04186.psiGammaStar_asymptotic`.
-/

public section

namespace Papers.arxiv_2309_04186

open ArithmeticFunction Finset TauCeti.Multiquadratic
open scoped Moebius

/-! ### Section 1: Nonnegativity of `(zagierLSeriesRemoved p 1 δ).re` -/

private lemma LFunction_fundamentalDiscriminantChar_one_re_nonneg {D : ℤ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) :
    0 ≤ (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
      ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1).re := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hDpos : 0 < D := by omega
  have hDns : ¬ IsSquare D := fun ⟨r, hr⟩ ↦
    hD.not_isSquare_rat hD1.ne' ⟨(r : ℚ), by exact_mod_cast hr⟩
  have hcnf := TauCeti.QuadraticOrder.narrowClassNumber_mul_log_fundamentalPellUnit_eq
    (d := D) (D := D) (f := 1) hDpos hDns hD (by decide) (by ring)
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one] at hcnf
  have hre := congrArg Complex.re hcnf
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hDpos)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.re_ofReal_mul] at hre
  have hlog_pos : 0 < Real.log (TauCeti.QuadraticOrder.fundamentalPellUnit D) :=
    Real.log_pos (TauCeti.QuadraticOrder.one_lt_fundamentalPellUnit hDpos hDns)
  have hrhs_nn : 0 ≤ Real.sqrt (D : ℝ) * (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
      ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1).re := by
    rw [← hre]; exact mul_nonneg (Nat.cast_nonneg _) hlog_pos.le
  exact nonneg_of_mul_nonneg_right hrhs_nn hsqrt_pos

private lemma zagierLSeries_one_re_nonneg {δ : ℤ} (hpos : 0 < δ)
    (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    0 ≤ (zagierLSeries 1 δ).re := by
  set D := fundDiscr δ
  set l := conductor δ
  have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  have hl := one_le_conductor hpos hmod hnsq
  have hδ := fundDiscr_mul_conductor_sq hpos hmod hnsq
  rw [zagierLSeries_one_eq_sum hD1 hD hl hδ, Complex.re_sum]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  have hprod_real :
      (∏ q ∈ (l / u).primeFactors,
          (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) /
            (q : ℂ))) =
        ((∏ q ∈ (l / u).primeFactors,
          (1 - (fundamentalDiscriminantChar D hD q : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun q _ ↦ by simp [MulChar.ringHomComp_apply]
  have hu_inv : (u : ℂ)⁻¹ = (((u : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hprod_real, hu_inv, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg u))
    (mul_nonneg (LFunction_fundamentalDiscriminantChar_one_re_nonneg hD1 hD)
      (Finset.prod_nonneg fun q hq ↦ ?_))
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  have hχ_le : (fundamentalDiscriminantChar D hD q : ℝ) ≤ 1 := by
    rcases fundamentalDiscriminantChar_isQuadratic hD q with h | h | h <;> rw [h] <;> norm_num
  have hdiv_lt : (fundamentalDiscriminantChar D hD q : ℝ) / (q : ℝ) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- For every prime `p` and positive nonsquare discriminant `δ ≡ 0, 1 (mod 4)`, the real part
of `zagierLSeriesRemoved p 1 δ` is nonnegative. -/
theorem zagierLSeriesRemoved_one_re_nonneg {p : ℕ} (hp : p.Prime) {δ : ℤ}
    (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    0 ≤ (zagierLSeriesRemoved p 1 δ).re := by
  set D := fundDiscr δ
  set l := conductor δ
  have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  have hl := one_le_conductor hpos hmod hnsq
  have hδ := fundDiscr_mul_conductor_sq hpos hmod hnsq
  have hrel := zagierLSeries_one_eq_mul_zagierLSeriesRemoved hp hD1 hD hl hδ
  let c : ℝ :=
    (∑ j ∈ Finset.range (l.factorization p), ((p : ℝ) ^ j)⁻¹) +
      ((p : ℝ) ^ (l.factorization p))⁻¹ *
        (1 - (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ))⁻¹
  have hc_cast :
      (c : ℂ) =
        (∑ j ∈ Finset.range (l.factorization p), ((p : ℂ) ^ j)⁻¹) +
          ((p : ℂ) ^ (l.factorization p))⁻¹ *
            (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) /
              (p : ℂ))⁻¹ := by
    dsimp only [c]; push_cast; simp [MulChar.ringHomComp_apply]
  have hc_pos : 0 < c := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (l.factorization p), ((p : ℝ) ^ j)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpow_pos : 0 < ((p : ℝ) ^ (l.factorization p))⁻¹ := by
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos; positivity
    have hfac_pos : 0 < 1 - (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hχ_le : (fundamentalDiscriminantChar D hD p : ℝ) ≤ 1 := by
        rcases fundamentalDiscriminantChar_isQuadratic hD p with h | h | h <;> rw [h] <;> norm_num
      have hdiv_lt : (fundamentalDiscriminantChar D hD p : ℝ) / (p : ℝ) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    dsimp only [c]
    linarith [mul_pos hpow_pos (inv_pos.mpr hfac_pos)]
  rw [← hc_cast] at hrel
  have hre := congrArg Complex.re hrel
  rw [Complex.re_ofReal_mul] at hre
  have hL_nn := zagierLSeries_one_re_nonneg hpos hmod hnsq
  rw [hre] at hL_nn
  exact nonneg_of_mul_nonneg_right hL_nn hc_pos

/-! ### Section 2: Elementary Exponential Tail and Short-Interval Bounds -/

private lemma sum_Icc_rpow_neg_half_le (K : ℕ) :
    ∑ q ∈ Finset.Icc 1 K, (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (K : ℝ) ^ (1 / 2 : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext q; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) - (k : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.rpow_neg hk1_pos.le,
        ← Real.sqrt_eq_rpow]
      have hmul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k) = 1 := by
        calc _ = (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt k) ^ 2 := by ring
          _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
            rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]
          _ = 1 := by push_cast; ring
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        linarith [Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by
          exact_mod_cast Nat.le_succ k)]
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k := by positivity
      calc (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
          = 2 * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
            have hsq := (Real.sqrt_pos.mpr hk1_pos).ne'; field_simp
        _ ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k)⁻¹ := by gcongr
        _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
            congr 1; exact inv_eq_of_mul_eq_one_right (by linarith)
    linarith

private lemma summable_rpow_neg_add_mul_exp {V δ : ℝ} (hV : 1 ≤ V) (hδ1 : δ ≤ 1 / 4) :
    Summable (fun q : ℕ ↦
      if 1 ≤ q then (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) * Real.exp (-(q : ℝ) / V) else 0) := by
  have hV_pos : 0 < V := by linarith
  have hr_lt : Real.exp (-1 / V) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hV_pos)
  refine Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity) (fun q ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
  split_ifs with hq
  · have hpow : (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq) (by linarith)
    rw [show Real.exp (-(q : ℝ) / V) = (Real.exp (-1 / V)) ^ q by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le q) hpow
  · positivity

private lemma tsum_rpow_neg_add_mul_exp_le {V δ : ℝ} (hV : 1 ≤ V) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) :
    ∑' q : ℕ, (if 1 ≤ q then (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) * Real.exp (-(q : ℝ) / V) else 0) ≤
      4 * V ^ ((1 / 2 : ℝ) + δ) := by
  have hV_pos : 0 < V := by linarith
  set f : ℕ → ℝ := fun q ↦
    if 1 ≤ q then (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) * Real.exp (-(q : ℝ) / V) else 0
  have hsum : Summable f := summable_rpow_neg_add_mul_exp hV hδ1
  set K : ℕ := ⌊V⌋₊
  rw [← hsum.sum_add_tsum_nat_add (K + 1)]
  have hhead : ∑ q ∈ Finset.range (K + 1), f q ≤ 2 * V ^ ((1 / 2 : ℝ) + δ) := by
    have hr : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext q; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
    have hterm : ∀ q ∈ Finset.Icc 1 K, f q ≤ V ^ δ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hq_le_V : (q : ℝ) ≤ V :=
        (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hV_pos.le)
      dsimp only [f]; rw [ite_eq_left hq1]
      have hexp : Real.exp (-(q : ℝ) / V) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hV_pos.le)
      have hq_δ : (q : ℝ) ^ δ ≤ V ^ δ := Real.rpow_le_rpow hq_pos.le hq_le_V hδ0
      calc (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) * Real.exp (-(q : ℝ) / V)
          ≤ (q : ℝ) ^ (-(1 / 2 : ℝ) + δ) * 1 := by gcongr
        _ = (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ δ := by rw [mul_one, Real.rpow_add hq_pos]
        _ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * V ^ δ := by gcongr
        _ = V ^ δ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
    have hK_le : (K : ℝ) ^ (1 / 2 : ℝ) ≤ V ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg K) (Nat.floor_le hV_pos.le) (by norm_num)
    calc ∑ q ∈ Finset.Icc 1 K, f q
        ≤ ∑ q ∈ Finset.Icc 1 K, V ^ δ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hterm
      _ = V ^ δ * ∑ q ∈ Finset.Icc 1 K, (q : ℝ) ^ (-(1 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ V ^ δ * (2 * (K : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_half_le K) (by positivity)
      _ ≤ V ^ δ * (2 * V ^ (1 / 2 : ℝ)) := by gcongr
      _ = 2 * V ^ ((1 / 2 : ℝ) + δ) := by
          rw [show V ^ δ * (2 * V ^ (1 / 2 : ℝ)) = 2 * (V ^ (1 / 2 : ℝ) * V ^ δ) by ring,
            ← Real.rpow_add hV_pos]
  have htail : ∑' k : ℕ, f (k + (K + 1)) ≤ 2 * V ^ ((1 / 2 : ℝ) + δ) := by
    have hr_nn : 0 ≤ Real.exp (-1 / V) := (Real.exp_pos _).le
    have hr_lt : Real.exp (-1 / V) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hV_pos)
    have hgeom : Summable (fun k : ℕ ↦ V ^ (-(1 / 2 : ℝ) + δ) * (Real.exp (-1 / V)) ^ k) :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    have hterm : ∀ k : ℕ, f (k + (K + 1)) ≤ V ^ (-(1 / 2 : ℝ) + δ) * (Real.exp (-1 / V)) ^ k := by
      intro k
      have hV_le : V ≤ ((k + (K + 1) : ℕ) : ℝ) := by
        have h1 : V < (K : ℝ) + 1 := Nat.lt_floor_add_one V
        have h2 : (K : ℝ) + 1 ≤ ((k + (K + 1) : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      dsimp only [f]; rw [ite_eq_left (by omega : 1 ≤ k + (K + 1))]
      rw [show Real.exp (-((k + (K + 1) : ℕ) : ℝ) / V) = (Real.exp (-1 / V)) ^ (k + (K + 1)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hV_pos hV_le (by linarith))
        (pow_le_pow_of_le_one hr_nn hr_lt.le (by omega)) (pow_nonneg hr_nn _) (by positivity)
    have hinv_le : (1 - Real.exp (-1 / V))⁻¹ ≤ 2 * V := by
      have hexp_inv : Real.exp (-1 / V) ≤ (1 + 1 / V)⁻¹ := by
        rw [show (-1 / V : ℝ) = -(1 / V) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / V)])
      have hden : (V + 1)⁻¹ ≤ 1 - Real.exp (-1 / V) := by
        have h1 : 1 - (1 + 1 / V)⁻¹ = (V + 1)⁻¹ := by field_simp [hV_pos.ne']; ring
        linarith
      calc (1 - Real.exp (-1 / V))⁻¹ ≤ ((V + 1)⁻¹)⁻¹ := inv_anti₀ (by positivity) hden
        _ = V + 1 := inv_inv _
        _ ≤ 2 * V := by linarith
    calc ∑' k : ℕ, f (k + (K + 1))
        ≤ ∑' k : ℕ, V ^ (-(1 / 2 : ℝ) + δ) * (Real.exp (-1 / V)) ^ k :=
          (hsum.comp_injective (add_left_injective (K + 1))).tsum_le_tsum hterm hgeom
      _ = V ^ (-(1 / 2 : ℝ) + δ) * (1 - Real.exp (-1 / V))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
      _ ≤ V ^ (-(1 / 2 : ℝ) + δ) * (2 * V) := by gcongr
      _ = 2 * V ^ ((1 / 2 : ℝ) + δ) := by
          nth_rw 2 [← Real.rpow_one V]
          rw [show V ^ (-(1 / 2 : ℝ) + δ) * (2 * V ^ (1 : ℝ)) =
            2 * (V ^ (-(1 / 2 : ℝ) + δ) * V ^ (1 : ℝ)) by ring, ← Real.rpow_add hV_pos]
          ring_nf
  linarith

private lemma one_le_smoothedScale {θ : ℝ} (hθ0 : 0 ≤ θ) {x u : ℝ} (hx : 1 ≤ x)
    (hu_lo : Real.sqrt x ≤ u) : 1 ≤ u * x ^ (-(1 / 2 : ℝ) + θ) := by
  have hx_pos : 0 < x := by linarith
  have hsq_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  calc (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow hx hθ0
    _ = x ^ ((1 / 2 : ℝ) + (-(1 / 2 : ℝ) + θ)) := by ring_nf
    _ = x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) + θ) := Real.rpow_add hx_pos _ _
    _ ≤ u * x ^ (-(1 / 2 : ℝ) + θ) := by gcongr; rw [← hsq_eq]; exact hu_lo

private lemma short_interval_bounds {x u : ℝ} (hx : 1 ≤ x) (hu_lo : Real.sqrt x ≤ u)
    (hu_hi : u ≤ x) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
    2 ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ ≤ ⌊X'⌋₊ ∧
      (∀ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊,
        3 ≤ t ∧ x < (t : ℝ) ^ 2 ∧ (((t : ℤ) ^ 2 - 4 : ℤ) : ℝ) ≤ 9 * x ∧
          |(Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ))| ≤ (4 / x) * (t : ℝ)) ∧
      2 * ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ) ≤ 8 * u := by
  intro X X'
  have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsx0 : 0 < Real.sqrt x := by linarith
  have hsxu1 : 1 ≤ Real.sqrt (x + u) := Real.one_le_sqrt.mpr (by linarith)
  have hsxu0 : 0 < Real.sqrt (x + u) := by linarith
  have h2X : (2 : ℝ) ≤ X := by
    have hmul : 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x + 1 := by
      nlinarith [sq_nonneg (Real.sqrt x - 1)]
    have hdiv := div_le_div_of_nonneg_right hmul hsx0.le
    rw [mul_div_cancel_right₀ _ hsx0.ne', add_div, mul_div_cancel_right₀ _ hsx0.ne'] at hdiv
    exact hdiv
  have hXX' : X ≤ X' := by
    have hdiff : X' - X =
        (Real.sqrt (x + u) - Real.sqrt x) * (1 - 1 / (Real.sqrt (x + u) * Real.sqrt x)) := by
      dsimp only [X, X']; field_simp [hsx0.ne', hsxu0.ne']; ring
    have hsq_le : Real.sqrt x ≤ Real.sqrt (x + u) := Real.sqrt_le_sqrt (by linarith)
    have hprod1 : 1 ≤ Real.sqrt (x + u) * Real.sqrt x := by nlinarith
    have hfac_nn : 0 ≤ 1 - 1 / (Real.sqrt (x + u) * Real.sqrt x) :=
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr hprod1)
    have hmul_nn := mul_nonneg (sub_nonneg.mpr hsq_le) hfac_nn
    rw [← hdiff] at hmul_nn
    linarith
  have hAB : ⌊X⌋₊ ≤ ⌊X'⌋₊ := Nat.floor_mono hXX'
  have hX'_le : X' ≤ 3 * Real.sqrt x := by
    have hsxu_le : Real.sqrt (x + u) ≤ 2 * Real.sqrt x := by
      have hsq : (Real.sqrt (x + u)) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [sq_nonneg (Real.sqrt (x + u) - 2 * Real.sqrt x)]
    have hinv_le : 1 / Real.sqrt (x + u) ≤ Real.sqrt x :=
      (div_le_one_of_le₀ hsxu1 hsxu0.le).trans hsx1
    dsimp only [X']; linarith
  have hX_sq : X ^ 2 = x + 2 + 1 / x := by
    calc (Real.sqrt x + 1 / Real.sqrt x) ^ 2
        = (Real.sqrt x) ^ 2 + 2 + 1 / (Real.sqrt x) ^ 2 := by field_simp [hsx0.ne']; ring
      _ = x + 2 + 1 / x := by rw [Real.sq_sqrt (by linarith)]
  have hX'_nn : 0 ≤ X' := by dsimp only [X']; positivity
  have ht_prop : ∀ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊,
      3 ≤ t ∧ x < (t : ℝ) ^ 2 ∧ (((t : ℤ) ^ 2 - 4 : ℤ) : ℝ) ≤ 9 * x ∧
        |(Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ))| ≤ (4 / x) * (t : ℝ) := by
    intro t ht
    have ht_lo : ⌊X⌋₊ < t := (Finset.mem_Ioc.mp ht).1
    have ht_hi : t ≤ ⌊X'⌋₊ := (Finset.mem_Ioc.mp ht).2
    have hA2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast h2X)
    have ht3 : 3 ≤ t := by omega
    have hXt : X < (t : ℝ) := by
      have hlt := Nat.lt_floor_add_one X
      have h1 : (⌊X⌋₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht_lo
      linarith
    have hx_lt_t2 : x < (t : ℝ) ^ 2 := by
      have hX2_lt : X ^ 2 < (t : ℝ) ^ 2 := by nlinarith
      have h1x : 0 < 1 / x := by positivity
      linarith [hX_sq]
    have ht_le_X' : (t : ℝ) ≤ X' :=
      (Nat.cast_le.mpr ht_hi).trans (Nat.floor_le hX'_nn)
    have ht2_le : (((t : ℤ) ^ 2 - 4 : ℤ) : ℝ) ≤ 9 * x := by
      have h9x : (3 * Real.sqrt x) ^ 2 = 9 * x := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      have ht_le_3 : (t : ℝ) ≤ 3 * Real.sqrt x := ht_le_X'.trans hX'_le
      have ht_sq : (t : ℝ) ^ 2 ≤ (3 * Real.sqrt x) ^ 2 := by nlinarith
      push_cast; linarith
    have habs_le : |(Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ))| ≤ (4 / x) * (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hsub_nn : 0 ≤ (t : ℝ) ^ 2 - 4 := by
        have ht3R : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
        nlinarith
      have hsqrt_le : Real.sqrt ((t : ℝ) ^ 2 - 4) ≤ (t : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨ht_pos.le, by linarith⟩
      have hdiff_mul : ((t : ℝ) - Real.sqrt ((t : ℝ) ^ 2 - 4)) *
          ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 - 4)) = 4 := by
        calc _ = (t : ℝ) ^ 2 - (Real.sqrt ((t : ℝ) ^ 2 - 4)) ^ 2 := by ring
          _ = (t : ℝ) ^ 2 - ((t : ℝ) ^ 2 - 4) := by rw [Real.sq_sqrt hsub_nn]
          _ = 4 := by ring
      have hdiff_le : (t : ℝ) - Real.sqrt ((t : ℝ) ^ 2 - 4) ≤ 4 / (t : ℝ) := by
        calc (t : ℝ) - Real.sqrt ((t : ℝ) ^ 2 - 4)
            = 4 / ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 - 4)) :=
              eq_div_of_mul_eq (by linarith [Real.sqrt_nonneg ((t : ℝ) ^ 2 - 4)]) hdiff_mul
          _ ≤ 4 / (t : ℝ) := div_le_div_of_nonneg_left (by norm_num) ht_pos
              (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      have h4t_le : 4 / (t : ℝ) ≤ (4 / x) * (t : ℝ) := by
        rw [div_le_iff₀ ht_pos]
        calc (4 : ℝ) = (4 / x) * x := by field_simp [show x ≠ 0 by linarith]
          _ ≤ (4 / x) * (t : ℝ) ^ 2 := by gcongr
          _ = (4 / x) * (t : ℝ) * (t : ℝ) := by ring
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsqrt_le)]
      exact hdiff_le.trans h4t_le
    exact ⟨ht3, hx_lt_t2, ht2_le, habs_le⟩
  have hsum_t : 2 * ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ) ≤ 8 * u := by
    have hle : ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ) ≤
        ((Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).card : ℝ) * X' := by
      calc ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ)
          ≤ ∑ _t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, X' := Finset.sum_le_sum fun t ht ↦
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).2).trans (Nat.floor_le hX'_nn)
        _ = ((Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).card : ℝ) * X' := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).card : ℝ) ≤ (X' - X) + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub hAB]
      linarith [Nat.floor_le hX'_nn, Nat.lt_floor_add_one X]
    have hX'_sq : X' ^ 2 = (x + u) + 2 + 1 / (x + u) := by
      calc (Real.sqrt (x + u) + 1 / Real.sqrt (x + u)) ^ 2
          = (Real.sqrt (x + u)) ^ 2 + 2 + 1 / (Real.sqrt (x + u)) ^ 2 := by
            field_simp [hsxu0.ne']; ring
        _ = (x + u) + 2 + 1 / (x + u) := by rw [Real.sq_sqrt (by linarith)]
    have hdiff_sq : X' ^ 2 - X ^ 2 ≤ u := by
      have heq : X' ^ 2 - X ^ 2 = u - u / (x * (x + u)) := by
        rw [hX'_sq, hX_sq]; field_simp [show x ≠ 0 by linarith, show x + u ≠ 0 by linarith]; ring
      have hu0 : 0 ≤ u := by linarith
      linarith [show 0 ≤ u / (x * (x + u)) by positivity]
    have hprod_le : (X' - X) * X' ≤ u := by
      have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
      calc (X' - X) * X' ≤ (X' - X) * (X' + X) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hXX')
        _ = X' ^ 2 - X ^ 2 := by ring
        _ ≤ u := hdiff_sq
    calc 2 * ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ)
        ≤ 2 * (((Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).card : ℝ) * X') := by gcongr
      _ ≤ 2 * (((X' - X) + 1) * X') := by gcongr
      _ = 2 * ((X' - X) * X' + X') := by ring
      _ ≤ 2 * (u + 3 * u) := by linarith [hX'_le.trans (by linarith : 3 * Real.sqrt x ≤ 3 * u)]
      _ = 8 * u := by ring
  exact ⟨Nat.le_floor (by exact_mod_cast h2X), hAB, ht_prop, hsum_t⟩

/-! ### Section 3: Short-Interval Asymptotic (Proposition 2.2) -/

private lemma abs_psiGammaStar_sub_sub_linear_le {p : ℕ} (hp : p.Prime) (n : ℕ) (r : ℤ)
    {x u : ℝ} (hx : 1 ≤ x) (hu_lo : Real.sqrt x ≤ u) (hu_hi : u ≤ x) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
    let T := (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
    let Slin := 2 * ∑ t ∈ T, (t : ℝ) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re
    0 ≤ Slin ∧ |(psiGammaStar (x + u) p n r - psiGammaStar x p n r) - Slin| ≤ (4 / x) * Slin := by
  intro X X' T Slin
  obtain ⟨_, _, ht_prop, _⟩ := short_interval_bounds hx hu_lo hu_hi
  have hL_nn : ∀ t ∈ T, 0 ≤ (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
    intro t ht
    have ht3 := (ht_prop t (Finset.mem_filter.mp ht).1).1
    exact zagierLSeriesRemoved_one_re_nonneg hp (sq_sub_four_pos ht3)
      (sq_sub_four_emod_four t) (not_isSquare_sq_sub_four ht3)
  have hSlin_nn : 0 ≤ Slin := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Nat.cast_nonneg t) (hL_nn t ht))
  have hdiff_eq : (psiGammaStar (x + u) p n r - psiGammaStar x p n r) - Slin =
      2 * ∑ t ∈ T, (Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ)) *
        (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
    rw [psiGammaStar_sub_eq hx (by linarith [Real.sqrt_nonneg x]) p n r]
    dsimp only [Slin]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun t _ ↦ by ring)
  refine ⟨hSlin_nn, ?_⟩
  rw [hdiff_eq, abs_mul, abs_of_nonneg zero_le_two]
  calc 2 * |∑ t ∈ T, (Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ)) *
          (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re|
      ≤ 2 * ∑ t ∈ T, |(Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ)) *
          (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re| := by
        gcongr
        simpa using Finset.abs_sum_le_sum_abs
          (fun t : ℕ ↦ (Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ)) *
            (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re) T
    _ = 2 * ∑ t ∈ T, |Real.sqrt ((t : ℝ) ^ 2 - 4) - (t : ℝ)| *
          (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
        congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [abs_mul, abs_of_nonneg (hL_nn t ht)]
    _ ≤ 2 * ∑ t ∈ T, ((4 / x) * (t : ℝ)) *
          (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
        gcongr with t ht
        · exact hL_nn t ht
        · exact (ht_prop t (Finset.mem_filter.mp ht).1).2.2.2
    _ = (4 / x) * Slin := by
        dsimp only [Slin]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring

private lemma abs_linear_sub_smoothed_le {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (r : ℤ) (x u : ℝ),
      1 ≤ x → Real.sqrt x ≤ u → u ≤ x →
      let X := Real.sqrt x + 1 / Real.sqrt x
      let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
      let T := (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
      let V := u * x ^ (-(1 / 2 : ℝ) + θ)
      |2 * (∑ t ∈ T, (t : ℝ) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re) -
        2 * (∑ t ∈ T, (t : ℝ) * smoothedZagierSum p V ((t : ℤ) ^ 2 - 4))| ≤
        K * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
  obtain ⟨C₁, hC₁, hL⟩ := abs_zagierLSeriesRemoved_one_sub_smoothedZagierSum_le hθ ε hε
  refine ⟨8 * C₁ * (9 : ℝ) ^ (θ + ε), by positivity, fun p hp n r x u hx hu_lo hu_hi ↦ ?_⟩
  intro X X' T V
  have hx_pos : 0 < x := by linarith
  have hu_pos : 0 < u := by linarith [Real.sqrt_pos.mpr hx_pos]
  have hV_ge1 : 1 ≤ V := one_le_smoothedScale hθ.1 hx hu_lo
  obtain ⟨_, _, ht_prop, hsum_t⟩ := short_interval_bounds hx hu_lo hu_hi
  have hsum_T : 2 * ∑ t ∈ T, (t : ℝ) ≤ 8 * u := by
    have hsub : T ⊆ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊ := fun _ ht ↦ (Finset.mem_filter.mp ht).1
    have hsum_le : ∑ t ∈ T, (t : ℝ) ≤ ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ Nat.cast_nonneg t
    linarith
  have hterm : ∀ t ∈ T,
      |(zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
          smoothedZagierSum p V ((t : ℤ) ^ 2 - 4)| ≤
        C₁ * (9 : ℝ) ^ (θ + ε) * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have ht_mem := (Finset.mem_filter.mp ht).1
    have ht3 := (ht_prop t ht_mem).1
    have hpos := sq_sub_four_pos ht3
    have hbd := hL p hp ((t : ℤ) ^ 2 - 4) hpos (sq_sub_four_emod_four t)
      (not_isSquare_sq_sub_four ht3) V hV_ge1
    have hpow_le : (((t : ℤ) ^ 2 - 4 : ℤ) : ℝ) ^ (θ + ε) ≤ (9 * x) ^ (θ + ε) :=
      Real.rpow_le_rpow (by exact_mod_cast hpos.le) (ht_prop t ht_mem).2.2.1 (by linarith [hθ.1])
    calc _ ≤ C₁ * (((t : ℤ) ^ 2 - 4 : ℤ) : ℝ) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := hbd
      _ ≤ C₁ * (9 * x) ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = C₁ * (9 : ℝ) ^ (θ + ε) * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
  have hV_id : u * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ)) =
      u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
    dsimp only [V]
    rw [Real.mul_rpow hu_pos.le (by positivity), ← Real.rpow_mul hx_pos.le]
    calc u * x ^ (θ + ε) * (u ^ (-(1 / 2 : ℝ)) * x ^ ((-(1 / 2 : ℝ) + θ) * -(1 / 2 : ℝ)))
        = (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) *
            (x ^ (θ + ε) * x ^ ((-(1 / 2 : ℝ) + θ) * -(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
          rw [← Real.rpow_add hu_pos, ← Real.rpow_add hx_pos]; ring_nf
  have hsub : 2 * (∑ t ∈ T, (t : ℝ) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re) -
        2 * (∑ t ∈ T, (t : ℝ) * smoothedZagierSum p V ((t : ℤ) ^ 2 - 4)) =
      2 * ∑ t ∈ T, (t : ℝ) * ((zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
        smoothedZagierSum p V ((t : ℤ) ^ 2 - 4)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun t _ ↦ by ring)
  rw [hsub, abs_mul, abs_of_nonneg zero_le_two]
  calc 2 * |∑ t ∈ T, (t : ℝ) * ((zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
          smoothedZagierSum p V ((t : ℤ) ^ 2 - 4))|
      ≤ 2 * ∑ t ∈ T, |(t : ℝ) * ((zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
          smoothedZagierSum p V ((t : ℤ) ^ 2 - 4))| := by
        gcongr
        simpa using Finset.abs_sum_le_sum_abs
          (fun t : ℕ ↦ (t : ℝ) * ((zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
            smoothedZagierSum p V ((t : ℤ) ^ 2 - 4))) T
    _ = 2 * ∑ t ∈ T, (t : ℝ) * |(zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re -
          smoothedZagierSum p V ((t : ℤ) ^ 2 - 4)| := by
        congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    _ ≤ 2 * ∑ t ∈ T, (t : ℝ) * (C₁ * (9 : ℝ) ^ (θ + ε) * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) := by
        gcongr with t ht; exact hterm t ht
    _ = (2 * ∑ t ∈ T, (t : ℝ)) * (C₁ * (9 : ℝ) ^ (θ + ε) * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (8 * u) * (C₁ * (9 : ℝ) ^ (θ + ε) * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = 8 * C₁ * (9 : ℝ) ^ (θ + ε) * (u * x ^ (θ + ε) * V ^ (-(1 / 2 : ℝ))) := by ring
    _ = 8 * C₁ * (9 : ℝ) ^ (θ + ε) * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
        rw [hV_id]; ring

private lemma smoothedSum_eq_tsum {p : ℕ} {V : ℝ} (hV_pos : 0 < V) (T : Finset ℕ)
    (hT3 : ∀ t ∈ T, 3 ≤ t) :
    let g : ℕ → ℝ := fun q ↦
      if 1 ≤ q ∧ q.Coprime p then
        (2 * ∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) / (q : ℝ) * Real.exp (-(q : ℝ) / V)
      else 0
    Summable g ∧
      2 * ∑ t ∈ T, (t : ℝ) * smoothedZagierSum p V ((t : ℤ) ^ 2 - 4) = ∑' q : ℕ, g q := by
  intro g
  let f : ℕ → ℕ → ℝ := fun t q ↦
    if 1 ≤ q ∧ q.Coprime p then
      zagierCoeff q ((t : ℤ) ^ 2 - 4) / (q : ℝ) * Real.exp (-(q : ℝ) / V)
    else 0
  have hf_sum : ∀ t ∈ T, Summable (fun q ↦ (t : ℝ) * f t q) := fun t ht ↦ by
    have ht3 := hT3 t ht
    exact (summable_smoothedZagierSum p hV_pos (sq_sub_four_pos ht3)
      (sq_sub_four_emod_four t) (not_isSquare_sq_sub_four ht3)).mul_left (t : ℝ)
  have hg_eq : ∀ q : ℕ, g q = 2 * ∑ t ∈ T, (t : ℝ) * f t q := fun q ↦ by
    dsimp only [g, f]; split_ifs with hq
    · have hsum_f : (∑ t ∈ T, (t : ℝ) *
          (zagierCoeff q ((t : ℤ) ^ 2 - 4) / (q : ℝ) * Real.exp (-(q : ℝ) / V))) =
          (∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) / (q : ℝ) *
            Real.exp (-(q : ℝ) / V) := by
        calc _ = ∑ t ∈ T, ((t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) *
                ((q : ℝ)⁻¹ * Real.exp (-(q : ℝ) / V)) :=
              Finset.sum_congr rfl fun t _ ↦ by ring
          _ = (∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) *
                ((q : ℝ)⁻¹ * Real.exp (-(q : ℝ) / V)) := (Finset.sum_mul _ _ _).symm
          _ = _ := by ring
      rw [hsum_f]; ring
    · simp
  refine ⟨((summable_sum fun t ht ↦ hf_sum t ht).mul_left 2).congr fun q ↦ (hg_eq q).symm, ?_⟩
  have h1 : ∀ t ∈ T,
      (t : ℝ) * smoothedZagierSum p V ((t : ℤ) ^ 2 - 4) = ∑' q : ℕ, (t : ℝ) * f t q :=
    fun t _ ↦ by rw [smoothedZagierSum_def, tsum_mul_left]
  rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum hf_sum, ← tsum_mul_left]
  exact tsum_congr fun q ↦ (hg_eq q).symm

private lemma abs_smoothed_sub_main_le {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℤ)
      (x u : ℝ), 1 ≤ x → Real.sqrt x ≤ u → u ≤ x →
      let X := Real.sqrt x + 1 / Real.sqrt x
      let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
      let T := (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
      let V := u * x ^ (-(1 / 2 : ℝ) + θ)
      |2 * (∑ t ∈ T, (t : ℝ) * smoothedZagierSum p V ((t : ℤ) ^ 2 - 4)) -
        u / ((p ^ n : ℕ) : ℝ)| ≤ K * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
  have hθ0 : 0 ≤ θ := hθ.1
  let ε₁ : ℝ := min (ε / (2 + 2 * θ)) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hε₁_le1 : ε₁ ≤ ε / (2 + 2 * θ) := min_le_left _ _
  have hε₁_le2 : ε₁ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨C_eq, hC_eq, hEq⟩ := two_mul_sum_weighted_zagierCoeff_Ioc ε₁ hε₁_pos
  obtain ⟨C_m, hC_m, hMoeb⟩ := abs_tsum_moebius_exp_sub_one_le
  refine ⟨C_m + 8 * C_eq, by positivity, fun p hp hp3 n hn r x u hx hu_lo hu_hi ↦ ?_⟩
  intro X X' T V
  have hx_pos : 0 < x := by linarith
  have hu_pos : 0 < u := by linarith [Real.sqrt_pos.mpr hx_pos]
  have hV_ge1 : 1 ≤ V := one_le_smoothedScale hθ0 hx hu_lo
  have hV_pos : 0 < V := by linarith
  obtain ⟨_, _, ht_prop, _⟩ := short_interval_bounds hx hu_lo hu_hi
  obtain ⟨hg_sum, hS_eq⟩ := smoothedSum_eq_tsum (p := p) hV_pos T
    (fun t ht ↦ (ht_prop t (Finset.mem_filter.mp ht).1).1)
  let g : ℕ → ℝ := fun q ↦
    if 1 ≤ q ∧ q.Coprime p then
      (2 * ∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) / (q : ℝ) * Real.exp (-(q : ℝ) / V)
    else 0
  let c : ℝ := u / ((p ^ n : ℕ) : ℝ)
  let m : ℕ → ℝ := fun q ↦
    if 1 ≤ q ∧ q.Coprime p then
      c * ((μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) *
        Real.exp (-(q : ℝ) / V))
    else 0
  have hm_eq : ∀ q : ℕ, m q = c * (if 1 ≤ q ∧ Nat.Coprime q p then
      (μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) *
        Real.exp (-(q : ℝ) / V) else 0) := fun q ↦ by dsimp only [m]; split_ifs <;> simp
  have hm_sum : Summable m :=
    ((summable_moebius_exp p hV_pos).mul_left c).congr fun q ↦ (hm_eq q).symm
  have hm_tsum : ∑' q : ℕ, m q = c * ∑' q : ℕ, (if 1 ≤ q ∧ Nat.Coprime q p then
      (μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) *
        Real.exp (-(q : ℝ) / V) else 0) := by
    rw [← tsum_mul_left]; exact tsum_congr fun q ↦ hm_eq q
  have hmain_err : |∑' q : ℕ, m q - c| ≤ C_m * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
    have hpn1 : (1 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n p hp.pos
    have hc_le : c ≤ u := div_le_self hu_pos.le hpn1
    have hV_id : u * V ^ (-(1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
      have h1 : u * V ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) - θ / 2) := by
        dsimp only [V]
        rw [Real.mul_rpow hu_pos.le (by positivity), ← Real.rpow_mul hx_pos.le]
        calc u * (u ^ (-(1 / 2 : ℝ)) * x ^ ((-(1 / 2 : ℝ) + θ) * -(1 / 2 : ℝ)))
            = (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) *
                x ^ ((-(1 / 2 : ℝ) + θ) * -(1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) - θ / 2) := by
              rw [← Real.rpow_add hu_pos]; ring_nf
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
    calc |∑' q : ℕ, m q - c|
        = c * |∑' q : ℕ, (if 1 ≤ q ∧ Nat.Coprime q p then
            (μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) *
              Real.exp (-(q : ℝ) / V) else 0) - 1| := by
          rw [hm_tsum, ← mul_sub_one, abs_mul, abs_of_nonneg (by dsimp only [c]; positivity)]
      _ ≤ u * (C_m * V ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hc_le (hMoeb p V hV_ge1) (abs_nonneg _) hu_pos.le
      _ = C_m * (u * V ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C_m * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV_id hC_m.le
  let tail : ℕ → ℝ := fun q ↦
    if 1 ≤ q then (q : ℝ) ^ (-(1 / 2 : ℝ) + ε₁) * Real.exp (-(q : ℝ) / V) else 0
  have htail_sum : Summable tail := summable_rpow_neg_add_mul_exp hV_ge1 hε₁_le2
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hdiff_le : ∀ q : ℕ, ‖g q - m q‖ ≤ (C_eq * X) * tail q := fun q ↦ by
    dsimp only [g, m, tail]
    by_cases hq : 1 ≤ q ∧ q.Coprime p
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq.1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
      have hbd := hEq p hp hp3 n hn r q hq.1 hq.2 x u hx hu_lo hu_hi
      have hsplit : (2 * ∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) / (q : ℝ) *
            Real.exp (-(q : ℝ) / V) -
          c * ((μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) *
            Real.exp (-(q : ℝ) / V)) =
          ((2 * ∑ t ∈ T, (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
            c * ((μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ))) /
            (q : ℝ) * Real.exp (-(q : ℝ) / V) := by field_simp [hq_pos.ne']
      have hq_exp : (q : ℝ) ^ ((1 / 2 : ℝ) + ε₁) / (q : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ) + ε₁) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; ring_nf
      rw [Real.norm_eq_abs, hsplit, abs_mul, abs_div, abs_of_pos hq_pos,
        abs_of_pos (Real.exp_pos _)]
      calc _ ≤ (C_eq * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε₁)) / (q : ℝ) *
              Real.exp (-(q : ℝ) / V) := by gcongr
        _ = (C_eq * X) * ((q : ℝ) ^ (-(1 / 2 : ℝ) + ε₁) * Real.exp (-(q : ℝ) / V)) := by
            rw [← hq_exp]; ring
    · rw [ite_eq_right hq, ite_eq_right hq, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC_eq.le hX_nn) (by split_ifs <;> positivity)
  have hX_le : X ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have h1 : 1 / Real.sqrt x ≤ Real.sqrt x := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)]; nlinarith [Real.one_le_sqrt.mpr hx]
    dsimp only [X]; linarith [Real.sqrt_eq_rpow x]
  have hXV_le : X * V ^ ((1 / 2 : ℝ) + ε₁) ≤
      2 * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
    have hV_exp : V ^ ((1 / 2 : ℝ) + ε₁) =
        u ^ (1 / 2 : ℝ) * u ^ ε₁ * x ^ (-(1 / 4 : ℝ) + θ / 2 + (-(1 / 2 : ℝ) + θ) * ε₁) := by
      dsimp only [V]
      rw [Real.mul_rpow hu_pos.le (by positivity), ← Real.rpow_mul hx_pos.le,
        Real.rpow_add hu_pos]; ring_nf
    have hsum_exp : ((1 / 2 : ℝ) + θ) * ε₁ ≤ ε := by
      calc ((1 / 2 : ℝ) + θ) * ε₁
          ≤ ((1 / 2 : ℝ) + θ) * (ε / (2 + 2 * θ)) := mul_le_mul_of_nonneg_left hε₁_le1 (by linarith)
        _ ≤ (1 + θ) * (ε / (2 + 2 * θ)) := by gcongr; linarith
        _ = ε / 2 := by
            have h1θ : 1 + θ ≠ 0 := by linarith
            field_simp
        _ ≤ ε := by linarith
    have hx_pow :
        x ^ (1 / 2 : ℝ) * (x ^ ε₁ * x ^ (-(1 / 4 : ℝ) + θ / 2 + (-(1 / 2 : ℝ) + θ) * ε₁)) ≤
          x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hu_pow : u ^ ε₁ ≤ x ^ ε₁ := Real.rpow_le_rpow hu_pos.le hu_hi hε₁_pos.le
    calc X * V ^ ((1 / 2 : ℝ) + ε₁)
        ≤ (2 * x ^ (1 / 2 : ℝ)) *
            (u ^ (1 / 2 : ℝ) * u ^ ε₁ * x ^ (-(1 / 4 : ℝ) + θ / 2 + (-(1 / 2 : ℝ) + θ) * ε₁)) := by
          rw [hV_exp]; gcongr
      _ ≤ (2 * x ^ (1 / 2 : ℝ)) *
            (u ^ (1 / 2 : ℝ) * x ^ ε₁ * x ^ (-(1 / 4 : ℝ) + θ / 2 + (-(1 / 2 : ℝ) + θ) * ε₁)) := by
          gcongr
      _ = 2 * u ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) *
            (x ^ ε₁ * x ^ (-(1 / 4 : ℝ) + θ / 2 + (-(1 / 2 : ℝ) + θ) * ε₁))) := by ring
      _ ≤ 2 * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by gcongr
  have hrem_err : |∑' q : ℕ, g q - ∑' q : ℕ, m q| ≤
      8 * C_eq * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
    rw [← hg_sum.tsum_sub hm_sum]
    calc |∑' q : ℕ, (g q - m q)|
        ≤ ∑' q : ℕ, (C_eq * X) * tail q :=
          tsum_of_norm_bounded (htail_sum.mul_left (C_eq * X)).hasSum hdiff_le
      _ = (C_eq * X) * ∑' q : ℕ, tail q := tsum_mul_left
      _ ≤ (C_eq * X) * (4 * V ^ ((1 / 2 : ℝ) + ε₁)) := by
          gcongr; exact tsum_rpow_neg_add_mul_exp_le hV_ge1 hε₁_pos.le hε₁_le2
      _ = 4 * C_eq * (X * V ^ ((1 / 2 : ℝ) + ε₁)) := by ring
      _ ≤ 4 * C_eq * (2 * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε)) := by gcongr
      _ = 8 * C_eq * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by ring
  rw [hS_eq, show ∑' q : ℕ, g q - c = (∑' q : ℕ, g q - ∑' q : ℕ, m q) + (∑' q : ℕ, m q - c) by
    ring]
  calc _ ≤ |∑' q : ℕ, g q - ∑' q : ℕ, m q| + |∑' q : ℕ, m q - c| := abs_add_le _ _
    _ ≤ 8 * C_eq * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) +
          C_m * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := add_le_add hrem_err hmain_err
    _ = (C_m + 8 * C_eq) * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by ring

/-- **Short-interval asymptotic for `psiGammaStar`**
(`\label{proposition-3}`, `\label{eq:psidiff}`):
for any admissible quadratic critical-line exponent `θ` and `ε > 0`, there is a constant `C > 0`
(depending only on `θ` and `ε`) such that for all odd primes `p ≥ 3`, `n ≥ 1`, `r : ℤ`, `x ≥ 1`,
and `√x ≤ u ≤ x`,
`|(Ψ_Γ^⋆(x + u; p^n, r) - Ψ_Γ^⋆(x; p^n, r)) - u / p^n| ≤ C * u^(1/2) * x^(1/4 + θ/2 + ε)`. -/
theorem psiGammaStar_sub_asymptotic {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℤ),
        ∀ (x u : ℝ), 1 ≤ x → Real.sqrt x ≤ u → u ≤ x →
          |(psiGammaStar (x + u) p n r - psiGammaStar x p n r) -
            u / ((p ^ n : ℕ) : ℝ)| ≤
            C * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨K₁, hK₁, hlin⟩ := abs_linear_sub_smoothed_le hθ hε
  obtain ⟨K₂, hK₂, hsmo⟩ := abs_smoothed_sub_main_le hθ hε
  let K : ℝ := K₁ + K₂
  refine ⟨4 + 5 * K, by positivity, fun p hp hp3 n hn r x u hx hu_lo hu_hi ↦ ?_⟩
  set X := Real.sqrt x + 1 / Real.sqrt x
  set X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
  set T := (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
  set Slin := 2 * ∑ t ∈ T, (t : ℝ) * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re
  set E := u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε)
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hx).trans hu_lo
  have hE1 : 1 ≤ E := by
    have h1 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h2 : 1 ≤ x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := Real.one_le_rpow hx (by linarith [hθ.1])
    dsimp only [E]; nlinarith
  have hS_lin := abs_psiGammaStar_sub_sub_linear_le hp n r hx hu_lo hu_hi
  have h1 := hlin p hp n r x u hx hu_lo hu_hi
  have h2 := hsmo p hp hp3 n hn r x u hx hu_lo hu_hi
  have hSlin_main : |Slin - u / ((p ^ n : ℕ) : ℝ)| ≤ K * E := by
    have h1' : |Slin - 2 * ∑ t ∈ T, (t : ℝ) *
        smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4)| ≤ K₁ * E := by
      dsimp only [Slin, T, X, X', E]; linarith
    have h2' : |2 * ∑ t ∈ T, (t : ℝ) *
        smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4) -
        u / ((p ^ n : ℕ) : ℝ)| ≤ K₂ * E := by
      dsimp only [T, X, X', E]; linarith
    rw [show Slin - u / ((p ^ n : ℕ) : ℝ) =
      (Slin - 2 * ∑ t ∈ T, (t : ℝ) *
        smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4)) +
      (2 * ∑ t ∈ T, (t : ℝ) *
        smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4) -
        u / ((p ^ n : ℕ) : ℝ)) by ring]
    calc _ ≤ |Slin - 2 * ∑ t ∈ T, (t : ℝ) *
            smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4)| +
          |2 * ∑ t ∈ T, (t : ℝ) *
            smoothedZagierSum p (u * x ^ (-(1 / 2 : ℝ) + θ)) ((t : ℤ) ^ 2 - 4) -
            u / ((p ^ n : ℕ) : ℝ)| := abs_add_le _ _
      _ ≤ K₁ * E + K₂ * E := add_le_add h1' h2'
      _ = K * E := by dsimp only [K]; ring
  have hSlin_ub : Slin ≤ u + K * E := by
    have hpn1 : (1 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n p hp.pos
    have hc_le : u / ((p ^ n : ℕ) : ℝ) ≤ u := div_le_self (by linarith) hpn1
    linarith [(abs_le.mp hSlin_main).2]
  have h4x_Slin : (4 / x) * Slin ≤ (4 + 4 * K) * E := by
    have h4x_pos : 0 < 4 / x := by positivity
    have h4x_le : 4 / x ≤ 4 := div_le_self (by norm_num) hx
    have h4ux : (4 / x) * u ≤ 4 := by
      calc (4 / x) * u ≤ (4 / x) * x := mul_le_mul_of_nonneg_left hu_hi h4x_pos.le
        _ = 4 := by field_simp [show x ≠ 0 by linarith]
    calc (4 / x) * Slin ≤ (4 / x) * (u + K * E) := mul_le_mul_of_nonneg_left hSlin_ub h4x_pos.le
      _ = (4 / x) * u + (4 / x) * (K * E) := by ring
      _ ≤ 4 + 4 * (K * E) := by gcongr
      _ ≤ 4 * E + 4 * K * E := by linarith
      _ = (4 + 4 * K) * E := by ring
  rw [show (psiGammaStar (x + u) p n r - psiGammaStar x p n r) - u / ((p ^ n : ℕ) : ℝ) =
    ((psiGammaStar (x + u) p n r - psiGammaStar x p n r) - Slin) +
      (Slin - u / ((p ^ n : ℕ) : ℝ)) by ring]
  calc _ ≤ |(psiGammaStar (x + u) p n r - psiGammaStar x p n r) - Slin| +
          |Slin - u / ((p ^ n : ℕ) : ℝ)| := abs_add_le _ _
    _ ≤ (4 / x) * Slin + K * E := add_le_add hS_lin.2 hSlin_main
    _ ≤ (4 + 4 * K) * E + K * E := by gcongr
    _ = (4 + 5 * K) * u ^ (1 / 2 : ℝ) * x ^ ((1 / 4 : ℝ) + θ / 2 + ε) := by
        dsimp only [E]; ring

/-! ### Section 4: Long-Interval Asymptotic (Corollary 2.3) -/

private lemma psiGammaStar_eq_zero_of_lt_two {x : ℝ} (hx : 1 ≤ x) (hx2 : x < 2)
    (p n : ℕ) (r : ℤ) : psiGammaStar x p n r = 0 := by
  rw [psiGammaStar_def]; dsimp only
  set X := Real.sqrt x + 1 / Real.sqrt x
  have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsx_lt : Real.sqrt x < 3 / 2 := by
    have hsq : (Real.sqrt x) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [sq_nonneg (Real.sqrt x + 3 / 2)]
  have hinv_le : 1 / Real.sqrt x ≤ 1 := div_le_one_of_le₀ hsx1 (by linarith)
  have hfl_lt : ⌊X⌋₊ < 3 := Nat.floor_lt (by positivity) |>.mpr (by
    exact_mod_cast (by dsimp only [X]; linarith : X < 3))
  have hempty : (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht; have := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1; omega
  rw [hempty, Finset.sum_empty, mul_zero]

/-- **Asymptotic formula for `psiGammaStar`** (`\label{corollary-2}`, `\label{eq:removal}`):
for any admissible quadratic critical-line exponent `θ` and `ε > 0`, there is a constant `C > 0`
(depending only on `θ` and `ε`) such that for all odd primes `p ≥ 3`, `n ≥ 1`, `r : ℤ`, and
`x ≥ 1`,
`|Ψ_Γ^⋆(x; p^n, r) - x / p^n| ≤ C * x^(3/4 + θ/2 + ε)`. -/
theorem psiGammaStar_asymptotic {θ : ℝ}
    (hθ : DirichletCharacter.IsQuadraticCriticalLineExponent θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℤ),
        ∀ (x : ℝ), 1 ≤ x →
          |psiGammaStar x p n r - x / ((p ^ n : ℕ) : ℝ)| ≤
            C * x ^ ((3 / 4 : ℝ) + θ / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hsub⟩ := psiGammaStar_sub_asymptotic hθ ε hε
  set α : ℝ := (3 / 4 : ℝ) + θ / 2 + ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith [hθ.1]
  have hden_pos : 0 < (2 : ℝ) ^ α - 1 := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα_pos]
  set C : ℝ := max 2 (C₁ / ((2 : ℝ) ^ α - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun p hp hp3 n hn r x hx ↦ ?_⟩
  have hclaim : ∀ m : ℕ, ∀ z : ℝ, 1 ≤ z → z < (2 : ℝ) ^ m →
      |psiGammaStar z p n r - z / ((p ^ n : ℕ) : ℝ)| ≤ C * z ^ α := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z hz hzm
      by_cases hz2 : z < 2
      · rw [psiGammaStar_eq_zero_of_lt_two hz hz2 p n r, zero_sub, abs_neg]
        have hpn1 : (1 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n p hp.pos
        have hz_pos : 0 < z := by linarith
        rw [abs_of_nonneg (div_nonneg hz_pos.le (by positivity))]
        calc z / ((p ^ n : ℕ) : ℝ) ≤ z := div_le_self hz_pos.le hpn1
          _ ≤ 2 := hz2.le
          _ ≤ C := le_max_left _ _
          _ ≤ C * z ^ α := le_mul_of_one_le_right hC_pos.le (Real.one_le_rpow hz hα_pos.le)
      · have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero] at hzm; linarith
        set y : ℝ := z / 2
        have hy1 : 1 ≤ y := by dsimp only [y]; linarith
        have hym : y < (2 : ℝ) ^ (m - 1) := by
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          dsimp only [y]; linarith
        have hy_ih := ih (m - 1) (by omega) y hy1 hym
        have hsqy_le : Real.sqrt y ≤ y := by
          have : (Real.sqrt y) ^ 2 ≤ y ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
          nlinarith [sq_nonneg (y - Real.sqrt y)]
        have hsub_y := hsub p hp hp3 n hn r y y hy1 hsqy_le le_rfl
        have hy_pow : y ^ (1 / 2 : ℝ) * y ^ ((1 / 4 : ℝ) + θ / 2 + ε) = y ^ α := by
          rw [← Real.rpow_add (by linarith)]; congr 1; dsimp only [α]; ring
        rw [mul_assoc, hy_pow, show y + y = z by dsimp only [y]; ring] at hsub_y
        have hC_step : C₁ + C ≤ C * (2 : ℝ) ^ α := by
          linarith [(div_le_iff₀ hden_pos).mp (le_max_right 2 (C₁ / ((2 : ℝ) ^ α - 1)))]
        have hy_alpha : y ^ α = z ^ α / (2 : ℝ) ^ α := by
          dsimp only [y]; exact Real.div_rpow (by linarith) (by norm_num) α
        rw [show psiGammaStar z p n r - z / ((p ^ n : ℕ) : ℝ) =
          ((psiGammaStar z p n r - psiGammaStar y p n r) - y / ((p ^ n : ℕ) : ℝ)) +
            (psiGammaStar y p n r - y / ((p ^ n : ℕ) : ℝ)) by dsimp only [y]; ring]
        calc _ ≤ |(psiGammaStar z p n r - psiGammaStar y p n r) - y / ((p ^ n : ℕ) : ℝ)| +
                |psiGammaStar y p n r - y / ((p ^ n : ℕ) : ℝ)| := abs_add_le _ _
          _ ≤ C₁ * y ^ α + C * y ^ α := add_le_add hsub_y hy_ih
          _ = ((C₁ + C) / (2 : ℝ) ^ α) * z ^ α := by rw [hy_alpha]; ring
          _ ≤ C * z ^ α := by gcongr; exact (div_le_iff₀ (by positivity)).mpr hC_step
  obtain ⟨m, hm⟩ := exists_nat_gt x
  exact hclaim m x hx (lt_of_lt_of_le hm (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le))

end Papers.arxiv_2309_04186
