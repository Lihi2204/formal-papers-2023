module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Papers.arxiv_2302_02115.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Convergence Rates, Weak Convergence, and Boundedness for (PIATR) when $q + 1 \le p$

Formalization of the weak-convergence and rate analysis from Szilárd Csaba László's preprint
*On the convergence of an inertial proximal algorithm with a Tikhonov regularization term*
(`arXiv:2302.02115v1`), establishing fast convergence rates for objective values, discrete
velocities, and subgradients, weak convergence of iterates to a global minimizer via Opial's
lemma, and boundedness of iterates in the subcritical regime $1 < p < q + 1$. All results are
proved under standard Lean axioms.

## Main declarations

- `convergence_algorithm_part_one`: $\mathcal{O}(k^{-q-\delta-1})$ objective decay,
  $\mathcal{O}(k^{-(q+1)/2})$ velocity decay, $o(k^{-(q+1)/2-\delta})$ subgradient decay, and
  summability estimates when $q + 1 < p$ ($p \le 2$ with $c > q(1 - q)$ if $p = 2$, or $q = 1$,
  $p > 2$, $\alpha > 3$, $\delta < \alpha - 3$).
- `convergence_algorithm_part_two`: $o(k^{-2s-\delta})$ objective decay, $o(k^{-s})$ velocity
  decay, $o(k^{-s-\delta})$ subgradient decay, and weighted summability for every
  $s \in (1/2, (q + 1)/2)$ when $q + 1 \le p$.
- `weak_convergence_algorithm`: weak convergence of the (PIATR) sequence to a minimizer of $f$
  under the hypotheses of the first convergence-rate regime.
- `boundedness_piatrSeq`: boundedness of the (PIATR) sequence for $0 < q < 1$, $\delta \ge 0$, and
  $1 < p < q + 1$.

## Source correspondence

- `\label{convergencealgorithm}` (i): `convergence_algorithm_part_one`.
- `\label{convergencealgorithm}` (ii): `convergence_algorithm_part_two`.
- `\label{weakconvergencealgorithm}`: `weak_convergence_algorithm`.
- `\label{boundedness}`: `boundedness_piatrSeq`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace NNReal

namespace Papers.arxiv_2302_02115

/-! ### 1. Minimization infimum, iterate finiteness, and discrete Lyapunov identity -/

section LyapunovIdentity

private lemma iInf_eq_of_isMinOn {H : Type*} {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    (⨅ z : H, f z) = f xStar ∧ f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ⟨le_antisymm (iInf_le f xStar) (le_iInf (isMinOn_univ_iff.mp hxStar)),
    hf_prop.ne_bot xStar, ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar z₀)⟩

private lemma piatrSeq_apply_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    f (piatrSeq f α q c p lam delta x₀ x₁ k) ≠ ⊤ ∧
      0 ≤ (f (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal - (f xStar).toReal := by
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
  have ⟨_, hbot, _⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  exact ⟨htop, sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hxStar _) hbot htop)⟩

private noncomputable def lyapA (a r : ℝ) (k : ℕ) : ℝ := a * (k : ℝ) ^ (r - 1)
private noncomputable def lyapB (r : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ r
private noncomputable def lyapMu (lam delta r a : ℝ) (k : ℕ) : ℝ :=
  (2 * lyapB r k ^ 2 - 2 * lyapA a r k * lyapB r k) * stepSeq lam delta k
private noncomputable def lyapNu (α q r a : ℝ) (k : ℕ) : ℝ :=
  -alphaSeq α q (k + 1) * lyapA a r (k + 1) * lyapB r (k + 1) -
    lyapA a r k ^ 2 + lyapA a r k * lyapB r k
private noncomputable def lyapSigma (α q c p r : ℝ) (k : ℕ) : ℝ :=
  alphaSeq α q (k + 1) * lyapB r (k + 1) ^ 2 * tikhSeq c p (k + 1)
private noncomputable def lyapM (lam delta r a : ℝ) (k : ℕ) : ℝ :=
  2 * lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) -
    2 * lyapB r k ^ 2 * stepSeq lam delta k + 2 * lyapA a r k * lyapB r k * stepSeq lam delta k
private noncomputable def lyapN (α q c p r a : ℝ) (k : ℕ) : ℝ :=
  -(alphaSeq α q k * lyapA a r k * lyapB r k - lyapA a r k * lyapB r k * tikhSeq c p k -
    lyapA a r (k - 1) * lyapB r (k - 1) - alphaSeq α q (k + 1) * lyapA a r (k + 1) *
    lyapB r (k + 1) + lyapA a r k * lyapB r k)
private noncomputable def lyapEta (α q c p r a : ℝ) (k : ℕ) : ℝ :=
  -(alphaSeq α q k ^ 2 * lyapB r k ^ 2 + alphaSeq α q k * lyapA a r k * lyapB r k -
    alphaSeq α q k * lyapB r k ^ 2 * tikhSeq c p k - lyapB r (k - 1) ^ 2 +
    lyapA a r (k - 1) * lyapB r (k - 1))
private noncomputable def lyapS (α q c p r a : ℝ) (k : ℕ) : ℝ :=
  -(lyapB r k ^ 2 * tikhSeq c p k ^ 2 + alphaSeq α q (k + 1) * lyapB r (k + 1) ^ 2 *
    tikhSeq c p (k + 1) - alphaSeq α q k * lyapB r k ^ 2 * tikhSeq c p k -
    lyapA a r k * lyapB r k * tikhSeq c p k)

private noncomputable def lyapV {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta r a : ℝ) (x₀ x₁ xStar : H) (k : ℕ) : ℝ :=
  let x := piatrSeq f α q c p lam delta x₀ x₁
  ‖lyapA a r (k - 1) • (x (k - 1) - xStar) + lyapB r (k - 1) •
    (x k - x (k - 1) + stepSeq lam delta (k - 1) • sdiSubgrad f α q c p lam delta x k)‖ ^ 2

private noncomputable def lyapE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta r a : ℝ) (x₀ x₁ xStar : H) (k : ℕ) : ℝ :=
  let x := piatrSeq f α q c p lam delta x₀ x₁
  lyapMu lam delta r a (k - 1) * ((f (x (k - 1))).toReal - (f xStar).toReal) +
    lyapV f α q c p lam delta r a x₀ x₁ xStar k +
    lyapNu α q r a (k - 1) * ‖x (k - 1) - xStar‖ ^ 2 +
    lyapSigma α q c p r (k - 1) * ‖x (k - 1)‖ ^ 2

private lemma lyapV_sub_lyapV_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {xPrev xCurr xNext uCurr uNext xStar : H}
    {aPrev aCurr bPrev bCurr αk ck lamPrev lamCurr : ℝ}
    (hsdi : xNext - xCurr + lamCurr • uNext = αk • (xCurr - xPrev) - ck • xCurr) :
    ‖aCurr • (xCurr - xStar) + bCurr • (xNext - xCurr + lamCurr • uNext)‖ ^ 2 -
        ‖aPrev • (xPrev - xStar) + bPrev • (xCurr - xPrev + lamPrev • uCurr)‖ ^ 2 =
      (aCurr ^ 2 + αk * aCurr * bCurr - aCurr * bCurr * ck - aPrev * bPrev) *
          ‖xCurr - xStar‖ ^ 2 +
        (-αk * aCurr * bCurr - aPrev ^ 2 + aPrev * bPrev) * ‖xPrev - xStar‖ ^ 2 +
        (αk ^ 2 * bCurr ^ 2 + αk * aCurr * bCurr - αk * bCurr ^ 2 * ck - bPrev ^ 2 +
          aPrev * bPrev) * ‖xCurr - xPrev‖ ^ 2 +
        (bCurr ^ 2 * ck ^ 2 - αk * bCurr ^ 2 * ck - aCurr * bCurr * ck) * ‖xCurr‖ ^ 2 +
        (αk * bCurr ^ 2 * ck) * ‖xPrev‖ ^ 2 - bPrev ^ 2 * lamPrev ^ 2 * ‖uCurr‖ ^ 2 +
        2 * aPrev * bPrev * lamPrev * ⟪uCurr, xStar - xCurr⟫_ℝ +
        (2 * bPrev ^ 2 - 2 * aPrev * bPrev) * lamPrev * ⟪uCurr, xPrev - xCurr⟫_ℝ +
        (aCurr * bCurr * ck) * ‖xStar‖ ^ 2 := by
  set A : H := xCurr - xStar; set B : H := xCurr - xPrev; set C : H := xCurr; set D : H := uCurr
  have h1 : aCurr • (xCurr - xStar) + bCurr • (xNext - xCurr + lamCurr • uNext) =
      aCurr • A + (bCurr * αk) • B + (-(bCurr * ck)) • C := by
    rw [hsdi]; dsimp only [A, B, C]; module
  have h2 : aPrev • (xPrev - xStar) + bPrev • (xCurr - xPrev + lamPrev • uCurr) =
      aPrev • A + (bPrev - aPrev) • B + (bPrev * lamPrev) • D := by dsimp only [A, B, D]; module
  rw [h1, h2, show xStar - xCurr = -A by dsimp only [A]; module,
    show xPrev - xCurr = -B by dsimp only [B]; module, show xPrev - xStar = A - B by
      dsimp only [A, B]; module,
    show xPrev = C - B by dsimp only [B, C]; module, show xStar = C - A by
      dsimp only [A, C]; module]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial]
  rw [real_inner_comm B A, real_inner_comm C A, real_inner_comm C B,
    real_inner_comm D A, real_inner_comm D B]; ring

private lemma lyapA_mul_lyapB {a r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    lyapA a r k * lyapB r k = a * (k : ℝ) ^ (2 * r - 1) := by
  rw [lyapA, lyapB, mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hk)]; congr 2; ring

private lemma lyapA_mul_lyapB_mul_tikhSeq {a r c p : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    lyapA a r k * lyapB r k * tikhSeq c p k = a * c * (k : ℝ) ^ (2 * r - 1 - p) := by
  rw [lyapA_mul_lyapB hk, tikhSeq_def, mul_assoc, mul_div_assoc', mul_comm _ c,
    mul_div_assoc, ← Real.rpow_sub (Nat.cast_pos.mpr hk), ← mul_assoc]

private lemma lyapE_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {α q c p lam delta r a : ℝ} (hlam : 0 < lam) (x₀ x₁ : H) {k : ℕ} (hk : 3 ≤ k)
    (ha_nonneg : 0 ≤ lyapA a r (k - 1)) (ha_le : lyapA a r (k - 1) ≤ lyapB r (k - 1)) :
    lyapE f α q c p lam delta r a x₀ x₁ xStar (k + 1) -
        lyapE f α q c p lam delta r a x₀ x₁ xStar k +
      lyapM lam delta r a k *
        ((f (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal - (f xStar).toReal) +
      lyapEta α q c p r a k *
        ‖piatrSeq f α q c p lam delta x₀ x₁ k -
          piatrSeq f α q c p lam delta x₀ x₁ (k - 1)‖ ^ 2 +
      lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 *
        ‖sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁) k‖ ^ 2 +
      lyapN α q c p r a k * ‖piatrSeq f α q c p lam delta x₀ x₁ k - xStar‖ ^ 2 +
      lyapS α q c p r a k * ‖piatrSeq f α q c p lam delta x₀ x₁ k‖ ^ 2 ≤
      a * c * (k : ℝ) ^ (2 * r - 1 - p) * ‖xStar‖ ^ 2 := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; set u := sdiSubgrad f α q c p lam delta x
  have hsdi_next : x (k + 1) - x k + stepSeq lam delta k • u (k + 1) =
      alphaSeq α q k • (x k - x (k - 1)) - tikhSeq c p k • x k := by
    have hs := piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ (k := k + 1) (by omega)
    simp only [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega] at hs
    change x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) - stepSeq lam delta k • u (k + 1) +
      (1 - tikhSeq c p k) • x k at hs; rw [hs]; module
  have hv := lyapV_sub_lyapV_eq (uCurr := u k) (xStar := xStar) (aPrev := lyapA a r (k - 1))
    (aCurr := lyapA a r k) (bPrev := lyapB r (k - 1)) (bCurr := lyapB r k)
    (αk := alphaSeq α q k) (ck := tikhSeq c p k) (lamPrev := stepSeq lam delta (k - 1))
    (lamCurr := stepSeq lam delta k) hsdi_next
  have hv_eq : lyapV f α q c p lam delta r a x₀ x₁ xStar (k + 1) -
      lyapV f α q c p lam delta r a x₀ x₁ xStar k =
      ‖lyapA a r k • (x k - xStar) +
          lyapB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))‖ ^ 2 -
        ‖lyapA a r (k - 1) • (x (k - 1) - xStar) +
          lyapB r (k - 1) • (x k - x (k - 1) + stepSeq lam delta (k - 1) • u k)‖ ^ 2 := by
    simp only [lyapV, Nat.add_one_sub_one]; rfl
  have hu_mem := sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁
    (by omega : 2 ≤ k)
  have hsub1 : ⟪u k, xStar - x k⟫_ℝ ≤ (f xStar).toReal - (f (x k)).toReal := by
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem
      (iInf_eq_of_isMinOn hf_prop hxStar).2.2
    rw [innerₗ_apply_apply, real_inner_comm] at hi; linarith
  have hsub2 : ⟪u k, x (k - 1) - x k⟫_ℝ ≤ (f (x (k - 1))).toReal - (f (x k)).toReal := by
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem
      (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k - 1)).1
    rw [innerₗ_apply_apply, real_inner_comm] at hi; linarith
  have hlam_pos := stepSeq_pos hlam delta (by omega : 1 ≤ k - 1)
  have hmul1 := mul_le_mul_of_nonneg_left hsub1
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha_nonneg) (ha_nonneg.trans ha_le)) hlam_pos.le)
  have hmul2 := mul_le_mul_of_nonneg_left hsub2 (by
    nlinarith [mul_le_mul_of_nonneg_right ha_le (ha_nonneg.trans ha_le), hlam_pos.le] :
      0 ≤ (2 * lyapB r (k - 1) ^ 2 - 2 * lyapA a r (k - 1) * lyapB r (k - 1)) *
        stepSeq lam delta (k - 1))
  have heq_rhs : lyapA a r k * lyapB r k * tikhSeq c p k * ‖xStar‖ ^ 2 =
      a * c * (k : ℝ) ^ (2 * r - 1 - p) * ‖xStar‖ ^ 2 := by
    rw [lyapA_mul_lyapB_mul_tikhSeq (by omega : 1 ≤ k)]
  dsimp only [x, u] at hv hv_eq hmul1 hmul2
  simp only [lyapE, lyapMu, lyapNu, lyapSigma, lyapM, lyapN, lyapEta, lyapS,
    Nat.add_one_sub_one, show k - 1 + 1 = k by omega] at *
  ring_nf at hv hv_eq hmul1 hmul2 heq_rhs ⊢; linarith [hv_eq, hv, hmul1, hmul2, heq_rhs]

end LyapunovIdentity

/-! ### 2. Asymptotic analysis and positivity of Lyapunov coefficients -/

section CoefficientAsymptotics

private lemma eventually_ge_and_isBigO_of_tendsto_div_rpow {g : ℕ → ℝ} {γ L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun k : ℕ ↦ g k / (k : ℝ) ^ γ) atTop (𝓝 L)) :
    (∀ᶠ k : ℕ in atTop, (L / 2) * (k : ℝ) ^ γ ≤ g k) ∧
      g =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ := by
  have hev := hlim.eventually (Ioo_mem_nhds (half_lt_self hL) (lt_two_mul_self hL))
  refine ⟨(eventually_ge_atTop 1).and hev |>.mono fun k ⟨hk, hmem⟩ ↦
    (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ)).mp hmem.1.le,
    Asymptotics.isBigO_iff.mpr ⟨2 * L, ((eventually_ge_atTop 1).and hev).mono fun k ⟨hk, hmem⟩ ↦ by
      have hkγ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ
      rw [Real.norm_of_nonneg ((mul_nonneg (half_pos hL).le hkγ.le).trans
        ((le_div_iff₀ hkγ).mp hmem.1.le)), Real.norm_of_nonneg hkγ.le]
      exact (div_le_iff₀ hkγ).mp hmem.2.le⟩⟩

private lemma tendsto_const_mul_rpow_div_zero (d : ℝ) {a b : ℝ} (hab : a < b) :
    Tendsto (fun k : ℕ ↦ d * ((k : ℝ) ^ a / (k : ℝ) ^ b)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (isLittleO_natCast_rpow_of_lt hab).tendsto_div_nhds_zero.const_mul d

private lemma tendsto_natCast_succ_sub_rpow_div_of_gt (d : ℝ) {γ e : ℝ} (he : γ - 1 < e) :
    Tendsto (fun k : ℕ ↦ d * ((((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ e))
      atTop (𝓝 0) := by
  simpa only [mul_zero] using ((isBigO_natCast_succ_sub_rpow γ).trans_isLittleO
    (isLittleO_natCast_rpow_of_lt he)).tendsto_div_nhds_zero.const_mul d

private lemma tendsto_natCast_second_diff_rpow_div_of_gt (d : ℝ) {γ e : ℝ} (he : γ - 2 < e) :
    Tendsto (fun k : ℕ ↦ d * ((((k + 1 : ℕ) : ℝ) ^ γ +
      ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ) / (k : ℝ) ^ e)) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((isBigO_natCast_second_diff_rpow γ).trans_isLittleO
    (isLittleO_natCast_rpow_of_lt he)).tendsto_div_nhds_zero.const_mul d

private lemma tendsto_natCast_shift_div_rpow_one (m : ℤ) (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + m : ℤ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + m : ℤ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h; exact h.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      dsimp only; push_cast; field_simp [(Nat.cast_pos.mpr hk).ne'])
  have h2 : Tendsto (fun k : ℕ ↦ (((k + m : ℤ) : ℝ) / (k : ℝ)) ^ e) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) e (Or.inl one_ne_zero)).tendsto.comp h1
  exact h2.congr' ((eventually_ge_atTop (Int.natAbs m + 1)).mono fun k _ ↦
    Real.div_rpow (by exact_mod_cast (by omega : (0 : ℤ) ≤ k + m)) (Nat.cast_nonneg k) e)

private lemma tendsto_natCast_succ_div_rpow_one (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) :=
  (tendsto_natCast_shift_div_rpow_one 1 e).congr fun _ ↦ by push_cast; rfl

private lemma tendsto_natCast_pred_div_rpow_one (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) :=
  (tendsto_natCast_shift_div_rpow_one (-1) e).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
    dsimp only; rw [Nat.cast_sub hk, Nat.cast_one]; push_cast; rfl)

private lemma natCast_rpow_sq {k : ℕ} (hk : 1 ≤ k) (e : ℝ) :
    ((k : ℝ) ^ e) ^ 2 = (k : ℝ) ^ (2 * e) := by
  rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr hk), two_mul]

private lemma alphaSeq_mul_lyapAB {α q r a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α q k * lyapA a r k * lyapB r k =
      a * (k : ℝ) ^ (2 * r - 1) - α * a * (k : ℝ) ^ (2 * r - 1 - q) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc alphaSeq α q k * lyapA a r k * lyapB r k
      = (1 - α / (k : ℝ) ^ q) * (lyapA a r k * lyapB r k) := by rw [alphaSeq_def]; ring
    _ = a * (k : ℝ) ^ (2 * r - 1) - α * a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ q) := by
        rw [lyapA_mul_lyapB hk]; ring
    _ = _ := by rw [Real.rpow_sub hk_pos (2 * r - 1) q]

private lemma alphaSeq_mul_lyapB_sq_tikhSeq {α q c p r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α q k * lyapB r k ^ 2 * tikhSeq c p k =
      c * (k : ℝ) ^ (2 * r - p) - α * c * (k : ℝ) ^ (2 * r - p - q) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc alphaSeq α q k * lyapB r k ^ 2 * tikhSeq c p k
      = c * ((k : ℝ) ^ (2 * r) / (k : ℝ) ^ p) -
          α * c * ((k : ℝ) ^ (2 * r) / ((k : ℝ) ^ q * (k : ℝ) ^ p)) := by
        rw [alphaSeq_def, lyapB, tikhSeq_def, natCast_rpow_sq hk]; ring
    _ = _ := by
        rw [← Real.rpow_sub hk_pos (2 * r) p, ← Real.rpow_add hk_pos,
          ← Real.rpow_sub hk_pos (2 * r) (q + p), show 2 * r - (q + p) = 2 * r - p - q by ring]

private lemma alphaSeq_sq_mul_lyapB_sq {α q r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α q k ^ 2 * lyapB r k ^ 2 =
      (k : ℝ) ^ (2 * r) - 2 * α * (k : ℝ) ^ (2 * r - q) + α ^ 2 * (k : ℝ) ^ (2 * r - 2 * q) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [alphaSeq_def, lyapB, natCast_rpow_sq hk, sub_sq, div_pow, natCast_rpow_sq hk]
  calc _ = (k : ℝ) ^ (2 * r) - 2 * α * ((k : ℝ) ^ (2 * r) / (k : ℝ) ^ q) +
          α ^ 2 * ((k : ℝ) ^ (2 * r) / (k : ℝ) ^ (2 * q)) := by ring
    _ = _ := by rw [Real.rpow_sub hk_pos (2 * r) q, Real.rpow_sub hk_pos (2 * r) (2 * q)]

private lemma lyapA_le_lyapB_eventually {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ lyapA a r k ∧ lyapA a r k ≤ lyapB r k := by
  filter_upwards [eventually_ge_atTop (Nat.ceil a + 1)] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hak : a ≤ (k : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast (by omega : Nat.ceil a ≤ k))
  refine ⟨mul_nonneg ha (Real.rpow_nonneg hk_pos.le _), ?_⟩
  rw [lyapA, lyapB]
  calc a * (k : ℝ) ^ (r - 1) ≤ (k : ℝ) * (k : ℝ) ^ (r - 1) :=
        mul_le_mul_of_nonneg_right hak (Real.rpow_nonneg hk_pos.le _)
    _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (r - 1) := by rw [Real.rpow_one]
    _ = (k : ℝ) ^ r := by rw [← Real.rpow_add hk_pos]; congr 1; ring

private lemma lyapMu_asymptotics {lam : ℝ} (hlam : 0 < lam) (delta r a : ℝ) :
    (∀ᶠ k : ℕ in atTop, lam * (k : ℝ) ^ (2 * r + delta) ≤ lyapMu lam delta r a k) ∧
      lyapMu lam delta r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta) := by
  have hlim : Tendsto (fun k : ℕ ↦ lyapMu lam delta r a k / (k : ℝ) ^ (2 * r + delta))
      atTop (𝓝 (2 * lam)) := by
    have h0 := (tendsto_const_nhds (x := 2 * lam)).sub (tendsto_const_mul_rpow_div_zero
      (2 * a * lam) (by linarith : 2 * r + delta - 1 < 2 * r + delta))
    rw [sub_zero] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hne : (k : ℝ) ^ (2 * r + delta) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    simp only [lyapMu, lyapB, lyapA, stepSeq_def, natCast_rpow_sq hk, sub_mul, sub_div]
    have hp : (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * (k : ℝ) ^ delta =
        (k : ℝ) ^ (2 * r + delta - 1) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
    have ht1 : 2 * (k : ℝ) ^ (2 * r) * (lam * (k : ℝ) ^ delta) / (k : ℝ) ^ (2 * r + delta) =
        2 * lam := by
      rw [mul_assoc, mul_left_comm ((k : ℝ) ^ (2 * r)) lam, ← mul_assoc,
        ← Real.rpow_add hk_pos, mul_div_cancel_right₀ _ hne]
    rw [ht1, show 2 * (a * (k : ℝ) ^ (r - 1)) * (k : ℝ) ^ r * (lam * (k : ℝ) ^ delta) /
      (k : ℝ) ^ (2 * r + delta) = 2 * a * lam * ((k : ℝ) ^ (2 * r + delta - 1) /
        (k : ℝ) ^ (2 * r + delta)) by rw [← hp]; ring]
  have ⟨hge, hbig⟩ :=
    eventually_ge_and_isBigO_of_tendsto_div_rpow (by positivity : 0 < 2 * lam) hlim
  exact ⟨hge.mono fun _ h ↦ by linarith, hbig⟩

private lemma lyapM_lower_bound {lam delta r a : ℝ} (hlam : 0 < lam) (hr : 1 / 2 < r)
    (hδ : 0 ≤ delta) {k : ℕ} (hk : 2 ≤ k) :
    2 * lam * (a - (2 * r + delta)) * (k : ℝ) ^ (2 * r + delta - 1) ≤ lyapM lam delta r a k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmvt : (k : ℝ) ^ (2 * r + delta) - (2 * r + delta) * (k : ℝ) ^ (2 * r + delta - 1) ≤
      ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
      rpow_sub_one_ge_of_one_le (Nat.one_le_cast.mpr (by omega : 1 ≤ k)) (by linarith)
  have heq : lyapM lam delta r a k = 2 * lam * (((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) -
      (k : ℝ) ^ (2 * r + delta) + a * (k : ℝ) ^ (2 * r + delta - 1)) := by
    simp only [lyapM, lyapB, lyapA, stepSeq_def, natCast_rpow_sq (by omega : 1 ≤ k - 1),
      natCast_rpow_sq (by omega : 1 ≤ k)]
    rw [show ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) =
        ((k - 1 : ℕ) : ℝ) ^ (2 * r) * ((k - 1 : ℕ) : ℝ) ^ delta by rw [← Real.rpow_add hk1_pos],
      show (k : ℝ) ^ (2 * r + delta) = (k : ℝ) ^ (2 * r) * (k : ℝ) ^ delta by
        rw [← Real.rpow_add hk_pos],
      show (k : ℝ) ^ (2 * r + delta - 1) = (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * (k : ℝ) ^ delta by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring]; ring
  rw [heq]; nlinarith [hlam.le]

private lemma lyapNu_asymptotics {α q r a : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hr1 : r ≤ (q + 1) / 2) (ha : 0 < a) (hq_one : q = 1 → 3 < α ∧ a < α - 1) :
    ∃ C > 0, (∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (2 * r - 1 - q) ≤ lyapNu α q r a k) ∧
      lyapNu α q r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q) := by
  have hrew : ∀ᶠ k : ℕ in atTop, lyapNu α q r a k / (k : ℝ) ^ (2 * r - 1 - q) =
      -a * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) - (k : ℝ) ^ (2 * r - 1)) /
          (k : ℝ) ^ (2 * r - 1 - q)) +
        α * a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - 1 - q)) -
        a ^ 2 * ((k : ℝ) ^ (2 * r - 2) / (k : ℝ) ^ (2 * r - 1 - q)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hsq : lyapA a r k ^ 2 = a ^ 2 * (k : ℝ) ^ (2 * r - 2) := by
      rw [lyapA, mul_pow, natCast_rpow_sq hk]; congr 2; ring
    rw [lyapNu, neg_mul, neg_mul, alphaSeq_mul_lyapAB (by omega : 1 ≤ k + 1),
      lyapA_mul_lyapB hk, hsq, sub_div, add_div]; ring
  have h2 : Tendsto (fun k : ℕ ↦ α * a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) /
      (k : ℝ) ^ (2 * r - 1 - q))) atTop (𝓝 (α * a)) := by
    simpa only [mul_one] using (tendsto_natCast_succ_div_rpow_one _).const_mul (α * a)
  rcases hq1.eq_or_lt with rfl | hq_lt
  · have ⟨_, ha_lt⟩ := hq_one rfl
    have hL : 0 < a * (α + 1 - 2 * r - a) := mul_pos ha (by linarith)
    have h3 : Tendsto (fun k : ℕ ↦ a ^ 2 * ((k : ℝ) ^ (2 * r - 2) /
        (k : ℝ) ^ (2 * r - 1 - 1))) atTop (𝓝 (a ^ 2)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
        dsimp only; rw [show (2 * r - 1 - 1 : ℝ) = 2 * r - 2 by ring,
          div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
    have hsum := (((tendsto_natCast_succ_sub_rpow_div (2 * r - 1)).congr fun _ ↦ by
      congr 2).const_mul (-a) |>.add h2).sub h3
    rw [show -a * (2 * r - 1) + α * a - a ^ 2 = a * (α + 1 - 2 * r - a) by ring] at hsum
    have ⟨hge, hbig⟩ := eventually_ge_and_isBigO_of_tendsto_div_rpow hL
      (hsum.congr' (hrew.mono fun _ h ↦ h.symm))
    exact ⟨a * (α + 1 - 2 * r - a) / 2, half_pos hL, hge, hbig⟩
  · have hL : 0 < α * a := mul_pos hα ha
    have hsum := ((tendsto_natCast_succ_sub_rpow_div_of_gt (-a)
      (by linarith : (2 * r - 1) - 1 < 2 * r - 1 - q)).add h2).sub
      (tendsto_const_mul_rpow_div_zero (a ^ 2) (by linarith : 2 * r - 2 < 2 * r - 1 - q))
    rw [zero_add, sub_zero] at hsum
    have ⟨hge, hbig⟩ := eventually_ge_and_isBigO_of_tendsto_div_rpow hL
      (hsum.congr' (hrew.mono fun _ h ↦ h.symm))
    exact ⟨α * a / 2, half_pos hL, hge, hbig⟩

private lemma lyapSigma_asymptotics {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (α p r : ℝ) :
    (∀ᶠ k : ℕ in atTop, (c / 2) * (k : ℝ) ^ (2 * r - p) ≤ lyapSigma α q c p r k) ∧
      lyapSigma α q c p r =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - p) := by
  have hα_lim : Tendsto (fun k : ℕ ↦ alphaSeq α q (k + 1)) atTop (𝓝 1) :=
    (tendsto_alphaSeq_one α hq).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k : ℕ ↦ lyapSigma α q c p r k / (k : ℝ) ^ (2 * r - p))
      atTop (𝓝 c) := by
    have hmul := (hα_lim.const_mul c).mul (tendsto_natCast_succ_div_rpow_one (2 * r - p))
    rw [mul_one, mul_one] at hmul
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [lyapSigma, lyapB, tikhSeq_def, natCast_rpow_sq (by omega : 1 ≤ k + 1)]
    rw [Real.rpow_sub hk1_pos (2 * r) p]; ring
  exact eventually_ge_and_isBigO_of_tendsto_div_rpow hc hlim

private lemma lyapEta_lower_bound {α q c p r a : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hqp : q < p) (hr1 : r ≤ (q + 1) / 2) (hq_one : q = 1 → 3 < α ∧ a < α - 1) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (2 * r - q) ≤ lyapEta α q c p r a k := by
  have hrew : ∀ᶠ k : ℕ in atTop, lyapEta α q c p r a k / (k : ℝ) ^ (2 * r - q) =
      ((((k - 1 : ℕ) : ℝ) ^ (2 * r) - (k : ℝ) ^ (2 * r)) / (k : ℝ) ^ (2 * r - q)) + 2 * α -
        a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q)) -
        a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
          ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q)) -
        α ^ 2 * ((k : ℝ) ^ (2 * r - 2 * q) / (k : ℝ) ^ (2 * r - q)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - q)) +
        c * ((k : ℝ) ^ (2 * r - p) / (k : ℝ) ^ (2 * r - q)) -
        α * c * ((k : ℝ) ^ (2 * r - p - q) / (k : ℝ) ^ (2 * r - q)) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hr_ne : (k : ℝ) ^ (2 * r - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    have hdiv_q : (k : ℝ) ^ (2 * r - q) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    rw [lyapEta, alphaSeq_sq_mul_lyapB_sq (by omega), alphaSeq_mul_lyapAB (by omega),
      alphaSeq_mul_lyapB_sq_tikhSeq (by omega), lyapA_mul_lyapB (by omega : 1 ≤ k - 1),
      lyapB, natCast_rpow_sq (by omega : 1 ≤ k - 1)]
    field_simp [hr_ne, hdiv_q]; ring
  have h5 := tendsto_const_mul_rpow_div_zero (α ^ 2) (by linarith : 2 * r - 2 * q < 2 * r - q)
  have h6 := tendsto_const_mul_rpow_div_zero (α * a) (by linarith : 2 * r - 1 - q < 2 * r - q)
  have h7 := tendsto_const_mul_rpow_div_zero c (by linarith : 2 * r - p < 2 * r - q)
  have h8 := tendsto_const_mul_rpow_div_zero (α * c) (by linarith : 2 * r - p - q < 2 * r - q)
  rcases hq1.eq_or_lt with rfl | hq_lt
  · have ⟨_, ha_lt⟩ := hq_one rfl; have hL : 0 < 2 * α - 2 * r - 2 * a := by linarith
    have h3 : Tendsto (fun k : ℕ ↦ a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)))
        atTop (𝓝 a) := tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      dsimp only; rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
    have h4 : Tendsto (fun k : ℕ ↦ a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
        ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1))) atTop (𝓝 a) := by
      simpa only [mul_one] using
        ((tendsto_natCast_pred_div_rpow_one (2 * r - 1)).const_mul a).congr'
          ((eventually_ge_atTop 1).mono fun k hk ↦ by
            rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
    have htot := (((((((tendsto_natCast_pred_sub_rpow_div (2 * r)).add
      (tendsto_const_nhds (x := 2 * α))).sub h3).sub h4).sub h5).add h6).add h7).sub h8
    rw [show -(2 * r) + 2 * α - a - a - 0 + 0 + 0 - 0 = 2 * α - 2 * r - 2 * a by ring] at htot
    exact ⟨_, half_pos hL, (eventually_ge_and_isBigO_of_tendsto_div_rpow hL
      (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1⟩
  · have hL : 0 < 2 * α := by positivity
    have h1 := ((isBigO_natCast_pred_sub_rpow (2 * r)).trans_isLittleO
      (isLittleO_natCast_rpow_of_lt (by linarith : 2 * r - 1 < 2 * r - q))).tendsto_div_nhds_zero
    have h3 := tendsto_const_mul_rpow_div_zero a (by linarith : 2 * r - 1 < 2 * r - q)
    have h4 : Tendsto (fun k : ℕ ↦ a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
        ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q))) atTop (𝓝 0) := by
      simpa only [mul_one, mul_zero] using ((tendsto_natCast_pred_div_rpow_one
        (2 * r - 1)).const_mul a).mul
        ((isLittleO_natCast_rpow_of_lt (by linarith : 2 * r - 1 < 2 * r - q)).tendsto_div_nhds_zero)
    have htot := ((((((h1.add (tendsto_const_nhds (x := 2 * α))).sub h3).sub h4).sub h5).add
      h6).add h7).sub h8
    rw [show 0 + 2 * α - 0 - 0 - 0 + 0 + 0 - 0 = 2 * α by ring] at htot
    exact ⟨_, half_pos hL, (eventually_ge_and_isBigO_of_tendsto_div_rpow hL
      (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1⟩

private lemma lyapS_asymptotics {c q p delta r a : ℝ} (hc : 0 < c) (hq : 0 < q) (hp : 1 < p)
    (hδ : 0 ≤ delta) (ha : 2 * r + delta < a) (α : ℝ) :
    ∃ C > 0, (∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (2 * r - 1 - p) ≤ lyapS α q c p r a k) ∧
      lyapS α q c p r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - p) := by
  have hL : 0 < c * (a - 2 * r + p) := mul_pos hc (by linarith)
  have hrew : ∀ᶠ k : ℕ in atTop, lyapS α q c p r a k / (k : ℝ) ^ (2 * r - 1 - p) =
      a * c - c * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - p) - (k : ℝ) ^ (2 * r - p)) /
          (k : ℝ) ^ (2 * r - p - 1)) +
        α * c * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - q - p) - (k : ℝ) ^ (2 * r - q - p)) /
          (k : ℝ) ^ (2 * r - 1 - p)) -
        c ^ 2 * ((k : ℝ) ^ (2 * r - 2 * p) / (k : ℝ) ^ (2 * r - 1 - p)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsq : lyapB r k ^ 2 * tikhSeq c p k ^ 2 = c ^ 2 * (k : ℝ) ^ (2 * r - 2 * p) := by
      rw [lyapB, tikhSeq_def, natCast_rpow_sq hk, div_pow, natCast_rpow_sq hk, mul_div_assoc',
        mul_comm _ (c ^ 2), mul_div_assoc, ← Real.rpow_sub hk_pos]
    rw [lyapS, hsq, alphaSeq_mul_lyapB_sq_tikhSeq (by omega : 1 ≤ k + 1),
      alphaSeq_mul_lyapB_sq_tikhSeq hk, lyapA_mul_lyapB_mul_tikhSeq hk,
      show 2 * r - p - q = 2 * r - q - p by ring, show 2 * r - p - 1 = 2 * r - 1 - p by ring]
    field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']; ring
  have htot := (((tendsto_const_nhds (x := a * c)).sub
    ((tendsto_natCast_succ_sub_rpow_div (2 * r - p)).const_mul c)).add
    (tendsto_natCast_succ_sub_rpow_div_of_gt (α * c)
      (by linarith : 2 * r - q - p - 1 < 2 * r - 1 - p))).sub
    (tendsto_const_mul_rpow_div_zero (c ^ 2) (by linarith : 2 * r - 2 * p < 2 * r - 1 - p))
  rw [show a * c - c * (2 * r - p) + 0 - 0 = c * (a - 2 * r + p) by ring] at htot
  have ⟨hge, hbig⟩ :=
    eventually_ge_and_isBigO_of_tendsto_div_rpow hL (htot.congr' (hrew.mono fun _ h ↦ h.symm))
  exact ⟨c * (a - 2 * r + p) / 2, half_pos hL, hge, hbig⟩

private lemma lyapB_stepSeq_sq_lower_bound {lam : ℝ} (hlam : 0 < lam) (delta r : ℝ) :
    ∀ᶠ k : ℕ in atTop, (lam ^ 2 / 2) * (k : ℝ) ^ (2 * r + 2 * delta) ≤
      lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 := by
  have hlim : Tendsto (fun k : ℕ ↦ lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 /
      (k : ℝ) ^ (2 * r + 2 * delta)) atTop (𝓝 (lam ^ 2)) := by
    have hm := (tendsto_natCast_pred_div_rpow_one (2 * r + 2 * delta)).const_mul (lam ^ 2)
    rw [mul_one] at hm
    refine hm.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    simp only [lyapB, stepSeq_def, mul_pow, natCast_rpow_sq (by omega : 1 ≤ k - 1)]
    rw [mul_left_comm (((k - 1 : ℕ) : ℝ) ^ (2 * r)) (lam ^ 2),
      ← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; ring
  exact (eventually_ge_and_isBigO_of_tendsto_div_rpow (sq_pos_of_pos hlam) hlim).1

private lemma lyapN_eq {α q c p r a : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    lyapN α q c p r a k =
      a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) + ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) -
          2 * (k : ℝ) ^ (2 * r - 1)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - q) - ((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q)) +
        a * c * (k : ℝ) ^ (2 * r - 1 - p) := by
  rw [lyapN, alphaSeq_mul_lyapAB (by omega : 1 ≤ k), alphaSeq_mul_lyapAB (by omega : 1 ≤ k + 1),
    lyapA_mul_lyapB_mul_tikhSeq (by omega : 1 ≤ k), lyapA_mul_lyapB (by omega : 1 ≤ k - 1),
    lyapA_mul_lyapB (by omega : 1 ≤ k)]; ring

private lemma lyapN_nonneg_of_conv_one {α q c p a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hparam : (0 < q ∧ q < 1 ∧ q + 1 < p ∧ p ≤ 2 ∧ (p = 2 → q * (1 - q) < c)) ∨
      (q = 1 ∧ 2 < p)) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ lyapN α q c p ((q + 1) / 2) a k := by
  rcases hparam with ⟨_, _, _, hp2, hp_eq⟩ | ⟨rfl, _⟩
  · have hrew : ∀ᶠ k : ℕ in atTop, lyapN α q c p ((q + 1) / 2) a k / (k : ℝ) ^ (q - p) =
        a * ((((k + 1 : ℕ) : ℝ) ^ q + ((k - 1 : ℕ) : ℝ) ^ q - 2 * (k : ℝ) ^ q) /
          (k : ℝ) ^ (q - p)) + a * c := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      rw [lyapN_eq hk, show 2 * ((q + 1) / 2) - 1 - p = q - p by ring,
        show 2 * ((q + 1) / 2) - 1 = q by ring, sub_self]
      simp only [Real.rpow_zero, sub_self, mul_zero, add_zero, add_div, mul_div_assoc]
      rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne', mul_one]
    rcases hp2.eq_or_lt with rfl | hp_lt
    · have hL : 0 < a * (c - q * (1 - q)) := mul_pos ha (by linarith [hp_eq rfl])
      have htot := ((tendsto_natCast_second_diff_rpow_div q).const_mul a).add
        (tendsto_const_nhds (x := a * c))
      rw [show a * (q * (q - 1)) + a * c = a * (c - q * (1 - q)) by ring] at htot
      exact (eventually_ge_and_isBigO_of_tendsto_div_rpow hL
        (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1.mono fun _ ↦ le_trans (by positivity)
    · have hL : 0 < a * c := mul_pos ha hc
      have htot := (tendsto_natCast_second_diff_rpow_div_of_gt a
        (by linarith : q - 2 < q - p)).add (tendsto_const_nhds (x := a * c))
      rw [zero_add] at htot
      exact (eventually_ge_and_isBigO_of_tendsto_div_rpow hL
        (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1.mono fun _ ↦ le_trans (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [lyapN_eq hk, show (2 * ((1 + 1 : ℝ) / 2) - 1 : ℝ) = 1 by ring, show (1 - 1 : ℝ) = 0 by ring]
    simp only [Real.rpow_one, Real.rpow_zero, sub_self, mul_zero, add_zero]
    rw [show ((k + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) - 2 * (k : ℝ) = 0 by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      mul_zero, zero_add]
    positivity

private lemma lyapN_lower_bound_of_conv_two {α q c p r a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hr : r < (q + 1) / 2) (hparam : (0 < α ∧ 0 < q ∧ q < 1) ∨ (3 < α ∧ q = 1)) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (2 * r - 2 - q) ≤ lyapN α q c p r a k := by
  have hlower : ∀ᶠ k : ℕ in atTop,
      (a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) + ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) -
          2 * (k : ℝ) ^ (2 * r - 1)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - q) - ((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q))) ≤
      lyapN α q c p r a k := (eventually_ge_atTop 2).mono fun k hk ↦ by
    rw [lyapN_eq hk]
    linarith [mul_nonneg (mul_nonneg ha.le hc.le)
      (Real.rpow_nonneg (Nat.cast_nonneg k) (2 * r - 1 - p))]
  rcases hparam with ⟨hα, _, _⟩ | ⟨hα, rfl⟩
  · have hL : 0 < α * a * (1 + q - 2 * r) := mul_pos (mul_pos hα ha) (by linarith)
    have h2 : Tendsto (fun k : ℕ ↦ -(α * a) * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) -
        (k : ℝ) ^ (2 * r - 1 - q)) / (k : ℝ) ^ (2 * r - 2 - q)))
        atTop (𝓝 (-(α * a) * (2 * r - 1 - q))) :=
      ((tendsto_natCast_succ_sub_rpow_div (2 * r - 1 - q)).const_mul (-(α * a))).congr fun _ ↦ by
        rw [show 2 * r - 1 - q - 1 = 2 * r - 2 - q by ring]
    have htot := (tendsto_natCast_second_diff_rpow_div_of_gt a
      (by linarith : (2 * r - 1) - 2 < 2 * r - 2 - q)).add h2
    rw [show 0 + -(α * a) * (2 * r - 1 - q) = α * a * (1 + q - 2 * r) by ring] at htot
    obtain ⟨hge, -⟩ := eventually_ge_and_isBigO_of_tendsto_div_rpow (γ := 2 * r - 2 - q)
      (g := fun k : ℕ ↦ a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) +
        ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - 2 * (k : ℝ) ^ (2 * r - 1)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - q) - ((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q)))
      hL (htot.congr fun _ ↦ by simp only [add_div]; ring)
    exact ⟨_, half_pos hL, hge.mp (hlower.mono fun _ h1 h2 ↦ h2.trans h1)⟩
  · have hL : 0 < a * (2 - 2 * r) * (α + 1 - 2 * r) :=
      mul_pos (mul_pos ha (by linarith)) (by linarith)
    have h1 : Tendsto (fun k : ℕ ↦ a * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) +
        ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - 2 * (k : ℝ) ^ (2 * r - 1)) /
        (k : ℝ) ^ (2 * r - 2 - 1))) atTop (𝓝 (a * ((2 * r - 1) * (2 * r - 2)))) := by
      have hm := (tendsto_natCast_second_diff_rpow_div (2 * r - 1)).const_mul a
      rw [show (2 * r - 1 - 1 : ℝ) = 2 * r - 2 by ring] at hm
      exact hm.congr fun _ ↦ by congr 3; ring
    have h2 : Tendsto (fun k : ℕ ↦ -(α * a) * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - 1) -
        (k : ℝ) ^ (2 * r - 1 - 1)) / (k : ℝ) ^ (2 * r - 2 - 1)))
        atTop (𝓝 (-(α * a) * (2 * r - 2))) :=
      ((tendsto_natCast_succ_sub_rpow_div (2 * r - 2)).const_mul (-(α * a))).congr fun _ ↦ by
        rw [show (2 * r - 1 - 1 : ℝ) = 2 * r - 2 by ring]
    have htot := h1.add h2
    rw [show a * ((2 * r - 1) * (2 * r - 2)) + -(α * a) * (2 * r - 2) =
        a * (2 - 2 * r) * (α + 1 - 2 * r) by ring] at htot
    obtain ⟨hge, -⟩ := eventually_ge_and_isBigO_of_tendsto_div_rpow (γ := 2 * r - 2 - 1)
      (g := fun k : ℕ ↦ a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) +
        ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) - 2 * (k : ℝ) ^ (2 * r - 1)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - 1) - ((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - 1)))
      hL (htot.congr fun _ ↦ by simp only [add_div]; ring)
    exact ⟨_, half_pos hL, hge.mp (hlower.mono fun _ h1 h2 ↦ h2.trans h1)⟩

private lemma lyapN_nonneg_of_bounded {α q c p r a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hq1 : q < 1) (hpq : p < q + 1) : ∀ᶠ k : ℕ in atTop, 0 ≤ lyapN α q c p r a k := by
  have hL : 0 < a * c := mul_pos ha hc
  have hlim : Tendsto (fun k : ℕ ↦ lyapN α q c p r a k / (k : ℝ) ^ (2 * r - 1 - p))
      atTop (𝓝 (a * c)) := by
    have htot := ((tendsto_natCast_second_diff_rpow_div_of_gt a
      (by linarith : (2 * r - 1) - 2 < 2 * r - 1 - p)).add
      (tendsto_natCast_succ_sub_rpow_div_of_gt (-(α * a))
        (by linarith : (2 * r - 1 - q) - 1 < 2 * r - 1 - p))).add
      (tendsto_const_nhds (x := a * c))
    rw [zero_add, zero_add] at htot
    refine htot.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [lyapN_eq hk, add_div, add_div, mul_div_assoc (a * c),
      div_self (Real.rpow_pos_of_pos hk_pos _).ne', mul_one]; ring
  exact (eventually_ge_and_isBigO_of_tendsto_div_rpow hL hlim).1.mono fun k hk ↦
    (mul_nonneg (half_pos hL).le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hk

end CoefficientAsymptotics

/-! ### 3. Energy summary and main convergence, weak convergence, and boundedness theorems -/

section EnergySummary

private lemma sum_Icc_sub_eq (E : ℕ → ℝ) {K m : ℕ} (hm : K ≤ m) :
    ∑ k ∈ Finset.Icc K m, (E (k + 1) - E k) = E (m + 1) - E K := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; ring

private lemma norm_add_three_sq_le {H : Type*} [SeminormedAddCommGroup H] (v1 v2 v3 : H) :
    ‖v1 + v2 + v3‖ ^ 2 ≤ 3 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2 + ‖v3‖ ^ 2) := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (v1 + v2) v3).trans
    (add_le_add (norm_add_le v1 v2) le_rfl)) 2
  nlinarith [sq_nonneg (‖v1‖ - ‖v2‖), sq_nonneg (‖v2‖ - ‖v3‖), sq_nonneg (‖v3‖ - ‖v1‖)]

private lemma tendsto_zero_of_norm_sq_tendsto_zero {H : Type*} [NormedAddCommGroup H] {g : ℕ → H}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ᶠ k : ℕ in atTop, ‖g k‖ ^ 2 ≤ b k) :
    Tendsto g atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsq := squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hle hb
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma summable_of_eventually_nonneg_le {f g : ℕ → ℝ} (hg : Summable g)
    (hf : ∀ᶠ k : ℕ in atTop, 0 ≤ f k ∧ f k ≤ g k) : Summable f :=
  Summable.of_norm_bounded_eventually_nat hg.norm (hf.mono fun _ ⟨h0, hle⟩ ↦ by
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)

private lemma summable_rpow_shift_add_one {a : ℕ → ℝ} {γ : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * a k)) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * a (k + 1)) := by
  obtain ⟨C, hC⟩ := (isBigO_natCast_rpow_add 1 γ).bound
  refine Summable.of_norm_bounded_eventually_nat (((summable_nat_add_iff 1).mpr hsum).mul_left
    (max C 0)) ?_
  filter_upwards [eventually_ge_atTop 1, hC] with k _ hCk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hCk
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (ha (k + 1)))]
  calc (k : ℝ) ^ γ * a (k + 1) ≤ (C * ((k + 1 : ℕ) : ℝ) ^ γ) * a (k + 1) :=
        mul_le_mul_of_nonneg_right hCk (ha (k + 1))
    _ ≤ max C 0 * (((k + 1 : ℕ) : ℝ) ^ γ * a (k + 1)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left C 0)
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha (k + 1)))

private lemma inv_mul_rpow_smul_norm_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (hk : 1 ≤ k) {c0 : ℝ} (hc0 : 0 ≤ c0) {e0 e1 : ℝ} (hle : 2 * e0 - 1 ≤ e1) (v : H) :
    (k : ℝ)⁻¹ * ‖(c0 * (k : ℝ) ^ e0) • v‖ ^ 2 ≤ c0 ^ 2 * ((k : ℝ) ^ e1 * ‖v‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hk_pos.le _)), mul_pow,
    mul_pow, natCast_rpow_sq hk, ← Real.rpow_neg_one k]
  have hpow : (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (2 * e0) = (k : ℝ) ^ (2 * e0 - 1) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hcmp := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hle
  calc (k : ℝ) ^ (-1 : ℝ) * (c0 ^ 2 * (k : ℝ) ^ (2 * e0) * ‖v‖ ^ 2)
      = c0 ^ 2 * ((k : ℝ) ^ (2 * e0 - 1) * ‖v‖ ^ 2) := by rw [← hpow]; ring
    _ ≤ c0 ^ 2 * ((k : ℝ) ^ e1 * ‖v‖ ^ 2) := by gcongr

private lemma lyap_common_setup {α q c p lam delta r : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (hp1 : 1 < p) (hqp : q < p) (hδ : 0 ≤ delta)
    (hc : 0 < c) (hlam : 0 < lam) (hr0 : 1 / 2 < r) (hr1 : r ≤ (q + 1) / 2)
    (hq_one : q = 1 → 3 < α ∧ 2 * r + delta < α - 1) :
    let a := if q = 1 then ((2 * r + delta) + (α - 1)) / 2 else 2 * r + delta + 1
    ∃ c_nu c_eta c_s : ℝ, 0 < a ∧ 2 * r + delta < a ∧ 0 < c_nu ∧ 0 < c_eta ∧ 0 < c_s ∧
      (lyapMu lam delta r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta)) ∧
      (lyapNu α q r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q)) ∧
      (lyapSigma α q c p r =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - p)) ∧
      ∀ᶠ k : ℕ in atTop,
        3 ≤ k ∧ 0 ≤ lyapA a r (k - 1) ∧ lyapA a r (k - 1) ≤ lyapB r (k - 1) ∧
        0 ≤ lyapMu lam delta r a (k - 1) ∧ 0 ≤ lyapNu α q r a (k - 1) ∧
        0 ≤ lyapSigma α q c p r (k - 1) ∧
        2 * lam * (a - (2 * r + delta)) * (k : ℝ) ^ (2 * r + delta - 1) ≤ lyapM lam delta r a k ∧
        c_eta * (k : ℝ) ^ (2 * r - q) ≤ lyapEta α q c p r a k ∧
        (lam ^ 2 / 2) * (k : ℝ) ^ (2 * r + 2 * delta) ≤
          lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 ∧
        c_s * (k : ℝ) ^ (2 * r - 1 - p) ≤ lyapS α q c p r a k ∧
        lam * (k : ℝ) ^ (2 * r + delta) ≤ lyapMu lam delta r a k ∧
        c_nu * (k : ℝ) ^ (2 * r - 1 - q) ≤ lyapNu α q r a k ∧
        (c / 2) * (k : ℝ) ^ (2 * r - p) ≤ lyapSigma α q c p r k := by
  intro a
  have ha_gt : 2 * r + delta < a := by
    dsimp only [a]; split_ifs with hq_eq
    · linarith [(hq_one hq_eq).2]
    · linarith
  have ha0 : 0 < a := by linarith
  have hq_one_a : q = 1 → 3 < α ∧ a < α - 1 := fun hq_eq ↦ by
    refine ⟨(hq_one hq_eq).1, ?_⟩
    dsimp only [a]; simp only [hq_eq, ↓reduceIte]; linarith [(hq_one hq_eq).2]
  have ⟨hμ_ge, hμ_bigO⟩ := lyapMu_asymptotics hlam delta r a
  obtain ⟨c_nu, hc_nu, hν_ge, hν_bigO⟩ := lyapNu_asymptotics hα hq0 hq1 hr1 ha0 hq_one_a
  have ⟨hσ_ge, hσ_bigO⟩ := lyapSigma_asymptotics hc hq0 α p r
  obtain ⟨c_eta, hc_eta, hη_ge⟩ := lyapEta_lower_bound hα hq0 hq1 hqp hr1 hq_one_a
  obtain ⟨c_s, hc_s, hs_ge, _⟩ := lyapS_asymptotics hc hq0 hp1 hδ ha_gt α
  refine ⟨c_nu, c_eta, c_s, ha0, ha_gt, hc_nu, hc_eta, hc_s, hμ_bigO, hν_bigO, hσ_bigO, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_sub_atTop_nat 1).eventually (lyapA_le_lyapB_eventually ha0.le r),
    (tendsto_sub_atTop_nat 1).eventually hμ_ge, (tendsto_sub_atTop_nat 1).eventually hν_ge,
    (tendsto_sub_atTop_nat 1).eventually hσ_ge, hη_ge,
    lyapB_stepSeq_sq_lower_bound hlam delta r, hs_ge, hμ_ge, hν_ge, hσ_ge]
    with k hk3 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11
  exact ⟨hk3, h1.1, h1.2, le_trans (by positivity) h2, le_trans (by positivity) h3,
    le_trans (by positivity) h4, lyapM_lower_bound hlam hr0 hδ (by omega),
    h5, h6, h8, h9, h10, h11⟩

private lemma lyap_energy_summary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q c p lam delta r a : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (ha0 : 0 < a) (h2rp : 2 * r - 1 - p < -1)
    {c_m c_eta c_u c_s : ℝ} (hcm : 0 < c_m) (hceta : 0 < c_eta) (hcu : 0 < c_u) (hcs : 0 < c_s)
    (x₀ x₁ : H) {K : ℕ} (hK3 : 3 ≤ K)
    (hcoeff : ∀ k ≥ K,
      0 ≤ lyapA a r (k - 1) ∧ lyapA a r (k - 1) ≤ lyapB r (k - 1) ∧
      0 ≤ lyapMu lam delta r a (k - 1) ∧ 0 ≤ lyapNu α q r a (k - 1) ∧
      0 ≤ lyapSigma α q c p r (k - 1) ∧
      c_m * (k : ℝ) ^ (2 * r + delta - 1) ≤ lyapM lam delta r a k ∧
      c_eta * (k : ℝ) ^ (2 * r - q) ≤ lyapEta α q c p r a k ∧
      c_u * (k : ℝ) ^ (2 * r + 2 * delta) ≤
        lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 ∧
      0 ≤ lyapN α q c p r a k ∧ c_s * (k : ℝ) ^ (2 * r - 1 - p) ≤ lyapS α q c p r a k) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (lyapE f α q c p lam delta r a x₀ x₁ xStar) atTop (𝓝 L)) ∧
      (∃ C₁ : ℝ, ∀ k ≥ K, lyapE f α q c p lam delta r a x₀ x₁ xStar k ≤ C₁) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (2 * r + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * r - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * r + 2 * delta) * ‖u k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ lyapN α q c p r a k * ‖x k - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - p) * ‖x k‖ ^ 2) := by
  intro x u; let E := lyapE f α q c p lam delta r a x₀ x₁ xStar
  let t1 : ℕ → ℝ := fun k ↦
    c_m * (k : ℝ) ^ (2 * r + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)
  let t2 : ℕ → ℝ := fun k ↦ c_eta * (k : ℝ) ^ (2 * r - q) * ‖x k - x (k - 1)‖ ^ 2
  let t3 : ℕ → ℝ := fun k ↦ c_u * (k : ℝ) ^ (2 * r + 2 * delta) * ‖u k‖ ^ 2
  let t4 : ℕ → ℝ := fun k ↦ lyapN α q c p r a k * ‖x k - xStar‖ ^ 2
  let t5 : ℕ → ℝ := fun k ↦ c_s * (k : ℝ) ^ (2 * r - 1 - p) * ‖x k‖ ^ 2
  have hE_nn : ∀ k ≥ K, 0 ≤ E k := fun k hk ↦ by
    have hc_k := hcoeff k hk
    have hf_k := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
      (by omega : 2 ≤ k - 1)).2
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc_k.2.2.1 hf_k) (sq_nonneg _))
      (mul_nonneg hc_k.2.2.2.1 (sq_nonneg _))) (mul_nonneg hc_k.2.2.2.2.1 (sq_nonneg _))
  have ht_nn : ∀ k ≥ K, 0 ≤ t1 k ∧ 0 ≤ t2 k ∧ 0 ≤ t3 k ∧ 0 ≤ t4 k ∧ 0 ≤ t5 k := fun k hk ↦
    ⟨mul_nonneg (mul_nonneg hcm.le (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k)).2,
      by positivity, by positivity, mul_nonneg (hcoeff k hk).2.2.2.2.2.2.2.2.1 (sq_nonneg _),
      by positivity⟩
  let ω : ℕ → ℝ := fun k ↦ a * c * ‖xStar‖ ^ 2 * (k : ℝ) ^ (2 * r - 1 - p)
  have hω_nn : ∀ k : ℕ, 0 ≤ ω k := fun k ↦ by positivity
  have hω_sum : Summable ω := (Real.summable_nat_rpow.mpr h2rp).mul_left (a * c * ‖xStar‖ ^ 2)
  have hstep_all : ∀ k ≥ K, E (k + 1) - E k + (t1 k + t2 k + t3 k + t4 k + t5 k) ≤ ω k :=
    fun k hk ↦ by
      have hc_k := hcoeff k hk
      have hf_k := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k)).2
      have hE_le := lyapE_step_le hf_prop hf_conv hf_lsc hxStar (α := α) (q := q) (c := c) (p := p)
        (delta := delta) (r := r) (a := a) hlam x₀ x₁ (by omega : 3 ≤ k) hc_k.1 hc_k.2.1
      dsimp only [t1, t2, t3, t4, t5, ω]
      linarith [hE_le, mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.1 hf_k,
        mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.2.1 (sq_nonneg ‖x k - x (k - 1)‖),
        mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.2.2.1 (sq_nonneg ‖u k‖),
        mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.2.2.2.2 (sq_nonneg ‖x k‖)]
  have hdiff_le : ∀ m : ℕ, E (m + K + 1) - E (m + K) ≤ ω (m + K) := fun m ↦ by
    have ht := ht_nn (m + K) (Nat.le_add_left K m)
    linarith [hstep_all (m + K) (Nat.le_add_left K m)]
  obtain ⟨L, hL0, hLlim⟩ := (tendsto_of_diff_le_summable (a := fun m ↦ E (m + K))
    (ω := fun m ↦ ω (m + K)) (K := 0) (fun m ↦ hE_nn (m + K) (Nat.le_add_left K m))
    (fun m _ ↦ by simpa only [Nat.add_right_comm] using hdiff_le m)
    ((summable_nat_add_iff K).mpr hω_sum)).2
  have hC1 : ∃ C₁ : ℝ, ∀ k ≥ K, E k ≤ C₁ := ⟨E K + ∑' k : ℕ, ω k, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have htel : E (K + m) - E K = ∑ j ∈ Finset.range m, (E (j + K + 1) - E (j + K)) := by
      simpa only [zero_add, add_comm m K, Nat.add_right_comm] using
        (Finset.sum_range_sub (fun j ↦ E (j + K)) m).symm
    have hω_le : ∑ j ∈ Finset.range m, ω (j + K) ≤ ∑' k : ℕ, ω k := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' ω 0 m K, Nat.zero_add]
      exact hω_sum.sum_le_tsum (Finset.Ico K (m + K)) fun k _ ↦ hω_nn k
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) ↦ hdiff_le j]⟩
  have hsum_combo : Summable (fun k ↦ t1 k + t2 k + t3 k + t4 k + t5 k) :=
    summable_of_eventually_nonneg_of_sum_Icc_le (K := K) (C := E K + ∑' k : ℕ, ω k)
      (fun k hk ↦ by have := ht_nn k hk; linarith) fun n ↦ by
        by_cases hn : n < K
        · rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]
          exact add_nonneg (hE_nn K le_rfl) (tsum_nonneg hω_nn)
        · have hsub : ∑ k ∈ Finset.Icc K n, (t1 k + t2 k + t3 k + t4 k + t5 k) ≤
              ∑ k ∈ Finset.Icc K n, ω k - ∑ k ∈ Finset.Icc K n, (E (k + 1) - E k) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun k hk ↦ by linarith [hstep_all k (Finset.mem_Icc.mp hk).1]
          linarith [sum_Icc_sub_eq E (Nat.le_of_not_lt hn), hE_nn (n + 1) (by omega),
            hω_sum.sum_le_tsum (Finset.Icc K n) fun k _ ↦ hω_nn k]
  have hpart : ∀ (s : ℕ → ℝ), (∀ k ≥ K, 0 ≤ s k ∧ s k ≤ t1 k + t2 k + t3 k + t4 k + t5 k) →
      Summable s := fun s hs ↦
    summable_of_eventually_nonneg_le hsum_combo ((eventually_ge_atTop K).mono hs)
  refine ⟨⟨L, hL0, (tendsto_add_atTop_iff_nat K).mp hLlim⟩, hC1,
    by simpa only [t1, mul_assoc, inv_mul_cancel_left₀ hcm.ne'] using (hpart t1 fun k hk ↦
      ⟨(ht_nn k hk).1, by have := ht_nn k hk; linarith⟩).mul_left c_m⁻¹,
    by simpa only [t2, mul_assoc, inv_mul_cancel_left₀ hceta.ne'] using (hpart t2 fun k hk ↦
      ⟨(ht_nn k hk).2.1, by have := ht_nn k hk; linarith⟩).mul_left c_eta⁻¹,
    by simpa only [t3, mul_assoc, inv_mul_cancel_left₀ hcu.ne'] using (hpart t3 fun k hk ↦
      ⟨(ht_nn k hk).2.2.1, by have := ht_nn k hk; linarith⟩).mul_left c_u⁻¹,
    hpart t4 fun k hk ↦ ⟨(ht_nn k hk).2.2.2.1, by have := ht_nn k hk; linarith⟩,
    by simpa only [t5, mul_assoc, inv_mul_cancel_left₀ hcs.ne'] using (hpart t5 fun k hk ↦
      ⟨(ht_nn k hk).2.2.2.2, by have := ht_nn k hk; linarith⟩).mul_left c_s⁻¹⟩

private lemma lyapE_component_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {α q c p lam delta r a : ℝ} (hlam : 0 < lam) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k)
    (hμ : 0 ≤ lyapMu lam delta r a k) (hν : 0 ≤ lyapNu α q r a k)
    (hσ : 0 ≤ lyapSigma α q c p r k) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let E := lyapE f α q c p lam delta r a x₀ x₁ xStar (k + 1)
    lyapMu lam delta r a k * ((f (x k)).toReal - (f xStar).toReal) ≤ E ∧
      lyapV f α q c p lam delta r a x₀ x₁ xStar (k + 1) ≤ E ∧
      lyapNu α q r a k * ‖x k - xStar‖ ^ 2 ≤ E ∧ lyapSigma α q c p r k * ‖x k‖ ^ 2 ≤ E := by
  have h1 := mul_nonneg hμ
    (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁ hk).2
  have h2 : 0 ≤ lyapV f α q c p lam delta r a x₀ x₁ xStar (k + 1) := sq_nonneg _
  have h3 := mul_nonneg hν (sq_nonneg ‖piatrSeq f α q c p lam delta x₀ x₁ k - xStar‖)
  have h4 := mul_nonneg hσ (sq_nonneg ‖piatrSeq f α q c p lam delta x₀ x₁ k‖)
  dsimp only [lyapE]; simp only [Nat.add_one_sub_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma tendsto_lyapB_stepSeq_smul_subgrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℕ → H} {lam : ℝ} (hlam : 0 < lam) {delta r : ℝ}
    (hu : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-r - delta)) :
    Tendsto (fun k : ℕ ↦ (lyapB r k * stepSeq lam delta k) • u (k + 1)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h1 : (fun k : ℕ ↦ |lyapB r k * stepSeq lam delta k|) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (r + delta) :=
    Asymptotics.isBigO_iff.mpr ⟨lam, (eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [lyapB, stepSeq_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg hk_pos.le r) (mul_nonneg hlam.le (Real.rpow_nonneg hk_pos.le _))),
        Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (r + delta)), mul_left_comm,
        ← Real.rpow_add hk_pos, abs_of_nonneg (mul_nonneg hlam.le
          (Real.rpow_nonneg hk_pos.le (r + delta)))]⟩
  have hpow_o : (fun k : ℕ ↦ ‖(lyapB r k * stepSeq lam delta k) • u (k + 1)‖) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (r + delta) * (k : ℝ) ^ (-r - delta) :=
    (h1.mul_isLittleO (isLittleO_rpow_comp_add hu 1).norm_left).congr'
      (Eventually.of_forall fun k ↦ by dsimp only; rw [norm_smul, Real.norm_eq_abs])
      EventuallyEq.rfl
  have hnorm_o := hpow_o.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1,
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hk), show r + delta + (-r - delta) = 0 by ring,
        Real.rpow_zero, norm_one, one_mul]⟩)
  simpa only [mul_one] using hnorm_o.tendsto_div_nhds_zero.congr fun _ ↦ by rw [div_one]

end EnergySummary

section MainTheorems

/-- Fast convergence rates (first regime) for the (PIATR) algorithm when $q + 1 < p$:
$\mathcal{O}(k^{-q-\delta-1})$ decay of the objective gap, $\mathcal{O}(k^{-(q+1)/2})$ decay of
the discrete velocity, $o(k^{-(q+1)/2-\delta})$ decay of the subgradients, and weighted
summability of the potential gap, squared velocities, and squared subgradients. -/
theorem convergence_algorithm_part_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta : ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1 ∧ q + 1 < p ∧ p ≤ 2 ∧
        (p = 2 → q * (1 - q) < c)) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1 ∧ 2 < p))
    (x₀ x₁ : H) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-q - delta - 1)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] (fun k ↦ (k : ℝ) ^ (-(q + 1) / 2)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2 - delta)) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (q + delta) * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + 2 * delta + 1) * ‖u k‖ ^ 2) := by
  intro x u; obtain ⟨xStar, hxStar⟩ := hne; rw [(iInf_eq_of_isMinOn hf_prop hxStar).1]
  set r : ℝ := (q + 1) / 2
  have ⟨hα0, hδ, hq0, hq1, hp1, hqp, h2rp⟩ :
      0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 ∧ 1 < p ∧ q < p ∧ 2 * r - 1 - p < -1 := by
    dsimp only [r]; rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hr0 : 1 / 2 < r := by dsimp only [r]; linarith
  have hq_one : q = 1 → 3 < α ∧ 2 * r + delta < α - 1 := fun hq_eq ↦ by
    rcases hparam with ⟨_, _, _, hq_lt, _⟩ | ⟨hα3, _, hδα, _⟩
    · exact absurd hq_eq hq_lt.ne
    · refine ⟨hα3, ?_⟩; dsimp only [r]; rw [hq_eq]; linarith
  obtain ⟨c_nu, c_eta, c_s, ha0, ha_gt, hc_nu, hc_eta, hc_s, _, _, _, hev_common⟩ :=
    lyap_common_setup hα0 hq0 hq1 hp1 hqp hδ hc hlam hr0 le_rfl hq_one
  set a : ℝ := if q = 1 then ((2 * r + delta) + (α - 1)) / 2 else 2 * r + delta + 1
  have hn_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ lyapN α q c p r a k := lyapN_nonneg_of_conv_one hc ha0 (by
    rcases hparam with ⟨_, _, h1, h2, h3, h4, h5⟩ | ⟨_, _, _, rfl, h1⟩
    exacts [Or.inl ⟨h1, h2, h3, h4, h5⟩, Or.inr ⟨rfl, h1⟩])
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_common.and hn_nn)
  have hK3 : 3 ≤ K := (hK K le_rfl).1.1
  have hcm : 0 < 2 * lam * (a - (2 * r + delta)) :=
    mul_pos (mul_pos zero_lt_two hlam) (sub_pos.mpr ha_gt)
  obtain ⟨_, ⟨C₁, hC₁⟩, hsum_f, hsum_v, hsum_u, _, _⟩ :=
    lyap_energy_summary hf_prop hf_conv hf_lsc hxStar hlam hc ha0 h2rp hcm hc_eta
      (half_pos (sq_pos_of_pos hlam)) hc_s x₀ x₁ (K := K) hK3 fun k hk ↦ by
        obtain ⟨⟨_, hA0, hAB_le, hμp, hνp, hσp, hm_k, hη_k, hu_k, hs_k, _⟩, hn_k⟩ := hK k hk
        exact ⟨hA0, hAB_le, hμp, hνp, hσp, hm_k, hη_k, hu_k, hn_k, hs_k⟩
  have hf_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + delta) *
      ((f (x k)).toReal - (f xStar).toReal)) := by
    simpa only [show 2 * r + delta - 1 = q + delta by dsimp only [r]; ring] using hsum_f
  have hv_sum : Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
    simpa only [show 2 * r - q = 1 by dsimp only [r]; ring, Real.rpow_one] using hsum_v
  have hu_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + 2 * delta + 1) * ‖u k‖ ^ 2) := by
    simpa only [show 2 * r + 2 * delta = q + 2 * delta + 1 by dsimp only [r]; ring] using hsum_u
  have hu_little : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2 - delta) :=
    (isLittleO_of_summable_rpow_mul_norm_sq hu_sum).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have hcomp : ∀ k ≥ K, lyapMu lam delta r a k * ((f (x k)).toReal - (f xStar).toReal) ≤ max C₁ 0 ∧
      lyapV f α q c p lam delta r a x₀ x₁ xStar (k + 1) ≤ max C₁ 0 ∧
      lyapNu α q r a k * ‖x k - xStar‖ ^ 2 ≤ max C₁ 0 := fun k hk ↦ by
    have hnxt := (hK (k + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have ⟨h1, h2, h3, _⟩ := lyapE_component_le hf_prop hf_conv hf_lsc hxStar hlam x₀ x₁
      (by omega : 2 ≤ k) hnxt.1 hnxt.2.1 hnxt.2.2.1
    have hC := (hC₁ (k + 1) (by omega)).trans (le_max_left C₁ 0)
    exact ⟨h1.trans hC, h2.trans hC, h3.trans hC⟩
  have hf_bigO : (fun k : ℕ ↦ (f (x k)).toReal - (f xStar).toReal) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-q - delta - 1) := by
    have hbd : ∀ᶠ k : ℕ in atTop,
        (k : ℝ) ^ (q + delta + 1) * ‖(f (x k)).toReal - (f xStar).toReal‖ ≤ max C₁ 0 / lam := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hμ_k := (hK k hk).1.2.2.2.2.2.2.2.2.2.2.1
      rw [show 2 * r + delta = q + delta + 1 by dsimp only [r]; ring] at hμ_k
      have hf_nn := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k)).2
      rw [Real.norm_of_nonneg hf_nn]
      exact (le_div_iff₀ hlam).mpr
        (by linarith [mul_le_mul_of_nonneg_right hμ_k hf_nn, (hcomp k hk).1])
    exact (isBigO_rpow_of_rpow_mul_norm_le hbd).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have hdx_bigO : (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2) :=
    by
    have hu_bd : ∀ᶠ k : ℕ in atTop, ‖(lyapB r k * stepSeq lam delta k) • u (k + 1)‖ ≤ 1 :=
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_lyapB_stepSeq_smul_subgrad (r := r)
        (delta := delta) hlam (hu_little.congr' EventuallyEq.rfl (Eventually.of_forall fun k ↦
          congrArg ((k : ℝ) ^ ·) (by dsimp only [r]; ring))))).eventually
        (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hbd_next : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ r * ‖x (k + 1) - x k‖ ≤
        Real.sqrt (max C₁ 0) + a * Real.sqrt (max C₁ 0 / c_nu) + 1 := by
      filter_upwards [eventually_ge_atTop K, hu_bd] with k hk hu1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hV_bd : ‖lyapA a r k • (x k - xStar) +
          lyapB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))‖ ≤
          Real.sqrt (max C₁ 0) := by
        simpa only [lyapV, Nat.add_one_sub_one, Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt (hcomp k hk).2.1
      have hν_k := (hK k hk).1.2.2.2.2.2.2.2.2.2.2.2.1
      rw [show 2 * r - 1 - q = 0 by dsimp only [r]; ring, Real.rpow_zero, mul_one] at hν_k
      have hsq_le : ‖x k - xStar‖ ^ 2 ≤ max C₁ 0 / c_nu := (le_div_iff₀ hc_nu).mpr (by
        linarith [mul_le_mul_of_nonneg_right hν_k (sq_nonneg ‖x k - xStar‖), (hcomp k hk).2.2])
      have hnorm_le : ‖x k - xStar‖ ≤ Real.sqrt (max C₁ 0 / c_nu) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le
      have hr1_le : (k : ℝ) ^ (r - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (by omega : 1 ≤ k)) (by dsimp only [r]; linarith)
      have hxstar_bd : ‖lyapA a r k • (x k - xStar)‖ ≤ a * Real.sqrt (max C₁ 0 / c_nu) := by
        rw [lyapA, norm_smul,
          Real.norm_of_nonneg (mul_nonneg ha0.le (Real.rpow_nonneg hk_pos.le _))]
        calc a * (k : ℝ) ^ (r - 1) * ‖x k - xStar‖ ≤ a * 1 * Real.sqrt (max C₁ 0 / c_nu) := by
              gcongr
          _ = a * Real.sqrt (max C₁ 0 / c_nu) := by ring
      have hdecomp : lyapB r k • (x (k + 1) - x k) = (lyapA a r k • (x k - xStar) +
          lyapB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))) -
          lyapA a r k • (x k - xStar) - (lyapB r k * stepSeq lam delta k) • u (k + 1) := by module
      rw [show (k : ℝ) ^ r * ‖x (k + 1) - x k‖ = ‖lyapB r k • (x (k + 1) - x k)‖ by
        rw [lyapB, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le r)], hdecomp]
      linarith [norm_sub_le ((lyapA a r k • (x k - xStar) + lyapB r k • (x (k + 1) - x k +
          stepSeq lam delta k • u (k + 1))) - lyapA a r k • (x k - xStar))
          ((lyapB r k * stepSeq lam delta k) • u (k + 1)),
        norm_sub_le (lyapA a r k • (x k - xStar) + lyapB r k • (x (k + 1) - x k +
          stepSeq lam delta k • u (k + 1))) (lyapA a r k • (x k - xStar))]
    refine (isBigO_rpow_comp_sub (isBigO_rpow_of_rpow_mul_norm_le hbd_next) 1).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by dsimp only; rw [Nat.sub_add_cancel hk])
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by dsimp only [r]; ring))
  exact ⟨hf_bigO, hdx_bigO, hu_little, hf_sum, hv_sum, hu_sum⟩

/-- Fast convergence rates (second regime) for the (PIATR) algorithm when $q + 1 \le p$:
for every $s \in (1/2, (q+1)/2)$, one has $o(k^{-2s-\delta})$ decay of the objective gap,
$o(k^{-s})$ decay of the discrete velocity, $o(k^{-s-\delta})$ decay of the subgradients, and
weighted summability estimates. -/
theorem convergence_algorithm_part_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta : ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1 ∧ q + 1 ≤ p) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1 ∧ 2 ≤ p))
    (x₀ x₁ : H) {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < (q + 1) / 2) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s - delta)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s - delta)) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (2 * s + delta - 1) * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) := by
  intro x u; obtain ⟨xStar, hxStar⟩ := hne; rw [(iInf_eq_of_isMinOn hf_prop hxStar).1]
  have ⟨hα0, hδ, hq0, hq1, hp1, hqp, h2sp⟩ :
      0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 ∧ 1 < p ∧ q < p ∧ 2 * s - 1 - p < -1 := by
    rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hq_one : q = 1 → 3 < α ∧ 2 * s + delta < α - 1 := fun hq_eq ↦ by
    rcases hparam with ⟨_, _, _, hq_lt, _⟩ | ⟨hα3, _, hδα, _⟩
    · exact absurd hq_eq hq_lt.ne
    · refine ⟨hα3, ?_⟩; rw [hq_eq] at hs1; linarith
  obtain ⟨c_nu, c_eta, c_s, ha0, ha_gt, hc_nu, hc_eta, hc_s, hμ_bigO, hν_bigO, hσ_bigO,
      hev_common⟩ := lyap_common_setup hα0 hq0 hq1 hp1 hqp hδ hc hlam hs0 hs1.le hq_one
  set a : ℝ := if q = 1 then ((2 * s + delta) + (α - 1)) / 2 else 2 * s + delta + 1
  obtain ⟨c_n, hc_n, hn_ge⟩ := lyapN_lower_bound_of_conv_two (p := p) hc ha0 hs1 (by
    rcases hparam with ⟨h1, _, h2, h3, _⟩ | ⟨h1, _, _, rfl, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, rfl⟩)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_common.and hn_ge)
  have hK3 : 3 ≤ K := (hK K le_rfl).1.1
  have hcm : 0 < 2 * lam * (a - (2 * s + delta)) :=
    mul_pos (mul_pos zero_lt_two hlam) (sub_pos.mpr ha_gt)
  obtain ⟨⟨L, hL0, hElim⟩, _, hsum_f, hsum_v, hsum_u, hsum_n, hsum_s⟩ :=
    lyap_energy_summary hf_prop hf_conv hf_lsc hxStar hlam hc ha0 h2sp hcm hc_eta
      (half_pos (sq_pos_of_pos hlam)) hc_s x₀ x₁ (K := K) hK3 fun k hk ↦ by
        obtain ⟨⟨_, hA0, hAB_le, hμp, hνp, hσp, hm_k, hη_k, hu_k, hs_k, _⟩, hn_k⟩ := hK k hk
        exact ⟨hA0, hAB_le, hμp, hνp, hσp, hm_k, hη_k, hu_k,
          (mul_nonneg hc_n.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hn_k, hs_k⟩
  have hsum_xstar : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) := by
    have hbd := summable_of_eventually_nonneg_le
      (f := fun k : ℕ ↦ c_n * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2)) hsum_n
      ((eventually_ge_atTop K).mono fun k hk ↦
        ⟨by positivity, by nlinarith [(hK k hk).2, sq_nonneg ‖x k - xStar‖]⟩)
    simpa only [inv_mul_cancel_left₀ hc_n.ne'] using hbd.mul_left c_n⁻¹
  have hsum_invE : Summable (fun k : ℕ ↦
      (k : ℝ)⁻¹ * lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1)) := by
    have hsum_v1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) := by
      simpa only [Nat.add_sub_cancel] using summable_rpow_shift_add_one
        (a := fun k ↦ ‖x k - x (k - 1)‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_v
    have hsum_u1 :=
      summable_rpow_shift_add_one (a := fun k ↦ ‖u k‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_u
    obtain ⟨Cμ, hCμ⟩ := hμ_bigO.bound; obtain ⟨Cν, hCν⟩ := hν_bigO.bound
    obtain ⟨Cσ, hCσ⟩ := hσ_bigO.bound
    let dom : ℕ → ℝ := fun k ↦
      max Cμ 0 * ((k : ℝ) ^ (2 * s + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)) +
        (3 * a ^ 2 + max Cν 0) * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) +
        3 * ((k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) +
        3 * lam ^ 2 * ((k : ℝ) ^ (2 * s + 2 * delta) * ‖u (k + 1)‖ ^ 2) +
        max Cσ 0 * ((k : ℝ) ^ (2 * s - 1 - p) * ‖x k‖ ^ 2)
    have hdom_sum : Summable dom := ((((hsum_f.mul_left _).add (hsum_xstar.mul_left _)).add
      (hsum_v1.mul_left _)).add (hsum_u1.mul_left _)).add (hsum_s.mul_left _)
    refine Summable.of_norm_bounded_eventually_nat hdom_sum ?_
    filter_upwards [eventually_ge_atTop K, hCμ, hCν, hCσ] with k hk hCμ_k hCν_k hCσ_k
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hnxt := (hK (k + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have hf_nn := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
      (by omega : 2 ≤ k)).2
    have hE_nn : 0 ≤ lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1) := by
      simp only [lyapE, Nat.add_one_sub_one]
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hnxt.1 hf_nn) (sq_nonneg _))
        (mul_nonneg hnxt.2.1 (sq_nonneg _))) (mul_nonneg hnxt.2.2.1 (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) hE_nn)]
    have hinv_mul : ∀ (g : ℕ → ℝ) (γ C : ℝ), ‖g k‖ ≤ C * ‖(k : ℝ) ^ γ‖ →
        ∀ v ≥ 0, (k : ℝ)⁻¹ * (g k * v) ≤ max C 0 * ((k : ℝ) ^ (γ - 1) * v) :=
      fun g γ C hCk v hv ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hCk
        have hg := (le_abs_self (g k)).trans (hCk.trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hk_pos.le _)))
        calc (k : ℝ)⁻¹ * (g k * v) ≤ (k : ℝ)⁻¹ * (max C 0 * (k : ℝ) ^ γ * v) := by gcongr
          _ = max C 0 * ((k : ℝ) ^ (γ - 1) * v) := by
              rw [← Real.rpow_neg_one k, show (k : ℝ) ^ (-1 : ℝ) * (max C 0 * (k : ℝ) ^ γ * v) =
                max C 0 * (((k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ γ) * v) by ring,
                ← Real.rpow_add hk_pos, neg_add_eq_sub]
    have h1 := hinv_mul (lyapMu lam delta s a) (2 * s + delta) Cμ hCμ_k _ hf_nn
    have h2 := hinv_mul (lyapNu α q s a) (2 * s - 1 - q) Cν hCν_k _ (sq_nonneg ‖x k - xStar‖)
    have h3 := hinv_mul (lyapSigma α q c p s) (2 * s - p) Cσ hCσ_k _ (sq_nonneg ‖x k‖)
    rw [show 2 * s - 1 - q - 1 = 2 * s - 2 - q by ring] at h2
    rw [show 2 * s - p - 1 = 2 * s - 1 - p by ring] at h3
    have hnv1 := inv_mul_rpow_smul_norm_sq_le hk1 ha0.le
      (by linarith : 2 * (s - 1) - 1 ≤ 2 * s - 2 - q) (x k - xStar)
    have hnv2 := inv_mul_rpow_smul_norm_sq_le hk1 zero_le_one
      (by linarith : 2 * s - 1 ≤ 2 * s - q) (x (k + 1) - x k)
    have hnv3 := inv_mul_rpow_smul_norm_sq_le hk1 hlam.le
      (by linarith : 2 * (s + delta) - 1 ≤ 2 * s + 2 * delta) (u (k + 1))
    rw [← lyapA] at hnv1; rw [one_mul, ← lyapB, one_pow, one_mul] at hnv2
    rw [show lam * (k : ℝ) ^ (s + delta) = lyapB s k * stepSeq lam delta k by
      rw [lyapB, stepSeq_def, mul_left_comm, ← Real.rpow_add hk_pos]] at hnv3
    have hV_le : (k : ℝ)⁻¹ * lyapV f α q c p lam delta s a x₀ x₁ xStar (k + 1) ≤
        3 * a ^ 2 * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) +
        3 * ((k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) +
        3 * lam ^ 2 * ((k : ℝ) ^ (2 * s + 2 * delta) * ‖u (k + 1)‖ ^ 2) := by
      rw [show lyapV f α q c p lam delta s a x₀ x₁ xStar (k + 1) =
        ‖lyapA a s k • (x k - xStar) + lyapB s k • (x (k + 1) - x k) +
          (lyapB s k * stepSeq lam delta k) • u (k + 1)‖ ^ 2 by
        simp only [lyapV, Nat.add_one_sub_one]; congr 2; module]
      linarith only [mul_le_mul_of_nonneg_left (norm_add_three_sq_le (lyapA a s k • (x k - xStar))
        (lyapB s k • (x (k + 1) - x k)) ((lyapB s k * stepSeq lam delta k) • u (k + 1)))
        (inv_nonneg.mpr hk_pos.le), hnv1, hnv2, hnv3]
    dsimp only [dom, lyapE]; simp only [Nat.add_one_sub_one, mul_add]
    linarith only [h1, h2, h3, hV_le]
  have hL_zero : L = 0 := by
    by_contra hL_ne; have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_ne)
    have hE_ge : ∀ᶠ k : ℕ in atTop, L / 2 ≤ lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1) :=
      ((hElim.comp (tendsto_add_atTop_nat 1)).eventually
        (lt_mem_nhds (half_lt_self hL_pos))).mono fun _ h ↦ by
          simpa only [Function.comp_def] using h.le
    exact Real.not_summable_one_div_natCast (by
      simpa only [one_div, mul_inv_cancel_right₀ (half_pos hL_pos).ne'] using
        (summable_of_eventually_nonneg_le hsum_invE (hE_ge.mono fun k hE_k ↦ ⟨by positivity,
          mul_le_mul_of_nonneg_left hE_k (inv_nonneg.mpr (Nat.cast_nonneg k))⟩)).mul_right
          (L / 2)⁻¹)
  have hE_zero : Tendsto (fun k : ℕ ↦ lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hL_zero] using hElim.comp (tendsto_add_atTop_nat 1)
  have hcomp_le : ∀ k ≥ K, lyapMu lam delta s a k * ((f (x k)).toReal - (f xStar).toReal) ≤
      lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1) ∧
      lyapV f α q c p lam delta s a x₀ x₁ xStar (k + 1) ≤
        lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1) ∧
      lyapNu α q s a k * ‖x k - xStar‖ ^ 2 ≤
        lyapE f α q c p lam delta s a x₀ x₁ xStar (k + 1) := fun k hk ↦ by
    have hnxt := (hK (k + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have ⟨h1, h2, h3, _⟩ := lyapE_component_le hf_prop hf_conv hf_lsc hxStar hlam x₀ x₁
      (by omega : 2 ≤ k) hnxt.1 hnxt.2.1 hnxt.2.2.1; exact ⟨h1, h2, h3⟩
  have hu_little : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s - delta) :=
    (isLittleO_of_summable_rpow_mul_norm_sq hsum_u).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have hf_little : (fun k : ℕ ↦ (f (x k)).toReal - (f xStar).toReal) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-2 * s - delta) := by
    have hμ_zero : Tendsto (fun k : ℕ ↦ lam * (k : ℝ) ^ (2 * s + delta) *
        ‖(f (x k)).toReal - (f xStar).toReal‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        ((eventually_ge_atTop K).mono fun k hk ↦ by
          have hf_nn := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀
            x₁ (by omega : 2 ≤ k)).2; rw [Real.norm_of_nonneg hf_nn]
          exact (mul_le_mul_of_nonneg_right (hK k hk).1.2.2.2.2.2.2.2.2.2.2.1 hf_nn).trans
            (hcomp_le k hk).1) hE_zero
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop 1,
      hμ_zero.eventually (gt_mem_nhds (mul_pos hlam hε))] with k hk hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      show (-2 * s - delta : ℝ) = -(2 * s + delta) by ring, Real.rpow_neg hk_pos.le]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mpr
      (le_of_mul_le_mul_left (by nlinarith [hlt]) hlam)
  have hdx_little : (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
    have hν_zero : Tendsto (fun k : ℕ ↦ c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2)
        atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop K).mono fun k hk ↦ (mul_le_mul_of_nonneg_right
        (hK k hk).1.2.2.2.2.2.2.2.2.2.2.2.1 (sq_nonneg ‖x k - xStar‖)).trans (hcomp_le k hk).2.2)
      hE_zero
    have ha_zero : Tendsto (fun k : ℕ ↦ lyapA a s k • (x k - xStar)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq_tendsto_zero
        (by simpa only [mul_zero] using hν_zero.const_mul (a ^ 2 / c_nu))
        ((eventually_ge_atTop 1).mono fun k hk ↦ by
          rw [lyapA, norm_smul, Real.norm_of_nonneg (mul_nonneg ha0.le
            (Real.rpow_nonneg (Nat.cast_pos.mpr hk).le _)), mul_pow, mul_pow, natCast_rpow_sq hk,
            show (a ^ 2 / c_nu) * (c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2) =
              a ^ 2 * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2 by field_simp [hc_nu.ne']]
          have hle := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
            (by linarith : 2 * (s - 1) ≤ 2 * s - 1 - q); gcongr)
    have hv_zero : Tendsto (fun k : ℕ ↦ lyapA a s k • (x k - xStar) +
        lyapB s k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))) atTop (𝓝 0) :=
      tendsto_zero_of_norm_sq_tendsto_zero hE_zero ((eventually_ge_atTop K).mono fun k hk ↦ by
        simpa only [lyapV, Nat.add_one_sub_one] using (hcomp_le k hk).2.1)
    have hb_zero : Tendsto (fun k : ℕ ↦ lyapB s k • (x (k + 1) - x k)) atTop (𝓝 0) := by
      simpa only [sub_zero] using ((hv_zero.sub ha_zero).sub
        (tendsto_lyapB_stepSeq_smul_subgrad hlam hu_little)).congr fun k ↦ by module
    have hnext_o : (fun k : ℕ ↦ x (k + 1) - x k) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_zero_iff_norm_tendsto_zero.mp hb_zero).eventually (gt_mem_nhds hε)] with k hk hlt
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [lyapB, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le s)] at hlt
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), Real.rpow_neg hk_pos.le]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos s)).mpr (by rw [mul_comm]; exact hlt.le)
    refine (isLittleO_rpow_comp_sub hnext_o 1).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by dsimp only; rw [Nat.sub_add_cancel hk])
      EventuallyEq.rfl
  exact ⟨hf_little, hdx_little, hu_little, hsum_f, hsum_v, hsum_u⟩

/-- Weak convergence of the (PIATR) sequence to a global minimizer of $f$ under the hypotheses of
the first convergence-rate regime ($q + 1 < p$, with $c > q(1 - q)$ if $p = 2$, or $q = 1$, $p > 2$,
$\alpha > 3$, $\delta < \alpha - 3$). -/
theorem weak_convergence_algorithm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta : ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1 ∧ q + 1 < p ∧ p ≤ 2 ∧
        (p = 2 → q * (1 - q) < c)) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1 ∧ 2 < p))
    (x₀ x₁ : H) :
    ∃ xBar : H, IsMinOn f Set.univ xBar ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (piatrSeq f α q c p lam delta x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; set u := sdiSubgrad f α q c p lam delta x
  obtain ⟨hf_bigO, _, _, _, hv_sum, hu_sum⟩ :=
    convergence_algorithm_part_one hf_prop hf_conv hf_lsc hne hc hlam hparam x₀ x₁
  have ⟨hα0, hδ, hq0, hq1, hqp1⟩ : 0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 ∧ q + 1 < p := by
    rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  have hlim_norm : ∀ z ∈ {w : H | IsMinOn f Set.univ w},
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - z‖) atTop (𝓝 l) := by
    intro z hz; let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
    let ω : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 + (lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2 +
      (lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2 + (tikhSeq c p k / 2) * ‖z‖ ^ 2
    have hω_nn : ∀ k : ℕ, 0 ≤ ω k := fun k ↦ by
      have h5 := div_nonneg (tikhSeq_nonneg hc.le p k) zero_le_two; dsimp only [ω]; positivity
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (eventually_alphaSeq_nonneg α hq0))
    have hrec : ∀ k ≥ k₀, max (h (k + 1) - h k) 0 ≤
        alphaSeq α q k * max (h k - h (k - 1)) 0 + ω k := fun k hk ↦ by
      obtain ⟨hk1, hαk⟩ := hk₀ k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hα_le : alphaSeq α q k ≤ 1 := alphaSeq_le_one hα0.le q k
      have hsdi : x (k + 1) - x k = alphaSeq α q k • (x k - x (k - 1)) -
          stepSeq lam delta k • u (k + 1) - tikhSeq c p k • x k := by
        have hs := piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ (k := k + 1) (by omega)
        simp only [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega] at hs
        change x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) - stepSeq lam delta k • u (k + 1) +
          (1 - tikhSeq c p k) • x k at hs; rw [hs]; module
      have hdiff : h (k + 1) - h k =
          (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 + ⟪x (k + 1) - x k, x k - z⟫_ℝ := by
        have hpol := norm_add_sq_real (x (k + 1) - x k) (x k - z)
        rw [show x (k + 1) - x k + (x k - z) = x (k + 1) - z by abel] at hpol
        dsimp only [h]; linarith
      have hinner : ⟪x (k + 1) - x k, x k - z⟫_ℝ = alphaSeq α q k * ⟪x k - x (k - 1), x k - z⟫_ℝ -
          stepSeq lam delta k * ⟪u (k + 1), x k - z⟫_ℝ - tikhSeq c p k * ⟪x k, x k - z⟫_ℝ := by
        rw [hsdi, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
      have h1 : alphaSeq α q k * ⟪x k - x (k - 1), x k - z⟫_ℝ ≤
          alphaSeq α q k * max (h k - h (k - 1)) 0 + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by
        have hp := norm_sub_sq_real (x k - z) (x k - x (k - 1))
        rw [show (x k - z) - (x k - x (k - 1)) = x (k - 1) - z by abel, real_inner_comm] at hp
        have h2x : ⟪x k - x (k - 1), x k - z⟫_ℝ = (h k - h (k - 1)) +
            (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by dsimp only [h]; linarith [hp]
        rw [h2x, mul_add, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hαk)
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have h2 : -stepSeq lam delta k * ⟪u (k + 1), x k - z⟫_ℝ ≤
          (lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2 +
          (lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2 := by
        have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
          (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁
            (k := k + 1) (by omega)) (iInf_eq_of_isMinOn hf_prop hz).2.2
        have hfx := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hz α q c p hlam delta x₀ x₁
          (by omega : 2 ≤ k + 1)).2
        rw [innerₗ_apply_apply, show z - x (k + 1) = -(x (k + 1) - z) by abel, inner_neg_left,
          real_inner_comm] at hi
        have hsp : ⟪u (k + 1), x k - z⟫_ℝ =
            -⟪u (k + 1), x (k + 1) - x k⟫_ℝ + ⟪u (k + 1), x (k + 1) - z⟫_ℝ := by
          rw [← inner_neg_right, ← inner_add_right,
            show -(x (k + 1) - x k) + (x (k + 1) - z) = x k - z by abel]
        have hcs : -⟪u (k + 1), x k - z⟫_ℝ ≤ ‖u (k + 1)‖ * ‖x (k + 1) - x k‖ := by
          linarith [real_inner_le_norm (u (k + 1)) (x (k + 1) - x k)]
        have h2le := two_mul_le_add_sq ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖)
          ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖)
        rw [mul_pow, mul_pow, natCast_rpow_sq hk1, natCast_rpow_sq hk1,
          show 2 * ((1 - q) / 2) = 1 - q by ring,
          show 2 * ((q + 2 * delta - 1) / 2) = q + 2 * delta - 1 by ring] at h2le
        have hcross : 2 * ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖) *
            ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖) =
            2 * (k : ℝ) ^ delta * (‖u (k + 1)‖ * ‖x (k + 1) - x k‖) := by
          rw [show 2 * ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖) *
              ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖) =
              2 * ((k : ℝ) ^ ((1 - q) / 2) * (k : ℝ) ^ ((q + 2 * delta - 1) / 2)) *
                (‖u (k + 1)‖ * ‖x (k + 1) - x k‖) by ring,
            ← Real.rpow_add hk_pos, show (1 - q) / 2 + (q + 2 * delta - 1) / 2 = delta by ring]
        have hmul := mul_le_mul_of_nonneg_left hcs (stepSeq_pos hlam delta hk1).le
        have hmul2 := mul_le_mul_of_nonneg_left (le_of_eq_of_le hcross.symm h2le) (half_pos hlam).le
        rw [stepSeq_def] at hmul ⊢; linarith
      have h3 : -tikhSeq c p k * ⟪x k, x k - z⟫_ℝ ≤ (tikhSeq c p k / 2) * ‖z‖ ^ 2 := by
        have hp := norm_sub_sq_real (x k) z
        have h2x : 2 * ⟪x k, x k - z⟫_ℝ = ‖x k‖ ^ 2 + ‖x k - z‖ ^ 2 - ‖z‖ ^ 2 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm z (x k)] at *; linarith
        have htc := tikhSeq_nonneg hc.le p k; nlinarith [sq_nonneg ‖x k‖, sq_nonneg ‖x k - z‖]
      exact max_le (by dsimp only [ω]; linarith)
        (add_nonneg (mul_nonneg hαk (le_max_right _ _)) (hω_nn k))
    have hsum_ω : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ω k) := by
      have hv_add : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖x (k + 1) - x k‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hv_sum
      have hu_add : Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ (q + 2 * delta + 1) * ‖u (k + 1)‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hu_sum
      have hq_le : ∀ {k : ℕ}, 1 ≤ k → (k : ℝ) ^ q ≤ (k : ℝ) := fun hk ↦ by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hq1
      have ht1 := summable_of_eventually_nonneg_le
        (f := fun k : ℕ ↦ (k : ℝ) ^ q * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2))
        (hv_sum.mul_left (1 / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦
          ⟨by positivity, by nlinarith [hq_le hk, sq_nonneg ‖x k - x (k - 1)‖]⟩)
      have ht2 := summable_of_eventually_nonneg_le
        (f := fun k : ℕ ↦ (k : ℝ) ^ q * ((1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2))
        (hv_add.mul_left (1 / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          have hle := (hq_le hk).trans (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          exact ⟨by positivity, by nlinarith [sq_nonneg ‖x (k + 1) - x k‖]⟩)
      have ht3 := summable_of_eventually_nonneg_le
        (f := fun k : ℕ ↦ (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2))
        (hv_add.mul_left (lam / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          refine ⟨by positivity, ?_⟩
          rw [show (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2) =
              (lam / 2) * (((k : ℝ) ^ q * (k : ℝ) ^ (1 - q)) * ‖x (k + 1) - x k‖ ^ 2) by ring,
            ← Real.rpow_add (Nat.cast_pos.mpr hk), show q + (1 - q) = 1 by ring, Real.rpow_one]
          gcongr; omega)
      have ht4 := summable_of_eventually_nonneg_le (f := fun k : ℕ ↦
          (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2))
        (hu_add.mul_left (lam / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hle := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
            (by linarith : 2 * q + 2 * delta - 1 ≤ q + 2 * delta + 1)).trans
            (Real.rpow_le_rpow hk_pos.le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
              (by linarith : 0 ≤ q + 2 * delta + 1))
          refine ⟨by positivity, ?_⟩
          rw [show (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2) =
              (lam / 2) * (((k : ℝ) ^ q * (k : ℝ) ^ (q + 2 * delta - 1)) * ‖u (k + 1)‖ ^ 2) by
                ring,
            ← Real.rpow_add hk_pos, show q + (q + 2 * delta - 1) = 2 * q + 2 * delta - 1 by ring]
          gcongr)
      have ht5 := summable_of_eventually_nonneg_le
        (f := fun k : ℕ ↦ (k : ℝ) ^ q * ((tikhSeq c p k / 2) * ‖z‖ ^ 2))
        ((Real.summable_nat_rpow.mpr (by linarith : q - p < -1)).mul_left (c * ‖z‖ ^ 2 / 2))
        ((eventually_ge_atTop 1).mono fun k hk ↦ by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          refine ⟨mul_nonneg (Real.rpow_nonneg hk_pos.le _)
            (mul_nonneg (div_nonneg (tikhSeq_nonneg hc.le p k) zero_le_two) (sq_nonneg _)),
            le_of_eq ?_⟩
          rw [tikhSeq_def, show (k : ℝ) ^ q * (c / (k : ℝ) ^ p / 2 * ‖z‖ ^ 2) =
            c * ‖z‖ ^ 2 / 2 * ((k : ℝ) ^ q / (k : ℝ) ^ p) by ring, Real.rpow_sub hk_pos])
      exact ((((ht1.add ht2).add ht3).add ht4).add ht5).congr fun k ↦ by dsimp only [ω]; ring
    have ha_sum := summable_of_le_alphaSeq_mul_add (a := fun k ↦ max (h k - h (k - 1)) 0)
      (fun _ ↦ le_max_right _ _) hω_nn hrec hq0 hq1 (fun hq_eq ↦ by
        rcases hparam with ⟨_, _, _, hq_lt, _⟩ | ⟨hα3, _⟩
        · exact absurd hq_eq hq_lt.ne
        · linarith) (fun _ ↦ hα0) hsum_ω
    obtain ⟨L, _, hLlim⟩ := tendsto_of_summable_posPart_diff (a := h)
      (fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      (by simpa only [Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr ha_sum)
    have hsq : Tendsto (fun k : ℕ ↦ ‖x k - z‖ ^ 2) atTop (𝓝 (2 * L)) := by
      simpa [two_mul, mul_assoc] using (hLlim.const_mul 2).congr fun k ↦ by dsimp only [h]; ring
    exact ⟨Real.sqrt (2 * L), by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (2 * L)).comp hsq⟩
  have hcluster : Optimization.weakSeqClusterSet x ⊆ {w : H | IsMinOn f Set.univ w} := by
    intro w ⟨φ, hφ_mono, hφ_lim⟩; obtain ⟨xStar, hxStar⟩ := hne
    have ⟨hiInf, hbotStar, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar; rw [hiInf] at hf_bigO
    have hf_lim : Tendsto (f ∘ x) atTop (𝓝 (f xStar)) := by
      have hsub := tendsto_zero_of_isBigO_rpow hf_bigO (by linarith : -q - delta - 1 < 0)
      have hcoe := EReal.tendsto_coe.2 (by simpa only [zero_add] using
        (hsub.add tendsto_const_nhds).congr fun k ↦ by ring :
          Tendsto (fun k : ℕ ↦ (f (x k)).toReal) atTop (𝓝 (f xStar).toReal))
      rw [EReal.coe_toReal htopStar hbotStar] at hcoe
      exact hcoe.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ EReal.coe_toReal
        (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁ hk).1
        (hf_prop.ne_bot _))
    exact isMinOn_univ_iff.mpr fun y ↦ (VariationalAnalysis.le_of_tendsto_toWeakSpace
      hf_conv hf_lsc hφ_lim (hf_lim.comp hφ_mono.tendsto_atTop)).trans
      (isMinOn_univ_iff.mp hxStar y)
  exact (Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hne
    hlim_norm hcluster).exists

/-- Boundedness of the (PIATR) sequence in the subcritical regime $0 < q < 1$, $\delta \ge 0$, and
$1 < p < q + 1$. -/
theorem boundedness_piatrSeq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : 0 ≤ delta) (hp1 : 1 < p) (hpq : p < q + 1) (x₀ x₁ : H) :
    Bornology.IsBounded (Set.range (piatrSeq f α q c p lam delta x₀ x₁)) := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; obtain ⟨xStar, hxStar⟩ := hne
  set r : ℝ := (p + q + 1) / 4
  have ⟨hr0, hr1, h2rp⟩ : 1 / 2 < r ∧ r < (q + 1) / 2 ∧ -1 < 2 * r - 1 - p :=
    ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hq_one : q = 1 → 3 < α ∧ 2 * r + delta < α - 1 := fun hq_eq ↦ absurd hq_eq hq1.ne
  obtain ⟨_, _, _, ha0, ha_gt, _, hc_eta, hc_s, _, _, _, hev_common⟩ :=
    lyap_common_setup hα hq0 hq1.le hp1 (by linarith) hδ hc hlam hr0 hr1.le hq_one
  set a : ℝ := if q = 1 then ((2 * r + delta) + (α - 1)) / 2 else 2 * r + delta + 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_common.and
    (lyapN_nonneg_of_bounded (α := α) (r := r) hc ha0 hq1 hpq))
  let E := lyapE f α q c p lam delta r a x₀ x₁ xStar
  have hK3 : 3 ≤ K := (hK K le_rfl).1.1
  have hE_diff : ∀ k ≥ K, E (k + 1) - E k ≤ a * c * ‖xStar‖ ^ 2 * (k : ℝ) ^ (2 * r - 1 - p) :=
    fun k hk ↦ by
      obtain ⟨⟨_, hA0, hAB_le, _, _, _, hm_k, hη_k, _, hs_k, _⟩, hn_k⟩ := hK k hk
      have hE_le := lyapE_step_le hf_prop hf_conv hf_lsc hxStar (α := α) (q := q) (c := c) (p := p)
        (delta := delta) (r := r) (a := a) hlam x₀ x₁ (by omega : 3 ≤ k) hA0 hAB_le
      have hf_k := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k)).2; dsimp only [E]
      linarith [hE_le, mul_nonneg ((mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam.le)
        (sub_pos.mpr ha_gt).le) (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hm_k) hf_k,
        mul_nonneg ((mul_nonneg hc_eta.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hη_k)
          (sq_nonneg ‖x k - x (k - 1)‖),
        mul_nonneg (by positivity : 0 ≤ lyapB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2)
          (sq_nonneg ‖sdiSubgrad f α q c p lam delta x k‖),
        mul_nonneg hn_k (sq_nonneg ‖x k - xStar‖),
        mul_nonneg ((mul_nonneg hc_s.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hs_k)
          (sq_nonneg ‖x k‖)]
  obtain ⟨Csum, _, hIcc_le⟩ := sum_Icc_natCast_rpow_le h2rp (by omega : 1 ≤ K)
  let C0 : ℝ := max (E K) 0 + a * c * ‖xStar‖ ^ 2 * Csum
  have hx_bd : ∀ n ≥ K, ‖x n‖ ≤ Real.sqrt (max (2 * C0 / c) 0) := fun n hn ↦ by
    have hsum_le : ∑ k ∈ Finset.Icc K n, (E (k + 1) - E k) ≤ a * c * ‖xStar‖ ^ 2 *
        ∑ k ∈ Finset.Icc K n, (k : ℝ) ^ (2 * r - 1 - p) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ hE_diff k (Finset.mem_Icc.mp hk).1
    have hIcc_n := mul_le_mul_of_nonneg_left (hIcc_le n) (by positivity : 0 ≤ a * c * ‖xStar‖ ^ 2)
    have hEK_le : E K ≤ max (E K) 0 * (n : ℝ) ^ (2 * r - p) := (le_max_left (E K) 0).trans
      (le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by linarith : 0 ≤ 2 * r - p)))
    have hE_le : E (n + 1) ≤ C0 * (n : ℝ) ^ (2 * r - p) := by
      dsimp only [C0]; rw [show 2 * r - 1 - p + 1 = 2 * r - p by ring] at hIcc_n
      linarith [sum_Icc_sub_eq E hn]
    have hnxt := (hK (n + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have h4 := (lyapE_component_le hf_prop hf_conv hf_lsc hxStar hlam x₀ x₁ (by omega : 2 ≤ n)
      hnxt.1 hnxt.2.1 hnxt.2.2.1).2.2.2
    have hdiv := le_of_mul_le_mul_right (by
      have h1 := mul_le_mul_of_nonneg_right (hK n hn).1.2.2.2.2.2.2.2.2.2.2.2.2 (sq_nonneg ‖x n‖)
      dsimp only [E] at hE_le; linarith :
        (c / 2) * ‖x n‖ ^ 2 * (n : ℝ) ^ (2 * r - p) ≤ C0 * (n : ℝ) ^ (2 * r - p))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
      (((le_div_iff₀ hc).mpr (by linarith) : ‖x n‖ ^ 2 ≤ 2 * C0 / c).trans (le_max_left _ _))
  obtain ⟨M, hM⟩ := isBigO_one_nat_iff_bddAbove.mp (Asymptotics.isBigO_iff.mpr
    ⟨_, (eventually_ge_atTop K).mono fun n hn ↦ by simpa only [norm_one, mul_one] using hx_bd n hn⟩)
  exact isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hM k⟩
end MainTheorems
end Papers.arxiv_2302_02115
end
