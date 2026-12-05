module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PlasmaDispersion
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2305_06612.ModeResolventDecay
public import Papers.arxiv_2305_06612.ResolventSpectrum
public import Papers.arxiv_2305_06612.SpectralFactorization
public import TauCeti.Analysis.Complex.Rectangle

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Critical Wave Number, Uniform Asymptotics, and Finiteness of Discrete Spectrum

Subsection 4.3 (`arXiv:2305.06612v1`) under standard Lean axioms: large-$|\zeta|$ asymptotics,
uniform $\mathcal{O}(\kappa^{-1})$ convergence, Rouché rectangle bounds, $k_{\mathrm{crit}}$
scaling, absence of discrete spectrum above $k_{\mathrm{crit}}$, finiteness of discrete/point
spectra for all $\mathbf{k} \in \mathbb{Z}^3$, and Case-1 errata witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter Metric Real Set Topology
open scoped InnerProductSpace

/-! ### 1. Monomial Remainder Identities and Norm Estimates -/

private abbrev MonomList := List (ℤ × ℤ × ℕ × ℕ × ℕ)

private def evalMonoms (κ r ζ : ℂ) (ts : MonomList) : ℂ :=
  (ts.map fun (x, y, a, e, b) ↦ ((x : ℂ) + (y : ℂ) * Complex.I) * κ ^ a * r ^ e * ζ ^ b).sum

private def monomC0 (nr : ℝ) (ts : MonomList) : ℝ :=
  (ts.map fun (x, y, _, e, _) ↦ ((|x| + |y| : ℤ) : ℝ) * nr ^ e).sum

private lemma monomC0_nonneg {nr : ℝ} (hnr : 0 ≤ nr) : ∀ ts : MonomList, 0 ≤ monomC0 nr ts
  | [] => by simp [monomC0]
  | (x, y, _, e, _) :: ts => by
    have hxy : (0 : ℝ) ≤ ((|x| + |y| : ℤ) : ℝ) := by
      exact_mod_cast add_nonneg (abs_nonneg x) (abs_nonneg y)
    simpa [monomC0] using add_nonneg (mul_nonneg hxy (pow_nonneg hnr e)) (monomC0_nonneg hnr ts)

private lemma norm_evalMonoms_le (κ r ζ : ℂ) {Nκ Nζ : ℕ} {ts : MonomList}
    (hts : ts.all (fun t ↦ decide (t.2.2.1 ≤ Nκ ∧ t.2.2.2.2 ≤ Nζ)) = true) :
    ‖evalMonoms κ r ζ ts‖ ≤ monomC0 ‖r‖ ts * (max 1 ‖κ‖) ^ Nκ * (max 1 ‖ζ‖) ^ Nζ := by
  induction ts with
  | nil => simp [evalMonoms, monomC0]
  | cons t ts ih =>
    rcases t with ⟨x, y, a, e, b⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hts
    have hka := (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖κ‖) a).trans
      (pow_le_pow_right₀ (le_max_left _ _) hts.1.1)
    have hzb := (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖ζ‖) b).trans
      (pow_le_pow_right₀ (le_max_left _ _) hts.1.2)
    have hc : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ((|x| + |y| : ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_abs, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] using
        norm_add_le (x : ℂ) ((y : ℂ) * Complex.I)
    refine (norm_add_le _ _).trans ((add_le_add
      (?_ : _ ≤ ((|x| + |y| : ℤ) : ℝ) * ‖r‖ ^ e * (max 1 ‖κ‖) ^ Nκ * (max 1 ‖ζ‖) ^ Nζ)
      (ih hts.2)).trans_eq (by simp [monomC0]; ring))
    simp only [norm_mul, norm_pow]
    calc _ ≤ ((|x| + |y| : ℤ) : ℝ) * (max 1 ‖κ‖) ^ Nκ * ‖r‖ ^ e * (max 1 ‖ζ‖) ^ Nζ := by gcongr
      _ = _ := by ring

private lemma norm_evalMonoms_I_mul_le {y : ℝ} (hy : 1 ≤ y) {Nζ : ℕ} {ts : MonomList}
    (hts : ts.all (fun t ↦ decide (t.2.2.1 ≤ 0 ∧ t.2.2.2.2 ≤ Nζ)) = true) :
    ‖evalMonoms 1 1 ((y : ℂ) * Complex.I) ts‖ ≤ monomC0 1 ts * y ^ Nζ := by
  have hn : ‖(y : ℂ) * Complex.I‖ = y := by simp [abs_of_pos (by linarith : 0 < y)]
  simpa only [norm_one, max_self, pow_zero, mul_one, hn, max_eq_right hy] using
    norm_evalMonoms_le 1 1 ((y : ℂ) * Complex.I) hts

private def shearMainList : MonomList := [(-8,0,0,1,0),(-16,0,0,1,2),(-7,0,0,1,4),(0,-10,1,0,3),
  (0,-10,1,0,5),(0,-9,1,1,3),(0,-7,1,1,5)]
private def shearRemList : MonomList := [(16,0,0,1,0),(16,0,0,1,2),(-1,0,0,1,4),(1,0,0,1,6),
  (0,10,1,0,3),(0,9,1,1,3),(0,-2,1,1,5),(0,1,1,1,7)]
private def diffAcMainList : MonomList := [(108,0,0,1,2),(72,0,0,1,4),(-15,0,0,1,6),(0,180,1,0,1),
  (0,120,1,0,3),(0,65,1,0,5),(0,30,1,0,7),(0,180,1,1,1),(0,336,1,1,3),(0,236,1,1,5),(0,-45,1,1,7),
  (-180,0,2,0,0),(-300,0,2,0,2),(-260,0,2,0,4),(-180,0,2,0,6),(-90,0,2,0,8),(-180,0,2,1,2),
  (-228,0,2,1,4),(-281,0,2,1,6),(45,0,2,1,8),(0,-165,3,0,5),(0,-115,3,0,7),(0,-90,3,0,9),
  (0,-117,3,1,7),(0,15,3,1,9)]
private def diffAcRemList : MonomList := [(-72,0,0,1,2),(-24,0,0,1,4),(9,0,0,1,6),(-3,0,0,1,8),
  (0,-120,1,0,1),(0,-40,1,0,3),(0,-15,1,0,5),(0,-5,1,0,7),(0,-120,1,1,1),(0,-184,1,1,3),
  (0,-72,1,1,5),(0,31,1,1,7),(0,-9,1,1,9),(120,0,2,0,0),(160,0,2,0,2),(80,0,2,0,4),(40,0,2,0,6),
  (10,0,2,0,8),(120,0,2,1,2),(112,0,2,1,4),(87,0,2,1,6),(-40,0,2,1,8),(9,0,2,1,10),(0,55,3,0,5),
  (0,20,3,0,7),(0,5,3,0,9),(0,39,3,1,7),(0,-18,3,1,9),(0,3,3,1,11)]
private def sigmaPoly0SubList : MonomList := [(1,0,0,1,2),(0,-1,1,1,1),(0,1,1,1,3)]
private def sigmaPoly1List : MonomList := [(-1,0,0,1,1),(1,0,0,1,3),(0,10,1,0,0),(0,9,1,1,0),
  (0,-2,1,1,2),(0,1,1,1,4)]
private def sigmaPoly3SubList : MonomList := [(18,0,0,1,0),(-3,0,0,1,2),(0,-5,1,0,1),(0,46,1,1,1),
  (0,-9,1,1,3),(30,0,2,0,0),(10,0,2,0,2),(30,0,2,1,0),(-43,0,2,1,2),(9,0,2,1,4),(0,25,3,0,1),
  (0,5,3,0,3),(0,30,3,1,1),(0,-15,3,1,3),(0,3,3,1,5)]
private def sigmaPoly4List : MonomList := [(33,0,0,1,1),(-3,0,0,1,3),(0,25,1,0,0),(0,-5,1,0,2),
  (0,16,1,1,0),(0,79,1,1,2),(0,-9,1,1,4),(10,0,2,0,3),(23,0,2,1,1),(-64,0,2,1,3),(9,0,2,1,5),
  (0,55,3,0,0),(0,20,3,0,2),(0,5,3,0,4),(0,39,3,1,2),(0,-18,3,1,4),(0,3,3,1,6)]
private def sigmaPoly5List : MonomList := [(12,0,0,1,2),(0,20,1,0,1),(0,20,1,1,1),(0,24,1,1,3),
  (-20,0,2,0,0),(-20,0,2,0,2),(-20,0,2,1,2),(-12,0,2,1,4)]

private lemma norm_quad_sub_one_le (κ : ℂ) (d : ℝ) (m : ℕ) {P0 P1 P2 Zval : ℂ} {c0 c1 c2 : ℝ}
    (hd : 0 < d) (hκ : 0 < ‖κ‖) (hZ : ‖Zval‖ ≤ 2)
    (h0 : ‖P0 - (d : ℂ) * κ ^ (m + 1)‖ ≤ c0 * ‖κ‖ ^ m) (h1 : ‖P1‖ ≤ c1 * ‖κ‖ ^ m)
    (h2 : ‖P2‖ ≤ c2 * ‖κ‖ ^ m) :
    ‖1 / ((d : ℂ) * κ ^ (m + 1)) * (P0 + P1 * Zval + P2 * Zval ^ 2) - 1‖ ≤
      (c0 + 2 * c1 + 4 * c2) / (d * ‖κ‖) := by
  have hZ2 : ‖Zval‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg Zval]
  rw [show 1 / ((d : ℂ) * κ ^ (m + 1)) * (P0 + P1 * Zval + P2 * Zval ^ 2) - 1 = 1 / ((d : ℂ) *
      κ ^ (m + 1)) * ((P0 - (d : ℂ) * κ ^ (m + 1)) + P1 * Zval + P2 * Zval ^ 2) by
      field_simp [Complex.ofReal_ne_zero.mpr hd.ne', norm_pos_iff.mp hκ]; ring, norm_mul,
    norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, norm_pow]
  refine (mul_le_mul_of_nonneg_left (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
    le_rfl)).trans (?_ : _ ≤ (c0 + 2 * c1 + 4 * c2) * ‖κ‖ ^ m)) (by positivity)).trans_eq
    (by rw [pow_succ]; field_simp [hd.ne', hκ.ne', (pow_pos hκ m).ne'])
  simp only [norm_mul, norm_pow]
  nlinarith [mul_le_mul_of_nonneg_left hZ (norm_nonneg P1),
    mul_le_mul_of_nonneg_left hZ2 (norm_nonneg P2)]

private lemma norm_asymp_decomp_le (d : ℝ) (m a b kA kB kE pR : ℕ) {κ ζ R A B E : ℂ}
    {cA cB cE C : ℝ} (hd : 0 < d) (hκ : κ ≠ 0) (hζ : 1 ≤ ‖ζ‖) (hC : 0 ≤ C) (ha : kA + 1 = a)
    (hb : kB + 1 ≤ b + pR) (he : kE + 1 ≤ 2 * pR) (hA : ‖A‖ ≤ cA * ‖ζ‖ ^ kA)
    (hB : ‖B‖ ≤ cB * ‖ζ‖ ^ kB) (hE : ‖E‖ ≤ cE * ‖ζ‖ ^ kE) (hR : ‖R‖ ≤ C / ‖ζ‖ ^ pR) :
    ‖A / ((d : ℂ) * κ ^ m * ζ ^ a) + B / ((d : ℂ) * κ ^ m * ζ ^ b) * R +
        E / ((d : ℂ) * κ ^ m) * R ^ 2‖ ≤
      (cA + cB * C + cE * C ^ 2) / (d * ‖κ‖ ^ m * ‖ζ‖) := by
  have hκ0 := norm_pos_iff.mpr hκ
  have dpl {c : ℝ} {p q : ℕ} (hc : 0 ≤ c) (hpq : p + 1 ≤ q) :
      (c * ‖ζ‖ ^ p) / (d * ‖κ‖ ^ m * ‖ζ‖ ^ q) ≤ c / (d * ‖κ‖ ^ m * ‖ζ‖) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = c * (d * ‖κ‖ ^ m) * ‖ζ‖ ^ (p + 1) := by rw [pow_succ]; ring
      _ ≤ c * (d * ‖κ‖ ^ m) * ‖ζ‖ ^ q := by gcongr
      _ = _ := by ring
  have hnn {X : ℂ} {c : ℝ} {k : ℕ} (h : ‖X‖ ≤ c * ‖ζ‖ ^ k) : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
  have hcB := hnn hB; have hcE := hnn hE
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (?_ : _ ≤ cA / (d * ‖κ‖ ^ m * ‖ζ‖))
      (?_ : _ ≤ cB * C / (d * ‖κ‖ ^ m * ‖ζ‖)))
      (?_ : _ ≤ cE * C ^ 2 / (d * ‖κ‖ ^ m * ‖ζ‖))).trans_eq (by ring)) <;>
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, norm_pow]
  · exact (div_le_div_of_nonneg_right hA (by positivity)).trans (dpl (hnn hA) ha.le)
  · refine (mul_le_mul (div_le_div_of_nonneg_right hB (by positivity)) hR (norm_nonneg _)
      (by positivity)).trans ((?_ : _ = _).le.trans (dpl (mul_nonneg hcB hC) hb))
    rw [pow_add]; ring
  · have hR2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
    rw [div_pow, ← pow_mul, mul_comm pR 2] at hR2
    refine (mul_le_mul (div_le_div_of_nonneg_right hE (by positivity)) hR2 (by positivity)
      (by positivity)).trans ((?_ : _ = _).le.trans (dpl (mul_nonneg hcE (sq_nonneg C)) he))
    ring

private lemma plasmaDispersion_sum2 (ζ : ℂ) : (∑ n ∈ Finset.range 2,
    ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)) = ζ⁻¹ + ζ ^ (-3 : ℤ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.doubleFactorial, zpow_neg, zpow_ofNat, div_eq_inv_mul]

private lemma plasmaDispersion_sum3 (ζ : ℂ) : (∑ n ∈ Finset.range 3,
    ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)) =
    ζ⁻¹ + ζ ^ (-3 : ℤ) + 3 * ζ ^ (-5 : ℤ) := by
  rw [Finset.sum_range_succ, plasmaDispersion_sum2]
  norm_num [Nat.doubleFactorial, zpow_neg, zpow_ofNat, div_eq_mul_inv]

private lemma norm_sigmaShearOf_sub_one_asymp {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) {ζ Zval : ℂ}
    (hζ : 1 ≤ ‖ζ‖) {C2 : ℝ} (hC2 : 0 ≤ C2) (hZ : ‖Zval + ∑ n ∈ Finset.range 2,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ C2 / ‖ζ‖ ^ 5) :
    ‖sigmaShearOf κ r Zval ζ - 1‖ ≤ (monomC0 ‖r‖ shearMainList * max 1 ‖κ‖ +
      monomC0 ‖r‖ shearRemList * max 1 ‖κ‖ * C2 + 8 * ‖r‖ * C2 ^ 2) / (10 * ‖κ‖ ^ 2 * ‖ζ‖) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [plasmaDispersion_sum2] at hZ; set R : ℂ := Zval + (ζ⁻¹ + ζ ^ (-3 : ℤ))
  rw [show Zval = -ζ⁻¹ - ζ ^ (-3 : ℤ) + R by dsimp only [R]; ring,
    show sigmaShearOf κ r (-ζ⁻¹ - ζ ^ (-3 : ℤ) + R) ζ - 1 =
      evalMonoms κ r ζ shearMainList / (10 * κ ^ 2 * ζ ^ 6) +
        evalMonoms κ r ζ shearRemList / (10 * κ ^ 2 * ζ ^ 3) * R + (-8 * r / (10 * κ ^ 2)) * R ^ 2
      by rw [sigmaShearOf_def, sigmaPoly0_def, sigmaPoly1_def, sigmaPoly2_def]
         simp [shearMainList, shearRemList, evalMonoms, zpow_neg]; field_simp [hκ, hζ0]; ring]
  have hm := norm_evalMonoms_le κ r ζ (Nκ := 1) (Nζ := 5) (ts := shearMainList) (by decide)
  have hr := norm_evalMonoms_le κ r ζ (Nκ := 1) (Nζ := 7) (ts := shearRemList) (by decide)
  rw [pow_one, max_eq_right hζ] at hm hr
  exact norm_asymp_decomp_le 10 2 6 3 5 7 0 5 (by norm_num) hκ hζ hC2 rfl (by decide)
    (by decide) hm hr (by simp) hZ

private lemma norm_sigmaDiffAcOf_sub_one_asymp {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) {ζ Zval : ℂ}
    (hζ : 1 ≤ ‖ζ‖) {C3 : ℝ} (hC3 : 0 ≤ C3) (hZ : ‖Zval + ∑ n ∈ Finset.range 3,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ C3 / ‖ζ‖ ^ 7) :
    ‖sigmaDiffAcOf κ r Zval ζ - 1‖ ≤ (monomC0 ‖r‖ diffAcMainList * (max 1 ‖κ‖) ^ 3 +
      monomC0 ‖r‖ diffAcRemList * (max 1 ‖κ‖) ^ 3 * C3 +
      monomC0 ‖r‖ sigmaPoly5List * (max 1 ‖κ‖) ^ 3 * C3 ^ 2) / (30 * ‖κ‖ ^ 4 * ‖ζ‖) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [plasmaDispersion_sum3] at hZ; set R : ℂ := Zval + (ζ⁻¹ + ζ ^ (-3 : ℤ) + 3 * ζ ^ (-5 : ℤ))
  rw [show Zval = -ζ⁻¹ - ζ ^ (-3 : ℤ) - 3 * ζ ^ (-5 : ℤ) + R by dsimp only [R]; ring,
    show sigmaDiffAcOf κ r (-ζ⁻¹ - ζ ^ (-3 : ℤ) - 3 * ζ ^ (-5 : ℤ) + R) ζ - 1 =
      evalMonoms κ r ζ diffAcMainList / (30 * κ ^ 4 * ζ ^ 10) +
        evalMonoms κ r ζ diffAcRemList / (30 * κ ^ 4 * ζ ^ 5) * R +
        (evalMonoms κ r ζ sigmaPoly5List / (30 * κ ^ 4)) * R ^ 2 by
      rw [sigmaDiffAcOf_def, sigmaPoly3_def, sigmaPoly4_def, sigmaPoly5_def]
      simp [diffAcMainList, diffAcRemList, sigmaPoly5List, evalMonoms, zpow_neg]
      field_simp [hκ, hζ0]; ring_nf; simp only [Complex.I_sq]; ring]
  have hm := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 9) (ts := diffAcMainList) (by decide)
  have hr := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 11) (ts := diffAcRemList) (by decide)
  have h5 := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 4) (ts := sigmaPoly5List) (by decide)
  rw [max_eq_right hζ] at hm hr h5
  exact norm_asymp_decomp_le 30 4 10 5 9 11 4 7 (by norm_num) hκ hζ hC3 rfl (by decide)
    (by decide) hm hr h5 hZ

private def asympC (N : ℕ) : ℝ :=
  max (Classical.choose (Complex.exists_bound_plasmaDispersionPos_asymp N))
    (Classical.choose (Complex.exists_bound_plasmaDispersionNeg_asymp N))
private lemma asympC_pos (N : ℕ) : 0 < asympC N :=
  lt_max_of_lt_left (Classical.choose_spec (Complex.exists_bound_plasmaDispersionPos_asymp N)).1
private lemma norm_ZPos_le {ζ : ℂ} (h : 0 ≤ ζ.im) : ‖Complex.plasmaDispersionPos ζ‖ ≤ 2 :=
  (Complex.norm_plasmaDispersionPos_le_of_im_nonneg h).trans
    ((Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])).trans_eq (Real.sqrt_sq zero_le_two))
private lemma norm_ZNeg_le {ζ : ℂ} (h : ζ.im ≤ 0) : ‖Complex.plasmaDispersionNeg ζ‖ ≤ 2 :=
  (Complex.norm_plasmaDispersionNeg_le_of_im_nonpos h).trans
    ((Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])).trans_eq (Real.sqrt_sq zero_le_two))
private lemma ZPos_asymp (N : ℕ) {ζ : ℂ} (hζim : 0 ≤ ζ.im) (hζ : ζ ≠ 0) :
    ‖Complex.plasmaDispersionPos ζ + ∑ n ∈ Finset.range N,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC N / ‖ζ‖ ^ (2 * N + 1) :=
  ((Classical.choose_spec (Complex.exists_bound_plasmaDispersionPos_asymp N)).2 ζ hζim hζ).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
private lemma ZNeg_asymp (N : ℕ) {ζ : ℂ} (hζim : ζ.im ≤ 0) (hζ : ζ ≠ 0) :
    ‖Complex.plasmaDispersionNeg ζ + ∑ n ∈ Finset.range N,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC N / ‖ζ‖ ^ (2 * N + 1) :=
  ((Classical.choose_spec (Complex.exists_bound_plasmaDispersionNeg_asymp N)).2 ζ hζim hζ).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 2. Large-$|\zeta|$ Asymptotics and Errata Counterexamples -/

private lemma exists_bound_sigmaShear_aux {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) {Zfn : ℂ → ℂ}
    {P : ℂ → Prop} (hZ : ∀ ζ : ℂ, P ζ → ζ ≠ 0 → ‖Zfn ζ + ∑ n ∈ Finset.range 2,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 2 / ‖ζ‖ ^ 5) :
    ∃ C > 0, ∀ ζ : ℂ, P ζ → 1 ≤ ‖ζ‖ → ‖sigmaShearOf κ r (Zfn ζ) ζ - 1‖ ≤ C / ‖ζ‖ := by
  have hκ0 := norm_pos_iff.mpr hκ; have hC2 := (asympC_pos 2).le
  have hm := monomC0_nonneg (norm_nonneg r); have := hm shearMainList; have := hm shearRemList
  set N := monomC0 ‖r‖ shearMainList * max 1 ‖κ‖ +
    monomC0 ‖r‖ shearRemList * max 1 ‖κ‖ * asympC 2 + 8 * ‖r‖ * (asympC 2) ^ 2
  refine ⟨(N + 1) / (10 * ‖κ‖ ^ 2), by dsimp only [N]; positivity, fun ζ hP hζ ↦ ?_⟩
  rw [div_div]
  exact (norm_sigmaShearOf_sub_one_asymp hκ r hζ hC2 (hZ ζ hP
    (norm_pos_iff.mp (by linarith)))).trans
    (div_le_div_of_nonneg_right (by dsimp only [N]; linarith) (by positivity))

private lemma exists_bound_sigmaDiffAc_aux {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) {Zfn : ℂ → ℂ}
    {P : ℂ → Prop} (hZ : ∀ ζ : ℂ, P ζ → ζ ≠ 0 → ‖Zfn ζ + ∑ n ∈ Finset.range 3,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 3 / ‖ζ‖ ^ 7) :
    ∃ C > 0, ∀ ζ : ℂ, P ζ → 1 ≤ ‖ζ‖ → ‖sigmaDiffAcOf κ r (Zfn ζ) ζ - 1‖ ≤ C / ‖ζ‖ := by
  have hκ0 := norm_pos_iff.mpr hκ; have hC3 := (asympC_pos 3).le
  have hm := monomC0_nonneg (norm_nonneg r)
  have := hm diffAcMainList; have := hm diffAcRemList; have := hm sigmaPoly5List
  set N := monomC0 ‖r‖ diffAcMainList * (max 1 ‖κ‖) ^ 3 +
    monomC0 ‖r‖ diffAcRemList * (max 1 ‖κ‖) ^ 3 * asympC 3 +
    monomC0 ‖r‖ sigmaPoly5List * (max 1 ‖κ‖) ^ 3 * (asympC 3) ^ 2
  refine ⟨(N + 1) / (30 * ‖κ‖ ^ 4), by dsimp only [N]; positivity, fun ζ hP hζ ↦ ?_⟩
  rw [div_div]
  exact (norm_sigmaDiffAcOf_sub_one_asymp hκ r hζ hC3 (hZ ζ hP
    (norm_pos_iff.mp (by linarith)))).trans
    (div_le_div_of_nonneg_right (by dsimp only [N]; linarith) (by positivity))

/-- Large-$|\zeta|$ bound for `sigmaShearPos κ r` on $\mathrm{Im}\,\zeta \ge 0$. -/
theorem exists_bound_sigmaShearPos_sub_one_of_norm_ge_one {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) :
    ∃ C > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → 1 ≤ ‖ζ‖ → ‖sigmaShearPos κ r ζ - 1‖ ≤ C / ‖ζ‖ := by
  simpa only [sigmaShearPos_def] using exists_bound_sigmaShear_aux hκ r fun _ ↦ ZPos_asymp 2

/-- Large-$|\zeta|$ bound for `sigmaShearNeg κ r` on $\mathrm{Im}\,\zeta \le 0$. -/
theorem exists_bound_sigmaShearNeg_sub_one_of_norm_ge_one {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ.im ≤ 0 → 1 ≤ ‖ζ‖ → ‖sigmaShearNeg κ r ζ - 1‖ ≤ C / ‖ζ‖ := by
  simpa only [sigmaShearNeg_def] using exists_bound_sigmaShear_aux hκ r fun _ ↦ ZNeg_asymp 2

/-- Large-$|\zeta|$ bound for `sigmaDiffAcPos κ r` on $\mathrm{Im}\,\zeta \ge 0$. -/
theorem exists_bound_sigmaDiffAcPos_sub_one_of_norm_ge_one {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) :
    ∃ C > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → 1 ≤ ‖ζ‖ → ‖sigmaDiffAcPos κ r ζ - 1‖ ≤ C / ‖ζ‖ := by
  simpa only [sigmaDiffAcPos_def] using exists_bound_sigmaDiffAc_aux hκ r fun _ ↦ ZPos_asymp 3

/-- Large-$|\zeta|$ bound for `sigmaDiffAcNeg κ r` on $\mathrm{Im}\,\zeta \le 0$. -/
theorem exists_bound_sigmaDiffAcNeg_sub_one_of_norm_ge_one {κ : ℂ} (hκ : κ ≠ 0) (r : ℂ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ.im ≤ 0 → 1 ≤ ‖ζ‖ → ‖sigmaDiffAcNeg κ r ζ - 1‖ ≤ C / ‖ζ‖ := by
  simpa only [sigmaDiffAcNeg_def] using exists_bound_sigmaDiffAc_aux hκ r fun _ ↦ ZNeg_asymp 3

/-- Refutes the omitted square on $Z(\zeta)^2$ in `\label{asy1}` ($\kappa=1, r=1, \zeta=2$). -/
theorem asy1_paper_rhs_counterexample :
    (1 / (10 * (1 : ℂ) ^ 2)) *
        (sigmaPoly0 1 1 2 + sigmaPoly1 1 1 2 * (-(2 : ℂ)⁻¹ - 2 ^ (-3 : ℤ)) +
          sigmaPoly2 1 1 2 * (-(2 : ℂ)⁻¹ - 2 ^ (-3 : ℤ))) ≠
      (10 * (2 : ℂ) ^ 3 * 1 * ((2 : ℂ) ^ 3 * 1 - Complex.I * 2 ^ 2 - Complex.I) +
          1 * (-7 * Complex.I * 2 ^ 5 * 1 - 7 * 2 ^ 4 - 9 * Complex.I * 2 ^ 3 * 1 -
            16 * 2 ^ 2 - 8)) / (10 * (1 : ℂ) ^ 2 * 2 ^ 6) := by
  rw [sigmaPoly0_def, sigmaPoly1_def, sigmaPoly2_def]
  intro h; have hre := congr_arg Complex.re h; norm_num [zpow_neg] at hre

private lemma tendsto_of_norm_sub_le_div_atTop {f : ℝ → ℂ} {L : ℂ} {C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → ‖f y - L‖ ≤ C / y) : Tendsto f atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 1 ((|C| + 1) / ε), fun y hy ↦ ?_⟩
  have hεy : |C| + 1 ≤ y * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hy)
  rw [dist_eq_norm]; refine (h y (le_trans (le_max_left _ _) hy)).trans_lt ?_
  rw [div_lt_iff₀ (by linarith [le_max_left 1 ((|C| + 1) / ε)])]; linarith [le_abs_self C]

private def asy1RemList : MonomList := [(-72,0,0,0,0),(-48,0,0,0,2),(-56,0,0,0,4),(0,-57,0,0,5),
  (-13,0,0,0,6),(0,-13,0,0,7),(-10,0,0,0,8)]
private def asy1RNumList : MonomList := [(48,0,0,0,0),(16,0,0,0,2),(16,0,0,0,4),(0,19,0,0,5),
  (-1,0,0,0,6),(0,-2,0,0,7),(1,0,0,0,8),(0,1,0,0,9)]
private def asy1PaperRemList : MonomList :=
  [(-8,0,0,0,0),(-16,0,0,0,2),(0,-19,0,0,3),(-7,0,0,0,4)]

/-- Truncated shear expansion gives $-17\mathrm{i}/10$ instead of $-2\mathrm{i}$. -/
theorem asy1_paper_leading_coeff_counterexample :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I) * (sigmaShearPos 1 1 ((y : ℂ) * Complex.I) - 1))
        atTop (𝓝 (-2 * Complex.I)) ∧
      Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I) *
          ((10 * ((y : ℂ) * Complex.I) ^ 3 * 1 *
                (((y : ℂ) * Complex.I) ^ 3 * 1 - Complex.I * ((y : ℂ) * Complex.I) ^ 2 -
                  Complex.I) + 1 * (-7 * Complex.I * ((y : ℂ) * Complex.I) ^ 5 * 1 -
                7 * ((y : ℂ) * Complex.I) ^ 4 - 9 * Complex.I * ((y : ℂ) * Complex.I) ^ 3 * 1 -
                16 * ((y : ℂ) * Complex.I) ^ 2 - 8)) /
            (10 * (1 : ℂ) ^ 2 * ((y : ℂ) * Complex.I) ^ 6) - 1))
        atTop (𝓝 (-(17 / 10 : ℂ) * Complex.I)) ∧
      (-2 * Complex.I : ℂ) ≠ -(17 / 10 : ℂ) * Complex.I := by
  set C3 := asympC 3; have hC3 := (asympC_pos 3).le
  have hnorm : ∀ y : ℝ, 1 ≤ y → ‖(y : ℂ) * Complex.I‖ = y := fun y hy ↦ by
    simp [abs_of_pos (by linarith : 0 < y)]
  refine ⟨tendsto_of_norm_sub_le_div_atTop (C := (269 + 104 * C3 + 8 * C3 ^ 2) / 10)
      fun y hy ↦ ?_, tendsto_of_norm_sub_le_div_atTop (C := 5) fun y hy ↦ ?_,
    fun h ↦ by have him := congr_arg Complex.im h; norm_num at him⟩
  · set ζ : ℂ := (y : ℂ) * Complex.I
    have hζ0 : ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) Complex.I_ne_zero
    have hζn : ‖ζ‖ = y := hnorm y hy
    have hrem := ZPos_asymp 3 (by simp [ζ]; linarith) hζ0; rw [plasmaDispersion_sum3] at hrem
    set R : ℂ := Complex.plasmaDispersionPos ζ + (ζ⁻¹ + ζ ^ (-3 : ℤ) + 3 * ζ ^ (-5 : ℤ))
    have hA := norm_evalMonoms_I_mul_le hy (Nζ := 8) (ts := asy1RemList) (by decide)
    have hB := norm_evalMonoms_I_mul_le hy (Nζ := 9) (ts := asy1RNumList) (by decide)
    rw [show monomC0 1 asy1RemList = 269 by simp [monomC0, asy1RemList]; norm_num, ← hζn] at hA
    rw [show monomC0 1 asy1RNumList = 104 by simp [monomC0, asy1RNumList]; norm_num, ← hζn] at hB
    rw [show ζ * (sigmaShearPos 1 1 ζ - 1) - (-2 * Complex.I) =
      evalMonoms 1 1 ζ asy1RemList / (10 * 1 ^ 0 * ζ ^ 9) +
        evalMonoms 1 1 ζ asy1RNumList / (10 * 1 ^ 0 * ζ ^ 4) * R + (-8 * ζ / (10 * 1 ^ 0)) * R ^ 2
      by rw [sigmaShearPos_def, sigmaShearOf_def, show Complex.plasmaDispersionPos ζ =
        -ζ⁻¹ - ζ ^ (-3 : ℤ) - 3 * ζ ^ (-5 : ℤ) + R by dsimp only [R]; ring,
        sigmaPoly0_def, sigmaPoly1_def, sigmaPoly2_def]
         simp [asy1RemList, asy1RNumList, evalMonoms, zpow_neg]; field_simp [hζ0]; ring_nf]
    simpa [hζn, div_div, mul_comm (10 : ℝ) y] using norm_asymp_decomp_le 10 0 9 4 8 9 1 7
      (by norm_num) one_ne_zero (by rw [hζn]; exact hy) hC3 rfl (by decide) (by decide) hA hB
      (by simp) hrem
  · set ζ : ℂ := (y : ℂ) * Complex.I
    have hζ0 : ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) Complex.I_ne_zero
    have h1 := norm_evalMonoms_I_mul_le hy (Nζ := 4) (ts := asy1PaperRemList) (by decide)
    rw [show monomC0 1 asy1PaperRemList = 50 by simp [monomC0, asy1PaperRemList]; norm_num] at h1
    rw [show ζ * ((10 * ζ ^ 3 * 1 * (ζ ^ 3 * 1 - Complex.I * ζ ^ 2 - Complex.I) +
          1 * (-7 * Complex.I * ζ ^ 5 * 1 - 7 * ζ ^ 4 - 9 * Complex.I * ζ ^ 3 * 1 -
            16 * ζ ^ 2 - 8)) / (10 * 1 ^ 2 * ζ ^ 6) - 1) - (-(17 / 10 : ℂ) * Complex.I) =
        evalMonoms 1 1 ζ asy1PaperRemList / (10 * ζ ^ 5) by
      simp [asy1PaperRemList, evalMonoms]; field_simp [hζ0]; ring,
      norm_div, norm_mul, Complex.norm_ofNat, norm_pow, hnorm y hy]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq
      (by field_simp [(by linarith : y ≠ 0)]; ring)

/-- Refutes the omitted square on $Z(\zeta)^2$ in `\label{asy2}` ($\kappa=1, r=1, \zeta=2$). -/
theorem asy2_paper_rhs_counterexample :
    (1 / (30 * (1 : ℂ) ^ 4)) *
        (sigmaPoly3 1 1 2 + sigmaPoly4 1 1 2 * (-(2 : ℂ)⁻¹ - 2 ^ (-3 : ℤ)) +
          sigmaPoly5 1 1 2 * (-(2 : ℂ)⁻¹ - 2 ^ (-3 : ℤ))) ≠
      (Complex.I / (30 * (1 : ℂ) ^ 4 * 2 ^ 10)) *
        (5 * 1 * (-6 * Complex.I * 2 ^ 10 * 1 ^ 3 - 18 * 2 ^ 9 * 1 ^ 2 +
            18 * Complex.I * 2 ^ 8 * 1 + 2 ^ 7 * (6 - 23 * 1 ^ 2) + 36 * Complex.I * 2 ^ 6 * 1 +
            2 ^ 5 * (13 - 33 * 1 ^ 2) + 52 * Complex.I * 2 ^ 4 * 1 + 24 * 2 ^ 3 +
            60 * Complex.I * 2 ^ 2 * 1 + 36 * 2 + 36 * Complex.I * 1) +
          2 * 1 * (15 * 2 ^ 8 * 1 ^ 3 - 45 * Complex.I * 2 ^ 7 * 1 ^ 2 -
            9 * 2 ^ 6 * 1 * (13 * 1 ^ 2 + 5) + Complex.I * 2 ^ 5 * (281 * 1 ^ 2 + 15) +
            236 * 2 ^ 4 * 1 + 12 * Complex.I * 2 ^ 3 * (19 * 1 ^ 2 - 6) + 336 * 2 ^ 2 * 1 +
            36 * Complex.I * 2 * (5 * 1 ^ 2 - 3) + 180 * 1)) := by
  rw [sigmaPoly3_def, sigmaPoly4_def, sigmaPoly5_def]
  intro h; have hre := congr_arg Complex.re h; norm_num [zpow_neg] at hre

/-- $|\arg(\zeta)| \le \pi/2 - \delta$ fails on $-1/\tau \le \mathrm{Re}\,\lambda \le 0$. -/
theorem strip_arg_cone_counterexample {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    let ζ := spectralZeta k τ (-(1 / τ : ℝ) + Complex.I)
    0 ≤ ζ.im ∧ ζ.re < 0 ∧ Real.pi / 2 < |Complex.arg ζ| := by
  have hkpos := (waveNumber_pos_iff k).mpr hk
  have hτC := Complex.ofReal_ne_zero.mpr hτ.ne'; have hkC := Complex.ofReal_ne_zero.mpr hkpos.ne'
  rw [show spectralZeta k τ (-(1 / τ : ℝ) + Complex.I) = -((1 / waveNumber k : ℝ) : ℂ) by
    rw [spectralZeta_def, show (τ : ℂ) * (-(1 / τ : ℝ) + Complex.I) + 1 = Complex.I * (τ : ℂ) by
      push_cast; field_simp [hτC]; ring]
    push_cast; rw [← mul_assoc, Complex.I_mul_I]; field_simp [hτC, hkC]]
  have hre : (-((1 / waveNumber k : ℝ) : ℂ)).re < 0 := by simpa using div_pos one_pos hkpos
  refine ⟨by simp, hre, ?_⟩; rwa [← not_le, Complex.abs_arg_le_pi_div_two_iff, not_le]

/-! ### 3. Uniform $\mathcal{O}(\kappa^{-1})$ Convergence on Closed Half-Planes -/

private def shearUnifConst (nr : ℝ) : ℝ :=
  max ((monomC0 nr sigmaPoly0SubList + 2 * monomC0 nr sigmaPoly1List + 32 * nr + 1) / 10)
    ((monomC0 nr shearMainList + monomC0 nr shearRemList * asympC 2 +
      8 * nr * (asympC 2) ^ 2 + 1) / 10)
private def diffAcUnifConst (nr : ℝ) : ℝ :=
  max ((monomC0 nr sigmaPoly3SubList + 2 * monomC0 nr sigmaPoly4List +
      4 * monomC0 nr sigmaPoly5List + 1) / 30)
    ((monomC0 nr diffAcMainList + monomC0 nr diffAcRemList * asympC 3 +
      monomC0 nr sigmaPoly5List * (asympC 3) ^ 2 + 1) / 30)
private lemma shearUnifConst_pos {nr : ℝ} (hnr : 0 ≤ nr) : 0 < shearUnifConst nr := by
  have hm := monomC0_nonneg hnr; have := hm sigmaPoly0SubList; have := hm sigmaPoly1List
  exact lt_max_of_lt_left (by positivity)
private lemma diffAcUnifConst_pos {nr : ℝ} (hnr : 0 ≤ nr) : 0 < diffAcUnifConst nr := by
  have hm := monomC0_nonneg hnr; have := hm sigmaPoly3SubList; have := hm sigmaPoly4List
  have := hm sigmaPoly5List; exact lt_max_of_lt_left (by positivity)

private lemma norm_unif_split (κ ζ : ℂ) (d : ℝ) (p : ℕ) {v A1 A2 B2 : ℝ} (hd : 0 < d)
    (hκ : 1 ≤ ‖κ‖) (h1 : ‖ζ‖ ≤ 1 → v ≤ A1 / (d * ‖κ‖))
    (h2 : 1 ≤ ‖ζ‖ → v ≤ (A2 * ‖κ‖ ^ p + B2) / (d * ‖κ‖ ^ (p + 1) * ‖ζ‖))
    (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) : v ≤ max ((A1 + 1) / d) ((A2 + B2 + 1) / d) / ‖κ‖ := by
  rcases le_or_gt ‖ζ‖ 1 with hle | hgt
  · refine (h1 hle).trans (le_trans ?_
      (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)))
    rw [div_div, mul_comm d ‖κ‖]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hkp : 0 ≤ ‖κ‖ ^ p := by positivity
    have hB : B2 ≤ B2 * ‖κ‖ ^ p := le_mul_of_one_le_right hB2 (one_le_pow₀ hκ)
    have hκ0 : ‖κ‖ ≠ 0 := by linarith
    calc _ ≤ (A2 * ‖κ‖ ^ p + B2) / (d * ‖κ‖ ^ (p + 1) * ‖ζ‖) := h2 hgt.le
      _ ≤ ((A2 + B2 + 1) * ‖κ‖ ^ p) / (d * ‖κ‖ ^ (p + 1) * 1) := div_le_div₀
          (mul_nonneg (by linarith) hkp) (by nlinarith) (by positivity)
          (mul_le_mul_of_nonneg_left hgt.le (by positivity))
      _ = ((A2 + B2 + 1) / d) / ‖κ‖ := by rw [pow_succ]; field_simp [hd.ne', hκ0]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)

private lemma norm_sigmaShear_unif_le {κ r ζ Zval : ℂ} (hκ : 1 ≤ ‖κ‖)
    (hZ1 : ‖ζ‖ ≤ 1 → ‖Zval‖ ≤ 2) (hZ2 : 1 ≤ ‖ζ‖ → ζ ≠ 0 → ‖Zval + ∑ n ∈ Finset.range 2,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 2 / ‖ζ‖ ^ 5) :
    ‖sigmaShearOf κ r Zval ζ - 1‖ ≤ shearUnifConst ‖r‖ / ‖κ‖ := by
  have hm := monomC0_nonneg (norm_nonneg r); have := hm shearMainList; have := hm shearRemList
  have := (asympC_pos 2).le; rw [shearUnifConst]
  refine norm_unif_split κ ζ 10 1 (by norm_num) hκ
    (fun h ↦ ?_) (fun h ↦ ?_) (by positivity) (by positivity)
  · have h0 := norm_evalMonoms_le κ r ζ (Nκ := 1) (Nζ := 3) (ts := sigmaPoly0SubList) (by decide)
    have h1 := norm_evalMonoms_le κ r ζ (Nκ := 1) (Nζ := 4) (ts := sigmaPoly1List) (by decide)
    rw [max_eq_right hκ, max_eq_left h, one_pow, mul_one] at h0 h1; rw [sigmaShearOf_def]
    refine (norm_quad_sub_one_le κ 10 1 (c0 := monomC0 ‖r‖ sigmaPoly0SubList)
      (c1 := monomC0 ‖r‖ sigmaPoly1List) (c2 := 8 * ‖r‖)
      (by norm_num) (by linarith) (hZ1 h) ?_ ?_ ?_).trans_eq (by ring)
    · rwa [show sigmaPoly0 κ r ζ - ((10 : ℝ) : ℂ) * κ ^ (1 + 1) = evalMonoms κ r ζ
        sigmaPoly0SubList by rw [sigmaPoly0_def]; simp [sigmaPoly0SubList, evalMonoms]; ring]
    · rwa [show sigmaPoly1 κ r ζ = evalMonoms κ r ζ sigmaPoly1List by
        rw [sigmaPoly1_def]; simp [sigmaPoly1List, evalMonoms]; ring]
    · rw [sigmaPoly2_def, norm_mul, norm_neg, Complex.norm_ofNat, pow_one]
      simpa using mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ 8 * ‖r‖)
  · have hb := norm_sigmaShearOf_sub_one_asymp (κ := κ) (norm_pos_iff.mp (by linarith)) r h
      (asympC_pos 2).le (hZ2 h (norm_pos_iff.mp (by linarith)))
    rw [max_eq_right hκ] at hb; exact hb.trans_eq (by ring)

private lemma norm_sigmaDiffAc_unif_le {κ r ζ Zval : ℂ} (hκ : 1 ≤ ‖κ‖)
    (hZ1 : ‖ζ‖ ≤ 1 → ‖Zval‖ ≤ 2) (hZ3 : 1 ≤ ‖ζ‖ → ζ ≠ 0 → ‖Zval + ∑ n ∈ Finset.range 3,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 3 / ‖ζ‖ ^ 7) :
    ‖sigmaDiffAcOf κ r Zval ζ - 1‖ ≤ diffAcUnifConst ‖r‖ / ‖κ‖ := by
  have hm := monomC0_nonneg (norm_nonneg r)
  have := hm diffAcMainList; have := hm diffAcRemList; have := hm sigmaPoly5List
  have := (asympC_pos 3).le
  set A1 := monomC0 ‖r‖ sigmaPoly3SubList + 2 * monomC0 ‖r‖ sigmaPoly4List +
    4 * monomC0 ‖r‖ sigmaPoly5List
  set A2 := monomC0 ‖r‖ diffAcMainList + monomC0 ‖r‖ diffAcRemList * asympC 3 +
    monomC0 ‖r‖ sigmaPoly5List * (asympC 3) ^ 2; rw [diffAcUnifConst]
  refine (norm_unif_split κ ζ 30 3 (A1 := A1) (A2 := A2) (B2 := 0) (by norm_num) hκ
    (fun h ↦ ?_) (fun h ↦ ?_) (by positivity) le_rfl).trans_eq (by simp only [A1, A2, add_zero])
  · have h3 := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 5) (ts := sigmaPoly3SubList) (by decide)
    have h4 := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 6) (ts := sigmaPoly4List) (by decide)
    have h5 := norm_evalMonoms_le κ r ζ (Nκ := 3) (Nζ := 4) (ts := sigmaPoly5List) (by decide)
    rw [max_eq_right hκ, max_eq_left h, one_pow, mul_one] at h3 h4 h5; rw [sigmaDiffAcOf_def]
    refine norm_quad_sub_one_le κ 30 3 (c0 := monomC0 ‖r‖ sigmaPoly3SubList)
      (c1 := monomC0 ‖r‖ sigmaPoly4List) (c2 := monomC0 ‖r‖ sigmaPoly5List)
      (by norm_num) (by linarith) (hZ1 h) ?_ ?_ ?_
    · rwa [show sigmaPoly3 κ r ζ - ((30 : ℝ) : ℂ) * κ ^ (3 + 1) = evalMonoms κ r ζ
        sigmaPoly3SubList by rw [sigmaPoly3_def]; simp [sigmaPoly3SubList, evalMonoms]; ring]
    · rwa [show sigmaPoly4 κ r ζ = evalMonoms κ r ζ sigmaPoly4List by
        rw [sigmaPoly4_def]; simp [sigmaPoly4List, evalMonoms]; ring_nf; simp [Complex.I_sq]; ring]
    · rwa [show sigmaPoly5 κ r ζ = evalMonoms κ r ζ sigmaPoly5List by
        rw [sigmaPoly5_def]; simp [sigmaPoly5List, evalMonoms]; ring]
  · have hb := norm_sigmaDiffAcOf_sub_one_asymp (κ := κ) (norm_pos_iff.mp (by linarith)) r h
      (asympC_pos 3).le (hZ3 h (norm_pos_iff.mp (by linarith)))
    rw [max_eq_right hκ] at hb; exact hb.trans_eq (by dsimp only [A2]; ring)

/-- Uniform $\mathcal{O}(\kappa^{-1})$ bound for `sigmaShearPos` on $\mathrm{Im}\,\zeta \ge 0$. -/
theorem exists_uniform_bound_sigmaShearPos_sub_one (r : ℂ) :
    ∃ C > 0, ∀ κ ζ : ℂ, 1 ≤ ‖κ‖ → 0 ≤ ζ.im → ‖sigmaShearPos κ r ζ - 1‖ ≤ C / ‖κ‖ :=
  ⟨shearUnifConst ‖r‖, shearUnifConst_pos (norm_nonneg r), fun _ _ hκ h ↦ by
    rw [sigmaShearPos_def]
    exact norm_sigmaShear_unif_le hκ (fun _ ↦ norm_ZPos_le h) (fun _ ↦ ZPos_asymp 2 h)⟩

/-- Uniform $\mathcal{O}(\kappa^{-1})$ bound for `sigmaShearNeg` on $\mathrm{Im}\,\zeta \le 0$. -/
theorem exists_uniform_bound_sigmaShearNeg_sub_one (r : ℂ) :
    ∃ C > 0, ∀ κ ζ : ℂ, 1 ≤ ‖κ‖ → ζ.im ≤ 0 → ‖sigmaShearNeg κ r ζ - 1‖ ≤ C / ‖κ‖ :=
  ⟨shearUnifConst ‖r‖, shearUnifConst_pos (norm_nonneg r), fun _ _ hκ h ↦ by
    rw [sigmaShearNeg_def]
    exact norm_sigmaShear_unif_le hκ (fun _ ↦ norm_ZNeg_le h) (fun _ ↦ ZNeg_asymp 2 h)⟩

/-- Uniform $\mathcal{O}(\kappa^{-1})$ bound for `sigmaDiffAcPos` on $\mathrm{Im}\,\zeta \ge 0$. -/
theorem exists_uniform_bound_sigmaDiffAcPos_sub_one (r : ℂ) :
    ∃ C > 0, ∀ κ ζ : ℂ, 1 ≤ ‖κ‖ → 0 ≤ ζ.im → ‖sigmaDiffAcPos κ r ζ - 1‖ ≤ C / ‖κ‖ :=
  ⟨diffAcUnifConst ‖r‖, diffAcUnifConst_pos (norm_nonneg r), fun _ _ hκ h ↦ by
    rw [sigmaDiffAcPos_def]
    exact norm_sigmaDiffAc_unif_le hκ (fun _ ↦ norm_ZPos_le h) (fun _ ↦ ZPos_asymp 3 h)⟩

/-- Uniform $\mathcal{O}(\kappa^{-1})$ bound for `sigmaDiffAcNeg` on $\mathrm{Im}\,\zeta \le 0$. -/
theorem exists_uniform_bound_sigmaDiffAcNeg_sub_one (r : ℂ) :
    ∃ C > 0, ∀ κ ζ : ℂ, 1 ≤ ‖κ‖ → ζ.im ≤ 0 → ‖sigmaDiffAcNeg κ r ζ - 1‖ ≤ C / ‖κ‖ :=
  ⟨diffAcUnifConst ‖r‖, diffAcUnifConst_pos (norm_nonneg r), fun _ _ hκ h ↦ by
    rw [sigmaDiffAcNeg_def]
    exact norm_sigmaDiffAc_unif_le hκ (fun _ ↦ norm_ZNeg_le h) (fun _ ↦ ZNeg_asymp 3 h)⟩

/-- Universal threshold $\kappa_{\mathrm{crit}}(r) \ge 1$ (independent of $\tau, \mathbf{k}$). -/
def κCrit (r : ℝ) : ℝ := max 1 (4 * max (shearUnifConst |r|) (diffAcUnifConst |r|))
/-- `κCrit r` is always at least $1$. -/
theorem one_le_κCrit (r : ℝ) : 1 ≤ κCrit r := le_max_left _ _
/-- `κCrit r` is strictly positive. -/
theorem κCrit_pos (r : ℝ) : 0 < κCrit r := lt_of_lt_of_le zero_lt_one (one_le_κCrit r)

private lemma norm_quarter_of_gt_κCrit {κ r C : ℝ} (hC : 4 * C ≤ κCrit r) (hκ : κCrit r < κ)
    {z : ℂ} (hz : 1 ≤ ‖(κ : ℂ)‖ → ‖z - 1‖ ≤ C / ‖(κ : ℂ)‖) : ‖z - 1‖ < 1 / 4 := by
  have hκpos := lt_trans (κCrit_pos r) hκ
  have hnκ : ‖(κ : ℂ)‖ = κ := by simp [abs_of_pos hκpos]
  have hbd := hz (hnκ.symm ▸ (one_le_κCrit r).trans hκ.le); rw [hnκ] at hbd
  exact hbd.trans_lt ((div_lt_iff₀ hκpos).mpr (by linarith))

private lemma norm_sigmaShear_lt_quarter {κ r : ℝ} (hκ : κCrit r < κ) {ζ Zval : ℂ}
    (hZ1 : ‖ζ‖ ≤ 1 → ‖Zval‖ ≤ 2) (hZ2 : 1 ≤ ‖ζ‖ → ζ ≠ 0 → ‖Zval + ∑ n ∈ Finset.range 2,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 2 / ‖ζ‖ ^ 5) :
    ‖sigmaShearOf (κ : ℂ) (r : ℂ) Zval ζ - 1‖ < 1 / 4 :=
  norm_quarter_of_gt_κCrit ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
    (le_max_right _ _)) hκ fun h1 ↦ by
      simpa using norm_sigmaShear_unif_le (r := (r : ℂ)) h1 hZ1 hZ2

private lemma norm_sigmaDiffAc_lt_quarter {κ r : ℝ} (hκ : κCrit r < κ) {ζ Zval : ℂ}
    (hZ1 : ‖ζ‖ ≤ 1 → ‖Zval‖ ≤ 2) (hZ3 : 1 ≤ ‖ζ‖ → ζ ≠ 0 → ‖Zval + ∑ n ∈ Finset.range 3,
      ((2 * n - 1).doubleFactorial : ℂ) / ζ ^ (2 * n + 1)‖ ≤ asympC 3 / ‖ζ‖ ^ 7) :
    ‖sigmaDiffAcOf (κ : ℂ) (r : ℂ) Zval ζ - 1‖ < 1 / 4 :=
  norm_quarter_of_gt_κCrit ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans
    (le_max_right _ _)) hκ fun h1 ↦ by
      simpa using norm_sigmaDiffAc_unif_le (r := (r : ℂ)) h1 hZ1 hZ3

/-- Bound $\|\Sigma_{\mathrm{shear}}^+ - 1\| < 1/3$ for $\kappa > \kappa_{\mathrm{crit}}(r)$. -/
theorem norm_sigmaShearPos_sub_one_lt_of_gt_κCrit {κ r : ℝ} (hκ : κCrit r < κ) {ζ : ℂ}
    (hζim : 0 ≤ ζ.im) : ‖sigmaShearPos (κ : ℂ) (r : ℂ) ζ - 1‖ < 1 / 3 := by
  rw [sigmaShearPos_def]; exact (norm_sigmaShear_lt_quarter hκ (fun _ ↦ norm_ZPos_le hζim)
    (fun _ ↦ ZPos_asymp 2 hζim)).trans (by norm_num)

/-- Bound $\|\Sigma_{\mathrm{shear}}^- - 1\| < 1/3$ for $\kappa > \kappa_{\mathrm{crit}}(r)$. -/
theorem norm_sigmaShearNeg_sub_one_lt_of_gt_κCrit {κ r : ℝ} (hκ : κCrit r < κ) {ζ : ℂ}
    (hζim : ζ.im ≤ 0) : ‖sigmaShearNeg (κ : ℂ) (r : ℂ) ζ - 1‖ < 1 / 3 := by
  rw [sigmaShearNeg_def]; exact (norm_sigmaShear_lt_quarter hκ (fun _ ↦ norm_ZNeg_le hζim)
    (fun _ ↦ ZNeg_asymp 2 hζim)).trans (by norm_num)

/-- Bound $\|\Sigma_{\mathrm{diff,ac}}^+ - 1\| < 1/3$ for $\kappa > \kappa_{\mathrm{crit}}(r)$. -/
theorem norm_sigmaDiffAcPos_sub_one_lt_of_gt_κCrit {κ r : ℝ} (hκ : κCrit r < κ) {ζ : ℂ}
    (hζim : 0 ≤ ζ.im) : ‖sigmaDiffAcPos (κ : ℂ) (r : ℂ) ζ - 1‖ < 1 / 3 := by
  rw [sigmaDiffAcPos_def]; exact (norm_sigmaDiffAc_lt_quarter hκ (fun _ ↦ norm_ZPos_le hζim)
    (fun _ ↦ ZPos_asymp 3 hζim)).trans (by norm_num)

/-- Bound $\|\Sigma_{\mathrm{diff,ac}}^- - 1\| < 1/3$ for $\kappa > \kappa_{\mathrm{crit}}(r)$. -/
theorem norm_sigmaDiffAcNeg_sub_one_lt_of_gt_κCrit {κ r : ℝ} (hκ : κCrit r < κ) {ζ : ℂ}
    (hζim : ζ.im ≤ 0) : ‖sigmaDiffAcNeg (κ : ℂ) (r : ℂ) ζ - 1‖ < 1 / 3 := by
  rw [sigmaDiffAcNeg_def]; exact (norm_sigmaDiffAc_lt_quarter hκ (fun _ ↦ norm_ZNeg_le hζim)
    (fun _ ↦ ZNeg_asymp 3 hζim)).trans (by norm_num)

private lemma norm_sq_mul_sub_one_lt_one {a b : ℂ} (ha : ‖a - 1‖ < 1 / 4)
    (hb : ‖b - 1‖ < 1 / 4) : ‖a ^ 2 * b - 1‖ < 1 := by
  rw [show a ^ 2 * b - 1 = ((a - 1) ^ 2 + 2 * (a - 1)) * (b - 1 + 1) + (b - 1) by ring]
  have hb1 : ‖b - 1 + 1‖ < 5 / 4 := (norm_add_le _ _).trans_lt (by rw [norm_one]; linarith)
  have ha1 : ‖(a - 1) ^ 2 + 2 * (a - 1)‖ < 9 / 16 := by
    calc ‖(a - 1) ^ 2 + 2 * (a - 1)‖
      _ ≤ ‖(a - 1) ^ 2‖ + ‖(2 : ℂ) * (a - 1)‖ := norm_add_le _ _
      _ = ‖a - 1‖ ^ 2 + 2 * ‖a - 1‖ := by simp [norm_pow]
      _ < 9 / 16 := by nlinarith [norm_nonneg (a - 1)]
  have hmul : ‖(a - 1) ^ 2 + 2 * (a - 1)‖ * ‖b - 1 + 1‖ < (9 / 16) * (5 / 4) := by gcongr
  exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)).trans_lt (by linarith)

private lemma im_spectralZeta_nonneg_of_re_ge {τ : ℝ} (hτ : 0 < τ) {k : WaveVec}
    (hkpos : 0 < τ * waveNumber k) {lam : ℂ} (hre : -(1 / τ) ≤ lam.re) :
    0 ≤ (spectralZeta k τ lam).im := by
  rw [im_spectralZeta]; have : -1 = τ * -(1 / τ) := by field_simp [hτ.ne']
  exact div_nonneg (by linarith [mul_le_mul_of_nonneg_left hre hτ.le]) hkpos.le

private lemma im_spectralZeta_nonpos_of_re_le {τ : ℝ} (hτ : 0 < τ) {k : WaveVec}
    (hkpos : 0 < τ * waveNumber k) {lam : ℂ} (hre : lam.re ≤ -(1 / τ)) :
    (spectralZeta k τ lam).im ≤ 0 := by
  rw [im_spectralZeta]; have : -1 = τ * -(1 / τ) := by field_simp [hτ.ne']
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [mul_le_mul_of_nonneg_left hre hτ.le]) hkpos.le

/-- Uniform bound $\|\Sigma_{\mathbf{k},\tau}^+(\lambda) - 1\| < 1$ for
$\mathrm{Re}\,\lambda \ge -1/\tau$. -/
theorem norm_spectralFunctionPos_sub_one_lt {τ : ℝ} (hτ : 0 < τ) {r : ℝ} {k : WaveVec}
    (hκ : κCrit r < τ * waveNumber k) {lam : ℂ} (hre : -(1 / τ) ≤ lam.re) :
    ‖spectralFunctionPos k τ r lam - 1‖ < 1 := by
  have hζim := im_spectralZeta_nonneg_of_re_ge hτ (lt_trans (κCrit_pos r) hκ) hre
  rw [spectralFunctionPos_def, sigmaShearLamPos_def, sigmaDiffAcLamPos_def,
    sigmaShearPos_def, sigmaDiffAcPos_def]
  exact norm_sq_mul_sub_one_lt_one
    (norm_sigmaShear_lt_quarter hκ (fun _ ↦ norm_ZPos_le hζim) (fun _ ↦ ZPos_asymp 2 hζim))
    (norm_sigmaDiffAc_lt_quarter hκ (fun _ ↦ norm_ZPos_le hζim) (fun _ ↦ ZPos_asymp 3 hζim))

/-- Uniform bound $\|\Sigma_{\mathbf{k},\tau}^-(\lambda) - 1\| < 1$ for
$\mathrm{Re}\,\lambda \le -1/\tau$. -/
theorem norm_spectralFunctionNeg_sub_one_lt {τ : ℝ} (hτ : 0 < τ) {r : ℝ} {k : WaveVec}
    (hκ : κCrit r < τ * waveNumber k) {lam : ℂ} (hre : lam.re ≤ -(1 / τ)) :
    ‖spectralFunctionNeg k τ r lam - 1‖ < 1 := by
  have hζim := im_spectralZeta_nonpos_of_re_le hτ (lt_trans (κCrit_pos r) hκ) hre
  rw [spectralFunctionNeg_def, sigmaShearLamNeg_def, sigmaDiffAcLamNeg_def,
    sigmaShearNeg_def, sigmaDiffAcNeg_def]
  exact norm_sq_mul_sub_one_lt_one
    (norm_sigmaShear_lt_quarter hκ (fun _ ↦ norm_ZNeg_le hζim) (fun _ ↦ ZNeg_asymp 2 hζim))
    (norm_sigmaDiffAc_lt_quarter hκ (fun _ ↦ norm_ZNeg_le hζim) (fun _ ↦ ZNeg_asymp 3 hζim))

/-! ### 4. Rouché Rectangle Argument, $k_{\mathrm{crit}}$, and $1/\tau$ Scaling -/

/-- Counterexample witnessing the typo in $\mathbf{R}_a$: it lies in $\mathrm{Im}\,\lambda \ge 0$
rather than spanning $[-1/\tau, 0] \times [-a, a]$. -/
theorem rect_Ra_paper_typo_counterexample {k : WaveVec} (hk : k ≠ 0) {τ a : ℝ} (hτ : 0 < τ)
    (ha : 0 < a) :
    let Ra :=
      Complex.Rectangle (-a : ℂ) ((a : ℂ) + Complex.I * (1 / (τ * waveNumber k) : ℝ))
    let p := (-(1 / (2 * τ) : ℝ) : ℂ) - Complex.I * (a : ℂ)
    (a : ℂ) ∈ Ra ∧ ¬(-(1 / τ) ≤ (a : ℂ).re ∧ (a : ℂ).re ≤ 0) ∧
      (-(1 / τ) ≤ p.re ∧ p.re ≤ 0 ∧ -a ≤ p.im ∧ p.im ≤ a) ∧ p ∉ Ra := by
  have him_pos := div_pos one_pos (mul_pos hτ ((waveNumber_pos_iff k).mpr hk))
  set p : ℂ := (-(1 / (2 * τ) : ℝ) : ℂ) - Complex.I * (a : ℂ)
  have hp_re : p.re = -(1 / (2 * τ)) := by simp [p]
  have hp_im : p.im = -a := by simp [p]
  refine ⟨⟨by simpa [Set.uIcc_of_le (by linarith : -a ≤ a)] using ha.le, by simp⟩, by simp [ha],
    ⟨by rw [hp_re, neg_le_neg_iff]; exact div_le_div_of_nonneg_left zero_le_one hτ (by linarith),
     by rw [hp_re, neg_nonpos]; positivity, by rw [hp_im], by rw [hp_im]; linarith⟩,
    fun hp ↦ ?_⟩
  have h := hp.2
  simp only [Set.mem_preimage, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, mul_zero, neg_zero,
    Set.uIcc_of_le him_pos.le, Set.mem_Icc, hp_im] at h; linarith

private lemma rectangle_subset_ball (z w : ℂ) (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    Complex.Rectangle z w ⊆ ball (0 : ℂ) (2 * (‖z‖ + ‖w‖) + 1) := fun p hp ↦ by
  have h1 : z.re ≤ p.re ∧ p.re ≤ w.re := by simpa [Set.uIcc_of_le hre] using hp.1
  have h2 : z.im ≤ p.im ∧ p.im ≤ w.im := by simpa [Set.uIcc_of_le him] using hp.2
  have hre_abs : |p.re| ≤ ‖z‖ + ‖w‖ := abs_le.mpr
    ⟨by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z, norm_nonneg w],
     by linarith [le_abs_self w.re, Complex.abs_re_le_norm w, norm_nonneg z]⟩
  have him_abs : |p.im| ≤ ‖z‖ + ‖w‖ := abs_le.mpr
    ⟨by linarith [neg_abs_le z.im, Complex.abs_im_le_norm z, norm_nonneg w],
     by linarith [le_abs_self w.im, Complex.abs_im_le_norm w, norm_nonneg z]⟩
  have hnorm : ‖p‖ ≤ |p.re| + |p.im| := by
    rw [← Complex.re_add_im p]; simpa using norm_add_le (p.re : ℂ) ((p.im : ℂ) * Complex.I)
  rw [Metric.mem_ball, dist_zero_right]; linarith

/-- Rouché zero-counting on rectangles in $\mathrm{Re}\,\lambda \ge -1/\tau$: total zero
multiplicity of `spectralFunctionPos k τ r` in `interior (Rectangle z w)` vanishes when
$\tau |\mathbf{k}| > \kappa_{\mathrm{crit}}(r)$. -/
theorem finsum_analyticOrderNatAt_spectralFunctionPos_rectangle_eq_zero {τ : ℝ} (hτ : 0 < τ)
    {r : ℝ} {k : WaveVec} (hκ : κCrit r < τ * waveNumber k) {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hstrip : -(1 / τ) ≤ z.re) :
    (∑ᶠ lam ∈ interior (Complex.Rectangle z w),
      analyticOrderNatAt (spectralFunctionPos k τ r) lam) = 0 := by
  classical
  set g := spectralFunctionPos k τ r; have hg_an := analyticOnNhd_spectralFunctionPos k τ r
  have hRect_ball := rectangle_subset_ball z w hre him
  have hz_rect : z ∈ Complex.Rectangle z w := ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  have hbd_rect : ∀ p ∈ Complex.Rectangle z w, ‖g p - 1‖ < 1 := fun p hp ↦
    norm_spectralFunctionPos_sub_one_lt hτ hκ
      (hstrip.trans (by simpa [Set.uIcc_of_le hre] using hp.1 : z.re ≤ p.re ∧ p.re ≤ w.re).1)
  have hne_rect : ∀ p ∈ Complex.Rectangle z w, g p ≠ 0 := fun p hp h0 ↦ by
    have h1 := hbd_rect p hp; simp [h0] at h1
  obtain ⟨S, hS_spec, _⟩ :=
    (hg_an.mono (Set.subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (ball_subset_closedBall (hRect_ball hz_rect)) (hne_rect z hz_rect)
  have hrouche := TauCeti.rouche_add_nullHomologous (f := fun _ ↦ (1 : ℂ)) (g := fun p ↦ g p - 1)
    isOpen_ball analyticOnNhd_const (fun p _ ↦ (hg_an p (Set.mem_univ _)).sub analyticAt_const)
    (fun _ _ h1 ↦ absurd h1 one_ne_zero)
    (fun p hpU hsum ↦ (hS_spec p).mpr ⟨hpU, by simpa only [add_sub_cancel] using hsum⟩)
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hRect_ball (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_ball)
    (fun t _ ↦ by simpa only [norm_one] using hbd_rect _ (Complex.rectBoundary_mem_rectangle t))
  rw [Finset.sum_eq_zero (fun _ _ ↦ by
      simp [analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]),
    show (fun w ↦ (1 : ℂ) + (g w - 1)) = g from funext fun _ ↦ add_sub_cancel 1 _] at hrouche
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ interior (Complex.Rectangle z w))] at hrouche
  have h2 : ∑ p ∈ S.filter (· ∉ interior (Complex.Rectangle z w)),
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
        (analyticOrderNatAt g p : ℂ) = 0 := Finset.sum_eq_zero fun p hp ↦ by
    obtain ⟨hpS, hnot⟩ := Finset.mem_filter.mp hp
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hrect ↦
      if hfr : p ∈ frontier (Complex.Rectangle z w) then
        hne_rect p ((Complex.isClosed_rectangle z w).frontier_subset hfr) ((hS_spec p).mp hpS).2
      else hnot (by
        rw [Complex.interior_rectangle hre him]
        exact Complex.mem_Ioo_reProdIm_of_mem_rectangle hre him hrect hfr), zero_mul]
  have h1 : ∑ p ∈ S.filter (· ∈ interior (Complex.Rectangle z w)),
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
        (analyticOrderNatAt g p : ℂ) = ∑ p ∈ S.filter (· ∈ interior (Complex.Rectangle z w)),
      (analyticOrderNatAt g p : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
    have hpint := (Finset.mem_filter.mp hp).2; rw [Complex.interior_rectangle hre him] at hpint
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hpint, one_mul]
  rw [h1, h2, add_zero, ← Nat.cast_sum] at hrouche
  have hsum_zero : ∑ p ∈ S.filter (· ∈ interior (Complex.Rectangle z w)),
      analyticOrderNatAt g p = 0 := Nat.cast_eq_zero.mp hrouche.symm
  refine finsum_mem_eq_zero_of_forall_eq_zero fun lam hlam ↦ ?_
  by_cases h0 : g lam = 0
  · exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := analyticOrderNatAt g)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr
        ⟨(hS_spec lam).mpr ⟨hRect_ball (interior_subset hlam), h0⟩, hlam⟩)).trans_eq hsum_zero)
  · rw [analyticOrderNatAt, (hg_an lam (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr h0]; rfl

/-- Nonvanishing of `spectralFunctionPos k τ r` on $\mathrm{Re}\,\lambda \ge -1/\tau$. -/
theorem spectralFunctionPos_ne_zero_of_re_ge {τ : ℝ} (hτ : 0 < τ) {r : ℝ} {k : WaveVec}
    (hκ : κCrit r < τ * waveNumber k) {lam : ℂ} (hre : -(1 / τ) ≤ lam.re) :
    spectralFunctionPos k τ r lam ≠ 0 := fun h0 ↦ by
  have h1 := norm_spectralFunctionPos_sub_one_lt hτ hκ hre; simp [h0] at h1

/-- Nonvanishing of `spectralFunctionPos k τ r` on `interior (Rectangle z w)` in
$\mathrm{Re}\,\lambda \ge -1/\tau$. -/
theorem spectralFunctionPos_ne_zero_of_mem_interior_rectangle {τ : ℝ} (hτ : 0 < τ)
    {r : ℝ} {k : WaveVec} (hκ : κCrit r < τ * waveNumber k) {z w : ℂ} (hre : z.re ≤ w.re)
    (hstrip : -(1 / τ) ≤ z.re) {lam : ℂ}
    (hlam : lam ∈ interior (Complex.Rectangle z w)) : spectralFunctionPos k τ r lam ≠ 0 :=
  spectralFunctionPos_ne_zero_of_re_ge hτ hκ (hstrip.trans (by
    simpa [Set.uIcc_of_le hre] using (interior_subset hlam).1 : z.re ≤ lam.re ∧ lam.re ≤ w.re).1)

/-- Nonvanishing of `spectralFunctionNeg k τ r` on $\mathrm{Re}\,\lambda \le -1/\tau$. -/
theorem spectralFunctionNeg_ne_zero_of_re_le {τ : ℝ} (hτ : 0 < τ) {r : ℝ} {k : WaveVec}
    (hκ : κCrit r < τ * waveNumber k) {lam : ℂ} (hre : lam.re ≤ -(1 / τ)) :
    spectralFunctionNeg k τ r lam ≠ 0 := fun h0 ↦ by
  have h1 := norm_spectralFunctionNeg_sub_one_lt hτ hκ hre; simp [h0] at h1

/-- Critical wave number $k_{\mathrm{crit}}(\tau, r) = \kappa_{\mathrm{crit}}(r) / \tau$. -/
def kCrit (τ r : ℝ) : ℝ := κCrit r / τ
/-- Defining formula for `kCrit`. -/
theorem kCrit_def (τ r : ℝ) : kCrit τ r = κCrit r / τ := by unfold kCrit; rfl
/-- For $\tau > 0$, `kCrit τ r` is strictly positive. -/
theorem kCrit_pos {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : 0 < kCrit τ r := div_pos (κCrit_pos r) hτ
/-- Exact $1/\tau$ scaling: $k_{\mathrm{crit}}(\tau, r) = k_{\mathrm{crit}}(1, r) / \tau$. -/
theorem kCrit_scaling (τ r : ℝ) : kCrit τ r = kCrit 1 r / τ := by
  rw [kCrit_def, kCrit_def, div_one]

/-- Above the critical wave number, `shakhovModeOp τ r k` has empty point spectrum. -/
theorem shakhovModeOp_pointSpectrum_eq_empty_of_gt_kCrit {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {k : WaveVec} (hk : k ≠ 0) (hkcrit : kCrit τ r < waveNumber k) :
    (shakhovModeOp τ r k).pointSpectrum = ∅ := by
  have hκ : κCrit r < τ * waveNumber k := (div_lt_iff₀' hτ).mp (by rwa [← kCrit_def])
  have hinv : τ * -(1 / τ) = -1 := by field_simp [hτ.ne']
  ext lam; simp only [Set.mem_empty_iff_false, iff_false]
  rcases lt_trichotomy lam.re (-(1 / τ)) with hlt | heq | hgt
  · rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hlt.ne,
      spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_neg hk hτ r
        (by linarith [mul_lt_mul_of_pos_left hlt hτ])]
    exact spectralFunctionNeg_ne_zero_of_re_le hτ hκ hlt.le
  · exact not_mem_pointSpectrum_shakhovModeOp_of_re_eq_neg_inv_tau hk hτ.ne' r heq
  · rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hgt.ne',
      spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos hk hτ r
        (by linarith [mul_lt_mul_of_pos_left hgt hτ])]
    exact spectralFunctionPos_ne_zero_of_re_ge hτ hκ hgt.le

/-- Above $k_{\mathrm{crit}}(\tau, r)$, the spectrum equals
$\{\mathrm{Re}\,\lambda = -1/\tau\}$. -/
theorem shakhovModeOp_spectrum_eq_essential_of_gt_kCrit {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {k : WaveVec} (hk : k ≠ 0) (hkcrit : kCrit τ r < waveNumber k) :
    (shakhovModeOp τ r k).spectrum = {lam : ℂ | lam.re = -(1 / τ)} := by
  ext lam; rw [mem_spectrum_shakhovModeOp_iff hk hτ.ne' r lam, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim id fun ⟨hne, hz⟩ ↦ ?_, Or.inl⟩
  have hpt := (mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hne).mpr hz
  rw [shakhovModeOp_pointSpectrum_eq_empty_of_gt_kCrit hτ r hk hkcrit] at hpt; exact hpt.elim

/-! ### 5. Spectral Real-Part Bounds and Finiteness of Discrete Spectrum -/

/-- Sharp strip bounds $\min(-1/\tau, (r-1)/\tau) \le \mathrm{Re}\,\lambda \le
\max(0, (r-1)/\tau)$ for $\lambda \in \sigma(\hat{\mathcal{L}}_{\mathbf{k}})$. -/
theorem re_mem_spectrum_shakhovModeOp_bounds {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (k : WaveVec)
    {lam : ℂ} (hlam : lam ∈ (shakhovModeOp τ r k).spectrum) :
    min (-(1 / τ)) ((r - 1) / τ) ≤ lam.re ∧ lam.re ≤ max 0 ((r - 1) / τ) := by
  refine ⟨?_, ?_⟩
  · by_cases hk : k = 0
    · subst hk; rw [shakhovModeOp_zero_spectrum hτ.ne' r] at hlam
      rcases hlam with rfl | rfl | rfl
      · simp [show (-1 / τ : ℝ) = -(1 / τ) by ring]
      · simp only [Complex.div_ofReal_re, Complex.neg_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, show -(1 - r) / τ = (r - 1) / τ by ring]; exact min_le_right _ _
      · exact min_le_of_left_le (neg_nonpos.mpr (by positivity))
    · by_cases hre : lam.re = -(1 / τ)
      · rw [hre]; exact min_le_left _ _
      · obtain ⟨f, hf0, hfeq⟩ := (LinearPMap.mem_pointSpectrum_iff _).mp
          ((mem_spectrum_shakhovModeOp_iff_pointSpectrum hτ.ne' r k hre).mp hlam)
        have hre_in : (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re =
            lam.re * ‖(f : VelHilbert)‖ ^ 2 := by
          rw [hfeq, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re]
          simp [← Complex.ofReal_pow]
        have hfn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf0)
        rcases le_or_gt 0 r with hr | hr
        · have hlow := re_inner_shakhovModeOp_ge_neg_inv_tau hτ hr k f
          rw [hre_in] at hlow; exact (min_le_left _ _).trans (le_of_mul_le_mul_right hlow hfn)
        · have hlow := re_inner_shakhovModeOp_ge_sub_one_div_tau hτ hr k f
          rw [hre_in] at hlow; exact (min_le_right _ _).trans (le_of_mul_le_mul_right hlow hfn)
  · by_contra hgt; push Not at hgt
    exact ((shakhovModeOp τ r k).mem_spectrum_iff lam).mp hlam
      (mem_resolventSet_and_norm_le_shakhovModeOp_of_re_gt hτ r k hgt).1

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, point spectrum equals discrete spectrum. -/
theorem pointSpectrum_shakhovModeOp_eq_spectrum_sdiff_essential {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) : (shakhovModeOp τ r k).pointSpectrum =
      (shakhovModeOp τ r k).spectrum \ (shakhovModeOp τ r k).essentialSpectrum := by
  rw [shakhovModeOp_essentialSpectrum hk hτ r]; ext lam
  exact ⟨fun hpt ↦ ⟨LinearPMap.pointSpectrum_subset_spectrum _ hpt, fun hre ↦
      not_mem_pointSpectrum_shakhovModeOp_of_re_eq_neg_inv_tau hk hτ r hre hpt⟩,
    fun ⟨hspec, hne⟩ ↦ (mem_spectrum_shakhovModeOp_iff_pointSpectrum hτ r k hne).mp hspec⟩

private lemma le_norm_spectralZeta {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) :
    |lam.im| / waveNumber k ≤ ‖spectralZeta k τ lam‖ := by
  have hkpos := (waveNumber_pos_iff k).mpr hk
  rw [spectralZeta_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos hτ hkpos),
    show |lam.im| / waveNumber k = τ * |lam.im| / (τ * waveNumber k) by field_simp [hτ.ne']]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [abs_mul, abs_of_pos hτ] using Complex.abs_im_le_norm ((τ : ℂ) * lam + 1)

/-- Finiteness of discrete spectrum for every $\mathbf{k}, \tau > 0, r$. -/
theorem finite_discreteSpectrum_shakhovModeOp {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (k : WaveVec) :
    ((shakhovModeOp τ r k).spectrum \ (shakhovModeOp τ r k).essentialSpectrum).Finite := by
  by_cases hk : k = 0
  · subst hk; exact (by rw [shakhovModeOp_zero_spectrum hτ.ne' r]; exact ((Set.finite_singleton
      _).insert _).insert _ : ((shakhovModeOp τ r 0).spectrum).Finite).sdiff
  · rw [shakhovModeOp_essentialSpectrum hk hτ.ne' r]
    set κ : ℂ := ((τ * waveNumber k : ℝ) : ℂ); have hkpos := (waveNumber_pos_iff k).mpr hk
    have hκ := Complex.ofReal_ne_zero.mpr (mul_pos hτ hkpos).ne'
    obtain ⟨C1, _, hSpos⟩ := exists_bound_sigmaShearPos_sub_one_of_norm_ge_one hκ (r : ℂ)
    obtain ⟨C2, _, hSneg⟩ := exists_bound_sigmaShearNeg_sub_one_of_norm_ge_one hκ (r : ℂ)
    obtain ⟨C3, _, hDpos⟩ := exists_bound_sigmaDiffAcPos_sub_one_of_norm_ge_one hκ (r : ℂ)
    obtain ⟨C4, _, hDneg⟩ := exists_bound_sigmaDiffAcNeg_sub_one_of_norm_ge_one hκ (r : ℂ)
    set Cmax := max (max C1 C2) (max C3 C4); set Z₀ := max 1 (4 * Cmax + 1)
    set A := waveNumber k * Z₀
    have hA_nn : 0 ≤ A := mul_nonneg hkpos.le (by linarith [le_max_left 1 (4 * Cmax + 1)])
    set m := min (-(1 / τ)) ((r - 1) / τ); set M := max 0 ((r - 1) / τ)
    set K := Complex.Rectangle ((m : ℂ) - Complex.I * (A : ℂ)) ((M : ℂ) + Complex.I * (A : ℂ))
    have hlarge : ∀ lam : ℂ, A < |lam.im| →
        ((-(1 / τ) ≤ lam.re → spectralFunctionPos k τ r lam ≠ 0) ∧
         (lam.re ≤ -(1 / τ) → spectralFunctionNeg k τ r lam ≠ 0)) := fun lam him ↦ by
      set ζ := spectralZeta k τ lam
      have hZ_lt : Z₀ < ‖ζ‖ := ((by dsimp only [A]; field_simp [hkpos.ne'] : Z₀ =
        A / waveNumber k).trans_lt (div_lt_div_of_pos_right him hkpos)).trans_le
        (le_norm_spectralZeta hk hτ lam)
      have hζ1 : 1 ≤ ‖ζ‖ := (le_max_left 1 _).trans hZ_lt.le
      have hne_sq : ∀ {a b : ℂ} {ca cb : ℝ}, ca ≤ Cmax → cb ≤ Cmax → ‖a - 1‖ ≤ ca / ‖ζ‖ →
          ‖b - 1‖ ≤ cb / ‖ζ‖ → a ^ 2 * b ≠ 0 := fun hca hcb ha hb h0 ↦ by
        have hlt : ∀ {c : ℝ}, c ≤ Cmax → c / ‖ζ‖ < 1 / 4 := fun hc ↦
          (div_lt_iff₀ (by linarith)).mpr (by linarith [le_max_right 1 (4 * Cmax + 1)])
        have h1 := norm_sq_mul_sub_one_lt_one (ha.trans_lt (hlt hca)) (hb.trans_lt (hlt hcb))
        simp [h0] at h1
      refine ⟨fun hre ↦ ?_, fun hre ↦ ?_⟩
      · have hζim := im_spectralZeta_nonneg_of_re_ge hτ (mul_pos hτ hkpos) hre
        rw [spectralFunctionPos_def, sigmaShearLamPos_def, sigmaDiffAcLamPos_def]
        exact hne_sq ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_right _ _)) (hSpos ζ hζim hζ1) (hDpos ζ hζim hζ1)
      · have hζim := im_spectralZeta_nonpos_of_re_le hτ (mul_pos hτ hkpos) hre
        rw [spectralFunctionNeg_def, sigmaShearLamNeg_def, sigmaDiffAcLamNeg_def]
        exact hne_sq ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _)) (hSneg ζ hζim hζ1) (hDneg ζ hζim hζ1)
    have hfin_box : ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f Set.univ → ∀ p : ℂ, f p ≠ 0 →
        {lam ∈ K | f lam = 0}.Finite := fun hf p hp ↦ hf.finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (Set.mem_univ p) hp (isCompact_uIcc.reProdIm isCompact_uIcc)
      (Set.subset_univ _)
    have hfin_pos := hfin_box (analyticOnNhd_spectralFunctionPos k τ r)
      (((-(1 / τ) + 1 : ℝ) : ℂ) + Complex.I * ((A + 1 : ℝ) : ℂ))
      ((hlarge _ (by simp [abs_of_pos (by linarith : 0 < A + 1)])).1 (by simp))
    have hfin_neg := hfin_box (analyticOnNhd_spectralFunctionNeg k τ r)
      (((-(1 / τ) - 1 : ℝ) : ℂ) + Complex.I * ((A + 1 : ℝ) : ℂ))
      ((hlarge _ (by simp [abs_of_pos (by linarith : 0 < A + 1)])).2 (by simp))
    refine (hfin_pos.union hfin_neg).subset fun lam ⟨hspec, hne⟩ ↦ ?_
    have hzero := (mem_spectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hne).mp hspec
    have hinv : τ * -(1 / τ) = -1 := by field_simp [hτ.ne']
    have hmM : m ≤ M := (min_le_right _ _).trans (le_max_right _ _)
    have hmemK_of : |lam.im| ≤ A → lam ∈ K := fun him ↦ by
      have hre_bd := re_mem_spectrum_shakhovModeOp_bounds hτ r k hspec
      refine ⟨?_, ?_⟩
      · change lam.re ∈ Set.uIcc (((m : ℂ) - Complex.I * (A : ℂ)).re)
          (((M : ℂ) + Complex.I * (A : ℂ)).re)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        rw [Set.uIcc_of_le hmM]
        exact hre_bd
      · change lam.im ∈ Set.uIcc (((m : ℂ) - Complex.I * (A : ℂ)).im)
          (((M : ℂ) + Complex.I * (A : ℂ)).im)
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_sub,
          zero_add]
        rw [Set.uIcc_of_le (by linarith : -A ≤ A)]
        exact abs_le.mp him
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsf : spectralFunctionNeg k τ r lam = 0 := by
        rwa [spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_neg hk hτ r
          (by linarith [mul_lt_mul_of_pos_left hlt hτ])] at hzero
      exact Or.inr ⟨hmemK_of (not_lt.mp fun hgtA ↦ (hlarge lam hgtA).2 hlt.le hsf), hsf⟩
    · have hsf : spectralFunctionPos k τ r lam = 0 := by
        rwa [spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos hk hτ r
          (by linarith [mul_lt_mul_of_pos_left hgt hτ])] at hzero
      exact Or.inl ⟨hmemK_of (not_lt.mp fun hgtA ↦ (hlarge lam hgtA).1 hgt.le hsf), hsf⟩

/-- Finiteness of point spectrum of `shakhovModeOp τ r k` for every $\mathbf{k}, \tau > 0, r$. -/
theorem finite_pointSpectrum_shakhovModeOp {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (k : WaveVec) :
    ((shakhovModeOp τ r k).pointSpectrum).Finite := by
  by_cases hk : k = 0
  · subst hk; exact (by rw [shakhovModeOp_zero_spectrum hτ.ne' r]; exact ((Set.finite_singleton
      _).insert _).insert _ : ((shakhovModeOp τ r 0).spectrum).Finite).subset
      (LinearPMap.pointSpectrum_subset_spectrum _)
  · rw [pointSpectrum_shakhovModeOp_eq_spectrum_sdiff_essential hk hτ.ne' r]
    exact finite_discreteSpectrum_shakhovModeOp hτ r k

end Papers.arxiv_2305_06612

end
