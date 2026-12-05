module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.Defs
public import Papers.arxiv_2302_00408.ShrinkingDefs
public import Papers.arxiv_2302_00408.ShrinkingExamples

import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RobinElementaryBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quasi-Progression Covering Lower Bound for Shrinking Polynomials

Formalization of Section 3 of Norbert Hegyvári, *Covering shrinking polynomials by quasi
progressions* (`arXiv:2302.00408`, `main.tex`), establishing the
single-block large-sieve bound, the bounded step-pair quasi-progression sieve bound, the general
lower bound on `quasiProgPolyCoverCost`, the exact monic constant, and concrete
instantiations for $X^n$ ($n \ge 2$) and $X^3 + X$.

## Main declarations

- `card_arithProg_inter_natValueSetUpTo_le`: large-sieve upper bound
  $|Z \cap f_N| \le \frac{27}{10(1 - \mu)\eta}\sqrt{|Z|}\log |Z|$ on a single arithmetic
  progression block $Z \subseteq \{1, \dots, N\}$ of step $1 \le D \le N$ and length
  $|Z| \ge \frac{20}{\eta^2}\log^2 N$.
- `card_boundedQuasiProg_inter_natValueSetUpTo_le`: sieve upper bound
  $|X \cap f_N| \le \frac{48}{10(1 - \mu)\eta}\sqrt{|X|}\log^{A/2 + 1} N$ on any
  `CP-{D, (D + 1)_{\log^A N}}` quasi-progression $X \subseteq \{1, \dots, N\}$ with
  $1 \le D \le N$ and $|X| > \frac{99(1 - \mu)^2}{\eta^2}\log^{A + 2} N$.
- `quasiProgPolyCoverCost_lower_asymptotic`: general asymptotic lower bound
  $$H_{A, d}(f_N) \ge (1 - \varepsilon)\frac{(1 - \mu)^2\eta^2}{200\,\mathrm{lc}(f)^{2/d}}
    \frac{N^{2/d}}{\log^{A + 2} N}$$
  for $(\eta, \mu)$-shrinking polynomials $f \in \mathbb{Z}[X]$ with $0 < \mu < 1$,
  $0 < \mathrm{lc}(f)$, and $d = \deg f \ge 2$.
- `quasiProgPolyCoverCost_lower_asymptotic_monic`: monic specialization with exact
  constant $\frac{(1 - \mu)^2\eta^2}{200}$.
- `quasiProgPolyCoverCost_X_pow_lower`,
  `quasiProgPolyCoverCost_X_cubed_add_X_lower`: concrete asymptotic lower bounds for
  $X^n$ ($n \ge 2$) and $X^3 + X$.

## Source correspondence

- `main.tex` Section 3 (lines 256–279):
  `card_arithProg_inter_natValueSetUpTo_le`.
- `main.tex` Section 3 (lines 280–292):
  `card_boundedQuasiProg_inter_natValueSetUpTo_le`.
- `main.tex` Section 3 (lines 241–246, 294–313):
  `quasiProgPolyCoverCost_lower_asymptotic`,
  `quasiProgPolyCoverCost_lower_asymptotic_monic`,
  `quasiProgPolyCoverCost_X_pow_lower`,
  `quasiProgPolyCoverCost_X_cubed_add_X_lower`.

## Formalization Notes

- In `main.tex` lines 241–246 and 294–312, the main covering lower
  bound assumes $d = \deg f \ge 2$, $0 < \mu < 1$, $A \ge 0$, and $0 < \mathrm{lc}(f)$ (needed so
  $f(\mathbb{N})$ is eventually positive and $|f_N| \sim (N/\mathrm{lc}(f))^{1/d}$), and omits the
  leading-coefficient factor $\mathrm{lc}(f)^{-2/d}$ from $C'$; the stated constant
  $C' = \frac{(1 - \mu)^2\eta^2}{200}$ holds verbatim for monic polynomials
  (`quasiProgPolyCoverCost_lower_asymptotic_monic`), while the general positive leading
  coefficient case carries $\mathrm{lc}(f)^{-2/d}$
  (`quasiProgPolyCoverCost_lower_asymptotic`).
- In `main.tex` lines 273–278 and 286–310, the proof writes $2\cdot 400$ and then $200$ across the
  long/short cover split and uses $\log^{A+2}(2N)$ at line 296 (a typographical slip for
  $\log^{A+2} N$). Using the sharper single-block bound $\frac{27}{10(1-\mu)\eta}$ and
  splitting at $\frac{99(1-\mu)^2}{\eta^2}\log^{A+2} N$ gives $2 \cdot 99 < 200$ and
  $2 \cdot 4.8^2 = 46.08 < 200$, yielding the constant $\frac{(1-\mu)^2\eta^2}{200}$ rigorously.
- In `main.tex` line 238, the parameter $A$ is introduced with $A > 0$; the proof and lower bound
  remain valid for all $A \ge 0$ (handled separately at $A = 0$ where the number of blocks per
  quasi-progression is at most $2$).
- In `main.tex` line 251, $Z_{i_j}$ is described as having difference $D$ or $D + 1$; in fact,
  because $I$ indexes all $(D+1)$-gaps, every maximal constant-step block $Z_j$ has constant
  difference $D$ (`IsBoundedStepPairQuasiProg.exists_arithProg_partition`).
-/

@[expose] public section

namespace Papers.arxiv_2302_00408

open Polynomial

/-! ### Logarithmic, Prime-Factor, and Single-Block Sieve Helpers -/

private lemma monotoneOn_div_log :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x) (Set.Ici (Real.exp 1)) := by
  have hderiv : ∀ x ∈ Set.Ici (Real.exp 1),
      HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x := fun x hx ↦ by
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlog_ge : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    exact (hasDerivAt_id x).div (Real.hasDerivAt_log hx_pos.ne')
      (zero_lt_one.trans_le hlog_ge).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hmem : Real.exp 1 ≤ x := interior_subset hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hmem
  have hlog_ge : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hmem
  rw [(hderiv x hmem).deriv, mul_inv_cancel₀ hx_pos.ne']
  exact div_nonneg (by linarith) (sq_nonneg _)

private lemma logN_div_loglogN_bounds {N : ℕ} (hlogN : Real.exp 50 ≤ Real.log (N : ℝ)) :
    (25 : ℝ) < Real.log (N : ℝ) ∧ (50 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (1000 : ℝ) < Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
  have hexp50 : (25 : ℝ) < Real.exp 50 := by
    have h50 : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2 : ℝ) ^ 50 < Real.exp 1 ^ 50 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    linarith [show (25 : ℝ) ≤ (2 : ℝ) ^ 50 by norm_num]
  have h25 : (25 : ℝ) < Real.log (N : ℝ) := by linarith
  have h50 : (50 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlogN
  have hsqrt_ll : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ)))
    have h2 := Real.log_sqrt (by linarith : 0 ≤ Real.log (N : ℝ))
    linarith
  have hexp25 : (4000000 : ℝ) < Real.sqrt (Real.log (N : ℝ)) := by
    have h25' : Real.exp 50 = (Real.exp 25) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp1 : (2 : ℝ) ^ 25 < Real.exp 25 := by
      rw [show Real.exp 25 = Real.exp 1 ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    have hsqrt_exp : Real.exp 25 ≤ Real.sqrt (Real.log (N : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith [show (4000000 : ℝ) < (2 : ℝ) ^ 25 by norm_num]
  have hgt : (1000 : ℝ) < Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    rw [lt_div_iff₀ (by linarith)]
    have hhalf : (2000 : ℝ) < Real.sqrt (Real.log (N : ℝ)) / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hhalf
      (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ)))
    rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt (by linarith)] at hmul
    linarith
  exact ⟨h25, h50, hgt, hsqrt_ll⟩

private lemma omega_le_robin_N {N D : ℕ} (hD1 : 1 ≤ D) (hDN : D ≤ N)
    (hlogN : Real.exp 50 ≤ Real.log (N : ℝ)) :
    (D.primeFactors.card : ℝ) ≤
      (138402 / 100000 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨_, _, hgt1000, _⟩ := logN_div_loglogN_bounds hlogN
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  by_cases hD16 : 16 ≤ D
  · have hrob := Nat.robinPrimeFactorUpperBound_iff.mp
      Nat.robinPrimeFactorUpperBound_elementary D (by omega)
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogD_ge : Real.exp 1 ≤ Real.log (D : ℝ) := by
      have h16 : (4 : ℝ) * Real.log 2 ≤ Real.log (D : ℝ) := by
        calc
          (4 : ℝ) * Real.log 2 = Real.log ((16 : ℕ) : ℝ) := by
            rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          _ ≤ Real.log (D : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hD16)
      linarith [Real.exp_one_lt_d9]
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hDN)
    have hmono := monotoneOn_div_log hlogD_ge (hlogD_ge.trans hlogD_le) hlogD_le
    calc
      (ArithmeticFunction.cardDistinctFactors D : ℝ)
        ≤ (138402 / 100000 : ℝ) * (Real.log (D : ℝ) / Real.log (Real.log (D : ℝ))) := by
          rw [← mul_div_assoc]; exact hrob
      _ ≤ (138402 / 100000 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = (138402 / 100000 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
  · have hcard_le_D : ArithmeticFunction.cardDistinctFactors D ≤ D := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
      have hsub_D : D.primeFactors ⊆ Finset.Icc 1 D := fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd hD1 (Nat.dvd_of_mem_primeFactors hp)⟩
      exact (Finset.card_le_card hsub_D).trans_eq (by simp)
    have hDR : (ArithmeticFunction.cardDistinctFactors D : ℝ) ≤ 15 :=
      by exact_mod_cast hcard_le_D.trans (by omega)
    have h15 : (15 : ℝ) ≤ (138402 / 100000 : ℝ) *
        (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by nlinarith
    linarith [show (138402 / 100000 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) =
      (138402 / 100000 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) by ring]

private lemma card_inter_natValueSetUpTo_eq_card_U {N D a : ℕ} (hD1 : 1 ≤ D)
    {Z : Finset ℕ} (hZeq : Z.image (Nat.cast : ℕ → ℤ) = arithProg D ((a : ℤ) - D) Z.card)
    (f : ℤ[X]) :
    (Z ∩ natValueSetUpTo f N).card =
      ((Finset.Icc 1 Z.card).filter (fun j ↦ a + (j - 1) * D ∈ natValueSetUpTo f N)).card := by
  symm
  refine Finset.card_bij (fun j _ ↦ a + (j - 1) * D) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj_mem : ((D : ℤ) * (j : ℤ) + ((a : ℤ) - D)) ∈ arithProg D ((a : ℤ) - D) Z.card :=
      mem_arithProg.mpr ⟨(j : ℤ), by exact_mod_cast hj.1.1, by exact_mod_cast hj.1.2, rfl⟩
    rw [← hZeq, Finset.mem_image] at hj_mem
    obtain ⟨z, hzZ, hz_eq⟩ := hj_mem
    have hz_nat : a + (j - 1) * D = z := by
      have hj1 : 1 ≤ j := hj.1.1; zify [hj1]; linear_combination -hz_eq
    exact Finset.mem_inter.mpr ⟨hz_nat ▸ hzZ, hj.2⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    have hsub : j₁ - 1 = j₂ - 1 := Nat.eq_of_mul_eq_mul_right hD1 (Nat.add_left_cancel heq)
    omega
  · intro z hz
    obtain ⟨hzZ, hzf⟩ := Finset.mem_inter.mp hz
    have hz_img : (z : ℤ) ∈ Z.image (Nat.cast : ℕ → ℤ) := Finset.mem_image_of_mem Nat.cast hzZ
    rw [hZeq, mem_arithProg] at hz_img
    obtain ⟨j_int, hj1, hj2, hjeq⟩ := hz_img
    let j := j_int.toNat
    have hj_cast : (j : ℤ) = j_int := Int.toNat_of_nonneg (by omega)
    have hz_eq : a + (j - 1) * D = z := by
      have hj_pos : 1 ≤ j := by omega
      rw [← hj_cast] at hjeq; zify [hj_pos]; linear_combination hjeq
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz_eq ▸ hzf⟩,
      hz_eq⟩

private lemma card_zero_residueCountNat_ge_modPoly
    {N D a k p : ℕ} {μ : ℝ} (hp : p.Prime) (hpD : ¬ p ∣ D) (f : ℤ[X])
    (hcard_lt : ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ))
    (U : Finset ℕ) (hU : U ⊆ (Finset.Icc 1 k).filter
      (fun j ↦ a + (j - 1) * D ∈ natValueSetUpTo f N)) :
    (1 - μ) * (p : ℝ) <
      (((Finset.range p).filter (fun h : ℕ ↦ LargeSieve.residueCountNat U p h = 0)).card : ℝ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hD0 : (D : ZMod p) ≠ 0 := fun h0 ↦ hpD ((ZMod.natCast_eq_zero_iff D p).mp h0)
  let V : Finset (ZMod p) := modPrimeValueSet f p
  let phi : ZMod p → ZMod p := fun z ↦ (a : ZMod p) + (z - 1) * (D : ZMod p)
  let Good : Finset (ZMod p) := Finset.univ.filter (fun z : ZMod p ↦ phi z ∉ V)
  have hphi_inj : Function.Injective phi := fun z₁ z₂ h ↦
    sub_left_inj.mp (mul_right_cancel₀ hD0 (add_left_cancel h))
  have hmap_sub : Finset.univ \ V ⊆ Good.image phi := fun w hw ↦ by
    let z : ZMod p := (w - (a : ZMod p)) * (D : ZMod p)⁻¹ + 1
    have hphi_z : phi z = w := by
      dsimp [phi, z]; rw [add_sub_cancel_right, mul_assoc, inv_mul_cancel₀ hD0, mul_one,
        add_sub_cancel]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, by rw [hphi_z]; exact (Finset.mem_sdiff.mp hw).2⟩, hphi_z⟩
  have hGood_ge : p - V.card ≤ Good.card := by
    have hdiff_card : (Finset.univ \ V).card = p - V.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    rw [← hdiff_card, ← Finset.card_image_of_injective Good hphi_inj]
    exact Finset.card_le_card hmap_sub
  have hGood_lt : (1 - μ) * (p : ℝ) < (Good.card : ℝ) := by
    have hsub_real : ((p - V.card : ℕ) : ℝ) = (p : ℝ) - (V.card : ℝ) :=
      Nat.cast_sub (card_modPrimeValueSet_le f p)
    have hcast_le : ((p - V.card : ℕ) : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hGood_ge
    linarith
  have hZp_ge : Good.card ≤
      ((Finset.range p).filter (fun h : ℕ ↦ LargeSieve.residueCountNat U p h = 0)).card := by
    refine Finset.card_le_card_of_injOn (fun z : ZMod p ↦ z.val)
      (fun z hz ↦ ?_) (fun _ _ _ _ heq ↦ ZMod.val_injective p heq)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_⟩
    rw [LargeSieve.residueCountNat_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hmod
    have hj_filt := Finset.mem_filter.mp (hU hj)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_filt.1).1
    obtain ⟨_, _, x, hx⟩ := mem_natValueSetUpTo.mp hj_filt.2
    have hcast_eval : ((a + (j - 1) * D : ℕ) : ZMod p) =
        f.eval₂ (Int.castRingHom (ZMod p)) (x : ZMod p) := by
      have hx_zmod := congrArg (Int.castRingHom (ZMod p)) hx
      change (Int.castRingHom (ZMod p)) (f.eval₂ (RingHom.id ℤ) (x : ℤ)) =
        (Int.castRingHom (ZMod p)) ((a + (j - 1) * D : ℕ) : ℤ) at hx_zmod
      rw [Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (x : ℤ)] at hx_zmod
      simpa using hx_zmod.symm
    have hcast_phi : ((a + (j - 1) * D : ℕ) : ZMod p) = phi z := by
      have hj_sub : ((j - 1 : ℕ) : ZMod p) = (j : ZMod p) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      have hjz : (j : ZMod p) = z := by rw [hmod, ZMod.natCast_zmod_val]
      dsimp [phi]; rw [Nat.cast_add, Nat.cast_mul, hj_sub, hjz]
    exact (Finset.mem_filter.mp hz).2 (by
      rw [← hcast_phi, hcast_eval]
      exact mem_modPrimeValueSet.mpr ⟨hp.pos, (x : ZMod p), rfl⟩)
  exact hGood_lt.trans_le (by exact_mod_cast hZp_ge)

private lemma large_sieve_prime_term_ge_modPoly
    {N D a k p : ℕ} {μ : ℝ} (hp : p.Prime) (hpD : ¬ p ∣ D) (hμ₁ : μ < 1) (f : ℤ[X])
    (hcard_lt : ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ))
    (U : Finset ℕ) (hU : U ⊆ (Finset.Icc 1 k).filter
      (fun j ↦ a + (j - 1) * D ∈ natValueSetUpTo f N)) :
    (1 - μ) * (U.card : ℝ) ^ 2 ≤
      (p : ℝ) * ∑ h ∈ Finset.range p,
        ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 := by
  let Zp := (Finset.range p).filter (fun h : ℕ ↦ LargeSieve.residueCountNat U p h = 0)
  have hZp_gt := card_zero_residueCountNat_ge_modPoly hp hpD f hcard_lt U hU
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsum_Zp : ∑ h ∈ Zp, ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 =
      (Zp.card : ℝ) * ((U.card : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
    have hterm : ∀ h ∈ Zp, ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 =
        (U.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := fun h hh ↦ by
      rw [(Finset.mem_filter.mp hh).2, Nat.cast_zero, zero_sub, neg_sq, div_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hsum_ge : (Zp.card : ℝ) * ((U.card : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤
      ∑ h ∈ Finset.range p, ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 :=
    hsum_Zp ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ sq_nonneg _
  have h1mμ_nn : 0 ≤ 1 - μ := sub_nonneg.mpr hμ₁.le
  calc
    (1 - μ) * (U.card : ℝ) ^ 2
      = (p : ℝ) * (((1 - μ) * (p : ℝ)) * ((U.card : ℝ) ^ 2 / (p : ℝ) ^ 2)) := by
          field_simp [hp_pos.ne']
    _ ≤ (p : ℝ) * ((Zp.card : ℝ) * ((U.card : ℝ) ^ 2 / (p : ℝ) ^ 2)) := by gcongr
    _ ≤ (p : ℝ) * ∑ h ∈ Finset.range p,
          ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_ge hp_pos.le

private lemma primeCounting_floor_ge {W : ℝ} (hW : 1000 ≤ W) :
    (692 / 1000 : ℝ) * (W / Real.log W) ≤ (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
  have hfl_ge : 1000 ≤ ⌊W⌋₊ := Nat.le_floor (by exact_mod_cast hW)
  have hfl_gt : (999 / 1000 : ℝ) * W ≤ (⌊W⌋₊ : ℝ) := by
    linarith [Nat.sub_one_lt_floor W]
  have hfl_pos : (0 : ℝ) < (⌊W⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊W⌋₊)
  have hlog_fl_pos : 0 < Real.log (⌊W⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊W⌋₊))
  have hlog_fl_le : Real.log (⌊W⌋₊ : ℝ) ≤ Real.log W :=
    Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
  have hlogW_pos : 0 < Real.log W := hlog_fl_pos.trans_le hlog_fl_le
  have hcoef : (692 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) * Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    (692 / 1000 : ℝ) * (W / Real.log W)
      ≤ ((999 / 1000 : ℝ) * Real.log 2) * (W / Real.log W) := by gcongr
    _ = ((999 / 1000 : ℝ) * W) * Real.log 2 / Real.log W := by ring
    _ ≤ (⌊W⌋₊ : ℝ) * Real.log 2 / Real.log (⌊W⌋₊ : ℝ) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hfl_gt (Real.log_nonneg (by norm_num)))
          hlog_fl_pos hlog_fl_le
    _ ≤ (Nat.primeCounting ⌊W⌋₊ : ℝ) := Chebyshev.pi_ge_of_four_le (by omega)

private lemma card_good_primes_ge_modPoly
    {η : ℝ} {P : Set ℕ} (hP : IsEtaDensePrimeSet η P) (p₀ : ℕ)
    {x₀ : ℕ} (hx₀ : ∀ x : ℕ, x₀ ≤ x → η * (Nat.primeCounting x : ℝ) <
      ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ))
    {N D : ℕ} {Z : Finset ℕ} (hD1 : 1 ≤ D) (hDN : D ≤ N)
    (hlogN : Real.exp 50 ≤ Real.log (N : ℝ))
    (hCη_log : (4472 / (1000 * η)) ^ 100 ≤ Real.log (N : ℝ))
    (hx₀_log : ((x₀ : ℝ) + 1001) / 4 ≤ Real.log (N : ℝ))
    (hp₀_log : (200 * (p₀ : ℝ)) ^ 2 ≤ Real.log (N : ℝ))
    (hZcard : (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 ≤ (Z.card : ℝ)) :
    let W := Real.sqrt (Z.card : ℝ)
    let Pgood := @Finset.filter ℕ (fun p ↦ p ∈ P ∧ p₀ ≤ p ∧ ¬ p ∣ D) (Classical.decPred _)
      ((Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime)
    (747 / 1000 : ℝ) * η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)) ≤ (Pgood.card : ℝ) := by
  classical
  intro W Pgood
  have hη₀ : 0 < η := hP.pos
  have hη₁ : η < 1 := hP.lt_one
  obtain ⟨h25, _, _, hsqrt_ll⟩ := logN_div_loglogN_bounds hlogN
  let Cη : ℝ := 4472 / (1000 * η)
  have hCη_gt4 : (4 : ℝ) < Cη := by dsimp [Cη]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  let W₀ : ℝ := Cη * Real.log (N : ℝ)
  have hW₀_le_W : W₀ ≤ W := Real.le_sqrt_of_sq_le <| by
    have hW₀_eq : W₀ ^ 2 = ((4472 / 1000 : ℝ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ 2 := by
      dsimp [W₀, Cη]; ring
    rw [hW₀_eq]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)) (sq_nonneg _)).trans hZcard
  have hW_gt : (x₀ : ℝ) + 1001 < W := by
    have h4W : 4 * Real.log (N : ℝ) < W₀ := by
      dsimp [W₀]; exact mul_lt_mul_of_pos_right hCη_gt4 (by linarith)
    linarith
  have hW1000 : 1000 ≤ W := by linarith [show (0 : ℝ) ≤ x₀ from Nat.cast_nonneg x₀]
  have hZ2 : 2 ≤ Z.card := by
    have h1000_sq : (1000 : ℝ) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by norm_num) hW1000 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1000_sq
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (Z.card : ℝ))
  have hlogZ_pos : 0 < Real.log (Z.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Z.card))
  have hP_card_gt : η * (692 / 1000 : ℝ) * (W / Real.log W) <
      ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 ⌊W⌋₊)).card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (primeCounting_floor_ge hW1000) hη₀.le
    linarith [hx₀ ⌊W⌋₊ (Nat.le_floor (by linarith))]
  have hP_sub : (@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 ⌊W⌋₊)).card ≤
      Pgood.card + p₀ + D.primeFactors.card := by
    have hsub : @Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 ⌊W⌋₊) ⊆
        Pgood ∪ (Finset.range p₀ ∪ D.primeFactors) := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      have hp_pr : p.Prime := hP.2.1 p hp.2
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h1 : p₀ ≤ p
      · by_cases h2 : p ∣ D
        · exact Or.inr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp_pr, h2, by omega⟩))
        · refine Or.inl ?_; dsimp [Pgood]; rw [@Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨hp.1, hp_pr⟩, hp.2, h1, h2⟩
      · exact Or.inr (Or.inl (Finset.mem_range.mpr (by omega)))
    have hcard_u := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa [Finset.card_range, Nat.add_assoc] using
      hcard_u.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hW₀_ge_e : Real.exp 1 ≤ W₀ := by
    have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have : (4 : ℝ) ≤ W₀ := by dsimp [W₀]; nlinarith
    linarith
  have hmono_W : W₀ / Real.log W₀ ≤ W / Real.log W :=
    monotoneOn_div_log hW₀_ge_e (hW₀_ge_e.trans hW₀_le_W) hW₀_le_W
  have hlogW₀_le : Real.log W₀ ≤ (101 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hlog100 := Real.log_le_log (pow_pos (by linarith) 100) hCη_log
    rw [Real.log_pow] at hlog100
    dsimp [W₀]; rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hlogW₀_pos : 0 < Real.log W₀ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hW₀_ge_e; rw [Real.log_exp] at h1; linarith
  have hW_div_ge : (4472 / (1010 * η) : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤
      W / Real.log W := by
    have hdiv1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ W₀) hlogW₀_pos hlogW₀_le
    have heq : W₀ / ((101 / 100 : ℝ) * Real.log (Real.log (N : ℝ))) =
        (4472 / (1010 * η) : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
      dsimp [W₀, Cη]
      field_simp [hη₀.ne', (by linarith : Real.log (Real.log (N : ℝ)) ≠ 0)]
      norm_num
    exact (heq ▸ hdiv1).trans hmono_W
  have hp₀_le : (p₀ : ℝ) ≤ (1 / 100 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    have hmul : 200 * (p₀ : ℝ) * Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := calc
      200 * (p₀ : ℝ) * Real.log (Real.log (N : ℝ))
        ≤ Real.sqrt (Real.log (N : ℝ)) * (2 * Real.sqrt (Real.log (N : ℝ))) :=
          mul_le_mul (Real.le_sqrt_of_sq_le hp₀_log) hsqrt_ll (by linarith) (Real.sqrt_nonneg _)
      _ = 2 * Real.log (N : ℝ) := by
          rw [show Real.sqrt (Real.log (N : ℝ)) * (2 * Real.sqrt (Real.log (N : ℝ))) =
            2 * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) by ring,
            Real.mul_self_sqrt (by linarith)]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
    linarith
  have homega := omega_le_robin_N hD1 hDN hlogN
  have hsub_frac : (p₀ : ℝ) + (D.primeFactors.card : ℝ) ≤
      (46 / 100 : ℝ) * (η * (692 / 1000 : ℝ) * (W / Real.log W)) := by
    have hcomb1 : (p₀ : ℝ) + (D.primeFactors.card : ℝ) ≤
        (139402 / 100000 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
      linarith [show (138402 / 100000 : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) =
        (138402 / 100000 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) by ring]
    have hmul : (692 / 1000 : ℝ) * (4472 / 1010 : ℝ) *
        (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤
        η * (692 / 1000 : ℝ) * (W / Real.log W) := by
      have h1 := mul_le_mul_of_nonneg_left hW_div_ge (by positivity : 0 ≤ η * (692 / 1000 : ℝ))
      have h2 : η * (692 / 1000 : ℝ) *
          ((4472 / (1010 * η) : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) =
          (692 / 1000 : ℝ) * (4472 / 1010 : ℝ) *
            (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by field_simp [hη₀.ne']
      linarith
    have hnum : (139402 / 100000 : ℝ) ≤
        (46 / 100 : ℝ) * ((692 / 1000 : ℝ) * (4472 / 1010 : ℝ)) := by norm_num
    have hL_nn : 0 ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by positivity
    nlinarith
  have hP_subR :
      ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 ⌊W⌋₊)).card : ℝ) ≤
        (Pgood.card : ℝ) + (p₀ : ℝ) + (D.primeFactors.card : ℝ) := by exact_mod_cast hP_sub
  have hPgood_ge :
      (54 / 100 : ℝ) * (η * (692 / 1000 : ℝ) * (W / Real.log W)) ≤ (Pgood.card : ℝ) := by
    linarith
  have hW_ratio : W / Real.log W = 2 * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)) := by
    have hlogW_eq : Real.log W = (1 / 2 : ℝ) * Real.log (Z.card : ℝ) := by
      dsimp [W]; rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring
    dsimp [W]; rw [hlogW_eq]; field_simp [hlogZ_pos.ne']
  rw [hW_ratio] at hPgood_ge
  have hnn : 0 ≤ η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (747 / 1000 : ℝ) ≤
    (54 / 100 : ℝ) * (692 / 1000 : ℝ) * 2) hnn,
    show (54 / 100 : ℝ) * (η * (692 / 1000 : ℝ) *
      (2 * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)))) =
      ((54 / 100 : ℝ) * (692 / 1000 : ℝ) * 2) *
        (η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ))) by ring]

/-! ### Single Arithmetic-Progression Block Sieve Bound -/

/-- **Single arithmetic-progression block sieve bound**: given shrinking-factor parameter
$0 < \mu < 1$, an $\eta$-dense prime set $P$, and a threshold $p_0$, for all sufficiently large
$N$ (depending only on $\eta, \mu, P, p_0$), any polynomial $f \in \mathbb{Z}[X]$ with
$|f(\mathbb{F}_p)| < \mu p$ for all $p \in P$ with $p \ge p_0$, and any arithmetic progression
block $Z \subseteq \{1, \dots, N\}$ of step $1 \le D \le N$ and length
$|Z| \ge \frac{20}{\eta^2}\log^2 N$, we have
$$|Z \cap f_N| \le \frac{27}{10(1 - \mu)\eta}\sqrt{|Z|}\log |Z|.$$ -/
theorem card_arithProg_inter_natValueSetUpTo_le
    {η μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) {P : Set ℕ} (hP : IsEtaDensePrimeSet η P)
    (p₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℤ[X]), (∀ p ∈ P, p₀ ≤ p → ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ)) →
      ∀ (D a : ℕ) (Z : Finset ℕ), 1 ≤ D → D ≤ N → Z ⊆ Finset.Icc 1 N →
        Z.image (Nat.cast : ℕ → ℤ) = arithProg D ((a : ℤ) - D) Z.card →
        (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 ≤ (Z.card : ℝ) →
        ((Z ∩ natValueSetUpTo f N).card : ℝ) ≤
          (27 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (Z.card : ℝ) * Real.log (Z.card : ℝ) := by
  classical
  have hη₀ : 0 < η := hP.pos
  have hη₁ : η < 1 := hP.lt_one
  obtain ⟨_, _, x₀, hx₀⟩ := (isEtaDensePrimeSet_def η P).mp hP
  let R₀ : ℝ := max (Real.exp 50)
    (max ((4472 / (1000 * η)) ^ 100) (max (((x₀ : ℝ) + 1001) / 4) ((200 * (p₀ : ℝ)) ^ 2)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R₀)
  refine ⟨N₀, fun N hN f hp₀ D a Z hD1 hDN _ hZeq hZcard ↦ ?_⟩
  have hR₀ : R₀ ≤ Real.log (N : ℝ) := hN₀ N hN
  have hlogN : Real.exp 50 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hR₀
  have hCη_log : (4472 / (1000 * η)) ^ 100 ≤ Real.log (N : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR₀)
  have hx₀_log : ((x₀ : ℝ) + 1001) / 4 ≤ Real.log (N : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR₀))
  have hp₀_log : (200 * (p₀ : ℝ)) ^ 2 ≤ Real.log (N : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR₀))
  let U : Finset ℕ :=
    (Finset.Icc 1 Z.card).filter (fun j ↦ a + (j - 1) * D ∈ natValueSetUpTo f N)
  rw [card_inter_natValueSetUpTo_eq_card_U hD1 hZeq f]
  have hZ2 : 2 ≤ Z.card := by
    obtain ⟨h25, _, _, _⟩ := logN_div_loglogN_bounds hlogN
    have hη_sq_le : η ^ 2 ≤ 1 := by nlinarith
    have h20_le : 20 ≤ 20 / η ^ 2 := (le_div_iff₀ (sq_pos_of_pos hη₀)).mpr (by nlinarith)
    have h1 : (20 : ℝ) * 25 ^ 2 ≤ (Z.card : ℝ) :=
      (mul_le_mul h20_le (by nlinarith) (by positivity) (by positivity)).trans hZcard
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (Z.card : ℝ))
  have hlogZ_pos : 0 < Real.log (Z.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Z.card))
  have hsqrtZ_pos : 0 < Real.sqrt (Z.card : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h1mμ_pos : 0 < 1 - μ := sub_pos.mpr hμ₁
  rcases Nat.eq_zero_or_pos U.card with hU0 | hU_pos
  · rw [hU0, Nat.cast_zero]; positivity
  · let W : ℝ := Real.sqrt (Z.card : ℝ)
    let Pgood : Finset ℕ :=
      @Finset.filter ℕ (fun p ↦ p ∈ P ∧ p₀ ≤ p ∧ ¬ p ∣ D) (Classical.decPred _)
        ((Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime)
    have hPgood_ge := card_good_primes_ge_modPoly hP p₀ hx₀ hD1 hDN hlogN hCη_log hx₀_log hp₀_log
      hZcard
    change (747 / 1000 : ℝ) * η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)) ≤
      (Pgood.card : ℝ) at hPgood_ge
    have hLS := LargeSieve.prime_residue_variance_large_sieve Z.card W U (Finset.filter_subset _ _)
    have hLS_sub : ∑ p ∈ Pgood, (p : ℝ) * ∑ h ∈ Finset.range p,
        ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 ≤
        2 * (Z.card : ℝ) * (U.card : ℝ) := by
      have hPgood_sub : Pgood ⊆ (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime := fun p hp ↦ by
        dsimp [Pgood] at hp; rw [@Finset.mem_filter] at hp; exact hp.1
      have h1 : ∑ p ∈ Pgood, (p : ℝ) * ∑ h ∈ Finset.range p,
            ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 ≤
          ∑ p ∈ (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime, (p : ℝ) * ∑ h ∈ Finset.range p,
            ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hPgood_sub
          fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : ((Z.card : ℝ) + W ^ 2) * (U.card : ℝ) = 2 * (Z.card : ℝ) * (U.card : ℝ) := by
        dsimp [W]; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact h1.trans (hLS.trans_eq h2)
    have hPgood_sum : (Pgood.card : ℝ) * ((1 - μ) * (U.card : ℝ) ^ 2) ≤
        2 * (Z.card : ℝ) * (U.card : ℝ) := calc
      (Pgood.card : ℝ) * ((1 - μ) * (U.card : ℝ) ^ 2)
        = ∑ _p ∈ Pgood, (1 - μ) * (U.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Pgood, (p : ℝ) * ∑ h ∈ Finset.range p,
            ((LargeSieve.residueCountNat U p h : ℝ) - (U.card : ℝ) / p) ^ 2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          dsimp [Pgood] at hp; rw [@Finset.mem_filter] at hp
          exact large_sieve_prime_term_ge_modPoly (Finset.mem_filter.mp hp.1).2 hp.2.2.2 hμ₁ f
            (hp₀ p hp.2.1 hp.2.2.1) U (Finset.Subset.refl U)
      _ ≤ 2 * (Z.card : ℝ) * (U.card : ℝ) := hLS_sub
    have hUR_pos : (0 : ℝ) < U.card := by exact_mod_cast hU_pos
    have hdiv := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hPgood_ge (by positivity)).trans hPgood_sum) hUR_pos.le
    rw [show ((747 / 1000 : ℝ) * η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ))) *
          ((1 - μ) * (U.card : ℝ) ^ 2) / (U.card : ℝ) =
          (U.card : ℝ) * ((747 / 1000 : ℝ) * (1 - μ) * η *
            (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ))) by field_simp [hUR_pos.ne'],
        show 2 * (Z.card : ℝ) * (U.card : ℝ) / (U.card : ℝ) = 2 * (Z.card : ℝ) by
          field_simp [hUR_pos.ne']] at hdiv
    have hden_pos : 0 < (747 / 1000 : ℝ) * (1 - μ) * η *
        (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ)) := by positivity
    have hrew : 2 * (Z.card : ℝ) /
        ((747 / 1000 : ℝ) * (1 - μ) * η * (Real.sqrt (Z.card : ℝ) / Real.log (Z.card : ℝ))) =
        (2000 / 747 : ℝ) / ((1 - μ) * η) * Real.sqrt (Z.card : ℝ) * Real.log (Z.card : ℝ) := by
      have hZ_sq : (Z.card : ℝ) = Real.sqrt (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      set s := Real.sqrt (Z.card : ℝ)
      set l := Real.log (Z.card : ℝ)
      have hs_ne : s ≠ 0 := hsqrtZ_pos.ne'
      have hl_ne : l ≠ 0 := hlogZ_pos.ne'
      change 2 * (Z.card : ℝ) / ((747 / 1000 : ℝ) * (1 - μ) * η * (s / l)) =
        (2000 / 747 : ℝ) / ((1 - μ) * η) * s * l
      rw [hZ_sq]
      field_simp [h1mμ_pos.ne', hη₀.ne', hs_ne, hl_ne]; norm_num
    have hconst : (2000 / 747 : ℝ) / ((1 - μ) * η) ≤ (27 / 10 : ℝ) / ((1 - μ) * η) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (((le_div_iff₀ hden_pos).mpr hdiv).trans_eq hrew).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hsqrtZ_pos.le) hlogZ_pos.le)

/-! ### Bounded Step-Pair Quasi-Progression Sieve Bound -/

private lemma sum_sqrt_card_le_cauchy_schwarz {b : ℕ} {J : Finset (Fin b)}
    {Z : Fin b → Finset ℕ} {X : Finset ℕ}
    (hsum_le : ∑ j ∈ J, ((Z j).card : ℝ) ≤ (X.card : ℝ)) :
    ∑ j ∈ J, Real.sqrt ((Z j).card : ℝ) ≤ Real.sqrt (J.card : ℝ) * Real.sqrt (X.card : ℝ) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ))
    (fun j ↦ Real.sqrt ((Z j).card : ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hCS
  have hsq : (∑ j ∈ J, Real.sqrt ((Z j).card : ℝ)) ^ 2 ≤ (J.card : ℝ) * (X.card : ℝ) :=
    hCS.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul (Nat.cast_nonneg _) _)

private lemma short_inv_bound_of_card_gt {A η μ : ℝ} (hη₀ : 0 < η) (h1mμ_pos : 0 < 1 - μ)
    {N : ℕ} (hlogN_pos : 0 < Real.log (N : ℝ)) {X : Finset ℕ}
    (hXcard : (99 * (1 - μ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) < (X.card : ℝ)) :
    (1 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) ≤
      (1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1) := by
  have hpow2 : (Real.log (N : ℝ) ^ (A / 2 + 1)) ^ 2 = Real.log (N : ℝ) ^ (A + 2) := by
    rw [← Real.rpow_natCast (Real.log (N : ℝ) ^ (A / 2 + 1)) 2, ← Real.rpow_mul hlogN_pos.le]
    congr 1; push_cast; ring
  have hsq_lt : (Real.sqrt 99 * (1 - μ) / η * Real.log (N : ℝ) ^ (A / 2 + 1)) ^ 2 <
      (X.card : ℝ) := by
    calc
      (Real.sqrt 99 * (1 - μ) / η * Real.log (N : ℝ) ^ (A / 2 + 1)) ^ 2
        = (99 * (1 - μ) ^ 2 / η ^ 2) * (Real.log (N : ℝ) ^ (A / 2 + 1)) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      _ = (99 * (1 - μ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) := by rw [hpow2]
      _ < (X.card : ℝ) := hXcard
  have hsqrt_99_gt : (9949 / 1000 : ℝ) < Real.sqrt 99 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h9949 : (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1) <
      Real.sqrt (X.card : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hsqrt_99_gt
      (by positivity : 0 < ((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1))
    linarith [Real.lt_sqrt_of_sq_lt hsq_lt,
      show Real.sqrt 99 * (((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1)) =
        Real.sqrt 99 * (1 - μ) / η * Real.log (N : ℝ) ^ (A / 2 + 1) by ring,
      show (9949 / 1000 : ℝ) * (((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1)) =
        (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1) by ring]
  have hrpow_sq2 : Real.log (N : ℝ) ^ (A / 2 + 1) * Real.log (N : ℝ) ^ (A / 2 + 1) =
      Real.log (N : ℝ) ^ (A + 2) := by rw [← Real.rpow_add hlogN_pos]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right h9949.le (Real.rpow_nonneg hlogN_pos.le (A / 2 + 1))
  have hmul2 : (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A + 2) ≤
      Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) := by
    linarith [show (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A / 2 + 1) *
        Real.log (N : ℝ) ^ (A / 2 + 1) =
      (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A + 2) by
      rw [mul_assoc, mul_assoc, hrpow_sq2]; ring]
  have hmul3 := div_le_div_of_nonneg_right hmul2
    (by positivity : 0 ≤ (9949 / 1000 : ℝ) * (1 - μ) * η)
  have hlhs : (9949 / 1000 : ℝ) * ((1 - μ) / η) * Real.log (N : ℝ) ^ (A + 2) /
      ((9949 / 1000 : ℝ) * (1 - μ) * η) = (1 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) := by
    field_simp [h1mμ_pos.ne', hη₀.ne']
  have hrhs : Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) /
      ((9949 / 1000 : ℝ) * (1 - μ) * η) =
      (1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1) := by field_simp [h1mμ_pos.ne', hη₀.ne']
  rwa [hlhs, hrhs] at hmul3

private lemma card_boundedQuasiProg_inter_zero_exp
    {η μ : ℝ} (hη₀ : 0 < η) (h1mμ_pos : 0 < 1 - μ) {f : ℤ[X]} {N b : ℕ}
    (hlogN_pos : 0 < Real.log (N : ℝ)) {Z : Fin b → Finset ℕ} {X : Finset ℕ}
    (Jshort Jlong : Finset (Fin b)) (hb1 : 1 ≤ b) (hb2_le : b ≤ 2)
    (hJ_split : Jshort.card + Jlong.card = b)
    (hJshort_spec : ∀ j ∈ Jshort, ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
    (hJshort_univ : Jshort.card = b → Jshort = Finset.univ)
    (hsum_Z : ∑ j : Fin b, ((Z j).card : ℝ) = (X.card : ℝ))
    (hXcard : (99 * (1 - μ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ 2 < (X.card : ℝ))
    (hshort_inv : (1 / η ^ 2) * Real.log (N : ℝ) ^ 2 ≤
      (1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ))
    (hsplit_inter : ((X ∩ natValueSetUpTo f N).card : ℝ) =
      ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) +
      ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ))
    (hlong_sum_le : ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
        Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ)) :
    ((X ∩ natValueSetUpTo f N).card : ℝ) ≤
      (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) := by
  have hnn : 0 ≤ Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η) := by positivity
  rcases (show Jlong.card = 0 ∨ Jlong.card = 1 ∨ Jlong.card = 2 by omega) with
      hJl0 | hJl1 | hJl2
  · have hJs2 : Jshort.card ≤ 2 := by omega
    have hX_lt_40 : (X.card : ℝ) < (40 / η ^ 2) * Real.log (N : ℝ) ^ 2 := by
      have hsum_s : (X.card : ℝ) = ∑ j ∈ Jshort, ((Z j).card : ℝ) := by
        rw [← hsum_Z, hJshort_univ (by omega)]
      have hterm : ∑ j ∈ Jshort, ((Z j).card : ℝ) <
          (Jshort.card : ℝ) * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hJshort_spec
      have hmul_le := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hJs2 : (Jshort.card : ℝ) ≤ 2)
        (by positivity : 0 ≤ (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
      have h40 : 2 * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) =
          (40 / η ^ 2) * Real.log (N : ℝ) ^ 2 := by ring
      linarith
    have hmu_lt : 99 * (1 - μ) ^ 2 < 40 := by
      have hlt := hXcard.trans hX_lt_40
      have hpos_f : 0 < Real.log (N : ℝ) ^ 2 / η ^ 2 := by positivity
      have hlt2 : 99 * (1 - μ) ^ 2 * (Real.log (N : ℝ) ^ 2 / η ^ 2) <
          40 * (Real.log (N : ℝ) ^ 2 / η ^ 2) := by
        linarith [show (99 * (1 - μ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ 2 =
            99 * (1 - μ) ^ 2 * (Real.log (N : ℝ) ^ 2 / η ^ 2) by ring,
          show (40 / η ^ 2) * Real.log (N : ℝ) ^ 2 =
            40 * (Real.log (N : ℝ) ^ 2 / η ^ 2) by ring]
      exact lt_of_mul_lt_mul_right hlt2 hpos_f.le
    have hsq_X : (X.card : ℝ) * ((1 - μ) * η) ^ 2 ≤ ((48 / 10 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
      have hmu_bound : ((1 - μ) * η) ^ 2 < (40 / 99 : ℝ) * η ^ 2 := by
        rw [mul_pow]; exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hη₀)
      have h1 : (X.card : ℝ) * ((1 - μ) * η) ^ 2 <
          ((40 / η ^ 2) * Real.log (N : ℝ) ^ 2) * ((40 / 99 : ℝ) * η ^ 2) :=
        (mul_lt_mul_of_pos_left hmu_bound ((by positivity : (0 : ℝ) < _).trans hXcard)).trans
          (mul_lt_mul_of_pos_right hX_lt_40 (by positivity))
      have h2 : ((40 / η ^ 2) * Real.log (N : ℝ) ^ 2) * ((40 / 99 : ℝ) * η ^ 2) =
          (1600 / 99 : ℝ) * Real.log (N : ℝ) ^ 2 := by field_simp [hη₀.ne']; ring
      have h3 : (1600 / 99 : ℝ) * Real.log (N : ℝ) ^ 2 ≤
          ((48 / 10 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    have hsqrt_X_le :
        Real.sqrt (X.card : ℝ) * ((1 - μ) * η) ≤ (48 / 10 : ℝ) * Real.log (N : ℝ) := by
      have h1 : (Real.sqrt (X.card : ℝ) * ((1 - μ) * η)) ^ 2 ≤
          ((48 / 10 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    have h1 : Real.sqrt (X.card : ℝ) ≤ (48 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) := by
      rw [← le_div_iff₀ (by positivity)] at hsqrt_X_le
      linarith [show (48 / 10 : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η) =
        (48 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) by ring]
    have hX_le_rhs : (X.card : ℝ) ≤
        (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) := calc
      (X.card : ℝ) = Real.sqrt (X.card : ℝ) * Real.sqrt (X.card : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ ((48 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ)) * Real.sqrt (X.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) := by ring
    exact (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
      ((X ∩ natValueSetUpTo f N).card : ℝ) ≤ (X.card : ℝ)).trans hX_le_rhs
  · have hJs_le : (Jshort.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : Jshort.card ≤ 1)
    have hshort_le : ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
        (20000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) := by
      have h1 : ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
          (Jshort.card : ℝ) * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun j hj ↦
          (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
            ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤ ((Z j).card : ℝ)).trans
            (hJshort_spec j hj).le
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hJs_le (by positivity))
      have h3 := mul_le_mul_of_nonneg_left hshort_inv (by norm_num : (0 : ℝ) ≤ 20)
      linarith [show 1 * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) =
          20 * ((1 / η ^ 2) * Real.log (N : ℝ) ^ 2) by ring,
        show 20 * ((1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ)) =
          (20000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) by ring]
    have hJl_eq1 : Real.sqrt (Jlong.card : ℝ) = 1 := by rw [hJl1, Nat.cast_one, Real.sqrt_one]
    rw [hJl_eq1, mul_one] at hlong_sum_le
    linarith [hsplit_inter, hshort_le, hlong_sum_le,
      show (20000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) +
        (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) * Real.sqrt (X.card : ℝ) =
        (20000 / 9949 + 27 / 10 : ℝ) * (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η))
        by ring,
      show (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) =
        (48 / 10 : ℝ) * (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η)) by ring,
      mul_le_mul_of_nonneg_right (by norm_num : (20000 / 9949 + 27 / 10 : ℝ) ≤ 48 / 10) hnn]
  · have hJs0 : Jshort.card = 0 := by omega
    have hshort_zero : ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) = 0 := by
      simp [Finset.card_eq_zero.mp hJs0]
    have hsqrt2 : Real.sqrt (Jlong.card : ℝ) ≤ 15 / 10 := by
      rw [hJl2, Nat.cast_ofNat]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hlong_le : ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
        ((27 / 10) * (15 / 10) : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
          Real.log (N : ℝ) := by
      have h1 : (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
          Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ) ≤
          (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) * (15 / 10 : ℝ) *
            Real.sqrt (X.card : ℝ) := by gcongr
      exact hlong_sum_le.trans (h1.trans_eq (by ring))
    linarith [hsplit_inter, hshort_zero, hlong_le,
      show ((27 / 10 : ℝ) * (15 / 10 : ℝ)) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) = ((27 / 10 : ℝ) * (15 / 10 : ℝ)) *
        (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η)) by ring,
      show (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) =
        (48 / 10 : ℝ) * (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) / ((1 - μ) * η)) by ring,
      mul_le_mul_of_nonneg_right
        (by norm_num : (27 / 10 : ℝ) * (15 / 10 : ℝ) ≤ 48 / 10) hnn]

private lemma card_boundedQuasiProg_inter_pos_exp
    {A η μ : ℝ} (hη₀ : 0 < η) (h1mμ_pos : 0 < 1 - μ) {f : ℤ[X]} {N b : ℕ}
    (hlogN_pos : 0 < Real.log (N : ℝ)) (h1000 : (1000 : ℝ) ≤ Real.log (N : ℝ) ^ A)
    {Z : Fin b → Finset ℕ} {X : Finset ℕ} (Jshort Jlong : Finset (Fin b))
    (hb2 : b ≤ ⌊Real.log (N : ℝ) ^ A⌋₊ + 1)
    (hJshort_spec : ∀ j ∈ Jshort, ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
    (hshort_inv : (1 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) ≤
      (1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1))
    (hsplit_inter : ((X ∩ natValueSetUpTo f N).card : ℝ) =
      ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) +
      ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ))
    (hlong_sum_le : ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
        Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ)) :
    ((X ∩ natValueSetUpTo f N).card : ℝ) ≤
      (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1) := by
  have hb_le : (b : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (N : ℝ) ^ A := by
    have hb2r : (b : ℝ) ≤ (⌊Real.log (N : ℝ) ^ A⌋₊ : ℝ) + 1 := by exact_mod_cast hb2
    have hfl_le : (⌊Real.log (N : ℝ) ^ A⌋₊ : ℝ) ≤ Real.log (N : ℝ) ^ A :=
      Nat.floor_le (Real.rpow_nonneg hlogN_pos.le A)
    linarith
  have hrpow_split : Real.log (N : ℝ) ^ (A + 2) = Real.log (N : ℝ) ^ A * Real.log (N : ℝ) ^ 2 := by
    rw [Real.rpow_add hlogN_pos, Real.rpow_two]
  have hrpow_half : Real.log (N : ℝ) * Real.log (N : ℝ) ^ (A / 2) =
      Real.log (N : ℝ) ^ (A / 2 + 1) := by
    calc
      Real.log (N : ℝ) * Real.log (N : ℝ) ^ (A / 2)
        = Real.log (N : ℝ) ^ (1 : ℝ) * Real.log (N : ℝ) ^ (A / 2) := by rw [Real.rpow_one]
      _ = Real.log (N : ℝ) ^ (A / 2 + 1) := by rw [← Real.rpow_add hlogN_pos]; congr 1; ring
  have hshort_le : ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      (20020 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1) := by
    have h1 : ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
        (Jshort.card : ℝ) * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun j hj ↦
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
          ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤ ((Z j).card : ℝ)).trans
          (hJshort_spec j hj).le
    have hJs_le_b : (Jshort.card : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Jshort).trans_eq (Fintype.card_fin b)
    have h2 : (Jshort.card : ℝ) * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) ≤
        (20020 / 1000 : ℝ) * ((1 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2)) := by
      have hpos : 0 ≤ (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 := by positivity
      calc
        (Jshort.card : ℝ) * ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
          ≤ ((1001 / 1000 : ℝ) * Real.log (N : ℝ) ^ A) *
              ((20 / η ^ 2) * Real.log (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (hJs_le_b.trans hb_le) hpos
        _ = (20020 / 1000 : ℝ) * ((1 / η ^ 2) * (Real.log (N : ℝ) ^ A * Real.log (N : ℝ) ^ 2)) :=
            by ring
        _ = (20020 / 1000 : ℝ) * ((1 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2)) := by rw [hrpow_split]
    have h3 := mul_le_mul_of_nonneg_left hshort_inv (by norm_num : (0 : ℝ) ≤ 20020 / 1000)
    have h3_eq : (20020 / 1000 : ℝ) * ((1000 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1)) =
        (20020 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
          Real.log (N : ℝ) ^ (A / 2 + 1) := by ring
    linarith [h1.trans h2]
  have hsqrt_Jl : Real.sqrt (Jlong.card : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (N : ℝ) ^ (A / 2) := by
    have hJl_le_b : (Jlong.card : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Jlong).trans_eq (Fintype.card_fin b)
    have h1 : (Jlong.card : ℝ) ≤ (1001 / 1000 : ℝ) ^ 2 * (Real.log (N : ℝ) ^ (A / 2)) ^ 2 := by
      have hsq_rpow : (Real.log (N : ℝ) ^ (A / 2)) ^ 2 = Real.log (N : ℝ) ^ A := by
        rw [← Real.rpow_natCast (Real.log (N : ℝ) ^ (A / 2)) 2, ← Real.rpow_mul hlogN_pos.le]
        congr 1; push_cast; ring
      rw [hsq_rpow]
      exact (hJl_le_b.trans hb_le).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hlogN_pos.le A))
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (Real.rpow_nonneg hlogN_pos.le _)] at h2
  have hlong_le : ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      ((27 / 10 : ℝ) * (1001 / 1000 : ℝ)) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1) := by
    have h1 : (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
        Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ) ≤
        (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
          ((1001 / 1000 : ℝ) * Real.log (N : ℝ) ^ (A / 2)) * Real.sqrt (X.card : ℝ) := by gcongr
    have heq : (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
        ((1001 / 1000 : ℝ) * Real.log (N : ℝ) ^ (A / 2)) * Real.sqrt (X.card : ℝ) =
        ((27 / 10 : ℝ) * (1001 / 1000 : ℝ)) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
          (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (A / 2)) := by ring
    rw [heq, hrpow_half] at h1
    exact hlong_sum_le.trans h1
  have hnn : 0 ≤ Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) / ((1 - μ) * η) := by
    positivity
  linarith [hsplit_inter, hshort_le, hlong_le,
    show (20020 / 9949 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
      Real.log (N : ℝ) ^ (A / 2 + 1) +
      ((27 / 10 : ℝ) * (1001 / 1000 : ℝ)) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
      Real.log (N : ℝ) ^ (A / 2 + 1) =
      (20020 / 9949 + (27 / 10) * (1001 / 1000) : ℝ) *
        (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) / ((1 - μ) * η)) by ring,
    show (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) =
      (48 / 10 : ℝ) *
        (Real.sqrt (X.card : ℝ) * Real.log (N : ℝ) ^ (A / 2 + 1) / ((1 - μ) * η)) by ring,
    mul_le_mul_of_nonneg_right
      (by norm_num : (20020 / 9949 + (27 / 10) * (1001 / 1000 : ℝ)) ≤ 48 / 10) hnn]

/-- **Bounded step-pair quasi-progression sieve bound**: for $A \ge 0$, $0 < \mu < 1$, and an
$(\eta, \mu)$-shrinking polynomial $f \in \mathbb{Z}[X]$, for all sufficiently large $N$
(depending on $A, \eta, \mu, f$), any `CP-{D, (D + 1)_{\log^A N}}` quasi-progression
$X \subseteq \{1, \dots, N\}$ with $1 \le D \le N$ and
$|X| > \frac{99(1 - \mu)^2}{\eta^2}\log^{A + 2} N$ satisfies
$$|X \cap f_N| \le \frac{48}{10(1 - \mu)\eta}\sqrt{|X|}\log^{A/2 + 1} N.$$ -/
theorem card_boundedQuasiProg_inter_natValueSetUpTo_le
    {A η μ : ℝ} (hA : 0 ≤ A) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) {f : ℤ[X]}
    (hf : IsEtaMuShrinkingPoly η μ f) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (D : ℕ) (X : Finset ℕ), 1 ≤ D → D ≤ N → X ⊆ Finset.Icc 1 N →
        IsBoundedStepPairQuasiProg D (Real.log (N : ℝ) ^ A) X →
        (99 * (1 - μ) ^ 2 / η ^ 2) * Real.log (N : ℝ) ^ (A + 2) < (X.card : ℝ) →
        ((X ∩ natValueSetUpTo f N).card : ℝ) ≤
          (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt (X.card : ℝ) *
            Real.log (N : ℝ) ^ (A / 2 + 1) := by
  classical
  obtain ⟨P, hP, p₀, hp₀⟩ := isEtaMuShrinkingPoly_iff.mp hf
  have hη₀ : 0 < η := hP.pos
  have h1mμ_pos : 0 < 1 - μ := sub_pos.mpr hμ₁
  obtain ⟨N₁, hN₁⟩ := card_arithProg_inter_natValueSetUpTo_le hμ₀ hμ₁ hP p₀
  let R₁ : ℝ := if 0 < A then max (Real.exp 1) ((1000 : ℝ) ^ (1 / A)) else Real.exp 1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R₁)
  refine ⟨max N₁ (max N₂ 3), fun N hN D X hD1 hDN hXsub hXqp hXcard ↦ ?_⟩
  have hlogN_ge_R₁ : R₁ ≤ Real.log (N : ℝ) :=
    hN₂ N ((le_max_left N₂ 3).trans ((le_max_right N₁ _).trans hN))
  have hlogN_ge_e : Real.exp 1 ≤ Real.log (N : ℝ) := by
    dsimp [R₁] at hlogN_ge_R₁; split_ifs at hlogN_ge_R₁
    · exact (le_max_left _ _).trans hlogN_ge_R₁
    · exact hlogN_ge_R₁
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hN1_le : N₁ ≤ N := (le_max_left _ _).trans hN
  obtain ⟨b, Z, a, hb1, hb2, _, hdisj, hunion, hZeq⟩ := hXqp.exists_arithProg_partition
  have hZsub : ∀ j : Fin b, Z j ⊆ Finset.Icc 1 N := fun j ↦
    (hunion ▸ Finset.subset_biUnion_of_mem Z (Finset.mem_univ j)).trans hXsub
  have hsum_Z : ∑ j : Fin b, ((Z j).card : ℝ) = (X.card : ℝ) := by
    have hnat : ∑ j : Fin b, (Z j).card = X.card := by
      rw [← hunion, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
    exact_mod_cast hnat
  have hsum_inter : ((X ∩ natValueSetUpTo f N).card : ℝ) =
      ∑ j : Fin b, ((Z j ∩ natValueSetUpTo f N).card : ℝ) := by
    have hinter_eq : X ∩ natValueSetUpTo f N =
        Finset.univ.biUnion (fun j : Fin b ↦ Z j ∩ natValueSetUpTo f N) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, ← hunion]
      tauto
    have hnat : (X ∩ natValueSetUpTo f N).card = ∑ j : Fin b, (Z j ∩ natValueSetUpTo f N).card := by
      rw [hinter_eq, Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact_mod_cast hnat
  let Jshort := Finset.univ.filter (fun j : Fin b ↦
    ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
  let Jlong := Finset.univ.filter (fun j : Fin b ↦
    (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 ≤ ((Z j).card : ℝ))
  have hJlong_eq : Finset.univ.filter (fun j : Fin b ↦
      ¬ ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2) = Jlong := by
    ext j; simp only [Jlong, Finset.mem_filter, not_lt]
  have hsplit_inter : ((X ∩ natValueSetUpTo f N).card : ℝ) =
      ∑ j ∈ Jshort, ((Z j ∩ natValueSetUpTo f N).card : ℝ) +
      ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) := by
    rw [hsum_inter]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin b))
      (fun j ↦ ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
      (fun j ↦ ((Z j ∩ natValueSetUpTo f N).card : ℝ))).symm
    rw [hJlong_eq] at h1; exact h1
  have hJlong_bound : ∀ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) * Real.sqrt ((Z j).card : ℝ) := by
    intro j hj
    have hZj_ge := (Finset.mem_filter.mp hj).2
    have hblk := hN₁ N hN1_le f hp₀ D (a j) (Z j) hD1 hDN (hZsub j) (hZeq j) hZj_ge
    have hZj_le_N : (Z j).card ≤ N := by
      have h1 := Finset.card_le_card (hZsub j); simpa [Nat.card_Icc] using h1
    have hZj_pos : 0 < (Z j).card := by
      have hpos : (0 : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 := by positivity
      exact_mod_cast (hpos.trans_le hZj_ge)
    have hlog_le : Real.log ((Z j).card : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hZj_pos) (by exact_mod_cast hZj_le_N)
    have hcoef_nn : 0 ≤ (27 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt ((Z j).card : ℝ) := by positivity
    exact (hblk.trans (mul_le_mul_of_nonneg_left hlog_le hcoef_nn)).trans_eq (by ring)
  have hsum_long_Z : ∑ j ∈ Jlong, ((Z j).card : ℝ) ≤ (X.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq hsum_Z
  have hlong_sum_le : ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ) ≤
      (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
        Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ) := calc
    ∑ j ∈ Jlong, ((Z j ∩ natValueSetUpTo f N).card : ℝ)
      ≤ ∑ j ∈ Jlong, (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
          Real.sqrt ((Z j).card : ℝ) := Finset.sum_le_sum hJlong_bound
    _ = ((27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ)) *
          ∑ j ∈ Jlong, Real.sqrt ((Z j).card : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ((27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ)) *
          (Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_card_le_cauchy_schwarz hsum_long_Z) (by positivity)
    _ = (27 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) *
          Real.sqrt (Jlong.card : ℝ) * Real.sqrt (X.card : ℝ) := by ring
  have hshort_inv := short_inv_bound_of_card_gt hη₀ h1mμ_pos hlogN_pos hXcard
  have hJshort_spec : ∀ j ∈ Jshort, ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2 :=
    fun _ hj ↦ (Finset.mem_filter.mp hj).2
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hJ_split : Jshort.card + Jlong.card = b := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun j : Fin b ↦ ((Z j).card : ℝ) < (20 / η ^ 2) * Real.log (N : ℝ) ^ 2)
      simpa [Jshort, hJlong_eq] using h1
    have hJshort_univ : Jshort.card = b → Jshort = Finset.univ := fun h ↦
      Finset.eq_univ_of_card Jshort (by simpa using h)
    have hrpow0 : Real.log (N : ℝ) ^ (0 / 2 + 1 : ℝ) = Real.log (N : ℝ) := by norm_num
    have hrpow2 : Real.log (N : ℝ) ^ (0 + 2 : ℝ) = Real.log (N : ℝ) ^ 2 := by norm_num
    rw [hrpow0]; rw [hrpow0, hrpow2] at hshort_inv; rw [hrpow2] at hXcard
    exact card_boundedQuasiProg_inter_zero_exp hη₀ h1mμ_pos hlogN_pos Jshort Jlong hb1
      (by simpa using hb2) hJ_split hJshort_spec hJshort_univ hsum_Z hXcard hshort_inv hsplit_inter
      hlong_sum_le
  · have h1000 : (1000 : ℝ) ≤ Real.log (N : ℝ) ^ A := by
      dsimp [R₁] at hlogN_ge_R₁; simp only [hA_pos, ↓reduceIte] at hlogN_ge_R₁
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
        ((le_max_right _ _).trans hlogN_ge_R₁) hA_pos.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hA_pos.ne', Real.rpow_one] at hpow
    exact card_boundedQuasiProg_inter_pos_exp hη₀ h1mμ_pos hlogN_pos h1000 Jshort Jlong hb2
      hJshort_spec hshort_inv hsplit_inter hlong_sum_le

/-! ### Main Quasi-Progression Covering Lower Bound -/

private lemma step_le_of_isBoundedStepPairQuasiProg {N D : ℕ} {B : ℝ} {X : Finset ℕ}
    (hXsub : X ⊆ Finset.Icc 1 N) (hXcard : 2 ≤ X.card)
    (hXqp : IsBoundedStepPairQuasiProg D B X) : D ≤ N := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hstep := (isBoundedStepPairQuasiProg_iff.mp hXqp).1
  have hD_gaps : ∀ g ∈ consecutiveGaps X, D ≤ g := fun g hg ↦ by
    rcases hstep.2 g hg with rfl | rfl <;> omega
  have hmul := card_sub_one_mul_le_max'_sub_min' hXne hD_gaps
  have hmax : X.max' hXne ≤ N := (Finset.mem_Icc.mp (hXsub (Finset.max'_mem X hXne))).2
  calc
    D ≤ (X.card - 1) * D := Nat.le_mul_of_pos_left D (by omega)
    _ ≤ X.max' hXne - X.min' hXne := hmul
    _ ≤ N := by omega

private lemma sum_inter_short_sq_bound {η μ L : ℝ} (hη₀ : 0 < η) (h1mμ_pos : 0 < 1 - μ)
    (h1mμ_le1 : 1 - μ ≤ 1) (hL_pos : 0 < L) {T : ℕ} (N : ℕ) {X : Fin T → Finset ℕ}
    (f : ℤ[X]) (Ishort : Finset (Fin T))
    (hIshort : ∀ i ∈ Ishort, ((X i).card : ℝ) ≤ (99 * (1 - μ) ^ 2 / η ^ 2) * L) :
    2 * (∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 ≤
      (200 / ((1 - μ) ^ 2 * η ^ 2)) * L *
        ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ)) := by
  let M₀ : ℝ := 99 * (1 - μ) ^ 2 / η ^ 2
  have hsum_le : ∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ) ≤
      Real.sqrt (M₀ * L) * ∑ i ∈ Ishort, Real.sqrt ((X i).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hsub_le : ((X i ∩ natValueSetUpTo f N).card : ℝ) ≤ ((X i).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    calc
      ((X i ∩ natValueSetUpTo f N).card : ℝ) ≤ ((X i).card : ℝ) := hsub_le
      _ = Real.sqrt ((X i).card : ℝ) * Real.sqrt ((X i).card : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (M₀ * L) * Real.sqrt ((X i).card : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hIshort i hi)) (Real.sqrt_nonneg _)
  have hCS : (∑ i ∈ Ishort, Real.sqrt ((X i).card : ℝ)) ^ 2 ≤
      (Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ) := by
    simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using
      Finset.sum_mul_sq_le_sq_mul_sq Ishort (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt ((X i).card : ℝ))
  have hsq1 : (∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 ≤
      (M₀ * L) * ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hCS (by positivity))
  have hM₀_le : 2 * M₀ ≤ 200 / ((1 - μ) ^ 2 * η ^ 2) := by
    have h198 : 198 * (1 - μ) ^ 4 ≤ 200 := by
      have h4 : (1 - μ) ^ 4 ≤ 1 := pow_le_one₀ h1mμ_pos.le h1mμ_le1; linarith
    have h198_mul := mul_le_mul_of_nonneg_right h198 (sq_nonneg η)
    have hdiv : 198 * (1 - μ) ^ 2 / η ^ 2 ≤ 200 / ((1 - μ) ^ 2 * η ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hη₀) (by positivity)]
      linarith [show 198 * (1 - μ) ^ 2 * ((1 - μ) ^ 2 * η ^ 2) =
        198 * (1 - μ) ^ 4 * η ^ 2 by ring]
    linarith [show 2 * M₀ = 198 * (1 - μ) ^ 2 / η ^ 2 by dsimp [M₀]; ring]
  have hnn : 0 ≤ L * ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ)) := by positivity
  calc
    2 * (∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2
      ≤ 2 * ((M₀ * L) * ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ))) := by gcongr
    _ = (2 * M₀) * (L * ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ))) := by ring
    _ ≤ (200 / ((1 - μ) ^ 2 * η ^ 2)) *
          (L * ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ))) :=
        mul_le_mul_of_nonneg_right hM₀_le hnn
    _ = (200 / ((1 - μ) ^ 2 * η ^ 2)) * L *
          ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ)) := by ring

private lemma sum_inter_long_sq_bound {A η μ : ℝ} (hη₀ : 0 < η) (h1mμ_pos : 0 < 1 - μ)
    {T : ℕ} (N : ℕ) (hlogN_pos : 0 < Real.log (N : ℝ)) {X : Fin T → Finset ℕ} (f : ℤ[X])
    (Ilong : Finset (Fin T))
    (hIlong : ∀ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ) ≤
      (48 / 10 : ℝ) / ((1 - μ) * η) * Real.sqrt ((X i).card : ℝ) *
        Real.log (N : ℝ) ^ (A / 2 + 1)) :
    2 * (∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 ≤
      (200 / ((1 - μ) ^ 2 * η ^ 2)) * Real.log (N : ℝ) ^ (A + 2) *
        ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) := by
  have hsum_le : ∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ) ≤
      ((48 / 10 : ℝ) / ((1 - μ) * η) * Real.log (N : ℝ) ^ (A / 2 + 1)) *
        ∑ i ∈ Ilong, Real.sqrt ((X i).card : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hIlong i hi).trans_eq (by ring)
  have hCS : (∑ i ∈ Ilong, Real.sqrt ((X i).card : ℝ)) ^ 2 ≤
      (Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ) := by
    simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using
      Finset.sum_mul_sq_le_sq_mul_sq Ilong (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt ((X i).card : ℝ))
  have hrpow_sq : (Real.log (N : ℝ) ^ (A / 2 + 1)) ^ 2 = Real.log (N : ℝ) ^ (A + 2) := by
    rw [← Real.rpow_natCast (Real.log (N : ℝ) ^ (A / 2 + 1)) 2, ← Real.rpow_mul hlogN_pos.le]
    congr 1; push_cast; ring
  have hsq1 : 2 * (∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 ≤
      (2 * (48 / 10 : ℝ) ^ 2 / ((1 - μ) ^ 2 * η ^ 2)) * Real.log (N : ℝ) ^ (A + 2) *
        ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_le 2
    rw [mul_pow, mul_pow, div_pow, mul_pow, hrpow_sq] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hCS (by positivity)))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hc_le : 2 * (48 / 10 : ℝ) ^ 2 / ((1 - μ) ^ 2 * η ^ 2) ≤ 200 / ((1 - μ) ^ 2 * η ^ 2) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hnn : 0 ≤ Real.log (N : ℝ) ^ (A + 2) *
      ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) := by positivity
  calc
    2 * (∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2
      ≤ (2 * (48 / 10 : ℝ) ^ 2 / ((1 - μ) ^ 2 * η ^ 2)) *
          (Real.log (N : ℝ) ^ (A + 2) * ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ))) := by
          linarith [hsq1]
    _ ≤ (200 / ((1 - μ) ^ 2 * η ^ 2)) *
          (Real.log (N : ℝ) ^ (A + 2) * ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ))) :=
        mul_le_mul_of_nonneg_right hc_le hnn
    _ = (200 / ((1 - μ) ^ 2 * η ^ 2)) * Real.log (N : ℝ) ^ (A + 2) *
          ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) := by ring

private lemma card_natValueSetUpTo_sq_lower {f : ℤ[X]} (hf_lead : 0 < f.leadingCoeff)
    {ε δ : ℝ} (hδ_le : δ ≤ ε) (hδ2 : δ ≤ 1 / 2) {N : ℕ}
    (hlb : (1 - δ / 2) * ((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ)) ≤
      ((natValueSetUpTo f N).card : ℝ)) :
    (1 - ε) * ((N : ℝ) ^ ((2 : ℝ) / f.natDegree) /
      (f.leadingCoeff : ℝ) ^ ((2 : ℝ) / f.natDegree)) ≤
      ((natValueSetUpTo f N).card : ℝ) ^ 2 := by
  have ha_pos : (0 : ℝ) < (f.leadingCoeff : ℝ) := Int.cast_pos.mpr hf_lead
  have h1mδ_nn : 0 ≤ 1 - δ / 2 := by linarith
  have h1mε_le : 1 - ε ≤ (1 - δ / 2) ^ 2 := by
    have h2 : 1 - δ ≤ (1 - δ / 2) ^ 2 := by nlinarith [sq_nonneg δ]
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg h1mδ_nn (Real.rpow_nonneg (by positivity) _)) hlb 2
  have hrpow_div : (((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ))) ^ 2 =
      (N : ℝ) ^ ((2 : ℝ) / f.natDegree) / (f.leadingCoeff : ℝ) ^ ((2 : ℝ) / f.natDegree) := by
    rw [Real.div_rpow (Nat.cast_nonneg N) ha_pos.le, div_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_natCast ((f.leadingCoeff : ℝ) ^ _) 2,
      ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_mul ha_pos.le]
    congr 2 <;> push_cast <;> ring
  rw [mul_pow, hrpow_div] at hsq
  exact (mul_le_mul_of_nonneg_right h1mε_le (by positivity)).trans hsq

/-- **Covering lower bound for shrinking polynomials**: for $A \ge 0$, $0 < \mu < 1$, and any
$(\eta, \mu)$-shrinking polynomial $f \in \mathbb{Z}[X]$ with $0 < \mathrm{lc}(f)$ and
$d = \deg f \ge 2$,
$$H_{A, d}(f_N) \ge (1 - \varepsilon)\frac{(1 - \mu)^2\eta^2}{200\,\mathrm{lc}(f)^{2/d}}
  \frac{N^{2/d}}{\log^{A + 2} N}$$
for every $\varepsilon > 0$ and all sufficiently large $N$. -/
theorem quasiProgPolyCoverCost_lower_asymptotic
    {A η μ : ℝ} (hA : 0 ≤ A) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) {f : ℤ[X]}
    (hf_lead : 0 < f.leadingCoeff) (hf_deg : 2 ≤ f.natDegree)
    (hf_sh : IsEtaMuShrinkingPoly η μ f) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * ((((1 - μ) ^ 2 * η ^ 2 / (200 * (f.leadingCoeff : ℝ) ^ ((2 : ℝ) / f.natDegree))) *
        (N : ℝ) ^ ((2 : ℝ) / f.natDegree)) / Real.log (N : ℝ) ^ (A + 2)) ≤
        (quasiProgPolyCoverCost A f N : ℝ) := by
  intro ε hε
  have hη₀ : 0 < η := hf_sh.pos_eta
  have h1mμ_pos : 0 < 1 - μ := sub_pos.mpr hμ₁
  have ha_pos : (0 : ℝ) < (f.leadingCoeff : ℝ) := Int.cast_pos.mpr hf_lead
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_card_natValueSetUpTo_bounds f (by omega) hf_lead (δ / 2)
    (half_pos hδ_pos)
  obtain ⟨N₂, hN₂⟩ := card_boundedQuasiProg_inter_natValueSetUpTo_le hA hμ₀ hμ₁ hf_sh
  let M₀ : ℝ := 99 * (1 - μ) ^ 2 / η ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  let R₃ : ℝ := max (Real.exp 1) (Real.sqrt (2 / M₀))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R₃)
  refine ⟨max N₁ (max N₂ (max N₃ 3)), fun N hN ↦ ?_⟩
  have hN1_le : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2_le : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right N₁ _).trans hN)
  have hN3_le : N₃ ≤ N := (le_max_left _ _).trans
    ((le_max_right N₂ _).trans ((le_max_right N₁ _).trans hN))
  have hN1 : 1 ≤ N := by
    have h3 : 3 ≤ N := (le_max_right _ _).trans
      ((le_max_right N₂ _).trans ((le_max_right N₁ _).trans hN))
    omega
  have hR₃ : R₃ ≤ Real.log (N : ℝ) := hN₃ N hN3_le
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have := (le_max_left _ _).trans hR₃; linarith [Real.exp_one_gt_d9]
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN_gt1
  let L : ℝ := Real.log (N : ℝ) ^ (A + 2)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hlogN_pos (A + 2)
  have h2_le_ML : 2 ≤ M₀ * L := by
    have hsqrt_le : Real.sqrt (2 / M₀) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hR₃
    have hsq_le : 2 / M₀ ≤ Real.log (N : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hrpow_le : Real.log (N : ℝ) ^ 2 ≤ L := by
      rw [← Real.rpow_two (Real.log (N : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by linarith)
    exact ((div_le_iff₀' hM₀_pos).mp hsq_le).trans (mul_le_mul_of_nonneg_left hrpow_le hM₀_pos.le)
  obtain ⟨T, D₀, X, hcov₀, hcost⟩ := exists_isBoundedQuasiProgCover_eq_cost A f hN1
  obtain ⟨D, hD1, hcov⟩ := hcov₀.exists_pos_steps
  obtain ⟨_, hXsub, hXqp, hcov_mem⟩ := (isBoundedQuasiProgCover_iff).mp hcov
  have hcard_sum : ((natValueSetUpTo f N).card : ℝ) ≤
      ∑ i : Fin T, ((X i ∩ natValueSetUpTo f N).card : ℝ) := by
    have hsub_u : natValueSetUpTo f N ⊆
        Finset.univ.biUnion (fun i : Fin T ↦ X i ∩ natValueSetUpTo f N) := fun q hq ↦ by
      obtain ⟨i, hi⟩ := hcov_mem q hq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hi, hq⟩⟩
    exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
  let Ishort := Finset.univ.filter (fun i : Fin T ↦ ((X i).card : ℝ) ≤ M₀ * L)
  let Ilong := Finset.univ.filter (fun i : Fin T ↦ M₀ * L < ((X i).card : ℝ))
  have hIlong_eq : Finset.univ.filter (fun i : Fin T ↦ ¬ ((X i).card : ℝ) ≤ M₀ * L) = Ilong := by
    ext i; simp only [Ilong, Finset.mem_filter, not_le]
  have hsplit_sum : ∑ i : Fin T, ((X i ∩ natValueSetUpTo f N).card : ℝ) =
      ∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ) +
      ∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
      (fun i ↦ ((X i).card : ℝ) ≤ M₀ * L)
      (fun i ↦ ((X i ∩ natValueSetUpTo f N).card : ℝ))).symm
    rw [hIlong_eq] at h1; exact h1
  have hsq_split : ((natValueSetUpTo f N).card : ℝ) ^ 2 ≤
      2 * (∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 +
      2 * (∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ)) ^ 2 := by
    let A₁ : ℝ := ∑ i ∈ Ishort, ((X i ∩ natValueSetUpTo f N).card : ℝ)
    let A₂ : ℝ := ∑ i ∈ Ilong, ((X i ∩ natValueSetUpTo f N).card : ℝ)
    have h1 : ((natValueSetUpTo f N).card : ℝ) ^ 2 ≤ (A₁ + A₂) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_sum.trans_eq hsplit_sum) 2
    exact h1.trans (by nlinarith [sq_nonneg (A₁ - A₂)])
  have hshort_bound := sum_inter_short_sq_bound hη₀ h1mμ_pos (by linarith) hL_pos N f Ishort
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hlong_bound := sum_inter_long_sq_bound (A := A) hη₀ h1mμ_pos N hlogN_pos f Ilong
    fun i hi ↦ by
      have hi_gt := (Finset.mem_filter.mp hi).2
      have hXi_card2 : 2 ≤ (X i).card := by
        have h2nat : 2 < (X i).card := by exact_mod_cast (h2_le_ML.trans_lt hi_gt)
        omega
      have hDi_le := step_le_of_isBoundedStepPairQuasiProg (hXsub i) hXi_card2 (hXqp i)
      exact hN₂ N hN2_le (D i) (X i) (hD1 i) hDi_le (hXsub i) (hXqp i) hi_gt
  have hT_sum : (Ishort.card : ℝ) + (Ilong.card : ℝ) = (T : ℝ) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin T ↦ ((X i).card : ℝ) ≤ M₀ * L)
    exact_mod_cast (by simpa [Ishort, hIlong_eq] using h1 : Ishort.card + Ilong.card = T)
  have hS_sum : ∑ i ∈ Ishort, ((X i).card : ℝ) + ∑ i ∈ Ilong, ((X i).card : ℝ) =
      ∑ i : Fin T, ((X i).card : ℝ) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
      (fun i ↦ ((X i).card : ℝ) ≤ M₀ * L) (fun i ↦ ((X i).card : ℝ))).symm
    rw [hIlong_eq] at h1; exact h1.symm
  have hTS_le : (Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ) +
      (Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ) ≤ (quasiProgPolyCoverCost A f N : ℝ) := by
    let T₁ : ℝ := (Ishort.card : ℝ); let T₂ : ℝ := (Ilong.card : ℝ)
    let S₁ : ℝ := ∑ i ∈ Ishort, ((X i).card : ℝ); let S₂ : ℝ := ∑ i ∈ Ilong, ((X i).card : ℝ)
    have hT1_nn : 0 ≤ T₁ := Nat.cast_nonneg _; have hT2_nn : 0 ≤ T₂ := Nat.cast_nonneg _
    have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h1 : T₁ * S₁ + T₂ * S₂ ≤ (T₁ + T₂) * (S₁ + S₂) := by nlinarith
    have hcost_r : (quasiProgPolyCoverCost A f N : ℝ) = (T : ℝ) * ∑ i : Fin T, ((X i).card : ℝ) :=
      by exact_mod_cast hcost
    change T₁ * S₁ + T₂ * S₂ ≤ _; rw [hT_sum, hS_sum, ← hcost_r] at h1; exact h1
  have hcard_sq_ub : ((natValueSetUpTo f N).card : ℝ) ^ 2 ≤
      (200 / ((1 - μ) ^ 2 * η ^ 2)) * L * (quasiProgPolyCoverCost A f N : ℝ) := by
    have hsum_fac : (200 / ((1 - μ) ^ 2 * η ^ 2)) * L *
          ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ)) +
        (200 / ((1 - μ) ^ 2 * η ^ 2)) * L *
          ((Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) =
        (200 / ((1 - μ) ^ 2 * η ^ 2)) * L *
          ((Ishort.card : ℝ) * ∑ i ∈ Ishort, ((X i).card : ℝ) +
            (Ilong.card : ℝ) * ∑ i ∈ Ilong, ((X i).card : ℝ)) := by ring
    have h2 := mul_le_mul_of_nonneg_left hTS_le
      (by positivity : 0 ≤ (200 / ((1 - μ) ^ 2 * η ^ 2)) * L)
    linarith [hsq_split, hshort_bound, hlong_bound]
  have hcard_sq_lb := card_natValueSetUpTo_sq_lower hf_lead (min_le_left _ _) (min_le_right _ _)
    (hN₁ N hN1_le).1
  have hcoef_pos : 0 < (200 / ((1 - μ) ^ 2 * η ^ 2)) * L := by positivity
  have hdiv := div_le_div_of_nonneg_right (hcard_sq_lb.trans hcard_sq_ub) hcoef_pos.le
  rw [mul_div_cancel_left₀ _ hcoef_pos.ne'] at hdiv
  refine le_trans (le_of_eq ?_) hdiv
  field_simp [h1mμ_pos.ne', hη₀.ne', hL_pos.ne',
    (Real.rpow_pos_of_pos ha_pos ((2 : ℝ) / f.natDegree)).ne']
  dsimp [L]

/-- **Covering lower bound for monic shrinking polynomials**: for $A \ge 0$, $0 < \mu < 1$, and
any monic $(\eta, \mu)$-shrinking polynomial $f \in \mathbb{Z}[X]$ of degree $d \ge 2$,
$$H_{A, d}(f_N) \ge (1 - \varepsilon)\frac{(1 - \mu)^2\eta^2}{200}
  \frac{N^{2/d}}{\log^{A + 2} N}$$
for every $\varepsilon > 0$ and all sufficiently large $N$. -/
theorem quasiProgPolyCoverCost_lower_asymptotic_monic
    {A η μ : ℝ} (hA : 0 ≤ A) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_deg : 2 ≤ f.natDegree) (hf_sh : IsEtaMuShrinkingPoly η μ f) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * ((((1 - μ) ^ 2 * η ^ 2 / 200) * (N : ℝ) ^ ((2 : ℝ) / f.natDegree)) /
        Real.log (N : ℝ) ^ (A + 2)) ≤ (quasiProgPolyCoverCost A f N : ℝ) := by
  have hf_lead : 0 < f.leadingCoeff := by rw [hf_mon.leadingCoeff]; exact zero_lt_one
  have h := quasiProgPolyCoverCost_lower_asymptotic hA hμ₀ hμ₁ hf_lead hf_deg hf_sh
  simpa [hf_mon.leadingCoeff] using h

/-! ### Concrete Instantiations -/

/-- **Covering lower bound for $X^n$ ($n \ge 2$)**: for $A \ge 0$ and $n \ge 2$, using the
minimal prime divisor $q = \mathrm{minFac}(n)$ where $X^n$ is
$(\frac{1}{2\varphi(q)}, \frac{2}{3})$-shrinking,
$$H_{A, n}((X^n)_N) \ge (1 - \varepsilon)\frac{1}{7200\,\varphi(q)^2}
  \frac{N^{2/n}}{\log^{A + 2} N}$$
for every $\varepsilon > 0$ and all sufficiently large $N$. -/
theorem quasiProgPolyCoverCost_X_pow_lower {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (((1 / (7200 * (n.minFac.totient : ℝ) ^ 2)) * (N : ℝ) ^ ((2 : ℝ) / n)) /
        Real.log (N : ℝ) ^ (A + 2)) ≤
        (quasiProgPolyCoverCost A (Polynomial.X ^ n : ℤ[X]) N : ℝ) := by
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsh := isEtaMuShrinkingPoly_X_pow hq (Nat.minFac_dvd n)
  have hdeg : (Polynomial.X ^ n : ℤ[X]).natDegree = n := Polynomial.natDegree_X_pow n
  have h := quasiProgPolyCoverCost_lower_asymptotic_monic hA (by norm_num) (by norm_num)
    (Polynomial.monic_X_pow n) (by omega) hsh
  have htot_ne : (n.minFac.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq.pos).ne'
  have hc_eq : (1 - (2 / 3 : ℝ)) ^ 2 * (1 / (2 * (n.minFac.totient : ℝ))) ^ 2 / 200 =
      1 / (7200 * (n.minFac.totient : ℝ) ^ 2) := by field_simp [htot_ne]; norm_num
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hle := hN₀ N hN
  rwa [hdeg, hc_eq] at hle

/-- **Covering lower bound for $X^3 + X$**: for $A \ge 0$, since $X^3 + X$ is
$(1/2, 3/4)$-shrinking,
$$H_{A, 3}((X^3 + X)_N) \ge (1 - \varepsilon)\frac{1}{12800}
  \frac{N^{2/3}}{\log^{A + 2} N}$$
for every $\varepsilon > 0$ and all sufficiently large $N$. -/
theorem quasiProgPolyCoverCost_X_cubed_add_X_lower {A : ℝ} (hA : 0 ≤ A) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (((1 / 12800 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) /
        Real.log (N : ℝ) ^ (A + 2)) ≤
        (quasiProgPolyCoverCost A (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) N : ℝ) := by
  have hmon : (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]).Monic := by
    refine Polynomial.monic_X_pow_add ?_; simp
  have hdeg : (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]).natDegree = 3 := by
    refine (Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_).trans
      (Polynomial.natDegree_X_pow 3)
    simp
  have h := quasiProgPolyCoverCost_lower_asymptotic_monic hA (by norm_num) (by norm_num)
    hmon (by omega) isEtaMuShrinkingPoly_X_cubed_add_X
  have hc_eq : (1 - (3 / 4 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200 = 1 / 12800 := by norm_num
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hle := hN₀ N hN
  rwa [hdeg, hc_eq] at hle

end Papers.arxiv_2302_00408
