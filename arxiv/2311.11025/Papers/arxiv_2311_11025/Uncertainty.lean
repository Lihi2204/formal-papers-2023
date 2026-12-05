module

public import Papers.arxiv_2311_11025.InfluenceAndEnergy

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Estimation of function's
   supports under arithmetic constraints", arXiv:2311.11025, https://arxiv.org/abs/2311.11025.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11025/README.md.
-/

/-!
# Additive-Energy Uncertainty Inequalities, Counterexamples, and Non-Vacuity Witnesses

This module formalizes the main theorems of Section 3 in Norbert Hegyvári,
*"Estimation of function's supports under arithmetic constraints"* (`arXiv:2311.11025`), together
with exact boundary counterexamples and concrete non-degenerate intended-domain witnesses:

1. **Main uncertainty inequality** ( / ): for every nonempty proper subset
   $A \subsetneq \mathbb{F}_2^n$ (equivalently every non-constant $\{0, 1\}$-valued Boolean
   function $f : \mathbb{F}_2^n \to \mathbb{R}$),
   $$\frac{3 |A|^3}{128 E(A)} < I(f)\,|\mathrm{supp}(\widehat{f})|^2.$$
2. **Power-law support bound**: for every $\eta < 1$ and $\{0, 1\}$-valued
   Boolean function $f : \mathbb{F}_2^n \to \mathbb{R}$ with $A = \mathrm{supp}(f)$ satisfying
   $E(A) \le |A|^{2 + \eta} / n$,
   $$|A| \le \left(\frac{128}{3}\right)^{\frac{1}{1 - \eta}}
     |\mathrm{supp}(\widehat{f})|^{\frac{2}{1 - \eta}},$$
   yielding the uniform $\ll$ bound $|A| \ll |\mathrm{supp}(\widehat{f})|^{2 / (1 - \eta)}$ with
   constant independent of $n$ and $f$ (strictly generalizing $0 < \eta < 1$ and removing the
   redundant asymptotic hypothesis $n / |\mathrm{supp}(f)| \to 0$).
3. **Boundary counterexamples to unguarded **: explicit disproofs for $A = \emptyset$
   ($E(\emptyset) = 0$ and totalized $0 < 0$ is false) and $A = \mathbb{F}_2^n$ ($E(\mathbb{F}_2^n)
   = 2^{3n} > 0$, LHS $= 3/128 > 0 = I(\mathbf{1}_{\mathbb{F}_2^n}) \cdot 1^2$).
4. **Non-vacuity witnesses**: a non-coset subset $A \subseteq \mathbb{F}_2^3$ with
   $|A|^2 < E(A) < |A|^3$ satisfying , and the $\mathrm{GF}(32)$ cubic graph
   $A = \{(x, x^3) : x \in \mathrm{GF}(32)\} \subseteq \mathbb{F}_2^{10}$ with $|A| = 32$,
   $E(A) = 3008$, and $\eta = \log_{32}(30080) - 2 \in (0, 1)$ satisfying
   $E(A) = |A|^{2 + \eta} / 10$ simultaneously with .

## Main declarations

- `Papers.arxiv_2311_11025.three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq`,
  `Papers.arxiv_2311_11025.uncertainty_ineq_of_isZeroOneValued`:
  main uncertainty inequality  /  for nonempty proper subsets and
  non-constant Boolean functions.
- `Papers.arxiv_2311_11025.card_supportFinset_lt_rpow_of_addEnergy_le`,
  `Papers.arxiv_2311_11025.card_supportFinset_le_rpow_of_addEnergy_le`,
  `Papers.arxiv_2311_11025.card_supportFinset_ll_of_addEnergy_eq`:
  explicit and asymptotic forms of .
- `Papers.arxiv_2311_11025.not_uncertainty_ineq_empty`,
  `Papers.arxiv_2311_11025.not_uncertainty_ineq_univ`:
  disproofs of the unguarded inequality of  at $A = \emptyset$ and
  $A = \mathbb{F}_2^n$.
- `Papers.arxiv_2311_11025.exists_noncoset_witness_uncertainty_ineq`,
  `Papers.arxiv_2311_11025.exists_cubicGraph_witness_addEnergy_eq_rpow_div`:
  non-degenerate joint-satisfiability witnesses for  and .

## Source correspondence

- `main.tex` (Section 3, Theorem , Eq. ,
  lines 185–190): `three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq`,
  `uncertainty_ineq_of_isZeroOneValued`.
- `main.tex` (Section 3, Theorem , lines 178–183):
  `card_supportFinset_lt_rpow_of_addEnergy_le`, `card_supportFinset_le_rpow_of_addEnergy_le`,
  `card_supportFinset_ll_of_addEnergy_eq`.

## Formalization Notes

- Theorem  (Eq. ) in `main.tex` omits the
  non-degeneracy assumptions $A \ne \emptyset$ and $A \ne \mathbb{F}_2^n$ (non-constant $f$),
  failing at $A = \emptyset$ (`not_uncertainty_ineq_empty`) and $A = \mathbb{F}_2^n$
  (`not_uncertainty_ineq_univ`).
-/

public section

namespace Papers.arxiv_2311_11025

open Finset
open scoped BigOperators Combinatorics.Additive

/-! ### Main Uncertainty Inequality ( / ) -/

section MainUncertainty

private lemma card_cube_div_addEnergy_le_two_pow_div_card {n : ℕ}
    {A : Finset (Fin n → ZMod 2)} (hAne : A.Nonempty) :
    (#A : ℝ) ^ 3 / (E[A] : ℝ) ≤ (2 : ℝ) ^ n / (#A : ℝ) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hEpos : (0 : ℝ) < (E[A] : ℝ) := by
    have hnat : 0 < E[A] := lt_of_lt_of_le (pow_pos hAne.card_pos 2) (card_sq_le_addEnergy A)
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hEpos hApos]
  calc (#A : ℝ) ^ 3 * (#A : ℝ) = (#A : ℝ) ^ 4 := by ring
    _ ≤ (2 : ℝ) ^ n * (E[A] : ℝ) := card_pow_four_le_two_pow_mul_addEnergy A

private lemma two_mul_two_pow_div_card_le_of_two_mul_le {n : ℕ}
    {A : Finset (Fin n → ZMod 2)} (hAne : A.Nonempty) (hHalf : 2 * #A ≤ 2 ^ n) :
    2 * ((2 : ℝ) ^ n / (#A : ℝ)) ≤
      totalInfZ2 (boolInd A) * (#(fourierSupport (boolInd A)) : ℝ) ^ 2 := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hHalfR : 2 * (#A : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hHalf
  have hdens : (#A : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := (div_le_iff₀ h2n).mpr (by linarith)
  have hpoinc : 2 * ((#A : ℝ) / (2 : ℝ) ^ n) ≤ totalInfZ2 (boolInd A) := by
    have hp := four_mul_density_mul_one_sub_le_totalInfZ2 A
    have hdens_nn : 0 ≤ (#A : ℝ) / (2 : ℝ) ^ n := by positivity
    have h1sub : (1 / 2 : ℝ) ≤ 1 - (#A : ℝ) / (2 : ℝ) ^ n := by linarith
    nlinarith
  have hds : (2 : ℝ) ^ n / (#A : ℝ) ≤ (#(fourierSupport (boolInd A)) : ℝ) := by
    have hnat : (2 : ℝ) ^ n ≤ (#A : ℝ) * (#(fourierSupport (boolInd A)) : ℝ) := by
      exact_mod_cast donoho_stark_fin2 hAne
    exact (div_le_iff₀ hApos).mpr (by linarith)
  have hds_sq : ((2 : ℝ) ^ n / (#A : ℝ)) ^ 2 ≤ (#(fourierSupport (boolInd A)) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hds 2
  have hprod : (2 * ((#A : ℝ) / (2 : ℝ) ^ n)) * ((2 : ℝ) ^ n / (#A : ℝ)) ^ 2 ≤
      totalInfZ2 (boolInd A) * (#(fourierSupport (boolInd A)) : ℝ) ^ 2 :=
    mul_le_mul hpoinc hds_sq (by positivity) (totalInfZ2_nonneg (boolInd A))
  have hid : (2 * ((#A : ℝ) / (2 : ℝ) ^ n)) * ((2 : ℝ) ^ n / (#A : ℝ)) ^ 2 =
      2 * ((2 : ℝ) ^ n / (#A : ℝ)) := by
    field_simp [hApos.ne', h2n.ne']
  linarith

/-- Stronger density-factor bound underlying : for every nonempty proper subset
$A \subsetneq \mathbb{F}_2^n$,
$$\frac{3 |A|^3}{128 E(A)} < I(\mathbf{1}_A)\,|\mathrm{supp}(\widehat{\mathbf{1}_A})|^2.$$ -/
theorem three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq {n : ℕ}
    {A : Finset (Fin n → ZMod 2)} (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    3 * (#A : ℝ) ^ 3 / (128 * (E[A] : ℝ)) <
      totalInfZ2 (boolInd A) * (#(fourierSupport (boolInd A)) : ℝ) ^ 2 := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hLHS : 3 * (#A : ℝ) ^ 3 / (128 * (E[A] : ℝ)) ≤
      (3 / 128 : ℝ) * ((2 : ℝ) ^ n / (#A : ℝ)) := by
    have hle := card_cube_div_addEnergy_le_two_pow_div_card hAne
    calc 3 * (#A : ℝ) ^ 3 / (128 * (E[A] : ℝ))
        = (3 / 128 : ℝ) * ((#A : ℝ) ^ 3 / (E[A] : ℝ)) := by ring
      _ ≤ (3 / 128 : ℝ) * ((2 : ℝ) ^ n / (#A : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
  by_cases hHalf : 2 * #A ≤ 2 ^ n
  · have hRHS := two_mul_two_pow_div_card_le_of_two_mul_le hAne hHalf
    have hq_pos : 0 < (2 : ℝ) ^ n / (#A : ℝ) := div_pos h2n hApos
    linarith
  · push Not at hHalf
    let B : Finset (Fin n → ZMod 2) := Finset.univ \ A
    have hBne : B.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hAnu (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x))
    have hBnu : B ≠ Finset.univ := by
      intro huniv
      obtain ⟨a, ha⟩ := hAne
      have hmem : a ∈ B := huniv ▸ Finset.mem_univ a
      exact (Finset.mem_sdiff.mp hmem).2 ha
    have hcard_univ : #(Finset.univ : Finset (Fin n → ZMod 2)) = 2 ^ n := by
      simp [ZMod.card, Fintype.card_fin]
    have hBcard : #B = 2 ^ n - #A := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcard_univ]
    have hAlt : #A < 2 ^ n := by
      have hss : A ⊂ Finset.univ := (Finset.subset_univ A).ssubset_of_ne hAnu
      simpa [hcard_univ] using Finset.card_lt_card hss
    have hBhalf : 2 * #B ≤ 2 ^ n := by omega
    have hRHS_B := two_mul_two_pow_div_card_le_of_two_mul_le hBne hBhalf
    have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have hBhalfR : 2 * (#B : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hBhalf
    have hfour : (4 : ℝ) ≤ 2 * ((2 : ℝ) ^ n / (#B : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hBpos]
      linarith
    have hRHS_eq : totalInfZ2 (boolInd B) * (#(fourierSupport (boolInd B)) : ℝ) ^ 2 =
        totalInfZ2 (boolInd A) * (#(fourierSupport (boolInd A)) : ℝ) ^ 2 := by
      rw [totalInfZ2_boolInd_sdiff_univ A, fourierSupport_boolInd_sdiff_univ A hAne hAnu]
    have hHalfR : (2 : ℝ) ^ n < 2 * (#A : ℝ) := by exact_mod_cast hHalf
    have hLHS_lt : (3 / 128 : ℝ) * ((2 : ℝ) ^ n / (#A : ℝ)) < 3 / 64 := by
      have hq_lt : (2 : ℝ) ^ n / (#A : ℝ) < 2 := (div_lt_iff₀ hApos).mpr hHalfR
      linarith
    linarith

/-- Function form of **Section 3, Theorem ** (Eq. ): for every
$\{0, 1\}$-valued Boolean function $f : \mathbb{F}_2^n \to \mathbb{R}$ with nonempty proper support
$A = \mathrm{supp}(f)$,
$$\frac{3 |A|^3}{128 E(A)} < I(f)\,|\mathrm{supp}(\widehat{f})|^2.$$ -/
theorem uncertainty_ineq_of_isZeroOneValued {n : ℕ}
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsZeroOneValued f)
    (hAne : (Function.supportFinset f).Nonempty)
    (hAnu : Function.supportFinset f ≠ Finset.univ) :
    3 * (#(Function.supportFinset f) : ℝ) ^ 3 /
        (128 * (E[Function.supportFinset f] : ℝ)) <
      totalInfZ2 f * (#(fourierSupport f) : ℝ) ^ 2 := by
  have h := three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq hAne hAnu
  rwa [← eq_boolInd_supportFinset hf] at h

end MainUncertainty

/-! ### Power-Law Support Bound -/

section PowerLawCorollary

/-- Additive energy of the full space $\mathbb{F}_2^n$ equals $2^{3n}$. -/
theorem addEnergy_univ (n : ℕ) :
    E[(Finset.univ : Finset (Fin n → ZMod 2))] = 2 ^ (3 * n) := by
  have hsum := addEnergy_div_pow_eq_sum_fourierZ2_pow_four (Finset.univ : Finset (Fin n → ZMod 2))
  have hbool : boolInd (Finset.univ : Finset (Fin n → ZMod 2)) = fun _ ↦ 1 := by
    ext x
    simp
  rw [hbool] at hsum
  have h4 : (∑ r : Fin n → ZMod 2,
      fourierZ2 (fun _ : Fin n → ZMod 2 ↦ (1 : ℝ)) r ^ 4) = 1 := by
    simp_rw [fourierZ2_const]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      simp [hr0]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [h4, div_eq_one_iff_eq (by positivity)] at hsum
  exact_mod_cast hsum

/-- Explicit strict form of **Section 3, Theorem **: if $\eta < 1$ and
$f : \mathbb{F}_2^n \to \{0, 1\}$ has nonempty support $A = \mathrm{supp}(f)$ satisfying
$E(A) \le |A|^{2 + \eta} / n$, then
$$|A| < \left(\frac{128}{3}\right)^{\frac{1}{1 - \eta}}
  |\mathrm{supp}(\widehat{f})|^{\frac{2}{1 - \eta}}.$$ -/
theorem card_supportFinset_lt_rpow_of_addEnergy_le {n : ℕ} {η : ℝ}
    (hη1 : η < 1)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsZeroOneValued f)
    (hAne : (Function.supportFinset f).Nonempty)
    (hE : (E[Function.supportFinset f] : ℝ) ≤
      (#(Function.supportFinset f) : ℝ) ^ (2 + η) / (n : ℝ)) :
    (#(Function.supportFinset f) : ℝ) <
      (128 / 3 : ℝ) ^ (1 / (1 - η)) * (#(fourierSupport f) : ℝ) ^ (2 / (1 - η)) := by
  let A := Function.supportFinset f
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hEpos : (0 : ℝ) < (E[A] : ℝ) := by
    have hnat : 0 < E[A] := lt_of_lt_of_le (pow_pos hAne.card_pos 2) (card_sq_le_addEnergy A)
    exact_mod_cast hnat
  have hn_pos_nat : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
    have hncast : (n : ℝ) = 0 := Nat.cast_eq_zero.mpr hn0'
    rw [hncast, div_zero] at hE
    exact absurd hE (not_le.mpr hEpos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have h1sub_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hAnu : A ≠ Finset.univ := by
    intro huniv
    have hcard : #A = 2 ^ n := by
      rw [huniv]
      simp [ZMod.card, Fintype.card_fin]
    have hE_univ : E[A] = 2 ^ (3 * n) := huniv ▸ addEnergy_univ n
    have hA_gt1 : (1 : ℝ) < (#A : ℝ) := by
      rw [hcard]
      have hpow : 1 < 2 ^ n := Nat.one_lt_pow hn_pos_nat.ne' (by norm_num)
      exact_mod_cast hpow
    have hrpow_lt : (#A : ℝ) ^ (2 + η) < (#A : ℝ) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hA_gt1 (by linarith)
    have h3 : (#A : ℝ) ^ (3 : ℝ) = (2 : ℝ) ^ (3 * n) := by
      rw [Real.rpow_ofNat, hcard]
      push_cast
      rw [← pow_mul, mul_comm n 3]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hdiv_le : (#A : ℝ) ^ (2 + η) / (n : ℝ) ≤ (#A : ℝ) ^ (2 + η) :=
      div_le_self (Real.rpow_nonneg hApos.le _) hn_ge1
    have hE_cast : (E[A] : ℝ) = (2 : ℝ) ^ (3 * n) := by exact_mod_cast hE_univ
    linarith
  have hunc := uncertainty_ineq_of_isZeroOneValued hf hAne hAnu
  have hinf_le : totalInfZ2 f * (#(fourierSupport f) : ℝ) ^ 2 ≤
      (n : ℝ) * (#(fourierSupport f) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (totalInfZ2_le f) (sq_nonneg _)
  have hdiv_lhs : 3 * (#A : ℝ) ^ 3 / (128 * ((#A : ℝ) ^ (2 + η) / (n : ℝ))) ≤
      3 * (#A : ℝ) ^ 3 / (128 * (E[A] : ℝ)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hE (by norm_num)
  have hrhs_lt : 3 * (#A : ℝ) ^ 3 / (128 * ((#A : ℝ) ^ (2 + η) / (n : ℝ))) <
      (n : ℝ) * (#(fourierSupport f) : ℝ) ^ 2 :=
    lt_of_le_of_lt hdiv_lhs (lt_of_lt_of_le hunc hinf_le)
  have hsimp : 3 * (#A : ℝ) ^ 3 / (128 * ((#A : ℝ) ^ (2 + η) / (n : ℝ))) =
      (n : ℝ) * ((3 / 128 : ℝ) * (#A : ℝ) ^ (1 - η)) := by
    have hpow3 : (#A : ℝ) ^ 3 = (#A : ℝ) ^ (2 + η) * (#A : ℝ) ^ (1 - η) := by
      rw [← Real.rpow_add hApos, show (2 + η) + (1 - η) = (3 : ℝ) by ring, Real.rpow_ofNat]
    have hrpow_pos : 0 < (#A : ℝ) ^ (2 + η) := Real.rpow_pos_of_pos hApos _
    rw [hpow3]
    field_simp [hrpow_pos.ne', hn_pos.ne']
  rw [hsimp] at hrhs_lt
  have hcancel : (3 / 128 : ℝ) * (#A : ℝ) ^ (1 - η) < (#(fourierSupport f) : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_left hrhs_lt hn_pos.le
  have hbound : (#A : ℝ) ^ (1 - η) < (128 / 3 : ℝ) * (#(fourierSupport f) : ℝ) ^ 2 := by
    linarith
  have hinv_pos : 0 < 1 / (1 - η) := one_div_pos.mpr h1sub_pos
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hApos.le _) hbound hinv_pos
  have hLHS_simp : ((#A : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) = (#A : ℝ) := by
    rw [← Real.rpow_mul hApos.le, mul_one_div_cancel h1sub_pos.ne', Real.rpow_one]
  have hRHS_simp : ((128 / 3 : ℝ) * (#(fourierSupport f) : ℝ) ^ 2) ^ (1 / (1 - η)) =
      (128 / 3 : ℝ) ^ (1 / (1 - η)) * (#(fourierSupport f) : ℝ) ^ (2 / (1 - η)) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (#(fourierSupport f) : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  rw [hLHS_simp, hRHS_simp] at hrpow
  exact hrpow

/-- Non-strict form of **Section 3, Theorem ** covering $A = \emptyset$ as well. -/
theorem card_supportFinset_le_rpow_of_addEnergy_le {n : ℕ} {η : ℝ}
    (hη1 : η < 1)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsZeroOneValued f)
    (hE : (E[Function.supportFinset f] : ℝ) ≤
      (#(Function.supportFinset f) : ℝ) ^ (2 + η) / (n : ℝ)) :
    (#(Function.supportFinset f) : ℝ) ≤
      (128 / 3 : ℝ) ^ (1 / (1 - η)) * (#(fourierSupport f) : ℝ) ^ (2 / (1 - η)) := by
  by_cases hAne : (Function.supportFinset f).Nonempty
  · exact (card_supportFinset_lt_rpow_of_addEnergy_le hη1 hf hAne hE).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    rw [hAne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Uniform `\ll` formulation of **Section 3, Theorem **: for every $\eta < 1$
there exists $C > 0$ (depending only on $\eta$) such that for all $n$ and all
$f : \mathbb{F}_2^n \to \{0, 1\}$ with $E(\mathrm{supp}(f)) = |\mathrm{supp}(f)|^{2 + \eta} / n$,
$$|\mathrm{supp}(f)| \le C\,|\mathrm{supp}(\widehat{f})|^{\frac{2}{1 - \eta}}.$$ -/
theorem card_supportFinset_ll_of_addEnergy_eq {η : ℝ} (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {f : (Fin n → ZMod 2) → ℝ},
      IsZeroOneValued f →
      (E[Function.supportFinset f] : ℝ) =
        (#(Function.supportFinset f) : ℝ) ^ (2 + η) / (n : ℝ) →
      (#(Function.supportFinset f) : ℝ) ≤ C * (#(fourierSupport f) : ℝ) ^ (2 / (1 - η)) := by
  refine ⟨(128 / 3 : ℝ) ^ (1 / (1 - η)), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro n f hf hE
  exact card_supportFinset_le_rpow_of_addEnergy_le hη1 hf hE.le

end PowerLawCorollary

/-! ### Boundary Counterexamples to Unguarded Theorem  -/

section Counterexamples

private lemma addEnergy_empty (n : ℕ) : E[(∅ : Finset (Fin n → ZMod 2))] = 0 := by
  simp [Finset.addEnergy]

/-- Total influence of the empty-set indicator on $\mathbb{F}_2^n$ is $0$. -/
theorem totalInfZ2_boolInd_empty (n : ℕ) :
    totalInfZ2 (boolInd (∅ : Finset (Fin n → ZMod 2))) = 0 := by
  have h0 : boolInd (∅ : Finset (Fin n → ZMod 2)) = 0 := by
    ext x
    simp
  simp [totalInfZ2_def, coordInfZ2_def, h0]

/-- Fourier support of the empty-set indicator on $\mathbb{F}_2^n$ is empty. -/
theorem fourierSupport_boolInd_empty (n : ℕ) :
    fourierSupport (boolInd (∅ : Finset (Fin n → ZMod 2))) = ∅ := by
  ext r
  simp [fourierZ2_def, innerFin2_def]

/-- Counterexample showing Eq.  fails at $A = \emptyset$ for every $n \in \mathbb{N}$
(zero denominator $E(\emptyset) = 0$ and $0 < 0$ is false even under totalized division). -/
theorem not_uncertainty_ineq_empty (n : ℕ) :
    ¬ (3 * (#(∅ : Finset (Fin n → ZMod 2)) : ℝ) ^ 3 /
          (128 * (E[(∅ : Finset (Fin n → ZMod 2))] : ℝ)) <
        totalInfZ2 (boolInd (∅ : Finset (Fin n → ZMod 2))) *
          (#(fourierSupport (boolInd (∅ : Finset (Fin n → ZMod 2)))) : ℝ) ^ 2) := by
  rw [addEnergy_empty, totalInfZ2_boolInd_empty, fourierSupport_boolInd_empty]
  norm_num

/-- Total influence of the constant indicator $\mathbf{1}_{\mathbb{F}_2^n}$ is $0$. -/
theorem totalInfZ2_boolInd_univ (n : ℕ) :
    totalInfZ2 (boolInd (Finset.univ : Finset (Fin n → ZMod 2))) = 0 := by
  have h1 : boolInd (Finset.univ : Finset (Fin n → ZMod 2)) = fun _ ↦ 1 := by
    ext x
    simp
  simp [totalInfZ2_def, coordInfZ2_def, h1]

/-- Fourier support of $\mathbf{1}_{\mathbb{F}_2^n}$ is $\{0\}$, of cardinality $1$. -/
theorem card_fourierSupport_boolInd_univ (n : ℕ) :
    #(fourierSupport (boolInd (Finset.univ : Finset (Fin n → ZMod 2)))) = 1 := by
  have h1 : boolInd (Finset.univ : Finset (Fin n → ZMod 2)) = fun _ ↦ 1 := by
    ext x
    simp
  have hset : fourierSupport (boolInd (Finset.univ : Finset (Fin n → ZMod 2))) = {0} := by
    ext r
    rw [mem_fourierSupport_iff, h1, fourierZ2_const, Finset.mem_singleton]
    by_cases hr : r = 0 <;> simp [hr]
  rw [hset, Finset.card_singleton]

/-- Counterexample showing Eq.  fails strictly at $A = \mathbb{F}_2^n$ for every
$n \in \mathbb{N}$: the denominator $128 E(\mathbb{F}_2^n) > 0$ is non-zero, the LHS equals
$3 / 128$, and the RHS equals $0$. -/
theorem not_uncertainty_ineq_univ (n : ℕ) :
    0 < E[(Finset.univ : Finset (Fin n → ZMod 2))] ∧
      totalInfZ2 (boolInd (Finset.univ : Finset (Fin n → ZMod 2))) *
          (#(fourierSupport (boolInd (Finset.univ : Finset (Fin n → ZMod 2)))) : ℝ) ^ 2 <
        3 * (#(Finset.univ : Finset (Fin n → ZMod 2)) : ℝ) ^ 3 /
          (128 * (E[(Finset.univ : Finset (Fin n → ZMod 2))] : ℝ)) := by
  rw [addEnergy_univ, totalInfZ2_boolInd_univ, card_fourierSupport_boolInd_univ]
  have hcard : #(Finset.univ : Finset (Fin n → ZMod 2)) = 2 ^ n := by
    simp [ZMod.card, Fintype.card_fin]
  rw [hcard]
  refine ⟨by positivity, ?_⟩
  have hpow : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 3 := by
    rw [← pow_mul, mul_comm n 3]
  push_cast
  rw [hpow, zero_mul]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 3 := by positivity
  calc (0 : ℝ) < 3 / 128 := by norm_num
    _ = 3 * ((2 : ℝ) ^ n) ^ 3 / (128 * ((2 : ℝ) ^ n) ^ 3) := by
        field_simp [hpos.ne']

end Counterexamples

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-coset subset witness in $\mathbb{F}_2^3$ ($|A| = 4$, $|A|^2 < E(A) < |A|^3$) satisfying
the main uncertainty inequality . -/
theorem exists_noncoset_witness_uncertainty_ineq :
    ∃ A : Finset (Fin 3 → ZMod 2),
      A.Nonempty ∧ A ≠ Finset.univ ∧
        (#A) ^ 2 < E[A] ∧ E[A] < (#A) ^ 3 ∧
        3 * (#A : ℝ) ^ 3 / (128 * (E[A] : ℝ)) <
          totalInfZ2 (boolInd A) * (#(fourierSupport (boolInd A)) : ℝ) ^ 2 := by
  let A : Finset (Fin 3 → ZMod 2) :=
    {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  have hcard : #A = 4 := by decide
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hAnu : A ≠ Finset.univ := by decide
  have hE : E[A] = 40 := by decide
  refine ⟨A, hAne, hAnu, ?_, ?_, three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq hAne hAnu⟩
  · rw [hcard, hE]; norm_num
  · rw [hcard, hE]; norm_num

private lemma addEnergy_map_addEquiv {G G' : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup G'] [DecidableEq G'] (e : G ≃+ G') (S : Finset G) :
    E[S.map e.toEquiv.toEmbedding] = E[S] := by
  rw [Finset.addEnergy, Finset.addEnergy]
  refine Finset.card_bij
    (fun q _ ↦ ((e.symm q.1.1, e.symm q.1.2), (e.symm q.2.1, e.symm q.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding] at hq ⊢
    rcases hq with ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩⟩⟩, hadd⟩
    have hinv : ∀ x : G, e.symm (e.toEquiv x) = x := fun x ↦ e.symm_apply_apply x
    simp only [hinv]
    refine ⟨⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩, ?_⟩
    apply e.injective
    simpa [map_add] using hadd
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    obtain rfl := e.symm.injective h1
    obtain rfl := e.symm.injective h2
    obtain rfl := e.symm.injective h3
    obtain rfl := e.symm.injective h4
    rfl
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨((e x₁, e x₂), (e y₁, e y₂)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨⟨⟨⟨x₁, hq.1.1.1, rfl⟩, ⟨x₂, hq.1.1.2, rfl⟩⟩,
        ⟨⟨y₁, hq.1.2.1, rfl⟩, ⟨y₂, hq.1.2.2, rfl⟩⟩⟩, ?_⟩
      simp only [← map_add, hq.2]
    · simp

private lemma addEnergy_cubicGraph_char2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {q : ℕ} (hF_card : Fintype.card F = q) :
    let S : Finset (F × F) := Finset.univ.image (fun x : F ↦ (x, x ^ 3))
    #S = q ∧ E[S] = 3 * q ^ 2 - 2 * q := by
  intro S
  have hinj : Function.Injective (fun x : F ↦ (x, x ^ 3)) := fun x y h ↦ (Prod.ext_iff.mp h).1
  have hS_card : #S = q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hF_card]
  have h2_zero : (2 : F) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl
  have hchar2_add_self : ∀ x : F, x + x = 0 := fun x ↦ by
    rw [← two_mul x, h2_zero, zero_mul]
  have hchar2_neg : ∀ x : F, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (hchar2_add_self x)
  have hchar2_cube : ∀ x y : F, (x + y) ^ 3 = x ^ 3 + y ^ 3 + x * y * (x + y) := fun x y ↦ by
    have h3 : (3 : F) = 1 := by
      calc (3 : F) = (2 : F) + 1 := by norm_num
        _ = 1 := by rw [h2_zero, zero_add]
    calc (x + y) ^ 3 = x ^ 3 + (3 : F) * x ^ 2 * y + (3 : F) * x * y ^ 2 + y ^ 3 := by ring
      _ = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by rw [h3]; ring
      _ = x ^ 3 + y ^ 3 + x * y * (x + y) := by ring
  let T : Finset (F × F × F × F) :=
    Finset.univ.filter fun q : F × F × F × F ↦
      q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1 ^ 3 + q.2.1 ^ 3 = q.2.2.1 ^ 3 + q.2.2.2 ^ 3
  have hE_eq_T : E[S] = #T := by
    rw [Finset.addEnergy]
    refine Finset.card_bij (fun p _ ↦ (p.1.1.1, p.2.1.1, p.1.2.1, p.2.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
        true_and] at hq
      rcases hq with ⟨⟨⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, ⟨⟨y₁, rfl⟩, ⟨y₂, rfl⟩⟩⟩, hadd⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨congr_arg Prod.fst hadd, congr_arg Prod.snd hadd⟩
    · rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩ hq₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
        true_and] at hq₁ hq₂
      rcases hq₁.1 with ⟨⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, ⟨⟨y₁, rfl⟩, ⟨y₂, rfl⟩⟩⟩
      rcases hq₂.1 with ⟨⟨⟨x₁', rfl⟩, ⟨x₂', rfl⟩⟩, ⟨⟨y₁', rfl⟩, ⟨y₂', rfl⟩⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · rintro ⟨x₁, x₂, y₁, y₂⟩ hq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(((x₁, x₁ ^ 3), (y₁, y₁ ^ 3)), ((x₂, x₂ ^ 3), (y₂, y₂ ^ 3))), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨⟨⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩, ⟨⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩⟩, Prod.ext hq.1 hq.2⟩
  let Tdiag : Finset (F × F × F × F) := T.filter fun p ↦ p.1 = p.2.1
  let Toff : Finset (F × F × F × F) := T.filter fun p ↦ p.1 ≠ p.2.1
  have hT_split : #T = #Tdiag + #Toff :=
    (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun p : F × F × F × F ↦ p.1 = p.2.1)).symm
  have hTdiag_card : #Tdiag = q ^ 2 := by
    have hbij : #Tdiag = #(Finset.univ : Finset (F × F)) := by
      refine Finset.card_bij (fun p _ ↦ (p.1, p.2.2.1)) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · rintro ⟨x₁, x₂, y₁, y₂⟩ hq₁ ⟨x₁', x₂', y₁', y₂'⟩ hq₂ heq
        simp only [Tdiag, Finset.mem_filter] at hq₁ hq₂
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hx₂ : x₂ = x₁ := hq₁.2.symm
        have hx₂' : x₂' = x₁ := hq₂.2.symm
        have hy₂ : y₂ = y₁ := by
          have h0 : x₁ + x₂ = 0 := hx₂ ▸ hchar2_add_self x₁
          have hy0 : y₁ + y₂ = 0 := hq₁.1.1.symm.trans h0
          rw [← neg_eq_iff_add_eq_zero.mpr hy0, hchar2_neg]
        have hy₂' : y₂' = y₁ := by
          have h0 : x₁ + x₂' = 0 := hx₂' ▸ hchar2_add_self x₁
          have hy0 : y₁ + y₂' = 0 := hq₂.1.1.symm.trans h0
          rw [← neg_eq_iff_add_eq_zero.mpr hy0, hchar2_neg]
        rw [hx₂, hx₂', hy₂, hy₂']
      · rintro ⟨x, y⟩ _
        refine ⟨(x, x, y, y), ?_, rfl⟩
        simp only [Tdiag, T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨(hchar2_add_self x).trans (hchar2_add_self y).symm,
          (hchar2_add_self (x ^ 3)).trans (hchar2_add_self (y ^ 3)).symm⟩, trivial⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, hF_card, sq]
  have hToff_card : #Toff = 2 * (q ^ 2 - q) := by
    let P : Finset (F × F) := Finset.univ.filter fun p : F × F ↦ p.1 ≠ p.2
    have hP_card : #P = q ^ 2 - q := by
      have htot : #(Finset.univ.filter fun p : F × F ↦ p.1 = p.2) + #P =
          #(Finset.univ : Finset (F × F)) :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
          (p := fun p : F × F ↦ p.1 = p.2)
      have hdiag : #(Finset.univ.filter fun p : F × F ↦ p.1 = p.2) = q := by
        have hbij : #(Finset.univ.filter fun p : F × F ↦ p.1 = p.2) =
            #(Finset.univ : Finset F) :=
          Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab hab'
              dsimp at heq
              subst heq
              rw [← hab, ← hab'])
            (fun a _ ↦ ⟨(a, a), by simp, rfl⟩)
        rw [hbij, Finset.card_univ, hF_card]
      have huniv : #(Finset.univ : Finset (F × F)) = q ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, hF_card, sq]
      omega
    have hbij : #Toff = #(P ×ˢ (Finset.univ : Finset Bool)) := by
      symm
      refine Finset.card_bij
        (fun pb _ ↦ if pb.2 then (pb.1.1, pb.1.2, pb.1.1, pb.1.2)
          else (pb.1.1, pb.1.2, pb.1.2, pb.1.1)) ?_ ?_ ?_
      · rintro ⟨⟨x₁, x₂⟩, b⟩ hpb
        simp only [Finset.mem_product, P, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hpb
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Toff, T, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨⟨add_comm x₁ x₂, add_comm (x₁ ^ 3) (x₂ ^ 3)⟩, hpb⟩
        · simp only [↓reduceIte, Toff, T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hpb
      · rintro ⟨⟨x₁, x₂⟩, b₁⟩ hpb₁ ⟨⟨x₁', x₂'⟩, b₂⟩ hpb₂ heq
        simp only [Finset.mem_product, P, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hpb₁ hpb₂
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        · rcases heq with ⟨rfl, rfl, _, _⟩; rfl
        · rcases heq with ⟨rfl, rfl, h12, _⟩; exact absurd h12.symm hpb₁
        · rcases heq with ⟨rfl, rfl, h12, _⟩; exact absurd h12 hpb₁
        · rcases heq with ⟨rfl, rfl, _, _⟩; rfl
      · rintro ⟨x₁, x₂, y₁, y₂⟩ hq
        simp only [Toff, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨⟨hadd, hcube⟩, hne⟩
        have hs_ne : x₁ + x₂ ≠ 0 := by
          intro h0
          exact hne ((hchar2_neg x₁).symm.trans (neg_eq_iff_add_eq_zero.mpr h0))
        have hmul_eq : x₁ * x₂ = y₁ * y₂ := by
          have hc1 := hchar2_cube x₁ x₂
          have hc2 := hchar2_cube y₁ y₂
          rw [hadd] at hc1
          rw [← hcube] at hc2
          have hprod : x₁ * x₂ * (y₁ + y₂) = y₁ * y₂ * (y₁ + y₂) :=
            add_left_cancel (hc1.symm.trans hc2)
          exact mul_right_cancel₀ (hadd ▸ hs_ne) hprod
        have hquad : (y₁ - x₁) * (y₁ - x₂) = 0 := by
          calc (y₁ - x₁) * (y₁ - x₂)
              = y₁ ^ 2 - (x₁ + x₂) * y₁ + x₁ * x₂ := by ring
            _ = y₁ ^ 2 - (y₁ + y₂) * y₁ + y₁ * y₂ := by rw [hadd, hmul_eq]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hquad with hy1 | hy2
        · have hy1' : y₁ = x₁ := sub_eq_zero.mp hy1
          have hy2' : y₂ = x₂ := by
            rw [hy1'] at hadd
            exact add_left_cancel hadd.symm
          refine ⟨((x₁, x₂), true), ?_, ?_⟩
          · simp only [Finset.mem_product, P, Finset.mem_filter, Finset.mem_univ, true_and,
              and_true]
            exact hne
          · simp [hy1', hy2']
        · have hy1' : y₁ = x₂ := sub_eq_zero.mp hy2
          have hy2' : y₂ = x₁ := by
            rw [hy1', add_comm x₁ x₂] at hadd
            exact add_left_cancel hadd.symm
          refine ⟨((x₁, x₂), false), ?_, ?_⟩
          · simp only [Finset.mem_product, P, Finset.mem_filter, Finset.mem_univ, true_and,
              and_true]
            exact hne
          · simp [hy1', hy2']
    rw [hbij, Finset.card_product, hP_card, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hq_le : 2 * q ≤ 3 * q ^ 2 := by
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · norm_num
    · nlinarith
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  refine ⟨hS_card, ?_⟩
  rw [hE_eq_T, hT_split, hTdiag_card, hToff_card]
  zify [hq_sq, hq_le]
  ring

/-- Concrete non-degenerate intended-domain witness for **Section 3, Theorem **:
the $\mathrm{GF}(32)$ cubic graph $A = \{(x, x^3) : x \in \mathrm{GF}(32)\} \subseteq
\mathbb{F}_2^{10}$ satisfies $|A| = 32$, $E(A) = 3008$, and $E(A) = |A|^{2 + \eta} / 10$ for
$\eta = \log_{32}(30080) - 2 \in (0, 1)$, and satisfies the power-law bound of . -/
theorem exists_cubicGraph_witness_addEnergy_eq_rpow_div :
    ∃ (A : Finset (Fin 10 → ZMod 2)) (η : ℝ),
      A.Nonempty ∧ A ≠ Finset.univ ∧ 0 < η ∧ η < 1 ∧
      #A = 32 ∧ E[A] = 3008 ∧
      (E[A] : ℝ) = (#A : ℝ) ^ (2 + η) / ((10 : ℕ) : ℝ) ∧
      (#A : ℝ) ≤
        (128 / 3 : ℝ) ^ (1 / (1 - η)) * (#(fourierSupport (boolInd A)) : ℝ) ^ (2 / (1 - η)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 5
  have : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 32 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide)]
    norm_num
  let S : Finset (F × F) := Finset.univ.image (fun x : F ↦ (x, x ^ 3))
  have hS := addEnergy_cubicGraph_char2 hF_card
  change #S = 32 ∧ E[S] = 3 * 32 ^ 2 - 2 * 32 at hS
  have hS_card : #S = 32 := hS.1
  have hS_energy : E[S] = 3008 := by omega
  have hfin_F : Module.finrank (ZMod 2) F = 5 := GaloisField.finrank 2 (by decide)
  have hfin_FF : Module.finrank (ZMod 2) (F × F) = 10 := by
    rw [Module.finrank_prod, hfin_F]
  have hfin_vec : Module.finrank (ZMod 2) (Fin 10 → ZMod 2) = 10 :=
    Module.finrank_fin_fun (ZMod 2)
  let eLin : (F × F) ≃ₗ[ZMod 2] (Fin 10 → ZMod 2) :=
    LinearEquiv.ofFinrankEq (F × F) (Fin 10 → ZMod 2) (hfin_FF.trans hfin_vec.symm)
  let e : (F × F) ≃+ (Fin 10 → ZMod 2) := eLin.toAddEquiv
  let A : Finset (Fin 10 → ZMod 2) := S.map e.toEquiv.toEmbedding
  have hA_card : #A = 32 := by
    rw [Finset.card_map, hS_card]
  have hA_energy : E[A] = 3008 := by
    rw [addEnergy_map_addEquiv e S, hS_energy]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAnu : A ≠ Finset.univ := by
    intro huniv
    have hcard_univ : #(Finset.univ : Finset (Fin 10 → ZMod 2)) = 1024 := by
      simp [ZMod.card, Fintype.card_fin]
    rw [huniv, hcard_univ] at hA_card
    omega
  let η : ℝ := Real.logb 32 30080 - 2
  have hlog2 : (2 : ℝ) < Real.logb 32 30080 := by
    have hpow : (2 : ℝ) = Real.logb 32 ((32 : ℝ) ^ (2 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hpow]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog3 : Real.logb 32 30080 < (3 : ℝ) := by
    have hpow : (3 : ℝ) = Real.logb 32 ((32 : ℝ) ^ (3 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hpow]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hE_eq : (E[A] : ℝ) = (#A : ℝ) ^ (2 + η) / ((10 : ℕ) : ℝ) := by
    rw [hA_energy, hA_card]
    have h2eta : (2 : ℝ) + η = Real.logb 32 30080 := by dsimp [η]; ring
    rw [h2eta]
    norm_num [Real.rpow_logb (by norm_num : (0 : ℝ) < 32) (by norm_num : (32 : ℝ) ≠ 1)
      (by norm_num : (0 : ℝ) < 30080)]
  have hbound : (#A : ℝ) ≤
      (128 / 3 : ℝ) ^ (1 / (1 - η)) * (#(fourierSupport (boolInd A)) : ℝ) ^ (2 / (1 - η)) := by
    have h := card_supportFinset_le_rpow_of_addEnergy_le hη1 (isZeroOneValued_boolInd A)
    simp only [supportFinset_boolInd] at h
    exact h hE_eq.le
  exact ⟨A, η, hAne, hAnu, hη0, hη1, hA_card, hA_energy, hE_eq, hbound⟩

end NonVacuityWitnesses

end Papers.arxiv_2311_11025
