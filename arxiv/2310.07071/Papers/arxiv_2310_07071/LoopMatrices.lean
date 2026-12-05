module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2310_07071.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Papers.arxiv_2310_07071.SeqProdMatrix
import Papers.arxiv_2310_07071.Trajectories

/-!
# Sequential-Product Loop Matrices $\mathcal{M}_n$, GCD Scaling, and Prime Divisibility

This module formalizes the integral-loop matrix identities, odd-prime divisibility propagation,
common-divisor loop scaling, $p$-adic valuation balance, and determinant divisibility theorems for
$\mathcal{M}_n$ in `arXiv:2310.07071v1` under standard Lean axioms.

## Main declarations

- Matrix identities: `loopMatrixD_pow_oneCount`, `two_pow_sub_three_pow_smul_integralLoopVec`,
  `integralLoopVec_eq_smul_loopMatrixM_mulVec_threeVec`.
- Divisibility & scaling: `odd_prime_two_of_three_dvd_loop_step`,
  `odd_prime_not_dvd_succ_of_xor_dvd`, `collatzGamma_iterate_div_of_odd_dvd`,
  `startsIntegralLoopOfLength_div_of_odd_dvd`, `startsIntegralLoopOfLength_div_prime`.
- Loop GCDs & valuation balance: `loopVecGcd`, `scaledLoopPairs`, `card_scaledLoopPairs_eq_prod`,
  `loopStepGcd`, `loopStepGcd_eq_loopVecGcd`, `min_padicValNat_le_gamma`, `loopImageGcd`,
  `two_pow_sub_three_pow_mul_loopVecGcd`, `padicValNat_loop_balance`.
- Determinant divisibility & witnesses: `prime_dvd_det_loopMatrixM_of_valuation_gt`,
  `prime_dvd_det_loopMatrixM_of_mem_primeFactors`, `prime_dvd_det_loopMatrixM_of_gamma_dvd`,
  `primeFactors_loopVecGcd_subset_det_loopMatrixM`,
  `prime_two_pow_sub_three_pow_dvd_det_loopMatrixM`, `mod_gamma_prime_sharpness_remark`,
  `mod_gamma_prime_example_119_7`, `mod_gamma_example_seven`.

## Source correspondence

`Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
- `\label{exp_rule}` (`L1062`), `\label{FFF}` (`L379`), `\label{3v}` (`L1230`): matrix formulas.
- `\label{alpha}` (`L1263`), `L1298`, `\label{beta}` (`L1310`): odd-prime step & scaling.
- `L1332-1378`, `\label{delta_2}` (`L407`), `\label{delta}` (`L1362`):
  GCD scaling & valuation balance.
- `L417`, `\label{mod_gamma_prime}` (`L1385`), `L1414-1420`, `\label{mod_gamma}` (`L1508`),
  `L470`: $\det(\mathcal{M}_n)$ divisibility and witnesses.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07071

/-! ### Exponent Identity for $\mathcal{D}_n^\nu$ and Matrix Representation of $[n]$ -/

/-- For an odd integer $n$, the $\nu$-th power of $\mathcal{D}_n$ equals $2^\rho I_\nu$. -/
theorem loopMatrixD_pow_oneCount {γ n N : ℕ} (hn : Odd n) : (loopMatrixD γ n N) ^ oneCount γ n N =
    (2 : ℤ) ^ zeroCount γ n N • (1 : Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ) :=
  loopMatrixD_pow_oneCount_of_sum (sum_loopGapVec_eq_zeroCount hn)
/-- Cleared integer identity
$(2^\rho - 3^\nu) [n] = \gamma \mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$ along an integral
loop started by odd $n$. -/
theorem two_pow_sub_three_pow_smul_integralLoopVec {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N) • integralLoopVec γ n N =
      (γ : ℤ) • (loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, integralLoopVec_apply, Matrix.mulVec, dotProduct]
  set nj : ℕ := (collatzGamma γ)^[oddIndex γ n N j] n
  have hodd_j : Odd nj := odd_iterate_oddIndex γ n N j
  have hν_eq := oneCount_iterate_of_loop hloop (oddIndex γ n N j)
  have hform := integral_loop_formula_int hodd_j.pos
    (startsIntegralLoopOfLength_iterate hloop (oddIndex γ n N j))
  rw [leadingZeros_of_odd hodd_j, pow_zero, mul_one,
    zeroCount_iterate_of_loop hloop (oddIndex γ n N j), hν_eq] at hform
  have hsplit : Finset.range (oneCount γ n N) = insert 0 (Finset.Ico 1 (oneCount γ n N)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := Fin.pos j; omega
  have hmerge : (3 : ℤ) ^ (oneCount γ n N - 1) + ∑ r ∈ Finset.Ico 1 (oneCount γ n N),
      (3 : ℤ) ^ (oneCount γ n N - 1 - r) * (2 : ℤ) ^ (∑ m ∈ Finset.Icc 1 r, zeroGap γ nj N m) =
      ∑ r ∈ Finset.range (oneCount γ n N), (3 : ℤ) ^ (oneCount γ n N - 1 - r) *
        (2 : ℤ) ^ (∑ m ∈ Finset.Icc 1 r, zeroGap γ nj N m) := by
    rw [hsplit, Finset.sum_insert (by simp)]; simp
  rw [hmerge, ← Fin.sum_univ_eq_sum_range] at hform; rw [mul_comm _ (nj : ℤ), hform]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [loopMatrixM_apply, threeVec_apply, mul_comm]; congr 2
  rw [show Finset.Icc 1 k.val = Finset.Ico 1 (k.val + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt : s < oneCount γ nj N := hν_eq.symm ▸ lt_trans (Finset.mem_range.mp hs) k.isLt
  rw [Nat.add_comm 1 s, ← loopGapVec_apply γ nj N ⟨s, hs_lt⟩,
    loopGapVec_oddIndex_shift hn hloop j ⟨s, hs_lt⟩]
/-- Real matrix formula
$[n] = \frac{\gamma}{2^\rho - 3^\nu} \mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$ for odd
$n$ and odd $\gamma$. -/
theorem integralLoopVec_eq_smul_loopMatrixM_mulVec_threeVec {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) : (fun j ↦ (integralLoopVec γ n N j : ℝ)) =
      ((γ : ℝ) / ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) •
        ((loopMatrixM γ n N).map (Int.castRingHom ℝ) *ᵥ
          fun j ↦ (threeVec (oneCount γ n N) j : ℝ)) := by
  have hlt : (3 : ℝ) ^ oneCount γ n N < (2 : ℝ) ^ zeroCount γ n N := by
    exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  ext j; have hint := congrFun (two_pow_sub_three_pow_smul_integralLoopVec hn hloop) j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hint ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero_of_ne (ne_of_gt hlt)), mul_comm]
  simpa [Matrix.map_apply] using congrArg (Int.cast (R := ℝ)) hint

/-! ### Odd-Prime Divisibility Propagation and Divisor Scaling of Integral Loops -/

private lemma step_eq_nat_of_odd {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) :
    2 ^ loopGapVec γ n N j * (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n =
      3 * (collatzGamma γ)^[oddIndex γ n N j] n + γ := by
  have h := two_pow_loopGapVec_mul_integralLoopVec_succ hn hloop j
  rw [integralLoopVec_apply, integralLoopVec_apply] at h; exact_mod_cast h
/-- **Two-of-three odd-prime divisibility**: along an integral loop of odd $n$, if a prime $p > 2$
divides any two of $C_\gamma^{i_j}(n)$, $C_\gamma^{i_{(j+1) \bmod \nu}}(n)$, and $\gamma$, then $p$
divides the third. -/
theorem odd_prime_two_of_three_dvd_loop_step {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) : (p ∣ (collatzGamma γ)^[oddIndex γ n N j] n ∧ p ∣ γ →
      p ∣ (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n) ∧
    (p ∣ (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n ∧ p ∣ γ →
      p ∣ (collatzGamma γ)^[oddIndex γ n N j] n) ∧
    (p ∣ (collatzGamma γ)^[oddIndex γ n N j] n ∧ p ∣ (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n → p ∣ γ) := by
  have hp_cop2 : ∀ m : ℕ, Nat.Coprime p (2 ^ m) := fun m ↦ (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd (by decide) hd; omega).pow_right m
  have hstep := step_eq_nat_of_odd hn hloop j; refine ⟨fun ⟨hx, hγp⟩ ↦
      (hp_cop2 _).dvd_of_dvd_mul_left (hstep ▸ dvd_add (dvd_mul_of_dvd_right hx 3) hγp),
    fun ⟨hxs, hγp⟩ ↦ ?_, fun ⟨hx, hxs⟩ ↦
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hx 3)).mp (hstep ▸ dvd_mul_of_dvd_right hxs _)⟩
  by_cases hp3 : p = 3
  · subst hp3; have hν : 0 < oneCount γ n N := Fin.pos j
    let jprev : Fin (oneCount γ n N) := ⟨(j.val + oneCount γ n N - 1) % oneCount γ n N,
      Nat.mod_lt _ hν⟩
    have hprev_succ : (⟨(jprev.val + 1) % oneCount γ n N, Nat.mod_lt _ hν⟩ : Fin _) = j := by
      ext; change ((j.val + oneCount γ n N - 1) % oneCount γ n N + 1) % oneCount γ n N = j.val
      rw [Nat.mod_add_mod, show j.val + oneCount γ n N - 1 + 1 = j.val + oneCount γ n N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact (hp_cop2 _).dvd_of_dvd_mul_left
      ((hprev_succ ▸ step_eq_nat_of_odd hn hloop jprev) ▸ dvd_add (dvd_mul_right 3 _) hγp)
  · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).elim hp.ne_one hp3).dvd_of_dvd_mul_left
      ((Nat.dvd_add_left hγp).mp (hstep ▸ dvd_mul_of_dvd_right hxs _))
/-- Along an integral loop started by odd $n$, if a prime $p > 2$ divides exactly one of
$C_\gamma^{i_j}(n)$ and $\gamma$, then $p \nmid C_\gamma^{i_{(j+1) \bmod \nu}}(n)$. -/
theorem odd_prime_not_dvd_succ_of_xor_dvd {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hxor : Xor (p ∣ (collatzGamma γ)^[oddIndex γ n N j] n) (p ∣ γ)) :
    ¬ p ∣ (collatzGamma γ)^[oddIndex γ n N
      ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n := fun hxs ↦ by
  have h23 := odd_prime_two_of_three_dvd_loop_step hn hloop j hp hp2
  exact hxor.elim (fun h ↦ h.2 (h23.2.2 ⟨h.1, hxs⟩)) (fun h ↦ h.2 (h23.2.1 ⟨hxs, h.1⟩))
private lemma collatzGamma_div_of_odd_dvd {γ n d : ℕ} (hd_odd : Odd d) (hdn : d ∣ n)
    (hdγ : d ∣ γ) : collatzGamma γ n = d * collatzGamma (γ / d) (n / d) := by
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
  have hγ_eq : d * (γ / d) = γ := Nat.mul_div_cancel' hdγ
  rcases Nat.even_or_odd (n / d) with he | ho
  · rw [collatzGamma_of_even γ (hn_eq ▸ Even.mul_left he d), collatzGamma_of_even (γ / d) he]
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp he
    rw [hq, show n = 2 * (d * q) by rw [← hn_eq, hq]; ring,
      Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  · rw [collatzGamma_of_odd γ (hn_eq ▸ hd_odd.mul ho), collatzGamma_of_odd (γ / d) ho, mul_add,
      ← mul_assoc, mul_comm d 3, mul_assoc, hn_eq, hγ_eq]
/-- Scaling invariance of trajectories and parity sequences under dividing $n$ and $\gamma$ by a
common odd divisor $d$. -/
theorem collatzGamma_iterate_div_of_odd_dvd {γ n d : ℕ} (hd_odd : Odd d) (hdn : d ∣ n)
    (hdγ : d ∣ γ) (k : ℕ) : (collatzGamma γ)^[k] n = d * (collatzGamma (γ / d))^[k] (n / d) ∧
      charTraj (γ / d) (n / d) k = charTraj γ n k := by
  have hiter : (collatzGamma γ)^[k] n = d * (collatzGamma (γ / d))^[k] (n / d) := by
    induction k with
    | zero => exact (Nat.mul_div_cancel' hdn).symm
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        collatzGamma_div_of_odd_dvd hd_odd (dvd_mul_right d _) hdγ,
        Nat.mul_div_cancel_left _ hd_odd.pos]
  refine ⟨hiter, ?_⟩
  rw [charTraj_def, charTraj_def, hiter, Nat.mul_mod, Nat.odd_iff.mp hd_odd, one_mul, Nat.mod_mod]
/-- Dividing $n$ and $\gamma$ by a common odd divisor preserves `StartsIntegralLoopOfLength`. -/
theorem startsIntegralLoopOfLength_div_of_odd_dvd {γ n N d : ℕ} (hd_odd : Odd d) (hdn : d ∣ n)
    (hdγ : d ∣ γ) (hloop : StartsIntegralLoopOfLength γ n N) :
    StartsIntegralLoopOfLength (γ / d) (n / d) N := by
  obtain ⟨hN, hper, hmin⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn; rw [startsIntegralLoopOfLength_iff]
  refine ⟨hN, Nat.eq_of_mul_eq_mul_left hd_odd.pos ?_, fun i hi hlt heq ↦ hmin i hi hlt ?_⟩
  · rw [← (collatzGamma_iterate_div_of_odd_dvd hd_odd hdn hdγ N).1, hper, hn_eq]
  · rw [(collatzGamma_iterate_div_of_odd_dvd hd_odd hdn hdγ i).1, heq, hn_eq]
/-- **Prime divisor loop scaling**: if prime $p$ divides $\gcd(n, \gamma)$ for odd $\gamma, n$
starting an integral loop of minimal length $N$, then $\gamma / p$ and $n / p$ are odd and $n / p$
starts an integral loop of minimal length $N$ for $C_{\gamma / p}$. -/
theorem startsIntegralLoopOfLength_div_prime {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.gcd n γ) :
    Odd (γ / p) ∧ Odd (n / p) ∧ StartsIntegralLoopOfLength (γ / p) (n / p) N := by
  have hpn : p ∣ n := dvd_trans hp_dvd (Nat.gcd_dvd_left n γ)
  have hpγ : p ∣ γ := dvd_trans hp_dvd (Nat.gcd_dvd_right n γ)
  have hp_odd : Odd p := hp.odd_of_ne_two fun h2 ↦
    Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr (h2 ▸ hpn))
  exact ⟨(Nat.odd_mul.mp (Nat.mul_div_cancel' hpγ ▸ hγ)).2,
    (Nat.odd_mul.mp (Nat.mul_div_cancel' hpn ▸ hn)).2,
    startsIntegralLoopOfLength_div_of_odd_dvd hp_odd hpn hpγ hloop⟩

/-! ### Common-Divisor Loop Enumeration and Consecutive-Step GCDs -/

private lemma dvd_fold_gcd_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    d ∣ s.fold Nat.gcd 0 f ↔ ∀ x ∈ s, d ∣ f x := by
  classical induction s using Finset.induction_on <;> simp [Nat.dvd_gcd_iff, *]
private lemma fold_gcd_mul_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    s.fold Nat.gcd 0 (fun x ↦ c * f x) = c * s.fold Nat.gcd 0 f := by
  classical induction s using Finset.induction_on <;> simp [← Nat.gcd_mul_left, *]

/-- Greatest common divisor of all odd iterates along the length-$N$ prefix of $n$. -/
def loopVecGcd (γ n N : ℕ) : ℕ := (Finset.univ : Finset (Fin (oneCount γ n N))).fold Nat.gcd 0
  (fun j ↦ (collatzGamma γ)^[oddIndex γ n N j] n)
/-- Definitional unfolding of `loopVecGcd`. -/
theorem loopVecGcd_def (γ n N : ℕ) : loopVecGcd γ n N = (Finset.univ :
    Finset (Fin (oneCount γ n N))).fold Nat.gcd 0 (fun j ↦ (collatzGamma γ)^[oddIndex γ n N j] n) :=
  by rfl
/-- Divisibility into `loopVecGcd γ n N` is equivalent to dividing every entry of $[n]$. -/
@[simp, grind =] theorem dvd_loopVecGcd_iff (γ n N d : ℕ) :
    d ∣ loopVecGcd γ n N ↔ ∀ j : Fin (oneCount γ n N), (d : ℤ) ∣ integralLoopVec γ n N j := by
  rw [loopVecGcd_def, dvd_fold_gcd_iff]; refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · rw [integralLoopVec_apply]; exact Int.natCast_dvd_natCast.mpr (h j (Finset.mem_univ j))
  · have hj := h j; rw [integralLoopVec_apply] at hj; exact Int.natCast_dvd_natCast.mp hj
private lemma loopVecGcd_dvd_iterate {γ n N : ℕ} (j : Fin (oneCount γ n N)) :
    loopVecGcd γ n N ∣ (collatzGamma γ)^[oddIndex γ n N j] n := by
  have h := (dvd_loopVecGcd_iff γ n N _).mp dvd_rfl j
  rwa [integralLoopVec_apply, Int.natCast_dvd_natCast] at h
/-- Along any integral loop of a positive integer $n$, `loopVecGcd γ n N` is strictly positive. -/
theorem loopVecGcd_pos {γ n N : ℕ} (hn : 0 < n) (hloop : StartsIntegralLoopOfLength γ n N) :
    0 < loopVecGcd γ n N :=
  Nat.pos_of_dvd_of_pos
    (loopVecGcd_dvd_iterate ⟨0, oneCount_pos_of_startsIntegralLoopOfLength hn hloop⟩)
    (collatzGamma_iterate_pos hn _)
/-- Along any integral loop of a positive integer $n$, `loopVecGcd γ n N` is odd. -/
theorem odd_loopVecGcd {γ n N : ℕ} (hn : 0 < n) (hloop : StartsIntegralLoopOfLength γ n N) :
    Odd (loopVecGcd γ n N) :=
  Odd.of_dvd_nat
    (odd_iterate_oddIndex γ n N ⟨0, oneCount_pos_of_startsIntegralLoopOfLength hn hloop⟩)
    (loopVecGcd_dvd_iterate _)
/-- When odd $n$ starts an integral loop of length $N$, `loopVecGcd γ n N` divides $n$. -/
theorem loopVecGcd_dvd_self {γ n N : ℕ} (hn : Odd n) (hloop : StartsIntegralLoopOfLength γ n N) :
    loopVecGcd γ n N ∣ n := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  simpa [oddIndex_zero_of_odd hn hν] using loopVecGcd_dvd_iterate (γ := γ) (n := n) ⟨0, hν⟩
/-- When odd $n$ starts an integral loop of length $N$, `loopVecGcd γ n N` divides $\gamma$. -/
theorem loopVecGcd_dvd_gamma {γ n N : ℕ} (hn : Odd n) (hloop : StartsIntegralLoopOfLength γ n N) :
    loopVecGcd γ n N ∣ γ := by
  let j₀ : Fin (oneCount γ n N) := ⟨0, oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop⟩
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (loopVecGcd_dvd_iterate j₀) 3)).mp
    (step_eq_nat_of_odd hn hloop j₀ ▸ dvd_mul_of_dvd_right (loopVecGcd_dvd_iterate _) _)
/-- Maximal prime-power divisibility across $[n]$ is governed by `padicValNat p (loopVecGcd)`. -/
theorem pow_dvd_integralLoopVec_iff_le_padicValNat_loopVecGcd {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∀ j : Fin (oneCount γ n N), (p : ℤ) ^ k ∣ integralLoopVec γ n N j) ↔
      k ≤ padicValNat p (loopVecGcd γ n N) := by
  simp_rw [← Nat.cast_pow, ← dvd_loopVecGcd_iff, Nat.padicValNat_def,
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one (loopVecGcd_pos hn hloop).ne']
/-- Finite set of scaled loop pairs $(\gamma / d, n / d)$ over divisors $d$ of `loopVecGcd`. -/
def scaledLoopPairs (γ n N : ℕ) : Finset (ℕ × ℕ) :=
  (loopVecGcd γ n N).divisors.image (fun d ↦ (γ / d, n / d))
/-- Definitional unfolding of `scaledLoopPairs`. -/
theorem scaledLoopPairs_def (γ n N : ℕ) :
    scaledLoopPairs γ n N = (loopVecGcd γ n N).divisors.image (fun d ↦ (γ / d, n / d)) := by rfl
/-- Every $(\gamma', n') \in \mathrm{scaledLoopPairs}(\gamma, n, N)$ consists of odd integers with
$n'$ starting an integral loop of minimal length $N$ for $C_{\gamma'}$. -/
theorem mem_scaledLoopPairs_startsIntegralLoopOfLength {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {pair : ℕ × ℕ}
    (hmem : pair ∈ scaledLoopPairs γ n N) :
    Odd pair.1 ∧ Odd pair.2 ∧ StartsIntegralLoopOfLength pair.1 pair.2 N := by
  rw [scaledLoopPairs_def, Finset.mem_image] at hmem; obtain ⟨d, hd_mem, rfl⟩ := hmem
  have hd_dvd : d ∣ loopVecGcd γ n N := Nat.dvd_of_mem_divisors hd_mem
  have hdn : d ∣ n := dvd_trans hd_dvd (loopVecGcd_dvd_self hn hloop)
  have hdγ : d ∣ γ := dvd_trans hd_dvd (loopVecGcd_dvd_gamma hn hloop)
  exact ⟨(Nat.odd_mul.mp (Nat.mul_div_cancel' hdγ ▸ hγ)).2,
    (Nat.odd_mul.mp (Nat.mul_div_cancel' hdn ▸ hn)).2,
    startsIntegralLoopOfLength_div_of_odd_dvd (Odd.of_dvd_nat hn hdn) hdn hdγ hloop⟩
/-- **Scaled integral-loop count**: dividing out common factors of $[n]$ yields exactly
$\prod_{p \mid s} (1 + v_p(s))$ scaled loops for $s = \mathrm{loopVecGcd}(\gamma, n, N)$. -/
theorem card_scaledLoopPairs_eq_prod {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) : (scaledLoopPairs γ n N).card =
      ∏ p ∈ (loopVecGcd γ n N).primeFactors, (1 + padicValNat p (loopVecGcd γ n N)) := by
  have hs_pos : 0 < loopVecGcd γ n N := loopVecGcd_pos hn.pos hloop
  have hinj : Set.InjOn (fun d : ℕ ↦ (γ / d, n / d)) (loopVecGcd γ n N).divisors := by
    intro d₁ hd₁ d₂ hd₂ heq; have hq : n / d₁ = n / d₂ := congrArg Prod.snd heq
    have hmul₁ : d₁ * (n / d₁) = n := Nat.mul_div_cancel'
      (dvd_trans (Nat.dvd_of_mem_divisors hd₁) (loopVecGcd_dvd_self hn hloop))
    have hmul₂ : d₂ * (n / d₁) = n := hq ▸ Nat.mul_div_cancel'
      (dvd_trans (Nat.dvd_of_mem_divisors hd₂) (loopVecGcd_dvd_self hn hloop))
    have hpos_q : 0 < n / d₁ :=
      Nat.pos_of_ne_zero fun h0 ↦ hn.pos.ne' (by rw [← hmul₁, h0, mul_zero])
    exact Nat.eq_of_mul_eq_mul_right hpos_q (hmul₁.trans hmul₂.symm)
  rw [scaledLoopPairs_def, Finset.card_image_of_injOn hinj, Nat.card_divisors hs_pos.ne']
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp), ← Nat.padicValNat_def,
    Nat.add_comm]
/-- Consecutive-step GCD $s_j = \gcd(C_\gamma^{i_j}(n), C_\gamma^{i_{(j+1) \bmod \nu}}(n))$. -/
def loopStepGcd (γ n N : ℕ) (j : Fin (oneCount γ n N)) : ℕ :=
  Nat.gcd ((collatzGamma γ)^[oddIndex γ n N j] n)
    ((collatzGamma γ)^[oddIndex γ n N ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n)
/-- Definitional unfolding of `loopStepGcd`. -/
theorem loopStepGcd_def (γ n N : ℕ) (j : Fin (oneCount γ n N)) : loopStepGcd γ n N j =
    Nat.gcd ((collatzGamma γ)^[oddIndex γ n N j] n) ((collatzGamma γ)^[oddIndex γ n N
      ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n) := by rfl
/-- Every consecutive-step GCD $s_j$ equals `loopVecGcd γ n N`. -/
theorem loopStepGcd_eq_loopVecGcd {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) :
    loopStepGcd γ n N j = loopVecGcd γ n N := by
  apply Nat.dvd_antisymm
  · set d := loopStepGcd γ n N j; have hν : 0 < oneCount γ n N := Fin.pos j
    have hdx : d ∣ (collatzGamma γ)^[oddIndex γ n N j] n := Nat.gcd_dvd_left _ _
    have hds : d ∣ (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ hν⟩] n := Nat.gcd_dvd_right _ _
    have hd_cop : ∀ m : ℕ, Nat.Coprime d (2 ^ m) := fun m ↦
      (Odd.of_dvd_nat (odd_iterate_oddIndex γ n N j) hdx).coprime_two_right.pow_right m
    have hdγ : d ∣ γ := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdx 3)).mp
      (step_eq_nat_of_odd hn hloop j ▸ dvd_mul_of_dvd_right hds _)
    have hshift : ∀ r : ℕ, d ∣ (collatzGamma γ)^[oddIndex γ n N
        ⟨(j.val + r) % oneCount γ n N, Nat.mod_lt _ hν⟩] n := fun r ↦ by
      induction r with
      | zero => rwa [show (⟨(j.val + 0) % oneCount γ n N, Nat.mod_lt _ hν⟩ : Fin _) = j by
          ext; simp [Nat.mod_eq_of_lt j.isLt]]
      | succ r ih =>
        let jr : Fin (oneCount γ n N) := ⟨(j.val + r) % oneCount γ n N, Nat.mod_lt _ hν⟩
        have hd_succ := (hd_cop _).dvd_of_dvd_mul_left
          (step_eq_nat_of_odd hn hloop jr ▸ dvd_add (dvd_mul_of_dvd_right ih 3) hdγ)
        rwa [show (⟨(j.val + (r + 1)) % oneCount γ n N, Nat.mod_lt _ hν⟩ : Fin _) =
            ⟨(jr.val + 1) % oneCount γ n N, Nat.mod_lt _ hν⟩ by
          ext; change _ = ((j.val + r) % oneCount γ n N + 1) % oneCount γ n N
          rw [Nat.mod_add_mod, Nat.add_assoc]]
    rw [dvd_loopVecGcd_iff]; intro k; rw [integralLoopVec_apply, Int.natCast_dvd_natCast]
    rw [show k = ⟨(j.val + (k.val + oneCount γ n N - j.val)) % oneCount γ n N, Nat.mod_lt _ hν⟩ by
      ext; dsimp only
      rw [show j.val + (k.val + oneCount γ n N - j.val) = k.val + oneCount γ n N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]]; exact hshift _
  · rw [loopStepGcd_def]; exact Nat.dvd_gcd (loopVecGcd_dvd_iterate j) (loopVecGcd_dvd_iterate _)
/-- Every prime $p$ divides all consecutive-step GCDs $s_j$ with identical multiplicity. -/
theorem padicValNat_loopStepGcd_eq {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (p : ℕ) (j j' : Fin (oneCount γ n N)) :
    padicValNat p (loopStepGcd γ n N j) = padicValNat p (loopStepGcd γ n N j') := by
  rw [loopStepGcd_eq_loopVecGcd hn hloop j, loopStepGcd_eq_loopVecGcd hn hloop j']

/-! ### $p$-adic Valuation Bounds and Balance Identity $a - b + c - d = 0$ -/

private lemma pow_padicValNat_dvd_self (p x : ℕ) : p ^ padicValNat p x ∣ x :=
  ⟨x.divMaxPow p, by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat p x).symm⟩
private lemma padicValNat_dvd_le {p x y : ℕ} (hp : p.Prime) (hy : y ≠ 0) (hdvd : x ∣ y) :
    padicValNat p x ≤ padicValNat p y := by
  rw [Nat.padicValNat_def (n := y)]; exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hy).mp
    (dvd_trans (pow_padicValNat_dvd_self p x) hdvd)
/-- For odd $\gamma, n$ and prime $p$, $\min(v_p(n), v_p(C_\gamma(n))) \le v_p(\gamma)$. -/
theorem min_padicValNat_le_gamma {γ n p : ℕ} (hγ : Odd γ) (hn : Odd n) (hp : p.Prime) :
    min (padicValNat p n) (padicValNat p (collatzGamma γ n)) ≤ padicValNat p γ := by
  set k : ℕ := min (padicValNat p n) (padicValNat p (collatzGamma γ n))
  have hkn : p ^ k ∣ n :=
    dvd_trans (Nat.pow_dvd_pow p (min_le_left _ _)) (pow_padicValNat_dvd_self p n)
  have hkc : p ^ k ∣ 3 * n + γ := collatzGamma_of_odd γ hn ▸
    dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _)) (pow_padicValNat_dvd_self p _)
  rw [Nat.padicValNat_def]; exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hγ.pos.ne').mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right hkn 3)).mp hkc)
/-- Along an integral loop of odd $\gamma, n$, $v_p(\mathrm{loopVecGcd}) \le v_p(\gamma)$. -/
theorem padicValNat_loopVecGcd_le_gamma {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime) :
    padicValNat p (loopVecGcd γ n N) ≤ padicValNat p γ :=
  padicValNat_dvd_le hp hγ.pos.ne' (loopVecGcd_dvd_gamma hn hloop)
/-- GCD of the absolute entries of $\mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$. -/
def loopImageGcd (γ n N : ℕ) : ℕ := (Finset.univ : Finset (Fin (oneCount γ n N))).fold Nat.gcd 0
  (fun j ↦ ((loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j).natAbs)
/-- Definitional unfolding of `loopImageGcd`. -/
theorem loopImageGcd_def (γ n N : ℕ) : loopImageGcd γ n N =
    (Finset.univ : Finset (Fin (oneCount γ n N))).fold Nat.gcd 0
      (fun j ↦ ((loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j).natAbs) := by rfl

/-- Every coordinate of $\mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$ is strictly positive. -/
theorem loopMatrixM_mulVec_threeVec_pos {γ n N : ℕ} (j : Fin (oneCount γ n N)) :
    0 < (loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j := by
  rw [Matrix.mulVec, dotProduct]; refine Finset.sum_pos (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j⟩
  rw [loopMatrixM_apply, threeVec_apply]; positivity

/-- Divisibility into `loopImageGcd` is equivalent to dividing every coordinate of
$\mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$. -/
@[simp, grind =] theorem dvd_loopImageGcd_iff (γ n N d : ℕ) : d ∣ loopImageGcd γ n N ↔
    ∀ j : Fin (oneCount γ n N), (d : ℤ) ∣ (loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j := by
  rw [loopImageGcd_def, dvd_fold_gcd_iff]
  exact ⟨fun h j ↦ Int.natCast_dvd.mpr (h j (Finset.mem_univ j)),
    fun h j _ ↦ Int.natCast_dvd.mp (h j)⟩

/-- Along any integral loop of positive $n$, `loopImageGcd γ n N` is strictly positive. -/
theorem loopImageGcd_pos {γ n N : ℕ} (hn : 0 < n) (hloop : StartsIntegralLoopOfLength γ n N) :
    0 < loopImageGcd γ n N := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn hloop; exact Nat.pos_of_dvd_of_pos
    (Int.natCast_dvd.mp ((dvd_loopImageGcd_iff γ n N _).mp dvd_rfl ⟨0, hν⟩))
    (Int.natAbs_pos.mpr (loopMatrixM_mulVec_threeVec_pos ⟨0, hν⟩).ne')

/-- Maximal prime-power divisibility across $\mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$ is
governed by `padicValNat p (loopImageGcd)`. -/
theorem pow_dvd_loopMatrixM_mulVec_threeVec_iff_le_padicValNat {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∀ j : Fin (oneCount γ n N),
        (p : ℤ) ^ k ∣ (loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j) ↔
      k ≤ padicValNat p (loopImageGcd γ n N) := by
  simp_rw [← Nat.cast_pow, ← dvd_loopImageGcd_iff, Nat.padicValNat_def,
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one (loopImageGcd_pos hn hloop).ne']

/-- Natural-number GCD identity $(2^\rho - 3^\nu) \, \mathrm{loopVecGcd}(\gamma, n, N) =
\gamma \, \mathrm{loopImageGcd}(\gamma, n, N)$. -/
theorem two_pow_sub_three_pow_mul_loopVecGcd {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (2 ^ zeroCount γ n N - 3 ^ oneCount γ n N) * loopVecGcd γ n N = γ * loopImageGcd γ n N := by
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  rw [loopVecGcd_def, loopImageGcd_def, ← fold_gcd_mul_left, ← fold_gcd_mul_left]
  refine congrArg ((Finset.univ : Finset (Fin (oneCount γ n N))).fold Nat.gcd 0)
    (funext fun j ↦ ?_)
  have hint := congrFun (two_pow_sub_three_pow_smul_integralLoopVec hn hloop) j
  simp only [Pi.smul_apply, smul_eq_mul, integralLoopVec_apply] at hint
  have hcast : (((2 ^ zeroCount γ n N - 3 ^ oneCount γ n N) *
        (collatzGamma γ)^[oddIndex γ n N j] n : ℕ) : ℤ) =
      ((γ * ((loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul,
      Int.natAbs_of_nonneg (loopMatrixM_mulVec_threeVec_pos j).le]; simpa using hint
  exact Int.ofNat.inj hcast

/-- **$p$-adic valuation balance**: for every prime $p$, let $a = v_p(\mathrm{loopVecGcd})$,
$b = v_p(\gamma)$, $c = v_p(2^\rho - 3^\nu)$, and $d = v_p(\mathrm{loopImageGcd})$; then
$a - b + c - d = 0$. -/
theorem padicValNat_loop_balance {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime) :
    (padicValNat p (loopVecGcd γ n N) : ℤ) - (padicValNat p γ : ℤ) +
      (padicValNat p (2 ^ zeroCount γ n N - 3 ^ oneCount γ n N) : ℤ) -
      (padicValNat p (loopImageGcd γ n N) : ℤ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  have hprod := congrArg (multiplicity p) (two_pow_sub_three_pow_mul_loopVecGcd hγ hn hloop)
  rw [Nat.multiplicity_mul (Nat.sub_pos_of_lt hlt).ne' (loopVecGcd_pos hn.pos hloop).ne',
    Nat.multiplicity_mul hγ.pos.ne' (loopImageGcd_pos hn.pos hloop).ne'] at hprod
  simp only [Nat.padicValNat_def]; omega

/-! ### Prime Divisibility Theorems for $\det(\mathcal{M}_n)$ and Concrete Witnesses -/

private lemma prime_dvd_det_loopMatrixM_of_dvd_mulVec_threeVec {γ n N : ℕ}
    (hν : 0 < oneCount γ n N) {p : ℕ} (hp : p.Prime) (hdvd : ∀ j : Fin (oneCount γ n N),
      (p : ℤ) ∣ (loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) j) :
    (p : ℤ) ∣ (loopMatrixM γ n N).det := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p); set Mp := (loopMatrixM γ n N).map φ
  set vp : Fin (oneCount γ n N) → ZMod p := fun j ↦ φ (threeVec (oneCount γ n N) j)
  have hvp_ne : vp ≠ 0 := fun h0 ↦ by
    have hj := congrFun h0 ⟨oneCount γ n N - 1, Nat.sub_lt hν Nat.one_pos⟩
    simp only [vp, threeVec_apply, Nat.sub_self, pow_zero, map_one, Pi.zero_apply] at hj
    exact one_ne_zero hj
  have hMvp : Mp *ᵥ vp = 0 := by
    ext i; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hmap : ∑ j : Fin (oneCount γ n N), Mp i j * vp j =
        φ ((loopMatrixM γ n N *ᵥ threeVec (oneCount γ n N)) i) := by
      simp [Mp, vp, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hmap]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdvd i)
  have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨vp, hvp_ne, hMvp⟩
  have hdet_cast : ((loopMatrixM γ n N).det : ZMod p) = 0 := by
    simpa [Mp, φ] using (φ.map_det (loopMatrixM γ n N)).trans hdet0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdet_cast

/-- **Valuation criterion for $\det(\mathcal{M}_n) \equiv 0 \pmod p$**: if
$v_p(\gamma) - v_p(\mathrm{loopVecGcd}(\gamma, n, N)) < v_p(2^\rho - 3^\nu)$, then $p$ divides
$\det(\mathcal{M}_n)$. -/
theorem prime_dvd_det_loopMatrixM_of_valuation_gt {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ} (hp : p.Prime)
    (hval : (padicValNat p γ : ℤ) - (padicValNat p (loopVecGcd γ n N) : ℤ) <
      (padicValNat p (2 ^ zeroCount γ n N - 3 ^ oneCount γ n N) : ℤ)) :
    (p : ℤ) ∣ (loopMatrixM γ n N).det := by
  have hbal := padicValNat_loop_balance hγ hn hloop hp
  have hdvd_vec :=
    (pow_dvd_loopMatrixM_mulVec_threeVec_iff_le_padicValNat hn.pos hloop hp 1).mpr (by omega)
  simp only [pow_one] at hdvd_vec; exact prime_dvd_det_loopMatrixM_of_dvd_mulVec_threeVec
    (oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop) hp hdvd_vec

/-- Congruence specialization of `prime_dvd_det_loopMatrixM_of_valuation_gt` to a prime factor $p$
of $[n]$, yielding $\det(\mathcal{M}_n) \equiv 0 \pmod p$. -/
theorem prime_dvd_det_loopMatrixM_of_mem_primeFactors {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {p : ℕ}
    (hp_mem : p ∈ (loopVecGcd γ n N).primeFactors)
    (hval : (padicValNat p γ : ℤ) - (padicValNat p (loopVecGcd γ n N) : ℤ) <
      (padicValNat p (2 ^ zeroCount γ n N - 3 ^ oneCount γ n N) : ℤ)) :
    (loopMatrixM γ n N).det ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (prime_dvd_det_loopMatrixM_of_valuation_gt hγ hn hloop
    (Nat.prime_of_mem_primeFactors hp_mem) hval)

/-- When $\gamma \mid (2^\rho - 3^\nu)$ along an integral loop of odd $n$ and odd $\gamma$, every
prime dividing all components of $[n]$ divides $\det(\mathcal{M}_n)$. -/
theorem prime_dvd_det_loopMatrixM_of_gamma_dvd {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hγ_dvd : (γ : ℤ) ∣ ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N)) {p : ℕ}
    (hp : p.Prime) (hp_vec : ∀ j : Fin (oneCount γ n N), (p : ℤ) ∣ integralLoopVec γ n N j) :
    (p : ℤ) ∣ (loopMatrixM γ n N).det := by
  obtain ⟨q, hq⟩ := hγ_dvd; have hγ_ne : (γ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hγ.pos.ne'
  refine prime_dvd_det_loopMatrixM_of_dvd_mulVec_threeVec
    (oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop) hp fun j ↦ ?_
  have hint := congrFun (two_pow_sub_three_pow_smul_integralLoopVec hn hloop) j
  simp only [Pi.smul_apply, smul_eq_mul] at hint; rw [hq, mul_assoc] at hint
  exact (mul_left_cancel₀ hγ_ne hint) ▸ dvd_mul_of_dvd_right (hp_vec j) q

/-- If $\mathcal{M}_n$ is invertible over $\mathbb{C}$ and $\gamma \mid (2^\rho - 3^\nu)$, then
$|\det(\mathcal{M}_n)|$ contains every prime factor of `loopVecGcd γ n N`. -/
theorem primeFactors_loopVecGcd_subset_det_loopMatrixM {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hunit : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hγ_dvd : (γ : ℤ) ∣ ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N)) :
    (loopVecGcd γ n N).primeFactors ⊆ (loopMatrixM γ n N).det.natAbs.primeFactors := by
  have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hdet_cast : ((loopMatrixM γ n N).map (Int.castRingHom ℂ)).det =
      ((loopMatrixM γ n N).det : ℂ) := ((Int.castRingHom ℂ).map_det _).symm
  have hdet_ne : (loopMatrixM γ n N).det ≠ 0 := fun h0 ↦
    hdet_unit.ne_zero (by rw [hdet_cast, h0, Int.cast_zero])
  intro p hp_mem; have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_det := prime_dvd_det_loopMatrixM_of_gamma_dvd hγ hn hloop hγ_dvd hp
    ((dvd_loopVecGcd_iff γ n N p).mp (Nat.dvd_of_mem_primeFactors hp_mem))
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hp_det, Int.natAbs_ne_zero.mpr hdet_ne⟩

/-- **Prime $(2^\rho - 3^\nu)$ determinant divisibility**: if $n$ and $\gamma$ are odd, $n$ starts
an integral loop of minimal length $N$, $2^\rho - 3^\nu$ is prime, and $\gamma$ divides every
component of $[n]$, then $(2^\rho - 3^\nu) \mid \det(\mathcal{M}_n)$. -/
theorem prime_two_pow_sub_three_pow_dvd_det_loopMatrixM {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hprime : (2 ^ zeroCount γ n N - 3 ^ oneCount γ n N).Prime)
    (hγ_vec : ∀ j : Fin (oneCount γ n N), (γ : ℤ) ∣ integralLoopVec γ n N j) :
    ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N) ∣ (loopMatrixM γ n N).det := by
  set p : ℕ := 2 ^ zeroCount γ n N - 3 ^ oneCount γ n N
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  have hp_cast : (p : ℤ) = (2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N := by
    dsimp [p]; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  rw [← hp_cast]; have hγ_ne : (γ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hγ.pos.ne'
  refine prime_dvd_det_loopMatrixM_of_dvd_mulVec_threeVec
    (oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop) hprime fun j ↦ ?_
  obtain ⟨qj, hqj⟩ := hγ_vec j
  have hint := congrFun (two_pow_sub_three_pow_smul_integralLoopVec hn hloop) j
  simp only [Pi.smul_apply, smul_eq_mul] at hint
  rw [← hp_cast, hqj, ← mul_assoc, mul_comm (p : ℤ) (γ : ℤ), mul_assoc] at hint
  exact (mul_left_cancel₀ hγ_ne hint) ▸ dvd_mul_right (p : ℤ) qj

private lemma padicValNat_eq_of_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ^ k ∣ n)
    (hnd : ¬ p ^ (k + 1) ∣ n) : padicValNat p n = k := by
  have h1 := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn).mp hd
  have h2 := mt (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn).mpr hnd
  rw [Nat.padicValNat_def]; omega
private lemma iter_div_two_pow {γ n m : ℕ} : ∀ {k x : ℕ}, (collatzGamma γ)^[k] n = 2 ^ m * x →
    (collatzGamma γ)^[k + m] n = x ∧ ∀ r < m, (collatzGamma γ)^[k + r] n = 2 ^ (m - r) * x := by
  induction m with
  | zero => intro k x hk; rw [pow_zero, one_mul] at hk
            exact ⟨by simpa using hk, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro k x hk
    have hev : Even (2 ^ (m + 1) * x) := ⟨2 ^ m * x, by rw [pow_succ', mul_assoc, two_mul]⟩
    have hk1 : (collatzGamma γ)^[k + 1] n = 2 ^ m * x := by
      rw [Function.iterate_succ_apply', hk, collatzGamma_of_even γ hev,
        show 2 ^ (m + 1) * x = 2 * (2 ^ m * x) by rw [pow_succ', mul_assoc],
        Nat.mul_div_cancel_left _ (by decide)]
    obtain ⟨hend, hmid⟩ := ih hk1
    refine ⟨by rwa [show k + (m + 1) = k + 1 + m by omega], fun r hr ↦ ?_⟩
    rcases r with _ | r
    · simpa using hk
    · rw [show k + (r + 1) = k + 1 + r by omega, hmid r (by omega), Nat.succ_sub_succ]
private lemma even_and_gt_of_two_pow_mul {a n x : ℕ} (ha : 1 ≤ a) (hx : n ≤ x) (hn : 0 < n) :
    Even (2 ^ a * x) ∧ n < 2 ^ a * x := by
  have hpow : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  refine ⟨⟨2 ^ (a - 1) * x, ?_⟩, by nlinarith⟩
  rw [← two_mul, ← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]
private lemma one_odd_loop_data {γ n m : ℕ} (hn : Odd n) (hm : 0 < m)
    (hstep : 3 * n + γ = 2 ^ m * n) : StartsIntegralLoopOfLength γ n (1 + m) ∧
      oneCount γ n (1 + m) = 1 ∧ zeroCount γ n (1 + m) = m ∧ loopVecGcd γ n (1 + m) = n ∧
      (loopMatrixM γ n (1 + m)).det = 1 := by
  have hi1 : (collatzGamma γ)^[1] n = 2 ^ m * n := by
    rw [Function.iterate_one, collatzGamma_of_odd γ hn, hstep]
  obtain ⟨hend, hmid⟩ := iter_div_two_pow hi1
  have hmid' : ∀ i, 0 < i → i < 1 + m → Even ((collatzGamma γ)^[i] n) ∧
      n < (collatzGamma γ)^[i] n := fun i hi hlt ↦ by
    rw [show i = 1 + (i - 1) by omega, hmid (i - 1) (by omega)]
    exact even_and_gt_of_two_pow_mul (by omega) le_rfl hn.pos
  have hloop : StartsIntegralLoopOfLength γ n (1 + m) :=
    (startsIntegralLoopOfLength_iff ..).mpr ⟨by omega, hend, fun i hi hlt ↦ (hmid' i hi hlt).2.ne'⟩
  have hset : oneIndicesFinset γ n (1 + m) = {0} := by
    ext i; rw [mem_oneIndicesFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, hct⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨by omega, (charTraj_eq_one_iff γ n 0).mpr hn⟩⟩
    by_contra hi0; exact Nat.not_even_iff_odd.mpr ((charTraj_eq_one_iff γ n i).mp hct)
      (hmid' i (by omega) hlt).1
  have hone : oneCount γ n (1 + m) = 1 := by rw [oneCount_def, hset]; rfl
  have hzero : zeroCount γ n (1 + m) = m := by have := zeroCount_add_oneCount γ n (1 + m); omega
  have hgcd : loopVecGcd γ n (1 + m) = n := Nat.dvd_antisymm
    (loopVecGcd_dvd_self hn hloop) ((dvd_loopVecGcd_iff ..).mpr fun j ↦ by
      rw [show j = ⟨0, by omega⟩ by ext; have := j.isLt; omega, integralLoopVec_apply,
        oddIndex_zero_of_odd hn (by omega), Function.iterate_zero_apply])
  have hdet : (loopMatrixM γ n (1 + m)).det = 1 := by
    rw [← Matrix.det_reindex_self (finCongr hone) (loopMatrixM γ n (1 + m)), Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    exact loopMatrixM_col_zero γ n (1 + m) _ (by omega)
  exact ⟨hloop, hone, hzero, hgcd, hdet⟩
private lemma two_odd_zero_three_data {γ n x m : ℕ} (hn : Odd n) (hx : Odd x) (hm : 0 < m)
    (hstep1 : 3 * n + γ = 4 * x) (hstep2 : 3 * x + γ = 2 ^ m * n) :
    (collatzGamma γ)^[4 + m] n = n ∧ oneCount γ n (4 + m) = 2 ∧ zeroCount γ n (4 + m) = 2 + m ∧
      (∀ j : Fin (oneCount γ n (4 + m)), integralLoopVec γ n (4 + m) j =
        if j.val = 0 then (n : ℤ) else (x : ℤ)) ∧
      (loopMatrixM γ n (4 + m)).det = (2 : ℤ) ^ m - 4 ∧
      (n < x → StartsIntegralLoopOfLength γ n (4 + m)) := by
  have hi1 : (collatzGamma γ)^[1] n = 2 ^ 2 * x := by
    rw [Function.iterate_one, collatzGamma_of_odd γ hn, hstep1]; ring
  obtain ⟨hi3, hmid1⟩ := iter_div_two_pow hi1
  have hi4 : (collatzGamma γ)^[4] n = 2 ^ m * n := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', hi3,
      collatzGamma_of_odd γ hx, hstep2]
  obtain ⟨hend, hmid2⟩ := iter_div_two_pow hi4
  have hev_not03 : ∀ i, i < 4 + m → i ≠ 0 → i ≠ 3 → Even ((collatzGamma γ)^[i] n) ∧
      (n ≤ x → n < (collatzGamma γ)^[i] n) := fun i hlt h0 h3 ↦ by
    by_cases hi3_lt : i < 3
    · rw [show i = 1 + (i - 1) by omega, hmid1 (i - 1) (by omega)]
      exact ⟨(even_and_gt_of_two_pow_mul (by omega) le_rfl hx.pos).1, fun hnx ↦
        (even_and_gt_of_two_pow_mul (by omega) hnx hn.pos).2⟩
    · rw [show i = 4 + (i - 4) by omega, hmid2 (i - 4) (by omega)]
      exact ⟨(even_and_gt_of_two_pow_mul (by omega) le_rfl hn.pos).1, fun _ ↦
        (even_and_gt_of_two_pow_mul (by omega) le_rfl hn.pos).2⟩
  have hset : oneIndicesFinset γ n (4 + m) = {0, 3} := by
    ext i; rw [mem_oneIndicesFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, hct⟩ ↦ ?_, fun hmem ↦ hmem.elim
      (fun h ↦ h ▸ ⟨by omega, (charTraj_eq_one_iff γ n 0).mpr hn⟩)
      (fun h ↦ h ▸ ⟨by omega, (charTraj_eq_one_iff γ n 3).mpr (hi3 ▸ hx)⟩)⟩
    by_contra hne; exact Nat.not_even_iff_odd.mpr ((charTraj_eq_one_iff γ n i).mp hct)
      (hev_not03 i hlt (fun h0 ↦ hne (Or.inl h0)) (fun h3 ↦ hne (Or.inr h3))).1
  have hone : oneCount γ n (4 + m) = 2 := by rw [oneCount_def, hset]; decide
  have hzero : zeroCount γ n (4 + m) = 2 + m := by have := zeroCount_add_oneCount γ n (4 + m); omega
  have hidx0 : oddIndex γ n (4 + m) ⟨0, by omega⟩ = 0 := oddIndex_zero_of_odd hn (by omega)
  have hidx1 : oddIndex γ n (4 + m) ⟨1, by omega⟩ = 3 := by
    have hmem : oddIndex γ n (4 + m) ⟨1, by omega⟩ ∈ oneIndicesFinset γ n (4 + m) :=
      oddIndex_def γ n (4 + m) ⟨1, by omega⟩ ▸ Finset.orderEmbOfFin_mem _ _ _
    have hgt : 0 < oddIndex γ n (4 + m) ⟨1, by omega⟩ :=
      hidx0 ▸ oddIndex_strictMono γ n (4 + m) (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  have hvec : ∀ j : Fin (oneCount γ n (4 + m)), integralLoopVec γ n (4 + m) j =
      if j.val = 0 then (n : ℤ) else (x : ℤ) := fun j ↦ by
    rcases (show j.val = 0 ∨ j.val = 1 by have := j.isLt; omega) with hj | hj
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, integralLoopVec_apply, hidx0]; simp
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj, integralLoopVec_apply, hidx1, hi3]; simp
  have hg0 : loopGapVec γ n (4 + m) ⟨0, by omega⟩ = 2 := by
    rw [loopGapVec_apply]; change zeroGap γ n (4 + m) 1 = 2
    rw [zeroGap_eq_oddIndex_sub (by decide) (by omega), hidx1, hidx0]
  have hg1 : loopGapVec γ n (4 + m) ⟨1, by omega⟩ = m := by
    rw [loopGapVec_apply]; change zeroGap γ n (4 + m) 2 = m
    have h := zeroGap_oneCount_eq_sub (γ := γ) (n := n) (N := 4 + m) (by omega)
    have hfin : (⟨oneCount γ n (4 + m) - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :
        Fin (oneCount γ n (4 + m))) = ⟨1, by omega⟩ := Fin.ext (by simp [hone])
    rw [show (2 : ℕ) = oneCount γ n (4 + m) from hone.symm, h, hfin, hidx1]; simp
  have hdet : (loopMatrixM γ n (4 + m)).det = (2 : ℤ) ^ m - 4 := by
    rw [← Matrix.det_reindex_self (finCongr hone) (loopMatrixM γ n (4 + m)), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    rw [show Fin.cast hone.symm 0 = ⟨0, by omega⟩ from rfl,
      show Fin.cast hone.symm 1 = ⟨1, by omega⟩ from rfl, loopMatrixM_col_zero γ n (4 + m) _
        (by omega), loopMatrixM_col_zero γ n (4 + m) _ (by omega), loopMatrixM_apply,
      loopMatrixM_apply]; simp only [Finset.range_one, Finset.sum_singleton, add_zero, one_mul,
      mul_one]; rw [show (⟨0 % oneCount γ n (4 + m), Nat.mod_lt _ (by omega)⟩ : Fin _) =
        ⟨0, by omega⟩ by ext; simp [hone], show (⟨1 % oneCount γ n (4 + m), Nat.mod_lt _
          (by omega)⟩ : Fin _) = ⟨1, by omega⟩ by ext; simp [hone], hg1, hg0]; ring
  refine ⟨hend, hone, hzero, hvec, hdet, fun hnx ↦ (startsIntegralLoopOfLength_iff ..).mpr
    ⟨by omega, hend, fun i hi hlt ↦ ?_⟩⟩; by_cases hi3_eq : i = 3
  · rw [hi3_eq, hi3]; exact hnx.ne'
  · exact ((hev_not03 i hlt hi.ne' hi3_eq).2 hnx.le).ne'
/-- **Sharpness of $c > b - a$**: on $(\gamma = 625, n = 5, N = 8, p = 5)$, $n = 5$ starts an
integral loop of minimal length $8$ with $\nu = 1$, $\rho = 7$, $a = 1$, $b = 4$, and $c = 3$, so
$c = b - a$, while $\det(\mathcal{M}_5) = 1 \not\equiv 0 \pmod 5$. -/
theorem mod_gamma_prime_sharpness_remark :
    StartsIntegralLoopOfLength 625 5 8 ∧ oneCount 625 5 8 = 1 ∧ zeroCount 625 5 8 = 7 ∧
    padicValNat 5 (loopVecGcd 625 5 8) = 1 ∧ padicValNat 5 625 = 4 ∧
    padicValNat 5 (2 ^ zeroCount 625 5 8 - 3 ^ oneCount 625 5 8) = 3 ∧
    (loopMatrixM 625 5 8).det = 1 ∧ ¬ (5 : ℤ) ∣ (loopMatrixM 625 5 8).det := by
  obtain ⟨hloop, hone, hzero, hgcd, hdet⟩ :=
    one_odd_loop_data (γ := 625) (n := 5) (m := 7) (by decide) (by decide) (by decide)
  exact ⟨hloop, hone, hzero, by
    rw [hgcd]; exact padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide),
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide), by
    rw [hzero, hone]; exact padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide),
    hdet, by rw [hdet]; decide⟩
/-- Non-vacuity witness on $(\gamma = 119, n = 7, N = 9, p = 7)$: $n = 7$ starts an integral loop
of minimal length $9$ with $\nu = 2$, $\rho = 7$, $2^\rho - 3^\nu = 119 = \gamma$, $a = b = c = 1$
($b - a < c$), invertible $\mathcal{M}_7$ over $\mathbb{C}$ ($\det(\mathcal{M}_7) = 28$), and
$7 \in \mathrm{primeFactors}(|\det(\mathcal{M}_7)|)$. -/
theorem mod_gamma_prime_example_119_7 :
    StartsIntegralLoopOfLength 119 7 9 ∧ 7 ∈ (loopVecGcd 119 7 9).primeFactors ∧
    (padicValNat 7 119 : ℤ) - (padicValNat 7 (loopVecGcd 119 7 9) : ℤ) <
      (padicValNat 7 (2 ^ zeroCount 119 7 9 - 3 ^ oneCount 119 7 9) : ℤ) ∧
    (119 : ℤ) ∣ ((2 : ℤ) ^ zeroCount 119 7 9 - (3 : ℤ) ^ oneCount 119 7 9) ∧
    IsUnit ((loopMatrixM 119 7 9).map (Int.castRingHom ℂ)) ∧ (loopMatrixM 119 7 9).det = 28 ∧
    7 ∈ (loopMatrixM 119 7 9).det.natAbs.primeFactors := by
  obtain ⟨_, hone, hzero, hvec, hdet_raw, hloop_fn⟩ := two_odd_zero_three_data (γ := 119) (n := 7)
    (x := 35) (m := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hloop := hloop_fn (by decide)
  have hdet : (loopMatrixM 119 7 9).det = 28 := by rw [hdet_raw]; norm_num
  have hvec_gcd : loopVecGcd 119 7 9 = 7 := Nat.dvd_antisymm
    (loopVecGcd_dvd_self (by decide) hloop) ((dvd_loopVecGcd_iff ..).mpr fun j ↦ by
      rw [hvec j]; split_ifs <;> decide)
  have hunit : IsUnit ((loopMatrixM 119 7 9).map (Int.castRingHom ℂ)) := by
    have hmap : ((loopMatrixM 119 7 9).map (Int.castRingHom ℂ)).det =
        ((loopMatrixM 119 7 9).det : ℂ) := ((Int.castRingHom ℂ).map_det _).symm
    rw [Matrix.isUnit_iff_isUnit_det, hmap, hdet]; exact IsUnit.mk0 (28 : ℂ) (by norm_num)
  have h7_mem : 7 ∈ (loopVecGcd 119 7 9).primeFactors := by
    rw [hvec_gcd]; exact Nat.mem_primeFactors.mpr ⟨by decide, dvd_rfl, by decide⟩
  have hb : padicValNat 7 119 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have ha : padicValNat 7 (loopVecGcd 119 7 9) = 1 := by
    rw [hvec_gcd]; exact padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hc : padicValNat 7 (2 ^ zeroCount 119 7 9 - 3 ^ oneCount 119 7 9) = 1 := by
    rw [hzero, hone, show 2 ^ 7 - 3 ^ 2 = 119 by decide]; exact hb
  have hγ_dvd : (119 : ℤ) ∣ ((2 : ℤ) ^ zeroCount 119 7 9 - (3 : ℤ) ^ oneCount 119 7 9) := by
    rw [hzero, hone]; decide
  exact ⟨hloop, h7_mem, by omega, hγ_dvd, hunit, hdet,
    primeFactors_loopVecGcd_subset_det_loopMatrixM (by decide) (by decide) hloop hunit hγ_dvd
      h7_mem⟩
/-- Worked example on $(\gamma = 7, n = 7)$: $n = 7$ starts an integral loop of minimal length $3$
($\nu = 1, \rho = 2$), while on its doubled period $N = 6$ ($\nu = 2, \rho = 4$) we have
$(2^4 - 3^2) = 7$ prime, $7 \mid [7]_j$ for all $j$, and $\det(\mathcal{M}_7) = 0$. -/
theorem mod_gamma_example_seven : StartsIntegralLoopOfLength 7 7 3 ∧ (collatzGamma 7)^[6] 7 = 7 ∧
    oneCount 7 7 6 = 2 ∧ zeroCount 7 7 6 = 4 ∧ (2 ^ zeroCount 7 7 6 - 3 ^ oneCount 7 7 6).Prime ∧
    (∀ j : Fin (oneCount 7 7 6), (7 : ℤ) ∣ integralLoopVec 7 7 6 j) ∧
    (loopMatrixM 7 7 6).det = 0 ∧ (7 : ℤ) ∣ (loopMatrixM 7 7 6).det := by
  obtain ⟨hloop3, _, _, _, _⟩ :=
    one_odd_loop_data (γ := 7) (n := 7) (m := 2) (by decide) (by decide) (by decide)
  obtain ⟨hi6, hone6, hzero6, hvec6_eq, hdet6_raw, _⟩ := two_odd_zero_three_data (γ := 7) (n := 7)
    (x := 7) (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdet6 : (loopMatrixM 7 7 6).det = 0 := by rw [hdet6_raw]; norm_num
  exact ⟨hloop3, hi6, hone6, hzero6, by rw [hzero6, hone6]; decide, fun j ↦ by
      rw [hvec6_eq j]; split_ifs <;> decide, hdet6, hdet6 ▸ dvd_zero (7 : ℤ)⟩
end Papers.arxiv_2310_07071
