module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, Branislav M. Popovic,
   "Permutation Polynomial Interleaved Zadoff-Chu Sequences", arXiv:2306.15945,
   https://arxiv.org/abs/2306.15945. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import Papers.arxiv_2306_15945.QuadraticPermPoly

/-!
# Uniqueness of QPP-Interleaved Zadoff–Chu Sequences and GCL Modulation Structure

This module formalizes Sections III-B and III-C (lines 262–330) of Fredrik Berggren and
Branislav M. Popović, *Permutation Polynomial Interleaved Zadoff-Chu Sequences* (IEEE Trans. Inf.
Theory, 2024; arXiv:2306.15945):

1. **Interleaved Zadoff–Chu sequences and central-symmetry non-uniqueness (Section III-B)**:
   the interleaved sequence `ZMod.interleavedZadoffChu` ($y[k] = x[\pi[k]]$,
   Eq. `\label{eq:zcinter}`), central reflection symmetry transfer at $q = 0$
   (`ZMod.interleavedZadoffChu_neg_poly_of_even`,
   `ZMod.interleavedZadoffChu_neg_one_sub_poly_of_odd`), and Example 2 on $N = 8$ showing that the
   distinct irreducible QPPs $2k^2 + k$ and $2k^2 + 3k \pmod 8$ satisfy
   $\pi_0(k)^2 \equiv \pi_1(k)^2 \pmod 8$ (and $\pmod{16}$) and generate identical interleaved
   sequences at $q = 0$ for every root $u \in \mathbb{Z}$, while separating at $q = 1$.
2. **Equivalence to basic-manipulated Zadoff–Chu sequences**:
   `ZMod.IsBasicManipulatedZC`, bounded-versus-unbounded parameter equivalences, full analytic proof
   of Example 3 on $N = 8$ (classifying all $12$ constant-free QPPs, proving the $4$ reducible QPPs
   $f_2 = 4$ reduce to basic-manipulated Zadoff–Chu sequences, and proving via a second-difference
   phase invariant that none of the $8$ irreducible QPPs $f_2 \in \{2, 6\}$,
   $f_1 \in \{1, 3, 5, 7\}$ can be obtained from basic operations for any coprime root $u_1$), the
   authors' odd prime-power uniqueness conjecture (`ZMod.PrimePowerQPPUniquenessConjecture`), and
   the analytic proof that at $N = 9 = 3^2$ every QPP-interleaved Zadoff–Chu sequence collapses to a
   basic-manipulated Zadoff–Chu sequence (`ZMod.isBasicManipulatedZC_nine_of_isQuadraticPermPoly`).
3. **Relation to Generalized Chirp-Like (GCL) sequences, repaired phase formulas, and Example 4
   (Section III-C)**:
   the GCL modulation sequence `ZMod.qppModulationSeq` ($w[k] = x[\pi[k]]\,x^*[k]$,
   Eqs. `\label{eq:gcl}` and `\label{eq:mods}`), sharp repaired closed-form phase expansions for
   `\label{eq:wmod}` and `\label{eq:wperiodt}` paired with concrete counterexamples to the printed
   expressions on genuine irreducible QPPs ($N = 9$ and $N = 32$), and Example 4 establishing
   $2^{n_0 - v}$-periodicity of $w[k]$ for $N = 2^{n_0}$, $f_2 = 2^v$ ($0 < v < n_0$), $f_1 = 1$,
   $f_0 = 0$, together with exact minimal periods $T \in \{2, 4, 8, 16\}$ at $n_0 = 5$ ($N = 32$)
   and separation from Popović's square-divisor periods $m \in \{2, 4\}$.

## Main declarations

- `ZMod.interleavedZadoffChu`, `ZMod.interleavedZadoffChu_neg_poly_of_even`,
  `ZMod.interleavedZadoffChu_neg_one_sub_poly_of_odd`.
- `ZMod.example2QPP0`, `ZMod.example2QPP1`, `ZMod.eval_example2QPP0_ne_eval_example2QPP1`,
  `ZMod.eval_example2QPP0_sq_eq`, `ZMod.interleavedZadoffChu_eight_example2_eq`,
  `ZMod.interleavedZadoffChu_eight_example2_ne_of_q_one`.
- `ZMod.IsBasicManipulatedZC`, `ZMod.isBasicManipulatedZC_iff_unbounded`,
  `ZMod.isBasicManipulatedZC_iff_forall_intCast`, `ZMod.isQuadraticPermPoly_eight_iff`,
  `ZMod.card_qpp_pairs_eight`, `ZMod.isBasicManipulatedZC_eight_four`,
  `ZMod.not_isBasicManipulatedZC_eight_of_mem`, `ZMod.PrimePowerQPPUniquenessConjecture`,
  `ZMod.isBasicManipulatedZC_nine_of_isQuadraticPermPoly`.
- `ZMod.qppModulationSeq`, `ZMod.gclSeq_qppModulationSeq`, `ZMod.literalWmodSeq`,
  `ZMod.qppModulationSeq_nine_ne_literalWmodSeq`, `ZMod.qppModulationSeq_qppPoly_zero_intCast`,
  `ZMod.literalWperiodtRhs`, `ZMod.qppModulationSeq_thirtyTwo_ne_literalWperiodtRhs`,
  `ZMod.qppModulationSeq_qppPoly_zero_add_intCast`.
- `ZMod.isQuadraticPermPoly_two_pow`, `ZMod.isIrreducibleQPP_two_pow_iff`,
  `ZMod.qppModulationSeq_two_pow_periodic`, `ZMod.not_qppModulationSeq_thirtyTwo_periodic_of_lt`,
  `ZMod.exists_mul_sq_eq_thirtyTwo_iff`.

## Source correspondence

- `Permutation_Polynomial_Interleaved_Zadoff-Chu_Sequences.tex`:
  - Section II, `\label{eq:zcinter}` (line 81) and Section III-B (lines 262–267):
    `ZMod.interleavedZadoffChu`, `ZMod.isConstantAmplitude_interleavedZadoffChu`,
    `ZMod.interleavedZadoffChu_neg_poly_of_even`,
    `ZMod.interleavedZadoffChu_neg_one_sub_poly_of_odd`, `ZMod.example2QPP0`, `ZMod.example2QPP1`,
    `ZMod.isIrreducibleQPP_example2QPP0`, `ZMod.isIrreducibleQPP_example2QPP1`,
    `ZMod.eval_example2QPP0_ne_eval_example2QPP1`, `ZMod.eval_example2QPP0_sq_eq`,
    `ZMod.interleavedZadoffChu_eight_example2_eq`,
    `ZMod.interleavedZadoffChu_eight_example2_ne_of_q_one`.
  - Section III-B, `\label{eq:eqcond}` and Example 3 (lines 269–278):
    `ZMod.IsBasicManipulatedZC`, `ZMod.isBasicManipulatedZC_iff_unbounded`,
    `ZMod.isBasicManipulatedZC_iff_forall_intCast`, `ZMod.isQuadraticPermPoly_eight_iff`,
    `ZMod.isIrreducibleQPP_eight_iff`, `ZMod.card_qpp_pairs_eight`,
    `ZMod.isBasicManipulatedZC_eight_four`, `ZMod.not_isBasicManipulatedZC_eight_of_mem`,
    `ZMod.not_isBasicManipulatedZC_eight_of_isIrreducibleQPP`,
    `ZMod.PrimePowerQPPUniquenessConjecture`,
    `ZMod.isBasicManipulatedZC_nine_of_isQuadraticPermPoly`.
  - Section III-C,
    and Example 4 (lines 298–330): `ZMod.qppModulationSeq`, `ZMod.gclSeq_qppModulationSeq`,
    `ZMod.literalWmodSeq`, `ZMod.qppModulationSeq_nine_ne_literalWmodSeq`,
    `ZMod.qppModulationSeq_qppPoly_zero_intCast`,
    `ZMod.qppModulationSeq_qppPoly_zero_eq_literalWmodSeq_of_even`, `ZMod.literalWperiodtRhs`,
    `ZMod.qppModulationSeq_thirtyTwo_ne_literalWperiodtRhs`,
    `ZMod.qppModulationSeq_qppPoly_zero_add_intCast`, `ZMod.isQuadraticPermPoly_two_pow`,
    `ZMod.isIrreducibleQPP_two_pow_iff`, `ZMod.isIrreducibleQPP_two_pow`,
    `ZMod.qppModulationSeq_two_pow_periodic`,
    `ZMod.not_qppModulationSeq_thirtyTwo_periodic_of_lt`,
    `ZMod.exists_mul_sq_eq_thirtyTwo_iff`,
    `ZMod.not_exists_mul_sq_eq_thirtyTwo_of_period_eight_or_sixteen`.

## Formalization Notes

Two displayed algebraic expansions in Section III-C of `arXiv:2306.15945` contain minor coefficient
omissions that do not affect the paper's period conclusions in Example 4:

1. **Section III-C, Eq. (32) (`\label{eq:wmod}`, line 315)**: in the $k^2$ coefficient of the
   half-turn exponent of $w[k] = x[\pi[k]]\,x^*[k]$ at $q = 0$, the parity term
   $+ f_2 (N \bmod 2)$ is omitted. Both formulas coincide whenever $N$ is even
   (`ZMod.qppModulationSeq_qppPoly_zero_eq_literalWmodSeq_of_even`); for odd $N$, they differ on the
   irreducible QPP $\pi[k] = 3k^2 + k \pmod 9$ at $u = 1, q = 0, k = 1$
   (`ZMod.qppModulationSeq_nine_ne_literalWmodSeq`), and the exact general identity is given in
   `ZMod.qppModulationSeq_qppPoly_zero_intCast`.
2. **Section III-C, Eq. (33) (`\label{eq:wperiodt}`, line 321)**: in the shift expansion of
   $w[k + \delta]$, a factor of $f_2$ is omitted in both the $2\delta f_2^2 k^3$ and
   $2 f_2^2 \delta^3 k$ terms (printed as $2\delta f_2 k^3$ and $2 f_2 \delta^3 k$), the constant
   term $-f_0(f_0 + (N \bmod 2))$ is written inside $W_N^{\cdots}$ rather than $W_N^{(\cdots)/2}$,
   and for odd $N$ the $+ f_2 (N \bmod 2) \delta k$ term from Eq. (32) also enters. On the
   irreducible QPP $\pi[k] = 2k^2 + k \pmod{32}$ at $u = 1, q = 0, k = 1, \delta = 1$, the printed
   right-hand side differs from $w[2]$ (`ZMod.qppModulationSeq_thirtyTwo_ne_literalWperiodtRhs`),
   and the exact identity is proved in `ZMod.qppModulationSeq_qppPoly_zero_add_intCast`.
-/

public section

open Polynomial PaperLib.ZMod

namespace ZMod

/-! ### Private Parity and Divisibility Helpers -/

section PrivateHelpers

private lemma even_mul_add_one (a : ℤ) : ∃ r : ℤ, a * (a + 1) = 2 * r := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma even_mul_sub_one (a : ℤ) : ∃ r : ℤ, a * (a - 1) = 2 * r := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by ring⟩

private lemma three_dvd_cube_sub_self (k : ℤ) : (3 : ℤ) ∣ k ^ 3 - k := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hdiv : k = 3 * (k / 3) + k % 3 := by omega
  rcases hmod with h0 | h1 | h2
  · refine ⟨9 * (k / 3) ^ 3 - (k / 3), ?_⟩
    conv_lhs => rw [hdiv, h0]
    ring
  · refine ⟨9 * (k / 3) ^ 3 + 9 * (k / 3) ^ 2 + 2 * (k / 3), ?_⟩
    conv_lhs => rw [hdiv, h1]
    ring
  · refine ⟨9 * (k / 3) ^ 3 + 18 * (k / 3) ^ 2 + 11 * (k / 3) + 2, ?_⟩
    conv_lhs => rw [hdiv, h2]
    ring

private lemma odd_of_gcd_two_pow_eq_one {a : ℤ} {n : ℕ} (hn : 0 < n)
    (hg : Int.gcd a (2 ^ n : ℕ) = 1) : ¬ (2 : ℤ) ∣ a := by
  intro h2a
  have h2pow : (2 : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := by
    push_cast
    exact dvd_pow_self (2 : ℤ) (by omega)
  have h2gcd : (2 : ℤ) ∣ (Int.gcd a (2 ^ n : ℕ) : ℤ) := Int.dvd_coe_gcd h2a h2pow
  rw [hg, Nat.cast_one] at h2gcd
  omega

private lemma gcd_two_pow_eq_one_of_not_two_dvd {a : ℤ} (n : ℕ) (ha : ¬ (2 : ℤ) ∣ a) :
    Int.gcd a (2 ^ n : ℕ) = 1 := by
  have hndvd : ¬ 2 ∣ a.natAbs := fun hd ↦
    ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  have hcop : Nat.Coprime a.natAbs (2 ^ n) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.pow_right n
  simpa [Int.gcd] using hcop

end PrivateHelpers

/-! ### Interleaved Zadoff–Chu Sequences and Central Symmetry (Section III-B) -/

section Interleaved

/-- Polynomial-interleaved Zadoff–Chu sequence $y[k] = x_{N, u, q}(f(k))$ on `ZMod N`. -/
noncomputable def interleavedZadoffChu (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X])
    (k : ZMod N) : ℂ :=
  zadoffChu N u q (f.eval k)

/-- Function-level definitional formula for `ZMod.interleavedZadoffChu`. -/
theorem interleavedZadoffChu_def (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) :
    interleavedZadoffChu N u q f = fun k : ZMod N ↦ zadoffChu N u q (f.eval k) := by rfl

/-- Pointwise evaluation formula for `ZMod.interleavedZadoffChu`. -/
@[simp, grind =]
theorem interleavedZadoffChu_apply (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) (k : ZMod N) :
    interleavedZadoffChu N u q f k = zadoffChu N u q (f.eval k) := by rfl

/-- Every polynomial-interleaved Zadoff–Chu sequence has constant unit amplitude. -/
theorem isConstantAmplitude_interleavedZadoffChu (N : ℕ) [NeZero N] (u q : ℤ)
    (f : (ZMod N)[X]) : IsConstantAmplitude (interleavedZadoffChu N u q f) :=
  (isConstantAmplitude_zadoffChu N u q).comp (fun k ↦ f.eval k)

/-- For even length $N$ and $q = 0$, negating the interleaving polynomial leaves the interleaved
Zadoff–Chu sequence unchanged: $x_{N,u,0}((-f)(k)) = x_{N,u,0}(f(k))$. -/
theorem interleavedZadoffChu_neg_poly_of_even {N : ℕ} [NeZero N] (hN : Even N) (u : ℤ)
    (f : (ZMod N)[X]) :
    interleavedZadoffChu N u 0 (-f) = interleavedZadoffChu N u 0 f := by
  ext k
  rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, eval_neg,
    zadoffChu_neg_of_even N hN u (f.eval k)]

/-- For odd length $N$ and $q = 0$, replacing the interleaving polynomial $f$ by $-1 - f$ leaves the
interleaved Zadoff–Chu sequence unchanged: $x_{N,u,0}((-1 - f)(k)) = x_{N,u,0}(f(k))$. -/
theorem interleavedZadoffChu_neg_one_sub_poly_of_odd {N : ℕ} [NeZero N] (hN : Odd N) (u : ℤ)
    (f : (ZMod N)[X]) :
    interleavedZadoffChu N u 0 (-1 - f) = interleavedZadoffChu N u 0 f := by
  ext k
  rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, eval_sub, eval_neg, eval_one,
    zadoffChu_neg_one_sub_of_odd N hN u (f.eval k)]

end Interleaved

/-! ### Example 2: Distinct Irreducible QPPs Producing the Same Interleaved Sequence on `ZMod 8` -/

section Example2

/-- The quadratic permutation polynomial $\pi_0[k] = 2k^2 + k \pmod 8$ on `ZMod 8`. -/
noncomputable def example2QPP0 : (ZMod 8)[X] :=
  qppPoly 2 1 0

/-- Definitional formula for `ZMod.example2QPP0`. -/
theorem example2QPP0_def : example2QPP0 = qppPoly 2 1 0 := by rfl

/-- The quadratic permutation polynomial $\pi_1[k] = 2k^2 + 3k \pmod 8$ on `ZMod 8`. -/
noncomputable def example2QPP1 : (ZMod 8)[X] :=
  qppPoly 2 3 0

/-- Definitional formula for `ZMod.example2QPP1`. -/
theorem example2QPP1_def : example2QPP1 = qppPoly 2 3 0 := by rfl

/-- $\pi_0[k] = 2k^2 + k \pmod 8$ is an irreducible QPP on `ZMod 8`. -/
theorem isIrreducibleQPP_example2QPP0 : IsIrreducibleQPP example2QPP0 := by
  rw [example2QPP0_def]
  have hcast : qppPoly (2 : ZMod 8) 1 0 = qppPoly ((2 : ℤ) : ZMod 8) ((1 : ℤ) : ZMod 8)
      ((0 : ℤ) : ZMod 8) := by norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 8) h4, fun _ ↦ ⟨by omega, ⟨1, rfl⟩⟩,
    fun p hp hp2 hp8 ↦ ?_⟩, by omega⟩
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
  omega

/-- $\pi_1[k] = 2k^2 + 3k \pmod 8$ is an irreducible QPP on `ZMod 8`. -/
theorem isIrreducibleQPP_example2QPP1 : IsIrreducibleQPP example2QPP1 := by
  rw [example2QPP1_def]
  have hcast : qppPoly (2 : ZMod 8) 3 0 = qppPoly ((2 : ℤ) : ZMod 8) ((3 : ℤ) : ZMod 8)
      ((0 : ℤ) : ZMod 8) := by norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 8) h4, fun _ ↦ ⟨by omega, ⟨1, rfl⟩⟩,
    fun p hp hp2 hp8 ↦ ?_⟩, by omega⟩
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
  omega

/-- For every $k \in (\mathbb{Z}/8\mathbb{Z}) \setminus \{0, 4\}$,
`example2QPP0.eval k ≠ example2QPP1.eval k`. -/
theorem eval_example2QPP0_ne_eval_example2QPP1 {k : ZMod 8} (hk0 : k ≠ 0) (hk4 : k ≠ 4) :
    example2QPP0.eval k ≠ example2QPP1.eval k := by
  rw [example2QPP0_def, example2QPP1_def, eval_qppPoly, eval_qppPoly]
  fin_cases k <;> dsimp only at * <;>
    first
    | exact absurd rfl hk0
    | exact absurd rfl hk4
    | decide

/-- Pointwise square coincidence `(example2QPP0.eval k) ^ 2 = (example2QPP1.eval k) ^ 2` in
`ZMod 8`. -/
theorem eval_example2QPP0_sq_eq (k : ZMod 8) :
    (example2QPP0.eval k) ^ 2 = (example2QPP1.eval k) ^ 2 := by
  rw [example2QPP0_def, example2QPP1_def, eval_qppPoly, eval_qppPoly]
  fin_cases k <;> (dsimp only; decide)

/-- At $q = 0$, $\pi_0[k] = 2k^2 + k$ and $\pi_1[k] = 2k^2 + 3k$ generate identical interleaved
Zadoff–Chu sequences on `ZMod 8` for every integer root $u \in \mathbb{Z}$. -/
theorem interleavedZadoffChu_eight_example2_eq (u : ℤ) :
    interleavedZadoffChu 8 u 0 example2QPP0 = interleavedZadoffChu 8 u 0 example2QPP1 := by
  ext k
  rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, example2QPP0_def, example2QPP1_def,
    eval_qppPoly, eval_qppPoly]
  have hk : k = ((k.val : ℤ) : ZMod 8) := by simp
  let m : ℤ := (k.val : ℤ)
  have heval0 : (2 : ZMod 8) * k ^ 2 + 1 * k + 0 = ((2 * m ^ 2 + m : ℤ) : ZMod 8) := by
    simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    ring
  have heval1 : (2 : ZMod 8) * k ^ 2 + 3 * k + 0 = ((2 * m ^ 2 + 3 * m : ℤ) : ZMod 8) := by
    simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    ring
  rw [heval0, heval1, zadoffChu_intCast, zadoffChu_intCast]
  rcases even_mul_add_one m with ⟨r, hr⟩
  refine twiddleHalf_congr_mod ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨u * m * r, ?_⟩
  have hmod : ((8 % 2 : ℕ) : ℤ) = 0 := rfl
  rw [hmod]
  calc u * (2 * m ^ 2 + 3 * m + 0 + 2 * 0) * (2 * m ^ 2 + 3 * m) -
        u * (2 * m ^ 2 + m + 0 + 2 * 0) * (2 * m ^ 2 + m)
      = 8 * u * m * (m * (m + 1)) := by ring
    _ = 8 * u * m * (2 * r) := by rw [hr]
    _ = 2 * (8 : ℤ) * (u * m * r) := by ring

/-- At $q = 1$ and $u = 1$, $\pi_0$ and $\pi_1$ produce distinct interleaved Zadoff–Chu sequences on
`ZMod 8`, showing that the $q = 0$ hypothesis cannot be dropped. -/
theorem interleavedZadoffChu_eight_example2_ne_of_q_one :
    interleavedZadoffChu 8 1 1 example2QPP0 ≠ interleavedZadoffChu 8 1 1 example2QPP1 := by
  intro heq
  have h1 := congr_fun heq 1
  rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, example2QPP0_def, example2QPP1_def,
    eval_qppPoly, eval_qppPoly] at h1
  have hv0 : ((2 : ZMod 8) * 1 ^ 2 + 1 * 1 + 0) = ((3 : ℤ) : ZMod 8) := by decide
  have hv1 : ((2 : ZMod 8) * 1 ^ 2 + 3 * 1 + 0) = ((5 : ℤ) : ZMod 8) := by decide
  rw [hv0, hv1, zadoffChu_intCast, zadoffChu_intCast] at h1
  have hmul : twiddleHalf 8 (1 * (3 + (8 % 2 : ℕ) + 2 * 1) * 3) *
      star (twiddleHalf 8 (1 * (5 + (8 % 2 : ℕ) + 2 * 1) * 5)) = 1 := by
    rw [h1, twiddleHalf_mul_star_self]
  rw [star_twiddleHalf, ← twiddleHalf_add, twiddleHalf_eq_one_iff] at hmul
  omega

end Example2

/-! ### Basic-Manipulated Zadoff–Chu Sequences, Example 3, Conjecture, and `N = 9` Collapse -/

section BasicManipulated

/-- A sequence $y \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$ is equivalent to a non-interleaved
Zadoff–Chu sequence modified by the five classical CAZAC-preserving operations (scalar rotation,
cyclic translation, coprime root change, linear frequency modulation, and conjugation). -/
def IsBasicManipulatedZC (N : ℕ) [NeZero N] (y : ZMod N → ℂ) : Prop :=
  ∃ (u₂ d a v s : ℤ), Int.gcd u₂ N = 1 ∧ (s = -1 ∨ s = 1) ∧
    0 ≤ d ∧ d < N ∧ 0 ≤ a ∧ a < 2 * N ∧ 0 ≤ v ∧ v < N ∧
    ∀ k : ℕ, k < N →
      y (k : ZMod N) =
        twiddle N (v * (k : ℤ)) *
          twiddleHalf N (s * u₂ * ((k : ℤ) + d + (N % 2 : ℕ)) * ((k : ℤ) + d) + a)

/-- Definitional unfolding equation for `ZMod.IsBasicManipulatedZC`. -/
theorem isBasicManipulatedZC_def (N : ℕ) [NeZero N] (y : ZMod N → ℂ) :
    IsBasicManipulatedZC N y =
      (∃ (u₂ d a v s : ℤ), Int.gcd u₂ N = 1 ∧ (s = -1 ∨ s = 1) ∧
        0 ≤ d ∧ d < N ∧ 0 ≤ a ∧ a < 2 * N ∧ 0 ≤ v ∧ v < N ∧
        ∀ k : ℕ, k < N →
          y (k : ZMod N) =
            twiddle N (v * (k : ℤ)) *
              twiddleHalf N (s * u₂ * ((k : ℤ) + d + (N % 2 : ℕ)) * ((k : ℤ) + d) + a)) := by rfl

/-- Equivalence characterization of `ZMod.IsBasicManipulatedZC`. -/
@[grind =]
theorem isBasicManipulatedZC_iff {N : ℕ} [NeZero N] {y : ZMod N → ℂ} :
    IsBasicManipulatedZC N y ↔
      ∃ (u₂ d a v s : ℤ), Int.gcd u₂ N = 1 ∧ (s = -1 ∨ s = 1) ∧
        0 ≤ d ∧ d < N ∧ 0 ≤ a ∧ a < 2 * N ∧ 0 ≤ v ∧ v < N ∧
        ∀ k : ℕ, k < N →
          y (k : ZMod N) =
            twiddle N (v * (k : ℤ)) *
              twiddleHalf N (s * u₂ * ((k : ℤ) + d + (N % 2 : ℕ)) * ((k : ℤ) + d) + a) := by rfl

private lemma basicManipulated_rhs_eq_zadoffChu {N : ℕ} [NeZero N] (u₂ d a v s k : ℤ) :
    twiddle N (v * k) * twiddleHalf N (s * u₂ * (k + d + (N % 2 : ℕ)) * (k + d) + a) =
      stdAddChar (-((v : ZMod N) * (k : ZMod N))) *
        zadoffChu N (s * u₂) 0 ((k : ZMod N) + (d : ZMod N)) * twiddleHalf N a := by
  have htw : twiddle N (v * k) = stdAddChar (-((v : ZMod N) * (k : ZMod N))) := by
    rw [twiddle_def]
    congr 1
    push_cast
    rfl
  have hzc : twiddleHalf N (s * u₂ * (k + d + (N % 2 : ℕ)) * (k + d)) =
      zadoffChu N (s * u₂) 0 ((k : ZMod N) + (d : ZMod N)) := by
    have hkd : (k : ZMod N) + (d : ZMod N) = ((k + d : ℤ) : ZMod N) := by push_cast; rfl
    rw [hkd, zadoffChu_intCast]
    congr 1
    ring
  rw [htw, twiddleHalf_add, hzc, mul_assoc]

/-- Unbounded-parameter characterization of `ZMod.IsBasicManipulatedZC` on `ZMod N`: by $N$- and
$2N$-periodicity of `ZMod.twiddle`, `ZMod.twiddleHalf`, and `ZMod.zadoffChu`, the interval bounds on
$d, a, v$ can be omitted equivalently. -/
theorem isBasicManipulatedZC_iff_unbounded {N : ℕ} [NeZero N] {y : ZMod N → ℂ} :
    IsBasicManipulatedZC N y ↔
      ∃ (u₂ d a v s : ℤ), Int.gcd u₂ N = 1 ∧ (s = -1 ∨ s = 1) ∧
        ∀ k : ZMod N,
          y k = twiddle N (v * (k.val : ℤ)) *
            twiddleHalf N (s * u₂ * ((k.val : ℤ) + d + (N % 2 : ℕ)) * ((k.val : ℤ) + d) + a) := by
  have hN_pos : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h2N_pos : (0 : ℤ) < 2 * N := by omega
  constructor
  · rintro ⟨u₂, d, a, v, s, hu₂, hs, -, -, -, -, -, -, hy⟩
    refine ⟨u₂, d, a, v, s, hu₂, hs, fun k ↦ ?_⟩
    simpa [ZMod.natCast_zmod_val] using hy k.val (ZMod.val_lt k)
  · rintro ⟨u₂, d, a, v, s, hu₂, hs, hy⟩
    refine ⟨u₂, d % N, a % (2 * N), v % N, s, hu₂, hs,
      Int.emod_nonneg d hN_pos.ne', Int.emod_lt_of_pos d hN_pos,
      Int.emod_nonneg a h2N_pos.ne', Int.emod_lt_of_pos a h2N_pos,
      Int.emod_nonneg v hN_pos.ne', Int.emod_lt_of_pos v hN_pos, fun k hk ↦ ?_⟩
    have hk_val : ((k : ZMod N).val : ℤ) = (k : ℤ) := by
      rw [ZMod.val_natCast_of_lt hk]
    have hyk := hy (k : ZMod N)
    rw [hk_val] at hyk
    rw [hyk, basicManipulated_rhs_eq_zadoffChu, basicManipulated_rhs_eq_zadoffChu]
    have hv_mod : ((v % N : ℤ) : ZMod N) = (v : ZMod N) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq v N
    have hd_mod : ((d % N : ℤ) : ZMod N) = (d : ZMod N) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.mod_modEq d N
    have ha_mod : twiddleHalf N (a % (2 * N)) = twiddleHalf N a :=
      twiddleHalf_congr_mod (Int.mod_modEq a (2 * N))
    rw [hv_mod, hd_mod, ha_mod]

/-- Integer-indexed unbounded-parameter characterization of `ZMod.IsBasicManipulatedZC`. -/
theorem isBasicManipulatedZC_iff_forall_intCast {N : ℕ} [NeZero N] {y : ZMod N → ℂ} :
    IsBasicManipulatedZC N y ↔
      ∃ (u₂ d a v s : ℤ), Int.gcd u₂ N = 1 ∧ (s = -1 ∨ s = 1) ∧
        ∀ k : ℤ,
          y (k : ZMod N) = twiddle N (v * k) *
            twiddleHalf N (s * u₂ * (k + d + (N % 2 : ℕ)) * (k + d) + a) := by
  rw [isBasicManipulatedZC_iff_unbounded]
  refine exists_congr fun u₂ ↦ exists_congr fun d ↦ exists_congr fun a ↦
    exists_congr fun v ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hy k
    have hyk := hy (k : ZMod N)
    have hcast : (((k : ZMod N).val : ℤ) : ZMod N) = (k : ZMod N) := by simp
    rw [hyk, basicManipulated_rhs_eq_zadoffChu, basicManipulated_rhs_eq_zadoffChu, hcast]
  · intro hy k
    have hk : k = ((k.val : ℤ) : ZMod N) := by simp
    conv_lhs => rw [hk]
    exact hy (k.val : ℤ)

private noncomputable def secondDiffRatio {N : ℕ} (y : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  y (k + 2) * y k * (star (y (k + 1))) ^ 2

private lemma secondDiffRatio_eq_const_of_isBasicManipulatedZC {N : ℕ} [NeZero N]
    {y : ZMod N → ℂ} (hy : IsBasicManipulatedZC N y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k : ZMod N, secondDiffRatio y k = c := by
  rcases isBasicManipulatedZC_iff_forall_intCast.mp hy with ⟨u₂, d, a, v, s, -, -, hform⟩
  refine ⟨twiddle N (s * u₂), norm_twiddle N (s * u₂), fun k ↦ ?_⟩
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  let m : ℤ := (k.val : ℤ)
  have hk1 : k + 1 = ((m + 1 : ℤ) : ZMod N) := by simp [m]
  have hk2 : k + 2 = ((m + 2 : ℤ) : ZMod N) := by simp [m]
  rw [secondDiffRatio, hk2, hk1, hk, hform (m + 2), hform m, hform (m + 1),
    ← twiddleHalf_two_mul N (v * (m + 2)), ← twiddleHalf_two_mul N (v * m),
    ← twiddleHalf_two_mul N (v * (m + 1)), ← twiddleHalf_two_mul N (s * u₂),
    ← twiddleHalf_add, ← twiddleHalf_add, ← twiddleHalf_add, ← twiddleHalf_add,
    star_twiddleHalf, pow_two (twiddleHalf N _), ← twiddleHalf_add, ← twiddleHalf_add]
  congr 1
  ring

/-- Complete classification of constant-free quadratic permutation polynomials on `ZMod 8`:
`qppPoly f₂ f₁ 0` is a QPP on `ZMod 8` if and only if $f_2 \in \{2, 4, 6\}$ and
$f_1 \in \{1, 3, 5, 7\}$. -/
theorem isQuadraticPermPoly_eight_iff (f₂ f₁ : ZMod 8) :
    IsQuadraticPermPoly (qppPoly f₂ f₁ 0) ↔
      f₂ ∈ ({2, 4, 6} : Finset (ZMod 8)) ∧ f₁ ∈ ({1, 3, 5, 7} : Finset (ZMod 8)) := by
  have hqpp_mod : ∀ a b : ℤ, IsQPPCoeffMod 8 a b ↔ ¬ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ a := by
    intro a b
    rw [isQPPCoeffMod_iff]
    refine ⟨fun h ↦ h.2.1 (by decide), fun ⟨hb, ha⟩ ↦
      ⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 8) h4, fun _ ↦ ⟨hb, ha⟩, fun p hp hp2 hp8 ↦ ?_⟩⟩
    have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
    omega
  rw [isQuadraticPermPoly_qppPoly_iff_isQPPCoeffMod, hqpp_mod]
  have huniv : ∀ x : ZMod 8,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  have hf₂_iff : (f₂ ≠ 0 ∧ (2 : ℤ) ∣ (f₂.val : ℤ)) ↔ f₂ ∈ ({2, 4, 6} : Finset (ZMod 8)) := by
    rcases huniv f₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hf₁_iff : ¬ (2 : ℤ) ∣ (f₁.val : ℤ) ↔ f₁ ∈ ({1, 3, 5, 7} : Finset (ZMod 8)) := by
    rcases huniv f₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [← hf₂_iff, ← hf₁_iff]
  tauto

/-- Complete classification of constant-free irreducible QPPs on `ZMod 8`:
`qppPoly f₂ f₁ 0` is an irreducible QPP on `ZMod 8` if and only if $f_2 \in \{2, 6\}$ and
$f_1 \in \{1, 3, 5, 7\}$. -/
theorem isIrreducibleQPP_eight_iff (f₂ f₁ : ZMod 8) :
    IsIrreducibleQPP (qppPoly f₂ f₁ 0) ↔
      f₂ ∈ ({2, 6} : Finset (ZMod 8)) ∧ f₁ ∈ ({1, 3, 5, 7} : Finset (ZMod 8)) := by
  have huniv : ∀ x : ZMod 8,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rw [isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero]
  by_cases hf₂0 : f₂ = 0
  · subst hf₂0
    have hnot_mem : (0 : ZMod 8) ∉ ({2, 6} : Finset (ZMod 8)) := by decide
    simp [hnot_mem]
  · have hqpp := isQuadraticPermPoly_eight_iff f₂ f₁
    rw [isQuadraticPermPoly_qppPoly_iff] at hqpp
    have hf₂_irr : (f₂ ∈ ({2, 4, 6} : Finset (ZMod 8)) ∧ (2 * f₂ : ZMod 8) ≠ 0) ↔
        f₂ ∈ ({2, 6} : Finset (ZMod 8)) := by
      rcases huniv f₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    tauto

/-- There are exactly $12$ constant-free QPPs on `ZMod 8`, parameterized by
$\{2, 4, 6\} \times \{1, 3, 5, 7\}$, of which $8$ are irreducible
($\{2, 6\} \times \{1, 3, 5, 7\}$). -/
theorem card_qpp_pairs_eight :
    (({2, 4, 6} : Finset (ZMod 8)) ×ˢ ({1, 3, 5, 7} : Finset (ZMod 8))).card = 12 ∧
      (({2, 6} : Finset (ZMod 8)) ×ˢ ({1, 3, 5, 7} : Finset (ZMod 8))).card = 8 := by
  decide

/-- On `ZMod 8`, the $4$ reducible QPPs with $f_2 = 4$ and $f_1 \in \{1, 3, 5, 7\}$ produce
interleaved Zadoff–Chu sequences equal to basic-manipulated Zadoff–Chu sequences. -/
theorem isBasicManipulatedZC_eight_four {u₁ : ℤ} (hu₁ : Int.gcd u₁ 8 = 1) {f₁ : ZMod 8}
    (hf₁ : f₁ ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) :
    IsBasicManipulatedZC 8 (interleavedZadoffChu 8 u₁ 0 (qppPoly 4 f₁ 0)) := by
  rw [isBasicManipulatedZC_iff_forall_intCast]
  let g : ℤ := 4 + (f₁.val : ℤ)
  have hg_odd : ¬ (2 : ℤ) ∣ g := by
    dsimp only [g]
    fin_cases hf₁ <;> decide
  have hu₁_odd : ¬ (2 : ℤ) ∣ u₁ :=
    odd_of_gcd_two_pow_eq_one (n := 3) (by omega) hu₁
  have hu₂_odd : ¬ (2 : ℤ) ∣ u₁ * g ^ 2 := by
    intro h2
    rcases Int.Prime.dvd_mul' Nat.prime_two h2 with h2u | h2g2
    · exact hu₁_odd h2u
    · rw [sq] at h2g2
      rcases Int.Prime.dvd_mul' Nat.prime_two h2g2 with h2g | h2g <;> exact hg_odd h2g
  have hu₂_gcd : Int.gcd (u₁ * g ^ 2) 8 = 1 :=
    gcd_two_pow_eq_one_of_not_two_dvd 3 hu₂_odd
  refine ⟨u₁ * g ^ 2, 0, 0, 0, 1, hu₂_gcd, Or.inr rfl, fun k ↦ ?_⟩
  rw [interleavedZadoffChu_apply, eval_qppPoly]
  have heval : (4 : ZMod 8) * (k : ZMod 8) ^ 2 + f₁ * (k : ZMod 8) + 0 =
      ((g * k : ℤ) : ZMod 8) := by
    rcases even_mul_sub_one k with ⟨r, hr⟩
    have hf₁_cast : f₁ = ((f₁.val : ℤ) : ZMod 8) := by simp
    have hdiff : 4 * k ^ 2 + (f₁.val : ℤ) * k - g * k = 8 * r := by
      dsimp only [g]
      calc 4 * k ^ 2 + (f₁.val : ℤ) * k - (4 + (f₁.val : ℤ)) * k
          = 4 * (k * (k - 1)) := by ring
        _ = 4 * (2 * r) := by rw [hr]
        _ = 8 * r := by ring
    have hzmod : ((4 * k ^ 2 + (f₁.val : ℤ) * k : ℤ) : ZMod 8) = ((g * k : ℤ) : ZMod 8) := by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      exact ⟨-r, by push_cast; linarith⟩
    nth_rw 1 [hf₁_cast]
    rw [← hzmod]
    push_cast
    ring
  rw [heval, zadoffChu_intCast, zero_mul, twiddle_zero, one_mul]
  congr 1
  have hmod : ((8 % 2 : ℕ) : ℤ) = 0 := rfl
  rw [hmod]
  ring

/-- For all $8$ irreducible QPPs on `ZMod 8` with $f_2 \in \{2, 6\}$ and $f_1 \in \{1, 3, 5, 7\}$
and every coprime root index $\gcd(u_1, 8) = 1$, `interleavedZadoffChu 8 u₁ 0 (qppPoly f₂ f₁ 0)`
cannot be obtained from any basic-manipulated Zadoff–Chu sequence. -/
theorem not_isBasicManipulatedZC_eight_of_mem {u₁ : ℤ} (hu₁ : Int.gcd u₁ 8 = 1)
    {f₂ f₁ : ZMod 8} (hf₂ : f₂ ∈ ({2, 6} : Finset (ZMod 8)))
    (hf₁ : f₁ ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) :
    ¬ IsBasicManipulatedZC 8 (interleavedZadoffChu 8 u₁ 0 (qppPoly f₂ f₁ 0)) := by
  intro hbm
  let y : ZMod 8 → ℂ := interleavedZadoffChu 8 u₁ 0 (qppPoly f₂ f₁ 0)
  rcases secondDiffRatio_eq_const_of_isBasicManipulatedZC hbm with ⟨c, -, hc_eq⟩
  have hratio_eq : secondDiffRatio y 1 = secondDiffRatio y 0 :=
    (hc_eq 1).trans (hc_eq 0).symm
  let a₂ : ℤ := (f₂.val : ℤ)
  let a₁ : ℤ := (f₁.val : ℤ)
  let P : ℤ → ℤ := fun m ↦ a₂ * m ^ 2 + a₁ * m
  have hy_eval : ∀ m : ℤ, y (m : ZMod 8) = twiddleHalf 8 (u₁ * P m ^ 2) := by
    intro m
    dsimp only [y, P, a₂, a₁]
    rw [interleavedZadoffChu_apply, eval_qppPoly]
    have hcast : f₂ * (m : ZMod 8) ^ 2 + f₁ * (m : ZMod 8) + 0 =
        ((a₂ * m ^ 2 + a₁ * m : ℤ) : ZMod 8) := by
      dsimp only [a₂, a₁]
      push_cast
      simp
    rw [hcast, zadoffChu_intCast]
    have hmod : ((8 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod]
    congr 1
    ring
  have hd0 : secondDiffRatio y 0 =
      twiddleHalf 8 (u₁ * (P 2 ^ 2 + P 0 ^ 2 - 2 * P 1 ^ 2)) := by
    change y ((2 : ℤ) : ZMod 8) * y ((0 : ℤ) : ZMod 8) *
        (star (y ((1 : ℤ) : ZMod 8))) ^ 2 = _
    rw [hy_eval 2, hy_eval 0, hy_eval 1, star_twiddleHalf, pow_two (twiddleHalf 8 _),
      ← twiddleHalf_add, ← twiddleHalf_add, ← twiddleHalf_add]
    congr 1
    ring
  have hd1 : secondDiffRatio y 1 =
      twiddleHalf 8 (u₁ * (P 3 ^ 2 + P 1 ^ 2 - 2 * P 2 ^ 2)) := by
    have h12 : (1 : ZMod 8) + 2 = ((3 : ℤ) : ZMod 8) := by decide
    have h11 : (1 : ZMod 8) + 1 = ((2 : ℤ) : ZMod 8) := by decide
    have h10 : (1 : ZMod 8) = ((1 : ℤ) : ZMod 8) := rfl
    rw [secondDiffRatio, h12, h11, h10, hy_eval 3, hy_eval 1, hy_eval 2, star_twiddleHalf,
      pow_two (twiddleHalf 8 _), ← twiddleHalf_add, ← twiddleHalf_add, ← twiddleHalf_add]
    congr 1
    ring
  have hprod : secondDiffRatio y 1 * star (secondDiffRatio y 0) = 1 := by
    rw [hratio_eq, hd0, twiddleHalf_mul_star_self]
  rw [hd1, hd0, star_twiddleHalf, ← twiddleHalf_add, twiddleHalf_eq_one_iff] at hprod
  have hpoly : u₁ * (P 3 ^ 2 + P 1 ^ 2 - 2 * P 2 ^ 2) +
      -(u₁ * (P 2 ^ 2 + P 0 ^ 2 - 2 * P 1 ^ 2)) =
      u₁ * (12 * a₂ * (3 * a₂ + a₁)) := by
    dsimp only [P]
    ring
  rw [hpoly] at hprod
  have hu₁_odd : ¬ (2 : ℤ) ∣ u₁ := odd_of_gcd_two_pow_eq_one (n := 3) (by omega) hu₁
  have hcop : Nat.Coprime u₁.natAbs 16 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
      hu₁_odd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))).symm.pow_right 4
  have hg16 : Int.gcd u₁ 16 = 1 := by simpa [Int.gcd] using hcop
  have hdvd16 : (16 : ℤ) ∣ 12 * a₂ * (3 * a₂ + a₁) := by
    have hbez := Int.gcd_eq_gcd_ab u₁ 16
    rw [hg16, Nat.cast_one] at hbez
    have heq : 12 * a₂ * (3 * a₂ + a₁) =
        u₁ * (12 * a₂ * (3 * a₂ + a₁)) * Int.gcdA u₁ 16 +
          16 * ((12 * a₂ * (3 * a₂ + a₁)) * Int.gcdB u₁ 16) := by
      calc 12 * a₂ * (3 * a₂ + a₁) = (12 * a₂ * (3 * a₂ + a₁)) * 1 := (mul_one _).symm
        _ = (12 * a₂ * (3 * a₂ + a₁)) * (u₁ * Int.gcdA u₁ 16 + 16 * Int.gcdB u₁ 16) := by
              rw [← hbez]
        _ = u₁ * (12 * a₂ * (3 * a₂ + a₁)) * Int.gcdA u₁ 16 +
              16 * ((12 * a₂ * (3 * a₂ + a₁)) * Int.gcdB u₁ 16) := by ring
    rw [heq]
    have hprod' : (16 : ℤ) ∣ u₁ * (12 * a₂ * (3 * a₂ + a₁)) := by simpa using hprod
    exact dvd_add (dvd_mul_of_dvd_left hprod' _) (dvd_mul_right 16 _)
  have ha₂_cases : a₂ = 2 ∨ a₂ = 6 := by
    dsimp only [a₂]
    fin_cases hf₂ <;> decide
  have ha₁_cases : a₁ = 1 ∨ a₁ = 3 ∨ a₁ = 5 ∨ a₁ = 7 := by
    dsimp only [a₁]
    fin_cases hf₁ <;> decide
  rcases ha₂_cases with ha₂ | ha₂ <;> rcases ha₁_cases with ha₁ | ha₁ | ha₁ | ha₁ <;>
    · rw [ha₂, ha₁] at hdvd16
      omega

/-- No constant-free irreducible QPP on `ZMod 8` produces a
basic-manipulated Zadoff–Chu sequence for any coprime root $\gcd(u_1, 8) = 1$. -/
theorem not_isBasicManipulatedZC_eight_of_isIrreducibleQPP {u₁ : ℤ} (hu₁ : Int.gcd u₁ 8 = 1)
    {f₂ f₁ : ZMod 8} (hf : IsIrreducibleQPP (qppPoly f₂ f₁ 0)) :
    ¬ IsBasicManipulatedZC 8 (interleavedZadoffChu 8 u₁ 0 (qppPoly f₂ f₁ 0)) := by
  rcases (isIrreducibleQPP_eight_iff f₂ f₁).mp hf with ⟨hf₂, hf₁⟩
  exact not_isBasicManipulatedZC_eight_of_mem hu₁ hf₂ hf₁

/-- **Odd prime-power QPP uniqueness conjecture**: for every
prime $p > 3$, every integer $n > 1$, every coprime root $\gcd(u_1, p^n) = 1$, and every
constant-free QPP `qppPoly f₂ f₁ 0` modulo $p^n$, the interleaved Zadoff–Chu sequence is genuinely
distinct from all basic-manipulated Zadoff–Chu sequences. -/
def PrimePowerQPPUniquenessConjecture : Prop :=
  ∀ p n : ℕ, (hp : p.Prime) → 3 < p → 1 < n →
    ∀ u₁ : ℤ, Int.gcd u₁ (p ^ n) = 1 →
      ∀ f₂ f₁ : ZMod (p ^ n), IsQuadraticPermPoly (qppPoly f₂ f₁ 0) →
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
        ¬ IsBasicManipulatedZC (p ^ n) (interleavedZadoffChu (p ^ n) u₁ 0 (qppPoly f₂ f₁ 0))

/-- Definitional unfolding equation for `ZMod.PrimePowerQPPUniquenessConjecture`. -/
theorem primePowerQPPUniquenessConjecture_def :
    PrimePowerQPPUniquenessConjecture =
      (∀ p n : ℕ, (hp : p.Prime) → 3 < p → 1 < n →
        ∀ u₁ : ℤ, Int.gcd u₁ (p ^ n) = 1 →
          ∀ f₂ f₁ : ZMod (p ^ n), IsQuadraticPermPoly (qppPoly f₂ f₁ 0) →
            have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
            ¬ IsBasicManipulatedZC (p ^ n)
                (interleavedZadoffChu (p ^ n) u₁ 0 (qppPoly f₂ f₁ 0))) := by rfl

/-- **Collapse at $N = 9 = 3^2$**: for $p = 3$ and $n = 2$, *every*
constant-free QPP `qppPoly f₂ f₁ 0` on `ZMod 9` and every coprime root $\gcd(u_1, 9) = 1$ yields an
interleaved Zadoff–Chu sequence equal to a basic-manipulated Zadoff–Chu sequence, demonstrating
that the threshold $p > 3$ in `ZMod.PrimePowerQPPUniquenessConjecture` is sharp. -/
theorem isBasicManipulatedZC_nine_of_isQuadraticPermPoly {u₁ : ℤ} (hu₁ : Int.gcd u₁ 9 = 1)
    {f₂ f₁ : ZMod 9} (hf : IsQuadraticPermPoly (qppPoly f₂ f₁ 0)) :
    IsBasicManipulatedZC 9 (interleavedZadoffChu 9 u₁ 0 (qppPoly f₂ f₁ 0)) := by
  rw [isBasicManipulatedZC_iff_forall_intCast]
  have hcoeff := ((isQuadraticPermPoly_qppPoly_iff_isQPPCoeffMod f₂ f₁ 0).mp hf).2
  have hp3 : Nat.Prime 3 := by decide
  have h3f₂ : (3 : ℤ) ∣ (f₂.val : ℤ) :=
    hcoeff.prime_dvd_right_of_odd hp3 (by decide) (by decide : 3 ∣ 9)
  have hn3f₁ : ¬ (3 : ℤ) ∣ (f₁.val : ℤ) :=
    hcoeff.not_prime_dvd_left_of_odd hp3 (by decide) (by decide : 3 ∣ 9)
  let a₂ : ℤ := (f₂.val : ℤ)
  let a₁ : ℤ := (f₁.val : ℤ)
  rcases h3f₂ with ⟨c, hc⟩
  have ha₂ : a₂ = 3 * c := hc
  let m₂ : ℤ := a₂ ^ 2 + a₁ ^ 2 + a₂
  rcases even_mul_add_one a₂ with ⟨r₂, hr₂⟩
  rcases even_mul_sub_one a₁ with ⟨r₁, hr₁⟩
  let w : ℤ := a₁ * a₂ - r₂ - r₁
  have hw_two : 2 * w = 2 * a₁ * a₂ + a₁ - m₂ := by
    dsimp only [w, m₂]
    linear_combination hr₂ + hr₁
  have hn3u₁ : ¬ (3 : ℤ) ∣ u₁ := by
    intro h3u
    have h39 : (3 : ℤ) ∣ (9 : ℤ) := ⟨3, by norm_num⟩
    have h3g : (3 : ℤ) ∣ (Int.gcd u₁ 9 : ℤ) := Int.dvd_coe_gcd h3u h39
    rw [hu₁, Nat.cast_one] at h3g
    omega
  have hn3m₂ : ¬ (3 : ℤ) ∣ m₂ := by
    intro h3m
    have h3a₁sq : (3 : ℤ) ∣ a₁ ^ 2 := by
      have hm_eq : a₁ ^ 2 = m₂ - 3 * (3 * c ^ 2 + c) := by
        dsimp only [m₂]
        rw [ha₂]
        ring
      rw [hm_eq]
      exact dvd_sub h3m (dvd_mul_right 3 _)
    rw [sq] at h3a₁sq
    rcases Int.Prime.dvd_mul' hp3 h3a₁sq with h3 | h3 <;> exact hn3f₁ h3
  have hn3_prod : ¬ 3 ∣ (u₁ * m₂).natAbs := by
    intro hd
    have hd_int : (3 : ℤ) ∣ u₁ * m₂ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    rcases Int.Prime.dvd_mul' hp3 hd_int with h3 | h3
    · exact hn3u₁ h3
    · exact hn3m₂ h3
  have hu₂_gcd : Int.gcd (u₁ * m₂) 9 = 1 := by
    have hcop : Nat.Coprime (u₁ * m₂).natAbs (3 ^ 2) :=
      (hp3.coprime_iff_not_dvd.mpr hn3_prod).symm.pow_right 2
    simpa [Int.gcd] using hcop
  refine ⟨u₁ * m₂, 0, 0, u₁ * w, 1, hu₂_gcd, Or.inr rfl, fun k ↦ ?_⟩
  rw [interleavedZadoffChu_apply, eval_qppPoly]
  have heval : f₂ * (k : ZMod 9) ^ 2 + f₁ * (k : ZMod 9) + 0 =
      ((a₂ * k ^ 2 + a₁ * k : ℤ) : ZMod 9) := by
    dsimp only [a₂, a₁]
    push_cast
    simp
  rw [heval, zadoffChu_intCast, ← twiddleHalf_two_mul 9 (u₁ * w * k), ← twiddleHalf_add]
  refine twiddleHalf_congr_mod ?_
  rw [Int.modEq_iff_dvd]
  rcases even_mul_sub_one k with ⟨rk, hrk⟩
  rcases three_dvd_cube_sub_self k with ⟨tk, htk⟩
  have hk4 : k ^ 4 - k ^ 2 = 2 * rk * k * (k + 1) := by
    calc k ^ 4 - k ^ 2 = (k * (k - 1)) * k * (k + 1) := by ring
      _ = 2 * rk * k * (k + 1) := by rw [hrk]
  refine ⟨-(u₁ * (c ^ 2 * rk * k * (k + 1) + c * a₁ * tk)), ?_⟩
  have hmod : ((9 % 2 : ℕ) : ℤ) = 1 := rfl
  rw [hmod]
  calc 2 * (u₁ * w * k) + (1 * (u₁ * m₂) * (k + 0 + 1) * (k + 0) + 0) -
        u₁ * (a₂ * k ^ 2 + a₁ * k + 1 + 2 * 0) * (a₂ * k ^ 2 + a₁ * k)
      = u₁ * ((2 * w) * k + m₂ * (k + 1) * k -
          (a₂ ^ 2 * k ^ 4 + 2 * a₁ * a₂ * k ^ 3 + (a₁ ^ 2 + a₂) * k ^ 2 + a₁ * k)) := by ring
    _ = u₁ * (-a₂ ^ 2 * (k ^ 4 - k ^ 2) - 2 * a₁ * a₂ * (k ^ 3 - k)) := by
          rw [hw_two]
          dsimp only [m₂]
          ring
    _ = -(u₁ * (9 * c ^ 2 * (k ^ 4 - k ^ 2) + 6 * c * a₁ * (k ^ 3 - k))) := by
          rw [ha₂]
          ring
    _ = -(u₁ * (9 * c ^ 2 * (2 * rk * k * (k + 1)) + 6 * c * a₁ * (3 * tk))) := by
          rw [hk4, htk]
    _ = 2 * (9 : ℤ) * -(u₁ * (c ^ 2 * rk * k * (k + 1) + c * a₁ * tk)) := by ring

end BasicManipulated

/-! ### Section III-C: GCL Modulation Sequence, Repaired Phase Formulas, and Example 4 -/

section GclModulation

/-- GCL modulation sequence $w[k] = x_{N, u, q}(f(k))\,\overline{x_{N, u, q}(k)}$ representing the
interleaved Zadoff–Chu sequence as a modulated Zadoff–Chu sequence. -/
noncomputable def qppModulationSeq (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X])
    (k : ZMod N) : ℂ :=
  interleavedZadoffChu N u q f k * star (zadoffChu N u q k)

/-- Function-level definitional formula for `ZMod.qppModulationSeq`. -/
theorem qppModulationSeq_def (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) :
    qppModulationSeq N u q f =
      fun k : ZMod N ↦ interleavedZadoffChu N u q f k * star (zadoffChu N u q k) := by rfl

/-- Pointwise evaluation formula for `ZMod.qppModulationSeq`. -/
@[simp, grind =]
theorem qppModulationSeq_apply (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) (k : ZMod N) :
    qppModulationSeq N u q f k =
      interleavedZadoffChu N u q f k * star (zadoffChu N u q k) := by rfl

/-- Every QPP modulation sequence `ZMod.qppModulationSeq` has constant unit amplitude. -/
theorem isConstantAmplitude_qppModulationSeq (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) :
    IsConstantAmplitude (qppModulationSeq N u q f) := by
  rw [isConstantAmplitude_iff]
  intro k
  rw [qppModulationSeq_apply, norm_mul, norm_star,
    (isConstantAmplitude_interleavedZadoffChu N u q f).norm_eq_one k,
    norm_zadoffChu N u q k, one_mul]

/-- Exact Generalized Chirp-Like decomposition $y[k] = w[k]\,x[k]$. -/
@[simp]
theorem gclSeq_qppModulationSeq (N : ℕ) [NeZero N] (u q : ℤ) (f : (ZMod N)[X]) :
    gclSeq (qppModulationSeq N u q f) (zadoffChu N u q) = interleavedZadoffChu N u q f := by
  ext k
  rw [gclSeq_apply, qppModulationSeq_apply, mul_assoc,
    (isConstantAmplitude_zadoffChu N u q).star_mul k, mul_one]

/-- Half-turn twiddle expression omitting the odd-length parity term $+ f_2 (N \bmod 2)$ in the
$k^2$ coefficient of the QPP modulation phase. -/
noncomputable def literalWmodSeq (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k : ℤ) : ℂ :=
  twiddleHalf N
    (u * (f₂ ^ 2 * k ^ 4 + 2 * f₁ * f₂ * k ^ 3 + (2 * f₂ * f₀ + f₁ ^ 2 - 1) * k ^ 2 +
      (2 * f₁ * f₀ + (f₁ - 1) * (N % 2 : ℕ)) * k + f₀ * (f₀ + (N % 2 : ℕ))))

/-- Definitional formula for `ZMod.literalWmodSeq`. -/
theorem literalWmodSeq_def (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k : ℤ) :
    literalWmodSeq N u f₂ f₁ f₀ k =
      twiddleHalf N
        (u * (f₂ ^ 2 * k ^ 4 + 2 * f₁ * f₂ * k ^ 3 + (2 * f₂ * f₀ + f₁ ^ 2 - 1) * k ^ 2 +
          (2 * f₁ * f₀ + (f₁ - 1) * (N % 2 : ℕ)) * k + f₀ * (f₀ + (N % 2 : ℕ)))) := by rfl

/-- $\pi[k] = 3k^2 + k \pmod 9$ is an irreducible QPP on `ZMod 9`. -/
theorem isIrreducibleQPP_nine_three_one :
    IsIrreducibleQPP (qppPoly (3 : ZMod 9) 1 0) := by
  have hcast : qppPoly (3 : ZMod 9) 1 0 =
      qppPoly ((3 : ℤ) : ZMod 9) ((1 : ℤ) : ZMod 9) ((0 : ℤ) : ZMod 9) := by norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨h2, _⟩ ↦ absurd h2 (by decide), fun h4 ↦ absurd h4 (by decide),
    fun p hp hp2 hp9 ↦ ?_⟩, by omega⟩
  have hp_dvd3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hp9)
  have hp_eq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp_dvd3
  subst hp_eq3
  exact ⟨by omega, dvd_refl 3⟩

/-- On the irreducible QPP $\pi[k] = 3k^2 + k \pmod 9$ at $u = 1, q = 0, k = 1$,
`qppModulationSeq 9 1 0 (qppPoly 3 1 0) 1` differs from `literalWmodSeq 9 1 3 1 0 1`. -/
theorem qppModulationSeq_nine_ne_literalWmodSeq :
    qppModulationSeq 9 1 0 (qppPoly 3 1 0) 1 ≠ literalWmodSeq 9 1 3 1 0 1 := by
  intro heq
  rw [qppModulationSeq_apply, interleavedZadoffChu_apply, eval_qppPoly, literalWmodSeq_def] at heq
  have hv4 : ((3 : ZMod 9) * 1 ^ 2 + 1 * 1 + 0) = ((4 : ℤ) : ZMod 9) := by decide
  have hv1 : (1 : ZMod 9) = ((1 : ℤ) : ZMod 9) := rfl
  rw [hv4, hv1, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_add] at heq
  have h1 : twiddleHalf 9
      (1 * (4 + (9 % 2 : ℕ) + 2 * 0) * 4 + -(1 * (1 + (9 % 2 : ℕ) + 2 * 0) * 1)) = 1 := by
    rw [twiddleHalf_eq_one_iff]
    omega
  rw [h1] at heq
  have hdiv : (2 * (9 : ℤ)) ∣
      1 * (3 ^ 2 * 1 ^ 4 + 2 * 1 * 3 * 1 ^ 3 + (2 * 3 * 0 + 1 ^ 2 - 1) * 1 ^ 2 +
        (2 * 1 * 0 + (1 - 1) * (9 % 2 : ℕ)) * 1 + 0 * (0 + (9 % 2 : ℕ))) :=
    (twiddleHalf_eq_one_iff 9 _).mp heq.symm
  omega

/-- Exact half-turn twiddle representation of
`qppModulationSeq N u 0 (qppPoly f₂ f₁ f₀)` for all $N \ge 1$ and $u, f_2, f_1, f_0, k \in
\mathbb{Z}$, restoring the $+ f_2 (N \bmod 2)$ term in the $k^2$ coefficient. -/
theorem qppModulationSeq_qppPoly_zero_intCast (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k : ℤ) :
    qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) (k : ZMod N) =
      twiddleHalf N
        (u * (f₂ ^ 2 * k ^ 4 + 2 * f₁ * f₂ * k ^ 3 +
          (2 * f₂ * f₀ + f₁ ^ 2 - 1 + f₂ * (N % 2 : ℕ)) * k ^ 2 +
          (2 * f₁ * f₀ + (f₁ - 1) * (N % 2 : ℕ)) * k + f₀ * (f₀ + (N % 2 : ℕ)))) := by
  rw [qppModulationSeq_apply, interleavedZadoffChu_apply, eval_qppPoly]
  have heval : (f₂ : ZMod N) * (k : ZMod N) ^ 2 + (f₁ : ZMod N) * (k : ZMod N) + (f₀ : ZMod N) =
      ((f₂ * k ^ 2 + f₁ * k + f₀ : ℤ) : ZMod N) := by
    push_cast
    rfl
  rw [heval, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_add]
  congr 1
  ring

/-- For even length $N$, `ZMod.qppModulationSeq` at $q = 0$ agrees identically with the printed
expression `ZMod.literalWmodSeq`. -/
theorem qppModulationSeq_qppPoly_zero_eq_literalWmodSeq_of_even {N : ℕ} [NeZero N] (hN : Even N)
    (u f₂ f₁ f₀ k : ℤ) :
    qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) (k : ZMod N) =
      literalWmodSeq N u f₂ f₁ f₀ k := by
  rw [qppModulationSeq_qppPoly_zero_intCast, literalWmodSeq_def, Nat.even_iff.mp hN]
  congr 1
  push_cast
  ring

/-- Unrepaired shift-factorization expression for `qppModulationSeq` at $q = 0$. -/
noncomputable def literalWperiodtRhs (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k δ : ℤ) : ℂ :=
  let w := qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N))
  w (k : ZMod N) * w (δ : ZMod N) *
    twiddle N (u * (2 * δ * f₂ * k ^ 3 + 3 * f₂ * δ * (f₂ * δ + f₁) * k ^ 2 +
      δ * (2 * f₂ * δ ^ 2 + 3 * f₁ * f₂ * δ + f₁ ^ 2 - 1 + 2 * f₂ * f₀) * k -
      f₀ * (f₀ + (N % 2 : ℕ))))

/-- Definitional formula for `ZMod.literalWperiodtRhs`. -/
theorem literalWperiodtRhs_def (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k δ : ℤ) :
    literalWperiodtRhs N u f₂ f₁ f₀ k δ =
      qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) (k : ZMod N) *
        qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) (δ : ZMod N) *
        twiddle N (u * (2 * δ * f₂ * k ^ 3 + 3 * f₂ * δ * (f₂ * δ + f₁) * k ^ 2 +
          δ * (2 * f₂ * δ ^ 2 + 3 * f₁ * f₂ * δ + f₁ ^ 2 - 1 + 2 * f₂ * f₀) * k -
          f₀ * (f₀ + (N % 2 : ℕ)))) := by rfl

/-- $\pi[k] = 2k^2 + k \pmod{32}$ is an irreducible QPP on `ZMod 32`. -/
theorem isIrreducibleQPP_thirtyTwo_two_one :
    IsIrreducibleQPP (qppPoly (2 : ZMod 32) 1 0) := by
  have hcast : qppPoly (2 : ZMod 32) 1 0 =
      qppPoly ((2 : ℤ) : ZMod 32) ((1 : ℤ) : ZMod 32) ((0 : ℤ) : ZMod 32) := by norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 32) h4, fun _ ↦ ⟨by omega, ⟨1, rfl⟩⟩,
    fun p hp hp2 hp32 ↦ ?_⟩, by omega⟩
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from hp32)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
  omega

/-- On the irreducible QPP $\pi[k] = 2k^2 + k \pmod{32}$ at $u = 1, q = 0, k = 1, \delta = 1$,
`qppModulationSeq 32 1 0 (qppPoly 2 1 0) 2` differs from `literalWperiodtRhs 32 1 2 1 0 1 1`. -/
theorem qppModulationSeq_thirtyTwo_ne_literalWperiodtRhs :
    qppModulationSeq 32 1 0 (qppPoly 2 1 0) 2 ≠ literalWperiodtRhs 32 1 2 1 0 1 1 := by
  intro heq
  have hcast : qppPoly (2 : ZMod 32) 1 0 =
      qppPoly ((2 : ℤ) : ZMod 32) ((1 : ℤ) : ZMod 32) ((0 : ℤ) : ZMod 32) := by norm_num
  have h2 : (2 : ZMod 32) = ((2 : ℤ) : ZMod 32) := rfl
  rw [hcast, literalWperiodtRhs_def, h2,
    qppModulationSeq_qppPoly_zero_intCast 32 1 2 1 0 2,
    qppModulationSeq_qppPoly_zero_intCast 32 1 2 1 0 1,
    ← twiddleHalf_two_mul 32, ← twiddleHalf_add, ← twiddleHalf_add] at heq
  have hmul : twiddleHalf 32
        (1 * (2 ^ 2 * 2 ^ 4 + 2 * 1 * 2 * 2 ^ 3 +
          (2 * 2 * 0 + 1 ^ 2 - 1 + 2 * (32 % 2 : ℕ)) * 2 ^ 2 +
          (2 * 1 * 0 + (1 - 1) * (32 % 2 : ℕ)) * 2 + 0 * (0 + (32 % 2 : ℕ)))) *
      star (twiddleHalf 32
        (1 * (2 ^ 2 * 1 ^ 4 + 2 * 1 * 2 * 1 ^ 3 +
          (2 * 2 * 0 + 1 ^ 2 - 1 + 2 * (32 % 2 : ℕ)) * 1 ^ 2 +
          (2 * 1 * 0 + (1 - 1) * (32 % 2 : ℕ)) * 1 + 0 * (0 + (32 % 2 : ℕ))) +
        1 * (2 ^ 2 * 1 ^ 4 + 2 * 1 * 2 * 1 ^ 3 +
          (2 * 2 * 0 + 1 ^ 2 - 1 + 2 * (32 % 2 : ℕ)) * 1 ^ 2 +
          (2 * 1 * 0 + (1 - 1) * (32 % 2 : ℕ)) * 1 + 0 * (0 + (32 % 2 : ℕ))) +
        2 * (1 * (2 * 1 * 2 * 1 ^ 3 + 3 * 2 * 1 * (2 * 1 + 1) * 1 ^ 2 +
          1 * (2 * 2 * 1 ^ 2 + 3 * 1 * 2 * 1 + 1 ^ 2 - 1 + 2 * 2 * 0) * 1 -
          0 * (0 + (32 % 2 : ℕ)))))) = 1 := by
    rw [heq, twiddleHalf_mul_star_self]
  rw [star_twiddleHalf, ← twiddleHalf_add, twiddleHalf_eq_one_iff] at hmul
  omega

/-- Exact shift factorization of
`w ((k + δ : ℤ) : ZMod N)` for `w := qppModulationSeq N u 0 (qppPoly f₂ f₁ f₀)` across all
$N \ge 1$ and $u, f_2, f_1, f_0, k, \delta \in \mathbb{Z}$. -/
theorem qppModulationSeq_qppPoly_zero_add_intCast (N : ℕ) [NeZero N] (u f₂ f₁ f₀ k δ : ℤ) :
    let w := qppModulationSeq N u 0 (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N))
    w ((k + δ : ℤ) : ZMod N) =
      w (k : ZMod N) * w (δ : ZMod N) *
        twiddleHalf N
          (u * (4 * δ * f₂ ^ 2 * k ^ 3 + 6 * f₂ * δ * (f₂ * δ + f₁) * k ^ 2 +
            2 * δ * (2 * f₂ ^ 2 * δ ^ 2 + 3 * f₁ * f₂ * δ + f₁ ^ 2 - 1 + 2 * f₂ * f₀ +
              f₂ * (N % 2 : ℕ)) * k - f₀ * (f₀ + (N % 2 : ℕ)))) := by
  dsimp only
  rw [qppModulationSeq_qppPoly_zero_intCast N u f₂ f₁ f₀ (k + δ),
    qppModulationSeq_qppPoly_zero_intCast N u f₂ f₁ f₀ k,
    qppModulationSeq_qppPoly_zero_intCast N u f₂ f₁ f₀ δ,
    ← twiddleHalf_add, ← twiddleHalf_add]
  congr 1
  ring

/-! ### Example 4: Power-of-Two QPP Modulation Periods vs. Popović's Square-Divisor Periods -/

/-- For $0 < v < n_0$, the polynomial $2^v X^2 + X \in (\mathbb{Z}/2^{n_0}\mathbb{Z})[X]$ is a
quadratic permutation polynomial. -/
theorem isQuadraticPermPoly_two_pow {n₀ v : ℕ} (hv0 : 0 < v) (hvn : v < n₀) :
    IsQuadraticPermPoly (qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0) := by
  have hcast : qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0 =
      qppPoly (((2 ^ v : ℕ) : ℤ) : ZMod (2 ^ n₀)) ((1 : ℤ) : ZMod (2 ^ n₀))
        ((0 : ℤ) : ZMod (2 ^ n₀)) := by simp
  rw [hcast, isQuadraticPermPoly_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨?_, ⟨?_, fun _ ↦ ⟨by omega, ?_⟩, fun p hp hp2 hp_dvd ↦ ?_⟩⟩
  · intro hdvd
    rw [Int.natCast_dvd_natCast] at hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero v (by omega))) hdvd
    have hlt : 2 ^ v < 2 ^ n₀ := Nat.pow_lt_pow_right (by omega) hvn
    omega
  · intro ⟨_, h4⟩
    have hn2 : 2 ≤ n₀ := by omega
    exact False.elim (h4 (pow_dvd_pow 2 hn2))
  · push_cast
    exact dvd_pow_self (2 : ℤ) (by omega)
  · have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
    omega

/-- Exact irreducibility criterion for the QPP $2^v X^2 + X \pmod{2^{n_0}}$ ($0 < v < n_0$):
it is an irreducible QPP if and only if $v + 1 < n_0$. -/
theorem isIrreducibleQPP_two_pow_iff {n₀ v : ℕ} (hv0 : 0 < v) (hvn : v < n₀) :
    IsIrreducibleQPP (qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0) ↔ v + 1 < n₀ := by
  have hqpp := isQuadraticPermPoly_two_pow hv0 hvn
  rw [isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero]
  simp only [hqpp.isPermutation, true_and]
  have hmul : (2 * ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) : ZMod (2 ^ n₀)) =
      ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ n₀)) := by
    rw [pow_succ']
    push_cast
    rfl
  rw [hmul, Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hndvd
    by_contra hge
    have heq : v + 1 = n₀ := by omega
    rw [heq] at hndvd
    exact hndvd (dvd_refl _)
  · intro hlt hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero (v + 1) (by omega))) hdvd
    have hpow_lt : 2 ^ (v + 1) < 2 ^ n₀ := Nat.pow_lt_pow_right (by omega) hlt
    omega

/-- For $0 < v$ and $v + 1 < n_0$, $2^v X^2 + X \pmod{2^{n_0}}$ is an irreducible QPP. -/
theorem isIrreducibleQPP_two_pow {n₀ v : ℕ} (hv0 : 0 < v) (hvn : v + 1 < n₀) :
    IsIrreducibleQPP (qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0) :=
  (isIrreducibleQPP_two_pow_iff hv0 (by omega)).mpr hvn

/-- For $N = 2^{n_0}$, $0 < v < n_0$, $f_2 = 2^v$, $f_1 = 1$,
$f_0 = 0$, and any root $u \in \mathbb{Z}$, the GCL modulation sequence
`qppModulationSeq (2 ^ n₀) u 0 (qppPoly (2 ^ v) 1 0)` is $2^{n_0 - v}$-periodic on
`ZMod (2 ^ n₀)`. -/
theorem qppModulationSeq_two_pow_periodic {n₀ v : ℕ} (hv0 : 0 < v) (hvn : v < n₀) (u : ℤ)
    (k : ZMod (2 ^ n₀)) :
    qppModulationSeq (2 ^ n₀) u 0 (qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0)
        (k + ((2 ^ (n₀ - v) : ℕ) : ZMod (2 ^ n₀))) =
      qppModulationSeq (2 ^ n₀) u 0 (qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0) k := by
  let f₂ : ℤ := (2 ^ v : ℕ)
  let δ : ℤ := (2 ^ (n₀ - v) : ℕ)
  have hprod : f₂ * δ = ((2 ^ n₀ : ℕ) : ℤ) := by
    dsimp only [f₂, δ]
    exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hvn.le] :
      2 ^ v * 2 ^ (n₀ - v) = 2 ^ n₀)
  have hmod2 : (2 ^ n₀) % 2 = 0 := by
    have hn1 : 1 ≤ n₀ := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0) with ⟨m, rfl⟩
    rw [pow_succ']
    omega
  have hδ_even : ∃ r : ℤ, δ = 2 * r := by
    have hpos : 0 < n₀ - v := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₀ - v ≠ 0) with ⟨m, hm⟩
    refine ⟨(2 ^ m : ℕ), ?_⟩
    dsimp only [δ]
    rw [hm, pow_succ']
    push_cast
    rfl
  rcases hδ_even with ⟨r, hr⟩
  have hcast_poly : qppPoly ((2 ^ v : ℕ) : ZMod (2 ^ n₀)) 1 0 =
      qppPoly (f₂ : ZMod (2 ^ n₀)) ((1 : ℤ) : ZMod (2 ^ n₀)) ((0 : ℤ) : ZMod (2 ^ n₀)) := by
    dsimp only [f₂]
    simp
  have hk : k = ((k.val : ℤ) : ZMod (2 ^ n₀)) := by simp
  let m : ℤ := (k.val : ℤ)
  have hkd : k + ((2 ^ (n₀ - v) : ℕ) : ZMod (2 ^ n₀)) = ((m + δ : ℤ) : ZMod (2 ^ n₀)) := by
    simp [m, δ]
  rw [hcast_poly, hkd, hk, qppModulationSeq_qppPoly_zero_add_intCast (2 ^ n₀) u f₂ 1 0 m δ]
  have hwδ : qppModulationSeq (2 ^ n₀) u 0
        (qppPoly (f₂ : ZMod (2 ^ n₀)) ((1 : ℤ) : ZMod (2 ^ n₀)) ((0 : ℤ) : ZMod (2 ^ n₀)))
        (δ : ZMod (2 ^ n₀)) = 1 := by
    rw [qppModulationSeq_qppPoly_zero_intCast, hmod2, twiddleHalf_eq_one_iff]
    refine ⟨u * ((2 ^ n₀ : ℕ) * 2 * r ^ 2 + 4 * r ^ 2), ?_⟩
    calc u * (f₂ ^ 2 * δ ^ 4 + 2 * 1 * f₂ * δ ^ 3 +
            (2 * f₂ * 0 + 1 ^ 2 - 1 + f₂ * ((0 : ℕ) : ℤ)) * δ ^ 2 +
            (2 * 1 * 0 + (1 - 1) * ((0 : ℕ) : ℤ)) * δ + 0 * (0 + ((0 : ℕ) : ℤ)))
        = u * ((f₂ * δ) ^ 2 * δ ^ 2 + 2 * (f₂ * δ) * δ ^ 2) := by push_cast; ring
      _ = u * (((2 ^ n₀ : ℕ) : ℤ) ^ 2 * (2 * r) ^ 2 + 2 * ((2 ^ n₀ : ℕ) : ℤ) * (2 * r) ^ 2) := by
            rw [hprod, hr]
      _ = 2 * ((2 ^ n₀ : ℕ) : ℤ) * (u * (((2 ^ n₀ : ℕ) : ℤ) * 2 * r ^ 2 + 4 * r ^ 2)) := by ring
  have htw1 : twiddleHalf (2 ^ n₀)
        (u * (4 * δ * f₂ ^ 2 * m ^ 3 + 6 * f₂ * δ * (f₂ * δ + 1) * m ^ 2 +
          2 * δ * (2 * f₂ ^ 2 * δ ^ 2 + 3 * 1 * f₂ * δ + 1 ^ 2 - 1 + 2 * f₂ * 0 +
            f₂ * ((2 ^ n₀) % 2 : ℕ)) * m - 0 * (0 + ((2 ^ n₀) % 2 : ℕ)))) = 1 := by
    rw [hmod2, twiddleHalf_eq_one_iff]
    refine ⟨u * (2 * f₂ * m ^ 3 + 3 * (((2 ^ n₀ : ℕ) : ℤ) + 1) * m ^ 2 +
        δ * (2 * ((2 ^ n₀ : ℕ) : ℤ) + 3) * m), ?_⟩
    calc u * (4 * δ * f₂ ^ 2 * m ^ 3 + 6 * f₂ * δ * (f₂ * δ + 1) * m ^ 2 +
            2 * δ * (2 * f₂ ^ 2 * δ ^ 2 + 3 * 1 * f₂ * δ + 1 ^ 2 - 1 + 2 * f₂ * 0 +
              f₂ * ((0 : ℕ) : ℤ)) * m - 0 * (0 + ((0 : ℕ) : ℤ)))
        = u * (4 * (f₂ * δ) * f₂ * m ^ 3 + 6 * (f₂ * δ) * ((f₂ * δ) + 1) * m ^ 2 +
            2 * δ * (2 * (f₂ * δ) ^ 2 + 3 * (f₂ * δ)) * m) := by push_cast; ring
      _ = 2 * ((2 ^ n₀ : ℕ) : ℤ) *
            (u * (2 * f₂ * m ^ 3 + 3 * (((2 ^ n₀ : ℕ) : ℤ) + 1) * m ^ 2 +
              δ * (2 * ((2 ^ n₀ : ℕ) : ℤ) + 3) * m)) := by
            rw [hprod]
            ring
  rw [hwδ, htw1, mul_one, mul_one]

/-- **Exact minimal period on `ZMod 32` ($n_0 = 5, u = 1$)**: for each
$v \in \{1, 2, 3, 4\}$, no positive shift $0 < t < 2^{5 - v}$ is a period of
`qppModulationSeq 32 1 0 (qppPoly (2 ^ v) 1 0)`, so the minimal period is
$T = 2^{5 - v} \in \{16, 8, 4, 2\}$. -/
theorem not_qppModulationSeq_thirtyTwo_periodic_of_lt {v : ℕ}
    (hv : v ∈ ({1, 2, 3, 4} : Finset ℕ)) {t : ℕ} (ht0 : 0 < t) (htt : t < 2 ^ (5 - v)) :
    ¬ ∀ k : ZMod 32,
        qppModulationSeq 32 1 0 (qppPoly ((2 ^ v : ℕ) : ZMod 32) 1 0) (k + (t : ZMod 32)) =
          qppModulationSeq 32 1 0 (qppPoly ((2 ^ v : ℕ) : ZMod 32) 1 0) k := by
  intro hper
  have h1 := hper 1
  have hcast_poly : qppPoly ((2 ^ v : ℕ) : ZMod 32) 1 0 =
      qppPoly (((2 ^ v : ℕ) : ℤ) : ZMod 32) ((1 : ℤ) : ZMod 32) ((0 : ℤ) : ZMod 32) := by simp
  have h1t : (1 : ZMod 32) + (t : ZMod 32) = ((1 + (t : ℤ) : ℤ) : ZMod 32) := by push_cast; rfl
  have h1_cast : (1 : ZMod 32) = ((1 : ℤ) : ZMod 32) := rfl
  rw [hcast_poly, h1t, h1_cast,
    qppModulationSeq_qppPoly_zero_intCast 32 1 (2 ^ v : ℕ) 1 0 (1 + (t : ℤ)),
    qppModulationSeq_qppPoly_zero_intCast 32 1 (2 ^ v : ℕ) 1 0 1] at h1
  have hmul : twiddleHalf 32
        (1 * (((2 ^ v : ℕ) : ℤ) ^ 2 * (1 + (t : ℤ)) ^ 4 +
          2 * 1 * ((2 ^ v : ℕ) : ℤ) * (1 + (t : ℤ)) ^ 3 +
          (2 * ((2 ^ v : ℕ) : ℤ) * 0 + 1 ^ 2 - 1 + ((2 ^ v : ℕ) : ℤ) * (32 % 2 : ℕ)) *
            (1 + (t : ℤ)) ^ 2 +
          (2 * 1 * 0 + (1 - 1) * (32 % 2 : ℕ)) * (1 + (t : ℤ)) +
          0 * (0 + (32 % 2 : ℕ)))) *
      star (twiddleHalf 32
        (1 * (((2 ^ v : ℕ) : ℤ) ^ 2 * 1 ^ 4 + 2 * 1 * ((2 ^ v : ℕ) : ℤ) * 1 ^ 3 +
          (2 * ((2 ^ v : ℕ) : ℤ) * 0 + 1 ^ 2 - 1 + ((2 ^ v : ℕ) : ℤ) * (32 % 2 : ℕ)) * 1 ^ 2 +
          (2 * 1 * 0 + (1 - 1) * (32 % 2 : ℕ)) * 1 + 0 * (0 + (32 % 2 : ℕ))))) = 1 := by
    rw [h1, twiddleHalf_mul_star_self]
  rw [star_twiddleHalf, ← twiddleHalf_add, twiddleHalf_eq_one_iff] at hmul
  fin_cases hv <;>
    · norm_num at htt hmul
      interval_cases t <;> omega

/-- Non-trivial square-divisor decompositions $32 = s m^2$ ($m > 1$) admit only $m \in \{2, 4\}$. -/
theorem exists_mul_sq_eq_thirtyTwo_iff (m : ℕ) :
    ((∃ s : ℕ, 32 = s * m ^ 2) ∧ 1 < m) ↔ m = 2 ∨ m = 4 := by
  constructor
  · rintro ⟨⟨s, hs⟩, hm1⟩
    have hs_pos : 1 ≤ s := by
      rcases eq_or_ne s 0 with rfl | hs0
      · omega
      · omega
    have hm_sq : m ^ 2 ≤ 32 := by
      calc m ^ 2 = 1 * m ^ 2 := (one_mul _).symm
        _ ≤ s * m ^ 2 := Nat.mul_le_mul_right _ hs_pos
        _ = 32 := hs.symm
    have hm_le : m ≤ 5 := by nlinarith
    interval_cases m <;> omega
  · rintro (rfl | rfl)
    · exact ⟨⟨8, rfl⟩, by omega⟩
    · exact ⟨⟨2, rfl⟩, by omega⟩

/-- Consequently, the minimal periods $T = 8$ ($v = 2$) and $T = 16$ ($v = 1$) on `ZMod 32` do not
satisfy $32 = s T^2$, separating QPP-interleaved Zadoff–Chu sequences from Popović's $m$-periodic
GCL construction. -/
theorem not_exists_mul_sq_eq_thirtyTwo_of_period_eight_or_sixteen {T : ℕ}
    (hT : T = 8 ∨ T = 16) : ¬ ∃ s : ℕ, 32 = s * T ^ 2 := by
  intro hs
  have hgt : 1 < T := by rcases hT with rfl | rfl <;> omega
  have h24 := (exists_mul_sq_eq_thirtyTwo_iff T).mp ⟨hs, hgt⟩
  rcases hT with rfl | rfl <;> omega

end GclModulation

end ZMod
