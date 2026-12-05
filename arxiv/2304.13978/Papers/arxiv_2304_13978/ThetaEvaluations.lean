module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_13978.HahnEisenstein

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.Topology.Algebra.InfiniteSum.Constructions

/-!
# Special Values and Evaluations of Ramanujan's Theta Functions

This module formalizes Section 4 (`\label{s4}`, lines 2429–2672) of Masato Kobayashi,
*Applications of Ramanujan's work on Eisenstein series* (`main.tex`,
`arXiv:2304.13978v1`), under standard Lean axioms:

1. **Cubic trisection of $\psi(q)$** (Proposition `\label{p2}` and Remark):
   $\psi(q) = \varepsilon(q^3) + q\psi(q^9)$ and $\psi(-q) = \varepsilon(-q^3) - q\psi(-q^9)$ on
   $\lVert q \rVert < 1$, where $\varepsilon(q) = \varepsilon_0(q)$ is `unsignedPentagonal 0 q`.
2. **Yi–Lee–Paek parameters $l_{k,n}$ and $l'_{k,n}$**: defined for real parameters $k, n$ with
   $q = e^{-\pi\sqrt{n/k}}$, together with the general degree-$k$ self-dual evaluation
   $l_{k,1} = 1$ ($k > 0$).
3. **Explicit theta and parameter evaluations at $3\pi$ and $6\pi$** (Lemmas `\label{l2}` and
   `\label{l3}`): closed-form radical-Gamma evaluations of $l_{9,1}$, $l'_{9,1}$, $l'_{9,4}$,
   $\psi(e^{-3\pi})$, $\psi(-e^{-3\pi})$, and $\psi(e^{-6\pi})$, proved from first principles via
   the elliptic modulus $\lambda(3)$, Dedekind $\eta(3i)$, and level-$3$ Eisenstein/discriminant
   identities.
4. **Special values of $\varepsilon(q)$** (Theorems `\label{t6}` and `\label{t7}`): exact closed
   forms for $\varepsilon(e^{-\pi})$, $\varepsilon(-e^{-\pi})$, and $\varepsilon(e^{-2\pi})$,
   together with a counterexample documenting the omitted $9^{1/4}$ factor in line 2609 of the
   compiled proof of Theorem `\label{t7}`.
5. **Evaluation of $f(e^{-\pi}, e^{-5\pi})$** (Lemma `\label{lx}` and Theorem `\label{t8}`): the
   identities $f(q, q^2) = \varepsilon(q)$ and $f(q, q^5) = \frac{\varepsilon(q)}{\varepsilon(q^2)}
   \psi(q^3)$ on $\lVert q \rVert < 1$, and the resulting closed-form radical-Gamma value of
   $f(e^{-\pi}, e^{-5\pi})$.

## Main declarations

* `Papers.«arxiv-2304.13978».thetaPsi_eq_unsignedPentagonal_cube_add`,
  `Papers.«arxiv-2304.13978».unsignedPsi_zero_eq_unsignedPentagonal_cube_add`,
  `Papers.«arxiv-2304.13978».thetaPsi_neg_eq_unsignedPentagonal_neg_cube_sub`.
* `Papers.«arxiv-2304.13978».yiLeePaekL`, `Papers.«arxiv-2304.13978».yiLeePaekLPrime`,
  `Papers.«arxiv-2304.13978».yiLeePaekL_one`.
* `Papers.«arxiv-2304.13978».yiLeePaekL_nine_one`,
  `Papers.«arxiv-2304.13978».yiLeePaekLPrime_nine_one`,
  `Papers.«arxiv-2304.13978».thetaPsi_exp_neg_three_pi`,
  `Papers.«arxiv-2304.13978».thetaPsi_neg_exp_neg_three_pi`.
* `Papers.«arxiv-2304.13978».unsignedPentagonal_zero_exp_neg_pi`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_zero_neg_exp_neg_pi`.
* `Papers.«arxiv-2304.13978».yiLeePaekLPrime_nine_four`,
  `Papers.«arxiv-2304.13978».thetaPsi_exp_neg_six_pi`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_zero_exp_neg_two_pi`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_zero_exp_neg_two_pi_ne_unscaled`.
* `Papers.«arxiv-2304.13978».ramanujanTheta_self_pow_two`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_zero_ne_zero`,
  `Papers.«arxiv-2304.13978».ramanujanTheta_self_pow_five`,
  `Papers.«arxiv-2304.13978».ramanujanTheta_exp_neg_pi_exp_neg_five_pi`.

## Source correspondence

* Section 4 (`\label{s4}`, `main.tex` lines 2429–2672): Proposition `\label{p2}`, Remark,
  Definition of $l_{k,n}$ and $l'_{k,n}$, Lemma `\label{l2}`, Theorem `\label{t6}`,
  Lemma `\label{l3}`, Theorem `\label{t7}`, Lemma `\label{lx}`, and Theorem `\label{t8}`.

## Formalization notes

* In the proof of Theorem `\label{t7}` (`main.tex` line 2609), the intermediate formula is written
  $\varepsilon(q^3) = (l'_{9,4} - 1) q \psi(q^9)$, omitting the factor $9^{1/4} = \sqrt{3}$
  multiplying $l'_{9,4}$ (`unsignedPentagonal_zero_exp_neg_two_pi_ne_unscaled`); the theorem
  statement itself (`\label{t7}`, lines 2595–2604) incorporates $9^{1/4}$ and holds as stated
  (`unsignedPentagonal_zero_exp_neg_two_pi`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Complex Filter Topology UpperHalfPlane ModularForm QSeries
open scoped Real

/-! ### 1. Cubic Trisection of $\psi(q)$ (Proposition `\label{p2}` and Remark) -/

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_pentagonal_neg_natCast (j : ℕ) :
    2 * pentagonal (-(j : ℤ)) = j * (3 * j + 1) := by
  exact_mod_cast two_mul_natCast_pentagonal_neg (j : ℤ)

private lemma two_mul_pentagonal_succ (j : ℕ) :
    2 * pentagonal (-(-((j : ℤ) + 1))) = (j + 1) * (3 * j + 2) := by
  have h := two_mul_natCast_pentagonal_neg (-((j : ℤ) + 1))
  have hZ : (2 : ℤ) * (pentagonal (-(-((j : ℤ) + 1))) : ℤ) =
      (((j + 1) * (3 * j + 2) : ℕ) : ℤ) := by rw [h]; push_cast; ring
  exact_mod_cast hZ

private lemma tri_three_mul_eq (j : ℕ) :
    (j * 3) * (j * 3 + 1) / 2 = 3 * pentagonal (-(j : ℤ)) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_tri_nat, mul_left_comm 2 3, two_mul_pentagonal_neg_natCast]; ring

private lemma tri_three_mul_add_one_eq (j : ℕ) :
    (j * 3 + 1) * (j * 3 + 2) / 2 = 1 + 9 * (j * (j + 1) / 2) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  have h1 := two_mul_tri_nat (j * 3 + 1)
  have h2 := two_mul_tri_nat j
  rw [show j * 3 + 1 + 1 = j * 3 + 2 by omega] at h1
  linarith [show (j * 3 + 1) * (j * 3 + 2) = 2 + 9 * (j * (j + 1)) by ring]

private lemma tri_three_mul_add_two_eq (j : ℕ) :
    (j * 3 + 2) * (j * 3 + 3) / 2 = 3 * pentagonal (-(-((j : ℤ) + 1))) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_tri_nat, mul_left_comm 2 3, two_mul_pentagonal_succ]; ring

/-- **Proposition `\label{p2}`** (`main.tex` lines 2444–2448): for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`, $\psi(q) = \varepsilon(q^3) + q\psi(q^9)$. -/
theorem thetaPsi_eq_unsignedPentagonal_cube_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q = unsignedPentagonal 0 (q ^ 3) + q * thetaPsi (q ^ 9) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq9 : ‖q ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hpsi_block : HasSum (fun j : ℕ ↦ ∑ r : Fin 3,
      q ^ ((j * 3 + r.val) * (j * 3 + r.val + 1) / 2)) (thetaPsi q) := by
    simpa [Function.comp_def] using HasSum.sum_fiberwise_of_fintype
      ((Nat.divModEquiv 3).symm.hasSum_iff.mpr (hasSum_thetaPsi hq))
  have hpent_sum : Summable fun k : ℤ ↦ (q ^ 3) ^ pentagonal (-k) :=
    ((summable_norm_unsignedPentagonal_term 0 hq3).of_norm).congr fun _ ↦ by simp
  have hpent_eq : unsignedPentagonal 0 (q ^ 3) =
      ∑' j : ℕ, ((q ^ 3) ^ pentagonal (-(j : ℤ)) +
        (q ^ 3) ^ pentagonal (-(-((j : ℤ) + 1)))) := by
    rw [unsignedPentagonal_def, show (∑' k : ℤ, (6 * (k : 𝕜) + 1) ^ 0 * (q ^ 3) ^ pentagonal (-k)) =
      ∑' k : ℤ, (q ^ 3) ^ pentagonal (-k) from tsum_congr fun _ ↦ by simp,
      ← tsum_nat_add_neg_add_one hpent_sum]
  have hpent_pair : HasSum
      (fun j : ℕ ↦ (q ^ 3) ^ pentagonal (-(j : ℤ)) +
        (q ^ 3) ^ pentagonal (-(-((j : ℤ) + 1))))
      (unsignedPentagonal 0 (q ^ 3)) := by
    rw [hpent_eq]
    exact ((hpent_sum.comp_injective Nat.cast_injective).add
      (hpent_sum.comp_injective fun a b hab ↦ by omega)).hasSum
  refine hpsi_block.unique ((hpent_pair.add ((hasSum_thetaPsi hq9).mul_left q)).congr_fun fun j ↦
    ?_)
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two]
  rw [show j * 3 + 1 + 1 = j * 3 + 2 by omega, show j * 3 + 2 + 1 = j * 3 + 3 by omega,
    tri_three_mul_eq, tri_three_mul_add_one_eq, tri_three_mul_add_two_eq, pow_add, pow_one,
    pow_mul, pow_mul, pow_mul]
  ring

/-- Companion form of Proposition `\label{p2}` directly on `unsignedPsi 0` and
`unsignedPentagonal 0` (`main.tex` lines 2438–2448). -/
theorem unsignedPsi_zero_eq_unsignedPentagonal_cube_add {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    unsignedPsi 0 q = unsignedPentagonal 0 (q ^ 3) + q * unsignedPsi 0 (q ^ 9) := by
  have hq9 : ‖q ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  rw [unsignedPsi_zero_eq_thetaPsi hq, unsignedPsi_zero_eq_thetaPsi hq9,
    thetaPsi_eq_unsignedPentagonal_cube_add hq]

/-- **Remark after Proposition `\label{p2}`** (`main.tex` lines 2475–2480): replacing $q$ by $-q$
gives $\psi(-q) = \varepsilon(-q^3) - q\psi(-q^9)$ for $\lVert q \rVert < 1$. -/
theorem thetaPsi_neg_eq_unsignedPentagonal_neg_cube_sub {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi (-q) = unsignedPentagonal 0 (-q ^ 3) - q * thetaPsi (-q ^ 9) := by
  have h := thetaPsi_eq_unsignedPentagonal_cube_add (q := -q) (by simpa only [norm_neg] using hq)
  rw [show (-q) ^ 3 = -q ^ 3 by ring, show (-q) ^ 9 = -q ^ 9 by ring] at h
  linear_combination h

/-! ### 2. Yi–Lee–Paek Parameters $l_{k,n}$ and $l'_{k,n}$ (`main.tex` lines 2483–2492) -/

/-- Yi–Lee–Paek's parameter $l_{k, n} = \frac{\psi(-q)}{k^{1/4} q^{(k - 1)/8} \psi(-q^k)}$ with
$q = e^{-\pi\sqrt{n / k}}$ (`main.tex` lines 2484–2491). -/
def yiLeePaekL (k n : ℝ) : ℝ :=
  let q := Real.exp (-Real.pi * Real.sqrt (n / k))
  thetaPsi (-q) / (k ^ (1 / 4 : ℝ) * q ^ ((k - 1) / 8) * thetaPsi (-q ^ k))

/-- Explicit defining formula for `yiLeePaekL`. -/
theorem yiLeePaekL_def (k n : ℝ) :
    yiLeePaekL k n =
      thetaPsi (-Real.exp (-Real.pi * Real.sqrt (n / k))) /
        (k ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * Real.sqrt (n / k)) ^ ((k - 1) / 8) *
          thetaPsi (-Real.exp (-Real.pi * Real.sqrt (n / k)) ^ k)) := by rfl

/-- Yi–Lee–Paek's parameter $l'_{k, n} = \frac{\psi(q)}{k^{1/4} q^{(k - 1)/8} \psi(q^k)}$ with
$q = e^{-\pi\sqrt{n / k}}$ (`main.tex` lines 2484–2491). -/
def yiLeePaekLPrime (k n : ℝ) : ℝ :=
  let q := Real.exp (-Real.pi * Real.sqrt (n / k))
  thetaPsi q / (k ^ (1 / 4 : ℝ) * q ^ ((k - 1) / 8) * thetaPsi (q ^ k))

/-- Explicit defining formula for `yiLeePaekLPrime`. -/
theorem yiLeePaekLPrime_def (k n : ℝ) :
    yiLeePaekLPrime k n =
      thetaPsi (Real.exp (-Real.pi * Real.sqrt (n / k))) /
        (k ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * Real.sqrt (n / k)) ^ ((k - 1) / 8) *
          thetaPsi (Real.exp (-Real.pi * Real.sqrt (n / k)) ^ k)) := by rfl

/-! ### 3. Modular Theta Bridges and Level-3 Evaluations (`\label{l2}`, `\label{l3}`) -/

private lemma abs_exp_neg_pi_mul_lt_one {y : ℝ} (hy : 0 < y) :
    |Real.exp (-Real.pi * y)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

private lemma norm_exp_neg_pi_mul_lt_one {y : ℝ} (hy : 0 < y) :
    ‖Real.exp (-Real.pi * y)‖ < 1 := by
  simpa only [Real.norm_eq_abs] using abs_exp_neg_pi_mul_lt_one hy

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private lemma nine_rpow_quarter : (9 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
  rw [rpow_pow_nat (by norm_num), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma yiLeePaek_nine_sq (m : ℝ) (hm : 0 ≤ m) :
    let q := Real.exp (-Real.pi * (m / 3))
    yiLeePaekL 9 (m ^ 2) =
      thetaPsi (-q) / (Real.sqrt 3 * q * thetaPsi (-Real.exp (-3 * m * Real.pi))) ∧
    yiLeePaekLPrime 9 (m ^ 2) =
      thetaPsi q / (Real.sqrt 3 * q * thetaPsi (Real.exp (-3 * m * Real.pi))) := by
  intro q
  have hsqrt : Real.sqrt (m ^ 2 / 9) = m / 3 := by
    rw [show m ^ 2 / 9 = (m / 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hq9 : q ^ (9 : ℝ) = Real.exp (-3 * m * Real.pi) := by
    dsimp only [q]; rw [← Real.exp_mul]; congr 1; ring
  have hq1 : q ^ (((9 : ℝ) - 1) / 8) = q := by
    rw [show ((9 : ℝ) - 1) / 8 = 1 by norm_num, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [yiLeePaekL_def, hsqrt, nine_rpow_quarter]
    dsimp only [q] at hq1 hq9 ⊢
    rw [hq1, hq9]
  · rw [yiLeePaekLPrime_def, hsqrt, nine_rpow_quarter]
    dsimp only [q] at hq1 hq9 ⊢
    rw [hq1, hq9]

private lemma qPochhammerInf_exp_neg_two_pi_eq_eta {y : ℝ} (hy : 0 < y) :
    TauCeti.qPochhammerInf (Real.exp (-2 * Real.pi * y)) (Real.exp (-2 * Real.pi * y)) =
      Real.exp (Real.pi * y / 12) * (ModularForm.eta (Complex.I * (y : ℂ))).re := by
  have hnorm : ‖Real.exp (-2 * Real.pi * y)‖ < 1 := by
    rw [show -2 * Real.pi * y = -Real.pi * (2 * y) by ring]
    exact norm_exp_neg_pi_mul_lt_one (by positivity)
  have heta := congrArg Complex.re (Real.eta_I_mul_eq hy)
  rw [Complex.ofReal_re] at heta
  rw [QSeries.qPochhammerInf_self_eq_tprod hnorm, heta, ← mul_assoc, ← Real.exp_add,
    show Real.pi * y / 12 + -Real.pi * y / 12 = 0 by ring, Real.exp_zero, one_mul]

private lemma thetaPsi_exp_eq_theta₂ {y : ℝ} (hy : 0 < y) :
    thetaPsi (Real.exp (-Real.pi * y)) =
      (1 / 2) * Real.exp (Real.pi * y / 8) * Real.theta₂ (y / 2) := by
  have hθ2 := Real.theta₂_eq_two_mul_exp_mul_tsum_tri (half_pos hy)
  rw [thetaPsi_eq_tsum (norm_exp_neg_pi_mul_lt_one hy)]
  have htsum : (∑' k : ℕ, Real.exp (-Real.pi * y) ^ (k * (k + 1) / 2)) =
      ∑' k : ℕ, Real.exp (-Real.pi * ((k * (k + 1) : ℕ) : ℝ) * (y / 2)) :=
    tsum_congr fun k ↦ by
      rw [← Real.exp_nat_mul]; congr 1
      have hk : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_tri_nat k
      linear_combination -Real.pi * (y / 2) * hk
  have hcancel : (1 / 2 : ℝ) * Real.exp (Real.pi * y / 8) *
      (2 * Real.exp (-Real.pi * (y / 2) / 4)) = 1 := by
    calc (1 / 2 : ℝ) * Real.exp (Real.pi * y / 8) * (2 * Real.exp (-Real.pi * (y / 2) / 4))
        = Real.exp (Real.pi * y / 8 + -Real.pi * (y / 2) / 4) := by rw [Real.exp_add]; ring
      _ = 1 := by rw [show Real.pi * y / 8 + -Real.pi * (y / 2) / 4 = 0 by ring, Real.exp_zero]
  rw [htsum, hθ2]
  linear_combination (∑' k : ℕ, Real.exp (-Real.pi * ((k * (k + 1) : ℕ) : ℝ) * (y / 2))) *
    hcancel.symm

private lemma thetaPsi_neg_exp_sq_mul_jacobiTheta₃ {y : ℝ} (hy : 0 < y) :
    thetaPsi (-Real.exp (-Real.pi * y)) ^ 2 * Real.jacobiTheta₃ y =
      Real.exp (Real.pi * y / 4) * (ModularForm.eta (Complex.I * (y : ℂ))).re ^ 3 := by
  have hq2 : Real.exp (-Real.pi * y) ^ 2 = Real.exp (-2 * Real.pi * y) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.jacobiTheta₃_eq_thetaPhi hy,
    thetaPsi_neg_sq_mul_thetaPhi (norm_exp_neg_pi_mul_lt_one hy),
    hq2, qPochhammerInf_exp_neg_two_pi_eq_eta hy, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

private lemma thetaPsi_exp_sq_mul_jacobiTheta₄ {y : ℝ} (hy : 0 < y) :
    thetaPsi (Real.exp (-Real.pi * y)) ^ 2 * Real.jacobiTheta₄ y =
      Real.exp (Real.pi * y / 4) * (ModularForm.eta (Complex.I * (y : ℂ))).re ^ 3 := by
  have hq2 : Real.exp (-Real.pi * y) ^ 2 = Real.exp (-2 * Real.pi * y) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.jacobiTheta₄_eq_thetaPhi_neg hy,
    thetaPsi_sq_mul_thetaPhi_neg (norm_exp_neg_pi_mul_lt_one hy), hq2,
    qPochhammerInf_exp_neg_two_pi_eq_eta hy, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- General Yi–Lee–Paek self-duality $l_{k, 1} = 1$ for every $k > 0$. -/
theorem yiLeePaekL_one {k : ℝ} (hk : 0 < k) : yiLeePaekL k 1 = 1 := by
  rw [yiLeePaekL_def]
  set s : ℝ := Real.sqrt k
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hk
  have hs_sq : s ^ 2 = k := Real.sq_sqrt hk.le
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt (1 / k))
  have hq_eq : q = Real.exp (-Real.pi * (1 / s)) := by
    dsimp only [q, s]; rw [one_div, Real.sqrt_inv, one_div]
  have hqk_eq : q ^ k = Real.exp (-Real.pi * s) := by
    rw [hq_eq, ← Real.exp_mul]; congr 1; rw [← hs_sq]; field_simp [hs_pos.ne']
  have hnum_pos : 0 < thetaPsi (-q) := by
    rw [hq_eq]; exact thetaPsi_neg_pos (abs_exp_neg_pi_mul_lt_one (one_div_pos.mpr hs_pos))
  have hpsi_k_pos : 0 < thetaPsi (-q ^ k) := by
    rw [hqk_eq]; exact thetaPsi_neg_pos (abs_exp_neg_pi_mul_lt_one hs_pos)
  have hk14_pos : 0 < k ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  have hqpow_pos : 0 < q ^ ((k - 1) / 8) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hden_pos : 0 < k ^ (1 / 4 : ℝ) * q ^ ((k - 1) / 8) * thetaPsi (-q ^ k) := by positivity
  rw [div_eq_one_iff_eq hden_pos.ne']
  refine (sq_eq_sq₀ hnum_pos.le hden_pos.le).mp ?_
  have h1 := thetaPsi_neg_exp_sq_mul_jacobiTheta₃ (one_div_pos.mpr hs_pos)
  have h2 := thetaPsi_neg_exp_sq_mul_jacobiTheta₃ hs_pos
  rw [← hq_eq, Real.jacobiTheta₃_inv hs_pos] at h1
  rw [← hqk_eq] at h2
  have heta_inv := congrArg Complex.re (Real.eta_I_div_eq_sqrt_mul_eta_I_mul hs_pos)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show Complex.I / (s : ℂ) = Complex.I * ((1 / s : ℝ) : ℂ) by push_cast; ring] at heta_inv
  rw [heta_inv] at h1
  have hsqrt_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hk_half : (k ^ (1 / 4 : ℝ)) ^ 2 = s := by
    rw [rpow_pow_nat hk.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hq_exp : (q ^ ((k - 1) / 8)) ^ 2 * Real.exp (Real.pi * s / 4) =
      Real.exp (Real.pi * (1 / s) / 4) := by
    rw [hq_eq, rpow_pow_nat (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
    congr 1; rw [← hs_sq]; field_simp [hs_pos.ne']; ring
  refine mul_right_cancel₀
    (mul_ne_zero (Real.sqrt_pos.mpr hs_pos).ne' (Real.jacobiTheta₃_pos hs_pos).ne') ?_
  calc thetaPsi (-q) ^ 2 * (Real.sqrt s * Real.jacobiTheta₃ s)
      = Real.exp (Real.pi * (1 / s) / 4) *
          (Real.sqrt s * (ModularForm.eta (Complex.I * (s : ℂ))).re) ^ 3 := h1
    _ = (q ^ ((k - 1) / 8)) ^ 2 * Real.exp (Real.pi * s / 4) *
          (Real.sqrt s * (Real.sqrt s ^ 2) *
            (ModularForm.eta (Complex.I * (s : ℂ))).re ^ 3) := by rw [← hq_exp]; ring
    _ = (k ^ (1 / 4 : ℝ)) ^ 2 * (q ^ ((k - 1) / 8)) ^ 2 *
          (Real.exp (Real.pi * s / 4) * (ModularForm.eta (Complex.I * (s : ℂ))).re ^ 3) *
          Real.sqrt s := by rw [hsqrt_s, hk_half]; ring
    _ = (k ^ (1 / 4 : ℝ) * q ^ ((k - 1) / 8) * thetaPsi (-q ^ k)) ^ 2 *
          (Real.sqrt s * Real.jacobiTheta₃ s) := by rw [← h2]; ring

/-- First identity of **Lemma `\label{l2}`** (`main.tex` line 2496): $l_{9, 1} = 1$. -/
theorem yiLeePaekL_nine_one : yiLeePaekL 9 1 = 1 :=
  yiLeePaekL_one (by norm_num)

private lemma scaleGL_two_ellipticTau_one :
    TauCeti.scaleGL 2 •
      ellipticTau (ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo zero_lt_one)) =
      UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [TauCeti.coe_scaleGL_smul, ellipticTau_ofReal_ellipticLambda zero_lt_one, UpperHalfPlane.coe_I]
  change (2 : ℂ) * (Complex.I * ((1 / 2 : ℝ) : ℂ)) = Complex.I
  push_cast; ring

private lemma scaleGL_two_ellipticTau_three :
    TauCeti.scaleGL 2 •
      ellipticTau (ofReal_mem_ellipticDomain
        (Real.ellipticLambda_mem_Ioo (by norm_num : (0 : ℝ) < 3))) =
      TauCeti.scaleGL 3 • UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [TauCeti.coe_scaleGL_smul, TauCeti.coe_scaleGL_smul,
    ellipticTau_ofReal_ellipticLambda (by norm_num : (0 : ℝ) < 3), UpperHalfPlane.coe_I]
  change (2 : ℂ) * (Complex.I * ((3 / 2 : ℝ) : ℂ)) = (3 : ℂ) * Complex.I
  push_cast; ring

private lemma E₄_I_eq_jacobiTheta₃_one_pow_eight :
    E₄ UpperHalfPlane.I = ((3 / 4 * Real.jacobiTheta₃ 1 ^ 8 : ℝ) : ℂ) := by
  have hx1 := ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo zero_lt_one)
  have hE4 := E₄_two_mul_ellipticTau hx1
  have hlam1 : Real.ellipticLambda 1 = 1 / 2 := by
    have h := Real.ellipticLambda_inv zero_lt_one; rw [div_one] at h; linarith
  rw [scaleGL_two_ellipticTau_one, ellipticScale_ofReal_ellipticLambda zero_lt_one, hlam1] at hE4
  rw [hE4]; push_cast; ring

private lemma ellipticLambda_three_lt_half : Real.ellipticLambda 3 < 1 / 2 := by
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have hmem := Real.ellipticLambda_mem_Ioo ht3
  have hE6_ell := E₆_two_mul_ellipticTau (ofReal_mem_ellipticDomain hmem)
  rw [scaleGL_two_ellipticTau_three, ellipticScale_ofReal_ellipticLambda ht3] at hE6_ell
  have hE6_ell_re : (E₆ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      Real.jacobiTheta₃ 3 ^ 12 * (1 + Real.ellipticLambda 3) *
        (1 - Real.ellipticLambda 3 / 2) * (1 - 2 * Real.ellipticLambda 3) := by
    have hC : E₆ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
        ((Real.jacobiTheta₃ 3 ^ 12 * (1 + Real.ellipticLambda 3) *
          (1 - Real.ellipticLambda 3 / 2) * (1 - 2 * Real.ellipticLambda 3) : ℝ) : ℂ) := by
      rw [hE6_ell]; push_cast; ring
    rw [hC, Complex.ofReal_re]
  have hE6_pos : 0 < (E₆ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re := by
    have h3 := E₆_three_mul_I
    have hI_eq : E₄ UpperHalfPlane.I = ((E₄ UpperHalfPlane.I).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact E₄_I_im)
    rw [hI_eq, ← Complex.ofReal_mul] at h3
    rw [h3, Complex.ofReal_re]
    have hE4pos : 0 < (E₄ UpperHalfPlane.I).re := E₄_I_re_gt_zero
    have h35 : 0 < 3 + 5 * Real.sqrt 3 := by positivity
    exact mul_pos (mul_pos (div_pos (mul_pos (mul_pos (by norm_num) h35)
      (Real.sqrt_pos.mpr (by positivity))) (by norm_num))
      (Real.sqrt_pos.mpr hE4pos)) hE4pos
  rw [hE6_ell_re] at hE6_pos
  have hfac_pos : 0 < Real.jacobiTheta₃ 3 ^ 12 * (1 + Real.ellipticLambda 3) *
      (1 - Real.ellipticLambda 3 / 2) := by
    have hθ3 : 0 < Real.jacobiTheta₃ 3 := Real.jacobiTheta₃_pos ht3
    have h1x : 0 < 1 + Real.ellipticLambda 3 := by linarith [hmem.1]
    have h2x : 0 < 1 - Real.ellipticLambda 3 / 2 := by linarith [hmem.2]
    positivity
  linarith [pos_of_mul_pos_right hE6_pos hfac_pos.le]

private lemma two_sub_sqrt_three_bounds :
    0 < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma ellipticLambda_three_mul_one_sub :
    Real.ellipticLambda 3 * (1 - Real.ellipticLambda 3) = (2 - Real.sqrt 3) ^ 4 / 4 := by
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have hmem := Real.ellipticLambda_mem_Ioo ht3
  have hx3 := ofReal_mem_ellipticDomain hmem
  set x₃ : ℝ := Real.ellipticLambda 3
  set u : ℝ := x₃ * (1 - x₃)
  have hu0 : 0 < u := mul_pos hmem.1 (sub_pos.mpr hmem.2)
  have hu1 : u < 1 := by dsimp only [u]; nlinarith [hmem.1, hmem.2]
  have hE4_ell := E₄_two_mul_ellipticTau hx3
  have hE6_ell := E₆_two_mul_ellipticTau hx3
  rw [scaleGL_two_ellipticTau_three, ellipticScale_ofReal_ellipticLambda ht3] at hE4_ell hE6_ell
  have hΔ_re : (discriminant (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      Real.jacobiTheta₃ 3 ^ 24 * u ^ 2 / 256 := by
    have hC : discriminant (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
        ((Real.jacobiTheta₃ 3 ^ 24 * u ^ 2 / 256 : ℝ) : ℂ) := by
      rw [discriminant_eq_E₄_cube_sub_E₆_sq, hE4_ell, hE6_ell]; dsimp only [u, x₃]; push_cast; ring
    rw [hC, Complex.ofReal_re]
  have hE4_re : (E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      Real.jacobiTheta₃ 3 ^ 8 * (1 - u) := by
    have hC : E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
        ((Real.jacobiTheta₃ 3 ^ 8 * (1 - u) : ℝ) : ℂ) := by
      rw [hE4_ell]; dsimp only [u, x₃]; push_cast; ring
    rw [hC, Complex.ofReal_re]
  have hI_eq : E₄ UpperHalfPlane.I = ((E₄ UpperHalfPlane.I).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact E₄_I_im)
  have hE4_3I : (E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      (21 + 20 * Real.sqrt 3) / 81 * (E₄ UpperHalfPlane.I).re := by
    have h := E₄_three_mul_I; rw [hI_eq, ← Complex.ofReal_mul] at h; rw [h, Complex.ofReal_re]
  have hΔ_3I : (discriminant (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      (7 - 4 * Real.sqrt 3) / 34012224 * (E₄ UpperHalfPlane.I).re ^ 3 := by
    have h := discriminant_three_mul_I
    rw [hI_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h; rw [h, Complex.ofReal_re]
  have hrel : (21 + 20 * Real.sqrt 3) ^ 3 * u ^ 2 = 4 * (7 - 4 * Real.sqrt 3) * (1 - u) ^ 3 := by
    have hcube : Real.jacobiTheta₃ 3 ^ 24 * (1 - u) ^ 3 =
        ((21 + 20 * Real.sqrt 3) / 81) ^ 3 * (E₄ UpperHalfPlane.I).re ^ 3 := by
      calc Real.jacobiTheta₃ 3 ^ 24 * (1 - u) ^ 3
          = (Real.jacobiTheta₃ 3 ^ 8 * (1 - u)) ^ 3 := by ring
        _ = ((21 + 20 * Real.sqrt 3) / 81 * (E₄ UpperHalfPlane.I).re) ^ 3 := by
            rw [← hE4_re, hE4_3I]
        _ = _ := by ring
    have cross : (Real.jacobiTheta₃ 3 ^ 24 * u ^ 2 / 256) *
          (((21 + 20 * Real.sqrt 3) / 81) ^ 3 * (E₄ UpperHalfPlane.I).re ^ 3) =
        ((7 - 4 * Real.sqrt 3) / 34012224 * (E₄ UpperHalfPlane.I).re ^ 3) *
          (Real.jacobiTheta₃ 3 ^ 24 * (1 - u) ^ 3) := by
      rw [← hcube, ← hΔ_re, hΔ_3I]
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 24 (Real.jacobiTheta₃_pos ht3).ne')
      (pow_ne_zero 3 E₄_I_re_gt_zero.ne')) ?_
    linear_combination (256 * 81 ^ 3) * cross
  set u₀ : ℝ := (2 - Real.sqrt 3) ^ 4 / 4
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h2m3_pos, h2m3_lt⟩ := two_sub_sqrt_three_bounds
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_lt : u₀ < 1 := by
    dsimp only [u₀]; linarith [pow_lt_one₀ h2m3_pos.le h2m3_lt (by decide : 4 ≠ 0)]
  have hsq74 : (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by linear_combination hs3
  have hu₀_eq : u₀ = (7 - 4 * Real.sqrt 3) ^ 2 / 4 := by
    dsimp only [u₀]; rw [show (2 - Real.sqrt 3) ^ 4 = ((2 - Real.sqrt 3) ^ 2) ^ 2 by ring, hsq74]
  have h1mu₀_eq : 1 - u₀ = (7 - 4 * Real.sqrt 3) * (21 + 20 * Real.sqrt 3) / 4 := by
    rw [hu₀_eq]; linear_combination 16 * hs3
  have hrel₀ :
      (21 + 20 * Real.sqrt 3) ^ 3 * u₀ ^ 2 = 4 * (7 - 4 * Real.sqrt 3) * (1 - u₀) ^ 3 := by
    rw [h1mu₀_eq, hu₀_eq]; ring
  have h74_pos : 0 < 7 - 4 * Real.sqrt 3 := by rw [← hsq74]; positivity
  have h21_pos : 0 < (21 + 20 * Real.sqrt 3) ^ 3 := by positivity
  by_contra hne
  rcases lt_trichotomy u u₀ with hlt | heq | hgt
  · linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hu0.le two_ne_zero) h21_pos,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith : 1 - u₀ < 1 - u) (by linarith)
        (by decide : 3 ≠ 0)) (by positivity : 0 < 4 * (7 - 4 * Real.sqrt 3))]
  · exact hne heq
  · linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgt hu₀_pos.le two_ne_zero) h21_pos,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith : 1 - u < 1 - u₀) (by linarith)
        (by decide : 3 ≠ 0)) (by positivity : 0 < 4 * (7 - 4 * Real.sqrt 3))]

private lemma ellipticLambda_three_eq :
    Real.ellipticLambda 3 =
      (1 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) / 2 := by
  have hlt := ellipticLambda_three_lt_half
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    rw [rpow_pow_nat (by norm_num), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have h2m3_pos := two_sub_sqrt_three_bounds.1
  have hsq74 : (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by linear_combination hs3
  have hsq : (1 - 2 * Real.ellipticLambda 3) ^ 2 =
      (2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) ^ 2 := by
    calc (1 - 2 * Real.ellipticLambda 3) ^ 2
        = 1 - 4 * (Real.ellipticLambda 3 * (1 - Real.ellipticLambda 3)) := by ring
      _ = 1 - ((2 - Real.sqrt 3) ^ 2) ^ 2 := by rw [ellipticLambda_three_mul_one_sub]; ring
      _ = 8 * Real.sqrt 3 * (7 - 4 * Real.sqrt 3) := by rw [hsq74]; linear_combination 16 * hs3
      _ = (2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hs2, hq3, hsq74]; ring
  linarith [(sq_eq_sq₀ (by linarith) (by positivity)).mp hsq]

private lemma jacobiTheta₃_three_pow_eight :
    Real.jacobiTheta₃ 3 ^ 8 = (2 + Real.sqrt 3) ^ 2 / 27 * Real.jacobiTheta₃ 1 ^ 8 := by
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have hE4_ell := E₄_two_mul_ellipticTau
    (ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo ht3))
  rw [scaleGL_two_ellipticTau_three, ellipticScale_ofReal_ellipticLambda ht3] at hE4_ell
  have hE4_re : (E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      Real.jacobiTheta₃ 3 ^ 8 * (1 - Real.ellipticLambda 3 * (1 - Real.ellipticLambda 3)) := by
    have hC : E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
        ((Real.jacobiTheta₃ 3 ^ 8 *
          (1 - Real.ellipticLambda 3 * (1 - Real.ellipticLambda 3)) : ℝ) : ℂ) := by
      rw [hE4_ell]; push_cast; ring
    rw [hC, Complex.ofReal_re]
  have hE4_3I : (E₄ (TauCeti.scaleGL 3 • UpperHalfPlane.I)).re =
      (21 + 20 * Real.sqrt 3) / 81 * (3 / 4 * Real.jacobiTheta₃ 1 ^ 8) := by
    have h := E₄_three_mul_I
    rw [E₄_I_eq_jacobiTheta₃_one_pow_eight, ← Complex.ofReal_mul] at h
    rw [h, Complex.ofReal_re]
  rw [ellipticLambda_three_mul_one_sub, hE4_3I] at hE4_re
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq74 : (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by linear_combination hs3
  have hfac : 1 - (2 - Real.sqrt 3) ^ 4 / 4 =
      (2 - Real.sqrt 3) ^ 2 * (21 + 20 * Real.sqrt 3) / 4 := by
    rw [show (2 - Real.sqrt 3) ^ 4 = ((2 - Real.sqrt 3) ^ 2) ^ 2 by ring, hsq74]
    linear_combination 16 * hs3
  have hprod1_base : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by linear_combination -hs3
  have hprod1 : (2 - Real.sqrt 3) ^ 2 * (2 + Real.sqrt 3) ^ 2 = 1 := by
    calc (2 - Real.sqrt 3) ^ 2 * (2 + Real.sqrt 3) ^ 2
        = ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) ^ 2 := by ring
      _ = 1 := by rw [hprod1_base]; norm_num
  rw [hfac] at hE4_re
  have hstep : Real.jacobiTheta₃ 3 ^ 8 * (2 - Real.sqrt 3) ^ 2 =
      Real.jacobiTheta₃ 1 ^ 8 / 27 :=
    mul_right_cancel₀ (by positivity : (21 + 20 * Real.sqrt 3 : ℝ) ≠ 0)
      (by linear_combination 4 * hE4_re.symm)
  calc Real.jacobiTheta₃ 3 ^ 8
      = (Real.jacobiTheta₃ 3 ^ 8 * (2 - Real.sqrt 3) ^ 2) * (2 + Real.sqrt 3) ^ 2 := by
          linear_combination -Real.jacobiTheta₃ 3 ^ 8 * hprod1
    _ = (2 + Real.sqrt 3) ^ 2 / 27 * Real.jacobiTheta₃ 1 ^ 8 := by rw [hstep]; ring

private lemma eta_three_mul_I_re_pow_24 :
    (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 24 =
      (2 - Real.sqrt 3) ^ 2 / (2 ^ 12 * 3 ^ 9) * Real.jacobiTheta₃ 1 ^ 24 := by
  have hy3 : (0 : ℝ) < 3 := by norm_num
  have heta_eq : ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ)) =
      ((ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact Real.eta_I_mul_im hy3)
  have htau : ((TauCeti.scaleGL 3 • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I * ((3 : ℝ) : ℂ) := by
    rw [TauCeti.coe_scaleGL_smul, UpperHalfPlane.coe_I]; push_cast; ring
  have hΔ : discriminant (TauCeti.scaleGL 3 • UpperHalfPlane.I) =
      (((ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 24 : ℝ) : ℂ) := by
    change ModularForm.eta ((TauCeti.scaleGL 3 • UpperHalfPlane.I : ℍ) : ℂ) ^ 24 = _
    conv_lhs => rw [htau, heta_eq]
    exact (Complex.ofReal_pow _ 24).symm
  have h3I := discriminant_three_mul_I
  rw [hΔ, E₄_I_eq_jacobiTheta₃_one_pow_eight, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h3I
  have hre := congrArg Complex.re h3I
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (7 - 4 * Real.sqrt 3 : ℝ) = (2 - Real.sqrt 3) ^ 2 by linear_combination -hs3] at hre
  rw [hre]; ring

private lemma level_nine_base_identities :
    let A := (1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3)
    A ^ 2 = 1 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (1 / 4 : ℝ) ∧
    2 * Real.ellipticLambda 3 * A ^ 4 = (2 - Real.sqrt 3) ^ 2 ∧
    (1 - Real.ellipticLambda 3) / Real.ellipticLambda 3 = A ^ 8 := by
  intro A
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hq3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    rw [rpow_pow_nat (by norm_num), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hA2 : A ^ 2 =
      1 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [A]; rw [hs6]
    linear_combination (1 / 4) * hs3 + (1 / 4) * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * hs2 + (1 / 2) * hq3
  have hA2_fac : A ^ 2 = (1 + Real.sqrt 3) * (2 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) / 2 := by
    rw [hA2, hs6]; ring
  have hA4 : A ^ 4 =
      (2 + Real.sqrt 3) * (2 + Real.sqrt 3 + 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by
    have p1 : (1 + Real.sqrt 3) ^ 2 / 2 = 2 + Real.sqrt 3 := by linear_combination hs3 / 2
    have p2 : (2 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 2 =
        2 + Real.sqrt 3 + 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
      linear_combination (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 2) * hs2 + hq3
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ = ((1 + Real.sqrt 3) ^ 2 / 2) *
            ((2 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / 2) := by rw [hA2_fac]; ring
      _ = _ := by rw [p1, p2]
  have hprod1 : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by linear_combination -hs3
  have hxA4 : 2 * Real.ellipticLambda 3 * A ^ 4 = (2 - Real.sqrt 3) ^ 2 := by
    rw [ellipticLambda_three_eq, hA4]
    have hstep1 : (1 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) *
        (2 + Real.sqrt 3) = 2 + Real.sqrt 3 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
      linear_combination -2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * hprod1
    calc 2 * ((1 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) / 2) *
          ((2 + Real.sqrt 3) * (2 + Real.sqrt 3 + 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)))
        = ((1 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * (2 - Real.sqrt 3)) *
            (2 + Real.sqrt 3)) *
            (2 + Real.sqrt 3 + 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (2 + Real.sqrt 3 - 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) *
            (2 + Real.sqrt 3 + 2 * Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by rw [hstep1]
      _ = (2 - Real.sqrt 3) ^ 2 := by
            linear_combination -4 * (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) * hs2 - 8 * hq3
  have hx_pos : 0 < Real.ellipticLambda 3 := (Real.ellipticLambda_mem_Ioo (by norm_num)).1
  have hratio : (1 - Real.ellipticLambda 3) / Real.ellipticLambda 3 = A ^ 8 := by
    rw [div_eq_iff hx_pos.ne']
    have hu4 : 4 * (Real.ellipticLambda 3 * (1 - Real.ellipticLambda 3)) =
        (2 - Real.sqrt 3) ^ 4 := by rw [ellipticLambda_three_mul_one_sub]; ring
    have hsq4 : (2 * Real.ellipticLambda 3 * A ^ 4) ^ 2 = (2 - Real.sqrt 3) ^ 4 := by
      rw [hxA4]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hx_pos.ne')
      (by linear_combination hu4 - hsq4)
  exact ⟨hA2, hxA4, hratio⟩

private lemma jacobiTheta₄_div_theta₂_three :
    Real.jacobiTheta₄ 3 / Real.theta₂ 3 =
      ((1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3)) ^ 2 := by
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have h2_pos : 0 < Real.theta₂ 3 := Real.theta₂_pos ht3
  have h3_pos : 0 < Real.jacobiTheta₃ 3 := Real.jacobiTheta₃_pos ht3
  have h4_pos : 0 < Real.jacobiTheta₄ 3 := Real.jacobiTheta₄_pos ht3
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
  have hlam2 := Real.ellipticLambda_eq_theta₂_div_jacobiTheta₃ ht3
  have hlam4 : (Real.jacobiTheta₄ 3 / Real.jacobiTheta₃ 3) ^ 4 =
      1 - Real.ellipticLambda 3 := by linarith [Real.ellipticLambda_def 3]
  have hrat4 : (Real.jacobiTheta₄ 3 / Real.theta₂ 3) ^ 4 =
      (1 - Real.ellipticLambda 3) / Real.ellipticLambda 3 := by
    rw [← hlam4, hlam2]; field_simp [h3_pos.ne', h2_pos.ne']
  rw [hrat4, level_nine_base_identities.2.2]; ring

/-- Second identity of **Lemma `\label{l2}`** (`main.tex` line 2497):
$l'_{9, 1} = \frac{1}{2}(1 + \sqrt{2}\,3^{1/4} + \sqrt{3})$. -/
theorem yiLeePaekLPrime_nine_one :
    yiLeePaekLPrime 9 1 =
      (1 / 2) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) := by
  have h91 := (yiLeePaek_nine_sq 1 zero_le_one).2
  rw [one_pow, show (-3 : ℝ) * 1 * Real.pi = (-Real.pi) * 3 by ring] at h91
  rw [h91]
  set q : ℝ := Real.exp (-Real.pi * (1 / 3))
  set A : ℝ := (1 / 2) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3)
  have hq_abs : |q| < 1 := abs_exp_neg_pi_mul_lt_one (by norm_num)
  have hq9_abs : |Real.exp (-Real.pi * 3)| < 1 := abs_exp_neg_pi_mul_lt_one (by norm_num)
  have hlhs_pos : 0 < thetaPsi q / (Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 3))) :=
    div_pos (thetaPsi_pos hq_abs)
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _))
        (thetaPsi_pos hq9_abs))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  refine (sq_eq_sq₀ hlhs_pos.le hA_pos.le).mp ?_
  rw [← jacobiTheta₄_div_theta₂_three]
  have h1 : thetaPsi q ^ 2 * Real.jacobiTheta₄ (1 / 3) =
      Real.exp (Real.pi * (1 / 3) / 4) *
        (ModularForm.eta (Complex.I * ((1 / 3 : ℝ) : ℂ))).re ^ 3 :=
    thetaPsi_exp_sq_mul_jacobiTheta₄ (by norm_num : (0 : ℝ) < 1 / 3)
  have h2 := thetaPsi_exp_sq_mul_jacobiTheta₄ (by norm_num : (0 : ℝ) < 3)
  have heta_inv := congrArg Complex.re (Real.eta_I_div_eq_sqrt_mul_eta_I_mul
    (by norm_num : (0 : ℝ) < 3))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show Complex.I / ((3 : ℝ) : ℂ) = Complex.I * ((1 / 3 : ℝ) : ℂ) by push_cast; ring] at heta_inv
  rw [Real.jacobiTheta₄_one_div (by norm_num : (0 : ℝ) < 3), heta_inv] at h1
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hexp : q ^ 2 * Real.exp (Real.pi * 3 / 4) = Real.exp (Real.pi * (1 / 3) / 4) := by
    dsimp only [q]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2_pos : 0 < Real.theta₂ 3 := Real.theta₂_pos (by norm_num)
  have hpsi3_pos : 0 < thetaPsi (Real.exp (-Real.pi * 3)) := thetaPsi_pos hq9_abs
  have hden_ne : Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 3)) ≠ 0 := by positivity
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)]
  refine mul_right_cancel₀
    (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)) h2_pos.ne') ?_
  calc thetaPsi q ^ 2 * (Real.sqrt 3 * Real.theta₂ 3)
      = Real.exp (Real.pi * (1 / 3) / 4) *
          (Real.sqrt 3 * (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re) ^ 3 := h1
    _ = q ^ 2 * Real.exp (Real.pi * 3 / 4) *
          (Real.sqrt 3 * (Real.sqrt 3 ^ 2) *
            (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 3) := by rw [← hexp]; ring
    _ = Real.sqrt 3 ^ 2 * q ^ 2 *
          (Real.exp (Real.pi * 3 / 4) * (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 3) *
          Real.sqrt 3 := by rw [hs3]; ring
    _ = (Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 3))) ^ 2 *
          (Real.jacobiTheta₄ 3 * Real.sqrt 3) := by rw [← h2]; ring
    _ = Real.jacobiTheta₄ 3 / Real.theta₂ 3 *
          (Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 3))) ^ 2 *
          (Real.sqrt 3 * Real.theta₂ 3) := by field_simp [h2_pos.ne']

/-- Third identity of **Lemma `\label{l2}`** (`main.tex` lines 2498–2501):
$\psi(e^{-3\pi}) = 2^{-1/8} 3^{-3/8} e^{3\pi/8} (1 + \sqrt{2}\,3^{1/4} + \sqrt{3})^{-1/2}
\frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem thetaPsi_exp_neg_three_pi :
    thetaPsi (Real.exp (-3 * Real.pi)) =
      (2 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.exp (3 * Real.pi / 8) *
        (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) ^ (-1 / 2 : ℝ) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  rw [← Real.jacobiTheta₃_one_eq_Gamma_three_fourths,
    show (-3 : ℝ) * Real.pi = -Real.pi * 3 by ring]
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have hlhs_pos : 0 < thetaPsi (Real.exp (-Real.pi * 3)) :=
    thetaPsi_pos (abs_exp_neg_pi_mul_lt_one ht3)
  have hθ1_pos : 0 < Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_pos zero_lt_one
  have hθ4_pos : 0 < Real.jacobiTheta₄ 3 := Real.jacobiTheta₄_pos ht3
  set S : ℝ := 1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hrhs_pos : 0 < (2 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) *
      Real.exp (3 * Real.pi / 8) * S ^ (-1 / 2 : ℝ) * Real.jacobiTheta₃ 1 := by positivity
  refine (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by decide : 16 ≠ 0)).mp ?_
  refine mul_right_cancel₀ (pow_ne_zero 8 hθ4_pos.ne') ?_
  have hsq := thetaPsi_exp_sq_mul_jacobiTheta₄ ht3
  have hlhs16 : thetaPsi (Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₄ 3 ^ 8 =
      Real.exp (6 * Real.pi) *
        ((2 - Real.sqrt 3) ^ 2 / (2 ^ 12 * 3 ^ 9) * Real.jacobiTheta₃ 1 ^ 24) := by
    calc thetaPsi (Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₄ 3 ^ 8
        = (Real.exp (Real.pi * 3 / 4)) ^ 8 *
            (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 24 := by
            rw [show thetaPsi (Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₄ 3 ^ 8 =
              (thetaPsi (Real.exp (-Real.pi * 3)) ^ 2 * Real.jacobiTheta₄ 3) ^ 8 by ring, hsq]; ring
      _ = _ := by rw [eta_three_mul_I_re_pow_24, ← Real.exp_nat_mul]; congr 2; ring
  have hθ4_8 : Real.jacobiTheta₄ 3 ^ 8 =
      (1 - Real.ellipticLambda 3) ^ 2 * Real.jacobiTheta₃ 3 ^ 8 := by
    have hlam := Real.ellipticLambda_def 3
    have h4 : Real.jacobiTheta₄ 3 ^ 4 =
        (1 - Real.ellipticLambda 3) * Real.jacobiTheta₃ 3 ^ 4 := by
      field_simp [(Real.jacobiTheta₃_pos ht3).ne'] at hlam; linarith
    calc Real.jacobiTheta₄ 3 ^ 8 = (Real.jacobiTheta₄ 3 ^ 4) ^ 2 := by ring
      _ = (1 - Real.ellipticLambda 3) ^ 2 * Real.jacobiTheta₃ 3 ^ 8 := by rw [h4]; ring
  have hbase := level_nine_base_identities
  have h1mx : 2 * (1 - Real.ellipticLambda 3) = (2 - Real.sqrt 3) ^ 2 * (S / 2) ^ 4 := by
    have hr := (div_eq_iff (Real.ellipticLambda_mem_Ioo ht3).1.ne').mp hbase.2.2
    dsimp only [S]
    rw [show (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) / 2 =
        (1 / 2) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) by ring]
    set A : ℝ := (1 / 2) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3)
    calc 2 * (1 - Real.ellipticLambda 3) = (2 * Real.ellipticLambda 3 * A ^ 4) * A ^ 4 := by
          rw [hr]; ring
      _ = (2 - Real.sqrt 3) ^ 2 * A ^ 4 := by rw [hbase.2.1]
  have hrhs16 : ((2 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) *
      Real.exp (3 * Real.pi / 8) * S ^ (-1 / 2 : ℝ) * Real.jacobiTheta₃ 1) ^ 16 =
      (1 / 4) * (1 / 729) * Real.exp (6 * Real.pi) *
        (S ^ 8)⁻¹ * Real.jacobiTheta₃ 1 ^ 16 := by
    have p2 : ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ 16 = 1 / 4 := by
      rw [rpow_pow_nat (by norm_num)]; norm_num
    have p3 : ((3 : ℝ) ^ (-3 / 8 : ℝ)) ^ 16 = 1 / 729 := by
      rw [rpow_pow_nat (by norm_num)]; norm_num
    have pexp : (Real.exp (3 * Real.pi / 8)) ^ 16 = Real.exp (6 * Real.pi) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have pS : (S ^ (-1 / 2 : ℝ)) ^ 16 = (S ^ 8)⁻¹ := by
      rw [rpow_pow_nat hS_pos.le, show (-1 / 2 : ℝ) * (16 : ℕ) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hS_pos.le, Real.rpow_natCast]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, p2, p3, pexp, pS]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod1 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by linear_combination -hs3
  rw [hlhs16, hrhs16, hθ4_8, jacobiTheta₃_three_pow_eight]
  have h1mx_sq : (1 - Real.ellipticLambda 3) ^ 2 = (2 - Real.sqrt 3) ^ 4 * S ^ 8 / 2 ^ 10 := by
    have hsq2 : (2 * (1 - Real.ellipticLambda 3)) ^ 2 =
        ((2 - Real.sqrt 3) ^ 2 * (S / 2) ^ 4) ^ 2 := by rw [h1mx]
    linear_combination hsq2 / 4
  have hp42 : (2 - Real.sqrt 3) ^ 4 * (2 + Real.sqrt 3) ^ 2 = (2 - Real.sqrt 3) ^ 2 := by
    calc (2 - Real.sqrt 3) ^ 4 * (2 + Real.sqrt 3) ^ 2
        = (2 - Real.sqrt 3) ^ 2 * ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) ^ 2 := by ring
      _ = (2 - Real.sqrt 3) ^ 2 := by rw [hprod1]; ring
  rw [h1mx_sq]
  calc Real.exp (6 * Real.pi) *
        ((2 - Real.sqrt 3) ^ 2 / (2 ^ 12 * 3 ^ 9) * Real.jacobiTheta₃ 1 ^ 24)
      = 1 / 4 * (1 / 729) * Real.exp (6 * Real.pi) * ((S ^ 8)⁻¹ * S ^ 8) *
          Real.jacobiTheta₃ 1 ^ 16 *
          (((2 - Real.sqrt 3) ^ 4 * (2 + Real.sqrt 3) ^ 2) / (2 ^ 10 * 27) *
            Real.jacobiTheta₃ 1 ^ 8) := by
          rw [inv_mul_cancel₀ (pow_ne_zero 8 hS_pos.ne'), hp42]; ring
    _ = _ := by ring

/-- Fourth identity of **Lemma `\label{l2}`** (`main.tex` lines 2502–2505):
$\psi(-e^{-3\pi}) = 2^{-3/4} 3^{-1/2} e^{3\pi/8} (2\sqrt{3} - 3)^{1/4}
\frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem thetaPsi_neg_exp_neg_three_pi :
    thetaPsi (-Real.exp (-3 * Real.pi)) =
      (2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (3 * Real.pi / 8) *
        (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  rw [← Real.jacobiTheta₃_one_eq_Gamma_three_fourths,
    show (-3 : ℝ) * Real.pi = -Real.pi * 3 by ring]
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2s3_eq : 2 * Real.sqrt 3 - 3 = Real.sqrt 3 * (2 - Real.sqrt 3) := by
    linear_combination hs3
  have h2s3_pos : 0 < 2 * Real.sqrt 3 - 3 := by
    rw [h2s3_eq]; exact mul_pos (Real.sqrt_pos.mpr ht3) two_sub_sqrt_three_bounds.1
  have hlhs_pos : 0 < thetaPsi (-Real.exp (-Real.pi * 3)) :=
    thetaPsi_neg_pos (abs_exp_neg_pi_mul_lt_one ht3)
  have hθ1_pos : 0 < Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_pos zero_lt_one
  have hθ3_pos : 0 < Real.jacobiTheta₃ 3 := Real.jacobiTheta₃_pos ht3
  have hrhs_pos : 0 < (2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) *
      Real.exp (3 * Real.pi / 8) * (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
      Real.jacobiTheta₃ 1 := by positivity
  refine (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by decide : 16 ≠ 0)).mp ?_
  refine mul_right_cancel₀ (pow_ne_zero 8 hθ3_pos.ne') ?_
  have hsq := thetaPsi_neg_exp_sq_mul_jacobiTheta₃ ht3
  have hlhs16 : thetaPsi (-Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₃ 3 ^ 8 =
      Real.exp (6 * Real.pi) *
        ((2 - Real.sqrt 3) ^ 2 / (2 ^ 12 * 3 ^ 9) * Real.jacobiTheta₃ 1 ^ 24) := by
    calc thetaPsi (-Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₃ 3 ^ 8
        = (Real.exp (Real.pi * 3 / 4)) ^ 8 *
            (ModularForm.eta (Complex.I * ((3 : ℝ) : ℂ))).re ^ 24 := by
            rw [show thetaPsi (-Real.exp (-Real.pi * 3)) ^ 16 * Real.jacobiTheta₃ 3 ^ 8 =
              (thetaPsi (-Real.exp (-Real.pi * 3)) ^ 2 * Real.jacobiTheta₃ 3) ^ 8 by ring, hsq]
            ring
      _ = _ := by rw [eta_three_mul_I_re_pow_24, ← Real.exp_nat_mul]; congr 2; ring
  have hrhs16 : ((2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) *
      Real.exp (3 * Real.pi / 8) * (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
      Real.jacobiTheta₃ 1) ^ 16 =
      (1 / 2 ^ 12) * (1 / 3 ^ 8) * Real.exp (6 * Real.pi) *
        (2 * Real.sqrt 3 - 3) ^ 4 * Real.jacobiTheta₃ 1 ^ 16 := by
    have p2 : ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ 16 = 1 / 2 ^ 12 := by
      rw [rpow_pow_nat (by norm_num)]; norm_num
    have p3 : ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ 16 = 1 / 3 ^ 8 := by
      rw [rpow_pow_nat (by norm_num)]; norm_num
    have pexp : (Real.exp (3 * Real.pi / 8)) ^ 16 = Real.exp (6 * Real.pi) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have prad : ((2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ)) ^ 16 = (2 * Real.sqrt 3 - 3) ^ 4 := by
      rw [rpow_pow_nat h2s3_pos.le, show (1 / 4 : ℝ) * (16 : ℕ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, p2, p3, pexp, prad]
  have hprod1 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by linear_combination -hs3
  have hrad : (2 * Real.sqrt 3 - 3) ^ 4 * (2 + Real.sqrt 3) ^ 2 = 9 * (2 - Real.sqrt 3) ^ 2 := by
    rw [h2s3_eq]
    calc (Real.sqrt 3 * (2 - Real.sqrt 3)) ^ 4 * (2 + Real.sqrt 3) ^ 2
        = (Real.sqrt 3 ^ 2) ^ 2 * (2 - Real.sqrt 3) ^ 2 *
            ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) ^ 2 := by ring
      _ = 9 * (2 - Real.sqrt 3) ^ 2 := by rw [hs3, hprod1]; ring
  rw [hlhs16, hrhs16, jacobiTheta₃_three_pow_eight]
  calc Real.exp (6 * Real.pi) *
        ((2 - Real.sqrt 3) ^ 2 / (2 ^ 12 * 3 ^ 9) * Real.jacobiTheta₃ 1 ^ 24)
      = 1 / 2 ^ 12 * (1 / 3 ^ 8) * Real.exp (6 * Real.pi) *
          ((9 * (2 - Real.sqrt 3) ^ 2) / 27) * Real.jacobiTheta₃ 1 ^ 24 := by ring
    _ = _ := by rw [← hrad]; ring

/-! ### 4. Special Values $\varepsilon(\pm e^{-\pi})$ (Theorem `\label{t6}`) -/

/-- First evaluation of **Theorem `\label{t6}`** (`main.tex` lines 2522–2529):
$\varepsilon(e^{-\pi}) = 2^{-9/8} 3^{-3/8} e^{\pi/24}
\frac{1 + \sqrt{3} + \sqrt{2}\cdot 3^{3/4}}{(1 + \sqrt{3} + \sqrt{2}\,3^{1/4})^{1/2}}
\frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem unsignedPentagonal_zero_exp_neg_pi :
    unsignedPentagonal 0 (Real.exp (-Real.pi)) =
      (2 : ℝ) ^ (-9 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.exp (Real.pi / 24) *
        ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) /
          (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  set q : ℝ := Real.exp (-Real.pi * (1 / 3))
  have hp2 := thetaPsi_eq_unsignedPentagonal_cube_add
    (q := q) (norm_exp_neg_pi_mul_lt_one (by norm_num))
  rw [show q ^ 3 = Real.exp (-Real.pi) by dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring,
    show q ^ 9 = Real.exp (-3 * Real.pi) by dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
    at hp2
  have hl91 := (yiLeePaek_nine_sq 1 zero_le_one).2
  rw [one_pow, show (-3 : ℝ) * 1 * Real.pi = -3 * Real.pi by ring, yiLeePaekLPrime_nine_one] at hl91
  have hpsi3_pos : 0 < thetaPsi (Real.exp (-3 * Real.pi)) := by
    rw [show (-3 : ℝ) * Real.pi = -Real.pi * 3 by ring]
    exact thetaPsi_pos (abs_exp_neg_pi_mul_lt_one (by norm_num))
  have hden_ne : Real.sqrt 3 * q * thetaPsi (Real.exp (-3 * Real.pi)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.exp_pos _).ne')
      hpsi3_pos.ne'
  have hpsi_q := ((div_eq_iff hden_ne).mp hl91.symm)
  have heps : unsignedPentagonal 0 (Real.exp (-Real.pi)) =
      ((1 / 2) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) *
        Real.sqrt 3 - 1) * q * thetaPsi (Real.exp (-3 * Real.pi)) := by
    linear_combination -hp2 + hpsi_q
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_34 : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 = (3 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hnum_alg : (1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) *
      Real.sqrt 3 - 1 =
      (1 / 2) * (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) := by
    linear_combination (1 / 2) * hs3 + (1 / 2) * Real.sqrt 2 * h3_34
  have h2_mul : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / 8 : ℝ) = (2 : ℝ) ^ (-9 / 8 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hexp_mul : q * Real.exp (3 * Real.pi / 8) = Real.exp (Real.pi / 24) := by
    dsimp only [q]; rw [← Real.exp_add]; congr 1; ring
  have hS_pos : 0 < 1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hrpow_inv : (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ (-1 / 2 : ℝ) =
      ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hS_pos.le]
  rw [heps, hnum_alg, thetaPsi_exp_neg_three_pi,
    show 1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3 =
      1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) by ring, hrpow_inv]
  calc (1 / 2) * (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) * q *
        ((2 : ℝ) ^ (-1 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.exp (3 * Real.pi / 8) *
          ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ))⁻¹ *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)))
      = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / 8 : ℝ)) * (3 : ℝ) ^ (-3 / 8 : ℝ) *
          (q * Real.exp (3 * Real.pi / 8)) *
          ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) /
            (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)) *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by ring
    _ = _ := by rw [h2_mul, hexp_mul]

/-- Second evaluation of **Theorem `\label{t6}`** (`main.tex` lines 2530–2536):
$\varepsilon(-e^{-\pi}) = 2^{-3/4} 3^{-1/2} e^{\pi/24} (1 + \sqrt{3}) (2\sqrt{3} - 3)^{1/4}
\frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem unsignedPentagonal_zero_neg_exp_neg_pi :
    unsignedPentagonal 0 (-Real.exp (-Real.pi)) =
      (2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (Real.pi / 24) *
        (1 + Real.sqrt 3) * (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  set q : ℝ := Real.exp (-Real.pi * (1 / 3))
  have hrmk := thetaPsi_neg_eq_unsignedPentagonal_neg_cube_sub
    (q := q) (norm_exp_neg_pi_mul_lt_one (by norm_num))
  rw [show q ^ 3 = Real.exp (-Real.pi) by dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring,
    show q ^ 9 = Real.exp (-3 * Real.pi) by dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
    at hrmk
  have hl91 := (yiLeePaek_nine_sq 1 zero_le_one).1
  rw [one_pow, show (-3 : ℝ) * 1 * Real.pi = -3 * Real.pi by ring, yiLeePaekL_nine_one] at hl91
  have hpsi3_pos : 0 < thetaPsi (-Real.exp (-3 * Real.pi)) := by
    rw [show (-3 : ℝ) * Real.pi = -Real.pi * 3 by ring]
    exact thetaPsi_neg_pos (abs_exp_neg_pi_mul_lt_one (by norm_num))
  have hden_ne : Real.sqrt 3 * q * thetaPsi (-Real.exp (-3 * Real.pi)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.exp_pos _).ne')
      hpsi3_pos.ne'
  have hpsi_q := (div_eq_one_iff_eq hden_ne).mp hl91.symm
  have heps : unsignedPentagonal 0 (-Real.exp (-Real.pi)) =
      (1 + Real.sqrt 3) * q * thetaPsi (-Real.exp (-3 * Real.pi)) := by
    linear_combination -hrmk + hpsi_q
  have hexp_mul : q * Real.exp (3 * Real.pi / 8) = Real.exp (Real.pi / 24) := by
    dsimp only [q]; rw [← Real.exp_add]; congr 1; ring
  rw [heps, thetaPsi_neg_exp_neg_three_pi]
  calc (1 + Real.sqrt 3) * q *
        ((2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (3 * Real.pi / 8) *
          (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)))
      = (2 : ℝ) ^ (-3 / 4 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ) *
          (q * Real.exp (3 * Real.pi / 8)) * (1 + Real.sqrt 3) *
          (2 * Real.sqrt 3 - 3) ^ (1 / 4 : ℝ) *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by ring
    _ = _ := by rw [hexp_mul]

/-! ### 5. Evaluations at $6\pi$ and $\varepsilon(e^{-2\pi})$ (`\label{l3}`, `\label{t7}`) -/

/-- First identity of **Lemma `\label{l3}`** (`main.tex` lines 2574–2575):
$l'_{9, 4} = 1 + \sqrt{3} + \frac{1}{2}(\sqrt{2} + \sqrt{6}) 3^{1/4}$. -/
theorem yiLeePaekLPrime_nine_four :
    yiLeePaekLPrime 9 4 =
      1 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
  have h94 := (yiLeePaek_nine_sq 2 zero_le_two).2
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (-3 : ℝ) * 2 * Real.pi = -Real.pi * 6 by ring] at h94
  rw [h94]
  set q : ℝ := Real.exp (-Real.pi * (2 / 3))
  have hpsi_q := thetaPsi_exp_eq_theta₂ (by norm_num : (0 : ℝ) < 2 / 3)
  have hpsi_q9 := thetaPsi_exp_eq_theta₂ (by norm_num : (0 : ℝ) < 6)
  rw [show (2 / 3 : ℝ) / 2 = 1 / 3 by norm_num,
    Real.theta₂_one_div (by norm_num : (0 : ℝ) < 3),
    show Real.pi * (2 / 3) / 8 = Real.pi / 12 by ring] at hpsi_q
  rw [show (6 : ℝ) / 2 = 3 by norm_num,
    show Real.pi * 6 / 8 = 3 * Real.pi / 4 by ring] at hpsi_q9
  have hexp : q * Real.exp (3 * Real.pi / 4) = Real.exp (Real.pi / 12) := by
    dsimp only [q]; rw [← Real.exp_add]; congr 1; ring
  have hquot : thetaPsi q / (Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 6))) =
      Real.jacobiTheta₄ 3 / Real.theta₂ 3 := by
    change thetaPsi (Real.exp (-Real.pi * (2 / 3))) /
      (Real.sqrt 3 * q * thetaPsi (Real.exp (-Real.pi * 6))) = _
    rw [hpsi_q, hpsi_q9, show Real.sqrt 3 * q *
      ((1 / 2) * Real.exp (3 * Real.pi / 4) * Real.theta₂ 3) =
      ((1 / 2) * Real.sqrt 3 * Real.exp (Real.pi / 12)) * Real.theta₂ 3 by
      rw [← hexp]; ring,
      show (1 / 2 : ℝ) * Real.exp (Real.pi / 12) * (Real.sqrt 3 * Real.jacobiTheta₄ 3) =
      ((1 / 2) * Real.sqrt 3 * Real.exp (Real.pi / 12)) * Real.jacobiTheta₄ 3 by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [hquot, jacobiTheta₄_div_theta₂_three, level_nine_base_identities.1]

/-- Second identity of **Lemma `\label{l3}`** (`main.tex` lines 2576–2581):
$\psi(e^{-6\pi}) = \frac{e^{3\pi/4}}{3^{3/8} (\sqrt{3} + 1)^{5/6}
(1 + \sqrt{3} + \sqrt{2}\cdot 3^{3/4})^{2/3}} \frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem thetaPsi_exp_neg_six_pi :
    thetaPsi (Real.exp (-6 * Real.pi)) =
      Real.exp (3 * Real.pi / 4) /
        ((3 : ℝ) ^ (3 / 8 : ℝ) * (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) *
          (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ)) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  rw [← Real.jacobiTheta₃_one_eq_Gamma_three_fourths,
    show (-6 : ℝ) * Real.pi = -Real.pi * 6 by ring]
  have hpsi6 := thetaPsi_exp_eq_theta₂ (by norm_num : (0 : ℝ) < 6)
  rw [show (6 : ℝ) / 2 = 3 by norm_num,
    show Real.pi * 6 / 8 = 3 * Real.pi / 4 by ring] at hpsi6
  rw [hpsi6]
  have ht3 : (0 : ℝ) < 3 := by norm_num
  have h2_pos : 0 < Real.theta₂ 3 := Real.theta₂_pos ht3
  have hθ1_pos : 0 < Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_pos zero_lt_one
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 by ring, hs2]; ring
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 by ring, hs3]; ring
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hs3]; norm_num
  have hq3_sq : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    rw [rpow_pow_nat (by norm_num), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hq3_cube : (3 : ℝ) ^ (3 / 4 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hcubic_raw :
      (2 * ((1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3))) ^ 3 =
        (Real.sqrt 3 + 1) * (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [hq3_cube]
    generalize hq3_gen : (3 : ℝ) ^ (1 / 4 : ℝ) = q₃ at hq3_sq ⊢
    have hq3_3 : q₃ ^ 3 = q₃ * Real.sqrt 3 := by
      rw [show q₃ ^ 3 = q₃ * q₃ ^ 2 by ring, hq3_sq]
    ring_nf
    rw [hq3_3, hq3_sq, hs2_3, hs2]
    ring_nf
    rw [hs3_4, hs3_3, hs3]
    ring
  have hxA4_raw : 2 * Real.ellipticLambda 3 *
      ((1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3)) ^ 4 =
      (2 - Real.sqrt 3) ^ 2 := level_nine_base_identities.2.1
  have hprod1 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by linear_combination -hs3
  have h2m3_s3 : (2 - Real.sqrt 3) * (Real.sqrt 3 + 1) ^ 2 = 2 := by
    ring_nf; rw [hs3_3]; ring
  have hB_pos_raw : 0 < 1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hs3_add1_pos : 0 < Real.sqrt 3 + 1 := by positivity
  have hlhs_pos : 0 < (1 / 2) * Real.exp (3 * Real.pi / 4) * Real.theta₂ 3 := by positivity
  have hθ2_24 : Real.theta₂ 3 ^ 24 =
      Real.ellipticLambda 3 ^ 6 * (Real.jacobiTheta₃ 3 ^ 8) ^ 3 := by
    have hlam := Real.ellipticLambda_eq_theta₂_div_jacobiTheta₃ ht3
    have h4 : Real.theta₂ 3 ^ 4 =
        Real.ellipticLambda 3 * Real.jacobiTheta₃ 3 ^ 4 := by
      field_simp [(Real.jacobiTheta₃_pos ht3).ne'] at hlam; linarith
    calc Real.theta₂ 3 ^ 24 = (Real.theta₂ 3 ^ 4) ^ 6 := by ring
      _ = Real.ellipticLambda 3 ^ 6 * (Real.jacobiTheta₃ 3 ^ 8) ^ 3 := by rw [h4]; ring
  have pexp : (Real.exp (3 * Real.pi / 4)) ^ 24 = Real.exp (18 * Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlhs24 : ((1 / 2 : ℝ) * Real.exp (3 * Real.pi / 4) * Real.theta₂ 3) ^ 24 =
      (1 / 2 ^ 24) * Real.exp (18 * Real.pi) *
        (Real.ellipticLambda 3 ^ 6 *
          ((2 + Real.sqrt 3) ^ 2 / 27 * Real.jacobiTheta₃ 1 ^ 8) ^ 3) := by
    rw [mul_pow, mul_pow, pexp, hθ2_24, jacobiTheta₃_three_pow_eight]; ring
  generalize 1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ) = B
    at hB_pos_raw hcubic_raw ⊢
  generalize (1 / 2 : ℝ) * (1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3) = A
    at hcubic_raw hxA4_raw
  generalize Real.sqrt 3 + 1 = D at hs3_add1_pos hcubic_raw h2m3_s3 ⊢
  have hrhs_pos : 0 < Real.exp (3 * Real.pi / 4) /
      ((3 : ℝ) ^ (3 / 8 : ℝ) * D ^ (5 / 6 : ℝ) * B ^ (2 / 3 : ℝ)) *
      Real.jacobiTheta₃ 1 := by positivity
  refine (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by decide : 24 ≠ 0)).mp ?_
  have hrhs24 : (Real.exp (3 * Real.pi / 4) /
      ((3 : ℝ) ^ (3 / 8 : ℝ) * D ^ (5 / 6 : ℝ) * B ^ (2 / 3 : ℝ)) *
      Real.jacobiTheta₃ 1) ^ 24 =
      (Real.exp (18 * Real.pi) * Real.jacobiTheta₃ 1 ^ 24) /
        (3 ^ 9 * D ^ 20 * B ^ 16) := by
    have p3 : ((3 : ℝ) ^ (3 / 8 : ℝ)) ^ 24 = 3 ^ 9 := by
      rw [rpow_pow_nat (by norm_num)]; norm_num
    have ps3 : (D ^ (5 / 6 : ℝ)) ^ 24 = D ^ 20 := by
      rw [rpow_pow_nat hs3_add1_pos.le,
        show (5 / 6 : ℝ) * (24 : ℕ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have pB : (B ^ (2 / 3 : ℝ)) ^ 24 = B ^ 16 := by
      rw [rpow_pow_nat hB_pos_raw.le,
        show (2 / 3 : ℝ) * (24 : ℕ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, div_pow, mul_pow, mul_pow, pexp, p3, ps3, pB, div_mul_eq_mul_div]
  rw [hlhs24, hrhs24, eq_div_iff (by positivity : (3 : ℝ) ^ 9 * D ^ 20 * B ^ 16 ≠ 0)]
  generalize 2 + Real.sqrt 3 = E at hprod1 ⊢
  have hA24 : D ^ 8 * B ^ 16 = (2 * A) ^ 24 := by
    calc D ^ 8 * B ^ 16 = (D * B ^ 2) ^ 8 := by ring
      _ = ((2 * A) ^ 3) ^ 8 := by rw [← hcubic_raw]
      _ = (2 * A) ^ 24 := by ring
  have hinner : (2 * Real.ellipticLambda 3 * A ^ 4) * E * D ^ 2 = 2 := by
    calc (2 * Real.ellipticLambda 3 * A ^ 4) * E * D ^ 2
        = ((2 - Real.sqrt 3) * E) * ((2 - Real.sqrt 3) * D ^ 2) := by rw [hxA4_raw]; ring
      _ = 2 := by rw [hprod1, h2m3_s3, one_mul]
  have hkey : Real.ellipticLambda 3 ^ 6 * E ^ 6 * D ^ 20 * B ^ 16 = 2 ^ 24 := by
    calc Real.ellipticLambda 3 ^ 6 * E ^ 6 * D ^ 20 * B ^ 16
        = Real.ellipticLambda 3 ^ 6 * E ^ 6 * D ^ 12 * (D ^ 8 * B ^ 16) := by ring
      _ = 2 ^ 18 * ((2 * Real.ellipticLambda 3 * A ^ 4) * E * D ^ 2) ^ 6 := by rw [hA24]; ring
      _ = 2 ^ 24 := by rw [hinner]; norm_num
  calc 1 / 2 ^ 24 * Real.exp (18 * Real.pi) *
        (Real.ellipticLambda 3 ^ 6 * (E ^ 2 / 27 * Real.jacobiTheta₃ 1 ^ 8) ^ 3) *
        (3 ^ 9 * D ^ 20 * B ^ 16)
      = Real.exp (18 * Real.pi) * Real.jacobiTheta₃ 1 ^ 24 *
          ((Real.ellipticLambda 3 ^ 6 * E ^ 6 * D ^ 20 * B ^ 16) / 2 ^ 24) := by ring
    _ = Real.exp (18 * Real.pi) * Real.jacobiTheta₃ 1 ^ 24 := by rw [hkey]; ring

/-- **Theorem `\label{t7}`** (`main.tex` lines 2594–2605):
$\varepsilon(e^{-2\pi}) =
\frac{e^{\pi/12} (2 + \sqrt{3} + \frac{1}{2}(\sqrt{2} + \sqrt{6}) 3^{3/4})}
{3^{3/8} (\sqrt{3} + 1)^{5/6} (1 + \sqrt{3} + \sqrt{2}\cdot 3^{3/4})^{2/3}}
\frac{\pi^{1/4}}{\Gamma(3/4)}$. -/
theorem unsignedPentagonal_zero_exp_neg_two_pi :
    unsignedPentagonal 0 (Real.exp (-2 * Real.pi)) =
      Real.exp (Real.pi / 12) *
        (2 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ)) /
        ((3 : ℝ) ^ (3 / 8 : ℝ) * (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) *
          (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ)) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  set q : ℝ := Real.exp (-Real.pi * (2 / 3))
  have hp2 := thetaPsi_eq_unsignedPentagonal_cube_add
    (q := q) (norm_exp_neg_pi_mul_lt_one (by norm_num))
  have hq3 : q ^ 3 = Real.exp (-2 * Real.pi) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq9 : q ^ 9 = Real.exp (-6 * Real.pi) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hq3, hq9] at hp2
  have hl94 := (yiLeePaek_nine_sq 2 zero_le_two).2
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num, show (-3 : ℝ) * 2 * Real.pi = -6 * Real.pi by ring,
    yiLeePaekLPrime_nine_four] at hl94
  have hpsi6_pos : 0 < thetaPsi (Real.exp (-6 * Real.pi)) := by
    rw [show (-6 : ℝ) * Real.pi = -Real.pi * 6 by ring]
    exact thetaPsi_pos (abs_exp_neg_pi_mul_lt_one (by norm_num))
  have hden_ne : Real.sqrt 3 * q * thetaPsi (Real.exp (-6 * Real.pi)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.exp_pos _).ne')
      hpsi6_pos.ne'
  have hpsi_q := (div_eq_iff hden_ne).mp hl94.symm
  have heps : unsignedPentagonal 0 (Real.exp (-2 * Real.pi)) =
      ((1 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (1 / 4 : ℝ)) *
        Real.sqrt 3 - 1) * q * thetaPsi (Real.exp (-6 * Real.pi)) := by
    linear_combination -hp2 + hpsi_q
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_34 : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 = (3 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hnum_alg :
      (1 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (1 / 4 : ℝ)) *
        Real.sqrt 3 - 1 =
      2 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ) := by
    linear_combination hs3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * h3_34
  have hexp_mul : q * Real.exp (3 * Real.pi / 4) = Real.exp (Real.pi / 12) := by
    dsimp only [q]; rw [← Real.exp_add]; congr 1; ring
  rw [heps, hnum_alg, thetaPsi_exp_neg_six_pi]
  calc (2 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ)) * q *
        (Real.exp (3 * Real.pi / 4) /
          ((3 : ℝ) ^ (3 / 8 : ℝ) * (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) *
            (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ)) *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)))
      = (q * Real.exp (3 * Real.pi / 4)) *
          (2 + Real.sqrt 3 + (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ)) /
          ((3 : ℝ) ^ (3 / 8 : ℝ) * (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) *
            (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ)) *
          (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by ring
    _ = _ := by rw [hexp_mul]

/-- Counterexample to the intermediate formula $\varepsilon(q^3) = (l'_{9, 4} - 1) q \psi(q^9)$ at
$q = e^{-2\pi/3}$ written in `main.tex` proof line 2609 (which omits the factor
$9^{1/4} = \sqrt{3}$ multiplying $l'_{9, 4}$, whereas Theorem `\label{t7}` itself includes
$9^{1/4}$ and holds verbatim). -/
theorem unsignedPentagonal_zero_exp_neg_two_pi_ne_unscaled :
    unsignedPentagonal 0 (Real.exp (-2 * Real.pi)) ≠
      (yiLeePaekLPrime 9 4 - 1) * Real.exp (-2 * Real.pi / 3) *
        thetaPsi (Real.exp (-6 * Real.pi)) := by
  set q : ℝ := Real.exp (-Real.pi * (2 / 3))
  have hq_arg : Real.exp (-2 * Real.pi / 3) = q := by dsimp only [q]; congr 1; ring
  rw [hq_arg]
  have hp2 := thetaPsi_eq_unsignedPentagonal_cube_add
    (q := q) (norm_exp_neg_pi_mul_lt_one (by norm_num))
  have hq3 : q ^ 3 = Real.exp (-2 * Real.pi) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq9 : q ^ 9 = Real.exp (-6 * Real.pi) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hq3, hq9] at hp2
  have hl94 := (yiLeePaek_nine_sq 2 zero_le_two).2
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (-3 : ℝ) * 2 * Real.pi = -6 * Real.pi by ring] at hl94
  have hpsi6_pos : 0 < thetaPsi (Real.exp (-6 * Real.pi)) := by
    rw [show (-6 : ℝ) * Real.pi = -Real.pi * 6 by ring]
    exact thetaPsi_pos (abs_exp_neg_pi_mul_lt_one (by norm_num))
  have hden_ne : Real.sqrt 3 * q * thetaPsi (Real.exp (-6 * Real.pi)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.exp_pos _).ne')
      hpsi6_pos.ne'
  have hl_eq := (div_eq_iff hden_ne).mp hl94.symm
  have htrue : unsignedPentagonal 0 (Real.exp (-2 * Real.pi)) =
      (Real.sqrt 3 * yiLeePaekLPrime 9 4 - 1) * q * thetaPsi (Real.exp (-6 * Real.pi)) := by
    linear_combination -hp2 + hl_eq
  have hl_pos : 0 < yiLeePaekLPrime 9 4 := by rw [yiLeePaekLPrime_nine_four]; positivity
  have hs3_gt : 1 < Real.sqrt 3 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hdiff_pos : 0 < (Real.sqrt 3 - 1) * yiLeePaekLPrime 9 4 * q *
      thetaPsi (Real.exp (-6 * Real.pi)) :=
    mul_pos (mul_pos (mul_pos (by linarith) hl_pos) (Real.exp_pos _)) hpsi6_pos
  intro hcontra
  exact hdiff_pos.ne' (by linear_combination -htrue + hcontra)

/-! ### 6. Ramanujan's $f(q, q^5)$ and $f(e^{-\pi}, e^{-5\pi})$ (`\label{lx}`, `\label{t8}`) -/

/-- Bilateral series specialization $f(q, q^2) = \varepsilon(q)$ (`main.tex` lines 2640–2643). -/
theorem ramanujanTheta_self_pow_two {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    ramanujanTheta q (q ^ 2) = unsignedPentagonal 0 q := by
  rw [ramanujanTheta_def, unsignedPentagonal_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, pow_zero, one_mul]
  cases k with
  | ofNat n =>
    rcases n with _ | m
    · simp [pentagonal_def]
    · change QAnalogue.jacobiTerm q (q ^ 2) (Int.negSucc m) =
        q ^ pentagonal (-(((m + 1 : ℕ) : ℤ)))
      rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      congr 1
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      have h1 := two_mul_tri_nat m
      have h2 := two_mul_tri_nat (m + 1)
      have hp := two_mul_pentagonal_neg_natCast (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega] at h2
      rw [Nat.mul_add, h1, mul_left_comm 2 2, h2, hp]; ring
  | negSucc m =>
    have hneg : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; omega
    rw [hneg, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    have h1 := two_mul_tri_nat (m + 1)
    have h2 := two_mul_tri_nat m
    have hp := two_mul_pentagonal_succ m
    rw [show m + 1 + 1 = m + 2 by omega] at h1
    have hp' : 2 * pentagonal (((m + 1 : ℕ) : ℤ)) = (m + 1) * (3 * m + 2) := by
      simpa only [neg_neg, Nat.cast_add, Nat.cast_one] using hp
    rw [show m + 1 - 1 = m by omega, Nat.mul_comm (m + 1) m, Nat.mul_add, h1, mul_left_comm 2 2,
      h2, hp']; ring

/-- Nonvanishing $\varepsilon(q) \ne 0$ on $\lVert q \rVert < 1$ over any complete normed field
`𝕜`. -/
theorem unsignedPentagonal_zero_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) : unsignedPentagonal 0 q ≠ 0 := by
  rw [← ramanujanTheta_self_pow_two]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hq3 : ‖q * q ^ 2‖ < 1 := by
      rw [show q * q ^ 2 = q ^ 3 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    rw [ramanujanTheta_eq_qPochhammerInf hq3 hq0 (pow_ne_zero 2 hq0)]
    exact mul_ne_zero
      (mul_ne_zero
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by simpa only [norm_neg] using hq))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by simpa only [norm_neg] using hq2)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3)

/-- **Lemma `\label{lx}`** (`main.tex` lines 2615–2619): for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`, $f(q, q^5) = \frac{\varepsilon(q)}{\varepsilon(q^2)} \psi(q^3)$. -/
theorem ramanujanTheta_self_pow_five {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 5) =
      unsignedPentagonal 0 q / unsignedPentagonal 0 (q ^ 2) * thetaPsi (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq3 : ‖q * q ^ 2‖ < 1 := by
    rw [show q * q ^ 2 = q ^ 3 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hadd := ramanujanTheta_mul_ramanujanTheta (a := q) (b := q ^ 2) hq3
  rw [show q * (q ^ 2) ^ 2 = q ^ 5 by ring, show q ^ 2 * q ^ 2 = (q ^ 2) ^ 2 by ring,
    show q * q ^ 2 = q ^ 3 by ring, ramanujanTheta_self_pow_two q,
    ramanujanTheta_self_pow_two (q ^ 2)] at hadd
  have hne : unsignedPentagonal 0 (q ^ 2) ≠ 0 := unsignedPentagonal_zero_ne_zero hq2
  calc ramanujanTheta q (q ^ 5)
      = ramanujanTheta q (q ^ 5) * unsignedPentagonal 0 (q ^ 2) / unsignedPentagonal 0 (q ^ 2) :=
          (mul_div_cancel_right₀ _ hne).symm
    _ = unsignedPentagonal 0 q / unsignedPentagonal 0 (q ^ 2) * thetaPsi (q ^ 3) := by
          rw [hadd, mul_div_right_comm]

/-- **Theorem `\label{t8}`** (`main.tex` lines 2655–2667): exact evaluation of
$f(e^{-\pi}, e^{-5\pi})$. -/
theorem ramanujanTheta_exp_neg_pi_exp_neg_five_pi :
    ramanujanTheta (Real.exp (-Real.pi)) (Real.exp (-5 * Real.pi)) =
      (2 : ℝ) ^ (-5 / 4 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.exp (Real.pi / 3) *
        (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) *
        ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (5 / 3 : ℝ) /
          ((1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) *
            (2 + Real.sqrt 3 +
              (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ)))) *
        (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  have hq : ‖Real.exp (-Real.pi)‖ < 1 := by
    rw [show -Real.pi = -Real.pi * 1 by ring]; exact norm_exp_neg_pi_mul_lt_one zero_lt_one
  have hlx := ramanujanTheta_self_pow_five hq
  rw [show Real.exp (-Real.pi) ^ 5 = Real.exp (-5 * Real.pi) by
        rw [← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (-Real.pi) ^ 2 = Real.exp (-2 * Real.pi) by
        rw [← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (-Real.pi) ^ 3 = Real.exp (-3 * Real.pi) by
        rw [← Real.exp_nat_mul]; congr 1; ring] at hlx
  rw [hlx, unsignedPentagonal_zero_exp_neg_pi, unsignedPentagonal_zero_exp_neg_two_pi,
    thetaPsi_exp_neg_three_pi,
    show 1 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 3 =
      1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) by ring]
  have hG_ne : Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4) ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hS_pos : 0 < 1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hB_pos : 0 < 1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hC_ne : 2 + Real.sqrt 3 +
      (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := by positivity
  have hD_ne : (Real.sqrt 3 + 1) ^ (5 / 6 : ℝ) ≠ 0 := by positivity
  generalize (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) = G at hG_ne ⊢
  generalize (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) = S at hS_pos ⊢
  generalize (1 + Real.sqrt 3 + Real.sqrt 2 * (3 : ℝ) ^ (3 / 4 : ℝ)) = B at hB_pos ⊢
  generalize (2 + Real.sqrt 3 +
    (1 / 2) * (Real.sqrt 2 + Real.sqrt 6) * (3 : ℝ) ^ (3 / 4 : ℝ)) = C at hC_ne ⊢
  generalize ((Real.sqrt 3 + 1) ^ (5 / 6 : ℝ)) = D at hD_ne ⊢
  have hS_inv : S ^ (-1 / 2 : ℝ) = (S ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hS_pos.le]
  have hS_sq : (S ^ (1 / 2 : ℝ)) ^ 2 = S := by
    rw [sq, ← Real.rpow_add hS_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hB_mul : B * B ^ (2 / 3 : ℝ) = B ^ (5 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos]; norm_num
  have h2_mul : (2 : ℝ) ^ (-9 / 8 : ℝ) * (2 : ℝ) ^ (-1 / 8 : ℝ) = (2 : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h3_cancel : (3 : ℝ) ^ (-3 / 8 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hexp : Real.exp (Real.pi / 24) * Real.exp (3 * Real.pi / 8) =
      Real.exp (Real.pi / 3) * Real.exp (Real.pi / 12) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3_pos : (3 : ℝ) ^ (3 / 8 : ℝ) ≠ 0 := by positivity
  have hexp12_ne : Real.exp (Real.pi / 12) ≠ 0 := (Real.exp_pos _).ne'
  have hS_half_ne : S ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hS_pos _).ne'
  have hB23_ne : B ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
  rw [hS_inv]
  field_simp [hG_ne, hC_ne, hD_ne, h3_pos, hexp12_ne, hS_half_ne, hB23_ne]
  rw [hS_sq]
  have h2_98 : (2 : ℝ) ^ (-(9 / 8 : ℝ)) = (2 : ℝ) ^ (-9 / 8 : ℝ) := by ring_nf
  have h2_18 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-1 / 8 : ℝ) := by ring_nf
  have h2_54 : (2 : ℝ) ^ (-(5 / 4 : ℝ)) = (2 : ℝ) ^ (-5 / 4 : ℝ) := by ring_nf
  have h3_38 : (3 : ℝ) ^ (-(3 / 8 : ℝ)) = (3 : ℝ) ^ (-3 / 8 : ℝ) := by ring_nf
  simp only [h2_98, h2_18, h2_54, h3_38]
  calc (2 : ℝ) ^ (-9 / 8 : ℝ) * (3 : ℝ) ^ (-3 / 8 : ℝ) * Real.exp (Real.pi / 24) * B *
          (3 : ℝ) ^ (3 / 8 : ℝ) * B ^ (2 / 3 : ℝ) *
          (2 : ℝ) ^ (-1 / 8 : ℝ) * Real.exp (3 * Real.pi / 8) * S
      = ((2 : ℝ) ^ (-9 / 8 : ℝ) * (2 : ℝ) ^ (-1 / 8 : ℝ)) *
          ((3 : ℝ) ^ (-3 / 8 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ)) *
          (Real.exp (Real.pi / 24) * Real.exp (3 * Real.pi / 8)) *
          (B * B ^ (2 / 3 : ℝ)) * S := by ring
    _ = (2 : ℝ) ^ (-5 / 4 : ℝ) * 1 *
          (Real.exp (Real.pi / 3) * Real.exp (Real.pi / 12)) *
          B ^ (5 / 3 : ℝ) * S := by rw [h2_mul, h3_cancel, hexp, hB_mul]
    _ = _ := by ring

end Papers.arxiv_2304_13978

end
