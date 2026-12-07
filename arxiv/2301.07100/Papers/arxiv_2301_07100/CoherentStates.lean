/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Nick Laskin, "A New Family of Fractional Counting Probability Distributions",
   arXiv:2301.07100 (v2), https://arxiv.org/abs/2301.07100. Copyright (c) 2023 Nick Laskin
   (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_07100.Distribution
public import Papers.arxiv_2301_07100.BellStirling
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Fractional Generalized and Stretched Quantum Coherent States

Formalization of Section 6.4 (`\label{eq7.1}`–`\label{eq7.28}`) of Nick Laskin,
*A New Family of Fractional Counting Probability Distributions* (`arXiv:2301.07100v2`),
constructing the four-parameter fractional generalized quantum coherent states
$|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}$ in $\ell^2(\mathbb{N}, \mathbb{C})$, their
photon-counting statistics, raw moments, Mandel $Q$-parameter, fractional Bell-polynomial
expectations, unitary number evolution, stretched coherent states $|\varsigma\rangle_\sigma$, and
unitary Weyl / Baker–Campbell–Hausdorff identities for $D_\sigma(\varsigma)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- **Fock space & ladder operators**: `FockSpace`, `numberState`, `annihilation`, `creation`,
  `numberOp`, `creation_numberState`, `annihilation_numberState_zero`,
  `annihilation_numberState_succ`, `numberOp_eq_creation_annihilation`, `numberOp_numberState`,
  `ccr_annihilation_creation`, `creation_iterate_numberState_zero`.
- **Fractional generalized coherent states**: `cpowParam`, `frGenCoherentCoeff`,
  `frGenCoherentState`, `norm_frGenCoherentState`, `normSq_inner_numberState_frGenCoherentState`,
  `normSq_inner_numberState_zero_frGenCoherentState`,
  `normSq_inner_numberState_frGenCoherentState_eq_series`,
  `expectation_numberOp_frGenCoherentState`, `expectation_numberOp_sq_frGenCoherentState`,
  `mandelQ`, `mandelQ_frGenCoherentState`, `mandelQ_frGenCoherentState_one_one_one`,
  `expectation_numberOp_pow_frGenCoherentState`,
  `expectation_numberOp_pow_frGenCoherentState_of_norm_eq_one`.
- **Unitary evolution & stretched coherent states**: `numberEvolutionOp`,
  `hasSum_numberEvolutionOp_taylor`, `inner_frGenCoherentState_numberEvolutionOp`,
  `inner_frGenCoherentState_numberEvolutionOp_fracPoisson`, `stretchedCoherentState`,
  `annihilation_stretchedCoherentState`, `inner_stretchedCoherentState`,
  `normSq_inner_numberState_stretchedCoherentState`,
  `inner_stretchedCoherentState_numberEvolutionOp`, `katriel_bell_number_identity`,
  `hasSum_stretchedCoherentState_creation_vacuum`.
- **Weyl & stretched displacement operators**: `weylMatrixElem`, `star_weylMatrixElem`,
  `hasSum_weylMatrixElem_mul_div_sqrt`, `hasSum_weylMatrixElem_col`, `hasSum_weylMatrixElem_mul`,
  `hasSum_star_weylMatrixElem_mul`, `weylDisplacementOp`, `weylDisplacementOp_mul`,
  `norm_weylDisplacementOp_apply`, `adjoint_weylDisplacementOp`, `stretchedDisplacementOp`,
  `stretchedDisplacementOp_one_right`, `adjoint_stretchedDisplacementOp_mul_self`,
  `stretchedDisplacementOp_mul_adjoint_self`, `stretchedDisplacementOp_numberState_zero`,
  `hasSum_stretchedDisplacementOp_normal_ordered`,
  `hasSum_stretchedDisplacementOp_antinormal_ordered`,
  `commutator_annihilation_stretchedDisplacementOp_numberState_zero`,
  `commutator_annihilation_stretchedDisplacementOp_numberState_succ`,
  `conj_annihilation_stretchedDisplacementOp_numberState`,
  `conj_creation_stretchedDisplacementOp_numberState`, `coherentState_witness_half_two_three`.

## Source correspondence (`arXiv:2301.07100v2`, Section 6.4)

- `\label{eq7.1}`–`\label{eq7.4}`: states `frGenCoherentState`, unit norm, and ladder CCRs.
- `\label{eq7.5}`–`\label{eq.7.8}`, `\label{eq7.8b}`: counts, moments, Mandel $Q$.
- `\label{eq7.9}`, `\label{eq7.11}`–`\label{eq7.16}` (`\label{eq7.12}`, `\label{eq7.15}` repaired):
  fractional Bell-polynomial moments and unitary evolution $\exp(-i\omega t\hat{n})$.
- `\label{eq7.17}`–`\label{eq7.23}`: stretched coherent states $|\varsigma\rangle_\sigma$,
  eigenstate property, vacuum creation series, and overcompleteness inner product.
- `\label{eq7.24}`–`\label{eq7.28}`: unitary Weyl/stretched displacement $D_\sigma(\varsigma)$,
  normal/anti-normal BCH expansions, vacuum displacement, commutators, and similarity laws.

## Formalization Notes (`main.tex`, `arXiv:2301.07100v2`)

1. `\label{eq7.3}` (line 1216): prints $E_{\mu,\nu}^{\gamma^{(n)}}(z)$ inside the derivative instead
   of $E_{\mu,\nu}^\gamma(z)$.
2. `\label{eq7.12}` (line 1370): omits $\Gamma(\nu)$
   ($\langle\varsigma|\varsigma\rangle = 1$ vs. $E_{\mu,\nu}^\gamma(0) = 1/\Gamma(\nu)$).
3. `\label{eq7.15}` (line 1408): prints $|\varsigma|^\sigma$ instead of $|\varsigma|^{2\sigma}$.
4. `\label{eq7.20}` (line 1467): sums over $m = 0$ while writing $n$ in the summand.
5. `\label{eq7.22}` (line 1494): writes $\sqrt{n!}$ instead of $n!$ in the denominator.
6. Line 1527: misplaces $=$ in ${}_\sigma\langle\varsigma|\hat{n}|\varsigma\rangle_{\sigma=\sigma}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07100

open Filter Topology
open scoped ENNReal Nat NNReal Real InnerProductSpace

/-! ### Bosonic Fock Space, Number States, and Ladder Operators -/

/-- Single-mode bosonic Fock space $\mathcal{F} = \ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev FockSpace := lp (fun _ : ℕ ↦ ℂ) 2
/-- Photon number eigenstate $|n\rangle \in \ell^2(\mathbb{N}, \mathbb{C})$ at index `n`. -/
def numberState (n : ℕ) : FockSpace := lp.single 2 n 1
/-- Coordinate evaluation of the number state $|n\rangle$. -/
@[simp]
theorem numberState_apply (n m : ℕ) : (numberState n : ℕ → ℂ) m = if m = n then 1 else 0 := by
  simp only [numberState, lp.coeFn_single, Pi.single_apply]
/-- Orthonormality of photon number states: $\langle n | m \rangle = \delta_{n, m}$. -/
@[simp]
theorem inner_numberState (n m : ℕ) :
    ⟪numberState n, numberState m⟫_ℂ = if n = m then 1 else 0 := by
  simp [numberState, lp.inner_single_left, Pi.single_apply]
/-- Unit normalization of photon number states: $\||n\rangle\| = 1$. -/
@[simp]
theorem norm_numberState (n : ℕ) : ‖numberState n‖ = 1 := by
  rw [numberState, lp.norm_single (by norm_num), norm_one]
private lemma toReal_two : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
private lemma norm_sq_lp_eq_tsum (ψ : FockSpace) : ‖ψ‖ ^ (2 : ℕ) = ∑' n : ℕ, ‖ψ n‖ ^ (2 : ℕ) := by
  simpa only [toReal_two, Real.rpow_natCast] using lp.norm_rpow_eq_tsum (by norm_num) ψ
private lemma summable_norm_sq_lp (ψ : FockSpace) : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ (2 : ℕ)) := by
  simpa only [toReal_two, Real.rpow_natCast] using (lp.memℓp ψ).summable (by norm_num)
/-- Bosonic photon annihilation operator $(a\psi)(n) = \sqrt{n + 1}\,\psi(n + 1)$. -/
def annihilation (ψ : ℕ → ℂ) (n : ℕ) : ℂ := Real.sqrt (n + 1) * ψ (n + 1)
/-- Bosonic photon creation operator $(a^+\psi)(0) = 0$,
$(a^+\psi)(n + 1) = \sqrt{n + 1}\,\psi(n)$. -/
def creation (ψ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => Real.sqrt (n + 1) * ψ n
/-- Photon number operator $(\hat{n}\psi)(n) = n\,\psi(n)$. -/
def numberOp (ψ : ℕ → ℂ) (n : ℕ) : ℂ := (n : ℂ) * ψ n
/-- Creation action on a number state: $a^+|n\rangle = \sqrt{n + 1}\,|n + 1\rangle$. -/
theorem creation_numberState (n : ℕ) :
    creation (numberState n : ℕ → ℂ) =
      ((Real.sqrt (n + 1) : ℝ) : ℂ) • (numberState (n + 1) : ℕ → ℂ) := by
  ext m; rcases m with _ | m
  · simp [creation, numberState_apply]
  · simp only [creation, numberState_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Nat.succ_inj]; split_ifs with h <;> [subst h; skip] <;> rfl
/-- Annihilation of the vacuum state: $a|0\rangle = 0$. -/
@[simp]
theorem annihilation_numberState_zero : annihilation (numberState 0 : ℕ → ℂ) = 0 := by
  ext m; simp [annihilation, numberState_apply]
/-- Annihilation action on excited number states: $a|n + 1\rangle = \sqrt{n + 1}\,|n\rangle$. -/
theorem annihilation_numberState_succ (n : ℕ) :
    annihilation (numberState (n + 1) : ℕ → ℂ) =
      ((Real.sqrt (n + 1) : ℝ) : ℂ) • (numberState n : ℕ → ℂ) := by
  ext m; simp only [annihilation, numberState_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Nat.succ_inj]; split_ifs with h <;> [subst h; skip] <;> rfl
/-- Factoring the number operator as $\hat{n} = a^+ a$. -/
theorem numberOp_eq_creation_annihilation (ψ : ℕ → ℂ) :
    creation (annihilation ψ) = numberOp ψ := by
  ext m; rcases m with _ | m
  · simp [creation, numberOp]
  · simp only [creation, annihilation, numberOp]; rw [← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]; push_cast; ring
/-- Eigenvalue equation $\hat{n}|n\rangle = n|n\rangle$. -/
theorem numberOp_numberState (n : ℕ) :
    numberOp (numberState n : ℕ → ℂ) = (n : ℂ) • (numberState n : ℕ → ℂ) := by
  ext m; simp only [numberOp, numberState_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]; split_ifs with h <;> [subst h; skip] <;> rfl
/-- Canonical Bose–Einstein commutation relation $[a, a^+] = a a^+ - a^+ a = I$. -/
theorem ccr_annihilation_creation (ψ : ℕ → ℂ) :
    annihilation (creation ψ) - creation (annihilation ψ) = ψ := by
  ext m; rcases m with _ | m
  · simp [annihilation, creation]
  · simp only [Pi.sub_apply, annihilation, creation]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
/-- Repeated creation from the vacuum state: $(a^+)^n |0\rangle = \sqrt{n!}\,|n\rangle$. -/
theorem creation_iterate_numberState_zero (n : ℕ) :
    (creation^[n]) (numberState 0 : ℕ → ℂ) =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • (numberState n : ℕ → ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsmul (c : ℂ) (f : ℕ → ℂ) : creation (c • f) = c • creation f := by
      ext m; cases m <;> simp [creation]; ring
    rw [Function.iterate_succ_apply', ih, hsmul, creation_numberState, smul_smul,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_add_one,
      ← Nat.cast_mul, mul_comm k.factorial (k + 1), ← Nat.factorial_succ]

/-! ### Complex Power Parameter and Fractional Generalized Coherent States -/

/-- Branch-cut-safe complex power $\varsigma^\sigma$ for $\varsigma \in \mathbb{C}$ and
$\sigma \in \mathbb{R}$, vanishing at $\varsigma = 0$ whenever $\sigma \ne 0$. -/
def cpowParam (ς : ℂ) (σ : ℝ) : ℂ :=
  if ς = 0 then (if σ = 0 then 1 else 0) else ς ^ (σ : ℂ)
/-- Evaluation of `cpowParam` at $\varsigma = 0$ for $\sigma > 0$. -/
@[simp]
theorem cpowParam_zero_of_pos {σ : ℝ} (hσ : 0 < σ) : cpowParam 0 σ = 0 := by
  simp [cpowParam, hσ.ne']
/-- Modulus identity $\|\varsigma^\sigma\| = \|\varsigma\|^\sigma$ for $\sigma > 0$. -/
theorem norm_cpowParam {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) : ‖cpowParam ς σ‖ = ‖ς‖ ^ σ := by
  by_cases hς : ς = 0
  · simp [cpowParam, hς, hσ.ne', Real.zero_rpow hσ.ne']
  · simp [cpowParam, hς, Complex.cpow_def_of_ne_zero hς, Complex.norm_exp, Complex.log_re,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hς)]
/-- Evaluation of `cpowParam` at $\varsigma = 1$. -/
@[simp]
theorem cpowParam_one (σ : ℝ) : cpowParam 1 σ = 1 := by simp [cpowParam]
/-- Evaluation of `cpowParam` at exponent $\sigma = 1$. -/
@[simp]
theorem cpowParam_one_right (ς : ℂ) : cpowParam ς 1 = ς := by
  by_cases hς : ς = 0 <;> simp [cpowParam, hς]
/-- Fock-space expansion coefficient $c_n(\varsigma)$ of the fractional generalized coherent state
$|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}$. -/
def frGenCoherentCoeff (μ ν γ σ : ℝ) (ς : ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (Real.Gamma ν) *
      (Real.sqrt (iteratedDeriv n (Real.prabhakar μ ν γ) (-(‖ς‖ ^ (2 * σ)))) /
        Real.sqrt (n.factorial : ℝ))) : ℝ) * cpowParam ς σ ^ n
private lemma normSq_frGenCoherentCoeff {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    ‖frGenCoherentCoeff μ ν γ σ ς n‖ ^ 2 = frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ n := by
  have hd : 0 ≤ iteratedDeriv n (Real.prabhakar μ ν γ) (-(‖ς‖ ^ (2 * σ))) := by
    rw [Real.iteratedDeriv_prabhakar hμ0]
    exact mul_nonneg (ascPochhammer_pos n γ hγ).le (Real.prabhakar_neg_nonneg hμ0 hμ1
      (by positivity) (by nlinarith) (Real.rpow_nonneg (norm_nonneg ς) (2 * σ)))
  rw [frGenCoherentCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    norm_cpowParam hσ, mul_pow, sq_abs, mul_pow, div_pow,
    Real.sq_sqrt (Real.Gamma_pos_of_pos (by nlinarith)).le, Real.sq_sqrt hd,
    Real.sq_sqrt (Nat.cast_nonneg _), show ((‖ς‖ ^ σ) ^ n) ^ 2 = (‖ς‖ ^ (2 * σ)) ^ n by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ς),
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ς)]; congr 1; push_cast; ring,
    frGenCountProb_def]; simp only [one_mul, neg_neg]; ring
private lemma memℓp_frGenCoherentCoeff {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) :
    Memℓp (frGenCoherentCoeff μ ν γ σ ς) 2 := by
  have hν0 : 0 < ν := by nlinarith
  refine memℓp_gen ((hasSum_frGenCountProb_one hμ0 hν0 γ (2 * σ) 1 ‖ς‖).summable.congr fun n ↦ ?_)
  rw [toReal_two, Real.rpow_natCast, normSq_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς n]
/-- Four-parameter fractional generalized quantum coherent state
$|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma} \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
def frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) : FockSpace :=
  ⟨frGenCoherentCoeff μ ν γ σ ς, memℓp_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς⟩
/-- Coordinate evaluation of `frGenCoherentState`. -/
@[simp]
theorem frGenCoherentState_apply {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    (frGenCoherentState hμ0 hμ1 hγ hν hσ ς) n = frGenCoherentCoeff μ ν γ σ ς n := by
  rw [frGenCoherentState]
/-- Projection $\langle n | \varsigma \rangle_{\mu,\nu}^{\gamma,\sigma}$ onto the $n$-th number
state. -/
@[simp]
theorem inner_numberState_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    ⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ =
      frGenCoherentCoeff μ ν γ σ ς n := by simp [numberState, lp.inner_single_left]
/-- Normalization of fractional generalized quantum coherent states:
$\||\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}\| = 1$. -/
theorem norm_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) :
    ‖frGenCoherentState hμ0 hμ1 hγ hν hσ ς‖ = 1 := by
  have hsq : ‖frGenCoherentState hμ0 hμ1 hγ hν hσ ς‖ ^ 2 = 1 := by
    rw [norm_sq_lp_eq_tsum]; simp_rw [frGenCoherentState_apply,
      normSq_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς]
    exact (hasSum_frGenCountProb_one hμ0 (by nlinarith) γ (2 * σ) 1 ‖ς‖).tsum_eq
  nlinarith [norm_nonneg (frGenCoherentState hμ0 hμ1 hγ hν hσ ς)]
/-- Photon-number distribution $P_{\mu,\nu}^{\gamma,\sigma}(n, \varsigma) =
|\langle n | \varsigma \rangle_{\mu,\nu}^{\gamma,\sigma}|^2$. -/
theorem normSq_inner_numberState_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ n := by
  rw [inner_numberState_frGenCoherentState, normSq_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς n]
/-- Vacuum overlap probability $P_{\mu,\nu}^{\gamma,\sigma}(0, \varsigma) =
\Gamma(\nu) E_{\mu,\nu}^\gamma(-|\varsigma|^{2\sigma})$. -/
theorem normSq_inner_numberState_zero_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) :
    ‖⟪numberState 0, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      Real.Gamma ν * Real.prabhakar μ ν γ (-(‖ς‖ ^ (2 * σ))) := by
  rw [normSq_inner_numberState_frGenCoherentState, frGenCountProb_zero, one_mul]
/-- Infinite-series representation of $P_{\mu,\nu}^{\gamma,\sigma}(n, \varsigma)$. -/
theorem normSq_inner_numberState_frGenCoherentState_eq_series {μ ν γ σ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      (ascPochhammer ℝ n).eval γ * Real.Gamma ν *
        ((‖ς‖ ^ (2 * σ)) ^ n / (n.factorial : ℝ)) *
          ∑' k : ℕ, (ascPochhammer ℝ k).eval (γ + n) /
            ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)) * (-(‖ς‖ ^ (2 * σ))) ^ k := by
  rw [normSq_inner_numberState_frGenCoherentState, frGenCountProb_eq_prabhakar_shift hμ0, one_mul,
    ← (hasSum_prabhakar_gamma_ratio hμ0 (ν + n * μ) (γ := γ + n) (by positivity)
      (-(‖ς‖ ^ (2 * σ)))).tsum_eq, mul_comm (Real.Gamma ν * _), ← mul_assoc]
  congr 1; exact tsum_congr fun k ↦ by
    rw [ascPochhammer_eval_eq_gamma_div (by positivity),
      show μ * (k : ℝ) + (ν + (n : ℝ) * μ) = μ * ((n : ℝ) + (k : ℝ)) + ν by ring]
/-- Mean photon number $\langle \hat{n} \rangle =
\gamma \Gamma(\nu) \frac{|\varsigma|^{2\sigma}}{\Gamma(\mu + \nu)}$. -/
theorem expectation_numberOp_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) :
    ∑' n : ℕ, (n : ℝ) * ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      γ * Real.Gamma ν * ‖ς‖ ^ (2 * σ) / Real.Gamma (μ + ν) := by
  simp_rw [normSq_inner_numberState_frGenCoherentState]
  rw [(hasSum_natCast_mul_frGenCountProb hμ0 (by nlinarith) γ (2 * σ) 1 ‖ς‖).tsum_eq, one_mul]
/-- Second photon-number moment $\langle \hat{n}^2 \rangle =
\frac{(\gamma)_2 \Gamma(\nu) |\varsigma|^{4\sigma}}{\Gamma(2\mu + \nu)} +
\frac{\gamma \Gamma(\nu) |\varsigma|^{2\sigma}}{\Gamma(\mu + \nu)}$. -/
theorem expectation_numberOp_sq_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      (ascPochhammer ℝ 2).eval γ * Real.Gamma ν * ‖ς‖ ^ (4 * σ) / Real.Gamma (2 * μ + ν) +
        γ * Real.Gamma ν * ‖ς‖ ^ (2 * σ) / Real.Gamma (μ + ν) := by
  simp_rw [normSq_inner_numberState_frGenCoherentState]
  rw [(hasSum_natCast_pow_mul_frGenCountProb hμ0 hμ1 hγ hν zero_le_one (norm_nonneg ς)
    (2 * σ) 2).tsum_eq, integral_natCast_sq_frGenCountMeasure hμ0 hμ1 hγ hν zero_le_one
    (norm_nonneg ς) (2 * σ), one_mul, ← Real.rpow_natCast (‖ς‖ ^ (2 * σ)) 2,
    ← Real.rpow_mul (norm_nonneg ς), show 2 * σ * ((2 : ℕ) : ℝ) = 4 * σ by push_cast; ring]; ring
/-- Mandel's $Q$-parameter $Q = \frac{\langle \hat{n}^2 \rangle - \langle \hat{n} \rangle^2}
{\langle \hat{n} \rangle} - 1$ for a Fock state $\psi$. -/
def mandelQ (ψ : FockSpace) : ℝ :=
  ((∑' n : ℕ, (n : ℝ) ^ 2 * ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) -
      (∑' n : ℕ, (n : ℝ) * ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) ^ 2) /
    (∑' n : ℕ, (n : ℝ) * ‖⟪numberState n, ψ⟫_ℂ‖ ^ 2) - 1
/-- Mandel's $Q$-parameter for the fractional generalized coherent state
$|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}$ when $\varsigma \ne 0$. -/
theorem mandelQ_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hσ : 0 < σ) {ς : ℂ} (hς : ς ≠ 0) :
    mandelQ (frGenCoherentState hμ0 hμ1 hγ hν hσ ς) =
      ((ascPochhammer ℝ 2).eval γ * Real.Gamma (μ + ν) / (γ * Real.Gamma (2 * μ + ν)) -
        γ * Real.Gamma ν / Real.Gamma (μ + ν)) * ‖ς‖ ^ (2 * σ) := by
  have hν0 : 0 < ν := by nlinarith
  rw [mandelQ, expectation_numberOp_sq_frGenCoherentState, expectation_numberOp_frGenCoherentState]
  field_simp [hγ.ne', (Real.Gamma_pos_of_pos hν0).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < μ + ν)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * μ + ν)).ne',
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hς) (2 * σ)).ne']
  rw [show ‖ς‖ ^ (4 * σ) = (‖ς‖ ^ (σ * 2)) ^ (2 : ℕ) by
    rw [← Real.rpow_natCast (‖ς‖ ^ (σ * 2)) 2, ← Real.rpow_mul (norm_nonneg ς)]
    congr 1; push_cast; ring]; ring
/-- Vanishing of Mandel's $Q$-parameter in the Poissonian regime $\mu = \nu = \gamma = 1$. -/
theorem mandelQ_frGenCoherentState_one_one_one {σ : ℝ} (hσ : 0 < σ) {ς : ℂ} (hς : ς ≠ 0) :
    mandelQ (frGenCoherentState zero_lt_one le_rfl zero_lt_one
      (by norm_num : (1 : ℝ) * 1 ≤ 1) hσ ς) = 0 := by
  rw [mandelQ_frGenCoherentState zero_lt_one le_rfl zero_lt_one (by norm_num) hσ hς,
    show (ascPochhammer ℝ 2).eval (1 : ℝ) = 2 by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_zero]; norm_num,
    show Real.Gamma (1 + 1 : ℝ) = 1 by norm_num,
    show Real.Gamma (2 * 1 + 1 : ℝ) = 2 by
      rw [show (2 * 1 + 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num]
  norm_num
/-- Fractional generalized Bell-polynomial expectation of $\hat{n}^m$:
${}_{\mu,\nu}^{\gamma,\sigma}\langle\varsigma|(a^+a)^m|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}
= B_{\mu,\nu}^\gamma(|\varsigma|^{2\sigma}, m)$. -/
theorem expectation_numberOp_pow_frGenCoherentState {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (m : ℕ) :
    ∑' n : ℕ, (n : ℝ) ^ m * ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      (frGenBellPoly μ ν γ m).eval (‖ς‖ ^ (2 * σ)) := by
  simp_rw [normSq_inner_numberState_frGenCoherentState]
  rw [← (hasSum_frGenBellPoly_eval hμ0 ν γ (‖ς‖ ^ (2 * σ)) m).tsum_eq]
  exact tsum_congr fun n ↦ by rw [frGenCountProb_def, one_mul, neg_neg]
/-- Specialization at $\|\varsigma\| = 1$ yielding the fractional generalized Bell number
$B_{\mu,\nu}^\gamma(m)$. -/
theorem expectation_numberOp_pow_frGenCoherentState_of_norm_eq_one {μ ν γ σ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) {ς : ℂ} (hς : ‖ς‖ = 1) (m : ℕ) :
    ∑' n : ℕ, (n : ℝ) ^ m * ‖⟪numberState n, frGenCoherentState hμ0 hμ1 hγ hν hσ ς⟫_ℂ‖ ^ 2 =
      frGenBellNumber μ ν γ m := by
  rw [expectation_numberOp_pow_frGenCoherentState, hς, Real.one_rpow, frGenBellNumber_def]

/-! ### Unitary Number Evolution and Prabhakar Generating Function -/

private lemma norm_exp_neg_I_mul_nat (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) * (n : ℂ) = ((-(θ * (n : ℝ)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma memℓp_numberEvolution (θ : ℝ) (ψ : FockSpace) :
    Memℓp (fun n : ℕ ↦ Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) * ψ n) 2 := by
  refine memℓp_gen ((summable_norm_sq_lp ψ).congr fun n ↦ ?_)
  rw [toReal_two, Real.rpow_natCast, norm_mul, norm_exp_neg_I_mul_nat, one_mul]
private lemma norm_numberEvolution_vec (θ : ℝ) (ψ : FockSpace) :
    ‖(⟨_, memℓp_numberEvolution θ ψ⟩ : FockSpace)‖ = ‖ψ‖ := by
  have hsq : ‖(⟨_, memℓp_numberEvolution θ ψ⟩ : FockSpace)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum]
    exact tsum_congr fun _ ↦ by simp only [norm_mul, norm_exp_neg_I_mul_nat, one_mul]
  nlinarith [norm_nonneg (⟨_, memℓp_numberEvolution θ ψ⟩ : FockSpace), norm_nonneg ψ]
/-- Unitary time-evolution operator $\exp(-i\theta \hat{n})$ on `FockSpace`. -/
def numberEvolutionOp (θ : ℝ) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨_, memℓp_numberEvolution θ ψ⟩
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]; rfl
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] } 1 fun ψ ↦ by
      rw [one_mul]; exact (norm_numberEvolution_vec θ ψ).le
/-- Coordinate action of `numberEvolutionOp`. -/
@[simp]
theorem numberEvolutionOp_apply (θ : ℝ) (ψ : FockSpace) (n : ℕ) :
    numberEvolutionOp θ ψ n = Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) * ψ n := by
  rw [numberEvolutionOp, LinearMap.mkContinuous_apply]; rfl
/-- Isometry property of `numberEvolutionOp`. -/
theorem norm_numberEvolutionOp_apply (θ : ℝ) (ψ : FockSpace) : ‖numberEvolutionOp θ ψ‖ = ‖ψ‖ := by
  rw [numberEvolutionOp, LinearMap.mkContinuous_apply]; exact norm_numberEvolution_vec θ ψ
/-- Diagonal coherent-state matrix element of the evolution operator $\exp(-i\omega t\hat{n})$:
$\langle\varsigma|\exp(-i\omega t a^+a)|\varsigma\rangle_{\mu,\nu}^{\gamma,\sigma}
= \Gamma(\nu) E_{\mu,\nu}^\gamma(|\varsigma|^{2\sigma}(\mathrm{e}^{-i\omega t} - 1))$. -/
theorem inner_frGenCoherentState_numberEvolutionOp {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (ω t : ℝ) :
    ⟪frGenCoherentState hμ0 hμ1 hγ hν hσ ς,
        numberEvolutionOp (ω * t) (frGenCoherentState hμ0 hμ1 hγ hν hσ ς)⟫_ℂ =
      Real.Gamma ν * Complex.prabhakar μ ν γ
        ((‖ς‖ ^ (2 * σ) : ℝ) * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) - 1)) := by
  let ψ := frGenCoherentState hμ0 hμ1 hγ hν hσ ς
  let x : ℝ := ‖ς‖ ^ (2 * σ); let e : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have htaylor := (Complex.hasSum_taylor_prabhakar (α := (μ : ℂ)) (by simpa using hμ0)
    (ν : ℂ) (γ : ℂ) (-(x : ℂ)) ((x : ℂ) * (e - 1))).mul_left (Real.Gamma ν : ℂ)
  rw [show (x : ℂ) * (e - 1) - (-(x : ℂ)) = (x : ℂ) * e by ring] at htaylor
  refine (lp.hasSum_inner ψ (numberEvolutionOp (ω * t) ψ)).unique (htaylor.congr_fun fun n ↦ ?_)
  have hpoch : (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [numberEvolutionOp_apply,
    show Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ) * (n : ℂ)) = e ^ n by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    RCLike.inner_apply', mul_left_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  dsimp only [ψ]; rw [frGenCoherentState_apply, normSq_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς n,
    frGenCountProb_def, one_mul, neg_neg,
    show iteratedDeriv n (Complex.prabhakar (μ : ℂ) (ν : ℂ) (γ : ℂ)) (-(x : ℂ)) =
        ((iteratedDeriv n (Real.prabhakar μ ν γ) (-x) : ℝ) : ℂ) by
      rw [Complex.iteratedDeriv_prabhakar (α := (μ : ℂ)) (by simpa using hμ0),
        Real.iteratedDeriv_prabhakar hμ0, Complex.ofReal_mul, ← hpoch, Complex.ofReal_prabhakar]
      push_cast; rfl]
  dsimp only [x]; push_cast; ring
/-- Taylor expansion of the evolution operator matrix element in powers of $-i\omega t$ with
fractional generalized Bell-polynomial coefficients. -/
theorem hasSum_numberEvolutionOp_taylor {μ ν γ σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (ς : ℂ) (ω t : ℝ) :
    HasSum
      (fun m : ℕ ↦ (-Complex.I * (ω : ℂ) * (t : ℂ)) ^ m / (m.factorial : ℂ) *
        (((frGenBellPoly μ ν γ m).eval (‖ς‖ ^ (2 * σ)) : ℝ) : ℂ))
      ⟪frGenCoherentState hμ0 hμ1 hγ hν hσ ς,
        numberEvolutionOp (ω * t) (frGenCoherentState hμ0 hμ1 hγ hν hσ ς)⟫_ℂ := by
  let ψ := frGenCoherentState hμ0 hμ1 hγ hν hσ ς
  let x : ℝ := ‖ς‖ ^ (2 * σ); let z : ℂ := -Complex.I * (ω : ℂ) * (t : ℂ)
  let F : ℕ × ℕ → ℂ := fun p ↦
    (frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ p.1 : ℂ) * ((z * (p.1 : ℂ)) ^ p.2 / (p.2.factorial : ℂ))
  have hrow_norm (n : ℕ) : HasSum (fun m : ℕ ↦ ‖F (n, m)‖)
      (frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ n * Real.exp (‖z‖ * (n : ℝ))) := by
    have hexp : HasSum (fun m : ℕ ↦ (‖z‖ * (n : ℝ)) ^ m / (m.factorial : ℝ))
        (Real.exp (‖z‖ * (n : ℝ))) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖z‖ * (n : ℝ))
    refine (hexp.mul_left (frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ n)).congr_fun fun m ↦ ?_
    simp [F, abs_of_nonneg (frGenCountProb_nonneg hμ0 hμ1 hγ hν zero_le_one (norm_nonneg ς) _ n)]
  have hF : Summable F := ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun n ↦ (hrow_norm n).summable, (by
      simp_rw [fun n ↦ (hrow_norm n).tsum_eq]
      exact (hasSum_exp_neg_mul_frGenCountProb hμ0 ν γ (2 * σ) 1 ‖ς‖ (-‖z‖)).summable.congr
        fun n ↦ by rw [neg_neg, mul_comm])⟩).of_norm
  have hrow (n : ℕ) : ∑' m : ℕ, F (n, m) = ⟪ψ n, numberEvolutionOp (ω * t) ψ n⟫_ℂ := by
    rw [numberEvolutionOp_apply, RCLike.inner_apply', mul_left_comm, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [ψ]; rw [frGenCoherentState_apply, normSq_frGenCoherentCoeff hμ0 hμ1 hγ hν hσ ς n,
      mul_comm, show Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ) * (n : ℂ)) =
        Complex.exp (z * (n : ℂ)) by congr 1; dsimp only [z]; push_cast; ring]
    have hexp : HasSum (fun m : ℕ ↦ (z * (n : ℂ)) ^ m / (m.factorial : ℂ))
        (Complex.exp (z * (n : ℂ))) := by
      simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * (n : ℂ))
    exact (hexp.mul_left (frGenCountProb μ ν γ (2 * σ) 1 ‖ς‖ n : ℂ)).tsum_eq
  have hsum : HasSum (fun m : ℕ ↦ ∑' n : ℕ, F (n, m)) ⟪ψ, numberEvolutionOp (ω * t) ψ⟫_ℂ := by
    rw [← (lp.hasSum_inner ψ (numberEvolutionOp (ω * t) ψ)).tsum_eq]
    simp_rw [← hrow]; rw [← hF.tsum_comm]; exact hF.prod_symm.prod.hasSum
  exact hsum.congr_fun fun m ↦ (((Complex.hasSum_ofReal.mpr
    (hasSum_frGenBellPoly_eval hμ0 ν γ x m)).mul_left (z ^ m / (m.factorial : ℂ))).congr_fun
      fun n ↦ by dsimp only [F, x]; rw [frGenCountProb_def, one_mul, neg_neg, mul_pow]
                 push_cast; ring).tsum_eq.symm
/-- Fractional-Poisson coherent-state evolution matrix element
($\nu = \gamma = 1$, $\sigma = \mu$). -/
theorem inner_frGenCoherentState_numberEvolutionOp_fracPoisson {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (ς : ℂ) (ω t : ℝ) :
    ⟪frGenCoherentState hμ0 hμ1 zero_lt_one (by simpa using hμ1 : μ * 1 ≤ 1) hμ0 ς,
        numberEvolutionOp (ω * t)
          (frGenCoherentState hμ0 hμ1 zero_lt_one (by simpa using hμ1 : μ * 1 ≤ 1) hμ0 ς)⟫_ℂ =
      Complex.mittagLefflerOne μ
        ((‖ς‖ ^ (2 * μ) : ℝ) * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) - 1)) := by
  rw [inner_frGenCoherentState_numberEvolutionOp, Real.Gamma_one, Complex.ofReal_one, one_mul,
    Complex.prabhakar_one_gamma, Complex.mittagLefflerOne_def]

/-! ### Stretched Quantum Coherent States -/

/-- Stretched quantum coherent state
$|\varsigma\rangle_\sigma = |\varsigma\rangle_{1,1}^{1,\sigma}$ for $\sigma > 0$. -/
def stretchedCoherentState {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) : FockSpace :=
  frGenCoherentState zero_lt_one le_rfl zero_lt_one (by norm_num : (1 : ℝ) * 1 ≤ 1) hσ ς
private lemma iteratedDeriv_prabhakar_one_one_one (n : ℕ) (x : ℝ) :
    iteratedDeriv n (Real.prabhakar 1 1 1) x = Real.exp x := by
  rw [show Real.prabhakar 1 1 1 = Real.exp from
    funext fun z ↦ by rw [Real.prabhakar_one_gamma, Real.mittagLeffler_one_one]]
  induction n with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', show deriv Real.exp = Real.exp from
      funext fun t ↦ (Real.hasDerivAt_exp t).deriv, ih]
/-- Explicit Fock-space expansion of the stretched coherent state:
$|\varsigma\rangle_\sigma = \exp(-|\varsigma|^{2\sigma}/2)
\sum_{n=0}^\infty \frac{\varsigma^{\sigma n}}{\sqrt{n!}}|n\rangle$. -/
theorem stretchedCoherentState_apply {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    (stretchedCoherentState hσ ς) n =
      Complex.exp (-((‖ς‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        (cpowParam ς σ ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [stretchedCoherentState, frGenCoherentState_apply, frGenCoherentCoeff, Real.Gamma_one,
    Real.sqrt_one, one_mul, iteratedDeriv_prabhakar_one_one_one,
    show Real.sqrt (Real.exp (-(‖ς‖ ^ (2 * σ)))) = Real.exp (-(‖ς‖ ^ (2 * σ)) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring,
    Complex.ofReal_div, Complex.ofReal_exp]; push_cast; ring
/-- Eigenstate property of stretched coherent states under the annihilation operator:
$a|\varsigma\rangle_\sigma = \varsigma^\sigma |\varsigma\rangle_\sigma$. -/
theorem annihilation_stretchedCoherentState {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    annihilation (stretchedCoherentState hσ ς : ℕ → ℂ) =
      cpowParam ς σ • (stretchedCoherentState hσ ς : ℕ → ℂ) := by
  ext n; simp only [annihilation, Pi.smul_apply, smul_eq_mul, stretchedCoherentState_apply]
  have hne : ((Real.sqrt (n + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show Real.sqrt ((n + 1).factorial : ℝ) = Real.sqrt (n.factorial : ℝ) * Real.sqrt (n + 1) by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, Real.sqrt_mul (Nat.cast_nonneg _),
        Nat.cast_add_one], Complex.ofReal_mul, pow_succ']; field_simp [hne]
/-- Overcompleteness inner product of two stretched quantum coherent states:
${}_\sigma\langle\eta|\varsigma\rangle_\sigma = \exp\left(-\frac{|\eta|^{2\sigma}}{2} -
\frac{|\varsigma|^{2\sigma}}{2} + \eta^{\sigma\ast}\varsigma^\sigma\right)$. -/
theorem inner_stretchedCoherentState {σ : ℝ} (hσ : 0 < σ) (η ς : ℂ) :
    ⟪stretchedCoherentState hσ η, stretchedCoherentState hσ ς⟫_ℂ =
      Complex.exp (-((‖η‖ ^ (2 * σ) : ℝ) : ℂ) / 2 - ((‖ς‖ ^ (2 * σ) : ℝ) : ℂ) / 2 +
        starRingEnd ℂ (cpowParam η σ) * cpowParam ς σ) := by
  let a := Complex.exp (-((‖η‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  let b := Complex.exp (-((‖ς‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  let w := starRingEnd ℂ (cpowParam η σ) * cpowParam ς σ
  refine (lp.hasSum_inner (stretchedCoherentState hσ η) (stretchedCoherentState hσ ς)).unique ?_
  rw [show Complex.exp (-((‖η‖ ^ (2 * σ) : ℝ) : ℂ) / 2 - ((‖ς‖ ^ (2 * σ) : ℝ) : ℂ) / 2 +
      starRingEnd ℂ (cpowParam η σ) * cpowParam ς σ) = a * b * Complex.exp w by
    dsimp only [a, b, w]; rw [← Complex.exp_add, ← Complex.exp_add, sub_eq_add_neg]; congr 1; ring]
  have hexp : HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w
  refine (hexp.mul_left (a * b)).congr_fun fun n ↦ ?_
  rw [RCLike.inner_apply', stretchedCoherentState_apply, stretchedCoherentState_apply, map_mul,
    map_div₀, map_pow, show starRingEnd ℂ a = a by dsimp only [a]; rw [← Complex.exp_conj,
      map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofNat],
    Complex.conj_ofReal, mul_mul_mul_comm, div_mul_div_comm, ← mul_pow, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
/-- Poisson photon statistics of stretched quantum coherent states:
$P_\sigma(n, \varsigma) = \frac{|\varsigma|^{2\sigma n}}{n!}\exp(-|\varsigma|^{2\sigma})$. -/
theorem normSq_inner_numberState_stretchedCoherentState {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    ‖⟪numberState n, stretchedCoherentState hσ ς⟫_ℂ‖ ^ 2 =
      (‖ς‖ ^ (2 * σ)) ^ n / (n.factorial : ℝ) * Real.exp (-(‖ς‖ ^ (2 * σ))) := by
  rw [stretchedCoherentState, normSq_inner_numberState_frGenCoherentState, frGenCountProb_def,
    Real.Gamma_one, one_mul, one_mul, neg_neg, iteratedDeriv_prabhakar_one_one_one]
/-- Evolution operator matrix element in the stretched coherent-state basis
($\mu = \nu = \gamma = 1$). -/
theorem inner_stretchedCoherentState_numberEvolutionOp {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (ω t : ℝ) :
    ⟪stretchedCoherentState hσ ς,
        numberEvolutionOp (ω * t) (stretchedCoherentState hσ ς)⟫_ℂ =
      Complex.exp ((‖ς‖ ^ (2 * σ) : ℝ) * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) - 1)) := by
  rw [stretchedCoherentState, inner_frGenCoherentState_numberEvolutionOp, Real.Gamma_one,
    Complex.ofReal_one, one_mul, Complex.prabhakar_one_gamma, Complex.mittagLeffler_one_one]
/-- Standard Glauber coherent-state evolution matrix element ($\sigma = 1$). -/
theorem inner_stretchedCoherentState_numberEvolutionOp_one (ς : ℂ) (ω t : ℝ) :
    ⟪stretchedCoherentState zero_lt_one ς,
        numberEvolutionOp (ω * t) (stretchedCoherentState zero_lt_one ς)⟫_ℂ =
      Complex.exp ((‖ς‖ ^ 2 : ℝ) * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) - 1)) := by
  simpa using inner_stretchedCoherentState_numberEvolutionOp zero_lt_one ς ω t
/-- Katriel's Bell-number identity: at $\|\varsigma\| = 1$,
${}_\sigma\langle\varsigma|(a^+a)^m|\varsigma\rangle_\sigma = B_m$. -/
theorem katriel_bell_number_identity {σ : ℝ} (hσ : 0 < σ) {ς : ℂ} (hς : ‖ς‖ = 1) (m : ℕ) :
    ∑' n : ℕ, (n : ℝ) ^ m * ‖⟪numberState n, stretchedCoherentState hσ ς⟫_ℂ‖ ^ 2 =
      (Nat.bell m : ℝ) := by
  rw [stretchedCoherentState,
    expectation_numberOp_pow_frGenCoherentState_of_norm_eq_one zero_lt_one le_rfl zero_lt_one
      (by norm_num) hσ hς m, frGenBellNumber_one_one_one]
private abbrev csqrtFact (n : ℕ) : ℂ := ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
private abbrev rsqrtFact (n : ℕ) : ℝ := Real.sqrt (n.factorial : ℝ)
private abbrev csqrtSucc (n : ℕ) : ℂ := ((Real.sqrt (n + 1) : ℝ) : ℂ)
private lemma rsqrtFact_pos (n : ℕ) : 0 < rsqrtFact n :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
private lemma rsqrtFact_ne_zero (n : ℕ) : rsqrtFact n ≠ 0 := (rsqrtFact_pos n).ne'
private lemma sqrt_fact_ne_zero (n : ℕ) : csqrtFact n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rsqrtFact_ne_zero n)
private lemma csqrtSucc_ne_zero (n : ℕ) : csqrtSucc n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
private lemma sqrt_fact_mul_self (n : ℕ) : csqrtFact n * csqrtFact n = (n.factorial : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
private lemma rsqrtFact_succ (m : ℕ) : rsqrtFact (m + 1) = Real.sqrt (m + 1) * rsqrtFact m := by
  dsimp only [rsqrtFact]; rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Nat.cast_add_one]
private lemma sqrt_fact_succ (n : ℕ) : csqrtFact (n + 1) = csqrtSucc n * csqrtFact n := by
  dsimp only [csqrtFact, csqrtSucc]; rw [Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add_one, Complex.ofReal_mul]
/-- Normal-ordered creation expansion from the vacuum state:
$|\varsigma\rangle_\sigma = \exp(-|\varsigma|^{2\sigma}/2)
\sum_{n=0}^\infty \frac{(\varsigma^\sigma a^+)^n}{n!}|0\rangle$. -/
theorem hasSum_stretchedCoherentState_creation_vacuum {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    HasSum (fun n : ℕ ↦
        (Complex.exp (-((‖ς‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (cpowParam ς σ ^ n / (n.factorial : ℂ)) *
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • numberState n)
      (stretchedCoherentState hσ ς) := by
  refine (lp.hasSum_single (hp := by norm_num) (stretchedCoherentState hσ ς)).congr_fun fun n ↦ ?_
  ext m; simp only [lp.coeFn_smul, Pi.smul_apply, numberState_apply, lp.coeFn_single,
    Pi.single_apply, smul_eq_mul, stretchedCoherentState_apply]
  split_ifs with h
  · subst m; rw [← sqrt_fact_mul_self n]; field_simp [sqrt_fact_ne_zero n]
  · simp

/-! ### Weyl Displacement Operator and Stretched Displacement Operator on Fock Space -/

private lemma weyl_phase_zero (α : ℂ) :
    Complex.exp (1 / 2 * (-α * starRingEnd ℂ α - starRingEnd ℂ (-α) * α)) = 1 := by
  rw [show 1 / 2 * (-α * starRingEnd ℂ α - starRingEnd ℂ (-α) * α) = 0 by simp; ring,
    Complex.exp_zero]
/-- Matrix element $\langle m | D(\alpha) | n \rangle$ of
$D(\alpha) = \exp(\alpha a^+ - \alpha^\ast a)$. -/
def weylMatrixElem (α : ℂ) (m n : ℕ) : ℂ :=
  Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) *
    (((Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
    ∑ k ∈ Finset.range (min m n + 1),
      α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
        ((k.factorial : ℂ) * ((m - k).factorial : ℂ) * ((n - k).factorial : ℂ))
/-- Conjugate symmetry
$\langle m | D(\alpha) | n \rangle^\ast = \langle n | D(-\alpha) | m \rangle$. -/
theorem star_weylMatrixElem (α : ℂ) (m n : ℕ) :
    starRingEnd ℂ (weylMatrixElem α m n) = weylMatrixElem (-α) n m := by
  simp only [weylMatrixElem, map_mul, map_sum, map_div₀, map_pow, map_neg, norm_neg,
    Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj, Complex.ofReal_mul,
    Nat.min_comm m n]
  rw [mul_comm (csqrtFact m) (csqrtFact n)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp only [starRingEnd_self_apply]; ring)
/-- Evaluation of `weylMatrixElem` at $\alpha = 0$:
$\langle m | D(0) | n \rangle = \delta_{m,n}$. -/
@[simp]
theorem weylMatrixElem_zero (m n : ℕ) : weylMatrixElem 0 m n = if m = n then 1 else 0 := by
  simp only [weylMatrixElem, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul, map_zero]
  split_ifs with h
  · subst h; simp only [min_self]; rw [Finset.sum_eq_single m]
    · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    · intro k hk hne; simp [Nat.sub_ne_zero_of_lt
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  · rw [Finset.sum_eq_zero (fun k hk ↦ by
      have hk_le : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have := hk_le.trans (min_le_left _ _); have := hk_le.trans (min_le_right _ _)
      by_cases hkm : m ≤ k
      · simp [Nat.sub_eq_zero_of_le hkm, show n - k ≠ 0 by omega]
      · simp [Nat.sub_ne_zero_of_lt (Nat.lt_of_not_le hkm)]), mul_zero]
private lemma hasSum_pow_injective_ball {r : ℝ} (hr : 0 < r) {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n ↦ a n * z ^ n) (f z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n ↦ b n * z ^ n) (f z)) (n : ℕ) :
    a n = b n := by
  have hp (c : ℕ → ℂ) (hc : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun k ↦ c k * z ^ k) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    hasFPowerSeriesAt_iff.mpr (Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun z hz ↦ by
      simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hc z hz⟩)
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p ↦ p.coeff n) ((hp a ha).eq_formalMultilinearSeries (hp b hb))
private lemma hasSum_exp_triple (c w₁ w₂ w₃ : ℂ) :
    HasSum (fun t : ℕ × ℕ × ℕ ↦ c * (w₁ ^ t.1 / (t.1.factorial : ℂ)) *
        (w₂ ^ t.2.1 / (t.2.1.factorial : ℂ)) * (w₃ ^ t.2.2 / (t.2.2.factorial : ℂ)))
      (c * Complex.exp (w₁ + w₂ + w₃)) := by
  have he (w : ℂ) : HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w
  have hs (w : ℂ) : Summable (fun k : ℕ ↦ ‖w ^ k / (k.factorial : ℂ)‖) := by
    simpa only [Real.exp_eq_exp_ℝ, norm_div, norm_pow, Complex.norm_natCast] using
      (NormedSpace.expSeries_div_hasSum_exp ‖w‖).summable
  have h123 := ((he w₁).mul ((he w₂).mul (he w₃) (summable_mul_of_summable_norm (hs w₂) (hs w₃)))
    (summable_mul_of_summable_norm (hs w₁)
      (summable_mul_of_summable_norm (hs w₂) (hs w₃)).norm)).mul_left c
  rw [show c * (Complex.exp w₁ * (Complex.exp w₂ * Complex.exp w₃)) = c * Complex.exp (w₁ + w₂ + w₃)
    by rw [← Complex.exp_add, ← Complex.exp_add, add_assoc]] at h123
  exact h123.congr_fun fun _ ↦ by ring
private def weylSigmaEquiv : (Σ p : ℕ × ℕ, Finset.range (min p.1 p.2 + 1)) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.2.1, s.1.1 - s.2.1, s.1.2 - s.2.1)
  invFun t := ⟨(t.1 + t.2.1, t.1 + t.2.2), ⟨t.1,
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_min (by omega) (by omega)))⟩⟩
  left_inv := fun ⟨⟨m, n⟩, ⟨k, hk⟩⟩ ↦ by
    have hk' : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); ext <;> dsimp <;> omega
  right_inv := fun ⟨k, a, b⟩ ↦ by ext <;> dsimp <;> omega
/-- Double exponential generating function of `weylMatrixElem`. -/
theorem hasSum_weylMatrixElem_mul_div_sqrt (α u v : ℂ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        weylMatrixElem α p.1 p.2 *
          (u ^ p.1 / ((Real.sqrt (p.1.factorial : ℝ) : ℝ) : ℂ)) *
          (v ^ p.2 / ((Real.sqrt (p.2.factorial : ℝ) : ℝ) : ℂ)))
      (Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + u * v + α * u - starRingEnd ℂ α * v)) := by
  let E₀ := Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ))
  have he := weylSigmaEquiv.hasSum_iff.mpr
    (hasSum_exp_triple E₀ (u * v) (α * u) (-(starRingEnd ℂ α) * v))
  rw [show E₀ * Complex.exp (u * v + α * u + -(starRingEnd ℂ α) * v) =
    Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + u * v + α * u - starRingEnd ℂ α * v) by
    dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; ring] at he
  refine (he.sigma fun p ↦ hasSum_fintype _).congr_fun fun p ↦ ?_
  rw [weylMatrixElem, ← Finset.sum_attach (Finset.range (min p.1 p.2 + 1))]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ min p.1 p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
  have hm : u ^ p.1 = u ^ k.1 * u ^ (p.1 - k.1) := by
    rw [← pow_add, Nat.add_sub_of_le (hk.trans (min_le_left _ _))]
  have hn : v ^ p.2 = v ^ k.1 * v ^ (p.2 - k.1) := by
    rw [← pow_add, Nat.add_sub_of_le (hk.trans (min_le_right _ _))]
  dsimp only [Function.comp_apply, weylSigmaEquiv, Equiv.coe_fn_mk]
  rw [hm, hn, mul_pow, mul_pow, mul_pow, Complex.ofReal_mul]
  change E₀ * (csqrtFact p.1 * csqrtFact p.2) * _ * (u ^ k.1 * u ^ (p.1 - k.1) / csqrtFact p.1) *
    (v ^ k.1 * v ^ (p.2 - k.1) / csqrtFact p.2) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc E₀ * (csqrtFact p.1 * csqrtFact p.2) *
        (α ^ (p.1 - k.1) * (-(starRingEnd ℂ α)) ^ (p.2 - k.1) *
          (((p.2 - k.1).factorial : ℂ)⁻¹ * (((p.1 - k.1).factorial : ℂ)⁻¹ *
            (k.1.factorial : ℂ)⁻¹))) *
        (u ^ k.1 * u ^ (p.1 - k.1) * (csqrtFact p.1)⁻¹) *
        (v ^ k.1 * v ^ (p.2 - k.1) * (csqrtFact p.2)⁻¹)
      = (csqrtFact p.1 * (csqrtFact p.1)⁻¹) * (csqrtFact p.2 * (csqrtFact p.2)⁻¹) *
          (E₀ * (u ^ k.1 * v ^ k.1 * (k.1.factorial : ℂ)⁻¹) *
            (α ^ (p.1 - k.1) * u ^ (p.1 - k.1) * ((p.1 - k.1).factorial : ℂ)⁻¹) *
            ((-(starRingEnd ℂ α)) ^ (p.2 - k.1) * v ^ (p.2 - k.1) *
              ((p.2 - k.1).factorial : ℂ)⁻¹)) := by ring
    _ = _ := by
        rw [mul_inv_cancel₀ (sqrt_fact_ne_zero p.1), mul_inv_cancel₀ (sqrt_fact_ne_zero p.2),
          one_mul, one_mul]
/-- Column exponential generating function of `weylMatrixElem`. -/
theorem hasSum_weylMatrixElem_col (α u : ℂ) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦ weylMatrixElem α m n * (u ^ m / ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ)))
      (Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u) *
        ((u - starRingEnd ℂ α) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ))) := by
  let S : ℕ → ℂ := fun n' ↦ ∑' m : ℕ, weylMatrixElem α m n' * (u ^ m / csqrtFact m)
  have hs_dbl (v : ℂ) : Summable (fun p : ℕ × ℕ ↦
      weylMatrixElem α p.1 p.2 * (u ^ p.1 / csqrtFact p.1) * (v ^ p.2 / csqrtFact p.2)) :=
    (hasSum_weylMatrixElem_mul_div_sqrt α u v).summable
  suffices hSn : S n = Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u) *
      ((u - starRingEnd ℂ α) ^ n / csqrtFact n) by
    rw [← hSn]; exact (((hs_dbl 1).prod_symm.prod_factor n).mul_right (csqrtFact n) |>.congr
      fun m ↦ by simp only [Prod.swap_prod_mk, one_pow]; field_simp [sqrt_fact_ne_zero n]).hasSum
  have hv (v : ℂ) :
      HasSum (fun n' : ℕ ↦ (S n' / csqrtFact n') * v ^ n')
        (Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + u * v + α * u - starRingEnd ℂ α * v)) ∧
      HasSum (fun n' : ℕ ↦ ((Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u) *
          ((u - starRingEnd ℂ α) ^ n' / csqrtFact n')) / csqrtFact n') * v ^ n')
        (Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + u * v + α * u - starRingEnd ℂ α * v)) := by
    refine ⟨?_, ?_⟩
    · have h1 := (hs_dbl v).prod_symm.prod.hasSum
      have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr
        (hasSum_weylMatrixElem_mul_div_sqrt α u v)).tsum_eq
      dsimp only [Function.comp_apply, Equiv.prodComm_apply] at h2
      rw [← (hs_dbl v).prod_symm.tsum_prod, h2] at h1
      refine h1.congr_fun fun n' ↦ ?_; dsimp only [S]
      rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr fun _ ↦ by simp only [Prod.swap_prod_mk]; ring
    · have hexp : HasSum (fun n' : ℕ ↦ ((u - starRingEnd ℂ α) * v) ^ n' / (n'.factorial : ℂ))
          (Complex.exp ((u - starRingEnd ℂ α) * v)) := by
        simpa only [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp ((u - starRingEnd ℂ α) * v)
      have hmul := hexp.mul_left (Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u))
      rw [← Complex.exp_add, show -((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u + (u - starRingEnd ℂ α) * v =
        -((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + u * v + α * u - starRingEnd ℂ α * v by ring] at hmul
      refine hmul.congr_fun fun n' ↦ ?_; rw [mul_pow, ← sqrt_fact_mul_self n']
      field_simp [sqrt_fact_ne_zero n']
  exact (div_left_inj₀ (sqrt_fact_ne_zero n)).mp
    (hasSum_pow_injective_ball zero_lt_one (fun v _ ↦ (hv v).1) (fun v _ ↦ (hv v).2) n)
private lemma summable_pow_div_sqrt_factorial (B : ℝ) (hB : 0 ≤ B) :
    Summable (fun k : ℕ ↦ B ^ k / rsqrtFact k) := by
  let B' : ℝ := max B 1; let f : ℕ → ℝ := fun k ↦ B' ^ k / rsqrtFact k
  have hf_sum : Summable f := by
    let N : ℕ := Nat.ceil ((2 * B') ^ 2); rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [f]; positivity) (fun k ↦ ?_)
      (summable_geometric_two.mul_right (f N))
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : (2 * B') ^ 2 ≤ (((k + N : ℕ) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil ((2 * B') ^ 2); push_cast; linarith [show (0 : ℝ) ≤ k by positivity]
      have hratio : B' / Real.sqrt (((k + N : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)]
      have hstep : f (k + 1 + N) = (B' / Real.sqrt (((k + N : ℕ) + 1 : ℕ) : ℝ)) * f (k + N) := by
        dsimp only [f]; rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ', rsqrtFact_succ]
        have h1 : Real.sqrt (((k + N : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h1, rsqrtFact_ne_zero (k + N)]
      calc f (k + 1 + N) ≤ (1 / 2) * ((1 / 2) ^ k * f N) := by
            rw [hstep]; exact mul_le_mul hratio ih (by dsimp only [f]; positivity) (by norm_num)
        _ = (1 / 2) ^ (k + 1) * f N := by rw [pow_succ']; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hB (le_max_left B 1) k) (by positivity)) hf_sum
private lemma norm_weylMatrixElem_le_div_fact (α : ℂ) (m p : ℕ) :
    ‖weylMatrixElem α m p‖ ≤
      rsqrtFact m * rsqrtFact p * (4 * (‖α‖ + 1)) ^ (m + p) / (p.factorial : ℝ) := by
  rw [weylMatrixElem, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ k ∈ Finset.range (min m p + 1),
      α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (p - k) /
        ((k.factorial : ℂ) * ((m - k).factorial : ℂ) * ((p - k).factorial : ℂ))‖ ≤
      (4 * (‖α‖ + 1)) ^ (m + p) / (p.factorial : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (min m p + 1),
        ‖α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (p - k) /
          ((k.factorial : ℂ) * ((m - k).factorial : ℂ) * ((p - k).factorial : ℂ))‖ ≤
        (‖α‖ + 1) ^ (m + p) * ((2 : ℝ) ^ p / (p.factorial : ℝ)) := fun k hk ↦ by
      have hkp : k ≤ p := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right _ _)
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, RingHomIsometric.norm_map,
        norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_eq_mul_one_div]
      refine mul_le_mul (by rw [← pow_add]; exact (pow_le_pow_left₀ (norm_nonneg _)
        (by linarith) _).trans (pow_le_pow_right₀ (by linarith [norm_nonneg α]) (by omega)))
        ?_ (by positivity) (by positivity)
      have hcp : (p.choose k : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.choose_le_two_pow p k
      have hfp : (p.factorial : ℝ) =
          (p.choose k : ℝ) * (k.factorial : ℝ) * ((p - k).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkp).symm
      have hmk1 : (1 : ℝ) ≤ ((m - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m - k)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hfp]
      nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) * ((p - k).factorial : ℝ) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ p * ((k.factorial : ℝ) * ((p - k).factorial : ℝ)) by positivity]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard : ((min m p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + p) := by
      exact_mod_cast (Nat.succ_le_succ (min_le_right m p)).trans
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left p m)))
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (m + p) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((min m p + 1 : ℕ) : ℝ) * ((‖α‖ + 1) ^ (m + p) * ((2 : ℝ) ^ p / (p.factorial : ℝ)))
        ≤ (2 : ℝ) ^ (m + p) *
            ((‖α‖ + 1) ^ (m + p) * ((2 : ℝ) ^ (m + p) / (p.factorial : ℝ))) := by gcongr
      _ = (4 * (‖α‖ + 1)) ^ (m + p) / (p.factorial : ℝ) := by
          rw [show (4 : ℝ) * (‖α‖ + 1) = 2 * 2 * (‖α‖ + 1) by ring, mul_pow, mul_pow]; ring
  calc Real.exp (-(‖α‖ ^ 2 / 2)) * (rsqrtFact m * rsqrtFact p) * _
      ≤ 1 * (rsqrtFact m * rsqrtFact p) * ((4 * (‖α‖ + 1)) ^ (m + p) / (p.factorial : ℝ)) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖α‖])
    _ = rsqrtFact m * rsqrtFact p * (4 * (‖α‖ + 1)) ^ (m + p) / (p.factorial : ℝ) := by ring
private lemma summable_weyl_col_kernel (α β u : ℂ) (hu : 4 * (‖α‖ + 1) * ‖u‖ < 1) (n : ℕ) :
    Summable (fun q : ℕ × ℕ ↦
      weylMatrixElem β q.2 n * (weylMatrixElem α q.1 q.2 * (u ^ q.1 / csqrtFact q.1))) := by
  let A : ℝ := 4 * (‖α‖ + 1); let B : ℝ := 4 * (‖β‖ + 1); let C : ℝ := rsqrtFact n * B ^ n
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
    (Summable.mul_of_nonneg ((summable_geometric_of_lt_one (by positivity) hu).mul_left C)
      (summable_pow_div_sqrt_factorial (A * B) (by positivity))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))).of_norm
  have hα := norm_weylMatrixElem_le_div_fact α q.1 q.2
  have hβ := norm_weylMatrixElem_le_div_fact (-β) n q.2
  rw [← star_weylMatrixElem β q.2 n, Complex.norm_conj, norm_neg] at hβ
  have hsq2 : rsqrtFact q.2 ≤ (q.2.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ rsqrtFact q.2 :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.factorial_pos _)
    nlinarith [show rsqrtFact q.2 ^ 2 = (q.2.factorial : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (rsqrtFact_pos q.1).le]
  calc ‖weylMatrixElem β q.2 n‖ * (‖weylMatrixElem α q.1 q.2‖ * (‖u‖ ^ q.1 / rsqrtFact q.1))
      ≤ (rsqrtFact n * rsqrtFact q.2 * B ^ (n + q.2) / (q.2.factorial : ℝ)) *
          ((rsqrtFact q.1 * rsqrtFact q.2 * A ^ (q.1 + q.2) / (q.2.factorial : ℝ)) *
            (‖u‖ ^ q.1 / rsqrtFact q.1)) := by gcongr
    _ = C * (A * ‖u‖) ^ q.1 * ((A * B) ^ q.2 / (q.2.factorial : ℝ)) := by
        have hsq := Real.sq_sqrt (Nat.cast_nonneg q.2.factorial)
        dsimp only [C, rsqrtFact]; simp only [mul_pow, pow_add]
        field_simp [(rsqrtFact_pos q.1).ne', (rsqrtFact_pos q.2).ne']; rw [hsq]; ring
    _ ≤ C * (A * ‖u‖) ^ q.1 * ((A * B) ^ q.2 / rsqrtFact q.2) := by gcongr
private lemma summable_weyl_kernel_prod (α β : ℂ) (m n : ℕ) :
    Summable (fun p : ℕ ↦ weylMatrixElem α m p * weylMatrixElem β p n) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (((NormedSpace.expSeries_div_hasSum_exp (16 * (‖α‖ + 1) * (‖β‖ + 1))).summable).mul_left
      (rsqrtFact m * rsqrtFact n * (4 * (‖α‖ + 1)) ^ m * (4 * (‖β‖ + 1)) ^ n)))
  have h1 := norm_weylMatrixElem_le_div_fact α m p
  have h2 := norm_weylMatrixElem_le_div_fact (-β) n p
  rw [← star_weylMatrixElem, Complex.norm_conj, norm_neg] at h2
  rw [norm_mul]; refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (16 * (‖α‖ + 1) * (‖β‖ + 1)) ^ p = (4 * (‖α‖ + 1)) ^ p * (4 * (‖β‖ + 1)) ^ p by
    rw [← mul_pow]; congr 1; ring]
  dsimp only [rsqrtFact]; rw [pow_add, pow_add]; field_simp [(rsqrtFact_pos p).ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
/-- Weyl group multiplication law for matrix elements. -/
theorem hasSum_weylMatrixElem_mul (α β : ℂ) (m n : ℕ) :
    HasSum (fun p : ℕ ↦ weylMatrixElem α m p * weylMatrixElem β p n)
      (Complex.exp (1 / 2 * (α * starRingEnd ℂ β - starRingEnd ℂ α * β)) *
        weylMatrixElem (α + β) m n) := by
  suffices htsum : (∑' p : ℕ, weylMatrixElem α m p * weylMatrixElem β p n) =
      Complex.exp (1 / 2 * (α * starRingEnd ℂ β - starRingEnd ℂ α * β)) *
        weylMatrixElem (α + β) m n by
    rw [← htsum]; exact (summable_weyl_kernel_prod α β m n).hasSum
  let c : ℂ := Complex.exp (1 / 2 * (α * starRingEnd ℂ β - starRingEnd ℂ α * β))
  let r : ℝ := 1 / (4 * (‖α‖ + 1) + 1); have hr : 0 < r := by positivity
  let a : ℕ → ℂ := fun m' ↦ (∑' p : ℕ, weylMatrixElem α m' p * weylMatrixElem β p n) / csqrtFact m'
  let b : ℕ → ℂ := fun m' ↦ (c * weylMatrixElem (α + β) m' n) / csqrtFact m'
  let f : ℂ → ℂ := fun u ↦ c * (Complex.exp (-((‖α + β‖ ^ 2 / 2 : ℝ) : ℂ) + (α + β) * u) *
    ((u - starRingEnd ℂ (α + β)) ^ n / csqrtFact n))
  have ha : ∀ u ∈ Metric.ball (0 : ℂ) r, HasSum (fun m' ↦ a m' * u ^ m') (f u) := by
    intro u hu; rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hu
    have hu' : 4 * (‖α‖ + 1) * ‖u‖ < 1 := by nlinarith [norm_nonneg u]
    have hs := summable_weyl_col_kernel α β u hu' n
    have h2 : (∑' p : ℕ, ∑' m' : ℕ,
        weylMatrixElem β p n * (weylMatrixElem α m' p * (u ^ m' / csqrtFact m'))) = f u := by
      simp_rw [tsum_mul_left, (hasSum_weylMatrixElem_col α u _).tsum_eq,
        mul_left_comm (weylMatrixElem β _ n), tsum_mul_left,
        (hasSum_weylMatrixElem_col β (u - starRingEnd ℂ α) n).tsum_eq]
      dsimp only [f, c]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
        show u - starRingEnd ℂ α - starRingEnd ℂ β = u - starRingEnd ℂ (α + β) by
          simp only [map_add]; ring]; congr 2
      have hre : (2 : ℂ) * ((α * starRingEnd ℂ β).re : ℂ) =
          α * starRingEnd ℂ β + starRingEnd ℂ α * β := by
        simpa [map_mul, starRingEnd_self_apply] using (Complex.add_conj (α * starRingEnd ℂ β)).symm
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]; push_cast; linear_combination (1 / 2 : ℂ) * hre
    rw [← h2, hs.tsum_comm]; refine hs.prod.hasSum.congr_fun fun m' ↦ ?_; dsimp only [a]
    rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  have hb : ∀ u ∈ Metric.ball (0 : ℂ) r, HasSum (fun m' ↦ b m' * u ^ m') (f u) := fun u _ ↦
    ((hasSum_weylMatrixElem_col (α + β) u n).mul_left c).congr_fun fun _ ↦ by dsimp only [b]; ring
  exact (div_left_inj₀ (sqrt_fact_ne_zero m)).mp (hasSum_pow_injective_ball hr ha hb m)
/-- Column orthonormality of Weyl displacement matrix elements. -/
theorem hasSum_star_weylMatrixElem_mul (α : ℂ) (m n : ℕ) :
    HasSum (fun p : ℕ ↦ starRingEnd ℂ (weylMatrixElem α p m) * weylMatrixElem α p n)
      (if m = n then 1 else 0) := by
  have h := hasSum_weylMatrixElem_mul (-α) α m n
  rw [neg_add_cancel, weylMatrixElem_zero, weyl_phase_zero α, one_mul] at h
  exact h.congr_fun fun _ ↦ by rw [star_weylMatrixElem]
private lemma memℓp_weylCol (α : ℂ) (n : ℕ) : Memℓp (fun m : ℕ ↦ weylMatrixElem α m n) 2 := by
  refine memℓp_gen ((Complex.reCLM.summable
    (hasSum_star_weylMatrixElem_mul α n n).summable).congr fun _ ↦ ?_)
  simp only [toReal_two, Real.rpow_natCast, Complex.reCLM_apply]
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private def weylCol (α : ℂ) (n : ℕ) : FockSpace := ⟨_, memℓp_weylCol α n⟩
private lemma inner_weylCol (α : ℂ) (m n : ℕ) :
    ⟪weylCol α m, weylCol α n⟫_ℂ = if m = n then 1 else 0 :=
  ((lp.hasSum_inner (weylCol α m) (weylCol α n)).congr_fun fun _ ↦
    (RCLike.inner_apply' _ _).symm).unique (hasSum_star_weylMatrixElem_mul α m n)
private lemma summable_weylMatrixElem_mul_fock (α : ℂ) (m : ℕ) (ψ : FockSpace) :
    Summable (fun n : ℕ ↦ weylMatrixElem α m n * ψ n) :=
  (lp.hasSum_inner (weylCol (-α) m) ψ).summable.congr fun _ ↦ by
    simp only [weylCol, RCLike.inner_apply', star_weylMatrixElem, neg_neg]
private lemma weylDisplacement_partial_norm_le (α : ℂ) (ψ : FockSpace) (M : ℕ) :
    ∑ m ∈ Finset.range M, ‖∑' n : ℕ, weylMatrixElem α m n * ψ n‖ ^ (2 : ℕ) ≤ ‖ψ‖ ^ 2 := by
  let fN : ℕ → ℝ := fun N ↦
    ∑ m ∈ Finset.range M, ‖∑ n ∈ Finset.range N, weylMatrixElem α m n * ψ n‖ ^ (2 : ℕ)
  have htend : Filter.Tendsto fN atTop
      (𝓝 (∑ m ∈ Finset.range M, ‖∑' n : ℕ, weylMatrixElem α m n * ψ n‖ ^ (2 : ℕ))) := by
    induction M with
    | zero => simp [fN]
    | succ M ih =>
      simp only [Finset.sum_range_succ, fN] at ih ⊢
      exact ih.add (((summable_weylMatrixElem_mul_fock α M ψ).hasSum.tendsto_sum_nat).norm.pow 2)
  refine le_of_tendsto' htend fun N ↦ ?_
  let vN : FockSpace := ∑ n ∈ Finset.range N, ψ n • weylCol α n
  have hvN_norm : ‖vN‖ ^ 2 = ∑ n ∈ Finset.range N, ‖ψ n‖ ^ (2 : ℕ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; dsimp only [vN]; rw [sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change (⟪ψ i • weylCol α i, ∑ x ∈ Finset.range N, ψ x • weylCol α x⟫_ℂ).re = _
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_weylCol,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · intro j _ hne; rw [inner_smul_left, inner_smul_right, inner_weylCol,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, mul_zero, mul_zero]
    · exact fun hnot ↦ absurd hi hnot
  have hpart : fN N ≤ ‖vN‖ ^ 2 := by
    rw [norm_sq_lp_eq_tsum, show fN N = ∑ m ∈ Finset.range M, ‖vN m‖ ^ (2 : ℕ) from
      Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [fN, vN]; simp only [lp.coeFn_sum, lp.coeFn_smul, weylCol, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact (summable_norm_sq_lp vN).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
  rw [hvN_norm] at hpart; rw [norm_sq_lp_eq_tsum]
  exact hpart.trans ((summable_norm_sq_lp ψ).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
private lemma memℓp_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    Memℓp (fun m : ℕ ↦ ∑' n : ℕ, weylMatrixElem α m n * ψ n) 2 := by
  refine memℓp_gen ?_; simpa only [toReal_two, Real.rpow_natCast] using
    summable_of_sum_range_le (fun _ ↦ by positivity) (weylDisplacement_partial_norm_le α ψ)
/-- Unitary Weyl displacement operator $D(\alpha) = \exp(\alpha a^+ - \alpha^\ast a)$
on `FockSpace`. -/
def weylDisplacementOp (α : ℂ) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨_, memℓp_weylDisplacement α ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext m; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_weylMatrixElem_mul_fock α m ψ₁).tsum_add
          (summable_weylMatrixElem_mul_fock α m ψ₂)
      map_smul' := fun c ψ ↦ by
        ext m; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm]
        exact tsum_mul_left } 1 fun ψ ↦ by
      rw [one_mul]; change ‖(⟨_, memℓp_weylDisplacement α ψ⟩ : FockSpace)‖ ≤ ‖ψ‖
      have hsq : ‖(⟨_, memℓp_weylDisplacement α ψ⟩ : FockSpace)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [norm_sq_lp_eq_tsum]; exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (weylDisplacement_partial_norm_le α ψ)
      nlinarith [norm_nonneg (⟨_, memℓp_weylDisplacement α ψ⟩ : FockSpace), norm_nonneg ψ]
/-- Coordinate action of `weylDisplacementOp`. -/
@[simp]
theorem weylDisplacementOp_apply (α : ℂ) (ψ : FockSpace) (m : ℕ) :
    weylDisplacementOp α ψ m = ∑' n : ℕ, weylMatrixElem α m n * ψ n := by
  rw [weylDisplacementOp, LinearMap.mkContinuous_apply]; rfl
/-- Action of `weylDisplacementOp` on a photon number state $|n\rangle$. -/
theorem weylDisplacementOp_apply_numberState (α : ℂ) (n m : ℕ) :
    weylDisplacementOp α (numberState n) m = weylMatrixElem α m n := by
  rw [weylDisplacementOp_apply, tsum_eq_single n]; · simp [numberState_apply]
  · intro _ hne; simp [numberState_apply, hne]
private lemma summable_norm_weylMatrixElem_row (α : ℂ) (m : ℕ) :
    Summable (fun p : ℕ ↦ ‖weylMatrixElem α m p‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_pow_div_sqrt_factorial (4 * (‖α‖ + 1)) (by positivity)).mul_left
      (rsqrtFact m * (4 * (‖α‖ + 1)) ^ m))
  refine (norm_weylMatrixElem_le_div_fact α m p).trans_eq ?_
  dsimp only [rsqrtFact]; rw [pow_add]; field_simp [(rsqrtFact_pos p).ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
private lemma tsum_norm_weylMatrixElem_mul_le (β : ℂ) (p : ℕ) (ψ : FockSpace) :
    (∑' n : ℕ, ‖weylMatrixElem β p n * ψ n‖) ≤ ‖ψ‖ := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have hcs := Real.inner_le_Lp_mul_Lq (Finset.range N) (fun n ↦ ‖weylMatrixElem β p n‖)
    (fun n ↦ ‖ψ n‖) Real.HolderConjugate.two_two
  simp only [← norm_mul, abs_of_nonneg (norm_nonneg _), Real.rpow_two] at hcs
  have hb1 : (∑ n ∈ Finset.range N, ‖weylMatrixElem β p n‖ ^ (2 : ℕ)) ≤ 1 := by
    have h1 : (∑' n : ℕ, ‖(weylCol (-β) p) n‖ ^ (2 : ℕ)) = 1 := by
      have h0 := congrArg Complex.re (inner_weylCol (-β) p p)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
      change RCLike.re ⟪weylCol (-β) p, weylCol (-β) p⟫_ℂ = (1 : ℂ).re at h0
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), Complex.one_re, norm_sq_lp_eq_tsum] at h0; exact h0
    rw [show (∑ n ∈ Finset.range N, ‖weylMatrixElem β p n‖ ^ (2 : ℕ)) =
        ∑ n ∈ Finset.range N, ‖(weylCol (-β) p) n‖ ^ (2 : ℕ) from Finset.sum_congr rfl fun _ _ ↦ by
      simp only [weylCol, ← star_weylMatrixElem β p _, Complex.norm_conj]]
    exact ((summable_norm_sq_lp (weylCol (-β) p)).sum_le_tsum (Finset.range N)
      fun _ _ ↦ by positivity).trans_eq h1
  have hb2 : (∑ n ∈ Finset.range N, ‖ψ n‖ ^ (2 : ℕ)) ≤ ‖ψ‖ ^ (2 : ℕ) := by
    rw [norm_sq_lp_eq_tsum]
    exact (summable_norm_sq_lp ψ).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  calc ∑ n ∈ Finset.range N, ‖weylMatrixElem β p n * ψ n‖
      ≤ (∑ n ∈ Finset.range N, ‖weylMatrixElem β p n‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
          (∑ n ∈ Finset.range N, ‖ψ n‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (1 : ℝ) ^ (1 / 2 : ℝ) * (‖ψ‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by gcongr
    _ = ‖ψ‖ := by
        rw [Real.one_rpow, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
private lemma tsum_matrix_mul_vec (A B : ℕ → ℕ → ℂ) (x : ℕ → ℂ) (m : ℕ) (C : ℝ)
    (hrow : ∀ p : ℕ, Summable (fun n : ℕ ↦ ‖B p n * x n‖))
    (hbd : ∀ p : ℕ, (∑' n : ℕ, ‖B p n * x n‖) ≤ C)
    (hA : Summable (fun p : ℕ ↦ ‖A m p‖)) (hcol : ∀ n : ℕ, Summable (fun p : ℕ ↦ A m p * B p n)) :
    (∑' p : ℕ, A m p * (∑' n : ℕ, B p n * x n)) = ∑' n : ℕ, (∑' p : ℕ, A m p * B p n) * x n := by
  have hsG : Summable (fun q : ℕ × ℕ ↦ A m q.1 * (B q.1 q.2 * x q.2)) := by
    refine (((summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun p ↦ (hrow p).mul_left ‖A m p‖, Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun p ↦ by
          dsimp only; rw [(hrow p).tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hbd p) (norm_nonneg _)) (hA.mul_right C)⟩).congr
      fun q ↦ (norm_mul _ _).symm).of_norm
  rw [← tsum_congr fun p ↦ ((hrow p).of_norm).tsum_mul_left (A m p), hsG.tsum_comm.symm]
  exact tsum_congr fun n ↦ by
    rw [← (hcol n).tsum_mul_right (x n)]; exact tsum_congr fun _ ↦ (mul_assoc _ _ _).symm
/-- Weyl operator composition law:
$D(\alpha) D(\beta) = \exp\bigl(\tfrac{1}{2}(\alpha\beta^\ast - \alpha^\ast\beta)\bigr)
D(\alpha + \beta)$. -/
theorem weylDisplacementOp_mul (α β : ℂ) :
    weylDisplacementOp α * weylDisplacementOp β =
      Complex.exp (1 / 2 * (α * starRingEnd ℂ β - starRingEnd ℂ α * β)) •
        weylDisplacementOp (α + β) := by
  ext ψ m; change weylDisplacementOp α (weylDisplacementOp β ψ) m =
    Complex.exp (1 / 2 * (α * starRingEnd ℂ β - starRingEnd ℂ α * β)) *
      weylDisplacementOp (α + β) ψ m
  simp only [weylDisplacementOp_apply]
  rw [tsum_matrix_mul_vec (weylMatrixElem α) (weylMatrixElem β) ψ m ‖ψ‖
    (fun p ↦ (summable_weylMatrixElem_mul_fock β p ψ).norm)
    (fun p ↦ tsum_norm_weylMatrixElem_mul_le β p ψ)
    (summable_norm_weylMatrixElem_row α m) (fun n ↦ summable_weyl_kernel_prod α β m n),
    ← ((summable_weylMatrixElem_mul_fock (α + β) m ψ).tsum_mul_left _)]
  exact tsum_congr fun n ↦ by rw [(hasSum_weylMatrixElem_mul α β m n).tsum_eq]; ring
/-- Evaluation of `weylDisplacementOp` at $\alpha = 0$: $D(0) = I$. -/
@[simp]
theorem weylDisplacementOp_zero : weylDisplacementOp 0 = 1 := by
  ext ψ m; simp [weylDisplacementOp_apply, weylMatrixElem_zero]
private lemma weylDisplacementOp_neg_mul_self (α : ℂ) :
    weylDisplacementOp (-α) * weylDisplacementOp α = 1 := by
  rw [weylDisplacementOp_mul, neg_add_cancel, weylDisplacementOp_zero, weyl_phase_zero α, one_smul]
/-- Isometry property of `weylDisplacementOp`: $\|D(\alpha)\psi\| = \|\psi\|$. -/
theorem norm_weylDisplacementOp_apply (α : ℂ) (ψ : FockSpace) :
    ‖weylDisplacementOp α ψ‖ = ‖ψ‖ := by
  have hbd (β : ℂ) (ϕ : FockSpace) : ‖weylDisplacementOp β ϕ‖ ≤ ‖ϕ‖ := by
    simpa only [one_mul] using (weylDisplacementOp β).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) ϕ
  refine le_antisymm (hbd α ψ) ?_
  calc ‖ψ‖ = ‖(weylDisplacementOp (-α) * weylDisplacementOp α) ψ‖ := by
        rw [weylDisplacementOp_neg_mul_self]; rfl
    _ ≤ ‖weylDisplacementOp α ψ‖ := hbd (-α) _
/-- Adjoint identity for `weylDisplacementOp`: $D(\alpha)^+ = D(-\alpha)$. -/
theorem adjoint_weylDisplacementOp (α : ℂ) :
    ContinuousLinearMap.adjoint (weylDisplacementOp α) = weylDisplacementOp (-α) := by
  let U : FockSpace →ₗᵢ[ℂ] FockSpace :=
    ⟨(weylDisplacementOp (-α)).toLinearMap, norm_weylDisplacementOp_apply (-α)⟩
  refine ContinuousLinearMap.ext fun ϕ ↦ ext_inner_right ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← U.inner_map_map ϕ (weylDisplacementOp α ψ),
    show U (weylDisplacementOp α ψ) = ψ from
      DFunLike.congr_fun (weylDisplacementOp_neg_mul_self α) ψ]; rfl

/-- Stretched displacement operator $D_\sigma(\varsigma) = D(\varsigma^\sigma)$ on `FockSpace`. -/
def stretchedDisplacementOp {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) : FockSpace →L[ℂ] FockSpace :=
  weylDisplacementOp
    (if ς = 0 then (if h0 : σ = 0 then absurd h0 hσ.ne' else 0) else ς ^ (σ : ℂ))
/-- Unfolding identity `stretchedDisplacementOp hσ ς = weylDisplacementOp (cpowParam ς σ)`. -/
@[simp]
theorem stretchedDisplacementOp_eq {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    stretchedDisplacementOp hσ ς = weylDisplacementOp (cpowParam ς σ) := by
  simp [stretchedDisplacementOp, cpowParam, hσ.ne']
/-- Specialization of `stretchedDisplacementOp` at $\sigma = 1$: $D_1(\varsigma) = D(\varsigma)$. -/
theorem stretchedDisplacementOp_one_right (ς : ℂ) :
    stretchedDisplacementOp zero_lt_one ς = weylDisplacementOp ς := by simp
/-- Left unitarity of the stretched displacement operator:
$D_\sigma^+(\varsigma) D_\sigma(\varsigma) = I$. -/
theorem adjoint_stretchedDisplacementOp_mul_self {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    (ContinuousLinearMap.adjoint (stretchedDisplacementOp hσ ς)) *
      stretchedDisplacementOp hσ ς = 1 := by
  rw [stretchedDisplacementOp_eq, adjoint_weylDisplacementOp, weylDisplacementOp_neg_mul_self]
/-- Right unitarity of the stretched displacement operator:
$D_\sigma(\varsigma) D_\sigma^+(\varsigma) = I$. -/
theorem stretchedDisplacementOp_mul_adjoint_self {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    stretchedDisplacementOp hσ ς *
      (ContinuousLinearMap.adjoint (stretchedDisplacementOp hσ ς)) = 1 := by
  rw [stretchedDisplacementOp_eq, adjoint_weylDisplacementOp]
  simpa only [neg_neg] using weylDisplacementOp_neg_mul_self (-cpowParam ς σ)
private lemma norm_cpowParam_sq {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    ‖cpowParam ς σ‖ ^ 2 = ‖ς‖ ^ (2 * σ) := by
  rw [norm_cpowParam hσ ς, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ς)]
  congr 1; push_cast; ring
/-- Displacement of the vacuum state produces the stretched coherent state:
$D_\sigma(\varsigma)|0\rangle = |\varsigma\rangle_\sigma$. -/
theorem stretchedDisplacementOp_numberState_zero {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    stretchedDisplacementOp hσ ς (numberState 0) = stretchedCoherentState hσ ς := by
  ext m; rw [stretchedDisplacementOp_eq, weylDisplacementOp_apply_numberState, weylMatrixElem,
    stretchedCoherentState_apply, norm_cpowParam_sq hσ ς, show min m 0 + 1 = 1 by omega]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    Real.sqrt_one, mul_one, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  rw [← sqrt_fact_mul_self m]; field_simp [sqrt_fact_ne_zero m]
private lemma hasSum_fun_iff {ι : Type*} (f : ι → ℕ → ℂ) (g : ℕ → ℂ) :
    HasSum f g ↔ ∀ m : ℕ, HasSum (fun i ↦ f i m) (g m) := by
  simp only [HasSum, tendsto_pi_nhds, Finset.sum_apply]
private lemma creation_smul (c : ℂ) (ψ : ℕ → ℂ) : creation (c • ψ) = c • creation ψ := by
  ext m; cases m <;> simp [creation]; ring
private lemma creation_iterate_smul (j : ℕ) (c : ℂ) (ψ : ℕ → ℂ) :
    (creation^[j]) (c • ψ) = c • (creation^[j]) ψ := by
  induction j with | zero => rfl | succ j ih => simp only [Function.iterate_succ_apply', ih,
    creation_smul]
private lemma creation_iterate_sum {ι : Type*} (s : Finset ι) (j : ℕ) (f : ι → ℕ → ℂ) :
    (creation^[j]) (∑ k ∈ s, f k) = ∑ k ∈ s, (creation^[j]) (f k) := by
  induction j with | zero => rfl | succ j ih =>
    simp only [Function.iterate_succ_apply', ih]; ext m; cases m <;> simp [creation, Finset.mul_sum]
private lemma creation_iterate_numberState (j k : ℕ) :
    (creation^[j]) (numberState k : ℕ → ℂ) =
      ((rsqrtFact (k + j) / rsqrtFact k : ℝ) : ℂ) • (numberState (k + j) : ℕ → ℂ) := by
  induction j with | zero => simp [div_self (rsqrtFact_ne_zero k)] | succ j ih =>
    rw [Function.iterate_succ_apply', ih, creation_smul, creation_numberState, smul_smul,
      ← Complex.ofReal_mul]; congr 2; rw [← add_assoc, rsqrtFact_succ (k + j)]
    field_simp [rsqrtFact_ne_zero k]
private lemma annihilation_iterate_apply (l : ℕ) (W : ℕ → ℂ) (m : ℕ) :
    (annihilation^[l]) W m = ((rsqrtFact (m + l) / rsqrtFact m : ℝ) : ℂ) * W (m + l) := by
  induction l generalizing m with | zero => simp [div_self (rsqrtFact_ne_zero m)] | succ l ih =>
    rw [Function.iterate_succ_apply', annihilation, ih (m + 1), ← mul_assoc, ← Complex.ofReal_mul,
      show m + 1 + l = m + (l + 1) by omega]
    congr 1; rw [rsqrtFact_succ m]; field_simp [rsqrtFact_ne_zero m]
private lemma creation_annihilation_numberState_apply (j k n m : ℕ) (hkn : k ≤ n) :
    (creation^[j]) ((annihilation^[n - k]) (numberState n : ℕ → ℂ)) m =
      if m = k + j then
        ((rsqrtFact n / rsqrtFact k : ℝ) : ℂ) * ((rsqrtFact (k + j) / rsqrtFact k : ℝ) : ℂ)
      else 0 := by
  have h1 : (annihilation^[n - k]) (numberState n : ℕ → ℂ) =
      ((rsqrtFact n / rsqrtFact k : ℝ) : ℂ) • (numberState k : ℕ → ℂ) := by
    ext i; simp only [annihilation_iterate_apply, numberState_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k; · subst hik; simp [Nat.add_sub_of_le hkn]
    · simp [hik, show i + (n - k) ≠ n by omega]
  rw [h1, creation_iterate_smul, creation_iterate_numberState]
  simp only [Pi.smul_apply, smul_eq_mul, numberState_apply]; split_ifs with hmk <;> simp
/-- Normal-ordered Baker–Campbell–Hausdorff expansion on photon number states. -/
theorem hasSum_stretchedDisplacementOp_normal_ordered {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (Complex.exp (-((‖ς‖ ^ (2 * σ) / 2 : ℝ) : ℂ)) *
            (cpowParam ς σ ^ j / (j.factorial : ℂ))) •
          ((creation^[j]) (∑ k ∈ Finset.range (n + 1),
            ((-(starRingEnd ℂ (cpowParam ς σ))) ^ (n - k) / ((n - k).factorial : ℂ)) •
              ((annihilation^[n - k]) (numberState n : ℕ → ℂ)))))
      (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ) := by
  rw [hasSum_fun_iff]; intro m
  rw [stretchedDisplacementOp_eq, weylDisplacementOp_apply_numberState, weylMatrixElem,
    norm_cpowParam_sq hσ ς]
  let E := Complex.exp (-((‖ς‖ ^ (2 * σ) / 2 : ℝ) : ℂ)); let α := cpowParam ς σ
  suffices hsum : (∑ j ∈ Finset.range (m + 1),
      ((E * (α ^ j / (j.factorial : ℂ))) • ((creation^[j]) (∑ k ∈ Finset.range (n + 1),
        ((-(starRingEnd ℂ α)) ^ (n - k) / ((n - k).factorial : ℂ)) •
          ((annihilation^[n - k]) (numberState n : ℕ → ℂ))))) m) =
      E * (((rsqrtFact m * rsqrtFact n : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range (min m n + 1), α ^ (m - k) * (-(starRingEnd ℂ α)) ^ (n - k) /
          ((k.factorial : ℂ) * ((m - k).factorial : ℂ) * ((n - k).factorial : ℂ)) by
    rw [← hsum]; refine hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt, Pi.smul_apply, smul_eq_mul, creation_iterate_sum,
      Finset.sum_apply, creation_iterate_smul] at hj ⊢
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [creation_annihilation_numberState_apply j k n m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ite_eq_right_iff.mpr (by omega), mul_zero],
      mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul, creation_iterate_sum, Finset.sum_apply,
    creation_iterate_smul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (min_le_right m n)),
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff, min_lt_iff] at hk
      rw [creation_annihilation_numberState_apply j k n m hk.2,
        ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero], add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_eq_single (m - k)]
  · rw [creation_annihilation_numberState_apply (m - k) k n m (hk_le.trans (min_le_right _ _))]
    simp only [Nat.add_sub_of_le (hk_le.trans (min_le_left _ _)), ↓reduceIte, Complex.ofReal_div,
      Complex.ofReal_mul]
    rw [← sqrt_fact_mul_self k]; field_simp [sqrt_fact_ne_zero k]
  · intro j _ hne; rw [creation_annihilation_numberState_apply j k n m
      (hk_le.trans (min_le_right _ _)), ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
private lemma hasSum_weylMatrixElem_antinormal (α : ℂ) (m n : ℕ) :
    HasSum (fun l : ℕ ↦ Complex.exp ((‖α‖ ^ 2 / 2 : ℝ) : ℂ) *
        ((-(starRingEnd ℂ α)) ^ l / (l.factorial : ℂ)) *
        ((n.factorial : ℂ) * ((m + l).choose n : ℂ) / (csqrtFact m * csqrtFact n)) *
        α ^ (m + l - n)) (weylMatrixElem α m n) := by
  let S : ℂ := csqrtFact m * csqrtFact n
  let g : ℕ → ℕ × ℕ → ℂ := fun l ij ↦ Complex.exp ((‖α‖ ^ 2 / 2 : ℝ) : ℂ) *
    ((-(starRingEnd ℂ α)) ^ l / (l.factorial : ℂ)) *
    ((n.factorial : ℂ) * (m.choose ij.1 : ℂ) * (l.choose ij.2 : ℂ) / S) * α ^ (m + l - n)
  let term : ℕ → ℕ → ℂ := fun i j ↦ Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ)) *
    (((rsqrtFact m * rsqrtFact n : ℝ) : ℂ)) * (α ^ (m - i) * (-(starRingEnd ℂ α)) ^ j /
      ((i.factorial : ℂ) * ((m - i).factorial : ℂ) * (j.factorial : ℂ)))
  have hij : ∀ ij ∈ Finset.antidiagonal n,
      HasSum (fun l : ℕ ↦ g l ij) (if ij.1 ≤ m then term ij.1 ij.2 else 0) := by
    intro ij hij_mem; have hij_sum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij_mem
    split_ifs with him
    · rw [← hasSum_nat_add_iff' ij.2, Finset.sum_eq_zero fun r hr ↦ by
        simp [g, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)], sub_zero]
      let C : ℂ := Complex.exp ((‖α‖ ^ 2 / 2 : ℝ) : ℂ) *
        ((-(starRingEnd ℂ α)) ^ ij.2 / (ij.2.factorial : ℂ)) *
        ((n.factorial : ℂ) * (m.choose ij.1 : ℂ) / S) * α ^ (m - ij.1)
      have hexp0 : HasSum (fun i : ℕ ↦ C * ((-(starRingEnd ℂ α) * α) ^ i / (i.factorial : ℂ)))
          (C * Complex.exp (-(starRingEnd ℂ α) * α)) := by
        simpa only [Complex.exp_eq_exp_ℂ] using
          (NormedSpace.expSeries_div_hasSum_exp (-(starRingEnd ℂ α) * α)).mul_left C
      have hexp1 : HasSum (fun i : ℕ ↦ C * ((-(starRingEnd ℂ α) * α) ^ i / (i.factorial : ℂ)))
          (term ij.1 ij.2) := by
        convert hexp0 using 1; dsimp only [C, S, term]
        rw [mul_comm _ (Complex.exp (-(starRingEnd ℂ α) * α)), ← mul_assoc, ← mul_assoc,
          ← mul_assoc, ← Complex.exp_add]
        have hfm : (m.choose ij.1 : ℂ) * (ij.1.factorial : ℂ) * ((m - ij.1).factorial : ℂ) =
            (m.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
        rw [show -(starRingEnd ℂ α) * α + ((‖α‖ ^ 2 / 2 : ℝ) : ℂ) = -((‖α‖ ^ 2 / 2 : ℝ) : ℂ) by
          rw [← Complex.normSq_eq_norm_sq, show -(starRingEnd ℂ α) * α = -(α * starRingEnd ℂ α) by
            ring, Complex.mul_conj]; push_cast; ring, Complex.ofReal_mul]
        field_simp [sqrt_fact_ne_zero m, sqrt_fact_ne_zero n,
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.1),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - ij.1)),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.2)]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rw [← hfm]; ring
      refine hexp1.congr_fun fun r ↦ ?_; dsimp only [g, C, S]
      have hch : (((r + ij.2).choose ij.2 : ℕ) : ℂ) * (ij.2.factorial : ℂ) *
          (r.factorial : ℂ) = ((r + ij.2).factorial : ℂ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left ij.2 r)
        rw [Nat.add_sub_cancel_right] at h; exact_mod_cast h
      rw [show m + (r + ij.2) - n = (m - ij.1) + r by omega, pow_add, pow_add, ← hch]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left ij.2 r)).ne',
        sqrt_fact_ne_zero m, sqrt_fact_ne_zero n]; ring
    · exact (hasSum_zero (α := ℂ)).congr_fun fun _ ↦ by
        simp [g, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le him)]
  have hsum := hasSum_sum hij
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ if i ≤ m then term i j else 0),
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (min_le_right m n)),
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk ↦ by
      simp only [Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff, min_lt_iff] at hk
      rw [ite_eq_right_iff.mpr (by omega)], add_zero,
    show (∑ k ∈ Finset.range (min m n + 1), if k ≤ m then term k (n - k) else 0) =
      weylMatrixElem α m n by
      rw [weylMatrixElem, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_left _ _)) h]] at hsum
  refine hsum.congr_fun fun l ↦ ?_
  rw [Nat.add_choose_eq m l n, Nat.cast_sum]; simp only [Finset.mul_sum, Finset.sum_div,
    Finset.sum_mul, Nat.cast_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring
/-- Anti-normal-ordered Baker–Campbell–Hausdorff expansion on photon number states. -/
theorem hasSum_stretchedDisplacementOp_antinormal_ordered {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    HasSum
      (fun l : ℕ ↦
        (Complex.exp ((‖ς‖ ^ (2 * σ) / 2 : ℝ) : ℂ) *
            ((-(starRingEnd ℂ (cpowParam ς σ))) ^ l / (l.factorial : ℂ))) •
          ((annihilation^[l]) (fun m : ℕ ↦ ∑' j : ℕ,
            (cpowParam ς σ ^ j / (j.factorial : ℂ)) * ((creation^[j]) (numberState n : ℕ → ℂ) m))))
      (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ) := by
  have hW (k : ℕ) : (∑' j : ℕ, (cpowParam ς σ ^ j / (j.factorial : ℂ)) *
      ((creation^[j]) (numberState n : ℕ → ℂ) k)) =
      if n ≤ k then (cpowParam ς σ ^ (k - n) / ((k - n).factorial : ℂ)) *
        ((rsqrtFact k / rsqrtFact n : ℝ) : ℂ) else 0 := by
    split_ifs with hnk
    · rw [tsum_eq_single (k - n)]; · simp [creation_iterate_numberState, Nat.add_sub_of_le hnk]
      · intro j _; simp [creation_iterate_numberState, show k ≠ n + j by omega]
    · exact ((hasSum_zero (α := ℂ)).congr_fun fun j ↦ by
        simp [creation_iterate_numberState, show k ≠ n + j by omega]).tsum_eq
  rw [hasSum_fun_iff]; intro m
  rw [stretchedDisplacementOp_eq, weylDisplacementOp_apply_numberState]
  refine (hasSum_weylMatrixElem_antinormal (cpowParam ς σ) m n).congr_fun fun l ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, annihilation_iterate_apply, hW, norm_cpowParam_sq hσ ς]
  split_ifs with hle
  · have hch : (((m + l).choose n : ℕ) : ℂ) * (n.factorial : ℂ) *
        ((m + l - n).factorial : ℂ) = ((m + l).factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hsq : csqrtFact (m + l) ^ 2 = ((m + l).factorial : ℂ) := by rw [sq, sqrt_fact_mul_self]
    simp only [Complex.ofReal_div]; field_simp [sqrt_fact_ne_zero m, sqrt_fact_ne_zero n,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + l - n))]
    rw [hsq, ← hch, Nat.add_comm m l]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + m - n))]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hle)]
private lemma weylMatrixElem_creation_rec (α : ℂ) (m n : ℕ) :
    csqrtSucc m * weylMatrixElem α m n =
      csqrtSucc n * weylMatrixElem α (m + 1) (n + 1) +
        starRingEnd ℂ α * weylMatrixElem α (m + 1) n := by
  let G : ℕ → ℂ → ℂ := fun r u ↦ Complex.exp (-((‖α‖ ^ 2 / 2 : ℝ) : ℂ) + α * u) *
    ((u - starRingEnd ℂ α) ^ r / csqrtFact r)
  have hA : ∀ u : ℂ, HasSum (fun k : ℕ ↦ (csqrtSucc n *
      (weylMatrixElem α k (n + 1) / csqrtFact k)) * u ^ k) (csqrtSucc n * G (n + 1) u) := fun u ↦
    ((hasSum_weylMatrixElem_col α u (n + 1)).mul_left (csqrtSucc n)).congr_fun fun _ ↦ by ring
  have hB : ∀ u : ℂ, HasSum (fun k : ℕ ↦ ((if k = 0 then 0 else weylMatrixElem α (k - 1) n /
      csqrtFact (k - 1)) - starRingEnd ℂ α * (weylMatrixElem α k n / csqrtFact k)) * u ^ k)
      (csqrtSucc n * G (n + 1) u) := fun u ↦ by
    have hu1 : HasSum (fun k : ℕ ↦ (if k = 0 then 0 else weylMatrixElem α (k - 1) n /
        csqrtFact (k - 1)) * u ^ k) (u * G n u) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]; simp only [↓reduceIte, zero_mul, sub_zero]
      exact ((hasSum_weylMatrixElem_col α u n).mul_left u).congr_fun fun _ ↦ by
        simp [pow_succ']; ring
    have hf : u * G n u - starRingEnd ℂ α * G n u = csqrtSucc n * G (n + 1) u := by
      dsimp only [G]; rw [sqrt_fact_succ n, pow_succ']
      field_simp [csqrtSucc_ne_zero n, sqrt_fact_ne_zero n]; ring
    rw [← hf]; exact (hu1.sub ((hasSum_weylMatrixElem_col α u n).mul_left
      (starRingEnd ℂ α))).congr_fun fun _ ↦ by ring
  have hinj := hasSum_pow_injective_ball zero_lt_one (fun u _ ↦ hA u) (fun u _ ↦ hB u) (m + 1)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    sqrt_fact_succ m] at hinj
  field_simp [csqrtSucc_ne_zero m, sqrt_fact_ne_zero m] at hinj; linear_combination -hinj
private lemma weylMatrixElem_annihilation_rec (α : ℂ) (m n : ℕ) :
    csqrtSucc m * weylMatrixElem α (m + 1) (n + 1) - csqrtSucc n * weylMatrixElem α m n =
      α * weylMatrixElem α m (n + 1) := by
  have h := congrArg (starRingEnd ℂ) (weylMatrixElem_creation_rec (-α) n m)
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, star_weylMatrixElem,
    starRingEnd_self_apply, neg_neg] at h; linear_combination -h
/-- Vacuum commutator identity
$[a, D_\sigma(\varsigma)]|0\rangle = \varsigma^\sigma D_\sigma(\varsigma)|0\rangle$. -/
theorem commutator_annihilation_stretchedDisplacementOp_numberState_zero
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) :
    annihilation (stretchedDisplacementOp hσ ς (numberState 0) : ℕ → ℂ) =
      cpowParam ς σ • (stretchedDisplacementOp hσ ς (numberState 0) : ℕ → ℂ) := by
  rw [stretchedDisplacementOp_numberState_zero, annihilation_stretchedCoherentState]
/-- Excited-state commutator identity
$a D_\sigma(\varsigma)|n + 1\rangle - D_\sigma(\varsigma) a|n + 1\rangle
= \varsigma^\sigma D_\sigma(\varsigma)|n + 1\rangle$. -/
theorem commutator_annihilation_stretchedDisplacementOp_numberState_succ
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    annihilation (stretchedDisplacementOp hσ ς (numberState (n + 1)) : ℕ → ℂ) -
        ((Real.sqrt (n + 1) : ℝ) : ℂ) • (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ) =
      cpowParam ς σ • (stretchedDisplacementOp hσ ς (numberState (n + 1)) : ℕ → ℂ) := by
  ext m; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, annihilation,
    stretchedDisplacementOp_eq, weylDisplacementOp_apply_numberState]
  exact weylMatrixElem_annihilation_rec (cpowParam ς σ) m n
private def shiftAnnihilationTarget (σ : ℝ) (ς : ℂ) : ℕ → FockSpace
  | 0 => cpowParam ς σ • numberState 0
  | k + 1 => csqrtSucc k • numberState k + cpowParam ς σ • numberState (k + 1)
private lemma annihilation_stretchedDisplacementOp_numberState_eq
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    annihilation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ) =
      (stretchedDisplacementOp hσ ς (shiftAnnihilationTarget σ ς n) : ℕ → ℂ) := by
  ext m; cases n with
  | zero =>
    rw [shiftAnnihilationTarget, map_smul, lp.coeFn_smul]
    exact congrFun (commutator_annihilation_stretchedDisplacementOp_numberState_zero hσ ς) m
  | succ k =>
    have h := congrFun (commutator_annihilation_stretchedDisplacementOp_numberState_succ hσ ς k) m
    simp only [shiftAnnihilationTarget, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h ⊢; linear_combination h
/-- Square-summability of $a D_\sigma(\varsigma)|n\rangle$ in `FockSpace`. -/
theorem memℓp_annihilation_stretchedDisplacementOp_numberState
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    Memℓp (annihilation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ)) 2 := by
  rw [annihilation_stretchedDisplacementOp_numberState_eq]; exact lp.memℓp _
/-- Similarity transformation
$D_\sigma^+(\varsigma) a D_\sigma(\varsigma)|n\rangle = (a + \varsigma^\sigma)|n\rangle$. -/
theorem conj_annihilation_stretchedDisplacementOp_numberState
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    (ContinuousLinearMap.adjoint (stretchedDisplacementOp hσ ς)
        ⟨annihilation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ),
          memℓp_annihilation_stretchedDisplacementOp_numberState hσ ς n⟩ : ℕ → ℂ) =
      annihilation (numberState n : ℕ → ℂ) + cpowParam ς σ • (numberState n : ℕ → ℂ) := by
  rw [show (⟨annihilation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ),
        memℓp_annihilation_stretchedDisplacementOp_numberState hσ ς n⟩ : FockSpace) =
      stretchedDisplacementOp hσ ς (shiftAnnihilationTarget σ ς n) from
    Subtype.ext (annihilation_stretchedDisplacementOp_numberState_eq hσ ς n), ← mul_apply_eq_comp,
    DFunLike.congr_fun (adjoint_stretchedDisplacementOp_mul_self hσ ς) _, one_apply_eq_self]
  cases n with
  | zero => ext m; simp [shiftAnnihilationTarget, annihilation_numberState_zero, lp.coeFn_smul]
  | succ k =>
    ext m; simp only [shiftAnnihilationTarget, annihilation_numberState_succ, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, numberState_apply, mul_ite,
      mul_one, mul_zero]
private lemma creation_stretchedDisplacementOp_numberState_eq
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    creation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ) =
      (stretchedDisplacementOp hσ ς
        (csqrtSucc n • numberState (n + 1) +
          starRingEnd ℂ (cpowParam ς σ) • numberState n) : ℕ → ℂ) := by
  ext m; cases m with
  | zero =>
    have hfn : (((n + 1).factorial : ℕ) : ℂ) = csqrtSucc n * csqrtSucc n * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity)]; push_cast; ring
    simp only [creation, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, stretchedDisplacementOp_eq,
      weylDisplacementOp_apply_numberState, weylMatrixElem, Nat.zero_min, zero_add,
      Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one, Real.sqrt_one]
    change (0 : ℂ) = csqrtSucc n * (Complex.exp (-((‖cpowParam ς σ‖ ^ 2 / 2 : ℝ) : ℂ)) *
        csqrtFact (n + 1) * ((-(starRingEnd ℂ (cpowParam ς σ))) ^ (n + 1) /
          (((n + 1).factorial : ℕ) : ℂ))) +
      starRingEnd ℂ (cpowParam ς σ) * (Complex.exp (-((‖cpowParam ς σ‖ ^ 2 / 2 : ℝ) : ℂ)) *
        csqrtFact n * ((-(starRingEnd ℂ (cpowParam ς σ))) ^ n / (n.factorial : ℂ)))
    rw [sqrt_fact_succ n, hfn, pow_succ']
    field_simp [mul_ne_zero (csqrtSucc_ne_zero n)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]; ring
  | succ m =>
    simp only [creation, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, stretchedDisplacementOp_eq,
      weylDisplacementOp_apply_numberState]
    exact weylMatrixElem_creation_rec (cpowParam ς σ) m n
/-- Square-summability of $a^+ D_\sigma(\varsigma)|n\rangle$ in `FockSpace`. -/
theorem memℓp_creation_stretchedDisplacementOp_numberState
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    Memℓp (creation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ)) 2 := by
  rw [creation_stretchedDisplacementOp_numberState_eq]; exact lp.memℓp _
/-- Similarity transformation
$D_\sigma^+(\varsigma) a^+ D_\sigma(\varsigma)|n\rangle = (a^+ + \varsigma^{\sigma\ast})|n\rangle$.
-/
theorem conj_creation_stretchedDisplacementOp_numberState
    {σ : ℝ} (hσ : 0 < σ) (ς : ℂ) (n : ℕ) :
    (ContinuousLinearMap.adjoint (stretchedDisplacementOp hσ ς)
        ⟨creation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ),
          memℓp_creation_stretchedDisplacementOp_numberState hσ ς n⟩ : ℕ → ℂ) =
      creation (numberState n : ℕ → ℂ) +
        starRingEnd ℂ (cpowParam ς σ) • (numberState n : ℕ → ℂ) := by
  let ψ : FockSpace := csqrtSucc n • numberState (n + 1) +
    starRingEnd ℂ (cpowParam ς σ) • numberState n
  rw [show (⟨creation (stretchedDisplacementOp hσ ς (numberState n) : ℕ → ℂ),
        memℓp_creation_stretchedDisplacementOp_numberState hσ ς n⟩ : FockSpace) =
      stretchedDisplacementOp hσ ς ψ from
    Subtype.ext (creation_stretchedDisplacementOp_numberState_eq hσ ς n), ← mul_apply_eq_comp,
    DFunLike.congr_fun (adjoint_stretchedDisplacementOp_mul_self hσ ς) ψ, one_apply_eq_self]
  ext m; simp only [ψ, creation_numberState, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, numberState_apply, mul_ite, mul_one, mul_zero]

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete non-Poisson coherent-state and stretched-displacement witness at $\mu = \tfrac{1}{2}$,
$\nu = 2$, $\gamma = 3$, $\sigma = \tfrac{1}{2}$, and $\varsigma = 2$. -/
theorem coherentState_witness_half_two_three :
    ‖frGenCoherentState (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (1 : ℝ) / 2 * 3 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) 2‖ = 1 ∧
      (∑' n : ℕ, (n : ℝ) * ‖⟪numberState n,
        frGenCoherentState (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) / 2 * 3 ≤ 2)
          (by norm_num : (0 : ℝ) < 1 / 2) 2⟫_ℂ‖ ^ 2) = 8 / √Real.pi ∧
      mandelQ (frGenCoherentState (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) / 2 * 3 ≤ 2)
        (by norm_num : (0 : ℝ) < 1 / 2) 2) = 3 * √Real.pi - 8 / √Real.pi ∧
      (∑' n : ℕ, (n : ℝ) ^ 2 * ‖⟪numberState n,
        frGenCoherentState (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) / 2 * 3 ≤ 2)
          (by norm_num : (0 : ℝ) < 1 / 2) 2⟫_ℂ‖ ^ 2) = 24 + 8 / √Real.pi ∧
      stretchedDisplacementOp (by norm_num : (0 : ℝ) < 1 / 2) 2 (numberState 0) =
        stretchedCoherentState (by norm_num : (0 : ℝ) < 1 / 2) 2 ∧
      ‖stretchedDisplacementOp (by norm_num : (0 : ℝ) < 1 / 2) 2 (numberState 1)‖ = 1 := by
  have hnorm2 : ‖(2 : ℂ)‖ ^ (2 * (1 / 2 : ℝ)) = 2 := by simp
  have hG52 : Real.Gamma ((1 / 2 : ℝ) + 2) = 3 / 4 * √Real.pi := by
    rw [show (1 / 2 : ℝ) + 2 = ((1 / 2 : ℝ) + 1) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hG3 : Real.Gamma (2 * (1 / 2 : ℝ) + 2) = 2 := by
    rw [show 2 * (1 / 2 : ℝ) + 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hpoch : (ascPochhammer ℝ 2).eval (3 : ℝ) = 12 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]; norm_num
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨norm_frGenCoherentState _ _ _ _ _ _, ?_, ?_, ?_,
    stretchedDisplacementOp_numberState_zero _ _, ?_⟩
  · rw [expectation_numberOp_frGenCoherentState, hnorm2, Real.Gamma_two, hG52]
    field_simp [hpi]; ring
  · rw [mandelQ_frGenCoherentState _ _ _ _ _ (by norm_num), hnorm2, hpoch, Real.Gamma_two,
      hG52, hG3]; field_simp [hpi]; ring
  · rw [expectation_numberOp_pow_frGenCoherentState, frGenBellPoly_two, hnorm2, Real.Gamma_two,
      hG52, hG3]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    field_simp [hpi]; ring
  · rw [stretchedDisplacementOp_eq, norm_weylDisplacementOp_apply, norm_numberState]

end Papers.arxiv_2301_07100
