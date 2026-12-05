module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2303_17729.BaxterEquations
public import Papers.arxiv_2303_17729.AuxiliarySeries

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Bornology.Basic
import PaperLib.NumberTheory.QSeries.ThetaFactorization
import PaperLib.NumberTheory.QSeries.ThetaIdentities

/-!
# Wronskian $\Theta(x)$ and Direct Spectral Implication of Bethe-Ansatz Equations

Formalizes Eqs. (12)–(17) (direct implication) and the doubly-infinite matrix product
representation (line 180) of Sergey Sergeev's *Bethe Ansatz and Rogers-Ramanujan-type identities*
(`arXiv:2303.17729v1`): the Wronskian $\Theta(x)$ of $H(x)$ and $H'(x)$, its quasi-periodicity
$\Theta(x) = \omega (-x)^N \Theta(q x)$, its Jacobi $\theta$-product factorization
$\Theta(x) = \Theta_0 \prod_{k=1}^N \theta_q(x / z_k)$ with $\prod_{k=1}^N z_k = \omega^{-1}$,
its doubly-infinite matrix product realization, the Wronskian relations of $H^\#$ with $Q$,
the decomposition of $Q(x)$ as a ratio of $\theta$-functions, and the direct implication from
Baxter's $TQ$-equation (`BaxterTQEquation`) to the alternative spectral equations `SpectralBAE2`
on $\{z_k\}$ (with the converse proved in `SpectralConverse`).

## Main declarations

* `Papers.arxiv_2303_17729.wronskianTheta`: the Wronskian
  $\Theta(x) = H'(x) H(x/q) - q^S (\xi - x)^N (\xi - q/x)^N H'(x/q) H(x)$ of Eq. (12).
* `Papers.arxiv_2303_17729.wronskianTheta_qShift`: quasi-periodicity
  $\Theta(x) = \omega (-x)^N \Theta(q x)$ of Eq. (13).
* `Papers.arxiv_2303_17729.wronskianTheta_theta_factorization`: $\theta$-function product
  expansion of Eq. (14).
* `Papers.arxiv_2303_17729.wronskianTheta_theta_factorization_of_roots`: uniqueness of the
  $\theta$-product factorization Eq. (14) for a prescribed $N$-tuple of roots $\{z_k\}$ with
  pairwise disjoint $q$-orbits and $\prod_k z_k = \omega^{-1}$.
* `Papers.arxiv_2303_17729.wronskianTheta_doubleInfinite_matrix`: doubly-infinite matrix
  product representation of $\Theta(x)$ (line 180).
* `Papers.arxiv_2303_17729.wronskianHQ_eq`,
  `Papers.arxiv_2303_17729.wronskianHPrimeQPrime_eq`: the Wronskian identities Eqs. (15a)–(15b).
* `Papers.arxiv_2303_17729.q_eq_theta_ratio`: the $\theta$-ratio formula Eq. (16) for $Q(x)$.
* `Papers.arxiv_2303_17729.SpectralBAE2`: the alternative spectral equations Eq. (17) on
  $\{z_k\}$.
* `Papers.arxiv_2303_17729.baxterTQEquation_implies_spectralBAE2`: direct spectral implication
  from Baxter's $TQ$-equation to `SpectralBAE2`.
* `Papers.arxiv_2303_17729.exists_roots_spectralBAE2_of_baxterTQEquation`: existence form of the
  direct spectral implication producing both the $\theta$-product factorization and `SpectralBAE2`.
* `Papers.arxiv_2303_17729.spectralBAE2_iff_eliminated_kappaPrime`: elimination of the
  auxiliary parameter $\kappa'$ from `SpectralBAE2` (line 202).

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (12), lines 169–171: `wronskianTheta`, `differentiableOn_wronskianTheta`.
  * Eq. (13), lines 173–175: `wronskianTheta_qShift`.
  * Eq. (14), lines 177–179: `wronskianTheta_theta_factorization`,
    `wronskianTheta_theta_factorization_of_roots`.
  * Line 180: `wronskianTheta_doubleInfinite_matrix`.
  * Eq. (`\label{HQ}`), lines 184–192: `wronskianHQ_eq`, `wronskianHPrimeQPrime_eq`.
  * Eq. (`\label{Q2}`), lines 193–196: `q_eq_theta_ratio`.
  * Eq. (`\label{BAE2}`), lines 198–202: `SpectralBAE2`,
    `baxterTQEquation_implies_spectralBAE2`, `exists_roots_spectralBAE2_of_baxterTQEquation`,
    `spectralBAE2_iff_eliminated_kappaPrime`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Wronskian $\Theta(x)$, quasi-periodicity, and $\theta$-factorization (Eqs. 12–14) -/

/-- **Eq. (12)**: the Wronskian of $H$ and $H'$,
\[
  \Theta(x) = H'(x) H(x/q) - q^S (\xi - x)^N (\xi - q/x)^N H'(x/q) H(x).
\] -/
noncomputable def wronskianTheta (H H' : ℂ → ℂ) (q ξ : ℂ) (N S : ℕ) (x : ℂ) : ℂ :=
  H' x * H (x / q) - q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) * H x

/-- Defining formula for `wronskianTheta`. -/
theorem wronskianTheta_def (H H' : ℂ → ℂ) (q ξ : ℂ) (N S : ℕ) (x : ℂ) :
    wronskianTheta H H' q ξ N S x =
      H' x * H (x / q) - q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) * H x := by
  rfl

/-- Evaluation of `wronskianTheta`. -/
@[simp]
theorem wronskianTheta_apply (H H' : ℂ → ℂ) (q ξ : ℂ) (N S : ℕ) (x : ℂ) :
    wronskianTheta H H' q ξ N S x =
      H' x * H (x / q) - q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) * H x := by
  rfl

/-- Holomorphy of `wronskianTheta (auxH ...) (auxHPrime ...)` on $\mathbb{C} \setminus \{0\}$. -/
theorem differentiableOn_wronskianTheta (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) :
    DifferentiableOn ℂ
      (wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S) {0}ᶜ := by
  have hH_diff : Differentiable ℂ (auxH t N S q ξ ω) := differentiable_auxH t N S hq1 hres
  have hH'_diff : DifferentiableOn ℂ (auxHPrime t N S q ξ ω) {0}ᶜ :=
    differentiableOn_auxHPrime t N S hq1 hres'
  have hdiv0 : ∀ x ∈ ({0}ᶜ : Set ℂ), x / q ∈ ({0}ᶜ : Set ℂ) := fun x hx ↦
    div_ne_zero hx hq0
  have hH_div : DifferentiableOn ℂ (fun x : ℂ ↦ auxH t N S q ξ ω (x / q)) {0}ᶜ :=
    (hH_diff.comp (differentiable_id.div_const q)).differentiableOn
  have hH'_div : DifferentiableOn ℂ (fun x : ℂ ↦ auxHPrime t N S q ξ ω (x / q)) {0}ᶜ :=
    hH'_diff.comp (differentiableOn_id.div_const q) hdiv0
  have hfac1 : DifferentiableOn ℂ (fun x : ℂ ↦ (ξ - x) ^ N) {0}ᶜ :=
    ((differentiable_const ξ).sub differentiable_id).pow N |>.differentiableOn
  have hfac2 : DifferentiableOn ℂ (fun x : ℂ ↦ (ξ - q / x) ^ N) {0}ᶜ :=
    ((differentiableOn_const ξ).sub
      ((differentiableOn_const q).div differentiableOn_id fun _ hx ↦ hx)).pow N
  have hterm1 : DifferentiableOn ℂ
      (fun x : ℂ ↦ auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q)) {0}ᶜ :=
    hH'_diff.mul hH_div
  have hterm2 : DifferentiableOn ℂ
      (fun x : ℂ ↦ q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N *
        auxHPrime t N S q ξ ω (x / q) * auxH t N S q ξ ω x) {0}ᶜ :=
    ((((differentiableOn_const (q ^ S)).mul hfac1).mul hfac2).mul hH'_div).mul
      hH_diff.differentiableOn
  exact hterm1.sub hterm2

/-- **Eq. (13)**: for $x \ne 0$, the Wronskian $\Theta(x)$ satisfies
\[
  \Theta(x) = \omega (-x)^N \Theta(q x).
\] -/
theorem wronskianTheta_qShift {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) {x : ℂ} (hx : x ≠ 0) :
    wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
      ω * (-x) ^ N *
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x) := by
  let H := auxH t N S q ξ ω
  let H' := auxHPrime t N S q ξ ω
  have hTH := baxterTH_auxH hq0 hq1 hres (isTransferMatrix_iff.mp ht).2.2.1 x
  have hTH' := baxterTH_auxHPrime hq0 hq1 hω ht hres' hx
  rw [eval_baxterGamma] at hTH
  have hTH'_mul : t.eval x * H' x =
      ω * (-x) ^ N * H' (q * x) + q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) := by
    have hmul := congrArg (fun z : ℂ ↦ ω * (-x) ^ N * z) hTH'
    rw [← mul_assoc, mul_dualTransfer_eq hω N hx, eval_baxterGammaPrime] at hmul
    have hfac : (-x) ^ N * (1 - ξ * x⁻¹) ^ N = (ξ - x) ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp [hx]
      ring
    calc t.eval x * H' x
        = ω * (-x) ^ N * (H' (q * x) +
            ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N * H' (x / q)) := hmul
      _ = ω * (-x) ^ N * H' (q * x) +
            (ω * ω⁻¹) * q ^ S * ((-x) ^ N * (1 - ξ * x⁻¹) ^ N) *
              (ξ - q / x) ^ N * H' (x / q) := by
            rw [div_eq_mul_inv]; ring
      _ = ω * (-x) ^ N * H' (q * x) +
            q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) := by
            rw [mul_inv_cancel₀ hω, one_mul, hfac]
  have hq_div : q * x / q = x := mul_div_cancel_left₀ x hq0
  have hq_sub : (-x) ^ N * (ξ - q / (q * x)) ^ N = (1 - ξ * x) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp [hq0, hx]
    ring
  dsimp only [wronskianTheta]
  change H' x * H (x / q) - q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) * H x =
    ω * (-x) ^ N * (H' (q * x) * H (q * x / q) -
      q ^ S * (ξ - q * x) ^ N * (ξ - q / (q * x)) ^ N * H' (q * x / q) * H (q * x))
  rw [hq_div]
  have hH_div : H (x / q) =
      t.eval x * H x - ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H (q * x) := by
    linear_combination -hTH
  rw [hH_div]
  calc H' x * (t.eval x * H x - ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H (q * x)) -
          q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q) * H x
      = (t.eval x * H' x - q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * H' (x / q)) * H x -
          ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H' x * H (q * x) := by ring
    _ = (ω * (-x) ^ N * H' (q * x)) * H x -
          ω * q ^ S * ((-x) ^ N * (ξ - q / (q * x)) ^ N) * (ξ - q * x) ^ N * H' x * H (q * x) := by
          rw [hq_sub]
          linear_combination H x * hTH'_mul
    _ = ω * (-x) ^ N * (H' (q * x) * H x -
          q ^ S * (ξ - q * x) ^ N * (ξ - q / (q * x)) ^ N * H' x * H (q * x)) := by ring

/-- **Eq. (14)**: whenever $N \ge 1$, $q \ne 0$, $\lVert q \rVert < 1$, $\omega \ne 0$, and
$\Theta(x)$ does not vanish identically on $\mathbb{C} \setminus \{0\}$, there exist a nonzero
constant $\Theta_0$ and roots $z_0, \dots, z_{N-1} \in \mathbb{C} \setminus \{0\}$ with
$\prod_{k=0}^{N-1} z_k = \omega^{-1}$ such that
\[
  \Theta(x) = \Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k) \qquad (x \ne 0).
\] -/
theorem wronskianTheta_theta_factorization {t : Polynomial ℂ} {N S : ℕ} (hN : 1 ≤ N)
    {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x₀ ≠ 0) :
    ∃ (Θ₀ : ℂ) (z : Fin N → ℂ),
      Θ₀ ≠ 0 ∧ (∀ k : Fin N, z k ≠ 0) ∧ (∏ k : Fin N, z k) = ω⁻¹ ∧
        ∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
            Θ₀ * ∏ k : Fin N, TauCeti.qTheta q (x / z k) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  exact QSeries.exists_eq_const_mul_prod_qTheta
    ((differentiableOn_wronskianTheta t N S hq0 hq1 hres hres').analyticOnNhd
      isOpen_compl_singleton)
    hq0 hq1 hω hN
    (fun _ hx ↦ wronskianTheta_qShift hq0 hq1 hω ht hres hres' hx) hx₀ hfx₀

/-- **Line 180 (doubly-infinite matrix product representation of $\Theta(x)$)**:
as $K_1, K_2 \to \infty$ independently along `atTop ×ˢ atTop`, the doubly-infinite matrix product
\[
  \Bigl(\prod_{k=K_1-1}^{0} L'(x / q^{k+1})\Bigr)
  \begin{pmatrix} 1 & 0 \\ 0 & -q^S (\xi - x)^N (\xi - q/x)^N \end{pmatrix}
  \Bigl(\prod_{k=0}^{K_2-1} L(q^k x)\Bigr)
\]
converges entrywise to the rank-$1$ matrix
\[
  \frac{\Theta(x)}{(1 - \omega^{-1} q^S \xi^N)(1 - \omega q^S \xi^N)}
  \begin{pmatrix} 1 \\ -\omega^{-1} q^S \xi^N \end{pmatrix}
  \bigl(1, -\omega q^S \xi^N\bigr).
\] -/
theorem wronskianTheta_doubleInfinite_matrix {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht : IsTransferMatrix N S q ξ ω t) {x : ℂ} (hx : x ≠ 0) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        transferLPrimeProd t N S q ξ ω (x / q) p.1 *
          Matrix.diagonal ![1, -(q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N)] *
          transferLProd t N S q ξ ω x p.2)
      (atTop ×ˢ atTop)
      (nhds (Matrix.of fun i j : Fin 2 ↦
        (1 - ω⁻¹ * q ^ S * ξ ^ N)⁻¹ * (1 - ω * q ^ S * ξ ^ N)⁻¹ *
          wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x *
          (match i with | 0 => 1 | 1 => -(ω⁻¹ * q ^ S * ξ ^ N)) *
          (match j with | 0 => 1 | 1 => -(ω * q ^ S * ξ ^ N)))) := by
  have hxq : x / q ≠ 0 := div_ne_zero hx hq0
  have hL' := tendsto_transferLPrimeProd hq0 hq1 hω hγ₀' hres' ht hxq
  have hL := tendsto_transferLProd hq0 hq1 hγ₀ hres
    (isTransferMatrix_iff.mp ht).2.2.1 x
  have hq_mul : q * (x / q) = x := mul_div_cancel₀ x hq0
  rw [hq_mul] at hL'
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![1, -(q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N)]
  have hfst := hL'.comp (tendsto_fst (α := ℕ) (β := ℕ) (f := atTop) (g := atTop))
  have hsnd := hL.comp (tendsto_snd (α := ℕ) (β := ℕ) (f := atTop) (g := atTop))
  have hprod := (hfst.mul (tendsto_const_nhds (x := D))).mul hsnd
  convert hprod using 1
  · rfl
  refine congrArg (nhds (X := Matrix (Fin 2) (Fin 2) ℂ)) ?_
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, D, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ### Wronskians of $H^\#$ with $Q$ and $\theta$-ratio formula for $Q(x)$ (Eqs. 15a, 15b, 16) -/

private lemma wronskianHQ_step {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    (y : ℂ) :
    auxH t N S q ξ ω (y / q) * Q.eval y -
        ω * q ^ S * (ξ - y) ^ N * auxH t N S q ξ ω y * Q.eval (y / q) =
      (1 - ξ * y) ^ N *
        (auxH t N S q ξ ω y * Q.eval (q * y) -
          ω * q ^ S * (ξ - q * y) ^ N * auxH t N S q ξ ω (q * y) * Q.eval y) := by
  have hTH := baxterTH_auxH hq0 hq1 hres ht0 y
  have hTQ_y := (baxterTQEquation_iff.mp hTQ) y
  rw [eval_baxterGamma] at hTH
  calc auxH t N S q ξ ω (y / q) * Q.eval y -
          ω * q ^ S * (ξ - y) ^ N * auxH t N S q ξ ω y * Q.eval (y / q)
      = (t.eval y * auxH t N S q ξ ω y -
          ω * q ^ S * (1 - ξ * y) ^ N * (ξ - q * y) ^ N * auxH t N S q ξ ω (q * y)) * Q.eval y -
          ω * q ^ S * (ξ - y) ^ N * auxH t N S q ξ ω y * Q.eval (y / q) := by
            linear_combination -Q.eval y * hTH
    _ = auxH t N S q ξ ω y * (t.eval y * Q.eval y) -
          ω * q ^ S * (ξ - y) ^ N * auxH t N S q ξ ω y * Q.eval (y / q) -
          ω * q ^ S * (1 - ξ * y) ^ N * (ξ - q * y) ^ N * auxH t N S q ξ ω (q * y) * Q.eval y := by
            ring
    _ = auxH t N S q ξ ω y *
          ((1 - ξ * y) ^ N * Q.eval (q * y) + ω * q ^ S * (ξ - y) ^ N * Q.eval (y / q)) -
          ω * q ^ S * (ξ - y) ^ N * auxH t N S q ξ ω y * Q.eval (y / q) -
          ω * q ^ S * (1 - ξ * y) ^ N * (ξ - q * y) ^ N * auxH t N S q ξ ω (q * y) * Q.eval y := by
            rw [hTQ_y]
    _ = (1 - ξ * y) ^ N *
          (auxH t N S q ξ ω y * Q.eval (q * y) -
            ω * q ^ S * (ξ - q * y) ^ N * auxH t N S q ξ ω (q * y) * Q.eval y) := by
            ring

private lemma wronskianHQ_iter {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    (x : ℂ) (m : ℕ) :
    auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q) =
      (TauCeti.qPochhammer (ξ * x) q m) ^ N *
        (auxH t N S q ξ ω (q ^ m * x / q) * Q.eval (q ^ m * x) -
          ω * q ^ S * (ξ - q ^ m * x) ^ N *
            auxH t N S q ξ ω (q ^ m * x) * Q.eval (q ^ m * x / q)) := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hstep := wronskianHQ_step hq0 hq1 hres ht0 hTQ (q ^ m * x)
    have hq_mul : q * (q ^ m * x) = q ^ (m + 1) * x := by rw [pow_succ']; ring
    have hdiv_succ : q ^ (m + 1) * x / q = q ^ m * x := by
      rw [pow_succ']
      field_simp [hq0]
    have hpoch : TauCeti.qPochhammer (ξ * x) q (m + 1) =
        TauCeti.qPochhammer (ξ * x) q m * (1 - ξ * (q ^ m * x)) := by
      rw [TauCeti.qPochhammer_succ]
      ring
    rw [ih, hstep, hpoch, mul_pow, hdiv_succ,
      show auxH t N S q ξ ω (q * (q ^ m * x)) = auxH t N S q ξ ω (q ^ (m + 1) * x) by rw [hq_mul],
      show Q.eval (q * (q ^ m * x)) = Q.eval (q ^ (m + 1) * x) by rw [hq_mul],
      show (ξ - q * (q ^ m * x)) ^ N = (ξ - q ^ (m + 1) * x) ^ N by rw [hq_mul]]
    ring

/-- General form of Eq. (15a) (`\label{HQ}`) for any polynomial $Q$ solving Baxter's $TQ$-equation
without normalizing $Q(0) = 1$:
$H(x/q) Q(x) - \omega q^S (\xi - x)^N H(x) Q(x/q) =
  Q(0) (1 - \omega q^S \xi^N) (\xi x; q)_\infty^N$. -/
theorem wronskianHQ_eq_general {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) (x : ℂ) :
    auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q) =
      Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
  have hH_cont : Continuous (auxH t N S q ξ ω) := (differentiable_auxH t N S hq1 hres).continuous
  have hq_tend : Tendsto (fun m : ℕ ↦ q ^ m * x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const x
  have hq_div_tend : Tendsto (fun m : ℕ ↦ q ^ m * x / q) atTop (nhds 0) := by
    simpa using hq_tend.div_const q
  have hH1 : Tendsto (fun m : ℕ ↦ auxH t N S q ξ ω (q ^ m * x / q)) atTop (nhds 1) := by
    simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hq_div_tend
  have hH2 : Tendsto (fun m : ℕ ↦ auxH t N S q ξ ω (q ^ m * x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hq_tend
  have hQ1 : Tendsto (fun m : ℕ ↦ Q.eval (q ^ m * x)) atTop (nhds (Q.eval 0)) := by
    simpa only [Function.comp_def] using Q.continuous.continuousAt.tendsto.comp hq_tend
  have hQ2 : Tendsto (fun m : ℕ ↦ Q.eval (q ^ m * x / q)) atTop (nhds (Q.eval 0)) := by
    simpa only [Function.comp_def] using Q.continuous.continuousAt.tendsto.comp hq_div_tend
  have hfac : Tendsto (fun m : ℕ ↦ (ξ - q ^ m * x) ^ N) atTop (nhds (ξ ^ N)) := by
    simpa using ((tendsto_const_nhds (x := ξ)).sub hq_tend).pow N
  have hpoch : Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (ξ * x) q m) ^ N) atTop
      (nhds ((TauCeti.qPochhammerInf (ξ * x) q) ^ N)) :=
    (TauCeti.tendsto_qPochhammer hq1 (ξ * x)).pow N
  have hrhs_tend : Tendsto
      (fun m : ℕ ↦ (TauCeti.qPochhammer (ξ * x) q m) ^ N *
        (auxH t N S q ξ ω (q ^ m * x / q) * Q.eval (q ^ m * x) -
          ω * q ^ S * (ξ - q ^ m * x) ^ N *
            auxH t N S q ξ ω (q ^ m * x) * Q.eval (q ^ m * x / q)))
      atTop
      (nhds (Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N)) := by
    have hinner := (hH1.mul hQ1).sub
      ((((tendsto_const_nhds (x := ω * q ^ S)).mul hfac).mul hH2).mul hQ2)
    convert hpoch.mul hinner using 2
    ring
  have hconst : Tendsto
      (fun _ : ℕ ↦ auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q))
      atTop
      (nhds (auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q))) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique (hconst.congr fun m ↦ wronskianHQ_iter hq0 hq1 hres ht0 hTQ x m)
    hrhs_tend

/-- **Eq. (15a)** (`\label{HQ}`, first equation): whenever $Q(0) = 1$ and $t, Q$ solve Baxter's
$TQ$-equation (`BaxterTQEquation`),
\[
  H(x/q) Q(x) - \omega q^S (\xi - x)^N H(x) Q(x/q) = (1 - \omega q^S \xi^N) (\xi x; q)_\infty^N.
\] -/
theorem wronskianHQ_eq {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) (x : ℂ) :
    auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q) =
      (1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
  have hH_cont : Continuous (auxH t N S q ξ ω) := (differentiable_auxH t N S hq1 hres).continuous
  have hq_tend : Tendsto (fun m : ℕ ↦ q ^ m * x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const x
  have hq_div_tend : Tendsto (fun m : ℕ ↦ q ^ m * x / q) atTop (nhds 0) := by
    simpa using hq_tend.div_const q
  have hH1 : Tendsto (fun m : ℕ ↦ auxH t N S q ξ ω (q ^ m * x / q)) atTop (nhds 1) := by
    simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hq_div_tend
  have hH2 : Tendsto (fun m : ℕ ↦ auxH t N S q ξ ω (q ^ m * x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hq_tend
  have hQ1 : Tendsto (fun m : ℕ ↦ Q.eval (q ^ m * x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, hQ0] using Q.continuous.continuousAt.tendsto.comp hq_tend
  have hQ2 : Tendsto (fun m : ℕ ↦ Q.eval (q ^ m * x / q)) atTop (nhds 1) := by
    simpa only [Function.comp_def, hQ0] using Q.continuous.continuousAt.tendsto.comp hq_div_tend
  have hfac : Tendsto (fun m : ℕ ↦ (ξ - q ^ m * x) ^ N) atTop (nhds (ξ ^ N)) := by
    simpa using ((tendsto_const_nhds (x := ξ)).sub hq_tend).pow N
  have hpoch : Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (ξ * x) q m) ^ N) atTop
      (nhds ((TauCeti.qPochhammerInf (ξ * x) q) ^ N)) :=
    (TauCeti.tendsto_qPochhammer hq1 (ξ * x)).pow N
  have hrhs_tend : Tendsto
      (fun m : ℕ ↦ (TauCeti.qPochhammer (ξ * x) q m) ^ N *
        (auxH t N S q ξ ω (q ^ m * x / q) * Q.eval (q ^ m * x) -
          ω * q ^ S * (ξ - q ^ m * x) ^ N *
            auxH t N S q ξ ω (q ^ m * x) * Q.eval (q ^ m * x / q)))
      atTop (nhds ((1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N)) := by
    have hinner := (hH1.mul hQ1).sub
      ((((tendsto_const_nhds (x := ω * q ^ S)).mul hfac).mul hH2).mul hQ2)
    convert hpoch.mul hinner using 2
    ring
  have hconst : Tendsto
      (fun _ : ℕ ↦ auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q))
      atTop
      (nhds (auxH t N S q ξ ω (x / q) * Q.eval x -
        ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q))) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique (hconst.congr fun m ↦ wronskianHQ_iter hq0 hq1 hres ht0 hTQ x m)
    hrhs_tend

private lemma wronskianHPrimeQPrime_step {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {y : ℂ} (hy : y ≠ 0) :
    auxHPrime t N S q ξ ω y * dualPoly Q S (y / q) -
        ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y =
      (1 - q * ξ / y) ^ N *
        (auxHPrime t N S q ξ ω (y / q) * dualPoly Q S (y / q ^ 2) -
          ω⁻¹ * q ^ S * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q)) := by
  have hyq : y / q ≠ 0 := div_ne_zero hy hq0
  have hTH' := baxterTH_auxHPrime hq0 hq1 hω ht hres' hyq
  have hTQ' := dualBaxterTQEquation_of_baxterTQEquation hq0 hω hTQ hyq
  rw [eval_baxterGammaPrime] at hTH'
  have hmul_q : q * (y / q) = y := mul_div_cancel₀ y hq0
  have hdiv_q : (y / q) / q = y / q ^ 2 := by rw [div_div, sq]
  have hinv_yq : 1 - ξ * (y / q)⁻¹ = 1 - q * ξ / y := by
    field_simp [hq0, hy]
  have hinv_yq' : 1 - ξ / (y / q) = 1 - q * ξ / y := by
    field_simp [hq0, hy]
  have hinv_yq2 : ξ - q * (y / q)⁻¹ = ξ - q / (y / q) := by
    simp only [div_eq_mul_inv]
  have hinv_yq3 : ξ - 1 / (y / q) = ξ - q / y := by
    field_simp [hq0, hy]
  rw [hmul_q, hdiv_q, hinv_yq, hinv_yq2] at hTH'
  rw [hmul_q, hdiv_q, hinv_yq', hinv_yq3] at hTQ'
  calc auxHPrime t N S q ξ ω y * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y
      = (auxHPrime t N S q ξ ω y +
          ω⁻¹ * q ^ S * (1 - q * ξ / y) ^ N * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2)) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (1 - q * ξ / y) ^ N * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y := by
            ring
    _ = (dualTransfer t ω N (y / q) * auxHPrime t N S q ξ ω (y / q)) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (1 - q * ξ / y) ^ N * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y := by
            rw [← hTH']
    _ = auxHPrime t N S q ξ ω (y / q) * (dualTransfer t ω N (y / q) * dualPoly Q S (y / q)) -
          ω⁻¹ * q ^ S * (1 - q * ξ / y) ^ N * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y := by
            ring
    _ = auxHPrime t N S q ξ ω (y / q) *
          ((1 - q * ξ / y) ^ N * dualPoly Q S (y / q ^ 2) +
            ω⁻¹ * q ^ S * (ξ - q / y) ^ N * dualPoly Q S y) -
          ω⁻¹ * q ^ S * (1 - q * ξ / y) ^ N * (ξ - q / (y / q)) ^ N *
            auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q) -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω (y / q) * dualPoly Q S y := by
            rw [hTQ']
    _ = (1 - q * ξ / y) ^ N *
          (auxHPrime t N S q ξ ω (y / q) * dualPoly Q S (y / q ^ 2) -
            ω⁻¹ * q ^ S * (ξ - q / (y / q)) ^ N *
              auxHPrime t N S q ξ ω (y / q ^ 2) * dualPoly Q S (y / q)) := by
            ring

private lemma wronskianHPrimeQPrime_iter {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) (m : ℕ) :
    auxHPrime t N S q ξ ω x * dualPoly Q S (x / q) -
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * dualPoly Q S x =
      (TauCeti.qPochhammer (q * ξ / x) q m) ^ N *
        (auxHPrime t N S q ξ ω (x / q ^ m) * dualPoly Q S (x / q ^ m / q) -
          ω⁻¹ * q ^ S * (ξ - q / (x / q ^ m)) ^ N *
            auxHPrime t N S q ξ ω (x / q ^ m / q) * dualPoly Q S (x / q ^ m)) := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hxm : x / q ^ m ≠ 0 := div_ne_zero hx (pow_ne_zero m hq0)
    have hstep := wronskianHPrimeQPrime_step hq0 hq1 hω ht hres' hTQ hxm
    have hdiv1 : (x / q ^ m) / q = x / q ^ (m + 1) := by
      rw [div_div, ← pow_succ]
    have hdiv2 : (x / q ^ m) / q ^ 2 = x / q ^ (m + 1) / q := by
      rw [div_div, div_div, sq, ← mul_assoc, ← pow_succ]
    have hpoch : TauCeti.qPochhammer (q * ξ / x) q (m + 1) =
        TauCeti.qPochhammer (q * ξ / x) q m * (1 - q * ξ / (x / q ^ m)) := by
      rw [TauCeti.qPochhammer_succ]
      congr 1
      field_simp [hq0, hx]
    rw [ih, hstep, hdiv1, hdiv2, hpoch, mul_pow]
    ring

private lemma tendsto_div_pow_cobounded {q x : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    Tendsto (fun m : ℕ ↦ x / q ^ m) atTop (Bornology.cobounded ℂ) := by
  have hpow : Tendsto (fun m : ℕ ↦ q ^ m * x⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const x⁻¹
  have hne : ∀ m : ℕ, q ^ m * x⁻¹ ≠ 0 := fun m ↦
    mul_ne_zero (pow_ne_zero m hq0) (inv_ne_zero hx)
  have hnhdsNE : Tendsto (fun m : ℕ ↦ q ^ m * x⁻¹) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow (Eventually.of_forall hne)
  have hinv := Filter.tendsto_inv₀_nhdsNE_zero.comp hnhdsNE
  refine hinv.congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
  field_simp [hqm, hx]

/-- **Eq. (15b)** (`\label{HQ}`, second equation): whenever $\deg Q \le S$, $q \ne 0$,
$\lVert q \rVert < 1$, $\omega \ne 0$, and $t, Q$ solve Baxter's $TQ$-equation, for every
$x \ne 0$,
\[
  H'(x) Q'(x/q) - \omega^{-1} q^S (\xi - q/x)^N H'(x/q) Q'(x) =
    \kappa (1 - \omega^{-1} q^S \xi^N) (q \xi / x; q)_\infty^N,
\]
where $Q'(x) = Q(x) / x^S$ (`dualPoly Q S x`) and $\kappa = Q.\mathrm{coeff}\; S = Q'(\infty)$. -/
theorem wronskianHPrimeQPrime_eq {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) (hQdeg : Q.natDegree ≤ S)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) :
    auxHPrime t N S q ξ ω x * dualPoly Q S (x / q) -
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * dualPoly Q S x =
      Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
  have hcob1 := tendsto_div_pow_cobounded hq0 hq1 hx
  have hcob2 : Tendsto (fun m : ℕ ↦ x / q ^ m / q) atTop (Bornology.cobounded ℂ) := by
    have hxq : x / q ≠ 0 := div_ne_zero hx hq0
    exact (tendsto_div_pow_cobounded hq0 hq1 hxq).congr fun m ↦ by ring
  have hH'1 : Tendsto (fun m : ℕ ↦ auxHPrime t N S q ξ ω (x / q ^ m)) atTop (nhds 1) :=
    (tendsto_auxHPrime_cobounded t N S hq1 hres').comp hcob1
  have hH'2 : Tendsto (fun m : ℕ ↦ auxHPrime t N S q ξ ω (x / q ^ m / q)) atTop (nhds 1) :=
    (tendsto_auxHPrime_cobounded t N S hq1 hres').comp hcob2
  have hQ'1 : Tendsto (fun m : ℕ ↦ dualPoly Q S (x / q ^ m)) atTop (nhds (Q.coeff S)) :=
    (tendsto_dualPoly_cobounded hQdeg).comp hcob1
  have hQ'2 : Tendsto (fun m : ℕ ↦ dualPoly Q S (x / q ^ m / q)) atTop (nhds (Q.coeff S)) :=
    (tendsto_dualPoly_cobounded hQdeg).comp hcob2
  have hq_tend : Tendsto (fun m : ℕ ↦ q ^ (m + 1) / x) atTop (nhds 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1)).div_const x
  have hfac : Tendsto (fun m : ℕ ↦ (ξ - q / (x / q ^ m)) ^ N) atTop (nhds (ξ ^ N)) := by
    have heq : (fun m : ℕ ↦ (ξ - q / (x / q ^ m)) ^ N) =
        fun m : ℕ ↦ (ξ - q ^ (m + 1) / x) ^ N := by
      funext m
      congr 1
      have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
      rw [pow_succ']
      field_simp [hq0, hx, hqm]
    rw [heq]
    simpa using ((tendsto_const_nhds (x := ξ)).sub hq_tend).pow N
  have hpoch : Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (q * ξ / x) q m) ^ N) atTop
      (nhds ((TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)) :=
    (TauCeti.tendsto_qPochhammer hq1 (q * ξ / x)).pow N
  have hrhs_tend : Tendsto
      (fun m : ℕ ↦ (TauCeti.qPochhammer (q * ξ / x) q m) ^ N *
        (auxHPrime t N S q ξ ω (x / q ^ m) * dualPoly Q S (x / q ^ m / q) -
          ω⁻¹ * q ^ S * (ξ - q / (x / q ^ m)) ^ N *
            auxHPrime t N S q ξ ω (x / q ^ m / q) * dualPoly Q S (x / q ^ m)))
      atTop (nhds (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
        (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)) := by
    have hinner := (hH'1.mul hQ'2).sub
      ((((tendsto_const_nhds (x := ω⁻¹ * q ^ S)).mul hfac).mul hH'2).mul hQ'1)
    convert hpoch.mul hinner using 2
    ring
  have hconst : Tendsto
      (fun _ : ℕ ↦ auxHPrime t N S q ξ ω x * dualPoly Q S (x / q) -
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * dualPoly Q S x)
      atTop
      (nhds (auxHPrime t N S q ξ ω x * dualPoly Q S (x / q) -
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * dualPoly Q S x)) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique
    (hconst.congr fun m ↦ wronskianHPrimeQPrime_iter hq0 hq1 hω ht hres' hTQ hx m) hrhs_tend

/-- General polynomial-Wronskian identity for any solution $Q$ of degree $\le S$ to Baxter's
$TQ$-equation without normalizing $Q(0) = 1$. -/
theorem q_mul_wronskianTheta_eq_general {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hQdeg : Q.natDegree ≤ S)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) :
    Q.eval x * wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
      Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
          (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
        Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
  have heq1 := wronskianHQ_eq_general hq0 hq1 hres (isTransferMatrix_iff.mp ht).2.2.1 hTQ x
  have heq2 := wronskianHPrimeQPrime_eq hq0 hq1 hω ht hres' hQdeg hTQ hx
  rw [dualPoly_apply, dualPoly_apply] at heq2
  have hxS : x ^ S ≠ 0 := pow_ne_zero S hx
  have hqS : q ^ S ≠ 0 := pow_ne_zero S hq0
  have heq2_mul : q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
      ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x =
      Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
        (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
    have hmul := congrArg (fun z : ℂ ↦ x ^ S * z) heq2
    rw [div_pow] at hmul
    have h1 : x ^ S * (auxHPrime t N S q ξ ω x * (Q.eval (x / q) / (x ^ S / q ^ S))) =
        q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) := by
      field_simp [hxS, hqS]
    have h2 : x ^ S * (ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
        (Q.eval x / x ^ S)) =
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x := by
      field_simp [hxS]
    calc q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x
        = x ^ S * (auxHPrime t N S q ξ ω x * (Q.eval (x / q) / (x ^ S / q ^ S)) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              (Q.eval x / x ^ S)) := by rw [← h1, ← h2]; ring
      _ = x ^ S * (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) := hmul
      _ = Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by ring
  have hpoch_shift : (ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N =
      (-x) ^ N * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ / x)
    have harg : ξ / x * q = q * ξ / x := by ring
    rw [harg] at hshift
    have hlin : (ξ - x) ^ N = (-x) ^ N * (1 - ξ / x) ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp [hx]
      ring
    calc (ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N
        = (-x) ^ N * ((1 - ξ / x) * TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
            rw [hlin, mul_pow]; ring
      _ = (-x) ^ N * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by rw [← hshift]
  dsimp only [wronskianTheta]
  have hcomb : auxHPrime t N S q ξ ω x *
        (auxH t N S q ξ ω (x / q) * Q.eval x -
          ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q)) +
      ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
        (q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
          ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x) =
      Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
        q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
          auxH t N S q ξ ω x) := by
    have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
    calc auxHPrime t N S q ξ ω x *
            (auxH t N S q ξ ω (x / q) * Q.eval x -
              ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q)) +
          ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
            (q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
              ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x)
        = Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
            (ω * ω⁻¹) * q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N *
              auxHPrime t N S q ξ ω (x / q) * auxH t N S q ξ ω x) := by ring
      _ = Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
            q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              auxH t N S q ξ ω x) := by rw [hω_inv, one_mul]
  rw [← hcomb, heq1, heq2_mul]
  calc auxHPrime t N S q ξ ω x *
          (Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) +
        ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
          (Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)
      = Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
            (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          Q.coeff S * ω * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * auxH t N S q ξ ω x *
            ((ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) := by ring
    _ = Q.eval 0 * (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
            (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
          rw [hpoch_shift]; ring

private lemma q_mul_wronskianTheta_eq {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) :
    Q.eval x * wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
      (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
          (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
        Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
  have heq1 := wronskianHQ_eq hq0 hq1 hres (isTransferMatrix_iff.mp ht).2.2.1 hQ0 hTQ x
  have heq2 := wronskianHPrimeQPrime_eq hq0 hq1 hω ht hres' hQdeg hTQ hx
  rw [dualPoly_apply, dualPoly_apply] at heq2
  have hxS : x ^ S ≠ 0 := pow_ne_zero S hx
  have hqS : q ^ S ≠ 0 := pow_ne_zero S hq0
  have heq2_mul : q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
      ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x =
      Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
        (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
    have hmul := congrArg (fun z : ℂ ↦ x ^ S * z) heq2
    rw [div_pow] at hmul
    have h1 : x ^ S * (auxHPrime t N S q ξ ω x * (Q.eval (x / q) / (x ^ S / q ^ S))) =
        q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) := by
      field_simp [hxS, hqS]
    have h2 : x ^ S * (ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
        (Q.eval x / x ^ S)) =
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x := by
      field_simp [hxS]
    calc q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x
        = x ^ S * (auxHPrime t N S q ξ ω x * (Q.eval (x / q) / (x ^ S / q ^ S)) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              (Q.eval x / x ^ S)) := by rw [← h1, ← h2]; ring
      _ = x ^ S * (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) := hmul
      _ = Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by ring
  have hpoch_shift : (ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N =
      (-x) ^ N * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ / x)
    have harg : ξ / x * q = q * ξ / x := by ring
    rw [harg] at hshift
    have hlin : (ξ - x) ^ N = (-x) ^ N * (1 - ξ / x) ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp [hx]
      ring
    calc (ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N
        = (-x) ^ N * ((1 - ξ / x) * TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
            rw [hlin, mul_pow]; ring
      _ = (-x) ^ N * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by rw [← hshift]
  dsimp only [wronskianTheta]
  have hcomb : auxHPrime t N S q ξ ω x *
        (auxH t N S q ξ ω (x / q) * Q.eval x -
          ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q)) +
      ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
        (q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
          ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x) =
      Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
        q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
          auxH t N S q ξ ω x) := by
    have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
    calc auxHPrime t N S q ξ ω x *
            (auxH t N S q ξ ω (x / q) * Q.eval x -
              ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q)) +
          ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
            (q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
              ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x)
        = Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
            (ω * ω⁻¹) * q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N *
              auxHPrime t N S q ξ ω (x / q) * auxH t N S q ξ ω x) := by ring
      _ = Q.eval x * (auxHPrime t N S q ξ ω x * auxH t N S q ξ ω (x / q) -
            q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              auxH t N S q ξ ω x) := by rw [hω_inv, one_mul]
  rw [← hcomb, heq1, heq2_mul]
  calc auxHPrime t N S q ξ ω x *
          ((1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) +
        ω * (ξ - x) ^ N * auxH t N S q ξ ω x *
          (Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)
      = (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
            (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          Q.coeff S * ω * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * auxH t N S q ξ ω x *
            ((ξ - x) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) := by ring
    _ = (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
            (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
          rw [hpoch_shift]; ring

/-- **Eq. (16)** (`\label{Q2}`): representation of $Q(x)$ as a ratio of $\theta$-functions,
\[
  Q(x) = (1 - \omega q^S \xi^N) \frac{H'(x) (\xi x; q)_\infty^N}{\Theta(x)} +
    \kappa x^S (1 - \omega^{-1} q^S \xi^N) \frac{H(x) (\xi/x; q)_\infty^N}{\Theta(q x)},
\]
where $\kappa = Q.\mathrm{coeff}\; S$. -/
theorem q_eq_theta_ratio {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0)
    (hΘx : wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0)
    (hΘqx : wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x) ≠ 0) :
    Q.eval x =
      (1 - ω * q ^ S * ξ ^ N) *
          (auxHPrime t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N /
            wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x) +
        Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          (auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N /
            wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) := by
  have hmul := q_mul_wronskianTheta_eq hq0 hq1 hω ht hres hres' hQdeg hQ0 hTQ hx
  have hshift := wronskianTheta_qShift hq0 hq1 hω ht hres hres' hx
  rw [hshift] at hmul
  have hnx : (-x) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hx)
  apply mul_right_cancel₀ hΘx
  rw [hshift]
  have h1 : (1 - ω * q ^ S * ξ ^ N) *
      (auxHPrime t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N /
        (ω * (-x) ^ N *
          wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x))) *
      (ω * (-x) ^ N *
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) =
      (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω x *
        (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
    rw [mul_div_assoc', div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hω hnx) hΘqx)]
    ring
  have h2 : Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
      (auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N /
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) *
      (ω * (-x) ^ N *
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) =
      Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
        auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
    calc Q.coeff S * x ^ S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          (auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N /
            wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) *
          (ω * (-x) ^ N *
            wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x))
        = Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            ((auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N /
              wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) *
            wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (q * x)) := by ring
      _ = Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            (auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) := by
          rw [div_mul_cancel₀ _ hΘqx]
      _ = Q.coeff S * ω * x ^ S * (-x) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
            auxH t N S q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by ring
  rw [add_mul, h1, h2]
  exact hmul

/-! ### Alternative spectral equations on $\{z_k\}$ and spectral equivalence (Eq. 17) -/

/-- **Eq. (17)** (`\label{BAE2}`): the alternative spectral equations on the roots $\{z_k\}$ of
$\Theta(x)$,
\[
  H'(z_k) (\xi z_k; q)_\infty^N + \kappa' z_k^S (-z_k)^N H(z_k) (\xi / z_k; q)_\infty^N = 0
  \qquad (k = 0, \dots, N - 1).
\] -/
def SpectralBAE2 (H H' : ℂ → ℂ) (q ξ κ' : ℂ) (N S : ℕ) (z : Fin N → ℂ) : Prop :=
  ∀ k : Fin N,
    H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
      κ' * (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N = 0

/-- Definitional characterization of `SpectralBAE2`. -/
theorem spectralBAE2_def (H H' : ℂ → ℂ) (q ξ κ' : ℂ) (N S : ℕ) (z : Fin N → ℂ) :
    SpectralBAE2 H H' q ξ κ' N S z ↔
      ∀ k : Fin N,
        H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
          κ' * (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N = 0 :=
  Iff.rfl

/-- Simp characterization of `SpectralBAE2`. -/
@[simp, grind =]
theorem spectralBAE2_iff {H H' : ℂ → ℂ} {q ξ κ' : ℂ} {N S : ℕ} {z : Fin N → ℂ} :
    SpectralBAE2 H H' q ξ κ' N S z ↔
      ∀ k : Fin N,
        H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
          κ' * (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N = 0 :=
  Iff.rfl

/-- **Direct spectral implication (Eq. 1 $\implies$ Eq. 17)**: if $t, Q$ solve Baxter's
$TQ$-equation (`BaxterTQEquation`) with $\deg Q \le S$, $Q(0) = 1$, and
$1 - \omega q^S \xi^N \ne 0$, then at every zero $z_k \ne 0$ of $\Theta(x)$, the alternative
spectral equation `SpectralBAE2` holds with
$\kappa' = \kappa \omega (1 - \omega^{-1} q^S \xi^N) / (1 - \omega q^S \xi^N)$. -/
theorem baxterTQEquation_implies_spectralBAE2 {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hden : 1 - ω * q ^ S * ξ ^ N ≠ 0) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0) :
    SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ
      (Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) / (1 - ω * q ^ S * ξ ^ N)) N S z := by
  intro k
  have hmul := q_mul_wronskianTheta_eq hq0 hq1 hω ht hres hres' hQdeg hQ0 hTQ (hz_ne k)
  rw [hz_root k, mul_zero] at hmul
  apply mul_left_cancel₀ hden
  have hrhs : (1 - ω * q ^ S * ξ ^ N) *
      (auxHPrime t N S q ξ ω (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
        Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) / (1 - ω * q ^ S * ξ ^ N) *
          (z k) ^ S * (-z k) ^ N * auxH t N S q ξ ω (z k) *
          (TauCeti.qPochhammerInf (ξ / z k) q) ^ N) =
      (1 - ω * q ^ S * ξ ^ N) * auxHPrime t N S q ξ ω (z k) *
          (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
        Q.coeff S * ω * (z k) ^ S * (-z k) ^ N * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          auxH t N S q ξ ω (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N := by
    field_simp [hden]
  rw [mul_zero, hrhs]
  exact hmul.symm

/-- Any polynomial solution $Q$ of Baxter's $TQ$-equation (`BaxterTQEquation`) satisfies the
Bethe-Ansatz equations (`BetheAnsatzEquations`). -/
theorem betheAnsatzEquations_of_baxterTQEquation {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hTQ : BaxterTQEquation t Q q ξ ω N S) :
    BetheAnsatzEquations Q q ξ ω N S := by
  rw [betheAnsatzEquations_iff]
  intro x hx
  have h := (baxterTQEquation_iff.mp hTQ) x
  rw [hx, mul_zero] at h
  exact h.symm

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (a : ℂ) (ha : a ≠ 0)
    (f : ι → ℤ) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

private lemma zpow_eq_zero_of_norm_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℤ} (hm : q ^ m = 1) :
    m = 0 := by
  have hnorm : ‖q‖ ^ m = 1 := by
    rw [← norm_zpow, hm, norm_one]
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hn_pos : 0 < n := by omega
    have hm_eq : m = -(n : ℤ) := by omega
    rw [hm_eq, zpow_neg, zpow_natCast, inv_eq_one] at hnorm
    have hlt : ‖q‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hn_pos.ne'
    linarith
  · rfl
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
    have hn_pos : 0 < n := by omega
    rw [hn, zpow_natCast] at hnorm
    have hlt : ‖q‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hn_pos.ne'
    linarith

/-- Uniqueness of the $\theta$-product factorization Eq. (14) for a prescribed $N$-tuple of
nonzero roots $z_0, \dots, z_{N-1}$ with pairwise disjoint $q$-orbits and
$\prod_{k=0}^{N-1} z_k = \omega^{-1}$. -/
theorem wronskianTheta_theta_factorization_of_roots {t : Polynomial ℂ} {N S : ℕ}
    (hN : 1 ≤ N) {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x₀ ≠ 0)
    {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hz_prod : (∏ k : Fin N, z k) = ω⁻¹)
    (hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0) :
    ∃ Θ₀ : ℂ, Θ₀ ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
          Θ₀ * ∏ k : Fin N, TauCeti.qTheta q (x / z k) := by
  obtain ⟨Θ_raw, w, hΘ_raw_ne, hw_ne, hw_prod, hΘ_w⟩ :=
    wronskianTheta_theta_factorization hN hq0 hq1 hω ht hres hres' hne
  have hex : ∀ k : Fin N, ∃ i : Fin N, ∃ m : ℤ, z k = q ^ m * w i := by
    intro k
    have hzk := hΘ_w (z k) (hz_ne k)
    rw [hz_root k] at hzk
    have hprod0 : (∏ i : Fin N, TauCeti.qTheta q (z k / w i)) = 0 :=
      (mul_eq_zero.mp hzk.symm).resolve_left hΘ_raw_ne
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
    obtain ⟨m, hm⟩ :=
      (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero (hz_ne k) (hw_ne i))).mp hi
    exact ⟨i, m, (div_eq_iff (hw_ne i)).mp hm⟩
  let σ : Fin N → Fin N := fun k ↦ Classical.choose (hex k)
  let m : Fin N → ℤ := fun k ↦ Classical.choose (Classical.choose_spec (hex k))
  have hzw : ∀ k : Fin N, z k = q ^ (m k) * w (σ k) :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hex k))
  have hσ_inj : Function.Injective σ := by
    intro j k hjk_eq
    by_contra hjk
    have hzj := hzw j
    have hzk := hzw k
    rw [hjk_eq] at hzj
    have hrel : z j = q ^ (m j - m k) * z k := by
      rw [zpow_sub₀ hq0, hzj, hzk]
      have hqmk : q ^ (m k) ≠ 0 := zpow_ne_zero (m k) hq0
      field_simp [hqmk]
    exact hz_disj j k hjk (m j - m k) hrel
  let e : Fin N ≃ Fin N :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have he_apply : ∀ k : Fin N, e k = σ k := fun _ ↦ rfl
  have hprod_eq : ω⁻¹ = q ^ (∑ k : Fin N, m k) * ω⁻¹ := by
    calc ω⁻¹ = ∏ k : Fin N, z k := hz_prod.symm
      _ = ∏ k : Fin N, (q ^ (m k) * w (e k)) :=
          Finset.prod_congr rfl fun k _ ↦ hzw k
      _ = (∏ k : Fin N, q ^ (m k)) * (∏ k : Fin N, w (e k)) :=
          Finset.prod_mul_distrib
      _ = q ^ (∑ k : Fin N, m k) * (∏ i : Fin N, w i) := by
          rw [prod_zpow_eq_zpow_sum Finset.univ q hq0 m,
            Fintype.prod_equiv e (fun k ↦ w (e k)) w (fun _ ↦ rfl)]
      _ = q ^ (∑ k : Fin N, m k) * ω⁻¹ := by rw [hw_prod]
  have hq_sum_one : q ^ (∑ k : Fin N, m k) = 1 :=
    mul_right_cancel₀ (inv_ne_zero hω) (by simpa using hprod_eq.symm)
  have hm_sum : (∑ k : Fin N, m k) = 0 :=
    zpow_eq_zero_of_norm_lt_one hq1 hq_sum_one
  let c : Fin N → ℂ := fun k ↦
    (-1 : ℂ) ^ (m k) * q ^ (-(m k * (m k - 1) / 2)) * (z k) ^ (m k)
  let Θ₀ : ℂ := Θ_raw * ∏ k : Fin N, c k
  have hc_ne : ∀ k : Fin N, c k ≠ 0 := fun k ↦
    mul_ne_zero
      (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0))
      (zpow_ne_zero _ (hz_ne k))
  have hΘ₀_ne : Θ₀ ≠ 0 :=
    mul_ne_zero hΘ_raw_ne (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc_ne k)
  refine ⟨Θ₀, hΘ₀_ne, fun x hx ↦ ?_⟩
  rw [hΘ_w x hx,
    ← Fintype.prod_equiv e (fun k ↦ TauCeti.qTheta q (x / w (e k)))
      (fun i ↦ TauCeti.qTheta q (x / w i)) (fun _ ↦ rfl)]
  have hterm : ∀ k : Fin N,
      TauCeti.qTheta q (x / w (e k)) =
        c k * x ^ (-m k) * TauCeti.qTheta q (x / z k) := by
    intro k
    have hdiv_eq : x / w (e k) = q ^ (m k) * (x / z k) := by
      have hzk := hzw k
      rw [← he_apply k] at hzk
      have hwe : w (e k) ≠ 0 := hw_ne (e k)
      have hqmk : q ^ (m k) ≠ 0 := zpow_ne_zero (m k) hq0
      rw [hzk]
      field_simp [hwe, hqmk]
    rw [hdiv_eq, TauCeti.qTheta_zpow_mul hq1 hq0 (div_ne_zero hx (hz_ne k)) (m k),
      div_zpow, zpow_neg (z k) (m k), div_inv_eq_mul]
    dsimp only [c]
    ring
  have hprod_term : (∏ k : Fin N, TauCeti.qTheta q (x / w (e k))) =
      (∏ k : Fin N, c k) * (∏ k : Fin N, x ^ (-m k)) *
        (∏ k : Fin N, TauCeti.qTheta q (x / z k)) := by
    calc (∏ k : Fin N, TauCeti.qTheta q (x / w (e k)))
        = ∏ k : Fin N, (c k * x ^ (-m k) * TauCeti.qTheta q (x / z k)) :=
          Finset.prod_congr rfl fun k _ ↦ hterm k
      _ = (∏ k : Fin N, c k * x ^ (-m k)) *
            (∏ k : Fin N, TauCeti.qTheta q (x / z k)) :=
          Finset.prod_mul_distrib
      _ = (∏ k : Fin N, c k) * (∏ k : Fin N, x ^ (-m k)) *
            (∏ k : Fin N, TauCeti.qTheta q (x / z k)) := by
          rw [Finset.prod_mul_distrib]
  have hx_sum : (∏ k : Fin N, x ^ (-m k)) = 1 := by
    rw [prod_zpow_eq_zpow_sum Finset.univ x hx (fun k ↦ -m k),
      Finset.sum_neg_distrib, hm_sum, neg_zero, zpow_zero]
  rw [hprod_term, hx_sum, mul_one]
  dsimp only [Θ₀]
  ring

/-- **Existence form of direct spectral implication (Eq. 1 $\implies$ Eqs. 14, 17)**: given
$t, Q$ solving Baxter's $TQ$-equation (`BaxterTQEquation`) with `IsTransferMatrix N S q ξ ω t`,
$\deg Q \le S$, $Q(0) = 1$, $1 - \omega q^S \xi^N \ne 0$, and $\Theta \not\equiv 0$, there exist
$\Theta_0 \ne 0$ and $z_0, \dots, z_{N-1} \in \mathbb{C} \setminus \{0\}$ with
$\prod_{k=0}^{N-1} z_k = \omega^{-1}$ factoring $\Theta(x)$ and solving `SpectralBAE2` with
$\kappa' = \kappa \omega (1 - \omega^{-1} q^S \xi^N) / (1 - \omega q^S \xi^N)$. -/
theorem exists_roots_spectralBAE2_of_baxterTQEquation {t Q : Polynomial ℂ} {q ξ ω : ℂ}
    {N S : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hden : 1 - ω * q ^ S * ξ ^ N ≠ 0) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S)
    (hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x₀ ≠ 0) :
    ∃ (Θ₀ : ℂ) (z : Fin N → ℂ),
      Θ₀ ≠ 0 ∧ (∀ k : Fin N, z k ≠ 0) ∧ (∏ k : Fin N, z k) = ω⁻¹ ∧
        (∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
            Θ₀ * ∏ k : Fin N, TauCeti.qTheta q (x / z k)) ∧
        SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ
          (Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) / (1 - ω * q ^ S * ξ ^ N)) N S z := by
  obtain ⟨Θ₀, z, hΘ₀, hz_ne, hz_prod, hΘ⟩ :=
    wronskianTheta_theta_factorization (isTransferMatrix_iff.mp ht).1
      hq0 hq1 hω ht hres hres' hne
  have hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0 := by
    intro k
    rw [hΘ (z k) (hz_ne k)]
    have hprod0 : (∏ i : Fin N, TauCeti.qTheta q (z k / z i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [div_self (hz_ne k), TauCeti.qTheta_one])
    rw [hprod0, mul_zero]
  exact ⟨Θ₀, z, hΘ₀, hz_ne, hz_prod, hΘ,
    baxterTQEquation_implies_spectralBAE2 hq0 hq1 hω ht hres hres' hden hQdeg hQ0 hTQ hz_ne hz_root⟩

/-- Elimination of the auxiliary parameter $\kappa'$ from `SpectralBAE2` (`main.tex` line 202):
for $N \ge 1$, when $H(z_k) (\xi / z_k; q)_\infty^N \ne 0$ for all $k$, existence of $\kappa'$
solving the $N$ equations `SpectralBAE2` is equivalent to the $N - 1$ equations equating the ratios
$-H'(z_k)(\xi z_k; q)_\infty^N / (z_k^S (-z_k)^N H(z_k)(\xi/z_k; q)_\infty^N)$ for all
$k \in \mathrm{Fin}\; N$ to the $k = 0$ ratio. -/
theorem spectralBAE2_iff_eliminated_kappaPrime {H H' : ℂ → ℂ} {q ξ : ℂ} {N S : ℕ}
    (hN : 1 ≤ N) {z : Fin N → ℂ}
    (hden : ∀ k : Fin N,
      (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N ≠ 0) :
    (∃ κ' : ℂ, SpectralBAE2 H H' q ξ κ' N S z) ↔
      ∀ k : Fin N,
        -(H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N) /
            ((z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N) =
          -(H' (z ⟨0, hN⟩) * (TauCeti.qPochhammerInf (ξ * z ⟨0, hN⟩) q) ^ N) /
            ((z ⟨0, hN⟩) ^ S * (-z ⟨0, hN⟩) ^ N * H (z ⟨0, hN⟩) *
              (TauCeti.qPochhammerInf (ξ / z ⟨0, hN⟩) q) ^ N) := by
  let k₀ : Fin N := ⟨0, hN⟩
  let num : Fin N → ℂ := fun k ↦ H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N
  let den : Fin N → ℂ := fun k ↦
    (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N
  have hspec : ∀ κ' : ℂ, SpectralBAE2 H H' q ξ κ' N S z ↔
      ∀ k : Fin N, κ' = -num k / den k := by
    intro κ'
    refine forall_congr' fun k ↦ ?_
    have hdk : den k ≠ 0 := hden k
    have heq : H' (z k) * (TauCeti.qPochhammerInf (ξ * z k) q) ^ N +
        κ' * (z k) ^ S * (-z k) ^ N * H (z k) * (TauCeti.qPochhammerInf (ξ / z k) q) ^ N =
        num k + κ' * den k := by
      dsimp only [num, den]
      ring
    rw [heq, eq_div_iff hdk, add_comm, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨κ', hκ'⟩ k
    have hk' := (hspec κ').mp hκ'
    exact (hk' k).symm.trans (hk' k₀)
  · intro h_eq
    refine ⟨-num k₀ / den k₀, (hspec (-num k₀ / den k₀)).mpr fun k ↦ (h_eq k).symm⟩

end Papers.arxiv_2303_17729
