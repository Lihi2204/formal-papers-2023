module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.EntropyResidual
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Duality, Gibbs and KL Kernels, and Sinkhorn Correspondence

Unnormalized dual objective, Gibbs and Kullback–Leibler proximal kernels, multiplicative diagonal
primal-dual scaling, weak and strong duality for entropy-regularized sparse optimal transport
subproblems, Sinkhorn iteration correspondence, and weak duality with multiplicative primal-dual
optimality for KL-regularized subproblems.

## Main declarations

* `dualObj`, `gibbsKernel`, `klKernel`, `primalScaling`: dual objective, Gibbs and KL kernels, and
  multiplicative primal-dual scaling.
* `neg_dualObj_le_primal`, `primalScaling_mem_and_isMinOn_of_isMinOn`,
  `primalScaling_eq_sparseEntropicOpt_of_isMinOn`, `sInf_primal_eq_neg_sInf_dualObj`,
  `sinkhorn_eq_tauceti`: weak duality, multiplicative primal-dual optimality, strong duality, and
  Sinkhorn iteration correspondence.
* `neg_dualObj_sub_le_klPrimal`, `klPrimal_add_dualObj_eq_zero_iff`,
  `klScaling_mem_and_isMinOn_of_isMinOn`: KL-subproblem weak duality and multiplicative primal-dual
  optimality.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 3.1: `dualObj`, `gibbsKernel`,
  `neg_dualObj_le_primal`, `sInf_primal_eq_neg_sInf_dualObj`, `sinkhorn_eq_tauceti`.
* Section 3.2:
  `primalScaling`, `primalScaling_mem_and_isMinOn_of_isMinOn`,
  `primalScaling_eq_sparseEntropicOpt_of_isMinOn`.
* Section 3.3–3.4: `klKernel`,
  `neg_dualObj_sub_le_klPrimal`, `klPrimal_add_dualObj_eq_zero_iff`,
  `klScaling_mem_and_isMinOn_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2306_16763

section DualityAndKernels

variable {m n : ℕ}

/-- Unnormalized dual objective `q(u, v; λ, Ψ)` for entropy- and KL-regularized subproblems:
`λ * ∑ j, ∑ k, exp (u j / λ) * Ψ j k * exp (v k / λ) - ∑ j, u j * a j - ∑ k, v k * b k`. -/
noncomputable def dualObj (a : Fin m → ℝ) (b : Fin n → ℝ) (lam : ℝ)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  lam * (∑ j, ∑ k, Real.exp (u j / lam) * Ψ j k * Real.exp (v k / lam)) -
    (∑ j, u j * a j) - (∑ k, v k * b k)

theorem dualObj_def (a : Fin m → ℝ) (b : Fin n → ℝ) (lam : ℝ)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    dualObj a b lam Ψ u v =
      lam * (∑ j, ∑ k, Real.exp (u j / lam) * Ψ j k * Real.exp (v k / lam)) -
        (∑ j, u j * a j) - (∑ k, v k * b k) := rfl

/-- Gibbs kernel `Ψ = exp (-C / λ)`. -/
noncomputable def gibbsKernel (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦ Real.exp (-C j k / lam)

theorem gibbsKernel_def (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    gibbsKernel C lam = Matrix.of fun j k ↦ Real.exp (-C j k / lam) := rfl

@[simp, grind =]
theorem gibbsKernel_apply (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (j : Fin m) (k : Fin n) :
    gibbsKernel C lam j k = Real.exp (-C j k / lam) := rfl

/-- Entrywise positivity of `gibbsKernel`. -/
theorem gibbsKernel_pos (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (j : Fin m) (k : Fin n) :
    0 < gibbsKernel C lam j k := Real.exp_pos _

/-- Full-support `gibbsKernel` agrees with `Matrix.sparseGibbsKernel Finset.univ`. -/
theorem gibbsKernel_eq_sparseGibbsKernel (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    gibbsKernel C lam = Matrix.sparseGibbsKernel Finset.univ lam C := by
  ext j k; simp [gibbsKernel_apply]

/-- KL-proximal kernel `Φ = exp (-C / μ) ⊙ X`. -/
noncomputable def klKernel (C X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦ Real.exp (-C j k / μ) * X j k

theorem klKernel_def (C X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    klKernel C X μ = Matrix.of fun j k ↦ Real.exp (-C j k / μ) * X j k := rfl

@[simp, grind =]
theorem klKernel_apply (C X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (j : Fin m) (k : Fin n) :
    klKernel C X μ j k = Real.exp (-C j k / μ) * X j k := rfl

/-- Entrywise nonnegativity of `klKernel` when `X` has nonnegative entries. -/
theorem klKernel_nonneg {X : Matrix (Fin m) (Fin n) ℝ} (hX : ∀ j k, 0 ≤ X j k)
    (C : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (j : Fin m) (k : Fin n) :
    0 ≤ klKernel C X μ j k := mul_nonneg (Real.exp_pos _).le (hX j k)

/-- Diagonal scaling `T j k = exp (u j / lam) * Ψ j k * exp (v k / lam)` associated with dual
potentials `(u, v)`. -/
noncomputable def primalScaling (lam : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ Real.exp (u j / lam) * Ψ j k * Real.exp (v k / lam)

theorem primalScaling_def (lam : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    primalScaling lam Ψ u v =
      Matrix.of fun j k ↦ Real.exp (u j / lam) * Ψ j k * Real.exp (v k / lam) := rfl

@[simp, grind =]
theorem primalScaling_apply (lam : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (j : Fin m) (k : Fin n) :
    primalScaling lam Ψ u v j k = Real.exp (u j / lam) * Ψ j k * Real.exp (v k / lam) := rfl

/-- `primalScaling` realizes `Matrix.IsDiagonalScaling` with exponential scaling vectors. -/
theorem primalScaling_isDiagonalScaling (lam : ℝ) (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Matrix.IsDiagonalScaling (primalScaling lam Ψ u v) Ψ
      (fun j ↦ Real.exp (u j / lam)) (fun k ↦ Real.exp (v k / lam)) :=
  (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl

/-- Entrywise nonnegativity of `primalScaling` for nonnegative kernels `Ψ`. -/
theorem primalScaling_nonneg (lam : ℝ) {Ψ : Matrix (Fin m) (Fin n) ℝ}
    (hΨ : ∀ j k, 0 ≤ Ψ j k) (u : Fin m → ℝ) (v : Fin n → ℝ) (j : Fin m) (k : Fin n) :
    0 ≤ primalScaling lam Ψ u v j k :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (hΨ j k)) (Real.exp_pos _).le

private lemma hasDerivAt_dualObj_dir (a : Fin m → ℝ) (b : Fin n → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (u d : Fin m → ℝ) (v e : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dualObj a b lam Ψ (u + t • d) (v + t • e))
      ((∑ j, ((∑ k, primalScaling lam Ψ u v j k) - a j) * d j) +
        ∑ k, ((∑ j, primalScaling lam Ψ u v j k) - b k) * e k) 0 := by
  let P := primalScaling lam Ψ u v
  let Z : ℝ → ℝ := fun t ↦ ∑ j, ∑ k,
    Real.exp ((u j + t * d j) / lam) * Ψ j k * Real.exp ((v k + t * e k) / lam)
  have hZ : HasDerivAt Z (∑ j, ∑ k, P j k * ((d j + e k) / lam)) 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp ((u j + t * d j) / lam))
        (Real.exp (u j / lam) * (d j / lam)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (u j)).div_const lam).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp ((v k + t * e k) / lam))
        (Real.exp (v k / lam) * (e k / lam)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (v k)).div_const lam).exp
    refine ((h1.mul_const (Ψ j k)).mul h2).congr_deriv ?_
    simp only [P, primalScaling_apply, zero_mul, add_zero]; ring
  have hA : HasDerivAt (fun t : ℝ ↦ ∑ j, (u j + t * d j) * a j) (∑ j, d j * a j) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (u j)).mul_const (a j)
  have hB : HasDerivAt (fun t : ℝ ↦ ∑ k, (v k + t * e k) * b k) (∑ k, e k * b k) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (v k)).mul_const (b k)
  have hfull : (fun t : ℝ ↦ dualObj a b lam Ψ (u + t • d) (v + t • e)) =
      fun t : ℝ ↦ lam * Z t - (∑ j, (u j + t * d j) * a j) -
        (∑ k, (v k + t * e k) * b k) := by
    ext t; simp [dualObj_def, Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfull]
  refine (((hZ.const_mul lam).sub hA).sub hB).congr_deriv ?_
  have hsplit : lam * (∑ j, ∑ k, P j k * ((d j + e k) / lam)) =
      (∑ j, (∑ k, P j k) * d j) + ∑ k, (∑ j, P j k) * e k := by
    rw [Finset.mul_sum]
    have hcell : ∀ j k, lam * (P j k * ((d j + e k) / lam)) =
        P j k * d j + P j k * e k := fun j k ↦ by field_simp [hlam]
    simp_rw [Finset.mul_sum, hcell, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsplit]; simp only [sub_mul, Finset.sum_sub_distrib]
  have hd : ∑ j, d j * a j = ∑ j, a j * d j := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have he : ∑ k, e k * b k = ∑ k, b k * e k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hd, he]; ring

/-- First-order Fermat optimality for `dualObj`: any global minimizer `(u, v)` yields a
`primalScaling` matrix with marginals `(a, b)`. -/
theorem primalScaling_hasMarginals_of_isMinOn {a : Fin m → ℝ} {b : Fin n → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) (Ψ : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hmin : IsMinOn (Function.uncurry (dualObj a b lam Ψ)) Set.univ (u, v)) :
    Matrix.HasMarginals (primalScaling lam Ψ u v) a b := by
  classical
  have hstat (d : Fin m → ℝ) (e : Fin n → ℝ) :
      (∑ j, ((∑ k, primalScaling lam Ψ u v j k) - a j) * d j) +
        ∑ k, ((∑ j, primalScaling lam Ψ u v j k) - b k) * e k = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t ↦ by
      simpa only [zero_smul, add_zero, Function.uncurry_apply_pair] using
        isMinOn_iff.1 hmin (u + t • d, v + t • e) (Set.mem_univ _))
      (hasDerivAt_dualObj_dir a b hlam Ψ u d v e)
  refine (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · have h := hstat (Pi.single j 1) 0
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero, add_zero] at h
    linarith
  · have h := hstat 0 (Pi.single k 1)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.single_apply, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add] at h
    linarith

private lemma sparseGibbs_primal_dual_gap_eq {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b) :
    matInner C T + lam * negEntropy T + dualObj a b lam (Matrix.sparseGibbsKernel S lam C) u v =
      lam * ∑ p ∈ S, (T p.1 p.2 * (Real.log (T p.1 p.2) -
        Real.log (primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v p.1 p.2)) -
        (T p.1 p.2 - primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v p.1 p.2)) := by
  let Ψ := Matrix.sparseGibbsKernel S lam C
  let Q := primalScaling lam Ψ u v
  have hQ_supp : ∀ j k, (j, k) ∉ S → Q j k = 0 := fun j k hjk ↦ by
    simp [Q, primalScaling_apply, Ψ, hjk]
  have hQ_sum : ∑ j, ∑ k, Q j k = ∑ p ∈ S, Q p.1 p.2 := by
    simpa only [mul_one] using (Matrix.sum_eq_sum_sum_of_support hQ_supp (fun _ ↦ (1 : ℝ))).symm
  have hC : matInner C T = ∑ p ∈ S, C p.1 p.2 * T p.1 p.2 := by
    rw [matInner_def]
    simpa only [mul_comm] using
      (Matrix.sum_eq_sum_sum_of_support hT.2.2 (fun p : Fin m × Fin n ↦ C p.1 p.2)).symm
  have hlogT : ∑ j, ∑ k, T j k * (Real.log (T j k) - 1) =
      ∑ p ∈ S, T p.1 p.2 * (Real.log (T p.1 p.2) - 1) :=
    (Matrix.sum_eq_sum_sum_of_support hT.2.2
      (fun p : Fin m × Fin n ↦ Real.log (T p.1 p.2) - 1)).symm
  have huv : (∑ j, u j * a j) + ∑ k, v k * b k = ∑ p ∈ S, T p.1 p.2 * (u p.1 + v p.2) := by
    rw [Matrix.sum_mul_add_of_mem_sparseTransportPolytope hT u v]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hlogQ : ∀ p ∈ S, Real.log (Q p.1 p.2) = (u p.1 - C p.1 p.2 + v p.2) / lam := fun p hp ↦ by
    simp only [Q, primalScaling_apply, Ψ, Matrix.sparseGibbsKernel_apply_of_mem hp]
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
      Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp,
      Real.log_exp]
    ring
  rw [dualObj_def, negEntropy_def, hC, hlogT]
  have hlhs : ∑ p ∈ S, C p.1 p.2 * T p.1 p.2 +
      lam * ∑ p ∈ S, T p.1 p.2 * (Real.log (T p.1 p.2) - 1) +
      (lam * ∑ j, ∑ k, Q j k - ∑ j, u j * a j - ∑ k, v k * b k) =
      ∑ p ∈ S, C p.1 p.2 * T p.1 p.2 +
      lam * ∑ p ∈ S, T p.1 p.2 * (Real.log (T p.1 p.2) - 1) +
      lam * ∑ p ∈ S, Q p.1 p.2 - ∑ p ∈ S, T p.1 p.2 * (u p.1 + v p.2) := by
    rw [← huv, hQ_sum]; ring
  rw [show (∑ j, ∑ k, Real.exp (u j / lam) * Matrix.sparseGibbsKernel S lam C j k *
      Real.exp (v k / lam)) = ∑ j, ∑ k, Q j k from rfl,
    hlhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hrhs : ∀ p ∈ S, lam * (T p.1 p.2 * (Real.log (T p.1 p.2) - Real.log (Q p.1 p.2)) -
      (T p.1 p.2 - Q p.1 p.2)) =
      C p.1 p.2 * T p.1 p.2 + lam * (T p.1 p.2 * (Real.log (T p.1 p.2) - 1)) +
        lam * Q p.1 p.2 - T p.1 p.2 * (u p.1 + v p.2) := fun p hp ↦ by
    rw [hlogQ p hp]; field_simp [hlam]; ring
  rw [Finset.sum_congr rfl hrhs]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **Weak duality for `dualObj`**: for `0 < lam`, any `T ∈ Matrix.sparseTransportPolytope S a b`,
and any `(u, v)`, `-dualObj ≤ matInner C T + lam * negEntropy T` (even without unit mass). -/
theorem neg_dualObj_le_primal {S : Finset (Fin m × Fin n)} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (C : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b) :
    -dualObj a b lam (Matrix.sparseGibbsKernel S lam C) u v ≤
      matInner C T + lam * negEntropy T := by
  have hnn : 0 ≤ matInner C T + lam * negEntropy T +
      dualObj a b lam (Matrix.sparseGibbsKernel S lam C) u v := by
    rw [sparseGibbs_primal_dual_gap_eq hlam.ne' C u v hT]
    refine mul_nonneg hlam.le (Finset.sum_nonneg fun p hp ↦ ?_)
    have hQpos : 0 < primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v p.1 p.2 := by
      simp only [primalScaling_apply, Matrix.sparseGibbsKernel_apply_of_mem hp]; positivity
    linarith [Real.mul_log_sub_mul_log_ge hQpos (hT.1 p.1 p.2)]
  linarith

/-- Zero-duality-gap characterization for `dualObj` and `primalScaling`. -/
theorem primal_add_dualObj_eq_zero_iff {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (C : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b) :
    matInner C T + lam * negEntropy T +
        dualObj a b lam (Matrix.sparseGibbsKernel S lam C) u v = 0 ↔
      T = primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v := by
  let Q := primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v
  constructor
  · intro h0
    rw [sparseGibbs_primal_dual_gap_eq hlam.ne' C u v hT, mul_eq_zero, or_iff_right hlam.ne'] at h0
    have hterm_ge : ∀ p ∈ S, (Real.sqrt (T p.1 p.2) - Real.sqrt (Q p.1 p.2)) ^ 2 ≤
        T p.1 p.2 * (Real.log (T p.1 p.2) - Real.log (Q p.1 p.2)) -
          (T p.1 p.2 - Q p.1 p.2) := fun p hp ↦ by
      have hQpos : 0 < Q p.1 p.2 := by
        simp only [Q, primalScaling_apply, Matrix.sparseGibbsKernel_apply_of_mem hp]; positivity
      linarith [TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hQpos (hT.1 p.1 p.2)]
    have hsq_eq : ∑ p ∈ S, (Real.sqrt (T p.1 p.2) - Real.sqrt (Q p.1 p.2)) ^ 2 = 0 :=
      le_antisymm (h0 ▸ Finset.sum_le_sum hterm_ge) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      sq_nonneg (Real.sqrt (T p.1 p.2) - Real.sqrt (Q p.1 p.2))).1 hsq_eq
    ext j k
    by_cases hjk : (j, k) ∈ S
    · have hsqrt : Real.sqrt (T j k) = Real.sqrt (Q j k) :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 (hp0 (j, k) hjk))
      have hQnn : 0 ≤ Q j k :=
        primalScaling_nonneg lam (Matrix.sparseGibbsKernel_nonneg S lam C) u v j k
      have hsq : Real.sqrt (T j k) ^ 2 = Real.sqrt (Q j k) ^ 2 := congrArg (· ^ 2) hsqrt
      rwa [Real.sq_sqrt (hT.1 j k), Real.sq_sqrt hQnn] at hsq
    · rw [hT.2.2 j k hjk]; simp [primalScaling_apply, hjk]
  · intro hTQ; subst hTQ; rw [sparseGibbs_primal_dual_gap_eq hlam.ne' C u v hT]; simp

/-- **Multiplicative primal-dual optimality for entropy-regularized subproblems**: if `(u*, v*)`
minimizes `dualObj a b lam (Matrix.sparseGibbsKernel S lam C)`, then
`T* = primalScaling lam (Matrix.sparseGibbsKernel S lam C) u* v*` lies in
`Matrix.sparseTransportPolytope S a b`, achieves zero duality gap, and is the unique minimizer of
the regularized primal subproblem. -/
theorem primalScaling_mem_and_isMinOn_of_isMinOn {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (C : Matrix (Fin m) (Fin n) ℝ) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hmin : IsMinOn (Function.uncurry (dualObj a b lam (Matrix.sparseGibbsKernel S lam C)))
      Set.univ (u, v)) :
    let T := primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v
    T ∈ Matrix.sparseTransportPolytope S a b ∧
      matInner C T + lam * negEntropy T =
        -dualObj a b lam (Matrix.sparseGibbsKernel S lam C) u v ∧
      IsMinOn (fun X ↦ matInner C X + lam * negEntropy X)
        (Matrix.sparseTransportPolytope S a b) T ∧
      (∀ X ∈ Matrix.sparseTransportPolytope S a b,
        IsMinOn (fun Z ↦ matInner C Z + lam * negEntropy Z)
          (Matrix.sparseTransportPolytope S a b) X → X = T) := by
  intro T
  let Ψ := Matrix.sparseGibbsKernel S lam C
  have hT_nn : ∀ j k, 0 ≤ T j k :=
    primalScaling_nonneg lam (Matrix.sparseGibbsKernel_nonneg S lam C) u v
  have hT_marg : Matrix.HasMarginals T a b := primalScaling_hasMarginals_of_isMinOn hlam.ne' Ψ hmin
  have hT_mem : T ∈ Matrix.sparseTransportPolytope S a b :=
    ⟨hT_nn, hT_marg, fun j k hjk ↦ by simp [T, primalScaling_apply, hjk]⟩
  have hgap : matInner C T + lam * negEntropy T = -dualObj a b lam Ψ u v := by
    linarith [(primal_add_dualObj_eq_zero_iff hlam C u v hT_mem).2 rfl]
  have hT_min : IsMinOn (fun X ↦ matInner C X + lam * negEntropy X)
      (Matrix.sparseTransportPolytope S a b) T := isMinOn_iff.2 fun X hX ↦ by
    linarith [neg_dualObj_le_primal hlam C u v hX]
  refine ⟨hT_mem, hgap, hT_min, fun X hX hXmin ↦ ?_⟩
  have hXle := isMinOn_iff.1 hXmin T hT_mem
  have hTle := isMinOn_iff.1 hT_min X hX
  exact (primal_add_dualObj_eq_zero_iff hlam C u v hX).1 (by linarith)

/-- Correspondence between minimizing `fun T ↦ matInner C T + lam * negEntropy T` and
`Matrix.sparseEntropicOpt` on `Matrix.sparseTransportPolytope S a b`. -/
theorem eq_sparseEntropicOpt_iff_isMinOn_negEntropy {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hne : (Matrix.sparseTransportPolytope S a b).Nonempty)
    (C : Matrix (Fin m) (Fin n) ℝ) {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : T ∈ Matrix.sparseTransportPolytope S a b) :
    T = Matrix.sparseEntropicOpt S lam a b C ↔
      IsMinOn (fun X ↦ matInner C X + lam * negEntropy X)
        (Matrix.sparseTransportPolytope S a b) T := by
  rw [Matrix.eq_sparseEntropicOpt_iff_isMinOn hlam hne C hT]
  constructor <;> intro hmin <;> refine isMinOn_iff.2 fun X hX ↦ ?_
  · rw [matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub hT C lam,
      matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub hX C lam]
    linarith [isMinOn_iff.1 hmin X hX]
  · have hle := isMinOn_iff.1 hmin X hX
    rw [matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub hT C lam,
      matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub hX C lam] at hle
    linarith

/-- Any dual minimizer `(u, v)` of `dualObj` recovers `Matrix.sparseEntropicOpt`. -/
theorem primalScaling_eq_sparseEntropicOpt_of_isMinOn {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (C : Matrix (Fin m) (Fin n) ℝ) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hmin : IsMinOn (Function.uncurry (dualObj a b lam (Matrix.sparseGibbsKernel S lam C)))
      Set.univ (u, v)) :
    primalScaling lam (Matrix.sparseGibbsKernel S lam C) u v =
      Matrix.sparseEntropicOpt S lam a b C := by
  obtain ⟨hmem, _, hprimal_min, _⟩ := primalScaling_mem_and_isMinOn_of_isMinOn hlam C hmin
  exact (eq_sparseEntropicOpt_iff_isMinOn_negEntropy hlam ⟨_, hmem⟩ C hmem).2 hprimal_min

/-- Optimal shift identity connecting `dualObj` to `Matrix.sparseEntropicDual` under unit total
marginal mass `∑ j, a j = 1`. -/
theorem dualObj_shift_eq_sparseEntropicDual {S : Finset (Fin m × Fin n)} (hS : S.Nonempty)
    {a : Fin m → ℝ} (b : Fin n → ℝ) (ha1 : ∑ j, a j = 1)
    {lam : ℝ} (hlam : 0 < lam) (C : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    let Z : ℝ := ∑ p ∈ S, Real.exp ((-C p.1 p.2 + u p.1 + v p.2) / lam)
    let c : ℝ := lam * Real.log Z
    dualObj a b lam (Matrix.sparseGibbsKernel S lam C) (fun j ↦ u j - c) v =
      Matrix.sparseEntropicDual S lam a b C u v + lam := by
  intro Z c
  have hZpos : 0 < Z := Finset.sum_exp_pos hS _
  have hsum_eq : ∑ j, ∑ k,
      Real.exp ((u j - c) / lam) * Matrix.sparseGibbsKernel S lam C j k * Real.exp (v k / lam) =
      1 := by
    have hsupp : ∀ j k, (j, k) ∉ S →
        Real.exp ((u j - c) / lam) * Matrix.sparseGibbsKernel S lam C j k * Real.exp (v k / lam) =
          0 := fun j k hjk ↦ by simp [hjk]
    rw [show (∑ j, ∑ k, Real.exp ((u j - c) / lam) * Matrix.sparseGibbsKernel S lam C j k *
        Real.exp (v k / lam)) = ∑ p ∈ S,
        Real.exp ((u p.1 - c) / lam) * Matrix.sparseGibbsKernel S lam C p.1 p.2 *
          Real.exp (v p.2 / lam) from by
      simpa only [mul_one] using (Matrix.sum_eq_sum_sum_of_support hsupp (fun _ ↦ (1 : ℝ))).symm]
    have hexp : ∀ p ∈ S,
        Real.exp ((u p.1 - c) / lam) * Matrix.sparseGibbsKernel S lam C p.1 p.2 *
          Real.exp (v p.2 / lam) =
        Real.exp ((-C p.1 p.2 + u p.1 + v p.2) / lam) / Z := fun p hp ↦ by
      rw [Matrix.sparseGibbsKernel_apply_of_mem hp]
      have harg : (u p.1 - c) / lam + (-C p.1 p.2 / lam) + v p.2 / lam =
          (-C p.1 p.2 + u p.1 + v p.2) / lam - Real.log Z := by
        dsimp only [c]; field_simp [hlam.ne']; ring
      rw [← Real.exp_add, ← Real.exp_add, harg, Real.exp_sub, Real.exp_log hZpos]
    rw [Finset.sum_congr rfl hexp, ← Finset.sum_div, div_self hZpos.ne']
  rw [dualObj_def, hsum_eq, mul_one, Matrix.sparseEntropicDual_def, Finset.logSumExp_def]
  have hshift : ∑ j, (u j - c) * a j = (∑ j, u j * a j) - c := by
    simp only [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha1, mul_one]
  have hau : ∑ j, a j * u j = ∑ j, u j * a j := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hbv : ∑ k, b k * v k = ∑ k, v k * b k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hshift, hau, hbv]; dsimp only [c, Z]; ring

/-- **Strong duality for `dualObj`**: under `S.Nonempty`, `0 < lam`, `∑ a = 1`, and nonempty
`Matrix.sparseTransportPolytope S a b`,
`sInf ((fun T ↦ matInner C T + lam * negEntropy T) '' Matrix.sparseTransportPolytope S a b) =
-sInf (Set.range fun uv ↦ dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2)`. -/
theorem sInf_primal_eq_neg_sInf_dualObj {S : Finset (Fin m × Fin n)} (hS : S.Nonempty)
    {a : Fin m → ℝ} (b : Fin n → ℝ) (ha1 : ∑ j, a j = 1)
    {lam : ℝ} (hlam : 0 < lam) (hne : (Matrix.sparseTransportPolytope S a b).Nonempty)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    sInf ((fun T ↦ matInner C T + lam * negEntropy T) ''
        Matrix.sparseTransportPolytope S a b) =
      -sInf (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
        dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2) := by
  obtain ⟨T₀, hT₀⟩ := hne
  have hdual_bdd : BddBelow (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
      dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2) := by
    refine ⟨-(matInner C T₀ + lam * negEntropy T₀), ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩; linarith [neg_dualObj_le_primal hlam C u v hT₀]
  have hsparse_bdd : BddBelow (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
      Matrix.sparseEntropicDual S lam a b C uv.1 uv.2) := by
    refine ⟨-Matrix.sparseEntropicObj S lam C T₀, ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    linarith [Matrix.neg_sparseEntropicDual_le_sparseEntropicObj hlam ha1 C u v hT₀]
  have hsInf_primal :
      sInf ((fun T ↦ matInner C T + lam * negEntropy T) ''
          Matrix.sparseTransportPolytope S a b) =
        sInf (Matrix.sparseEntropicObj S lam C '' Matrix.sparseTransportPolytope S a b) - lam := by
    have himg : (fun T ↦ matInner C T + lam * negEntropy T) ''
          Matrix.sparseTransportPolytope S a b =
        (fun y ↦ y - lam) ''
          (Matrix.sparseEntropicObj S lam C '' Matrix.sparseTransportPolytope S a b) := by
      ext r; constructor
      · rintro ⟨T, hT, rfl⟩
        exact ⟨Matrix.sparseEntropicObj S lam C T, ⟨T, hT, rfl⟩,
          (matInner_add_mul_negEntropy_eq_sparseEntropicObj ha1 hT C lam).symm⟩
      · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        exact ⟨T, hT, matInner_add_mul_negEntropy_eq_sparseEntropicObj ha1 hT C lam⟩
    rw [himg]
    have hbdd_obj : BddBelow (Matrix.sparseEntropicObj S lam C ''
        Matrix.sparseTransportPolytope S a b) := by
      refine ⟨-Matrix.sparseEntropicDual S lam a b C 0 0, ?_⟩
      rintro _ ⟨T, hT, rfl⟩
      exact Matrix.neg_sparseEntropicDual_le_sparseEntropicObj hlam ha1 C 0 0 hT
    have hbdd_shift : BddBelow ((fun y ↦ y - lam) ''
        (Matrix.sparseEntropicObj S lam C '' Matrix.sparseTransportPolytope S a b)) := by
      refine ⟨(-Matrix.sparseEntropicDual S lam a b C 0 0) - lam, ?_⟩
      rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      linarith [Matrix.neg_sparseEntropicDual_le_sparseEntropicObj hlam ha1 C 0 0 hQ]
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le]
      exact le_csInf ⟨_, ⟨T₀, hT₀, rfl⟩⟩ fun y hy ↦ by linarith [csInf_le hbdd_shift ⟨y, hy, rfl⟩]
    · refine le_csInf ⟨_, ⟨_, ⟨T₀, hT₀, rfl⟩, rfl⟩⟩ fun _ ⟨y, hy, hyEq⟩ ↦ ?_
      subst hyEq; linarith [csInf_le hbdd_obj hy]
  have hsInf_dual :
      sInf (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
          dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2) =
        sInf (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
          Matrix.sparseEntropicDual S lam a b C uv.1 uv.2) + lam := by
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]
      refine le_csInf ⟨_, ⟨(0, 0), rfl⟩⟩ fun _ ⟨uv, hEq⟩ ↦ ?_
      subst hEq
      have hshift := dualObj_shift_eq_sparseEntropicDual hS b ha1 hlam C uv.1 uv.2
      have hle := csInf_le hdual_bdd ⟨(fun j ↦ uv.1 j - lam * Real.log (∑ p ∈ S,
        Real.exp ((-C p.1 p.2 + uv.1 p.1 + uv.2 p.2) / lam)), uv.2), rfl⟩
      linarith
    · have hadd : sInf (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
          Matrix.sparseEntropicDual S lam a b C uv.1 uv.2) ≤
          sInf (Set.range fun uv : (Fin m → ℝ) × (Fin n → ℝ) ↦
            dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2) - lam := by
        rw [le_sub_iff_add_le]
        refine le_csInf ⟨_, (0, 0), rfl⟩ fun _ ⟨uv, hEq⟩ ↦ ?_
        subst hEq
        let Z : ℝ := ∑ p ∈ S, Real.exp ((-C p.1 p.2 + uv.1 p.1 + uv.2 p.2) / lam)
        have hZpos : 0 < Z := Finset.sum_exp_pos hS _
        have hsupp : ∀ j k, (j, k) ∉ S →
            Real.exp (uv.1 j / lam) * Matrix.sparseGibbsKernel S lam C j k *
              Real.exp (uv.2 k / lam) = 0 := fun j k hjk ↦ by simp [hjk]
        have hZ_eq : ∑ j, ∑ k, Real.exp (uv.1 j / lam) *
            Matrix.sparseGibbsKernel S lam C j k * Real.exp (uv.2 k / lam) = Z := by
          rw [show (∑ j, ∑ k, Real.exp (uv.1 j / lam) * Matrix.sparseGibbsKernel S lam C j k *
              Real.exp (uv.2 k / lam)) = ∑ p ∈ S,
              Real.exp (uv.1 p.1 / lam) * Matrix.sparseGibbsKernel S lam C p.1 p.2 *
                Real.exp (uv.2 p.2 / lam) from by
            simpa only [mul_one] using
              (Matrix.sum_eq_sum_sum_of_support hsupp (fun _ ↦ (1 : ℝ))).symm]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Matrix.sparseGibbsKernel_apply_of_mem hp, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        have hlogZ : Real.log Z + 1 ≤ Z := by
          have h1 := Real.add_one_le_exp (Real.log Z)
          rwa [Real.exp_log hZpos] at h1
        have hge : Matrix.sparseEntropicDual S lam a b C uv.1 uv.2 + lam ≤
            dualObj a b lam (Matrix.sparseGibbsKernel S lam C) uv.1 uv.2 := by
          rw [dualObj_def, hZ_eq, Matrix.sparseEntropicDual_def, Finset.logSumExp_def]
          have hau : ∑ j, a j * uv.1 j = ∑ j, uv.1 j * a j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          have hbv : ∑ k, b k * uv.2 k = ∑ k, uv.2 k * b k :=
            Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
          rw [hau, hbv]; nlinarith
        linarith [csInf_le hsparse_bdd ⟨uv, rfl⟩]
      linarith
  rw [hsInf_primal, hsInf_dual,
    Matrix.sInf_sparseEntropicObj_eq_neg_sInf_sparseEntropicDual hS hlam ha1 ⟨T₀, hT₀⟩ C]
  ring

/-- **Sinkhorn correspondence**: alternating log-domain updates for `dualObj` match
`Matrix.sinkhornUpdate` and `Matrix.sinkhornStep` from `TauCeti.Data.Matrix.Sinkhorn.Basic`. -/
theorem sinkhorn_eq_tauceti {lam : ℝ} (hlam : lam ≠ 0) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (Ψ : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (u : Fin m → ℝ)
    (hstep : ∀ j, 0 < Matrix.sinkhornStep Ψ a b (fun j' ↦ Real.exp (u j' / lam)) j) :
    (fun j ↦ lam * Real.log (a j / ∑ k, Ψ j k * Real.exp (v k / lam))) =
        (fun j ↦ lam * Real.log (Matrix.sinkhornUpdate Ψ a (fun k ↦ Real.exp (v k / lam)) j)) ∧
      (fun k ↦ lam * Real.log (b k / ∑ j, Ψ j k * Real.exp (u j / lam))) =
        (fun k ↦ lam * Real.log (Matrix.sinkhornUpdate Ψᵀ b (fun j ↦ Real.exp (u j / lam)) k)) ∧
      (fun j ↦ Real.exp ((lam * Real.log (Matrix.sinkhornUpdate Ψ a
        (Matrix.sinkhornUpdate Ψᵀ b (fun j' ↦ Real.exp (u j' / lam))) j)) / lam)) =
        Matrix.sinkhornStep Ψ a b (fun j' ↦ Real.exp (u j' / lam)) := by
  refine ⟨funext fun j ↦ ?_, funext fun k ↦ ?_, funext fun j ↦ ?_⟩
  · simp [Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]
  · simp [Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
  · rw [mul_div_cancel_left₀ _ hlam]
    have hpos := hstep j
    rw [Matrix.sinkhornStep_def] at hpos ⊢
    exact Real.exp_log hpos

private lemma kl_primal_dual_gap_eq {S : Finset (Fin m × Fin n)}
    (a : Fin m → ℝ) (b : Fin n → ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (C Xprev : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hXprev_supp : ∀ j k, (j, k) ∉ S → Xprev j k = 0)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b)
    (hT_supp : ∀ j k, Xprev j k = 0 → T j k = 0) :
    let Φ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦
      if (j, k) ∈ S then Real.exp (-C j k / μ) * Xprev j k else 0
    let Q := primalScaling μ Φ u v
    matInner C T + μ * (∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (Xprev j k)) -
        (T j k - Xprev j k))) + dualObj a b μ Φ u v - μ * ∑ j, ∑ k, Xprev j k =
      μ * ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (Q j k)) - (T j k - Q j k)) := by
  intro Φ Q
  have hΦ_eq : ∀ j k, Φ j k = Real.exp (-C j k / μ) * Xprev j k := fun j k ↦ by
    dsimp only [Φ]; by_cases hjk : (j, k) ∈ S <;> simp [hjk, hXprev_supp]
  have hlog_eq : ∀ j k,
      T j k * (Real.log (T j k) - Real.log (Q j k)) =
      T j k * (Real.log (T j k) - Real.log (Xprev j k)) -
        T j k * ((u j - C j k + v k) / μ) := fun j k ↦ by
    by_cases h0 : Xprev j k = 0
    · simp [hT_supp j k h0]
    · have hQ : Q j k = Real.exp ((u j - C j k + v k) / μ) * Xprev j k := by
        simp only [Q, primalScaling_apply, hΦ_eq]
        calc Real.exp (u j / μ) * (Real.exp (-C j k / μ) * Xprev j k) * Real.exp (v k / μ)
            = (Real.exp (u j / μ) * Real.exp (-C j k / μ) * Real.exp (v k / μ)) * Xprev j k := by
                ring
          _ = Real.exp (u j / μ + -C j k / μ + v k / μ) * Xprev j k := by
                rw [Real.exp_add, Real.exp_add]
          _ = Real.exp ((u j - C j k + v k) / μ) * Xprev j k := by congr 2; ring
      rw [hQ, Real.log_mul (Real.exp_ne_zero _) h0, Real.log_exp]; ring
  have huv : ∑ j, ∑ k, T j k * (u j + v k) = (∑ j, u j * a j) + ∑ k, v k * b k := by
    rw [hT.2.1.sum_sum_mul_add u v]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hmu_log : μ * ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (Q j k)) -
      (T j k - Q j k)) =
      μ * ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (Xprev j k)) -
        (T j k - Xprev j k)) -
      ∑ j, ∑ k, T j k * (u j - C j k + v k) +
      μ * (∑ j, ∑ k, Q j k) - μ * (∑ j, ∑ k, Xprev j k) := by
    have hcell : ∀ j k, μ * (T j k * (Real.log (T j k) - Real.log (Q j k)) - (T j k - Q j k)) =
        (μ * (T j k * (Real.log (T j k) - Real.log (Xprev j k)) - (T j k - Xprev j k)) -
          T j k * (u j - C j k + v k)) + (μ * Q j k - μ * Xprev j k) := fun j k ↦ by
      rw [hlog_eq]; field_simp [hμ]; ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hcell, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have hC : ∑ j, ∑ k, T j k * (u j - C j k + v k) =
      (∑ j, ∑ k, T j k * (u j + v k)) - ∑ j, ∑ k, C j k * T j k := by
    simp_rw [show ∀ j k, T j k * (u j - C j k + v k) = T j k * (u j + v k) - C j k * T j k
      from fun j k ↦ by ring, Finset.sum_sub_distrib]
  rw [hmu_log, dualObj_def, matInner_def, hC, huv,
    show (∑ j, ∑ k, Real.exp (u j / μ) * Φ j k * Real.exp (v k / μ)) = ∑ j, ∑ k, Q j k from rfl]
  ring

private lemma klScaling_zero_imp {S : Finset (Fin m × Fin n)} {μ : ℝ}
    {C Xprev : Matrix (Fin m) (Fin n) ℝ}
    (hXprev_supp : ∀ j k, (j, k) ∉ S → Xprev j k = 0)
    (u : Fin m → ℝ) (v : Fin n → ℝ) {T : Matrix (Fin m) (Fin n) ℝ}
    (hT_supp : ∀ j k, Xprev j k = 0 → T j k = 0) (j : Fin m) (k : Fin n)
    (hQ0 : primalScaling μ (Matrix.of fun j' k' ↦
      if (j', k') ∈ S then Real.exp (-C j' k' / μ) * Xprev j' k' else 0) u v j k = 0) :
    T j k = 0 := by
  apply hT_supp j k
  by_cases hjk : (j, k) ∈ S
  · simp only [primalScaling_apply, Matrix.of_apply, hjk, ↓reduceIte] at hQ0
    rcases mul_eq_zero.1 hQ0 with hL | h3'
    · rcases mul_eq_zero.1 hL with h1' | hMid
      · exact absurd h1' (Real.exp_ne_zero _)
      · rcases mul_eq_zero.1 hMid with h2' | hX0
        · exact absurd h2' (Real.exp_ne_zero _)
        · exact hX0
    · exact absurd h3' (Real.exp_ne_zero _)
  · exact hXprev_supp j k hjk

/-- **KL-subproblem weak duality**: for `0 < μ`, nonnegative `Xprev` vanishing off `S`, and any
`T ∈ Matrix.sparseTransportPolytope S a b` with `klDiv T Xprev ≠ ⊤`,
`-dualObj a b μ Φ u v ≤ matInner C T + μ * (klDiv T Xprev).toReal - μ * ∑ Xprev`. -/
theorem neg_dualObj_sub_le_klPrimal {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (C : Matrix (Fin m) (Fin n) ℝ) {Xprev : Matrix (Fin m) (Fin n) ℝ}
    (hXprev_nn : ∀ j k, 0 ≤ Xprev j k) (hXprev_supp : ∀ j k, (j, k) ∉ S → Xprev j k = 0)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b)
    (hfin : klDiv T Xprev ≠ ⊤) :
    let Φ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦
      if (j, k) ∈ S then Real.exp (-C j k / μ) * Xprev j k else 0;
    -dualObj a b μ Φ u v ≤
      matInner C T + μ * (klDiv T Xprev).toReal - μ * ∑ j, ∑ k, Xprev j k := by
  intro Φ
  have hT_supp : ∀ j k, Xprev j k = 0 → T j k = 0 := (klDiv_ne_top_iff hT.1).1 hfin
  rw [klDiv_toReal_eq_of_support hT.1 hXprev_nn hT_supp]
  have hgap := kl_primal_dual_gap_eq a b hμ.ne' C Xprev u v hXprev_supp hT hT_supp
  let Q := primalScaling μ Φ u v
  have hQ_nn : ∀ j k, 0 ≤ Q j k := fun j k ↦
    primalScaling_nonneg μ (fun j' k' ↦ by
      by_cases hjk : (j', k') ∈ S <;>
        simp [Φ, hjk, mul_nonneg (Real.exp_pos _).le (hXprev_nn j' k')]) u v j k
  have hnn : 0 ≤ μ * ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (Q j k)) -
      (T j k - Q j k)) := by
    refine mul_nonneg hμ.le (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    rcases (hQ_nn j k).eq_or_lt with hQ0 | hQpos
    · simp [klScaling_zero_imp hXprev_supp u v hT_supp j k hQ0.symm, ← hQ0]
    · linarith [Real.mul_log_sub_mul_log_ge hQpos (hT.1 j k)]
  linarith

/-- Zero-duality-gap characterization for the KL subproblem and `primalScaling μ Φ u v`. -/
theorem klPrimal_add_dualObj_eq_zero_iff {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (C : Matrix (Fin m) (Fin n) ℝ) {Xprev : Matrix (Fin m) (Fin n) ℝ}
    (hXprev_nn : ∀ j k, 0 ≤ Xprev j k) (hXprev_supp : ∀ j k, (j, k) ∉ S → Xprev j k = 0)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b)
    (hfin : klDiv T Xprev ≠ ⊤) :
    let Φ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦
      if (j, k) ∈ S then Real.exp (-C j k / μ) * Xprev j k else 0
    matInner C T + μ * (klDiv T Xprev).toReal + dualObj a b μ Φ u v -
        μ * ∑ j, ∑ k, Xprev j k = 0 ↔
      T = primalScaling μ Φ u v := by
  intro Φ
  have hT_supp : ∀ j k, Xprev j k = 0 → T j k = 0 := (klDiv_ne_top_iff hT.1).1 hfin
  rw [klDiv_toReal_eq_of_support hT.1 hXprev_nn hT_supp,
    kl_primal_dual_gap_eq a b hμ.ne' C Xprev u v hXprev_supp hT hT_supp]
  let Q := primalScaling μ Φ u v
  have hQ_nn : ∀ j k, 0 ≤ Q j k := fun j k ↦
    primalScaling_nonneg μ (fun j' k' ↦ by
      by_cases hjk : (j', k') ∈ S <;>
        simp [Φ, hjk, mul_nonneg (Real.exp_pos _).le (hXprev_nn j' k')]) u v j k
  constructor
  · intro h0
    rw [mul_eq_zero, or_iff_right hμ.ne'] at h0
    have hterm_ge : ∀ j k, (Real.sqrt (T j k) - Real.sqrt (Q j k)) ^ 2 ≤
        T j k * (Real.log (T j k) - Real.log (Q j k)) - (T j k - Q j k) := fun j k ↦ by
      rcases (hQ_nn j k).eq_or_lt with hQ0 | hQpos
      · simp [klScaling_zero_imp hXprev_supp u v hT_supp j k hQ0.symm, ← hQ0]
      · linarith [TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hQpos (hT.1 j k)]
    have hsq_eq : ∑ j, ∑ k, (Real.sqrt (T j k) - Real.sqrt (Q j k)) ^ 2 = 0 :=
      le_antisymm (h0 ▸ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_ge j k)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (Real.sqrt (T j k) - Real.sqrt (Q j k))).1 hsq_eq
    ext j k
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sq_nonneg (Real.sqrt (T j k') - Real.sqrt (Q j k'))).1
      (hrow j (Finset.mem_univ j)) k (Finset.mem_univ k)
    have hsqrt : Real.sqrt (T j k) = Real.sqrt (Q j k) := sub_eq_zero.1 (sq_eq_zero_iff.1 hjk)
    have hsq : Real.sqrt (T j k) ^ 2 = Real.sqrt (Q j k) ^ 2 := congrArg (· ^ 2) hsqrt
    rwa [Real.sq_sqrt (hT.1 j k), Real.sq_sqrt (hQ_nn j k)] at hsq
  · intro hTQ; subst hTQ; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hQeq : primalScaling μ Φ u v j k = Q j k := rfl
    rw [hQeq]; simp

/-- **Multiplicative primal-dual optimality for KL-regularized subproblems**: if `(u*, v*)`
minimizes `dualObj a b μ Φ`, then `T* = primalScaling μ Φ u* v*` lies in
`Matrix.sparseTransportPolytope S a b`, has finite `klDiv T* Xprev`, achieves zero duality gap,
and is the unique minimizer of `T ↦ matInner C T + μ * (klDiv T Xprev).toReal`. -/
theorem klScaling_mem_and_isMinOn_of_isMinOn {S : Finset (Fin m × Fin n)}
    {a : Fin m → ℝ} {b : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (C : Matrix (Fin m) (Fin n) ℝ) {Xprev : Matrix (Fin m) (Fin n) ℝ}
    (hXprev_nn : ∀ j k, 0 ≤ Xprev j k) (hXprev_supp : ∀ j k, (j, k) ∉ S → Xprev j k = 0)
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hmin : IsMinOn (Function.uncurry (dualObj a b μ (Matrix.of fun j k ↦
      if (j, k) ∈ S then Real.exp (-C j k / μ) * Xprev j k else 0))) Set.univ (u, v)) :
    let Φ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j k ↦
      if (j, k) ∈ S then Real.exp (-C j k / μ) * Xprev j k else 0
    let T := primalScaling μ Φ u v
    T ∈ Matrix.sparseTransportPolytope S a b ∧ klDiv T Xprev ≠ ⊤ ∧
      matInner C T + μ * (klDiv T Xprev).toReal =
        -dualObj a b μ Φ u v + μ * ∑ j, ∑ k, Xprev j k ∧
      (∀ X ∈ Matrix.sparseTransportPolytope S a b, klDiv X Xprev ≠ ⊤ →
        matInner C T + μ * (klDiv T Xprev).toReal ≤
          matInner C X + μ * (klDiv X Xprev).toReal) ∧
      (∀ X ∈ Matrix.sparseTransportPolytope S a b, klDiv X Xprev ≠ ⊤ →
        matInner C X + μ * (klDiv X Xprev).toReal ≤
          matInner C T + μ * (klDiv T Xprev).toReal → X = T) := by
  intro Φ T
  have hT_nn : ∀ j k, 0 ≤ T j k := fun j k ↦
    primalScaling_nonneg μ (fun j' k' ↦ by
      by_cases hjk : (j', k') ∈ S <;>
        simp [Φ, hjk, mul_nonneg (Real.exp_pos _).le (hXprev_nn j' k')]) u v j k
  have hT_marg : Matrix.HasMarginals T a b := primalScaling_hasMarginals_of_isMinOn hμ.ne' Φ hmin
  have hT_supp_S : ∀ j k, (j, k) ∉ S → T j k = 0 := fun j k hjk ↦ by
    simp [T, primalScaling_apply, Φ, hjk]
  have hT_mem : T ∈ Matrix.sparseTransportPolytope S a b := ⟨hT_nn, hT_marg, hT_supp_S⟩
  have hT_fin : klDiv T Xprev ≠ ⊤ := (klDiv_ne_top_iff hT_nn).2 fun j k h0 ↦ by
    by_cases hjk : (j, k) ∈ S
    · simp [T, primalScaling_apply, Φ, hjk, h0]
    · exact hT_supp_S j k hjk
  have hgap := (klPrimal_add_dualObj_eq_zero_iff hμ C hXprev_nn hXprev_supp u v hT_mem hT_fin).2 rfl
  refine ⟨hT_mem, hT_fin, by linarith, fun X hX hXfin ↦ ?_, fun X hX hXfin hXle ↦ ?_⟩
  · linarith [neg_dualObj_sub_le_klPrimal hμ C hXprev_nn hXprev_supp u v hX hXfin]
  · have hweak := neg_dualObj_sub_le_klPrimal hμ C hXprev_nn hXprev_supp u v hX hXfin
    exact (klPrimal_add_dualObj_eq_zero_iff hμ C hXprev_nn hXprev_supp u v hX hXfin).1 (by linarith)

end DualityAndKernels

end Papers.arxiv_2306_16763
