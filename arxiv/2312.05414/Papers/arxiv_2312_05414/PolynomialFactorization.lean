module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Polynomial.EventualStability
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2312_05414.GasketIsing
public import Papers.arxiv_2312_05414.InverseBranchDynamics

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial Representation and Factorization of the Partition Function

Formalization of Sections 1.4 and 3 of Shaosong Liu, *Fisher Zeros and its Critical Behavior for
the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v2`), under standard Lean axioms.

We define the integer polynomial sequences $\tilde{U}_n, \tilde{V}_n, M_n \in \mathbb{Z}[X]$
satisfying $y^{3^n} U_n(y) = \tilde{U}_n(y^4)$, $y^{3^n} V_n(y) = \tilde{V}_n(y^4)$, and
$y^{3^n} Z_n(y) = 2 M_n(y^4)$, establish the renormalization recurrence
$M_{n+1}(x) = M_n(f(x)) ((x + 1)(x + 3))^{3^n}$ for $f(x) = (x^2 - x + 4)/(x + 3)$, introduce
the conjugated polynomials $T_n(z)$ with $g(z) = z^2 + z$ and $\phi(x) = 4/(x - 1)$, derive the
product factorization of $T_n$ and the conjugation identity linking $M_n$ and $T_n$, and deduce
that each $M_n$ is monic of degree $3^n$ with $2^{3^n} \mid M_n(2X + 1)$ in $\mathbb{Z}[X]$,
that $Z_n$ has degree $4 \cdot 3^n$ as a rational function of $y$, together with explicit
factorizations for $M_0, M_1, M_2$.

## Main declarations

- `polyUVPair`, `polyUtilde`, `polyVtilde`, `polyM`: integer polynomials
  $\tilde{U}_n, \tilde{V}_n, M_n$.
- `y_pow_mul_partialPartitionU_eq`, `y_pow_mul_partialPartitionV_eq`,
  `y_pow_mul_partitionFun_eq`, `partitionFun_eq_two_mul_polyM_div`: polynomial identities for
  $U_n(y), V_n(y), Z_n(y)$ at $y \ne 0$.
- `polyM_recurrence`: renormalization recurrence $M_{n+1}(x) = M_n(f(x))((x+1)(x+3))^{3^n}$
  for $x \ne -3$.
- `polyG`, `evalG`, `polyT`, `polyT_factorization`, `aeval_polyT_eq_prod`: conjugated polynomial
  sequence $T_n(z)$ and its product factorization.
- `mobiusPhi`, `mobiusPhiInv`, `evalG_mobiusPhi`, `polyT_monic`, `natDegree_polyT`,
  `aeval_polyM_eq_polyT_comp_mobiusPhi`: semiconjugacy $g \circ \phi = \phi \circ f$, degree and
  monicity of $T_n$, and relation between $M_n(x)$ and $T_n(\phi(x))$.
- `polyM_monic`, `natDegree_polyM`, `two_pow_dvd_polyM_comp_two_X_add_one`,
  `ratPartitionFun`, `natDegree_ratPartitionFun`, `evalP1_ratPartitionFun_finite`,
  `polyM_zero`, `polyM_one`, `polyM_two`: monicity, degree, coefficient divisibility of
  $M_n(2X + 1)$, rational-function degree $4 \cdot 3^n$ of $Z_n$, and initial factorizations.

## Source correspondence

- Section 1.4 (Theorem 1.2, eq. (1.2)): `polyUtilde`,
  `polyVtilde`, `polyM`, `y_pow_mul_partialPartitionU_eq`, `y_pow_mul_partialPartitionV_eq`,
  `y_pow_mul_partitionFun_eq`, `partitionFun_eq_two_mul_polyM_div`, `polyM_recurrence`.
- Section 1.4 (Corollary 1.3): `polyM_monic`, `natDegree_polyM`,
  `two_pow_dvd_polyM_comp_two_X_add_one`, `ratPartitionFun`, `natDegree_ratPartitionFun`,
  `evalP1_ratPartitionFun_finite`.
- Section 1.4 (eq. (1.3)): `polyM_zero`, `polyM_one`,
  `polyM_two`.
- Section 3 (Definition 3.1): `polyG`, `evalG`, `polyT`.
- Section 3 (Theorem 3.2): `polyT_factorization`, `aeval_polyT_eq_prod`.
- Section 3 (Theorem 3.3, eq. (3.1)): `mobiusPhi`, `mobiusPhiInv`,
  `evalG_mobiusPhi`, `polyT_monic`, `natDegree_polyT`, `aeval_polyM_eq_polyT_comp_mobiusPhi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05414

open Polynomial

/-! ### Polynomial Representation of $U_n, V_n, Z_n$ and Recurrence for $M_n$ -/

/-- Coupled recursive pair $(\tilde{U}_n, \tilde{V}_n) \in \mathbb{Z}[X] \times \mathbb{Z}[X]$. -/
@[expose] noncomputable def polyUVPair : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X, 1)
  | n + 1 =>
    let (u, v) := polyUVPair n
    (u ^ 3 + 3 * u * v ^ 2 + 4 * v ^ 3, u ^ 2 * v + 4 * u * v ^ 2 + 3 * v ^ 3)

/-- Integer polynomial $\tilde{U}_n \in \mathbb{Z}[X]$ representing $y^{3^n} U_n(y) =
\tilde{U}_n(y^4)$. -/
@[expose] noncomputable def polyUtilde (n : ℕ) : ℤ[X] := (polyUVPair n).1

/-- Integer polynomial $\tilde{V}_n \in \mathbb{Z}[X]$ representing $y^{3^n} V_n(y) =
\tilde{V}_n(y^4)$. -/
@[expose] noncomputable def polyVtilde (n : ℕ) : ℤ[X] := (polyUVPair n).2

@[simp]
theorem polyUtilde_zero : polyUtilde 0 = X := rfl

@[simp]
theorem polyVtilde_zero : polyVtilde 0 = 1 := rfl

/-- Recurrence relation for $\tilde{U}_{n+1}$ in $\mathbb{Z}[X]$. -/
theorem polyUtilde_succ (n : ℕ) :
    polyUtilde (n + 1) =
      polyUtilde n ^ 3 + 3 * polyUtilde n * polyVtilde n ^ 2 + 4 * polyVtilde n ^ 3 := by
  simp [polyUtilde, polyVtilde, polyUVPair]

/-- Recurrence relation for $\tilde{V}_{n+1}$ in $\mathbb{Z}[X]$. -/
theorem polyVtilde_succ (n : ℕ) :
    polyVtilde (n + 1) =
      polyUtilde n ^ 2 * polyVtilde n + 4 * polyUtilde n * polyVtilde n ^ 2 +
        3 * polyVtilde n ^ 3 := by
  simp [polyUtilde, polyVtilde, polyUVPair]

/-- Numerator polynomial $M_n := \tilde{U}_n + 3 \tilde{V}_n \in \mathbb{Z}[X]$ satisfying
$y^{3^n} Z_n(y) = 2 M_n(y^4)$. -/
@[expose] noncomputable def polyM (n : ℕ) : ℤ[X] := polyUtilde n + 3 * polyVtilde n

theorem polyM_def (n : ℕ) : polyM n = polyUtilde n + 3 * polyVtilde n := rfl

private lemma y_pow_mul_partialPartitionUV_eq (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    y ^ (3 ^ n) * partialPartitionU n y = Polynomial.aeval (y ^ 4) (polyUtilde n) ∧
      y ^ (3 ^ n) * partialPartitionV n y = Polynomial.aeval (y ^ 4) (polyVtilde n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_one, partialPartitionU_zero, partialPartitionV_zero, polyUtilde_zero,
      polyVtilde_zero, aeval_X, aeval_one]
    have h3 : y ^ (3 : ℤ) = y ^ 3 := zpow_ofNat y 3
    have hm1 : y ^ (-1 : ℤ) = y⁻¹ := zpow_neg_one y
    rw [h3, hm1]
    exact ⟨by ring, mul_inv_cancel₀ hy⟩
  | succ n ih =>
    obtain ⟨ihU, ihV⟩ := ih
    have hpow : y ^ (3 ^ (n + 1)) = (y ^ (3 ^ n)) ^ 3 := by
      rw [pow_succ, pow_mul]
    constructor
    · simp only [hpow, partialPartitionU_succ, polyUtilde_succ, map_add, map_mul, map_pow,
        map_ofNat, ← ihU, ← ihV]
      ring
    · simp only [hpow, partialPartitionV_succ, polyVtilde_succ, map_add, map_mul, map_pow,
        map_ofNat, ← ihU, ← ihV]
      ring

/-- Polynomial representation $y^{3^n} U_n(y) = \tilde{U}_n(y^4)$ for $y \ne 0$. -/
theorem y_pow_mul_partialPartitionU_eq (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    y ^ (3 ^ n) * partialPartitionU n y = Polynomial.aeval (y ^ 4) (polyUtilde n) :=
  (y_pow_mul_partialPartitionUV_eq n hy).1

/-- Polynomial representation $y^{3^n} V_n(y) = \tilde{V}_n(y^4)$ for $y \ne 0$. -/
theorem y_pow_mul_partialPartitionV_eq (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    y ^ (3 ^ n) * partialPartitionV n y = Polynomial.aeval (y ^ 4) (polyVtilde n) :=
  (y_pow_mul_partialPartitionUV_eq n hy).2

/-- Polynomial representation $y^{3^n} Z_n(y) = 2 M_n(y^4)$ for $y \ne 0$. -/
theorem y_pow_mul_partitionFun_eq (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    y ^ (3 ^ n) * partitionFun n y = 2 * Polynomial.aeval (y ^ 4) (polyM n) := by
  simp only [partitionFun_eq_two_mul_add_six_mul, polyM_def, map_add, map_mul, map_ofNat,
    ← y_pow_mul_partialPartitionU_eq n hy, ← y_pow_mul_partialPartitionV_eq n hy]
  ring

/-- Expression $Z_n(y) = 2 M_n(y^4) / y^{3^n}$ for $y \ne 0$. -/
theorem partitionFun_eq_two_mul_polyM_div (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    partitionFun n y = 2 * Polynomial.aeval (y ^ 4) (polyM n) / y ^ (3 ^ n) := by
  rw [eq_div_iff (pow_ne_zero _ hy), mul_comm, y_pow_mul_partitionFun_eq n hy]

private lemma aeval_polyUtilde_succ_factor (n : ℕ) (x : ℂ) :
    Polynomial.aeval x (polyUtilde (n + 1)) =
      (Polynomial.aeval x (polyUtilde n) + Polynomial.aeval x (polyVtilde n)) *
        (Polynomial.aeval x (polyUtilde n) ^ 2 -
          Polynomial.aeval x (polyUtilde n) * Polynomial.aeval x (polyVtilde n) +
          4 * Polynomial.aeval x (polyVtilde n) ^ 2) := by
  simp only [polyUtilde_succ, map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma aeval_polyVtilde_succ_factor (n : ℕ) (x : ℂ) :
    Polynomial.aeval x (polyVtilde (n + 1)) =
      Polynomial.aeval x (polyVtilde n) *
        (Polynomial.aeval x (polyUtilde n) + Polynomial.aeval x (polyVtilde n)) *
        (Polynomial.aeval x (polyUtilde n) + 3 * Polynomial.aeval x (polyVtilde n)) := by
  simp only [polyVtilde_succ, map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma aeval_polyUV_recurrence :
    ∀ (n : ℕ) {x : ℂ}, x ≠ -3 →
      Polynomial.aeval x (polyUtilde (n + 1)) * Polynomial.aeval (ratF x) (polyVtilde n) =
        Polynomial.aeval (ratF x) (polyUtilde n) * Polynomial.aeval x (polyVtilde (n + 1)) ∧
      Polynomial.aeval x (polyVtilde (n + 1)) =
        Polynomial.aeval (ratF x) (polyVtilde n) * ((x + 1) * (x + 3)) ^ (3 ^ n)
  | 0, x, hx => by
    have hx3 : x + 3 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
    have hU1 : Polynomial.aeval x (polyUtilde 1) = (x + 1) * (x ^ 2 - x + 4) := by
      rw [aeval_polyUtilde_succ_factor, polyUtilde_zero, polyVtilde_zero, aeval_X, aeval_one]
      ring
    have hV1 : Polynomial.aeval x (polyVtilde 1) = (x + 1) * (x + 3) := by
      rw [aeval_polyVtilde_succ_factor, polyUtilde_zero, polyVtilde_zero, aeval_X, aeval_one]
      ring
    rw [hU1, hV1, polyUtilde_zero, polyVtilde_zero, aeval_X, aeval_one, pow_zero, pow_one,
      ratF_apply]
    refine ⟨?_, by ring⟩
    field_simp [hx3]
  | n + 1, x, hx => by
    obtain ⟨ihUV, ihV⟩ := aeval_polyUV_recurrence n hx
    set u := Polynomial.aeval x (polyUtilde (n + 1))
    set v := Polynomial.aeval x (polyVtilde (n + 1))
    set u' := Polynomial.aeval (ratF x) (polyUtilde n)
    set v' := Polynomial.aeval (ratF x) (polyVtilde n)
    set P := ((x + 1) * (x + 3)) ^ (3 ^ n)
    have hU2 : Polynomial.aeval x (polyUtilde (n + 2)) = (u + v) * (u ^ 2 - u * v + 4 * v ^ 2) :=
      aeval_polyUtilde_succ_factor (n + 1) x
    have hV2 : Polynomial.aeval x (polyVtilde (n + 2)) = v * (u + v) * (u + 3 * v) :=
      aeval_polyVtilde_succ_factor (n + 1) x
    have hU1f : Polynomial.aeval (ratF x) (polyUtilde (n + 1)) =
        (u' + v') * (u' ^ 2 - u' * v' + 4 * v' ^ 2) :=
      aeval_polyUtilde_succ_factor n (ratF x)
    have hV1f : Polynomial.aeval (ratF x) (polyVtilde (n + 1)) =
        v' * (u' + v') * (u' + 3 * v') :=
      aeval_polyVtilde_succ_factor n (ratF x)
    have hP3 : P ^ 3 = ((x + 1) * (x + 3)) ^ (3 ^ (n + 1)) := by
      dsimp [P]; rw [← pow_mul, ← pow_succ]
    by_cases hv' : v' = 0
    · have hv : v = 0 := by rw [ihV, hv', zero_mul]
      have hV2_zero : Polynomial.aeval x (polyVtilde (n + 2)) = 0 := by rw [hV2, hv]; ring
      have hV1f_zero : Polynomial.aeval (ratF x) (polyVtilde (n + 1)) = 0 := by
        rw [hV1f, hv']; ring
      refine ⟨?_, ?_⟩
      · rw [hV2_zero, hV1f_zero, mul_zero, mul_zero]
      · rw [hV2_zero, hV1f_zero, zero_mul]
    · have hu_eq : u = u' * P := by
        have h1 : u * v' = (u' * P) * v' := by
          calc u * v' = u' * v := ihUV
            _ = u' * (v' * P) := by rw [ihV]
            _ = (u' * P) * v' := by ring
        exact mul_right_cancel₀ hv' h1
      have hU_scale : Polynomial.aeval x (polyUtilde (n + 2)) =
          Polynomial.aeval (ratF x) (polyUtilde (n + 1)) * P ^ 3 := by
        rw [hU2, hU1f, hu_eq, ihV]; ring
      have hV_scale : Polynomial.aeval x (polyVtilde (n + 2)) =
          Polynomial.aeval (ratF x) (polyVtilde (n + 1)) * P ^ 3 := by
        rw [hV2, hV1f, hu_eq, ihV]; ring
      refine ⟨?_, ?_⟩
      · rw [hU_scale, hV_scale]; ring
      · rw [hV_scale, hP3]

private lemma eq_of_eval_eq_real_Ioi (a : ℝ) {P Q : ℂ[X]}
    (h : ∀ t : ℝ, a < t → P.eval (t : ℂ) = Q.eval (t : ℂ)) : P = Q := by
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot (P - Q) ?_
  have hsub : (fun t : ℝ ↦ (t : ℂ)) '' Set.Ioi a ⊆ {z : ℂ | IsRoot (P - Q) z} := by
    rintro _ ⟨t, ht, rfl⟩
    simp [IsRoot, sub_eq_zero.mpr (h t ht)]
  exact (Set.Ioi_infinite a |>.image Complex.ofReal_injective.injOn).mono hsub

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma aeval_polyUV_real_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < Polynomial.aeval t (polyUtilde n) ∧ 0 < Polynomial.aeval t (polyVtilde n) := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    obtain ⟨hU, hV⟩ := ih
    simp only [polyUtilde_succ, polyVtilde_succ, map_add, map_mul, map_pow, map_ofNat]
    exact ⟨by positivity, by positivity⟩

private lemma polyM_recurrence_of_real_gt_one (n : ℕ) {t : ℝ} (ht : 1 < t) :
    Polynomial.aeval (t : ℂ) (polyM (n + 1)) =
      Polynomial.aeval (ratF (t : ℂ)) (polyM n) * (((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n) := by
  have hx3 : (t : ℂ) ≠ -3 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  let tf : ℝ := (t ^ 2 - t + 4) / (t + 3)
  have hrat_eq : ratF (t : ℂ) = (tf : ℂ) := by
    dsimp [tf]; simp
  have htf_gt : 1 < tf := by
    dsimp [tf]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hv_pos : 0 < Polynomial.aeval tf (polyVtilde n) :=
    (aeval_polyUV_real_pos n (by linarith)).2
  have hv_ne : Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n) ≠ 0 := by
    rw [hrat_eq]
    have hcast : Polynomial.aeval (tf : ℂ) (polyVtilde n) =
        ((Polynomial.aeval tf (polyVtilde n) : ℝ) : ℂ) := by
      rw [aeval_def, aeval_def,
        show (algebraMap ℤ ℂ : ℤ →+* ℂ) = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) from
          RingHom.ext fun m ↦ by simp]
      exact (Polynomial.hom_eval₂ (polyVtilde n) (algebraMap ℤ ℝ) (algebraMap ℝ ℂ) tf).symm
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hv_pos.ne'
  obtain ⟨hUV, hV⟩ := aeval_polyUV_recurrence n hx3
  set P := (((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n)
  have hU : Polynomial.aeval (t : ℂ) (polyUtilde (n + 1)) =
      Polynomial.aeval (ratF (t : ℂ)) (polyUtilde n) * P := by
    have h1 : Polynomial.aeval (t : ℂ) (polyUtilde (n + 1)) *
          Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n) =
        (Polynomial.aeval (ratF (t : ℂ)) (polyUtilde n) * P) *
          Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n) := by
      calc Polynomial.aeval (t : ℂ) (polyUtilde (n + 1)) *
              Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n)
          = Polynomial.aeval (ratF (t : ℂ)) (polyUtilde n) *
              Polynomial.aeval (t : ℂ) (polyVtilde (n + 1)) := hUV
        _ = Polynomial.aeval (ratF (t : ℂ)) (polyUtilde n) *
              (Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n) * P) := by rw [hV]
        _ = (Polynomial.aeval (ratF (t : ℂ)) (polyUtilde n) * P) *
              Polynomial.aeval (ratF (t : ℂ)) (polyVtilde n) := by ring
    exact mul_right_cancel₀ hv_ne h1
  simp only [polyM_def, map_add, map_mul, map_ofNat, hU, hV]
  ring

private lemma natDegree_polyM_le_three_pow : ∀ n : ℕ, (polyM n).natDegree ≤ 3 ^ n := by
  have hUV_le : ∀ n : ℕ,
      (polyUtilde n).natDegree ≤ 3 ^ n ∧ (polyVtilde n).natDegree ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hU, hV⟩ := ih
      have h3 : 3 * 3 ^ n = 3 ^ (n + 1) := by ring
      have hc3 : ∀ p : ℤ[X], ((3 : ℤ[X]) * p).natDegree ≤ p.natDegree := fun p ↦ by
        have hC : (3 : ℤ[X]) = C (3 : ℤ) := by simp
        rw [hC]; exact natDegree_C_mul_le 3 p
      have hc4 : ∀ p : ℤ[X], ((4 : ℤ[X]) * p).natDegree ≤ p.natDegree := fun p ↦ by
        have hC : (4 : ℤ[X]) = C (4 : ℤ) := by simp
        rw [hC]; exact natDegree_C_mul_le 4 p
      have hU2 : (polyUtilde n ^ 2).natDegree ≤ 2 * 3 ^ n :=
        le_trans natDegree_pow_le (by omega)
      have hU3 : (polyUtilde n ^ 3).natDegree ≤ 3 ^ (n + 1) :=
        le_trans natDegree_pow_le (by omega)
      have hV2 : (polyVtilde n ^ 2).natDegree ≤ 2 * 3 ^ n :=
        le_trans natDegree_pow_le (by omega)
      have hV3 : (polyVtilde n ^ 3).natDegree ≤ 3 ^ (n + 1) :=
        le_trans natDegree_pow_le (by omega)
      have hUV2 : (3 * polyUtilde n * polyVtilde n ^ 2).natDegree ≤ 3 ^ (n + 1) :=
        le_trans natDegree_mul_le (by have := hc3 (polyUtilde n); omega)
      have h4V3 : (4 * polyVtilde n ^ 3).natDegree ≤ 3 ^ (n + 1) :=
        le_trans (hc4 _) hV3
      have hU2V : (polyUtilde n ^ 2 * polyVtilde n).natDegree ≤ 3 ^ (n + 1) :=
        le_trans natDegree_mul_le (by omega)
      have h4UV2 : (4 * polyUtilde n * polyVtilde n ^ 2).natDegree ≤ 3 ^ (n + 1) :=
        le_trans natDegree_mul_le (by have := hc4 (polyUtilde n); omega)
      have h3V3 : (3 * polyVtilde n ^ 3).natDegree ≤ 3 ^ (n + 1) :=
        le_trans (hc3 _) hV3
      refine ⟨?_, ?_⟩
      · rw [polyUtilde_succ]
        exact le_trans (natDegree_add_le _ _)
          (max_le (le_trans (natDegree_add_le _ _) (max_le hU3 hUV2)) h4V3)
      · rw [polyVtilde_succ]
        exact le_trans (natDegree_add_le _ _)
          (max_le (le_trans (natDegree_add_le _ _) (max_le hU2V h4UV2)) h3V3)
  intro n
  obtain ⟨hU, hV⟩ := hUV_le n
  have hc3 : ((3 : ℤ[X]) * polyVtilde n).natDegree ≤ (polyVtilde n).natDegree := by
    have hC : (3 : ℤ[X]) = C (3 : ℤ) := by simp
    rw [hC]; exact natDegree_C_mul_le 3 _
  rw [polyM_def]
  exact le_trans (natDegree_add_le _ _) (max_le hU (le_trans hc3 hV))

/-- Renormalization recurrence $M_{n+1}(x) = M_n(f(x)) ((x + 1)(x + 3))^{3^n}$ for $x \ne -3$. -/
theorem polyM_recurrence (n : ℕ) {x : ℂ} (hx : x ≠ -3) :
    Polynomial.aeval x (polyM (n + 1)) =
      Polynomial.aeval (ratF x) (polyM n) * ((x + 1) * (x + 3)) ^ (3 ^ n) := by
  let Plhs : ℂ[X] := (X + 3) ^ (3 ^ n) * (polyM (n + 1)).map (algebraMap ℤ ℂ)
  let Prhs : ℂ[X] :=
    ((X + 1) * (X + 3)) ^ (3 ^ n) *
      ∑ i ∈ Finset.range (3 ^ n + 1),
        C (((polyM n).coeff i : ℤ) : ℂ) * (X ^ 2 - X + 4) ^ i * (X + 3) ^ (3 ^ n - i)
  have hM_exp : ∀ z : ℂ, z ≠ -3 →
      (z + 3) ^ (3 ^ n) * Polynomial.aeval (ratF z) (polyM n) =
        ∑ i ∈ Finset.range (3 ^ n + 1),
          (((polyM n).coeff i : ℤ) : ℂ) * (z ^ 2 - z + 4) ^ i * (z + 3) ^ (3 ^ n - i) := by
    intro z hz3
    have hzadd3 : z + 3 ≠ 0 := fun h ↦ hz3 (eq_neg_of_add_eq_zero_left h)
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_polyM_le_three_pow n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hile : i ≤ 3 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ratF_apply, div_pow, zsmul_eq_mul]
    have hpow_split : (z + 3) ^ (3 ^ n) = (z + 3) ^ (3 ^ n - i) * (z + 3) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hile]
    rw [hpow_split]
    field_simp [pow_ne_zero i hzadd3]
  have hpoly_eq : Plhs = Prhs := by
    refine eq_of_eval_eq_real_Ioi 1 fun t ht ↦ ?_
    have hz3 : (t : ℂ) ≠ -3 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre; linarith
    have hlhs : Plhs.eval (t : ℂ) =
        ((t : ℂ) + 3) ^ (3 ^ n) * Polynomial.aeval (t : ℂ) (polyM (n + 1)) := by
      dsimp [Plhs]; rw [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_map]; rfl
    have hrhs : Prhs.eval (t : ℂ) =
        (((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n) *
          (((t : ℂ) + 3) ^ (3 ^ n) * Polynomial.aeval (ratF (t : ℂ)) (polyM n)) := by
      rw [hM_exp (t : ℂ) hz3]
      dsimp [Prhs]
      simp [eval_finset_sum_poly]
    rw [hlhs, hrhs, polyM_recurrence_of_real_gt_one n ht]
    ring
  have hat_x := congr_arg (fun P : ℂ[X] ↦ P.eval x) hpoly_eq
  have hadd3 : x + 3 ≠ 0 := fun h ↦ hx (eq_neg_of_add_eq_zero_left h)
  have hlhs_x : Plhs.eval x = (x + 3) ^ (3 ^ n) * Polynomial.aeval x (polyM (n + 1)) := by
    dsimp [Plhs]; rw [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_map]; rfl
  have hrhs_x : Prhs.eval x =
      ((x + 1) * (x + 3)) ^ (3 ^ n) *
        ((x + 3) ^ (3 ^ n) * Polynomial.aeval (ratF x) (polyM n)) := by
    rw [hM_exp x hx]
    dsimp [Prhs]
    simp [eval_finset_sum_poly]
  rw [hlhs_x, hrhs_x] at hat_x
  have hmul_eq :
      Polynomial.aeval x (polyM (n + 1)) * (x + 3) ^ (3 ^ n) =
        (Polynomial.aeval (ratF x) (polyM n) * ((x + 1) * (x + 3)) ^ (3 ^ n)) *
          (x + 3) ^ (3 ^ n) := by
    linear_combination hat_x
  exact mul_right_cancel₀ (pow_ne_zero _ hadd3) hmul_eq

/-! ### Conjugated Polynomials $T_n(z)$ and Product Factorization -/

/-- Auxiliary quadratic polynomial $g(z) := z^2 + z \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def polyG : ℤ[X] := X ^ 2 + X

theorem polyG_def : polyG = X ^ 2 + X := rfl

/-- Complex evaluation $g(z) = z^2 + z$ of `polyG`. -/
@[expose] def evalG (z : ℂ) : ℂ := z ^ 2 + z

theorem evalG_def (z : ℂ) : evalG z = z ^ 2 + z := rfl

@[simp, grind =]
theorem evalG_apply (z : ℂ) : evalG z = z ^ 2 + z := rfl

@[simp]
theorem aeval_polyG (z : ℂ) : Polynomial.aeval z polyG = evalG z := by
  simp [polyG_def]

/-- Conjugated polynomial sequence $T_n \in \mathbb{Z}[X]$ defined recursively by $T_0(z) = z + 1$
and $T_{n+1}(z) = (z + 2)^{3^n} T_n(g(z))$. -/
@[expose] noncomputable def polyT : ℕ → ℤ[X]
  | 0 => X + 1
  | n + 1 => (X + 2) ^ (3 ^ n) * (polyT n).comp polyG

@[simp]
theorem polyT_zero : polyT 0 = X + 1 := rfl

/-- Recursive step $T_{n+1} = (X + 2)^{3^n} (T_n \circ g)$ in $\mathbb{Z}[X]$. -/
theorem polyT_succ (n : ℕ) :
    polyT (n + 1) = (X + 2) ^ (3 ^ n) * (polyT n).comp polyG := rfl

private lemma iterate_comp_polyG_comp (j : ℕ) :
    (polyG.comp^[j] X).comp polyG = polyG.comp^[j + 1] X := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (polyG.comp^[j + 1] X).comp polyG
        = (polyG.comp (polyG.comp^[j] X)).comp polyG := by
          rw [Function.iterate_succ_apply' polyG.comp j X]
      _ = polyG.comp ((polyG.comp^[j] X).comp polyG) := Polynomial.comp_assoc _ _ _
      _ = polyG.comp (polyG.comp^[j + 1] X) := by rw [ih]
      _ = polyG.comp^[j + 1 + 1] X := by
          rw [← Function.iterate_succ_apply' polyG.comp (j + 1) X]

private lemma aeval_iterate_comp_polyG (j : ℕ) (z : ℂ) :
    Polynomial.aeval z (polyG.comp^[j] X) = evalG^[j] z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aeval_comp, ih, aeval_polyG]

/-- Product factorization
$T_n(z) = (g^{\circ n}(z) + 1) \prod_{j=0}^{n-1} (g^{\circ j}(z) + 2)^{3^{n-j-1}}$ in
$\mathbb{Z}[X]$. -/
theorem polyT_factorization (n : ℕ) :
    polyT n =
      ((polyG.comp^[n] X) + 1) *
        ∏ j ∈ Finset.range n, ((polyG.comp^[j] X) + 2) ^ (3 ^ (n - j - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyT_succ, ih, mul_comp, add_comp, one_comp, iterate_comp_polyG_comp, prod_comp]
    have hprod_step :
        (∏ j ∈ Finset.range n, (((polyG.comp^[j] X) + 2) ^ (3 ^ (n - j - 1))).comp polyG) =
          ∏ j ∈ Finset.range n, ((polyG.comp^[j + 1] X) + 2) ^ (3 ^ (n + 1 - (j + 1) - 1)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_comp, add_comp, iterate_comp_polyG_comp,
        show n + 1 - (j + 1) - 1 = n - j - 1 by omega]
      simp
    rw [hprod_step, Finset.prod_range_succ'
      (fun j ↦ ((polyG.comp^[j] X) + 2) ^ (3 ^ (n + 1 - j - 1))) n]
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, Nat.add_sub_cancel]
    ring

/-- Evaluated product factorization of $T_n(z)$ at $z \in \mathbb{C}$. -/
theorem aeval_polyT_eq_prod (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (polyT n) =
      (evalG^[n] z + 1) * ∏ j ∈ Finset.range n, (evalG^[j] z + 2) ^ (3 ^ (n - j - 1)) := by
  rw [polyT_factorization, map_mul, map_add, map_one, map_prod, aeval_iterate_comp_polyG]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_pow, map_add, map_ofNat, aeval_iterate_comp_polyG]

/-! ### Möbius Conjugacy $\phi$, Monicity, Degrees, and Relation Between $M_n$ and $T_n$ -/

/-- Möbius transformation $\phi(x) := \frac{4}{x - 1}$ conjugating $f$ to $g$. -/
@[expose] noncomputable def mobiusPhi (x : ℂ) : ℂ := 4 / (x - 1)

theorem mobiusPhi_def (x : ℂ) : mobiusPhi x = 4 / (x - 1) := rfl

@[simp, grind =]
theorem mobiusPhi_apply (x : ℂ) : mobiusPhi x = 4 / (x - 1) := rfl

/-- Inverse Möbius transformation $\phi^{-1}(z) := \frac{z + 4}{z}$. -/
@[expose] noncomputable def mobiusPhiInv (z : ℂ) : ℂ := (z + 4) / z

theorem mobiusPhiInv_def (z : ℂ) : mobiusPhiInv z = (z + 4) / z := rfl

@[simp, grind =]
theorem mobiusPhiInv_apply (z : ℂ) : mobiusPhiInv z = (z + 4) / z := rfl

/-- Left inverse property $\phi^{-1}(\phi(x)) = x$ for $x \ne 1$. -/
theorem mobiusPhiInv_mobiusPhi {x : ℂ} (hx : x ≠ 1) : mobiusPhiInv (mobiusPhi x) = x := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [mobiusPhiInv_apply, mobiusPhi_apply]
  field_simp [hx1]
  ring

/-- Right inverse property $\phi(\phi^{-1}(z)) = z$ for $z \ne 0$. -/
theorem mobiusPhi_mobiusPhiInv {z : ℂ} (hz : z ≠ 0) : mobiusPhi (mobiusPhiInv z) = z := by
  simp only [mobiusPhi_apply, mobiusPhiInv_apply]
  field_simp [hz]
  ring

/-- Non-vanishing of $\phi(x)$ for $x \ne 1$. -/
theorem mobiusPhi_ne_zero {x : ℂ} (hx : x ≠ 1) : mobiusPhi x ≠ 0 := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [mobiusPhi_apply]
  exact div_ne_zero (by norm_num) hx1

/-- Semiconjugacy $g(\phi(x)) = \phi(f(x))$ for $x \notin \{1, -3\}$. -/
theorem evalG_mobiusPhi {x : ℂ} (hx1 : x ≠ 1) (hx3 : x ≠ -3) :
    evalG (mobiusPhi x) = mobiusPhi (ratF x) := by
  have hsub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hadd3 : x + 3 ≠ 0 := fun h ↦ hx3 (eq_neg_of_add_eq_zero_left h)
  simp only [evalG_apply, mobiusPhi_apply, ratF_apply]
  have hrat_sub : (x ^ 2 - x + 4) / (x + 3) - 1 = (x - 1) ^ 2 / (x + 3) := by
    field_simp [hadd3]; ring
  rw [hrat_sub]
  field_simp
  ring

private lemma polyG_monic_and_natDegree : polyG.Monic ∧ polyG.natDegree = 2 := by
  have hm : polyG.Monic := by
    rw [polyG_def]
    exact (monic_X_pow 2).add_of_left (by simp)
  have hd : polyG.natDegree = 2 := by
    rw [polyG_def, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  exact ⟨hm, hd⟩

private lemma polyT_monic_and_natDegree (n : ℕ) :
    (polyT n).Monic ∧ (polyT n).natDegree = 3 ^ n := by
  obtain ⟨hgM, hgD⟩ := polyG_monic_and_natDegree
  induction n with
  | zero =>
    rw [polyT_zero, pow_zero]
    exact ⟨monic_X_add_C 1, natDegree_X_add_C 1⟩
  | succ n ih =>
    obtain ⟨ihM, ihD⟩ := ih
    have hX2 : (X + 2 : ℤ[X]) = X + C (2 : ℤ) := by simp
    have h1M : ((X + 2 : ℤ[X]) ^ (3 ^ n)).Monic := by
      rw [hX2]; exact (monic_X_add_C (2 : ℤ)).pow (3 ^ n)
    have h1D : ((X + 2 : ℤ[X]) ^ (3 ^ n)).natDegree = 3 ^ n := by
      rw [natDegree_pow, hX2, natDegree_X_add_C, mul_one]
    have h2M : ((polyT n).comp polyG).Monic := ihM.comp hgM (by omega)
    have h2D : ((polyT n).comp polyG).natDegree = 3 ^ n * 2 := by
      rw [natDegree_comp, ihD, hgD]
    rw [polyT_succ]
    refine ⟨h1M.mul h2M, ?_⟩
    rw [natDegree_mul h1M.ne_zero h2M.ne_zero, h1D, h2D]
    ring

/-- Every $T_n \in \mathbb{Z}[X]$ is monic. -/
theorem polyT_monic (n : ℕ) : (polyT n).Monic :=
  (polyT_monic_and_natDegree n).1

/-- Every $T_n \in \mathbb{Z}[X]$ has degree $3^n$. -/
theorem natDegree_polyT (n : ℕ) : (polyT n).natDegree = 3 ^ n :=
  (polyT_monic_and_natDegree n).2

private lemma two_dvd_three_pow_add_one (n : ℕ) : 2 ∣ 3 ^ (n + 1) + 1 := by
  have hodd : Odd (3 ^ (n + 1)) := Odd.pow (by decide)
  rcases hodd with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

private lemma aeval_polyM_eq_polyT_comp_mobiusPhi_of_real_gt_one (n : ℕ) {t : ℝ} (ht : 1 < t) :
    Polynomial.aeval (t : ℂ) (polyM n) =
      ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (mobiusPhi (t : ℂ)) ^ (3 ^ n)) *
        Polynomial.aeval (mobiusPhi (t : ℂ)) (polyT n) := by
  induction n generalizing t with
  | zero =>
    have hx1 : (t : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt ht)
    have hsub1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hphi : mobiusPhi (t : ℂ) ≠ 0 := mobiusPhi_ne_zero hx1
    simp only [polyM_def, polyUtilde_zero, polyVtilde_zero, polyT_zero, map_add, map_mul,
      map_ofNat, map_one, aeval_X, pow_zero, pow_one, Nat.reduceAdd, Nat.reduceDiv, mobiusPhi_apply]
    field_simp [hsub1, hphi]
    ring
  | succ n ih =>
    have hx1 : (t : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt ht)
    have hx3 : (t : ℂ) ≠ -3 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre; linarith
    have hsub1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hx1
    let tf : ℝ := (t ^ 2 - t + 4) / (t + 3)
    have hrat_eq : ratF (t : ℂ) = (tf : ℂ) := by
      dsimp [tf]; simp
    have htf_gt : 1 < tf := by
      dsimp [tf]; rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hf1 : ratF (t : ℂ) ≠ 1 := by rw [hrat_eq]; exact_mod_cast (ne_of_gt htf_gt)
    have hpow2 :
        (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) * (2 : ℂ) ^ (3 ^ (n + 1)) =
          (2 : ℂ) ^ ((3 ^ (n + 2) + 1) / 2) := by
      rw [← pow_add]
      congr 1
      have hdvd := two_dvd_three_pow_add_one n
      have h3 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by ring
      omega
    have hih := ih htf_gt
    rw [← hrat_eq] at hih
    rw [polyM_recurrence_of_real_gt_one n ht, hih, ← evalG_mobiusPhi hx1 hx3, polyT_succ, map_mul,
      map_pow, map_add, map_ofNat, aeval_X, aeval_comp, aeval_polyG]
    have hphi_f : mobiusPhi (ratF (t : ℂ)) = evalG (mobiusPhi (t : ℂ)) :=
      (evalG_mobiusPhi hx1 hx3).symm
    have hphi_f_ne : evalG (mobiusPhi (t : ℂ)) ≠ 0 := hphi_f ▸ mobiusPhi_ne_zero hf1
    have hphi_ne : mobiusPhi (t : ℂ) ≠ 0 := mobiusPhi_ne_zero hx1
    have hfactor :
        (((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n) / (evalG (mobiusPhi (t : ℂ))) ^ (3 ^ n) =
          (2 : ℂ) ^ (3 ^ (n + 1)) * (mobiusPhi (t : ℂ) + 2) ^ (3 ^ n) /
            (mobiusPhi (t : ℂ)) ^ (3 ^ (n + 1)) := by
      rw [← div_pow]
      have hbase :
          (((t : ℂ) + 1) * ((t : ℂ) + 3)) / evalG (mobiusPhi (t : ℂ)) =
            8 * (mobiusPhi (t : ℂ) + 2) / (mobiusPhi (t : ℂ)) ^ 3 := by
        rw [div_eq_div_iff hphi_f_ne (pow_ne_zero 3 hphi_ne)]
        simp only [evalG_apply, mobiusPhi_apply]
        field_simp [hsub1]
        ring
      rw [hbase, div_pow, mul_pow, ← pow_mul, show (8 : ℂ) = 2 ^ 3 by norm_num, ← pow_mul,
        show 3 * 3 ^ n = 3 ^ (n + 1) by ring]
    calc ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (evalG (mobiusPhi (t : ℂ))) ^ (3 ^ n)) *
            Polynomial.aeval (evalG (mobiusPhi (t : ℂ))) (polyT n) *
            (((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n)
        = (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
            ((((t : ℂ) + 1) * ((t : ℂ) + 3)) ^ (3 ^ n) / (evalG (mobiusPhi (t : ℂ))) ^ (3 ^ n)) *
            Polynomial.aeval (evalG (mobiusPhi (t : ℂ))) (polyT n) := by ring
      _ = (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
            ((2 : ℂ) ^ (3 ^ (n + 1)) * (mobiusPhi (t : ℂ) + 2) ^ (3 ^ n) /
              (mobiusPhi (t : ℂ)) ^ (3 ^ (n + 1))) *
            Polynomial.aeval (evalG (mobiusPhi (t : ℂ))) (polyT n) := by rw [hfactor]
      _ = (((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) * (2 : ℂ) ^ (3 ^ (n + 1))) /
            (mobiusPhi (t : ℂ)) ^ (3 ^ (n + 1))) *
            ((mobiusPhi (t : ℂ) + 2) ^ (3 ^ n) *
              Polynomial.aeval (evalG (mobiusPhi (t : ℂ))) (polyT n)) := by ring
      _ = ((2 : ℂ) ^ ((3 ^ (n + 2) + 1) / 2) / (mobiusPhi (t : ℂ)) ^ (3 ^ (n + 1))) *
            ((mobiusPhi (t : ℂ) + 2) ^ (3 ^ n) *
              Polynomial.aeval (evalG (mobiusPhi (t : ℂ))) (polyT n)) := by rw [hpow2]

/-- Relation $M_n(x) = \frac{2^{(3^{n+1}+1)/2}}{\phi(x)^{3^n}} T_n(\phi(x))$ for all
$n \in \mathbb{N}$ and $x \ne 1$. -/
theorem aeval_polyM_eq_polyT_comp_mobiusPhi (n : ℕ) {x : ℂ} (hx : x ≠ 1) :
    Polynomial.aeval x (polyM n) =
      ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (mobiusPhi x) ^ (3 ^ n)) *
        Polynomial.aeval (mobiusPhi x) (polyT n) := by
  let Plhs : ℂ[X] := C ((4 : ℂ) ^ (3 ^ n)) * (polyM n).map (algebraMap ℤ ℂ)
  let Prhs : ℂ[X] :=
    C ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2)) *
      ∑ i ∈ Finset.range (3 ^ n + 1),
        C (((polyT n).coeff i : ℤ) : ℂ) * C ((4 : ℂ) ^ i) * (X - 1) ^ (3 ^ n - i)
  have hT_exp : ∀ z : ℂ, z ≠ 1 →
      (z - 1) ^ (3 ^ n) * Polynomial.aeval (mobiusPhi z) (polyT n) =
        ∑ i ∈ Finset.range (3 ^ n + 1),
          (((polyT n).coeff i : ℤ) : ℂ) * (4 : ℂ) ^ i * (z - 1) ^ (3 ^ n - i) := by
    intro z hz1
    have hzsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_polyT n).le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hile : i ≤ 3 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mobiusPhi_apply, div_pow, zsmul_eq_mul]
    have hpow_split : (z - 1) ^ (3 ^ n) = (z - 1) ^ (3 ^ n - i) * (z - 1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hile]
    rw [hpow_split]
    field_simp [pow_ne_zero i hzsub1]
  have hpoly_eq : Plhs = Prhs := by
    refine eq_of_eval_eq_real_Ioi 1 fun t ht ↦ ?_
    have hz1 : (t : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt ht)
    have hzsub1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hphi : mobiusPhi (t : ℂ) ≠ 0 := mobiusPhi_ne_zero hz1
    have hrel := aeval_polyM_eq_polyT_comp_mobiusPhi_of_real_gt_one n ht
    have h4_mul : (4 : ℂ) ^ (3 ^ n) = (mobiusPhi (t : ℂ)) ^ (3 ^ n) * ((t : ℂ) - 1) ^ (3 ^ n) := by
      rw [mobiusPhi_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hzsub1)]
    have hlhs_z : Plhs.eval (t : ℂ) = (4 : ℂ) ^ (3 ^ n) * Polynomial.aeval (t : ℂ) (polyM n) := by
      dsimp [Plhs]; rw [eval_mul, eval_C, eval_map]; rfl
    rw [hlhs_z, hrel, h4_mul]
    have hcancel :
        (mobiusPhi (t : ℂ)) ^ (3 ^ n) * ((t : ℂ) - 1) ^ (3 ^ n) *
            ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (mobiusPhi (t : ℂ)) ^ (3 ^ n) *
              Polynomial.aeval (mobiusPhi (t : ℂ)) (polyT n)) =
          (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
            (((t : ℂ) - 1) ^ (3 ^ n) * Polynomial.aeval (mobiusPhi (t : ℂ)) (polyT n)) := by
      field_simp [pow_ne_zero _ hphi]
    rw [hcancel, hT_exp (t : ℂ) hz1]
    dsimp [Prhs]
    rw [eval_mul, eval_C, eval_finset_sum_poly]
    simp [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  have hat_x := congr_arg (fun P : ℂ[X] ↦ P.eval x) hpoly_eq
  have hsubx : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hphix : mobiusPhi x ≠ 0 := mobiusPhi_ne_zero hx
  have h4_mulx : (4 : ℂ) ^ (3 ^ n) = (mobiusPhi x) ^ (3 ^ n) * (x - 1) ^ (3 ^ n) := by
    rw [mobiusPhi_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hsubx)]
  have hlhs_x : Plhs.eval x = (4 : ℂ) ^ (3 ^ n) * Polynomial.aeval x (polyM n) := by
    dsimp [Plhs]; rw [eval_mul, eval_C, eval_map]; rfl
  have hrhs_x :
      Prhs.eval x =
        (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
          ((x - 1) ^ (3 ^ n) * Polynomial.aeval (mobiusPhi x) (polyT n)) := by
    rw [hT_exp x hx]
    dsimp [Prhs]
    rw [eval_mul, eval_C, eval_finset_sum_poly]
    simp [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [hlhs_x, hrhs_x, h4_mulx] at hat_x
  have hmul_eq :
      ((mobiusPhi x) ^ (3 ^ n) * Polynomial.aeval x (polyM n)) * (x - 1) ^ (3 ^ n) =
        ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) * Polynomial.aeval (mobiusPhi x) (polyT n)) *
          (x - 1) ^ (3 ^ n) := by
    linear_combination hat_x
  have hcancel_x := mul_right_cancel₀ (pow_ne_zero _ hsubx) hmul_eq
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hphix)]
  linear_combination hcancel_x

/-! ### Monicity, Degree, Coefficient Divisibility, and Initial Factorizations of $M_n$ -/

private lemma natDegree_three_mul_le (p : ℤ[X]) : ((3 : ℤ[X]) * p).natDegree ≤ p.natDegree := by
  have hC : (3 : ℤ[X]) = C (3 : ℤ) := by simp
  rw [hC]
  exact natDegree_C_mul_le 3 p

private lemma natDegree_four_mul_le (p : ℤ[X]) : ((4 : ℤ[X]) * p).natDegree ≤ p.natDegree := by
  have hC : (4 : ℤ[X]) = C (4 : ℤ) := by simp
  rw [hC]
  exact natDegree_C_mul_le 4 p

private lemma polyUV_monic_and_natDegree (n : ℕ) :
    (polyUtilde n).Monic ∧ (polyUtilde n).natDegree = 3 ^ n ∧
      (polyVtilde n).natDegree < 3 ^ n := by
  induction n with
  | zero =>
    rw [polyUtilde_zero, polyVtilde_zero, pow_zero]
    exact ⟨monic_X, natDegree_X, by simp⟩
  | succ n ih =>
    obtain ⟨hUM, hUD, hVD⟩ := ih
    have hU3M : (polyUtilde n ^ 3).Monic := hUM.pow 3
    have hU3D : (polyUtilde n ^ 3).natDegree = 3 ^ (n + 1) := by
      rw [natDegree_pow, hUD, pow_succ]; ring
    have hV2D : (polyVtilde n ^ 2).natDegree ≤ 2 * (polyVtilde n).natDegree :=
      natDegree_pow_le
    have hV3D : (polyVtilde n ^ 3).natDegree ≤ 3 * (polyVtilde n).natDegree :=
      natDegree_pow_le
    have hterm2 : (3 * polyUtilde n * polyVtilde n ^ 2).natDegree < 3 ^ (n + 1) := by
      calc (3 * polyUtilde n * polyVtilde n ^ 2).natDegree
          ≤ (3 * polyUtilde n).natDegree + (polyVtilde n ^ 2).natDegree := natDegree_mul_le
        _ ≤ (polyUtilde n).natDegree + 2 * (polyVtilde n).natDegree := by
            have h3 := natDegree_three_mul_le (polyUtilde n)
            omega
        _ < 3 ^ (n + 1) := by rw [hUD, pow_succ]; omega
    have hterm3 : (4 * polyVtilde n ^ 3).natDegree < 3 ^ (n + 1) := by
      calc (4 * polyVtilde n ^ 3).natDegree
          ≤ (polyVtilde n ^ 3).natDegree := natDegree_four_mul_le _
        _ ≤ 3 * (polyVtilde n).natDegree := hV3D
        _ < 3 ^ (n + 1) := by rw [pow_succ]; omega
    have htailU : (3 * polyUtilde n * polyVtilde n ^ 2 + 4 * polyVtilde n ^ 3).natDegree <
        3 ^ (n + 1) :=
      lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hterm2 hterm3)
    have hUsuccM : (polyUtilde (n + 1)).Monic := by
      rw [polyUtilde_succ, add_assoc]
      exact hU3M.add_of_left (degree_lt_degree (by omega))
    have hUsuccD : (polyUtilde (n + 1)).natDegree = 3 ^ (n + 1) := by
      rw [polyUtilde_succ, add_assoc, natDegree_add_eq_left_of_natDegree_lt] <;> omega
    have hv1 : (polyUtilde n ^ 2 * polyVtilde n).natDegree < 3 ^ (n + 1) := by
      calc (polyUtilde n ^ 2 * polyVtilde n).natDegree
          ≤ (polyUtilde n ^ 2).natDegree + (polyVtilde n).natDegree := natDegree_mul_le
        _ ≤ 2 * (polyUtilde n).natDegree + (polyVtilde n).natDegree := by
            have h := natDegree_pow_le (p := polyUtilde n) (n := 2)
            omega
        _ < 3 ^ (n + 1) := by rw [hUD, pow_succ]; omega
    have hv2 : (4 * polyUtilde n * polyVtilde n ^ 2).natDegree < 3 ^ (n + 1) := by
      calc (4 * polyUtilde n * polyVtilde n ^ 2).natDegree
          ≤ (4 * polyUtilde n).natDegree + (polyVtilde n ^ 2).natDegree := natDegree_mul_le
        _ ≤ (polyUtilde n).natDegree + 2 * (polyVtilde n).natDegree := by
            have h4 := natDegree_four_mul_le (polyUtilde n)
            omega
        _ < 3 ^ (n + 1) := by rw [hUD, pow_succ]; omega
    have hv3 : (3 * polyVtilde n ^ 3).natDegree < 3 ^ (n + 1) := by
      calc (3 * polyVtilde n ^ 3).natDegree
          ≤ (polyVtilde n ^ 3).natDegree := natDegree_three_mul_le _
        _ ≤ 3 * (polyVtilde n).natDegree := hV3D
        _ < 3 ^ (n + 1) := by rw [pow_succ]; omega
    have hVsuccD : (polyVtilde (n + 1)).natDegree < 3 ^ (n + 1) := by
      rw [polyVtilde_succ]
      exact lt_of_le_of_lt (natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hv1 hv2)) hv3)
    exact ⟨hUsuccM, hUsuccD, hVsuccD⟩

/-- Every $M_n \in \mathbb{Z}[X]$ is monic. -/
theorem polyM_monic (n : ℕ) : (polyM n).Monic := by
  obtain ⟨hUM, hUD, hVD⟩ := polyUV_monic_and_natDegree n
  rw [polyM_def]
  refine hUM.add_of_left (degree_lt_degree ?_)
  calc (3 * polyVtilde n).natDegree
      ≤ (polyVtilde n).natDegree := natDegree_three_mul_le _
    _ < (polyUtilde n).natDegree := by omega

/-- Every $M_n \in \mathbb{Z}[X]$ has degree $3^n$. -/
theorem natDegree_polyM (n : ℕ) : (polyM n).natDegree = 3 ^ n := by
  obtain ⟨_, hUD, hVD⟩ := polyUV_monic_and_natDegree n
  rw [polyM_def, natDegree_add_eq_left_of_natDegree_lt]
  · exact hUD
  · calc (3 * polyVtilde n).natDegree
        ≤ (polyVtilde n).natDegree := natDegree_three_mul_le _
      _ < (polyUtilde n).natDegree := by omega

private noncomputable def clearedPolyP : ℕ → ℤ[X]
  | 0 => 2
  | j + 1 => clearedPolyP j ^ 2 + X ^ (2 ^ j) * clearedPolyP j

private lemma two_dvd_clearedPolyP : ∀ j : ℕ, (2 : ℤ[X]) ∣ clearedPolyP j
  | 0 => ⟨1, by simp [clearedPolyP]⟩
  | j + 1 => by
    obtain ⟨Q, hQ⟩ := two_dvd_clearedPolyP j
    refine ⟨(2 : ℤ[X]) * Q ^ 2 + X ^ (2 ^ j) * Q, ?_⟩
    simp only [clearedPolyP, hQ]
    ring

private lemma aeval_clearedPolyP (j : ℕ) {x : ℂ} (hx : x ≠ 0) :
    Polynomial.aeval x (clearedPolyP j) = x ^ (2 ^ j) * evalG^[j] (2 / x) := by
  induction j with
  | zero =>
    simp only [clearedPolyP, map_ofNat, pow_zero, pow_one, Function.iterate_zero, id_eq]
    field_simp [hx]
  | succ j ih =>
    simp only [clearedPolyP, map_add, map_pow, map_mul, aeval_X, ih, Function.iterate_succ_apply',
      evalG_apply]
    have h2pow : x ^ (2 ^ (j + 1)) = (x ^ (2 ^ j)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [h2pow]
    ring

private lemma pow_three_eq_two_pow_add_sum (n : ℕ) :
    3 ^ n = 2 ^ n + ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n - 1 = 0 by omega, pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n + 1 - j - 1) =
          3 * ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hexp : n + 1 - j - 1 = (n - j - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

private lemma sum_three_pow_eq (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, 3 ^ (n - j - 1) = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n - 1 = 0 by omega, pow_zero]
    have hshift :
        ∑ j ∈ Finset.range n, 3 ^ (n + 1 - j - 1) =
          3 * ∑ j ∈ Finset.range n, 3 ^ (n - j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hexp : n + 1 - j - 1 = (n - j - 1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

/-- Coefficient divisibility: $2^{3^n}$ divides $M_n(2X + 1)$ in $\mathbb{Z}[X]$. -/
theorem two_pow_dvd_polyM_comp_two_X_add_one (n : ℕ) :
    ∃ Q : ℤ[X], (polyM n).comp (2 * X + 1) = (2 : ℤ[X]) ^ (3 ^ n) * Q := by
  have hfactor_exists :
      ∀ j : ℕ, ∃ R : ℤ[X], clearedPolyP j + 2 * X ^ (2 ^ j) = 2 * R := by
    intro j
    obtain ⟨Q, hQ⟩ := two_dvd_clearedPolyP j
    exact ⟨Q + X ^ (2 ^ j), by rw [hQ]; ring⟩
  choose R hR using hfactor_exists
  let Q0 : ℤ[X] := (clearedPolyP n + X ^ (2 ^ n)) * ∏ j ∈ Finset.range n, R j ^ (3 ^ (n - j - 1))
  refine ⟨Q0, ?_⟩
  have hprod_two :
      ∏ j ∈ Finset.range n, (clearedPolyP j + 2 * X ^ (2 ^ j)) ^ (3 ^ (n - j - 1)) =
        (2 : ℤ[X]) ^ (∑ j ∈ Finset.range n, 3 ^ (n - j - 1)) *
          ∏ j ∈ Finset.range n, R j ^ (3 ^ (n - j - 1)) := by
    simp_rw [hR, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hid_eval :
      ∀ x : ℂ, x ≠ 0 →
        Polynomial.aeval x ((polyM n).comp (2 * X + 1)) =
          Polynomial.aeval x ((2 : ℤ[X]) ^ (3 ^ n) * Q0) := by
    intro x hx
    have hx21 : (2 * x + 1) ≠ 1 := by
      intro h
      have h2x : 2 * x = 0 := by linear_combination h
      exact hx ((mul_eq_zero.mp h2x).resolve_left (by norm_num))
    have hphi : mobiusPhi (2 * x + 1) = 2 / x := by
      simp only [mobiusPhi_apply]
      field_simp [hx]
      ring
    have haeval_lhs :
        Polynomial.aeval x ((polyM n).comp (2 * X + 1)) =
          (2 : ℂ) ^ ((3 ^ n + 1) / 2) * x ^ (3 ^ n) *
            ((evalG^[n] (2 / x) + 1) *
              ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1))) := by
      rw [aeval_comp, map_add, map_mul, map_ofNat, aeval_X, map_one,
        aeval_polyM_eq_polyT_comp_mobiusPhi n hx21, aeval_polyT_eq_prod, hphi, div_pow]
      have hpow2_sub :
          (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (2 : ℂ) ^ (3 ^ n) =
            (2 : ℂ) ^ ((3 ^ n + 1) / 2) := by
        rw [div_eq_iff (pow_ne_zero _ (by norm_num)), ← pow_add]
        congr 1
        have hdvd := two_dvd_three_pow_add_one n
        have hodd : Odd (3 ^ n) := Odd.pow (by decide)
        rcases hodd with ⟨k, hk⟩
        have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
        omega
      calc ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / ((2 : ℂ) ^ (3 ^ n) / x ^ (3 ^ n))) *
              ((evalG^[n] (2 / x) + 1) *
                ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1)))
          = ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (2 : ℂ) ^ (3 ^ n)) * x ^ (3 ^ n) *
              ((evalG^[n] (2 / x) + 1) *
                ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1))) := by
            field_simp [pow_ne_zero _ hx]
        _ = (2 : ℂ) ^ ((3 ^ n + 1) / 2) * x ^ (3 ^ n) *
              ((evalG^[n] (2 / x) + 1) *
                ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1))) := by
            rw [hpow2_sub]
    have hx_split :
        x ^ (3 ^ n) =
          x ^ (2 ^ n) * ∏ j ∈ Finset.range n, (x ^ (2 ^ j)) ^ (3 ^ (n - j - 1)) := by
      conv_lhs => rw [pow_three_eq_two_pow_add_sum n]
      rw [pow_add]
      congr 1
      simp_rw [← pow_mul]
      rw [← Finset.prod_pow_eq_pow_sum]
    have h_inside :
        x ^ (3 ^ n) *
            ((evalG^[n] (2 / x) + 1) *
              ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1))) =
          Polynomial.aeval x
            ((clearedPolyP n + X ^ (2 ^ n)) *
              ∏ j ∈ Finset.range n, (clearedPolyP j + 2 * X ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) := by
      rw [hx_split, map_mul, map_add, map_pow, aeval_X, aeval_clearedPolyP n hx, map_prod]
      have h1 : x ^ (2 ^ n) * (evalG^[n] (2 / x) + 1) =
          x ^ (2 ^ n) * evalG^[n] (2 / x) + x ^ (2 ^ n) := by ring
      have h2 :
          (∏ j ∈ Finset.range n, (x ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) *
              ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1)) =
            ∏ j ∈ Finset.range n,
              Polynomial.aeval x ((clearedPolyP j + 2 * X ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← mul_pow, map_pow, map_add, map_mul, map_ofNat, map_pow, aeval_X,
          aeval_clearedPolyP j hx]
        ring
      calc (x ^ (2 ^ n) * ∏ j ∈ Finset.range n, (x ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) *
              ((evalG^[n] (2 / x) + 1) *
                ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1)))
          = (x ^ (2 ^ n) * (evalG^[n] (2 / x) + 1)) *
              ((∏ j ∈ Finset.range n, (x ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) *
                ∏ j ∈ Finset.range n, (evalG^[j] (2 / x) + 2) ^ (3 ^ (n - j - 1))) := by ring
        _ = (x ^ (2 ^ n) * evalG^[n] (2 / x) + x ^ (2 ^ n)) *
              ∏ j ∈ Finset.range n,
                Polynomial.aeval x ((clearedPolyP j + 2 * X ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) := by
            rw [h1, h2]
    have hpoly_alg :
        (2 : ℤ[X]) ^ (3 ^ n) * Q0 =
          (2 : ℤ[X]) ^ ((3 ^ n + 1) / 2) *
            ((clearedPolyP n + X ^ (2 ^ n)) *
              ∏ j ∈ Finset.range n, (clearedPolyP j + 2 * X ^ (2 ^ j)) ^ (3 ^ (n - j - 1))) := by
      dsimp [Q0]
      rw [hprod_two]
      have hpow2_eq :
          (2 : ℤ[X]) ^ (3 ^ n) =
            (2 : ℤ[X]) ^ ((3 ^ n + 1) / 2) *
              (2 : ℤ[X]) ^ (∑ j ∈ Finset.range n, 3 ^ (n - j - 1)) := by
        rw [← pow_add]
        congr 1
        have hsum := sum_three_pow_eq n
        have hodd : Odd (3 ^ n) := Odd.pow (by decide)
        rcases hodd with ⟨k, hk⟩
        omega
      rw [hpow2_eq]
      ring
    rw [haeval_lhs, mul_assoc, h_inside, hpoly_alg, map_mul, map_mul, map_mul, map_pow, map_ofNat]
  have hmap_eq :
      ((polyM n).comp (2 * X + 1)).map (algebraMap ℤ ℂ) =
        ((2 : ℤ[X]) ^ (3 ^ n) * Q0).map (algebraMap ℤ ℂ) := by
    refine eq_of_eval_eq_real_Ioi 0 fun t ht ↦ ?_
    rw [eval_map, eval_map]
    exact hid_eval (t : ℂ) (by exact_mod_cast (ne_of_gt ht))
  exact Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective hmap_eq

/-- Explicit expression $M_0(X) = X + 3$. -/
theorem polyM_zero : polyM 0 = X + 3 := by
  simp [polyM_def, polyUtilde_zero, polyVtilde_zero]

/-- Explicit factorization $M_1(X) = (X^2 + 2X + 13)(X + 1)$. -/
theorem polyM_one : polyM 1 = (X ^ 2 + 2 * X + 13) * (X + 1) := by
  simp only [polyM_def, polyUtilde_succ, polyVtilde_succ, polyUtilde_zero, polyVtilde_zero]
  ring

/-- Explicit factorization $M_2(X) = (X^4 + 26X^2 + 72X + 157)(X^2 + 7)(X + 1)^3$. -/
theorem polyM_two :
    polyM 2 = (X ^ 4 + 26 * X ^ 2 + 72 * X + 157) * (X ^ 2 + 7) * (X + 1) ^ 3 := by
  simp only [polyM_def, polyUtilde_succ, polyVtilde_succ, polyUtilde_zero, polyVtilde_zero]
  ring

/-- Rational function representation $Z_n(y) = 2 M_n(y^4) / y^{3^n} \in K(X)$
(Corollary 1.3). -/
@[expose] noncomputable def ratPartitionFun (K : Type*) [Field K] (n : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (2 * ((polyM n).map (algebraMap ℤ K)).comp (X ^ 4)) /
    algebraMap K[X] (RatFunc K) (X ^ (3 ^ n))

theorem ratPartitionFun_def (K : Type*) [Field K] (n : ℕ) :
    ratPartitionFun K n =
      algebraMap K[X] (RatFunc K) (2 * ((polyM n).map (algebraMap ℤ K)).comp (X ^ 4)) /
        algebraMap K[X] (RatFunc K) (X ^ (3 ^ n)) := rfl

private lemma polyUV_eval_zero (n : ℕ) :
    0 ≤ (polyUtilde n).eval 0 ∧ 0 < (polyVtilde n).eval 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hU, hV⟩ := ih
    simp only [polyUtilde_succ, polyVtilde_succ, eval_add, eval_mul, eval_pow, eval_ofNat]
    exact ⟨by positivity, by positivity⟩

private lemma polyM_eval_zero_pos (n : ℕ) : 0 < (polyM n).eval 0 := by
  obtain ⟨hU, hV⟩ := polyUV_eval_zero n
  rw [polyM_def, eval_add, eval_mul, eval_ofNat]
  linarith

private lemma isCoprime_of_eval_zero_ne_zero {K : Type*} [Field K] {p : K[X]}
    (hp : p.eval 0 ≠ 0) : IsCoprime p X := by
  have hroot : (p - C (p.eval 0)).IsRoot 0 := by simp
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rw [C_0, sub_zero] at hq
  refine ⟨C (p.eval 0)⁻¹, -C (p.eval 0)⁻¹ * q, ?_⟩
  have hp_eq : p = C (p.eval 0) + X * q := by linear_combination hq
  calc C (p.eval 0)⁻¹ * p + (-C (p.eval 0)⁻¹ * q) * X
      = C (p.eval 0)⁻¹ * (C (p.eval 0) + X * q) - C (p.eval 0)⁻¹ * q * X := by
          rw [← hp_eq]; ring
    _ = C ((p.eval 0)⁻¹ * p.eval 0) := by rw [map_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hp, map_one]

/-- The degree of $Z_n$ as a rational function in $K(X)$ ($\mathrm{char}(K) = 0$) is $4 \cdot 3^n$
(Corollary 1.3). -/
theorem natDegree_ratPartitionFun (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (ratPartitionFun K n).natDegree = 4 * 3 ^ n := by
  let numP : K[X] := 2 * ((polyM n).map (algebraMap ℤ K)).comp (X ^ 4)
  let denQ : K[X] := X ^ (3 ^ n)
  have hM_deg : ((polyM n).map (algebraMap ℤ K)).natDegree = 3 ^ n := by
    rw [Polynomial.Monic.natDegree_map (polyM_monic n) (algebraMap ℤ K), natDegree_polyM]
  have hcomp_deg : (((polyM n).map (algebraMap ℤ K)).comp (X ^ 4)).natDegree = 4 * 3 ^ n := by
    rw [natDegree_comp, hM_deg, natDegree_X_pow, mul_comm]
  have hnum_deg : numP.natDegree = 4 * 3 ^ n := by
    change (2 * ((polyM n).map (algebraMap ℤ K)).comp (X ^ 4)).natDegree = 4 * 3 ^ n
    rw [show (2 : K[X]) = C (2 : K) from (map_ofNat C 2).symm,
      natDegree_C_mul (two_ne_zero (α := K)), hcomp_deg]
  have hden_deg : denQ.natDegree = 3 ^ n := natDegree_X_pow (3 ^ n)
  have hden_ne : denQ ≠ 0 := pow_ne_zero _ X_ne_zero
  have hnum_eval0 : numP.eval 0 ≠ 0 := by
    dsimp [numP]
    simp only [eval_mul, eval_ofNat, eval_comp, eval_pow, eval_X]
    rw [show (0 : K) ^ 4 = 0 by norm_num, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_zero_eq_eval_zero]
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (polyM_eval_zero_pos n).ne')
  have hcop : IsCoprime numP denQ := (isCoprime_of_eval_zero_ne_zero hnum_eval0).pow_right
  rw [ratPartitionFun_def, RatFunc.natDegree_div_of_isCoprime hcop hden_ne, hnum_deg, hden_deg]
  omega

/-- Projective evaluation of `ratPartitionFun ℂ n` at any $y \ne 0$ recovers $Z_n(y)$
(Corollary 1.3). -/
theorem evalP1_ratPartitionFun_finite (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    (ratPartitionFun ℂ n).evalP1 ℂ (P1.finite y) = P1.finite (partitionFun n y) := by
  let φ := ratPartitionFun ℂ n
  let numP : ℂ[X] := 2 * ((polyM n).map (algebraMap ℤ ℂ)).comp (X ^ 4)
  let denQ : ℂ[X] := X ^ (3 ^ n)
  have hdenQ_ne : denQ ≠ 0 := pow_ne_zero _ X_ne_zero
  have hrel : φ.num * denQ = numP * φ.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hdenQ_ne).mpr rfl
  have hdvd : φ.denom ∣ denQ := RatFunc.denom_div_dvd numP denQ
  have hdenQ_eval : denQ.eval y ≠ 0 := by
    dsimp [denQ]; simpa using pow_ne_zero (3 ^ n) hy
  have hdenom_eval : φ.denom.eval y ≠ 0 := by
    intro h0
    rcases hdvd with ⟨q, hq⟩
    have hq_eval := congr_arg (fun p : ℂ[X] ↦ p.eval y) hq
    simp only [eval_mul, h0, zero_mul] at hq_eval
    exact hdenQ_eval hq_eval
  have hval_eq : φ.num.eval y / φ.denom.eval y = partitionFun n y := by
    have hrel_eval := congr_arg (fun p : ℂ[X] ↦ p.eval y) hrel
    simp only [eval_mul] at hrel_eval
    have hnum_eval : numP.eval y = 2 * Polynomial.aeval (y ^ 4) (polyM n) := by
      dsimp [numP]
      simp only [eval_mul, eval_ofNat, eval_comp, eval_pow, eval_X, eval_map]
      rfl
    have hden_eval : denQ.eval y = y ^ (3 ^ n) := by dsimp [denQ]; simp
    rw [div_eq_iff hdenom_eval, partitionFun_eq_two_mul_polyM_div n hy]
    apply mul_right_cancel₀ (pow_ne_zero (3 ^ n) hy)
    calc φ.num.eval y * y ^ (3 ^ n)
        = φ.num.eval y * denQ.eval y := by rw [hden_eval]
      _ = numP.eval y * φ.denom.eval y := hrel_eval
      _ = (2 * Polynomial.aeval (y ^ 4) (polyM n)) * φ.denom.eval y := by rw [hnum_eval]
      _ = (2 * Polynomial.aeval (y ^ 4) (polyM n) / y ^ (3 ^ n)) *
            φ.denom.eval y * y ^ (3 ^ n) := by
          field_simp [pow_ne_zero (3 ^ n) hy]
  have hnum_deg : φ.num.natDegree ≤ φ.natDegree := le_max_left _ _
  have hden_deg : φ.denom.natDegree ≤ φ.natDegree := le_max_right _ _
  have hae1 : Polynomial.aeval y φ.num = φ.num.eval y := by rw [aeval_def]; rfl
  have hae2 : Polynomial.aeval y φ.denom = φ.denom.eval y := by rw [aeval_def]; rfl
  rw [RatFunc.evalP1_def, Polynomial.evalP1_finite hnum_deg hden_deg, hae1, hae2,
    P1.mkHom_of_ne_zero _ hdenom_eval, hval_eq]

end Papers.arxiv_2312_05414
