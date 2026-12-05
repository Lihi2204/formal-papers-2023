/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_01085.BargmannGalilei

/-!
# Bargmann--Galilei Casimir Invariants, Energy Decomposition, and Spinful Schrödinger Realization

This module formalizes Section 1B (lines 80--106) of S. V. Talalov,
*The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*
(`arXiv:2309.01085`), constructing the three Casimir invariants of the centrally extended Galilei
(Bargmann) Lie algebra $\widetilde{\mathfrak{g}}_3$, proving their universal and unit-central
centrality, establishing the Galilean energy decomposition, and realizing
$\widetilde{\mathfrak{g}}_3$ faithfully on three-component polynomial wavefunctions where all three
Casimirs act as simultaneous non-zero scalars without quotient rings or narrowing hypotheses.

## Main declarations

* **Homogeneous universal Casimir invariants**:
  * `univSpin`, `opB_mul_univSpin_eq`, `opP_mul_univSpin_eq`, `opH_mul_univSpin_eq`,
    `opM_mul_univSpin_sub`: homogeneous Galilean spin vector and its enveloping-algebra commutation
    relations.
  * `univCasimirC1`, `univCasimirC2`, `univCasimirC3`, `mem_center_univCasimirC1`,
    `mem_center_univCasimirC2`, `mem_center_univCasimirC3`: homogeneous Casimir invariants and
    their membership in `Subalgebra.center ℝ (BargmannEnveloping μ₀)`.
* **Unit-central Casimir operators and Galilean energy decomposition**:
  * `intrinsicSpin`, `casimirC1`, `casimirC2`, `casimirC3`: unit-central spin and Casimir elements
    in `BargmannEnveloping μ₀`.
  * `opH_eq_kinetic_add_casimirC3`, `galileanEnergy`, `galileanEnergy_eq_sum_sq`: operator and
    Euclidean momentum energy decompositions for `\label{E_general}`.
  * `lift_intrinsicSpin_eq_lift_univSpin`, `lift_casimirC1_eq_smul_one`,
    `lift_casimirC2_eq_lift_univCasimirC2`, `lift_casimirC3_eq_lift_univCasimirC3`,
    `commute_lift_casimirC1`, `commute_lift_casimirC2`, `commute_lift_casimirC3`: agreement with
    homogeneous Casimirs and centrality in every unit-central Bargmann representation over any
    associative `ℝ`-algebra.
* **Faithful infinite-dimensional spinful Schrödinger representation**:
  * `spinSchrodingerRep`, `spinSchrodingerRep_genI`, `spinSchrodingerRep_injective`,
    `not_module_finite_spinWaveSpace`: faithful unit-central Lie representation on
    `Fin 3 → MvPolynomial (Fin 3) ℝ`.
  * `lift_spinSchrodingerRep_casimirC1`, `lift_spinSchrodingerRep_casimirC2`,
    `lift_spinSchrodingerRep_casimirC3`, `casimirC1_ne_zero`, `univCasimirC1_ne_zero`,
    `casimirC2_ne_zero`, `univCasimirC2_ne_zero`, `casimirC3_ne_zero`, `univCasimirC3_ne_zero`,
    `spinSchrodingerRep_casimir_nontrivial`: scalar evaluations
    $(\mu_0 \cdot 1, -2 \cdot 1, c_3 \cdot 1)$ and joint non-vanishing.

## Source correspondence

* `Talalov_oct24.tex`, Section 1, lines 80--86:
  Casimir operators $\hat{C}_1, \hat{C}_2, \hat{C}_3$ (`casimirC1`, `casimirC2`, `casimirC3`,
  `univCasimirC1`, `univCasimirC2`, `univCasimirC3`).
* `Talalov_oct24.tex`, Section 1, lines 87--91:
  Galilean energy decomposition $E = \frac{1}{2\mu_0} \sum_i \mathbf{p}^2 + \hat{C}_3(j)$
  (`opH_eq_kinetic_add_casimirC3`, `galileanEnergy`, `galileanEnergy_eq_sum_sq`).

## Formalization Notes

None. Note the standard typographical shorthand in `\label{E_general}` (`\sum_{i=x,y,z} {\bf p}^2`
for $\mathbf{p}^2 = \sum_{i=x,y,z} p_i^2$), captured by `galileanEnergy` and
`galileanEnergy_eq_sum_sq`.
-/

public section

namespace Papers.arxiv_2309_01085

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private associative commutator and Weyl--Heisenberg tensor helpers -/

section CommutatorHelpers

private lemma mul_mul_sub_mul_mul {A : Type*} [Ring A] (m x y : A) :
    m * (x * y) - x * y * m = (m * x - x * m) * y + x * (m * y - y * m) := by
  simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]
private lemma mul_sq_sub_sq_mul {A : Type*} [Ring A] (m x : A) :
    m * x ^ 2 - x ^ 2 * m = (m * x - x * m) * x + x * (m * x - x * m) := by
  simpa only [sq] using mul_mul_sub_mul_mul m x x
private lemma mul_sum_sub_sum_mul {A : Type*} [Ring A] {ι : Type*} (s : Finset ι)
    (m : A) (f : ι → A) :
    m * ∑ i ∈ s, f i - (∑ i ∈ s, f i) * m = ∑ i ∈ s, (m * f i - f i * m) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma comm_sum_sq_of_comm {A : Type*} [Ring A] {ι : Type*} (s : Finset ι)
    (m : A) (f : ι → A) (h : ∀ i, m * f i = f i * m) :
    (∑ i ∈ s, (f i) ^ 2) * m = m * ∑ i ∈ s, (f i) ^ 2 := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, mul_assoc, ← h i, ← mul_assoc, ← h i, mul_assoc]

private lemma sum3_rot_right {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ n : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3, f n c a) =
      ∑ a : Fin 3, ∑ c : Fin 3, ∑ n : Fin 3, f n c a := by
  trans ∑ n : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, f n c a
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum3_rot_left {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ a : Fin 3, ∑ c : Fin 3, ∑ i : Fin 3, f a c i) =
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, f a c i := by
  trans ∑ a : Fin 3, ∑ i : Fin 3, ∑ c : Fin 3, f a c i
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

private lemma leviCivita3_cross_coeff (j k a b : Fin 3) :
    ∑ m : Fin 3, (leviCivita3 (R := ℝ) k m b * leviCivita3 a j m +
        leviCivita3 k a m * leviCivita3 b j m) =
      ∑ i : Fin 3, leviCivita3 i j k * leviCivita3 i a b := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ m : Fin 3, leviCivita3 (R := ℝ) k m b * leviCivita3 a j m =
      -∑ m : Fin 3, leviCivita3 m k b * leviCivita3 m a j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [leviCivita3_swap_left m k b, leviCivita3_cyclic m a j, neg_mul]
  have h2 : ∑ m : Fin 3, leviCivita3 (R := ℝ) k a m * leviCivita3 b j m =
      ∑ m : Fin 3, leviCivita3 m k a * leviCivita3 m b j :=
    Finset.sum_congr rfl fun m _ ↦ by rw [leviCivita3_cyclic m k a, leviCivita3_cyclic m b j]
  rw [h1, h2, sum_leviCivita3_mul_leviCivita3, sum_leviCivita3_mul_leviCivita3,
    sum_leviCivita3_mul_leviCivita3, if_congr (eq_comm (a := b) (b := j)) rfl rfl,
    if_congr (eq_comm (a := a) (b := j)) rfl rfl, if_congr (eq_comm (a := b) (b := a)) rfl rfl]
  ring

private lemma mul_cross_sub_of_vec {A : Type*} [Ring A] [Algebra ℝ A] (m p b : Fin 3 → A)
    (hp : ∀ j k, m j * p k - p k * m j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • p i)
    (hb : ∀ j k, m j * b k - b k * m j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • b i)
    (j k : Fin 3) :
    m j * (∑ a : Fin 3, ∑ c : Fin 3, (leviCivita3 k a c : ℝ) • (p a * b c)) -
        (∑ a : Fin 3, ∑ c : Fin 3, (leviCivita3 k a c : ℝ) • (p a * b c)) * m j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) •
        ∑ a : Fin 3, ∑ c : Fin 3, (leviCivita3 i a c : ℝ) • (p a * b c) := by
  rw [mul_sum_sub_sum_mul]
  simp_rw [mul_sum_sub_sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
    mul_mul_sub_mul_mul, hp, hb, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  have hL := sum3_rot_right fun n c a ↦
    (leviCivita3 (R := ℝ) k n c * leviCivita3 a j n) • (p a * b c)
  have hR : (∑ a : Fin 3, ∑ n : Fin 3, ∑ c : Fin 3,
      (leviCivita3 (R := ℝ) k a n * leviCivita3 c j n) • (p a * b c)) =
      ∑ a : Fin 3, ∑ c : Fin 3, ∑ n : Fin 3,
      (leviCivita3 (R := ℝ) k a n * leviCivita3 c j n) • (p a * b c) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hL, hR, ← Finset.sum_add_distrib]
  have hmid : (∑ a : Fin 3, ((∑ c : Fin 3, ∑ n : Fin 3,
      (leviCivita3 (R := ℝ) k n c * leviCivita3 a j n) • (p a * b c)) +
      ∑ c : Fin 3, ∑ n : Fin 3, (leviCivita3 (R := ℝ) k a n * leviCivita3 c j n) • (p a * b c))) =
      ∑ a : Fin 3, ∑ c : Fin 3, ∑ i : Fin 3,
      (leviCivita3 (R := ℝ) i j k * leviCivita3 i a c) • (p a * b c) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [← Finset.sum_add_distrib, ← add_smul, ← Finset.sum_smul,
      leviCivita3_cross_coeff j k a c]
  rw [hmid, sum3_rot_left]

private lemma mul_sum_sq_eq_of_vec {A : Type*} [Ring A] [Algebra ℝ A] (m v : Fin 3 → A)
    (hv : ∀ j k, m j * v k - v k * m j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • v i)
    (j : Fin 3) :
    m j * ∑ k : Fin 3, (v k) ^ 2 = (∑ k : Fin 3, (v k) ^ 2) * m j := by
  rw [← sub_eq_zero, mul_sum_sub_sum_mul]
  simp_rw [mul_sq_sub_sq_mul, hv, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  have hcyc : ∀ k i : Fin 3,
      (leviCivita3 i j k : ℝ) • (v i * v k + v k * v i) =
        (leviCivita3 j k i : ℝ) • (v k * v i + v i * v k) := fun k i ↦ by
    rw [leviCivita3_cyclic i j k, add_comm]
  simp_rw [hcyc]
  exact sum_leviCivita3_smul_symm j fun k i ↦ add_comm (v k * v i) (v i * v k)

private lemma boost_mul_cross_sub {A : Type*} [Ring A] [Algebra ℝ A] (p b : Fin 3 → A) (z : A)
    (hb : ∀ j k, b j * b k = b k * b j)
    (hbp : ∀ j k, b j * p k - p k * b j = if j = k then -z else 0)
    (hzb : ∀ k, z * b k = b k * z) (l i : Fin 3) :
    b l * (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) -
        (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) * b l =
      ∑ k : Fin 3, (leviCivita3 k l i : ℝ) • (b k * z) := by
  rw [mul_sum_sub_sum_mul]
  have hterm : ∀ j : Fin 3, b l * (∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) -
      (∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) * b l =
      if j = l then ∑ k : Fin 3, (leviCivita3 k l i : ℝ) • (b k * z) else 0 := fun j ↦ by
    rw [mul_sum_sub_sum_mul]
    simp_rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, mul_mul_sub_mul_mul,
      hb l, sub_self, mul_zero, add_zero, hbp l j]
    rcases eq_or_ne j l with rfl | hjl
    · simp only [↓reduceIte, neg_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hzb k, smul_neg, ← neg_smul, leviCivita3_swap_outer k j i, neg_neg]
    · simp [Ne.symm hjl, hjl]
  simp_rw [hterm]; simp

private lemma mom_mul_cross_sub {A : Type*} [Ring A] [Algebra ℝ A] (p b : Fin 3 → A) (z : A)
    (hp : ∀ j k, p j * p k = p k * p j)
    (hpb : ∀ k j, p k * b j - b j * p k = if k = j then z else 0) (l i : Fin 3) :
    p l * (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) -
        (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (p j * b k)) * p l =
      ∑ j : Fin 3, (leviCivita3 j l i : ℝ) • (p j * z) := by
  rw [mul_sum_sub_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum_sub_sum_mul]
  have hterm : ∀ k : Fin 3, p l * ((leviCivita3 i j k : ℝ) • (p j * b k)) -
      (leviCivita3 i j k : ℝ) • (p j * b k) * p l =
      if k = l then (leviCivita3 j l i : ℝ) • (p j * z) else 0 := fun k ↦ by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, mul_mul_sub_mul_mul,
      hp l j, sub_self, zero_mul, zero_add, hpb l k]
    rcases eq_or_ne k l with rfl | hkl <;>
      [simp [leviCivita3_cyclic_right j k i]; simp [Ne.symm hkl, hkl]]
  simp_rw [hterm]; simp

private lemma boost_mul_sum_sq_sub {A : Type*} [Ring A] [Algebra ℝ A] (p b : Fin 3 → A) (z : A)
    (hbp : ∀ j k, b j * p k - p k * b j = if j = k then -z else 0)
    (hzp : ∀ k, z * p k = p k * z) (j : Fin 3) :
    b j * ∑ i : Fin 3, (p i) ^ 2 - (∑ i : Fin 3, (p i) ^ 2) * b j = (-2 : ℝ) • (p j * z) := by
  rw [mul_sum_sub_sum_mul]
  have hterm : ∀ i : Fin 3, b j * (p i) ^ 2 - (p i) ^ 2 * b j =
      if i = j then (-2 : ℝ) • (p j * z) else 0 := fun i ↦ by
    rw [mul_sq_sub_sq_mul, hbp j i]
    rcases eq_or_ne i j with rfl | hij <;>
      [simp only [↓reduceIte, neg_mul, mul_neg, hzp i, neg_smul, two_smul, neg_add];
       simp [Ne.symm hij, hij]]
  simp_rw [hterm]; simp

end CommutatorHelpers

/-! ### Part 1: Universal homogeneous Casimir invariants in `BargmannEnveloping μ₀` -/

section UniversalCasimir

/-- Homogeneous universal spin vector $\hat{M}_i \hat{I} - \sum_{j,k} \varepsilon_{ijk}
\hat{P}_j \hat{B}_k$ in `BargmannEnveloping μ₀`. -/
noncomputable def univSpin (μ₀ : ℝ) (i : Fin 3) : BargmannEnveloping μ₀ :=
  opM μ₀ i * opI μ₀ -
    ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k)

lemma univSpin_def (μ₀ : ℝ) (i : Fin 3) :
    univSpin μ₀ i = opM μ₀ i * opI μ₀ -
      ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k) := by
  unfold univSpin; rfl

private lemma mul_mul_opI_sub (μ₀ : ℝ) (u v : BargmannEnveloping μ₀) :
    u * (v * opI μ₀) - v * opI μ₀ * u = (u * v - v * u) * opI μ₀ := by
  rw [mul_assoc v, opI_mul_comm u, ← mul_assoc v, ← mul_assoc u, ← sub_mul]

private lemma sub_smul_mul_comm {A : Type*} [Ring A] [Algebra ℝ A] (a b u : A) (r : ℝ)
    (ha : a * u = u * a) (hb : b * u = u * b) :
    (a - r • b) * u = u * (a - r • b) := by
  rw [sub_mul, mul_sub, ha, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hb]

/-- Galilean boost operators commute with `univSpin`:
`opB μ₀ l * univSpin μ₀ i = univSpin μ₀ i * opB μ₀ l`. -/
theorem opB_mul_univSpin_eq (μ₀ : ℝ) (l i : Fin 3) :
    opB μ₀ l * univSpin μ₀ i = univSpin μ₀ i * opB μ₀ l := by
  rw [← sub_eq_zero, univSpin_def, mul_sub, sub_mul, sub_sub_sub_comm,
    mul_mul_opI_sub, opB_mul_opM_sub, Finset.sum_mul]
  simp_rw [Algebra.smul_mul_assoc]
  rw [boost_mul_cross_sub (opP μ₀) (opB μ₀) (opI μ₀) (opB_mul_opB μ₀)
    (opB_mul_opP_sub μ₀) (fun k ↦ opI_mul_comm (opB μ₀ k)) l i, sub_self]

/-- Spatial momentum operators commute with `univSpin`:
`opP μ₀ l * univSpin μ₀ i = univSpin μ₀ i * opP μ₀ l`. -/
theorem opP_mul_univSpin_eq (μ₀ : ℝ) (l i : Fin 3) :
    opP μ₀ l * univSpin μ₀ i = univSpin μ₀ i * opP μ₀ l := by
  rw [← sub_eq_zero, univSpin_def, mul_sub, sub_mul, sub_sub_sub_comm,
    mul_mul_opI_sub, opP_mul_opM_sub, Finset.sum_mul]
  simp_rw [Algebra.smul_mul_assoc]
  rw [mom_mul_cross_sub (opP μ₀) (opB μ₀) (opI μ₀) (opP_mul_opP μ₀)
    (opP_mul_opB_sub μ₀) l i, sub_self]

/-- The Hamiltonian operator commutes with `univSpin`:
`opH μ₀ * univSpin μ₀ i = univSpin μ₀ i * opH μ₀`. -/
theorem opH_mul_univSpin_eq (μ₀ : ℝ) (i : Fin 3) :
    opH μ₀ * univSpin μ₀ i = univSpin μ₀ i * opH μ₀ := by
  rw [← sub_eq_zero, univSpin_def, mul_sub, sub_mul, sub_sub_sub_comm,
    mul_mul_opI_sub, opH_mul_opM, sub_self, zero_mul]
  have hPB :
      opH μ₀ * (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k)) -
          (∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k)) * opH μ₀ =
        (1 / μ₀) • ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opP μ₀ k) := by
    rw [mul_sum_sub_sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum_sub_sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, mul_mul_sub_mul_mul,
      opH_mul_opP, sub_self, zero_mul, zero_add, opH_mul_opB_sub, Algebra.mul_smul_comm, smul_comm]
  rw [hPB, sum_leviCivita3_smul_symm i (opP_mul_opP μ₀), smul_zero, sub_self]

/-- Rotation operators transform `univSpin` as an $\mathfrak{so}(3)$ vector:
`opM μ₀ j * univSpin μ₀ k - univSpin μ₀ k * opM μ₀ j =
  ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • univSpin μ₀ i`. -/
theorem opM_mul_univSpin_sub (μ₀ : ℝ) (j k : Fin 3) :
    opM μ₀ j * univSpin μ₀ k - univSpin μ₀ k * opM μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • univSpin μ₀ i := by
  rw [univSpin_def, mul_sub, sub_mul, sub_sub_sub_comm, mul_mul_opI_sub,
    opM_mul_opM_sub, Finset.sum_mul]
  simp_rw [Algebra.smul_mul_assoc]
  rw [mul_cross_sub_of_vec (opM μ₀) (opP μ₀) (opB μ₀)
    (opM_mul_opP_sub μ₀) (opM_mul_opB_sub μ₀) j k, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, ← univSpin_def]

/-- First universal Casimir invariant $\hat{C}_1^{\mathrm{univ}} = \mu_0 \hat{I}$ in
`BargmannEnveloping μ₀`. -/
noncomputable def univCasimirC1 (μ₀ : ℝ) : BargmannEnveloping μ₀ := μ₀ • opI μ₀

/-- Second universal Casimir invariant
$\hat{C}_2^{\mathrm{univ}} = \sum_i (\hat{S}_i^{\mathrm{univ}})^2$ in `BargmannEnveloping μ₀`. -/
noncomputable def univCasimirC2 (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  ∑ i : Fin 3, (univSpin μ₀ i) ^ 2

/-- Third universal Casimir invariant
$\hat{C}_3^{\mathrm{univ}} = \hat{H} \hat{I} - \frac{1}{2\mu_0} \sum_i \hat{P}_i^2$ in
`BargmannEnveloping μ₀`. -/
noncomputable def univCasimirC3 (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  opH μ₀ * opI μ₀ - (1 / (2 * μ₀)) • ∑ i : Fin 3, (opP μ₀ i) ^ 2

lemma univCasimirC1_def (μ₀ : ℝ) : univCasimirC1 μ₀ = μ₀ • opI μ₀ := by unfold univCasimirC1; rfl

lemma univCasimirC2_def (μ₀ : ℝ) : univCasimirC2 μ₀ = ∑ i : Fin 3, (univSpin μ₀ i) ^ 2 := by
  unfold univCasimirC2; rfl

lemma univCasimirC3_def (μ₀ : ℝ) :
    univCasimirC3 μ₀ = opH μ₀ * opI μ₀ - (1 / (2 * μ₀)) • ∑ i : Fin 3, (opP μ₀ i) ^ 2 := by
  unfold univCasimirC3; rfl

/-- `univCasimirC1 μ₀` belongs to the center `Subalgebra.center ℝ (BargmannEnveloping μ₀)`. -/
theorem mem_center_univCasimirC1 (μ₀ : ℝ) :
    univCasimirC1 μ₀ ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀) :=
  Subalgebra.smul_mem _ (mem_center_opI μ₀) μ₀

/-- `univCasimirC2 μ₀` belongs to the center `Subalgebra.center ℝ (BargmannEnveloping μ₀)`. -/
theorem mem_center_univCasimirC2 (μ₀ : ℝ) :
    univCasimirC2 μ₀ ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀) := by
  rw [mem_center_bargmannEnveloping_iff, univCasimirC2_def]
  exact ⟨fun i ↦ (mul_sum_sq_eq_of_vec (opM μ₀) (univSpin μ₀) (opM_mul_univSpin_sub μ₀) i).symm,
    fun i ↦ comm_sum_sq_of_comm Finset.univ (opB μ₀ i) (univSpin μ₀) (opB_mul_univSpin_eq μ₀ i),
    fun i ↦ comm_sum_sq_of_comm Finset.univ (opP μ₀ i) (univSpin μ₀) (opP_mul_univSpin_eq μ₀ i),
    comm_sum_sq_of_comm Finset.univ (opH μ₀) (univSpin μ₀) (opH_mul_univSpin_eq μ₀)⟩

/-- For non-zero central charge `μ₀ ≠ 0`, `univCasimirC3 μ₀` belongs to the center
`Subalgebra.center ℝ (BargmannEnveloping μ₀)`. -/
theorem mem_center_univCasimirC3 {μ₀ : ℝ} (hμ : μ₀ ≠ 0) :
    univCasimirC3 μ₀ ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀) := by
  rw [mem_center_bargmannEnveloping_iff, univCasimirC3_def]
  refine ⟨fun i ↦ sub_smul_mul_comm _ _ _ _
      (by rw [mul_assoc, opI_mul_comm (opM μ₀ i), ← mul_assoc, opH_mul_opM, mul_assoc])
      (mul_sum_sq_eq_of_vec (opM μ₀) (opP μ₀) (opM_mul_opP_sub μ₀) i).symm,
    fun j ↦ ?_,
    fun i ↦ sub_smul_mul_comm _ _ _ _
      (by rw [mul_assoc, opI_mul_comm (opP μ₀ i), ← mul_assoc, opH_mul_opP, mul_assoc])
      (comm_sum_sq_of_comm Finset.univ (opP μ₀ i) (opP μ₀) (opP_mul_opP μ₀ i)),
    sub_smul_mul_comm _ _ _ _
      (by rw [mul_assoc, opI_mul_comm (opH μ₀)])
      (comm_sum_sq_of_comm Finset.univ (opH μ₀) (opP μ₀) (opH_mul_opP μ₀))⟩
  symm
  rw [← sub_eq_zero, mul_sub, sub_mul, sub_sub_sub_comm, mul_mul_opI_sub, opB_mul_opH_sub,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
    boost_mul_sum_sq_sub (opP μ₀) (opB μ₀) (opI μ₀) (opB_mul_opP_sub μ₀)
      (fun k ↦ opI_mul_comm (opP μ₀ k)) j,
    smul_smul, ← sub_smul]
  have hcoeff : -(1 / μ₀) - 1 / (2 * μ₀) * (-2) = 0 := by field_simp; ring
  rw [hcoeff, zero_smul]

end UniversalCasimir

/-! ### Part 2: Unit-central Casimir operators and Galilean energy decomposition -/

section UnitCentralCasimir

/-- Intrinsic (unit-central) Galilean spin operator
$\hat{M}_i - \sum_{j,k} \varepsilon_{ijk} \hat{P}_j \hat{B}_k$ in `BargmannEnveloping μ₀`. -/
noncomputable def intrinsicSpin (μ₀ : ℝ) (i : Fin 3) : BargmannEnveloping μ₀ :=
  opM μ₀ i - ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k)

/-- First Bargmann--Galilei Casimir operator $\hat{C}_1 = \mu_0 \hat{I}$ in
`BargmannEnveloping μ₀`. -/
noncomputable def casimirC1 (μ₀ : ℝ) : BargmannEnveloping μ₀ := μ₀ • opI μ₀

/-- Second Bargmann--Galilei Casimir operator
$\hat{C}_2 = \sum_i (\hat{M}_i - \sum_{j,k} \varepsilon_{ijk} \hat{P}_j \hat{B}_k)^2$. -/
noncomputable def casimirC2 (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  ∑ i : Fin 3, (intrinsicSpin μ₀ i) ^ 2

/-- Third Bargmann--Galilei (internal energy) Casimir operator
$\hat{C}_3 = \hat{H} - \frac{1}{2\mu_0} \sum_i \hat{P}_i^2$. -/
noncomputable def casimirC3 (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  opH μ₀ - (1 / (2 * μ₀)) • ∑ i : Fin 3, (opP μ₀ i) ^ 2

lemma intrinsicSpin_def (μ₀ : ℝ) (i : Fin 3) :
    intrinsicSpin μ₀ i =
      opM μ₀ i - ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (opP μ₀ j * opB μ₀ k) := by
  unfold intrinsicSpin; rfl
lemma casimirC1_def (μ₀ : ℝ) : casimirC1 μ₀ = μ₀ • opI μ₀ := by unfold casimirC1; rfl
lemma casimirC2_def (μ₀ : ℝ) : casimirC2 μ₀ = ∑ i : Fin 3, (intrinsicSpin μ₀ i) ^ 2 := by
  unfold casimirC2; rfl
lemma casimirC3_def (μ₀ : ℝ) :
    casimirC3 μ₀ = opH μ₀ - (1 / (2 * μ₀)) • ∑ i : Fin 3, (opP μ₀ i) ^ 2 := by
  unfold casimirC3; rfl

/-- `casimirC1 μ₀` coincides identically with `univCasimirC1 μ₀`. -/
theorem casimirC1_eq_univCasimirC1 (μ₀ : ℝ) : casimirC1 μ₀ = univCasimirC1 μ₀ := by
  rw [casimirC1_def, univCasimirC1_def]

/-- Operator Galilean energy decomposition
$\hat{H} = \frac{1}{2\mu_0} \sum_i \hat{P}_i^2 + \hat{C}_3$ in `BargmannEnveloping μ₀`. -/
theorem opH_eq_kinetic_add_casimirC3 (μ₀ : ℝ) :
    opH μ₀ = (1 / (2 * μ₀)) • ∑ i : Fin 3, (opP μ₀ i) ^ 2 + casimirC3 μ₀ := by
  rw [casimirC3_def, add_sub_cancel]

/-- Classical / eigenvalue Galilean energy $E = \|\mathbf{p}\|^2 / (2\mu_0) + c_3$. -/
noncomputable def galileanEnergy (μ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (c₃ : ℝ) : ℝ :=
  ‖p‖ ^ 2 / (2 * μ₀) + c₃

lemma galileanEnergy_def (μ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (c₃ : ℝ) :
    galileanEnergy μ₀ p c₃ = ‖p‖ ^ 2 / (2 * μ₀) + c₃ := by unfold galileanEnergy; rfl

/-- Coordinate sum-of-squares expansion
`galileanEnergy μ₀ p c₃ = (1 / (2 * μ₀)) * ∑ i : Fin 3, (p i) ^ 2 + c₃`. -/
theorem galileanEnergy_eq_sum_sq (μ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (c₃ : ℝ) :
    galileanEnergy μ₀ p c₃ = (1 / (2 * μ₀)) * ∑ i : Fin 3, (p i) ^ 2 + c₃ := by
  rw [galileanEnergy_def, EuclideanSpace.real_norm_sq_eq]; ring

section RepresentationCentrality

variable {A : Type*} [Ring A] [Algebra ℝ A] {μ₀ : ℝ}

private lemma commute_lift_of_mem_center (ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A)
    {c : BargmannEnveloping μ₀} (hc : c ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀))
    (u : BargmannEnveloping μ₀) :
    Commute (UniversalEnvelopingAlgebra.lift ℝ ρ c) (UniversalEnvelopingAlgebra.lift ℝ ρ u) := by
  change UniversalEnvelopingAlgebra.lift ℝ ρ c * UniversalEnvelopingAlgebra.lift ℝ ρ u =
    UniversalEnvelopingAlgebra.lift ℝ ρ u * UniversalEnvelopingAlgebra.lift ℝ ρ c
  rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp hc u).symm]

/-- In any unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), `intrinsicSpin μ₀ i`
acts identically to `univSpin μ₀ i`. -/
theorem lift_intrinsicSpin_eq_lift_univSpin {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hI : ρ (genI (1 / μ₀)) = 1) (i : Fin 3) :
    UniversalEnvelopingAlgebra.lift ℝ ρ (intrinsicSpin μ₀ i) =
      UniversalEnvelopingAlgebra.lift ℝ ρ (univSpin μ₀ i) := by
  rw [intrinsicSpin_def, univSpin_def, map_sub, map_sub, map_mul, lift_opI, hI, mul_one]

/-- In any unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), `casimirC1 μ₀` acts as
`μ₀ • 1`. -/
theorem lift_casimirC1_eq_smul_one {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hI : ρ (genI (1 / μ₀)) = 1) :
    UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC1 μ₀) = μ₀ • (1 : A) := by
  rw [casimirC1_def, map_smul, lift_opI, hI]

/-- In any unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), `casimirC2 μ₀` acts
identically to `univCasimirC2 μ₀`. -/
theorem lift_casimirC2_eq_lift_univCasimirC2 {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hI : ρ (genI (1 / μ₀)) = 1) :
    UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC2 μ₀) =
      UniversalEnvelopingAlgebra.lift ℝ ρ (univCasimirC2 μ₀) := by
  rw [casimirC2_def, univCasimirC2_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_pow, map_pow, lift_intrinsicSpin_eq_lift_univSpin hI i]

/-- In any unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), `casimirC3 μ₀` acts
identically to `univCasimirC3 μ₀`. -/
theorem lift_casimirC3_eq_lift_univCasimirC3 {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hI : ρ (genI (1 / μ₀)) = 1) :
    UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC3 μ₀) =
      UniversalEnvelopingAlgebra.lift ℝ ρ (univCasimirC3 μ₀) := by
  rw [casimirC3_def, univCasimirC3_def, map_sub, map_sub, map_mul, lift_opI, hI, mul_one]

/-- In every Bargmann representation into an associative `ℝ`-algebra `A`, the image of
`casimirC1 μ₀` commutes with the image of every `u : BargmannEnveloping μ₀`. -/
theorem commute_lift_casimirC1 (ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A)
    (u : BargmannEnveloping μ₀) :
    Commute (UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC1 μ₀))
      (UniversalEnvelopingAlgebra.lift ℝ ρ u) := by
  rw [casimirC1_eq_univCasimirC1]
  exact commute_lift_of_mem_center ρ (mem_center_univCasimirC1 μ₀) u

/-- In every unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), the image of
`casimirC2 μ₀` commutes with the image of every `u : BargmannEnveloping μ₀`. -/
theorem commute_lift_casimirC2 {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hI : ρ (genI (1 / μ₀)) = 1) (u : BargmannEnveloping μ₀) :
    Commute (UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC2 μ₀))
      (UniversalEnvelopingAlgebra.lift ℝ ρ u) := by
  rw [lift_casimirC2_eq_lift_univCasimirC2 hI]
  exact commute_lift_of_mem_center ρ (mem_center_univCasimirC2 μ₀) u

/-- For `μ₀ ≠ 0`, in every unit-central Bargmann representation (`ρ (genI (1 / μ₀)) = 1`), the image
of `casimirC3 μ₀` commutes with the image of every `u : BargmannEnveloping μ₀`. -/
theorem commute_lift_casimirC3 {ρ : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A}
    (hμ : μ₀ ≠ 0) (hI : ρ (genI (1 / μ₀)) = 1) (u : BargmannEnveloping μ₀) :
    Commute (UniversalEnvelopingAlgebra.lift ℝ ρ (casimirC3 μ₀))
      (UniversalEnvelopingAlgebra.lift ℝ ρ u) := by
  rw [lift_casimirC3_eq_lift_univCasimirC3 hI]
  exact commute_lift_of_mem_center ρ (mem_center_univCasimirC3 hμ) u

end RepresentationCentrality

end UnitCentralCasimir

/-! ### Part 3: Faithful infinite-dimensional spinful Schrödinger representation -/

section SpinSchrodingerRep

private lemma spinEnd_ext {S T : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)}
    (h : ∀ (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3), S ψ a = T ψ a) : S = T :=
  LinearMap.ext fun ψ ↦ funext (h ψ)

private noncomputable def liftDiagEnd :
    Module.End ℝ (MvPolynomial (Fin 3) ℝ) →ₐ[ℝ]
      Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun T := { toFun := fun ψ a ↦ T (ψ a)
               map_add' := fun ψ φ ↦ funext fun a ↦ map_add T (ψ a) (φ a)
               map_smul' := fun r ψ ↦ funext fun a ↦ map_smul T r (ψ a) }
  map_one' := spinEnd_ext fun _ _ ↦ rfl
  map_mul' _ _ := spinEnd_ext fun _ _ ↦ rfl
  map_zero' := spinEnd_ext fun _ _ ↦ rfl
  map_add' _ _ := spinEnd_ext fun _ _ ↦ rfl
  commutes' _ := spinEnd_ext fun _ _ ↦ rfl

private noncomputable def repP (k : Fin 3) : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  liftDiagEnd (MvPolynomial.pderiv k).toLinearMap

private noncomputable def repB (k : Fin 3) : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  liftDiagEnd (LinearMap.mulLeft ℝ (MvPolynomial.X k))

private noncomputable def repOrbitalM (i : Fin 3) :
    Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  -∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (repB j * repP k)

private noncomputable def repSpinM (i : Fin 3) :
    Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun ψ a := -∑ b : Fin 3, (leviCivita3 i a b : ℝ) • ψ b
  map_add' ψ φ := funext fun a ↦ by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel
  map_smul' r ψ := funext fun a ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_neg]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ ↦ smul_comm _ r (ψ b))

private noncomputable def repM (i : Fin 3) : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  repOrbitalM i + repSpinM i

private noncomputable def repH (μ₀ c₃ : ℝ) : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  (1 / (2 * μ₀)) • ∑ m : Fin 3, (repP m) ^ 2 + c₃ • 1

private lemma repP_apply (k : Fin 3) (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    repP k ψ a = MvPolynomial.pderiv k (ψ a) := rfl
private lemma repB_apply (k : Fin 3) (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    repB k ψ a = MvPolynomial.X k * ψ a := rfl
private lemma repSpinM_apply (i : Fin 3) (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    repSpinM i ψ a = -∑ b : Fin 3, (leviCivita3 i a b : ℝ) • ψ b := rfl

private lemma repOrbitalM_apply (i : Fin 3) (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    repOrbitalM i ψ a = -∑ j : Fin 3, ∑ k : Fin 3,
      (leviCivita3 i j k : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv k (ψ a)) := by
  simp [repOrbitalM, LinearMap.sum_apply, repB_apply, repP_apply]

private lemma repH_apply (μ₀ c₃ : ℝ) (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    repH μ₀ c₃ ψ a =
      (1 / (2 * μ₀)) • ∑ m : Fin 3, MvPolynomial.pderiv m (MvPolynomial.pderiv m (ψ a)) +
        c₃ • ψ a := by
  simp [repH, sq, LinearMap.sum_apply, repP_apply]

private lemma liftDiagEnd_mul_repSpinM (T : Module.End ℝ (MvPolynomial (Fin 3) ℝ)) (i : Fin 3) :
    liftDiagEnd T * repSpinM i = repSpinM i * liftDiagEnd T :=
  spinEnd_ext fun _ _ ↦ by simp [liftDiagEnd, repSpinM, map_neg, map_sum, map_smul]

private lemma repOrbitalM_mul_repSpinM (j i : Fin 3) :
    repOrbitalM j * repSpinM i = repSpinM i * repOrbitalM j := by
  simp only [repOrbitalM, repB, repP, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [mul_assoc, liftDiagEnd_mul_repSpinM _ i, ← mul_assoc, liftDiagEnd_mul_repSpinM _ i, mul_assoc]
private lemma repP_mul_repP (j k : Fin 3) : repP j * repP k = repP k * repP j :=
  spinEnd_ext fun ψ a ↦ MvPolynomial.pderiv_comm j k (ψ a)
private lemma repB_mul_repB (j k : Fin 3) : repB j * repB k = repB k * repB j :=
  spinEnd_ext fun ψ a ↦ mul_left_comm (MvPolynomial.X j) (MvPolynomial.X k) (ψ a)

private lemma repP_mul_repB_sub (k j : Fin 3) :
    repP k * repB j - repB j * repP k = if k = j then 1 else 0 :=
  spinEnd_ext fun ψ a ↦ by
    simp only [LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp, repP_apply, repB_apply,
      MvPolynomial.pderiv_mul]
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · simp [Ne.symm hkj, hkj]

private lemma repB_mul_repP_sub (j k : Fin 3) :
    repB j * repP k - repP k * repB j = if j = k then -1 else 0 := by
  rw [← neg_sub, repP_mul_repB_sub]
  rcases eq_or_ne j k with rfl | hjk <;> [simp; simp [hjk, Ne.symm hjk]]

private lemma repOrbitalM_eq_cross (i : Fin 3) :
    repOrbitalM i = ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (repP j * repB k) := by
  have hswap :
      ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (repB j * repP k) =
        -∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) • (repP j * repB k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : repB k * repP j = repP j * repB k + (if k = j then -1 else 0) := by
      rw [← repB_mul_repP_sub k j, add_sub_cancel]
    rw [hcomm, smul_add]
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · simp only [hkj, ↓reduceIte, smul_zero, add_zero, leviCivita3_swap_right i j k, neg_smul]
  rw [repOrbitalM, hswap, neg_neg]

private lemma repSpinM_mul_repSpinM_apply (j k : Fin 3)
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    (repSpinM j * repSpinM k) ψ a =
      ∑ b : Fin 3, (((if j = b then (1 : ℝ) else 0) * (if a = k then 1 else 0) -
          (if j = k then 1 else 0) * (if a = b then 1 else 0)) • ψ b) := by
  simp only [mul_apply_eq_comp, repSpinM_apply, smul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hsum : ∑ c : Fin 3, leviCivita3 (R := ℝ) j a c * leviCivita3 k c b =
      -∑ c : Fin 3, leviCivita3 c j a * leviCivita3 c k b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [leviCivita3_cyclic_right j a c, leviCivita3_swap_left c k b, mul_neg]
  rw [hsum, sum_leviCivita3_mul_leviCivita3]; ring

private lemma repSpinM_mul_repSpinM_sub (j k : Fin 3) :
    repSpinM j * repSpinM k - repSpinM k * repSpinM j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repSpinM i :=
  spinEnd_ext fun ψ a ↦ by
    simp only [LinearMap.sub_apply, Pi.sub_apply, repSpinM_mul_repSpinM_apply,
      LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, repSpinM_apply,
      smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← sub_smul, ← Finset.sum_smul, ← neg_smul]
    congr 1
    rw [sum_leviCivita3_mul_leviCivita3, if_congr (eq_comm (a := k) (b := j)) rfl rfl,
      if_congr (eq_comm (a := a) (b := k)) rfl rfl, if_congr (eq_comm (a := a) (b := j)) rfl rfl]
    ring

private lemma sum_repSpinM_sq : ∑ i : Fin 3, (repSpinM i) ^ 2 = (-2 : ℝ) • 1 :=
  spinEnd_ext fun ψ a ↦ by
    simp only [sq, LinearMap.sum_apply, Finset.sum_apply, repSpinM_mul_repSpinM_apply,
      ↓reduceIte, one_mul, LinearMap.smul_apply, Pi.smul_apply, one_apply_eq_self]
    rw [Finset.sum_comm]
    have hterm : ∀ b : Fin 3,
        (∑ i : Fin 3, (((if i = b then (1 : ℝ) else 0) * (if a = i then 1 else 0) -
            if a = b then 1 else 0) • ψ b)) =
          if b = a then (-2 : ℝ) • ψ a else 0 := fun b ↦ by
      rw [← Finset.sum_smul]
      rcases eq_or_ne b a with rfl | hba
      · simp only [↓reduceIte]
        congr 1
        match b with
        | 0 => norm_num [Fin.sum_univ_three]
        | 1 => norm_num [Fin.sum_univ_three]
        | 2 => norm_num [Fin.sum_univ_three]
      · have hz : (∑ i : Fin 3, ((if i = b then (1 : ℝ) else 0) * (if a = i then 1 else 0) -
            if a = b then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rcases eq_or_ne i b with rfl | hib <;> [simp [Ne.symm hba]; simp [hib, Ne.symm hba]]
        rw [hz, zero_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
    simp_rw [hterm]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [↓reduceIte]

private lemma repOrbitalM_mul_repB_sub (j k : Fin 3) :
    repOrbitalM j * repB k - repB k * repOrbitalM j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repB i := by
  rw [← neg_sub, repOrbitalM_eq_cross j, boost_mul_cross_sub repP repB 1 repB_mul_repB
    repB_mul_repP_sub (fun _ ↦ by rw [one_mul, mul_one]) k j, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_one, ← neg_smul, leviCivita3_swap_right i j k, neg_neg]

private lemma repOrbitalM_mul_repP_sub (j k : Fin 3) :
    repOrbitalM j * repP k - repP k * repOrbitalM j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repP i := by
  rw [← neg_sub, repOrbitalM_eq_cross j, mom_mul_cross_sub repP repB 1 repP_mul_repP
    repP_mul_repB_sub k j, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_one, ← neg_smul, leviCivita3_swap_right i j k, neg_neg]

private lemma repM_mul_repB_sub (j k : Fin 3) :
    repM j * repB k - repB k * repM j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repB i := by
  have hspin : repSpinM j * repB k = repB k * repSpinM j := (liftDiagEnd_mul_repSpinM _ j).symm
  rw [repM, add_mul, mul_add, add_sub_add_comm, hspin, sub_self, add_zero, repOrbitalM_mul_repB_sub]
private lemma repM_mul_repP_sub (j k : Fin 3) :
    repM j * repP k - repP k * repM j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repP i := by
  have hspin : repSpinM j * repP k = repP k * repSpinM j := (liftDiagEnd_mul_repSpinM _ j).symm
  rw [repM, add_mul, mul_add, add_sub_add_comm, hspin, sub_self, add_zero, repOrbitalM_mul_repP_sub]

private lemma repM_mul_repM_sub (j k : Fin 3) :
    repM j * repM k - repM k * repM j = ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repM i := by
  have horb : repOrbitalM j * repOrbitalM k - repOrbitalM k * repOrbitalM j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • repOrbitalM i := by
    rw [repOrbitalM_eq_cross k]
    simpa only [← repOrbitalM_eq_cross] using mul_cross_sub_of_vec repOrbitalM repP repB
      repOrbitalM_mul_repP_sub repOrbitalM_mul_repB_sub j k
  have hcross : repM j * repM k - repM k * repM j =
      (repOrbitalM j * repOrbitalM k - repOrbitalM k * repOrbitalM j) +
        (repSpinM j * repSpinM k - repSpinM k * repSpinM j) := by
    simp only [repM, add_mul, mul_add, repOrbitalM_mul_repSpinM]; abel
  rw [hcross, horb, repSpinM_mul_repSpinM_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, repM]

private lemma comm_repH_of_comm_sq {u : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)} (μ₀ c₃ : ℝ)
    (h : u * ∑ m : Fin 3, (repP m) ^ 2 = (∑ m : Fin 3, (repP m) ^ 2) * u) :
    u * repH μ₀ c₃ - repH μ₀ c₃ * u = 0 := by
  simp only [repH, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h,
    mul_one, one_mul, sub_self]

private lemma repB_mul_repH_sub (μ₀ c₃ : ℝ) (j : Fin 3) :
    repB j * repH μ₀ c₃ - repH μ₀ c₃ * repB j = (-(1 / μ₀)) • repP j := by
  have h := boost_mul_sum_sq_sub repP repB 1 repB_mul_repP_sub
    (fun _ ↦ by rw [one_mul, mul_one]) j
  rw [mul_one] at h
  simp only [repH, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, add_sub_add_right_eq_sub, ← smul_sub, h, smul_smul]
  have htwo : 1 / (2 * μ₀) * (-2) = -(1 / μ₀) := by
    calc 1 / (2 * μ₀) * (-2) = -((2 * 1) / (2 * μ₀)) := by ring
      _ = -(1 / μ₀) := by rw [mul_div_mul_left 1 μ₀ two_ne_zero]
  rw [htwo]

private noncomputable def spinSchrodingerLinear (μ₀ c₃ : ℝ) :
    BargmannGalilei ℝ (1 / μ₀) →ₗ[ℝ] Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun x := ∑ i : Fin 3, x.rot i • repM i + ∑ i : Fin 3, x.boost i • repB i +
    ∑ i : Fin 3, x.trans i • repP i + x.time • repH μ₀ c₃ + x.central • 1
  map_add' x y := by
    simp only [BargmannGalilei.add_rot, BargmannGalilei.add_boost, BargmannGalilei.add_trans,
      BargmannGalilei.add_time, BargmannGalilei.add_central, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]; abel
  map_smul' r x := by
    simp only [BargmannGalilei.smul_rot, BargmannGalilei.smul_boost, BargmannGalilei.smul_trans,
      BargmannGalilei.smul_time, BargmannGalilei.smul_central, Pi.smul_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add]

@[simp] private lemma spinSchrodingerLinear_genM (μ₀ c₃ : ℝ) (i : Fin 3) :
    spinSchrodingerLinear μ₀ c₃ (genM (1 / μ₀) i) = repM i := by simp [spinSchrodingerLinear]
@[simp] private lemma spinSchrodingerLinear_genB (μ₀ c₃ : ℝ) (i : Fin 3) :
    spinSchrodingerLinear μ₀ c₃ (genB (1 / μ₀) i) = repB i := by simp [spinSchrodingerLinear]
@[simp] private lemma spinSchrodingerLinear_genP (μ₀ c₃ : ℝ) (i : Fin 3) :
    spinSchrodingerLinear μ₀ c₃ (genP (1 / μ₀) i) = repP i := by simp [spinSchrodingerLinear]
@[simp] private lemma spinSchrodingerLinear_genH (μ₀ c₃ : ℝ) :
    spinSchrodingerLinear μ₀ c₃ (genH (1 / μ₀)) = repH μ₀ c₃ := by simp [spinSchrodingerLinear]
@[simp] private lemma spinSchrodingerLinear_genI (μ₀ c₃ : ℝ) :
    spinSchrodingerLinear μ₀ c₃ (genI (1 / μ₀)) = 1 := by simp [spinSchrodingerLinear]

/-- Bilinear basis-reduction criterion for Lie homomorphisms out of `BargmannGalilei ℝ invMu`. -/
private lemma map_lie_of_gens {A : Type*} [Ring A] [Algebra ℝ A] {invMu : ℝ}
    (f : BargmannGalilei ℝ invMu →ₗ[ℝ] A) (hI : f (genI invMu) = 1)
    (hMM : ∀ j k, ⁅f (genM invMu j), f (genM invMu k)⁆ = f ⁅genM invMu j, genM invMu k⁆)
    (hMB : ∀ j k, ⁅f (genM invMu j), f (genB invMu k)⁆ = f ⁅genM invMu j, genB invMu k⁆)
    (hMP : ∀ j k, ⁅f (genM invMu j), f (genP invMu k)⁆ = f ⁅genM invMu j, genP invMu k⁆)
    (hMH : ∀ j, ⁅f (genM invMu j), f (genH invMu)⁆ = f ⁅genM invMu j, genH invMu⁆)
    (hBB : ∀ j k, ⁅f (genB invMu j), f (genB invMu k)⁆ = f ⁅genB invMu j, genB invMu k⁆)
    (hBP : ∀ j k, ⁅f (genB invMu j), f (genP invMu k)⁆ = f ⁅genB invMu j, genP invMu k⁆)
    (hBH : ∀ j, ⁅f (genB invMu j), f (genH invMu)⁆ = f ⁅genB invMu j, genH invMu⁆)
    (hPP : ∀ j k, ⁅f (genP invMu j), f (genP invMu k)⁆ = f ⁅genP invMu j, genP invMu k⁆)
    (hPH : ∀ j, ⁅f (genP invMu j), f (genH invMu)⁆ = f ⁅genP invMu j, genH invMu⁆)
    (x y : BargmannGalilei ℝ invMu) : f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  have hsymm : ∀ {u v : BargmannGalilei ℝ invMu}, ⁅f u, f v⁆ = f ⁅u, v⁆ → ⁅f v, f u⁆ = f ⁅v, u⁆ :=
    fun huv ↦ by rw [← lie_skew (f _), huv, ← map_neg, lie_skew]
  have hself : ∀ u : BargmannGalilei ℝ invMu, ⁅f u, f u⁆ = f ⁅u, u⁆ := fun u ↦ by
    rw [lie_self, lie_self, map_zero]
  have hIl : ∀ u : BargmannGalilei ℝ invMu, ⁅f (genI invMu), f u⁆ = f ⁅genI invMu, u⁆ := fun u ↦ by
    rw [genI_lie, map_zero, hI, LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
  have hlinR : ∀ u : BargmannGalilei ℝ invMu,
      (∀ j, ⁅f u, f (genM invMu j)⁆ = f ⁅u, genM invMu j⁆) →
      (∀ j, ⁅f u, f (genB invMu j)⁆ = f ⁅u, genB invMu j⁆) →
      (∀ j, ⁅f u, f (genP invMu j)⁆ = f ⁅u, genP invMu j⁆) →
      ⁅f u, f (genH invMu)⁆ = f ⁅u, genH invMu⁆ →
      ∀ z : BargmannGalilei ℝ invMu, ⁅f u, f z⁆ = f ⁅u, z⁆ := fun u uM uB uP uH z ↦ by
    conv_lhs => rw [eq_sum_gens z]
    conv_rhs => rw [eq_sum_gens z]
    simp only [map_add, map_sum, map_smul, lie_add, lie_sum, lie_smul,
      uM, uB, uP, uH, hsymm (hIl u)]
  have hM := fun j ↦ hlinR _ (hMM j) (hMB j) (hMP j) (hMH j)
  have hB := fun j ↦ hlinR _ (fun k ↦ hsymm (hMB k j)) (hBB j) (hBP j) (hBH j)
  have hP := fun j ↦ hlinR _ (fun k ↦ hsymm (hMP k j)) (fun k ↦ hsymm (hBP k j)) (hPP j) (hPH j)
  have hH := hlinR _ (fun k ↦ hsymm (hMH k)) (fun k ↦ hsymm (hBH k)) (fun k ↦ hsymm (hPH k))
    (hself (genH invMu))
  symm
  conv_lhs => rw [eq_sum_gens x]
  conv_rhs => rw [eq_sum_gens x]
  simp only [map_add, map_sum, map_smul, add_lie, sum_lie, smul_lie, hM, hB, hP, hH, hIl]

/-- Explicit infinite-dimensional spin-`1` Schrödinger Lie representation
`BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)` on
three-component polynomial wavefunctions, with central charge `μ₀` and internal energy parameter
`c₃`. -/
noncomputable def spinSchrodingerRep (μ₀ c₃ : ℝ) :
    BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  { spinSchrodingerLinear μ₀ c₃ with
    map_lie' := fun {x y} ↦
      map_lie_of_gens (spinSchrodingerLinear μ₀ c₃) (spinSchrodingerLinear_genI μ₀ c₃)
        (fun j k ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genM,
          repM_mul_repM_sub, lie_genM_genM, map_sum, map_smul])
        (fun j k ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genM,
          spinSchrodingerLinear_genB, repM_mul_repB_sub, lie_genM_genB, map_sum, map_smul])
        (fun j k ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genM,
          spinSchrodingerLinear_genP, repM_mul_repP_sub, lie_genM_genP, map_sum, map_smul])
        (fun j ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genM,
          spinSchrodingerLinear_genH, comm_repH_of_comm_sq _ _
            (mul_sum_sq_eq_of_vec repM repP repM_mul_repP_sub j), lie_genM_genH, map_zero])
        (fun j k ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genB,
          repB_mul_repB, sub_self, lie_genB_genB, map_zero])
        (fun j k ↦ by
          simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genB,
            spinSchrodingerLinear_genP, repB_mul_repP_sub, lie_genB_genP]
          rcases eq_or_ne j k with rfl | hjk <;> [simp; simp [hjk]])
        (fun j ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genB,
          spinSchrodingerLinear_genH, repB_mul_repH_sub, lie_genB_genH, neg_smul, map_neg,
          map_smul, spinSchrodingerLinear_genP])
        (fun j k ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genP,
          repP_mul_repP, sub_self, lie_genP_genP, map_zero])
        (fun j ↦ by simp only [LieRing.of_associative_ring_bracket, spinSchrodingerLinear_genP,
          spinSchrodingerLinear_genH, comm_repH_of_comm_sq _ _
            (comm_sum_sq_of_comm Finset.univ (repP j) repP (repP_mul_repP j)).symm,
          lie_genP_genH, map_zero])
        x y }

/-- Coordinate expansion of `spinSchrodingerRep μ₀ c₃ x` applied to a wavefunction `ψ` and spin
component `a`. -/
lemma spinSchrodingerRep_apply (μ₀ c₃ : ℝ) (x : BargmannGalilei ℝ (1 / μ₀))
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    spinSchrodingerRep μ₀ c₃ x ψ a =
      ∑ i : Fin 3, x.rot i • (-∑ j : Fin 3, ∑ k : Fin 3,
          (leviCivita3 i j k : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv k (ψ a)) -
        ∑ b : Fin 3, (leviCivita3 i a b : ℝ) • ψ b) +
      ∑ i : Fin 3, x.boost i • (MvPolynomial.X i * ψ a) +
      ∑ i : Fin 3, x.trans i • MvPolynomial.pderiv i (ψ a) +
      x.time • ((1 / (2 * μ₀)) • ∑ m : Fin 3, MvPolynomial.pderiv m (MvPolynomial.pderiv m (ψ a)) +
        c₃ • ψ a) + x.central • ψ a := by
  change spinSchrodingerLinear μ₀ c₃ x ψ a = _
  simp only [spinSchrodingerLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, repM, repOrbitalM_apply, repSpinM_apply,
    repB_apply, repP_apply, repH_apply, sub_eq_add_neg]

/-- Spatial momentum `genP` acts by `MvPolynomial.pderiv` on each spin component. -/
@[simp, grind =]
theorem spinSchrodingerRep_genP_apply (μ₀ c₃ : ℝ) (k : Fin 3)
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    spinSchrodingerRep μ₀ c₃ (genP (1 / μ₀) k) ψ a = MvPolynomial.pderiv k (ψ a) := by
  change spinSchrodingerLinear μ₀ c₃ (genP (1 / μ₀) k) ψ a = _
  rw [spinSchrodingerLinear_genP, repP_apply]

/-- Galilean boost `genB` acts by coordinate multiplication `MvPolynomial.X k * ·`. -/
@[simp, grind =]
theorem spinSchrodingerRep_genB_apply (μ₀ c₃ : ℝ) (k : Fin 3)
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    spinSchrodingerRep μ₀ c₃ (genB (1 / μ₀) k) ψ a = MvPolynomial.X k * ψ a := by
  change spinSchrodingerLinear μ₀ c₃ (genB (1 / μ₀) k) ψ a = _
  rw [spinSchrodingerLinear_genB, repB_apply]

/-- Rotation `genM` acts as orbital differential angular momentum plus internal
$\mathfrak{so}(3)$ spin-`1`. -/
@[simp, grind =]
theorem spinSchrodingerRep_genM_apply (μ₀ c₃ : ℝ) (i : Fin 3)
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    spinSchrodingerRep μ₀ c₃ (genM (1 / μ₀) i) ψ a =
      -∑ j : Fin 3, ∑ k : Fin 3,
          (leviCivita3 i j k : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv k (ψ a)) -
        ∑ b : Fin 3, (leviCivita3 i a b : ℝ) • ψ b := by
  change spinSchrodingerLinear μ₀ c₃ (genM (1 / μ₀) i) ψ a = _
  rw [spinSchrodingerLinear_genM, repM, LinearMap.add_apply, Pi.add_apply,
    repOrbitalM_apply, repSpinM_apply, sub_eq_add_neg]

/-- The Hamiltonian `genH` acts as `(1 / (2 * μ₀))` times the formal Laplacian plus `c₃`. -/
@[simp, grind =]
theorem spinSchrodingerRep_genH_apply (μ₀ c₃ : ℝ)
    (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3) :
    spinSchrodingerRep μ₀ c₃ (genH (1 / μ₀)) ψ a =
      (1 / (2 * μ₀)) • ∑ m : Fin 3, MvPolynomial.pderiv m (MvPolynomial.pderiv m (ψ a)) +
        c₃ • ψ a := by
  change spinSchrodingerLinear μ₀ c₃ (genH (1 / μ₀)) ψ a = _
  rw [spinSchrodingerLinear_genH, repH_apply]

/-- The central generator `genI (1 / μ₀)` acts as `1` in `spinSchrodingerRep μ₀ c₃`. -/
@[simp, grind =]
theorem spinSchrodingerRep_genI (μ₀ c₃ : ℝ) :
    spinSchrodingerRep μ₀ c₃ (genI (1 / μ₀)) = 1 := spinSchrodingerLinear_genI μ₀ c₃

/-- The three-component polynomial wavefunction space `Fin 3 → MvPolynomial (Fin 3) ℝ` is
infinite-dimensional (`¬Module.Finite ℝ _`). -/
theorem not_module_finite_spinWaveSpace :
    ¬Module.Finite ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) := by
  intro hfin
  have hli : LinearIndependent ℝ
      (fun n : ℕ ↦ fun _ : Fin 3 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ n) := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    have h0 := congrArg (MvPolynomial.lcoeff ℝ (Finsupp.single (0 : Fin 3) n)) (congrFun hg 0)
    have hinj : ∀ m : ℕ,
        (Finsupp.single (0 : Fin 3) m = Finsupp.single (0 : Fin 3) n) ↔ m = n := fun m ↦
      ⟨fun h ↦ by simpa using Finsupp.ext_iff.mp h 0, fun h ↦ by rw [h]⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum, map_smul, map_zero,
      MvPolynomial.lcoeff_apply, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, hinj, mul_ite, mul_one, mul_zero] at h0
    simpa [hn] using h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma constantCoeff_pderiv_X (k i : Fin 3) :
    MvPolynomial.constantCoeff
      (MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ)) =
      if k = i then 1 else 0 := by
  rcases eq_or_ne k i with rfl | hki <;> [simp; simp [hki, Ne.symm hki]]

/-- For non-zero central charge `μ₀ ≠ 0`, `spinSchrodingerRep μ₀ c₃` is a faithful
(`Function.Injective`) Lie algebra representation of `BargmannGalilei ℝ (1 / μ₀)`. -/
theorem spinSchrodingerRep_injective {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (c₃ : ℝ) :
    Function.Injective (spinSchrodingerRep μ₀ c₃) := by
  intro u v huv
  rw [← sub_eq_zero]
  set x := u - v
  have hx : spinSchrodingerRep μ₀ c₃ x = 0 := by rw [map_sub, huv, sub_self]
  have happ : ∀ (ψ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a : Fin 3),
      spinSchrodingerRep μ₀ c₃ x ψ a = 0 := fun ψ a ↦ by rw [hx]; rfl
  have hrot_pair : ∀ (i a d : Fin 3), a ≠ d → leviCivita3 (R := ℝ) i a d = 1 →
      (∀ j : Fin 3, j ≠ i → leviCivita3 (R := ℝ) j a d = 0) → x.rot i = 0 := by
    intro i a d had hi hj
    have heval := congrArg MvPolynomial.constantCoeff (happ (fun b ↦ if b = d then 1 else 0) a)
    have hite : ∀ b : Fin 3, MvPolynomial.constantCoeff
        (if b = d then (1 : MvPolynomial (Fin 3) ℝ) else 0) = if b = d then 1 else 0 :=
      fun b ↦ by rcases eq_or_ne b d with rfl | hbd <;> [simp; simp [hbd]]
    simp only [spinSchrodingerRep_apply, had, ↓reduceIte, map_zero, mul_zero, smul_zero,
      Finset.sum_const_zero, neg_zero, zero_sub, add_zero, map_sum,
      MvPolynomial.constantCoeff_smul, map_neg, smul_neg, hite, smul_eq_mul, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ] at heval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hj j hji, mul_zero, neg_zero])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')] at heval
    simpa [hi] using heval
  have hrot : ∀ i : Fin 3, x.rot i = 0 := fun i ↦
    match i with
    | 0 => hrot_pair 0 1 2 (by decide) rfl fun j hj ↦ match j with
        | 0 => absurd rfl hj | 1 => leviCivita3_self_left 1 2 | 2 => leviCivita3_self_outer 2 1
    | 1 => hrot_pair 1 2 0 (by decide) rfl fun j hj ↦ match j with
        | 0 => leviCivita3_self_outer 0 2 | 1 => absurd rfl hj | 2 => leviCivita3_self_left 2 0
    | 2 => hrot_pair 2 0 1 (by decide) rfl fun j hj ↦ match j with
        | 0 => leviCivita3_self_left 0 1 | 1 => leviCivita3_self_outer 1 0 | 2 => absurd rfl hj
  have hconst := happ (fun _ ↦ 1) 0
  simp only [spinSchrodingerRep_apply, hrot, zero_smul, Finset.sum_const_zero, zero_add,
    MvPolynomial.pderiv_one, map_zero, smul_zero, mul_one, add_zero] at hconst
  have hboost : ∀ k : Fin 3, x.boost k = 0 := fun k ↦ by
    have hc := congrArg (fun p ↦ MvPolynomial.constantCoeff (MvPolynomial.pderiv k p)) hconst
    simp only [map_add, map_sum, Derivation.map_smul, MvPolynomial.pderiv_one, map_zero,
      MvPolynomial.constantCoeff_smul, constantCoeff_pderiv_X] at hc
    simpa [eq_comm] using hc
  have htc : x.time * c₃ + x.central = 0 := by
    have hc := congrArg MvPolynomial.constantCoeff hconst
    simpa only [map_add, map_sum, MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_X,
      map_one, map_zero, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] using hc
  have htrans : ∀ k : Fin 3, x.trans k = 0 := fun k ↦ by
    have hlin := congrArg MvPolynomial.constantCoeff (happ (fun _ ↦ MvPolynomial.X k) 0)
    have hp2 : ∀ m : Fin 3, MvPolynomial.pderiv m (MvPolynomial.pderiv m
        (MvPolynomial.X k : MvPolynomial (Fin 3) ℝ)) = 0 := fun m ↦ by
      rcases eq_or_ne m k with rfl | hmk <;> [simp; simp [Ne.symm hmk]]
    simp only [spinSchrodingerRep_apply, hrot, hboost, hp2, zero_smul, smul_zero,
      Finset.sum_const_zero, zero_add, map_add, map_sum, MvPolynomial.constantCoeff_smul,
      MvPolynomial.constantCoeff_X, map_zero, smul_eq_mul, mul_zero,
      constantCoeff_pderiv_X] at hlin
    simpa using hlin
  have htime : x.time = 0 := by
    have hquad := congrArg MvPolynomial.constantCoeff
      (happ (fun _ ↦ (MvPolynomial.X (0 : Fin 3)) ^ 2) 0)
    have hp1 : ∀ m : Fin 3,
        MvPolynomial.pderiv m ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2) =
          if m = 0 then 2 * MvPolynomial.X 0 else 0 := fun m ↦ by
      rw [MvPolynomial.pderiv_pow]
      rcases eq_or_ne m 0 with rfl | hm0 <;> [simp; simp [hm0, Ne.symm hm0]]
    have hp2 :
        ∑ m : Fin 3, MvPolynomial.pderiv m
            (MvPolynomial.pderiv m ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2)) =
          2 := by
      simp_rw [hp1]
      rw [Finset.sum_eq_single 0 (fun m _ hm0 ↦ by simp [hm0])
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
      simp only [↓reduceIte, two_mul, map_add, MvPolynomial.pderiv_X_self]
      exact one_add_one_eq_two
    simp only [spinSchrodingerRep_apply, hrot, hboost, htrans, hp2, zero_smul,
      Finset.sum_const_zero, zero_add, map_add, MvPolynomial.constantCoeff_smul,
      MvPolynomial.constantCoeff_X, map_pow, map_ofNat, map_zero, smul_eq_mul] at hquad
    have hquad' : x.time * (1 / (2 * μ₀) * 2) = 0 := by simpa using hquad
    have hnz : 1 / (2 * μ₀) * 2 ≠ 0 :=
      mul_ne_zero (one_div_ne_zero (mul_ne_zero two_ne_zero hμ)) two_ne_zero
    exact (mul_eq_zero.mp hquad').resolve_right hnz
  have hcentral : x.central = 0 := by rw [htime, zero_mul, zero_add] at htc; exact htc
  ext i <;> [exact hrot i; exact hboost i; exact htrans i; exact htime; exact hcentral]

private lemma smul_one_end_ne_zero {c : ℝ} (hc : c ≠ 0) :
    c • (1 : Module.End ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)) ≠ 0 := fun h ↦ by
  have h1 := congrArg MvPolynomial.constantCoeff (congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0)
  simp only [LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply, Pi.smul_apply,
    Pi.zero_apply, MvPolynomial.constantCoeff_smul, map_one, map_zero, smul_eq_mul, mul_one] at h1
  exact hc h1

private lemma lift_spinSchrodingerRep_intrinsicSpin (μ₀ c₃ : ℝ) (i : Fin 3) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (intrinsicSpin μ₀ i) =
      repSpinM i := by
  rw [intrinsicSpin_def, map_sub, lift_opM, map_sum]
  simp only [map_sum, map_smul, map_mul, lift_opP, lift_opB]
  change spinSchrodingerLinear μ₀ c₃ (genM (1 / μ₀) i) -
      ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : ℝ) •
        (spinSchrodingerLinear μ₀ c₃ (genP (1 / μ₀) j) *
          spinSchrodingerLinear μ₀ c₃ (genB (1 / μ₀) k)) = repSpinM i
  rw [spinSchrodingerLinear_genM]
  simp only [spinSchrodingerLinear_genP, spinSchrodingerLinear_genB, ← repOrbitalM_eq_cross,
    repM, add_sub_cancel_left]

/-- In `spinSchrodingerRep μ₀ c₃`, the first Casimir `casimirC1 μ₀` evaluates to `μ₀ • 1`. -/
@[simp, grind =]
theorem lift_spinSchrodingerRep_casimirC1 (μ₀ c₃ : ℝ) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC1 μ₀) = μ₀ • 1 :=
  lift_casimirC1_eq_smul_one (spinSchrodingerRep_genI μ₀ c₃)

/-- For `μ₀ ≠ 0`, `casimirC1 μ₀` acts as a non-zero operator in `spinSchrodingerRep μ₀ c₃`. -/
theorem lift_spinSchrodingerRep_casimirC1_ne_zero {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (c₃ : ℝ) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC1 μ₀) ≠ 0 := by
  rw [lift_spinSchrodingerRep_casimirC1]; exact smul_one_end_ne_zero hμ

/-- In `spinSchrodingerRep μ₀ c₃`, `casimirC2 μ₀` evaluates to `(-2 : ℝ) • 1`. -/
@[simp, grind =]
theorem lift_spinSchrodingerRep_casimirC2 (μ₀ c₃ : ℝ) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC2 μ₀) = (-2 : ℝ) • 1 := by
  rw [casimirC2_def, map_sum]
  simp_rw [map_pow, lift_spinSchrodingerRep_intrinsicSpin]; exact sum_repSpinM_sq

/-- `casimirC2 μ₀` acts as a non-zero operator in `spinSchrodingerRep μ₀ c₃` for all `μ₀, c₃`. -/
theorem lift_spinSchrodingerRep_casimirC2_ne_zero (μ₀ c₃ : ℝ) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC2 μ₀) ≠ 0 := by
  rw [lift_spinSchrodingerRep_casimirC2]; exact smul_one_end_ne_zero (by norm_num)

/-- In `spinSchrodingerRep μ₀ c₃`, `casimirC3 μ₀` evaluates to `c₃ • 1`. -/
@[simp, grind =]
theorem lift_spinSchrodingerRep_casimirC3 (μ₀ c₃ : ℝ) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC3 μ₀) = c₃ • 1 := by
  rw [casimirC3_def, map_sub, lift_opH, map_smul, map_sum]
  simp only [map_pow, lift_opP]
  change spinSchrodingerLinear μ₀ c₃ (genH (1 / μ₀)) -
      (1 / (2 * μ₀)) • ∑ i : Fin 3, (spinSchrodingerLinear μ₀ c₃ (genP (1 / μ₀) i)) ^ 2 = c₃ • 1
  rw [spinSchrodingerLinear_genH]
  simp only [spinSchrodingerLinear_genP, repH, add_sub_cancel_left]

/-- For `c₃ ≠ 0`, `casimirC3 μ₀` acts as a non-zero operator in `spinSchrodingerRep μ₀ c₃`. -/
theorem lift_spinSchrodingerRep_casimirC3_ne_zero (μ₀ : ℝ) {c₃ : ℝ} (hc₃ : c₃ ≠ 0) :
    UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC3 μ₀) ≠ 0 := by
  rw [lift_spinSchrodingerRep_casimirC3]; exact smul_one_end_ne_zero hc₃

/-- For `μ₀ ≠ 0`, `casimirC1 μ₀` is non-zero in `BargmannEnveloping μ₀`. -/
theorem casimirC1_ne_zero {μ₀ : ℝ} (hμ : μ₀ ≠ 0) : casimirC1 μ₀ ≠ 0 :=
  fun h ↦ lift_spinSchrodingerRep_casimirC1_ne_zero hμ 0 (by rw [h, map_zero])

/-- For `μ₀ ≠ 0`, `univCasimirC1 μ₀` is non-zero in `BargmannEnveloping μ₀`. -/
theorem univCasimirC1_ne_zero {μ₀ : ℝ} (hμ : μ₀ ≠ 0) : univCasimirC1 μ₀ ≠ 0 := by
  rw [← casimirC1_eq_univCasimirC1]; exact casimirC1_ne_zero hμ

/-- `casimirC2 μ₀` is non-zero in `BargmannEnveloping μ₀` for every `μ₀ : ℝ`. -/
theorem casimirC2_ne_zero (μ₀ : ℝ) : casimirC2 μ₀ ≠ 0 :=
  fun h ↦ lift_spinSchrodingerRep_casimirC2_ne_zero μ₀ 0 (by rw [h, map_zero])

/-- `univCasimirC2 μ₀` is non-zero in `BargmannEnveloping μ₀` for every `μ₀ : ℝ`. -/
theorem univCasimirC2_ne_zero (μ₀ : ℝ) : univCasimirC2 μ₀ ≠ 0 := fun h ↦ by
  apply lift_spinSchrodingerRep_casimirC2_ne_zero μ₀ (0 : ℝ)
  rw [lift_casimirC2_eq_lift_univCasimirC2 (spinSchrodingerRep_genI μ₀ (0 : ℝ)), h, map_zero]

/-- `casimirC3 μ₀` is non-zero in `BargmannEnveloping μ₀` for every `μ₀ : ℝ`. -/
theorem casimirC3_ne_zero (μ₀ : ℝ) : casimirC3 μ₀ ≠ 0 :=
  fun h ↦ lift_spinSchrodingerRep_casimirC3_ne_zero μ₀ one_ne_zero (by rw [h, map_zero])

/-- `univCasimirC3 μ₀` is non-zero in `BargmannEnveloping μ₀` for every `μ₀ : ℝ`. -/
theorem univCasimirC3_ne_zero (μ₀ : ℝ) : univCasimirC3 μ₀ ≠ 0 := fun h ↦ by
  apply lift_spinSchrodingerRep_casimirC3_ne_zero μ₀ (c₃ := (1 : ℝ)) one_ne_zero
  rw [lift_casimirC3_eq_lift_univCasimirC3 (spinSchrodingerRep_genI μ₀ (1 : ℝ)), h, map_zero]

/-- Joint non-vacuity and Casimir non-triviality theorem: for `μ₀ ≠ 0` and `c₃ ≠ 0`,
`spinSchrodingerRep μ₀ c₃` is a faithful unit-central representation on the infinite-dimensional
space `Fin 3 → MvPolynomial (Fin 3) ℝ` in which all three Casimirs act as non-zero scalars. -/
theorem spinSchrodingerRep_casimir_nontrivial {μ₀ c₃ : ℝ} (hμ : μ₀ ≠ 0) (hc₃ : c₃ ≠ 0) :
    Function.Injective (spinSchrodingerRep μ₀ c₃) ∧
      ¬Module.Finite ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) ∧
      spinSchrodingerRep μ₀ c₃ (genI (1 / μ₀)) = 1 ∧
      UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC1 μ₀) ≠ 0 ∧
      UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC2 μ₀) ≠ 0 ∧
      UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ c₃) (casimirC3 μ₀) ≠ 0 :=
  ⟨spinSchrodingerRep_injective hμ c₃, not_module_finite_spinWaveSpace,
    spinSchrodingerRep_genI μ₀ c₃, lift_spinSchrodingerRep_casimirC1_ne_zero hμ c₃,
    lift_spinSchrodingerRep_casimirC2_ne_zero μ₀ c₃,
    lift_spinSchrodingerRep_casimirC3_ne_zero μ₀ hc₃⟩

end SpinSchrodingerRep

end Papers.arxiv_2309_01085
