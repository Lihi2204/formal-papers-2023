module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02654.Gaussian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Non-Gaussian Conjugation (Section 2)

This module formalizes Section 2 of *Extending Matchgate Simulation Methods to Universal Quantum
Circuits* (`arXiv:2302.02654`):

* **Lemma 3** (`majoranaMonomial_mul_comm_sign`, `main.tex:316-324`):
  $c_A c_B = (-1)^{|A||B| - |A \cap B|} c_B c_A$.
* **Equations (8)–(9) & Table 2** (`exp_I_smul_involution_eq_cos_add_sin`,
  `involution_conj_eq`, `involution_conj_of_commute`, `involution_conj_of_anticommute`,
  `nonGaussian_conj_mem_table2`, `main.tex:305-355`), plus a witness recording the commutator sign
  in `main.tex:309, 329` (`nonGaussian_conj_commutator_sign_witness`).
* **Theorem 4** (`Theorem: Odd Conjugation`, `main.tex:374-412`):
  `oddNonGaussianUnitary_conj_mem_of_odd`, `oddNonGaussianUnitary_conj_mem_of_even`,
  `oddConjugationOddLinearMap`, `oddConjugationEvenLinearMap`, `qubitY_eq_majorana_prod`, and the
  Jozsa–Miyake $\mathcal{L}_n^{(1)} \oplus \mathcal{L}_n^{(2)}$ invariance corollary.
* **Theorem 5** (`Theorem: Even Conjugation`, `main.tex:433-475`):
  - Compiling counterexamples (`not_zzGate_invariant_low_k1`, `not_zzGate_invariant_low_k2`,
    `not_zzGate_invariant_mid_k3`, `not_zzGate_invariant_high`) showing that the literal direct-sum
    domain invariance stated in `main.tex:437-443` fails for each branch.
  - Sharp repaired formulation (`zzGate_conj_mem_low`, `zzGate_conj_mem_mid`,
    `zzGate_conj_mem_high`, and linear maps `zzGateConjLinearMap_low`, `zzGateConjLinearMap_mid`,
    `zzGateConjLinearMap_high`) matching the paper's proof (`main.tex:448-475`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate

/-! ### Lemma 3 and symmetric-difference degree (Section 2.1, `main.tex:316-331`) -/

/-- Cardinality of the symmetric difference of two finite sets:
$|A \triangle B| = |A| + |B| - 2|A \cap B|$ (`main.tex:331`). -/
theorem card_symmDiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card = A.card + B.card - 2 * (A ∩ B).card := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  rw [hsd, Finset.card_union_of_disjoint hdisj]
  omega

private theorem sum_filter_lt_add_symm {α : Type*} [LinearOrder α] (A B : Finset α) :
    (∑ i ∈ A, (B.filter (· < i)).card) + (∑ j ∈ B, (A.filter (· < j)).card) + (A ∩ B).card =
      A.card * B.card := by
  classical
  let P : Finset (α × α) := A ×ˢ B
  let P_gt : Finset (α × α) := P.filter fun p ↦ p.2 < p.1
  let P_lt : Finset (α × α) := P.filter fun p ↦ p.1 < p.2
  let P_eq : Finset (α × α) := P.filter fun p ↦ p.1 = p.2
  have hgt : P_gt.card = ∑ i ∈ A, (B.filter (· < i)).card := by
    have h1 : P_gt = A.biUnion fun i ↦ (B.filter (· < i)).map
        ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨hi, hj⟩, hlt⟩
        exact ⟨i, hi, j, ⟨hj, hlt⟩, rfl⟩
      · rintro ⟨i', hi', j', ⟨hj', hlt⟩, hprod⟩
        cases hprod
        exact ⟨⟨hi', hj'⟩, hlt⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hlt : P_lt.card = ∑ j ∈ B, (A.filter (· < j)).card := by
    have h1 : P_lt = B.biUnion fun j ↦ (A.filter (· < j)).map
        ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [P_lt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨hi, hj⟩, hlt⟩
        exact ⟨j, hj, i, ⟨hi, hlt⟩, rfl⟩
      · rintro ⟨j', hj', i', ⟨hi', hlt⟩, hprod⟩
        cases hprod
        exact ⟨⟨hi', hj'⟩, hlt⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  have heq : P_eq.card = (A ∩ B).card := by
    have h1 : P_eq = (A ∩ B).map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [P_eq, P, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Finset.mem_inter]
      constructor
      · rintro ⟨⟨hi, hj⟩, rfl⟩
        exact ⟨i, ⟨hi, hj⟩, rfl⟩
      · rintro ⟨k, ⟨hkA, hkB⟩, hprod⟩
        cases hprod
        exact ⟨⟨hkA, hkB⟩, rfl⟩
    rw [h1, Finset.card_map]
  have hd1 : Disjoint P_gt P_lt :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ not_lt_of_gt h1 h2
  have hd2 : Disjoint (P_gt ∪ P_lt) P_eq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpeq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hgt' | hlt'
    · exact ne_of_gt (Finset.mem_filter.mp hgt').2 hpeq
    · exact ne_of_lt (Finset.mem_filter.mp hlt').2 hpeq
  have hunion : P_gt ∪ P_lt ∪ P_eq = P := by
    ext p
    simp only [Finset.mem_union, P_gt, P_lt, P_eq, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
      · exact Or.inl (Or.inl ⟨hp, h3⟩)
  calc
    (∑ i ∈ A, (B.filter (· < i)).card) + (∑ j ∈ B, (A.filter (· < j)).card) + (A ∩ B).card
      = P_gt.card + P_lt.card + P_eq.card := by rw [hgt, hlt, heq]
    _ = (P_gt ∪ P_lt ∪ P_eq).card := by
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    _ = P.card := by rw [hunion]
    _ = A.card * B.card := Finset.card_product A B

/-- **Lemma 3** (`main.tex:316-324`): for Majorana monomials $c_A \in L_n^{(d)}$ and
$c_B \in L_n^{(k)}$ with overlap $l = |A \cap B|$,
$$c_A c_B = (-1)^{dk - l} c_B c_A.$$ -/
theorem majoranaMonomial_mul_comm_sign (n : ℕ) (A B : Finset (Fin (2 * n))) :
    majoranaMonomial n A * majoranaMonomial n B =
      ((-1 : ℂ) ^ (A.card * B.card - (A ∩ B).card)) •
        (majoranaMonomial n B * majoranaMonomial n A) := by
  rw [majoranaMonomial_mul, majoranaMonomial_mul, symmDiff_comm, smul_smul]
  congr 1
  set a : ℕ := ∑ i ∈ A, (B.filter (· < i)).card
  set b : ℕ := ∑ j ∈ B, (A.filter (· < j)).card
  have hsum : a + b = A.card * B.card - (A ∩ B).card := by
    have h := sum_filter_lt_add_symm A B
    omega
  rw [← hsum, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ### Involution exponentials, Equations (8)–(9), and Table 2 (`main.tex:305-355`) -/

/-- Euler formula for a matrix involution: if $G^2 = I$, then
$\exp(i \varphi G) = \cos(\varphi) I + i \sin(\varphi) G$. -/
theorem exp_I_smul_involution_eq_cos_add_sin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G * G = 1) (φ : ℝ) :
    NormedSpace.exp ((Complex.I * (φ : ℂ)) • G) =
      ((Real.cos φ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (Complex.I * ((Real.sin φ : ℝ) : ℂ)) • G := by
  let X : Matrix ι ι ℂ := Complex.I • G
  let E : ℝ → Matrix ι ι ℂ := fun t ↦
    ((Real.cos t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * ((Real.sin t : ℝ) : ℂ)) • G
  have hE_deriv : ∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun u : ℝ ↦ E u i j) ((X * E t) i j) t := by
    intro t i j
    have hfun : (fun u : ℝ ↦ E u i j) = fun u : ℝ ↦
        ((Real.cos u : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j +
          (Complex.I * ((Real.sin u : ℝ) : ℂ)) * G i j := by
      ext u
      simp [E]
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ ↦ ((Real.cos u : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j)
        (((-Real.sin t : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j) t :=
      ((Real.hasDerivAt_cos t).ofReal_comp).mul_const _
    have h2 : HasDerivAt (fun u : ℝ ↦ (Complex.I * ((Real.sin u : ℝ) : ℂ)) * G i j)
        ((Complex.I * ((Real.cos t : ℝ) : ℂ)) * G i j) t :=
      (((Real.hasDerivAt_sin t).ofReal_comp).const_mul Complex.I).mul_const _
    have hval :
        (((-Real.sin t : ℝ) : ℂ) * (1 : Matrix ι ι ℂ) i j +
          (Complex.I * ((Real.cos t : ℝ) : ℂ)) * G i j) = (X * E t) i j := by
      have hXE : X * E t =
          (((-Real.sin t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) +
            (Complex.I * ((Real.cos t : ℝ) : ℂ)) • G := by
        simp only [X, E, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hG,
          smul_smul]
        rw [add_comm]
        congr 1
        · congr 1
          calc
            Complex.I * (Real.sin t : ℂ) * Complex.I
              = (Complex.I * Complex.I) * (Real.sin t : ℂ) := by ring
            _ = ((-Real.sin t : ℝ) : ℂ) := by rw [Complex.I_mul_I]; simp
        · congr 1
          ring
      have hij := congr_fun (congr_fun hXE i) j
      simpa using hij.symm
    exact hval ▸ (h1.add h2)
  have hprod_deriv : ∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • (-X)) * E u) i j) 0 t := by
    intro t i j
    have hfun : (fun u : ℝ ↦ (NormedSpace.exp (u • (-X)) * E u) i j) =
        fun u : ℝ ↦ ∑ k : ι, NormedSpace.exp (u • (-X)) i k * E u k j := by
      ext u; rfl
    rw [hfun]
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ k : ι, NormedSpace.exp (u • (-X)) i k * E u k j)
        (∑ k : ι,
          ((NormedSpace.exp (t • (-X)) * (-X)) i k * E t k j +
            NormedSpace.exp (t • (-X)) i k * (X * E t) k j)) t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (hasDerivAt_matrix_exp_smul (-X) t i k).mul (hE_deriv t k j)
    have hzero :
        (∑ k : ι,
          ((NormedSpace.exp (t • (-X)) * (-X)) i k * E t k j +
            NormedSpace.exp (t • (-X)) i k * (X * E t) k j)) = 0 := by
      rw [Finset.sum_add_distrib]
      change (NormedSpace.exp (t • (-X)) * (-X) * E t) i j +
        (NormedSpace.exp (t • (-X)) * (X * E t)) i j = 0
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_apply, neg_add_cancel]
    exact hzero ▸ hsum
  have hconst : NormedSpace.exp (φ • (-X)) * E φ = 1 := by
    ext i j
    have hc := is_const_of_deriv_eq_zero
      (fun t ↦ (hprod_deriv t i j).differentiableAt)
      (fun t ↦ (hprod_deriv t i j).deriv) φ 0
    rw [hc, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    simp [E]
  have hsmul : (Complex.I * (φ : ℂ)) • G = φ • X := by
    ext i j
    simp only [X, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  rw [hsmul]
  calc
    NormedSpace.exp (φ • X) = NormedSpace.exp (φ • X) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (φ • X) * (NormedSpace.exp (φ • (-X)) * E φ) := by rw [hconst]
    _ = (NormedSpace.exp (φ • X) * NormedSpace.exp (-(φ • X))) * E φ := by
        rw [smul_neg, Matrix.mul_assoc]
    _ = E φ := by rw [Matrix.exp_mul_exp_neg, Matrix.one_mul]

/-- Hermitian-involution unitary $V = e^{i \varphi G}$ is unitary whenever $G^\dagger = G$ and
$G^2 = I$. -/
theorem exp_I_smul_involution_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hGh : Gᴴ = G) (hG : G * G = 1) (φ : ℝ) :
    (NormedSpace.exp ((Complex.I * (φ : ℂ)) • G))ᴴ =
      ((Real.cos φ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        (Complex.I * ((Real.sin φ : ℝ) : ℂ)) • G := by
  rw [exp_I_smul_involution_eq_cos_add_sin hG φ]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hGh,
    star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    sub_eq_add_neg]

/-- **Equation (8)** (`Equation: Non-Gaussian Conjugation`, `main.tex:305-311`): conjugation of any
operator $M$ by $V = e^{i \frac{\theta}{2} G}$ for a Hermitian involution $G^\dagger = G$,
$G^2 = I$. Note the exact commutator is $M G - G M$ (opposite to the sign typo at
`main.tex:309`). -/
theorem involution_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hGh : Gᴴ = G) (hG : G * G = 1) (θ : ℝ) (M : Matrix ι ι ℂ) :
    (NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G))ᴴ * M *
        NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G) =
      (((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)) • M +
        (((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)) • (G * M * G) +
        (Complex.I * (((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ))) • (M * G - G * M) := by
  rw [exp_I_smul_involution_conjTranspose hGh hG (θ / 2),
    exp_I_smul_involution_eq_cos_add_sin hG (θ / 2)]
  set c : ℂ := (Real.cos (θ / 2) : ℂ)
  set s : ℂ := (Real.sin (θ / 2) : ℂ)
  have h1 : (c • (1 : Matrix ι ι ℂ) - (Complex.I * s) • G) * M * (c • 1 + (Complex.I * s) • G) =
      (c * c) • M + (s * s) • (G * M * G) + (Complex.I * (s * c)) • (M * G - G * M) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, Matrix.neg_mul,
      smul_neg, sub_eq_add_neg]
    have hII : -(Complex.I * s * (Complex.I * s)) = s * s := by
      calc
        -(Complex.I * s * (Complex.I * s)) = -(Complex.I * Complex.I) * (s * s) := by ring
        _ = s * s := by rw [Complex.I_mul_I]; ring
    have hsc : Complex.I * s * c = Complex.I * (s * c) := by ring
    have hcs : c * (Complex.I * s) = Complex.I * (s * c) := by ring
    rw [hsc, hcs, Matrix.mul_assoc G M G]
    have hneg : -((Complex.I * s * (Complex.I * s)) • (G * (M * G))) =
        (s * s) • (G * (M * G)) := by
      rw [← neg_smul, hII]
    rw [hneg]
    abel
  simpa [c, s, sq, Complex.ofReal_mul] using h1

/-- Commuting case of non-Gaussian conjugation (`main.tex:326`): if $G M = M G$, conjugation by
$V = e^{i \frac{\theta}{2} G}$ fixes $M$. -/
theorem involution_conj_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hGh : Gᴴ = G) (hG : G * G = 1) (θ : ℝ) {M : Matrix ι ι ℂ}
    (hcomm : G * M = M * G) :
    (NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G))ᴴ * M *
        NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G) = M := by
  rw [involution_conj_eq hGh hG θ M, hcomm, sub_self, smul_zero, add_zero, Matrix.mul_assoc,
    hG, Matrix.mul_one, ← add_smul, ← Complex.ofReal_add,
    Real.cos_sq_add_sin_sq, Complex.ofReal_one, one_smul]

/-- **Equation (9)** (`Equation: Non-gaussian rotation`, `main.tex:327-330`): if $G M = - M G$,
conjugation by $V = e^{i \frac{\theta}{2} G}$ rotates $M$ into $\mathrm{span}\{M, G M\}$ via
$V^\dagger M V = \cos(\theta) M - i \sin(\theta) G M$. -/
theorem involution_conj_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hGh : Gᴴ = G) (hG : G * G = 1) (θ : ℝ) {M : Matrix ι ι ℂ}
    (hanti : G * M = -(M * G)) :
    (NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G))ᴴ * M *
        NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • G) =
      ((Real.cos θ : ℝ) : ℂ) • M - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • (G * M) := by
  rw [involution_conj_eq hGh hG θ M]
  have hMG : M * G = -(G * M) := by rw [hanti, neg_neg]
  have hGMG : G * M * G = -M := by
    rw [Matrix.mul_assoc, hMG, Matrix.mul_neg, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have hsub : M * G - G * M = (-2 : ℂ) • (G * M) := by
    rw [hMG, neg_smul, two_smul]
    abel
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h.symm
  have hsin : 2 * (Real.sin (θ / 2) * Real.cos (θ / 2)) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith
  rw [hGMG, hsub, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← Complex.ofReal_sub, hcos, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [← hsin]
  push_cast
  ring

/-- Sign witness for `main.tex:309, 329`: with $n = 1$, $G = c_0$, $M = c_1$,
$\theta = \pi / 2$, and $V = e^{i (\theta / 2) c_0}$, we have
$V^\dagger c_1 V = -i c_0 c_1 \neq +i c_0 c_1$. -/
theorem nonGaussian_conj_commutator_sign_witness :
    (NormedSpace.exp ((Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) • majoranaOp 1 ⟨0, by omega⟩))ᴴ *
        majoranaOp 1 ⟨1, by omega⟩ *
        NormedSpace.exp ((Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) • majoranaOp 1 ⟨0, by omega⟩) ≠
      ((Real.cos (Real.pi / 2) : ℝ) : ℂ) • majoranaOp 1 ⟨1, by omega⟩ +
        (Complex.I * ((Real.sin (Real.pi / 2) : ℝ) : ℂ)) •
          (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) := by
  have hGh : (majoranaOp 1 ⟨0, by omega⟩)ᴴ = majoranaOp 1 ⟨0, by omega⟩ :=
    (majoranaOp_isHermitian 1 ⟨0, by omega⟩).eq
  have hG2 : majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨0, by omega⟩ = 1 :=
    majoranaOp_mul_self 1 ⟨0, by omega⟩
  have hanti : majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩ =
      -(majoranaOp 1 ⟨1, by omega⟩ * majoranaOp 1 ⟨0, by omega⟩) :=
    majoranaOp_mul_comm_of_ne 1 (by decide)
  rw [involution_conj_of_anticommute hGh hG2 (Real.pi / 2) hanti, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, zero_smul, zero_sub, zero_add, Complex.ofReal_one, mul_one]
  intro heq
  have h2 : (2 * Complex.I) • (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) = 0 := by
    have hsub : Complex.I • (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) -
        (-(Complex.I • (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩))) = 0 := by
      rw [heq, sub_self]
    rw [sub_neg_eq_add, ← add_smul] at hsub
    simpa [two_mul] using hsub
  have hzero : majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩ = 0 := by
    have hcoeff : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (smul_eq_zero.mp h2).resolve_left hcoeff
  have hsq := congr_arg (fun X ↦ X * X) hzero
  rw [Matrix.zero_mul] at hsq
  have hprod : (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) *
      (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) = -1 := by
    calc
      (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) *
          (majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩)
        = majoranaOp 1 ⟨0, by omega⟩ * (majoranaOp 1 ⟨1, by omega⟩ * majoranaOp 1 ⟨0, by omega⟩) *
            majoranaOp 1 ⟨1, by omega⟩ := by simp only [Matrix.mul_assoc]
      _ = majoranaOp 1 ⟨0, by omega⟩ *
            (-(majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩)) *
            majoranaOp 1 ⟨1, by omega⟩ := by
          have h10 : majoranaOp 1 ⟨1, by omega⟩ * majoranaOp 1 ⟨0, by omega⟩ =
              -(majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩) := by
            rw [hanti, neg_neg]
          rw [h10]
      _ = -((majoranaOp 1 ⟨0, by omega⟩ * majoranaOp 1 ⟨0, by omega⟩) *
            (majoranaOp 1 ⟨1, by omega⟩ * majoranaOp 1 ⟨1, by omega⟩)) := by
          rw [Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [majoranaOp_mul_self, majoranaOp_mul_self, Matrix.mul_one]
  rw [hprod] at hsq
  have h00 := congr_fun (congr_fun hsq (fun _ ↦ false)) (fun _ ↦ false)
  simp at h00

private theorem sum_filter_lt_self_eq_choose_two {α : Type*} [LinearOrder α] (S : Finset α) :
    ∑ i ∈ S, (S.filter (· < i)).card = S.card.choose 2 := by
  have h := sum_filter_lt_add_symm S S
  rw [Finset.inter_self] at h
  have h2 : 2 * (∑ i ∈ S, (S.filter (· < i)).card) = S.card * (S.card - 1) := by
    have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [Nat.choose_two_right]
  omega

/-- Product of an ordered Majorana monomial with itself is $(-1)^{\binom{|A|}{2}} I$. -/
theorem majoranaMonomial_mul_self (n : ℕ) (A : Finset (Fin (2 * n))) :
    majoranaMonomial n A * majoranaMonomial n A =
      ((-1 : ℂ) ^ (A.card.choose 2)) • (1 : QubitMat n) := by
  rw [majoranaMonomial_mul, symmDiff_self, Finset.bot_eq_empty, majoranaMonomial_empty,
    sum_filter_lt_self_eq_choose_two]

private theorem majoranaMonomial_conjTranspose (n : ℕ) (A : Finset (Fin (2 * n))) :
    (majoranaMonomial n A)ᴴ = ((-1 : ℂ) ^ (A.card.choose 2)) • majoranaMonomial n A := by
  have hrev : ∀ l : List (Fin (2 * n)), l.Pairwise (· < ·) →
      ((l.map (majoranaOp n)).prod)ᴴ =
        ((-1 : ℂ) ^ (l.length.choose 2)) • (l.map (majoranaOp n)).prod := by
    intro l
    induction l with
    | nil =>
      intro _; simp
    | cons a t ih =>
      intro hpw
      have hpw_t : t.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have ha_lt : ∀ b ∈ t, a < b := (List.pairwise_cons.mp hpw).1
      rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
        (majoranaOp_isHermitian n a).eq, ih hpw_t, Matrix.smul_mul]
      have hcomm : (t.map (majoranaOp n)).prod * majoranaOp n a =
          ((-1 : ℂ) ^ t.length) • (majoranaOp n a * (t.map (majoranaOp n)).prod) := by
        clear ih hpw hpw_t
        induction t with
        | nil => simp
        | cons b u ihu =>
          have hab : a < b := ha_lt b (by simp)
          have hau : ∀ c ∈ u, a < c := fun c hc ↦ ha_lt c (by simp [hc])
          rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ihu hau, Matrix.mul_smul,
            ← Matrix.mul_assoc, majoranaOp_mul_comm_of_ne n (ne_of_gt hab), Matrix.neg_mul,
            Matrix.mul_assoc, smul_neg, ← neg_smul, List.length_cons, pow_succ]
          congr 1
          ring
      rw [hcomm, smul_smul, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
      congr 1
      ring
  rw [majoranaMonomial_eq_list_prod]
  have hpw_le : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hnd : (A.sort (· ≤ ·)).Nodup := Finset.sort_nodup A (· ≤ ·)
  have hpw_lt : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hpw_le) i j hi hj hij)
      ((List.pairwise_iff_getElem.mp hnd) i j hi hj hij)
  simpa [Finset.length_sort] using hrev (A.sort (· ≤ ·)) hpw_lt

/-- Hermitian involutive generator associated with a degree-$d$ Majorana monomial $c_A$:
$c_A$ when $\binom{d}{2}$ is even ($d \equiv 0, 1 \pmod 4$) and $i c_A$ when $\binom{d}{2}$ is odd
($d \equiv 2, 3 \pmod 4$). -/
noncomputable def hermitianMajoranaMonomial (n : ℕ) (A : Finset (Fin (2 * n))) : QubitMat n :=
  (if Even (A.card.choose 2) then (1 : ℂ) else Complex.I) • majoranaMonomial n A

/-- `hermitianMajoranaMonomial n A` is Hermitian. -/
theorem hermitianMajoranaMonomial_isHermitian (n : ℕ) (A : Finset (Fin (2 * n))) :
    (hermitianMajoranaMonomial n A)ᴴ = hermitianMajoranaMonomial n A := by
  unfold hermitianMajoranaMonomial
  rw [Matrix.conjTranspose_smul, majoranaMonomial_conjTranspose, smul_smul]
  by_cases he : Even (A.card.choose 2)
  · simp [he, he.neg_one_pow]
  · have ho : Odd (A.card.choose 2) := Nat.not_even_iff_odd.mp he
    simp [he, ho.neg_one_pow]

/-- `hermitianMajoranaMonomial n A` squares to the identity matrix. -/
theorem hermitianMajoranaMonomial_mul_self (n : ℕ) (A : Finset (Fin (2 * n))) :
    hermitianMajoranaMonomial n A * hermitianMajoranaMonomial n A = 1 := by
  unfold hermitianMajoranaMonomial
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, majoranaMonomial_mul_self, smul_smul]
  by_cases he : Even (A.card.choose 2)
  · simp [he, he.neg_one_pow]
  · have ho : Odd (A.card.choose 2) := Nat.not_even_iff_odd.mp he
    simp [he, ho.neg_one_pow, Complex.I_mul_I]

/-- **Table 2** (`Table: Non-Gaussian`, `main.tex:334-355`): under conjugation by a degree-$d$
non-Gaussian unitary $V = e^{i \frac{\theta}{2} G_A}$ ($G_A = \mathrm{hermitianMajoranaMonomial}\,
n\,A$), a degree-$k$ monomial $c_B$ is fixed in $\mathcal{L}_n^{(k)}$ when $dk - l$ is even and
maps into $\mathcal{L}_n^{(k)} \sqcup \mathcal{L}_n^{(k + d - 2l)}$ when $dk - l$ is odd, where
$l = |A \cap B|$. -/
theorem nonGaussian_conj_mem_table2 (n : ℕ) (A B : Finset (Fin (2 * n))) (θ : ℝ) :
    let V := NormedSpace.exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • hermitianMajoranaMonomial n A)
    if Even (A.card * B.card - (A ∩ B).card) then
      Vᴴ * majoranaMonomial n B * V = majoranaMonomial n B ∧
      Vᴴ * majoranaMonomial n B * V ∈ majoranaSpan n B.card
    else
      Vᴴ * majoranaMonomial n B * V ∈
        majoranaSpan n B.card ⊔ majoranaSpan n (A.card + B.card - 2 * (A ∩ B).card) := by
  intro V
  have hGh := hermitianMajoranaMonomial_isHermitian n A
  have hG2 := hermitianMajoranaMonomial_mul_self n A
  by_cases he : Even (A.card * B.card - (A ∩ B).card)
  · simp only [he, ↓reduceIte]
    have hcomm : hermitianMajoranaMonomial n A * majoranaMonomial n B =
        majoranaMonomial n B * hermitianMajoranaMonomial n A := by
      unfold hermitianMajoranaMonomial
      rw [Matrix.smul_mul, Matrix.mul_smul, majoranaMonomial_mul_comm_sign n A B, he.neg_one_pow,
        one_smul]
    have hfix : Vᴴ * majoranaMonomial n B * V = majoranaMonomial n B :=
      involution_conj_of_commute hGh hG2 θ hcomm
    exact ⟨hfix, by rw [hfix]; exact majoranaMonomial_mem_majoranaSpan n B⟩
  · simp only [he, ↓reduceIte]
    have ho : Odd (A.card * B.card - (A ∩ B).card) := Nat.not_even_iff_odd.mp he
    have hanti : hermitianMajoranaMonomial n A * majoranaMonomial n B =
        -(majoranaMonomial n B * hermitianMajoranaMonomial n A) := by
      unfold hermitianMajoranaMonomial
      rw [Matrix.smul_mul, Matrix.mul_smul, majoranaMonomial_mul_comm_sign n A B, ho.neg_one_pow,
        neg_smul, one_smul, smul_neg]
    rw [involution_conj_of_anticommute hGh hG2 θ hanti]
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (majoranaMonomial_mem_majoranaSpan n B))
    · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
      unfold hermitianMajoranaMonomial
      rw [Matrix.smul_mul, majoranaMonomial_mul, smul_smul]
      refine Submodule.smul_mem _ _ ?_
      have hcard := card_symmDiff_eq A B
      simpa [hcard] using majoranaMonomial_mem_majoranaSpan n (symmDiff A B)

/-! ### Section 2.2: Theorem 4 (`Theorem: Odd Conjugation`, `main.tex:374-412`) -/

/-- Formula for `oddNonGaussianUnitary n μ θ` as a linear combination of $I$ and $c_\mu$. -/
theorem oddNonGaussianUnitary_eq_cos_add_sin (n : ℕ) (μ : Fin (2 * n)) (θ : ℝ) :
    oddNonGaussianUnitary n μ θ =
      ((Real.cos θ : ℝ) : ℂ) • (1 : QubitMat n) +
        (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • majoranaOp n μ := by
  rw [oddNonGaussianUnitary_eq_exp]
  exact exp_I_smul_involution_eq_cos_add_sin (majoranaOp_mul_self n μ) θ

/-- `oddNonGaussianUnitary n μ θ` is unitary. -/
theorem oddNonGaussianUnitary_mem_unitaryGroup (n : ℕ) (μ : Fin (2 * n)) (θ : ℝ) :
    oddNonGaussianUnitary n μ θ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (oddNonGaussianUnitary n μ θ)ᴴ * oddNonGaussianUnitary n μ θ = 1
  rw [oddNonGaussianUnitary_eq_exp,
    exp_I_smul_involution_conjTranspose (majoranaOp_isHermitian n μ).eq (majoranaOp_mul_self n μ) θ,
    exp_I_smul_involution_eq_cos_add_sin (majoranaOp_mul_self n μ) θ]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, majoranaOp_mul_self, smul_sub, smul_smul]
  have h1 :
      (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • (1 : QubitMat n) -
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) • majoranaOp n μ +
        ((Complex.I * ((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • majoranaOp n μ -
          (Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) •
            (1 : QubitMat n)) =
      (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) •
          (1 : QubitMat n) := by
    have hcross :
        ((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
          Complex.I * ((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by ring
    rw [hcross, sub_smul]
    abel
  rw [h1]
  have hcoeff :
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) = 1 := by
    calc
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
          Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))
        = ((Real.cos θ : ℝ) : ℂ) ^ 2 - (Complex.I * Complex.I) * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
            ring
      _ = (((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I]; push_cast; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [hcoeff, one_smul]

private theorem oddNonGaussianUnitary_conj_monomial (n : ℕ) (μ : Fin (2 * n)) (θ : ℝ)
    (S : Finset (Fin (2 * n))) :
    (oddNonGaussianUnitary n μ θ)ᴴ * majoranaMonomial n S * oddNonGaussianUnitary n μ θ =
      if Even (S.card - (if μ ∈ S then 1 else 0)) then
        majoranaMonomial n S
      else
        ((Real.cos (2 * θ) : ℝ) : ℂ) • majoranaMonomial n S -
          (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) •
            (majoranaOp n μ * majoranaMonomial n S) := by
  have h2θ : (2 * θ) / 2 = θ := by ring
  have hV : oddNonGaussianUnitary n μ θ =
      NormedSpace.exp ((Complex.I * (((2 * θ) / 2 : ℝ) : ℂ)) • majoranaOp n μ) := by
    rw [h2θ, oddNonGaussianUnitary_eq_exp]
  rw [hV]
  have hinter : (({μ} : Finset (Fin (2 * n))) ∩ S).card = if μ ∈ S then 1 else 0 := by
    by_cases hμ : μ ∈ S
    · have : ({μ} : Finset (Fin (2 * n))) ∩ S = {μ} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, hμ⟩
      simp [hμ]
    · have : ({μ} : Finset (Fin (2 * n))) ∩ S = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩; exact hμ hx
      simp [this, hμ]
  have hcomm_sign : majoranaOp n μ * majoranaMonomial n S =
      ((-1 : ℂ) ^ (S.card - (if μ ∈ S then 1 else 0))) •
        (majoranaMonomial n S * majoranaOp n μ) := by
    have h := majoranaMonomial_mul_comm_sign n {μ} S
    rw [majoranaMonomial_singleton, Finset.card_singleton, one_mul, hinter] at h
    exact h
  by_cases he : Even (S.card - (if μ ∈ S then 1 else 0))
  · simp only [he, ↓reduceIte]
    have hcomm : majoranaOp n μ * majoranaMonomial n S = majoranaMonomial n S * majoranaOp n μ := by
      rw [hcomm_sign, he.neg_one_pow, one_smul]
    exact involution_conj_of_commute (majoranaOp_isHermitian n μ).eq
      (majoranaOp_mul_self n μ) (2 * θ) hcomm
  · simp only [he, ↓reduceIte]
    have ho : Odd (S.card - (if μ ∈ S then 1 else 0)) := Nat.not_even_iff_odd.mp he
    have hanti : majoranaOp n μ * majoranaMonomial n S =
        -(majoranaMonomial n S * majoranaOp n μ) := by
      rw [hcomm_sign, ho.neg_one_pow, neg_smul, one_smul]
    exact involution_conj_of_anticommute (majoranaOp_isHermitian n μ).eq
      (majoranaOp_mul_self n μ) (2 * θ) hanti

/-- **Theorem 4 (odd $k$)** (`Theorem: Odd Conjugation`, `main.tex:374-410`): for odd $k$,
conjugation by a degree-1 non-Gaussian unitary $V = e^{i \theta c_\mu}$ preserves the subspace
$\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+1)}$. -/
theorem oddNonGaussianUnitary_conj_mem_of_odd (n k : ℕ) (hk : Odd k) (μ : Fin (2 * n)) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k ⊔ majoranaSpan n (k + 1)) :
    (oddNonGaussianUnitary n μ θ)ᴴ * M * oddNonGaussianUnitary n μ θ ∈
      majoranaSpan n k ⊔ majoranaSpan n (k + 1) := by
  have hsingle : ∀ S : Finset (Fin (2 * n)), S.card = k ∨ S.card = k + 1 →
      (oddNonGaussianUnitary n μ θ)ᴴ * majoranaMonomial n S * oddNonGaussianUnitary n μ θ ∈
        majoranaSpan n k ⊔ majoranaSpan n (k + 1) := by
    intro S hS
    rw [oddNonGaussianUnitary_conj_monomial]
    rcases hS with hSk | hSk1
    · by_cases hμ : μ ∈ S
      · have he : Even (S.card - (if μ ∈ S then 1 else 0)) := by
          simp only [hμ, ↓reduceIte, hSk]
          rcases hk with ⟨r, rfl⟩
          exact ⟨r, by omega⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc he).elim]
        exact Submodule.mem_sup_left (hSk ▸ majoranaMonomial_mem_majoranaSpan n S)
      · have ho : ¬ Even (S.card - (if μ ∈ S then 1 else 0)) := by
          simp only [hμ, ↓reduceIte, Nat.sub_zero, hSk]
          exact Nat.not_even_iff_odd.mpr hk
        rw [ite_eq_right_iff.mpr fun hc ↦ (ho hc).elim]
        refine Submodule.sub_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (hSk ▸ majoranaMonomial_mem_majoranaSpan n S))
        · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
          rw [← majoranaMonomial_singleton, majoranaMonomial_mul]
          refine Submodule.smul_mem _ _ ?_
          have hcard : (symmDiff ({μ} : Finset (Fin (2 * n))) S).card = k + 1 := by
            rw [card_symmDiff_eq, Finset.card_singleton, hSk]
            have hinter : (({μ} : Finset (Fin (2 * n))) ∩ S).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have h1 := (Finset.mem_inter.mp hx).1
              have h2 := (Finset.mem_inter.mp hx).2
              rw [Finset.mem_singleton] at h1
              exact hμ (h1 ▸ h2)
            omega
          simpa [hcard] using majoranaMonomial_mem_majoranaSpan n (symmDiff {μ} S)
    · by_cases hμ : μ ∈ S
      · have ho : ¬ Even (S.card - (if μ ∈ S then 1 else 0)) := by
          simp only [hμ, ↓reduceIte, hSk1, Nat.add_sub_cancel]
          exact Nat.not_even_iff_odd.mpr hk
        rw [ite_eq_right_iff.mpr fun hc ↦ (ho hc).elim]
        refine Submodule.sub_mem _ ?_ ?_
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (hSk1 ▸ majoranaMonomial_mem_majoranaSpan n S))
        · refine Submodule.mem_sup_left (Submodule.smul_mem _ _ ?_)
          rw [← majoranaMonomial_singleton, majoranaMonomial_mul]
          refine Submodule.smul_mem _ _ ?_
          have hcard : (symmDiff ({μ} : Finset (Fin (2 * n))) S).card = k := by
            rw [card_symmDiff_eq, Finset.card_singleton, hSk1]
            have hinter : (({μ} : Finset (Fin (2 * n))) ∩ S).card = 1 := by
              have : ({μ} : Finset (Fin (2 * n))) ∩ S = {μ} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
                · exact And.left
                · rintro rfl; exact ⟨rfl, hμ⟩
              simp [this]
            omega
          simpa [hcard] using majoranaMonomial_mem_majoranaSpan n (symmDiff {μ} S)
      · have he : Even (S.card - (if μ ∈ S then 1 else 0)) := by
          simp only [hμ, ↓reduceIte, Nat.sub_zero, hSk1]
          rcases hk with ⟨r, rfl⟩
          exact ⟨r + 1, by omega⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc he).elim]
        exact Submodule.mem_sup_right (hSk1 ▸ majoranaMonomial_mem_majoranaSpan n S)
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Submodule.mem_sup.mp hM
  rw [Matrix.mul_add, Matrix.add_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [majoranaSpan_eq_span] at hM₁
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM₁
    · rintro _ ⟨S, hSk, rfl⟩; exact hsingle S (Or.inl hSk)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx
  · rw [majoranaSpan_eq_span] at hM₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM₂
    · rintro _ ⟨S, hSk1, rfl⟩; exact hsingle S (Or.inr hSk1)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- **Theorem 4 (even $k$)** (`Theorem: Odd Conjugation`, `main.tex:374-410`): for even $k$,
conjugation by a degree-1 non-Gaussian unitary $V = e^{i \theta c_\mu}$ preserves the subspace
$\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k-1)}$ (including $k = 0$, where it fixes
$\mathcal{L}_n^{(0)}$). -/
theorem oddNonGaussianUnitary_conj_mem_of_even (n k : ℕ) (hk : Even k) (μ : Fin (2 * n)) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k ⊔ majoranaSpan n (k - 1)) :
    (oddNonGaussianUnitary n μ θ)ᴴ * M * oddNonGaussianUnitary n μ θ ∈
      majoranaSpan n k ⊔ majoranaSpan n (k - 1) := by
  rcases hk with ⟨r, rfl⟩
  cases r with
  | zero =>
    simp only [Nat.zero_add, Nat.zero_sub, sup_idem] at hM ⊢
    rw [majoranaSpan_eq_span] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨S, hS0, rfl⟩
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      rw [oddNonGaussianUnitary_conj_monomial]
      have hmem0 := majoranaMonomial_mem_majoranaSpan n (∅ : Finset (Fin (2 * n)))
      simp only [Finset.card_empty] at hmem0
      simpa using hmem0
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx
  | succ r =>
    have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hk1 : r + 1 + (r + 1) - 1 = 2 * r + 1 := by omega
    have hk2 : 2 * r + 1 + 1 = r + 1 + (r + 1) := by omega
    rw [hk1, sup_comm, ← hk2] at hM ⊢
    exact oddNonGaussianUnitary_conj_mem_of_odd n (2 * r + 1) hodd μ θ hM

/-- Linear map $R_V^{(k)} : \mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+1)} \to
\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+1)}$ for odd $k$ (`Theorem: Odd Conjugation`,
`main.tex:381-383`). -/
noncomputable def oddConjugationOddLinearMap (n k : ℕ) (hk : Odd k) (μ : Fin (2 * n)) (θ : ℝ) :
    ↥(majoranaSpan n k ⊔ majoranaSpan n (k + 1)) →ₗ[ℂ]
      ↥(majoranaSpan n k ⊔ majoranaSpan n (k + 1)) where
  toFun M := ⟨(oddNonGaussianUnitary n μ θ)ᴴ * M.1 * oddNonGaussianUnitary n μ θ,
    oddNonGaussianUnitary_conj_mem_of_odd n k hk μ θ M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-- Linear map $R_V^{(k)} : \mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k-1)} \to
\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k-1)}$ for even $k$ (`Theorem: Odd Conjugation`,
`main.tex:384-386`). -/
noncomputable def oddConjugationEvenLinearMap (n k : ℕ) (hk : Even k) (μ : Fin (2 * n)) (θ : ℝ) :
    ↥(majoranaSpan n k ⊔ majoranaSpan n (k - 1)) →ₗ[ℂ]
      ↥(majoranaSpan n k ⊔ majoranaSpan n (k - 1)) where
  toFun M := ⟨(oddNonGaussianUnitary n μ θ)ᴴ * M.1 * oddNonGaussianUnitary n μ θ,
    oddNonGaussianUnitary_conj_mem_of_even n k hk μ θ M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-- Jozsa–Miyake simulability corollary (`main.tex:412`): both Gaussian unitaries and degree-1
non-Gaussian unitaries preserve $\mathcal{L}_n^{(1)} \oplus \mathcal{L}_n^{(2)}$, which has
dimension $2n + \binom{2n}{2}$. -/
theorem gaussian_and_odd_preserve_span_one_two (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α) (μ : Fin (2 * n)) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n 1 ⊔ majoranaSpan n 2) :
    (gaussianUnitary n α)ᴴ * M * gaussianUnitary n α ∈ majoranaSpan n 1 ⊔ majoranaSpan n 2 ∧
      (oddNonGaussianUnitary n μ θ)ᴴ * M * oddNonGaussianUnitary n μ θ ∈
        majoranaSpan n 1 ⊔ majoranaSpan n 2 := by
  refine ⟨?_, oddNonGaussianUnitary_conj_mem_of_odd n 1 odd_one μ θ hM⟩
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Submodule.mem_sup.mp hM
  rw [Matrix.mul_add, Matrix.add_mul]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (gaussianUnitary_conj_mem_majoranaSpan n 1 hα hM₁))
    (Submodule.mem_sup_right (gaussianUnitary_conj_mem_majoranaSpan n 2 hα hM₂))

/-- Jordan–Wigner odd-degree representation of $Y_j$ (`main.tex:372`):
$Y_j = (-i)^j \left(\prod_{r < j} c_{2r} c_{2r+1}\right) c_{2j+1}$, which is a degree-$(2j+1)$
Majorana monomial up to phase $(-i)^j$. -/
theorem qubitY_eq_majorana_prod (n : ℕ) (j : Fin n) :
    qubitY n j =
      ((-Complex.I) ^ j.val) •
        (((List.finRange j.val).map fun r : Fin j.val ↦
            majoranaOp n ⟨2 * r.val, by omega⟩ * majoranaOp n ⟨2 * r.val + 1, by omega⟩).prod *
          majoranaOp n ⟨2 * j.val + 1, by omega⟩) := by
  have hprod :
      ((List.finRange j.val).map fun r : Fin j.val ↦
          majoranaOp n ⟨2 * r.val, by omega⟩ * majoranaOp n ⟨2 * r.val + 1, by omega⟩).prod =
        (Complex.I ^ j.val) •
          pauliString n (fun q : Fin n ↦ if q.val < j.val then .Z else .I) := by
    have hgen : ∀ (m : ℕ) (hm : m ≤ n),
        ((List.finRange m).map fun r : Fin m ↦
            majoranaOp n ⟨2 * r.val, by omega⟩ * majoranaOp n ⟨2 * r.val + 1, by omega⟩).prod =
          (Complex.I ^ m) •
            pauliString n (fun q : Fin n ↦ if q.val < m then .Z else .I) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [pauliString_const_I]
      | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton]
        have hcast :
            (List.map (fun r : Fin (m + 1) ↦
                majoranaOp n ⟨2 * r.val, by omega⟩ * majoranaOp n ⟨2 * r.val + 1, by omega⟩)
              ((List.finRange m).map Fin.castSucc)).prod =
            ((List.finRange m).map fun r : Fin m ↦
                majoranaOp n ⟨2 * r.val, by omega⟩ *
                  majoranaOp n ⟨2 * r.val + 1, by omega⟩).prod := by
          rw [List.map_map]
          rfl
        rw [hcast, ih (by omega)]
        simp only [Fin.val_last]
        have hlast :
            majoranaOp n ⟨2 * m, by omega⟩ * majoranaOp n ⟨2 * m + 1, by omega⟩ =
              Complex.I • qubitZ n ⟨m, by omega⟩ := by
          have hz := qubitZ_eq_majorana n ⟨m, by omega⟩
          calc
            majoranaOp n ⟨2 * m, by omega⟩ * majoranaOp n ⟨2 * m + 1, by omega⟩
              = Complex.I • ((-Complex.I) •
                  (majoranaOp n ⟨2 * m, by omega⟩ * majoranaOp n ⟨2 * m + 1, by omega⟩)) := by
                rw [smul_smul]; simp [Complex.I_mul_I]
            _ = Complex.I • qubitZ n ⟨m, by omega⟩ := by rw [← hz]
        rw [hlast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, qubitZ_eq_pauliString,
          pauliString_mul, smul_smul]
        have hphase :
            (∏ i : Fin n, pauliLabelPhase (if i.val < m then PauliLabel.Z else .I)
              (if i = ⟨m, by omega⟩ then .Z else .I)) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          by_cases hlt : i.val < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h ↦ by simp [h] at hlt
            simp [hlt, hne]
          · by_cases heq : i = ⟨m, by omega⟩
            · simp [heq]
            · simp [hlt, heq]
        rw [hphase, mul_one, pow_succ]
        congr 1
        congr 1
        ext q
        by_cases hlt : q.val < m
        · have hne : q ≠ ⟨m, by omega⟩ := fun h ↦ by simp [h] at hlt
          have hlt' : q.val < m + 1 := by omega
          simp [hlt, hne, hlt']
        · by_cases heq : q = ⟨m, by omega⟩
          · simp [heq]
          · have hnot : ¬ q.val < m + 1 := by
              intro h
              exact heq (Fin.ext (by dsimp; omega))
            simp [hlt, heq, hnot]
    exact hgen j.val (le_of_lt j.isLt)
  rw [hprod, Matrix.smul_mul, smul_smul, ← mul_pow,
    show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow,
    one_smul, majoranaOp_eq_pauliString, pauliString_mul, qubitY_eq_pauliString]
  have hphase :
      (∏ i : Fin n, pauliLabelPhase (if i.val < j.val then PauliLabel.Z else .I)
        (majoranaPauliLabel n ⟨2 * j.val + 1, by omega⟩ i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [majoranaPauliLabel_apply]
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    have hmod : (2 * j.val + 1) % 2 = 1 := by omega
    by_cases hlt : i.val < j.val
    · simp [hlt, hdiv]
    · by_cases heq : i.val = j.val
      · simp [heq, hdiv, hmod]
      · simp [hlt, heq, hdiv]
  rw [hphase, one_smul]
  congr 1
  ext q
  rw [majoranaPauliLabel_apply]
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  have hmod : (2 * j.val + 1) % 2 = 1 := by omega
  by_cases hlt : q.val < j.val
  · have hne : q ≠ j := fun h ↦ by simp [h] at hlt
    simp [hlt, hne, hdiv]
  · by_cases heq : q = j
    · subst heq
      simp [hdiv, hmod]
    · have hne' : q.val ≠ j.val := fun h ↦ heq (Fin.ext h)
      simp [hlt, heq, hne', hdiv]

/-! ### Section 2.3: Theorem 5 (`Theorem: Even Conjugation`, `main.tex:433-475`) -/

/-- The 4-element Majorana index support $\{2a, 2a+1, 2b, 2b+1\}$ of $Z_a Z_b$. -/
def zzMajoranaSupport (n : ℕ) (a b : Fin n) : Finset (Fin (2 * n)) :=
  {⟨2 * a.val, by omega⟩, ⟨2 * a.val + 1, by omega⟩,
   ⟨2 * b.val, by omega⟩, ⟨2 * b.val + 1, by omega⟩}

/-- For $a \neq b$, `zzMajoranaSupport n a b` has cardinality 4. -/
theorem card_zzMajoranaSupport {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (zzMajoranaSupport n a b).card = 4 := by
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  unfold zzMajoranaSupport
  have h1 : (⟨2 * a.val, by omega⟩ : Fin (2 * n)) ∉
      ({⟨2 * a.val + 1, by omega⟩, ⟨2 * b.val, by omega⟩,
        ⟨2 * b.val + 1, by omega⟩} : Finset (Fin (2 * n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n)) ∉
      ({⟨2 * b.val, by omega⟩, ⟨2 * b.val + 1, by omega⟩} : Finset (Fin (2 * n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h3 : (⟨2 * b.val, by omega⟩ : Fin (2 * n)) ∉
      ({⟨2 * b.val + 1, by omega⟩} : Finset (Fin (2 * n))) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

private theorem qubitZ_mul_comm (n : ℕ) (a b : Fin n) :
    qubitZ n a * qubitZ n b = qubitZ n b * qubitZ n a := by
  rw [qubitZ_eq_pauliString, qubitZ_eq_pauliString, pauliString_mul, pauliString_mul]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases ha : i = a
    · subst ha; by_cases hb : i = b <;> simp [hb]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  · congr 1; ext i
    by_cases ha : i = a
    · subst ha; by_cases hb : i = b <;> simp [hb]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]

/-- For $a \neq b$, $Z_a Z_b = - c_{\{2a, 2a+1, 2b, 2b+1\}}$ (matching Table 1, `main.tex:199`). -/
theorem qubitZ_mul_qubitZ_eq_neg_majoranaMonomial {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    qubitZ n a * qubitZ n b = -majoranaMonomial n (zzMajoranaSupport n a b) := by
  have hlt_or_gt : a < b ∨ b < a := lt_or_gt_of_ne hab
  have hcomm_Z : qubitZ n a * qubitZ n b = qubitZ n b * qubitZ n a := qubitZ_mul_comm n a b
  have hof_lt : ∀ x y : Fin n, x < y →
      qubitZ n x * qubitZ n y = -majoranaMonomial n (zzMajoranaSupport n x y) := by
    intro x y hxy
    have hxy' : x.val < y.val := hxy
    rw [qubitZ_mul_qubitZ_eq_neg_majorana n x y]
    congr 1
    rw [majoranaMonomial_eq_list_prod]
    let l : List (Fin (2 * n)) :=
      [⟨2 * x.val, by omega⟩, ⟨2 * x.val + 1, by omega⟩,
       ⟨2 * y.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩]
    have hsort : (zzMajoranaSupport n x y).sort (· ≤ ·) = l := by
      have hpw_l : l.Pairwise (· ≤ ·) := by
        simp [l, -Fin.val_fin_le, Fin.le_def]
        omega
      have hnd_l : l.Nodup := by
        simp [l, Fin.ext_iff]
        omega
      have hperm : List.Perm ((zzMajoranaSupport n x y).sort (· ≤ ·)) l := by
        refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ (· ≤ ·)) hnd_l).mpr fun z ↦ ?_
        rw [Finset.mem_sort]
        simp [zzMajoranaSupport, l]
      exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ (· ≤ ·)) hpw_l
    rw [hsort]
    simp [l, Matrix.mul_assoc]
  rcases hlt_or_gt with hlt | hgt
  · exact hof_lt a b hlt
  · have hsup : zzMajoranaSupport n b a = zzMajoranaSupport n a b := by
      ext z; simp only [zzMajoranaSupport, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hcomm_Z, hof_lt b a hgt, hsup]

private theorem qubitZ_mul_qubitZ_isHermitian (n : ℕ) (a b : Fin n) :
    (qubitZ n a * qubitZ n b)ᴴ = qubitZ n a * qubitZ n b := by
  have hcomm := qubitZ_mul_comm n a b
  rw [Matrix.conjTranspose_mul, qubitZ_eq_pauliString, qubitZ_eq_pauliString,
    (pauliString_isHermitian n _).eq, (pauliString_isHermitian n _).eq,
    ← qubitZ_eq_pauliString, ← qubitZ_eq_pauliString, hcomm]

private theorem qubitZ_mul_qubitZ_mul_self (n : ℕ) (a b : Fin n) :
    (qubitZ n a * qubitZ n b) * (qubitZ n a * qubitZ n b) = 1 := by
  have hcomm := qubitZ_mul_comm n a b
  calc
    (qubitZ n a * qubitZ n b) * (qubitZ n a * qubitZ n b)
      = qubitZ n a * (qubitZ n b * qubitZ n a) * qubitZ n b := by simp only [Matrix.mul_assoc]
    _ = (qubitZ n a * qubitZ n a) * (qubitZ n b * qubitZ n b) := by
        rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [qubitZ_eq_pauliString, pauliString_mul_self, qubitZ_eq_pauliString,
        pauliString_mul_self, Matrix.mul_one]

/-- `zzGate n a b θ` is unitary. -/
theorem zzGate_mem_unitaryGroup (n : ℕ) (a b : Fin n) (θ : ℝ) :
    zzGate n a b θ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (zzGate n a b θ)ᴴ * zzGate n a b θ = 1
  rw [zzGate_eq_exp,
    exp_I_smul_involution_conjTranspose (qubitZ_mul_qubitZ_isHermitian n a b)
      (qubitZ_mul_qubitZ_mul_self n a b) θ,
    exp_I_smul_involution_eq_cos_add_sin (qubitZ_mul_qubitZ_mul_self n a b) θ]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, qubitZ_mul_qubitZ_mul_self, smul_sub, smul_smul]
  have hcross :
      ((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) =
        Complex.I * ((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by ring
  have h1 :
      (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • (1 : QubitMat n) -
        (((Real.cos θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) •
          (qubitZ n a * qubitZ n b) +
        ((Complex.I * ((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) •
          (qubitZ n a * qubitZ n b) -
          (Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) •
            (1 : QubitMat n)) =
      (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))) •
          (1 : QubitMat n) := by
    rw [hcross, sub_smul]; abel
  rw [h1]
  have hcoeff :
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ)) = 1 := by
    calc
      ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) -
          Complex.I * ((Real.sin θ : ℝ) : ℂ) * (Complex.I * ((Real.sin θ : ℝ) : ℂ))
        = ((Real.cos θ : ℝ) : ℂ) ^ 2 - (Complex.I * Complex.I) * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
            ring
      _ = (((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I]; push_cast; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [hcoeff, one_smul]

/-- Explicit action of `zzGate n a b θ` ($a \neq b$) on any Majorana monomial $c_S$:
fixed when $|D \cap S|$ is even and rotated into $\mathrm{span}\{c_S, c_{D \triangle S}\}$
when $|D \cap S|$ is odd ($D = \{2a, 2a+1, 2b, 2b+1\}$). -/
theorem zzGate_conj_monomial {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ)
    (S : Finset (Fin (2 * n))) :
    (zzGate n a b θ)ᴴ * majoranaMonomial n S * zzGate n a b θ =
      if Even (zzMajoranaSupport n a b ∩ S).card then
        majoranaMonomial n S
      else
        ((Real.cos (2 * θ) : ℝ) : ℂ) • majoranaMonomial n S +
          (Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ)) •
            (majoranaMonomial n (zzMajoranaSupport n a b) * majoranaMonomial n S) := by
  have h2θ : (2 * θ) / 2 = θ := by ring
  have hV : zzGate n a b θ =
      NormedSpace.exp ((Complex.I * (((2 * θ) / 2 : ℝ) : ℂ)) • (qubitZ n a * qubitZ n b)) := by
    rw [h2θ, zzGate_eq_exp]
  rw [hV]
  set D := zzMajoranaSupport n a b
  have hD4 : D.card = 4 := card_zzMajoranaSupport hab
  have hZZ : qubitZ n a * qubitZ n b = -majoranaMonomial n D :=
    qubitZ_mul_qubitZ_eq_neg_majoranaMonomial hab
  have hle : (D ∩ S).card ≤ 4 * S.card := by
    have h1 : (D ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hpar : Even (D.card * S.card - (D ∩ S).card) ↔ Even (D ∩ S).card := by
    rw [hD4]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨2 * S.card - r, ?_⟩
      omega
    · rintro ⟨r, hr⟩
      refine ⟨2 * S.card - r, ?_⟩
      omega
  by_cases he : Even (D ∩ S).card
  · simp only [he, ↓reduceIte]
    have hcomm : (qubitZ n a * qubitZ n b) * majoranaMonomial n S =
        majoranaMonomial n S * (qubitZ n a * qubitZ n b) := by
      rw [hZZ, Matrix.neg_mul, Matrix.mul_neg, majoranaMonomial_mul_comm_sign n D S,
        (hpar.mpr he).neg_one_pow, one_smul]
    exact involution_conj_of_commute (qubitZ_mul_qubitZ_isHermitian n a b)
      (qubitZ_mul_qubitZ_mul_self n a b) (2 * θ) hcomm
  · simp only [he, ↓reduceIte]
    have ho : Odd (D.card * S.card - (D ∩ S).card) :=
      Nat.not_even_iff_odd.mp (fun h ↦ he (hpar.mp h))
    have hanti : (qubitZ n a * qubitZ n b) * majoranaMonomial n S =
        -(majoranaMonomial n S * (qubitZ n a * qubitZ n b)) := by
      rw [hZZ, Matrix.neg_mul, Matrix.mul_neg, majoranaMonomial_mul_comm_sign n D S,
        ho.neg_one_pow, neg_smul, one_smul]
    rw [involution_conj_of_anticommute (qubitZ_mul_qubitZ_isHermitian n a b)
      (qubitZ_mul_qubitZ_mul_self n a b) (2 * θ) hanti, hZZ, Matrix.neg_mul, smul_neg,
      sub_neg_eq_add]

/-- When $a = b$, $U_{ZZ}(\theta) = e^{i\theta I}$ is a global phase and fixes every operator. -/
theorem zzGate_conj_of_eq (n : ℕ) (a : Fin n) (θ : ℝ) (M : QubitMat n) :
    (zzGate n a a θ)ᴴ * M * zzGate n a a θ = M := by
  have h1 : qubitZ n a * qubitZ n a = 1 := by
    rw [qubitZ_eq_pauliString, pauliString_mul_self]
  have h2θ : (2 * θ) / 2 = θ := by ring
  have hV : zzGate n a a θ =
      NormedSpace.exp ((Complex.I * (((2 * θ) / 2 : ℝ) : ℂ)) • (1 : QubitMat n)) := by
    rw [h2θ, zzGate_eq_exp, h1]
  rw [hV]
  exact involution_conj_of_commute Matrix.conjTranspose_one (Matrix.one_mul 1) (2 * θ)
    (by rw [Matrix.one_mul, Matrix.mul_one])

/-- **Theorem 5 (repaired, low degrees $k \le 2$)** (`Theorem: Even Conjugation`,
`main.tex:433-475`): conjugation by $U_{ZZ}(\theta)$ maps $\mathcal{L}_n^{(k)}$ into
$\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+2)}$ whenever $k \le 2$. -/
theorem zzGate_conj_mem_low (n k : ℕ) (hk : k ≤ 2) (a b : Fin n) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k) :
    (zzGate n a b θ)ᴴ * M * zzGate n a b θ ∈ majoranaSpan n k ⊔ majoranaSpan n (k + 2) := by
  by_cases hab : a = b
  · subst hab
    rw [zzGate_conj_of_eq]
    exact Submodule.mem_sup_left hM
  · rw [majoranaSpan_eq_span] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨S, hSk, rfl⟩
      rw [zzGate_conj_monomial hab θ S]
      by_cases he : Even (zzMajoranaSupport n a b ∩ S).card
      · simp only [he, ↓reduceIte]
        exact Submodule.mem_sup_left (hSk ▸ majoranaMonomial_mem_majoranaSpan n S)
      · simp only [he, ↓reduceIte]
        have hl_le : (zzMajoranaSupport n a b ∩ S).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (hSk.le.trans hk)
        have hl_eq : (zzMajoranaSupport n a b ∩ S).card = 1 := by
          have ho : Odd (zzMajoranaSupport n a b ∩ S).card := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨r, hr⟩
          omega
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (hSk ▸ majoranaMonomial_mem_majoranaSpan n S))
        · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
          rw [majoranaMonomial_mul]
          refine Submodule.smul_mem _ _ ?_
          have hcard : (symmDiff (zzMajoranaSupport n a b) S).card = k + 2 := by
            rw [card_symmDiff_eq, card_zzMajoranaSupport hab, hSk, hl_eq]
            omega
          simpa [hcard] using
            majoranaMonomial_mem_majoranaSpan n (symmDiff (zzMajoranaSupport n a b) S)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- **Theorem 5 (repaired, middle degrees $k \ge 3$)** (`Theorem: Even Conjugation`,
`main.tex:433-475`): conjugation by $U_{ZZ}(\theta)$ maps $\mathcal{L}_n^{(k)}$ into
$\mathcal{L}_n^{(k-2)} \oplus \mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+2)}$. -/
theorem zzGate_conj_mem_mid (n k : ℕ) (hk : 3 ≤ k) (a b : Fin n) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k) :
    (zzGate n a b θ)ᴴ * M * zzGate n a b θ ∈
      majoranaSpan n (k - 2) ⊔ majoranaSpan n k ⊔ majoranaSpan n (k + 2) := by
  by_cases hab : a = b
  · subst hab
    rw [zzGate_conj_of_eq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hM)
  · rw [majoranaSpan_eq_span] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨S, hSk, rfl⟩
      rw [zzGate_conj_monomial hab θ S]
      by_cases he : Even (zzMajoranaSupport n a b ∩ S).card
      · simp only [he, ↓reduceIte]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (hSk ▸ majoranaMonomial_mem_majoranaSpan n S))
      · simp only [he, ↓reduceIte]
        have hl_le : (zzMajoranaSupport n a b ∩ S).card ≤ 4 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) (card_zzMajoranaSupport hab).le
        have hl_cases : (zzMajoranaSupport n a b ∩ S).card = 1 ∨
            (zzMajoranaSupport n a b ∩ S).card = 3 := by
          have ho : Odd (zzMajoranaSupport n a b ∩ S).card := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨r, hr⟩
          omega
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (hSk ▸ majoranaMonomial_mem_majoranaSpan n S)))
        · rw [majoranaMonomial_mul, smul_smul]
          rcases hl_cases with hl1 | hl3
          · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
            have hcard : (symmDiff (zzMajoranaSupport n a b) S).card = k + 2 := by
              rw [card_symmDiff_eq, card_zzMajoranaSupport hab, hSk, hl1]; omega
            simpa [hcard] using
              majoranaMonomial_mem_majoranaSpan n (symmDiff (zzMajoranaSupport n a b) S)
          · refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.smul_mem _ _ ?_))
            have hcard : (symmDiff (zzMajoranaSupport n a b) S).card = k - 2 := by
              rw [card_symmDiff_eq, card_zzMajoranaSupport hab, hSk, hl3]; omega
            simpa [hcard] using
              majoranaMonomial_mem_majoranaSpan n (symmDiff (zzMajoranaSupport n a b) S)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- **Theorem 5 (repaired, high degrees $k \ge 2n - 2$)** (`Theorem: Even Conjugation`,
`main.tex:433-475`): for $n \ge 2$ and $2n - 2 \le k$, conjugation by $U_{ZZ}(\theta)$ maps
$\mathcal{L}_n^{(k)}$ into $\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k-2)}$. -/
theorem zzGate_conj_mem_high (n k : ℕ) (hn : 2 ≤ n) (hk : 2 * n - 2 ≤ k) (a b : Fin n) (θ : ℝ)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k) :
    (zzGate n a b θ)ᴴ * M * zzGate n a b θ ∈ majoranaSpan n k ⊔ majoranaSpan n (k - 2) := by
  by_cases hab : a = b
  · subst hab
    rw [zzGate_conj_of_eq]
    exact Submodule.mem_sup_left hM
  · rw [majoranaSpan_eq_span] at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨S, hSk, rfl⟩
      rw [zzGate_conj_monomial hab θ S]
      by_cases he : Even (zzMajoranaSupport n a b ∩ S).card
      · simp only [he, ↓reduceIte]
        exact Submodule.mem_sup_left (hSk ▸ majoranaMonomial_mem_majoranaSpan n S)
      · simp only [he, ↓reduceIte]
        have hD4 : (zzMajoranaSupport n a b).card = 4 := card_zzMajoranaSupport hab
        have hScard_le : S.card ≤ 2 * n := by simpa using Finset.card_le_univ S
        have hD_sub : (zzMajoranaSupport n a b ∪ S).card ≤ 2 * n := by
          simpa using Finset.card_le_univ (zzMajoranaSupport n a b ∪ S)
        have hcap := Finset.card_union_add_card_inter (zzMajoranaSupport n a b) S
        rw [hD4, hSk] at hcap
        have hl_ge : 2 ≤ (zzMajoranaSupport n a b ∩ S).card := by omega
        have hl_le : (zzMajoranaSupport n a b ∩ S).card ≤ 4 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) hD4.le
        have hl_eq : (zzMajoranaSupport n a b ∩ S).card = 3 := by
          have ho : Odd (zzMajoranaSupport n a b ∩ S).card := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨r, hr⟩
          omega
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (hSk ▸ majoranaMonomial_mem_majoranaSpan n S))
        · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
          rw [majoranaMonomial_mul]
          refine Submodule.smul_mem _ _ ?_
          have hcard : (symmDiff (zzMajoranaSupport n a b) S).card = k - 2 := by
            rw [card_symmDiff_eq, hD4, hSk, hl_eq]; omega
          simpa [hcard] using
            majoranaMonomial_mem_majoranaSpan n (symmDiff (zzMajoranaSupport n a b) S)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- Linear map $R_{ZZ}^{(k)} : \mathcal{L}_n^{(k)} \to \mathcal{L}_n^{(k)} \oplus
\mathcal{L}_n^{(k+2)}$ for $k \le 2$ (repaired Theorem 5, `main.tex:437-438`). -/
noncomputable def zzGateConjLinearMap_low (n k : ℕ) (hk : k ≤ 2) (a b : Fin n) (θ : ℝ) :
    majoranaSpan n k →ₗ[ℂ] ↥(majoranaSpan n k ⊔ majoranaSpan n (k + 2)) where
  toFun M := ⟨(zzGate n a b θ)ᴴ * M.1 * zzGate n a b θ,
    zzGate_conj_mem_low n k hk a b θ M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-- Linear map $R_{ZZ}^{(k)} : \mathcal{L}_n^{(k)} \to \mathcal{L}_n^{(k-2)} \oplus
\mathcal{L}_n^{(k)} \oplus \mathcal{L}_n^{(k+2)}$ for $k \ge 3$ (repaired Theorem 5,
`main.tex:439-441`). -/
noncomputable def zzGateConjLinearMap_mid (n k : ℕ) (hk : 3 ≤ k) (a b : Fin n) (θ : ℝ) :
    majoranaSpan n k →ₗ[ℂ]
      ↥(majoranaSpan n (k - 2) ⊔ majoranaSpan n k ⊔ majoranaSpan n (k + 2)) where
  toFun M := ⟨(zzGate n a b θ)ᴴ * M.1 * zzGate n a b θ,
    zzGate_conj_mem_mid n k hk a b θ M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-- Linear map $R_{ZZ}^{(k)} : \mathcal{L}_n^{(k)} \to \mathcal{L}_n^{(k)} \oplus
\mathcal{L}_n^{(k-2)}$ for $k \ge 2n - 2$ (repaired Theorem 5, `main.tex:442-443`). -/
noncomputable def zzGateConjLinearMap_high (n k : ℕ) (hn : 2 ≤ n) (hk : 2 * n - 2 ≤ k)
    (a b : Fin n) (θ : ℝ) :
    majoranaSpan n k →ₗ[ℂ] ↥(majoranaSpan n k ⊔ majoranaSpan n (k - 2)) where
  toFun M := ⟨(zzGate n a b θ)ᴴ * M.1 * zzGate n a b θ,
    zzGate_conj_mem_high n k hn hk a b θ M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

private theorem majoranaMonomial_ne_zero (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaMonomial n S ≠ 0 := by
  intro h0
  have hsq := congr_arg (fun X ↦ X * X) h0
  rw [majoranaMonomial_mul_self, Matrix.zero_mul] at hsq
  have h00 := congr_fun (congr_fun hsq (fun _ ↦ false)) (fun _ ↦ false)
  have hpow : (-1 : ℂ) ^ (S.card.choose 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [hpow] at h00

private theorem majoranaMonomial_notMem_biSup {n : ℕ} (S : Finset (Fin (2 * n)))
    (K : Finset ℕ) (hS : S.card ∉ K) :
    majoranaMonomial n S ∉ ⨆ k ∈ K, majoranaSpan n k := by
  intro hmem
  have hdisj : Disjoint (majoranaSpan n S.card) (⨆ (j) (_ : j ≠ S.card), majoranaSpan n j) :=
    iSupIndep_def.mp (iSupIndep_majoranaSpan n) S.card
  have hle : (⨆ k ∈ K, majoranaSpan n k) ≤ ⨆ (j) (_ : j ≠ S.card), majoranaSpan n j := by
    refine iSup₂_le fun k hk ↦ ?_
    have hne : k ≠ S.card := fun h ↦ hS (h ▸ hk)
    exact le_iSup₂_of_le k hne le_rfl
  have h0 : majoranaMonomial n S = 0 :=
    Submodule.disjoint_def.mp (Disjoint.mono_right hle hdisj) _
      (majoranaMonomial_mem_majoranaSpan n S) hmem
  exact majoranaMonomial_ne_zero n S h0

private theorem zzGate_pi_div_four_counterexample {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (S : Finset (Fin (2 * n))) (K : Finset ℕ)
    (hodd : ¬ Even (zzMajoranaSupport n a b ∩ S).card)
    (hout : (symmDiff (zzMajoranaSupport n a b) S).card ∉ K) :
    (zzGate n a b (Real.pi / 4))ᴴ * majoranaMonomial n S * zzGate n a b (Real.pi / 4) ∉
      ⨆ k ∈ K, majoranaSpan n k := by
  rw [zzGate_conj_monomial hab (Real.pi / 4) S, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two, majoranaMonomial_mul, smul_smul]
  simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, mul_one]
  intro hmem
  set c : ℂ := Complex.I * (-1 : ℂ) ^ (∑ i ∈ zzMajoranaSupport n a b, (S.filter (· < i)).card)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by norm_num))
  have hmem' : majoranaMonomial n (symmDiff (zzMajoranaSupport n a b) S) ∈
      ⨆ k ∈ K, majoranaSpan n k := by
    have h1 := Submodule.smul_mem _ c⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    exact h1
  exact majoranaMonomial_notMem_biSup _ K hout hmem'

private theorem biSup_pair {α : Type*} [CompleteLattice α] (f : ℕ → α) (a b : ℕ) :
    f a ⊔ f b = ⨆ k ∈ ({a, b} : Finset ℕ), f k := by
  refine le_antisymm ?_ ?_
  · exact sup_le (le_iSup₂_of_le a (by simp) le_rfl) (le_iSup₂_of_le b (by simp) le_rfl)
  · refine iSup₂_le fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right

private theorem biSup_triple {α : Type*} [CompleteLattice α] (f : ℕ → α) (a b c : ℕ) :
    f a ⊔ f b ⊔ f c = ⨆ k ∈ ({a, b, c} : Finset ℕ), f k := by
  refine le_antisymm ?_ ?_
  · exact sup_le
      (sup_le (le_iSup₂_of_le a (by simp) le_rfl) (le_iSup₂_of_le b (by simp) le_rfl))
      (le_iSup₂_of_le c (by simp) le_rfl)
  · refine iSup₂_le fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact le_trans le_sup_left le_sup_left
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right

/-- **Theorem 5 counterexample ($k = 1$)** (`main.tex:437-438`): for $n = 3$, $a = 0$, $b = 1$,
$\theta = \pi / 4$, the subspace $\mathcal{L}_3^{(1)} \oplus \mathcal{L}_3^{(3)}$ is NOT mapped
into itself by conjugation with $U_{ZZ}(\pi / 4)$ ($c_{\{0,4,5\}} \in \mathcal{L}_3^{(3)}$
maps into $\mathcal{L}_3^{(5)}$). -/
theorem not_zzGate_invariant_low_k1 :
    ∃ M ∈ majoranaSpan 3 1 ⊔ majoranaSpan 3 3,
      (zzGate 3 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4))ᴴ * M *
          zzGate 3 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4) ∉
        majoranaSpan 3 1 ⊔ majoranaSpan 3 3 := by
  let S : Finset (Fin (2 * 3)) := {0, 4, 5}
  have hS3 : S.card = 3 := by decide
  have hmem : majoranaMonomial 3 S ∈ majoranaSpan 3 3 := by
    have h := majoranaMonomial_mem_majoranaSpan 3 S
    rwa [hS3] at h
  refine ⟨majoranaMonomial 3 S, Submodule.mem_sup_right hmem, ?_⟩
  rw [biSup_pair (majoranaSpan 3) 1 3]
  exact zzGate_pi_div_four_counterexample (n := 3) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by decide) S {1, 3} (by decide) (by decide)

/-- **Theorem 5 counterexample ($k = 2$)** (`main.tex:437-438`): for $n = 4$, $a = 0$, $b = 1$,
$\theta = \pi / 4$, the subspace $\mathcal{L}_4^{(2)} \oplus \mathcal{L}_4^{(4)}$ is NOT mapped
into itself by conjugation with $U_{ZZ}(\pi / 4)$ ($c_{\{0,4,5,6\}} \in \mathcal{L}_4^{(4)}$ maps
into $\mathcal{L}_4^{(6)}$). -/
theorem not_zzGate_invariant_low_k2 :
    ∃ M ∈ majoranaSpan 4 2 ⊔ majoranaSpan 4 4,
      (zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4))ᴴ * M *
          zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4) ∉
        majoranaSpan 4 2 ⊔ majoranaSpan 4 4 := by
  let S : Finset (Fin (2 * 4)) := {0, 4, 5, 6}
  have hS4 : S.card = 4 := by decide
  have hmem : majoranaMonomial 4 S ∈ majoranaSpan 4 4 := by
    have h := majoranaMonomial_mem_majoranaSpan 4 S
    rwa [hS4] at h
  refine ⟨majoranaMonomial 4 S, Submodule.mem_sup_right hmem, ?_⟩
  rw [biSup_pair (majoranaSpan 4) 2 4]
  exact zzGate_pi_div_four_counterexample (n := 4) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by decide) S {2, 4} (by decide) (by decide)

/-- **Theorem 5 counterexample ($k = 3 \in [3, 2n-2]$)** (`main.tex:439-441`): for $n = 4$,
$a = 0$, $b = 1$, $\theta = \pi / 4$, $\mathcal{L}_4^{(1)} \oplus \mathcal{L}_4^{(3)} \oplus
\mathcal{L}_4^{(5)}$ is NOT mapped into itself by $U_{ZZ}(\pi / 4)$ ($c_{\{0,4,5,6,7\}} \in
\mathcal{L}_4^{(5)}$ maps into $\mathcal{L}_4^{(7)}$). -/
theorem not_zzGate_invariant_mid_k3 :
    ∃ M ∈ majoranaSpan 4 1 ⊔ majoranaSpan 4 3 ⊔ majoranaSpan 4 5,
      (zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4))ᴴ * M *
          zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4) ∉
        majoranaSpan 4 1 ⊔ majoranaSpan 4 3 ⊔ majoranaSpan 4 5 := by
  let S : Finset (Fin (2 * 4)) := {0, 4, 5, 6, 7}
  have hS5 : S.card = 5 := by decide
  refine ⟨majoranaMonomial 4 S,
    Submodule.mem_sup_right (by rw [← hS5]; exact majoranaMonomial_mem_majoranaSpan 4 S), ?_⟩
  rw [biSup_triple (majoranaSpan 4) 1 3 5]
  exact zzGate_pi_div_four_counterexample (n := 4) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by decide) S {1, 3, 5} (by decide) (by decide)

/-- **Theorem 5 counterexample ($k = 2n - 1 = 7$)** (`main.tex:442-443`): for $n = 4$, $a = 0$,
$b = 1$, $\theta = \pi / 4$, $\mathcal{L}_4^{(7)} \oplus \mathcal{L}_4^{(5)}$ is NOT mapped into
itself by $U_{ZZ}(\pi / 4)$ ($c_{\{0,1,2,4,5\}} \in \mathcal{L}_4^{(5)}$ maps into
$\mathcal{L}_4^{(3)}$). -/
theorem not_zzGate_invariant_high :
    ∃ M ∈ majoranaSpan 4 7 ⊔ majoranaSpan 4 5,
      (zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4))ᴴ * M *
          zzGate 4 ⟨0, by omega⟩ ⟨1, by omega⟩ (Real.pi / 4) ∉
        majoranaSpan 4 7 ⊔ majoranaSpan 4 5 := by
  let S : Finset (Fin (2 * 4)) := {0, 1, 2, 4, 5}
  have hS5 : S.card = 5 := by decide
  refine ⟨majoranaMonomial 4 S,
    Submodule.mem_sup_right (by rw [← hS5]; exact majoranaMonomial_mem_majoranaSpan 4 S), ?_⟩
  rw [biSup_pair (majoranaSpan 4) 7 5]
  exact zzGate_pi_div_four_counterexample (n := 4) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by decide) S {7, 5} (by decide) (by decide)

end Papers.arxiv_2302_02654
