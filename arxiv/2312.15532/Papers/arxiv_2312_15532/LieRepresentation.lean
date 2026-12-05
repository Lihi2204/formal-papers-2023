module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.ProcessGenerator
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lie Algebraic Representation and Stochastic Hamiltonian

Formalizes Section 2.4 (and the coproduct Casimir symmetry of Section 4.1) of Francesco Casini,
Rouven Frassek, and Cristian Giardinà, *Duality for the multispecies stirring process with open
boundaries* (`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.siteBasisKet`, `Papers.arxiv_2312_15532.graphBasisKet`:
  single-site and multi-site occupation basis kets $|n\rangle$ and $|\mathbf{n}\rangle$, together
  with Kronecker-product orthogonality (`dotProduct_siteBasisKet_eq_prod`,
  `dotProduct_graphBasisKet_eq_prod`).
- `Papers.arxiv_2312_15532.siteGlGen`, `Papers.arxiv_2312_15532.graphGlGen`:
  symmetric representation generators $E_{AB}$ on a single site and $E_{AB}^x$ on vertex $x$,
  satisfying the $\mathfrak{gl}(N)$ commutation relations (`siteGlGen_comm`,
  `graphGlGen_comm_same`, `graphGlGen_comm_of_ne`) and $\sum_{A=1}^N E_{AA} = \nu I$
  (`sum_siteGlGen_diag`, `sum_graphGlGen_diag`).
- `Papers.arxiv_2312_15532.highestWeightOccupation`,
  `Papers.arxiv_2312_15532.siteGlLieHom`,
  `Papers.arxiv_2312_15532.isGlHighestWeightVector_highestWeightOccupation`:
  highest-weight vector $(\nu, 0, \dots, 0)$ bridged to `TauCeti.IsGlHighestWeightVector` and
  `TauCeti.IsGlDominantIntegral`.
- `Papers.arxiv_2312_15532.edgeHamiltonian`, `Papers.arxiv_2312_15532.siteHamiltonian`,
  `Papers.arxiv_2312_15532.stirringHamiltonian`: stochastic Hamiltonians $\mathcal{H}_{x,y}$,
  $H_x$, and $H$, proved equal to the transposes of the Markov generator matrices
  (`edgeHamiltonian_eq_transpose`, `siteHamiltonian_eq_transpose`,
  `stirringHamiltonian_eq_transpose`, `stirringGeneratorLinear_eq_bra_mulVec_ket`).
- `Papers.arxiv_2312_15532.siteCasimir`, `Papers.arxiv_2312_15532.edgeCoproductCasimir`:
  single-site quadratic Casimir $C = \sum_{A,B} E_{AB} E_{BA}$ (`siteCasimir_eq_smul_one`),
  two-site coproduct $\Delta_{x,y}(C)$ (`edgeCoproductCasimir_eq_sum_coproduct`), repaired
  edge-Casimir decomposition (`edgeHamiltonian_eq_half_coproductCasimir_sub`), coproduct symmetry
  (`edgeCoproductCasimir_comm_diagSum`, `edgeHamiltonian_comm_diagSum`), and counterexamples to
  the unshifted scalar formulas (`not_siteCasimir_paper_formula`,
  `not_edgeHamiltonian_paper_casimir_formula`).

## Source correspondence

- Section 2.4: `\eqref{eq:comgl}`, `\eqref{eq:dynkin}`, `\eqref{ortho}`, `\eqref{actionE}`,
  `\eqref{OriginalHamiltonian}`, `\eqref{edgeHamiltonian}`, `\eqref{siteHamiltonian}`,
  `\eqref{Hamiltonian-Generator}`, `\eqref{secondCasimir}`, `\eqref{hamiltonianCasimir}`.
- Section 4.1 (`main.tex` display (4.1.14)): commutativity of $\Delta_{x,y}(C)$ and
  $\mathcal{H}_{x,y}$ with coproducts $\Delta_{x,y}(E)$ of arbitrary $\mathfrak{gl}(N)$ elements.

## Formalization Notes

In `arXiv:2312.15532v1` Section 2.4, the prose following `\eqref{secondCasimir}` states that the
quadratic Casimir $C = \sum_{A,B=1}^N E_{AB} E_{BA}$ acts on the symmetric representation
$\lambda = (\nu, 0, \dots, 0)$ by the scalar $\nu(\nu + N)$, and `\eqref{hamiltonianCasimir}`
consequently writes $\mathcal{H}_{x,y} = \frac{1}{2} \Delta_{x,y}(C) - \nu(2\nu + N)$. Because
the diagonal term $A = B$ in $E_{AB} E_{BA} |n\rangle$ equals $n_A^2 |n\rangle$ rather than
$n_A(n_A + 1) |n\rangle$, the exact eigenvalue of $C$ is $\nu(\nu + N - 1)$
(`siteCasimir_eq_smul_one`), and the exact identity for $x \neq y$ is
$\mathcal{H}_{x,y} = \frac{1}{2} \Delta_{x,y}(C) - \nu(2\nu + N - 1)$
(`edgeHamiltonian_eq_half_coproductCasimir_sub`). Disproofs of the unadjusted scalar constants at
$N = 2, \nu = 1$ are given in `not_siteCasimir_paper_formula` and
`not_edgeHamiltonian_paper_casimir_formula`. Downstream duality arguments rely only on the fact
that the additive shift is a scalar multiple of the identity and are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma matrix_eq_of_mulVec_single {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (h : ∀ n : S, P *ᵥ Pi.single n 1 = Q *ᵥ Pi.single n 1) : P = Q := by
  ext m n
  have hmn := congrFun (h n) m
  simpa [mulVec, dotProduct, Pi.single_apply] using hmn

/-! ### Single-site and graph basis kets and orthogonality -/

/-- Column basis ket $|n\rangle = |n_1, \dots, n_N\rangle$ of the single-site representation
space $\mathbb{R}^{\Omega_x}$. -/
def siteBasisKet {N ν : ℕ} (n : SiteOccupation N ν) : SiteOccupation N ν → ℝ :=
  Pi.single n 1

theorem siteBasisKet_def {N ν : ℕ} (n : SiteOccupation N ν) :
    siteBasisKet n = Pi.single n 1 := rfl

@[simp, grind =]
theorem siteBasisKet_apply {N ν : ℕ} (n m : SiteOccupation N ν) :
    siteBasisKet n m = if m = n then 1 else 0 := by
  simp [siteBasisKet, Pi.single_apply]

theorem siteBasisKet_ne_zero {N ν : ℕ} (n : SiteOccupation N ν) :
    siteBasisKet n ≠ 0 := by
  intro h
  have hn := congrFun h n
  simp at hn

/-- Orthonormality $\langle m | n \rangle = \delta_{m,n}$ of the single-site occupation basis
kets. -/
theorem dotProduct_siteBasisKet {N ν : ℕ} (m n : SiteOccupation N ν) :
    dotProduct (siteBasisKet m) (siteBasisKet n) = if m = n then 1 else 0 := by
  simp [dotProduct, siteBasisKet_apply, eq_comm]

/-- Coordinate-product Kronecker delta form
$\langle m | n \rangle = \prod_{A=1}^N \delta_{m_A, n_A}$ of single-site ket orthogonality. -/
theorem dotProduct_siteBasisKet_eq_prod {N ν : ℕ} (m n : SiteOccupation N ν) :
    dotProduct (siteBasisKet m) (siteBasisKet n) =
      ∏ A : Fin N, if m A = n A then (1 : ℝ) else 0 := by
  rw [dotProduct_siteBasisKet]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ A : Fin N, m A ≠ n A := by
      by_contra hall
      push Not at hall
      exact hmn (SiteOccupation.ext (funext hall))
    rcases hex with ⟨A, hA⟩
    exact (prod_eq_zero (mem_univ A) (by simp [hA])).symm

/-- Multi-site configuration basis ket
$|\mathbf{n}\rangle = \bigotimes_{x \in V} |n^x\rangle$ on $\mathbb{R}^\Omega$. -/
def graphBasisKet {V : Type*} [Fintype V] {N ν : ℕ}
    (n : StirringConfig V N ν) : StirringConfig V N ν → ℝ :=
  Pi.single n 1

theorem graphBasisKet_def {V : Type*} [Fintype V] {N ν : ℕ}
    (n : StirringConfig V N ν) :
    graphBasisKet n = Pi.single n 1 := rfl

@[simp, grind =]
theorem graphBasisKet_apply {V : Type*} [Fintype V] {N ν : ℕ}
    (n m : StirringConfig V N ν) :
    graphBasisKet n m = if m = n then 1 else 0 := by
  simp [graphBasisKet, Pi.single_apply]

/-- Tensor-product coordinate factorization
$|\mathbf{n}\rangle(\mathbf{m}) = \prod_{x \in V} |n^x\rangle(m^x)$ across graph vertices. -/
theorem graphBasisKet_eq_prod_siteBasisKet {V : Type*} [Fintype V] {N ν : ℕ}
    (n m : StirringConfig V N ν) :
    graphBasisKet n m = ∏ x : V, siteBasisKet (n x) (m x) := by
  rw [graphBasisKet_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ x : V, m x ≠ n x := by
      by_contra hall
      push Not at hall
      exact hmn (funext hall)
    rcases hex with ⟨x, hx⟩
    exact (prod_eq_zero (mem_univ x) (by simp [hx])).symm

/-- Orthonormality $\langle \mathbf{n} | \mathbf{m} \rangle = \delta_{\mathbf{n},\mathbf{m}}$ of
graph configuration basis kets. -/
theorem dotProduct_graphBasisKet {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n m : StirringConfig V N ν) :
    dotProduct (graphBasisKet n) (graphBasisKet m) = if n = m then 1 else 0 := by
  simp [dotProduct, graphBasisKet_apply, eq_comm]

/-- Product-of-Kronecker-deltas orthogonality relation
$\langle \mathbf{n} | \mathbf{m} \rangle = \prod_{x \in V} \prod_{A=1}^N \delta_{n_A^x, m_A^x}$. -/
theorem dotProduct_graphBasisKet_eq_prod {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n m : StirringConfig V N ν) :
    dotProduct (graphBasisKet n) (graphBasisKet m) =
      ∏ x : V, ∏ A : Fin N, if n x A = m x A then (1 : ℝ) else 0 := by
  rw [dotProduct_graphBasisKet]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp only [hnm, ↓reduceIte]
    have hex : ∃ x : V, n x ≠ m x := by
      by_contra hall
      push Not at hall
      exact hnm (funext hall)
    rcases hex with ⟨x, hx⟩
    refine (prod_eq_zero (mem_univ x) ?_).symm
    rw [← dotProduct_siteBasisKet_eq_prod, dotProduct_siteBasisKet]
    simp [hx]

/-! ### Symmetric $\mathfrak{gl}(N)$ representation on a single site -/

/-- Single-site $\mathfrak{gl}(N)$ generator $E_{AB}$ in the symmetric representation of total
occupation $\nu$. -/
def siteGlGen {N ν : ℕ} (A B : Fin N) :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  Matrix.of fun m n ↦ if m = siteTransfer n A B then (n B : ℝ) else 0

theorem siteGlGen_def {N ν : ℕ} (A B : Fin N) :
    siteGlGen (ν := ν) A B =
      Matrix.of fun m n ↦ if m = siteTransfer n A B then (n B : ℝ) else 0 := rfl

@[simp, grind =]
theorem siteGlGen_apply {N ν : ℕ} (A B : Fin N) (m n : SiteOccupation N ν) :
    siteGlGen A B m n = if m = siteTransfer n A B then (n B : ℝ) else 0 := rfl

/-- Action $E_{AB} |n\rangle = n_B |n + \delta_A - \delta_B\rangle$ of $E_{AB}$ on a single-site
basis ket for arbitrary indices $A, B$. -/
theorem siteGlGen_mulVec_ket {N ν : ℕ} (A B : Fin N) (n : SiteOccupation N ν) :
    siteGlGen A B *ᵥ siteBasisKet n = (n B : ℝ) • siteBasisKet (siteTransfer n A B) := by
  ext m
  simp [mulVec, dotProduct, siteGlGen_apply, siteBasisKet_apply]

/-- Diagonal weight action $E_{AA} |n\rangle = n_A |n\rangle$ of $E_{AA}$ on $|n\rangle$. -/
theorem siteGlGen_mulVec_ket_diag {N ν : ℕ} (A : Fin N) (n : SiteOccupation N ν) :
    siteGlGen A A *ᵥ siteBasisKet n = (n A : ℝ) • siteBasisKet n := by
  simp [siteGlGen_mulVec_ket]

/-- Off-diagonal raising/lowering action
$E_{AB} |n\rangle = n_B |n + \delta_A - \delta_B\rangle$ for $A \neq B$. -/
theorem siteGlGen_mulVec_ket_of_ne {N ν : ℕ} {A B : Fin N} (_hAB : A ≠ B)
    (n : SiteOccupation N ν) :
    siteGlGen A B *ᵥ siteBasisKet n = (n B : ℝ) • siteBasisKet (siteTransfer n A B) :=
  siteGlGen_mulVec_ket A B n

/-- Particle-plus-hole conservation $\sum_{A=1}^N E_{AA} = \nu I$ on $\mathbb{R}^{\Omega_x}$. -/
theorem sum_siteGlGen_diag {N ν : ℕ} :
    ∑ A : Fin N, siteGlGen (ν := ν) A A = (ν : ℝ) • 1 := by
  ext m n
  simp only [Matrix.sum_apply, siteGlGen_apply, siteTransfer_self, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn
    simp [← Nat.cast_sum, siteOccupation_sum]
  · simp [hmn]

private def occInt {N ν : ℕ} (n : SiteOccupation N ν) (X : Fin N) : ℤ := n X

private def deltaInt {N : ℕ} (A X : Fin N) : ℤ := if X = A then 1 else 0

private lemma occInt_inj {N ν : ℕ} {m n : SiteOccupation N ν} :
    occInt m = occInt n ↔ m = n := by
  constructor
  · intro h
    exact SiteOccupation.ext (funext fun X ↦ Int.ofNat.inj (congrFun h X))
  · rintro rfl; rfl

private lemma occInt_siteTransfer {N ν : ℕ} {n : SiteOccupation N ν} {A B : Fin N}
    (h : 0 < n B) :
    occInt (siteTransfer n A B) = occInt n + deltaInt A - deltaInt B := by
  ext X
  simp only [occInt, deltaInt, Pi.add_apply, Pi.sub_apply, siteTransfer_apply_of_pos h]
  by_cases hXB : X = B <;> by_cases hXA : X = A
  · subst hXB; subst hXA; simp; omega
  · subst hXB; simp [hXA]; omega
  · subst hXA; simp [hXB]
  · simp [hXB, hXA]

private lemma siteGlGen_apply_eq_ite_occInt {N ν : ℕ} (A B : Fin N)
    (m n : SiteOccupation N ν) :
    siteGlGen A B m n =
      if occInt m = occInt n + deltaInt A - deltaInt B then (n B : ℝ) else 0 := by
  rw [siteGlGen_apply]
  by_cases hB : n B = 0
  · simp [hB]
  · simp only [← occInt_inj, occInt_siteTransfer (Nat.pos_of_ne_zero hB)]

private lemma siteGlGen_mul_apply {N ν : ℕ} (A B C D : Fin N)
    (m n : SiteOccupation N ν) :
    (siteGlGen (ν := ν) A B * siteGlGen (ν := ν) C D) m n =
      if occInt m = occInt n + deltaInt C - deltaInt D + deltaInt A - deltaInt B then
        (n D : ℝ) * ((n B : ℝ) + (if C = B then 1 else 0) - (if D = B then 1 else 0))
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [siteGlGen_apply (A := C) (B := D), mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  by_cases hD : n D = 0
  · simp [hD]
  · have hpos : 0 < n D := Nat.pos_of_ne_zero hD
    rw [siteGlGen_apply_eq_ite_occInt, occInt_siteTransfer hpos]
    by_cases hm : occInt m = occInt n + deltaInt C - deltaInt D + deltaInt A - deltaInt B
    · simp only [hm, ↓reduceIte]
      rw [mul_comm, siteTransfer_apply_of_pos hpos]
      congr 1
      by_cases hBD : B = D <;> by_cases hCB : C = B
      · subst hBD; subst hCB
        simp [Nat.cast_sub (Nat.succ_le_of_lt hpos)]
      · subst hBD
        simp [hCB, Ne.symm hCB, Nat.cast_sub (Nat.succ_le_of_lt hpos)]
      · subst hCB
        simp [hBD, Ne.symm hBD]
      · simp [hBD, Ne.symm hBD, hCB, Ne.symm hCB]
    · simp [hm]

/-- Single-site $\mathfrak{gl}(N)$ commutation relations
$[E_{AB}, E_{CD}] = \delta_{CB} E_{AD} - \delta_{AD} E_{CB}$. -/
theorem siteGlGen_comm {N ν : ℕ} (A B C D : Fin N) :
    siteGlGen (ν := ν) A B * siteGlGen C D - siteGlGen C D * siteGlGen A B =
      (if C = B then (1 : ℝ) else 0) • siteGlGen A D -
        (if A = D then (1 : ℝ) else 0) • siteGlGen C B := by
  ext m n
  have hswap : occInt n + deltaInt A - deltaInt B + deltaInt C - deltaInt D =
      occInt n + deltaInt C - deltaInt D + deltaInt A - deltaInt B := by
    ext X; simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, siteGlGen_mul_apply, hswap,
    siteGlGen_apply_eq_ite_occInt]
  by_cases hCB : C = B <;> by_cases hAD : A = D
  · subst hCB; subst hAD
    have h1 : occInt n + deltaInt C - deltaInt A + deltaInt A - deltaInt C = occInt n := by
      ext X; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 : occInt n + deltaInt A - deltaInt A = occInt n := sub_eq_of_eq_add rfl
    have h3 : occInt n + deltaInt C - deltaInt C = occInt n := sub_eq_of_eq_add rfl
    simp only [↓reduceIte, one_mul, h1, h2, h3]
    by_cases hm : occInt m = occInt n
    · simp only [hm, ↓reduceIte]
      by_cases hAC : A = C
      · subst hAC; simp
      · simp [hAC, Ne.symm hAC]; ring
    · simp [hm]
  · subst hCB
    have h1 : occInt n + deltaInt C - deltaInt D + deltaInt A - deltaInt C =
        occInt n + deltaInt A - deltaInt D := by
      ext X; simp only [Pi.add_apply, Pi.sub_apply]; ring
    simp only [↓reduceIte, hAD, zero_mul, sub_zero, one_mul, h1]
    by_cases hm : occInt m = occInt n + deltaInt A - deltaInt D
    · simp only [hm, ↓reduceIte]
      by_cases hDC : D = C
      · subst hDC; simp; ring
      · simp [hDC, Ne.symm hDC]; ring
    · simp [hm]
  · subst hAD
    have h1 : occInt n + deltaInt C - deltaInt A + deltaInt A - deltaInt B =
        occInt n + deltaInt C - deltaInt B := by
      ext X; simp only [Pi.add_apply, Pi.sub_apply]; ring
    simp only [hCB, ↓reduceIte, zero_mul, zero_sub, one_mul, h1]
    by_cases hm : occInt m = occInt n + deltaInt C - deltaInt B
    · simp only [hm, ↓reduceIte]
      by_cases hAB : A = B
      · subst hAB; simp; ring
      · simp [hAB, Ne.symm hAB]; ring
    · simp [hm]
  · simp only [hCB, hAD, ↓reduceIte, zero_mul, sub_zero]
    by_cases hm : occInt m = occInt n + deltaInt C - deltaInt D + deltaInt A - deltaInt B
    · simp only [hm, ↓reduceIte]
      by_cases hDB : D = B
      · subst hDB; simp
      · simp [hDB, Ne.symm hDB]; ring
    · simp [hm]

/-! ### Highest-weight vector and `TauCeti.IsGlHighestWeightVector` bridge -/

/-- Highest-weight occupation configuration $(\nu, 0, \dots, 0) \in \Omega_x$ placing all $\nu$
particles in the first species slot. -/
def highestWeightOccupation (N ν : ℕ) [NeZero N] : SiteOccupation N ν where
  count A := if A.1 = 0 then ν else 0
  sum_count := by
    have h0 : ∀ A : Fin N, (A.1 = 0) ↔ A = 0 := by
      intro A
      constructor
      · intro h; ext; simpa using h
      · rintro rfl; rfl
    simp [h0]

theorem highestWeightOccupation_count (N ν : ℕ) [NeZero N] :
    (highestWeightOccupation N ν).count = fun A ↦ if A.1 = 0 then ν else 0 := rfl

@[simp, grind =]
theorem highestWeightOccupation_apply {N ν : ℕ} [NeZero N] (A : Fin N) :
    highestWeightOccupation N ν A = if A.1 = 0 then ν else 0 := rfl

/-- Highest weight $\lambda = (\nu, 0, \dots, 0) : \mathrm{Fin}\, N \to \mathbb{R}$ of the
$\nu$-particle symmetric representation of $\mathfrak{gl}(N)$. -/
def symmetricHighestWeight (N ν : ℕ) : Fin N → ℝ :=
  fun A ↦ if A.1 = 0 then (ν : ℝ) else 0

theorem symmetricHighestWeight_def (N ν : ℕ) :
    symmetricHighestWeight N ν = fun A ↦ if A.1 = 0 then (ν : ℝ) else 0 := rfl

@[simp, grind =]
theorem symmetricHighestWeight_apply {N ν : ℕ} (A : Fin N) :
    symmetricHighestWeight N ν A = if A.1 = 0 then (ν : ℝ) else 0 := rfl

/-- Cartan weight action $E_{AA} |\nu, 0, \dots, 0\rangle = \lambda_A |\nu, 0, \dots, 0\rangle$
on the highest-weight occupation ket. -/
theorem siteGlGen_mulVec_highestWeight_diag {N ν : ℕ} [NeZero N] (A : Fin N) :
    siteGlGen A A *ᵥ siteBasisKet (highestWeightOccupation N ν) =
      (if A.1 = 0 then (ν : ℝ) else 0) • siteBasisKet (highestWeightOccupation N ν) := by
  rw [siteGlGen_mulVec_ket_diag, highestWeightOccupation_apply]
  split_ifs <;> simp

/-- Annihilation $E_{AB} |\nu, 0, \dots, 0\rangle = 0$ for all positive root generators
$A < B$. -/
theorem siteGlGen_mulVec_highestWeight_of_lt {N ν : ℕ} [NeZero N] {A B : Fin N} (hAB : A < B) :
    siteGlGen A B *ᵥ siteBasisKet (highestWeightOccupation N ν) = 0 := by
  have hB : B.1 ≠ 0 := by
    have hlt : A.1 < B.1 := hAB
    omega
  rw [siteGlGen_mulVec_ket, highestWeightOccupation_apply]
  simp [hB]

/-- Lie algebra homomorphism $\mathfrak{gl}(N, \mathbb{R}) \to
\mathrm{Mat}_{\Omega_x}(\mathbb{R})$ sending the matrix unit $e_{AB}$ to $E_{AB}$. -/
noncomputable def siteGlLieHom (N ν : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ⁅ℝ⁆ Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ where
  toFun M := ∑ A : Fin N, ∑ B : Fin N, M A B • siteGlGen (ν := ν) A B
  map_add' M₁ M₂ := by
    simp only [Matrix.add_apply, add_smul, sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sum]
  map_lie' {M₁ M₂} := by
    change (∑ A : Fin N, ∑ B : Fin N,
        ((∑ K : Fin N, M₁ A K * M₂ K B) - ∑ K : Fin N, M₂ A K * M₁ K B) •
          siteGlGen (ν := ν) A B) =
      (∑ A : Fin N, ∑ B : Fin N, M₁ A B • siteGlGen (ν := ν) A B) *
          (∑ C : Fin N, ∑ D : Fin N, M₂ C D • siteGlGen (ν := ν) C D) -
        (∑ C : Fin N, ∑ D : Fin N, M₂ C D • siteGlGen (ν := ν) C D) *
          (∑ A : Fin N, ∑ B : Fin N, M₁ A B • siteGlGen (ν := ν) A B)
    have hexpand : ∀ X Y : Matrix (Fin N) (Fin N) ℝ,
        (∑ A : Fin N, ∑ B : Fin N, X A B • siteGlGen (ν := ν) A B) *
          (∑ C : Fin N, ∑ D : Fin N, Y C D • siteGlGen (ν := ν) C D) =
        ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
          (X p.1 p.2 * Y q.1 q.2) • (siteGlGen (ν := ν) p.1 p.2 * siteGlGen q.1 q.2) := by
      intro X Y
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sum_mul]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [mul_comm]
    rw [hexpand M₁ M₂, hexpand M₂ M₁, sum_comm (f := fun q p : Fin N × Fin N ↦
      (M₂ q.1 q.2 * M₁ p.1 p.2) • (siteGlGen (ν := ν) q.1 q.2 * siteGlGen p.1 p.2))]
    simp only [← sum_sub_distrib]
    have hterm : ∀ p q : Fin N × Fin N,
        (M₁ p.1 p.2 * M₂ q.1 q.2) • (siteGlGen (ν := ν) p.1 p.2 * siteGlGen q.1 q.2) -
          (M₂ q.1 q.2 * M₁ p.1 p.2) • (siteGlGen q.1 q.2 * siteGlGen p.1 p.2) =
        (if q.1 = p.2 then M₁ p.1 p.2 * M₂ q.1 q.2 else 0) • siteGlGen p.1 q.2 -
          (if p.1 = q.2 then M₂ q.1 q.2 * M₁ p.1 p.2 else 0) • siteGlGen q.1 p.2 := by
      intro p q
      have hc := congrArg ((M₁ p.1 p.2 * M₂ q.1 q.2) • ·)
        (siteGlGen_comm (ν := ν) p.1 p.2 q.1 q.2)
      rw [mul_comm (M₂ q.1 q.2) (M₁ p.1 p.2), ← smul_sub, hc, smul_sub, smul_smul, smul_smul]
      simp [mul_ite, mul_one, mul_zero]
    simp only [hterm, sum_sub_distrib, Fintype.sum_prod_type]
    have hL : (∑ A : Fin N, ∑ B : Fin N, ∑ C : Fin N, ∑ D : Fin N,
        (if C = B then M₁ A B * M₂ C D else 0) • siteGlGen (ν := ν) A D) =
        ∑ A : Fin N, ∑ B : Fin N, (∑ K : Fin N, M₁ A K * M₂ K B) • siteGlGen (ν := ν) A B := by
      refine sum_congr rfl fun A _ ↦ ?_
      trans (∑ B : Fin N, ∑ D : Fin N, (M₁ A B * M₂ B D) • siteGlGen (ν := ν) A D)
      · refine sum_congr rfl fun B _ ↦ ?_
        simp [ite_smul, zero_smul]
      · rw [sum_comm]
        refine sum_congr rfl fun D _ ↦ ?_
        simp [sum_smul]
    have hR : (∑ A : Fin N, ∑ B : Fin N, ∑ C : Fin N, ∑ D : Fin N,
        (if A = D then M₂ C D * M₁ A B else 0) • siteGlGen (ν := ν) C B) =
        ∑ A : Fin N, ∑ B : Fin N, (∑ K : Fin N, M₂ A K * M₁ K B) • siteGlGen (ν := ν) A B := by
      trans (∑ B : Fin N, ∑ C : Fin N,
          (∑ K : Fin N, M₂ C K * M₁ K B) • siteGlGen (ν := ν) C B)
      · rw [sum_comm]
        refine sum_congr rfl fun B _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun C _ ↦ ?_
        rw [sum_comm]
        trans (∑ D : Fin N, (M₂ C D * M₁ D B) • siteGlGen (ν := ν) C B)
        · refine sum_congr rfl fun D _ ↦ ?_
          simp [ite_smul, zero_smul]
        · simp [sum_smul]
      · rw [sum_comm]
    rw [hL, hR, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [sub_smul]

@[grind =]
theorem siteGlLieHom_apply {N ν : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    siteGlLieHom N ν M = ∑ A : Fin N, ∑ B : Fin N, M A B • siteGlGen (ν := ν) A B := rfl

@[simp]
theorem siteGlLieHom_single {N ν : ℕ} (A B : Fin N) (c : ℝ) :
    siteGlLieHom N ν (Matrix.single A B c) = c • siteGlGen A B := by
  rw [siteGlLieHom_apply]
  have h1 : ∀ X : Fin N,
      (∑ Y : Fin N, Matrix.single A B c X Y • siteGlGen (ν := ν) X Y) =
        if X = A then c • siteGlGen A B else 0 := by
    intro X
    by_cases hXA : X = A
    · subst hXA
      simp [Matrix.single_apply]
    · simp [hXA, Ne.symm hXA]
  simp [h1]

/-- Lie algebra homomorphism $\mathfrak{gl}(N, \mathbb{R}) \to
\mathrm{End}_{\mathbb{R}}(\mathbb{R}^{\Omega_x})$ giving the linear action on single-site state
vectors. -/
noncomputable def siteGlEndLieHom (N ν : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ⁅ℝ⁆ Module.End ℝ (SiteOccupation N ν → ℝ) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.toLieHom).comp (siteGlLieHom N ν)

/-- Symmetric $\mathfrak{gl}(N, \mathbb{R})$ Lie ring module structure on single-site state vectors
$\mathbb{R}^{\Omega_x}$. -/
noncomputable instance instLieRingModuleSiteGl (N ν : ℕ) :
    LieRingModule (Matrix (Fin N) (Fin N) ℝ) (SiteOccupation N ν → ℝ) :=
  LieRingModule.compLieHom (SiteOccupation N ν → ℝ) (siteGlEndLieHom N ν)

/-- Symmetric $\mathfrak{gl}(N, \mathbb{R})$ Lie module structure over $\mathbb{R}$ on
$\mathbb{R}^{\Omega_x}$. -/
instance instLieModuleSiteGl (N ν : ℕ) :
    LieModule ℝ (Matrix (Fin N) (Fin N) ℝ) (SiteOccupation N ν → ℝ) :=
  LieModule.compLieHom (SiteOccupation N ν → ℝ) (siteGlEndLieHom N ν)

@[simp, grind =]
theorem lie_siteOccupationVec {N ν : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : SiteOccupation N ν → ℝ) :
    ⁅M, v⁆ = siteGlLieHom N ν M *ᵥ v :=
  Matrix.toLinAlgEquiv'_apply (siteGlLieHom N ν M) v

/-- Dominant integrality of the symmetric representation weight
$\lambda = (\nu, 0, \dots, 0)$. -/
theorem isGlDominantIntegral_symmetricHighestWeight (N ν : ℕ) :
    TauCeti.IsGlDominantIntegral (symmetricHighestWeight N ν) := by
  rw [TauCeti.isGlDominantIntegral_iff]
  intro i j hij
  have hj0 : j.1 ≠ 0 := by omega
  by_cases hi0 : i.1 = 0
  · refine ⟨ν, ?_⟩
    simp [symmetricHighestWeight_apply, hi0, hj0]
  · refine ⟨0, ?_⟩
    simp [symmetricHighestWeight_apply, hi0, hj0]

/-- The occupation ket $|\nu, 0, \dots, 0\rangle$ is a `TauCeti.IsGlHighestWeightVector` of
highest weight $\lambda = (\nu, 0, \dots, 0)$ for $\mathfrak{gl}(N, \mathbb{R})$. -/
theorem isGlHighestWeightVector_highestWeightOccupation (N ν : ℕ) [NeZero N] :
    TauCeti.IsGlHighestWeightVector (symmetricHighestWeight N ν)
      (siteBasisKet (highestWeightOccupation N ν)) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨siteBasisKet_ne_zero _, fun A ↦ ?_, fun A B hAB ↦ ?_⟩
  · rw [lie_siteOccupationVec, siteGlLieHom_single, one_smul, symmetricHighestWeight_apply,
      siteGlGen_mulVec_highestWeight_diag]
  · rw [lie_siteOccupationVec, siteGlLieHom_single, one_smul,
      siteGlGen_mulVec_highestWeight_of_lt hAB]

/-! ### Multi-site graph $\mathfrak{gl}(N)$ generators -/

/-- Multi-site $\mathfrak{gl}(N)$ generator $E_{AB}^x$ acting as $E_{AB}$ on vertex $x$ and as the
identity on all other vertices of $V$. -/
def graphGlGen {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) (A B : Fin N) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Matrix.of fun m n ↦ if m = replaceSite n x A B then (n x B : ℝ) else 0

theorem graphGlGen_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) (A B : Fin N) :
    graphGlGen (ν := ν) x A B =
      Matrix.of fun m n ↦ if m = replaceSite n x A B then (n x B : ℝ) else 0 := rfl

@[simp, grind =]
theorem graphGlGen_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) (A B : Fin N)
    (m n : StirringConfig V N ν) :
    graphGlGen x A B m n = if m = replaceSite n x A B then (n x B : ℝ) else 0 := rfl

/-- Action $E_{AB}^x |\mathbf{n}\rangle = n_B^x |\mathbf{n} + \delta_A^x - \delta_B^x\rangle$ of
the vertex-$x$ generator on a graph configuration ket. -/
theorem graphGlGen_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) (A B : Fin N) (n : StirringConfig V N ν) :
    graphGlGen x A B *ᵥ graphBasisKet n =
      (n x B : ℝ) • graphBasisKet (replaceSite n x A B) := by
  ext m
  simp [mulVec, dotProduct, graphGlGen_apply, graphBasisKet_apply]

@[simp]
theorem graphGlGen_mulVec_ket_diag {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) (A : Fin N) (n : StirringConfig V N ν) :
    graphGlGen x A A *ᵥ graphBasisKet n = (n x A : ℝ) • graphBasisKet n := by
  simp [graphGlGen_mulVec_ket]

private noncomputable def liftSiteVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n : StirringConfig V N ν) (x : V) :
    (SiteOccupation N ν → ℝ) →ₗ[ℝ] (StirringConfig V N ν → ℝ) where
  toFun v := ∑ q : SiteOccupation N ν, v q • graphBasisKet (Function.update n x q)
  map_add' u v := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sum]

private lemma liftSiteVec_siteBasisKet {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n : StirringConfig V N ν) (x : V) (q : SiteOccupation N ν) :
    liftSiteVec n x (siteBasisKet q) = graphBasisKet (Function.update n x q) := by
  simp [liftSiteVec, siteBasisKet_apply]

private lemma liftSiteVec_self {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n : StirringConfig V N ν) (x : V) :
    liftSiteVec n x (siteBasisKet (n x)) = graphBasisKet n := by
  rw [liftSiteVec_siteBasisKet, Function.update_eq_self]

private lemma graphGlGen_mulVec_liftSiteVec {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n : StirringConfig V N ν) (x : V) (A B : Fin N) (v : SiteOccupation N ν → ℝ) :
    graphGlGen x A B *ᵥ liftSiteVec n x v = liftSiteVec n x (siteGlGen A B *ᵥ v) := by
  have hv : v = ∑ q : SiteOccupation N ν, v q • siteBasisKet q := by
    ext r
    simp [siteBasisKet_apply]
  conv_rhs => rw [hv]
  simp only [liftSiteVec, LinearMap.coe_mk, AddHom.coe_mk, mulVec_sum, mulVec_smul, map_sum,
    map_smul]
  refine sum_congr rfl fun q _ ↦ congrArg (v q • ·) ?_
  rw [graphGlGen_mulVec_ket, siteGlGen_mulVec_ket]
  have hup : replaceSite (Function.update n x q) x A B =
      Function.update n x (siteTransfer q A B) := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx]
  rw [Function.update_self, hup]
  change (q B : ℝ) • graphBasisKet (Function.update n x (siteTransfer q A B)) =
    ∑ r : SiteOccupation N ν,
      ((q B : ℝ) • siteBasisKet (siteTransfer q A B)) r •
        graphBasisKet (Function.update n x r)
  simp [siteBasisKet_apply]

/-- Vertex particle-plus-hole conservation $\sum_{A=1}^N E_{AA}^x = \nu I$ on
$\mathbb{R}^\Omega$. -/
theorem sum_graphGlGen_diag {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) :
    ∑ A : Fin N, graphGlGen (ν := ν) x A A = (ν : ℝ) • 1 := by
  refine matrix_eq_of_mulVec_single fun n ↦ ?_
  change (∑ A : Fin N, graphGlGen x A A) *ᵥ graphBasisKet n = ((ν : ℝ) • 1) *ᵥ graphBasisKet n
  rw [← liftSiteVec_self n x, sum_mulVec]
  simp only [graphGlGen_mulVec_liftSiteVec, ← map_sum, ← sum_mulVec, sum_siteGlGen_diag,
    smul_mulVec, one_mulVec, map_smul]

/-- Same-vertex $\mathfrak{gl}(N)$ commutation relations
$[E_{AB}^x, E_{CD}^x] = \delta_{CB} E_{AD}^x - \delta_{AD} E_{CB}^x$. -/
theorem graphGlGen_comm_same {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) (A B C D : Fin N) :
    graphGlGen (ν := ν) x A B * graphGlGen x C D -
        graphGlGen x C D * graphGlGen x A B =
      (if C = B then (1 : ℝ) else 0) • graphGlGen x A D -
        (if A = D then (1 : ℝ) else 0) • graphGlGen x C B := by
  refine matrix_eq_of_mulVec_single fun n ↦ ?_
  change (graphGlGen x A B * graphGlGen x C D - graphGlGen x C D * graphGlGen x A B) *ᵥ
      graphBasisKet n =
    ((if C = B then (1 : ℝ) else 0) • graphGlGen x A D -
      (if A = D then (1 : ℝ) else 0) • graphGlGen x C B) *ᵥ graphBasisKet n
  rw [← liftSiteVec_self n x, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    graphGlGen_mulVec_liftSiteVec, graphGlGen_mulVec_liftSiteVec,
    graphGlGen_mulVec_liftSiteVec, graphGlGen_mulVec_liftSiteVec, ← map_sub]
  have hc := congrArg (· *ᵥ siteBasisKet (n x)) (siteGlGen_comm (ν := ν) A B C D)
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec] at hc
  rw [hc, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec,
    graphGlGen_mulVec_liftSiteVec, graphGlGen_mulVec_liftSiteVec]

/-- Generators supported on distinct vertices $x \neq y$ commute:
$E_{AB}^x E_{CD}^y = E_{CD}^y E_{AB}^x$. -/
theorem graphGlGen_comm_of_ne {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) (A B C D : Fin N) :
    graphGlGen (ν := ν) x A B * graphGlGen y C D =
      graphGlGen y C D * graphGlGen x A B := by
  refine matrix_eq_of_mulVec_single fun n ↦ ?_
  change (graphGlGen x A B * graphGlGen y C D) *ᵥ graphBasisKet n =
    (graphGlGen y C D * graphGlGen x A B) *ᵥ graphBasisKet n
  rw [← mulVec_mulVec, ← mulVec_mulVec, graphGlGen_mulVec_ket, mulVec_smul,
    graphGlGen_mulVec_ket, graphGlGen_mulVec_ket, mulVec_smul, graphGlGen_mulVec_ket,
    replaceSite_of_ne n hxy, replaceSite_of_ne n (Ne.symm hxy), smul_smul, smul_smul,
    mul_comm (n y D : ℝ) (n x B : ℝ)]
  congr 2
  ext z
  by_cases hzx : z = x
  · subst hzx
    simp [hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [Ne.symm hxy]
    · simp [hzx, hzy]

/-! ### Stochastic Hamiltonians and Markov generator transpose bridge -/

/-- Two-site edge Hamiltonian
$\mathcal{H}_{x,y} = \sum_{A,B=1}^N (E_{AB}^x E_{BA}^y - E_{BB}^x E_{AA}^y)$ for $x \neq y$
(and $0$ on a self-loop $x = y$, matching $\mathcal{L}_{x,x} = 0$). -/
noncomputable def edgeHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  if x = y then 0
  else ∑ A : Fin N, ∑ B : Fin N,
    (graphGlGen x A B * graphGlGen y B A - graphGlGen x B B * graphGlGen y A A)

theorem edgeHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    edgeHamiltonian (N := N) (ν := ν) x y =
      if x = y then 0
      else ∑ A : Fin N, ∑ B : Fin N,
        (graphGlGen x A B * graphGlGen y B A - graphGlGen x B B * graphGlGen y A A) := rfl

theorem edgeHamiltonian_of_ne {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) :
    edgeHamiltonian (N := N) (ν := ν) x y =
      ∑ A : Fin N, ∑ B : Fin N,
        (graphGlGen x A B * graphGlGen y B A - graphGlGen x B B * graphGlGen y A A) :=
  ite_eq_right_iff.mpr fun h ↦ (hxy h).elim

@[simp]
theorem edgeHamiltonian_self {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) :
    edgeHamiltonian (N := N) (ν := ν) x x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

theorem edgeHamiltonian_symm {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    edgeHamiltonian (N := N) (ν := ν) x y = edgeHamiltonian y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [edgeHamiltonian_of_ne hxy, edgeHamiltonian_of_ne (Ne.symm hxy), sum_comm]
    refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
    rw [graphGlGen_comm_of_ne hxy A B B A, graphGlGen_comm_of_ne hxy B B A A]

/-- Edge Hamiltonian $\mathcal{H}_e$ lifted to an undirected pair $e \in \mathrm{Sym2}(V)$. -/
noncomputable def sym2EdgeHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (e : Sym2 V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Sym2.lift ⟨edgeHamiltonian (N := N) (ν := ν), edgeHamiltonian_symm⟩ e

@[simp, grind =]
theorem sym2EdgeHamiltonian_mk {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x y : V) :
    sym2EdgeHamiltonian (N := N) (ν := ν) s(x, y) = edgeHamiltonian x y := rfl

/-- Boundary reservoir site Hamiltonian
$H_x = \sum_{A,B=1}^N \alpha_A^x (E_{AB}^x - E_{BB}^x)$. -/
noncomputable def siteHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N, α x A • (graphGlGen x A B - graphGlGen x B B)

theorem siteHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) :
    siteHamiltonian (ν := ν) α x =
      ∑ A : Fin N, ∑ B : Fin N, α x A • (graphGlGen x A B - graphGlGen x B B) := rfl

/-- Full stochastic Hamiltonian
$H = \sum_{e \in \mathcal{E}} \omega_e \mathcal{H}_e + \sum_{x \in V} \Gamma_x H_x$ of the open
multispecies stirring process. -/
noncomputable def stirringHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  (∑ e ∈ G.edgeFinset, ω e • sym2EdgeHamiltonian e) +
    ∑ x : V, Γ x • siteHamiltonian α x

theorem stirringHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) :
    stirringHamiltonian (ν := ν) G ω Γ α =
      (∑ e ∈ G.edgeFinset, ω e • sym2EdgeHamiltonian e) +
        ∑ x : V, Γ x • siteHamiltonian α x := rfl

private lemma dotProduct_graphBasisKet_right {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    dotProduct f (graphBasisKet n) = f n := by
  simp [dotProduct, graphBasisKet_apply]

/-- Bra-ket representation $\mathcal{L}_{x,y} f(\mathbf{n}) =
\langle f | \mathcal{H}_{x,y} | \mathbf{n} \rangle$ for a single edge. -/
theorem edgeGeneratorLinear_eq_bra_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    edgeGeneratorLinear x y f n = dotProduct f (edgeHamiltonian x y *ᵥ graphBasisKet n) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [edgeHamiltonian_of_ne hxy]
    have hswap : ∀ A B : Fin N,
        replaceSite (replaceSite n y B A) x A B = swapSites n x y B A := by
      intro A B
      ext z
      by_cases hzx : z = x
      · subst hzx
        rw [replaceSite_same, replaceSite_of_ne n hxy, swapSites_left n hxy]
      · by_cases hzy : z = y
        · subst hzy
          rw [replaceSite_of_ne _ (Ne.symm hxy), replaceSite_same, swapSites_right n hxy]
        · rw [replaceSite_of_ne _ hzx, replaceSite_of_ne _ hzy, swapSites_other n hzx hzy]
    simp only [sum_mulVec, sub_mulVec, ← mulVec_mulVec, graphGlGen_mulVec_ket, mulVec_smul,
      replaceSite_of_ne n hxy, replaceSite_self_label, smul_smul, hswap, dotProduct_sum,
      dotProduct_sub, dotProduct_smul, dotProduct_graphBasisKet_right, smul_eq_mul]
    rw [edgeGeneratorLinear_apply, sum_comm]
    refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
    ring

/-- Bra-ket representation $\mathcal{L}_x f(\mathbf{n}) =
\langle f | H_x | \mathbf{n} \rangle$ for a boundary reservoir site. -/
theorem siteGeneratorLinear_eq_bra_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    siteGeneratorLinear α x f n = dotProduct f (siteHamiltonian α x *ᵥ graphBasisKet n) := by
  rw [siteHamiltonian_def, siteGeneratorLinear_apply]
  simp only [sum_mulVec, smul_mulVec, sub_mulVec, graphGlGen_mulVec_ket, replaceSite_self_label,
    dotProduct_sum, dotProduct_smul, dotProduct_sub, dotProduct_graphBasisKet_right, smul_eq_mul]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  ring

/-- The edge Hamiltonian is the matrix transpose of the Markov edge generator:
$\mathcal{H}_{x,y} = \mathcal{L}_{x,y}^T$. -/
theorem edgeHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) :
    edgeHamiltonian (N := N) (ν := ν) x y = (edgeGeneratorMatrix x y)ᵀ := by
  ext m n
  have h1 := edgeGeneratorLinear_eq_bra_mulVec_ket x y (graphBasisKet m) n
  rw [← edgeGeneratorMatrix_mulVec_apply] at h1
  have hL : (edgeGeneratorMatrix x y *ᵥ graphBasisKet m) n = edgeGeneratorMatrix x y n m := by
    simp [mulVec, dotProduct, graphBasisKet_apply]
  have hR : dotProduct (graphBasisKet m) (edgeHamiltonian x y *ᵥ graphBasisKet n) =
      edgeHamiltonian x y m n := by
    simp [dotProduct, mulVec, graphBasisKet_apply]
  rw [hL, hR] at h1
  exact h1.symm

theorem sym2EdgeHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (e : Sym2 V) :
    sym2EdgeHamiltonian (N := N) (ν := ν) e = (sym2EdgeGeneratorMatrix e)ᵀ := by
  induction e using Sym2.ind with
  | _ x y => exact edgeHamiltonian_eq_transpose x y

/-- The site Hamiltonian is the matrix transpose of the Markov site generator:
$H_x = \mathcal{L}_x^T$. -/
theorem siteHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (α : V → Fin N → ℝ) (x : V) :
    siteHamiltonian (ν := ν) α x = (siteGeneratorMatrix α x)ᵀ := by
  ext m n
  have h1 := siteGeneratorLinear_eq_bra_mulVec_ket α x (graphBasisKet m) n
  rw [← siteGeneratorMatrix_mulVec_apply] at h1
  have hL : (siteGeneratorMatrix α x *ᵥ graphBasisKet m) n = siteGeneratorMatrix α x n m := by
    simp [mulVec, dotProduct, graphBasisKet_apply]
  have hR : dotProduct (graphBasisKet m) (siteHamiltonian α x *ᵥ graphBasisKet n) =
      siteHamiltonian α x m n := by
    simp [dotProduct, mulVec, graphBasisKet_apply]
  rw [hL, hR] at h1
  exact h1.symm

/-- Transpose duality $H = \mathcal{L}^T$ between the full stochastic Hamiltonian and the Markov
generator matrix. -/
theorem stirringHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) :
    stirringHamiltonian (ν := ν) G ω Γ α = (stirringGeneratorMatrix G ω Γ α)ᵀ := by
  rw [stirringHamiltonian_def, stirringGeneratorMatrix_def, transpose_add, transpose_sum,
    transpose_sum]
  congr 1
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [transpose_smul, sym2EdgeHamiltonian_eq_transpose]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [transpose_smul, siteHamiltonian_eq_transpose]

/-- Full bra-ket generator representation
$\mathcal{L} f(\mathbf{n}) = \langle f | H | \mathbf{n} \rangle$. -/
theorem stirringGeneratorLinear_eq_bra_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    stirringGeneratorLinear G ω Γ α f n =
      dotProduct f (stirringHamiltonian G ω Γ α *ᵥ graphBasisKet n) := by
  rw [← stirringGeneratorMatrix_mulVec_apply, stirringHamiltonian_eq_transpose]
  simp [mulVec, dotProduct, graphBasisKet_apply, mul_comm]

/-! ### Quadratic Casimir, coproduct Casimir, and repaired edge-Casimir identity -/

/-- Single-site quadratic Casimir $C = \sum_{A,B=1}^N E_{AB} E_{BA}$ of $\mathfrak{gl}(N)$ in the
symmetric representation. -/
noncomputable def siteCasimir {N ν : ℕ} :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N, siteGlGen A B * siteGlGen B A

theorem siteCasimir_def {N ν : ℕ} :
    siteCasimir (N := N) (ν := ν) =
      ∑ A : Fin N, ∑ B : Fin N, siteGlGen A B * siteGlGen B A := rfl

/-- Exact scalar action $C = \nu(\nu + N - 1) I$ of the quadratic Casimir on the symmetric
representation $\Omega_x$. -/
theorem siteCasimir_eq_smul_one {N ν : ℕ} :
    siteCasimir (N := N) (ν := ν) = ((ν : ℝ) * ((ν : ℝ) + (N : ℝ) - 1)) • 1 := by
  ext m n
  have hcancel : ∀ A B : Fin N,
      occInt n + deltaInt B - deltaInt A + deltaInt A - deltaInt B = occInt n := by
    intro A B; ext X; simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [siteCasimir_def, Matrix.sum_apply, siteGlGen_mul_apply, hcancel, occInt_inj,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, mul_one]
    rcases eq_or_ne N 0 with rfl | hN
    · have hν : ν = 0 := by simpa using m.sum_count.symm
      subst hν; simp
    · have hinner : ∀ A : Fin N,
          (∑ B : Fin N, (m A : ℝ) * ((m B : ℝ) + 1 - if A = B then 1 else 0)) =
            (m A : ℝ) * ((ν : ℝ) + (N : ℝ) - 1) := by
        intro A
        rw [← mul_sum]
        congr 1
        simp [sum_sub_distrib, sum_add_distrib, ← Nat.cast_sum, siteOccupation_sum]
      simp only [hinner, ← sum_mul, ← Nat.cast_sum, siteOccupation_sum]
  · simp [hmn]

/-- Eigenvalue equation $C |n\rangle = \nu(\nu + N - 1) |n\rangle$ on single-site basis kets. -/
theorem siteCasimir_mulVec_ket {N ν : ℕ} (n : SiteOccupation N ν) :
    siteCasimir *ᵥ siteBasisKet n =
      ((ν : ℝ) * ((ν : ℝ) + (N : ℝ) - 1)) • siteBasisKet n := by
  rw [siteCasimir_eq_smul_one, smul_mulVec, one_mulVec]

/-- Centrality $[C, E_{CD}] = 0$ of the single-site quadratic Casimir. -/
theorem siteCasimir_comm_siteGlGen {N ν : ℕ} (C D : Fin N) :
    siteCasimir (N := N) (ν := ν) * siteGlGen C D = siteGlGen C D * siteCasimir := by
  rw [siteCasimir_eq_smul_one, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]

private lemma sum_graphGlGen_casimir {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) :
    ∑ A : Fin N, ∑ B : Fin N, graphGlGen (ν := ν) x A B * graphGlGen x B A =
      ((ν : ℝ) * ((ν : ℝ) + (N : ℝ) - 1)) • 1 := by
  refine matrix_eq_of_mulVec_single fun n ↦ ?_
  change (∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen x B A) *ᵥ graphBasisKet n =
    (((ν : ℝ) * ((ν : ℝ) + (N : ℝ) - 1)) • 1) *ᵥ graphBasisKet n
  rw [← liftSiteVec_self n x]
  simp only [sum_mulVec, ← mulVec_mulVec, graphGlGen_mulVec_liftSiteVec, ← map_sum]
  have hc := congrArg (· *ᵥ siteBasisKet (n x)) (siteCasimir_eq_smul_one (N := N) (ν := ν))
  simp only [siteCasimir_def, sum_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec] at hc
  rw [hc, map_smul, smul_mulVec, one_mulVec]

/-- Two-site coproduct $\Delta_{x,y}(C) = 2 \sum_{A,B} E_{AB}^x E_{BA}^y + C^x + C^y$ of the
quadratic Casimir acting on sites $x$ and $y$. -/
noncomputable def edgeCoproductCasimir {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  (2 : ℝ) • (∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen y B A) +
    (∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen x B A) +
    ∑ A : Fin N, ∑ B : Fin N, graphGlGen y A B * graphGlGen y B A

theorem edgeCoproductCasimir_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) :
    edgeCoproductCasimir (N := N) (ν := ν) x y =
      (2 : ℝ) • (∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen y B A) +
        (∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen x B A) +
        ∑ A : Fin N, ∑ B : Fin N, graphGlGen y A B * graphGlGen y B A := rfl

/-- Coproduct factorization $\Delta_{x,y}(C) = \sum_{A,B=1}^N \Delta_{x,y}(E_{AB})
\Delta_{x,y}(E_{BA})$ for distinct vertices $x \neq y$. -/
theorem edgeCoproductCasimir_eq_sum_coproduct {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) :
    edgeCoproductCasimir (N := N) (ν := ν) x y =
      ∑ A : Fin N, ∑ B : Fin N,
        (graphGlGen x A B + graphGlGen y A B) * (graphGlGen x B A + graphGlGen y B A) := by
  have hyx : (∑ A : Fin N, ∑ B : Fin N, graphGlGen (ν := ν) y A B * graphGlGen x B A) =
      ∑ A : Fin N, ∑ B : Fin N, graphGlGen x A B * graphGlGen y B A := by
    rw [sum_comm]
    refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
    exact graphGlGen_comm_of_ne (Ne.symm hxy) A B B A
  simp only [add_mul, mul_add, sum_add_distrib, hyx]
  rw [edgeCoproductCasimir_def, two_smul]
  abel

/-- Repaired edge-Casimir decomposition
$\mathcal{H}_{x,y} = \frac{1}{2} \Delta_{x,y}(C) - \nu(2\nu + N - 1) I$ for $x \neq y$. -/
theorem edgeHamiltonian_eq_half_coproductCasimir_sub {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} {x y : V} (hxy : x ≠ y) :
    edgeHamiltonian (N := N) (ν := ν) x y =
      (1 / 2 : ℝ) • edgeCoproductCasimir x y -
        ((ν : ℝ) * (2 * (ν : ℝ) + (N : ℝ) - 1)) • 1 := by
  rw [edgeHamiltonian_of_ne hxy, edgeCoproductCasimir_def, sum_graphGlGen_casimir x,
    sum_graphGlGen_casimir y]
  have hdiag : (∑ A : Fin N, ∑ B : Fin N, graphGlGen (ν := ν) x B B * graphGlGen y A A) =
      ((ν : ℝ) * (ν : ℝ)) • 1 := by
    have hx := sum_graphGlGen_diag (V := V) (N := N) (ν := ν) x
    have hy := sum_graphGlGen_diag (V := V) (N := N) (ν := ν) y
    have hprod : (∑ B : Fin N, graphGlGen (ν := ν) x B B) * (∑ A : Fin N, graphGlGen y A A) =
        ∑ A : Fin N, ∑ B : Fin N, graphGlGen x B B * graphGlGen y A A := by
      rw [sum_mul, sum_comm]
      refine sum_congr rfl fun A _ ↦ mul_sum _ _ _
    rw [← hprod, hx, hy, Algebra.smul_mul_assoc, one_mul, smul_smul]
  simp only [sum_sub_distrib, hdiag, smul_add, smul_smul]
  ext m n
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma casimir_comm_of_gl_comm {S : Type*} [Fintype S] {N : ℕ}
    (E : Fin N → Fin N → Matrix S S ℝ)
    (hcomm : ∀ A B C D : Fin N, E A B * E C D - E C D * E A B =
      (if C = B then (1 : ℝ) else 0) • E A D - (if A = D then (1 : ℝ) else 0) • E C B)
    (C D : Fin N) :
    (∑ A : Fin N, ∑ B : Fin N, E A B * E B A) * E C D =
      E C D * (∑ A : Fin N, ∑ B : Fin N, E A B * E B A) := by
  classical
  refine sub_eq_zero.mp ?_
  simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  have hleib : ∀ A B : Fin N,
      E A B * E B A * E C D - E C D * (E A B * E B A) =
        E A B * (E B A * E C D - E C D * E B A) +
          (E A B * E C D - E C D * E A B) * E B A := by
    intro A B
    calc
      E A B * E B A * E C D - E C D * (E A B * E B A)
        = (E A B * (E B A * E C D) - E A B * (E C D * E B A)) +
            (E A B * (E C D * E B A) - E C D * (E A B * E B A)) := by
          rw [sub_add_sub_cancel, mul_assoc (E A B) (E B A) (E C D)]
      _ = E A B * (E B A * E C D - E C D * E B A) +
            (E A B * E C D - E C D * E A B) * E B A := by
          rw [mul_sub, sub_mul, mul_assoc (E A B) (E C D) (E B A),
            mul_assoc (E C D) (E A B) (E B A)]
  simp only [hleib, hcomm, mul_sub, sub_mul, ite_smul, one_smul, zero_smul, mul_ite, mul_zero,
    ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib]
  have h1 : (∑ A : Fin N, ∑ B : Fin N, if C = A then E A B * E B D else 0) =
      ∑ B : Fin N, E C B * E B D := by simp
  have h2 : (∑ A : Fin N, ∑ B : Fin N, if B = D then E A B * E C A else 0) =
      ∑ A : Fin N, E A D * E C A := by simp
  have h3 : (∑ A : Fin N, ∑ B : Fin N, if C = B then E A D * E B A else 0) =
      ∑ A : Fin N, E A D * E C A := by simp
  have h4 : (∑ A : Fin N, ∑ B : Fin N, if A = D then E C B * E B A else 0) =
      ∑ B : Fin N, E C B * E B D := by simp
  rw [h1, h2, h3, h4, sub_add_sub_cancel, sub_self]

/-- Each coproduct generator $E_{CD}^x + E_{CD}^y$ commutes with $\Delta_{x,y}(C)$ when
$x \neq y$. -/
theorem edgeCoproductCasimir_comm_coproduct {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) (C D : Fin N) :
    edgeCoproductCasimir (N := N) (ν := ν) x y * (graphGlGen x C D + graphGlGen y C D) =
      (graphGlGen x C D + graphGlGen y C D) * edgeCoproductCasimir x y := by
  have hΔcomm : ∀ A B C' D' : Fin N,
      (graphGlGen (ν := ν) x A B + graphGlGen y A B) *
          (graphGlGen x C' D' + graphGlGen y C' D') -
        (graphGlGen x C' D' + graphGlGen y C' D') *
          (graphGlGen x A B + graphGlGen y A B) =
        (if C' = B then (1 : ℝ) else 0) • (graphGlGen x A D' + graphGlGen y A D') -
          (if A = D' then (1 : ℝ) else 0) • (graphGlGen x C' B + graphGlGen y C' B) := by
    intro A B C' D'
    have hx := graphGlGen_comm_same (ν := ν) x A B C' D'
    have hy := graphGlGen_comm_same (ν := ν) y A B C' D'
    have hxy1 := graphGlGen_comm_of_ne (ν := ν) hxy A B C' D'
    have hxy2 := graphGlGen_comm_of_ne (ν := ν) (Ne.symm hxy) A B C' D'
    have hsum := congrArg₂ (· + ·) hx hy
    simp only [smul_add]
    rw [← sub_add_sub_comm]
    calc
      (graphGlGen x A B + graphGlGen y A B) * (graphGlGen x C' D' + graphGlGen y C' D') -
          (graphGlGen x C' D' + graphGlGen y C' D') * (graphGlGen x A B + graphGlGen y A B)
        = (graphGlGen x A B * graphGlGen x C' D' - graphGlGen x C' D' * graphGlGen x A B) +
            (graphGlGen y A B * graphGlGen y C' D' - graphGlGen y C' D' * graphGlGen y A B) +
            (graphGlGen x A B * graphGlGen y C' D' - graphGlGen y C' D' * graphGlGen x A B) +
            (graphGlGen y A B * graphGlGen x C' D' - graphGlGen x C' D' * graphGlGen y A B) := by
          simp only [add_mul, mul_add]
          abel
      _ = (graphGlGen x A B * graphGlGen x C' D' - graphGlGen x C' D' * graphGlGen x A B) +
            (graphGlGen y A B * graphGlGen y C' D' - graphGlGen y C' D' * graphGlGen y A B) := by
          rw [hxy1, hxy2, sub_self, sub_self, add_zero, add_zero]
      _ = _ := hsum
  rw [edgeCoproductCasimir_eq_sum_coproduct hxy]
  exact casimir_comm_of_gl_comm (fun A B ↦ graphGlGen x A B + graphGlGen y A B) hΔcomm C D

/-- Any linear combination $\Delta_{x,y}(M) = \sum_{A,B} M_{AB} (E_{AB}^x + E_{AB}^y)$ of
coproduct generators commutes with $\Delta_{x,y}(C)$ when $x \neq y$. -/
theorem edgeCoproductCasimir_comm_diagSum {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) (M : Fin N → Fin N → ℝ) :
    edgeCoproductCasimir (N := N) (ν := ν) x y *
        (∑ A : Fin N, ∑ B : Fin N, M A B • (graphGlGen x A B + graphGlGen y A B)) =
      (∑ A : Fin N, ∑ B : Fin N, M A B • (graphGlGen x A B + graphGlGen y A B)) *
        edgeCoproductCasimir x y := by
  simp only [mul_sum, sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    edgeCoproductCasimir_comm_coproduct hxy]

/-- Coproduct symmetry $[\mathcal{H}_{x,y}, \Delta_{x,y}(M)] = 0$ of the edge Hamiltonian for
distinct vertices $x \neq y$ and any $M : \mathrm{Fin}\, N \to \mathrm{Fin}\, N \to \mathbb{R}$. -/
theorem edgeHamiltonian_comm_diagSum {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) (M : Fin N → Fin N → ℝ) :
    edgeHamiltonian (N := N) (ν := ν) x y *
        (∑ A : Fin N, ∑ B : Fin N, M A B • (graphGlGen x A B + graphGlGen y A B)) =
      (∑ A : Fin N, ∑ B : Fin N, M A B • (graphGlGen x A B + graphGlGen y A B)) *
        edgeHamiltonian x y := by
  rw [edgeHamiltonian_eq_half_coproductCasimir_sub hxy]
  simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
    edgeCoproductCasimir_comm_diagSum hxy M]

/-! ### Counterexamples to unadjusted Casimir scalar constants (Errata) -/

/-- At $N = 2, \nu = 1$, the single-site quadratic Casimir $C$ equals $2 I$, refuting the
unshifted formula $\nu(\nu + N) I = 3 I$. -/
theorem not_siteCasimir_paper_formula :
    siteCasimir (N := 2) (ν := 1) ≠ ((1 : ℝ) * ((1 : ℝ) + (2 : ℝ))) • 1 := by
  intro h
  rw [siteCasimir_eq_smul_one] at h
  have h0 := congrArg (fun M ↦ M (allHolesOccupation 2 1) (allHolesOccupation 2 1)) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  norm_num at h0

/-- On the two-vertex configuration space $V = \mathrm{Fin}\, 2$ at $N = 2, \nu = 1$, the edge
Hamiltonian $\mathcal{H}_{0,1}$ refutes the unshifted scalar constant $\nu(2\nu + N) = 4$. -/
theorem not_edgeHamiltonian_paper_casimir_formula :
    edgeHamiltonian (V := Fin 2) (N := 2) (ν := 1) 0 1 ≠
      (1 / 2 : ℝ) • edgeCoproductCasimir 0 1 - ((1 : ℝ) * (2 * (1 : ℝ) + (2 : ℝ))) • 1 := by
  intro h
  rw [edgeHamiltonian_eq_half_coproductCasimir_sub (by decide : (0 : Fin 2) ≠ 1)] at h
  have hsub := congrArg
    ((1 / 2 : ℝ) • edgeCoproductCasimir (V := Fin 2) (N := 2) (ν := 1) 0 1 - ·) h
  simp only [sub_sub_cancel] at hsub
  let n₀ : StirringConfig (Fin 2) 2 1 := fun _ ↦ allHolesOccupation 2 1
  have h0 := congrArg (fun M ↦ M n₀ n₀) hsub
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  norm_num at h0

end Papers.arxiv_2312_15532
