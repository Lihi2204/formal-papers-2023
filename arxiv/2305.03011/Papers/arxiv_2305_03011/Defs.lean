module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar

/-!
# Core Definitions for the Yang-Baxterization Process

Shared tensor-leg embeddings, spectral and braid Yang-Baxter equations, $m$-strand operator
embeddings, and Lagrange spectral-projector constructions for the formalization of
`arXiv:2305.03011v1` inside `namespace Papers.arxiv_2305_03011`.

## Main declarations

* `Papers.arxiv_2305_03011.checkROfR`, `Papers.arxiv_2305_03011.rOfCheckR`: bijection
  $\check{R}(u) = P R(u)$ and $R(u) = P \check{R}(u)$ using `EllipticDynamicalRMatrix.flipMatrix`.
* `Papers.arxiv_2305_03011.embedAdjacent`: $m$-strand adjacent operator embeddings on matrix
  tensor powers $(\mathrm{Fin}\,m \to \mathrm{Fin}\,N)$, alongside
  `EllipticDynamicalRMatrix.embed12`, `EllipticDynamicalRMatrix.embed13`, and
  `EllipticDynamicalRMatrix.embed23`.
* `Papers.arxiv_2305_03011.SatisfiesSpectralYBE`,
  `Papers.arxiv_2305_03011.SatisfiesBraidYBE`,
  `Papers.arxiv_2305_03011.SatisfiesAbstractBraidYBE`,
  `Papers.arxiv_2305_03011.SatisfiesYangBaxterOperators`: operator, matrix, and abstract-algebra
  forms of the Yang-Baxter equation with spectral parameter.
* `Papers.arxiv_2305_03011.rYBE_iff_checkRYBE`: equivalence between $R_{12} R_{13} R_{23}$
  and $\check{R}_{12} \check{R}_{23} \check{R}_{12}$.
* `Papers.arxiv_2305_03011.lagrangeProjector`, `Papers.arxiv_2305_03011.liLambda`,
  `Papers.arxiv_2305_03011.baxterizedOfProj`: Lagrange spectral projectors and Li's ansatz
  for $\check{R}(u)$.

## Source correspondence

* `main.tex:88-115`: `SatisfiesSpectralYBE`, `checkROfR`, `rOfCheckR`, `rYBE_iff_checkRYBE`,
  `embedAdjacent`, `SatisfiesYangBaxterOperators`.
* `main.tex:1130-1166`: `lagrangeProjector`, `liLambda`, `baxterizedOfProj`.
-/

public section

namespace Papers.arxiv_2305_03011

open EllipticDynamicalRMatrix
open scoped BigOperators Kronecker Matrix

/-! ### 1. Tensor-factor transposition and three-leg embeddings -/

section ThreeLegMatrices

variable {K : Type*}

section SemiringOps

variable [Semiring K]

/-- Braid form $\check{R} = P R$ from an $R$-matrix $R$. -/
def checkROfR {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  flipMatrix N * R

/-- Standard $R$-matrix $R = P \check{R}$ from a braid matrix $\check{R}$. -/
def rOfCheckR {N : ℕ} (Rc : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  flipMatrix N * Rc

theorem checkROfR_def {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    checkROfR R = flipMatrix N * R := (rfl)

theorem rOfCheckR_def {N : ℕ} (Rc : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    rOfCheckR Rc = flipMatrix N * Rc := (rfl)

@[simp]
theorem checkROfR_apply {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N) :
    checkROfR R p q = R p.swap q := by
  rw [checkROfR_def, flipMatrix_mul_apply]

@[simp]
theorem rOfCheckR_apply {N : ℕ} (Rc : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N) :
    rOfCheckR Rc p q = Rc p.swap q := by
  rw [rOfCheckR_def, flipMatrix_mul_apply]

@[simp]
theorem checkROfR_rOfCheckR {N : ℕ} (Rc : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    checkROfR (rOfCheckR Rc) = Rc := by
  ext p q; simp

@[simp]
theorem rOfCheckR_checkROfR {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    rOfCheckR (checkROfR R) = R := by
  ext p q; simp

@[simp]
theorem checkROfR_smul {N : ℕ} (c : K) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    checkROfR (c • R) = c • checkROfR R := by
  ext p q; simp

@[simp]
theorem checkROfR_add {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    checkROfR (A + B) = checkROfR A + checkROfR B := by
  ext p q; simp

@[simp]
theorem checkROfR_flipMatrix (N : ℕ) :
    checkROfR (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext p q; simp [flipMatrix_apply, Matrix.one_apply, Prod.swap_eq_iff_eq_swap]

@[simp]
theorem rOfCheckR_one (N : ℕ) :
    rOfCheckR (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = flipMatrix N := by
  ext p q
  simp only [rOfCheckR_apply, Matrix.one_apply, flipMatrix_apply]
  by_cases h : p.swap = q
  · have h' : p = q.swap := Prod.swap_eq_iff_eq_swap.mp h
    simp [h']
  · have h' : p ≠ q.swap := fun hh ↦ h (Prod.swap_eq_iff_eq_swap.mpr hh)
    simp [h, h']

@[simp]
theorem embed12_one (N : ℕ) :
    embed12 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [embed12_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem embed13_one (N : ℕ) :
    embed13 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [embed13_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem embed23_one (N : ℕ) :
    embed23 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [embed23_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem embed12_add {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 (A + B) = embed12 A + embed12 B := by
  ext p q; simp only [embed12_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp]
theorem embed13_add {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (A + B) = embed13 A + embed13 B := by
  ext p q; simp only [embed13_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp]
theorem embed23_add {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 (A + B) = embed23 A + embed23 B := by
  ext p q; simp only [embed23_apply, Matrix.add_apply]; split_ifs <;> simp

theorem embed12_mul {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 (A * B) = embed12 A * embed12 B := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases hcf : c = f
  · subst hcf
    simp only [embed12_apply, ↓reduceIte, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
    · intro z _ hz
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only
      rw [ite_eq_right_iff.mpr (fun hn ↦ (hz hn.symm).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [embed12_apply, hcf, ↓reduceIte, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    split_ifs with h1 h2
    · exact (hcf (h1.trans h2)).elim
    · simp
    · simp
    · simp

theorem embed23_mul {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 (A * B) = embed23 A * embed23 B := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases had : a = d
  · subst had
    simp only [embed23_apply, ↓reduceIte, Matrix.mul_apply]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [hx, Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [embed23_apply, had, ↓reduceIte, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    split_ifs with h1 h2
    · exact (had (h1.trans h2)).elim
    · simp
    · simp
    · simp

theorem embed12_kronecker {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 M =
      Matrix.reindex (Equiv.prodAssoc (Fin N) (Fin N) (Fin N))
        (Equiv.prodAssoc (Fin N) (Fin N) (Fin N))
        (M ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [embed12_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem embed23_kronecker {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 M = (1 : Matrix (Fin N) (Fin N) K) ⊗ₖ M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [embed23_apply, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem perm12_mul_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed12 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (b, a, c) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)]
  · simp [flipMatrix_apply]
  · intro r _ hr
    have h0 : embed12 (flipMatrix N : Matrix _ _ K) (a, b, c) r = 0 := by
      simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext rfl (Prod.ext rfl h1.symm))
      · rfl
      · rfl
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm23_mul_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed23 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (a, c, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)]
  · simp [flipMatrix_apply]
  · intro r _ hr
    have h0 : embed23 (flipMatrix N : Matrix _ _ K) (a, b, c) r = 0 := by
      simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext h1.symm (Prod.ext rfl rfl))
      · rfl
      · rfl
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_perm12_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed12 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (b, a, c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)]
  · simp [flipMatrix_apply]
  · intro r _ hr
    have h0 : embed12 (flipMatrix N : Matrix _ _ K) r (a, b, c) = 0 := by
      simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext rfl (Prod.ext rfl h1))
      · rfl
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_perm23_apply {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed23 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (a, c, b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)]
  · simp [flipMatrix_apply]
  · intro r _ hr
    have h0 : embed23 (flipMatrix N : Matrix _ _ K) r (a, b, c) = 0 := by
      simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk]
      split_ifs with h1 h2
      · exfalso
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hr (Prod.ext h1 (Prod.ext rfl rfl))
      · rfl
      · rfl
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem perm12_mul_perm23_mul_perm12_eq {N : ℕ} :
    embed12 (flipMatrix N : Matrix _ _ K) * embed23 (flipMatrix N) * embed12 (flipMatrix N) =
      embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed23 (flipMatrix N) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, embed12_apply,
    Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, embed23_apply, flipMatrix_apply,
    flipMatrix_apply]
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases ha : a = f <;> by_cases hb : b = e <;> by_cases hc : c = d <;> simp [ha, hb, hc]

private theorem perm12_conj_embed23 {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 (flipMatrix N : Matrix _ _ K) * embed23 M * embed12 (flipMatrix N) = embed13 M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm12_mul_apply, mul_perm12_apply, embed23_apply, embed13_apply]

private theorem perm23_conj_embed12 {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 (flipMatrix N : Matrix _ _ K) * embed12 M * embed23 (flipMatrix N) = embed13 M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm23_mul_apply, mul_perm23_apply, embed12_apply, embed13_apply]

end SemiringOps

end ThreeLegMatrices

/-! ### 2. Yang-Baxter equations and $m$-strand embeddings -/

section YBEDefs

variable {K : Type*}

/-- Matrix operator Yang-Baxter equation (Eq. 1 of Section 2.1):
$R_{12}(u) R_{13}(u + v) R_{23}(v) = R_{23}(v) R_{13}(u + v) R_{12}(u)$. -/
def SatisfiesSpectralYBE [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Prop :=
  ∀ u v : K,
    embed12 (R u) * embed13 (R (u + v)) * embed23 (R v) =
      embed23 (R v) * embed13 (R (u + v)) * embed12 (R u)

theorem satisfiesSpectralYBE_def [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesSpectralYBE R =
      (∀ u v : K,
        embed12 (R u) * embed13 (R (u + v)) * embed23 (R v) =
          embed23 (R v) * embed13 (R (u + v)) * embed12 (R u)) := (rfl)

@[simp]
theorem satisfiesSpectralYBE_iff [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesSpectralYBE R ↔
      ∀ u v : K,
        embed12 (R u) * embed13 (R (u + v)) * embed23 (R v) =
          embed23 (R v) * embed13 (R (u + v)) * embed12 (R u) := by
  rw [satisfiesSpectralYBE_def]

/-- Braid-form matrix Yang-Baxter equation on $K^N \otimes K^N \otimes K^N$ (Eq. 6, $m = 3$):
$\check{R}_{12}(u) \check{R}_{23}(u + v) \check{R}_{12}(v) =
  \check{R}_{23}(v) \check{R}_{12}(u + v) \check{R}_{23}(u)$. -/
def SatisfiesBraidYBE [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Prop :=
  ∀ u v : K,
    embed12 (Rc u) * embed23 (Rc (u + v)) * embed12 (Rc v) =
      embed23 (Rc v) * embed12 (Rc (u + v)) * embed23 (Rc u)

theorem satisfiesBraidYBE_def [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesBraidYBE Rc =
      (∀ u v : K,
        embed12 (Rc u) * embed23 (Rc (u + v)) * embed12 (Rc v) =
          embed23 (Rc v) * embed12 (Rc (u + v)) * embed23 (Rc u)) := (rfl)

@[simp]
theorem satisfiesBraidYBE_iff [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesBraidYBE Rc ↔
      ∀ u v : K,
        embed12 (Rc u) * embed23 (Rc (u + v)) * embed12 (Rc v) =
          embed23 (Rc v) * embed12 (Rc (u + v)) * embed23 (Rc u) := by
  rw [satisfiesBraidYBE_def]

/-- Equivalence between the $R$-matrix YBE for $R(u)$ and the braid YBE for
$\check{R}(u) = P R(u)$. -/
theorem rYBE_iff_checkRYBE [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesSpectralYBE R ↔ SatisfiesBraidYBE (fun u ↦ checkROfR (R u)) := by
  rw [satisfiesSpectralYBE_iff, satisfiesBraidYBE_iff]
  let p12 : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
    embed12 (flipMatrix N : Matrix _ _ K)
  let p23 : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
    embed23 (flipMatrix N : Matrix _ _ K)
  have hp12 : p12 * p12 = 1 := by
    dsimp only [p12]; rw [← embed12_mul, flipMatrix_mul_self, embed12_one]
  have hp23 : p23 * p23 = 1 := by
    dsimp only [p23]; rw [← embed23_mul, flipMatrix_mul_self, embed23_one]
  have h12_23 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed12 M * p23 = p23 * embed13 M := fun M ↦ by
    calc
      embed12 M * p23
          = (p23 * p23) * (embed12 M * p23) := by rw [hp23, Matrix.one_mul]
      _ = p23 * (p23 * embed12 M * p23) := by simp only [Matrix.mul_assoc]
      _ = p23 * embed13 M := by rw [perm23_conj_embed12 M]
  have h23_12 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed23 M * p12 = p12 * embed13 M := fun M ↦ by
    calc
      embed23 M * p12
          = (p12 * p12) * (embed23 M * p12) := by rw [hp12, Matrix.one_mul]
      _ = p12 * (p12 * embed23 M * p12) := by simp only [Matrix.mul_assoc]
      _ = p12 * embed13 M := by rw [perm12_conj_embed23 M]
  have h13_12 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed13 M * p12 = p12 * embed23 M := fun M ↦ by
    rw [← perm12_conj_embed23 M]
    calc
      (p12 * embed23 M * p12) * p12
          = p12 * embed23 M * (p12 * p12) := Matrix.mul_assoc _ _ _
      _ = p12 * embed23 M := by rw [hp12, Matrix.mul_one]
  have h13_23 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed13 M * p23 = p23 * embed12 M := fun M ↦ by
    rw [← perm23_conj_embed12 M]
    calc
      (p23 * embed12 M * p23) * p23
          = p23 * embed12 M * (p23 * p23) := Matrix.mul_assoc _ _ _
      _ = p23 * embed12 M := by rw [hp23, Matrix.mul_one]
  have h12 : ∀ u, embed12 (checkROfR (R u)) = p12 * embed12 (R u) := fun u ↦ by
    rw [checkROfR_def, embed12_mul]
  have h23 : ∀ u, embed23 (checkROfR (R u)) = p23 * embed23 (R u) := fun u ↦ by
    rw [checkROfR_def, embed23_mul]
  have hL : ∀ u v : K,
      embed12 (checkROfR (R u)) * embed23 (checkROfR (R (u + v))) * embed12 (checkROfR (R v)) =
        (p12 * p23 * p12) * (embed23 (R u) * embed13 (R (u + v)) * embed12 (R v)) := by
    intro u v
    rw [h12, h23, h12]
    calc
      p12 * embed12 (R u) * (p23 * embed23 (R (u + v))) * (p12 * embed12 (R v))
          = p12 * (embed12 (R u) * p23) * (embed23 (R (u + v)) * p12) * embed12 (R v) := by
            simp only [Matrix.mul_assoc]
      _ = p12 * (p23 * embed13 (R u)) * (p12 * embed13 (R (u + v))) * embed12 (R v) := by
            rw [h12_23, h23_12]
      _ = p12 * p23 * (embed13 (R u) * p12) * embed13 (R (u + v)) * embed12 (R v) := by
            simp only [Matrix.mul_assoc]
      _ = (p12 * p23 * p12) * (embed23 (R u) * embed13 (R (u + v)) * embed12 (R v)) := by
            rw [h13_12]; simp only [Matrix.mul_assoc]
  have hR : ∀ u v : K,
      embed23 (checkROfR (R v)) * embed12 (checkROfR (R (u + v))) * embed23 (checkROfR (R u)) =
        (p23 * p12 * p23) * (embed12 (R v) * embed13 (R (u + v)) * embed23 (R u)) := by
    intro u v
    rw [h23, h12, h23]
    calc
      p23 * embed23 (R v) * (p12 * embed12 (R (u + v))) * (p23 * embed23 (R u))
          = p23 * (embed23 (R v) * p12) * (embed12 (R (u + v)) * p23) * embed23 (R u) := by
            simp only [Matrix.mul_assoc]
      _ = p23 * (p12 * embed13 (R v)) * (p23 * embed13 (R (u + v))) * embed23 (R u) := by
            rw [h23_12, h12_23]
      _ = p23 * p12 * (embed13 (R v) * p23) * embed13 (R (u + v)) * embed23 (R u) := by
            simp only [Matrix.mul_assoc]
      _ = (p23 * p12 * p23) * (embed12 (R v) * embed13 (R (u + v)) * embed23 (R u)) := by
            rw [h13_23]; simp only [Matrix.mul_assoc]
  let w0 : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K := p12 * p23 * p12
  have hw0_sq : w0 * w0 = 1 := by
    calc
      w0 * w0 = p12 * (p23 * ((p12 * p12) * (p23 * p12))) := by
          dsimp only [w0]; simp only [Matrix.mul_assoc]
      _ = p12 * ((p23 * p23) * p12) := by
          rw [hp12, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hp23, Matrix.one_mul, hp12]
  have hw0_eq : p23 * p12 * p23 = w0 := perm12_mul_perm23_mul_perm12_eq.symm
  constructor
  · intro h u v
    rw [hL, hR, hw0_eq]
    have huv := h v u
    rw [add_comm v u] at huv
    exact congrArg (w0 * ·) huv.symm
  · intro h u v
    have heq := h v u
    rw [hL, hR, hw0_eq, add_comm v u] at heq
    have heq' := congrArg (w0 * ·) heq
    calc
      embed12 (R u) * embed13 (R (u + v)) * embed23 (R v)
          = 1 * (embed12 (R u) * embed13 (R (u + v)) * embed23 (R v)) := (Matrix.one_mul _).symm
      _ = w0 * (w0 * (embed12 (R u) * embed13 (R (u + v)) * embed23 (R v))) := by
          rw [← hw0_sq, Matrix.mul_assoc]
      _ = w0 * (w0 * (embed23 (R v) * embed13 (R (u + v)) * embed12 (R u))) := heq'.symm
      _ = 1 * (embed23 (R v) * embed13 (R (u + v)) * embed12 (R u)) := by
          rw [← Matrix.mul_assoc, hw0_sq]
      _ = embed23 (R v) * embed13 (R (u + v)) * embed12 (R u) := Matrix.one_mul _

end YBEDefs

/-! ### 3. Multi-strand tensor-chain Yang-Baxter operators and abstract YBE -/

section MultiStrand

variable {K : Type*}

/-- Embed a two-site matrix $M$ acting on sites $(i, i + 1)$ of an $m$-fold tensor space
$(\mathrm{Fin}\,m \to \mathrm{Fin}\,N)$ (`I^{(1)} ⊗ ... ⊗ M^{(i,i+1)} ⊗ ... ⊗ I^{(m)}`). -/
def embedAdjacent [Zero K] {m N : ℕ} (i : Fin (m - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) K :=
  Matrix.of fun p q ↦
    if ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = q j then
      M (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩)
        (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩)
    else 0

theorem embedAdjacent_def [Zero K] {m N : ℕ} (i : Fin (m - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i M =
      Matrix.of fun p q ↦
        if ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = q j then
          M (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩)
            (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩)
        else 0 := (rfl)

@[simp]
theorem embedAdjacent_apply [Zero K] {m N : ℕ} (i : Fin (m - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (p q : Fin m → Fin N) :
    embedAdjacent i M p q =
      if ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = q j then
        M (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩)
          (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩)
      else 0 := (rfl)

section EmbedAdjacentOps

variable [Semiring K]

@[simp]
theorem embedAdjacent_one {m N : ℕ} (i : Fin (m - 1)) :
    embedAdjacent i (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [embedAdjacent_apply]
  · rw [embedAdjacent_apply, Matrix.one_apply_ne hpq]
    split_ifs with h1
    · have hne : (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩) ≠
          (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩) := by
        intro heq
        apply hpq
        funext j
        by_cases hj0 : (j : ℕ) = i
        · have hj : j = ⟨i, by omega⟩ := Fin.ext hj0
          simpa [hj] using congrArg Prod.fst heq
        · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
          · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hj1
            simpa [hj] using congrArg Prod.snd heq
          · exact h1 j hj0 hj1
      exact Matrix.one_apply_ne hne
    · rfl

@[simp]
theorem embedAdjacent_smul {m N : ℕ} (c : K) (i : Fin (m - 1))
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i (c • M) = c • embedAdjacent i M := by
  ext p q; simp only [embedAdjacent_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp]
theorem embedAdjacent_add {m N : ℕ} (i : Fin (m - 1))
    (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i (A + B) = embedAdjacent i A + embedAdjacent i B := by
  ext p q; simp only [embedAdjacent_apply, Matrix.add_apply]; split_ifs <;> simp

theorem embedAdjacent_mul {m N : ℕ} (i : Fin (m - 1))
    (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i (A * B) = embedAdjacent i A * embedAdjacent i B := by
  classical
  ext p q
  by_cases hpq : ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = q j
  · rw [embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hpq).elim), Matrix.mul_apply,
      Matrix.mul_apply]
    let f : Fin N × Fin N → Fin m → Fin N := fun x j ↦
      if (j : ℕ) = i then x.1 else if (j : ℕ) = (i : ℕ) + 1 then x.2 else p j
    let g : (Fin m → Fin N) → Fin N × Fin N := fun r ↦
      (r ⟨i, by omega⟩, r ⟨(i : ℕ) + 1, by omega⟩)
    have hf0 : ∀ x, f x ⟨i, by omega⟩ = x.1 := fun x ↦ by simp [f]
    have hf1 : ∀ x, f x ⟨(i : ℕ) + 1, by omega⟩ = x.2 := fun x ↦ by simp [f]
    have hf_other : ∀ x (j : Fin m), (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = f x j :=
      fun x j hj0 hj1 ↦ by simp [f, hj0, hj1]
    let S := Finset.univ.filter
      (fun r : Fin m → Fin N ↦ ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = r j)
    have hsum :
        (∑ r ∈ S, embedAdjacent i A p r * embedAdjacent i B r q) =
        ∑ r : Fin m → Fin N, embedAdjacent i A p r * embedAdjacent i B r q := by
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      have hpr : ¬ ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → p j = r j :=
        fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [embedAdjacent_apply, hpr]
    rw [← hsum]
    refine Eq.symm (Finset.sum_bij (fun r _ ↦ g r) ?_ ?_ ?_ ?_)
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hgr
      rw [Finset.mem_filter] at hr₁ hr₂
      funext j
      by_cases hj0 : (j : ℕ) = i
      · have hj : j = ⟨i, by omega⟩ := Fin.ext hj0
        simpa [g, hj] using congrArg Prod.fst hgr
      · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hj1
          simpa [g, hj] using congrArg Prod.snd hgr
        · exact (hr₁.2 j hj0 hj1).symm.trans (hr₂.2 j hj0 hj1)
    · intro x _
      refine ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_other x⟩, ?_⟩
      ext <;> simp [g, hf0, hf1]
    · intro r hr
      rw [Finset.mem_filter] at hr
      have hrq : ∀ j : Fin m, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → r j = q j :=
        fun j h0 h1 ↦ (hr.2 j h0 h1).symm.trans (hpq j h0 h1)
      rw [embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hr.2).elim),
        embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hrq).elim)]
  · rw [embedAdjacent_apply, ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim), Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    simp only [embedAdjacent_apply]
    split_ifs with h1 h2
    · exact (hpq (fun j hj0 hj1 ↦ (h1 j hj0 hj1).trans (h2 j hj0 hj1))).elim
    · simp
    · simp
    · simp

end EmbedAdjacentOps

section EmbedAdjacentComm

theorem embedAdjacent_comm {K : Type*} [CommSemiring K] {m N : ℕ} {i j : Fin (m - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i A * embedAdjacent j B = embedAdjacent j B * embedAdjacent i A := by
  classical
  have hdisj : ∀ (k : Fin m),
      ¬ (((k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1) ∧ ((k : ℕ) = j ∨ (k : ℕ) = (j : ℕ) + 1)) := by
    intro k hk; omega
  ext p q
  simp only [Matrix.mul_apply]
  by_cases hother : ∀ k : Fin m,
      (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 → (k : ℕ) ≠ j → (k : ℕ) ≠ (j : ℕ) + 1 → p k = q k
  · let r₀ : Fin m → Fin N := fun k ↦
      if (k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1 then q k else p k
    let s₀ : Fin m → Fin N := fun k ↦
      if (k : ℕ) = j ∨ (k : ℕ) = (j : ℕ) + 1 then q k else p k
    have hL : (∑ r : Fin m → Fin N, embedAdjacent i A p r * embedAdjacent j B r q) =
        A (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩)
          (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩) *
        B (p ⟨j, by omega⟩, p ⟨(j : ℕ) + 1, by omega⟩)
          (q ⟨j, by omega⟩, q ⟨(j : ℕ) + 1, by omega⟩) := by
      rw [Finset.sum_eq_single r₀]
      · have hpi : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 → p k = r₀ k := by
          intro k hk0 hk1; simp [r₀, hk0, hk1]
        have hrj : ∀ k : Fin m, (k : ℕ) ≠ j → (k : ℕ) ≠ (j : ℕ) + 1 → r₀ k = q k := by
          intro k hk0 hk1
          by_cases hki : (k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1
          · simp [r₀, hki]
          · simp only [r₀, hki, ↓reduceIte]
            exact hother k (fun hh ↦ hki (Or.inl hh)) (fun hh ↦ hki (Or.inr hh)) hk0 hk1
        have hr₀i0 : r₀ ⟨i, by omega⟩ = q ⟨i, by omega⟩ := by simp [r₀]
        have hr₀i1 : r₀ ⟨(i : ℕ) + 1, by omega⟩ = q ⟨(i : ℕ) + 1, by omega⟩ := by simp [r₀]
        have hr₀j0 : r₀ ⟨j, by omega⟩ = p ⟨j, by omega⟩ := by
          dsimp only [r₀]; split_ifs with hbad
          · exfalso; change (j : ℕ) = i ∨ (j : ℕ) = (i : ℕ) + 1 at hbad; omega
          · rfl
        have hr₀j1 : r₀ ⟨(j : ℕ) + 1, by omega⟩ = p ⟨(j : ℕ) + 1, by omega⟩ := by
          dsimp only [r₀]; split_ifs with hbad
          · exfalso
            change (j : ℕ) + 1 = i ∨ (j : ℕ) + 1 = (i : ℕ) + 1 at hbad
            omega
          · rfl
        rw [embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hpi).elim),
          embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hrj).elim),
          hr₀i0, hr₀i1, hr₀j0, hr₀j1]
      · intro r _ hr
        by_cases hpi : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 → p k = r k
        · by_cases hrj : ∀ k : Fin m, (k : ℕ) ≠ j → (k : ℕ) ≠ (j : ℕ) + 1 → r k = q k
          · exfalso; apply hr; funext k
            by_cases hki : (k : ℕ) = i ∨ (k : ℕ) = (i : ℕ) + 1
            · have hkj0 : (k : ℕ) ≠ j := fun hh ↦ hdisj k ⟨hki, Or.inl hh⟩
              have hkj1 : (k : ℕ) ≠ (j : ℕ) + 1 := fun hh ↦ hdisj k ⟨hki, Or.inr hh⟩
              simp [r₀, hki, hrj k hkj0 hkj1]
            · push Not at hki
              simp [r₀, hki.1, hki.2, ← hpi k hki.1 hki.2]
          · simp [embedAdjacent_apply, hrj]
        · simp [embedAdjacent_apply, hpi]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    have hR : (∑ r : Fin m → Fin N, embedAdjacent j B p r * embedAdjacent i A r q) =
        B (p ⟨j, by omega⟩, p ⟨(j : ℕ) + 1, by omega⟩)
          (q ⟨j, by omega⟩, q ⟨(j : ℕ) + 1, by omega⟩) *
        A (p ⟨i, by omega⟩, p ⟨(i : ℕ) + 1, by omega⟩)
          (q ⟨i, by omega⟩, q ⟨(i : ℕ) + 1, by omega⟩) := by
      rw [Finset.sum_eq_single s₀]
      · have hpj : ∀ k : Fin m, (k : ℕ) ≠ j → (k : ℕ) ≠ (j : ℕ) + 1 → p k = s₀ k := by
          intro k hk0 hk1; simp [s₀, hk0, hk1]
        have hsi : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 → s₀ k = q k := by
          intro k hk0 hk1
          by_cases hkj : (k : ℕ) = j ∨ (k : ℕ) = (j : ℕ) + 1
          · simp [s₀, hkj]
          · simp only [s₀, hkj, ↓reduceIte]
            exact hother k hk0 hk1 (fun hh ↦ hkj (Or.inl hh)) (fun hh ↦ hkj (Or.inr hh))
        have hs₀j0 : s₀ ⟨j, by omega⟩ = q ⟨j, by omega⟩ := by simp [s₀]
        have hs₀j1 : s₀ ⟨(j : ℕ) + 1, by omega⟩ = q ⟨(j : ℕ) + 1, by omega⟩ := by simp [s₀]
        have hs₀i0 : s₀ ⟨i, by omega⟩ = p ⟨i, by omega⟩ := by
          dsimp only [s₀]; split_ifs with hbad
          · exfalso; change (i : ℕ) = j ∨ (i : ℕ) = (j : ℕ) + 1 at hbad; omega
          · rfl
        have hs₀i1 : s₀ ⟨(i : ℕ) + 1, by omega⟩ = p ⟨(i : ℕ) + 1, by omega⟩ := by
          dsimp only [s₀]; split_ifs with hbad
          · exfalso
            change (i : ℕ) + 1 = j ∨ (i : ℕ) + 1 = (j : ℕ) + 1 at hbad
            omega
          · rfl
        rw [embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hpj).elim),
          embedAdjacent_apply, ite_eq_left_iff.mpr (fun h ↦ (h hsi).elim),
          hs₀j0, hs₀j1, hs₀i0, hs₀i1]
      · intro r _ hr
        by_cases hpj : ∀ k : Fin m, (k : ℕ) ≠ j → (k : ℕ) ≠ (j : ℕ) + 1 → p k = r k
        · by_cases hsi : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 → r k = q k
          · exfalso; apply hr; funext k
            by_cases hkj : (k : ℕ) = j ∨ (k : ℕ) = (j : ℕ) + 1
            · have hki0 : (k : ℕ) ≠ i := fun hh ↦ hdisj k ⟨Or.inl hh, hkj⟩
              have hki1 : (k : ℕ) ≠ (i : ℕ) + 1 := fun hh ↦ hdisj k ⟨Or.inr hh, hkj⟩
              simp [s₀, hkj, hsi k hki0 hki1]
            · push Not at hkj
              simp [s₀, hkj.1, hkj.2, ← hpj k hkj.1 hkj.2]
          · simp [embedAdjacent_apply, hsi]
        · simp [embedAdjacent_apply, hpj]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    rw [hL, hR, mul_comm]
  · have hzero1 :
        (∑ r : Fin m → Fin N, embedAdjacent i A p r * embedAdjacent j B r q) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [embedAdjacent_apply]
      split_ifs with h1 h2
      · exfalso; exact hother fun k hi0 hi1 hj0 hj1 ↦ (h1 k hi0 hi1).trans (h2 k hj0 hj1)
      · simp
      · simp
      · simp
    have hzero2 :
        (∑ r : Fin m → Fin N, embedAdjacent j B p r * embedAdjacent i A r q) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [embedAdjacent_apply]
      split_ifs with h1 h2
      · exfalso; exact hother fun k hi0 hi1 hj0 hj1 ↦ (h1 k hj0 hj1).trans (h2 k hi0 hi1)
      · simp
      · simp
      · simp
    rw [hzero1, hzero2]

end EmbedAdjacentComm

section ThreeStrandBridge

/-- Canonical equivalence identifying $(\mathrm{Fin}\,3 \to \mathrm{Fin}\,N)$ with
$\mathrm{Fin}\,N \times \mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
def finThreeProdEquiv (N : ℕ) : (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N where
  toFun p := (p 0, p 1, p 2)
  invFun q i := match i with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2
  left_inv p := by
    funext j; fin_cases j <;> rfl
  right_inv q := by rfl

@[simp]
theorem finThreeProdEquiv_apply {N : ℕ} (p : Fin 3 → Fin N) :
    finThreeProdEquiv N p = (p 0, p 1, p 2) := (rfl)

@[simp]
theorem finThreeProdEquiv_symm_zero {N : ℕ} (a b c : Fin N) :
    (finThreeProdEquiv N).symm (a, b, c) 0 = a := (rfl)

@[simp]
theorem finThreeProdEquiv_symm_one {N : ℕ} (a b c : Fin N) :
    (finThreeProdEquiv N).symm (a, b, c) 1 = b := (rfl)

@[simp]
theorem finThreeProdEquiv_symm_two {N : ℕ} (a b c : Fin N) :
    (finThreeProdEquiv N).symm (a, b, c) 2 = c := (rfl)

theorem reindex_embedAdjacent_three_zero [Zero K] {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix.reindex (finThreeProdEquiv N) (finThreeProdEquiv N)
        (embedAdjacent (0 : Fin 2) M) = embed12 M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, embedAdjacent_apply, embed12_apply]
  have hcond : (∀ j : Fin 3, (j : ℕ) ≠ ((0 : Fin 2) : ℕ) →
      (j : ℕ) ≠ ((0 : Fin 2) : ℕ) + 1 →
      (finThreeProdEquiv N).symm (a, b, c) j =
      (finThreeProdEquiv N).symm (d, e, f) j) ↔ c = f := by
    constructor
    · intro h; simpa using h 2 (by decide) (by decide)
    · intro h j hj0 hj1; fin_cases j <;> simp_all
  by_cases hcf : c = f
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hcond.mpr hcf)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcf).elim)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcf (hcond.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hcf h).elim)]

theorem reindex_embedAdjacent_three_one [Zero K] {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix.reindex (finThreeProdEquiv N) (finThreeProdEquiv N)
        (embedAdjacent (1 : Fin 2) M) = embed23 M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, embedAdjacent_apply, embed23_apply]
  have hcond : (∀ j : Fin 3, (j : ℕ) ≠ ((1 : Fin 2) : ℕ) →
      (j : ℕ) ≠ ((1 : Fin 2) : ℕ) + 1 →
      (finThreeProdEquiv N).symm (a, b, c) j =
      (finThreeProdEquiv N).symm (d, e, f) j) ↔ a = d := by
    constructor
    · intro h; simpa using h 0 (by decide) (by decide)
    · intro h j hj1 hj2; fin_cases j <;> simp_all
  by_cases had : a = d
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hcond.mpr had)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h had).elim)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (had (hcond.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (had h).elim)]

end ThreeStrandBridge

/-- Abstract algebra version of the Yang-Baxter operator relations (Eqs. 5-6 of Section 2.1)
for a family of operators $R_i(u)$ in an arbitrary associative algebra or ring $A$. -/
def SatisfiesAbstractBraidYBE {A : Type*} [Mul A] (m : ℕ)
    (R : Fin (m - 1) → K → A) [Add K] : Prop :=
  (∀ {i j : Fin (m - 1)} (u v : K),
    (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → R i u * R j v = R j v * R i u) ∧
  (∀ {i j : Fin (m - 1)} (u v : K),
    (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      R i u * R j (u + v) * R i v = R j v * R i (u + v) * R j u)

theorem satisfiesAbstractBraidYBE_def {A : Type*} [Mul A] [Add K] (m : ℕ)
    (R : Fin (m - 1) → K → A) :
    SatisfiesAbstractBraidYBE m R =
      ((∀ {i j : Fin (m - 1)} (u v : K),
          (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → R i u * R j v = R j v * R i u) ∧
        (∀ {i j : Fin (m - 1)} (u v : K),
          (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
            R i u * R j (u + v) * R i v = R j v * R i (u + v) * R j u)) := (rfl)

@[simp]
theorem satisfiesAbstractBraidYBE_iff {A : Type*} [Mul A] [Add K] (m : ℕ)
    (R : Fin (m - 1) → K → A) :
    SatisfiesAbstractBraidYBE m R ↔
      (∀ {i j : Fin (m - 1)} (u v : K),
        (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → R i u * R j v = R j v * R i u) ∧
      (∀ {i j : Fin (m - 1)} (u v : K),
        (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
          R i u * R j (u + v) * R i v = R j v * R i (u + v) * R j u) := by
  rw [satisfiesAbstractBraidYBE_def]

/-- Sequence of Yang-Baxter operators on $m$ tensor factors induced by a two-site matrix family
$\check{R}(u)$ (Eq. 6 of Section 2.1). -/
def SatisfiesYangBaxterOperators [Semiring K] (m N : ℕ)
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Prop :=
  SatisfiesAbstractBraidYBE m (fun i u ↦ embedAdjacent i (Rc u))

theorem satisfiesYangBaxterOperators_def [Semiring K] (m N : ℕ)
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesYangBaxterOperators m N Rc =
      SatisfiesAbstractBraidYBE m (fun i u ↦ embedAdjacent i (Rc u)) := (rfl)

@[simp]
theorem satisfiesYangBaxterOperators_iff [Semiring K] (m N : ℕ)
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesYangBaxterOperators m N Rc ↔
      SatisfiesAbstractBraidYBE m (fun i u ↦ embedAdjacent i (Rc u)) := by
  rw [satisfiesYangBaxterOperators_def]

private theorem reindex_same_mul {α β : Type*} [Fintype α] [Fintype β]
    [Semiring K] (e : α ≃ β) (A B : Matrix α α K) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

theorem satisfiesYangBaxterOperators_three_iff [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    SatisfiesYangBaxterOperators 3 N Rc ↔ SatisfiesBraidYBE Rc := by
  rw [satisfiesYangBaxterOperators_iff, satisfiesAbstractBraidYBE_iff, satisfiesBraidYBE_iff]
  let e := finThreeProdEquiv N
  have h0 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      Matrix.reindex e e (embedAdjacent (0 : Fin 2) M) = embed12 M :=
    fun M ↦ reindex_embedAdjacent_three_zero M
  have h1 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      Matrix.reindex e e (embedAdjacent (1 : Fin 2) M) = embed23 M :=
    fun M ↦ reindex_embedAdjacent_three_one M
  have h0' : ∀ h (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K),
      Matrix.reindex e e (embedAdjacent (⟨0, h⟩ : Fin 2) M) = embed12 M :=
    fun _ M ↦ reindex_embedAdjacent_three_zero M
  have h1' : ∀ h (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K),
      Matrix.reindex e e (embedAdjacent (⟨1, h⟩ : Fin 2) M) = embed23 M :=
    fun _ M ↦ reindex_embedAdjacent_three_one M
  constructor
  · rintro ⟨_, hadj⟩ u v
    have h01 := hadj (i := 0) (j := 1) u v (Or.inl rfl)
    have hcongr := congrArg (Matrix.reindex e e) h01
    simpa only [reindex_same_mul, h0, h1] using hcongr
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j _ _ hij
      fin_cases i <;> fin_cases j <;> simp at hij
    · intro i j u v hij
      fin_cases i <;> fin_cases j
      · simp at hij
      · have huv := h u v
        apply (Matrix.reindex e e).injective
        simpa only [reindex_same_mul, h0', h1'] using huv
      · have huv := (h v u).symm
        rw [add_comm v u] at huv
        apply (Matrix.reindex e e).injective
        simpa only [reindex_same_mul, h0', h1'] using huv
      · simp at hij

end MultiStrand

/-! ### 4. Lagrange spectral projectors and Li's ansatz -/

section SpectralProjectors

variable {K A : Type*} [Field K]

/-- Lagrange spectral projector
$P_i = \prod_{j \ne i} \frac{B - \lambda_j}{\lambda_i - \lambda_j} =
(\mathrm{Lagrange.basis}\,\mathrm{univ}\,\lambda\,i)(B)$
associated to an element $B \in A$ and an $n$-tuple of eigenvalues
$\lambda : \mathrm{Fin}\,n \to K$. Returns $1$ when $n = 0$ (empty product). -/
noncomputable def lagrangeProjector [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (B : A) (i : Fin n) : A :=
  Polynomial.aeval B (Lagrange.basis Finset.univ lam i)

theorem lagrangeProjector_def [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (B : A) (i : Fin n) :
    lagrangeProjector lam B i = Polynomial.aeval B (Lagrange.basis Finset.univ lam i) := (rfl)

theorem lagrangeProjector_factor_comm [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (B : A) (i : Fin n) :
    Set.Pairwise (Finset.univ.erase i)
      (Function.onFun Commute fun j ↦ (lam i - lam j)⁻¹ • (B - lam j • (1 : A))) := by
  intro a _ b _ _
  change Commute ((lam i - lam a)⁻¹ • (B - lam a • (1 : A)))
    ((lam i - lam b)⁻¹ • (B - lam b • (1 : A)))
  have hcomm : Commute (B - lam a • (1 : A)) (B - lam b • (1 : A)) := by
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  exact (hcomm.smul_left _).smul_right _

private theorem aeval_basisDivisor_prod_eq_noncommProd [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (B : A) (i : Fin n) (s : Finset (Fin n))
    (hs : s ⊆ Finset.univ.erase i) :
    Polynomial.aeval B (∏ j ∈ s, Lagrange.basisDivisor (lam i) (lam j)) =
      s.noncommProd (fun j ↦ (lam i - lam j)⁻¹ • (B - lam j • (1 : A)))
        ((lagrangeProjector_factor_comm lam B i).mono (Finset.coe_subset.mpr hs)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a s ha ih =>
    have has : s ⊆ Finset.univ.erase i := (Finset.subset_insert a s).trans hs
    rw [Finset.prod_insert ha, map_mul, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih has]
    congr 1
    rw [Lagrange.basisDivisor, Polynomial.aeval_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem lagrangeProjector_eq_prod [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (B : A) (i : Fin n) :
    lagrangeProjector lam B i =
      (Finset.univ.erase i).noncommProd
        (fun j ↦ (lam i - lam j)⁻¹ • (B - lam j • (1 : A)))
        (lagrangeProjector_factor_comm lam B i) := by
  rw [lagrangeProjector_def, Lagrange.basis]
  exact aeval_basisDivisor_prod_eq_noncommProd lam B i (Finset.univ.erase i) Finset.Subset.rfl

theorem lagrangeProjector_two_zero [Ring A] [Algebra K A]
    (lam : Fin 2 → K) (B : A) :
    lagrangeProjector lam B 0 = (lam 0 - lam 1)⁻¹ • (B - lam 1 • (1 : A)) := by
  rw [lagrangeProjector_def, Lagrange.basis]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.aeval_mul,
    Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem lagrangeProjector_two_one [Ring A] [Algebra K A]
    (lam : Fin 2 → K) (B : A) :
    lagrangeProjector lam B 1 = (lam 1 - lam 0)⁻¹ • (B - lam 0 • (1 : A)) := by
  rw [lagrangeProjector_def, Lagrange.basis]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.aeval_mul,
    Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Li's spectral parameter ansatz $\Lambda_i(u)$ (Eq. 40 of Section 4.1):
$\Lambda_i(u) = \lambda_n \prod_{j=1}^{i-1} (\frac{\lambda_j}{\lambda_{j+1}} f_j(u) + 1)
\prod_{k=i}^{n-1} (f_k(u) + \frac{\lambda_k}{\lambda_{k+1}})$. -/
def liLambda {n : ℕ} (lam : Fin (n + 1) → K) (f : Fin n → K → K) (i : Fin (n + 1)) (u : K) : K :=
  (∏ j : Fin n, if (j : ℕ) < i then
      (lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) * f j u + 1
    else
      f j u + lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) *
    lam (Fin.last n)

theorem liLambda_def {n : ℕ} (lam : Fin (n + 1) → K) (f : Fin n → K → K)
    (i : Fin (n + 1)) (u : K) :
    liLambda lam f i u =
      (∏ j : Fin n, if (j : ℕ) < i then
          (lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) * f j u + 1
        else
          f j u + lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) *
        lam (Fin.last n) := (rfl)

/-- Yang-Baxterized operator constructed from spectral projectors:
$\check{R}(u) = \sum_{i} \Lambda_i(u) P_i$. -/
noncomputable def baxterizedOfProj [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (Lambda : Fin n → K → K) (B : A) (u : K) : A :=
  ∑ i : Fin n, Lambda i u • lagrangeProjector lam B i

theorem baxterizedOfProj_def [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin n → K) (Lambda : Fin n → K → K) (B : A) (u : K) :
    baxterizedOfProj lam Lambda B u = ∑ i : Fin n, Lambda i u • lagrangeProjector lam B i := (rfl)

end SpectralProjectors

end Papers.arxiv_2305_03011
