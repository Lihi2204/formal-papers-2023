module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v2), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Rahman Polynomials: Markov Chain and Multinomial Definitions

Core Markov chain, simplex lattice, binomial/multinomial distribution, and transition kernel
definitions and API lemmas for Ryu Sasaki, *Rahman polynomials*, `arXiv:2310.17853v2`, formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17853.IsPosProbDist`, `IsConservationOfProb`, `IsPositiveMarkovMatrix`,
  `markovStep`, `markovChain`, `IsReversible`, `symmetrizedMatrix`, `IsLeftEigenvector`,
  `IsRightEigenvector`: discrete-time reversible Markov chain predicates and operators on finite
  state spaces, built on canonical `ProbabilityTheory.IsProbDist` and `Matrix.colStochastic`.
- `Papers.arxiv_2310_17853.simplexLattice`, `extendSimplex`, `simplexChoose`, `binomWeight`,
  `multinomWeight`, `multinomOddsWeight`: the simplex lattice
  $\mathcal{X} = \{\bm{x} \in \mathbb{N}_0^n \mid |\bm{x}| \le N\}$, binomial and multinomial
  distributions, and canonical bridge to `TauCeti.Probability.multinomialWeightReal`.
- `Papers.arxiv_2310_17853.IsValidRahmanParams`, `rahmanKernel1`, `rahmanKernel2`, `revDenom1`,
  `revEta1`, `revDenom2`, `revEta2`, `simplexMultinomDist`: the two convolution Markov transition
  matrices $K_n^{(1)}, K_n^{(2)}$ and their reversible multinomial distributions.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v2`):

- `\label{conspr}`, `\label{Tdef}` (`main.tex:171-224`):
  `IsConservationOfProb`, `IsPositiveMarkovMatrix`, `markovStep`, `markovChain`, `IsReversible`,
  `symmetrizedMatrix`.
- `\label{leigeq}`, `\label{Kneig1}` (`main.tex:272-288`):
  `IsLeftEigenvector`, `IsRightEigenvector`.
- `\label{Kn1def}`, `\label{Wndef}` (`main.tex:321-356`):
  `simplexLattice`, `card_simplexLattice`, `IsValidRahmanParams`, `binomWeight`, `simplexChoose`,
  `multinomWeight`, `multinomWeight_eq_tauCeti`, `rahmanKernel1`, `rahmanKernel2`.
- `\label{etadef1}`, `\label{etadef2}` (`main.tex:383-445`):
  `revDenom1`, `revEta1`, `multinomOddsWeight`, `revDenom2`, `revEta2`, `simplexMultinomDist`.

## Formalization notes

See `Papers/arxiv_2310_17853/README.md#formalization-notes` regarding single-step versus
two-step positivity of $K_n^{(2)}$ in `\label{Kn2def}` for $n \ge 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17853

open Finset Matrix

/-! ### Section 2.1: General Discrete-Time Reversible Markov Chains -/

section GeneralMarkov

variable {ι : Type*} [Fintype ι]

/-- A strictly positive probability distribution on a finite state space `ι`. -/
def IsPosProbDist (π : ι → ℝ) : Prop :=
  (∀ x, 0 < π x) ∧ ∑ x, π x = 1

@[simp, grind =]
theorem isPosProbDist_iff (π : ι → ℝ) :
    IsPosProbDist π ↔ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 :=
  Iff.rfl

/-- Every strictly positive probability distribution is a probability distribution. -/
theorem IsPosProbDist.isProbDist {π : ι → ℝ} (hπ : IsPosProbDist π) :
    ProbabilityTheory.IsProbDist π :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ le_of_lt (hπ.1 x), hπ.2⟩

/-- Conservation of probability for column-acting transition matrices: each column sums to `1`. -/
def IsConservationOfProb (K : Matrix ι ι ℝ) : Prop :=
  ∀ y, ∑ x, K x y = 1

@[simp, grind =]
theorem isConservationOfProb_iff (K : Matrix ι ι ℝ) :
    IsConservationOfProb K ↔ ∀ y, ∑ x, K x y = 1 :=
  Iff.rfl

/-- A strictly positive column-stochastic transition matrix on `ι`. -/
def IsPositiveMarkovMatrix (K : Matrix ι ι ℝ) : Prop :=
  (∀ x y, 0 < K x y) ∧ IsConservationOfProb K

@[simp, grind =]
theorem isPositiveMarkovMatrix_iff (K : Matrix ι ι ℝ) :
    IsPositiveMarkovMatrix K ↔ (∀ x y, 0 < K x y) ∧ IsConservationOfProb K :=
  Iff.rfl

/-- Every strictly positive Markov matrix is column-stochastic. -/
theorem IsPositiveMarkovMatrix.mem_colStochastic [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : IsPositiveMarkovMatrix K) : K ∈ Matrix.colStochastic ℝ ι :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨fun x y ↦ le_of_lt (hK.1 x y), hK.2⟩

/-- One-step probability evolution $p \mapsto K p$ under a column-acting transition matrix `K`. -/
def markovStep (K : Matrix ι ι ℝ) (p : ι → ℝ) : ι → ℝ :=
  K *ᵥ p

/-- Unapplied definitional unfolding of `markovStep`. -/
theorem markovStep_def (K : Matrix ι ι ℝ) (p : ι → ℝ) :
    markovStep K p = K *ᵥ p :=
  (rfl)

@[simp, grind =]
theorem markovStep_apply (K : Matrix ι ι ℝ) (p : ι → ℝ) (x : ι) :
    markovStep K p x = ∑ y, K x y * p y :=
  (rfl)

/-- The $\ell$-step distribution $\mathcal{P}(\cdot; \ell) = K^\ell p_0$ of a discrete-time Markov
chain starting from $p_0$. -/
def markovChain (K : Matrix ι ι ℝ) (p₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => p₀
  | ℓ + 1 => markovStep K (markovChain K p₀ ℓ)

@[simp, grind =]
theorem markovChain_zero (K : Matrix ι ι ℝ) (p₀ : ι → ℝ) :
    markovChain K p₀ 0 = p₀ :=
  (rfl)

@[simp, grind =]
theorem markovChain_succ (K : Matrix ι ι ℝ) (p₀ : ι → ℝ) (ℓ : ℕ) :
    markovChain K p₀ (ℓ + 1) = markovStep K (markovChain K p₀ ℓ) :=
  (rfl)

/-- Matrix-power representation of `markovChain`: $\mathcal{P}(\cdot; \ell) = K^\ell p_0$. -/
theorem markovChain_eq_pow_mulVec [DecidableEq ι] (K : Matrix ι ι ℝ) (p₀ : ι → ℝ) (ℓ : ℕ) :
    markovChain K p₀ ℓ = (K ^ ℓ) *ᵥ p₀ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => simp [markovStep, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Left eigenvector relation $\sum_x K(x, y) v(x) = \kappa v(y)$ for all $y$. -/
def IsLeftEigenvector (K : Matrix ι ι ℝ) (v : ι → ℝ) (κ : ℝ) : Prop :=
  ∀ y, ∑ x, K x y * v x = κ * v y

@[simp, grind =]
theorem isLeftEigenvector_iff (K : Matrix ι ι ℝ) (v : ι → ℝ) (κ : ℝ) :
    IsLeftEigenvector K v κ ↔ ∀ y, ∑ x, K x y * v x = κ * v y :=
  Iff.rfl

/-- Equivalence between `IsLeftEigenvector` and matrix-vector multiplication by `Kᵀ`. -/
theorem isLeftEigenvector_iff_transpose_mulVec (K : Matrix ι ι ℝ) (v : ι → ℝ) (κ : ℝ) :
    IsLeftEigenvector K v κ ↔ Kᵀ *ᵥ v = κ • v := by
  simp [IsLeftEigenvector, funext_iff, Matrix.mulVec, dotProduct]

/-- Right eigenvector relation $\sum_y K(x, y) w(y) = \kappa w(x)$ for all $x$. -/
def IsRightEigenvector (K : Matrix ι ι ℝ) (w : ι → ℝ) (κ : ℝ) : Prop :=
  ∀ x, ∑ y, K x y * w y = κ * w x

@[simp, grind =]
theorem isRightEigenvector_iff (K : Matrix ι ι ℝ) (w : ι → ℝ) (κ : ℝ) :
    IsRightEigenvector K w κ ↔ ∀ x, ∑ y, K x y * w y = κ * w x :=
  Iff.rfl

/-- Equivalence between `IsRightEigenvector` and matrix-vector multiplication by `K`. -/
theorem isRightEigenvector_iff_mulVec (K : Matrix ι ι ℝ) (w : ι → ℝ) (κ : ℝ) :
    IsRightEigenvector K w κ ↔ K *ᵥ w = κ • w := by
  simp [IsRightEigenvector, funext_iff, Matrix.mulVec, dotProduct]

end GeneralMarkov

section ReversibleMatrix

variable {ι : Type*}

/-- Detailed balance (reversibility) of `K` with respect to weight `π`:
$K(x, y) \pi(y) = K(y, x) \pi(x)$ for all $x, y$. -/
def IsReversible (K : Matrix ι ι ℝ) (π : ι → ℝ) : Prop :=
  ∀ x y, K x y * π y = K y x * π x

@[simp, grind =]
theorem isReversible_iff (K : Matrix ι ι ℝ) (π : ι → ℝ) :
    IsReversible K π ↔ ∀ x y, K x y * π y = K y x * π x :=
  Iff.rfl

/-- Symmetrized transition matrix
$\mathcal{T}(x, y) = \pi(x)^{-1/2} K(x, y) \pi(y)^{1/2}$. -/
def symmetrizedMatrix (K : Matrix ι ι ℝ) (π : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦ (Real.sqrt (π x))⁻¹ * K x y * Real.sqrt (π y)

/-- Unapplied definitional unfolding of `symmetrizedMatrix`. -/
theorem symmetrizedMatrix_def (K : Matrix ι ι ℝ) (π : ι → ℝ) :
    symmetrizedMatrix K π =
      Matrix.of fun x y ↦ (Real.sqrt (π x))⁻¹ * K x y * Real.sqrt (π y) :=
  (rfl)

@[simp, grind =]
theorem symmetrizedMatrix_apply (K : Matrix ι ι ℝ) (π : ι → ℝ) (x y : ι) :
    symmetrizedMatrix K π x y = (Real.sqrt (π x))⁻¹ * K x y * Real.sqrt (π y) :=
  (rfl)

end ReversibleMatrix

/-! ### Section 2.2: Simplex Lattice, Binomial and Multinomial Distributions, and Kernels -/

/-- Extension of an $n$-tuple $x \in \mathbb{N}_0^n$ with $\sum_i x_i \le N$ to an $(n+1)$-tuple
$(N - \sum_i x_i, x_1, \dots, x_n)$ summing to $N$. -/
def extendSimplex {n : ℕ} (N : ℕ) (x : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (N - ∑ i, x i) x

/-- Unapplied definitional unfolding of `extendSimplex`. -/
theorem extendSimplex_def {n : ℕ} (N : ℕ) (x : Fin n → ℕ) :
    extendSimplex N x = Fin.cons (N - ∑ i, x i) x :=
  (rfl)

@[simp, grind =]
theorem extendSimplex_zero {n : ℕ} (N : ℕ) (x : Fin n → ℕ) :
    extendSimplex N x 0 = N - ∑ i, x i :=
  (rfl)

@[simp, grind =]
theorem extendSimplex_succ {n : ℕ} (N : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    extendSimplex N x i.succ = x i :=
  (rfl)

@[simp]
theorem tail_extendSimplex {n : ℕ} (N : ℕ) (x : Fin n → ℕ) :
    Fin.tail (extendSimplex N x) = x := by
  ext i
  simp [Fin.tail]

/-- Sum of coordinates of `extendSimplex N x` when $\sum_i x_i \le N$. -/
theorem sum_extendSimplex {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N) :
    ∑ k : Fin (n + 1), extendSimplex N x k = N := by
  rw [Fin.sum_univ_succ, extendSimplex_zero]
  simp only [extendSimplex_succ]
  omega

/-- Membership of `extendSimplex N x` in `Finset.piAntidiag Finset.univ N`. -/
theorem extendSimplex_mem_piAntidiag {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N) :
    extendSimplex N x ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N := by
  rw [Finset.mem_piAntidiag]
  exact ⟨sum_extendSimplex hx, fun _ _ ↦ Finset.mem_univ _⟩

/-- The finite $n$-dimensional simplex lattice
$\mathcal{X} = \{x \in \mathbb{N}_0^n \mid \sum_{i=1}^n x_i \le N\}$. -/
def simplexLattice (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N).image Fin.tail

@[simp, grind =]
theorem mem_simplexLattice {n N : ℕ} {x : Fin n → ℕ} :
    x ∈ simplexLattice n N ↔ ∑ i, x i ≤ N := by
  simp only [simplexLattice, Finset.mem_image, Finset.mem_piAntidiag]
  constructor
  · rintro ⟨f, ⟨hf, _⟩, rfl⟩
    rw [Fin.sum_univ_succ] at hf
    simp only [Fin.tail]
    omega
  · intro hx
    exact ⟨extendSimplex N x, ⟨sum_extendSimplex hx, fun _ _ ↦ Finset.mem_univ _⟩,
      tail_extendSimplex N x⟩

/-- The zero lattice point always belongs to `simplexLattice n N`. -/
theorem zero_mem_simplexLattice (n N : ℕ) : (0 : Fin n → ℕ) ∈ simplexLattice n N := by
  simp

/-- The simplex lattice is always nonempty, inhabited by the origin. -/
scoped instance instNonemptySimplexLattice (n N : ℕ) : Nonempty (simplexLattice n N) :=
  ⟨⟨0, zero_mem_simplexLattice n N⟩⟩

/-- Bijection between `simplexLattice n N` and `Finset.piAntidiag Finset.univ N`. -/
def simplexLatticeEquivPiAntidiag (n N : ℕ) :
    simplexLattice n N ≃ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N where
  toFun x := ⟨extendSimplex N x.1, extendSimplex_mem_piAntidiag (mem_simplexLattice.mp x.2)⟩
  invFun f := ⟨Fin.tail f.1, by
    rw [mem_simplexLattice]
    have hf := (Finset.mem_piAntidiag.mp f.2).1
    rw [Fin.sum_univ_succ] at hf
    simp only [Fin.tail]
    omega⟩
  left_inv x := by
    ext i
    simp [Fin.tail]
  right_inv f := by
    ext k
    have hf := (Finset.mem_piAntidiag.mp f.2).1
    rw [Fin.sum_univ_succ] at hf
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [extendSimplex_zero, Fin.tail]
      omega
    · simp [Fin.tail]

@[simp]
theorem simplexLatticeEquivPiAntidiag_apply (n N : ℕ) (x : simplexLattice n N) :
    (simplexLatticeEquivPiAntidiag n N x).1 = extendSimplex N x.1 :=
  (rfl)

@[simp]
theorem simplexLatticeEquivPiAntidiag_symm_apply (n N : ℕ)
    (f : Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N) :
    ((simplexLatticeEquivPiAntidiag n N).symm f).1 = Fin.tail f.1 :=
  (rfl)

/-- Cardinality of the simplex lattice: $\#(\mathcal{X}) = \binom{N + n}{n}$. -/
theorem card_simplexLattice (n N : ℕ) :
    (simplexLattice n N).card = (N + n).choose n := by
  induction n generalizing N with
  | zero =>
    have hsub : simplexLattice 0 N = {0} := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hsub, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | succ m ih =>
    let consNat (k : ℕ) (g : Fin m → ℕ) : Fin (m + 1) → ℕ := Fin.cons k g
    have hinj : ∀ k, Function.Injective (consNat k) := by
      intro k f₁ f₂ h
      ext i
      exact congr_fun h i.succ
    have hsplit : simplexLattice (m + 1) N =
        (Finset.range (N + 1)).biUnion fun k ↦ (simplexLattice m (N - k)).image (consNat k) := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_simplexLattice]
      constructor
      · intro hf
        rw [Fin.sum_univ_succ] at hf
        refine ⟨f 0, by omega, Fin.tail f, ?_, ?_⟩
        · have htail : (∑ i : Fin m, Fin.tail f i) = ∑ i : Fin m, f i.succ := rfl
          omega
        · ext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
      · rintro ⟨k, hk, g, hg, rfl⟩
        rw [Fin.sum_univ_succ]
        change k + ∑ i : Fin m, g i ≤ N
        omega
    rw [hsplit, Finset.card_biUnion]
    · have hcard : ∀ k ∈ Finset.range (N + 1),
          ((simplexLattice m (N - k)).image (consNat k)).card =
            (simplexLattice m (N - k)).card := fun k _ ↦
        Finset.card_image_of_injective _ (hinj k)
      rw [Finset.sum_congr rfl hcard]
      have hsum_eq : (∑ k ∈ Finset.range (N + 1), (simplexLattice m (N - k)).card) =
          ∑ j ∈ Finset.range (N + 1), (j + m).choose m := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hNj : N + 1 - 1 - j = N - j := rfl
        have hsub : N - (N - j) = j := by omega
        rw [hNj, hsub, ih j]
      rw [hsum_eq, Nat.sum_range_add_choose N m]
      ac_rfl
    · intro k₁ _ k₂ _ hne
      change Disjoint ((simplexLattice m (N - k₁)).image (consNat k₁))
        ((simplexLattice m (N - k₂)).image (consNat k₂))
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      rw [Finset.mem_image] at hf₁ hf₂
      obtain ⟨g₁, _, rfl⟩ := hf₁
      obtain ⟨g₂, _, h2⟩ := hf₂
      exact hne (congr_fun h2 0).symm

/-- Standing parameter constraints for the Rahman Markov chains:
$0 < \alpha_i < 1$, $0 < \beta_i < 1$, and $\sum_{i=1}^n \beta_i < 1$ (with $n \ge 1$ giving
$0 < \sum_{i=1}^n \beta_i$). -/
def IsValidRahmanParams {n : ℕ} (α β : Fin n → ℝ) : Prop :=
  (∀ i, 0 < α i ∧ α i < 1) ∧ (∀ i, 0 < β i ∧ β i < 1) ∧ ∑ i, β i < 1

@[simp, grind =]
theorem isValidRahmanParams_iff {n : ℕ} (α β : Fin n → ℝ) :
    IsValidRahmanParams α β ↔
      (∀ i, 0 < α i ∧ α i < 1) ∧ (∀ i, 0 < β i ∧ β i < 1) ∧ ∑ i, β i < 1 :=
  Iff.rfl

/-- For $n \ge 1$, valid Rahman parameters satisfy $0 < \sum_i \beta_i$. -/
theorem IsValidRahmanParams.sum_beta_pos {n : ℕ} [NeZero n] {α β : Fin n → ℝ}
    (h : IsValidRahmanParams α β) : 0 < ∑ i, β i :=
  Finset.sum_pos (fun i _ ↦ (h.2.1 i).1) Finset.univ_nonempty

/-- Binomial distribution mass $W_1(x; y, \alpha) = \binom{y}{x} \alpha^x (1 - \alpha)^{y - x}$
(automatically $0$ for $x > y$). -/
def binomWeight (x y : ℕ) (α : ℝ) : ℝ :=
  (y.choose x : ℝ) * α ^ x * (1 - α) ^ (y - x)

/-- Definitional unfolding of `binomWeight`. -/
theorem binomWeight_def (x y : ℕ) (α : ℝ) :
    binomWeight x y α = (y.choose x : ℝ) * α ^ x * (1 - α) ^ (y - x) :=
  (rfl)

@[simp]
theorem binomWeight_of_gt {x y : ℕ} (h : y < x) (α : ℝ) :
    binomWeight x y α = 0 := by
  simp [binomWeight, Nat.choose_eq_zero_of_lt h]

/-- Multinomial coefficient $\binom{N}{\bm{x}} = \frac{N!}{x_1! \cdots x_n! (N - |\bm{x}|)!}$ for
$|\bm{x}| \le N$, and $0$ otherwise. -/
def simplexChoose {n : ℕ} (N : ℕ) (x : Fin n → ℕ) : ℕ :=
  if ∑ i, x i ≤ N then Nat.multinomial Finset.univ (extendSimplex N x) else 0

/-- Definitional unfolding of `simplexChoose`. -/
theorem simplexChoose_def {n : ℕ} (N : ℕ) (x : Fin n → ℕ) :
    simplexChoose N x =
      if ∑ i, x i ≤ N then Nat.multinomial Finset.univ (extendSimplex N x) else 0 :=
  (rfl)

@[simp]
theorem simplexChoose_of_le {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N) :
    simplexChoose N x = Nat.multinomial Finset.univ (extendSimplex N x) := by
  simp [simplexChoose, hx]

@[simp]
theorem simplexChoose_of_gt {n N : ℕ} {x : Fin n → ℕ} (hx : N < ∑ i, x i) :
    simplexChoose N x = 0 := by
  have hnot : ¬ ∑ i, x i ≤ N := by omega
  simp [simplexChoose, hnot]

/-- Factorial identity $\binom{N}{\bm{x}} x_0! x_1! \cdots x_n! = N!$ for
$\bm{x} \in \mathcal{X}$. -/
theorem simplexChoose_mul_factorial {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N) :
    simplexChoose N x * ((N - ∑ i, x i).factorial * ∏ i, (x i).factorial) = N.factorial := by
  rw [simplexChoose_of_le hx, mul_comm]
  have hprod : ((N - ∑ i, x i).factorial * ∏ i, (x i).factorial) =
      ∏ k : Fin (n + 1), (extendSimplex N x k).factorial := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [hprod, Nat.multinomial_spec Finset.univ (extendSimplex N x), sum_extendSimplex hx]

/-- Every multinomial coefficient on `simplexLattice n N` is strictly positive. -/
theorem simplexChoose_pos {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N) :
    0 < simplexChoose N x := by
  rw [simplexChoose_of_le hx]
  exact Nat.multinomial_pos _ _

/-- Multinomial distribution mass
$W_n(\bm{x}; N, \bm{\beta}) = \binom{N}{\bm{x}} (1 - |\bm{\beta}|)^{N - |\bm{x}|}
\prod_{i=1}^n \beta_i^{x_i}$ (automatically $0$ when $|\bm{x}| > N$). -/
def multinomWeight {n : ℕ} (x : Fin n → ℕ) (N : ℕ) (β : Fin n → ℝ) : ℝ :=
  (simplexChoose N x : ℝ) * (1 - ∑ i, β i) ^ (N - ∑ i, x i) * ∏ i, β i ^ x i

/-- Definitional unfolding of `multinomWeight`. -/
theorem multinomWeight_def {n : ℕ} (x : Fin n → ℕ) (N : ℕ) (β : Fin n → ℝ) :
    multinomWeight x N β =
      (simplexChoose N x : ℝ) * (1 - ∑ i, β i) ^ (N - ∑ i, x i) * ∏ i, β i ^ x i :=
  (rfl)

@[simp]
theorem multinomWeight_of_gt {n N : ℕ} {x : Fin n → ℕ} (hx : N < ∑ i, x i) (β : Fin n → ℝ) :
    multinomWeight x N β = 0 := by
  simp [multinomWeight, simplexChoose_of_gt hx]

/-- Canonical bridge from `multinomWeight` on `simplexLattice n N` to
`TauCeti.Probability.multinomialWeightReal` on `Fin (n + 1)`. -/
theorem multinomWeight_eq_tauCeti {n N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N)
    {β : Fin n → ℝ} (hβ₀ : ∀ i, 0 ≤ β i) (hβ₁ : ∑ i, β i ≤ 1) :
    multinomWeight x N β =
      TauCeti.Probability.multinomialWeightReal
        (@Fin.cons n (fun _ ↦ NNReal) ⟨1 - ∑ i, β i, sub_nonneg.mpr hβ₁⟩
          fun i ↦ ⟨β i, hβ₀ i⟩)
        (extendSimplex N x) := by
  rw [TauCeti.Probability.multinomialWeightReal_def, multinomWeight, simplexChoose_of_le hx,
    Fin.prod_univ_succ]
  simp only [extendSimplex_zero, extendSimplex_succ]
  rw [← mul_assoc]
  rfl

/-- Odds-form multinomial distribution
$\bar{W}_n(\bm{x}; N, \bm{q}) = \binom{N}{\bm{x}} (\prod_{i=1}^n q_i^{x_i}) (1 + |\bm{q}|)^{-N}$. -/
def multinomOddsWeight {n : ℕ} (x : Fin n → ℕ) (N : ℕ) (q : Fin n → ℝ) : ℝ :=
  (simplexChoose N x : ℝ) * (∏ i, q i ^ x i) / (1 + ∑ i, q i) ^ N

/-- Definitional unfolding of `multinomOddsWeight`. -/
theorem multinomOddsWeight_def {n : ℕ} (x : Fin n → ℕ) (N : ℕ) (q : Fin n → ℝ) :
    multinomOddsWeight x N q =
      (simplexChoose N x : ℝ) * (∏ i, q i ^ x i) / (1 + ∑ i, q i) ^ N :=
  (rfl)

/-- Type (1) Rahman Markov transition matrix $K_n^{(1)}(\bm{x}, \bm{y}; N, \bm{\alpha}, \bm{\beta})$
on $\mathcal{X}$. -/
def rahmanKernel1 {n : ℕ} (N : ℕ) (α β : Fin n → ℝ) :
    Matrix (simplexLattice n N) (simplexLattice n N) ℝ :=
  Matrix.of fun x y ↦
    ∑ z ∈ simplexLattice n N,
      if ∀ i, z i ≤ x.1 i then
        multinomWeight (x.1 - z) (N - ∑ i, z i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
      else 0

/-- Unapplied definitional unfolding of `rahmanKernel1`. -/
theorem rahmanKernel1_def {n : ℕ} (N : ℕ) (α β : Fin n → ℝ) :
    rahmanKernel1 N α β =
      Matrix.of fun x y ↦
        ∑ z ∈ simplexLattice n N,
          if ∀ i, z i ≤ x.1 i then
            multinomWeight (x.1 - z) (N - ∑ i, z i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
          else 0 :=
  (rfl)

@[simp, grind =]
theorem rahmanKernel1_apply {n : ℕ} (N : ℕ) (α β : Fin n → ℝ)
    (x y : simplexLattice n N) :
    rahmanKernel1 N α β x y =
      ∑ z ∈ simplexLattice n N,
        if ∀ i, z i ≤ x.1 i then
          multinomWeight (x.1 - z) (N - ∑ i, z i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
        else 0 :=
  (rfl)

/-- Type (2) Rahman Markov transition matrix $K_n^{(2)}(\bm{x}, \bm{y}; N, \bm{\alpha}, \bm{\beta})$
on $\mathcal{X}$. -/
def rahmanKernel2 {n : ℕ} (N : ℕ) (α β : Fin n → ℝ) :
    Matrix (simplexLattice n N) (simplexLattice n N) ℝ :=
  Matrix.of fun x y ↦
    ∑ z ∈ simplexLattice n N,
      if ∀ i, z i ≤ x.1 i then
        multinomWeight (x.1 - z) (N - ∑ i, y.1 i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
      else 0

/-- Unapplied definitional unfolding of `rahmanKernel2`. -/
theorem rahmanKernel2_def {n : ℕ} (N : ℕ) (α β : Fin n → ℝ) :
    rahmanKernel2 N α β =
      Matrix.of fun x y ↦
        ∑ z ∈ simplexLattice n N,
          if ∀ i, z i ≤ x.1 i then
            multinomWeight (x.1 - z) (N - ∑ i, y.1 i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
          else 0 :=
  (rfl)

@[simp, grind =]
theorem rahmanKernel2_apply {n : ℕ} (N : ℕ) (α β : Fin n → ℝ)
    (x y : simplexLattice n N) :
    rahmanKernel2 N α β x y =
      ∑ z ∈ simplexLattice n N,
        if ∀ i, z i ≤ x.1 i then
          multinomWeight (x.1 - z) (N - ∑ i, y.1 i) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
        else 0 :=
  (rfl)

/-- Normalization denominator $D_n = 1 + \sum_{k=1}^n \frac{\alpha_k \beta_k}{1 - \alpha_k}$ for
the Type (1) reversible distribution. -/
def revDenom1 {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  1 + ∑ k, α k * β k / (1 - α k)

/-- Definitional unfolding of `revDenom1`. -/
theorem revDenom1_def {n : ℕ} (α β : Fin n → ℝ) :
    revDenom1 α β = 1 + ∑ k, α k * β k / (1 - α k) :=
  (rfl)

/-- Type (1) reversible multinomial parameter
$\eta_i = \frac{\beta_i}{1 - \alpha_i} D_n^{-1}$. -/
def revEta1 {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) : ℝ :=
  β i / (1 - α i) * (revDenom1 α β)⁻¹

/-- Unapplied definitional unfolding of `revEta1`. -/
theorem revEta1_def {n : ℕ} (α β : Fin n → ℝ) :
    revEta1 α β = fun i ↦ β i / (1 - α i) * (revDenom1 α β)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem revEta1_apply {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    revEta1 α β i = β i / (1 - α i) * (revDenom1 α β)⁻¹ :=
  (rfl)

/-- Normalization denominator $D_n = 1 + \sum_{k=1}^n \frac{\beta_k}{1 - \alpha_k}$ for the
Type (2) reversible distribution. -/
def revDenom2 {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  1 + ∑ k, β k / (1 - α k)

/-- Definitional unfolding of `revDenom2`. -/
theorem revDenom2_def {n : ℕ} (α β : Fin n → ℝ) :
    revDenom2 α β = 1 + ∑ k, β k / (1 - α k) :=
  (rfl)

/-- Type (2) reversible multinomial parameter
$\eta_i = \frac{\beta_i}{1 - \alpha_i} D_n^{-1}$. -/
def revEta2 {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) : ℝ :=
  β i / (1 - α i) * (revDenom2 α β)⁻¹

/-- Unapplied definitional unfolding of `revEta2`. -/
theorem revEta2_def {n : ℕ} (α β : Fin n → ℝ) :
    revEta2 α β = fun i ↦ β i / (1 - α i) * (revDenom2 α β)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem revEta2_apply {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    revEta2 α β i = β i / (1 - α i) * (revDenom2 α β)⁻¹ :=
  (rfl)

/-- The reversible multinomial weight on `simplexLattice n N` viewed as a state-space vector. -/
def simplexMultinomDist {n : ℕ} (N : ℕ) (η : Fin n → ℝ) (x : simplexLattice n N) : ℝ :=
  multinomWeight x.1 N η

/-- Unapplied definitional unfolding of `simplexMultinomDist`. -/
theorem simplexMultinomDist_def {n : ℕ} (N : ℕ) (η : Fin n → ℝ) :
    simplexMultinomDist N η = fun x ↦ multinomWeight x.1 N η :=
  (rfl)

@[simp, grind =]
theorem simplexMultinomDist_apply {n : ℕ} (N : ℕ) (η : Fin n → ℝ) (x : simplexLattice n N) :
    simplexMultinomDist N η x = multinomWeight x.1 N η :=
  (rfl)

end Papers.arxiv_2310_17853
