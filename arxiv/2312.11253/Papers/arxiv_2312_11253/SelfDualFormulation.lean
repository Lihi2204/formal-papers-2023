module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.OrthogonalSubspacesThm3

/-!
# Canonical SDO Formulation and Self-Dual Embedding

Formalizes the canonical semidefinite optimization (SDO) primal–dual pair, weak duality, the
homogeneous self-dual embedding formulation, its interior starting point, the complementarity
identity, and the optimal trichotomy from Section 5.3 (`sn-article.tex`, lines 961–997) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing
Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean axioms.

## Main declarations

- **Canonical SDO and weak duality**: `IsCanonSdoPrimalFeasible`, `IsCanonSdoPrimalOptimal`,
  `IsCanonSdoDualFeasible`, `IsCanonSdoDualOptimal`, `canonSdo_weak_duality`,
  `exists_literal_canonSdo_weakDuality_fails_fin_one`.
- **Self-dual embedding and optimal trichotomy**: `sdBBar`, `sdCBar`, `isSymm_sdCBar`, `sdOBar`,
  `sdOBarLiteral`, `IsSelfDualFeasible`, `IsSelfDualInterior`,
  `IsSelfDualInterior.isSelfDualFeasible`, `selfDualInit_isSelfDualInterior`,
  `exists_literal_sdOBar_infeasible_fin_two`, `sd_pairing_of_linear_eqs`,
  `sd_complementarity_identity`, `sd_optimal_trichotomy`.

## Source correspondence

`sn-article.tex`, Section 5.3 (lines 961–997):
- `\label{e:SDO canonical}`, `\label{e:SDO D-canonical}` (lines 963–966): canonical SDO pair and
  weak duality.
- Lines 973–997: self-dual embedding data (`\bar{b}`, `\overline{C}`, `\bar{o}`), feasible set,
  strictly interior starting point, complementarity identity, and optimal trichotomy `(a)-(c)`.

## Formalization Notes

1. **Line 964**: writes `A_i \bullet X + u_i = b_i` (`u \ge 0`),
   reversing the sign of the surplus slack `- u_i` matching line 977 (`A_i \bullet X - b_i \tau
   - u_i = 0`) and violating weak duality (`exists_literal_canonSdo_weakDuality_fails_fin_one`).
2. **Lines 987–988**: line 987 has index typo `\sum_{i \in [m]} A_j`, and line 988 defines
   `\bar{o} = 1 + \overline{C} \bullet I - b^\top e` instead of `1 + C \bullet I - b^\top e`,
   breaking equations 979–980 at the starting point (`exists_literal_sdOBar_infeasible_fin_two`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Canonical SDO Formulation and Weak Duality -/

section CanonicalSdo
variable {n : ℕ} {m : Type*}

/-- Repaired canonical SDO primal feasibility (`\label{e:SDO canonical}`, line 964 with `- u i`
matching line 977): `X ≽ 0`, `u ≥ 0`, and `tr(A i * X) - u i = b i`. -/
def IsCanonSdoPrimalFeasible (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (u : m → ℝ) : Prop :=
  X.PosSemidef ∧ (∀ i : m, 0 ≤ u i) ∧ ∀ i : m, (A i * X).trace - u i = b i

lemma isCanonSdoPrimalFeasible_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (u : m → ℝ) :
    IsCanonSdoPrimalFeasible A b X u =
      (X.PosSemidef ∧ (∀ i : m, 0 ≤ u i) ∧ ∀ i : m, (A i * X).trace - u i = b i) := by rfl

@[simp, grind =] lemma isCanonSdoPrimalFeasible_iff {A : m → Matrix (Fin n) (Fin n) ℝ}
    {b : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {u : m → ℝ} :
    IsCanonSdoPrimalFeasible A b X u ↔
      X.PosSemidef ∧ (∀ i : m, 0 ≤ u i) ∧ ∀ i : m, (A i * X).trace - u i = b i := by rfl

/-- Canonical SDO primal optimality for `(X, u)`. -/
def IsCanonSdoPrimalOptimal (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C X : Matrix (Fin n) (Fin n) ℝ) (u : m → ℝ) : Prop :=
  IsCanonSdoPrimalFeasible A b X u ∧
    ∀ X' u', IsCanonSdoPrimalFeasible A b X' u' → (C * X).trace ≤ (C * X').trace

lemma isCanonSdoPrimalOptimal_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C X : Matrix (Fin n) (Fin n) ℝ) (u : m → ℝ) :
    IsCanonSdoPrimalOptimal A b C X u =
      (IsCanonSdoPrimalFeasible A b X u ∧
        ∀ X' u', IsCanonSdoPrimalFeasible A b X' u' → (C * X).trace ≤ (C * X').trace) := by rfl

@[simp, grind =] lemma isCanonSdoPrimalOptimal_iff {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C X : Matrix (Fin n) (Fin n) ℝ} {u : m → ℝ} :
    IsCanonSdoPrimalOptimal A b C X u ↔
      IsCanonSdoPrimalFeasible A b X u ∧
        ∀ X' u', IsCanonSdoPrimalFeasible A b X' u' → (C * X).trace ≤ (C * X').trace := by rfl

section WithFintype
variable [Fintype m]

/-- Canonical SDO dual feasibility (`\label{e:SDO D-canonical}`, line 965): `S ≽ 0`, `y ≥ 0`, and
`∑ i, y i • A i + S = C`. -/
def IsCanonSdoDualFeasible (A : m → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.PosSemidef ∧ (∀ i : m, 0 ≤ y i) ∧ (∑ i : m, y i • A i) + S = C

lemma isCanonSdoDualFeasible_def (A : m → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (y : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    IsCanonSdoDualFeasible A C y S =
      (S.PosSemidef ∧ (∀ i : m, 0 ≤ y i) ∧ (∑ i : m, y i • A i) + S = C) := by rfl

@[simp, grind =] lemma isCanonSdoDualFeasible_iff {A : m → Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsCanonSdoDualFeasible A C y S ↔
      S.PosSemidef ∧ (∀ i : m, 0 ≤ y i) ∧ (∑ i : m, y i • A i) + S = C := by rfl

/-- Canonical SDO dual optimality for `(y, S)`. -/
def IsCanonSdoDualOptimal (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCanonSdoDualFeasible A C y S ∧
    ∀ y' S', IsCanonSdoDualFeasible A C y' S' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isCanonSdoDualOptimal_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    IsCanonSdoDualOptimal A b C y S =
      (IsCanonSdoDualFeasible A C y S ∧
        ∀ y' S', IsCanonSdoDualFeasible A C y' S' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := by rfl

@[simp, grind =] lemma isCanonSdoDualOptimal_iff {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsCanonSdoDualOptimal A b C y S ↔
      IsCanonSdoDualFeasible A C y S ∧
        ∀ y' S', IsCanonSdoDualFeasible A C y' S' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := by rfl

/-- **Canonical SDO weak duality**: for repaired primal-feasible `(X, u)` and dual-feasible
`(y, S)`, `tr(C * X) - b ⬝ᵥ y = tr(X * S) + u ⬝ᵥ y ≥ 0`. -/
theorem canonSdo_weak_duality {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C X S : Matrix (Fin n) (Fin n) ℝ} {u y : m → ℝ}
    (hp : IsCanonSdoPrimalFeasible A b X u) (hd : IsCanonSdoDualFeasible A C y S) :
    (C * X).trace - b ⬝ᵥ y = (X * S).trace + u ⬝ᵥ y ∧ 0 ≤ (C * X).trace - b ⬝ᵥ y := by
  rcases isCanonSdoPrimalFeasible_iff.mp hp with ⟨hX, hu, hAX⟩
  rcases isCanonSdoDualFeasible_iff.mp hd with ⟨hS, hy, hC⟩
  have hgap : (C * X).trace - b ⬝ᵥ y = (X * S).trace + u ⬝ᵥ y := by
    calc (C * X).trace - b ⬝ᵥ y
      _ = (((∑ i : m, y i • A i) + S) * X).trace -
            ∑ i : m, ((A i * X).trace - u i) * y i := by
          rw [hC, dotProduct]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hAX i]
      _ = (∑ i : m, y i * (A i * X).trace) + (S * X).trace -
            (∑ i : m, (A i * X).trace * y i - ∑ i : m, u i * y i) := by
          rw [Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
          simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      _ = (X * S).trace + u ⬝ᵥ y := by
          rw [trace_mul_comm S X, dotProduct]
          have hs : ∑ i : m, y i * (A i * X).trace = ∑ i : m, (A i * X).trace * y i :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          linarith
  have hXS : 0 ≤ (X * S).trace := hX.trace_mul_nonneg hS
  have huy : 0 ≤ u ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (hy i)
  exact ⟨hgap, by linarith⟩

/-- **Counterexample to literal line 964 `+ u i`**: for `n = 1, m = 1, A 0 = 1, b = ![1], C = 1`,
literal `tr(A i * X) + u i = b i` permits `X = 0, u = ![1]` alongside dual-feasible
`y = ![1], S = 0`, violating weak duality (`0 < 1`). -/
theorem exists_literal_canonSdo_weakDuality_fails_fin_one :
    ∃ (A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (C X S : Matrix (Fin 1) (Fin 1) ℝ)
      (u y : Fin 1 → ℝ),
      X.PosSemidef ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, (A i * X).trace + u i = b i) ∧
      IsCanonSdoDualFeasible A C y S ∧ (C * X).trace < b ⬝ᵥ y := by
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨A, b, 1, 0, 0, u, y, PosSemidef.zero, fun _ ↦ zero_le_one, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i; simp [A, b, u]
  · refine isCanonSdoDualFeasible_iff.mpr ⟨PosSemidef.zero, fun _ ↦ zero_le_one, ?_⟩
    simp [A, y]
  · simp [b, y, dotProduct]

end WithFintype
end CanonicalSdo

/-! ### 2. Self-Dual Embedding Formulation and Optimal Trichotomy -/

section SelfDualEmbedding
variable {n : ℕ} {m : Type*}

/-- Self-dual embedding data vector `\bar{b}_i = b_i + 1 - tr(A_i)`. -/
def sdBBar (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (i : m) : ℝ :=
  b i + 1 - (A i).trace

lemma sdBBar_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) :
    sdBBar A b = fun i ↦ b i + 1 - (A i).trace := by rfl

@[simp, grind =] lemma sdBBar_apply (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (i : m) :
    sdBBar A b i = b i + 1 - (A i).trace := by rfl

section WithFintype
variable [Fintype m]

/-- Self-dual embedding matrix `\overline{C} = C - I - ∑ j, A_j` (line 987 index repair). -/
def sdCBar (A : m → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  C - 1 - ∑ j : m, A j

lemma sdCBar_def (A : m → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdCBar A C = C - 1 - ∑ j : m, A j := by rfl

@[simp, grind =] lemma sdCBar_apply (A : m → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sdCBar A C i j = (C - 1 - ∑ k : m, A k) i j := by rfl

theorem isSymm_sdCBar {A : m → Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) : (sdCBar A C).IsSymm := by
  rw [sdCBar_def, IsSymm, transpose_sub, transpose_sub, transpose_one, transpose_sum, hC.eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hA i).eq

/-- Repaired line 988 scalar `\bar{o} = 1 + tr(C) - ∑ i, b_i`. -/
def sdOBar (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  1 + C.trace - ∑ i : m, b i

lemma sdOBar_def (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    sdOBar b C = 1 + C.trace - ∑ i : m, b i := by rfl

/-- Literal line 988 scalar `\bar{o}_{\mathrm{lit}} = 1 + tr(\overline{C}) - ∑ i, b_i`. -/
def sdOBarLiteral (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  1 + (sdCBar A C).trace - ∑ i : m, b i

lemma sdOBarLiteral_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    sdOBarLiteral A b C = 1 + (sdCBar A C).trace - ∑ i : m, b i := by rfl

/-- Self-dual embedding feasibility (`sn-article.tex`, lines 977–982) for the 8-tuple
`(y, X, τ, θ, u, S, φ, ρ)`. -/
def IsSelfDualFeasible (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) : Prop :=
  (∀ i : m, 0 ≤ y i) ∧ X.PosSemidef ∧ 0 ≤ τ ∧ 0 ≤ θ ∧
  (∀ i : m, 0 ≤ u i) ∧ S.PosSemidef ∧ 0 ≤ φ ∧ 0 ≤ ρ ∧
  (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
  -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
  b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
  -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
    -((n : ℝ) + Fintype.card m + 2)

lemma isSelfDualFeasible_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    IsSelfDualFeasible A b C y X τ θ u S φ ρ =
      ((∀ i : m, 0 ≤ y i) ∧ X.PosSemidef ∧ 0 ≤ τ ∧ 0 ≤ θ ∧
      (∀ i : m, 0 ≤ u i) ∧ S.PosSemidef ∧ 0 ≤ φ ∧ 0 ≤ ρ ∧
      (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
      -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
      b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
      -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
        -((n : ℝ) + Fintype.card m + 2)) := by rfl

@[simp, grind =] lemma isSelfDualFeasible_iff {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ} :
    IsSelfDualFeasible A b C y X τ θ u S φ ρ ↔
      (∀ i : m, 0 ≤ y i) ∧ X.PosSemidef ∧ 0 ≤ τ ∧ 0 ≤ θ ∧
      (∀ i : m, 0 ≤ u i) ∧ S.PosSemidef ∧ 0 ≤ φ ∧ 0 ≤ ρ ∧
      (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
      -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
      b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
      -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
        -((n : ℝ) + Fintype.card m + 2) := by rfl

/-- Strictly interior self-dual embedding feasibility (`\mathcal{PD}_0`). -/
def IsSelfDualInterior (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) : Prop :=
  (∀ i : m, 0 < y i) ∧ X.PosDef ∧ 0 < τ ∧ 0 < θ ∧
  (∀ i : m, 0 < u i) ∧ S.PosDef ∧ 0 < φ ∧ 0 < ρ ∧
  (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
  -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
  b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
  -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
    -((n : ℝ) + Fintype.card m + 2)

lemma isSelfDualInterior_def (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (τ θ : ℝ)
    (u : m → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (φ ρ : ℝ) :
    IsSelfDualInterior A b C y X τ θ u S φ ρ =
      ((∀ i : m, 0 < y i) ∧ X.PosDef ∧ 0 < τ ∧ 0 < θ ∧
      (∀ i : m, 0 < u i) ∧ S.PosDef ∧ 0 < φ ∧ 0 < ρ ∧
      (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
      -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
      b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
      -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
        -((n : ℝ) + Fintype.card m + 2)) := by rfl

@[simp, grind =] lemma isSelfDualInterior_iff {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ} :
    IsSelfDualInterior A b C y X τ θ u S φ ρ ↔
      (∀ i : m, 0 < y i) ∧ X.PosDef ∧ 0 < τ ∧ 0 < θ ∧
      (∀ i : m, 0 < u i) ∧ S.PosDef ∧ 0 < φ ∧ 0 < ρ ∧
      (∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0) ∧
      -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0 ∧
      b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0 ∧
      -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ =
        -((n : ℝ) + Fintype.card m + 2) := by rfl

theorem IsSelfDualInterior.isSelfDualFeasible {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {τ θ : ℝ}
    {u : m → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {φ ρ : ℝ}
    (h : IsSelfDualInterior A b C y X τ θ u S φ ρ) :
    IsSelfDualFeasible A b C y X τ θ u S φ ρ := by
  rcases isSelfDualInterior_iff.mp h with
    ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, h1, h2, h3, h4⟩
  exact isSelfDualFeasible_iff.mpr ⟨fun i ↦ (hy i).le, hX.posSemidef, hτ.le, hθ.le,
    fun i ↦ (hu i).le, hS.posSemidef, hφ.le, hρ.le, h1, h2, h3, h4⟩

/-- The canonical starting point `(e, I, 1, 1, e, I, 1, 1)` is strictly interior feasible for the
repaired self-dual embedding (`sn-article.tex`, line 990). -/
theorem selfDualInit_isSelfDualInterior (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    IsSelfDualInterior A b C (fun _ ↦ 1) 1 1 1 (fun _ ↦ 1) 1 1 1 := by
  refine isSelfDualInterior_iff.mpr ⟨fun _ ↦ zero_lt_one, PosDef.one, zero_lt_one, zero_lt_one,
    fun _ ↦ zero_lt_one, PosDef.one, zero_lt_one, zero_lt_one, fun i ↦ ?_, ?_, ?_, ?_⟩
  · simp [sdBBar_apply]
  · simp [sdCBar_def]; abel
  · simp [sdOBar_def, dotProduct]
  · simp only [dotProduct, sdBBar_apply, sdCBar_def, sdOBar_def, mul_one, trace_sub, trace_one,
      trace_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fin]
    ring

/-- **Counterexample to literal line 988 (`sdOBarLiteral`)**: on `Fin 2, m = 1`, the literal
`\bar{o}_{\mathrm{lit}} = 1 + tr(\overline{C}) - b^\top e` breaks equations 979 and 980 at
`(e, I, 1, 1, e, I, 1, 1)` by `-6` and `+6`. -/
theorem exists_literal_sdOBar_infeasible_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      b ⬝ᵥ (fun _ ↦ 1) - (C * 1).trace + sdOBarLiteral A b C * 1 - 1 = -6 ∧
      -(sdBBar A b ⬝ᵥ (fun _ ↦ 1)) + (sdCBar A C * 1).trace - sdOBarLiteral A b C * 1 - 1 -
        (-((2 : ℝ) + Fintype.card (Fin 1) + 2)) = 6 := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 2; 2, 3]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![4, 1; 1, 5]
  let b : Fin 1 → ℝ := ![6]
  refine ⟨A, b, C, fun i ↦ by fin_cases i; ext a d; fin_cases a <;> fin_cases d <;> rfl,
    by ext a d; fin_cases a <;> fin_cases d <;> rfl, ?_, ?_⟩
  · simp [sdOBarLiteral_def, sdCBar_def, A, C, b, dotProduct, trace, Fin.sum_univ_two]
    norm_num
  · simp [sdOBarLiteral_def, sdCBar_def, A, C, b, dotProduct, trace, Fin.sum_univ_two]
    norm_num

/-- Skew-symmetry pairing identity for any 8-tuple satisfying the linear self-dual equations. -/
lemma sd_pairing_of_linear_eqs {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ c : ℝ}
    (h1 : ∀ i : m, (A i * X).trace - b i * τ + sdBBar A b i * θ - u i = 0)
    (h2 : -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C - S = 0)
    (h3 : b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ - φ = 0)
    (h4 : -(sdBBar A b ⬝ᵥ y) + (sdCBar A C * X).trace - sdOBar b C * τ - ρ = -c) :
    (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = c * θ := by
  have hyu : y ⬝ᵥ u = ∑ i : m, y i * (A i * X).trace - (b ⬝ᵥ y) * τ +
      (sdBBar A b ⬝ᵥ y) * θ := by
    have hui : ∀ i : m, y i * u i =
        y i * (A i * X).trace - (b i * y i) * τ + (sdBBar A b i * y i) * θ := fun i ↦ by
      linear_combination -(y i) * (h1 i)
    simp only [dotProduct, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hui i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS_eq : S = -(∑ j : m, y j • A j) + τ • C - θ • sdCBar A C := (sub_eq_zero.mp h2).symm
  have hXS : (X * S).trace = -(∑ j : m, y j * (A j * X).trace) +
      τ * (C * X).trace - θ * (sdCBar A C * X).trace := by
    rw [hS_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg, trace_sub, trace_add, trace_neg,
      Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [trace_mul_comm X C, trace_mul_comm X (sdCBar A C)]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [trace_mul_comm X (A j)]
  have hφ_eq : φ = b ⬝ᵥ y - (C * X).trace + sdOBar b C * θ := by linarith [h3]
  have hρ_eq : ρ = c - sdBBar A b ⬝ᵥ y + (sdCBar A C * X).trace - sdOBar b C * τ := by
    linarith [h4]
  rw [hyu, hXS, hφ_eq, hρ_eq]
  ring

/-- **Self-dual complementarity identity**: every feasible self-dual state satisfies
`tr(X * S) + y ⬝ᵥ u + τ * φ + θ * ρ = (n + |m| + 2) * θ`. -/
theorem sd_complementarity_identity {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ : ℝ} (hf : IsSelfDualFeasible A b C y X τ θ u S φ ρ) :
    (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = ((n : ℝ) + Fintype.card m + 2) * θ := by
  rcases isSelfDualFeasible_iff.mp hf with ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4⟩
  exact sd_pairing_of_linear_eqs h1 h2 h3 h4

private lemma sd_feas_rescale_theta_zero (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {X' S' : Matrix (Fin n) (Fin n) ℝ} {y' u' : m → ℝ} {τ' φ' : ℝ}
    (hX' : X'.PosSemidef) (hS' : S'.PosSemidef) (hy' : ∀ i, 0 ≤ y' i) (hu' : ∀ i, 0 ≤ u' i)
    (hτ' : 0 ≤ τ') (hφ' : 0 ≤ φ')
    (hd_pos : 0 < τ' + φ' + (∑ i : m, u' i) + (∑ i : m, y' i) + X'.trace + S'.trace)
    (e1 : ∀ i : m, (A i * X').trace - b i * τ' - u' i = 0)
    (e2 : -(∑ j : m, y' j • A j) + τ' • C - S' = 0)
    (e3 : b ⬝ᵥ y' - (C * X').trace - φ' = 0) :
    ∃ c : ℝ, 0 < c ∧
      IsSelfDualFeasible A b C (c • y') (c • X') (c * τ') 0 (c • u') (c • S') (c * φ') 0 := by
  set d : ℝ := τ' + φ' + (∑ i : m, u' i) + (∑ i : m, y' i) + X'.trace + S'.trace
  set c : ℝ := ((n : ℝ) + Fintype.card m + 2) / d
  have hc_pos : 0 < c := div_pos (by positivity) hd_pos
  have hc_nn : 0 ≤ c := hc_pos.le
  have hsum_AX : ∑ i : m, (A i * X').trace = (∑ i : m, b i) * τ' + ∑ i : m, u' i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [e1 i]
  have hsum_yA : (∑ j : m, y' j • A j).trace = τ' * C.trace - S'.trace := by
    have heq : ∑ j : m, y' j • A j = τ' • C - S' := by
      calc ∑ j : m, y' j • A j = τ' • C - S' - (-(∑ j : m, y' j • A j) + τ' • C - S') := by abel
        _ = τ' • C - S' := by rw [e2, sub_zero]
    rw [heq, trace_sub, trace_smul, smul_eq_mul]
  have hb_dot : sdBBar A b ⬝ᵥ y' = b ⬝ᵥ y' + (∑ i : m, y' i) - (∑ j : m, y' j • A j).trace := by
    simp only [dotProduct, sdBBar_apply, trace_sum, trace_smul, smul_eq_mul, add_sub_assoc,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, one_mul]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hCX_bar : (sdCBar A C * X').trace =
      (C * X').trace - X'.trace - ∑ i : m, (A i * X').trace := by
    rw [sdCBar_def, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Matrix.one_mul,
      Matrix.sum_mul, trace_sum]
  have he4 : -(sdBBar A b ⬝ᵥ y') + (sdCBar A C * X').trace - sdOBar b C * τ' = -d := by
    have hφ_sub : b ⬝ᵥ y' - (C * X').trace = φ' := by linarith [e3]
    rw [hb_dot, hCX_bar, hsum_AX, hsum_yA, sdOBar_def]
    dsimp only [d]; linarith
  refine ⟨c, hc_pos, isSelfDualFeasible_iff.mpr ⟨fun i ↦ mul_nonneg hc_nn (hy' i),
    hX'.smul hc_nn, mul_nonneg hc_nn hτ', le_rfl, fun i ↦ mul_nonneg hc_nn (hu' i),
    hS'.smul hc_nn, mul_nonneg hc_nn hφ', le_rfl, fun i ↦ ?_, ?_, ?_, ?_⟩⟩
  · simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Pi.smul_apply, mul_zero, add_zero]
    linear_combination c * e1 i
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, zero_smul, sub_zero]
    rw [← smul_neg, ← smul_add, ← smul_sub, e2, smul_zero]
  · simp only [dotProduct_smul, smul_eq_mul, Matrix.mul_smul, trace_smul, mul_zero, add_zero]
    linear_combination c * e3
  · simp only [dotProduct_smul, smul_eq_mul, Matrix.mul_smul, trace_smul, sub_zero]
    have hce4 : c * (-(sdBBar A b ⬝ᵥ y') + (sdCBar A C * X').trace - sdOBar b C * τ') =
        -((n : ℝ) + Fintype.card m + 2) := by
      rw [he4]; dsimp only [c]; field_simp [hd_pos.ne']
    linear_combination hce4

/-- **Self-dual embedding optimal trichotomy (`sn-article.tex`, lines 992–997)**: for any
`IsSelfDualFeasible` state with `θ = 0`:
`(a)` if `0 < τ`, scaling by `τ⁻¹` yields zero-gap primal–dual optimal solutions;
`(b)` if `τ = 0` and `0 < φ`, `(C * X).trace - b ⬝ᵥ y = -φ < 0` gives a primal or dual improving
ray (certifying infeasibility of the opposite canonical problem);
`(c)` if `τ = 0` and `φ = 0`, `(C * X).trace = b ⬝ᵥ y`, `(X * S).trace = 0`, `y ⬝ᵥ u = 0`, and
if no `θ = 0` feasible state has `0 < τ' ∨ 0 < φ'`, then no zero-gap canonical pair and no
improving ray exists. -/
theorem sd_optimal_trichotomy {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ}
    {τ φ ρ : ℝ} (hf : IsSelfDualFeasible A b C y X τ 0 u S φ ρ) :
    (0 < τ →
      IsCanonSdoPrimalOptimal A b C (τ⁻¹ • X) (τ⁻¹ • u) ∧
      IsCanonSdoDualOptimal A b C (τ⁻¹ • y) (τ⁻¹ • S) ∧
      (C * (τ⁻¹ • X)).trace = b ⬝ᵥ (τ⁻¹ • y)) ∧
    (τ = 0 ∧ 0 < φ →
      (C * X).trace - b ⬝ᵥ y = -φ ∧
      (∑ j : m, y j • A j) + S = 0 ∧
      (∀ i : m, (A i * X).trace - u i = 0) ∧
      (0 < b ⬝ᵥ y ∨ (C * X).trace < 0) ∧
      (0 < b ⬝ᵥ y → ¬ ∃ X' u', IsCanonSdoPrimalFeasible A b X' u') ∧
      ((C * X).trace < 0 → ¬ ∃ y' S', IsCanonSdoDualFeasible A C y' S')) ∧
    (τ = 0 ∧ φ = 0 →
      (C * X).trace = b ⬝ᵥ y ∧ (X * S).trace = 0 ∧ y ⬝ᵥ u = 0 ∧
      (∑ j : m, y j • A j) + S = 0 ∧ (∀ i : m, (A i * X).trace - u i = 0) ∧
      ((∀ y' X' τ' u' S' φ' ρ',
          IsSelfDualFeasible A b C y' X' τ' 0 u' S' φ' ρ' → τ' = 0 ∧ φ' = 0) →
        (¬ ∃ X' u' y' S', IsCanonSdoPrimalFeasible A b X' u' ∧
            IsCanonSdoDualFeasible A C y' S' ∧ (C * X').trace = b ⬝ᵥ y') ∧
        (¬ ∃ (X' : Matrix (Fin n) (Fin n) ℝ) (u' : m → ℝ),
            X'.PosSemidef ∧ (∀ i, 0 ≤ u' i) ∧
            (∀ i, (A i * X').trace - u' i = 0) ∧ (C * X').trace < 0) ∧
        (¬ ∃ (y' : m → ℝ) (S' : Matrix (Fin n) (Fin n) ℝ),
            S'.PosSemidef ∧ (∀ i, 0 ≤ y' i) ∧
            (∑ j : m, y' j • A j) + S' = 0 ∧ 0 < b ⬝ᵥ y'))) := by
  have hcomp := sd_complementarity_identity hf
  rcases isSelfDualFeasible_iff.mp hf with
    ⟨hy, hX, hτ, _, hu, hS, hφ, _, h1, h2, h3, _⟩
  rw [mul_zero, zero_mul, add_zero] at hcomp
  have hXS_nn : 0 ≤ (X * S).trace := hX.trace_mul_nonneg hS
  have hyu_nn : 0 ≤ y ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hu i)
  have hτφ_nn : 0 ≤ τ * φ := mul_nonneg hτ hφ
  have hXS_0 : (X * S).trace = 0 := by linarith
  have hyu_0 : y ⬝ᵥ u = 0 := by linarith
  have hτφ_0 : τ * φ = 0 := by linarith
  simp only [zero_smul, sub_zero, mul_zero, add_zero] at h1 h2 h3
  refine ⟨fun hτ_pos ↦ ?_, fun ⟨hτ0, hφ_pos⟩ ↦ ?_, fun ⟨hτ0, hφ0⟩ ↦ ?_⟩
  · have hφ0 : φ = 0 := (mul_eq_zero.mp hτφ_0).resolve_left hτ_pos.ne'
    have hinv_nn : 0 ≤ τ⁻¹ := (inv_pos.mpr hτ_pos).le
    have hp : IsCanonSdoPrimalFeasible A b (τ⁻¹ • X) (τ⁻¹ • u) := by
      refine isCanonSdoPrimalFeasible_iff.mpr
        ⟨hX.smul hinv_nn, fun i ↦ mul_nonneg hinv_nn (hu i), fun i ↦ ?_⟩
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
      have hbi : (A i * X).trace - u i = b i * τ := by linarith [h1 i]
      calc τ⁻¹ * (A i * X).trace - τ⁻¹ * u i = τ⁻¹ * ((A i * X).trace - u i) := by ring
        _ = τ⁻¹ * (b i * τ) := by rw [hbi]
        _ = b i := by field_simp [hτ_pos.ne']
    have hd : IsCanonSdoDualFeasible A C (τ⁻¹ • y) (τ⁻¹ • S) := by
      refine isCanonSdoDualFeasible_iff.mpr
        ⟨hS.smul hinv_nn, fun i ↦ mul_nonneg hinv_nn (hy i), ?_⟩
      have hC_eq : (∑ j : m, y j • A j) + S = τ • C := by
        calc (∑ j : m, y j • A j) + S = τ • C - (-(∑ j : m, y j • A j) + τ • C - S) := by abel
          _ = τ • C := by rw [h2, sub_zero]
      calc (∑ i : m, (τ⁻¹ • y) i • A i) + τ⁻¹ • S
        _ = τ⁻¹ • ((∑ j : m, y j • A j) + S) := by
            simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, smul_add]
        _ = τ⁻¹ • (τ • C) := by rw [hC_eq]
        _ = C := by rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
    have hgap : (C * (τ⁻¹ • X)).trace = b ⬝ᵥ (τ⁻¹ • y) := by
      have hCX : (C * X).trace = b ⬝ᵥ y := by linarith [h3, hφ0]
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul, hCX]
    exact ⟨isCanonSdoPrimalOptimal_iff.mpr ⟨hp, fun X' u' hX' ↦
        by linarith [(canonSdo_weak_duality hX' hd).2]⟩,
      isCanonSdoDualOptimal_iff.mpr ⟨hd, fun y' S' hy' ↦
        by linarith [(canonSdo_weak_duality hp hy').2]⟩, hgap⟩
  · subst hτ0
    simp only [mul_zero, sub_zero] at h1
    simp only [zero_smul] at h2
    have hsum_eq : (∑ j : m, y j • A j) + S = 0 := by
      rw [← neg_eq_zero]; convert h2 using 1; abel
    have hdiff : (C * X).trace - b ⬝ᵥ y = -φ := by linarith [h3]
    have hdisj : 0 < b ⬝ᵥ y ∨ (C * X).trace < 0 := by by_contra! hnot; linarith
    refine ⟨hdiff, hsum_eq, h1, hdisj, fun hby ⟨X', u', hp'⟩ ↦ ?_, fun hCX ⟨y', S', hd'⟩ ↦ ?_⟩
    · rcases isCanonSdoPrimalFeasible_iff.mp hp' with ⟨hX', hu', hAX'⟩
      have h0 : ((∑ j : m, y j • A j + S) * X').trace = 0 := by
        rw [hsum_eq, Matrix.zero_mul, trace_zero]
      have hge : b ⬝ᵥ y ≤ ((∑ j : m, y j • A j + S) * X').trace := by
        rw [Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
        have hs : ∑ j : m, (y j • A j * X').trace = b ⬝ᵥ y + ∑ j : m, y j * u' j := by
          rw [dotProduct, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← hAX' j]; ring
        rw [hs]
        have hsum_nn : 0 ≤ ∑ j : m, y j * u' j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hu' j)
        linarith [hsum_nn, hS.trace_mul_nonneg hX']
      linarith
    · rcases isCanonSdoDualFeasible_iff.mp hd' with ⟨hS', hy', hC'⟩
      have hge : 0 ≤ (C * X).trace := by
        rw [← hC', Matrix.add_mul, trace_add, Matrix.sum_mul, trace_sum]
        have hs : ∑ j : m, (y' j • A j * X).trace = ∑ j : m, y' j * u j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.smul_mul, trace_smul, smul_eq_mul, sub_eq_zero.mp (h1 j)]
        rw [hs]
        have hsum_nn : 0 ≤ ∑ j : m, y' j * u j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy' j) (hu j)
        linarith [hsum_nn, hS'.trace_mul_nonneg hX]
      linarith
  · subst hτ0 hφ0
    simp only [mul_zero, sub_zero] at h1 h3
    simp only [zero_smul] at h2
    have hsum_eq : (∑ j : m, y j • A j) + S = 0 := by
      rw [← neg_eq_zero]; convert h2 using 1; abel
    have hgap : (C * X).trace = b ⬝ᵥ y := by linarith [h3]
    refine ⟨hgap, hXS_0, hyu_0, hsum_eq, h1, fun hmax ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨X', u', y', S', hp', hd', hgap'⟩
      rcases isCanonSdoPrimalFeasible_iff.mp hp' with ⟨hX', hu', hAX'⟩
      rcases isCanonSdoDualFeasible_iff.mp hd' with ⟨hS', hy', hC'⟩
      have hu_nn : 0 ≤ ∑ i : m, u' i := Finset.sum_nonneg fun i _ ↦ hu' i
      have hy_nn : 0 ≤ ∑ i : m, y' i := Finset.sum_nonneg fun i _ ↦ hy' i
      have hd_pos : 0 < 1 + 0 + (∑ i : m, u' i) + (∑ i : m, y' i) + X'.trace + S'.trace := by
        linarith [hu_nn, hy_nn, hX'.trace_nonneg, hS'.trace_nonneg]
      have he2 : -(∑ j : m, y' j • A j) + (1 : ℝ) • C - S' = 0 := by
        calc -(∑ j : m, y' j • A j) + (1 : ℝ) • C - S' = C - ((∑ j, y' j • A j) + S') := by
              rw [one_smul]; abel
          _ = 0 := by rw [hC', sub_self]
      obtain ⟨c, hc_pos, hfeas⟩ := sd_feas_rescale_theta_zero A b C hX' hS' hy' hu'
        zero_le_one le_rfl hd_pos (fun i ↦ by linarith [hAX' i]) he2 (by linarith [hgap'])
      have h1' := (hmax _ _ _ _ _ _ _ hfeas).1
      rw [mul_one] at h1'
      exact hc_pos.ne' h1'
    · rintro ⟨X', u', hX', hu', hAX', hCX'⟩
      have hφ'_pos : 0 < -(C * X').trace := by linarith
      have hu_nn : 0 ≤ ∑ i : m, u' i := Finset.sum_nonneg fun i _ ↦ hu' i
      have hd_pos : 0 < 0 + -(C * X').trace + (∑ i : m, u' i) + (∑ i : m, (0 : m → ℝ) i) +
          X'.trace + (0 : Matrix (Fin n) (Fin n) ℝ).trace := by
        simp only [Pi.zero_apply, Finset.sum_const_zero, trace_zero, zero_add, add_zero]
        linarith [hu_nn, hX'.trace_nonneg]
      obtain ⟨c, hc_pos, hfeas⟩ := sd_feas_rescale_theta_zero A b C hX' PosSemidef.zero
        (fun _ ↦ le_rfl) hu' le_rfl hφ'_pos.le hd_pos (fun i ↦ by simpa using hAX' i)
        (by simp) (by simp)
      exact (mul_pos hc_pos hφ'_pos).ne' (hmax _ _ _ _ _ _ _ hfeas).2
    · rintro ⟨y', S', hS', hy', hAS', hby'⟩
      have hy_nn : 0 ≤ ∑ i : m, y' i := Finset.sum_nonneg fun i _ ↦ hy' i
      have hd_pos : 0 < 0 + b ⬝ᵥ y' + (∑ i : m, (0 : m → ℝ) i) + (∑ i : m, y' i) +
          (0 : Matrix (Fin n) (Fin n) ℝ).trace + S'.trace := by
        simp only [Pi.zero_apply, Finset.sum_const_zero, trace_zero, zero_add, add_zero]
        linarith [hy_nn, hS'.trace_nonneg]
      obtain ⟨c, hc_pos, hfeas⟩ := sd_feas_rescale_theta_zero A b C PosSemidef.zero hS' hy'
        (fun _ ↦ le_rfl) le_rfl hby'.le hd_pos (fun _ ↦ by simp)
        (by rw [zero_smul, add_zero]
            calc -(∑ j : m, y' j • A j) - S' = -((∑ j : m, y' j • A j) + S') := by abel
              _ = 0 := by rw [hAS', neg_zero])
        (by simp)
      exact (mul_pos hc_pos hby').ne' (hmax _ _ _ _ _ _ _ hfeas).2

end WithFintype
end SelfDualEmbedding

end Papers.arxiv_2312_11253
