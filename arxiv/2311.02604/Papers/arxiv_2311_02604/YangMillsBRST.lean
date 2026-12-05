module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02604.YangMillsFields

/-!
# Yang–Mills BRST Differential, Even Variation, and Transposed Poisson Superalgebra

This module formalizes Section 4 (Part 3, lines 244–270) of Viktor Abramov and Olga Liivapuu,
*Transposed Poisson superalgebra* (`arXiv:2311.02604v1`), under standard Lean axioms:

1. **Covariant derivative and odd BRST differential `s`**: `ymCovDerivGhost` (`D_μ c^a`), the odd
   superderivation `ymBRST` (`s`) on `YangMillsAlgebra γ`, its commutation with spacetime partial
   derivatives `ymPDeriv` and `ymIterPDeriv`, and nilpotency `s² = 0` (`ymBRST_comp_ymBRST`).
2. **Even BRST variation `δ = ξ₀ s` and transposed Poisson superalgebra**: `ymBRSTVariation ξ₀`
   satisfying Eq. `(9)` and `IsEvenSuperderivation`, nilpotency `δ² = 0`, the resulting
   `lieSuperalgebraOfYangMillsBRST ξ₀` and `isTransposedPoissonSuperalgebra_yangMillsBRST ξ₀`,
   and the concrete non-vacuity witness `yangMillsBRST_nontrivial` on `γ = Bool`.

## Main declarations

- `Papers.arxiv_2311_02604.ymCovDerivGhost`, `Papers.arxiv_2311_02604.ymBRST`,
  `Papers.arxiv_2311_02604.isSuperderivation_ymBRST`,
  `Papers.arxiv_2311_02604.ymBRST_comp_ymPDeriv`,
  `Papers.arxiv_2311_02604.ymBRST_comp_ymIterPDeriv`,
  `Papers.arxiv_2311_02604.ymBRST_comp_ymBRST`, `Papers.arxiv_2311_02604.ymBRST_ymBRST`
- `Papers.arxiv_2311_02604.ymBRSTVariation`,
  `Papers.arxiv_2311_02604.isEvenSuperderivation_ymBRSTVariation`,
  `Papers.arxiv_2311_02604.ymBRSTVariation_comp_self`,
  `Papers.arxiv_2311_02604.lieSuperalgebraOfYangMillsBRST`,
  `Papers.arxiv_2311_02604.isTransposedPoissonSuperalgebra_yangMillsBRST`
- `Papers.arxiv_2311_02604.ymBRST_mul_ymGrassmann`,
  `Papers.arxiv_2311_02604.ymBRST_grassmann_comm_counterexample`,
  `Papers.arxiv_2311_02604.ymBRSTVariation_line260_typo_counterexample`,
  `Papers.arxiv_2311_02604.yangMillsBRST_nontrivial`

## Source correspondence

- `main.tex` (`arXiv:2311.02604v1`, lines 244–270):
  - Eq. `(9)` and `D_μ c^a` (lines 250–253): `ymCovDerivGhost`, `ymBRSTVariation_ymGauge`,
    `ymBRSTVariation_ymGhost`, `ymBRSTVariation_ymAntighost`.
  - Eq. `(10)` and `s² = 0` (lines 254–258): `ymBRST`, `isSuperderivation_ymBRST`,
    `ymBRST_comp_ymPDeriv`, `ymBRST_comp_ymBRST`.
  - Eq. `(11)` / `(12)` (lines 258–269): `isEvenSuperderivation_ymBRSTVariation`,
    `lieSuperalgebraOfYangMillsBRST`, `isTransposedPoissonSuperalgebra_yangMillsBRST`.

## Formalization Notes

- `main.tex`, line 258: the text asserts `s ξ = ξ s`. Because `s`
  is an odd superderivation annihilating constant Grassmann parameters `ξ` (`s ξ = 0`) and `ξ`
  has odd parity, graded Leibniz yields `s (ξ φ) = - ξ s(φ)` (`ymBRST_mul_ymGrassmann`,
  witnessed by `ymBRST_grassmann_comm_counterexample` on `ξ₀ * \bar c^a`).
- `main.tex`, lines 260–262: the right-hand side of line 260
  writes `δ(φ) ψ + (-1)^{|φ|} φ δ(ψ)` instead of `s(φ) ψ + (-1)^{|φ|} φ s(ψ)` inside
  `ξ(⋯)`, which literally evaluates to `0` since `ξ² = 0`
  (`ymBRSTVariation_line260_typo_counterexample`). The intended identity `δ(φ ψ) = δ(φ) ψ + φ δ(ψ)`
  holds (`isEvenSuperderivation_ymBRSTVariation`) via `s(φ ψ)` and `ξ φ = (-1)^{|φ|} φ ξ`.
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra TauCeti

/-! ### 1. Covariant Derivative and Odd BRST Superderivation `s` -/

section BRSTDerivation

/-- Covariant derivative `(D_μ c)^a = ∂_μ c^a + K^a_{bd} A^b_μ c^d` of the ghost field in
`YangMillsAlgebra γ`. -/
noncomputable def ymCovDerivGhost {γ : Type*} (μ : Fin 4) (a : Fin 3) : YangMillsAlgebra γ :=
  ymPDeriv μ (ymGhost a) +
    ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGauge b μ * ymGhost d)

/-- Definitional unfolding of `ymCovDerivGhost`. -/
theorem ymCovDerivGhost_def {γ : Type*} (μ : Fin 4) (a : Fin 3) :
    ymCovDerivGhost (γ := γ) μ a =
      ymPDeriv μ (ymGhost a) +
        ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGauge b μ * ymGhost d) := by rfl

/-- The covariant derivative `ymCovDerivGhost μ a` has odd parity (`1`). -/
theorem ymCovDerivGhost_mem_one {γ : Type*} (μ : Fin 4) (a : Fin 3) :
    ymCovDerivGhost (γ := γ) μ a ∈ ymGrading γ 1 := by
  rw [ymCovDerivGhost_def]
  have h1 : ymPDeriv (γ := γ) μ (ymGhost a) ∈ ymGrading γ 1 := by
    rw [ymPDeriv_ymGhost]
    exact ymGhostDeriv_mem_one a (Pi.single μ 1)
  have h2 (b d : Fin 3) : ymGauge (γ := γ) b μ * ymGhost d ∈ ymGrading γ 1 := by
    have hm := SetLike.mul_mem_graded (ymGauge_mem_zero (γ := γ) b μ) (ymGhost_mem_one d)
    rwa [zero_add] at hm
  exact Submodule.add_mem (ymGrading γ 1) h1 <| Submodule.sum_mem (ymGrading γ 1) fun b _ ↦
    Submodule.sum_mem (ymGrading γ 1) fun d _ ↦ Submodule.smul_mem (ymGrading γ 1) _ (h2 b d)

private lemma ymGhost_quad_mem_zero {γ : Type*} (a : Fin 3) :
    (-1 / 2 : ℝ) •
        ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGhost (γ := γ) b * ymGhost d) ∈
      ymGrading γ 0 :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun d _ ↦
    Submodule.smul_mem _ _ <| odd_mul_odd_mem_zero (ymGhost_mem_one b) (ymGhost_mem_one d)

/-- The odd (`parity 1`) BRST superderivation `s` on `YangMillsAlgebra γ`, defined on basic
fields by `s(A^a_μ) = D_μ c^a`, `s(b^a) = 0`, `s(c^a) = -1/2 K^a_{bd} c^b c^d`,
`s(\bar c^a) = b^a`, `s(ξ) = 0` and extended so that `s` commutes with all `∂^α`. -/
noncomputable def ymBRST {γ : Type*} : YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ :=
  semiFreeSuperderivation 1
    (fun | .gauge a μ α => ymIterPDeriv α (ymCovDerivGhost μ a)
         | .aux _ _ => 0)
    (fun | .ghost a α =>
            ymIterPDeriv α ((-1 / 2 : ℝ) •
              ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGhost b * ymGhost d))
         | .antighost a α => ymAuxDeriv a α
         | .grassmann _ => 0)
    (fun | .gauge a μ α => ymIterPDeriv_mem α (ymCovDerivGhost_mem_one μ a)
         | .aux _ _ => zero_mem _)
    (fun g ↦ by
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
      cases g with
      | ghost a α => exact ymIterPDeriv_mem α (ymGhost_quad_mem_zero a)
      | antighost a α => exact ymAuxDeriv_mem_zero a α
      | grassmann _ => exact zero_mem _)

/-- Definitional unfolding of `ymBRST`. -/
theorem ymBRST_def {γ : Type*} :
    ymBRST (γ := γ) =
      semiFreeSuperderivation 1
        (fun | .gauge a μ α => ymIterPDeriv α (ymCovDerivGhost μ a)
             | .aux _ _ => 0)
        (fun | .ghost a α =>
                ymIterPDeriv α ((-1 / 2 : ℝ) •
                  ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGhost b * ymGhost d))
             | .antighost a α => ymAuxDeriv a α
             | .grassmann _ => 0)
        (fun | .gauge a μ α => ymIterPDeriv_mem α (ymCovDerivGhost_mem_one μ a)
             | .aux _ _ => zero_mem _)
        (fun g ↦ by
          rw [show (1 : ZMod 2) + 1 = 0 by decide]
          cases g with
          | ghost a α => exact ymIterPDeriv_mem α (ymGhost_quad_mem_zero a)
          | antighost a α => exact ymAuxDeriv_mem_zero a α
          | grassmann _ => exact zero_mem _) := by rfl

/-- `ymBRST` is an odd (`parity 1`) graded superderivation of `YangMillsAlgebra γ`. -/
theorem isSuperderivation_ymBRST {γ : Type*} :
    IsSuperderivation (ymGrading γ) 1 (ymBRST (γ := γ)) :=
  isSuperderivation_semiFreeSuperderivation 1 _ _ _ _

@[simp, grind =]
theorem ymBRST_ymGaugeDeriv {γ : Type*} (a : Fin 3) (μ : Fin 4) (α : Fin 4 → ℕ) :
    ymBRST (γ := γ) (ymGaugeDeriv a μ α) = ymIterPDeriv α (ymCovDerivGhost μ a) := by
  rw [ymBRST, ymGaugeDeriv_def, semiFreeSuperderivation_evenGen]

@[simp, grind =]
theorem ymBRST_ymGauge {γ : Type*} (a : Fin 3) (μ : Fin 4) :
    ymBRST (γ := γ) (ymGauge a μ) = ymCovDerivGhost μ a := by
  rw [ymGauge_def, ymBRST_ymGaugeDeriv, ymIterPDeriv_zero, LinearMap.id_apply]

@[simp, grind =]
theorem ymBRST_ymAuxDeriv {γ : Type*} (a : Fin 3) (α : Fin 4 → ℕ) :
    ymBRST (γ := γ) (ymAuxDeriv a α) = 0 := by
  rw [ymBRST, ymAuxDeriv_def, semiFreeSuperderivation_evenGen]

@[simp, grind =]
theorem ymBRST_ymAux {γ : Type*} (a : Fin 3) :
    ymBRST (γ := γ) (ymAux a) = 0 := by
  rw [ymAux_def, ymBRST_ymAuxDeriv]

@[simp, grind =]
theorem ymBRST_ymGhostDeriv {γ : Type*} (a : Fin 3) (α : Fin 4 → ℕ) :
    ymBRST (γ := γ) (ymGhostDeriv a α) =
      ymIterPDeriv α ((-1 / 2 : ℝ) •
        ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGhost b * ymGhost d)) := by
  rw [ymBRST, ymGhostDeriv_def, semiFreeSuperderivation_oddGen]

@[simp, grind =]
theorem ymBRST_ymGhost {γ : Type*} (a : Fin 3) :
    ymBRST (γ := γ) (ymGhost a) =
      (-1 / 2 : ℝ) •
        ∑ b : Fin 3, ∑ d : Fin 3, su2StructConst a b d • (ymGhost b * ymGhost d) := by
  rw [ymGhost_def, ymBRST_ymGhostDeriv, ymIterPDeriv_zero, LinearMap.id_apply]

@[simp, grind =]
theorem ymBRST_ymAntighostDeriv {γ : Type*} (a : Fin 3) (α : Fin 4 → ℕ) :
    ymBRST (γ := γ) (ymAntighostDeriv a α) = ymAuxDeriv a α := by
  rw [ymBRST, ymAntighostDeriv_def, semiFreeSuperderivation_oddGen]

@[simp, grind =]
theorem ymBRST_ymAntighost {γ : Type*} (a : Fin 3) :
    ymBRST (γ := γ) (ymAntighost a) = ymAux a := by
  rw [ymAntighost_def, ymBRST_ymAntighostDeriv, ← ymAux_def]

@[simp, grind =]
theorem ymBRST_ymGrassmann {γ : Type*} (idx : γ) :
    ymBRST (γ := γ) (ymGrassmann idx) = 0 := by
  rw [ymBRST, ymGrassmann_def, semiFreeSuperderivation_oddGen]

/-- The odd BRST derivation commutes with every spacetime partial derivative `∂_μ`. -/
theorem ymBRST_comp_ymPDeriv {γ : Type*} (μ : Fin 4) :
    ymBRST (γ := γ) ∘ₗ ymPDeriv μ = ymPDeriv μ ∘ₗ ymBRST := by
  symm
  refine semiFreeSuperderivation_comm_zero_one (isSuperderivation_ymPDeriv μ)
    isSuperderivation_ymBRST ?_ ?_
  · rintro (⟨a, ν, α⟩ | ⟨a, α⟩)
    · rw [← ymGaugeDeriv_def, ymBRST_ymGaugeDeriv, ymPDeriv_ymGaugeDeriv, ymBRST_ymGaugeDeriv,
        ymIterPDeriv_add_single, LinearMap.comp_apply]
    · rw [← ymAuxDeriv_def, ymBRST_ymAuxDeriv, ymPDeriv_ymAuxDeriv, ymBRST_ymAuxDeriv, map_zero]
  · rintro (⟨a, α⟩ | ⟨a, α⟩ | ⟨idx⟩)
    · rw [← ymGhostDeriv_def, ymBRST_ymGhostDeriv, ymPDeriv_ymGhostDeriv, ymBRST_ymGhostDeriv,
        ymIterPDeriv_add_single, LinearMap.comp_apply]
    · rw [← ymAntighostDeriv_def, ymBRST_ymAntighostDeriv, ymPDeriv_ymAntighostDeriv,
        ymBRST_ymAntighostDeriv, ymPDeriv_ymAuxDeriv]
    · rw [← ymGrassmann_def, ymBRST_ymGrassmann, ymPDeriv_ymGrassmann, map_zero, map_zero]

/-- Pointwise form of `ymBRST_comp_ymPDeriv`. -/
theorem ymBRST_ymPDeriv {γ : Type*} (μ : Fin 4) (x : YangMillsAlgebra γ) :
    ymBRST (ymPDeriv μ x) = ymPDeriv μ (ymBRST x) :=
  LinearMap.congr_fun (ymBRST_comp_ymPDeriv μ) x

/-- The odd BRST derivation commutes with every iterated spacetime partial derivative `∂^α`. -/
theorem ymBRST_comp_ymIterPDeriv {γ : Type*} (α : Fin 4 → ℕ) :
    ymBRST (γ := γ) ∘ₗ ymIterPDeriv α = ymIterPDeriv α ∘ₗ ymBRST := by
  have hc (μ : Fin 4) : Commute (ymBRST (γ := γ)) (ymPDeriv μ ^ α μ) :=
    (show Commute (ymBRST (γ := γ)) (ymPDeriv μ) from ymBRST_comp_ymPDeriv μ).pow_right (α μ)
  rw [ymIterPDeriv_def]
  exact ((hc 0).mul_right ((hc 1).mul_right ((hc 2).mul_right (hc 3)))).eq

/-- Pointwise form of `ymBRST_comp_ymIterPDeriv`. -/
theorem ymBRST_ymIterPDeriv {γ : Type*} (α : Fin 4 → ℕ) (x : YangMillsAlgebra γ) :
    ymBRST (ymIterPDeriv α x) = ymIterPDeriv α (ymBRST x) :=
  LinearMap.congr_fun (ymBRST_comp_ymIterPDeriv α) x

/-! ### 2. Nilpotency `s² = 0` -/

section Nilpotency

private noncomputable def ghostPair {γ : Type*} (i : Fin 3) : YangMillsAlgebra γ :=
  match i with
  | 0 => ymGhost 1 * ymGhost 2
  | 1 => ymGhost 2 * ymGhost 0
  | 2 => ymGhost 0 * ymGhost 1

private lemma ymGhost_mul_ymGhost_swap {γ : Type*} (p q : Fin 3) :
    ymGhost (γ := γ) p * ymGhost q = -(ymGhost q * ymGhost p) := by
  simpa using IsSuperCommutative.mul_comm_koszul (ymGhost_mem_one (γ := γ) p)
    (ymGhost_mem_one q)

private lemma ymGhost_mul_self {γ : Type*} (p : Fin 3) :
    ymGhost (γ := γ) p * ymGhost p = 0 := by
  rw [← sq, ymGhost_sq]

private lemma ymBRST_ymGhost_eq_neg_ghostPair {γ : Type*} (a : Fin 3) :
    ymBRST (γ := γ) (ymGhost a) = -ghostPair a := by
  rw [ymBRST_ymGhost]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, su2StructConst_self, su2StructConst_eq_zero_left,
      su2StructConst_eq_zero_right, zero_smul, add_zero, zero_add,
      su2StructConst_120, su2StructConst_210, su2StructConst_201, su2StructConst_021,
      su2StructConst_012, su2StructConst_102, one_smul, neg_smul, ghostPair]
  · rw [ymGhost_mul_ymGhost_swap 2 1, neg_neg, ← two_smul ℝ, smul_smul,
      show (-1 / 2 : ℝ) * (2 : ℝ) = -1 by norm_num, neg_one_smul]
  · rw [ymGhost_mul_ymGhost_swap 0 2, neg_neg, ← two_smul ℝ, smul_smul,
      show (-1 / 2 : ℝ) * (2 : ℝ) = -1 by norm_num, neg_one_smul]
  · rw [ymGhost_mul_ymGhost_swap 1 0, neg_neg, ← two_smul ℝ, smul_smul,
      show (-1 / 2 : ℝ) * (2 : ℝ) = -1 by norm_num, neg_one_smul]

private lemma ymGhost_mul_ghostPair_eq_zero {γ : Type*} {a b : Fin 3} (h : a ≠ b) :
    ymGhost (γ := γ) a * ghostPair b = 0 := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    simp only [ghostPair]
  · exact absurd rfl h
  · rw [← mul_assoc, ymGhost_mul_ymGhost_swap 0 2, neg_mul, mul_assoc, ymGhost_mul_self,
      mul_zero, neg_zero]
  · rw [← mul_assoc, ymGhost_mul_self, zero_mul]
  · rw [← mul_assoc, ymGhost_mul_self, zero_mul]
  · exact absurd rfl h
  · rw [← mul_assoc, ymGhost_mul_ymGhost_swap 1 0, neg_mul, mul_assoc, ymGhost_mul_self,
      mul_zero, neg_zero]
  · rw [← mul_assoc, ymGhost_mul_ymGhost_swap 2 1, neg_mul, mul_assoc, ymGhost_mul_self,
      mul_zero, neg_zero]
  · rw [← mul_assoc, ymGhost_mul_self, zero_mul]
  · exact absurd rfl h

private lemma ghostPair_mul_ymGhost_eq_zero {γ : Type*} {a b : Fin 3} (h : a ≠ b) :
    ghostPair (γ := γ) a * ymGhost b = 0 := by
  have hcomm (p q : Fin 3) : (ymGhost (γ := γ) p * ymGhost q) * ymGhost b =
      ymGhost b * (ymGhost p * ymGhost q) :=
    (commute_of_mem_zero (odd_mul_odd_mem_zero (ymGhost_mem_one p) (ymGhost_mem_one q))
      (ymGhost b)).eq
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [ghostPair] <;> rw [hcomm] <;> exact ymGhost_mul_ghostPair_eq_zero h.symm

/-- Nilpotency `s²(c^a) = 0` on basic ghost fields. -/
theorem ymBRST_ymBRST_ymGhost {γ : Type*} (a : Fin 3) :
    ymBRST (γ := γ) (ymBRST (ymGhost a)) = 0 := by
  rw [ymBRST_ymGhost_eq_neg_ghostPair, map_neg, neg_eq_zero]
  have hleib (p q : Fin 3) :
      ymBRST (γ := γ) (ymGhost p * ymGhost q) =
        (-ghostPair p) * ymGhost q - ymGhost p * (-ghostPair q) := by
    rw [isSuperderivation_ymBRST.leibniz (ymGhost_mem_one p) (ymGhost q),
      ymBRST_ymGhost_eq_neg_ghostPair, ymBRST_ymGhost_eq_neg_ghostPair, koszulSign_one_one,
      Units.neg_smul, one_smul, sub_eq_add_neg]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp only [ghostPair]
  · rw [hleib 1 2, neg_mul, ghostPair_mul_ymGhost_eq_zero (a := 1) (b := 2) (by decide),
      neg_zero, mul_neg, ymGhost_mul_ghostPair_eq_zero (a := 1) (b := 2) (by decide),
      neg_zero, sub_self]
  · rw [hleib 2 0, neg_mul, ghostPair_mul_ymGhost_eq_zero (a := 2) (b := 0) (by decide),
      neg_zero, mul_neg, ymGhost_mul_ghostPair_eq_zero (a := 2) (b := 0) (by decide),
      neg_zero, sub_self]
  · rw [hleib 0 1, neg_mul, ghostPair_mul_ymGhost_eq_zero (a := 0) (b := 1) (by decide),
      neg_zero, mul_neg, ymGhost_mul_ghostPair_eq_zero (a := 0) (b := 1) (by decide),
      neg_zero, sub_self]

private lemma ymCovDerivGhost_eq {γ : Type*} (μ : Fin 4) (a : Fin 3) :
    ymCovDerivGhost (γ := γ) μ a =
      match a with
      | 0 => ymPDeriv μ (ymGhost 0) + ymGauge 1 μ * ymGhost 2 - ymGauge 2 μ * ymGhost 1
      | 1 => ymPDeriv μ (ymGhost 1) + ymGauge 2 μ * ymGhost 0 - ymGauge 0 μ * ymGhost 2
      | 2 => ymPDeriv μ (ymGhost 2) + ymGauge 0 μ * ymGhost 1 - ymGauge 1 μ * ymGhost 0 := by
  rw [ymCovDerivGhost_def]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three, su2StructConst_120, su2StructConst_210,
      su2StructConst_201, su2StructConst_021, su2StructConst_012, su2StructConst_102,
      sub_eq_add_neg] <;> abel

private lemma ymPDeriv_ymGhost_mul_swap {γ : Type*} (μ : Fin 4) (p q : Fin 3) :
    ymGhost (γ := γ) p * ymPDeriv μ (ymGhost q) = -(ymPDeriv μ (ymGhost q) * ymGhost p) := by
  simpa using IsSuperCommutative.mul_comm_koszul (ymGhost_mem_one (γ := γ) p)
    ((isSuperderivation_ymPDeriv μ).map_mem (ymGhost_mem_one q))

private lemma ymGauge_mul_ymGhost_mul {γ : Type*} (p : Fin 3) (μ : Fin 4) (q d : Fin 3) :
    (ymGauge (γ := γ) p μ * ymGhost q) * ymGhost d = ymGauge p μ * (ymGhost q * ymGhost d) :=
  mul_assoc _ _ _

/-- Nilpotency `s²(A^a_μ) = 0` on basic gauge fields. -/
theorem ymBRST_ymBRST_ymGauge {γ : Type*} (a : Fin 3) (μ : Fin 4) :
    ymBRST (γ := γ) (ymBRST (ymGauge a μ)) = 0 := by
  rw [ymBRST_ymGauge, ymCovDerivGhost_eq]
  have hterm (b d : Fin 3) :
      ymBRST (γ := γ) (ymGauge b μ * ymGhost d) =
        ymCovDerivGhost μ b * ymGhost d + ymGauge b μ * (-ghostPair d) := by
    rw [isSuperderivation_ymBRST.leibniz (ymGauge_mem_zero b μ) (ymGhost d),
      ymBRST_ymGauge, ymBRST_ymGhost_eq_neg_ghostPair, koszulSign_zero_right, one_smul]
  have hp : ∀ c : Fin 3,
      ymBRST (γ := γ) (ymPDeriv μ (ymGhost c)) =
        match c with
        | 0 => -(ymPDeriv μ (ymGhost 1) * ymGhost 2 - ymPDeriv μ (ymGhost 2) * ymGhost 1)
        | 1 => -(ymPDeriv μ (ymGhost 2) * ymGhost 0 - ymPDeriv μ (ymGhost 0) * ymGhost 2)
        | 2 => -(ymPDeriv μ (ymGhost 0) * ymGhost 1 - ymPDeriv μ (ymGhost 1) * ymGhost 0) := by
    intro c
    rw [ymBRST_ymPDeriv, ymBRST_ymGhost_eq_neg_ghostPair, map_neg]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      simp only [ghostPair, (isEvenSuperderivation_ymPDeriv μ).leibniz] <;>
      rw [ymPDeriv_ymGhost_mul_swap] <;>
      rw [sub_eq_add_neg]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [map_sub, map_add, hterm, hp, ymCovDerivGhost_eq, add_mul, sub_mul,
      ymGauge_mul_ymGhost_mul, ghostPair, mul_neg, mul_zero, ymGhost_mul_self]
  · rw [ymGhost_mul_ymGhost_swap 0 2, mul_neg]
    abel
  · rw [ymGhost_mul_ymGhost_swap 1 0, mul_neg]
    abel
  · rw [ymGhost_mul_ymGhost_swap 2 1, mul_neg]
    abel

/-- Nilpotency `s ∘ s = 0` on all of `YangMillsAlgebra γ`. -/
theorem ymBRST_comp_ymBRST {γ : Type*} :
    ymBRST (γ := γ) ∘ₗ ymBRST = 0 := by
  refine semiFreeSuperderivation_odd_sq_eq_zero isSuperderivation_ymBRST ?_ ?_
  · rintro (⟨a, μ, α⟩ | ⟨a, α⟩)
    · rw [← ymGaugeDeriv_def, ymBRST_ymGaugeDeriv, ymBRST_ymIterPDeriv, ← ymBRST_ymGauge,
        ymBRST_ymBRST_ymGauge, map_zero]
    · rw [← ymAuxDeriv_def, ymBRST_ymAuxDeriv, map_zero]
  · rintro (⟨a, α⟩ | ⟨a, α⟩ | ⟨idx⟩)
    · rw [← ymGhostDeriv_def, ymBRST_ymGhostDeriv, ymBRST_ymIterPDeriv, ← ymBRST_ymGhost,
        ymBRST_ymBRST_ymGhost, map_zero]
    · rw [← ymAntighostDeriv_def, ymBRST_ymAntighostDeriv, ymBRST_ymAuxDeriv]
    · rw [← ymGrassmann_def, ymBRST_ymGrassmann, map_zero]

/-- Pointwise nilpotency `s(s(x)) = 0` on `YangMillsAlgebra γ`. -/
@[simp, grind =]
theorem ymBRST_ymBRST {γ : Type*} (x : YangMillsAlgebra γ) :
    ymBRST (ymBRST x) = 0 :=
  LinearMap.congr_fun ymBRST_comp_ymBRST x

/-- `(YangMillsAlgebra γ, ymBRST)` is a supercommutative differential graded algebra (`s² = 0`). -/
theorem isSuperDGAlgebra_ymBRST {γ : Type*} :
    IsSuperDGAlgebra (ymGrading γ) (ymBRST (γ := γ)) :=
  ⟨isSuperderivation_ymBRST, ymBRST_comp_ymBRST⟩

end Nilpotency

end BRSTDerivation

/-! ### 3. Even BRST Variation `δ = ξ₀ s`, Errata Witnesses, and Transposed Poisson Bracket -/

section BRSTVariation

/-- Odd-parameterized even BRST variation `δ = ξ₀ · s` on `YangMillsAlgebra γ`. -/
noncomputable def ymBRSTVariation {γ : Type*} (ξ₀ : γ) :
    YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ :=
  (LinearMap.mulLeft ℝ (ymGrassmann ξ₀)).comp ymBRST

/-- Definitional unfolding of `ymBRSTVariation`. -/
theorem ymBRSTVariation_def {γ : Type*} (ξ₀ : γ) :
    ymBRSTVariation ξ₀ = (LinearMap.mulLeft ℝ (ymGrassmann ξ₀)).comp ymBRST := by rfl

/-- Pointwise evaluation `δ(x) = ξ₀ * s(x)` of `ymBRSTVariation`. -/
@[simp, grind =]
theorem ymBRSTVariation_apply {γ : Type*} (ξ₀ : γ) (x : YangMillsAlgebra γ) :
    ymBRSTVariation ξ₀ x = ymGrassmann ξ₀ * ymBRST x := by rfl

/-- Eq. `(9)` for the gauge field: `δ A^a_μ = ξ₀ D_μ c^a`. -/
theorem ymBRSTVariation_ymGauge {γ : Type*} (ξ₀ : γ) (a : Fin 3) (μ : Fin 4) :
    ymBRSTVariation ξ₀ (ymGauge a μ) = ymGrassmann ξ₀ * ymCovDerivGhost μ a := by
  rw [ymBRSTVariation_apply, ymBRST_ymGauge]

/-- Eq. `(9)` for the ghost field: `δ c^a = -1/2 K^a_{bd} ξ₀ c^b c^d`. -/
theorem ymBRSTVariation_ymGhost {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymBRSTVariation ξ₀ (ymGhost a) =
      (-1 / 2 : ℝ) •
        ∑ b : Fin 3, ∑ d : Fin 3,
          su2StructConst a b d • (ymGrassmann ξ₀ * ymGhost b * ymGhost d) := by
  rw [ymBRSTVariation_apply, ymBRST_ymGhost, mul_smul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_smul_comm, mul_assoc]

/-- Eq. `(9)` for the antighost field: `δ \bar c^a = ξ₀ b^a`. -/
theorem ymBRSTVariation_ymAntighost {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymBRSTVariation ξ₀ (ymAntighost a) = ymGrassmann ξ₀ * ymAux a := by
  rw [ymBRSTVariation_apply, ymBRST_ymAntighost]

/-- Auxiliary field invariance: `δ b^a = 0`. -/
theorem ymBRSTVariation_ymAux {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymBRSTVariation ξ₀ (ymAux a) = 0 := by
  rw [ymBRSTVariation_apply, ymBRST_ymAux, mul_zero]

/-- Grassmann parameter invariance: `δ ξ_idx = 0`. -/
theorem ymBRSTVariation_ymGrassmann {γ : Type*} (ξ₀ idx : γ) :
    ymBRSTVariation ξ₀ (ymGrassmann idx) = 0 := by
  rw [ymBRSTVariation_apply, ymBRST_ymGrassmann, mul_zero]

/-- The even BRST variation `δ = ξ₀ s` commutes with spacetime partial derivatives `∂_μ`. -/
theorem ymBRSTVariation_comp_ymPDeriv {γ : Type*} (ξ₀ : γ) (μ : Fin 4) :
    ymBRSTVariation ξ₀ ∘ₗ ymPDeriv μ = ymPDeriv μ ∘ₗ ymBRSTVariation ξ₀ := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ymBRSTVariation_apply, ymBRST_ymPDeriv,
    ymBRSTVariation_apply, (isEvenSuperderivation_ymPDeriv μ).leibniz, ymPDeriv_ymGrassmann,
    zero_mul, zero_add]

/-- Graded anticommutation of `s` with left multiplication by a Grassmann generator `ξ_idx`:
`s(ξ_idx * φ) = -(ξ_idx * s(φ))`, correcting the claim `s ξ = ξ s` in `main.tex:258`. -/
theorem ymBRST_mul_ymGrassmann {γ : Type*} (idx : γ) (φ : YangMillsAlgebra γ) :
    ymBRST (ymGrassmann idx * φ) = -(ymGrassmann idx * ymBRST φ) := by
  rw [isSuperderivation_ymBRST.leibniz (ymGrassmann_mem_one idx) φ, ymBRST_ymGrassmann,
    zero_mul, zero_add, koszulSign_one_one, Units.neg_smul, one_smul]

/-- `ymBRSTVariation ξ₀` is an even superderivation of `YangMillsAlgebra γ`. -/
theorem isEvenSuperderivation_ymBRSTVariation {γ : Type*} (ξ₀ : γ) :
    IsEvenSuperderivation (ymGrading γ) (ymBRSTVariation (γ := γ) ξ₀) := by
  refine isEvenSuperderivation_iff_isSuperderivation_zero.mpr <|
    isSuperderivation_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_,
      fun k a ha b ↦ ?_⟩
  · have hmem : ymGrassmann ξ₀ * ymBRST x ∈ ymGrading γ (1 + (k + 1)) :=
      SetLike.mul_mem_graded (ymGrassmann_mem_one ξ₀) (isSuperderivation_ymBRST.map_mem hx)
    rw [add_left_comm, show (1 : ZMod 2) + 1 = 0 by decide, add_zero] at hmem
    rwa [ymBRSTVariation_apply, add_zero]
  · simp only [ymBRSTVariation_apply, koszulSign_zero_left, one_smul]
    rw [isSuperderivation_ymBRST.leibniz ha b, mul_add, mul_assoc, mul_smul_comm]
    have hcomm : ymGrassmann ξ₀ * a = koszulSign 1 k • (a * ymGrassmann ξ₀) :=
      IsSuperCommutative.mul_comm_koszul (ymGrassmann_mem_one ξ₀) ha
    rw [← mul_assoc (ymGrassmann ξ₀) a, hcomm, smul_mul_assoc, smul_smul, koszulSign_mul_self,
      one_smul, mul_assoc]

/-- `ymBRSTVariation ξ₀` is a parity-`0` `Superalgebra.IsSuperderivation`. -/
theorem isSuperderivation_ymBRSTVariation {γ : Type*} (ξ₀ : γ) :
    IsSuperderivation (ymGrading γ) 0 (ymBRSTVariation (γ := γ) ξ₀) :=
  isEvenSuperderivation_iff_isSuperderivation_zero.mp (isEvenSuperderivation_ymBRSTVariation ξ₀)

/-- Nilpotency `δ ∘ δ = 0` of the even BRST variation. -/
theorem ymBRSTVariation_comp_self {γ : Type*} (ξ₀ : γ) :
    ymBRSTVariation ξ₀ ∘ₗ ymBRSTVariation ξ₀ = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp [ymBRSTVariation_apply, ymBRST_mul_ymGrassmann]

/-- Pointwise nilpotency `δ(δ(x)) = 0` of the even BRST variation. -/
theorem ymBRSTVariation_ymBRSTVariation {γ : Type*} (ξ₀ : γ) (x : YangMillsAlgebra γ) :
    ymBRSTVariation ξ₀ (ymBRSTVariation ξ₀ x) = 0 :=
  LinearMap.congr_fun (ymBRSTVariation_comp_self ξ₀) x

section NonvanishingEngine

private noncomputable def ymOddContract {γ : Type*} [DecidableEq (YMOddGen γ)]
    (j : YMOddGen γ) : YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ :=
  semiFreeSuperderivation 1 (fun _ ↦ 0) (fun k ↦ if k = j then 1 else 0)
    (fun _ ↦ zero_mem _) fun k ↦ by
      split_ifs
      · exact SetLike.one_mem_graded (ymGrading γ)
      · exact zero_mem _

private noncomputable def ymUnitEval {γ : Type*} : YangMillsAlgebra γ →ₐ[ℝ] ℝ :=
  semiFreeEval (fun _ : YMEvenGen ↦ (1 : ℝ))

private lemma ymUnitEval_ymOddContract_oddGen_mul {γ : Type*} [DecidableEq (YMOddGen γ)]
    (j : YMOddGen γ) (y : YangMillsAlgebra γ) :
    ymUnitEval (ymOddContract j (oddGen j * y)) = ymUnitEval y := by
  have hD : IsSuperderivation (ymGrading γ) 1 (ymOddContract j) :=
    isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
  rw [hD.leibniz (oddGen_mem_one j) y, ymOddContract, semiFreeSuperderivation_oddGen,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, koszulSign_one_one, Units.neg_smul,
    one_smul, ymUnitEval, map_add, map_neg, map_mul, semiFreeEval_oddGen, zero_mul, neg_zero,
    add_zero]

private lemma ymUnitEval_ymOddContract_oddGen_mul_of_ne {γ : Type*} [DecidableEq (YMOddGen γ)]
    {j₁ j₂ : YMOddGen γ} (hne : j₁ ≠ j₂) (y : YangMillsAlgebra γ) :
    ymUnitEval (ymOddContract j₂ (oddGen j₁ * y)) = 0 := by
  have hD : IsSuperderivation (ymGrading γ) 1 (ymOddContract j₂) :=
    isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
  rw [hD.leibniz (oddGen_mem_one j₁) y, ymOddContract, semiFreeSuperderivation_oddGen,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul, zero_add, koszulSign_one_one,
    Units.neg_smul, one_smul, ymUnitEval, map_neg, map_mul, semiFreeEval_oddGen, zero_mul,
    neg_zero]

private lemma grassmann_mul_aux_ne_zero {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymGrassmann ξ₀ * ymAux a ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (fun x ↦ ymUnitEval (ymOddContract (.grassmann ξ₀) x)) h
  rw [ymGrassmann_def, ymUnitEval_ymOddContract_oddGen_mul, map_zero, map_zero, ymUnitEval,
    ymAux_def, ymAuxDeriv_def, semiFreeEval_evenGen] at h0
  exact one_ne_zero h0

private lemma grassmann_mul_aux_mul_aux_ne_zero {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymGrassmann ξ₀ * ymAux a * ymAux a ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (fun x ↦ ymUnitEval (ymOddContract (.grassmann ξ₀) x)) h
  rw [mul_assoc, ymGrassmann_def, ymUnitEval_ymOddContract_oddGen_mul, map_zero, map_zero,
    ymUnitEval, map_mul, ymAux_def, ymAuxDeriv_def, semiFreeEval_evenGen, one_mul] at h0
  exact one_ne_zero h0

end NonvanishingEngine

/-- Counterexample refuting `s ξ = ξ s` (`main.tex:258`) on `ξ₀ * \bar c^a`. -/
theorem ymBRST_grassmann_comm_counterexample {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymBRST (ymGrassmann ξ₀ * ymAntighost a) = -(ymGrassmann ξ₀ * ymAux a) ∧
      ymGrassmann ξ₀ * ymBRST (ymAntighost a) = ymGrassmann ξ₀ * ymAux a ∧
      ymBRST (ymGrassmann ξ₀ * ymAntighost a) ≠ ymGrassmann ξ₀ * ymBRST (ymAntighost a) := by
  have h1 : ymBRST (ymGrassmann ξ₀ * ymAntighost a) = -(ymGrassmann ξ₀ * ymAux a) := by
    rw [ymBRST_mul_ymGrassmann, ymBRST_ymAntighost]
  have h2 : ymGrassmann ξ₀ * ymBRST (ymAntighost a) = ymGrassmann ξ₀ * ymAux a := by
    rw [ymBRST_ymAntighost]
  refine ⟨h1, h2, fun heq ↦ grassmann_mul_aux_ne_zero ξ₀ a ?_⟩
  rw [h1, h2, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq
  exact smul_eq_zero.mp heq |>.resolve_left (by norm_num)

/-- Literally substituting `δ` for `s` inside `ξ₀(⋯)` on the right-hand side of `main.tex:260`
always evaluates to `0` for every homogeneous `φ ∈ ymGrading γ k` because `ξ₀² = 0`. -/
theorem ymBRSTVariation_line260_rhs_eq_zero {γ : Type*} (ξ₀ : γ) {k : ZMod 2}
    {φ : YangMillsAlgebra γ} (hφ : φ ∈ ymGrading γ k) (ψ : YangMillsAlgebra γ) :
    ymGrassmann ξ₀ *
        (ymBRSTVariation ξ₀ φ * ψ + koszulSign 1 k • (φ * ymBRSTVariation ξ₀ ψ)) = 0 := by
  simp only [ymBRSTVariation_apply, mul_add, mul_smul_comm]
  have h1 : ymGrassmann ξ₀ * (ymGrassmann ξ₀ * ymBRST φ * ψ) = 0 := by
    rw [← mul_assoc (ymGrassmann ξ₀), ← mul_assoc, ← sq, ymGrassmann_sq, zero_mul, zero_mul]
  have h2 : ymGrassmann ξ₀ * (φ * (ymGrassmann ξ₀ * ymBRST ψ)) = 0 := by
    have hcomm := IsSuperCommutative.mul_comm_koszul (ymGrassmann_mem_one ξ₀) hφ
    rw [← mul_assoc (ymGrassmann ξ₀) φ, hcomm, smul_mul_assoc, mul_assoc φ (ymGrassmann ξ₀),
      ← mul_assoc (ymGrassmann ξ₀), ← sq, ymGrassmann_sq, zero_mul, mul_zero, smul_zero]
  rw [h1, h2, smul_zero, add_zero]

/-- Counterexample witnessing the typographical substitution of `δ` for `s` on `main.tex:260`:
the literal RHS vanishes on `(\bar c^a, b^a)`, whereas `δ(\bar c^a b^a) = ξ₀ (b^a)^2 ≠ 0`. -/
theorem ymBRSTVariation_line260_typo_counterexample {γ : Type*} (ξ₀ : γ) (a : Fin 3) :
    ymGrassmann ξ₀ *
        (ymBRSTVariation ξ₀ (ymAntighost a) * ymAux a +
          koszulSign 1 1 • (ymAntighost a * ymBRSTVariation ξ₀ (ymAux a))) = 0 ∧
      ymBRSTVariation ξ₀ (ymAntighost a * ymAux a) = ymGrassmann ξ₀ * ymAux a * ymAux a ∧
      ymGrassmann ξ₀ *
        (ymBRSTVariation ξ₀ (ymAntighost a) * ymAux a +
          koszulSign 1 1 • (ymAntighost a * ymBRSTVariation ξ₀ (ymAux a))) ≠
        ymBRSTVariation ξ₀ (ymAntighost a * ymAux a) := by
  have hzero := ymBRSTVariation_line260_rhs_eq_zero ξ₀ (ymAntighost_mem_one a) (ymAux a)
  have hval : ymBRSTVariation ξ₀ (ymAntighost a * ymAux a) =
      ymGrassmann ξ₀ * ymAux a * ymAux a := by
    rw [(isEvenSuperderivation_ymBRSTVariation ξ₀).leibniz, ymBRSTVariation_ymAntighost,
      ymBRSTVariation_ymAux, mul_zero, add_zero]
  refine ⟨hzero, hval, fun h ↦ grassmann_mul_aux_mul_aux_ne_zero ξ₀ a ?_⟩
  rw [hzero, hval] at h
  exact h.symm

/-- `LieSuperalgebra` structure on `YangMillsAlgebra γ` induced by the even BRST derivation
`δ = ymBRSTVariation ξ₀`. -/
@[instance_reducible]
noncomputable def lieSuperalgebraOfYangMillsBRST {γ : Type*} (ξ₀ : γ) :
    LieSuperalgebra ℝ (ymGrading γ) :=
  lieSuperalgebraOfEvenDerivation (isEvenSuperderivation_ymBRSTVariation ξ₀)

/-- Underlying bracket formula `[Φ, Ψ]_δ = Φ * δ(Ψ) - δ(Φ) * Ψ` of
`lieSuperalgebraOfYangMillsBRST ξ₀`. -/
theorem lieSuperalgebraOfYangMillsBRST_bracket {γ : Type*} (ξ₀ : γ) :
    @LieSuperalgebra.bracket ℝ (YangMillsAlgebra γ) _ _ _ (ymGrading γ) _
        (lieSuperalgebraOfYangMillsBRST ξ₀) =
      derivationSuperbracket (ymBRSTVariation ξ₀) := by
  rw [lieSuperalgebraOfYangMillsBRST, lieSuperalgebraOfEvenDerivation_bracket]

/-- Koszul-signed evaluation of the Yang–Mills BRST bracket on homogeneous fields (Eq. `(12)`). -/
theorem lieSuperalgebraOfYangMillsBRST_bracket_apply_of_mem {γ : Type*} (ξ₀ : γ)
    {i j : ZMod 2} {Φ Ψ : YangMillsAlgebra γ}
    (hΦ : Φ ∈ ymGrading γ i) (hΨ : Ψ ∈ ymGrading γ j) :
    @LieSuperalgebra.bracket ℝ (YangMillsAlgebra γ) _ _ _ (ymGrading γ) _
        (lieSuperalgebraOfYangMillsBRST ξ₀) Φ Ψ =
      Φ * ymBRSTVariation ξ₀ Ψ - koszulSign i j • (Ψ * ymBRSTVariation ξ₀ Φ) := by
  rw [lieSuperalgebraOfYangMillsBRST_bracket]
  exact derivationSuperbracket_apply_of_mem (isEvenSuperderivation_ymBRSTVariation ξ₀) hΦ hΨ

/-- **Transposed Poisson superalgebra of Yang–Mills fields (`main.tex:264-269`)**:
`YangMillsAlgebra γ` equipped with the even BRST variation `δ = ymBRSTVariation ξ₀` and the
graded Lie bracket `[Φ, Ψ]_δ` is a transposed Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_yangMillsBRST {γ : Type*} (ξ₀ : γ) :
    @IsTransposedPoissonSuperalgebra ℝ (YangMillsAlgebra γ) _ _ _ _ _ (ymGrading γ) _ _ _
      (lieSuperalgebraOfYangMillsBRST ξ₀) :=
  isTransposedPoissonSuperalgebra_of_evenDerivation (isEvenSuperderivation_ymBRSTVariation ξ₀)

/-- Concrete non-vacuity witness on `γ = Bool` (`ξ₀ = false`, `η = true`): `ymBRSTVariation false`
and its induced transposed Poisson superbracket `derivationSuperbracket (ymBRSTVariation false)`
are genuinely nontrivial on even-odd and odd-odd generator pairs. -/
theorem yangMillsBRST_nontrivial :
    derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymAux 0) (ymAntighost 0) =
        ymAux 0 * ymGrassmann false * ymAux 0 ∧
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymAux 0) (ymAntighost 0) ≠ 0 ∧
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGauge 0 0) (ymAntighost 0) ≠
        0 ∧
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGrassmann true)
          (ymAntighost 0) =
        ymGrassmann true * ymGrassmann false * ymAux 0 ∧
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGrassmann true)
          (ymAntighost 0) ≠
        0 ∧
      ymBRSTVariation (γ := Bool) false (ymGauge 0 0) ≠ 0 := by
  have haux :
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymAux 0) (ymAntighost 0) =
        ymAux 0 * ymGrassmann false * ymAux 0 := by
    rw [derivationSuperbracket_apply, ymBRSTVariation_ymAntighost, ymBRSTVariation_ymAux,
      zero_mul, sub_zero, mul_assoc]
  have haux_ne :
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymAux 0) (ymAntighost 0) ≠ 0 := by
    rw [haux, (commute_of_mem_zero (ymAux_mem_zero (γ := Bool) 0) (ymGrassmann false)).eq]
    exact grassmann_mul_aux_mul_aux_ne_zero false 0
  have hgauge_br_ne :
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGauge 0 0) (ymAntighost 0) ≠
        0 := by
    intro h
    have h0 := congrArg (fun x ↦ ymUnitEval (ymOddContract (.grassmann false) x)) h
    rw [derivationSuperbracket_apply, ymBRSTVariation_ymAntighost, ymBRSTVariation_ymGauge,
      ← mul_assoc (ymGauge 0 0),
      (commute_of_mem_zero (ymGauge_mem_zero (γ := Bool) 0 0) (ymGrassmann false)).eq,
      mul_assoc (ymGrassmann false) (ymGauge 0 0) (ymAux 0),
      mul_assoc (ymGrassmann false) (ymCovDerivGhost 0 0) (ymAntighost 0),
      map_sub, map_sub, ymGrassmann_def, ymUnitEval_ymOddContract_oddGen_mul,
      ymUnitEval_ymOddContract_oddGen_mul] at h0
    simp only [ymUnitEval, map_mul, ymGauge_def, ymGaugeDeriv_def, ymAux_def, ymAuxDeriv_def,
      semiFreeEval_evenGen, one_mul, map_zero] at h0
    rw [semiFreeEval_eq_zero_of_mem_one _ (ymCovDerivGhost_mem_one 0 0), zero_mul, sub_zero] at h0
    exact one_ne_zero h0
  have hgrass :
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGrassmann true)
          (ymAntighost 0) =
        ymGrassmann true * ymGrassmann false * ymAux 0 := by
    rw [derivationSuperbracket_apply, ymBRSTVariation_ymAntighost, ymBRSTVariation_ymGrassmann,
      zero_mul, sub_zero, mul_assoc]
  have hgrass_ne :
      derivationSuperbracket (ymBRSTVariation (γ := Bool) false) (ymGrassmann true)
          (ymAntighost 0) ≠
        0 := by
    rw [hgrass]
    intro h
    have hstep :
        ymOddContract (.grassmann true)
            (oddGen (.grassmann true) * (oddGen (.grassmann false) * ymAux (γ := Bool) 0)) =
          oddGen (.grassmann false) * ymAux 0 -
            oddGen (.grassmann true) *
              ymOddContract (.grassmann true) (oddGen (.grassmann false) * ymAux 0) := by
      have hDt : IsSuperderivation (ymGrading Bool) 1 (ymOddContract (.grassmann true)) :=
        isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
      rw [hDt.leibniz (oddGen_mem_one (.grassmann true)), ymOddContract,
        semiFreeSuperderivation_oddGen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
        koszulSign_one_one, Units.neg_smul, one_smul, sub_eq_add_neg]
    have h0 := congrArg
      (fun x ↦ ymUnitEval (ymOddContract (.grassmann false) (ymOddContract (.grassmann true) x))) h
    rw [mul_assoc, ymGrassmann_def, ymGrassmann_def, hstep, map_sub, map_sub,
      ymUnitEval_ymOddContract_oddGen_mul,
      ymUnitEval_ymOddContract_oddGen_mul_of_ne (by rintro ⟨⟩), sub_zero, ymUnitEval,
      ymAux_def, ymAuxDeriv_def, semiFreeEval_evenGen, map_zero, map_zero, map_zero] at h0
    exact one_ne_zero h0
  have hgauge_ne : ymBRSTVariation (γ := Bool) false (ymGauge 0 0) ≠ 0 := by
    intro h
    have h0 := congrArg
      (fun x ↦ ymUnitEval
        (ymOddContract (.ghost 0 (Pi.single 0 1)) (ymOddContract (.grassmann false) x))) h
    rw [ymBRSTVariation_ymGauge, ymGrassmann_def] at h0
    have hstep :
        ymOddContract (.grassmann false)
            (oddGen (.grassmann false) * ymCovDerivGhost (γ := Bool) 0 0) =
          ymCovDerivGhost 0 0 -
            oddGen (.grassmann false) *
              ymOddContract (.grassmann false) (ymCovDerivGhost 0 0) := by
      have hDf : IsSuperderivation (ymGrading Bool) 1 (ymOddContract (.grassmann false)) :=
        isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
      rw [hDf.leibniz (oddGen_mem_one (.grassmann false)), ymOddContract,
        semiFreeSuperderivation_oddGen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
        koszulSign_one_one, Units.neg_smul, one_smul, sub_eq_add_neg]
    have hD0 : IsSuperderivation (ymGrading Bool) 1
        (ymOddContract (.ghost 0 (Pi.single 0 1) : YMOddGen Bool)) :=
      isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
    have hcov :
        ymOddContract (.ghost 0 (Pi.single 0 1) : YMOddGen Bool)
            (ymCovDerivGhost (γ := Bool) 0 0) = 1 := by
      rw [ymCovDerivGhost_def, map_add, ymPDeriv_ymGhost, ymGhostDeriv_def]
      have hsum :
          ymOddContract (.ghost 0 (Pi.single 0 1) : YMOddGen Bool)
              (∑ b : Fin 3, ∑ d : Fin 3,
                su2StructConst 0 b d • (ymGauge (γ := Bool) b 0 * ymGhost d)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [map_smul, hD0.leibniz (ymGauge_mem_zero b 0) (ymGhost d), ymOddContract,
          ymGauge_def, ymGaugeDeriv_def, semiFreeSuperderivation_evenGen, zero_mul, zero_add,
          ymGhost_def, ymGhostDeriv_def, semiFreeSuperderivation_oddGen,
          ite_eq_right_iff.mpr (fun heq ↦ by
            injection heq with _ hpi
            have hpi0 := congrFun hpi 0
            simp at hpi0),
          mul_zero, smul_zero, smul_zero]
      rw [hsum, add_zero, ymOddContract, semiFreeSuperderivation_oddGen,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hstep, map_sub, map_sub,
      ymUnitEval_ymOddContract_oddGen_mul_of_ne (by rintro ⟨⟩), sub_zero, hcov,
      map_one, map_zero, map_zero, map_zero] at h0
    exact one_ne_zero h0
  exact ⟨haux, haux_ne, hgauge_br_ne, hgrass, hgrass_ne, hgauge_ne⟩

end BRSTVariation

end Papers.arxiv_2311_02604
