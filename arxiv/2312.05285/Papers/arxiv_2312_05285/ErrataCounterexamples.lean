module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Ajebbar, Elhoucien Elqorachi, "A
   generalization of the Cosine-Sine functional equation on a semigroup", arXiv:2312.05285 (v1),
   https://arxiv.org/abs/2312.05285. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05285.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for the Generalized Cosine–Sine Equation

Formalizes concrete counterexamples on genuine semigroups equipped with involutive automorphisms
showing why each repair recorded in `README.md#formalization-notes` is necessary for the
statements of Theorems 4.2 and 4.3 in Omar Ajebbar and Elhoucien Elqorachi, *A generalization of
the Cosine-Sine functional equation on a semigroup*, `arXiv:2312.05285v1`.

## Main declarations

- `Papers.arxiv_2312_05285.erratum_thm_4_2_A_half_factor`:
  counterexample showing that the un-repaired formula
  `h = (λ / (λ^2 - 2μ)) (m + m^*) - ρ (m - m^*) + η k` in Theorem 4.2(A) violates
  `IsGenCosineSine` due to the missing factor `1 / 2` on the first term.
- `Papers.arxiv_2312_05285.erratum_thm_4_2_A_m_nonzero`:
  counterexample showing that omitting `m ≠ 0` in Theorem 4.2(A)(i) permits `m = 0, k = 0`, which
  yields `f = g = h = 0` and violates `f^e(S^2) ≠ {0}`.
- `Papers.arxiv_2312_05285.erratum_thm_4_2_D_involution`:
  counterexample showing that requiring `ψ` to be of type `(χ, σ, φ)`-cosine–sine rather than
  `(χ, φ)`-cosine–sine in Theorem 4.2(D) produces triples violating `IsGenCosineSine`.
- `Papers.arxiv_2312_05285.erratum_thm_4_2_F_zero_additive`:
  counterexample showing that in Theorem 4.2(F), `φ` must be `0`-additive rather than `χ`-additive
  for a general `χ ≠ 0`.
- `Papers.arxiv_2312_05285.erratum_thm_4_3_C_relation`:
  counterexample showing that omitting the side condition `1 + a * b^2 = 0` on the constants
  `a, b` in Theorem 4.3(C) produces triples violating `IsGenCosineSine`.
- `Papers.arxiv_2312_05285.erratum_thm_4_3_F_even_restriction`:
  counterexample showing that restricting `Φ₀` and `Ψ₀` to be `σ`-even in Theorem 4.3(F) omits
  genuine solutions with `{f^e, h^e}` linearly independent arising from Case C of the proof.

## Source correspondence

- `A_generalization_of_cosine-sine.tex` (`arXiv:2312.05285v1`):
  - Theorem 4.2 (`\label{thm2}`, lines 331–355): `erratum_thm_4_2_A_half_factor`,
    `erratum_thm_4_2_A_m_nonzero`, `erratum_thm_4_2_D_involution`,
    `erratum_thm_4_2_F_zero_additive`.
  - Theorem 4.3 (`\label{thm3}`, lines 466–506): `erratum_thm_4_3_C_relation`,
    `erratum_thm_4_3_F_even_restriction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05285

section Helpers

/-- Swap automorphism `(a, b) ↦ (b, a)` on the additive semigroup `Multiplicative (ℕ × ℕ)`. -/
private def swapPairMulHom : Multiplicative (ℕ × ℕ) →ₙ* Multiplicative (ℕ × ℕ) where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rfl

private theorem swapPairMulHom_involutive : Function.Involutive swapPairMulHom := by
  intro x
  rfl

/-- Two complex-valued functions `u, v` taking dual basis values `(1, 0)` and `(0, 1)` at two
points `x₀, x₁` are `ℂ`-linearly independent. -/
private theorem linearIndependent_pair_of_basis_points {S : Type*} (u v : S → ℂ) (x₀ x₁ : S)
    (hu₀ : u x₀ = 1) (hv₀ : v x₀ = 0) (hu₁ : u x₁ = 0) (hv₁ : v x₁ = 1) :
    LinearIndependent ℂ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 = 0 := by
    have hx₀ := congrFun hc x₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hu₀, hv₀, mul_one, mul_zero, add_zero, Pi.zero_apply] at hx₀
    exact hx₀
  have h1 : c 1 = 0 := by
    have hx₁ := congrFun hc x₁
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hu₁, hv₁, mul_zero, mul_one, zero_add, Pi.zero_apply] at hx₁
    exact hx₁
  intro i
  fin_cases i <;> assumption

/-- A nilpotent semigroup on `ℤ⁴` with swap automorphism `(a, b, c, d) ↦ (b, a, d, c)`.
For `L(a, b, c, d) = a - b + c + d` and `P(u, v) = L(u) L(σ v)`, the product
`u * v = (P(u, v) + P(σ u, σ v), P(u, v) + P(σ u, σ v), P(u, v) - P(σ u, σ v),
-(P(u, v) - P(σ u, σ v)))` satisfies `L(u * v) = L(σ(u * v)) = 0`, making `NilpotentQuad` an
associative semigroup for which `σ` is an involutive automorphism. -/
private structure NilpotentQuad where
  x₁ : ℤ
  x₂ : ℤ
  x₃ : ℤ
  x₄ : ℤ

private def nilpotentQuadLin (u : NilpotentQuad) : ℤ :=
  u.x₁ - u.x₂ + u.x₃ + u.x₄

private def nilpotentQuadSwap (u : NilpotentQuad) : NilpotentQuad :=
  ⟨u.x₂, u.x₁, u.x₄, u.x₃⟩

private instance : Mul NilpotentQuad where
  mul u v :=
    let p := nilpotentQuadLin u * nilpotentQuadLin (nilpotentQuadSwap v)
    let q := nilpotentQuadLin (nilpotentQuadSwap u) * nilpotentQuadLin v
    ⟨p + q, p + q, p - q, -(p - q)⟩

private theorem nilpotentQuadLin_mul (u v : NilpotentQuad) :
    nilpotentQuadLin (u * v) = 0 := by
  dsimp only [HMul.hMul, Mul.mul, nilpotentQuadLin]
  ring

private theorem nilpotentQuadLin_swap_mul (u v : NilpotentQuad) :
    nilpotentQuadLin (nilpotentQuadSwap (u * v)) = 0 := by
  dsimp only [HMul.hMul, Mul.mul, nilpotentQuadSwap, nilpotentQuadLin]
  ring

private instance : Semigroup NilpotentQuad where
  mul_assoc u v w := by
    have h1 : (u * v) * w = ⟨0, 0, 0, 0⟩ := by
      change
        (⟨nilpotentQuadLin (u * v) * nilpotentQuadLin (nilpotentQuadSwap w) +
            nilpotentQuadLin (nilpotentQuadSwap (u * v)) * nilpotentQuadLin w,
          nilpotentQuadLin (u * v) * nilpotentQuadLin (nilpotentQuadSwap w) +
            nilpotentQuadLin (nilpotentQuadSwap (u * v)) * nilpotentQuadLin w,
          nilpotentQuadLin (u * v) * nilpotentQuadLin (nilpotentQuadSwap w) -
            nilpotentQuadLin (nilpotentQuadSwap (u * v)) * nilpotentQuadLin w,
          -(nilpotentQuadLin (u * v) * nilpotentQuadLin (nilpotentQuadSwap w) -
            nilpotentQuadLin (nilpotentQuadSwap (u * v)) * nilpotentQuadLin w)⟩ :
          NilpotentQuad) = ⟨0, 0, 0, 0⟩
      rw [nilpotentQuadLin_mul, nilpotentQuadLin_swap_mul]
      congr 1 <;> ring
    have h2 : u * (v * w) = ⟨0, 0, 0, 0⟩ := by
      change
        (⟨nilpotentQuadLin u * nilpotentQuadLin (nilpotentQuadSwap (v * w)) +
            nilpotentQuadLin (nilpotentQuadSwap u) * nilpotentQuadLin (v * w),
          nilpotentQuadLin u * nilpotentQuadLin (nilpotentQuadSwap (v * w)) +
            nilpotentQuadLin (nilpotentQuadSwap u) * nilpotentQuadLin (v * w),
          nilpotentQuadLin u * nilpotentQuadLin (nilpotentQuadSwap (v * w)) -
            nilpotentQuadLin (nilpotentQuadSwap u) * nilpotentQuadLin (v * w),
          -(nilpotentQuadLin u * nilpotentQuadLin (nilpotentQuadSwap (v * w)) -
            nilpotentQuadLin (nilpotentQuadSwap u) * nilpotentQuadLin (v * w))⟩ :
          NilpotentQuad) = ⟨0, 0, 0, 0⟩
      rw [nilpotentQuadLin_mul, nilpotentQuadLin_swap_mul]
      congr 1 <;> ring
    rw [h1, h2]

private def nilpotentQuadSwapMulHom : NilpotentQuad →ₙ* NilpotentQuad where
  toFun := nilpotentQuadSwap
  map_mul' u v := by
    dsimp only [HMul.hMul, Mul.mul, nilpotentQuadSwap, nilpotentQuadLin]
    congr 1 <;> ring

private theorem nilpotentQuadSwapMulHom_involutive :
    Function.Involutive nilpotentQuadSwapMulHom := by
  intro u
  cases u
  rfl

end Helpers

section Counterexamples

/-- **Counterexample 1a (`arXiv:2312.05285v1`, Theorem 4.2(A), line 332)**:
On `S = Multiplicative (ℕ × ℕ)` with swap involution `σ(a, b) = (b, a)`, character
`m(a, b) = 2^a`, `k = 0`, `λ = 2`, `μ = 0`, `ρ = i / 4`, and `η = 0`, all standing hypotheses of
Theorem 4.2(A)(ii) hold (`m ≠ m^*`, `λ^2 - 2μ = 4 ≠ 0`, `ρ^2 = -1 / (4(λ^2 - 2μ))`, `f^e` and
`h^e` are linearly dependent, and `f^e(S^2) ≠ {0}`), yet the un-repaired formula
`h = (λ / (λ^2 - 2μ)) (m + m^*) - ρ (m - m^*) + η k` fails `IsGenCosineSine σ f g h` at
`(x, y) = ((0, 0), (0, 0))` (`1 / 4 ≠ 1`). -/
theorem erratum_thm_4_2_A_half_factor :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (m : S → ℂ) (k : S → ℂ)
      (lam mu rho eta : ℂ),
      Function.Involutive σ ∧
      Function.IsSemigroupMultiplicative m ∧
      m ≠ starMap σ m ∧
      Function.IsInvolutionOdd σ k ∧
      Function.IsChiAdditive (0 : S → ℂ) k ∧
      lam ^ 2 - 2 * mu ≠ 0 ∧
      rho ≠ 0 ∧
      rho ^ 2 = -(1 / (4 * (lam ^ 2 - 2 * mu))) ∧
      (m ≠ starMap σ m → k = 0) ∧
      let f : S → ℂ := fun x ↦
        (1 / (2 * (lam ^ 2 - 2 * mu))) * (m x + starMap σ m x) + k x
      let g : S → ℂ := fun x ↦
        -(mu / (2 * (lam ^ 2 - 2 * mu))) * (m x + starMap σ m x) +
          lam * rho * (m x - starMap σ m x) - (eta ^ 2 / 2) * k x
      let h_unrepaired : S → ℂ := fun x ↦
        (lam / (lam ^ 2 - 2 * mu)) * (m x + starMap σ m x) -
          rho * (m x - starMap σ m x) + eta * k x
      (∃ c : ℂ, evenPart σ h_unrepaired = c • evenPart σ f) ∧
      (∃ z ∈ mulSquareSet S, evenPart σ f z ≠ 0) ∧
      ¬ IsGenCosineSine σ f g h_unrepaired := by
  let m : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦ (2 : ℂ) ^ (Multiplicative.toAdd x).1
  refine ⟨Multiplicative (ℕ × ℕ), inferInstance, swapPairMulHom, m, 0, 2, 0, Complex.I / 4, 0,
    swapPairMulHom_involutive, ?_, ?_,
    Function.isInvolutionOdd_zero swapPairMulHom,
    Function.IsChiAdditive.zero
      (Function.isSemigroupMultiplicative_zero (Multiplicative (ℕ × ℕ)) ℂ),
    ?_, ?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x y
    simp only [m, toAdd_mul, Prod.fst_add, pow_add]
  · intro h_eq
    have h10 := congrFun h_eq (Multiplicative.ofAdd (1, 0))
    norm_num [m, swapPairMulHom] at h10
  · norm_num
  · intro h0
    have h1 := congrArg Complex.im h0
    norm_num at h1
  · ring_nf
    simp [Complex.I_sq]
    norm_num
  · refine ⟨4, ?_⟩
    ext x
    simp only [evenPart_apply, starMap_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hσσ : swapPairMulHom (swapPairMulHom x) = x := swapPairMulHom_involutive x
    rw [hσσ]
    ring
  · refine ⟨Multiplicative.ofAdd (0, 0) * Multiplicative.ofAdd (0, 0), ⟨_, _, rfl⟩, ?_⟩
    norm_num [evenPart_apply, starMap_apply, m, swapPairMulHom]
  · intro heq
    rw [isGenCosineSine_iff] at heq
    have h00 := heq (Multiplicative.ofAdd (0, 0)) (Multiplicative.ofAdd (0, 0))
    norm_num [starMap_apply, m, swapPairMulHom] at h00

/-- **Counterexample 1b (`arXiv:2312.05285v1`, Theorem 4.2(A)(i), lines 331–333)**:
Without requiring `m ≠ 0` in Theorem 4.2, taking `m = 0` and `k = 0` with `λ = 1`, `μ = 0`,
`ρ = i / 2`, and `η = 0` satisfies `m = m^*` and the parameter condition `(η = μ = 0 ∧ λ ≠ 0)`
of `(A)(i)`, yet produces `f = 0`, which violates `f^e(S^2) ≠ {0}`. -/
theorem erratum_thm_4_2_A_m_nonzero :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (m : S → ℂ) (k : S → ℂ)
      (lam mu rho eta : ℂ),
      Function.Involutive σ ∧
      Function.IsSemigroupMultiplicative m ∧
      m = starMap σ m ∧
      Function.IsInvolutionOdd σ k ∧
      Function.IsChiAdditive (0 : S → ℂ) k ∧
      lam ^ 2 - 2 * mu ≠ 0 ∧
      rho ≠ 0 ∧
      rho ^ 2 = -(1 / (4 * (lam ^ 2 - 2 * mu))) ∧
      ((eta ^ 2 - 2 * lam * eta + 2 * mu = 0 ∧ eta ≠ 0) ∨
        (eta = 0 ∧ mu = 0 ∧ lam ≠ 0)) ∧
      let f : S → ℂ := fun x ↦
        (1 / (2 * (lam ^ 2 - 2 * mu))) * (m x + starMap σ m x) + k x
      ¬ ∃ z ∈ mulSquareSet S, evenPart σ f z ≠ 0 := by
  refine ⟨Multiplicative (ℕ × ℕ), inferInstance, swapPairMulHom, 0, 0, 1, 0, Complex.I / 2, 0,
    swapPairMulHom_involutive,
    Function.isSemigroupMultiplicative_zero (Multiplicative (ℕ × ℕ)) ℂ, rfl,
    Function.isInvolutionOdd_zero swapPairMulHom,
    Function.IsChiAdditive.zero
      (Function.isSemigroupMultiplicative_zero (Multiplicative (ℕ × ℕ)) ℂ),
    ?_, ?_, ?_, Or.inr ⟨rfl, rfl, one_ne_zero⟩, ?_⟩
  · norm_num
  · intro h0
    have h1 := congrArg Complex.im h0
    norm_num at h1
  · ring_nf
    simp [Complex.I_sq]
    norm_num
  · intro f
    rintro ⟨z, _, hz⟩
    simp [evenPart_apply, f] at hz

/-- **Counterexample 2a (`arXiv:2312.05285v1`, Theorem 4.2 preamble and (D), lines 331, 337–342)**:
On `S = Multiplicative (ℕ × ℕ)` with swap involution `σ(a, b) = (b, a)`, `χ = 1`,
`φ(a, b) = a - b`, `ψ(a, b) = -(a - b)^2 / 2`, and `λ = 0`, `ψ` is `σ`-even and of type
`(χ, σ, φ)`-cosine–sine (`IsTwistedCosineSine χ σ φ ψ`), `χ^* = χ`, `φ^* = -φ ≠ 0`, `f^e` and
`h^e` are linearly dependent, and `f^e(S^2) ≠ {0}`, yet the branch `(D)` triple
`(f, g, h) = (ψ, χ, -i φ)` fails `IsGenCosineSine σ f g h` at `x = y = (1, 0)` (`0 ≠ -2`). -/
theorem erratum_thm_4_2_D_involution :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (χ φ ψ : S → ℂ) (lam : ℂ),
      Function.Involutive σ ∧
      Function.IsSemigroupMultiplicative χ ∧
      Function.IsChiAdditive χ φ ∧
      Function.IsTwistedCosineSine χ σ φ ψ ∧
      starMap σ ψ = ψ ∧
      starMap σ χ = χ ∧
      Function.IsInvolutionOdd σ φ ∧
      φ ≠ 0 ∧
      let f : S → ℂ := ψ
      let g : S → ℂ := fun x ↦ -(lam ^ 2 / 2) * ψ x + χ x + Complex.I * lam * φ x
      let h : S → ℂ := fun x ↦ lam * ψ x - Complex.I * φ x
      (∃ c : ℂ, evenPart σ h = c • evenPart σ f) ∧
      (∃ z ∈ mulSquareSet S, evenPart σ f z ≠ 0) ∧
      ¬ IsGenCosineSine σ f g h := by
  let χ : Multiplicative (ℕ × ℕ) → ℂ := fun _ ↦ 1
  let φ : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦
    ((Multiplicative.toAdd x).1 : ℂ) - ((Multiplicative.toAdd x).2 : ℂ)
  let ψ : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦
    -(((Multiplicative.toAdd x).1 : ℂ) - ((Multiplicative.toAdd x).2 : ℂ)) ^ 2 / 2
  have hχ : Function.IsSemigroupMultiplicative χ :=
    Function.isSemigroupMultiplicative_one (Multiplicative (ℕ × ℕ)) ℂ
  have hφ_chi : Function.IsChiAdditive χ φ := by
    refine ⟨hχ, fun x y ↦ ?_⟩
    simp only [φ, χ, toAdd_mul, Prod.fst_add, Prod.snd_add, Nat.cast_add]
    ring
  have hψ_twist : Function.IsTwistedCosineSine χ swapPairMulHom φ ψ := by
    refine ⟨hφ_chi, fun x y ↦ ?_⟩
    simp only [ψ, χ, φ, swapPairMulHom, MulHom.coe_mk, toAdd_mul, toAdd_ofAdd, Prod.fst_add,
      Prod.snd_add, Nat.cast_add]
    ring
  refine ⟨Multiplicative (ℕ × ℕ), inferInstance, swapPairMulHom, χ, φ, ψ, 0,
    swapPairMulHom_involutive, hχ, hφ_chi, hψ_twist, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [starMap_apply, ψ, swapPairMulHom, MulHom.coe_mk, toAdd_ofAdd]
    ring
  · intro x
    simp only [φ, swapPairMulHom, MulHom.coe_mk, toAdd_ofAdd]
    ring
  · intro h0
    have h10 := congrFun h0 (Multiplicative.ofAdd (1, 0))
    norm_num [φ] at h10
  · refine ⟨0, ?_⟩
    ext x
    simp only [evenPart_apply, Pi.zero_apply, zero_smul, zero_mul]
    have hφ_odd : φ (swapPairMulHom x) = -φ x := by
      simp only [φ, swapPairMulHom, MulHom.coe_mk, toAdd_ofAdd]
      ring
    rw [hφ_odd]
    ring
  · refine ⟨Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 0),
      (mem_mulSquareSet_iff _).mpr ⟨_, _, rfl⟩, ?_⟩
    norm_num [evenPart_apply, starMap_apply, ψ, swapPairMulHom]
  · intro heq
    rw [isGenCosineSine_iff] at heq
    have h10 := heq (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0))
    norm_num [ψ, χ, φ, swapPairMulHom] at h10

/-- **Counterexample 2b (`arXiv:2312.05285v1`, Theorem 4.2 preamble and (F), lines 331, 349–354)**:
In Theorem 4.2(F), `φ` must be `0`-additive (`φ(xy) = 0` for all `x, y ∈ S`). Taking `χ = 1 ≠ 0`,
`φ(a, b) = a - b` (`χ`-additive and `σ`-odd, not `0`-additive), `ψ(a, b) = (a - b)^2 / 2`
(`σ`-even and of type `(χ, φ)`-cosine–sine), `k = 0`, and `λ = 0`, the branch `(F)` triple
`(f, g, h) = (ψ, 0, i φ)` violates `IsGenCosineSine σ f g h` at `x = y = (1, 0)` (`0 ≠ -1`). -/
theorem erratum_thm_4_2_F_zero_additive :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (χ φ ψ k : S → ℂ) (lam : ℂ),
      Function.Involutive σ ∧
      Function.IsSemigroupMultiplicative χ ∧
      χ ≠ 0 ∧
      Function.IsChiAdditive χ φ ∧
      ¬ Function.IsChiAdditive (0 : S → ℂ) φ ∧
      Function.IsCosineSineType χ φ ψ ∧
      starMap σ ψ = ψ ∧
      Function.IsInvolutionOdd σ φ ∧
      Function.IsInvolutionOdd σ k ∧
      Function.IsChiAdditive (0 : S → ℂ) k ∧
      let f : S → ℂ := fun x ↦ ψ x + k x
      let g : S → ℂ := fun x ↦ -(lam ^ 2 / 2) * ψ x - Complex.I * lam * φ x - (lam ^ 2 / 2) * k x
      let h : S → ℂ := fun x ↦ lam * ψ x + Complex.I * φ x + lam * k x
      ¬ IsGenCosineSine σ f g h := by
  let χ : Multiplicative (ℕ × ℕ) → ℂ := fun _ ↦ 1
  let φ : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦
    ((Multiplicative.toAdd x).1 : ℂ) - ((Multiplicative.toAdd x).2 : ℂ)
  let ψ : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦
    (((Multiplicative.toAdd x).1 : ℂ) - ((Multiplicative.toAdd x).2 : ℂ)) ^ 2 / 2
  have hχ : Function.IsSemigroupMultiplicative χ :=
    Function.isSemigroupMultiplicative_one (Multiplicative (ℕ × ℕ)) ℂ
  have hφ_chi : Function.IsChiAdditive χ φ := by
    refine ⟨hχ, fun x y ↦ ?_⟩
    simp only [φ, χ, toAdd_mul, Prod.fst_add, Prod.snd_add, Nat.cast_add]
    ring
  have hψ_type : Function.IsCosineSineType χ φ ψ := by
    refine ⟨hφ_chi, fun x y ↦ ?_⟩
    simp only [ψ, χ, φ, toAdd_mul, Prod.fst_add, Prod.snd_add, Nat.cast_add]
    ring
  refine ⟨Multiplicative (ℕ × ℕ), inferInstance, swapPairMulHom, χ, φ, ψ, 0, 0,
    swapPairMulHom_involutive, hχ, ?_, hφ_chi, ?_, hψ_type, ?_, ?_,
    Function.isInvolutionOdd_zero swapPairMulHom,
    Function.IsChiAdditive.zero
      (Function.isSemigroupMultiplicative_zero (Multiplicative (ℕ × ℕ)) ℂ),
    ?_⟩
  · intro h0
    have hx := congrFun h0 (Multiplicative.ofAdd (0, 0))
    norm_num [χ] at hx
  · intro h0
    have h10 := h0.2 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0))
    norm_num [φ] at h10
  · ext x
    simp only [starMap_apply, ψ, swapPairMulHom, MulHom.coe_mk, toAdd_ofAdd]
    ring
  · intro x
    simp only [φ, swapPairMulHom, MulHom.coe_mk, toAdd_ofAdd]
    ring
  · intro f g h heq
    rw [isGenCosineSine_iff] at heq
    have h10 := heq (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0))
    norm_num [f, g, h, ψ, φ, swapPairMulHom] at h10

/-- **Counterexample 3 (`arXiv:2312.05285v1`, Theorem 4.3(C), lines 466–482)**:
On `S = Multiplicative ℕ` with `σ = id`, `χ = 1`, `μ = 0`, and `φ(n) = n`, all standing
hypotheses of Theorem 4.3 hold (`χ ≠ μ`, `χ ≠ 0`, `φ` is non-zero `σ`-even `χ`-additive, and
`{f^e, h^e}` is linearly independent), yet choosing `a = 1, b = 1` (violating `1 + a * b^2 = 0`)
in branch `(C)` yields `(f(n), g(n), h(n)) = (1 - n, (1 - n) / 2, n)`, which fails
`IsGenCosineSine σ f g h` at `x = y = 1` (`-1 ≠ 1`). -/
theorem erratum_thm_4_3_C_relation :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (χ μ φ : S → ℂ) (a b : ℂ),
      Function.Involutive σ ∧
      Function.IsSemigroupMultiplicative χ ∧
      Function.IsSemigroupMultiplicative μ ∧
      Function.IsInvolutionEven σ χ ∧
      Function.IsInvolutionEven σ μ ∧
      χ ≠ μ ∧
      χ ≠ 0 ∧
      Function.IsChiAdditive χ φ ∧
      Function.IsInvolutionEven σ φ ∧
      φ ≠ 0 ∧
      a ≠ 0 ∧
      b ≠ 0 ∧
      1 + a * b ^ 2 ≠ 0 ∧
      let f : S → ℂ := fun x ↦ -a * μ x + a * χ x - a * b * φ x
      let g : S → ℂ := fun x ↦ (1 / 2 : ℂ) * μ x + (1 / 2 : ℂ) * χ x - (b / 2) * φ x
      let h : S → ℂ := φ
      LinearIndependent ℂ ![evenPart σ f, evenPart σ h] ∧
      ¬ IsGenCosineSine σ f g h := by
  let χ : Multiplicative ℕ → ℂ := fun _ ↦ 1
  let μ : Multiplicative ℕ → ℂ := 0
  let φ : Multiplicative ℕ → ℂ := fun x ↦ ((Multiplicative.toAdd x : ℕ) : ℂ)
  have hχ : Function.IsSemigroupMultiplicative χ :=
    Function.isSemigroupMultiplicative_one (Multiplicative ℕ) ℂ
  have hφ_chi : Function.IsChiAdditive χ φ := by
    refine ⟨hχ, fun x y ↦ ?_⟩
    simp only [φ, χ, toAdd_mul, Nat.cast_add]
    ring
  refine ⟨Multiplicative ℕ, inferInstance, MulHom.id (Multiplicative ℕ), χ, μ, φ, 1, 1,
    fun _ ↦ rfl, hχ,
    Function.isSemigroupMultiplicative_zero (Multiplicative ℕ) ℂ,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, hφ_chi, fun _ ↦ rfl, ?_,
    one_ne_zero, one_ne_zero, by norm_num, ?_, ?_⟩
  · intro h_eq
    have h0 := congrFun h_eq (Multiplicative.ofAdd 0)
    norm_num [χ, μ] at h0
  · intro h0
    have h0' := congrFun h0 (Multiplicative.ofAdd 0)
    norm_num [χ] at h0'
  · intro h0
    have h1 := congrFun h0 (Multiplicative.ofAdd 1)
    norm_num [φ] at h1
  · refine linearIndependent_pair_of_basis_points _ _
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) ?_ ?_ ?_ ?_ <;>
      norm_num [evenPart_apply, starMap_apply, χ, μ, φ]
  · intro heq
    rw [isGenCosineSine_iff] at heq
    have h11 := heq (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    norm_num [χ, μ, φ] at h11

/-- **Counterexample 4 (`arXiv:2312.05285v1`, Theorem 4.3 preamble and (F), lines 467, 494–499)**:
On the nilpotent semigroup `S = NilpotentQuad` with swap involution
`σ(x₁, x₂, x₃, x₄) = (x₂, x₁, x₄, x₃)`, setting `Φ₀(x) = x₁ - x₂ + x₃ + x₄`,
`Ψ₀(x) = (x₁ + x₃) / 2`, `k = 0`, and `β = 0` yields a genuine solution `(f, g, h) = (Ψ₀, 0, Φ₀)`
of `IsGenCosineSine σ f g h` such that `Φ₀` is non-zero `0`-additive, `Ψ₀` is non-zero of type
`(0, σ, Φ₀)`-cosine–sine, and `{f^e, h^e}` is linearly independent, yet neither `Φ₀` nor `Ψ₀`
is `σ`-even (`Φ₀^* ≠ Φ₀` and `Ψ₀^* ≠ Ψ₀`), demonstrating that Theorem 4.3's parity restriction
on `Φ₀` and `Ψ₀` omits Case C solutions. -/
theorem erratum_thm_4_3_F_even_restriction :
    ∃ (S : Type) (_ : Semigroup S) (σ : S →ₙ* S) (Φ₀ Ψ₀ k : S → ℂ) (beta : ℂ),
      Function.Involutive σ ∧
      Φ₀ ≠ 0 ∧
      Ψ₀ ≠ 0 ∧
      Function.IsChiAdditive (0 : S → ℂ) Φ₀ ∧
      Function.IsTwistedCosineSine (0 : S → ℂ) σ Φ₀ Ψ₀ ∧
      Function.IsInvolutionOdd σ k ∧
      Function.IsChiAdditive (0 : S → ℂ) k ∧
      let f : S → ℂ := fun x ↦ Ψ₀ x + k x
      let g : S → ℂ := fun x ↦ -(beta ^ 2 / 2) * Ψ₀ x + beta * Φ₀ x - (beta ^ 2 / 2) * k x
      let h : S → ℂ := fun x ↦ -beta * Ψ₀ x + Φ₀ x - beta * k x
      IsGenCosineSine σ f g h ∧
      LinearIndependent ℂ ![evenPart σ f, evenPart σ h] ∧
      starMap σ Φ₀ ≠ Φ₀ ∧
      starMap σ Ψ₀ ≠ Ψ₀ := by
  let Φ₀ : NilpotentQuad → ℂ := fun u ↦ (u.x₁ : ℂ) - (u.x₂ : ℂ) + (u.x₃ : ℂ) + (u.x₄ : ℂ)
  let Ψ₀ : NilpotentQuad → ℂ := fun u ↦ ((u.x₁ : ℂ) + (u.x₃ : ℂ)) / 2
  have hΦ₀_zero : Function.IsChiAdditive (0 : NilpotentQuad → ℂ) Φ₀ := by
    refine ⟨Function.isSemigroupMultiplicative_zero NilpotentQuad ℂ, fun u v ↦ ?_⟩
    simp only [Φ₀, Pi.zero_apply, mul_zero, zero_mul, add_zero]
    have hlin : ((nilpotentQuadLin (u * v) : ℤ) : ℂ) = 0 := by
      rw [nilpotentQuadLin_mul]
      simp
    push_cast [nilpotentQuadLin] at hlin
    exact hlin
  have hΨ₀_mul : ∀ u v : NilpotentQuad,
      Ψ₀ (u * nilpotentQuadSwap v) = Φ₀ u * Φ₀ v := by
    intro u v
    have hmul_swap : (u * nilpotentQuadSwap v).x₁ + (u * nilpotentQuadSwap v).x₃ =
        2 * (nilpotentQuadLin u * nilpotentQuadLin v) := by
      dsimp only [HMul.hMul, Mul.mul, nilpotentQuadSwap, nilpotentQuadLin]
      ring_nf
      exact mul_comm _ _
    have hcast : (((u * nilpotentQuadSwap v).x₁ + (u * nilpotentQuadSwap v).x₃ : ℤ) : ℂ) =
        ((2 * (nilpotentQuadLin u * nilpotentQuadLin v) : ℤ) : ℂ) :=
      congrArg Int.cast hmul_swap
    push_cast [nilpotentQuadLin] at hcast
    dsimp only [Ψ₀, Φ₀]
    linear_combination hcast / 2
  have hΨ₀_twist : Function.IsTwistedCosineSine (0 : NilpotentQuad → ℂ)
      nilpotentQuadSwapMulHom Φ₀ Ψ₀ := by
    refine ⟨hΦ₀_zero, fun u v ↦ ?_⟩
    simp only [nilpotentQuadSwapMulHom, MulHom.coe_mk, Pi.zero_apply, mul_zero, zero_mul,
      zero_add]
    exact hΨ₀_mul u v
  refine ⟨NilpotentQuad, inferInstance, nilpotentQuadSwapMulHom, Φ₀, Ψ₀, 0, 0,
    nilpotentQuadSwapMulHom_involutive, ?_, ?_, hΦ₀_zero, hΨ₀_twist,
    Function.isInvolutionOdd_zero nilpotentQuadSwapMulHom,
    Function.IsChiAdditive.zero (Function.isSemigroupMultiplicative_zero NilpotentQuad ℂ),
    ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨0, 0, 1, 0⟩
    norm_num [Φ₀] at h1
  · intro h0
    have h1 := congrFun h0 ⟨1, 0, 0, 0⟩
    norm_num [Ψ₀] at h1
  · intro u v
    simp only [nilpotentQuadSwapMulHom, MulHom.coe_mk, Pi.zero_apply, neg_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, mul_zero, add_zero,
      sub_zero, zero_add]
    exact hΨ₀_mul u v
  · refine linearIndependent_pair_of_basis_points _ _ ⟨2, 2, 0, 0⟩ ⟨-1, 0, 1, 0⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [evenPart_apply, Pi.zero_apply, Ψ₀, Φ₀, nilpotentQuadSwapMulHom, MulHom.coe_mk,
        nilpotentQuadSwap]
  · intro h_eq
    have h1 := congrFun h_eq ⟨1, 0, 0, 0⟩
    norm_num [starMap_apply, Φ₀, nilpotentQuadSwapMulHom, MulHom.coe_mk, nilpotentQuadSwap] at h1
  · intro h_eq
    have h1 := congrFun h_eq ⟨1, 0, 0, 0⟩
    norm_num [starMap_apply, Ψ₀, nilpotentQuadSwapMulHom, MulHom.coe_mk, nilpotentQuadSwap] at h1

end Counterexamples

end Papers.arxiv_2312_05285
