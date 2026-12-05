module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.RacahAlgebra
public import Papers.arxiv_2308_12809.RacahRelations
public import Papers.arxiv_2308_12809.CentralizerBasis
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Special Racah Algebra Presentation and Basis of the Cartan Centralizer

This module formalizes the isomorphism between the abstract special Racah algebra and the Cartan
centralizer `Z = { x ∈ U(sl₃) | [x, H₁] = [x, H₂] = 0 }` over arbitrary fields `K` of
characteristic zero, together with the explicit PBW-type monomial basis
`{ H₁^a H₂^b C₂^c C₃^d J^i J̄^j K^k | a,b,c,d,i,j ∈ ℕ, k ∈ {0, 1} }`:
- Abstract special Racah algebra `SpecialRacahAlg K` as the quotient of `FreeAlgebra K (Fin 7)`
  by the centrality relations for `H₁, H₂, C₂, C₃`, the Racah commutation relations (using the
  repaired central parameters `b⁺, b⁻`), and the special Casimir relation `Γ = Γ_RHS`,
- Canonical `K`-algebra homomorphism `specialRacahToCentralizer K : SpecialRacahAlg K →ₐ[K] Z`,
- Filtered spanning of `basis-Zc` monomials in `SpecialRacahAlg K`,
- Isomorphism `coro_centralizer_equiv : SpecialRacahAlg K ≃ₐ[K] cartanCentralizer K` and explicit
  basis `coro_centralizer_basis : Module.Basis BasisZcIdx K (cartanCentralizer K)`.
-/

namespace Papers.arxiv_2308_12809

open scoped BigOperators
open TauCeti.UniversalEnvelopingAlgebra

public section
noncomputable section

/-! ### Abstract Special Racah Algebra Presentation -/

/-- The `7` free generators `(J, J̄, K, H₁, H₂, C₂, C₃)` in `FreeAlgebra K (Fin 7)`. -/
def freeRacahGen (K : Type*) [Field K] (i : Fin 7) : FreeAlgebra K (Fin 7) :=
  FreeAlgebra.ι K i

theorem freeRacahGen_def (K : Type*) [Field K] (i : Fin 7) :
    freeRacahGen K i = FreeAlgebra.ι K i := by rfl

/-- Derived Cartan element `h = H₂` in `FreeAlgebra K (Fin 7)`. -/
def freeH (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  freeRacahGen K 4

theorem freeH_def (K : Type*) [Field K] : freeH K = freeRacahGen K 4 := by rfl

/-- Derived Cartan element `y = (1/3)(2 H₁ + H₂)` in `FreeAlgebra K (Fin 7)`. -/
def freeY (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  (3 : K)⁻¹ • ((2 : K) • freeRacahGen K 3 + freeRacahGen K 4)

theorem freeY_def (K : Type*) [Field K] :
    freeY K = (3 : K)⁻¹ • ((2 : K) • freeRacahGen K 3 + freeRacahGen K 4) := by rfl

/-- Central Racah parameter `a = h² + 3 y² + C₂` in `FreeAlgebra K (Fin 7)`. -/
def freeA (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  freeH K ^ 2 + (3 : K) • freeY K ^ 2 + freeRacahGen K 5

theorem freeA_def (K : Type*) [Field K] :
    freeA K = freeH K ^ 2 + (3 : K) • freeY K ^ 2 + freeRacahGen K 5 := by rfl

/-- Repaired central Racah parameter `b⁺` in `FreeAlgebra K (Fin 7)`. -/
def freeBp (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  ((3 : K) • freeY K - freeH K) *
    ((4 : K)⁻¹ • ((2 - freeY K - freeH K) * freeRacahGen K 5) - (3 : K)⁻¹ • freeRacahGen K 6 +
      (8 : K)⁻¹ • ((freeY K - 2 + freeH K) * (freeY K + 2 + freeH K) * (freeY K + freeH K)))

theorem freeBp_def (K : Type*) [Field K] :
    freeBp K = ((3 : K) • freeY K - freeH K) *
      ((4 : K)⁻¹ • ((2 - freeY K - freeH K) * freeRacahGen K 5) - (3 : K)⁻¹ • freeRacahGen K 6 +
        (8 : K)⁻¹ • ((freeY K - 2 + freeH K) * (freeY K + 2 + freeH K) * (freeY K + freeH K))) := by
  rfl

/-- Repaired central Racah parameter `b⁻` in `FreeAlgebra K (Fin 7)`. -/
def freeBm (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  ((3 : K) • freeY K + freeH K) *
    ((4 : K)⁻¹ • ((2 - freeY K + freeH K) * freeRacahGen K 5) - (3 : K)⁻¹ • freeRacahGen K 6 +
      (8 : K)⁻¹ • ((freeY K - 2 - freeH K) * (freeY K + 2 - freeH K) * (freeY K - freeH K)))

theorem freeBm_def (K : Type*) [Field K] :
    freeBm K = ((3 : K) • freeY K + freeH K) *
      ((4 : K)⁻¹ • ((2 - freeY K + freeH K) * freeRacahGen K 5) - (3 : K)⁻¹ • freeRacahGen K 6 +
        (8 : K)⁻¹ • ((freeY K - 2 - freeH K) * (freeY K + 2 - freeH K) * (freeY K - freeH K))) := by
  rfl

/-- Casimir element `Γ` in `FreeAlgebra K (Fin 7)`. -/
def freeGamma (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  let J := freeRacahGen K 0
  let Jb := freeRacahGen K 1
  let Kgen := freeRacahGen K 2
  (2 : K) • (J ^ 2 * Jb + Jb * J ^ 2) + (2 : K) • (J * Jb ^ 2 + Jb ^ 2 * J) - Kgen ^ 2 -
    (4 : K) • (J + Jb) ^ 2 - freeA K * (J * Jb + Jb * J) +
    (2 : K) • (freeBm K + freeA K) * J + (2 : K) • (freeBp K + freeA K) * Jb

theorem freeGamma_def (K : Type*) [Field K] :
    freeGamma K =
      (2 : K) • (freeRacahGen K 0 ^ 2 * freeRacahGen K 1 +
          freeRacahGen K 1 * freeRacahGen K 0 ^ 2) +
        (2 : K) • (freeRacahGen K 0 * freeRacahGen K 1 ^ 2 +
          freeRacahGen K 1 ^ 2 * freeRacahGen K 0) -
        freeRacahGen K 2 ^ 2 - (4 : K) • (freeRacahGen K 0 + freeRacahGen K 1) ^ 2 -
        freeA K * (freeRacahGen K 0 * freeRacahGen K 1 + freeRacahGen K 1 * freeRacahGen K 0) +
        (2 : K) • (freeBm K + freeA K) * freeRacahGen K 0 +
        (2 : K) • (freeBp K + freeA K) * freeRacahGen K 1 := by rfl

/-- Right-hand side `Γ_RHS` of the special Racah relation in `FreeAlgebra K (Fin 7)`. -/
def freeGammaRHS (K : Type*) [Field K] : FreeAlgebra K (Fin 7) :=
  let y := freeY K
  let h := freeH K
  let c2 := freeRacahGen K 5
  let c3 := freeRacahGen K 6
  (2 : K)⁻¹ • (y ^ 2 + h ^ 2) ^ 2 * (1 - c2) - (8 : K)⁻¹ • (h ^ 2 - y ^ 2) ^ 3 +
    (2 : K) • (h ^ 2 * y ^ 2) -
    ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2) * ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2 - c2) -
    (6 : K)⁻¹ • y * ((3 : K) • h ^ 2 - (11 : K) • y ^ 2) * ((3 : K) • c2 - (2 : K) • c3) +
    (8 : K)⁻¹ • c2 * (h ^ 2 + (3 : K) • y ^ 2) * ((5 : K) • h ^ 2 - y ^ 2 + 4)

theorem freeGammaRHS_def (K : Type*) [Field K] :
    freeGammaRHS K =
      (2 : K)⁻¹ • (freeY K ^ 2 + freeH K ^ 2) ^ 2 * (1 - freeRacahGen K 5) -
        (8 : K)⁻¹ • (freeH K ^ 2 - freeY K ^ 2) ^ 3 + (2 : K) • (freeH K ^ 2 * freeY K ^ 2) -
        ((3 : K)⁻¹ • freeRacahGen K 6 + (2 : K) • freeY K + freeY K * freeRacahGen K 5) *
          ((3 : K)⁻¹ • freeRacahGen K 6 + (2 : K) • freeY K + freeY K * freeRacahGen K 5 -
            freeRacahGen K 5) -
        (6 : K)⁻¹ • freeY K * ((3 : K) • freeH K ^ 2 - (11 : K) • freeY K ^ 2) *
          ((3 : K) • freeRacahGen K 5 - (2 : K) • freeRacahGen K 6) +
        (8 : K)⁻¹ • freeRacahGen K 5 * (freeH K ^ 2 + (3 : K) • freeY K ^ 2) *
          ((5 : K) • freeH K ^ 2 - freeY K ^ 2 + 4) := by rfl

/-- Defining relations of the special Racah algebra on `FreeAlgebra K (Fin 7)`. -/
inductive SpecialRacahRel (K : Type*) [Field K] :
    FreeAlgebra K (Fin 7) → FreeAlgebra K (Fin 7) → Prop
  | central_comm (c : Fin 7) (hc : 3 ≤ c.1) (g : Fin 7) :
      SpecialRacahRel K (freeRacahGen K c * freeRacahGen K g)
        (freeRacahGen K g * freeRacahGen K c)
  | comm_J_Jbar :
      SpecialRacahRel K (freeRacahGen K 0 * freeRacahGen K 1 -
        freeRacahGen K 1 * freeRacahGen K 0) (freeRacahGen K 2)
  | comm_J_K :
      SpecialRacahRel K (freeRacahGen K 0 * freeRacahGen K 2 -
        freeRacahGen K 2 * freeRacahGen K 0)
        ((2 : K) • freeRacahGen K 0 ^ 2 +
          (2 : K) • (freeRacahGen K 0 * freeRacahGen K 1 +
            freeRacahGen K 1 * freeRacahGen K 0) -
          freeA K * freeRacahGen K 0 + freeBp K)
  | comm_K_Jbar :
      SpecialRacahRel K (freeRacahGen K 2 * freeRacahGen K 1 -
        freeRacahGen K 1 * freeRacahGen K 2)
        ((2 : K) • freeRacahGen K 1 ^ 2 +
          (2 : K) • (freeRacahGen K 0 * freeRacahGen K 1 +
            freeRacahGen K 1 * freeRacahGen K 0) -
          freeA K * freeRacahGen K 1 + freeBm K)
  | special_gamma :
      SpecialRacahRel K (freeGamma K) (freeGammaRHS K)

/-- The abstract special Racah algebra generated by `J, J̄, K` and central elements
`H₁, H₂, C₂, C₃` modulo the Racah commutation relations and the special Casimir relation. -/
abbrev SpecialRacahAlg (K : Type*) [Field K] :=
  RingQuot (SpecialRacahRel K)

/-- Quotient projection `FreeAlgebra K (Fin 7) →ₐ[K] SpecialRacahAlg K`. -/
def srMk (K : Type*) [Field K] :
    FreeAlgebra K (Fin 7) →ₐ[K] SpecialRacahAlg K :=
  RingQuot.mkAlgHom K (SpecialRacahRel K)

theorem srMk_def (K : Type*) [Field K] :
    srMk K = RingQuot.mkAlgHom K (SpecialRacahRel K) := by rfl

/-- The `i`-th generator in `SpecialRacahAlg K` (`0:J, 1:J̄, 2:K, 3:H₁, 4:H₂, 5:C₂, 6:C₃`). -/
def srGen (K : Type*) [Field K] (i : Fin 7) : SpecialRacahAlg K :=
  srMk K (freeRacahGen K i)

theorem srGen_def (K : Type*) [Field K] (i : Fin 7) :
    srGen K i = srMk K (freeRacahGen K i) := by rfl

/-- The `basis-Zc` monomial `H₁^a H₂^b C₂^c C₃^d J^i J̄^j K^k` in `SpecialRacahAlg K`. -/
def basisZcMonomial (K : Type*) [Field K] (t : BasisZcIdx) :
    SpecialRacahAlg K :=
  let (a, b, c, d, i, j, k) := t
  srGen K 3 ^ a * srGen K 4 ^ b * srGen K 5 ^ c * srGen K 6 ^ d *
    srGen K 0 ^ i * srGen K 1 ^ j * (if k then srGen K 2 else 1)

@[simp] theorem basisZcMonomial_apply (K : Type*) [Field K]
    (a b c d i j : ℕ) (k : Bool) :
    basisZcMonomial K (a, b, c, d, i, j, k) =
      srGen K 3 ^ a * srGen K 4 ^ b * srGen K 5 ^ c * srGen K 6 ^ d *
        srGen K 0 ^ i * srGen K 1 ^ j * (if k then srGen K 2 else 1) := by rfl

/-! ### Canonical Homomorphism `SpecialRacahAlg K →ₐ[K] cartanCentralizer K` -/

private lemma racahGenWeight_0 : racahGenWeight 0 = 2 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_1 : racahGenWeight 1 = 2 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_2 : racahGenWeight 2 = 3 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_3 : racahGenWeight 3 = 1 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_4 : racahGenWeight 4 = 1 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_5 : racahGenWeight 5 = 2 := by rw [racahGenWeight_def]; rfl
private lemma racahGenWeight_6 : racahGenWeight 6 = 3 := by rw [racahGenWeight_def]; rfl

private lemma racahGenVal_0 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 0 = uJ K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_1 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 1 = uJbar K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_2 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 2 = uK K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_3 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 3 = uH1 K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_4 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 4 = uH2 K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_5 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 5 = uC2 K := by rw [racahGenVal_def]; rfl
private lemma racahGenVal_6 (K : Type*) [Field K] [CharZero K] :
    racahGenVal K 6 = uC3 K := by rw [racahGenVal_def]; rfl

private def racahGenCentralizer (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    cartanCentralizer K :=
  ⟨racahGenVal K i, by
    rw [racahGenVal_def]
    fin_cases i
    · exact uJ_mem_cartanCentralizer K
    · exact uJbar_mem_cartanCentralizer K
    · exact uK_mem_cartanCentralizer K
    · exact uH1_mem_cartanCentralizer K
    · exact uH2_mem_cartanCentralizer K
    · exact uC2_mem_cartanCentralizer K
    · exact uC3_mem_cartanCentralizer K⟩

private def freeToCentralizer (K : Type*) [Field K] [CharZero K] :
    FreeAlgebra K (Fin 7) →ₐ[K] cartanCentralizer K :=
  FreeAlgebra.lift K (racahGenCentralizer K)

private def freeToUsl3 (K : Type*) [Field K] [CharZero K] :
    FreeAlgebra K (Fin 7) →ₐ[K] Usl3 K :=
  (cartanCentralizer K).val.comp (freeToCentralizer K)

private lemma freeToUsl3_apply (K : Type*) [Field K] [CharZero K] (x : FreeAlgebra K (Fin 7)) :
    freeToUsl3 K x = (freeToCentralizer K x).1 := rfl

private lemma freeToUsl3_gen (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    freeToUsl3 K (freeRacahGen K i) = racahGenVal K i := by
  simp [freeToUsl3, freeToCentralizer, freeRacahGen, racahGenCentralizer]

private lemma freeToUsl3_H (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeH K) = uh K := by
  rw [freeH, freeToUsl3_gen, racahGenVal_4, uh_def]

private lemma freeToUsl3_Y (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeY K) = uy K := by
  rw [freeY, map_smul, map_add, map_smul, freeToUsl3_gen, freeToUsl3_gen,
    racahGenVal_3, racahGenVal_4, uy_eq_uH1_uH2]

private lemma freeToUsl3_A (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeA K) = racahA K := by
  rw [freeA, racahA_def, map_add, map_add, map_pow, map_smul, map_pow,
    freeToUsl3_H, freeToUsl3_Y, freeToUsl3_gen, racahGenVal_5]

private lemma freeToUsl3_Bp (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeBp K) = racahBPlus K := by
  rw [freeBp, racahBPlus_def]
  simp only [map_mul, map_add, map_sub, map_smul, map_ofNat,
    freeToUsl3_Y, freeToUsl3_H, freeToUsl3_gen, racahGenVal_5, racahGenVal_6]

private lemma freeToUsl3_Bm (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeBm K) = racahBMinus K := by
  rw [freeBm, racahBMinus_def]
  simp only [map_mul, map_add, map_sub, map_smul, map_ofNat,
    freeToUsl3_Y, freeToUsl3_H, freeToUsl3_gen, racahGenVal_5, racahGenVal_6]

private lemma freeToUsl3_Gamma (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeGamma K) = racahGamma K := by
  rw [freeGamma, racahGamma_def]
  simp only [map_mul, map_add, map_sub, map_smul, map_pow, freeToUsl3_gen,
    racahGenVal_0, racahGenVal_1, racahGenVal_2, freeToUsl3_A, freeToUsl3_Bp, freeToUsl3_Bm]

private lemma freeToUsl3_GammaRHS (K : Type*) [Field K] [CharZero K] :
    freeToUsl3 K (freeGammaRHS K) = racahGammaRHS K := by
  rw [freeGammaRHS, racahGammaRHS_def]
  simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one, map_ofNat,
    freeToUsl3_Y, freeToUsl3_H, freeToUsl3_gen, racahGenVal_5, racahGenVal_6]

private lemma freeToCentralizer_rel (K : Type*) [Field K] [CharZero K]
    {x y : FreeAlgebra K (Fin 7)} (h : SpecialRacahRel K x y) :
    freeToCentralizer K x = freeToCentralizer K y := by
  apply Subtype.ext
  rw [← freeToUsl3_apply, ← freeToUsl3_apply]
  cases h with
  | central_comm c hc g =>
    simp only [map_mul, freeToUsl3_gen]
    have hcent : racahGenCentralizer K c ∈ Subalgebra.center K (cartanCentralizer K) := by
      have hc' : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases hc' with rfl | rfl | rfl | rfl
      · simpa [racahGenCentralizer, racahGenVal_3] using uH1_mem_center_cartanCentralizer K
      · simpa [racahGenCentralizer, racahGenVal_4] using uH2_mem_center_cartanCentralizer K
      · simpa [racahGenCentralizer, racahGenVal_5] using uC2_mem_center_cartanCentralizer K
      · simpa [racahGenCentralizer, racahGenVal_6] using uC3_mem_center_cartanCentralizer K
    exact (congrArg Subtype.val
      ((Subalgebra.mem_center_iff.mp hcent) (racahGenCentralizer K g))).symm
  | comm_J_Jbar =>
    simp only [map_sub, map_mul, freeToUsl3_gen, racahGenVal_0, racahGenVal_1, racahGenVal_2,
      uK_def]
  | comm_J_K =>
    simp only [map_mul, map_add, map_sub, map_smul, map_pow, freeToUsl3_gen,
      racahGenVal_0, racahGenVal_1, racahGenVal_2, freeToUsl3_A, freeToUsl3_Bp]
    exact racah_comm_J_K K
  | comm_K_Jbar =>
    simp only [map_mul, map_add, map_sub, map_smul, map_pow, freeToUsl3_gen,
      racahGenVal_0, racahGenVal_1, racahGenVal_2, freeToUsl3_A, freeToUsl3_Bm]
    exact racah_comm_K_Jbar K
  | special_gamma =>
    rw [freeToUsl3_Gamma, freeToUsl3_GammaRHS]
    exact racah_Gamma_eq_rhs K

/-- Canonical `K`-algebra homomorphism from `SpecialRacahAlg K` to `cartanCentralizer K`. -/
def specialRacahToCentralizer (K : Type*) [Field K] [CharZero K] :
    SpecialRacahAlg K →ₐ[K] cartanCentralizer K :=
  RingQuot.liftAlgHom K ⟨freeToCentralizer K, fun _ _ h => freeToCentralizer_rel K h⟩

@[simp] theorem specialRacahToCentralizer_srGen (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    (specialRacahToCentralizer K (srGen K i)).1 = racahGenVal K i := by
  change (RingQuot.liftAlgHom K ⟨freeToCentralizer K, _⟩
    (RingQuot.mkAlgHom K (SpecialRacahRel K) (freeRacahGen K i))).1 = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact freeToUsl3_gen K i

theorem racahGenVal_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    racahGenVal K i ∈ cartanCentralizer K :=
  (racahGenCentralizer K i).2

theorem specialRacahToCentralizer_comp_srMk (K : Type*) [Field K] [CharZero K] :
    (specialRacahToCentralizer K).comp (srMk K) =
      FreeAlgebra.lift K fun i => ⟨racahGenVal K i, racahGenVal_mem_cartanCentralizer K i⟩ := by
  apply FreeAlgebra.hom_ext; ext i
  simpa [AlgHom.comp_apply, srGen_def, freeRacahGen_def] using
    specialRacahToCentralizer_srGen K i

/-- The `basis-Zc` monomials inside `cartanCentralizer K`. -/
def basisZcMonomialCentralizer (K : Type*) [Field K] [CharZero K] (t : BasisZcIdx) :
    cartanCentralizer K :=
  specialRacahToCentralizer K (basisZcMonomial K t)

theorem basisZcMonomialCentralizer_val (K : Type*) [Field K] [CharZero K]
    (a b c d i j : ℕ) (k : Bool) :
    (basisZcMonomialCentralizer K (a, b, c, d, i, j, k)).1 =
      uH1 K ^ a * uH2 K ^ b * uC2 K ^ c * uC3 K ^ d *
        uJ K ^ i * uJbar K ^ j * (if k then uK K else 1) := by
  have hval : (basisZcMonomialCentralizer K (a, b, c, d, i, j, k)).1 =
      ((cartanCentralizer K).val.comp (specialRacahToCentralizer K))
        (basisZcMonomial K (a, b, c, d, i, j, k)) := rfl
  rw [hval, basisZcMonomial_apply]
  cases k <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_pow, map_one, AlgHom.comp_apply,
      Subalgebra.coe_val, specialRacahToCentralizer_srGen,
      racahGenVal_0, racahGenVal_1, racahGenVal_2, racahGenVal_3, racahGenVal_4,
      racahGenVal_5, racahGenVal_6]

/-! ### Filtered Spanning of `basis-Zc` Monomials in `SpecialRacahAlg K` -/

private def srWordSpan (K : Type*) [Field K] (n : ℕ) :
    Submodule K (SpecialRacahAlg K) :=
  Submodule.span K
    { x : SpecialRacahAlg K | ∃ w : List (Fin 7), (w.map racahGenWeight).sum ≤ n ∧
      x = (w.map (srGen K)).prod }

private def basisZcSpan (K : Type*) [Field K] (n : ℕ) :
    Submodule K (SpecialRacahAlg K) :=
  Submodule.span K
    { x : SpecialRacahAlg K | ∃ t : BasisZcIdx, basisZcWeight t ≤ n ∧
      x = basisZcMonomial K t }

private def srCentralSpan (K : Type*) [Field K] (n : ℕ) :
    Submodule K (SpecialRacahAlg K) :=
  Submodule.span K
    { x : SpecialRacahAlg K | ∃ a b c d : ℕ, a + b + 2 * c + 3 * d ≤ n ∧
      x = srGen K 3 ^ a * srGen K 4 ^ b * srGen K 5 ^ c * srGen K 6 ^ d }

private lemma srWordSpan_mono (K : Type*) [Field K] {m n : ℕ} (h : m ≤ n) :
    srWordSpan K m ≤ srWordSpan K n := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩; exact ⟨w, le_trans hw h, rfl⟩

private lemma basisZcSpan_mono (K : Type*) [Field K] {m n : ℕ} (h : m ≤ n) :
    basisZcSpan K m ≤ basisZcSpan K n := by
  apply Submodule.span_mono
  rintro x ⟨t, ht, rfl⟩; exact ⟨t, le_trans ht h, rfl⟩

private lemma srCentralSpan_mono (K : Type*) [Field K] {m n : ℕ} (h : m ≤ n) :
    srCentralSpan K m ≤ srCentralSpan K n := by
  apply Submodule.span_mono
  rintro x ⟨a, b, c, d, hdeg, rfl⟩; exact ⟨a, b, c, d, le_trans hdeg h, rfl⟩

private lemma one_mem_srWordSpan (K : Type*) [Field K] (n : ℕ) :
    (1 : SpecialRacahAlg K) ∈ srWordSpan K n :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

private lemma gen_mem_srWordSpan (K : Type*) [Field K] (i : Fin 7) :
    srGen K i ∈ srWordSpan K (racahGenWeight i) :=
  Submodule.subset_span ⟨[i], by simp, by simp⟩

private lemma srGen0_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 0 ∈ srWordSpan K 2 := racahGenWeight_0 ▸ gen_mem_srWordSpan K 0

private lemma srGen1_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 1 ∈ srWordSpan K 2 := racahGenWeight_1 ▸ gen_mem_srWordSpan K 1

private lemma srGen2_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 2 ∈ srWordSpan K 3 := racahGenWeight_2 ▸ gen_mem_srWordSpan K 2

private lemma srGen3_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 3 ∈ srWordSpan K 1 := racahGenWeight_3 ▸ gen_mem_srWordSpan K 3

private lemma srGen4_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 4 ∈ srWordSpan K 1 := racahGenWeight_4 ▸ gen_mem_srWordSpan K 4

private lemma srGen5_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 5 ∈ srWordSpan K 2 := racahGenWeight_5 ▸ gen_mem_srWordSpan K 5

private lemma srGen6_mem_srWordSpan (K : Type*) [Field K] :
    srGen K 6 ∈ srWordSpan K 3 := racahGenWeight_6 ▸ gen_mem_srWordSpan K 6

private lemma mul_mem_srWordSpan (K : Type*) [Field K]
    {m n : ℕ} {x y : SpecialRacahAlg K} (hx : x ∈ srWordSpan K m) (hy : y ∈ srWordSpan K n) :
    x * y ∈ srWordSpan K (m + n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro a ⟨w₁, hw₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro b ⟨w₂, hw₂, rfl⟩
      refine Submodule.subset_span ⟨w₁ ++ w₂, ?_, ?_⟩
      · simp only [List.map_append, List.sum_append]; omega
      · simp only [List.map_append, List.prod_append]
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
    · intro c b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

private lemma pow_mem_srWordSpan (K : Type*) [Field K]
    {d : ℕ} {x : SpecialRacahAlg K} (hx : x ∈ srWordSpan K d) (k : ℕ) :
    x ^ k ∈ srWordSpan K (k * d) := by
  induction k with
  | zero => simp only [pow_zero, zero_mul]; exact one_mem_srWordSpan K 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_srWordSpan K ih hx

private lemma srGen_central_comm (K : Type*) [Field K]
    {c : Fin 7} (hc : 3 ≤ c.1) (x : SpecialRacahAlg K) :
    Commute (srGen K c) x := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (SpecialRacahRel K) x
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right _ _
  | grade1 g =>
    simpa only [Commute, SemiconjBy, srGen, srMk, freeRacahGen, map_mul] using
      RingQuot.mkAlgHom_rel K (SpecialRacahRel.central_comm (K := K) c hc g)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

private lemma one_mem_srCentralSpan (K : Type*) [Field K] (n : ℕ) :
    (1 : SpecialRacahAlg K) ∈ srCentralSpan K n :=
  Submodule.subset_span ⟨0, 0, 0, 0, by omega, by simp⟩

private lemma srGen_mem_srCentralSpan (K : Type*) [Field K]
    {c : Fin 7} (hc : 3 ≤ c.1) :
    srGen K c ∈ srCentralSpan K (racahGenWeight c) := by
  have hc' : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases hc' with rfl | rfl | rfl | rfl
  · rw [racahGenWeight_3]; exact Submodule.subset_span ⟨1, 0, 0, 0, by decide, by simp⟩
  · rw [racahGenWeight_4]; exact Submodule.subset_span ⟨0, 1, 0, 0, by decide, by simp⟩
  · rw [racahGenWeight_5]; exact Submodule.subset_span ⟨0, 0, 1, 0, by decide, by simp⟩
  · rw [racahGenWeight_6]; exact Submodule.subset_span ⟨0, 0, 0, 1, by decide, by simp⟩

private lemma srCentralSpan_comm (K : Type*) [Field K]
    {n : ℕ} {z : SpecialRacahAlg K} (hz : z ∈ srCentralSpan K n) (x : SpecialRacahAlg K) :
    Commute z x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, b, c, d, _, rfl⟩
    exact ((((srGen_central_comm K (c := 3) (by decide) x).pow_left a).mul_left
      ((srGen_central_comm K (c := 4) (by decide) x).pow_left b)).mul_left
      ((srGen_central_comm K (c := 5) (by decide) x).pow_left c)).mul_left
      ((srGen_central_comm K (c := 6) (by decide) x).pow_left d)
  · exact Commute.zero_left x
  · intro u v _ _ hu hv; exact hu.add_left hv
  · intro r u _ hu; exact hu.smul_left r

private lemma central_monomial_mul (K : Type*) [Field K]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    (srGen K 3 ^ a₁ * srGen K 4 ^ b₁ * srGen K 5 ^ c₁ * srGen K 6 ^ d₁) *
      (srGen K 3 ^ a₂ * srGen K 4 ^ b₂ * srGen K 5 ^ c₂ * srGen K 6 ^ d₂) =
      srGen K 3 ^ (a₁ + a₂) * srGen K 4 ^ (b₁ + b₂) *
        srGen K 5 ^ (c₁ + c₂) * srGen K 6 ^ (d₁ + d₂) := by
  have c4 : ∀ x, srGen K 4 ^ b₁ * x = x * srGen K 4 ^ b₁ :=
    fun x => ((srGen_central_comm K (c := 4) (by decide) x).pow_left b₁).eq
  have c5 : ∀ x, srGen K 5 ^ c₁ * x = x * srGen K 5 ^ c₁ :=
    fun x => ((srGen_central_comm K (c := 5) (by decide) x).pow_left c₁).eq
  have c6 : ∀ x, srGen K 6 ^ d₁ * x = x * srGen K 6 ^ d₁ :=
    fun x => ((srGen_central_comm K (c := 6) (by decide) x).pow_left d₁).eq
  calc (srGen K 3 ^ a₁ * srGen K 4 ^ b₁ * srGen K 5 ^ c₁ * srGen K 6 ^ d₁) *
        (srGen K 3 ^ a₂ * srGen K 4 ^ b₂ * srGen K 5 ^ c₂ * srGen K 6 ^ d₂)
      = srGen K 3 ^ a₁ * (srGen K 4 ^ b₁ * (srGen K 5 ^ c₁ * (srGen K 6 ^ d₁ *
          (srGen K 3 ^ a₂ * srGen K 4 ^ b₂ * srGen K 5 ^ c₂)))) * srGen K 6 ^ d₂ := by
        simp only [mul_assoc]
    _ = srGen K 3 ^ a₁ * (srGen K 4 ^ b₁ * (srGen K 5 ^ c₁ *
          (srGen K 3 ^ a₂ * srGen K 4 ^ b₂ * srGen K 5 ^ c₂))) *
          (srGen K 6 ^ d₁ * srGen K 6 ^ d₂) := by rw [c6]; simp only [mul_assoc]
    _ = srGen K 3 ^ a₁ * (srGen K 4 ^ b₁ * (srGen K 3 ^ a₂ * srGen K 4 ^ b₂)) *
          (srGen K 5 ^ c₁ * srGen K 5 ^ c₂) * (srGen K 6 ^ d₁ * srGen K 6 ^ d₂) := by
        rw [← mul_assoc (srGen K 5 ^ c₁) (srGen K 3 ^ a₂ * srGen K 4 ^ b₂) (srGen K 5 ^ c₂), c5]
        simp only [mul_assoc]
    _ = (srGen K 3 ^ a₁ * srGen K 3 ^ a₂) * (srGen K 4 ^ b₁ * srGen K 4 ^ b₂) *
          (srGen K 5 ^ c₁ * srGen K 5 ^ c₂) * (srGen K 6 ^ d₁ * srGen K 6 ^ d₂) := by
        rw [← mul_assoc (srGen K 4 ^ b₁) (srGen K 3 ^ a₂) (srGen K 4 ^ b₂), c4]
        simp only [mul_assoc]
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma mul_mem_srCentralSpan (K : Type*) [Field K]
    {m n : ℕ} {x y : SpecialRacahAlg K}
    (hx : x ∈ srCentralSpan K m) (hy : y ∈ srCentralSpan K n) :
    x * y ∈ srCentralSpan K (m + n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a₁, b₁, c₁, d₁, h₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a₂, b₂, c₂, d₂, h₂, rfl⟩
      rw [central_monomial_mul]
      exact Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by omega, rfl⟩
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

private lemma srCentralSpan_mul_basisZcSpan (K : Type*) [Field K]
    {m n : ℕ} {z x : SpecialRacahAlg K}
    (hz : z ∈ srCentralSpan K m) (hx : x ∈ basisZcSpan K n) :
    z * x ∈ basisZcSpan K (m + n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a₁, b₁, c₁, d₁, h₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a₂, b₂, c₂, d₂, i, j, k⟩, h₂, rfl⟩
      simp only [basisZcWeight_apply] at h₂
      refine Submodule.subset_span ⟨(a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, i, j, k), by
        simp only [basisZcWeight_apply]; omega, ?_⟩
      simp only [basisZcMonomial_apply, ← mul_assoc]
      rw [← central_monomial_mul]
      simp only [mul_assoc]
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

private lemma srCentralSpan_le_srWordSpan (K : Type*) [Field K] (n : ℕ) :
    srCentralSpan K n ≤ srWordSpan K n := by
  rw [srCentralSpan, Submodule.span_le]
  rintro _ ⟨a, b, c, d, hdeg, rfl⟩
  have hprod := mul_mem_srWordSpan K (mul_mem_srWordSpan K (mul_mem_srWordSpan K
    (pow_mem_srWordSpan K (srGen3_mem_srWordSpan K) a)
    (pow_mem_srWordSpan K (srGen4_mem_srWordSpan K) b))
    (pow_mem_srWordSpan K (srGen5_mem_srWordSpan K) c))
    (pow_mem_srWordSpan K (srGen6_mem_srWordSpan K) d)
  exact srWordSpan_mono K (by omega) hprod

private lemma basisZcSpan_le_srWordSpan (K : Type*) [Field K] (n : ℕ) :
    basisZcSpan K n ≤ srWordSpan K n := by
  rw [basisZcSpan, Submodule.span_le]
  rintro _ ⟨⟨a, b, c, d, i, j, k⟩, hdeg, rfl⟩
  simp only [basisZcWeight_apply] at hdeg
  have hc : srGen K 3 ^ a * srGen K 4 ^ b * srGen K 5 ^ c * srGen K 6 ^ d ∈
      srWordSpan K (a + b + 2 * c + 3 * d) :=
    srCentralSpan_le_srWordSpan K _ (Submodule.subset_span ⟨a, b, c, d, le_rfl, rfl⟩)
  have hj : srGen K 0 ^ i ∈ srWordSpan K (i * 2) :=
    pow_mem_srWordSpan K (srGen0_mem_srWordSpan K) i
  have hjb : srGen K 1 ^ j ∈ srWordSpan K (j * 2) :=
    pow_mem_srWordSpan K (srGen1_mem_srWordSpan K) j
  have hk : (if k then srGen K 2 else 1) ∈ srWordSpan K (3 * k.toNat) := by
    cases k
    · simpa using one_mem_srWordSpan K 0
    · simpa using srGen2_mem_srWordSpan K
  have hprod := mul_mem_srWordSpan K (mul_mem_srWordSpan K (mul_mem_srWordSpan K hc hj) hjb) hk
  exact srWordSpan_mono K (by omega) hprod

private lemma srCentralGens_mem_srCentralSpan (K : Type*) [Field K] :
    srMk K (freeH K) ∈ srCentralSpan K 1 ∧
    srMk K (freeY K) ∈ srCentralSpan K 1 ∧
    srMk K (freeRacahGen K 5) ∈ srCentralSpan K 2 ∧
    srMk K (freeRacahGen K 6) ∈ srCentralSpan K 3 := by
  have hh : srMk K (freeH K) ∈ srCentralSpan K 1 :=
    racahGenWeight_4 ▸ srGen_mem_srCentralSpan K (c := 4) (by decide)
  have hy : srMk K (freeY K) ∈ srCentralSpan K 1 := by
    rw [freeY, map_smul, map_add, map_smul]
    exact (srCentralSpan K 1).smul_mem _ ((srCentralSpan K 1).add_mem
      ((srCentralSpan K 1).smul_mem _
        (racahGenWeight_3 ▸ srGen_mem_srCentralSpan K (c := 3) (by decide))) hh)
  have hc2 : srMk K (freeRacahGen K 5) ∈ srCentralSpan K 2 :=
    racahGenWeight_5 ▸ srGen_mem_srCentralSpan K (c := 5) (by decide)
  have hc3 : srMk K (freeRacahGen K 6) ∈ srCentralSpan K 3 :=
    racahGenWeight_6 ▸ srGen_mem_srCentralSpan K (c := 6) (by decide)
  exact ⟨hh, hy, hc2, hc3⟩

private lemma srA_mem_srCentralSpan (K : Type*) [Field K] :
    srMk K (freeA K) ∈ srCentralSpan K 2 := by
  obtain ⟨hh, hy, hc2, _⟩ := srCentralGens_mem_srCentralSpan K
  rw [freeA, map_add, map_add, map_pow, map_smul, map_pow]
  have hh2 : srMk K (freeH K) ^ 2 ∈ srCentralSpan K 2 := by
    simpa [sq] using mul_mem_srCentralSpan K hh hh
  have hy2 : srMk K (freeY K) ^ 2 ∈ srCentralSpan K 2 := by
    simpa [sq] using mul_mem_srCentralSpan K hy hy
  exact (srCentralSpan K 2).add_mem ((srCentralSpan K 2).add_mem hh2
    ((srCentralSpan K 2).smul_mem _ hy2)) hc2

private lemma srBp_Bm_mem_of_filt {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : ℕ → Submodule K A)
    (hone : (1 : A) ∈ F 1)
    (hmul : ∀ {m n} {x y : A}, x ∈ F m → y ∈ F n → x * y ∈ F (m + n))
    {y h c2 c3 : A} (hy : y ∈ F 1) (hh : h ∈ F 1) (hc2 : c2 ∈ F 2) (hc3 : c3 ∈ F 3) :
    ((3 : K) • y - h) *
      ((4 : K)⁻¹ • ((2 - y - h) * c2) - (3 : K)⁻¹ • c3 +
        (8 : K)⁻¹ • ((y - 2 + h) * (y + 2 + h) * (y + h))) ∈ F 4 ∧
    ((3 : K) • y + h) *
      ((4 : K)⁻¹ • ((2 - y + h) * c2) - (3 : K)⁻¹ • c3 +
        (8 : K)⁻¹ • ((y - 2 - h) * (y + 2 - h) * (y - h))) ∈ F 4 := by
  have h2 : (2 : A) ∈ F 1 := by
    have : (2 : A) = (2 : K) • (1 : A) := by rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [this]; exact (F 1).smul_mem _ hone
  have f1 : (3 : K) • y - h ∈ F 1 := (F 1).sub_mem ((F 1).smul_mem _ hy) hh
  have f2 : (3 : K) • y + h ∈ F 1 := (F 1).add_mem ((F 1).smul_mem _ hy) hh
  have g1 : 2 - y - h ∈ F 1 := (F 1).sub_mem ((F 1).sub_mem h2 hy) hh
  have g2 : 2 - y + h ∈ F 1 := (F 1).add_mem ((F 1).sub_mem h2 hy) hh
  have p1 : (y - 2 + h) * (y + 2 + h) * (y + h) ∈ F 3 :=
    hmul (hmul ((F 1).add_mem ((F 1).sub_mem hy h2) hh) ((F 1).add_mem ((F 1).add_mem hy h2) hh))
      ((F 1).add_mem hy hh)
  have p2 : (y - 2 - h) * (y + 2 - h) * (y - h) ∈ F 3 :=
    hmul (hmul ((F 1).sub_mem ((F 1).sub_mem hy h2) hh) ((F 1).sub_mem ((F 1).add_mem hy h2) hh))
      ((F 1).sub_mem hy hh)
  refine ⟨hmul f1 ((F 3).add_mem ((F 3).sub_mem ((F 3).smul_mem _ (hmul g1 hc2))
    ((F 3).smul_mem _ hc3)) ((F 3).smul_mem _ p1)),
    hmul f2 ((F 3).add_mem ((F 3).sub_mem ((F 3).smul_mem _ (hmul g2 hc2))
    ((F 3).smul_mem _ hc3)) ((F 3).smul_mem _ p2))⟩

private lemma srGammaRHS_mem_of_filt {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : ℕ → Submodule K A) (hmono : ∀ {m n}, m ≤ n → F m ≤ F n)
    (hone : (1 : A) ∈ F 1)
    (hmul : ∀ {m n} {x y : A}, x ∈ F m → y ∈ F n → x * y ∈ F (m + n))
    {y h c2 c3 : A} (hy : y ∈ F 1) (hh : h ∈ F 1) (hc2 : c2 ∈ F 2) (hc3 : c3 ∈ F 3) :
    (2 : K)⁻¹ • (y ^ 2 + h ^ 2) ^ 2 * (1 - c2) - (8 : K)⁻¹ • (h ^ 2 - y ^ 2) ^ 3 +
      (2 : K) • (h ^ 2 * y ^ 2) -
      ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2) * ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2 - c2) -
      (6 : K)⁻¹ • y * ((3 : K) • h ^ 2 - (11 : K) • y ^ 2) * ((3 : K) • c2 - (2 : K) • c3) +
      (8 : K)⁻¹ • c2 * (h ^ 2 + (3 : K) • y ^ 2) * ((5 : K) • h ^ 2 - y ^ 2 + 4) ∈ F 6 := by
  have hy2 : y ^ 2 ∈ F 2 := by simpa [sq] using hmul hy hy
  have hh2 : h ^ 2 ∈ F 2 := by simpa [sq] using hmul hh hh
  have h1_2 : (1 : A) ∈ F 2 := hmono (by omega) hone
  have h4_2 : (4 : A) ∈ F 2 := by
    have : (4 : A) = (4 : K) • (1 : A) := by rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [this]; exact (F 2).smul_mem _ h1_2
  have s1 : (2 : K)⁻¹ • (y ^ 2 + h ^ 2) ^ 2 * (1 - c2) ∈ F 6 := by
    have ha : (y ^ 2 + h ^ 2) ^ 2 ∈ F 4 := by
      simpa [sq] using hmul ((F 2).add_mem hy2 hh2) ((F 2).add_mem hy2 hh2)
    exact hmul ((F 4).smul_mem _ ha) ((F 2).sub_mem h1_2 hc2)
  have s2 : (8 : K)⁻¹ • (h ^ 2 - y ^ 2) ^ 3 ∈ F 6 := by
    have hd : h ^ 2 - y ^ 2 ∈ F 2 := (F 2).sub_mem hh2 hy2
    have h3 : (h ^ 2 - y ^ 2) ^ 3 ∈ F 6 := by
      rw [pow_succ, sq]; exact hmul (hmul hd hd) hd
    exact (F 6).smul_mem _ h3
  have s3 : (2 : K) • (h ^ 2 * y ^ 2) ∈ F 6 :=
    hmono (by omega) ((F 4).smul_mem _ (hmul hh2 hy2))
  have s4 : ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2) *
      ((3 : K)⁻¹ • c3 + (2 : K) • y + y * c2 - c2) ∈ F 6 := by
    have hu : (3 : K)⁻¹ • c3 + (2 : K) • y + y * c2 ∈ F 3 :=
      (F 3).add_mem ((F 3).add_mem ((F 3).smul_mem _ hc3)
        ((F 3).smul_mem _ (hmono (by omega) hy))) (hmul hy hc2)
    exact hmul hu ((F 3).sub_mem hu (hmono (by omega) hc2))
  have s5 : (6 : K)⁻¹ • y * ((3 : K) • h ^ 2 - (11 : K) • y ^ 2) *
      ((3 : K) • c2 - (2 : K) • c3) ∈ F 6 :=
    hmul (hmul ((F 1).smul_mem _ hy) ((F 2).sub_mem ((F 2).smul_mem _ hh2)
      ((F 2).smul_mem _ hy2)))
      ((F 3).sub_mem ((F 3).smul_mem _ (hmono (by omega) hc2)) ((F 3).smul_mem _ hc3))
  have s6 : (8 : K)⁻¹ • c2 * (h ^ 2 + (3 : K) • y ^ 2) *
      ((5 : K) • h ^ 2 - y ^ 2 + 4) ∈ F 6 :=
    hmul (hmul ((F 2).smul_mem _ hc2) ((F 2).add_mem hh2 ((F 2).smul_mem _ hy2)))
      ((F 2).add_mem ((F 2).sub_mem ((F 2).smul_mem _ hh2) hy2) h4_2)
  exact (F 6).add_mem ((F 6).sub_mem ((F 6).sub_mem ((F 6).add_mem
    ((F 6).sub_mem s1 s2) s3) s4) s5) s6

private lemma srBp_mem_srCentralSpan (K : Type*) [Field K] :
    srMk K (freeBp K) ∈ srCentralSpan K 4 := by
  obtain ⟨hh, hy, hc2, hc3⟩ := srCentralGens_mem_srCentralSpan K
  have h := (srBp_Bm_mem_of_filt (srCentralSpan K) (one_mem_srCentralSpan K 1)
    (fun hx hy => mul_mem_srCentralSpan K hx hy) hy hh hc2 hc3).1
  simpa only [freeBp, map_mul, map_add, map_sub, map_smul, map_ofNat] using h

private lemma srBm_mem_srCentralSpan (K : Type*) [Field K] :
    srMk K (freeBm K) ∈ srCentralSpan K 4 := by
  obtain ⟨hh, hy, hc2, hc3⟩ := srCentralGens_mem_srCentralSpan K
  have h := (srBp_Bm_mem_of_filt (srCentralSpan K) (one_mem_srCentralSpan K 1)
    (fun hx hy => mul_mem_srCentralSpan K hx hy) hy hh hc2 hc3).2
  simpa only [freeBm, map_mul, map_add, map_sub, map_smul, map_ofNat] using h

private lemma srGammaRHS_mem_srCentralSpan (K : Type*) [Field K] :
    srMk K (freeGammaRHS K) ∈ srCentralSpan K 6 := by
  obtain ⟨hh, hy, hc2, hc3⟩ := srCentralGens_mem_srCentralSpan K
  have h := srGammaRHS_mem_of_filt (srCentralSpan K) (fun h => srCentralSpan_mono K h)
    (one_mem_srCentralSpan K 1) (fun hx hy => mul_mem_srCentralSpan K hx hy) hy hh hc2 hc3
  simpa only [freeGammaRHS, map_mul, map_add, map_sub, map_smul, map_pow, map_one,
    map_ofNat] using h

private lemma srJbar_mul_srJ_sub (K : Type*) [Field K] :
    srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1 ∈ srWordSpan K 3 := by
  have hrel : srGen K 0 * srGen K 1 - srGen K 1 * srGen K 0 = srGen K 2 := by
    have h := RingQuot.mkAlgHom_rel K (SpecialRacahRel.comm_J_Jbar (K := K))
    simpa only [srGen, srMk, map_sub, map_mul] using h
  rw [show srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1 = -srGen K 2 by
    rw [← hrel]; abel]
  exact (srWordSpan K 3).neg_mem (srGen2_mem_srWordSpan K)

private lemma srK_mul_srJ_sub (K : Type*) [Field K] :
    srGen K 2 * srGen K 0 - srGen K 0 * srGen K 2 ∈ srWordSpan K 4 := by
  have hrel : srGen K 0 * srGen K 2 - srGen K 2 * srGen K 0 =
      (2 : K) • srGen K 0 ^ 2 + (2 : K) • (srGen K 0 * srGen K 1 + srGen K 1 * srGen K 0) -
        srMk K (freeA K) * srGen K 0 + srMk K (freeBp K) := by
    simpa only [srGen, srMk, map_sub, map_add, map_mul, map_smul, map_pow] using
      RingQuot.mkAlgHom_rel K (SpecialRacahRel.comm_J_K (K := K))
  have heq : srGen K 2 * srGen K 0 - srGen K 0 * srGen K 2 =
      -((2 : K) • srGen K 0 ^ 2 + (2 : K) • (srGen K 0 * srGen K 1 + srGen K 1 * srGen K 0) -
        srMk K (freeA K) * srGen K 0 + srMk K (freeBp K)) := by rw [← hrel]; abel
  rw [heq]
  have h0 := srGen0_mem_srWordSpan K
  have h1 := srGen1_mem_srWordSpan K
  have h02 : srGen K 0 ^ 2 ∈ srWordSpan K 4 := by
    rw [sq]; exact srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h0 h0)
  have h01 : srGen K 0 * srGen K 1 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h0 h1)
  have h10 : srGen K 1 * srGen K 0 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h1 h0)
  have hA0 : srMk K (freeA K) * srGen K 0 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega)
      (mul_mem_srWordSpan K (srCentralSpan_le_srWordSpan K 2 (srA_mem_srCentralSpan K)) h0)
  have hBp : srMk K (freeBp K) ∈ srWordSpan K 4 :=
    srCentralSpan_le_srWordSpan K 4 (srBp_mem_srCentralSpan K)
  exact (srWordSpan K 4).neg_mem ((srWordSpan K 4).add_mem ((srWordSpan K 4).sub_mem
    ((srWordSpan K 4).add_mem ((srWordSpan K 4).smul_mem _ h02)
      ((srWordSpan K 4).smul_mem _ ((srWordSpan K 4).add_mem h01 h10))) hA0) hBp)

private lemma srK_mul_srJbar_sub (K : Type*) [Field K] :
    srGen K 2 * srGen K 1 - srGen K 1 * srGen K 2 ∈ srWordSpan K 4 := by
  have hrel : srGen K 2 * srGen K 1 - srGen K 1 * srGen K 2 =
      (2 : K) • srGen K 1 ^ 2 + (2 : K) • (srGen K 0 * srGen K 1 + srGen K 1 * srGen K 0) -
        srMk K (freeA K) * srGen K 1 + srMk K (freeBm K) := by
    simpa only [srGen, srMk, map_sub, map_add, map_mul, map_smul, map_pow] using
      RingQuot.mkAlgHom_rel K (SpecialRacahRel.comm_K_Jbar (K := K))
  rw [hrel]
  have h0 := srGen0_mem_srWordSpan K
  have h1 := srGen1_mem_srWordSpan K
  have h12 : srGen K 1 ^ 2 ∈ srWordSpan K 4 := by
    rw [sq]; exact srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h1 h1)
  have h01 : srGen K 0 * srGen K 1 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h0 h1)
  have h10 : srGen K 1 * srGen K 0 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h1 h0)
  have hA1 : srMk K (freeA K) * srGen K 1 ∈ srWordSpan K 4 :=
    srWordSpan_mono K (by omega)
      (mul_mem_srWordSpan K (srCentralSpan_le_srWordSpan K 2 (srA_mem_srCentralSpan K)) h1)
  have hBm : srMk K (freeBm K) ∈ srWordSpan K 4 :=
    srCentralSpan_le_srWordSpan K 4 (srBm_mem_srCentralSpan K)
  exact (srWordSpan K 4).add_mem ((srWordSpan K 4).sub_mem
    ((srWordSpan K 4).add_mem ((srWordSpan K 4).smul_mem _ h12)
      ((srWordSpan K 4).smul_mem _ ((srWordSpan K 4).add_mem h01 h10))) hA1) hBm

private lemma pow_srJbar_mul_srJ_sub (K : Type*) [Field K] (j : ℕ) :
    srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j ∈ srWordSpan K (2 * j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : srGen K 1 ^ (j + 1) * srGen K 0 - srGen K 0 * srGen K 1 ^ (j + 1) =
        srGen K 1 ^ j * (srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1) +
          (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 1 := by
      rw [pow_succ]; simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [hsplit]
    have t1 : srGen K 1 ^ j * (srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1) ∈
        srWordSpan K (2 * (j + 1) + 1) :=
      srWordSpan_mono K (by omega)
        (mul_mem_srWordSpan K (pow_mem_srWordSpan K (srGen1_mem_srWordSpan K) j)
          (srJbar_mul_srJ_sub K))
    have t2 : (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 1 ∈
        srWordSpan K (2 * (j + 1) + 1) :=
      srWordSpan_mono K (by omega) (mul_mem_srWordSpan K ih (srGen1_mem_srWordSpan K))
    exact (srWordSpan K _).add_mem t1 t2

private lemma pow_srJbar_mul_srJ_sq_sub (K : Type*) [Field K] (j : ℕ) :
    srGen K 1 ^ j * srGen K 0 ^ 2 - srGen K 0 ^ 2 * srGen K 1 ^ j ∈ srWordSpan K (2 * j + 3) := by
  have hsplit : srGen K 1 ^ j * srGen K 0 ^ 2 - srGen K 0 ^ 2 * srGen K 1 ^ j =
      (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 0 +
        srGen K 0 * (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) := by
    rw [sq]; simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hsplit]
  have t1 : (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 0 ∈
      srWordSpan K (2 * j + 3) :=
    srWordSpan_mono K (by omega)
      (mul_mem_srWordSpan K (pow_srJbar_mul_srJ_sub K j) (srGen0_mem_srWordSpan K))
  have t2 : srGen K 0 * (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) ∈
      srWordSpan K (2 * j + 3) :=
    srWordSpan_mono K (by omega)
      (mul_mem_srWordSpan K (srGen0_mem_srWordSpan K) (pow_srJbar_mul_srJ_sub K j))
  exact (srWordSpan K _).add_mem t1 t2

private lemma srK_sq_sub_mem (K : Type*) [Field K] :
    srGen K 2 ^ 2 -
      ((4 : K) • (srGen K 0 ^ 2 * srGen K 1) + (4 : K) • (srGen K 0 * srGen K 1 ^ 2) -
        (2 : K) • (srMk K (freeA K) * (srGen K 0 * srGen K 1)) +
        (2 : K) • ((srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0) +
        (2 : K) • ((srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1) -
        srMk K (freeGammaRHS K)) ∈ srWordSpan K 5 := by
  have hrel := RingQuot.mkAlgHom_rel K (SpecialRacahRel.special_gamma (K := K))
  simp only [freeGamma, map_sub, map_add, map_mul, map_smul, map_pow] at hrel
  change (2 : K) • (srGen K 0 ^ 2 * srGen K 1 + srGen K 1 * srGen K 0 ^ 2) +
    (2 : K) • (srGen K 0 * srGen K 1 ^ 2 + srGen K 1 ^ 2 * srGen K 0) - srGen K 2 ^ 2 -
    (4 : K) • (srGen K 0 + srGen K 1) ^ 2 -
    srMk K (freeA K) * (srGen K 0 * srGen K 1 + srGen K 1 * srGen K 0) +
    (2 : K) • (srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0 +
    (2 : K) • (srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1 =
    srMk K (freeGammaRHS K) at hrel
  have heq : srGen K 2 ^ 2 -
      ((4 : K) • (srGen K 0 ^ 2 * srGen K 1) + (4 : K) • (srGen K 0 * srGen K 1 ^ 2) -
        (2 : K) • (srMk K (freeA K) * (srGen K 0 * srGen K 1)) +
        (2 : K) • ((srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0) +
        (2 : K) • ((srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1) -
        srMk K (freeGammaRHS K)) =
      (2 : K) • (srGen K 1 * srGen K 0 ^ 2 - srGen K 0 ^ 2 * srGen K 1) +
        (2 : K) • (srGen K 1 ^ 2 * srGen K 0 - srGen K 0 * srGen K 1 ^ 2) -
        (4 : K) • (srGen K 0 + srGen K 1) ^ 2 -
        srMk K (freeA K) * (srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1) := by
    have smul2 : ∀ z : SpecialRacahAlg K, (2 : K) • z = (2 : ℕ) • z := fun z => by
      rw [Algebra.smul_def, map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]
    have smul4 : ∀ z : SpecialRacahAlg K, (4 : K) • z = (4 : ℕ) • z := fun z => by
      rw [Algebra.smul_def, map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← hrel]
    simp only [smul2, smul4, sq, add_mul, mul_add, mul_sub, mul_assoc,
      smul_add, smul_sub, smul_mul_assoc]
    abel
  rw [heq]
  have e1 : srGen K 1 * srGen K 0 ^ 2 - srGen K 0 ^ 2 * srGen K 1 ∈ srWordSpan K 5 := by
    simpa using pow_srJbar_mul_srJ_sq_sub K 1
  have e2 : srGen K 1 ^ 2 * srGen K 0 - srGen K 0 * srGen K 1 ^ 2 ∈ srWordSpan K 5 :=
    srWordSpan_mono K (by omega) (pow_srJbar_mul_srJ_sub K 2)
  have e3 : (srGen K 0 + srGen K 1) ^ 2 ∈ srWordSpan K 5 := by
    have h01 : srGen K 0 + srGen K 1 ∈ srWordSpan K 2 :=
      (srWordSpan K 2).add_mem (srGen0_mem_srWordSpan K) (srGen1_mem_srWordSpan K)
    rw [sq]
    exact srWordSpan_mono K (by omega) (mul_mem_srWordSpan K h01 h01)
  have e4 : srMk K (freeA K) * (srGen K 1 * srGen K 0 - srGen K 0 * srGen K 1) ∈ srWordSpan K 5 :=
    srWordSpan_mono K (by omega)
      (mul_mem_srWordSpan K (srCentralSpan_le_srWordSpan K 2 (srA_mem_srCentralSpan K))
        (srJbar_mul_srJ_sub K))
  exact (srWordSpan K 5).sub_mem ((srWordSpan K 5).sub_mem ((srWordSpan K 5).add_mem
    ((srWordSpan K 5).smul_mem _ e1) ((srWordSpan K 5).smul_mem _ e2))
    ((srWordSpan K 5).smul_mem _ e3)) e4

private lemma srWordSpan_le_basisZcSpan (K : Type*) [Field K] (n : ℕ) :
    srWordSpan K n ≤ basisZcSpan K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmul_gen : ∀ (t : BasisZcIdx) (g : Fin 7),
        basisZcWeight t + racahGenWeight g ≤ n →
        basisZcMonomial K t * srGen K g ∈ basisZcSpan K n := by
      rintro ⟨a, b, c, d, i, j, k⟩ g hle
      simp only [basisZcWeight_apply] at hle
      let C : SpecialRacahAlg K :=
        srGen K 3 ^ a * srGen K 4 ^ b * srGen K 5 ^ c * srGen K 6 ^ d
      have hC_cent : C ∈ srCentralSpan K (a + b + 2 * c + 3 * d) :=
        Submodule.subset_span ⟨a, b, c, d, le_rfl, rfl⟩
      have hC_word : C ∈ srWordSpan K (a + b + 2 * c + 3 * d) :=
        srCentralSpan_le_srWordSpan K _ hC_cent
      have hJi : srGen K 0 ^ i ∈ srWordSpan K (i * 2) :=
        pow_mem_srWordSpan K (srGen0_mem_srWordSpan K) i
      have hJbj : srGen K 1 ^ j ∈ srWordSpan K (j * 2) :=
        pow_mem_srWordSpan K (srGen1_mem_srWordSpan K) j
      have hCJ : C * srGen K 0 ^ i ∈ srWordSpan K (a + b + 2 * c + 3 * d + i * 2) :=
        mul_mem_srWordSpan K hC_word hJi
      have hCJJb : C * srGen K 0 ^ i * srGen K 1 ^ j ∈
          srWordSpan K (a + b + 2 * c + 3 * d + i * 2 + j * 2) :=
        mul_mem_srWordSpan K hCJ hJbj
      have hih : ∀ {m : ℕ} {x : SpecialRacahAlg K},
          m < n → x ∈ srWordSpan K m → x ∈ basisZcSpan K n :=
        fun hm hx => basisZcSpan_mono K (le_of_lt hm) (ih _ hm hx)
      by_cases hg : 3 ≤ g.1
      · rw [← (srGen_central_comm K hg _).eq]
        exact basisZcSpan_mono K (by simp only [basisZcWeight_apply]; omega)
          (srCentralSpan_mul_basisZcSpan K (srGen_mem_srCentralSpan K hg)
            (Submodule.subset_span ⟨(a, b, c, d, i, j, k), le_rfl, rfl⟩))
      · have hg' : g = 0 ∨ g = 1 ∨ g = 2 := by omega
        rcases hg' with rfl | rfl | rfl
        · -- g = 0 (J)
          have hwt0 : racahGenWeight 0 = 2 := racahGenWeight_0
          rw [hwt0] at hle
          cases k
          · simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one]
            have hdecomp : C * srGen K 0 ^ i * srGen K 1 ^ j * srGen K 0 =
                basisZcMonomial K (a, b, c, d, i + 1, j, false) +
                C * srGen K 0 ^ i * (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) := by
              simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one,
                pow_succ, C, mul_sub, mul_assoc]
              abel
            rw [hdecomp]
            refine (basisZcSpan K n).add_mem (Submodule.subset_span
              ⟨(a, b, c, d, i + 1, j, false), by simp; omega, rfl⟩) ?_
            exact hih (by simp at hle; omega)
              (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sub K j))
          · simp only [basisZcMonomial_apply, ↓reduceIte]
            have hdecomp : C * srGen K 0 ^ i * srGen K 1 ^ j * srGen K 2 * srGen K 0 =
                basisZcMonomial K (a, b, c, d, i + 1, j, true) +
                C * srGen K 0 ^ i *
                  (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 2 +
                C * srGen K 0 ^ i * srGen K 1 ^ j *
                  (srGen K 2 * srGen K 0 - srGen K 0 * srGen K 2) := by
              simp only [basisZcMonomial_apply, ↓reduceIte, pow_succ, C,
                mul_sub, sub_mul, mul_assoc]
              abel
            rw [hdecomp]
            refine (basisZcSpan K n).add_mem ((basisZcSpan K n).add_mem (Submodule.subset_span
              ⟨(a, b, c, d, i + 1, j, true), by simp at hle ⊢; omega, rfl⟩) ?_) ?_
            · exact hih (by simp at hle; omega)
                (mul_mem_srWordSpan K (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sub K j))
                  (srGen2_mem_srWordSpan K))
            · exact hih (by simp at hle; omega) (mul_mem_srWordSpan K hCJJb (srK_mul_srJ_sub K))
        · -- g = 1 (J̄)
          have hwt1 : racahGenWeight 1 = 2 := racahGenWeight_1
          rw [hwt1] at hle
          cases k
          · simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one]
            refine Submodule.subset_span ⟨(a, b, c, d, i, j +
              1, false), by simp at hle ⊢; omega, ?_⟩
            simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, pow_succ,
              mul_assoc]
          · simp only [basisZcMonomial_apply, ↓reduceIte]
            have hdecomp : C * srGen K 0 ^ i * srGen K 1 ^ j * srGen K 2 * srGen K 1 =
                basisZcMonomial K (a, b, c, d, i, j + 1, true) +
                C * srGen K 0 ^ i * srGen K 1 ^ j *
                  (srGen K 2 * srGen K 1 - srGen K 1 * srGen K 2) := by
              simp only [basisZcMonomial_apply, ↓reduceIte, pow_succ, C,
                mul_sub, mul_assoc]
              abel
            rw [hdecomp]
            refine (basisZcSpan K n).add_mem (Submodule.subset_span
              ⟨(a, b, c, d, i, j + 1, true), by simp at hle ⊢; omega, rfl⟩) ?_
            exact hih (by simp at hle; omega) (mul_mem_srWordSpan K hCJJb (srK_mul_srJbar_sub K))
        · -- g = 2 (K)
          have hwt2 : racahGenWeight 2 = 3 := racahGenWeight_2
          rw [hwt2] at hle
          cases k
          · simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one]
            exact Submodule.subset_span ⟨(a, b, c, d, i, j, true), by simp at hle ⊢; omega, by
              simp [basisZcMonomial_apply]⟩
          · simp only [basisZcMonomial_apply, ↓reduceIte]
            simp only [Bool.toNat_true] at hle
            let base : SpecialRacahAlg K := C * srGen K 0 ^ i * srGen K 1 ^ j
            have hbase_mem : base ∈ basisZcSpan K (a + b + 2 * c + 3 * d + 2 * i + 2 * j) :=
              Submodule.subset_span ⟨(a, b, c, d, i, j, false), by simp; omega, by
                simp [basisZcMonomial_apply, base, C]⟩
            let Q : SpecialRacahAlg K :=
              (4 : K) • (srGen K 0 ^ 2 * srGen K 1) + (4 : K) • (srGen K 0 * srGen K 1 ^ 2) -
              (2 : K) • (srMk K (freeA K) * (srGen K 0 * srGen K 1)) +
              (2 : K) • ((srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0) +
              (2 : K) • ((srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1) -
              srMk K (freeGammaRHS K)
            have hK2 : base * srGen K 2 * srGen K 2 =
                base * Q + base * (srGen K 2 ^ 2 - Q) := by
              rw [sq]; simp only [mul_sub, mul_assoc]; abel
            change base * srGen K 2 * srGen K 2 ∈ basisZcSpan K n
            rw [hK2]
            have hErr : base * (srGen K 2 ^ 2 - Q) ∈ basisZcSpan K n :=
              hih (by omega) (mul_mem_srWordSpan K hCJJb (srK_sq_sub_mem K))
            have hQ1 : base * (srGen K 0 ^ 2 * srGen K 1) ∈ basisZcSpan K n := by
              have hd : base * (srGen K 0 ^ 2 * srGen K 1) =
                  basisZcMonomial K (a, b, c, d, i + 2, j + 1, false) +
                  C * srGen K 0 ^ i *
                    (srGen K 1 ^ j * srGen K 0 ^ 2 - srGen K 0 ^ 2 * srGen K 1 ^ j) *
                    srGen K 1 := by
                simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, base,
                  C, pow_add, pow_one, mul_sub, sub_mul, mul_assoc]
                abel
              rw [hd]
              exact (basisZcSpan K n).add_mem
                (Submodule.subset_span ⟨(a, b, c, d, i + 2, j + 1, false), by simp; omega, rfl⟩)
                (hih (by omega) (mul_mem_srWordSpan K
                  (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sq_sub K j))
                  (srGen1_mem_srWordSpan K)))
            have hQ2 : base * (srGen K 0 * srGen K 1 ^ 2) ∈ basisZcSpan K n := by
              have hd : base * (srGen K 0 * srGen K 1 ^ 2) =
                  basisZcMonomial K (a, b, c, d, i + 1, j + 2, false) +
                  C * srGen K 0 ^ i *
                    (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 1 ^ 2 := by
                simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, base,
                  C, pow_add, pow_one, mul_sub, sub_mul, mul_assoc]
                abel
              rw [hd]
              exact (basisZcSpan K n).add_mem
                (Submodule.subset_span ⟨(a, b, c, d, i + 1, j + 2, false), by simp; omega, rfl⟩)
                (hih (by omega) (mul_mem_srWordSpan K
                  (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sub K j))
                  (pow_mem_srWordSpan K (srGen1_mem_srWordSpan K) 2)))
            have hQ3 : base * (srMk K (freeA K) * (srGen K 0 * srGen K 1)) ∈ basisZcSpan K n := by
              have hcomm := (srCentralSpan_comm K (srA_mem_srCentralSpan K) base).eq
              have hd : base * (srMk K (freeA K) * (srGen K 0 * srGen K 1)) =
                  srMk K (freeA K) * basisZcMonomial K (a, b, c, d, i + 1, j + 1, false) +
                  srMk K (freeA K) * (C * srGen K 0 ^ i *
                    (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j) * srGen K 1) := by
                rw [← mul_assoc, ← hcomm]
                simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, base,
                  C, pow_add, pow_one, mul_sub, sub_mul, mul_assoc]
                abel
              rw [hd]
              exact (basisZcSpan K n).add_mem
                (basisZcSpan_mono K (by simp only [basisZcWeight_apply, Bool.toNat_false]; omega)
                  (srCentralSpan_mul_basisZcSpan K (srA_mem_srCentralSpan K)
                    (Submodule.subset_span ⟨(a, b, c, d, i + 1, j + 1, false), le_rfl, rfl⟩)))
                (hih (by omega) (mul_mem_srWordSpan K
                  (srCentralSpan_le_srWordSpan K 2 (srA_mem_srCentralSpan K))
                  (mul_mem_srWordSpan K (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sub K j))
                    (srGen1_mem_srWordSpan K))))
            have hQ4 : base * ((srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0) ∈
                basisZcSpan K n := by
              have hBA : srMk K (freeBm K) + srMk K (freeA K) ∈ srCentralSpan K 4 :=
                (srCentralSpan K 4).add_mem (srBm_mem_srCentralSpan K)
                  (srCentralSpan_mono K (by omega) (srA_mem_srCentralSpan K))
              have hcomm := (srCentralSpan_comm K hBA base).eq
              have hd : base * ((srMk K (freeBm K) + srMk K (freeA K)) * srGen K 0) =
                  (srMk K (freeBm K) + srMk K (freeA K)) *
                    basisZcMonomial K (a, b, c, d, i + 1, j, false) +
                  (srMk K (freeBm K) + srMk K (freeA K)) * (C * srGen K 0 ^ i *
                    (srGen K 1 ^ j * srGen K 0 - srGen K 0 * srGen K 1 ^ j)) := by
                rw [← mul_assoc, ← hcomm]
                simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, base,
                  C, pow_add, pow_one, add_mul, mul_sub, mul_assoc]
                abel
              rw [hd]
              exact (basisZcSpan K n).add_mem
                (basisZcSpan_mono K (by simp only [basisZcWeight_apply, Bool.toNat_false]; omega)
                  (srCentralSpan_mul_basisZcSpan K hBA
                    (Submodule.subset_span ⟨(a, b, c, d, i + 1, j, false), le_rfl, rfl⟩)))
                (hih (by omega) (mul_mem_srWordSpan K (srCentralSpan_le_srWordSpan K 4 hBA)
                  (mul_mem_srWordSpan K hCJ (pow_srJbar_mul_srJ_sub K j))))
            have hQ5 : base * ((srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1) ∈
                basisZcSpan K n := by
              have hBA : srMk K (freeBp K) + srMk K (freeA K) ∈ srCentralSpan K 4 :=
                (srCentralSpan K 4).add_mem (srBp_mem_srCentralSpan K)
                  (srCentralSpan_mono K (by omega) (srA_mem_srCentralSpan K))
              have hcomm := (srCentralSpan_comm K hBA base).eq
              have hd : base * ((srMk K (freeBp K) + srMk K (freeA K)) * srGen K 1) =
                  (srMk K (freeBp K) + srMk K (freeA K)) *
                    basisZcMonomial K (a, b, c, d, i, j + 1, false) := by
                rw [← mul_assoc, ← hcomm]
                simp only [basisZcMonomial_apply, Bool.false_eq_true, ↓reduceIte, mul_one, base,
                  C, pow_succ, mul_assoc]
              rw [hd]
              exact basisZcSpan_mono K (by simp only [basisZcWeight_apply, Bool.toNat_false]; omega)
                (srCentralSpan_mul_basisZcSpan K hBA
                  (Submodule.subset_span ⟨(a, b, c, d, i, j + 1, false), le_rfl, rfl⟩))
            have hQ6 : base * srMk K (freeGammaRHS K) ∈ basisZcSpan K n := by
              rw [← (srCentralSpan_comm K (srGammaRHS_mem_srCentralSpan K) base).eq]
              exact basisZcSpan_mono K (by omega)
                (srCentralSpan_mul_basisZcSpan K (srGammaRHS_mem_srCentralSpan K) hbase_mem)
            have hBQ : base * Q ∈ basisZcSpan K n := by
              dsimp only [Q]
              simp only [mul_add, mul_sub, mul_smul_comm]
              exact (basisZcSpan K n).sub_mem ((basisZcSpan K n).add_mem
                ((basisZcSpan K n).add_mem ((basisZcSpan K n).sub_mem
                  ((basisZcSpan K n).add_mem ((basisZcSpan K n).smul_mem _ hQ1)
                    ((basisZcSpan K n).smul_mem _ hQ2))
                  ((basisZcSpan K n).smul_mem _ hQ3))
                  ((basisZcSpan K n).smul_mem _ hQ4))
                ((basisZcSpan K n).smul_mem _ hQ5)) hQ6
            exact (basisZcSpan K n).add_mem hBQ hErr
    rw [srWordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    induction w using List.reverseRecOn with
    | nil =>
      exact Submodule.subset_span ⟨(0, 0, 0, 0, 0, 0, false), by simp, by
        simp [basisZcMonomial_apply]⟩
    | append_singleton l g _ =>
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.prod_append, List.prod_singleton] at hw ⊢
      have hg_pos : 0 < racahGenWeight g := by
        rw [racahGenWeight_def]
        fin_cases g <;> decide
      have hl_mem : (l.map (srGen K)).prod ∈ basisZcSpan K (l.map racahGenWeight).sum :=
        ih _ (by omega) (Submodule.subset_span ⟨l, le_rfl, rfl⟩)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hl_mem
      · rintro _ ⟨t, ht, rfl⟩
        exact hmul_gen t g (by omega)
      · simp only [zero_mul]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

private lemma exists_mem_srWordSpan (K : Type*) [Field K] (x : SpecialRacahAlg K) :
    ∃ n : ℕ, x ∈ srWordSpan K n := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (SpecialRacahRel K) x
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨0, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (srWordSpan K 0).smul_mem r (one_mem_srWordSpan K 0)
  | grade1 g => exact ⟨racahGenWeight g, gen_mem_srWordSpan K g⟩
  | mul a b ha hb =>
    rcases ha with ⟨m, hm⟩; rcases hb with ⟨n, hn⟩
    exact ⟨m + n, by rw [map_mul]; exact mul_mem_srWordSpan K hm hn⟩
  | add a b ha hb =>
    rcases ha with ⟨m, hm⟩; rcases hb with ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    rw [map_add]
    exact (srWordSpan K _).add_mem (srWordSpan_mono K (le_max_left m n) hm)
      (srWordSpan_mono K (le_max_right m n) hn)

/-! ### PBW Filtration Membership, Linear Independence, Basis, and Isomorphism (Corollary) -/

private lemma uE_mem_pbwFiltration_one (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    uE K i j ∈ pbwFiltration K (Sl3 K) 1 := by
  rw [uE_def]; exact ι_mem_pbwFiltration_one K (Sl3 K) (sl3E K i j)

private lemma racahGenVal_mem_pbwFiltration (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    racahGenVal K i ∈ pbwFiltration K (Sl3 K) (racahGenWeight i) := by
  have hE := uE_mem_pbwFiltration_one K
  rw [racahGenVal_def, racahGenWeight_def]
  fin_cases i
  · -- J
    change uJ K ∈ pbwFiltration K (Sl3 K) 2
    rw [uJ_def, uH_def]
    have h01 : uE K 0 0 - uE K 1 1 ∈ pbwFiltration K (Sl3 K) 1 :=
      (pbwFiltration K (Sl3 K) 1).sub_mem (hE 0 0) (hE 1 1)
    exact (pbwFiltration K (Sl3 K) 2).add_mem ((pbwFiltration K (Sl3 K) 2).smul_mem _
      ((pbwFiltration K (Sl3 K) 2).add_mem
        (by simpa [sq] using mul_mem_pbwFiltration K (Sl3 K) h01 h01)
        (pbwFiltration_mono K (Sl3 K) (by omega) ((pbwFiltration K (Sl3 K) 1).smul_mem _ h01))))
      (mul_mem_pbwFiltration K (Sl3 K) (hE 1 0) (hE 0 1))
  · -- J̄
    change uJbar K ∈ pbwFiltration K (Sl3 K) 2
    rw [uJbar_def]
    have h02 : uE K 0 0 - uE K 2 2 ∈ pbwFiltration K (Sl3 K) 1 :=
      (pbwFiltration K (Sl3 K) 1).sub_mem (hE 0 0) (hE 2 2)
    exact (pbwFiltration K (Sl3 K) 2).add_mem ((pbwFiltration K (Sl3 K) 2).smul_mem _
      ((pbwFiltration K (Sl3 K) 2).add_mem
        (by simpa [sq] using mul_mem_pbwFiltration K (Sl3 K) h02 h02)
        (pbwFiltration_mono K (Sl3 K) (by omega) ((pbwFiltration K (Sl3 K) 1).smul_mem _ h02))))
      (mul_mem_pbwFiltration K (Sl3 K) (hE 2 0) (hE 0 2))
  · -- K
    change uK K ∈ pbwFiltration K (Sl3 K) 3
    rw [uK_eq_triple]
    exact (pbwFiltration K (Sl3 K) 3).sub_mem
      (mul_mem_pbwFiltration K (Sl3 K) (mul_mem_pbwFiltration K (Sl3 K) (hE 2 0) (hE 0 1))
        (hE 1 2))
      (mul_mem_pbwFiltration K (Sl3 K) (mul_mem_pbwFiltration K (Sl3 K) (hE 2 1) (hE 1 0))
        (hE 0 2))
  · -- H₁
    change uH1 K ∈ pbwFiltration K (Sl3 K) 1
    rw [uH1_def]
    exact (pbwFiltration K (Sl3 K) 1).smul_mem _ ((pbwFiltration K (Sl3 K) 1).sub_mem
      (hE 0 0) (hE 1 1))
  · -- H₂
    change uH2 K ∈ pbwFiltration K (Sl3 K) 1
    rw [uH2_def]
    exact (pbwFiltration K (Sl3 K) 1).smul_mem _ ((pbwFiltration K (Sl3 K) 1).sub_mem
      (hE 1 1) (hE 2 2))
  · -- C₂
    change uC2 K ∈ pbwFiltration K (Sl3 K) 2
    rw [uC2_def]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      mul_mem_pbwFiltration K (Sl3 K) (hE a b) (hE b a)
  · -- C₃
    change uC3 K ∈ pbwFiltration K (Sl3 K) 3
    rw [uC3_def]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.sum_mem _
      fun c _ => mul_mem_pbwFiltration K (Sl3 K)
        (mul_mem_pbwFiltration K (Sl3 K) (hE a b) (hE b c)) (hE c a)

private lemma basisZcMonomialCentralizer_mem_filt (K : Type*) [Field K] [CharZero K]
    {n : ℕ} {t : BasisZcIdx} (ht : basisZcWeight t ≤ n) :
    (basisZcMonomialCentralizer K t).1 ∈ cartanCentralizerFilt K n := by
  rw [mem_cartanCentralizerFilt_iff]
  refine ⟨(basisZcMonomialCentralizer K t).2, ?_⟩
  rcases t with ⟨a, b, c, d, i, j, k⟩
  simp only [basisZcWeight_apply] at ht
  rw [basisZcMonomialCentralizer_val]
  have hH1 : uH1 K ^ a ∈ pbwFiltration K (Sl3 K) (a * 1) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 3
      rw [racahGenVal_3, racahGenWeight_3] at h; exact h) a
  have hH2 : uH2 K ^ b ∈ pbwFiltration K (Sl3 K) (b * 1) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 4
      rw [racahGenVal_4, racahGenWeight_4] at h; exact h) b
  have hC2 : uC2 K ^ c ∈ pbwFiltration K (Sl3 K) (c * 2) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 5
      rw [racahGenVal_5, racahGenWeight_5] at h; exact h) c
  have hC3 : uC3 K ^ d ∈ pbwFiltration K (Sl3 K) (d * 3) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 6
      rw [racahGenVal_6, racahGenWeight_6] at h; exact h) d
  have hJ : uJ K ^ i ∈ pbwFiltration K (Sl3 K) (i * 2) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 0
      rw [racahGenVal_0, racahGenWeight_0] at h; exact h) i
  have hJb : uJbar K ^ j ∈ pbwFiltration K (Sl3 K) (j * 2) :=
    pow_mem_pbwFiltration K (Sl3 K) (by
      have h := racahGenVal_mem_pbwFiltration K 1
      rw [racahGenVal_1, racahGenWeight_1] at h; exact h) j
  have hK : (if k then uK K else 1) ∈ pbwFiltration K (Sl3 K) (3 * k.toNat) := by
    cases k
    · simpa using one_mem_pbwFiltration K (Sl3 K) 0
    · have h := racahGenVal_mem_pbwFiltration K 2
      rw [racahGenVal_2, racahGenWeight_2] at h; simpa using h
  have hprod := mul_mem_pbwFiltration K (Sl3 K) (mul_mem_pbwFiltration K (Sl3 K)
    (mul_mem_pbwFiltration K (Sl3 K) (mul_mem_pbwFiltration K (Sl3 K)
      (mul_mem_pbwFiltration K (Sl3 K) (mul_mem_pbwFiltration K (Sl3 K) hH1 hH2) hC2) hC3) hJ)
    hJb) hK
  exact pbwFiltration_mono K (Sl3 K) (by omega) hprod

private lemma filt_linearIndependent_and_span (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    let v : { t : BasisZcIdx // basisZcWeight t ≤ n } → cartanCentralizerFilt K n :=
      fun t => ⟨(basisZcMonomialCentralizer K t.1).1,
        basisZcMonomialCentralizer_mem_filt K t.2⟩
    LinearIndependent K v ∧ ⊤ ≤ Submodule.span K (Set.range v) := by
  intro v
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hxG : x ∈ genWordSpan K n := cartanCentralizerFilt_le_genWordSpan K n hx
    have hmap : genWordSpan K n ≤
        Submodule.map ((cartanCentralizer K).val.toLinearMap.comp
          (specialRacahToCentralizer K).toLinearMap) (basisZcSpan K n) := by
      rw [genWordSpan_def, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(w.map (srGen K)).prod, srWordSpan_le_basisZcSpan K n
        (Submodule.subset_span ⟨w, hw, rfl⟩), ?_⟩
      change ((cartanCentralizer K).val.comp (specialRacahToCentralizer K))
        (w.map (srGen K)).prod = (w.map (racahGenVal K)).prod
      rw [map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left
      intro g _; exact specialRacahToCentralizer_srGen K g
    obtain ⟨u, hu, hux⟩ := hmap hxG
    have hu_sub : ∀ y ∈ basisZcSpan K n,
        ∃ z : cartanCentralizerFilt K n,
          z.1 = (specialRacahToCentralizer K y).1 ∧ z ∈ Submodule.span K (Set.range v) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨v ⟨t, ht⟩, rfl, Submodule.subset_span (Set.mem_range_self _)⟩
      · exact ⟨0, by simp, Submodule.zero_mem _⟩
      · rintro y₁ y₂ _ _ ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩
        refine ⟨z₁ + z₂, ?_, Submodule.add_mem _ hm₁ hm₂⟩
        simp only [Submodule.coe_add, hz₁, hz₂, map_add]; rfl
      · rintro r y₁ _ ⟨z₁, hz₁, hm₁⟩
        refine ⟨r • z₁, ?_, Submodule.smul_mem _ _ hm₁⟩
        simp only [Submodule.coe_smul, hz₁, map_smul]; rfl
    obtain ⟨z, hz1, hz2⟩ := hu_sub u hu
    have hzx : z = ⟨x, hx⟩ := Subtype.ext (hz1.trans hux)
    exact hzx ▸ hz2
  have hcard : Fintype.card { t : BasisZcIdx // basisZcWeight t ≤ n } =
      Module.finrank K (cartanCentralizerFilt K n) := by
    rw [card_basisZcWeight_le, finrank_cartanCentralizerFilt]
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard, hspan⟩

private lemma basisZcMonomialCentralizer_linearIndependent (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (basisZcMonomialCentralizer K) := by
  rw [linearIndependent_iff']
  intro s g hsum t ht
  let n := s.sup basisZcWeight
  have hle : ∀ r ∈ s, basisZcWeight r ≤ n := fun r hr => Finset.le_sup hr
  have hli := (filt_linearIndependent_and_span K n).1
  rw [linearIndependent_iff'] at hli
  let fEmb : ↥s ↪ { r : BasisZcIdx // basisZcWeight r ≤ n } :=
    ⟨fun r => ⟨r.1, hle r.1 r.2⟩, fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h⟩
  let s' : Finset { r : BasisZcIdx // basisZcWeight r ≤ n } := s.attach.map fEmb
  have hsum' : ∑ r ∈ s', g r.1 •
      (⟨(basisZcMonomialCentralizer K r.1).1,
        basisZcMonomialCentralizer_mem_filt K r.2⟩ : cartanCentralizerFilt K n) = 0 := by
    apply Subtype.ext
    simp only [s', Finset.sum_map, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
    change ∑ x ∈ s.attach, g x.1 • (basisZcMonomialCentralizer K x.1).1 = 0
    rw [Finset.sum_attach s (fun r => g r • (basisZcMonomialCentralizer K r).1)]
    have hval := congrArg (cartanCentralizer K).val hsum
    simpa only [map_sum, map_smul, map_zero, Subalgebra.coe_val] using hval
  exact hli s' (fun r => g r.1) hsum' ⟨t, hle t ht⟩
    (Finset.mem_map.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)

private lemma basisZcMonomialCentralizer_span (K : Type*) [Field K] [CharZero K] :
    ⊤ ≤ Submodule.span K (Set.range (basisZcMonomialCentralizer K)) := by
  rintro x _
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration (R := K) (L := Sl3 K) x.1
  have hsp := (filt_linearIndependent_and_span K n).2
    (Submodule.mem_top :
      (⟨x.1, (mem_cartanCentralizerFilt_iff K).mpr ⟨x.2, hn⟩⟩ : cartanCentralizerFilt K n) ∈ ⊤)
  have hlift : ∀ z : cartanCentralizerFilt K n,
      z ∈ Submodule.span K (Set.range fun t : { t : BasisZcIdx // basisZcWeight t ≤ n } =>
        (⟨(basisZcMonomialCentralizer K t.1).1,
          basisZcMonomialCentralizer_mem_filt K t.2⟩ : cartanCentralizerFilt K n)) →
      (⟨z.1, ((mem_cartanCentralizerFilt_iff K).mp z.2).1⟩ : cartanCentralizer K) ∈
        Submodule.span K (Set.range (basisZcMonomialCentralizer K)) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨t.1, Subtype.ext rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      exact Submodule.smul_mem _ r ha
  exact hlift ⟨x.1, (mem_cartanCentralizerFilt_iff K).mpr ⟨x.2, hn⟩⟩ hsp

/-- Corollary: the `basis-Zc` monomials `H₁^a H₂^b C₂^c C₃^d J^i J̄^j K^k` (`k ∈ {0, 1}`)
form a `K`-basis of the Cartan centralizer `cartanCentralizer K`. -/
def coro_centralizer_basis (K : Type*) [Field K] [CharZero K] :
    Module.Basis BasisZcIdx K (cartanCentralizer K) :=
  Module.Basis.mk (basisZcMonomialCentralizer_linearIndependent K)
    (basisZcMonomialCentralizer_span K)

@[simp] theorem coro_centralizer_basis_apply (K : Type*) [Field K] [CharZero K]
    (a b c d i j : ℕ) (k : Bool) :
    (coro_centralizer_basis K (a, b, c, d, i, j, k)).1 =
      uH1 K ^ a * uH2 K ^ b * uC2 K ^ c * uC3 K ^ d *
        uJ K ^ i * uJbar K ^ j * (if k then uK K else 1) := by
  rw [coro_centralizer_basis, Module.Basis.mk_apply, basisZcMonomialCentralizer_val]

/-- Corollary: `SpecialRacahAlg K` is isomorphic as a `K`-algebra to `cartanCentralizer K`. -/
def coro_centralizer_equiv (K : Type*) [Field K] [CharZero K] :
    SpecialRacahAlg K ≃ₐ[K] cartanCentralizer K :=
  AlgEquiv.ofBijective (specialRacahToCentralizer K) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨n, hn⟩ := exists_mem_srWordSpan K x
      have hxB : x ∈ basisZcSpan K n := srWordSpan_le_basisZcSpan K n hn
      have hex : ∃ (s : Finset BasisZcIdx) (c : BasisZcIdx → K),
          x = ∑ t ∈ s, c t • basisZcMonomial K t := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxB
        · rintro _ ⟨t, _, rfl⟩
          exact ⟨{t}, fun _ => 1, by simp⟩
        · exact ⟨∅, fun _ => 0, by simp⟩
        · rintro u v _ _ ⟨s₁, c₁, rfl⟩ ⟨s₂, c₂, rfl⟩
          classical
          refine ⟨s₁ ∪ s₂, fun t => (if t ∈ s₁ then c₁ t else 0) + (if t ∈ s₂ then c₂ t else 0), ?_⟩
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          congr 1 <;> [rw [Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left];
            rw [Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]]
        · rintro r u _ ⟨s₁, c₁, rfl⟩
          refine ⟨s₁, fun t => r * c₁ t, ?_⟩
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [mul_smul]
      rcases hex with ⟨s, c, rfl⟩
      rw [map_sum] at hx
      simp only [map_smul] at hx
      have hli := linearIndependent_iff'.mp (basisZcMonomialCentralizer_linearIndependent K)
        s c hx
      exact Finset.sum_eq_zero fun t ht => by rw [hli t ht, zero_smul]
    · intro y
      have hy : y ∈ Submodule.span K (Set.range (basisZcMonomialCentralizer K)) :=
        basisZcMonomialCentralizer_span K Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨t, rfl⟩; exact ⟨basisZcMonomial K t, rfl⟩
      · exact ⟨0, map_zero _⟩
      · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      · rintro r _ _ ⟨a, rfl⟩; exact ⟨r • a, map_smul _ _ _⟩

theorem coro_centralizer_equiv_apply (K : Type*) [Field K] [CharZero K] (x : SpecialRacahAlg K) :
    coro_centralizer_equiv K x = specialRacahToCentralizer K x := by
  rw [coro_centralizer_equiv]; rfl

@[simp] theorem coro_centralizer_equiv_srGen (K : Type*) [Field K] [CharZero K] (i : Fin 7) :
    (coro_centralizer_equiv K (srGen K i)).1 = racahGenVal K i :=
  specialRacahToCentralizer_srGen K i

@[simp] theorem coro_centralizer_equiv_symm_racahGen (K : Type*) [Field K] [CharZero K]
    (i : Fin 7) (hi : racahGenVal K i ∈ cartanCentralizer K) :
    (coro_centralizer_equiv K).symm ⟨racahGenVal K i, hi⟩ = srGen K i :=
  (coro_centralizer_equiv K).symm_apply_eq.mpr (Subtype.ext (coro_centralizer_equiv_srGen K i).symm)

@[simp] theorem coro_centralizer_equiv_symm_basis (K : Type*) [Field K] [CharZero K]
    (t : BasisZcIdx) :
    (coro_centralizer_equiv K).symm (coro_centralizer_basis K t) = basisZcMonomial K t :=
  (coro_centralizer_equiv K).symm_apply_eq.mpr (by
    rw [coro_centralizer_basis, Module.Basis.mk_apply]; rfl)

end
end
end Papers.arxiv_2308_12809
