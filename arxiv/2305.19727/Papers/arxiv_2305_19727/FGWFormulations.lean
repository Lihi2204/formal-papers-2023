module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.GromovWasserstein

/-!
# Unbalanced Low-Rank Fused Gromov–Wasserstein (ULFGW): Formulations

This module formalizes the formulations in Section 3.4 of *Unbalanced
Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`): balanced Fused Gromov–Wasserstein
`\label{eq-fgw}`, the mass-homogenized 4-way composite cost identity, primal UFGW
`\label{eq-ufgw}`, factored ULFGW `\label{eq-reformulated-ufgw}` and its reparameterization
equivalence, boundary reductions at `α = 0` and `α = 1`, and the bounded-below guard
`bddBelow_ulfgw`.

## Source correspondence

- `sections/contrib.tex`:
  - Balanced FGW `\label{eq-fgw}` and 4-way composite cost (lines 228–236):
    `fgwFourWayCost`, `fgwObj`, `fusedGW`, `bddBelow_fusedGW`, `sum_fgwFourWayCost_eq`,
    `sum_fgwFourWayCost_eq_fgwObj_of_mem_transportPolytope`.
  - Unbalanced low-rank FGW `\label{eq-ufgw}`, factored reformulation
    `\label{eq-reformulated-ufgw}`, and boundary reductions (lines 237–250):
    `ufgwObj`, `ulfgwPrimal`, `ufgwObj_zero`, `ulfgwPrimal_zero`, `ufgwObj_one_of_matMass_eq_one`,
    `ulfgwFactoredObj`, `ufgwObj_factoredCoupling_eq_ulfgwFactoredObj`,
    `image_ufgwObj_hasNonnegRankLe_eq_image_ulfgwFactoredObj`, `ulfgwFactoredObj_zero`,
    `ulfgwFactoredObj_one_of_vecMass_eq_one`, `ulfgwReformulated`,
    `ulfgwPrimal_eq_ulfgwReformulated`, `ulfgwReformulated_zero`, `bddBelow_ulfgw`.

## Formalization Notes

- None in this module; gradient and proximal kernel repairs for Section 3.4 appear in
  `Papers.arxiv_2305_19727.FusedGW`.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Balanced FGW, 4-Way Composite Cost, and ULFGW Reparameterization -/

section FourWayCost

variable {ι κ : Type*}

/-- The 4-way composite Fused Gromov–Wasserstein cost tensor
`M[i, i', j, j'] = α C_{i, j} + (1 - α) (A_{i, i'} - B_{j, j'})²`. -/
def fgwFourWayCost (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (i i' : ι) (j j' : κ) : ℝ :=
  α * C i j + (1 - α) * (A i i' - B j j') ^ 2

theorem fgwFourWayCost_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (i i' : ι) (j j' : κ) :
    fgwFourWayCost α C A B i i' j j' = α * C i j + (1 - α) * (A i i' - B j j') ^ 2 := (rfl)

@[simp, grind =]
theorem fgwFourWayCost_apply (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (i i' : ι) (j j' : κ) :
    fgwFourWayCost α C A B i i' j j' = α * C i j + (1 - α) * (A i i' - B j j') ^ 2 := (rfl)

end FourWayCost

section UnbalancedLowRankFGW

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Balanced Fused Gromov–Wasserstein objective `α ⟨C, P⟩ + (1 - α) 𝒬_{A, B}(P)`. -/
def fgwObj (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  α * ⟪C, P⟫_ℝ + (1 - α) * gwQuadEnergy A B P

theorem fgwObj_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    fgwObj α C A B P = α * ⟪C, P⟫_ℝ + (1 - α) * gwQuadEnergy A B P := (rfl)

/-- Balanced Fused Gromov–Wasserstein value
`FGW(μ, ν) = inf_{P ∈ Π_{a, b}} (α ⟨C, P⟩ + (1 - α) 𝒬_{A, B}(P))`. -/
def fusedGW (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf (fgwObj α C A B '' Matrix.transportPolytope a b)

theorem fusedGW_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    fusedGW α C A B a b = sInf (fgwObj α C A B '' Matrix.transportPolytope a b) := (rfl)

/-- Nonnegativity, `BddBelow`, and nonemptiness guard for `fusedGW α C A B a b`. -/
theorem bddBelow_fusedGW {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {C : Matrix ι κ ℝ} (hC : IsNonnegMat C) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsNonnegVec a) (hb : IsNonnegVec b)
    (hmass : vecMass a = vecMass b) :
    (∀ P ∈ Matrix.transportPolytope a b, 0 ≤ fgwObj α C A B P) ∧
      BddBelow (fgwObj α C A B '' Matrix.transportPolytope a b) ∧
      (fgwObj α C A B '' Matrix.transportPolytope a b).Nonempty ∧
      0 ≤ fusedGW α C A B a b := by
  have hnn : ∀ P ∈ Matrix.transportPolytope a b, 0 ≤ fgwObj α C A B P := fun P hP ↦ by
    have hP_nn : IsNonnegMat P := (mem_transportPolytope_iff.mp hP).1
    have hlin : 0 ≤ ⟪C, P⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (isNonnegMat_iff.mp hC i j) (isNonnegMat_iff.mp hP_nn i j)
    rw [fgwObj_def]
    exact add_nonneg (mul_nonneg hα.1 hlin)
      (mul_nonneg (sub_nonneg.mpr hα.2) (gwQuadEnergy_nonneg A B hP_nn))
  have hbdd : BddBelow (fgwObj α C A B '' Matrix.transportPolytope a b) :=
    ⟨0, fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩
  have hne : (fgwObj α C A B '' Matrix.transportPolytope a b).Nonempty :=
    (Matrix.transportPolytope_nonempty_of_nonneg (isNonnegVec_iff.mp ha)
      (isNonnegVec_iff.mp hb) (by simpa [vecMass_def] using hmass)).image _
  have hge : 0 ≤ fusedGW α C A B a b := by
    rw [fusedGW_def]
    exact le_csInf hne fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP
  exact ⟨hnn, hbdd, hne, hge⟩

/-- **Mass-Homogenized 4-Way FGW Identity**:
Contracting `fgwFourWayCost α C A B` against `P_{i, j} P_{i', j'}` yields
`α |P| ⟨C, P⟩ + (1 - α) 𝒬_{A, B}(P)`. -/
theorem sum_fgwFourWayCost_eq (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    (∑ i, ∑ j, ∑ i', ∑ j', fgwFourWayCost α C A B i i' j j' * P i j * P i' j') =
      α * matMass P * ⟪C, P⟫_ℝ + (1 - α) * gwQuadEnergy A B P := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, gwQuadEnergy_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [fgwFourWayCost_def, matMass_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring

/-- For a balanced coupling `P ∈ Π_{a, b}` with unit marginal mass `|a| = 1`, the 4-way composite
FGW sum coincides with the balanced FGW objective `fgwObj α C A B P`. -/
theorem sum_fgwFourWayCost_eq_fgwObj_of_mem_transportPolytope (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) (ha : vecMass a = 1) :
    (∑ i, ∑ j, ∑ i', ∑ j', fgwFourWayCost α C A B i i' j j' * P i j * P i' j') =
      fgwObj α C A B P := by
  rw [sum_fgwFourWayCost_eq, (matMass_eq_of_mem_transportPolytope hP).1, ha, mul_one, fgwObj_def]

/-- Primal Unbalanced Fused Gromov–Wasserstein objective
`α |P| ⟨C, P⟩ + (1 - α) 𝒬_{A, B}(P) + τ₁ KL(P 1_m | a) + τ₂ KL(Pᵀ 1_n | b)`. -/
def ufgwObj (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  α * matMass P * ⟪C, P⟫_ℝ + (1 - α) * gwQuadEnergy A B P +
    τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b

theorem ufgwObj_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (P : Matrix ι κ ℝ) :
    ufgwObj α C A B a b τ₁ τ₂ P =
      α * matMass P * ⟪C, P⟫_ℝ + (1 - α) * gwQuadEnergy A B P +
        τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b := (rfl)

/-- Primal Unbalanced Low-Rank Fused Gromov–Wasserstein value over `{P | rk₊(P) ≤ r}`. -/
def ulfgwPrimal (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ufgwObj α C A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P})

theorem ulfgwPrimal_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulfgwPrimal α C A B a b τ₁ τ₂ ρ =
      sInf (ufgwObj α C A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P}) := (rfl)

/-- At `α = 0`, the primal UFGW objective reduces to the primal UGW objective. -/
@[simp]
theorem ufgwObj_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    ufgwObj 0 C A B a b τ₁ τ₂ = ugwObj A B a b τ₁ τ₂ := by
  funext P
  simp [ufgwObj_def, ugwObj_def]

/-- At `α = 0`, primal ULFGW reduces to primal ULGW. -/
@[simp]
theorem ulfgwPrimal_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulfgwPrimal 0 C A B a b τ₁ τ₂ ρ = ulgwPrimal A B a b τ₁ τ₂ ρ := by
  simp [ulfgwPrimal_def, ulgwPrimal_def]

/-- At `α = 1` on any unit-mass coupling (`|P| = 1`), `ufgwObj` reduces to the linear
unbalanced OT objective `uotObj`. -/
theorem ufgwObj_one_of_matMass_eq_one (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) {P : Matrix ι κ ℝ} (hP : matMass P = 1) :
    ufgwObj 1 C A B a b τ₁ τ₂ P = uotObj C a b τ₁ τ₂ P := by
  simp [ufgwObj_def, uotObj_def, hP]

section FactoredULFGW

variable {ρ : Type*} [Fintype ρ]

/-- Factored Unbalanced Low-Rank Fused Gromov–Wasserstein objective on `Π_r`:
`α |g| ℒ_C(Q, R, g) + (1 - α) 𝒬_{A, B}(Q, R, g) + 𝒢_{a, b}(Q, R, g)`. -/
def ulfgwFactoredObj (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) : ℝ :=
  α * vecMass ζ.2.2 * linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 +
    (1 - α) * gwFactoredEnergy A B ζ.1 ζ.2.1 ζ.2.2 +
    marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1

theorem ulfgwFactoredObj_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :
    ulfgwFactoredObj α C A B a b τ₁ τ₂ ζ =
      α * vecMass ζ.2.2 * linearFactoredCost C ζ.1 ζ.2.1 ζ.2.2 +
        (1 - α) * gwFactoredEnergy A B ζ.1 ζ.2.1 ζ.2.2 +
        marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1 := (rfl)

/-- For `(Q, R, g) ∈ Π_r` and symmetric `B` (`Bᵀ = B`), the primal UFGW objective at
`P = Q diag(1 / g) Rᵀ` equals the factored ULFGW objective at `(Q, R, g)`. -/
theorem ufgwObj_factoredCoupling_eq_ulfgwFactoredObj (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    ufgwObj α C A B a b τ₁ τ₂ (factoredCoupling Q R g) =
      ulfgwFactoredObj α C A B a b τ₁ τ₂ (Q, R, g) := by
  simp only [ufgwObj_def, ulfgwFactoredObj_def, linearFactoredCost_def, marginalPenalty_def,
    klPenalty_def, matMass_factoredCoupling hζ,
    gwQuadEnergy_factoredCoupling_eq_gwFactoredEnergy A hB hζ,
    rowSum_factoredCoupling hζ, colSum_factoredCoupling hζ, add_assoc]

/-- When `Bᵀ = B`, the image of `{P | rk₊(P) ≤ r}` under `ufgwObj` coincides with the image of
`Π_r` under `ulfgwFactoredObj`. -/
theorem image_ufgwObj_hasNonnegRankLe_eq_image_ulfgwFactoredObj (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    ufgwObj α C A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P} =
      ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rcases (hasNonnegRankLe_iff_exists_mem_lowRankFactorSet P).mp hP with ⟨Q, R, g, hζ, rfl⟩
    exact ⟨Q, R, g, hζ,
      (ufgwObj_factoredCoupling_eq_ulfgwFactoredObj α C A hB a b τ₁ τ₂ hζ).symm⟩
  · rintro ⟨Q, R, g, hζ, rfl⟩
    refine ⟨factoredCoupling Q R g, ?_,
      ufgwObj_factoredCoupling_eq_ulfgwFactoredObj α C A hB a b τ₁ τ₂ hζ⟩
    rw [hasNonnegRankLe_iff_exists_mem_lowRankFactorSet]
    exact ⟨Q, R, g, hζ, rfl⟩

/-- At `α = 0`, the factored ULFGW objective reduces to the factored ULGW objective. -/
@[simp]
theorem ulfgwFactoredObj_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    ulfgwFactoredObj 0 C A B a b τ₁ τ₂ =
      (ulgwFactoredObj A B a b τ₁ τ₂ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) → ℝ) := by
  funext ζ
  simp [ulfgwFactoredObj_def, ulgwFactoredObj_def]

/-- At `α = 1` on any unit-mass factor tuple (`|g| = 1`), `ulfgwFactoredObj` reduces to the linear
factored ULOT objective `ulotFactoredObj`. -/
theorem ulfgwFactoredObj_one_of_vecMass_eq_one (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ} (hg : vecMass g = 1) :
    ulfgwFactoredObj 1 C A B a b τ₁ τ₂ (Q, R, g) = ulotFactoredObj C a b τ₁ τ₂ (Q, R, g) := by
  simp [ulfgwFactoredObj_def, ulotFactoredObj_def, hg]

end FactoredULFGW

/-- Factored Unbalanced Low-Rank Fused Gromov–Wasserstein value over `(Q, R, g) ∈ Π_r`. -/
def ulfgwReformulated (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ)

theorem ulfgwReformulated_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulfgwReformulated α C A B a b τ₁ τ₂ ρ =
      sInf (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) := (rfl)

/-- **Reparameterization Theorem for ULFGW**:
When `Bᵀ = B`, the primal ULFGW value over `{P | rk₊(P) ≤ r}` equals the factored ULFGW value
over `(Q, R, g) ∈ Π_r`. -/
theorem ulfgwPrimal_eq_ulfgwReformulated (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    {B : Matrix κ κ ℝ} (hB : Bᵀ = B) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] :
    ulfgwPrimal α C A B a b τ₁ τ₂ ρ = ulfgwReformulated α C A B a b τ₁ τ₂ ρ := by
  rw [ulfgwPrimal_def, ulfgwReformulated_def,
    image_ufgwObj_hasNonnegRankLe_eq_image_ulfgwFactoredObj α C A hB]

/-- At `α = 0`, factored ULFGW reduces to factored ULGW. -/
@[simp]
theorem ulfgwReformulated_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulfgwReformulated 0 C A B a b τ₁ τ₂ ρ = ulgwReformulated A B a b τ₁ τ₂ ρ := by
  simp [ulfgwReformulated_def, ulgwReformulated_def]

/-- Nonnegativity and bounded-below guard for `ufgwObj`, `ulfgwPrimal`, and `ulfgwReformulated`
when `α ∈ [0, 1]`, `C ≥ 0`, `a, b > 0`, `τ₁, τ₂ ≥ 0`, and `Bᵀ = B`. -/
theorem bddBelow_ulfgw (ρ : Type*) [Fintype ρ] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {C : Matrix ι κ ℝ} (hC : IsNonnegMat C) (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (∀ P, IsNonnegMat P → 0 ≤ ufgwObj α C A B a b τ₁ τ₂ P) ∧
      BddBelow (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) ∧
      (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty ∧
      0 ≤ ulfgwReformulated α C A B a b τ₁ τ₂ ρ := by
  have hnn : ∀ P, IsNonnegMat P → 0 ≤ ufgwObj α C A B a b τ₁ τ₂ P := fun P hP ↦ by
    rw [ufgwObj_def]
    have hP_nn : ∀ i j, 0 ≤ P i j := isNonnegMat_iff.mp hP
    have hC_nn : ∀ i j, 0 ≤ C i j := isNonnegMat_iff.mp hC
    have hmass : 0 ≤ matMass P := by
      rw [matMass_def]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP_nn i j
    have hlin : 0 ≤ ⟪C, P⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hC_nn i j) (hP_nn i j)
    exact add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hα.1 hmass) hlin)
          (mul_nonneg (sub_nonneg.mpr hα.2) (gwQuadEnergy_nonneg A B hP)))
        (mul_nonneg hτ₁ (klDivVec_nonneg (isNonnegVec_rowSum hP) ha)))
      (mul_nonneg hτ₂ (klDivVec_nonneg (isNonnegVec_colSum hP) hb))
  have hfact_nn : ∀ ζ ∈ lowRankFactorSet ι κ ρ, 0 ≤ ulfgwFactoredObj α C A B a b τ₁ τ₂ ζ := by
    rintro ⟨Q, R, g⟩ hζ
    rw [← ufgwObj_factoredCoupling_eq_ulfgwFactoredObj α C A hB a b τ₁ τ₂ hζ]
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    exact hnn _ (isNonnegMat_factoredCoupling hQ hR hg)
  have hbdd : BddBelow (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) :=
    ⟨0, by rintro _ ⟨ζ, hζ, rfl⟩; exact hfact_nn ζ hζ⟩
  have hne : (ulfgwFactoredObj α C A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty :=
    ⟨_, ⟨(0, 0, 0), mem_lowRankFactorSet_iff.mpr
      ⟨isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, isNonnegMat_iff.mpr fun _ _ ↦ le_rfl,
        isNonnegVec_iff.mpr fun _ ↦ le_rfl,
        by funext _; simp [Matrix.colSum_apply],
        by funext _; simp [Matrix.colSum_apply]⟩, rfl⟩⟩
  have hge : 0 ≤ ulfgwReformulated α C A B a b τ₁ τ₂ ρ := by
    rw [ulfgwReformulated_def]
    exact le_csInf hne (by rintro _ ⟨ζ, hζ, rfl⟩; exact hfact_nn ζ hζ)
  exact ⟨hnn, hbdd, hne, hge⟩

end UnbalancedLowRankFGW

end Papers.arxiv_2305_19727
