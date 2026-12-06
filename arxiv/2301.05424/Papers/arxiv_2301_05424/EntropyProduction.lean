module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05424.FirstOrderEquiv
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Entropy Production and Second Law to Leading Order

Formalization of Section 5 (and the entropy-production claim of Theorem 1) of `arXiv:2301.05424v1`:
the rest-frame entropy-production functional, Eckart non-negativity, velocity and thermodynamic
shift identities, general `C²` equation-of-state Maxwell/Schwarz cancellation and Eulerian chain
rules, Proposition 1 (`O(ε²)` invariance of entropy production under first-order equivalence
transformations), and leading-order non-negativity of entropy production for the proposed model.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open Asymptotics Filter PseudoEuclidean
open scoped BigOperators ContDiff Matrix Topology

/-! ### 1. Entropy Production Functional and Eckart Non-Negativity -/

section EntropyFunctional

/-- Rest-frame entropy-production functional evaluated on a negated dissipation matrix
`M = (-ΔT|_0 ; -ΔN|_0)`. -/
noncomputable def negatedMatEntropyProd (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (M : Matrix (Fin 5) (Fin 4) ℝ) : ℝ :=
  (1 / θ ^ 2) * θDot * M 0 0 +
    ∑ i : Fin 3, (1 / θ ^ 2) * (gradθ i + θ * uDot i) * M i.succ.castSucc 0 +
    ∑ i : Fin 3, ∑ j : Fin 3, (1 / θ) * du j i * M i.succ.castSucc j.succ +
    ψDot * M 4 0 + ∑ j : Fin 3, gradψ j * M 4 j.succ

/-- Definitional unfolding of `negatedMatEntropyProd`. -/
theorem negatedMatEntropyProd_def :
    negatedMatEntropyProd = fun θ θDot gradθ uDot du ψDot gradψ M ↦
      (1 / θ ^ 2) * θDot * M 0 0 +
        ∑ i : Fin 3, (1 / θ ^ 2) * (gradθ i + θ * uDot i) * M i.succ.castSucc 0 +
        ∑ i : Fin 3, ∑ j : Fin 3, (1 / θ) * du j i * M i.succ.castSucc j.succ +
        ψDot * M 4 0 + ∑ j : Fin 3, gradψ j * M 4 j.succ := by rfl

/-- Evaluation formula for `negatedMatEntropyProd`. -/
@[simp] theorem negatedMatEntropyProd_apply (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (M : Matrix (Fin 5) (Fin 4) ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M =
      (1 / θ ^ 2) * θDot * M 0 0 +
        ∑ i : Fin 3, (1 / θ ^ 2) * (gradθ i + θ * uDot i) * M i.succ.castSucc 0 +
        ∑ i : Fin 3, ∑ j : Fin 3, (1 / θ) * du j i * M i.succ.castSucc j.succ +
        ψDot * M 4 0 + ∑ j : Fin 3, gradψ j * M 4 j.succ := by rfl

/-- Zero matrix yields zero entropy production. -/
theorem negatedMatEntropyProd_zero (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ 0 = 0 := by
  simp [negatedMatEntropyProd_apply]

/-- Additivity of `negatedMatEntropyProd` in the dissipation matrix. -/
theorem negatedMatEntropyProd_add (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (M₁ M₂ : Matrix (Fin 5) (Fin 4) ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (M₁ + M₂) =
      negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M₁ +
        negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M₂ := by
  simp only [negatedMatEntropyProd_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Negation property of `negatedMatEntropyProd` in the dissipation matrix. -/
theorem negatedMatEntropyProd_neg (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (M : Matrix (Fin 5) (Fin 4) ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (-M) =
      -negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M := by
  simp only [negatedMatEntropyProd_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Subtractivity of `negatedMatEntropyProd` in the dissipation matrix. -/
theorem negatedMatEntropyProd_sub (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (M₁ M₂ : Matrix (Fin 5) (Fin 4) ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (M₁ - M₂) =
      negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M₁ -
        negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ M₂ := by
  rw [sub_eq_add_neg, negatedMatEntropyProd_add, negatedMatEntropyProd_neg, ← sub_eq_add_neg]

private theorem isBigO_sum_fin3 {l : Filter ℝ} {f : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i : Fin 3, (fun ε ↦ f ε i) =O[l] g) :
    (fun ε ↦ ∑ i : Fin 3, f ε i) =O[l] g := by
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

/-- Asymptotic bound for `negatedMatEntropyProd` when all field gradients and `θ, θ⁻¹` are `O(1)`
and every entry of `M` is `O(g)`. -/
theorem negatedMatEntropyProd_isBigO {l : Filter ℝ} {θ θDot : ℝ → ℝ}
    {gradθ uDot : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ} {ψDot : ℝ → ℝ}
    {gradψ : ℝ → Fin 3 → ℝ} {M : ℝ → Matrix (Fin 5) (Fin 4) ℝ} {g : ℝ → ℝ}
    (hθ : θ =O[l] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)))
    (hθDot : θDot =O[l] (fun _ ↦ (1 : ℝ)))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[l] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[l] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[l] (fun _ ↦ (1 : ℝ)))
    (hψDot : ψDot =O[l] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[l] (fun _ ↦ (1 : ℝ)))
    (hM : ∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ M ε a b) =O[l] g) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (M ε)) =O[l] g := by
  have hθ2_inv : (fun ε ↦ 1 / θ ε ^ 2) =O[l] (fun _ ↦ (1 : ℝ)) := by
    simpa [one_div, sq, mul_inv] using hθ_inv.mul hθ_inv
  have hθ1_inv : (fun ε ↦ 1 / θ ε) =O[l] (fun _ ↦ (1 : ℝ)) := by
    simpa [one_div] using hθ_inv
  have ht00 : (fun ε ↦ (1 / θ ε ^ 2) * θDot ε * M ε 0 0) =O[l] g := by
    simpa using ((hθ2_inv.mul hθDot).mul (hM 0 0)).congr_right fun _ ↦ by ring
  have hti0 : ∀ i : Fin 3,
      (fun ε ↦ (1 / θ ε ^ 2) * (gradθ ε i + θ ε * uDot ε i) *
        M ε i.succ.castSucc 0) =O[l] g := fun i ↦ by
    have hgi : (fun ε ↦ gradθ ε i + θ ε * uDot ε i) =O[l] (fun _ ↦ (1 : ℝ)) :=
      (hgradθ i).add (by simpa using hθ.mul (huDot i))
    simpa using ((hθ2_inv.mul hgi).mul (hM i.succ.castSucc 0)).congr_right fun _ ↦ by ring
  have htij : ∀ i j : Fin 3,
      (fun ε ↦ (1 / θ ε) * du ε j i * M ε i.succ.castSucc j.succ) =O[l] g := fun i j ↦ by
    simpa using ((hθ1_inv.mul (hdu j i)).mul (hM i.succ.castSucc j.succ)).congr_right
      fun _ ↦ by ring
  have ht40 : (fun ε ↦ ψDot ε * M ε 4 0) =O[l] g := by
    simpa using (hψDot.mul (hM 4 0)).congr_right fun _ ↦ by ring
  have ht4j : ∀ j : Fin 3, (fun ε ↦ gradψ ε j * M ε 4 j.succ) =O[l] g := fun j ↦ by
    simpa using ((hgradψ j).mul (hM 4 j.succ)).congr_right fun _ ↦ by ring
  simp only [negatedMatEntropyProd_apply]
  exact (((ht00.add (isBigO_sum_fin3 hti0)).add
    (isBigO_sum_fin3 fun i ↦ isBigO_sum_fin3 (htij i))).add ht40).add
    (isBigO_sum_fin3 ht4j)

/-- Classical Eckart quadratic entropy-production expression. -/
noncomputable def eckartEntropyProd (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) : ℝ :=
  (χ / θ ^ 2) * ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 +
    (η / (2 * θ)) * ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 +
    (ζ / θ) * (∑ k : Fin 3, du k k) ^ 2 +
    μ * ∑ j : Fin 3, gradψ j ^ 2

/-- Definitional unfolding of `eckartEntropyProd`. -/
theorem eckartEntropyProd_def :
    eckartEntropyProd = fun η ζ χ μ θ gradθ uDot du gradψ ↦
      (χ / θ ^ 2) * ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 +
        (η / (2 * θ)) * ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 +
        (ζ / θ) * (∑ k : Fin 3, du k k) ^ 2 +
        μ * ∑ j : Fin 3, gradψ j ^ 2 := by rfl

/-- Unexpanded formula for `eckartEntropyProd`. -/
theorem eckartEntropyProd_eq (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) :
    eckartEntropyProd η ζ χ μ θ gradθ uDot du gradψ =
      (χ / θ ^ 2) * ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 +
        (η / (2 * θ)) * ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 +
        (ζ / θ) * (∑ k : Fin 3, du k k) ^ 2 +
        μ * ∑ j : Fin 3, gradψ j ^ 2 := by rfl

/-- Expanded formula for `eckartEntropyProd`. -/
@[simp] theorem eckartEntropyProd_apply (η ζ χ μ θ : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) :
    eckartEntropyProd η ζ χ μ θ gradθ uDot du gradψ =
      (χ / θ ^ 2) * ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 +
        (η / (2 * θ)) * ∑ i : Fin 3, ∑ j : Fin 3,
          (du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)) ^ 2 +
        (ζ / θ) * (∑ k : Fin 3, du k k) ^ 2 +
        μ * ∑ j : Fin 3, gradψ j ^ 2 := by
  dsimp only [eckartEntropyProd]
  simp only [shearStrain_apply]

/-- Contraction of the velocity gradient with the symmetric trace-free shear-strain tensor equals
half the Frobenius norm squared of `shearStrain du`. -/
theorem sum_du_mul_shearStrain (du : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, du j i * shearStrain du i j =
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 := by
  have hsq : ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j * (du j i + du i j) -
        (2 / 3) * (∑ k : Fin 3, du k k) * ∑ i : Fin 3, shearStrain du i i := by
    have hterm : ∀ i j : Fin 3, shearStrain du i j ^ 2 =
        shearStrain du i j * (du j i + du i j) -
          (2 / 3) * (∑ k : Fin 3, du k k) * (if i = j then shearStrain du i i else 0) :=
      fun i j ↦ by
        rw [sq, shearStrain_apply]
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    have hdiag : ∀ i : Fin 3,
        ∑ j : Fin 3, (if i = j then shearStrain du i i else 0) = shearStrain du i i :=
      fun i ↦ by simp
    simp_rw [hdiag]
  have hsym : ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j * du i j =
      ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j * du j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shearStrain_symm]
  have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j * (du j i + du i j) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, du j i * shearStrain du i j := by
    simp_rw [mul_add, Finset.sum_add_distrib, hsym]
    have hcomm : ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j * du j i =
        ∑ i : Fin 3, ∑ j : Fin 3, du j i * shearStrain du i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith [hcomm]
  rw [hsq, shearStrain_trace, mul_zero, sub_zero, hsplit]
  ring

/-- Evaluating `negatedMatEntropyProd` on `eckartDiffMat` yields `eckartEntropyProd`. -/
theorem negatedMatEntropyProd_eckartDiffMat {η ζ χ μ θ : ℝ} (hθ : θ ≠ 0)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ
        (eckartDiffMat η ζ χ μ θ gradθ uDot du gradψ) =
      eckartEntropyProd η ζ χ μ θ gradθ uDot du gradψ := by
  rw [negatedMatEntropyProd_apply, eckartEntropyProd_eq]
  simp_rw [eckartDiffMat_zero_zero, eckartDiffMat_succ_zero, eckartDiffMat_succ_succ,
    eckartDiffMat_last_zero, eckartDiffMat_last_succ]
  have h1 : ∑ i : Fin 3, (1 / θ ^ 2) * (gradθ i + θ * uDot i) *
        (χ * (gradθ i + θ * uDot i)) =
      (χ / θ ^ 2) * ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by field_simp [hθ]
  have h2 : ∑ i : Fin 3, ∑ j : Fin 3, (1 / θ) * du j i *
        (η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0) =
      (η / (2 * θ)) * ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 +
        (ζ / θ) * (∑ k : Fin 3, du k k) ^ 2 := by
    have hterm : ∀ i j : Fin 3, (1 / θ) * du j i *
          (η * shearStrain du i j + if i = j then ζ * ∑ k, du k k else 0) =
        (η / θ) * (du j i * shearStrain du i j) +
          (ζ / θ) * (∑ k, du k k) * (if i = j then du i i else 0) := fun i j ↦ by
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij, div_eq_mul_inv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then du i i else 0) =
        ∑ k : Fin 3, du k k := by
      simp
    rw [sum_du_mul_shearStrain, hdiag]
    field_simp [hθ]
  have h3 : ∑ j : Fin 3, gradψ j * (μ * gradψ j) = μ * ∑ j : Fin 3, gradψ j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h3]
  ring

/-- Non-negativity of `eckartEntropyProd` under non-negative dissipation parameters and `θ > 0`. -/
theorem eckartEntropyProd_nonneg {η ζ χ μ θ : ℝ} (hdiss : IsDissipationNonneg η ζ χ μ)
    (hθ : 0 < θ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ) :
    0 ≤ eckartEntropyProd η ζ χ μ θ gradθ uDot du gradψ := by
  rcases (isDissipationNonneg_iff ..).mp hdiss with ⟨hη, hζ, hχ, hμ⟩
  rw [eckartEntropyProd_eq]
  have hs1 : 0 ≤ ∑ i : Fin 3, (gradθ i + θ * uDot i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, shearStrain du i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs3 : 0 ≤ ∑ j : Fin 3, gradψ j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

end EntropyFunctional

/-! ### 2. Shift Evaluations, Rest-Frame Euler Identities, and General `C²` EOS -/

section ShiftsAndEOS

/-- Entropy-production change induced by a velocity shift `Δu`. -/
theorem negatedMatEntropyProd_velocityShiftMat {θ : ℝ} (hθ : θ ≠ 0)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (h : ℝ) (Δu : Fin 3 → ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (velocityShiftMat h Δu) =
      ∑ i : Fin 3, ((gradθ i + θ * uDot i) / θ ^ 2 + gradψ i / h) * Δu i := by
  rw [negatedMatEntropyProd_apply]
  simp_rw [velocityShiftMat_zero_zero, velocityShiftMat_succ_zero, velocityShiftMat_succ_succ,
    velocityShiftMat_last_zero, velocityShiftMat_last_succ]
  simp only [mul_zero, zero_add, add_zero, Finset.sum_const_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hθ]

/-- Entropy-production change induced by a thermodynamic shift `(Δρ, Δp, Δn)`. -/
theorem negatedMatEntropyProd_thermoShiftMat (θ θDot : ℝ) (gradθ uDot : Fin 3 → ℝ)
    (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (Δρ Δp Δn : ℝ) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (thermoShiftMat Δρ Δp Δn) =
      (1 / θ ^ 2) * θDot * Δρ + (1 / θ) * (∑ k : Fin 3, du k k) * Δp + ψDot * Δn := by
  rw [negatedMatEntropyProd_apply]
  simp_rw [thermoShiftMat_zero_zero, thermoShiftMat_succ_zero, thermoShiftMat_succ_succ,
    thermoShiftMat_last_zero, thermoShiftMat_last_succ]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  have hdiag : ∑ i : Fin 3, ∑ j : Fin 3,
        (1 / θ) * du j i * (if i = j then Δp else 0) =
      (1 / θ) * (∑ k : Fin 3, du k k) * Δp := by
    have hinner : ∀ i : Fin 3,
        ∑ j : Fin 3, (1 / θ) * du j i * (if i = j then Δp else 0) =
          (1 / θ) * du i i * Δp := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij; simp [hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hdiag]

/-- Rest-frame momentum divergence `∂_β T^{j+1, β}` of the Euler stress-energy tensor. -/
theorem restFrame_euler_momentum_div {ρ p : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hρ : DifferentiableAt ℝ ρ x) (hp : DifferentiableAt ℝ p x)
    (hU : DifferentiableAt ℝ U x) (hrest : U x = restVelocity) (j : Fin 3) :
    ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) j.succ β) x β =
      (ρ x + p x) * spacetimeVecDeriv U x 0 j.succ + spacetimeDeriv p x j.succ := by
  have hterm : ∀ β : Fin 4,
      spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) j.succ β) x β =
        ((ρ x + p x) * U x j.succ) * spacetimeVecDeriv U x β β +
          U x β * ((ρ x + p x) * spacetimeVecDeriv U x β j.succ +
            U x j.succ * (spacetimeDeriv ρ x β + spacetimeDeriv p x β)) +
          spacetimeDeriv p x β * minkowskiMetric j.succ β := fun β ↦ by
    have hf := (((hρ.hasFDerivAt.add hp.hasFDerivAt).mul
      ((differentiableAt_pi.mp hU) j.succ).hasFDerivAt).mul
      ((differentiableAt_pi.mp hU) β).hasFDerivAt).add
      (hp.hasFDerivAt.mul_const (minkowskiMetric j.succ β))
    have hfn : (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) j.succ β) =
        (((ρ + p) * fun y ↦ U y j.succ) * fun y ↦ U y β) +
          fun y ↦ p y * minkowskiMetric j.succ β :=
      funext fun y ↦ eulerStressEnergy_eq (ρ y) (p y) (U y) j.succ β
    have hUj : (fderiv ℝ (fun y ↦ U y j.succ) x) (Pi.single β 1) =
        spacetimeVecDeriv U x β j.succ := by
      rw [← spacetimeDeriv_apply, ← spacetimeVecDeriv_eq_spacetimeDeriv hU]
    have hUβ : (fderiv ℝ (fun y ↦ U y β) x) (Pi.single β 1) =
        spacetimeVecDeriv U x β β := by
      rw [← spacetimeDeriv_apply, ← spacetimeVecDeriv_eq_spacetimeDeriv hU]
    rw [hfn, spacetimeDeriv_apply, hf.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
      hUj, hUβ, ← spacetimeDeriv_apply]
    ring
  simp_rw [hterm, hrest, restVelocity_succ]
  rw [Fin.sum_univ_succ, restVelocity_zero, minkowskiMetric_of_ne (Fin.succ_ne_zero j)]
  have htail : ∑ k : Fin 3,
      (((ρ x + p x) * 0) * spacetimeVecDeriv U x k.succ k.succ +
        restVelocity k.succ * ((ρ x + p x) * spacetimeVecDeriv U x k.succ j.succ +
          0 * (spacetimeDeriv ρ x k.succ + spacetimeDeriv p x k.succ)) +
        spacetimeDeriv p x k.succ * minkowskiMetric j.succ k.succ) =
      spacetimeDeriv p x j.succ := by
    have hk : ∀ k : Fin 3,
        (((ρ x + p x) * 0) * spacetimeVecDeriv U x k.succ k.succ +
          restVelocity k.succ * ((ρ x + p x) * spacetimeVecDeriv U x k.succ j.succ +
            0 * (spacetimeDeriv ρ x k.succ + spacetimeDeriv p x k.succ)) +
          spacetimeDeriv p x k.succ * minkowskiMetric j.succ k.succ) =
        if j = k then spacetimeDeriv p x j.succ else 0 := fun k ↦ by
      rw [restVelocity_succ, minkowskiMetric_apply]
      by_cases hjk : j = k
      · subst hjk
        have hs : minkowski13Sign j.succ = 1 := by fin_cases j <;> rfl
        simp [hs]
      · have hne : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_injective _ h)
        simp [hjk, hne]
    simp_rw [hk]
    simp
  rw [htail]
  ring

/-- Temperature partial derivative `p_θ(θ, ψ)` of an equation of state `p(θ, ψ)`. -/
noncomputable def eosPartialTheta (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) : ℝ :=
  fderiv ℝ p (θ, ψ) (1, 0)

/-- Definitional unfolding of `eosPartialTheta`. -/
theorem eosPartialTheta_def :
    eosPartialTheta = fun p θ ψ ↦ fderiv ℝ p (θ, ψ) (1, 0) := by rfl

/-- Evaluation formula for `eosPartialTheta`. -/
@[simp] theorem eosPartialTheta_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosPartialTheta p θ ψ = fderiv ℝ p (θ, ψ) (1, 0) := by rfl

/-- Thermal-potential partial derivative `p_ψ(θ, ψ)` of an equation of state `p(θ, ψ)`. -/
noncomputable def eosPartialPsi (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) : ℝ :=
  fderiv ℝ p (θ, ψ) (0, 1)

/-- Definitional unfolding of `eosPartialPsi`. -/
theorem eosPartialPsi_def :
    eosPartialPsi = fun p θ ψ ↦ fderiv ℝ p (θ, ψ) (0, 1) := by rfl

/-- Evaluation formula for `eosPartialPsi`. -/
@[simp] theorem eosPartialPsi_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosPartialPsi p θ ψ = fderiv ℝ p (θ, ψ) (0, 1) := by rfl

/-- Second directional derivative `D_v(D_w p)(θ, ψ)` of an equation of state `p(θ, ψ)`. -/
noncomputable def eosSecondPartial (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) (v w : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ p) (θ, ψ) v w

/-- Definitional unfolding of `eosSecondPartial`. -/
theorem eosSecondPartial_def :
    eosSecondPartial = fun p θ ψ v w ↦ fderiv ℝ (fderiv ℝ p) (θ, ψ) v w := by rfl

/-- Evaluation formula for `eosSecondPartial`. -/
@[simp] theorem eosSecondPartial_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) (v w : ℝ × ℝ) :
    eosSecondPartial p θ ψ v w = fderiv ℝ (fderiv ℝ p) (θ, ψ) v w := by rfl

/-- Energy density `ρ = θ p_θ - p` determined by a general equation of state `p(θ, ψ)`. -/
noncomputable def eosRho (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) : ℝ :=
  θ * eosPartialTheta p θ ψ - p (θ, ψ)

/-- Definitional unfolding of `eosRho`. -/
theorem eosRho_def : eosRho = fun p θ ψ ↦ θ * eosPartialTheta p θ ψ - p (θ, ψ) := by rfl

/-- Unexpanded formula for `eosRho`. -/
theorem eosRho_eq (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosRho p θ ψ = θ * eosPartialTheta p θ ψ - p (θ, ψ) := by rfl

/-- Expanded formula for `eosRho`. -/
@[simp] theorem eosRho_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosRho p θ ψ = θ * fderiv ℝ p (θ, ψ) (1, 0) - p (θ, ψ) := by rfl

/-- Particle number density `n = p_ψ / θ` determined by a general equation of state `p(θ, ψ)`. -/
noncomputable def eosN (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) : ℝ :=
  eosPartialPsi p θ ψ / θ

/-- Definitional unfolding of `eosN`. -/
theorem eosN_def : eosN = fun p θ ψ ↦ eosPartialPsi p θ ψ / θ := by rfl

/-- Unexpanded formula for `eosN`. -/
theorem eosN_eq (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosN p θ ψ = eosPartialPsi p θ ψ / θ := by rfl

/-- Expanded formula for `eosN`. -/
@[simp] theorem eosN_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosN p θ ψ = fderiv ℝ p (θ, ψ) (0, 1) / θ := by rfl

/-- Jacobian matrix `A = ∂(ρ, n) / ∂(θ, ψ)` for a general equation of state `p(θ, ψ)`. -/
noncomputable def eosJacobian (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then
      if b = 0 then θ * eosSecondPartial p θ ψ (1, 0) (1, 0)
      else θ * eosSecondPartial p θ ψ (0, 1) (1, 0) - eosPartialPsi p θ ψ
    else
      if b = 0 then (θ * eosSecondPartial p θ ψ (1, 0) (0, 1) - eosPartialPsi p θ ψ) / θ ^ 2
      else eosSecondPartial p θ ψ (0, 1) (0, 1) / θ

/-- Definitional unfolding of `eosJacobian`. -/
theorem eosJacobian_def :
    eosJacobian = fun p θ ψ ↦ Matrix.of fun a b ↦
      if a = 0 then
        if b = 0 then θ * eosSecondPartial p θ ψ (1, 0) (1, 0)
        else θ * eosSecondPartial p θ ψ (0, 1) (1, 0) - eosPartialPsi p θ ψ
      else
        if b = 0 then (θ * eosSecondPartial p θ ψ (1, 0) (0, 1) - eosPartialPsi p θ ψ) / θ ^ 2
        else eosSecondPartial p θ ψ (0, 1) (0, 1) / θ := by rfl

/-- Expanded entry formula for `eosJacobian`. -/
@[simp] theorem eosJacobian_apply (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) (a b : Fin 2) :
    eosJacobian p θ ψ a b =
      if a = 0 then
        if b = 0 then θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (1, 0) (1, 0)
        else θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (0, 1) (1, 0) - fderiv ℝ p (θ, ψ) (0, 1)
      else
        if b = 0 then
          (θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (1, 0) (0, 1) - fderiv ℝ p (θ, ψ) (0, 1)) / θ ^ 2
        else fderiv ℝ (fderiv ℝ p) (θ, ψ) (0, 1) (0, 1) / θ := by rfl

/-- Entry `(0, 0)` of `eosJacobian`. -/
theorem eosJacobian_zero_zero (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosJacobian p θ ψ 0 0 = θ * eosSecondPartial p θ ψ (1, 0) (1, 0) := by
  simp

/-- Entry `(0, 1)` of `eosJacobian`. -/
theorem eosJacobian_zero_one (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosJacobian p θ ψ 0 1 = θ * eosSecondPartial p θ ψ (0, 1) (1, 0) - eosPartialPsi p θ ψ := by
  simp

/-- Entry `(1, 0)` of `eosJacobian`. -/
theorem eosJacobian_one_zero (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosJacobian p θ ψ 1 0 =
      (θ * eosSecondPartial p θ ψ (1, 0) (0, 1) - eosPartialPsi p θ ψ) / θ ^ 2 := by
  simp

/-- Entry `(1, 1)` of `eosJacobian`. -/
theorem eosJacobian_one_one (p : ℝ × ℝ → ℝ) (θ ψ : ℝ) :
    eosJacobian p θ ψ 1 1 = eosSecondPartial p θ ψ (0, 1) (0, 1) / θ := by
  simp

/-- Schwarz symmetry of mixed second partial derivatives for a `C²` equation of state `p(θ, ψ)`. -/
theorem eosSecondPartial_symm {p : ℝ × ℝ → ℝ} {θ ψ : ℝ} (hp : ContDiffAt ℝ 2 p (θ, ψ)) :
    eosSecondPartial p θ ψ (1, 0) (0, 1) = eosSecondPartial p θ ψ (0, 1) (1, 0) := by
  have hsym := hp.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  simpa [eosSecondPartial_apply] using hsym.eq (1, 0) (0, 1)

/-- Maxwell symmetry relation `ρ_ψ = θ² n_θ` between off-diagonal entries of `eosJacobian`. -/
theorem eosJacobian_maxwell {p : ℝ × ℝ → ℝ} {θ ψ : ℝ} (hp : ContDiffAt ℝ 2 p (θ, ψ))
    (hθ : θ ≠ 0) :
    eosJacobian p θ ψ 0 1 = θ ^ 2 * eosJacobian p θ ψ 1 0 := by
  rw [eosJacobian_zero_one, eosJacobian_one_zero, eosSecondPartial_symm hp]
  field_simp [hθ]

/-- Identity `p_θ = (ρ + p) / θ` for a general equation of state. -/
theorem eosPartialTheta_eq {p : ℝ × ℝ → ℝ} {θ ψ : ℝ} (hθ : θ ≠ 0) :
    eosPartialTheta p θ ψ = (eosRho p θ ψ + p (θ, ψ)) / θ := by
  rw [eosRho_eq]
  field_simp [hθ]
  ring

/-- Identity `p_ψ = n θ` for a general equation of state. -/
theorem eosPartialPsi_eq {p : ℝ × ℝ → ℝ} {θ ψ : ℝ} (hθ : θ ≠ 0) :
    eosPartialPsi p θ ψ = eosN p θ ψ * θ := by
  rw [eosN_eq]
  field_simp [hθ]

/-- Spacetime chain rule for `p(θ(y), ψ(y))` at `x`. -/
theorem spacetimeDeriv_eosP {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (δ : Fin 4) :
    spacetimeDeriv (fun y ↦ p (θ y, ψ y)) x δ =
      eosPartialTheta p (θ x) (ψ x) * spacetimeDeriv θ x δ +
        eosPartialPsi p (θ x) (ψ x) * spacetimeDeriv ψ x δ := by
  have hpdiff : DifferentiableAt ℝ p (θ x, ψ x) := hp.differentiableAt (by simp)
  have hpair : HasFDerivAt (fun y ↦ (θ y, ψ y))
      ((fderiv ℝ θ x).prod (fderiv ℝ ψ x)) x :=
    hθ.hasFDerivAt.prodMk hψ.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ p (θ y, ψ y))
      ((fderiv ℝ p (θ x, ψ x)).comp ((fderiv ℝ θ x).prod (fderiv ℝ ψ x))) x :=
    hpdiff.hasFDerivAt.comp x hpair
  have hsplit : (fderiv ℝ p (θ x, ψ x)) (fderiv ℝ θ x (Pi.single δ 1),
        fderiv ℝ ψ x (Pi.single δ 1)) =
      fderiv ℝ θ x (Pi.single δ 1) * fderiv ℝ p (θ x, ψ x) (1, 0) +
        fderiv ℝ ψ x (Pi.single δ 1) * fderiv ℝ p (θ x, ψ x) (0, 1) := by
    have hvec : (fderiv ℝ θ x (Pi.single δ 1), fderiv ℝ ψ x (Pi.single δ 1)) =
        fderiv ℝ θ x (Pi.single δ 1) • ((1 : ℝ), (0 : ℝ)) +
          fderiv ℝ ψ x (Pi.single δ 1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hvec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [spacetimeDeriv_apply, hcomp.fderiv]
  change (fderiv ℝ p (θ x, ψ x))
      (fderiv ℝ θ x (Pi.single δ 1), fderiv ℝ ψ x (Pi.single δ 1)) = _
  rw [hsplit, eosPartialTheta_apply, eosPartialPsi_apply,
    spacetimeDeriv_apply, spacetimeDeriv_apply]
  ring

private theorem differentiableAt_fderiv_of_contDiffAt2 {p : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hp : ContDiffAt ℝ 2 p z) :
    DifferentiableAt ℝ (fderiv ℝ p) z := by
  have h2 : ContDiffAt ℝ ((1 + 1 : ℕ) : ℕ∞ω) p z := by simpa using hp
  rcases contDiffAt_succ_iff_hasFDerivAt.mp h2 with ⟨f', ⟨u, hu, hfu⟩, hf'⟩
  have heq : f' =ᶠ[nhds z] fderiv ℝ p :=
    Filter.eventually_of_mem hu fun y hy ↦ (hfu y hy).fderiv.symm
  exact (hf'.differentiableAt (by simp)).congr_of_eventuallyEq heq.symm

private theorem eosPartial_differentiableAt {p : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hp : ContDiffAt ℝ 2 p z) (w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ p q w) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ p) z := differentiableAt_fderiv_of_contDiffAt2 hp
  exact (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp z hfd

private theorem eosPartial_comp_differentiableAt {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ p (θ y, ψ y) w) x := by
  have hd := (eosPartial_differentiableAt (θ x, ψ x) hp w).comp x (hθ.prodMk hψ)
  exact hd

private theorem spacetimeDeriv_eosPartial {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x)
    (w : ℝ × ℝ) (δ : Fin 4) :
    spacetimeDeriv (fun y ↦ fderiv ℝ p (θ y, ψ y) w) x δ =
      eosSecondPartial p (θ x) (ψ x) (1, 0) w * spacetimeDeriv θ x δ +
        eosSecondPartial p (θ x) (ψ x) (0, 1) w * spacetimeDeriv ψ x δ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ p) (θ x, ψ x) :=
    differentiableAt_fderiv_of_contDiffAt2 hp
  have hev : HasFDerivAt (fun q ↦ fderiv ℝ p q w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ p) (θ x, ψ x))) (θ x, ψ x) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (θ x, ψ x) hfd.hasFDerivAt
  have hpair : HasFDerivAt (fun y ↦ (θ y, ψ y))
      ((fderiv ℝ θ x).prod (fderiv ℝ ψ x)) x :=
    hθ.hasFDerivAt.prodMk hψ.hasFDerivAt
  have hcomp := hev.comp x hpair
  have hsplit : (fderiv ℝ (fderiv ℝ p) (θ x, ψ x))
        (fderiv ℝ θ x (Pi.single δ 1), fderiv ℝ ψ x (Pi.single δ 1)) w =
      fderiv ℝ θ x (Pi.single δ 1) * fderiv ℝ (fderiv ℝ p) (θ x, ψ x) (1, 0) w +
        fderiv ℝ ψ x (Pi.single δ 1) * fderiv ℝ (fderiv ℝ p) (θ x, ψ x) (0, 1) w := by
    have hvec : (fderiv ℝ θ x (Pi.single δ 1), fderiv ℝ ψ x (Pi.single δ 1)) =
        fderiv ℝ θ x (Pi.single δ 1) • ((1 : ℝ), (0 : ℝ)) +
          fderiv ℝ ψ x (Pi.single δ 1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hvec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [spacetimeDeriv_apply]
  change (fderiv ℝ ((fun q ↦ fderiv ℝ p q w) ∘ fun y ↦ (θ y, ψ y)) x) (Pi.single δ 1) = _
  rw [hcomp.fderiv]
  change ((fderiv ℝ (fderiv ℝ p) (θ x, ψ x))
      (fderiv ℝ θ x (Pi.single δ 1), fderiv ℝ ψ x (Pi.single δ 1))) w = _
  rw [hsplit, eosSecondPartial_apply, eosSecondPartial_apply,
    spacetimeDeriv_apply, spacetimeDeriv_apply]
  ring

/-- Differentiability of `y ↦ eosRho p (θ y) (ψ y)` at `x`. -/
theorem eosRho_differentiableAt {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ eosRho p (θ y) (ψ y)) x := by
  have hpθ := eosPartial_comp_differentiableAt hp hθ hψ (1, 0)
  have hp0 : DifferentiableAt ℝ (fun y ↦ p (θ y, ψ y)) x :=
    (hp.differentiableAt (by simp)).comp x (hθ.prodMk hψ)
  simpa only [eosRho_apply] using (hθ.fun_mul hpθ).fun_sub hp0

/-- Differentiability of `y ↦ eosN p (θ y) (ψ y)` at `x` when `θ x ≠ 0`. -/
theorem eosN_differentiableAt {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (hθx : θ x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ eosN p (θ y) (ψ y)) x := by
  have hpψ := eosPartial_comp_differentiableAt hp hθ hψ (0, 1)
  simpa only [eosN_apply, div_eq_mul_inv] using hpψ.fun_mul (hθ.fun_inv hθx)

/-- Exact rest-frame Euler momentum divergence identity `[FTIG] (4.10)` for a general `C²` EOS
(multiplicative form). -/
theorem restFrame_euler_momentum_eos_mul {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x)
    (hU : DifferentiableAt ℝ U x) (hrest : U x = restVelocity) (hθx : θ x ≠ 0) (j : Fin 3) :
    ∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerStressEnergy (eosRho p (θ y) (ψ y)) (p (θ y, ψ y)) (U y)
          j.succ β) x β =
      ((eosRho p (θ x) (ψ x) + p (θ x, ψ x)) / θ x) *
          (spacetimeDeriv θ x j.succ + θ x * spacetimeVecDeriv U x 0 j.succ) +
        eosN p (θ x) (ψ x) * θ x * spacetimeDeriv ψ x j.succ := by
  have hρd := eosRho_differentiableAt hp hθ hψ
  have hpd : DifferentiableAt ℝ (fun y ↦ p (θ y, ψ y)) x :=
    (hp.differentiableAt (by simp)).comp x (hθ.prodMk hψ)
  rw [restFrame_euler_momentum_div hρd hpd hU hrest j,
    spacetimeDeriv_eosP hp hθ hψ j.succ, eosPartialTheta_eq hθx, eosPartialPsi_eq hθx]
  field_simp [hθx]
  ring

/-- Exact rest-frame Euler momentum divergence identity `[FTIG] (4.10)` for a general `C²` EOS,
relating `(∇θ + θ u̇)/θ² + ∇ψ/h` directly to `∂_β T^{j+1, β}`. -/
theorem restFrame_euler_momentum_eos_div {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x)
    (hU : DifferentiableAt ℝ U x) (hrest : U x = restVelocity)
    (hθx : θ x ≠ 0) (hρp : eosRho p (θ x) (ψ x) + p (θ x, ψ x) ≠ 0) (j : Fin 3) :
    (spacetimeDeriv θ x j.succ + θ x * spacetimeVecDeriv U x 0 j.succ) / θ x ^ 2 +
        spacetimeDeriv ψ x j.succ /
          specificEnthalpy (eosRho p (θ x) (ψ x)) (p (θ x, ψ x)) (eosN p (θ x) (ψ x)) =
      (∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerStressEnergy (eosRho p (θ y) (ψ y)) (p (θ y, ψ y)) (U y)
          j.succ β) x β) / ((eosRho p (θ x) (ψ x) + p (θ x, ψ x)) * θ x) := by
  rw [restFrame_euler_momentum_eos_mul hp hθ hψ hU hrest hθx j, specificEnthalpy_apply]
  field_simp [hθx, hρp]

/-- Spacetime chain rule for `eosRho p (θ y) (ψ y)` in terms of `eosJacobian`. -/
theorem spacetimeDeriv_eosRho {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (δ : Fin 4) :
    spacetimeDeriv (fun y ↦ eosRho p (θ y) (ψ y)) x δ =
      eosJacobian p (θ x) (ψ x) 0 0 * spacetimeDeriv θ x δ +
        eosJacobian p (θ x) (ψ x) 0 1 * spacetimeDeriv ψ x δ := by
  have hpθ := (eosPartial_comp_differentiableAt hp hθ hψ (1, 0)).hasFDerivAt
  have hp0 : HasFDerivAt (fun y ↦ p (θ y, ψ y))
      (fderiv ℝ (fun y ↦ p (θ y, ψ y)) x) x :=
    ((hp.differentiableAt (by simp)).comp x (hθ.prodMk hψ)).hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ θ y * fderiv ℝ p (θ y, ψ y) (1, 0) - p (θ y, ψ y))
      ((θ x • fderiv ℝ (fun y ↦ fderiv ℝ p (θ y, ψ y) (1, 0)) x +
        fderiv ℝ p (θ x, ψ x) (1, 0) • fderiv ℝ θ x) -
        fderiv ℝ (fun y ↦ p (θ y, ψ y)) x) x :=
    (hθ.hasFDerivAt.fun_mul hpθ).fun_sub hp0
  have hfn : (fun y ↦ eosRho p (θ y) (ψ y)) =
      fun y ↦ θ y * fderiv ℝ p (θ y, ψ y) (1, 0) - p (θ y, ψ y) :=
    funext fun y ↦ eosRho_apply p (θ y) (ψ y)
  rw [hfn, spacetimeDeriv_apply, hmul.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← spacetimeDeriv_apply]
  rw [spacetimeDeriv_eosPartial hp hθ hψ (1, 0) δ, spacetimeDeriv_eosP hp hθ hψ δ,
    eosJacobian_zero_zero, eosJacobian_zero_one, eosPartialTheta_apply, eosPartialPsi_apply]
  ring

/-- Spacetime chain rule for `eosN p (θ y) (ψ y)` in terms of `eosJacobian`. -/
theorem spacetimeDeriv_eosN {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (hθx : θ x ≠ 0) (δ : Fin 4) :
    spacetimeDeriv (fun y ↦ eosN p (θ y) (ψ y)) x δ =
      eosJacobian p (θ x) (ψ x) 1 0 * spacetimeDeriv θ x δ +
        eosJacobian p (θ x) (ψ x) 1 1 * spacetimeDeriv ψ x δ := by
  have hpψ := (eosPartial_comp_differentiableAt hp hθ hψ (0, 1)).hasFDerivAt
  have hinv : HasFDerivAt (fun y ↦ (θ y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (θ x)⁻¹ (θ x)⁻¹).comp (fderiv ℝ θ x)) x :=
    (hasFDerivAt_inv' hθx).comp x hθ.hasFDerivAt
  have hmul := hpψ.fun_mul hinv
  have hfn : (fun y ↦ eosN p (θ y) (ψ y)) =
      fun y ↦ fderiv ℝ p (θ y, ψ y) (0, 1) * (θ y)⁻¹ :=
    funext fun y ↦ by rw [eosN_apply, div_eq_mul_inv]
  rw [hfn, spacetimeDeriv_apply, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_eq_mul, ← spacetimeDeriv_apply]
  rw [spacetimeDeriv_eosPartial hp hθ hψ (0, 1) δ,
    eosJacobian_one_zero, eosJacobian_one_one, eosPartialPsi_apply]
  field_simp [hθx]
  ring

/-- Matrix-vector form of the time-derivative chain rule for `(eosRho, eosN)`. -/
theorem spacetimeDeriv_eos_mulVec {p : ℝ × ℝ → ℝ} {θ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : ContDiffAt ℝ 2 p (θ x, ψ x))
    (hθ : DifferentiableAt ℝ θ x) (hψ : DifferentiableAt ℝ ψ x) (hθx : θ x ≠ 0) :
    ![spacetimeDeriv (fun y ↦ eosRho p (θ y) (ψ y)) x 0,
        spacetimeDeriv (fun y ↦ eosN p (θ y) (ψ y)) x 0] =
      eosJacobian p (θ x) (ψ x) *ᵥ ![spacetimeDeriv θ x 0, spacetimeDeriv ψ x 0] := by
  ext a
  fin_cases a
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact spacetimeDeriv_eosRho hp hθ hψ 0
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact spacetimeDeriv_eosN hp hθ hψ hθx 0

/-- Compatibility of a thermodynamic shift `(Δρ, Δp, Δn)` with a general equation of state
`p(θ, ψ)` parameterized by `(Δθ, Δψ)`. -/
def IsGeneralEOSThermoShiftCompat (p : ℝ × ℝ → ℝ) (θ ψ Δθ Δψ Δρ Δp Δn : ℝ) : Prop :=
  Δρ = eosJacobian p θ ψ 0 0 * Δθ + eosJacobian p θ ψ 0 1 * Δψ ∧
    Δn = eosJacobian p θ ψ 1 0 * Δθ + eosJacobian p θ ψ 1 1 * Δψ ∧
    Δp = eosPartialTheta p θ ψ * Δθ + eosPartialPsi p θ ψ * Δψ

/-- Definitional unfolding of `IsGeneralEOSThermoShiftCompat`. -/
theorem isGeneralEOSThermoShiftCompat_def :
    IsGeneralEOSThermoShiftCompat = fun p θ ψ Δθ Δψ Δρ Δp Δn ↦
      Δρ = eosJacobian p θ ψ 0 0 * Δθ + eosJacobian p θ ψ 0 1 * Δψ ∧
        Δn = eosJacobian p θ ψ 1 0 * Δθ + eosJacobian p θ ψ 1 1 * Δψ ∧
        Δp = eosPartialTheta p θ ψ * Δθ + eosPartialPsi p θ ψ * Δψ := by rfl

/-- Unexpanded characterization of `IsGeneralEOSThermoShiftCompat`. -/
theorem isGeneralEOSThermoShiftCompat_eq (p : ℝ × ℝ → ℝ) (θ ψ Δθ Δψ Δρ Δp Δn : ℝ) :
    IsGeneralEOSThermoShiftCompat p θ ψ Δθ Δψ Δρ Δp Δn ↔
      Δρ = eosJacobian p θ ψ 0 0 * Δθ + eosJacobian p θ ψ 0 1 * Δψ ∧
        Δn = eosJacobian p θ ψ 1 0 * Δθ + eosJacobian p θ ψ 1 1 * Δψ ∧
        Δp = eosPartialTheta p θ ψ * Δθ + eosPartialPsi p θ ψ * Δψ := by
  exact Iff.rfl

/-- Expanded characterization of `IsGeneralEOSThermoShiftCompat`. -/
@[simp] theorem isGeneralEOSThermoShiftCompat_iff (p : ℝ × ℝ → ℝ) (θ ψ Δθ Δψ Δρ Δp Δn : ℝ) :
    IsGeneralEOSThermoShiftCompat p θ ψ Δθ Δψ Δρ Δp Δn ↔
      Δρ = θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (1, 0) (1, 0) * Δθ +
          (θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (0, 1) (1, 0) - fderiv ℝ p (θ, ψ) (0, 1)) * Δψ ∧
        Δn = (θ * fderiv ℝ (fderiv ℝ p) (θ, ψ) (1, 0) (0, 1) -
            fderiv ℝ p (θ, ψ) (0, 1)) / θ ^ 2 * Δθ +
          fderiv ℝ (fderiv ℝ p) (θ, ψ) (0, 1) (0, 1) / θ * Δψ ∧
        Δp = fderiv ℝ p (θ, ψ) (1, 0) * Δθ + fderiv ℝ p (θ, ψ) (0, 1) * Δψ := by
  dsimp only [IsGeneralEOSThermoShiftCompat]
  simp only [eosJacobian_apply, eosPartialTheta_apply, eosPartialPsi_apply,
    Fin.isValue, ↓reduceIte]
  exact Iff.rfl

/-- Exact Maxwell/Schwarz cancellation identity for a general `C²` equation of state `p(θ, ψ)`. -/
theorem negatedMatEntropyProd_thermoShiftMat_generalEOS {p : ℝ × ℝ → ℝ}
    {θ ψ θDot ψDot ρDot nDot Δθ Δψ Δρ Δp Δn : ℝ}
    (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) (gradψ : Fin 3 → ℝ)
    (hp : ContDiffAt ℝ 2 p (θ, ψ)) (hθ : θ ≠ 0)
    (hρDot : ρDot = eosJacobian p θ ψ 0 0 * θDot + eosJacobian p θ ψ 0 1 * ψDot)
    (hnDot : nDot = eosJacobian p θ ψ 1 0 * θDot + eosJacobian p θ ψ 1 1 * ψDot)
    (hcompat : IsGeneralEOSThermoShiftCompat p θ ψ Δθ Δψ Δρ Δp Δn) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (thermoShiftMat Δρ Δp Δn) =
      (ρDot + (eosRho p θ ψ + p (θ, ψ)) * ∑ k : Fin 3, du k k) * (Δθ / θ ^ 2) +
        (nDot + eosN p θ ψ * ∑ k : Fin 3, du k k) * Δψ := by
  rcases (isGeneralEOSThermoShiftCompat_eq ..).mp hcompat with ⟨hΔρ, hΔn, hΔp⟩
  have hmax : eosJacobian p θ ψ 0 1 = θ ^ 2 * eosJacobian p θ ψ 1 0 :=
    eosJacobian_maxwell hp hθ
  rw [negatedMatEntropyProd_thermoShiftMat, hΔρ, hΔn, hΔp, hρDot, hnDot,
    eosPartialTheta_eq hθ, eosPartialPsi_eq hθ, hmax]
  field_simp [hθ]
  ring

end ShiftsAndEOS

/-! ### 3. Proposition 1 and Second Law to Leading Order -/

section Proposition1AndSecondLaw

private theorem isBigO_id_one_nhdsGT :
    (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_⟩
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos hε.1]
  exact hε.2.le

private theorem nonneg_add_sq_of_sub_isBigO {Q₁ Q₂ : ℝ → ℝ}
    (hdiff : (fun ε ↦ Q₁ ε - Q₂ ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2))
    (hQ₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q₂ ε) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q₁ ε + C * ε ^ 2 := by
  rcases hdiff.bound with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, hQ₂] with ε hε h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at hε
  linarith [(abs_le.mp hε).1]

private theorem thetaDot_isBigO_one {γ : ℝ} {θ θDot : ℝ → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ}
    (hθ : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε)) :
    θDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := hrθ.trans isBigO_id_one_nhdsGT
  have h2 : (fun ε ↦ (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) :=
    ((hθ.const_mul_left (γ - 1)).mul (isBigO_sum_fin3 fun k ↦ hdu k k)).congr_right
      fun _ ↦ one_mul 1
  exact (h1.sub h2).congr_left fun ε ↦ by ring

private theorem psiDot_isBigO_one {m γ : ℝ} {θ ψDot : ℝ → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ}
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε)) :
    ψDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := hrψ.trans isBigO_id_one_nhdsGT
  have h2 : (fun ε ↦ (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
    have hmθ : (fun ε ↦ (γ - 1) * (m / θ ε)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      (hθ_inv.const_mul_left ((γ - 1) * m)).congr_left fun ε ↦ by
        rw [div_eq_mul_inv]; ring
    exact (hmθ.mul (isBigO_sum_fin3 fun k ↦ hdu k k)).congr_right fun _ ↦ one_mul 1
  exact (h1.add h2).congr_left fun ε ↦ by ring

/-- Entropy-production increment of a velocity shift `Δu = O(ε)` is `O(ε²)` under the `O(ε)`
Eulerian momentum balance residual. -/
theorem negatedMatEntropyProd_velocityShiftMat_isBigO {θ : ℝ → ℝ} (θDot : ℝ → ℝ)
    {gradθ uDot : ℝ → Fin 3 → ℝ} (du : ℝ → Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ → ℝ) {gradψ : ℝ → Fin 3 → ℝ} {h : ℝ → ℝ} {Δu : ℝ → Fin 3 → ℝ}
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hrg : ∀ i : Fin 3,
      (fun ε ↦ (gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε))
    (hΔu : ∀ i : Fin 3, (fun ε ↦ Δu ε i) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (velocityShiftMat (h ε) (Δu ε))) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) := by
  have hsum : (fun ε ↦ ∑ i : Fin 3,
      ((gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) * Δu ε i) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) :=
    isBigO_sum_fin3 fun i ↦
      ((hrg i).mul (hΔu i)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun ε ↦ (sq ε).symm)
  refine hsum.congr' (hθ_ne.mono fun ε hθε ↦ ?_) EventuallyEq.rfl
  exact (negatedMatEntropyProd_velocityShiftMat hθε (θDot ε) (gradθ ε) (uDot ε) (du ε)
    (ψDot ε) (gradψ ε) (h ε) (Δu ε)).symm

/-- Proposition 1 (velocity shifts): adding `velocityShiftMat (h ε) (Δu ε)` with `Δu = O(ε)`
changes entropy production by `O(ε²)`. -/
theorem prop1_velocityShift_isBigO {θ : ℝ → ℝ} (θDot : ℝ → ℝ)
    {gradθ uDot : ℝ → Fin 3 → ℝ} (du : ℝ → Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ → ℝ) {gradψ : ℝ → Fin 3 → ℝ} {h : ℝ → ℝ} {Δu : ℝ → Fin 3 → ℝ}
    (M : ℝ → Matrix (Fin 5) (Fin 4) ℝ)
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hrg : ∀ i : Fin 3,
      (fun ε ↦ (gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε))
    (hΔu : ∀ i : Fin 3, (fun ε ↦ Δu ε i) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε + velocityShiftMat (h ε) (Δu ε)) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa only [negatedMatEntropyProd_add, add_sub_cancel_left] using
    negatedMatEntropyProd_velocityShiftMat_isBigO θDot du ψDot hθ_ne hrg hΔu

/-- For a general `C²` equation of state `p(θ, ψ)`, an `O(ε)` Eulerian momentum balance residual
yields the `O(ε)` gradient reexpression relation used in Proposition 1 for velocity shifts. -/
theorem eos_gradReexpr_momentum_isBigO {p : ℝ × ℝ → ℝ}
    {θ ψ : ℝ → (Fin 4 → ℝ) → ℝ} {U : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε x, ψ ε x))
    (hθ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (θ ε) x)
    (hψ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ψ ε) x)
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (U ε) x)
    (hrest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), U ε x = restVelocity)
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε x ≠ 0)
    (hρp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), eosRho p (θ ε x) (ψ ε x) + p (θ ε x, ψ ε x) ≠ 0)
    (hden_inv : (fun ε ↦ ((eosRho p (θ ε x) (ψ ε x) + p (θ ε x, ψ ε x)) * θ ε x)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hmom : ∀ j : Fin 3, (fun ε ↦ ∑ β : Fin 4,
      spacetimeDeriv (fun y ↦ eulerStressEnergy (eosRho p (θ ε y) (ψ ε y))
        (p (θ ε y, ψ ε y)) (U ε y) j.succ β) x β) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (j : Fin 3) :
    (fun ε ↦ (spacetimeDeriv (θ ε) x j.succ + θ ε x * spacetimeVecDeriv (U ε) x 0 j.succ) /
          θ ε x ^ 2 +
        spacetimeDeriv (ψ ε) x j.succ /
          specificEnthalpy (eosRho p (θ ε x) (ψ ε x)) (p (θ ε x, ψ ε x))
            (eosN p (θ ε x) (ψ ε x))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  refine ((hmom j).mul hden_inv).congr' ?_ (Eventually.of_forall fun ε ↦ mul_one ε)
  filter_upwards [hp, hθ, hψ, hU, hrest, hθ_ne, hρp] with
    ε hpε hθε hψε hUε hrestε hθxε hρpε
  rw [restFrame_euler_momentum_eos_div hpε hθε hψε hUε hrestε hθxε hρpε j, div_eq_mul_inv]

/-- Under uniform bounds on `eosJacobian` and its inverse determinant, `O(ε)` thermodynamic shifts
`(Δρ, Δn)` yield `O(ε)` parameter shifts `(Δθ, Δψ)`. -/
theorem deltaTheta_deltaPsi_isBigO_of_deltaRho_deltaN {p : ℝ × ℝ → ℝ}
    {θ ψ Δθ Δψ Δρ Δp Δn : ℝ → ℝ}
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε) (ψ ε) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hA : ∀ a b : Fin 2, (fun ε ↦ eosJacobian p (θ ε) (ψ ε) a b) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)))
    (hdet_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (eosJacobian p (θ ε) (ψ ε)).det ≠ 0)
    (hdet_inv : (fun ε ↦ ((eosJacobian p (θ ε) (ψ ε)).det)⁻¹) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)))
    (hΔρ : Δρ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔn : Δn =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) ∧ Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hnumθ : (fun ε ↦ eosJacobian p (θ ε) (ψ ε) 1 1 * Δρ ε -
      eosJacobian p (θ ε) (ψ ε) 0 1 * Δn ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (((hA 1 1).mul hΔρ).sub ((hA 0 1).mul hΔn)).congr_right fun ε ↦ one_mul ε
  have hnumψ : (fun ε ↦ eosJacobian p (θ ε) (ψ ε) 0 0 * Δn ε -
      eosJacobian p (θ ε) (ψ ε) 1 0 * Δρ ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (((hA 0 0).mul hΔn).sub ((hA 1 0).mul hΔρ)).congr_right fun ε ↦ one_mul ε
  refine ⟨(hdet_inv.mul hnumθ).congr' ?_ (Eventually.of_forall fun ε ↦ one_mul ε),
    (hdet_inv.mul hnumψ).congr' ?_ (Eventually.of_forall fun ε ↦ one_mul ε)⟩
  · filter_upwards [hcompat, hdet_ne] with ε hc hd
    rcases (isGeneralEOSThermoShiftCompat_eq ..).mp hc with ⟨h1, h2, _⟩
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two, h1, h2]; field_simp [hd]; ring
  · filter_upwards [hcompat, hdet_ne] with ε hc hd
    rcases (isGeneralEOSThermoShiftCompat_eq ..).mp hc with ⟨h1, h2, _⟩
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two, h1, h2]; field_simp [hd]; ring

/-- For a general `C²` equation of state `p(θ, ψ)`, the entropy-production increment of an
EOS-compatible thermodynamic shift of order `O(ε)` is `O(ε²)` under `O(ε)` Eulerian energy and
particle-number balances. -/
theorem negatedMatEntropyProd_thermoShiftMat_generalEOS_isBigO {p : ℝ × ℝ → ℝ}
    {θ ψ θDot ρDot nDot ψDot Δθ Δψ Δρ Δp Δn : ℝ → ℝ}
    (gradθ uDot : ℝ → Fin 3 → ℝ) {du : ℝ → Fin 3 → Fin 3 → ℝ} (gradψ : ℝ → Fin 3 → ℝ)
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε, ψ ε))
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hρDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ρDot ε = eosJacobian p (θ ε) (ψ ε) 0 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 0 1 * ψDot ε)
    (hnDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nDot ε = eosJacobian p (θ ε) (ψ ε) 1 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 1 1 * ψDot ε)
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε) (ψ ε) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hbalE : (fun ε ↦ ρDot ε +
        (eosRho p (θ ε) (ψ ε) + p (θ ε, ψ ε)) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hbalN : (fun ε ↦ nDot ε + eosN p (θ ε) (ψ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔθ : Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔψ : Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) := by
  have hθ2_inv : (fun ε ↦ (θ ε ^ 2)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa [sq, mul_inv] using hθ_inv.mul hθ_inv
  have ht1 : (fun ε ↦ (ρDot ε + (eosRho p (θ ε) (ψ ε) + p (θ ε, ψ ε)) *
      ∑ k : Fin 3, du ε k k) * (Δθ ε / θ ε ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((hbalE.mul hΔθ).mul hθ2_inv).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [div_eq_mul_inv]; ring)
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_one, sq])
  have ht2 : (fun ε ↦ (nDot ε + eosN p (θ ε) (ψ ε) * ∑ k : Fin 3, du ε k k) * Δψ ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    (hbalN.mul hΔψ).congr_right fun ε ↦ (sq ε).symm
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hp, hθ_ne, hρDot, hnDot, hcompat] with ε hpε hθε hρE hnE hc
  exact (negatedMatEntropyProd_thermoShiftMat_generalEOS (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    hpε hθε hρE hnE hc).symm

/-- Proposition 1 (general `C²` EOS thermodynamic shifts): adding an EOS-compatible thermodynamic
shift `thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)` of order `O(ε)` changes entropy production by
`O(ε²)`. -/
theorem prop1_thermoShift_isBigO {p : ℝ × ℝ → ℝ}
    {θ ψ θDot ρDot nDot ψDot Δθ Δψ Δρ Δp Δn : ℝ → ℝ}
    (gradθ uDot : ℝ → Fin 3 → ℝ) {du : ℝ → Fin 3 → Fin 3 → ℝ} (gradψ : ℝ → Fin 3 → ℝ)
    (M : ℝ → Matrix (Fin 5) (Fin 4) ℝ)
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε, ψ ε))
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hρDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ρDot ε = eosJacobian p (θ ε) (ψ ε) 0 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 0 1 * ψDot ε)
    (hnDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nDot ε = eosJacobian p (θ ε) (ψ ε) 1 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 1 1 * ψDot ε)
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε) (ψ ε) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hbalE : (fun ε ↦ ρDot ε +
        (eosRho p (θ ε) (ψ ε) + p (θ ε, ψ ε)) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hbalN : (fun ε ↦ nDot ε + eosN p (θ ε) (ψ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔθ : Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔψ : Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε + thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa only [negatedMatEntropyProd_add, add_sub_cancel_left] using
    negatedMatEntropyProd_thermoShiftMat_generalEOS_isBigO gradθ uDot gradψ hp hθ_ne hθ_inv
      hρDot hnDot hcompat hbalE hbalN hΔθ hΔψ

/-- Field-level corollary of Proposition 1 for thermodynamic shifts under a general `C²` EOS
`p(θ, ψ)`, deriving the chain-rule balances from Euler's rest-frame energy and number
equations. -/
theorem prop1_thermoShift_of_fields_isBigO {p : ℝ × ℝ → ℝ}
    {θ ψ : ℝ → (Fin 4 → ℝ) → ℝ} {U : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    {Δθ Δψ Δρ Δp Δn : ℝ → ℝ} {M : ℝ → Matrix (Fin 5) (Fin 4) ℝ}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε x, ψ ε x))
    (hθ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (θ ε) x)
    (hψ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ψ ε) x)
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (U ε) x)
    (hrest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), U ε x = restVelocity)
    (hdU0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : Fin 4, spacetimeVecDeriv (U ε) x δ 0 = 0)
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε x ≠ 0)
    (hθ_inv : (fun ε ↦ (θ ε x)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hE : (fun ε ↦ ∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerStressEnergy (eosRho p (θ ε y) (ψ ε y))
          (p (θ ε y, ψ ε y)) (U ε y) 0 β) x β) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hN : (fun ε ↦ ∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerNumberCurrent (eosN p (θ ε y) (ψ ε y))
          (U ε y) β) x β) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε x) (ψ ε x) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hΔθ : Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔψ : Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    let θDot := fun ε ↦ spacetimeDeriv (θ ε) x 0
    let gradθ := fun ε (i : Fin 3) ↦ spacetimeDeriv (θ ε) x i.succ
    let uDot := fun ε (i : Fin 3) ↦ spacetimeVecDeriv (U ε) x 0 i.succ
    let du := fun ε (j i : Fin 3) ↦ spacetimeVecDeriv (U ε) x j.succ i.succ
    let ψDot := fun ε ↦ spacetimeDeriv (ψ ε) x 0
    let gradψ := fun ε (j : Fin 3) ↦ spacetimeDeriv (ψ ε) x j.succ
    (fun ε ↦ negatedMatEntropyProd (θ ε x) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε + thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)) -
      negatedMatEntropyProd (θ ε x) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro θDot gradθ uDot du ψDot gradψ
  let ρDot := fun ε ↦ spacetimeDeriv (fun y ↦ eosRho p (θ ε y) (ψ ε y)) x 0
  let nDot := fun ε ↦ spacetimeDeriv (fun y ↦ eosN p (θ ε y) (ψ ε y)) x 0
  have hρDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ρDot ε = eosJacobian p (θ ε x) (ψ ε x) 0 0 * θDot ε +
        eosJacobian p (θ ε x) (ψ ε x) 0 1 * ψDot ε := by
    filter_upwards [hp, hθ, hψ] with ε hpε hθε hψε
    exact spacetimeDeriv_eosRho hpε hθε hψε 0
  have hnDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nDot ε = eosJacobian p (θ ε x) (ψ ε x) 1 0 * θDot ε +
        eosJacobian p (θ ε x) (ψ ε x) 1 1 * ψDot ε := by
    filter_upwards [hp, hθ, hψ, hθ_ne] with ε hpε hθε hψε hθxε
    exact spacetimeDeriv_eosN hpε hθε hψε hθxε 0
  have hbalE : (fun ε ↦ ρDot ε +
      (eosRho p (θ ε x) (ψ ε x) + p (θ ε x, ψ ε x)) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε) := by
    refine hE.congr' ?_ EventuallyEq.rfl
    filter_upwards [hp, hθ, hψ, hU, hrest, hdU0] with ε hpε hθε hψε hUε hrestε hdU0ε
    have hρd := eosRho_differentiableAt hpε hθε hψε
    have hpd : DifferentiableAt ℝ (fun y ↦ p (θ ε y, ψ ε y)) x :=
      (hpε.differentiableAt (by simp)).comp x (hθε.prodMk hψε)
    exact restFrame_euler_energy_div hρd hpd hUε hrestε hdU0ε
  have hbalN : (fun ε ↦ nDot ε + eosN p (θ ε x) (ψ ε x) * ∑ k : Fin 3, du ε k k)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    refine hN.congr' ?_ EventuallyEq.rfl
    filter_upwards [hp, hθ, hψ, hU, hrest, hdU0, hθ_ne] with
      ε hpε hθε hψε hUε hrestε hdU0ε hθxε
    have hnd := eosN_differentiableAt hpε hθε hψε hθxε
    exact restFrame_euler_number_div hnd hUε hrestε hdU0ε
  exact prop1_thermoShift_isBigO gradθ uDot gradψ M hp hθ_ne hθ_inv hρDot hnDot hcompat
    hbalE hbalN hΔθ hΔψ

/-- Exact polytropic thermodynamic-shift entropy-production identity under
`IsPolyThermoShiftCompat`. -/
theorem negatedMatEntropyProd_thermoShiftMat_poly_eq {m γ θ : ℝ} (hθ : θ ≠ 0) (hγ : γ ≠ 1)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) (ψDot : ℝ)
    (gradψ : Fin 3 → ℝ) {Δρ Δp Δn : ℝ} (hcompat : IsPolyThermoShiftCompat m γ Δρ Δp Δn) :
    negatedMatEntropyProd θ θDot gradθ uDot du ψDot gradψ (thermoShiftMat Δρ Δp Δn) =
      (1 / θ ^ 2) * (θDot + (γ - 1) * θ * ∑ k : Fin 3, du k k) * Δρ +
        (ψDot - (γ - 1) * (m / θ) * ∑ k : Fin 3, du k k) * Δn := by
  rw [negatedMatEntropyProd_thermoShiftMat, (isPolyThermoShiftCompat_iff ..).mp hcompat]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hθ, hγ1]
  ring

/-- For a polytropic equation of state, the entropy-production increment of a compatible
thermodynamic shift `(Δρ, Δp, Δn) = O(ε)` is `O(ε²)` under the `O(ε)` Eulerian temperature and
thermal-potential time-derivative relations. -/
theorem negatedMatEntropyProd_thermoShiftMat_poly_isBigO {m γ : ℝ} (hγ : γ ≠ 1)
    {θ θDot ψDot Δρ Δp Δn : ℝ → ℝ} (gradθ uDot : ℝ → Fin 3 → ℝ)
    {du : ℝ → Fin 3 → Fin 3 → ℝ} (gradψ : ℝ → Fin 3 → ℝ)
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔρ : Δρ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔn : Δn =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ 2) := by
  have hθ2_inv : (fun ε ↦ 1 / θ ε ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa [one_div, sq, mul_inv] using hθ_inv.mul hθ_inv
  have ht1 : (fun ε ↦ (1 / θ ε ^ 2) * (θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) * Δρ ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((hθ2_inv.mul hrθ).mul hΔρ).congr_right fun ε ↦ by rw [one_mul, sq]
  have ht2 : (fun ε ↦ (ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) * Δn ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    (hrψ.mul hΔn).congr_right fun ε ↦ (sq ε).symm
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hθ_ne, hcompat] with ε hθε hc
  exact (negatedMatEntropyProd_thermoShiftMat_poly_eq hθε hγ (θDot ε) (gradθ ε) (uDot ε)
    (du ε) (ψDot ε) (gradψ ε) hc).symm

/-- Proposition 1 (polytropic thermodynamic shifts): adding a polytropic-compatible thermodynamic
shift `thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)` of order `O(ε)` changes entropy production by
`O(ε²)`. -/
theorem prop1_poly_thermoShift_isBigO {m γ : ℝ} (hγ : γ ≠ 1)
    {θ θDot ψDot Δρ Δp Δn : ℝ → ℝ} (gradθ uDot : ℝ → Fin 3 → ℝ)
    {du : ℝ → Fin 3 → Fin 3 → ℝ} (gradψ : ℝ → Fin 3 → ℝ) (M : ℝ → Matrix (Fin 5) (Fin 4) ℝ)
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔρ : Δρ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔn : Δn =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε + thermoShiftMat (Δρ ε) (Δp ε) (Δn ε)) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa only [negatedMatEntropyProd_add, add_sub_cancel_left] using
    negatedMatEntropyProd_thermoShiftMat_poly_isBigO hγ gradθ uDot gradψ hθ_ne hθ_inv hcompat
      hrθ hrψ hΔρ hΔn

/-- Proposition 1 (gradient reexpressions): if two dissipation matrices differ by `O(ε²)` entrywise
and all field gradients are `O(1)`, their entropy productions differ by `O(ε²)`. -/
theorem prop1_gradReexpr_isBigO {θ θDot ψDot : ℝ → ℝ}
    {gradθ uDot : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    {M₁ M₂ : ℝ → Matrix (Fin 5) (Fin 4) ℝ}
    (hθ : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθDot : θDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hψDot : ψDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hR : ∀ (a : Fin 5) (b : Fin 4),
      (fun ε ↦ (M₂ ε - M₁ ε) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₂ ε) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₁ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa only [← negatedMatEntropyProd_sub] using
    negatedMatEntropyProd_isBigO hθ hθ_inv hθDot hgradθ huDot hdu hψDot hgradψ hR

/-- Full Proposition 1 for a general `C²` equation of state `p(θ, ψ)`: combining gradient
reexpressions (`O(ε²)` matrix error), velocity shifts (`O(ε)`), and EOS-compatible thermodynamic
shifts (`O(ε)`) changes entropy production by `O(ε²)`. -/
theorem prop1_entropyProd_change_isBigO {p : ℝ × ℝ → ℝ}
    {θ ψ θDot ρDot nDot ψDot h Δθ Δψ Δρ Δp Δn : ℝ → ℝ}
    {gradθ uDot Δu : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    {M₁ M₂ : ℝ → Matrix (Fin 5) (Fin 4) ℝ}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε, ψ ε))
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθDot : θDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hψDot : ψDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hρDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ρDot ε = eosJacobian p (θ ε) (ψ ε) 0 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 0 1 * ψDot ε)
    (hnDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nDot ε = eosJacobian p (θ ε) (ψ ε) 1 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 1 1 * ψDot ε)
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε) (ψ ε) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hrg : ∀ i : Fin 3,
      (fun ε ↦ (gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε))
    (hbalE : (fun ε ↦ ρDot ε +
        (eosRho p (θ ε) (ψ ε) + p (θ ε, ψ ε)) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hbalN : (fun ε ↦ nDot ε + eosN p (θ ε) (ψ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔu : ∀ i : Fin 3, (fun ε ↦ Δu ε i) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔθ : Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔψ : Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hR : ∀ (a : Fin 5) (b : Fin 4),
      (fun ε ↦ (M₂ ε - (M₁ ε + velocityShiftMat (h ε) (Δu ε) +
        thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₂ ε) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₁ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hQ_R := negatedMatEntropyProd_isBigO hθ hθ_inv hθDot hgradθ huDot hdu hψDot hgradψ hR
  have hQ_v := negatedMatEntropyProd_velocityShiftMat_isBigO θDot du ψDot hθ_ne hrg hΔu
  have hQ_t := negatedMatEntropyProd_thermoShiftMat_generalEOS_isBigO gradθ uDot gradψ hp
    hθ_ne hθ_inv hρDot hnDot hcompat hbalE hbalN hΔθ hΔψ
  refine ((hQ_R.add hQ_v).add hQ_t).congr_left fun ε ↦ ?_
  simp only [← negatedMatEntropyProd_sub, ← negatedMatEntropyProd_add]
  congr 1
  abel

/-- Polytropic Proposition 1: combining gradient reexpressions (`O(ε²)` matrix error), velocity
shifts (`O(ε)`), and polytropic-compatible thermodynamic shifts (`O(ε)`) changes entropy
production by `O(ε²)`. -/
theorem prop1_poly_entropyProd_change_isBigO {m γ : ℝ} (hγ : γ ≠ 1)
    {θ θDot ψDot h Δρ Δp Δn : ℝ → ℝ} {gradθ uDot Δu : ℝ → Fin 3 → ℝ}
    {du : ℝ → Fin 3 → Fin 3 → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    {M₁ M₂ : ℝ → Matrix (Fin 5) (Fin 4) ℝ}
    (hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0)
    (hθ : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hrg : ∀ i : Fin 3,
      (fun ε ↦ (gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε))
    (hΔu : ∀ i : Fin 3, (fun ε ↦ Δu ε i) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔρ : Δρ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔn : Δn =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hR : ∀ (a : Fin 5) (b : Fin 4),
      (fun ε ↦ (M₂ ε - (M₁ ε + velocityShiftMat (h ε) (Δu ε) +
        thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₂ ε) -
      negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
        (ψDot ε) (gradψ ε) (M₁ ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hθDot := thetaDot_isBigO_one hθ hdu hrθ
  have hψDot := psiDot_isBigO_one hθ_inv hdu hrψ
  have hQ_R := negatedMatEntropyProd_isBigO hθ hθ_inv hθDot hgradθ huDot hdu hψDot hgradψ hR
  have hQ_v := negatedMatEntropyProd_velocityShiftMat_isBigO θDot du ψDot hθ_ne hrg hΔu
  have hQ_t := negatedMatEntropyProd_thermoShiftMat_poly_isBigO hγ gradθ uDot gradψ hθ_ne
    hθ_inv hcompat hrθ hrψ hΔρ hΔn
  refine ((hQ_R.add hQ_v).add hQ_t).congr_left fun ε ↦ ?_
  simp only [← negatedMatEntropyProd_sub, ← negatedMatEntropyProd_add]
  congr 1
  abel

/-- Theorem 1 (entropy production, polytropic proposed model): under non-negative `O(ε)`
dissipation parameters, positive temperature, `O(1)` field gradients, and `O(ε)` Eulerian
gradient reexpression residuals, the proposed model's entropy production agrees with Eckart's to
`O(ε²)` and is non-negative up to an `O(ε²)` remainder. -/
theorem proposed_poly_entropyProd_nonneg_leadingOrder {m γ : ℝ} (hγ : γ ≠ 1)
    {η ζ χ μ θ h θDot ψDot : ℝ → ℝ} {gradθ uDot : ℝ → Fin 3 → ℝ}
    {du : ℝ → Fin 3 → Fin 3 → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    (hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hdiss : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNonneg (η ε) (ζ ε) (χ ε) (μ ε))
    (hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε)
    (hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hh_inv : (fun ε ↦ (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hden_inv : (fun ε ↦ (polyDenom γ m (h ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hh_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε ≠ 0)
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrg : ∀ j : Fin 3, (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 + gradψ ε j / h ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    let σ := fun ε ↦ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let proposedMat := fun ε ↦ restFrameDissipationMat (η ε)
      (tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)) (σ ε) (χ ε) (μ ε)
      (tildeSigma (σ ε) (χ ε) (θ ε) (h ε)) (θDot ε) (gradθ ε) (uDot ε) (du ε) (ψDot ε) (gradψ ε)
    let Q_proposed := fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (proposedMat ε)
    let Q_eckart := fun ε ↦ eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    ((fun ε ↦ Q_proposed ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_proposed ε + C * ε ^ 2) := by
  intro σ proposedMat Q_proposed Q_eckart
  have hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0 := hθ_pos.mono fun _ hθε ↦ hθε.ne'
  rcases proposed_firstOrderEquiv_eckart_and_landau hγ hη hζ hχ hμ hθ_bdd hθ_inv hh_inv hden_inv
    hθ_ne hh_ne hrθ hrψ hrg with ⟨hσ, hcompat, hEP, _, _⟩
  have hψDot := psiDot_isBigO_one hθ_inv hdu hrψ
  have hΔu : ∀ i : Fin 3,
      (fun ε ↦ eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε) i) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε) := fun i ↦ by
    have hc := (((hχ.mul hθ_bdd).congr_right fun ε ↦ mul_one ε).add hσ).neg_left
    exact (hc.mul (huDot i)).congr'
      (Eventually.of_forall fun ε ↦ by simp only [eckartToProposedVelShift_apply]; ring)
      (Eventually.of_forall fun ε ↦ mul_one ε)
  have hdivu : (fun ε ↦ ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_sum_fin3 fun k ↦ hdu k k
  have hΔρ : (fun ε ↦ eckartToProposedDeltaRho γ (σ ε) (χ ε) (θ ε) (du ε)) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε) := by
    have hc := (((hχ.mul hθ_bdd).const_mul_left (γ - 1)).congr_right
      fun ε ↦ by rw [mul_one]).add hσ
    exact (hc.mul hdivu).congr'
      (Eventually.of_forall fun ε ↦ by simp only [eckartToProposedDeltaRho_apply]; ring)
      (Eventually.of_forall fun ε ↦ mul_one ε)
  have hΔn : (fun ε ↦ eckartToProposedDeltaN (σ ε) (χ ε) (θ ε) (h ε) (μ ε) (du ε) (ψDot ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    have hnum := hσ.add ((hχ.mul hθ_bdd).congr_right fun ε ↦ mul_one ε)
    have ht1 : (fun ε ↦ (σ ε + χ ε * θ ε) / h ε * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε) :=
      ((hnum.mul hh_inv).mul hdivu).congr'
        (Eventually.of_forall fun ε ↦ by dsimp only; rw [div_eq_mul_inv])
        (Eventually.of_forall fun ε ↦ by simp only [mul_one])
    have ht2 : (fun ε ↦ μ ε * ψDot ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
      (hμ.mul hψDot).congr_right fun ε ↦ mul_one ε
    exact (ht1.sub ht2).congr'
      (Eventually.of_forall fun ε ↦ by simp only [eckartToProposedDeltaN_apply])
      EventuallyEq.rfl
  have hdiff_mat := prop1_poly_entropyProd_change_isBigO hγ hθ_ne hθ_bdd hθ_inv hgradθ huDot
    hdu hgradψ hcompat hrθ hrψ hrg hΔu hΔρ hΔn hEP
  have hdiff : (fun ε ↦ Q_proposed ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    refine hdiff_mat.congr' ?_ EventuallyEq.rfl
    filter_upwards [hθ_ne] with ε hθε
    dsimp only [Q_proposed, Q_eckart]
    rw [negatedMatEntropyProd_eckartDiffMat hθε]
  have hQ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_eckart ε := by
    filter_upwards [hdiss, hθ_pos] with ε hdε hθε
    exact eckartEntropyProd_nonneg hdε hθε (gradθ ε) (uDot ε) (du ε) (gradψ ε)
  exact ⟨hdiff, nonneg_add_sq_of_sub_isBigO hdiff hQ_nonneg⟩

/-- Theorem 1 (entropy production, general `C²` EOS): any dissipation matrix `M ε` first-order
equivalent to the Eckart model with diffusion under a general `C²` equation of state `p(θ, ψ)`
has entropy production differing from Eckart's by `O(ε²)` and non-negative up to `O(ε²)`. -/
theorem proposed_entropyProd_nonneg_leadingOrder {p : ℝ × ℝ → ℝ}
    {η ζ χ μ θ ψ θDot ρDot nDot ψDot h Δθ Δψ Δρ Δp Δn : ℝ → ℝ}
    {gradθ uDot Δu : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ} {gradψ : ℝ → Fin 3 → ℝ}
    {M : ℝ → Matrix (Fin 5) (Fin 4) ℝ}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ ε, ψ ε))
    (hdiss : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNonneg (η ε) (ζ ε) (χ ε) (μ ε))
    (hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε)
    (hθ : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθDot : θDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hψDot : ψDot =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hρDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ρDot ε = eosJacobian p (θ ε) (ψ ε) 0 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 0 1 * ψDot ε)
    (hnDot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      nDot ε = eosJacobian p (θ ε) (ψ ε) 1 0 * θDot ε +
        eosJacobian p (θ ε) (ψ ε) 1 1 * ψDot ε)
    (hcompat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGeneralEOSThermoShiftCompat p (θ ε) (ψ ε) (Δθ ε) (Δψ ε) (Δρ ε) (Δp ε) (Δn ε))
    (hrg : ∀ i : Fin 3,
      (fun ε ↦ (gradθ ε i + θ ε * uDot ε i) / θ ε ^ 2 + gradψ ε i / h ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε))
    (hbalE : (fun ε ↦ ρDot ε +
        (eosRho p (θ ε) (ψ ε) + p (θ ε, ψ ε)) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hbalN : (fun ε ↦ nDot ε + eosN p (θ ε) (ψ ε) * ∑ k : Fin 3, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε))
    (hΔu : ∀ i : Fin 3, (fun ε ↦ Δu ε i) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔθ : Δθ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hΔψ : Δψ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hR : ∀ (a : Fin 5) (b : Fin 4),
      (fun ε ↦ (M ε - (eckartDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε) (gradθ ε) (uDot ε) (du ε)
          (gradψ ε) + velocityShiftMat (h ε) (Δu ε) +
        thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    let Q_M := fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (M ε)
    let Q_eckart := fun ε ↦ eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    ((fun ε ↦ Q_M ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_M ε + C * ε ^ 2) := by
  intro Q_M Q_eckart
  have hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0 := hθ_pos.mono fun _ hθε ↦ hθε.ne'
  have hdiff_mat := prop1_entropyProd_change_isBigO hp hθ_ne hθ hθ_inv hθDot hgradθ huDot hdu
    hψDot hgradψ hρDot hnDot hcompat hrg hbalE hbalN hΔu hΔθ hΔψ hR
  have hdiff : (fun ε ↦ Q_M ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    refine hdiff_mat.congr' ?_ EventuallyEq.rfl
    filter_upwards [hθ_ne] with ε hθε
    dsimp only [Q_M, Q_eckart]
    rw [negatedMatEntropyProd_eckartDiffMat hθε]
  have hQ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_eckart ε := by
    filter_upwards [hdiss, hθ_pos] with ε hdε hθε
    exact eckartEntropyProd_nonneg hdε hθε (gradθ ε) (uDot ε) (du ε) (gradψ ε)
  exact ⟨hdiff, nonneg_add_sq_of_sub_isBigO hdiff hQ_nonneg⟩

end Proposition1AndSecondLaw

attribute [nolint defsWithUnderscore] negatedMatEntropyProd eckartEntropyProd eosPartialTheta
  eosPartialPsi eosSecondPartial eosRho eosN eosJacobian IsGeneralEOSThermoShiftCompat

end Papers.arxiv_2301_05424

end
