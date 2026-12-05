module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, Azin Shahiri, "The tilted
   CHSH games: an operator algebraic classification", arXiv:2302.08475 (v1),
   https://arxiv.org/abs/2302.08475. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08475.MaximisingQuotient
public import Papers.arxiv_2302_08475.TiltedCHSHValue
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Unique Optimal Quantum State and Correlation Table for Tilted CHSH Games

Formalizes Theorem `THEOREM:TILTED:QUANTUM-STATE` (`Quantum-state.tex`, lines 182–290, 296–308,
314–450) and Introductory Theorem C (`Introduction.tex`, lines 192–241) of Alexander Frei and
Azin Shahiri, *The tilted CHSH games: an operator algebraic classification*, `arXiv:2302.08475v1`,
verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2302.08475».evalPointStarAlgHom`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_maximisingSet_eq_singleton`, and
  `Papers.«arxiv-2302.08475».tiltedCHSH_continuous_state_factors_through_optimalFiber`:
  singleton maximising locus `{(0, s_B*(α, β))}` and unique factorization of optimal continuous
  states through point evaluation at the optimal fiber.
- `Papers.«arxiv-2302.08475».wPlus`, `Papers.«arxiv-2302.08475».wMinus`,
  `Papers.«arxiv-2302.08475».wPlusNorm`, `Papers.«arxiv-2302.08475».wMinusNorm`,
  `Papers.«arxiv-2302.08475».schmidtA`, `Papers.«arxiv-2302.08475».schmidtD`,
  `Papers.«arxiv-2302.08475».optimalVector`, and `Papers.«arxiv-2302.08475».optimalVectorState`:
  Bob's transformed generators, norms, Schmidt coefficients, and optimal Schmidt vector state.
- `Papers.«arxiv-2302.08475».tiltedCHSH_unique_optimal_state`: uniqueness of
  `optimalVectorState α β` among all states on `M_2(ℂ) ⊗ M_2(ℂ)` attaining `2√(1+α²)√(1+β²)`.
- `Papers.«arxiv-2302.08475».tiltedCHSH_moment_table`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_higher_moment_v_uvu`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_maximally_entangled_iff`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_schmidt_rank_two_iff`, and
  `Papers.«arxiv-2302.08475».counterexample_table_entry_uv_4uv`: the 4 × 4 moment table (with
  `-4 a d |w_+| |w_-|` in cell `(4, 4)` and counterexample at `α = 1, β = 0`), higher moment
  `v ⊗ uvu`, maximal-entanglement equivalence, and Schmidt-rank-two characterization.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_08475

open Complex Matrix
open scoped ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator ZeroAtInfty

/-- Spectral partial order on `4 × 4` complex matrices. -/
local instance instPartialOrderMatrix4 :
    PartialOrder (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := CStarAlgebra.spectralOrder _
local instance instStarOrderedRingMatrix4 :
    StarOrderedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := CStarAlgebra.spectralOrderedRing _
/-- Spectral partial order on `C([-1, 1]², M₄(ℂ))`. -/
local instance instPartialOrderContinuousMatrix4 :
    PartialOrder (C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := CStarAlgebra.spectralOrder _
local instance instStarOrderedRingContinuousMatrix4 :
    StarOrderedRing (C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := CStarAlgebra.spectralOrderedRing _
/-- Spectral partial order on `C₀([-1, 1]², M₄(ℂ))`. -/
local instance instPartialOrderZeroAtInftyMatrix4 :
    PartialOrder (C₀(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := CStarAlgebra.spectralOrder _
local instance instStarOrderedRingZeroAtInftyMatrix4 :
    StarOrderedRing (C₀(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := CStarAlgebra.spectralOrderedRing _

private lemma optimalSBob_def (α β : ℝ) :
    optimalSBob α β = (α ^ 2 - 1) / (α ^ 2 + 1) * (β ^ 2 + 1) + β ^ 2 := rfl
private lemma pauliU_def (s : Set.Icc (-1 : ℝ) 1) : pauliU s = TauCeti.pauli ![0, 0, 1] := rfl
private lemma pauliV_def (s : Set.Icc (-1 : ℝ) 1) :
    pauliV s = TauCeti.pauli ![Real.sqrt (1 - (s : ℝ) ^ 2), 0, (s : ℝ)] := rfl

/-! ### Section 1: Point Evaluation and Singleton Maximising Set -/

/-- Point evaluation unital `⋆`-homomorphism `C(X, A) →⋆ₐ[ℂ] A` at `x₀ : X`. -/
def fiberEvalStarAlgHom {X A : Type*} [TopologicalSpace X] [CStarAlgebra A] (x₀ : X) :
    C(X, A) →⋆ₐ[ℂ] A where
  toFun f := f x₀; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl

@[simp] theorem fiberEvalStarAlgHom_apply {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    (x₀ : X) (f : C(X, A)) : fiberEvalStarAlgHom x₀ f = f x₀ := rfl

private def constPointStarAlgHom {X A : Type*} [TopologicalSpace X] [CStarAlgebra A] :
    A →⋆ₐ[ℂ] C(X, A) where
  toFun a := ContinuousMap.const X a; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl

private def liftZeroAtInftyStarAlgEquiv {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra A] : C(X, A) ≃⋆ₐ[ℂ] C₀(X, A) where
  toEquiv := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

private lemma norm_liftZeroAtInfty_eq {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra A] (f : C(X, A)) :
    ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f‖ = ‖f‖ :=
  le_antisymm
    (by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
        exact fun x ↦ ContinuousMap.norm_coe_le_norm f x)
    (by rw [ContinuousMap.norm_le f (norm_nonneg _)]
        exact fun x ↦ BoundedContinuousFunction.norm_coe_le_norm
          (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f).toBCF x)

private lemma abs_mul_le_one_of_quantum_region {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hLa : α ^ 2 * β ^ 2 < 1) : |α * β| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ]

/-- Operator norm of `tiltedCHSHContinuous α β` in the strict quantum region
(`Quantum-state.tex`, line 240): `‖CHSH(α, β)‖ = 2√(1 + α²)√(1 + β²)`. -/
theorem norm_tiltedCHSHContinuous_quantum (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1) :
    ‖tiltedCHSHContinuous α β‖ = 2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) := by
  have hab := abs_mul_le_one_of_quantum_region hα hβ hLa
  have hsq : ‖tiltedCHSHContinuous α β‖ ^ 2 =
      (2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)) ^ 2 := by
    rw [tiltedCHSH_global_sup_norm_sq α β hα hβ, ite_eq_left_iff.mpr (fun h' ↦ absurd hab h'),
      max_eq_left (le_of_lt ((localValue_one_lt_quantumValue_iff α β).mpr hL1))]
    calc 4 * (1 + α ^ 2) * (1 + β ^ 2)
        = 4 * (Real.sqrt (1 + α ^ 2) ^ 2) * (Real.sqrt (1 + β ^ 2) ^ 2) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = (2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Singleton maximising locus in the strict quantum region (`Quantum-state.tex`, line 204):
`maximisingSet (liftZeroAtInfty (tiltedCHSHContinuous α β)) = {(0, ⟨optimalSBob α β, _⟩)}`. -/
theorem tiltedCHSH_maximisingSet_eq_singleton (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1) :
    maximisingSet
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)) =
      {(⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr
        (by rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ])⟩)} := by
  have hab := abs_mul_le_one_of_quantum_region hα hβ hLa
  let p₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
    (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)
  ext p; rw [mem_maximisingSet_iff, Set.mem_singleton_iff]
  change ‖tiltedCHSHFiber α β p.1 p.2‖ =
    ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (tiltedCHSHContinuous α β)‖ ↔ p = p₀
  rw [norm_liftZeroAtInfty_eq]
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨hsA, hsB⟩ := tiltedCHSH_unique_optimal_anticommutation α β hα hβ hL1 hLa p.1 p.2 hmax
    exact Prod.ext (Subtype.ext hsA) (Subtype.ext hsB)
  · rintro rfl
    have hsq : ‖tiltedCHSHFiber α β p₀.1 p₀.2‖ ^ 2 = ‖tiltedCHSHContinuous α β‖ ^ 2 := by
      rw [tiltedCHSH_quantumValue α β hab, tiltedCHSH_global_sup_norm_sq α β hα hβ,
        ite_eq_left_iff.mpr (fun h' ↦ absurd hab h'),
        max_eq_left (le_of_lt ((localValue_one_lt_quantumValue_iff α β).mpr hL1))]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unique factorization of a maximising continuous state through the optimal fiber
(`Quantum-state.tex`, lines 187–197). -/
theorem tiltedCHSH_continuous_state_factors_through_optimalFiber (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)}
    (hφ : φ ∈ TauCeti.stateSpace C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hmax : ‖φ (tiltedCHSHContinuous α β)‖ = ‖tiltedCHSHContinuous α β‖) :
    ∃! ψ ∈ TauCeti.stateSpace (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      TauCeti.pullbackFunctional
        C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (fiberEvalStarAlgHom (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr
          (by rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ])⟩)) ψ =
        φ := by
  have hab := abs_mul_le_one_of_quantum_region hα hβ hLa
  let p₀ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 :=
    (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)
  let e := liftZeroAtInftyStarAlgEquiv (X := Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)
    (A := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  let φ₀ := TauCeti.pullbackFunctional _ e.symm φ
  have hφ₀ := TauCeti.mapsTo_pullbackFunctional_stateSpace_of_surjective e.symm e.symm.surjective hφ
  have hmax₀ : ‖φ₀ (e (tiltedCHSHContinuous α β))‖ = ‖e (tiltedCHSHContinuous α β)‖ := by
    have heval : φ₀ (e (tiltedCHSHContinuous α β)) = φ (tiltedCHSHContinuous α β) := by
      rw [TauCeti.pullbackFunctional_apply, e.symm_apply_apply]
    rw [heval, hmax]; exact (norm_liftZeroAtInfty_eq (tiltedCHSHContinuous α β)).symm
  let ψ := TauCeti.pullbackFunctional
    (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) constPointStarAlgHom φ
  have hset := tiltedCHSH_maximisingSet_eq_singleton α β hα hβ hL1 hLa
  have hpull : TauCeti.pullbackFunctional
      C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (fiberEvalStarAlgHom p₀) ψ = φ := by
    refine DFunLike.ext _ _ fun f ↦ ?_
    rw [TauCeti.pullbackFunctional_apply, fiberEvalStarAlgHom_apply,
      TauCeti.pullbackFunctional_apply]
    have hdiff_mem : e (f - constPointStarAlgHom (f p₀)) ∈
        vanishingIdeal (maximisingSet (e (tiltedCHSHContinuous α β))) := by
      change e (f - constPointStarAlgHom (f p₀)) ∈ vanishingIdeal
        (maximisingSet (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
          (tiltedCHSHContinuous α β)))
      rw [hset, mem_vanishingIdeal]; intro p hp; rw [Set.mem_singleton_iff.mp hp]; exact sub_self _
    have hvan := state_vanishes_on_nonMaximising_of_norm_eq hφ₀ (e (tiltedCHSHContinuous α β))
      hmax₀ hdiff_mem
    rw [TauCeti.pullbackFunctional_apply, e.symm_apply_apply, map_sub, sub_eq_zero] at hvan
    exact hvan.symm
  refine ⟨ψ, ⟨TauCeti.mapsTo_pullbackFunctional_stateSpace constPointStarAlgHom hφ, hpull⟩,
    fun ψ' ⟨_, hpull'⟩ ↦ DFunLike.ext _ _ fun M ↦ ?_⟩
  have h1 := DFunLike.congr_fun hpull' (constPointStarAlgHom M)
  have h2 := DFunLike.congr_fun hpull (constPointStarAlgHom M)
  simp only [TauCeti.pullbackFunctional_apply, fiberEvalStarAlgHom_apply,
    constPointStarAlgHom] at h1 h2
  exact h1.trans h2.symm

/-! ### Section 2: Bob's Transformed Generators, Norms, and Schmidt Coefficients -/

/-- Transformed Bob generator $w_+(s_B) = U(s_B) + V(s_B)$ (`Quantum-state.tex`, line 259). -/
def wPlus (sB : Set.Icc (-1 : ℝ) 1) : Matrix (Fin 2) (Fin 2) ℂ := pauliU sB + pauliV sB

/-- Transformed Bob generator $w_-(s_B) = U(s_B) - V(s_B)$ (`Quantum-state.tex`, line 259). -/
def wMinus (sB : Set.Icc (-1 : ℝ) 1) : Matrix (Fin 2) (Fin 2) ℂ := pauliU sB - pauliV sB

/-- Norm $|w_+(\alpha, \beta)| = 2\alpha\sqrt{(1+\beta^2)/(1+\alpha^2)}$ (`Quantum-state.tex`). -/
def wPlusNorm (α β : ℝ) : ℝ := 2 * α * Real.sqrt ((1 + β ^ 2) / (1 + α ^ 2))

/-- Norm $|w_-(\alpha, \beta)| = 2\sqrt{(1-\alpha^2\beta^2)/(1+\alpha^2)}$ (`Quantum-state.tex`). -/
def wMinusNorm (α β : ℝ) : ℝ := 2 * Real.sqrt ((1 - α ^ 2 * β ^ 2) / (1 + α ^ 2))

lemma wPlusNorm_eq (α β : ℝ) :
    wPlusNorm α β = 2 * α * Real.sqrt ((1 + β ^ 2) / (1 + α ^ 2)) := rfl

lemma wMinusNorm_eq (α β : ℝ) :
    wMinusNorm α β = 2 * Real.sqrt ((1 - α ^ 2 * β ^ 2) / (1 + α ^ 2)) := rfl

lemma wPlusNorm_pos {α β : ℝ} (hα : 0 < α) : 0 < wPlusNorm α β := by
  dsimp [wPlusNorm]; positivity

/-- First Schmidt coefficient $a(\alpha, \beta)$ (`Quantum-state.tex`, line 271). -/
def schmidtA (α β : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) / (2 * Real.sqrt (1 + β ^ 2)))

/-- Second Schmidt coefficient $d(\alpha, \beta)$ (`Quantum-state.tex`, line 273). -/
def schmidtD (α β : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) / (2 * Real.sqrt (1 + β ^ 2)))

private lemma schmidt_numerators_nonneg {α β : ℝ} (hab : |α * β| ≤ 1) :
    0 ≤ Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2) ∧
      0 ≤ Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2) := by
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  have hsq_le : (β * Real.sqrt (1 + α ^ 2)) ^ 2 ≤ (Real.sqrt (1 + β ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
  have h1 := abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _)
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma schmidtA_sq (α β : ℝ) (hab : |α * β| ≤ 1) : schmidtA α β ^ 2 =
    (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) / (2 * Real.sqrt (1 + β ^ 2)) :=
  Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).1 (by positivity))

lemma schmidtD_sq (α β : ℝ) (hab : |α * β| ≤ 1) : schmidtD α β ^ 2 =
    (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) / (2 * Real.sqrt (1 + β ^ 2)) :=
  Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).2 (by positivity))

lemma schmidtA_sq_add_schmidtD_sq (α β : ℝ) (hab : |α * β| ≤ 1) :
    schmidtA α β ^ 2 + schmidtD α β ^ 2 = 1 := by
  rw [schmidtA_sq α β hab, schmidtD_sq α β hab]
  have hden : 2 * Real.sqrt (1 + β ^ 2) ≠ 0 := by positivity
  field_simp [hden]; ring

lemma schmidtA_sq_sub_schmidtD_sq (α β : ℝ) (hab : |α * β| ≤ 1) :
    schmidtA α β ^ 2 - schmidtD α β ^ 2 = β * Real.sqrt (1 + α ^ 2) / Real.sqrt (1 + β ^ 2) := by
  rw [schmidtA_sq α β hab, schmidtD_sq α β hab]
  have hden : Real.sqrt (1 + β ^ 2) ≠ 0 := by positivity
  field_simp [hden]; ring

lemma two_mul_schmidtA_mul_schmidtD (α β : ℝ) (hab : |α * β| ≤ 1) :
    2 * schmidtA α β * schmidtD α β = Real.sqrt ((1 - α ^ 2 * β ^ 2) / (1 + β ^ 2)) := by
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  have hden : Real.sqrt (1 + β ^ 2) ≠ 0 := by positivity
  have hsq : (2 * schmidtA α β * schmidtD α β) ^ 2 = (1 - α ^ 2 * β ^ 2) / (1 + β ^ 2) := by
    calc (2 * schmidtA α β * schmidtD α β) ^ 2
        = (Real.sqrt (1 + β ^ 2) ^ 2 - β ^ 2 * Real.sqrt (1 + α ^ 2) ^ 2) /
            Real.sqrt (1 + β ^ 2) ^ 2 := by
            rw [mul_pow, mul_pow, schmidtA_sq α β hab, schmidtD_sq α β hab]
            field_simp [hden]; ring
      _ = (1 - α ^ 2 * β ^ 2) / (1 + β ^ 2) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  rw [← hsq, Real.sqrt_sq (by dsimp [schmidtA, schmidtD]; positivity)]

/-- Maximal entanglement equivalence in the quantum region (`Quantum-state.tex`, line 278):
`a = 1 / √2 ∧ d = 1 / √2 ↔ α ≠ 0 ∧ β = 0`. -/
theorem tiltedCHSH_maximally_entangled_iff (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1) :
    schmidtA α β = 1 / Real.sqrt 2 ∧ schmidtD α β = 1 / Real.sqrt 2 ↔ α ≠ 0 ∧ β = 0 := by
  have hab := abs_mul_le_one_of_quantum_region hα hβ hLa
  refine ⟨fun ⟨ha, hd⟩ ↦ ?_, fun ⟨_, hβ0⟩ ↦ ?_⟩
  · have hdiff : schmidtA α β ^ 2 - schmidtD α β ^ 2 = 0 := by rw [ha, hd]; ring
    rw [schmidtA_sq_sub_schmidtD_sq α β hab] at hdiff
    have hβ0 : β = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right (by positivity))).resolve_right
        (by positivity)
    refine ⟨fun hα0 ↦ ?_, hβ0⟩; rw [hα0, hβ0] at hL1; norm_num at hL1
  · subst hβ0; dsimp [schmidtA, schmidtD]
    exact ⟨by norm_num [Real.sqrt_div], by norm_num [Real.sqrt_div]⟩

/-- Schmidt-rank-two equivalence (`Quantum-state.tex`, line 285): `a ≠ 0 ∧ d ≠ 0 ↔ |α * β| < 1`. -/
theorem tiltedCHSH_schmidt_rank_two_iff (α β : ℝ) :
    schmidtA α β ≠ 0 ∧ schmidtD α β ≠ 0 ↔ |α * β| < 1 := by
  have hden : 0 < 2 * Real.sqrt (1 + β ^ 2) := by positivity
  refine ⟨fun ⟨ha, hd⟩ ↦ ?_, fun hab ↦ ?_⟩
  · have hn1 : 0 < Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2) := by
      by_contra hle; push Not at hle
      exact ha (Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)))
    have hn2 : 0 < Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2) := by
      by_contra hle; push Not at hle
      exact hd (Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)))
    have hprod : 0 < Real.sqrt (1 + β ^ 2) ^ 2 - (β * Real.sqrt (1 + α ^ 2)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hprod
    exact (sq_lt_one_iff_abs_lt_one _).mp (by linarith)
  · have hsq : (α * β) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hab
    have hsq_lt : (β * Real.sqrt (1 + α ^ 2)) ^ 2 < (Real.sqrt (1 + β ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
    have h1 := abs_lt_of_sq_lt_sq' hsq_lt (Real.sqrt_nonneg _)
    refine ⟨fun ha ↦ ?_, fun hd ↦ ?_⟩
    · have h0 := Real.sqrt_eq_zero'.mp ha
      have hpos : 0 < (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) /
          (2 * Real.sqrt (1 + β ^ 2)) := div_pos (by linarith [h1.1]) hden; linarith
    · have h0 := Real.sqrt_eq_zero'.mp hd
      have hpos : 0 < (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) /
          (2 * Real.sqrt (1 + β ^ 2)) := div_pos (by linarith [h1.2]) hden; linarith

/-! ### Section 3: Optimal Schmidt Vector, Eigenbasis, and Vector State -/

/-- Horizontal Bloch coordinate `√((1 + s_B*(α, β))/2)` of Bob's optimal observables. -/
def bobX (α β : ℝ) : ℝ := Real.sqrt (max 0 ((1 + optimalSBob α β) / 2))
/-- Vertical Bloch coordinate `√((1 - s_B*(α, β))/2)` of Bob's optimal observables. -/
def bobY (α β : ℝ) : ℝ := Real.sqrt (max 0 ((1 - optimalSBob α β) / 2))
/-- Half-angle cosine `√((1 + bobX α β)/2)` aligning Bob's eigenbasis with the Pauli `Z` basis. -/
def bobCos (α β : ℝ) : ℝ := Real.sqrt ((1 + bobX α β) / 2)
/-- Half-angle sine `√((1 - bobX α β)/2)` aligning Bob's eigenbasis with the Pauli `Z` basis. -/
def bobSin (α β : ℝ) : ℝ := Real.sqrt ((1 - bobX α β) / 2)

lemma bobX_nonneg (α β : ℝ) : 0 ≤ bobX α β := Real.sqrt_nonneg _

lemma bobX_eq_half_wPlusNorm {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    bobX α β = wPlusNorm α β / 2 := by
  have hs := (valid_sBob_range_iff α β).mpr hab; have hpos : 0 < α ^ 2 + 1 := by positivity
  have hsq : (1 + optimalSBob α β) / 2 = (wPlusNorm α β / 2) ^ 2 := by
    rw [optimalSBob_def]; dsimp [wPlusNorm]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hpos]; ring
  dsimp [bobX]
  rw [max_eq_right (by linarith [hs.1]), hsq, Real.sqrt_sq (by dsimp [wPlusNorm]; positivity)]

private lemma bobY_eq_half_wMinusNorm {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobY α β = wMinusNorm α β / 2 := by
  have hs := (valid_sBob_range_iff α β).mpr hab
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hsq : (1 - optimalSBob α β) / 2 = (wMinusNorm α β / 2) ^ 2 := by
    rw [optimalSBob_def]; dsimp [wMinusNorm]
    rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
    field_simp [ne_of_gt hpos]; ring
  dsimp [bobY]
  rw [max_eq_right (by linarith [hs.2]), hsq, Real.sqrt_sq (by dsimp [wMinusNorm]; positivity)]

lemma bobX_sq_eq {α β : ℝ} (hab : |α * β| ≤ 1) :
    2 * bobX α β ^ 2 = 1 + optimalSBob α β := by
  have hs := (valid_sBob_range_iff α β).mpr hab
  dsimp [bobX]; rw [max_eq_right (by linarith [hs.1]), Real.sq_sqrt (by linarith [hs.1])]; ring

lemma bobY_sq_eq {α β : ℝ} (hab : |α * β| ≤ 1) :
    2 * bobY α β ^ 2 = 1 - optimalSBob α β := by
  have hs := (valid_sBob_range_iff α β).mpr hab
  dsimp [bobY]; rw [max_eq_right (by linarith [hs.2]), Real.sq_sqrt (by linarith [hs.2])]; ring

lemma two_bobX_bobY {α β : ℝ} (hab : |α * β| ≤ 1) :
    2 * bobX α β * bobY α β = Real.sqrt (1 - optimalSBob α β ^ 2) := by
  have hsq : (2 * bobX α β * bobY α β) ^ 2 = 1 - optimalSBob α β ^ 2 := by
    calc (2 * bobX α β * bobY α β) ^ 2 = (2 * bobX α β ^ 2) * (2 * bobY α β ^ 2) := by ring
      _ = 1 - optimalSBob α β ^ 2 := by rw [bobX_sq_eq hab, bobY_sq_eq hab]; ring
  rw [← hsq, Real.sqrt_sq (by dsimp [bobX, bobY]; positivity)]

lemma bobX_sq_add_bobY_sq {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobX α β ^ 2 + bobY α β ^ 2 = 1 := by linarith [bobX_sq_eq hab, bobY_sq_eq hab]

lemma bobCos_sq_add_sin_sq {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobCos α β ^ 2 + bobSin α β ^ 2 = 1 := by
  have hx0 : 0 ≤ bobX α β := Real.sqrt_nonneg _
  have hx1 : bobX α β ≤ 1 := by nlinarith [bobX_sq_add_bobY_sq hab, sq_nonneg (bobY α β)]
  dsimp [bobCos, bobSin]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring

lemma bobCos_sq_sub_sin_sq {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobCos α β ^ 2 - bobSin α β ^ 2 = bobX α β := by
  have hx0 : 0 ≤ bobX α β := Real.sqrt_nonneg _
  have hx1 : bobX α β ≤ 1 := by nlinarith [bobX_sq_add_bobY_sq hab, sq_nonneg (bobY α β)]
  dsimp [bobCos, bobSin]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring

lemma two_bobCos_bobSin {α β : ℝ} (hab : |α * β| ≤ 1) :
    2 * bobCos α β * bobSin α β = bobY α β := by
  have hx0 : 0 ≤ bobX α β := Real.sqrt_nonneg _
  have hx1 : bobX α β ≤ 1 := by nlinarith [bobX_sq_add_bobY_sq hab, sq_nonneg (bobY α β)]
  have hsq : (2 * bobCos α β * bobSin α β) ^ 2 = bobY α β ^ 2 := by
    calc (2 * bobCos α β * bobSin α β) ^ 2 = 4 * bobCos α β ^ 2 * bobSin α β ^ 2 := by ring
      _ = 4 * ((1 + bobX α β) / 2) * ((1 - bobX α β) / 2) := by
            dsimp [bobCos, bobSin]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ = bobY α β ^ 2 := by linarith [bobX_sq_add_bobY_sq hab]
  exact (sq_eq_sq₀ (by dsimp [bobCos, bobSin]; positivity) (Real.sqrt_nonneg _)).mp hsq

/-- Bob's orthogonal change-of-basis matrix diagonalizing $w_+ / |w_+|$ (`Quantum-state.tex`). -/
private noncomputable def bobBasis (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(bobCos α β : ℂ), (bobSin α β : ℂ); (bobSin α β : ℂ), -(bobCos α β : ℂ)]

private lemma bobBasis_mul_self {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobBasis α β * bobBasis α β = 1 := by
  have hcs := bobCos_sq_add_sin_sq hab
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [bobBasis, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte] <;> exact_mod_cast (by ring_nf; repeat linarith)

private lemma star_bobBasis (α β : ℝ) : star (bobBasis α β) = bobBasis α β := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bobBasis, Matrix.star_apply]

lemma wPlus_optimal_eq_pauli {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ =
      ((wPlusNorm α β : ℝ) : ℂ) • TauCeti.pauli ![bobY α β, 0, bobX α β] := by
  have hx : 2 * bobX α β = wPlusNorm α β := by linarith [bobX_eq_half_wPlusNorm hα hab]
  have hbX2 := bobX_sq_eq hab; have hbXY := two_bobX_bobY hab
  rw [← hx]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [wPlus, pauliU_def, pauliV_def, TauCeti.pauli_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;>
    apply Complex.ext <;> simp <;> linarith

private lemma bobBasis_conj_wPlus {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    bobBasis α β * wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ * bobBasis α β =
      ((wPlusNorm α β : ℝ) : ℂ) • TauCeti.pauli ![0, 0, 1] := by
  rw [wPlus_optimal_eq_pauli hα hab, mul_smul_comm, smul_mul_assoc]; congr 1
  have h1 := bobCos_sq_sub_sin_sq hab; have h2 := two_bobCos_bobSin hab
  have h3 := bobX_sq_add_bobY_sq hab
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [bobBasis, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp
  · linear_combination bobY α β * h2 + bobX α β * h1 + h3
  · linear_combination bobX α β * h2 - bobY α β * h1
  · linear_combination bobX α β * h2 - bobY α β * h1
  · linear_combination -bobY α β * h2 - bobX α β * h1 - h3

private lemma bobBasis_conj_wMinus {α β : ℝ} (hab : |α * β| ≤ 1) :
    bobBasis α β * wMinus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ * bobBasis α β =
      ((wMinusNorm α β : ℝ) : ℂ) • TauCeti.pauli ![1, 0, 0] := by
  have hy : 2 * bobY α β = wMinusNorm α β := by linarith [bobY_eq_half_wMinusNorm hab]
  have hbY2 := bobY_sq_eq hab; have hbXY := two_bobX_bobY hab
  have hw : wMinus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ =
      ((wMinusNorm α β : ℝ) : ℂ) • TauCeti.pauli ![-bobX α β, 0, bobY α β] := by
    rw [← hy]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [wMinus, pauliU_def, pauliV_def, TauCeti.pauli_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;>
      apply Complex.ext <;> simp <;> linarith
  rw [hw, mul_smul_comm, smul_mul_assoc]; congr 1
  have h1 := bobCos_sq_sub_sin_sq hab; have h2 := two_bobCos_bobSin hab
  have h3 := bobX_sq_add_bobY_sq hab
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [bobBasis, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp
  · linear_combination -bobX α β * h2 + bobY α β * h1
  · linear_combination bobY α β * h2 + bobX α β * h1 + h3
  · linear_combination bobY α β * h2 + bobX α β * h1 + h3
  · linear_combination bobX α β * h2 - bobY α β * h1

private lemma norm_of_bobBasis_conj {α β : ℝ} (hab : |α * β| ≤ 1)
    {M P : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hconj : bobBasis α β * M * bobBasis α β = ((c : ℝ) : ℂ) • P)
    (hP_sa : star P = P) (hP_sq : P * P = 1) : ‖M‖ = c := by
  have hU := bobBasis_mul_self hab
  have hM : M = bobBasis α β * (((c : ℝ) : ℂ) • P) * bobBasis α β := by
    calc M = (bobBasis α β * bobBasis α β) * M * (bobBasis α β * bobBasis α β) := by
          rw [hU, one_mul, mul_one]
      _ = bobBasis α β * (bobBasis α β * M * bobBasis α β) * bobBasis α β := by noncomm_ring
      _ = _ := by rw [hconj]
  have hnorm_U : ‖bobBasis α β‖ = 1 := by
    have hsq : ‖bobBasis α β‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_bobBasis, hU, norm_one]
    nlinarith [norm_nonneg (bobBasis α β)]
  have hnorm_P : ‖P‖ = 1 := by
    have hsq : ‖P‖ ^ 2 = 1 := by rw [sq, ← CStarRing.norm_star_mul_self, hP_sa, hP_sq, norm_one]
    nlinarith [norm_nonneg P]
  have hnorm_cP : ‖((c : ℝ) : ℂ) • P‖ = c := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, hnorm_P, mul_one]
  refine le_antisymm ?_ ?_
  · calc ‖M‖ = ‖bobBasis α β * (((c : ℝ) : ℂ) • P) * bobBasis α β‖ := by rw [hM]
      _ ≤ ‖bobBasis α β‖ * ‖((c : ℝ) : ℂ) • P‖ * ‖bobBasis α β‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = c := by rw [hnorm_U, hnorm_cP]; ring
  · calc c = ‖bobBasis α β * M * bobBasis α β‖ := by rw [← hnorm_cP, hconj]
      _ ≤ ‖bobBasis α β‖ * ‖M‖ * ‖bobBasis α β‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖M‖ := by rw [hnorm_U]; ring

/-- Norm of `wPlus` at `optimalSBob α β` equals `wPlusNorm α β` (`Quantum-state.tex`, line 259). -/
lemma norm_wPlus_optimal (α β : ℝ) (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    ‖wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩‖ = wPlusNorm α β :=
  norm_of_bobBasis_conj hab (by dsimp [wPlusNorm]; positivity) (bobBasis_conj_wPlus hα hab)
    (TauCeti.isHermitian_pauli _) (pauliU_sq ⟨0, by norm_num⟩)

/-- Norm of `wMinus` at `optimalSBob α β` equals `wMinusNorm α β` (`Quantum-state.tex`, 261). -/
lemma norm_wMinus_optimal (α β : ℝ) (hab : |α * β| ≤ 1) :
    ‖wMinus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩‖ = wMinusNorm α β := by
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  exact norm_of_bobBasis_conj hab (by dsimp [wMinusNorm]; positivity) (bobBasis_conj_wMinus hab)
    (TauCeti.isHermitian_pauli _) (by simpa [pauliV_def] using pauliV_sq ⟨0, by norm_num⟩)

/-- Unit Schmidt eigenvector `a |0_A 0_B⟩ + d |1_A 1_B⟩` (`Quantum-state.tex`, lines 265–268). -/
def optimalVector (α β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (schmidtA α β : ℂ) * (bobCos α β : ℂ)
  | (0, 1) => (schmidtA α β : ℂ) * (bobSin α β : ℂ)
  | (1, 0) => (schmidtD α β : ℂ) * (bobSin α β : ℂ)
  | (1, 1) => -(schmidtD α β : ℂ) * (bobCos α β : ℂ)

lemma optimalVector_eq (α β : ℝ) (i j : Fin 2) :
    optimalVector α β (i, j) = match i, j with
      | 0, 0 => (schmidtA α β : ℂ) * (bobCos α β : ℂ)
      | 0, 1 => (schmidtA α β : ℂ) * (bobSin α β : ℂ)
      | 1, 0 => (schmidtD α β : ℂ) * (bobSin α β : ℂ)
      | 1, 1 => -(schmidtD α β : ℂ) * (bobCos α β : ℂ) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Vector state `M ↦ ⟨v, M v⟩` on `Matrix n n ℂ`. -/
def vectorState {n : Type*} [Fintype n] (v : n → ℂ) : WeakDual ℂ (Matrix n n ℂ) :=
  StrongDual.toWeakDual (LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] })

/-- Unique optimal vector state induced by `optimalVector α β` (`Quantum-state.tex`, line 264). -/
def optimalVectorState (α β : ℝ) : WeakDual ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  vectorState (optimalVector α β)

@[simp] lemma vectorState_apply {n : Type*} [Fintype n] (v : n → ℂ) (M : Matrix n n ℂ) :
    vectorState v M = star v ⬝ᵥ (M *ᵥ v) := rfl

@[simp] lemma optimalVectorState_apply (α β : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    optimalVectorState α β M = star (optimalVector α β) ⬝ᵥ (M *ᵥ optimalVector α β) := rfl

lemma optimalVector_norm_sq (α β : ℝ) (hab : |α * β| ≤ 1) :
    star (optimalVector α β) ⬝ᵥ optimalVector α β = 1 := by
  have had := schmidtA_sq_add_schmidtD_sq α β hab; have hcs := bobCos_sq_add_sin_sq hab
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, optimalVector, Pi.star_apply,
    Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
  exact_mod_cast (by
    calc schmidtA α β * bobCos α β * (schmidtA α β * bobCos α β) +
          schmidtA α β * bobSin α β * (schmidtA α β * bobSin α β) +
          (schmidtD α β * bobSin α β * (schmidtD α β * bobSin α β) +
            -schmidtD α β * bobCos α β * (-schmidtD α β * bobCos α β))
        = (schmidtA α β ^ 2 + schmidtD α β ^ 2) * (bobCos α β ^ 2 + bobSin α β ^ 2) := by ring
      _ = 1 := by rw [had, hcs, mul_one])

private lemma star_dot_star_mul_mulVec {n : Type*} [Fintype n] (v : n → ℂ) (B : Matrix n n ℂ) :
    star v ⬝ᵥ ((star B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply,
    star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

lemma optimalVectorState_mem_stateSpace (α β : ℝ) (hab : |α * β| ≤ 1) :
    optimalVectorState α β ∈ TauCeti.stateSpace (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    rw [optimalVectorState_apply, star_dot_star_mul_mulVec]
    exact Finset.sum_nonneg fun p _ ↦ star_mul_self_nonneg ((B *ᵥ optimalVector α β) p)
  · rw [optimalVectorState_apply, Matrix.one_mulVec, optimalVector_norm_sq α β hab]

private lemma schmidt_eigenvector_relations {α β : ℝ} (hab : |α * β| ≤ 1) :
    Real.sqrt (1 - α ^ 2 * β ^ 2) * schmidtD α β =
        (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) * schmidtA α β ∧
      Real.sqrt (1 - α ^ 2 * β ^ 2) * schmidtA α β =
        (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) * schmidtD α β := by
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  have hprod : (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) *
      (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) = 1 - α ^ 2 * β ^ 2 := by
    calc (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) *
          (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2))
        = Real.sqrt (1 + β ^ 2) ^ 2 - β ^ 2 * Real.sqrt (1 + α ^ 2) ^ 2 := by ring
      _ = 1 - α ^ 2 * β ^ 2 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  refine ⟨?_, ?_⟩
  · refine (sq_eq_sq₀ (by dsimp [schmidtD]; positivity)
      (mul_nonneg (schmidt_numerators_nonneg hab).2 (Real.sqrt_nonneg _))).mp ?_
    dsimp [schmidtA, schmidtD]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).2 (by positivity)),
      Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).1 (by positivity)),
      ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -2 * Real.sqrt (1 + β ^ 2) *
      (Real.sqrt (1 + β ^ 2) - β * Real.sqrt (1 + α ^ 2)) * hprod
  · refine (sq_eq_sq₀ (by dsimp [schmidtA]; positivity)
      (mul_nonneg (schmidt_numerators_nonneg hab).1 (Real.sqrt_nonneg _))).mp ?_
    dsimp [schmidtA, schmidtD]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).1 (by positivity)),
      Real.sq_sqrt (div_nonneg (schmidt_numerators_nonneg hab).2 (by positivity)),
      ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -2 * Real.sqrt (1 + β ^ 2) *
      (Real.sqrt (1 + β ^ 2) + β * Real.sqrt (1 + α ^ 2)) * hprod

private def stdVec (a00 a01 a10 a11 : ℂ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => a00 | (0, 1) => a01 | (1, 0) => a10 | (1, 1) => a11

private lemma rotated_eigen_check {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1)
    (x y z w ev : ℝ)
    (h00 : ((α * wPlusNorm α β + 2 * β) * x + wMinusNorm α β * w) * Real.sqrt (1 + α ^ 2) =
      ev * x * Real.sqrt (1 + α ^ 2))
    (h01 : ((-α * wPlusNorm α β + 2 * β) * y + wMinusNorm α β * z) * Real.sqrt (1 + α ^ 2) =
      ev * y * Real.sqrt (1 + α ^ 2))
    (h10 : ((-α * wPlusNorm α β - 2 * β) * z + wMinusNorm α β * y) * Real.sqrt (1 + α ^ 2) =
      ev * z * Real.sqrt (1 + α ^ 2))
    (h11 : ((α * wPlusNorm α β - 2 * β) * w + wMinusNorm α β * x) * Real.sqrt (1 + α ^ 2) =
      ev * w * Real.sqrt (1 + α ^ 2)) :
    tiltedCHSHFiber α β ⟨0, by norm_num⟩
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *ᵥ
      stdVec ((x * bobCos α β + y * bobSin α β : ℝ) : ℂ)
        ((x * bobSin α β - y * bobCos α β : ℝ) : ℂ)
        ((z * bobCos α β + w * bobSin α β : ℝ) : ℂ)
        ((z * bobSin α β - w * bobCos α β : ℝ) : ℂ) =
      ((ev : ℝ) : ℂ) •
        stdVec ((x * bobCos α β + y * bobSin α β : ℝ) : ℂ)
          ((x * bobSin α β - y * bobCos α β : ℝ) : ℂ)
          ((z * bobCos α β + w * bobSin α β : ℝ) : ℂ)
          ((z * bobSin α β - w * bobCos α β : ℝ) : ℂ) := by
  have hU := bobBasis_mul_self hab; have hcs := bobCos_sq_add_sin_sq hab
  have hU2 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobBasis α β) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobBasis α β)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, one_mul, hU, Matrix.one_kronecker_one]
  let U := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobBasis α β
  let H := tiltedCHSHFiber α β ⟨0, by norm_num⟩
    ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  let v := stdVec ((x * bobCos α β + y * bobSin α β : ℝ) : ℂ)
    ((x * bobSin α β - y * bobCos α β : ℝ) : ℂ)
    ((z * bobCos α β + w * bobSin α β : ℝ) : ℂ)
    ((z * bobSin α β - w * bobCos α β : ℝ) : ℂ)
  have hw : U *ᵥ v = stdVec (x : ℂ) (y : ℂ) (z : ℂ) (w : ℂ) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp only [U, v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.one_apply, bobBasis, stdVec,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> apply Complex.ext <;> simp <;> ring_nf <;>
      first | linear_combination x * hcs | linear_combination y * hcs
            | linear_combination z * hcs | linear_combination w * hcs
  have hfib : H = (α : ℂ) • (pauliU ⟨0, by norm_num⟩ ⊗ₖ
        wPlus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) +
      (pauliV ⟨0, by norm_num⟩ ⊗ₖ
        wMinus ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) +
      ((2 * β : ℝ) : ℂ) • (pauliU ⟨0, by norm_num⟩ ⊗ₖ 1) := rfl
  have hrotM : U * H * U =
      ((α * wPlusNorm α β : ℝ) : ℂ) • (TauCeti.pauli ![0, 0, 1] ⊗ₖ TauCeti.pauli ![0, 0, 1]) +
        ((wMinusNorm α β : ℝ) : ℂ) • (TauCeti.pauli ![1, 0, 0] ⊗ₖ TauCeti.pauli ![1, 0, 0]) +
        ((2 * β : ℝ) : ℂ) • (TauCeti.pauli ![0, 0, 1] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hfib]; dsimp [U]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_kronecker_mul,
      one_mul, mul_one, hU, bobBasis_conj_wPlus hα hab, bobBasis_conj_wMinus hab]
    have hv0 : pauliV ⟨0, by norm_num⟩ = TauCeti.pauli ![1, 0, 0] := by simp [pauliV_def]
    have hu0 : pauliU ⟨0, by norm_num⟩ = TauCeti.pauli ![0, 0, 1] := rfl
    rw [hu0, hv0]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
      smul_eq_mul]; push_cast; ring
  have hrot : (U * H * U) *ᵥ stdVec (x : ℂ) (y : ℂ) (z : ℂ) (w : ℂ) =
      ((ev : ℝ) : ℂ) • stdVec (x : ℂ) (y : ℂ) (z : ℂ) (w : ℂ) := by
    rw [hrotM]; have hden : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, TauCeti.pauli_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, stdVec, Pi.smul_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      (push_cast; ring_nf; norm_cast; refine mul_right_cancel₀ hden ?_) <;>
      first | exact (by ring_nf at h00 ⊢; exact h00) | exact (by ring_nf at h01 ⊢; exact h01)
            | exact (by ring_nf at h10 ⊢; exact h10) | exact (by ring_nf at h11 ⊢; exact h11)
  calc H *ᵥ v = ((U * U) * H * (U * U)) *ᵥ v := by rw [hU2, one_mul, mul_one]
    _ = U *ᵥ ((U * H * U) *ᵥ (U *ᵥ v)) := by simp only [mul_assoc, Matrix.mulVec_mulVec]
    _ = U *ᵥ (((ev : ℝ) : ℂ) • (U *ᵥ v)) := by rw [hw, hrot]
    _ = ((ev : ℝ) : ℂ) • ((U * U) *ᵥ v) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = ((ev : ℝ) : ℂ) • v := by rw [hU2, Matrix.one_mulVec]

private lemma wPlusNorm_mul_sqrt {α β : ℝ} :
    wPlusNorm α β * Real.sqrt (1 + α ^ 2) = 2 * α * Real.sqrt (1 + β ^ 2) := by
  have hden : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  dsimp [wPlusNorm]; rw [Real.sqrt_div (by positivity)]; field_simp [hden]

private lemma wMinusNorm_mul_sqrt {α β : ℝ} (hab : |α * β| ≤ 1) :
    wMinusNorm α β * Real.sqrt (1 + α ^ 2) = 2 * Real.sqrt (1 - α ^ 2 * β ^ 2) := by
  have hab_sq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp hab; nlinarith
  have hden : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  dsimp [wMinusNorm]; rw [Real.sqrt_div (by linarith)]; field_simp [hden]

/-- `optimalVector α β` is an eigenvector of `tiltedCHSHFiber α β 0 ⟨optimalSBob α β, _⟩` with
eigenvalue `2√(1 + α²)√(1 + β²)` (`Quantum-state.tex`, lines 346–411). -/
theorem tiltedCHSHFiber_mulVec_optimalVector (α β : ℝ) (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    tiltedCHSHFiber α β ⟨0, by norm_num⟩
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *ᵥ optimalVector α β =
      ((2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) • optimalVector α β := by
  have hv : optimalVector α β =
      stdVec ((schmidtA α β * bobCos α β + 0 * bobSin α β : ℝ) : ℂ)
        ((schmidtA α β * bobSin α β - 0 * bobCos α β : ℝ) : ℂ)
        ((0 * bobCos α β + schmidtD α β * bobSin α β : ℝ) : ℂ)
        ((0 * bobSin α β - schmidtD α β * bobCos α β : ℝ) : ℂ) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [optimalVector, stdVec]
  obtain ⟨hr1, hr2⟩ := schmidt_eigenvector_relations hab
  have hwp := wPlusNorm_mul_sqrt (α := α) (β := β); have hwm := wMinusNorm_mul_sqrt hab
  have hsq_a : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  rw [hv]
  exact rotated_eigen_check hα hab (schmidtA α β) 0 0 (schmidtD α β) _
    (by linear_combination α * schmidtA α β * hwp + schmidtD α β * hwm + 2 * hr1 -
      2 * Real.sqrt (1 + β ^ 2) * schmidtA α β * hsq_a) (by ring) (by ring)
    (by linear_combination α * schmidtD α β * hwp + schmidtA α β * hwm + 2 * hr2 -
      2 * Real.sqrt (1 + β ^ 2) * schmidtD α β * hsq_a)

/-- `optimalVectorState α β` attains the quantum value `2√(1 + α²)√(1 + β²)` on the optimal
fiber (`Quantum-state.tex`, line 240). -/
theorem optimalVectorState_tiltedCHSHFiber (α β : ℝ) (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    optimalVectorState α β
        (tiltedCHSHFiber α β ⟨0, by norm_num⟩
          ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) =
      ((2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) := by
  rw [optimalVectorState_apply, tiltedCHSHFiber_mulVec_optimalVector α β hα hab, dotProduct_smul,
    optimalVector_norm_sq α β hab, smul_eq_mul, mul_one]

/-! ### Section 4: Uniqueness of the Optimal Quantum State -/

private def orthVec1 (α β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => -(schmidtD α β : ℂ) * (bobCos α β : ℂ)
  | (0, 1) => -(schmidtD α β : ℂ) * (bobSin α β : ℂ)
  | (1, 0) => (schmidtA α β : ℂ) * (bobSin α β : ℂ)
  | (1, 1) => -(schmidtA α β : ℂ) * (bobCos α β : ℂ)

private def orthVec2 (α β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (schmidtA α β : ℂ) * (bobSin α β : ℂ)
  | (0, 1) => -(schmidtA α β : ℂ) * (bobCos α β : ℂ)
  | (1, 0) => (schmidtD α β : ℂ) * (bobCos α β : ℂ)
  | (1, 1) => (schmidtD α β : ℂ) * (bobSin α β : ℂ)

private def orthVec3 (α β : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => -(schmidtD α β : ℂ) * (bobSin α β : ℂ)
  | (0, 1) => (schmidtD α β : ℂ) * (bobCos α β : ℂ)
  | (1, 0) => (schmidtA α β : ℂ) * (bobCos α β : ℂ)
  | (1, 1) => (schmidtA α β : ℂ) * (bobSin α β : ℂ)

private def rankOneProj (v : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ v p * star (v q)

private lemma rankOneProj_mul_matrix (v : Fin 2 × Fin 2 → ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    rankOneProj v * M * rankOneProj v = (vectorState v M) • rankOneProj v := by
  ext p q
  simp only [rankOneProj, vectorState_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sum_rankOneProj_eq_one {α β : ℝ} (hab : |α * β| ≤ 1) :
    rankOneProj (optimalVector α β) + rankOneProj (orthVec1 α β) +
      rankOneProj (orthVec2 α β) + rankOneProj (orthVec3 α β) = 1 := by
  have had := schmidtA_sq_add_schmidtD_sq α β hab; have hcs := bobCos_sq_add_sin_sq hab
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp only [rankOneProj, optimalVector, orthVec1, orthVec2, orthVec3, Matrix.add_apply,
      Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_mul, map_neg,
      Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, Fin.isValue, Prod.mk.injEq,
      Fin.reduceEq, and_false, and_true, ↓reduceIte] <;> apply Complex.ext <;> simp <;> ring_nf <;>
    calc _ = (schmidtA α β ^ 2 + schmidtD α β ^ 2) * (bobCos α β ^ 2 + bobSin α β ^ 2) := by ring
      _ = 1 := by rw [had, hcs, mul_one]

private lemma tiltedCHSHFiber_mulVec_orthVec1 {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    tiltedCHSHFiber α β ⟨0, by norm_num⟩
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *ᵥ orthVec1 α β =
      ((2 * (α ^ 2 - 1) * Real.sqrt (1 + β ^ 2) / Real.sqrt (1 + α ^ 2) : ℝ) : ℂ) •
        orthVec1 α β := by
  have hv : orthVec1 α β =
      stdVec ((-schmidtD α β * bobCos α β + 0 * bobSin α β : ℝ) : ℂ)
        ((-schmidtD α β * bobSin α β - 0 * bobCos α β : ℝ) : ℂ)
        ((0 * bobCos α β + schmidtA α β * bobSin α β : ℝ) : ℂ)
        ((0 * bobSin α β - schmidtA α β * bobCos α β : ℝ) : ℂ) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [orthVec1, stdVec]
  obtain ⟨hr1, hr2⟩ := schmidt_eigenvector_relations hab
  have hwp := wPlusNorm_mul_sqrt (α := α) (β := β); have hwm := wMinusNorm_mul_sqrt hab
  have hden : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  rw [hv]; exact rotated_eigen_check hα hab (-schmidtD α β) 0 0 (schmidtA α β) _
    (by field_simp [hden]
        linear_combination -α * schmidtD α β * hwp + schmidtA α β * hwm + 2 * hr2)
    (by ring) (by ring)
    (by field_simp [hden]; linear_combination α * schmidtA α β * hwp - schmidtD α β * hwm - 2 * hr1)

private lemma tiltedCHSHFiber_mulVec_orthVec2 {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    tiltedCHSHFiber α β ⟨0, by norm_num⟩
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *ᵥ orthVec2 α β =
      ((2 * (1 - α ^ 2) * Real.sqrt (1 + β ^ 2) / Real.sqrt (1 + α ^ 2) : ℝ) : ℂ) •
        orthVec2 α β := by
  have hv : orthVec2 α β =
      stdVec ((0 * bobCos α β + schmidtA α β * bobSin α β : ℝ) : ℂ)
        ((0 * bobSin α β - schmidtA α β * bobCos α β : ℝ) : ℂ)
        ((schmidtD α β * bobCos α β + 0 * bobSin α β : ℝ) : ℂ)
        ((schmidtD α β * bobSin α β - 0 * bobCos α β : ℝ) : ℂ) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [orthVec2, stdVec]
  obtain ⟨hr1, hr2⟩ := schmidt_eigenvector_relations hab
  have hwp := wPlusNorm_mul_sqrt (α := α) (β := β); have hwm := wMinusNorm_mul_sqrt hab
  have hden : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  rw [hv]; exact rotated_eigen_check hα hab 0 (schmidtA α β) (schmidtD α β) 0 _ (by ring)
    (by field_simp [hden]
        linear_combination -α * schmidtA α β * hwp + schmidtD α β * hwm + 2 * hr1)
    (by field_simp [hden]
        linear_combination -α * schmidtD α β * hwp + schmidtA α β * hwm + 2 * hr2)
    (by ring)

private lemma tiltedCHSHFiber_mulVec_orthVec3 {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    tiltedCHSHFiber α β ⟨0, by norm_num⟩
        ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *ᵥ orthVec3 α β =
      ((-(2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)) : ℝ) : ℂ) •
        orthVec3 α β := by
  have hv : orthVec3 α β =
      stdVec ((0 * bobCos α β + -schmidtD α β * bobSin α β : ℝ) : ℂ)
        ((0 * bobSin α β - -schmidtD α β * bobCos α β : ℝ) : ℂ)
        ((schmidtA α β * bobCos α β + 0 * bobSin α β : ℝ) : ℂ)
        ((schmidtA α β * bobSin α β - 0 * bobCos α β : ℝ) : ℂ) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [orthVec3, stdVec]
  obtain ⟨hr1, hr2⟩ := schmidt_eigenvector_relations hab
  have hwp := wPlusNorm_mul_sqrt (α := α) (β := β); have hwm := wMinusNorm_mul_sqrt hab
  have hsq_a : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  rw [hv]; exact rotated_eigen_check hα hab 0 (-schmidtD α β) (schmidtA α β) 0 _ (by ring)
    (by linear_combination α * schmidtD α β * hwp + schmidtA α β * hwm + 2 * hr2 -
      2 * Real.sqrt (1 + β ^ 2) * schmidtD α β * hsq_a)
    (by linear_combination -α * schmidtA α β * hwp - schmidtD α β * hwm - 2 * hr1 +
      2 * Real.sqrt (1 + β ^ 2) * schmidtA α β * hsq_a) (by ring)

private lemma t0_mul_rankOneProj {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {v : Fin 2 × Fin 2 → ℂ} {lam ev g : ℝ} (hv : H *ᵥ v = ((ev : ℝ) : ℂ) • v)
    (hg : lam - ev = g) :
    (((lam : ℝ) : ℂ) • 1 - H) * rankOneProj v = ((g : ℝ) : ℂ) • rankOneProj v := by
  rw [sub_mul, smul_mul_assoc, one_mul]; ext p q
  have hrow := congrFun hv p
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  simp only [rankOneProj, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have hsum : ∑ r : Fin 2 × Fin 2, H p r * (v r * star (v q)) =
      ((ev : ℝ) : ℂ) * (v p * star (v q)) := by
    calc ∑ r : Fin 2 × Fin 2, H p r * (v r * star (v q))
        = (∑ r : Fin 2 × Fin 2, H p r * v r) * star (v q) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ((ev : ℝ) : ℂ) * (v p * star (v q)) := by rw [hrow]; ring
  rw [hsum, ← hg]; push_cast; ring

/-- **Theorem `THEOREM:TILTED:QUANTUM-STATE` (state uniqueness on `M_2(ℂ) ⊗ M_2(ℂ)`).**
In the strict quantum region `0 ≤ α`, `0 ≤ β`, `2β / (1 + β²) < α²`, `α²β² < 1`,
`optimalVectorState α β` is the unique state on `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`
attaining `φ (tiltedCHSHFiber α β 0 ⟨optimalSBob α β, _⟩) = 2√(1 + α²)√(1 + β²)`. -/
theorem tiltedCHSH_unique_optimal_state (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    {φ : WeakDual ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)}
    (hφ : φ ∈ TauCeti.stateSpace (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hval : φ (tiltedCHSHFiber α β ⟨0, by norm_num⟩ ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr
      (by rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ])⟩) =
      ((2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) : ℝ) : ℂ)) :
    φ = optimalVectorState α β := by
  have hab := abs_mul_le_one_of_quantum_region hα hβ hLa
  let H := tiltedCHSHFiber α β ⟨0, by norm_num⟩
    ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  let lam : ℝ := 2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)
  have hnormH : ‖H‖ = lam := by
    have hsq : ‖H‖ ^ 2 = lam ^ 2 := by
      rw [tiltedCHSH_quantumValue α β hab]; dsimp [lam]
      calc 4 * (1 + α ^ 2) * (1 + β ^ 2)
          = 4 * (Real.sqrt (1 + α ^ 2) ^ 2) * (Real.sqrt (1 + β ^ 2) ^ 2) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ = (2 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)) ^ 2 := by ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by dsimp [lam]; positivity)).mp hsq
  let T0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((lam : ℝ) : ℂ) • 1 - H
  have hT0_nonneg : 0 ≤ T0 := by
    rw [sub_nonneg, ← hnormH, ← Algebra.algebraMap_eq_smul_one]
    exact (isHermitian_tiltedCHSHFiber α β _ _).isSelfAdjoint.le_algebraMap_norm_self
  have hT0_sa : star T0 = T0 := by
    have hH_sa : star H = H := isHermitian_tiltedCHSHFiber α β _ _
    simp only [T0, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, star_one, hH_sa]
  have hφT0 : φ T0 = 0 := by
    change φ (((lam : ℝ) : ℂ) • 1 - H) = 0
    rw [map_sub, map_smul, TauCeti.map_one_of_mem_stateSpace hφ, hval, smul_eq_mul, mul_one,
      sub_self]
  let S0 := CFC.sqrt T0
  have hS0_sq : star S0 * S0 = T0 := by
    rw [(CFC.sqrt_nonneg T0).star_eq, CFC.sqrt_mul_sqrt_self T0 hT0_nonneg]
  have hφ_mul_T0 : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, φ (X * T0) = 0 := fun X ↦ by
    rw [← hS0_sq, ← mul_assoc]
    exact state_apply_mul_eq_zero_of_apply_star_mul_self_eq_zero hφ (hS0_sq ▸ hφT0) (X * star S0)
  have hφ_T0_mul : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, φ (T0 * X) = 0 := fun X ↦ by
    rw [← hS0_sq, mul_assoc]
    exact state_apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero hφ (hS0_sq ▸ hφT0) (S0 * X)
  have hα_pos : 0 < α ^ 2 := lt_of_le_of_lt (by positivity) hL1
  have hden_a : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  have hsq_a : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  let g1 : ℝ := 4 * Real.sqrt (1 + β ^ 2) / Real.sqrt (1 + α ^ 2)
  let g2 : ℝ := 4 * α ^ 2 * Real.sqrt (1 + β ^ 2) / Real.sqrt (1 + α ^ 2)
  let g3 : ℝ := 4 * Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2)
  have hT0_e1 : T0 * rankOneProj (orthVec1 α β) = ((g1 : ℝ) : ℂ) • rankOneProj (orthVec1 α β) :=
    t0_mul_rankOneProj (tiltedCHSHFiber_mulVec_orthVec1 hα hab)
      (by dsimp [lam, g1]; field_simp [hden_a]; nlinarith)
  have hT0_e2 : T0 * rankOneProj (orthVec2 α β) = ((g2 : ℝ) : ℂ) • rankOneProj (orthVec2 α β) :=
    t0_mul_rankOneProj (tiltedCHSHFiber_mulVec_orthVec2 hα hab)
      (by dsimp [lam, g2]; field_simp [hden_a]; nlinarith)
  have hT0_e3 : T0 * rankOneProj (orthVec3 α β) = ((g3 : ℝ) : ℂ) • rankOneProj (orthVec3 α β) :=
    t0_mul_rankOneProj (tiltedCHSHFiber_mulVec_orthVec3 hα hab) (by dsimp [lam, g3]; ring)
  let P0 := rankOneProj (optimalVector α β)
  let R0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (((g1 : ℂ))⁻¹) • rankOneProj (orthVec1 α β) +
      (((g2 : ℂ))⁻¹) • rankOneProj (orthVec2 α β) +
      (((g3 : ℂ))⁻¹) • rankOneProj (orthVec3 α β)
  have hT0_R0 : T0 * R0 = 1 - P0 := by
    dsimp [R0]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hT0_e1, hT0_e2, hT0_e3,
      smul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by dsimp [g1]; positivity)),
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by dsimp [g2]; positivity)),
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by dsimp [g3]; positivity)),
      one_smul, one_smul, one_smul]
    have hsum := sum_rankOneProj_eq_one hab; dsimp [P0]; rw [← hsum]; abel
  have hR0_T0 : R0 * T0 = 1 - P0 := by
    have hp_sa : ∀ v : Fin 2 × Fin 2 → ℂ, star (rankOneProj v) = rankOneProj v := fun v ↦ by
      ext p q; simp [rankOneProj, Matrix.star_apply, mul_comm]
    have hR0_sa : star R0 = R0 := by
      simp only [R0, star_add, star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, hp_sa]
    calc R0 * T0 = star (T0 * R0) := by rw [star_mul, hR0_sa, hT0_sa]
      _ = star (1 - P0) := by rw [hT0_R0]
      _ = 1 - P0 := by rw [star_sub, star_one, hp_sa]
  have hφP0 : φ P0 = 1 := by
    have h0 : φ (1 - P0) = 0 := by rw [← hR0_T0]; exact hφ_mul_T0 R0
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace hφ, sub_eq_zero] at h0; exact h0.symm
  refine DFunLike.ext _ _ fun M ↦ ?_
  have h1 : 1 = P0 + T0 * R0 := by rw [hT0_R0, add_sub_cancel]
  have h2 : 1 = P0 + R0 * T0 := by rw [hR0_T0, add_sub_cancel]
  have hdecomp : M = P0 * M * P0 + T0 * (R0 * M * P0) + (P0 * M * R0) * T0 +
      T0 * (R0 * M * R0) * T0 := by
    calc M = 1 * M * 1 := by rw [one_mul, mul_one]
      _ = (P0 + T0 * R0) * M * (P0 + R0 * T0) := by nth_rw 1 [h1]; nth_rw 1 [h2]
      _ = P0 * M * P0 + T0 * (R0 * M * P0) + (P0 * M * R0) * T0 +
            T0 * (R0 * M * R0) * T0 := by simp only [add_mul, mul_add, mul_assoc]; abel
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_add, hφ_T0_mul (R0 * M * P0), hφ_mul_T0 (P0 * M * R0),
    hφ_mul_T0 (T0 * (R0 * M * R0)), add_zero, add_zero, add_zero,
    rankOneProj_mul_matrix (optimalVector α β) M, map_smul, hφP0, smul_eq_mul, mul_one]; rfl

/-! ### Section 5: Moment Table, Higher Moments, and Counterexample -/

private lemma bobBasis_conj_two_mul_uB {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    bobBasis α β * ((2 : ℂ) • pauliU ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) *
        bobBasis α β =
      !![(wPlusNorm α β : ℂ), (wMinusNorm α β : ℂ);
         (wMinusNorm α β : ℂ), -(wPlusNorm α β : ℂ)] := by
  let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  have h2u : (2 : ℂ) • pauliU sBOpt = wPlus sBOpt + wMinus sBOpt := by dsimp [wPlus, wMinus]; module
  rw [h2u, mul_add, add_mul, bobBasis_conj_wPlus hα hab, bobBasis_conj_wMinus hab]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, Matrix.of_apply]

private lemma bobBasis_conj_two_mul_vB {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    bobBasis α β * ((2 : ℂ) • pauliV ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩) *
        bobBasis α β =
      !![(wPlusNorm α β : ℂ), -(wMinusNorm α β : ℂ);
         -(wMinusNorm α β : ℂ), -(wPlusNorm α β : ℂ)] := by
  let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  have h2v : (2 : ℂ) • pauliV sBOpt = wPlus sBOpt - wMinus sBOpt := by dsimp [wPlus, wMinus]; module
  rw [h2v, mul_sub, sub_mul, bobBasis_conj_wPlus hα hab, bobBasis_conj_wMinus hab]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, Matrix.of_apply]

private lemma bobBasis_conj_four_mul_uBvB {α β : ℝ} (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    bobBasis α β *
        ((4 : ℂ) • (pauliU ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩ *
          pauliV ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩)) *
        bobBasis α β =
      !![((wPlusNorm α β ^ 2 - wMinusNorm α β ^ 2 : ℝ) : ℂ),
          ((-2 * wPlusNorm α β * wMinusNorm α β : ℝ) : ℂ);
         ((2 * wPlusNorm α β * wMinusNorm α β : ℝ) : ℂ),
          ((wPlusNorm α β ^ 2 - wMinusNorm α β ^ 2 : ℝ) : ℂ)] := by
  let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  have hU := bobBasis_mul_self hab
  have h4uv : (4 : ℂ) • (pauliU sBOpt * pauliV sBOpt) =
      ((2 : ℂ) • pauliU sBOpt) * ((2 : ℂ) • pauliV sBOpt) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
  have hconj : bobBasis α β * ((4 : ℂ) • (pauliU sBOpt * pauliV sBOpt)) * bobBasis α β =
      (bobBasis α β * ((2 : ℂ) • pauliU sBOpt) * bobBasis α β) *
        (bobBasis α β * ((2 : ℂ) • pauliV sBOpt) * bobBasis α β) := by
    calc bobBasis α β * ((4 : ℂ) • (pauliU sBOpt * pauliV sBOpt)) * bobBasis α β
        = bobBasis α β * (((2 : ℂ) • pauliU sBOpt) * (bobBasis α β * bobBasis α β) *
            ((2 : ℂ) • pauliV sBOpt)) * bobBasis α β := by rw [h4uv, hU, mul_one]
      _ = _ := by noncomm_ring
  rw [hconj, bobBasis_conj_two_mul_uB hα hab, bobBasis_conj_two_mul_vB hα hab]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two] <;> push_cast <;> ring

private lemma optimalVectorState_kronecker {α β : ℝ} (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    optimalVectorState α β (A ⊗ₖ B) =
      ((schmidtA α β ^ 2 : ℝ) : ℂ) * A 0 0 * (bobBasis α β * B * bobBasis α β) 0 0 +
        ((schmidtA α β * schmidtD α β : ℝ) : ℂ) * A 0 1 * (bobBasis α β * B * bobBasis α β) 0 1 +
        ((schmidtD α β * schmidtA α β : ℝ) : ℂ) * A 1 0 * (bobBasis α β * B * bobBasis α β) 1 0 +
        ((schmidtD α β ^ 2 : ℝ) : ℂ) * A 1 1 * (bobBasis α β * B * bobBasis α β) 1 1 := by
  simp only [optimalVectorState_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, optimalVector, bobBasis, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
    Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Fin.isValue]; push_cast; ring

/-- **Theorem `THEOREM:TILTED:QUANTUM-STATE` & Intro Theorem C (4 × 4 moment table).**
Evaluates `optimalVectorState α β` on all 16 pairs in
`{1, u_A, v_A, u_A v_A} × {1, 2 u_B, 2 v_B, 4 u_B v_B}`, recording the exact minus sign
`-4 a d |w_+| |w_-|` in cell `(4, 4)`. -/
theorem tiltedCHSH_moment_table (α β : ℝ) (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    let sA0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
    let uA := pauliU sA0; let vA := pauliV sA0; let uB := pauliU sBOpt; let vB := pauliV sBOpt
    let a := schmidtA α β; let d := schmidtD α β
    let wp := wPlusNorm α β; let wm := wMinusNorm α β; let φ := optimalVectorState α β
    (φ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((a ^ 2 + d ^ 2 : ℝ) : ℂ) ∧
      φ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((2 : ℂ) • uB)) = (((a ^ 2 - d ^ 2) * wp : ℝ) : ℂ) ∧
      φ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((2 : ℂ) • vB)) = (((a ^ 2 - d ^ 2) * wp : ℝ) : ℂ) ∧
      φ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((4 : ℂ) • (uB * vB))) =
        (((a ^ 2 + d ^ 2) * (wp ^ 2 - wm ^ 2) : ℝ) : ℂ)) ∧
    (φ (uA ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((a ^ 2 - d ^ 2 : ℝ) : ℂ) ∧
      φ (uA ⊗ₖ ((2 : ℂ) • uB)) = (((a ^ 2 + d ^ 2) * wp : ℝ) : ℂ) ∧
      φ (uA ⊗ₖ ((2 : ℂ) • vB)) = (((a ^ 2 + d ^ 2) * wp : ℝ) : ℂ) ∧
      φ (uA ⊗ₖ ((4 : ℂ) • (uB * vB))) = (((a ^ 2 - d ^ 2) * (wp ^ 2 - wm ^ 2) : ℝ) : ℂ)) ∧
    (φ (vA ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
      φ (vA ⊗ₖ ((2 : ℂ) • uB)) = ((2 * a * d * wm : ℝ) : ℂ) ∧
      φ (vA ⊗ₖ ((2 : ℂ) • vB)) = ((-2 * a * d * wm : ℝ) : ℂ) ∧
      φ (vA ⊗ₖ ((4 : ℂ) • (uB * vB))) = 0) ∧
    (φ ((uA * vA) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
      φ ((uA * vA) ⊗ₖ ((2 : ℂ) • uB)) = 0 ∧
      φ ((uA * vA) ⊗ₖ ((2 : ℂ) • vB)) = 0 ∧
      φ ((uA * vA) ⊗ₖ ((4 : ℂ) • (uB * vB))) = ((-4 * a * d * wp * wm : ℝ) : ℂ)) := by
  dsimp only
  have h1B : bobBasis α β * (1 : Matrix (Fin 2) (Fin 2) ℂ) * bobBasis α β = 1 := by
    rw [mul_one, bobBasis_mul_self hab]
  have huB := bobBasis_conj_two_mul_uB hα hab
  have hvB := bobBasis_conj_two_mul_vB hα hab
  have huvB := bobBasis_conj_four_mul_uBvB hα hab
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    rw [optimalVectorState_kronecker] <;> simp only [h1B, huB, hvB, huvB] <;>
    simp only [pauliU_def, pauliV_def, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.sum_univ_two, Fin.reduceEq,
      ↓reduceIte] <;> push_cast <;> norm_num [Real.sqrt_one] <;> ring

/-- Higher-order moment identity (`Quantum-state.tex`, line 444):
`φ(v ⊗ uvu) = a d |w_-| (1 + 2 s_B*(α, β))`. -/
theorem tiltedCHSH_higher_moment_v_uvu (α β : ℝ) (hα : 0 ≤ α) (hab : |α * β| ≤ 1) :
    let sA0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
    let vA := pauliV sA0; let uB := pauliU sBOpt; let vB := pauliV sBOpt
    optimalVectorState α β ((vA ⊗ₖ 1) * (1 ⊗ₖ (uB * vB * uB))) =
      ((schmidtA α β * schmidtD α β * wMinusNorm α β * (1 + 2 * optimalSBob α β) : ℝ) : ℂ) := by
  dsimp only
  let sA0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let sBOpt : Set.Icc (-1 : ℝ) 1 := ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr hab⟩
  let vA := pauliV sA0; let uB := pauliU sBOpt; let vB := pauliV sBOpt
  have hprod : (vA ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (uB * vB * uB)) = vA ⊗ₖ (uB * vB * uB) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have huvu : uB * vB * uB = ((2 * optimalSBob α β : ℝ) : ℂ) • uB - vB := by
    have huv := eq_sub_of_add_eq (pauliU_anticomm_pauliV sBOpt)
    calc uB * vB * uB
        = (((2 * optimalSBob α β : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - vB * uB) * uB := by
            rw [huv]
      _ = ((2 * optimalSBob α β : ℝ) : ℂ) • uB - vB := by
            rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, pauliU_sq sBOpt, mul_one]
  have hkron_sub : vA ⊗ₖ (((2 * optimalSBob α β : ℝ) : ℂ) • uB - vB) =
      ((optimalSBob α β : ℝ) : ℂ) • (vA ⊗ₖ ((2 : ℂ) • uB)) -
        ((1 / 2 : ℝ) : ℂ) • (vA ⊗ₖ ((2 : ℂ) • vB)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  obtain ⟨_, _, ⟨_, hvu, hvv, _⟩, _⟩ := tiltedCHSH_moment_table α β hα hab
  rw [hprod, huvu, hkron_sub, map_sub, map_smul, map_smul, hvu, hvv, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- Counterexample at `α = 1, β = 0` refuting the positive sign `+4 a d |w_+| |w_-|` in cell
`(4, 4)` of `Quantum-state.tex`, line 254. -/
theorem counterexample_table_entry_uv_4uv :
    let sA0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let sBOpt : Set.Icc (-1 : ℝ) 1 :=
      ⟨optimalSBob 1 0, (valid_sBob_range_iff 1 0).mpr (by norm_num)⟩
    let uA := pauliU sA0; let vA := pauliV sA0; let uB := pauliU sBOpt; let vB := pauliV sBOpt
    optimalVectorState 1 0 ((uA * vA) ⊗ₖ ((4 : ℂ) • (uB * vB))) = -4 ∧
      4 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 * wMinusNorm 1 0 = 4 ∧
      optimalVectorState 1 0 ((uA * vA) ⊗ₖ ((4 : ℂ) • (uB * vB))) ≠
        ((4 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 * wMinusNorm 1 0 : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨_, _, _, ⟨_, _, _, h44⟩⟩ := tiltedCHSH_moment_table 1 0 (by norm_num) (by norm_num)
  have hprod : 4 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 * wMinusNorm 1 0 = 4 := by
    dsimp [schmidtA, schmidtD, wPlusNorm, wMinusNorm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num [Real.sqrt_one]; field_simp; nlinarith
  have hneg : optimalVectorState 1 0
      ((pauliU ⟨0, by norm_num⟩ * pauliV ⟨0, by norm_num⟩) ⊗ₖ
        ((4 : ℂ) • (pauliU ⟨optimalSBob 1 0, (valid_sBob_range_iff 1 0).mpr (by norm_num)⟩ *
          pauliV ⟨optimalSBob 1 0, (valid_sBob_range_iff 1 0).mpr (by norm_num)⟩))) = -4 := by
    rw [h44]; exact_mod_cast (show -4 * schmidtA 1 0 * schmidtD 1 0 * wPlusNorm 1 0 *
      wMinusNorm 1 0 = -4 by linarith)
  refine ⟨hneg, hprod, ?_⟩; rw [hneg, hprod]; norm_num

end Papers.arxiv_2302_08475
