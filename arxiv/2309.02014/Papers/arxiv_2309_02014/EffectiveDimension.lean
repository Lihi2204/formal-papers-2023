module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014v1,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_02014.Preconditioner
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Ridge Leverage Scores, Effective Dimension, Coherence, and Spectral Decay

Formalizes Section 2.2.1 (`def:RLS`, `def:EffDimRLSCoh`, `lemma:EffDimBnd`, `lem:deff_vs_kappa` in
`preconditioners.tex`) and Appendix A.1–A.2 (`proofs_appendix.tex`, `\ifpreprint`-only proofs) of
Frangella–Rathore–Zhao–Udell (*PROMISE*, `arXiv:2309.02014v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.ridgeLeverageScore`, `maxRidgeLeverageScore`, `effectiveDim`,
  `effectiveDimMat`, `ridgeLeverageCoherence` (`def:RLS`, `def:EffDimRLSCoh`).
* `Papers.arxiv_2309_02014.effectiveDim_eq_trace`, `effectiveDimMat_eq_sum_eigenvalues`,
  `effectiveDim_eq_sum_eigenvalues_and_singularValues`, `effectiveDim_nonneg`,
  `effectiveDim_le_samples`, `effectiveDim_le_min`, `effectiveDim_pos_of_ne_zero`,
  `effectiveDim_diag_mul_le`, `one_le_ridgeLeverageCoherence`, `ridgeLeverageCoherence_le_samples`.
* `Papers.arxiv_2309_02014.integral_inv_one_add_rpow_two_mul`,
  `effectiveDim_glm_le_of_poly_decay`, `effectiveDim_glm_le_sqrt_samples` (`lemma:EffDimBnd`).
* `Papers.arxiv_2309_02014.ridgeLeverageCoherence_mul_effectiveDim_glm_le` (`lem:deff_vs_kappa`),
  `lemmaEffDimBnd_counterexample`, and `exists_effective_dim_witness_fin_two`.

## Source correspondence

* `preconditioners.tex` (compiled): `\label{def:RLS}`, `\label{lem:deff_vs_kappa}`.
* `proofs_appendix.tex` (`\ifpreprint`-only in Appendix A, disabled
  under `\preprintfalse`): `\label{subsec:EffDimPf}`, `\label{subsec:deff_vs_kappa_pf}`
  (lines 86–118), `\label{prop:hess_sim_glm}` (lines 485–490).

## Formalization notes

* In `preconditioners.tex` (`\label{lemma:EffDimBnd}`, lines
  724–727, `arXiv:2309.02014v1`), `d_eff^ν(Aᵀ Φ''(A w) A) = O(√n)` is stated assuming only
  `ν = O(1 / n)`. As `ν → 0⁺`, `(C / (n * ν))^(1 / (2 * β))` diverges and `d_eff^ν` can grow as
  `Ω(n)` even with `σ_j(A) = (j + 1)⁻¹`; a lower bound `ν = Ω(1 / n)` (`C / (n * ν) ≤ K * n`
  with `1 ≤ K * n`) is required. `effectiveDim_glm_le_sqrt_samples` formalizes the repaired
  bound, and `lemmaEffDimBnd_counterexample` gives a counterexample for every `K > 0`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Matrix MeasureTheory Set
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Ridge Leverage Scores, Effective Dimension, Coherence (`def:RLS`, `def:EffDimRLSCoh`) -/

section RidgeLeverageAndEffectiveDim

variable {n p : ℕ}

/-- **Ridge leverage score** (`def:RLS`) of row `i` of `A : Matrix (Fin n) (Fin p) ℝ` at
regularization `ν`: `l_i^ν(A) = a_iᵀ * (Aᵀ * A + (n * ν) • 1)⁺ * a_i`. -/
def ridgeLeverageScore (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) (i : Fin n) : ℝ :=
  dotProduct (A i)
    ((Aᵀ * A + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse *ᵥ A i)
theorem ridgeLeverageScore_def (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) (i : Fin n) :
    ridgeLeverageScore A ν i = dotProduct (A i) ((Aᵀ * A + ((n : ℝ) * ν) •
      (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse *ᵥ A i) := rfl
@[simp] theorem ridgeLeverageScore_zero_mat (ν : ℝ) (i : Fin n) :
    ridgeLeverageScore (0 : Matrix (Fin n) (Fin p) ℝ) ν i = 0 := by
  have hz : (0 : Matrix (Fin n) (Fin p) ℝ) i = 0 := rfl; simp [ridgeLeverageScore, hz]

/-- When `0 < n` and `0 < ν`, `hermitianPseudoInverse` coincides with `(Aᵀ * A + (n * ν) • 1)⁻¹`. -/
theorem ridgeLeverageScore_eq_inv {A : Matrix (Fin n) (Fin p) ℝ} {ν : ℝ} (hn : 0 < n)
    (hν : 0 < ν) (i : Fin n) :
    ridgeLeverageScore A ν i =
      dotProduct (A i)
        ((Aᵀ * A + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ A i) := by
  rw [ridgeLeverageScore_def, hermitianPseudoInverse_of_posDef
    (posDef_transpose_mul_self_add_smul_one A (mul_pos (Nat.cast_pos.mpr hn) hν))]

/-- Nonnegativity `0 ≤ l_i^ν(A)` for `0 ≤ ν`. -/
theorem ridgeLeverageScore_nonneg (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (i : Fin n) : 0 ≤ ridgeLeverageScore A ν i := by
  have hpsd_gram : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hpsd := hpsd_gram.add (PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg n) hν))
  simpa only [ridgeLeverageScore_def, star_trivial] using
    (posSemidef_hermitianPseudoInverse hpsd).dotProduct_mulVec_nonneg (A i)

/-- Every ridge leverage score satisfies `l_i^ν(A) ≤ 1` for `0 ≤ ν`. -/
theorem ridgeLeverageScore_le_one (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (i : Fin n) : ridgeLeverageScore A ν i ≤ 1 := by
  set G : Matrix (Fin p) (Fin p) ℝ := Aᵀ * A + ((n : ℝ) * ν) • 1
  set R : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ j ↦ A i j
  have hai_le_gram : Rᵀ * R ≤ Aᵀ * A := by
    rw [Matrix.le_iff]
    have hsum : Aᵀ * A - Rᵀ * R = ∑ k ∈ Finset.univ.erase i, vecMulVec (A k) (A k) := by
      ext j₁ j₂; simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, Matrix.sum_apply,
        vecMulVec_apply, R, Matrix.of_apply, Fin.sum_univ_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [hsum]; exact Finset.sum_induction _ PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun k _ ↦ by simpa only [star_trivial] using posSemidef_vecMulVec_self_star (A k)
  have hai_le_G : Rᵀ * R ≤ G := hai_le_gram.trans <| by
    rw [Matrix.le_iff]; simpa only [G, add_sub_cancel_left] using
      PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg n) hν)
  have hblock : (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) R Rᵀ G).PosSemidef := by
    have h1 := ((PosDef.one (n := Fin 1) (R := ℝ)).posSemidef_fromBlocks_iff_quadOverLin_le R G).mpr
    rw [quadOverLin_def, inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] at h1
    simpa only [conjTranspose_eq_transpose_of_trivial] using h1 hai_le_G
  have h0 : 0 ≤ ((1 : Matrix (Fin 1) (Fin 1) ℝ) - R * G.hermitianPseudoInverse * Rᵀ) 0 0 := by
    have halbert := (posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hblock).2.2
    simpa [dotProduct, mulVec] using halbert.dotProduct_mulVec_nonneg ![1]
  have hentry : (R * G.hermitianPseudoInverse * Rᵀ) 0 0 = ridgeLeverageScore A ν i := by
    simp only [ridgeLeverageScore_def, G, R, dotProduct, mulVec, Matrix.mul_apply,
      transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, hentry, sub_nonneg] at h0; exact h0

/-- **Maximum ridge leverage score** (`def:RLS`) `l_∞^ν(A) = max_{1 ≤ i ≤ n} l_i^ν(A)`. -/
def maxRidgeLeverageScore (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) : ℝ :=
  if hn : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' hn (ridgeLeverageScore A ν)
  else 0
theorem maxRidgeLeverageScore_def (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) :
    maxRidgeLeverageScore A ν = if hn : (Finset.univ : Finset (Fin n)).Nonempty then
      Finset.univ.sup' hn (ridgeLeverageScore A ν) else 0 := rfl
@[simp] theorem maxRidgeLeverageScore_zero_samples (A : Matrix (Fin 0) (Fin p) ℝ) (ν : ℝ) :
    maxRidgeLeverageScore A ν = 0 := by simp [maxRidgeLeverageScore]
@[simp] theorem maxRidgeLeverageScore_zero_mat (ν : ℝ) :
    maxRidgeLeverageScore (0 : Matrix (Fin n) (Fin p) ℝ) ν = 0 := by
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty <;>
    simp [maxRidgeLeverageScore, hn, Finset.sup'_const]

/-- Every row's ridge leverage score is bounded above by `maxRidgeLeverageScore`. -/
theorem ridgeLeverageScore_le_maxRidgeLeverageScore (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ)
    (i : Fin n) : ridgeLeverageScore A ν i ≤ maxRidgeLeverageScore A ν := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxRidgeLeverageScore_def, hn, ↓reduceDIte]
  exact Finset.le_sup' (ridgeLeverageScore A ν) (Finset.mem_univ i)
theorem maxRidgeLeverageScore_le_iff {A : Matrix (Fin n) (Fin p) ℝ} {ν c : ℝ} (hn : 0 < n) :
    maxRidgeLeverageScore A ν ≤ c ↔ ∀ i : Fin n, ridgeLeverageScore A ν i ≤ c := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp [maxRidgeLeverageScore_def, hne, Finset.sup'_le_iff]

/-- Nonnegativity `0 ≤ maxRidgeLeverageScore A ν` for `0 ≤ ν`. -/
theorem maxRidgeLeverageScore_nonneg (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ maxRidgeLeverageScore A ν := by
  by_cases hn : 0 < n
  · exact (ridgeLeverageScore_nonneg A hν ⟨0, hn⟩).trans
      (ridgeLeverageScore_le_maxRidgeLeverageScore A ν ⟨0, hn⟩)
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp

/-- **Effective dimension of a data matrix** (`def:EffDimRLSCoh`):
`d_eff^ν(A) = ∑_{i=1}^n l_i^ν(A)`. -/
def effectiveDim (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) : ℝ := ∑ i : Fin n, ridgeLeverageScore A ν i
theorem effectiveDim_def (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) :
    effectiveDim A ν = ∑ i : Fin n, ridgeLeverageScore A ν i := rfl
@[simp] theorem effectiveDim_zero_samples (A : Matrix (Fin 0) (Fin p) ℝ) (ν : ℝ) :
    effectiveDim A ν = 0 := by simp [effectiveDim]
@[simp] theorem effectiveDim_zero_mat (ν : ℝ) :
    effectiveDim (0 : Matrix (Fin n) (Fin p) ℝ) ν = 0 := by simp [effectiveDim]

/-- **Spectral effective dimension of a symmetric PSD matrix**:
`effectiveDimMat H ν = (H * (H + ν • 1)⁺).trace`. -/
def effectiveDimMat (H : Matrix (Fin p) (Fin p) ℝ) (ν : ℝ) : ℝ :=
  (H * (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse).trace
theorem effectiveDimMat_def (H : Matrix (Fin p) (Fin p) ℝ) (ν : ℝ) : effectiveDimMat H ν =
    (H * (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse).trace := rfl
@[simp] theorem effectiveDimMat_zero (ν : ℝ) :
    effectiveDimMat (0 : Matrix (Fin p) (Fin p) ℝ) ν = 0 := by simp [effectiveDimMat]

/-- Trace formula `effectiveDim A ν = ((Aᵀ * A) * (Aᵀ * A + (n * ν) • 1)⁺).trace`. -/
theorem effectiveDim_eq_trace (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) :
    effectiveDim A ν = ((Aᵀ * A) * (Aᵀ * A + ((n : ℝ) * ν) •
      (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse).trace := by
  let M := (Aᵀ * A + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse
  have hM_symm : ∀ j k, M j k = M k j := fun j k ↦ by
    have hH := (isHermitian_hermitianPseudoInverse
      (Aᵀ * A + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ))).eq
    simpa [conjTranspose_apply, M] using congrFun (congrFun hH k) j
  calc effectiveDim A ν
      = ∑ i : Fin n, ∑ j : Fin p, ∑ k : Fin p, A i j * A i k * M k j := by
        rw [effectiveDim_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change dotProduct (A i) (M *ᵥ A i) = ∑ j : Fin p, ∑ k : Fin p, A i j * A i k * M k j
        simp only [dotProduct, mulVec]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hM_symm j k]; ring
    _ = ∑ j : Fin p, ∑ k : Fin p, (∑ i : Fin n, A i j * A i k) * M k j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ((Aᵀ * A) * M).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- Spectral eigenvalue sum formula for `effectiveDimMat H ν` when `H.PosSemidef` and `0 < ν`. -/
theorem effectiveDimMat_eq_sum_eigenvalues {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    {ν : ℝ} (hν : 0 < ν) :
    effectiveDimMat H ν =
      ∑ j : Fin p, hH.isHermitian.eigenvalues j / (hH.isHermitian.eigenvalues j + ν) := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H) := H.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ H, x + ν ≠ 0 := fun x hx ↦ by
    linarith [spectrum_nonneg_of_nonneg hH.nonneg hx]
  have hshift : H + ν • (1 : Matrix (Fin p) (Fin p) ℝ) = cfc (fun x : ℝ ↦ x + ν) H := by
    rw [cfc_add H (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ν) (hcont _) (hcont _),
      cfc_id' ℝ H hH.isHermitian.isSelfAdjoint, cfc_const ν H hH.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hpd : (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    add_comm H _ ▸ ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).add_posSemidef hH
  have hinv : (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).hermitianPseudoInverse =
      cfc (fun x : ℝ ↦ (x + ν)⁻¹) H := by
    rw [hermitianPseudoInverse_of_posDef hpd, nonsing_inv_eq_ringInverse, hshift,
      cfc_inv (fun x : ℝ ↦ x + ν) H hden (hcont _) hH.isHermitian.isSelfAdjoint]
  rw [effectiveDimMat_def, hinv, hH.isHermitian.mul_cfc,
    cfc_congr fun x _ ↦ (div_eq_mul_inv x (x + ν)).symm, hH.isHermitian.trace_cfc]; rfl

/-- **Three-way effective dimension identity** (`def:EffDimRLSCoh`, `eq:694`):
for `0 < n` and `0 < ν`:
1. `effectiveDim A ν = ∑ j : Fin p, λ_j(Aᵀ A) / (λ_j(Aᵀ A) + n * ν)`,
2. `effectiveDim A ν = ∑ j : Fin p, σ_j(A)² / (σ_j(A)² + n * ν)`, and
3. `effectiveDim A ν = effectiveDimMat ((1 / n) • (Aᵀ * A)) ν`. -/
theorem effectiveDim_eq_sum_eigenvalues_and_singularValues (A : Matrix (Fin n) (Fin p) ℝ)
    {ν : ℝ} (hn : 0 < n) (hν : 0 < ν) :
    let hG : (Aᵀ * A).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
    effectiveDim A ν = ∑ j : Fin p, hG.eigenvalues j / (hG.eigenvalues j + (n : ℝ) * ν) ∧
      effectiveDim A ν = ∑ j : Fin p, (toEuclideanLin A).singularValues j ^ 2 /
        ((toEuclideanLin A).singularValues j ^ 2 + (n : ℝ) * ν) ∧
      effectiveDim A ν = effectiveDimMat ((n : ℝ)⁻¹ • (Aᵀ * A)) ν := by
  intro hG
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnν : 0 < (n : ℝ) * ν := mul_pos hn_pos hν
  have hG_psd : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have h1 : effectiveDim A ν =
      ∑ j : Fin p, hG.eigenvalues j / (hG.eigenvalues j + (n : ℝ) * ν) := by
    rw [effectiveDim_eq_trace, ← effectiveDimMat_def, effectiveDimMat_eq_sum_eigenvalues hG_psd hnν]
  have h2 : (∑ j : Fin p, hG.eigenvalues j / (hG.eigenvalues j + (n : ℝ) * ν)) =
      ∑ j : Fin p, (toEuclideanLin A).singularValues j ^ 2 /
        ((toEuclideanLin A).singularValues j ^ 2 + (n : ℝ) * ν) := by
    let e : Fin p ≃ Fin (Fintype.card (Fin p)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))).symm
    let e2 : Fin p ≃ Fin (Fintype.card (Fin p)) := finCongr (Fintype.card_fin p).symm
    have heig_eq : ∀ j : Fin p, hG.eigenvalues j = hG.eigenvalues₀ (e j) := fun _ ↦ rfl
    simp_rw [heig_eq]
    rw [Equiv.sum_comp e fun k ↦ hG.eigenvalues₀ k / (hG.eigenvalues₀ k + (n : ℝ) * ν),
      ← Equiv.sum_comp e2 fun k ↦ hG.eigenvalues₀ k / (hG.eigenvalues₀ k + (n : ℝ) * ν)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj : LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A =
        toEuclideanLin (Aᵀ * A) := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      ext x i; simp [toLpLin_apply, mulVec_mulVec]
    have hsym_cast : ∀ {T₁ T₂ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)}
        (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) (_hT : T₁ = T₂) {m₁ m₂ : ℕ}
        (hm₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = m₁)
        (hm₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = m₂) (h12 : m₁ = m₂) (idx : Fin m₁),
        h₁.eigenvalues hm₁ idx = h₂.eigenvalues hm₂ (Fin.cast h12 idx) := by
      rintro T₁ _ h₁ h₂ rfl m₁ _ hm₁ hm₂ rfl idx; rfl
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hsq_j : (toEuclideanLin A).singularValues j ^ 2 = hG.eigenvalues₀ (e2 j) := by
      rw [(toEuclideanLin A).sq_singularValues_fin hfin j]
      exact hsym_cast _ (isSymmetric_toEuclideanLin_iff.mpr hG) hadj hfin
        finrank_euclideanSpace (Fintype.card_fin p).symm j
    rw [hsq_j]
  have h3 : effectiveDim A ν = effectiveDimMat ((n : ℝ)⁻¹ • (Aᵀ * A)) ν := by
    rw [effectiveDim_eq_trace, effectiveDimMat_def]
    have hpd1 := posDef_transpose_mul_self_add_smul_one A hnν
    have heq : (n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ) =
        (n : ℝ)⁻¹ • (Aᵀ * A + ((n : ℝ) * ν) • 1) := by
      rw [smul_add, smul_smul, inv_mul_cancel_left₀ hn_pos.ne']
    have hpd2 : ((n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      heq ▸ hpd1.smul (inv_pos.mpr hn_pos)
    rw [hermitianPseudoInverse_of_posDef hpd1, hermitianPseudoInverse_of_posDef hpd2, heq,
      inv_smul_posDef_real hpd1 (inv_pos.mpr hn_pos), inv_inv, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  exact ⟨h1, h1.trans h2, h3⟩

/-- Nonnegativity of `effectiveDim A ν` for `0 ≤ ν`. -/
theorem effectiveDim_nonneg (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ effectiveDim A ν := Finset.sum_nonneg fun i _ ↦ ridgeLeverageScore_nonneg A hν i

/-- Sample-count bound `effectiveDim A ν ≤ n` for `0 ≤ ν`. -/
theorem effectiveDim_le_samples (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    effectiveDim A ν ≤ n :=
  (Finset.sum_le_sum fun i _ ↦ ridgeLeverageScore_le_one A hν i).trans_eq (by simp)

/-- Dimension bound `effectiveDim A ν ≤ min n p` for `0 < n` and `0 < ν` (`preconditioners.tex`
line 709). -/
theorem effectiveDim_le_min (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hn : 0 < n) (hν : 0 < ν) :
    effectiveDim A ν ≤ min (n : ℝ) (p : ℝ) := by
  refine le_min (effectiveDim_le_samples A hν.le) ?_
  rw [(effectiveDim_eq_sum_eigenvalues_and_singularValues A hn hν).2.1]
  have hnν : 0 < (n : ℝ) * ν := mul_pos (Nat.cast_pos.mpr hn) hν
  exact (Finset.sum_le_sum fun j _ ↦ (div_le_one (add_pos_of_nonneg_of_pos (sq_nonneg _)
    hnν)).mpr (le_add_of_nonneg_right hnν.le)).trans_eq (by simp)

/-- Strict positivity of `effectiveDim A ν` when `A ≠ 0`, `0 < n`, and `0 < ν`. -/
theorem effectiveDim_pos_of_ne_zero {A : Matrix (Fin n) (Fin p) ℝ} {ν : ℝ} (hA : A ≠ 0)
    (hn : 0 < n) (hν : 0 < ν) : 0 < effectiveDim A ν := by
  have hrow_exists : ∃ i : Fin n, A i ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (by ext i j; exact congrFun (hall i) j)
  obtain ⟨i₀, hi₀⟩ := hrow_exists
  have hpd := (posDef_transpose_mul_self_add_smul_one A (mul_pos (Nat.cast_pos.mpr hn) hν)).inv
  have hli_pos : 0 < ridgeLeverageScore A ν i₀ := by
    rw [ridgeLeverageScore_eq_inv hn hν i₀]
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hi₀
  exact lt_of_lt_of_le hli_pos
    (Finset.single_le_sum (fun i _ ↦ ridgeLeverageScore_nonneg A hν.le i) (Finset.mem_univ i₀))

private lemma div_add_mono_left {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + c) ≤ b / (b + c) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos ha hc) (add_pos_of_nonneg_of_pos (ha.trans hab) hc)]
  nlinarith

private lemma singularValues_diagonal_sqrt_mul_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {d : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i : Fin n, 0 ≤ d i ∧ d i ≤ B) (j : Fin p) :
    (toEuclideanLin (diagonal (fun i : Fin n ↦ Real.sqrt (d i)) * A)).singularValues j ^ 2 ≤
      B * (toEuclideanLin A).singularValues j ^ 2 := by
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i : Fin n ↦ Real.sqrt (d i)
  have hD_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖toEuclideanLin D y‖ ≤ Real.sqrt B * ‖y‖ := fun y ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg y)) two_ne_zero).mp <| by
      rw [mul_pow, Real.sq_sqrt hB, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show (toEuclideanLin D y) i = Real.sqrt (d i) * y i by
        simp [D, toLpLin_apply, mulVec_diagonal], mul_pow, Real.sq_sqrt (hd i).1]
      exact mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)
  have hcomp : toEuclideanLin (D * A) = toEuclideanLin D ∘ₗ toEuclideanLin A := by
    ext x i; simp [toLpLin_apply, mulVec_mulVec]
  have hσ_le := hcomp ▸ LinearMap.singularValues_comp_le (toEuclideanLin D) (toEuclideanLin A)
    hD_norm j
  exact (pow_le_pow_left₀ ((toEuclideanLin (D * A)).singularValues_nonneg j) hσ_le 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hB])

/-- Monotonicity of effective dimension under bounded diagonal scaling (`prop:hess_sim_glm`
lines 485–490): if `0 ≤ d i ≤ B` with `0 < B`, then `d_eff^ν(diag(√d) * A) ≤ d_eff^(ν / B)(A)`. -/
theorem effectiveDim_diag_mul_le (A : Matrix (Fin n) (Fin p) ℝ) {d : Fin n → ℝ} {ν B : ℝ}
    (hn : 0 < n) (hν : 0 < ν) (hB : 0 < B) (hd : ∀ i : Fin n, 0 ≤ d i ∧ d i ≤ B) :
    effectiveDim (diagonal (fun i : Fin n ↦ Real.sqrt (d i)) * A) ν ≤
      effectiveDim A (ν / B) := by
  have hnν : 0 < (n : ℝ) * ν := mul_pos (Nat.cast_pos.mpr hn) hν
  rw [(effectiveDim_eq_sum_eigenvalues_and_singularValues _ hn hν).2.1,
    (effectiveDim_eq_sum_eigenvalues_and_singularValues A hn (div_pos hν hB)).2.1]
  refine Finset.sum_le_sum fun j _ ↦ (div_add_mono_left hnν (sq_nonneg _)
    (singularValues_diagonal_sqrt_mul_le A hB.le hd j)).trans_eq ?_
  rw [show B * (toEuclideanLin A).singularValues j ^ 2 + (n : ℝ) * ν =
      B * ((toEuclideanLin A).singularValues j ^ 2 + (n : ℝ) * (ν / B)) by
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hB.ne']]
  exact mul_div_mul_left _ _ hB.ne'

/-- **Ridge leverage coherence** (`def:EffDimRLSCoh`, `eq:699`):
`χ^ν(A) = (n / d_eff^ν(A)) * l_∞^ν(A)`. -/
def ridgeLeverageCoherence (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) : ℝ :=
  ((n : ℝ) / effectiveDim A ν) * maxRidgeLeverageScore A ν
theorem ridgeLeverageCoherence_def (A : Matrix (Fin n) (Fin p) ℝ) (ν : ℝ) :
    ridgeLeverageCoherence A ν = ((n : ℝ) / effectiveDim A ν) * maxRidgeLeverageScore A ν := rfl
@[simp] theorem ridgeLeverageCoherence_zero_samples (A : Matrix (Fin 0) (Fin p) ℝ) (ν : ℝ) :
    ridgeLeverageCoherence A ν = 0 := by simp [ridgeLeverageCoherence]
@[simp] theorem ridgeLeverageCoherence_zero_mat (ν : ℝ) :
    ridgeLeverageCoherence (0 : Matrix (Fin n) (Fin p) ℝ) ν = 0 := by simp [ridgeLeverageCoherence]

/-- **Exact product cancellation** (`proofs_appendix.tex` line 107): whenever
`effectiveDim A ν ≠ 0`, `χ^ν(A) * d_eff^ν(A) = n * l_∞^ν(A)`. -/
theorem ridgeLeverageCoherence_mul_effectiveDim {A : Matrix (Fin n) (Fin p) ℝ} {ν : ℝ}
    (hd : effectiveDim A ν ≠ 0) :
    ridgeLeverageCoherence A ν * effectiveDim A ν = (n : ℝ) * maxRidgeLeverageScore A ν := by
  rw [ridgeLeverageCoherence_def]; field_simp [hd]

/-- **Lower bound `1 ≤ χ^ν(A)`** (`preconditioners.tex` line 739) for `A ≠ 0` and `0 < ν`. -/
theorem one_le_ridgeLeverageCoherence {A : Matrix (Fin n) (Fin p) ℝ} {ν : ℝ} (hA : A ≠ 0)
    (hν : 0 < ν) : 1 ≤ ridgeLeverageCoherence A ν := by
  have hn : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn0
    exact hA (Subsingleton.elim A 0)
  rw [ridgeLeverageCoherence_def, div_mul_eq_mul_div,
    one_le_div (effectiveDim_pos_of_ne_zero hA hn hν)]
  exact (Finset.sum_le_sum fun i _ ↦ ridgeLeverageScore_le_maxRidgeLeverageScore A ν i).trans_eq
    (by simp)

/-- Upper bound `χ^ν(A) ≤ n` for `0 ≤ ν`. -/
theorem ridgeLeverageCoherence_le_samples (A : Matrix (Fin n) (Fin p) ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    ridgeLeverageCoherence A ν ≤ n := by
  by_cases hn : 0 < n
  · by_cases hd : effectiveDim A ν = 0
    · simp [ridgeLeverageCoherence_def, hd]
    · have hd_pos : 0 < effectiveDim A ν := lt_of_le_of_ne (effectiveDim_nonneg A hν) (Ne.symm hd)
      have hmax_le : maxRidgeLeverageScore A ν ≤ effectiveDim A ν :=
        (maxRidgeLeverageScore_le_iff hn).mpr fun i ↦
          Finset.single_le_sum (fun j _ ↦ ridgeLeverageScore_nonneg A hν j) (Finset.mem_univ i)
      rw [ridgeLeverageCoherence_def, div_mul_eq_mul_div, div_le_iff₀ hd_pos]
      exact mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg n)
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp

end RidgeLeverageAndEffectiveDim

/-! ### 2. Effective Dimension Under Polynomial Spectral Decay (`lemma:EffDimBnd`) -/

section PolynomialDecay

/-- **Euler reflection improper integral** (`proofs_appendix.tex` line 96): for real `1 ≤ β`,
`∫ u in Ioi 0, (1 + u ^ (2 * β))⁻¹ = (π / (2 * β)) / sin (π / (2 * β))`. -/
theorem integral_inv_one_add_rpow_two_mul {β : ℝ} (hβ : 1 ≤ β) :
    ∫ u in Ioi (0 : ℝ), (1 + u ^ (2 * β))⁻¹ =
      (Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hmellin := TauCeti.integral_rpow_div_one_add_sq (div_pos one_pos hβ_pos)
    ((div_lt_iff₀ hβ_pos).mpr (by linarith))
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ (y ^ (1 / β - 1) / (1 + y ^ 2)) / β) hβ_pos
  have hpi : Real.pi / (2 * Real.sin (Real.pi * (1 / β) / 2)) / β =
      (Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β)) := by
    rw [show Real.pi * (1 / β) / 2 = Real.pi / (2 * β) by ring, div_div, div_div]; congr 1; ring
  rw [integral_div, hmellin, hpi] at hsub; rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hpow1 : u ^ (β - 1) * (u ^ β) ^ (1 / β - 1) = 1 := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu,
      show β - 1 + β * (1 / β - 1) = 0 by field_simp [hβ_pos.ne']; ring, Real.rpow_zero]
  have hpow2 : (u ^ β) ^ (2 : ℕ) = u ^ (2 * β) := by
    rw [← Real.rpow_natCast (u ^ β) 2, ← Real.rpow_mul hu.le]; congr 1; norm_num; ring
  rw [smul_eq_mul, hpow2, show β * u ^ (β - 1) * ((u ^ β) ^ (1 / β - 1) / (1 + u ^ (2 * β)) / β) =
      (u ^ (β - 1) * (u ^ β) ^ (1 / β - 1)) * (β / β) / (1 + u ^ (2 * β)) by ring,
    hpow1, div_self hβ_pos.ne', mul_one, one_div]

/-- **Effective dimension under polynomial spectral decay** (`lemma:EffDimBnd`). -/
theorem effectiveDim_glm_le_of_poly_decay {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p)) {ν B C β : ℝ}
    (hn : 0 < n) (hν : 0 < ν) (hB : 0 < B) (hC : 0 < C) (hβ : 1 ≤ β)
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i) ∧ φ'' i ((A *ᵥ w.ofLp) i) ≤ B)
    (hdecay : ∀ j : Fin p,
      B * (toEuclideanLin A).singularValues j ^ 2 ≤ C * ((j : ℕ) + 1 : ℝ) ^ (-(2 * β))) :
    effectiveDim (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) ν ≤
      ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
        (C / ((n : ℝ) * ν)) ^ ((2 * β)⁻¹) := by
  set M : Matrix (Fin n) (Fin p) ℝ :=
    diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
  have hnν : 0 < (n : ℝ) * ν := mul_pos (Nat.cast_pos.mpr hn) hν
  have hβ_pos : 0 < 2 * β := by linarith
  set a : ℝ := (C / ((n : ℝ) * ν)) ^ ((2 * β)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hC hnν) _
  have ha_pow : a ^ (2 * β) = C / ((n : ℝ) * ν) := by
    dsimp only [a]; rw [← Real.rpow_mul (div_nonneg hC.le hnν.le), inv_mul_cancel₀ hβ_pos.ne',
      Real.rpow_one]
  set g : ℝ → ℝ := fun x ↦ (1 + (x / a) ^ (2 * β))⁻¹
  have hterm_le : ∀ j : Fin p, (toEuclideanLin M).singularValues j ^ 2 /
      ((toEuclideanLin M).singularValues j ^ 2 + (n : ℝ) * ν) ≤ g ((j : ℕ) + 1 : ℝ) := fun j ↦ by
    have hj_pos : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    refine (div_add_mono_left hnν (sq_nonneg _)
      ((singularValues_diagonal_sqrt_mul_le A hB.le hφ'' j).trans (hdecay j))).trans_eq ?_
    dsimp only [g]; rw [Real.div_rpow hj_pos.le ha_pos.le, ha_pow, Real.rpow_neg hj_pos.le]
    have hpow_pos : 0 < ((j : ℕ) + 1 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos hj_pos _
    field_simp [hC.ne', hnν.ne', hpow_pos.ne']
  have hg_anti : AntitoneOn g (Set.Icc 0 (p : ℝ)) := fun x hx y _ hxy ↦ by
    dsimp only [g]; have hx_nn : 0 ≤ x / a := div_nonneg hx.1 ha_pos.le
    exact inv_anti₀ (by linarith [Real.rpow_nonneg hx_nn (2 * β)])
      (by linarith [Real.rpow_le_rpow hx_nn (div_le_div_of_nonneg_right hxy ha_pos.le) hβ_pos.le])
  have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ inv_nonneg.mpr
    (by linarith [Real.rpow_nonneg (div_nonneg (Set.mem_Ioi.mp ht).le ha_pos.le) (2 * β)])
  have hint_eval : ∫ x in Set.Ioi (0 : ℝ), g x =
      ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) * a := by
    have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (1 + u ^ (2 * β))⁻¹) 0 (inv_pos.mpr ha_pos)
    simp only [mul_zero, inv_inv, smul_eq_mul, integral_inv_one_add_rpow_two_mul hβ] at hsub
    rw [show g = fun x : ℝ ↦ (1 + (a⁻¹ * x) ^ (2 * β))⁻¹ from
      funext fun x ↦ by dsimp only [g]; rw [div_eq_inv_mul], hsub, mul_comm]
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero; rw [hint_eval]
    have hsin : 0 < Real.sin (Real.pi / (2 * β)) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos hβ_pos) ((div_lt_iff₀ hβ_pos).mpr (by nlinarith [Real.pi_pos]))
    positivity
  calc effectiveDim M ν
      = ∑ j : Fin p, (toEuclideanLin M).singularValues j ^ 2 /
          ((toEuclideanLin M).singularValues j ^ 2 + (n : ℝ) * ν) :=
        (effectiveDim_eq_sum_eigenvalues_and_singularValues M hn hν).2.1
    _ ≤ ∑ k ∈ Finset.range p, g ((k + 1 : ℕ) : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ)) p]
        exact Finset.sum_le_sum fun j _ ↦ by simpa [Nat.cast_add, Nat.cast_one] using hterm_le j
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), g x := hg_anti.sum_range_le_integral hg_int hg_nonneg
    _ = ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) * a := hint_eval

/-- **`O(√n)` corollary under `C / (n * ν) ≤ K * n`** (`lemma:EffDimBnd` lines 724–727). -/
theorem effectiveDim_glm_le_sqrt_samples {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p)) {ν B C β K : ℝ}
    (hn : 0 < n) (hν : 0 < ν) (hB : 0 < B) (hC : 0 < C) (hβ : 1 ≤ β) (hK : 0 < K)
    (hKn1 : 1 ≤ K * n) (hratio : C / ((n : ℝ) * ν) ≤ K * n)
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i) ∧ φ'' i ((A *ᵥ w.ofLp) i) ≤ B)
    (hdecay : ∀ j : Fin p,
      B * (toEuclideanLin A).singularValues j ^ 2 ≤ C * ((j : ℕ) + 1 : ℝ) ^ (-(2 * β))) :
    effectiveDim (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) ν ≤
      ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) * Real.sqrt K * Real.sqrt n := by
  have hnν : 0 < (n : ℝ) * ν := mul_pos (Nat.cast_pos.mpr hn) hν
  have hβ_pos : 0 < 2 * β := by linarith
  have hpow_le : (C / ((n : ℝ) * ν)) ^ ((2 * β)⁻¹) ≤ Real.sqrt K * Real.sqrt n :=
    calc (C / ((n : ℝ) * ν)) ^ ((2 * β)⁻¹) ≤ (K * n) ^ ((2 * β)⁻¹) :=
          Real.rpow_le_rpow (div_nonneg hC.le hnν.le) hratio (inv_nonneg.mpr hβ_pos.le)
      _ ≤ (K * n) ^ ((2 : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_le hKn1 (inv_anti₀ zero_lt_two (by linarith))
      _ = Real.sqrt K * Real.sqrt n := by rw [← Real.sqrt_mul hK.le n, Real.sqrt_eq_rpow, one_div]
  have hsin : 0 < Real.sin (Real.pi / (2 * β)) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hβ_pos) ((div_lt_iff₀ hβ_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpref_nonneg : 0 ≤ (Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β)) := by positivity
  exact ((effectiveDim_glm_le_of_poly_decay A w hn hν hB hC hβ hφ'' hdecay).trans
    (mul_le_mul_of_nonneg_left hpow_le hpref_nonneg)).trans_eq (mul_assoc _ _ _).symm

end PolynomialDecay

/-! ### 3. Effective Dimension vs. Maximum Condition Number for GLMs (`lem:deff_vs_kappa`) -/

section DeffVsKappa

/-- **Effective dimension vs. `κ_max` for GLMs** (`lem:deff_vs_kappa`). -/
theorem ridgeLeverageCoherence_mul_effectiveDim_glm_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p)) {ν L_max : ℝ} (hn : 0 < n) (hν : 0 < ν)
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (hL : ∀ i : Fin n, φ'' i ((A *ᵥ w.ofLp) i) * ‖WithLp.toLp 2 (A i)‖ ^ 2 ≤ L_max) :
    let M : Matrix (Fin n) (Fin p) ℝ :=
      diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
    ridgeLeverageCoherence M ν * effectiveDim M ν ≤ L_max / ν := by
  intro M
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnν : 0 < (n : ℝ) * ν := mul_pos hn_pos hν
  have hL_nonneg : 0 ≤ L_max := (mul_nonneg (hφ'' ⟨0, hn⟩) (sq_nonneg _)).trans (hL ⟨0, hn⟩)
  by_cases hd0 : effectiveDim M ν = 0
  · rw [hd0, mul_zero]; exact div_nonneg hL_nonneg hν.le
  · rw [ridgeLeverageCoherence_mul_effectiveDim hd0]
    have hrow_le : ∀ i : Fin n, ridgeLeverageScore M ν i ≤ L_max / ((n : ℝ) * ν) := fun i ↦ by
      rw [ridgeLeverageScore_eq_inv hn hν i]
      set G : Matrix (Fin p) (Fin p) ℝ := Mᵀ * M + ((n : ℝ) * ν) • 1
      have hG_lo : ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ G := by
        rw [Matrix.le_iff, show G - ((n : ℝ) * ν) • 1 = Mᵀ * M from add_sub_cancel_right _ _]
        simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
      have hinv_le : G⁻¹ ≤ ((n : ℝ) * ν)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        rw [← show (((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = ((n : ℝ) * ν)⁻¹ • 1 by
          simpa only [inv_one] using inv_smul_posDef_real (PosDef.one (n := Fin p) (R := ℝ)) hnν]
        exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hnν).inv_le_inv hG_lo
      have hquad_le :
          dotProduct (M i) (G⁻¹ *ᵥ M i) ≤ ((n : ℝ) * ν)⁻¹ * dotProduct (M i) (M i) := by
        have hq := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg (M i)
        rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] at hq
      have hMi_norm : dotProduct (M i) (M i) =
          φ'' i ((A *ᵥ w.ofLp) i) * ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show M i j = Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i)) * A i j by simp [M, diagonal_mul],
          show (WithLp.toLp 2 (A i)) j = A i j from rfl, mul_mul_mul_comm,
          Real.mul_self_sqrt (hφ'' i), sq]
      exact (hquad_le.trans_eq (by rw [hMi_norm, inv_mul_eq_div])).trans
        (div_le_div_of_nonneg_right (hL i) hnν.le)
    exact (mul_le_mul_of_nonneg_left ((maxRidgeLeverageScore_le_iff hn).mpr hrow_le)
      hn_pos.le).trans_eq (by field_simp [hn_pos.ne', hν.ne'])

end DeffVsKappa

/-! ### 4. Erratum Counterexample for Unlowerbounded ν = O(1/n) -/

section ErratumCounterexample

private lemma singularValues_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ}
    (hd_nn : ∀ k : Fin n, 0 ≤ d k) (hd_anti : Antitone d) (j : Fin n) :
    ((diagonal d).toEuclideanLin).singularValues j = d j := by
  have hnorm (k : Fin n) : ‖d k‖ = d k := Real.norm_of_nonneg (hd_nn k)
  have hanti : Antitone fun k : Fin n ↦ ‖d k‖ := fun a b hab ↦ by
    dsimp only; rw [hnorm a, hnorm b]; exact hd_anti hab
  simpa only [toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply, hnorm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d (Equiv.refl _)
      hanti j

/-- **Compiled-source erratum counterexample** (`preconditioners.tex`,
lines 724–727): without a lower bound `ν = Ω(1 / n)`, choosing `0 < ν ≤ 1 / n` allows
`d_eff^ν(Aᵀ Φ''(A w) A)` to exceed `K * √n` for every `K > 0`, even with `σ_j(A) = (j + 1)⁻¹`
(`β = 1`, `B = C = 1`). -/
theorem lemmaEffDimBnd_counterexample :
    ∀ K : ℝ, 0 < K →
      ∃ (n : ℕ), 0 < n ∧ ∃ (A : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ),
        0 < ν ∧ ν ≤ (n : ℝ)⁻¹ ∧
          (∀ j : Fin n, 1 * (A.toEuclideanLin).singularValues j ^ 2 ≤
            1 * ((j : ℕ) + 1 : ℝ) ^ (-(2 : ℝ) * 1)) ∧
          K * Real.sqrt n < effectiveDim (diagonal (fun _ ↦ Real.sqrt (1 : ℝ)) * A) ν := by
  intro K hK
  let n : ℕ := Nat.ceil (4 * K ^ 2) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let d : Fin n → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ)⁻¹
  let A : Matrix (Fin n) (Fin n) ℝ := diagonal d
  let ν : ℝ := ((n : ℝ) ^ 3)⁻¹
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hν_le : ν ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (le_self_pow₀ hn_ge (by decide))
  have hσ : ∀ j : Fin n, (A.toEuclideanLin).singularValues j = d j :=
    singularValues_diagonal_of_antitone (fun k ↦ by dsimp only [d]; positivity)
      fun a b hab ↦ inv_anti₀ (by positivity) (by gcongr; exact hab)
  have hdecay : ∀ j : Fin n,
      1 * (A.toEuclideanLin).singularValues j ^ 2 ≤ 1 * ((j : ℕ) + 1 : ℝ) ^ (-(2 : ℝ) * 1) := by
    intro j; have hj_pos : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    rw [hσ j, one_mul, one_mul, show -(2 : ℝ) * 1 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hj_pos.le, Real.rpow_natCast, inv_pow]
  have hdeff_ge : (n : ℝ) / 2 ≤ effectiveDim (diagonal (fun _ ↦ Real.sqrt (1 : ℝ)) * A) ν := by
    rw [show diagonal (fun _ : Fin n ↦ Real.sqrt (1 : ℝ)) * A = A by simp,
      (effectiveDim_eq_sum_eigenvalues_and_singularValues A hn hν_pos).2.1]
    refine (by simp [div_eq_mul_inv] : (n : ℝ) / 2 = ∑ _j : Fin n, (1 / 2 : ℝ)).trans_le
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj_le_n : ((j : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast j.isLt
    have hlo : ((n : ℝ) ^ 2)⁻¹ ≤ (A.toEuclideanLin).singularValues j ^ 2 := by
      rw [hσ j]; dsimp only [d]; rw [inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hj_le_n 2)
    have hhalf : (1 / 2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ / (((n : ℝ) ^ 2)⁻¹ + (n : ℝ) * ν) := by
      dsimp only [ν]; field_simp [hn_pos.ne']; norm_num
    exact hhalf ▸ div_add_mono_left (mul_pos hn_pos hν_pos) (by positivity) hlo
  have hlt_n : 4 * K ^ 2 < n :=
    (Nat.le_ceil _).trans_lt (by dsimp only [n]; push_cast; exact lt_add_one _)
  have h2K_lt : 2 * K < Real.sqrt n :=
    Real.lt_sqrt_of_sq_lt (by linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
  have hK_lt : K * Real.sqrt n < (n : ℝ) / 2 := by
    nlinarith [Real.sqrt_pos.mpr hn_pos, Real.mul_self_sqrt hn_pos.le]
  exact ⟨n, hn, A, ν, hν_pos, hν_le, hdecay, hK_lt.trans_le hdeff_ge⟩

end ErratumCounterexample

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` witness** verifying `effectiveDim`, `ridgeLeverageCoherence`, the
polynomial-decay `O(√n)` bound (`effectiveDim_glm_le_sqrt_samples`), and the `κ_max` domination
bound (`ridgeLeverageCoherence_mul_effectiveDim_glm_le`) on
`A = diag(2, 1) : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_effective_dim_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
      effectiveDim A (1 / 2) = 13 / 10 ∧
        1 ≤ ridgeLeverageCoherence A (1 / 2) ∧
        effectiveDim A (1 / 2) ≤
          ((Real.pi / (2 * (1 : ℝ))) / Real.sin (Real.pi / (2 * 1))) *
            Real.sqrt 2 * Real.sqrt 2 ∧
        ridgeLeverageCoherence A (1 / 2) * effectiveDim A (1 / 2) ≤ 4 / (1 / 2) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hdeff : effectiveDim A (1 / 2) = 13 / 10 := by
    have hG_inv :
        (Aᵀ * A + (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
          diagonal ![1 / 5, 1 / 2] := by
      apply inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, diagonal_mul_diagonal] <;> norm_num
    rw [effectiveDim_def, Fin.sum_univ_two, ridgeLeverageScore_eq_inv (by decide) (by norm_num) 0,
      ridgeLeverageScore_eq_inv (by decide) (by norm_num) 1, hG_inv]
    norm_num [A, dotProduct, mulVec, Fin.sum_univ_two]
  have hM_eq : diagonal (fun _ : Fin 2 ↦ Real.sqrt (1 : ℝ)) * A = A := by simp
  have hσ : ∀ j : Fin 2, (A.toEuclideanLin).singularValues j = (![2, 1] : Fin 2 → ℝ) j :=
    singularValues_diagonal_of_antitone (fun k ↦ by fin_cases k <;> norm_num)
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
  have hpoly := effectiveDim_glm_le_sqrt_samples A (φ'' := fun _ _ ↦ 1) 0 (ν := 1 / 2) (B := 1)
    (C := 4) (β := 1) (K := 2) (by decide) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (fun j ↦ by rw [hσ j]; fin_cases j <;> simp <;> norm_num)
  have hcoh_bnd := ridgeLeverageCoherence_mul_effectiveDim_glm_le A (φ'' := fun _ _ ↦ 1) 0
    (ν := 1 / 2) (L_max := 4) (by decide) (by norm_num) (fun _ ↦ zero_le_one) fun i ↦ by
      rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [A]; norm_num
  exact ⟨hdeff, one_le_ridgeLeverageCoherence
      (fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00) (by norm_num),
    by simpa [hM_eq] using hpoly, by simpa [hM_eq] using hcoh_bnd⟩

end Witnesses

end Papers.arxiv_2309_02014
