module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.OperatorDefs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.VariationOfParams

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Algebraic Multiplicity and Vanishing Order of the Characteristic Function

Equivalence between the operator-theoretic algebraic multiplicity `algebraicMultiplicity q a α β μ`
(dimension of the generalized Jordan root subspace `rootSubspace q a α β μ`) and the analytic
vanishing order `analyticOrderNatAt (charFun q a α β) μ` in Lean with standard Lean axioms for
Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville operators with frozen
argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Finite-dimensionality and stabilization of root subspaces**:
  `Papers.arxiv_2304_02090.finiteDimensional_rootSubspaceStep`,
  `Papers.arxiv_2304_02090.rootSubspace_eq_step`,
  `Papers.arxiv_2304_02090.finiteDimensional_rootSubspace`.
* **Multiplicity–order identity**:
  `Papers.arxiv_2304_02090.algebraicMultiplicity_eq_analyticOrderNatAt`,
  `Papers.arxiv_2304_02090.algebraicMultiplicity_pos_iff_isEigenvalue`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1 (`lines 75–85`): identification of the spectrum of $\mathcal{B}_{a,\alpha,\beta}(q)$
    counted with algebraic multiplicity as the zeros of $\Delta(\lambda)$
    counted with multiplicity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Sequential continuity cancellation and `dslope` for entire functions -/

private lemma eq_of_eq_off_point {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) (μ₀ : ℂ)
    (h : ∀ μ : ℂ, μ ≠ μ₀ → f μ = g μ) : f = g := by
  ext μ
  by_cases hμ : μ = μ₀
  · subst hμ
    let seq : ℕ → ℂ := fun n ↦ μ + (((n + 1 : ℕ) : ℝ) : ℂ)⁻¹
    have hseq_ne : ∀ n : ℕ, seq n ≠ μ := fun n h0 ↦ by
      have hsub : (((n + 1 : ℕ) : ℝ) : ℂ)⁻¹ = 0 := by
        simpa [seq] using sub_eq_zero.mpr h0
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hsub
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht : Tendsto seq atTop (𝓝 μ) := by
      simpa [seq] using (tendsto_const_nhds (x := μ)).add
        ((Complex.continuous_ofReal.tendsto 0).comp hinv)
    exact tendsto_nhds_unique ((hf.tendsto μ).comp ht)
      (Tendsto.congr (fun n ↦ (h (seq n) (hseq_ne n)).symm) ((hg.tendsto μ).comp ht))
  · exact h μ hμ

private lemma cancel_sub_smul_entire {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) (μ₀ : ℂ)
    (h : ∀ μ : ℂ, (μ - μ₀) • f μ = (μ - μ₀) • g μ) : f = g :=
  eq_of_eq_off_point hf hg μ₀ fun μ hμ ↦ by
    have hne : μ - μ₀ ≠ 0 := sub_ne_zero.mpr hμ
    have h1 := congrArg (fun w ↦ (μ - μ₀)⁻¹ • w) (h μ)
    simpa [inv_smul_smul₀ hne] using h1

private lemma differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (μ₀ : ℂ) :
    Differentiable ℂ (dslope f μ₀) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
    differentiableOn_univ]
  exact hf

private lemma differentiable_mulVec {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, Differentiable ℂ (fun μ ↦ M μ i j)) {f : ℂ → Fin 2 → ℂ}
    (hf : ∀ i, Differentiable ℂ (fun μ ↦ f μ i)) (i : Fin 2) :
    Differentiable ℂ (fun μ ↦ (M μ).mulVec (f μ) i) := by
  have heq : (fun μ ↦ (M μ).mulVec (f μ) i) =
      fun μ ↦ M μ i 0 * f μ 0 + M μ i 1 * f μ 1 := by
    ext μ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact ((hM i 0).mul (hf 0)).add ((hM i 1).mul (hf 1))

private lemma differentiable_det_fin_two {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, Differentiable ℂ (fun μ ↦ M μ i j)) :
    Differentiable ℂ (fun μ ↦ (M μ).det) := by
  have heq : (fun μ ↦ (M μ).det) = fun μ ↦ M μ 0 0 * M μ 1 1 - M μ 0 1 * M μ 1 0 := by
    ext μ; exact Matrix.det_fin_two (M μ)
  rw [heq]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

/-! ### 2. Polynomial vector kernel `matrixPolyKer` and dimension induction -/

private def polyEval (μ₀ : ℂ) : ∀ {k : ℕ}, (Fin k → Fin 2 → ℂ) → ℂ → Fin 2 → ℂ
  | 0, _, _ => 0
  | _ + 1, v, μ => v 0 + (μ - μ₀) • polyEval μ₀ (fun j ↦ v j.succ) μ

private lemma polyEval_zero_len (μ₀ : ℂ) (v : Fin 0 → Fin 2 → ℂ) (μ : ℂ) :
    polyEval μ₀ v μ = 0 := rfl

private lemma polyEval_succ_len (μ₀ : ℂ) {k : ℕ} (v : Fin (k + 1) → Fin 2 → ℂ) (μ : ℂ) :
    polyEval μ₀ v μ = v 0 + (μ - μ₀) • polyEval μ₀ (fun j ↦ v j.succ) μ := rfl

private lemma polyEval_at_base (μ₀ : ℂ) {k : ℕ} (v : Fin (k + 1) → Fin 2 → ℂ) :
    polyEval μ₀ v μ₀ = v 0 := by
  rw [polyEval_succ_len, sub_self, zero_smul, add_zero]

private lemma polyEval_add (μ₀ : ℂ) : ∀ {k : ℕ} (v₁ v₂ : Fin k → Fin 2 → ℂ) (μ : ℂ),
    polyEval μ₀ (v₁ + v₂) μ = polyEval μ₀ v₁ μ + polyEval μ₀ v₂ μ
  | 0, _, _, _ => by simp [polyEval]
  | k + 1, v₁, v₂, μ => by
    simp only [polyEval_succ_len, Pi.add_apply]
    rw [show (fun j : Fin k ↦ v₁ j.succ + v₂ j.succ) =
        (fun j ↦ v₁ j.succ) + (fun j ↦ v₂ j.succ) from rfl,
      polyEval_add μ₀ _ _ μ, smul_add]
    abel

private lemma polyEval_smul (μ₀ : ℂ) : ∀ {k : ℕ} (c : ℂ) (v : Fin k → Fin 2 → ℂ) (μ : ℂ),
    polyEval μ₀ (c • v) μ = c • polyEval μ₀ v μ
  | 0, _, _, _ => by simp [polyEval]
  | k + 1, c, v, μ => by
    simp only [polyEval_succ_len, Pi.smul_apply]
    rw [show (fun j : Fin k ↦ c • v j.succ) = c • (fun j ↦ v j.succ) from rfl,
      polyEval_smul μ₀ c _ μ, smul_add, smul_comm (μ - μ₀) c]

private lemma polyEval_zero_vec (μ₀ : ℂ) : ∀ {k : ℕ} (μ : ℂ),
    polyEval μ₀ (0 : Fin k → Fin 2 → ℂ) μ = 0
  | 0, _ => rfl
  | k + 1, μ => by
    rw [polyEval_succ_len]
    change 0 + (μ - μ₀) • polyEval μ₀ (0 : Fin k → Fin 2 → ℂ) μ = 0
    rw [polyEval_zero_vec μ₀ μ, smul_zero, add_zero]

private lemma polyEval_mulVec (μ₀ : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ {k : ℕ} (v : Fin k → Fin 2 → ℂ) (μ : ℂ),
      polyEval μ₀ (fun j ↦ Q.mulVec (v j)) μ = Q.mulVec (polyEval μ₀ v μ)
  | 0, _, _ => by simp [polyEval]
  | k + 1, v, μ => by
    rw [polyEval_succ_len, polyEval_succ_len, Matrix.mulVec_add, Matrix.mulVec_smul,
      polyEval_mulVec μ₀ Q (fun j : Fin k ↦ v j.succ) μ]

private lemma polyEval_eq_sum_range (μ₀ : ℂ) : ∀ {k : ℕ} (v : Fin k → Fin 2 → ℂ) (μ : ℂ),
    polyEval μ₀ v μ =
      ∑ j ∈ Finset.range k, (μ - μ₀) ^ j • (if hj : j < k then v ⟨j, hj⟩ else 0)
  | 0, _, _ => by simp [polyEval]
  | k + 1, v, μ => by
    rw [polyEval_succ_len, polyEval_eq_sum_range μ₀ (fun j ↦ v j.succ) μ, Finset.sum_range_succ',
      Finset.smul_sum]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, pow_zero, one_smul, Fin.zero_eta]
    rw [add_comm (v 0)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hjk1 : j + 1 < k + 1 := Nat.succ_lt_succ hjk
    simp only [hjk, hjk1, ↓reduceDIte, smul_smul, pow_succ']
    rfl

private lemma polyEval_split_last (μ₀ : ℂ) : ∀ {m : ℕ} (v : Fin (m + 1) → Fin 2 → ℂ) (μ : ℂ),
    polyEval μ₀ v μ =
      polyEval μ₀ (fun j : Fin m ↦ v j.castSucc) μ + (μ - μ₀) ^ m • v (Fin.last m)
  | 0, v, μ => by
    simp only [polyEval_succ_len, polyEval_zero_len, smul_zero, add_zero, zero_add, pow_zero,
      one_smul]
    rfl
  | m + 1, v, μ => by
    rw [polyEval_succ_len μ₀ v, polyEval_succ_len μ₀ (fun j : Fin (m + 1) ↦ v j.castSucc),
      polyEval_split_last μ₀ (fun j : Fin (m + 1) ↦ v j.succ) μ]
    simp only [Fin.castSucc_zero, Fin.succ_last, smul_add, smul_smul, ← pow_succ', add_assoc]
    rfl

private lemma polyEval_fst_eq (μ₀ : ℂ) : ∀ {k : ℕ} (v : Fin k → Fin 2 → ℂ) (w : Fin k → Fin 2 → ℂ),
    (∀ j, v j 0 = w j 0) → ∀ μ : ℂ, polyEval μ₀ v μ 0 = polyEval μ₀ w μ 0
  | 0, _, _, _, _ => rfl
  | k + 1, v, w, h, μ => by
    simp only [polyEval_succ_len, Pi.add_apply, Pi.smul_apply, h 0]
    rw [polyEval_fst_eq μ₀ (fun j : Fin k ↦ v j.succ) (fun j : Fin k ↦ w j.succ)
      (fun j ↦ h j.succ) μ]

private lemma polyEval_snd_eq (μ₀ : ℂ) : ∀ {k : ℕ} (v : Fin k → Fin 2 → ℂ) (w : Fin k → Fin 2 → ℂ),
    (∀ j, v j 1 = w j 1) → ∀ μ : ℂ, polyEval μ₀ v μ 1 = polyEval μ₀ w μ 1
  | 0, _, _, _, _ => rfl
  | k + 1, v, w, h, μ => by
    simp only [polyEval_succ_len, Pi.add_apply, Pi.smul_apply, h 0]
    rw [polyEval_snd_eq μ₀ (fun j : Fin k ↦ v j.succ) (fun j : Fin k ↦ w j.succ)
      (fun j ↦ h j.succ) μ]

private lemma differentiable_polyEval (μ₀ : ℂ) : ∀ {k : ℕ} (v : Fin k → Fin 2 → ℂ) (i : Fin 2),
    Differentiable ℂ (fun μ ↦ polyEval μ₀ v μ i)
  | 0, _, _ => differentiable_const 0
  | k + 1, v, i => by
    have ih := differentiable_polyEval μ₀ (fun j : Fin k ↦ v j.succ) i
    have heq : (fun μ ↦ polyEval μ₀ v μ i) =
        fun μ ↦ v 0 i + (μ - μ₀) * polyEval μ₀ (fun j ↦ v j.succ) μ i := funext fun _ ↦ rfl
    rw [heq]; fun_prop

private noncomputable def matrixPolyKer (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (μ₀ : ℂ) (k : ℕ) :
    Submodule ℂ (Fin k → Fin 2 → ℂ) where
  carrier := {v | ∃ u : ℂ → Fin 2 → ℂ, (∀ i, Differentiable ℂ (fun μ ↦ u μ i)) ∧
    ∀ μ : ℂ, (M μ).mulVec (polyEval μ₀ v μ) = (μ - μ₀) ^ k • u μ}
  zero_mem' := ⟨0, fun _ ↦ differentiable_const 0, fun μ ↦ by
    rw [polyEval_zero_vec, Matrix.mulVec_zero, Pi.zero_apply, smul_zero]⟩
  add_mem' := fun {v₁ v₂} ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩ ↦
    ⟨u₁ + u₂, fun i ↦ (hu₁ i).add (hu₂ i), fun μ ↦ by
      rw [polyEval_add, Matrix.mulVec_add, h₁ μ, h₂ μ, Pi.add_apply, smul_add]⟩
  smul_mem' := fun c {v} ⟨u, hu, h⟩ ↦
    ⟨c • u, fun i ↦ (hu i).const_mul c, fun μ ↦ by
      rw [polyEval_smul, Matrix.mulVec_smul, h μ, Pi.smul_apply, smul_comm]⟩

private lemma finrank_matrixPolyKer_eq_zero_of_det_ne_zero {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {μ₀ : ℂ} (hM : ∀ i j, Differentiable ℂ (fun μ ↦ M μ i j)) (hdet0 : (M μ₀).det ≠ 0) (k : ℕ) :
    Module.finrank ℂ (matrixPolyKer M μ₀ k) = 0 := by
  suffices hbot : matrixPolyKer M μ₀ k = ⊥ by rw [hbot, finrank_bot]
  rw [Submodule.eq_bot_iff]
  induction k with
  | zero => intro v _; exact Subsingleton.elim v 0
  | succ k ih =>
    intro v ⟨u, hu, heq⟩
    have hv0 : v 0 = 0 := by
      have h0 := heq μ₀
      rw [polyEval_at_base, sub_self, pow_succ, mul_zero, zero_smul] at h0
      have hadj := congrArg (M μ₀).adjugate.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hadj
      exact (smul_eq_zero.mp hadj).resolve_left hdet0
    have htail : (fun j : Fin k ↦ v j.succ) ∈ matrixPolyKer M μ₀ k := by
      refine ⟨u, hu, ?_⟩
      have h1 : ∀ μ : ℂ, (μ - μ₀) • (M μ).mulVec (polyEval μ₀ (fun j ↦ v j.succ) μ) =
          (μ - μ₀) • ((μ - μ₀) ^ k • u μ) := fun μ ↦ by
        have hm := heq μ
        rw [polyEval_succ_len, hv0, zero_add, Matrix.mulVec_smul, pow_succ', mul_smul] at hm
        exact hm
      have hcL : Continuous (fun μ : ℂ ↦ (M μ).mulVec (polyEval μ₀ (fun j ↦ v j.succ) μ)) :=
        continuous_pi fun i ↦ (differentiable_mulVec hM (differentiable_polyEval μ₀ _) i).continuous
      have hcR : Continuous (fun μ : ℂ ↦ (μ - μ₀) ^ k • u μ) :=
        continuous_pi fun i ↦ (((differentiable_id.sub (differentiable_const μ₀)).pow k).mul
          (hu i)).continuous
      exact congrFun (cancel_sub_smul_entire hcL hcR μ₀ h1)
    have htail0 := ih _ htail
    ext j i
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [hv0]
    · exact congrFun (congrFun htail0 j') i

private def snocVec {m : ℕ} (w : Fin m → Fin 2 → ℂ) (x : Fin 2 → ℂ) (j : Fin (m + 1)) :
    Fin 2 → ℂ :=
  if hj : j.1 < m then w ⟨j.1, hj⟩ else x

private lemma snocVec_castSucc {m : ℕ} (w : Fin m → Fin 2 → ℂ) (x : Fin 2 → ℂ) (j : Fin m) :
    snocVec w x j.castSucc = w j := by
  simp [snocVec, j.isLt]

private lemma snocVec_last {m : ℕ} (w : Fin m → Fin 2 → ℂ) (x : Fin 2 → ℂ) :
    snocVec w x (Fin.last m) = x := by
  simp [snocVec]

private lemma snocVec_eta {m : ℕ} (v : Fin (m + 1) → Fin 2 → ℂ) :
    snocVec (fun j ↦ v j.castSucc) (v (Fin.last m)) = v := by
  ext j i
  by_cases hj : j.1 < m
  · simp only [snocVec, hj, ↓reduceDIte]
    rw [show (⟨j.1, hj⟩ : Fin m).castSucc = j from Fin.ext rfl]
  · have hjm : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hjm; simp [snocVec]

private noncomputable def matrixPolyKerEquivZero {M M₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {μ₀ : ℂ}
    (hM₁ : ∀ i j, Differentiable ℂ (fun μ ↦ M₁ μ i j))
    (hrel : ∀ μ : ℂ, M μ = (μ - μ₀) • M₁ μ) (m : ℕ) :
    matrixPolyKer M μ₀ (m + 1) ≃ₗ[ℂ] (matrixPolyKer M₁ μ₀ m × (Fin 2 → ℂ)) where
  toFun v :=
    (⟨fun j : Fin m ↦ v.1 j.castSucc, by
      obtain ⟨u, hu, heq⟩ := v.2
      refine ⟨fun μ ↦ u μ - (M₁ μ).mulVec (v.1 (Fin.last m)),
        fun i ↦ (hu i).sub (differentiable_mulVec hM₁
          (fun k ↦ differentiable_const (v.1 (Fin.last m) k)) i), ?_⟩
      have h1 : ∀ μ : ℂ,
          (μ - μ₀) • (M₁ μ).mulVec (polyEval μ₀ (fun j : Fin m ↦ v.1 j.castSucc) μ) =
            (μ - μ₀) • ((μ - μ₀) ^ m • (u μ - (M₁ μ).mulVec (v.1 (Fin.last m)))) := fun μ ↦ by
        have hm := heq μ
        rw [hrel μ, polyEval_split_last μ₀ v.1 μ, Matrix.smul_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, smul_add, pow_succ', mul_smul] at hm
        rw [smul_sub, smul_sub, eq_sub_of_add_eq hm]
      have hcL : Continuous (fun μ : ℂ ↦
          (M₁ μ).mulVec (polyEval μ₀ (fun j : Fin m ↦ v.1 j.castSucc) μ)) :=
        continuous_pi fun i ↦
          (differentiable_mulVec hM₁ (differentiable_polyEval μ₀ _) i).continuous
      have hcR : Continuous (fun μ : ℂ ↦
          (μ - μ₀) ^ m • (u μ - (M₁ μ).mulVec (v.1 (Fin.last m)))) :=
        continuous_pi fun i ↦ (((differentiable_id.sub (differentiable_const μ₀)).pow m).mul
          ((hu i).sub (differentiable_mulVec hM₁
            (fun k ↦ differentiable_const (v.1 (Fin.last m) k)) i))).continuous
      exact congrFun (cancel_sub_smul_entire hcL hcR μ₀ h1)⟩,
      v.1 (Fin.last m))
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun p :=
    ⟨snocVec p.1.1 p.2, by
      obtain ⟨u₁, hu₁, heq₁⟩ := p.1.2
      refine ⟨fun μ ↦ u₁ μ + (M₁ μ).mulVec p.2,
        fun i ↦ (hu₁ i).add (differentiable_mulVec hM₁ (fun k ↦ differentiable_const (p.2 k)) i),
        fun μ ↦ ?_⟩
      rw [hrel μ, polyEval_split_last, show (fun j : Fin m ↦ snocVec p.1.1 p.2 j.castSucc) = p.1.1
          from funext (snocVec_castSucc p.1.1 p.2), snocVec_last, Matrix.smul_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, heq₁ μ, smul_add, smul_add, smul_smul,
        smul_smul, ← pow_succ']⟩
  left_inv v := Subtype.ext (snocVec_eta v.1)
  right_inv p := by
    ext1
    · ext j i; exact congrFun (snocVec_castSucc p.1.1 p.2 j) i
    · exact snocVec_last p.1.1 p.2

private noncomputable def matrixPolyKerMulRight {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {μ₀ : ℂ}
    {Q Qinv : Matrix (Fin 2) (Fin 2) ℂ} (hQQ : Q * Qinv = 1) (hQinvQ : Qinv * Q = 1) (k : ℕ) :
    matrixPolyKer (fun μ ↦ M μ * Q) μ₀ k ≃ₗ[ℂ] matrixPolyKer M μ₀ k where
  toFun v :=
    ⟨fun j ↦ Q.mulVec (v.1 j), by
      obtain ⟨u, hu, heq⟩ := v.2
      refine ⟨u, hu, fun μ ↦ ?_⟩
      have hm := heq μ
      dsimp only at hm
      rw [polyEval_mulVec, Matrix.mulVec_mulVec, hm]⟩
  map_add' v₁ v₂ := by ext j i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext j i; simp [Matrix.mulVec_smul]
  invFun v :=
    ⟨fun j ↦ Qinv.mulVec (v.1 j), by
      obtain ⟨u, hu, heq⟩ := v.2
      refine ⟨u, hu, fun μ ↦ ?_⟩
      dsimp only
      rw [polyEval_mulVec, Matrix.mulVec_mulVec, mul_assoc, hQQ, mul_one, heq μ]⟩
  left_inv v := by
    ext j i
    have h : Qinv.mulVec (Q.mulVec (v.1 j)) = v.1 j := by
      rw [Matrix.mulVec_mulVec, hQinvQ, Matrix.one_mulVec]
    exact congrFun h i
  right_inv v := by
    ext j i
    have h : Q.mulVec (Qinv.mulVec (v.1 j)) = v.1 j := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
    exact congrFun h i

private def unshiftVec {m : ℕ} (w : Fin m → Fin 2 → ℂ) (aLast : ℂ) (j : Fin (m + 1)) :
    Fin 2 → ℂ :=
  ![if hj : j.1 < m then w ⟨j.1, hj⟩ 0 else aLast,
    if hj0 : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩ 1]

private noncomputable def matrixPolyKerEquivRankOne {Mt M₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {μ₀ : ℂ}
    (hM₁ : ∀ i j, Differentiable ℂ (fun μ ↦ M₁ μ i j))
    (hcol0 : ∀ i, Mt μ₀ i 0 = 0)
    (hcol1 : (fun i ↦ Mt μ₀ i 1) ≠ 0)
    (hrel : ∀ (μ : ℂ) (x : Fin 2 → ℂ),
      (Mt μ).mulVec x = (M₁ μ).mulVec ![(μ - μ₀) * x 0, x 1]) (m : ℕ) :
    matrixPolyKer Mt μ₀ (m + 1) ≃ₗ[ℂ] (matrixPolyKer M₁ μ₀ m × ℂ) where
  toFun v :=
    (⟨fun j : Fin m ↦ ![v.1 j.castSucc 0, v.1 j.succ 1], by
      obtain ⟨u, hu, heq⟩ := v.2
      have hv01 : v.1 0 1 = 0 := by
        have h0 := heq μ₀
        rw [polyEval_at_base, sub_self, pow_succ, mul_zero, zero_smul] at h0
        by_contra hne
        apply hcol1
        ext i
        have hi := congrFun h0 i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol0 i, zero_mul, zero_add,
          Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_right hne
      let w : Fin m → Fin 2 → ℂ := fun j ↦ ![v.1 j.castSucc 0, v.1 j.succ 1]
      let aLast : ℂ := v.1 (Fin.last m) 0
      refine ⟨fun μ ↦ u μ - (M₁ μ).mulVec ![aLast, 0],
        fun i ↦ (hu i).sub (differentiable_mulVec hM₁
          (fun k ↦ differentiable_const ((![aLast, 0] : Fin 2 → ℂ) k)) i), ?_⟩
      have hvec : ∀ μ : ℂ, ![(μ - μ₀) * polyEval μ₀ v.1 μ 0, polyEval μ₀ v.1 μ 1] =
          (μ - μ₀) • polyEval μ₀ w μ + (μ - μ₀) ^ (m + 1) • ![aLast, 0] := fun μ ↦ by
        have hp0 : polyEval μ₀ v.1 μ 0 = polyEval μ₀ w μ 0 + (μ - μ₀) ^ m * aLast := by
          have hs := congrFun (polyEval_split_last μ₀ v.1 μ) 0
          rw [hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            polyEval_fst_eq μ₀ (fun j : Fin m ↦ v.1 j.castSucc) w (fun _ ↦ rfl) μ]
        have hp1 : polyEval μ₀ v.1 μ 1 = (μ - μ₀) * polyEval μ₀ w μ 1 := by
          have hs := congrFun (polyEval_succ_len μ₀ v.1 μ) 1
          rw [hs, Pi.add_apply, hv01, zero_add, Pi.smul_apply, smul_eq_mul,
            polyEval_snd_eq μ₀ (fun j : Fin m ↦ v.1 j.succ) w (fun _ ↦ rfl) μ]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, hp0, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, pow_succ']
          ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hp1, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
      have h1 : ∀ μ : ℂ, (μ - μ₀) • (M₁ μ).mulVec (polyEval μ₀ w μ) =
          (μ - μ₀) • ((μ - μ₀) ^ m • (u μ - (M₁ μ).mulVec ![aLast, 0])) := fun μ ↦ by
        have hm := heq μ
        rw [hrel μ, hvec μ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hm
        rw [← mul_smul, ← pow_succ', smul_sub, eq_sub_of_add_eq hm]
      have hcL : Continuous (fun μ : ℂ ↦ (M₁ μ).mulVec (polyEval μ₀ w μ)) :=
        continuous_pi fun i ↦
          (differentiable_mulVec hM₁ (differentiable_polyEval μ₀ _) i).continuous
      have hcR : Continuous (fun μ : ℂ ↦ (μ - μ₀) ^ m • (u μ - (M₁ μ).mulVec ![aLast, 0])) :=
        continuous_pi fun i ↦ (((differentiable_id.sub (differentiable_const μ₀)).pow m).mul
          ((hu i).sub (differentiable_mulVec hM₁
            (fun k ↦ differentiable_const ((![aLast, 0] : Fin 2 → ℂ) k)) i))).continuous
      exact congrFun (cancel_sub_smul_entire hcL hcR μ₀ h1)⟩,
      v.1 (Fin.last m) 0)
  map_add' v₁ v₂ := by
    ext1
    · ext j i; fin_cases i <;> rfl
    · rfl
  map_smul' c v := by
    ext1
    · ext j i; fin_cases i <;> rfl
    · rfl
  invFun p :=
    ⟨unshiftVec p.1.1 p.2, by
      obtain ⟨u₁, hu₁, heq₁⟩ := p.1.2
      let v := unshiftVec p.1.1 p.2
      refine ⟨fun μ ↦ u₁ μ + (M₁ μ).mulVec ![p.2, 0],
        fun i ↦ (hu₁ i).add (differentiable_mulVec hM₁
          (fun k ↦ differentiable_const ((![p.2, 0] : Fin 2 → ℂ) k)) i),
        fun μ ↦ ?_⟩
      have hp0 : polyEval μ₀ v μ 0 = polyEval μ₀ p.1.1 μ 0 + (μ - μ₀) ^ m * p.2 := by
        have hs := congrFun (polyEval_split_last μ₀ v μ) 0
        have hlast : v (Fin.last m) 0 = p.2 := by simp [v, unshiftVec]
        rw [hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlast,
          polyEval_fst_eq μ₀ (fun j : Fin m ↦ v j.castSucc) p.1.1
            (fun j ↦ by simp [v, unshiftVec, j.isLt]) μ]
      have hp1 : polyEval μ₀ v μ 1 = (μ - μ₀) * polyEval μ₀ p.1.1 μ 1 := by
        have hs := congrFun (polyEval_succ_len μ₀ v μ) 1
        have hv0 : v 0 1 = 0 := by simp [v, unshiftVec]
        rw [hs, Pi.add_apply, hv0, zero_add, Pi.smul_apply, smul_eq_mul,
          polyEval_snd_eq μ₀ (fun j : Fin m ↦ v j.succ) p.1.1
            (fun j ↦ by simp [v, unshiftVec]) μ]
      have hvec : ![(μ - μ₀) * polyEval μ₀ v μ 0, polyEval μ₀ v μ 1] =
          (μ - μ₀) • polyEval μ₀ p.1.1 μ + (μ - μ₀) ^ (m + 1) • ![p.2, 0] := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, hp0, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, pow_succ']
          ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hp1, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
      rw [hrel μ, hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heq₁ μ,
        smul_add, smul_smul, ← pow_succ']⟩
  left_inv v := by
    obtain ⟨u, _, heq⟩ := v.2
    have hv01 : v.1 0 1 = 0 := by
      have h0 := heq μ₀
      rw [polyEval_at_base, sub_self, pow_succ, mul_zero, zero_smul] at h0
      by_contra hne
      apply hcol1
      ext i
      have hi := congrFun h0 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol0 i, zero_mul, zero_add,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_right hne
    ext j i; fin_cases i
    · simp only [Fin.zero_eta, unshiftVec, Matrix.cons_val_zero]
      split_ifs with hj
      · rfl
      · have hjm : j = Fin.last m :=
          Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjm; rfl
    · simp only [Fin.mk_one, unshiftVec, Matrix.cons_val_one, Matrix.cons_val_zero]
      split_ifs with hj0
      · have hjz : j = 0 := Fin.ext hj0
        subst hjz; exact hv01.symm
      · have hjs : (⟨j.1 - 1, by omega⟩ : Fin m).succ = j :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hjs]
  right_inv p := by
    ext1
    · ext j i; fin_cases i
      · simp [unshiftVec, j.isLt]
      · simp [unshiftVec]
    · simp [unshiftVec]

private lemma finrank_matrixPolyKer_eq (μ₀ : ℂ) (N : ℕ) :
    ∀ {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ i j, Differentiable ℂ (fun μ ↦ M μ i j)) →
      (fun μ ↦ (M μ).det) ≠ 0 →
      analyticOrderNatAt (fun μ ↦ (M μ).det) μ₀ = N →
      ∀ {k : ℕ}, N ≤ k → Module.finrank ℂ (matrixPolyKer M μ₀ k) = N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro M hM hdet_ne hordN k hkN
    have hdet_diff := differentiable_det_fin_two hM
    have hdet_top : analyticOrderAt (fun μ ↦ (M μ).det) μ₀ ≠ ⊤ := fun htop ↦
      hdet_ne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ₀
        (fun z ↦ hdet_diff.analyticAt z)).mp htop)
    have hord_eq : analyticOrderAt (fun μ ↦ (M μ).det) μ₀ = (N : ℕ∞) := by
      rw [← hordN, Nat.cast_analyticOrderNatAt hdet_top]
    by_cases hN0 : N = 0
    · subst hN0
      have hdet0 : (M μ₀).det ≠ 0 :=
        (hdet_diff.analyticAt μ₀).analyticOrderAt_eq_zero.mp (by simpa using hord_eq)
      exact finrank_matrixPolyKer_eq_zero_of_det_ne_zero hM hdet0 k
    · have hdet0 : (M μ₀).det = 0 := by
        by_contra hne
        have hz := (hdet_diff.analyticAt μ₀).analyticOrderAt_eq_zero.mpr hne
        rw [hord_eq] at hz
        exact hN0 (by exact_mod_cast hz)
      by_cases hM0 : M μ₀ = 0
      · let M₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun μ ↦ Matrix.of fun i j ↦ dslope (fun z ↦ M z i j) μ₀ μ
        have hM₁ : ∀ i j, Differentiable ℂ (fun μ ↦ M₁ μ i j) :=
          fun i j ↦ differentiable_dslope_entire (hM i j) μ₀
        have hrel : ∀ μ : ℂ, M μ = (μ - μ₀) • M₁ μ := fun μ ↦ by
          ext i j
          have hs := sub_smul_dslope (fun z ↦ M z i j) μ₀ μ
          have hij0 : M μ₀ i j = 0 := by rw [hM0]; rfl
          rw [hij0, sub_zero, smul_eq_mul] at hs
          simpa [M₁, Matrix.smul_apply, smul_eq_mul] using hs.symm
        have hdet_rel : (fun μ ↦ (M μ).det) =
            ((fun μ ↦ μ - μ₀) ^ 2 * fun μ ↦ (M₁ μ).det) := by
          ext μ; rw [hrel μ, Matrix.det_smul, Fintype.card_fin]; rfl
        have hdet₁_ne : (fun μ ↦ (M₁ μ).det) ≠ 0 :=
          fun h0 ↦ hdet_ne (by rw [hdet_rel, h0, mul_zero])
        have hdet₁_diff := differentiable_det_fin_two hM₁
        have hdet₁_top : analyticOrderAt (fun μ ↦ (M₁ μ).det) μ₀ ≠ ⊤ := fun htop ↦
          hdet₁_ne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ₀
            (fun z ↦ hdet₁_diff.analyticAt z)).mp htop)
        let N₁ := analyticOrderNatAt (fun μ ↦ (M₁ μ).det) μ₀
        have hord₁ : analyticOrderAt (fun μ ↦ (M₁ μ).det) μ₀ = (N₁ : ℕ∞) :=
          (Nat.cast_analyticOrderNatAt hdet₁_top).symm
        have hsub_ana : AnalyticAt ℂ (fun μ : ℂ ↦ μ - μ₀) μ₀ := by fun_prop
        have hpow_ord : analyticOrderAt ((fun μ : ℂ ↦ μ - μ₀) ^ 2) μ₀ = 2 := by
          rw [analyticOrderAt_pow hsub_ana 2]; simp
        have hN_eq : N = N₁ + 2 := by
          have hmul_ord := analyticOrderAt_mul (hsub_ana.pow 2) (hdet₁_diff.analyticAt μ₀)
          rw [← hdet_rel, hord_eq, hpow_ord, hord₁] at hmul_ord
          have hcast : (N : ℕ∞) = ((N₁ + 2 : ℕ) : ℕ∞) := by rw [hmul_ord]; push_cast; ring
          exact ENat.natCast_inj.mp hcast
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        have hmN₁ : N₁ ≤ m := by omega
        have hequiv := matrixPolyKerEquivZero hM₁ hrel m
        rw [hequiv.finrank_eq, Module.finrank_prod,
          ih N₁ (by omega) hM₁ hdet₁_ne rfl hmN₁, Module.finrank_pi, Fintype.card_fin, hN_eq]
      · obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have hw₁_ex : ∃ w₁ : Fin 2 → ℂ, (M μ₀).mulVec w₁ ≠ 0 := by
          by_contra hall; push Not at hall; apply hM0
          have hc0 := hall ![1, 0]
          have hc1 := hall ![0, 1]
          ext i j; fin_cases j
          · have hi := congrFun hc0 i
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
          · have hi := congrFun hc1 i
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
        obtain ⟨w₁, hw₁_ne⟩ := hw₁_ex
        let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then w₀ i else w₁ i
        have hQ_det : Q.det ≠ 0 := fun hQd ↦ by
          obtain ⟨c, hc_ne, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQd
          have hlin : c 0 • w₀ + c 1 • w₁ = 0 := by
            ext i
            have hi := congrFun hQc i
            simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
              one_ne_zero, Pi.zero_apply] at hi
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            linear_combination hi
          have hMc := congrArg (M μ₀).mulVec hlin
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw₀_ker, smul_zero,
            zero_add, Matrix.mulVec_zero] at hMc
          have hc1 : c 1 = 0 := (smul_eq_zero.mp hMc).resolve_right hw₁_ne
          rw [hc1, zero_smul, add_zero] at hlin
          have hc0 : c 0 = 0 := (smul_eq_zero.mp hlin).resolve_right hw₀_ne
          exact hc_ne (by ext j; fin_cases j <;> simp [hc0, hc1])
        let Qinv : Matrix (Fin 2) (Fin 2) ℂ := Q.det⁻¹ • Q.adjugate
        have hQQ : Q * Qinv = 1 := by
          simp [Qinv, Matrix.mul_adjugate, inv_smul_smul₀ hQ_det]
        have hQinvQ : Qinv * Q = 1 := by
          simp [Qinv, Matrix.adjugate_mul, inv_smul_smul₀ hQ_det]
        let Mt : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦ M μ * Q
        have hMt : ∀ i j, Differentiable ℂ (fun μ ↦ Mt μ i j) := fun i j ↦ by
          have heq : (fun μ ↦ Mt μ i j) = fun μ ↦ M μ i 0 * Q 0 j + M μ i 1 * Q 1 j := by
            ext μ; simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
          rw [heq]; exact ((hM i 0).mul_const _).add ((hM i 1).mul_const _)
        have hcol0 : ∀ i, Mt μ₀ i 0 = 0 := fun i ↦ by
          have hi := congrFun hw₀_ker i
          simpa [Mt, Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
        have hcol1 : (fun i ↦ Mt μ₀ i 1) ≠ 0 := by
          have heq : (fun i ↦ Mt μ₀ i 1) = (M μ₀).mulVec w₁ := by
            ext i; simp [Mt, Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [heq]; exact hw₁_ne
        let M₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
          Matrix.of fun i j ↦ if j = 0 then dslope (fun z ↦ Mt z i 0) μ₀ μ else Mt μ i 1
        have hM₁ : ∀ i j, Differentiable ℂ (fun μ ↦ M₁ μ i j) := fun i j ↦ by
          fin_cases j
          · simpa [M₁] using differentiable_dslope_entire (hMt i 0) μ₀
          · simpa [M₁] using hMt i 1
        have hMt_col0 : ∀ (μ : ℂ) (i : Fin 2), Mt μ i 0 = (μ - μ₀) * M₁ μ i 0 := fun μ i ↦ by
          have hs := sub_smul_dslope (fun z ↦ Mt z i 0) μ₀ μ
          rw [hcol0 i, sub_zero, smul_eq_mul] at hs
          simpa [M₁] using hs.symm
        have hrel : ∀ (μ : ℂ) (x : Fin 2 → ℂ),
            (Mt μ).mulVec x = (M₁ μ).mulVec ![(μ - μ₀) * x 0, x 1] := fun μ x ↦ by
          ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hMt_col0 μ i, M₁,
            Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hdet_Mt : (fun μ ↦ (M μ).det * Q.det) =
            ((fun μ ↦ μ - μ₀) * fun μ ↦ (M₁ μ).det) := by
          ext μ
          have hd1 : (Mt μ).det = Mt μ 0 0 * Mt μ 1 1 - Mt μ 0 1 * Mt μ 1 0 :=
            Matrix.det_fin_two (Mt μ)
          have hd2 : (M₁ μ).det = M₁ μ 0 0 * M₁ μ 1 1 - M₁ μ 0 1 * M₁ μ 1 0 :=
            Matrix.det_fin_two (M₁ μ)
          simp only [Pi.mul_apply, ← Matrix.det_mul, show M μ * Q = Mt μ from rfl, hd1, hd2,
            hMt_col0 μ 0, hMt_col0 μ 1]
          simp only [M₁, Matrix.of_apply, one_ne_zero, ↓reduceIte]
          ring
        have hdet₁_ne : (fun μ ↦ (M₁ μ).det) ≠ 0 := fun h0 ↦ by
          have h1 : (fun μ ↦ (M μ).det * Q.det) = 0 := by rw [hdet_Mt, h0, mul_zero]
          apply hdet_ne; ext μ
          exact (mul_eq_zero.mp (congrFun h1 μ)).resolve_right hQ_det
        have hdet₁_diff := differentiable_det_fin_two hM₁
        have hdet₁_top : analyticOrderAt (fun μ ↦ (M₁ μ).det) μ₀ ≠ ⊤ := fun htop ↦
          hdet₁_ne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ₀
            (fun z ↦ hdet₁_diff.analyticAt z)).mp htop)
        let N₁ := analyticOrderNatAt (fun μ ↦ (M₁ μ).det) μ₀
        have hord₁ : analyticOrderAt (fun μ ↦ (M₁ μ).det) μ₀ = (N₁ : ℕ∞) :=
          (Nat.cast_analyticOrderNatAt hdet₁_top).symm
        have hsub_ana : AnalyticAt ℂ (fun μ : ℂ ↦ μ - μ₀) μ₀ := by fun_prop
        have hN_eq : N = N₁ + 1 := by
          have hL : analyticOrderAt (fun μ ↦ (M μ).det * Q.det) μ₀ = (N : ℕ∞) := by
            rw [show (fun μ ↦ (M μ).det * Q.det) =
                (fun μ ↦ (M μ).det) * fun _ ↦ Q.det from rfl,
              analyticOrderAt_mul (hdet_diff.analyticAt μ₀) analyticAt_const,
              (analyticAt_const : AnalyticAt ℂ (fun _ ↦ Q.det) μ₀).analyticOrderAt_eq_zero.mpr
                hQ_det, add_zero, hord_eq]
          have hR := analyticOrderAt_mul hsub_ana (hdet₁_diff.analyticAt μ₀)
          have hsub_ord : analyticOrderAt (fun μ : ℂ ↦ μ - μ₀) μ₀ = 1 := by simp
          rw [← hdet_Mt, hL, hsub_ord, hord₁] at hR
          have hcast : (N : ℕ∞) = ((N₁ + 1 : ℕ) : ℕ∞) := by rw [hR]; push_cast; ring
          exact ENat.natCast_inj.mp hcast
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        have hmN₁ : N₁ ≤ m := by omega
        have heqQ := matrixPolyKerMulRight (M := M) (μ₀ := μ₀) hQQ hQinvQ (m + 1)
        have heq1 := matrixPolyKerEquivRankOne hM₁ hcol0 hcol1 hrel m
        rw [← heqQ.finrank_eq, heq1.finrank_eq, Module.finrank_prod,
          ih N₁ (by omega) hM₁ hdet₁_ne rfl hmN₁, Module.finrank_self, hN_eq]

/-! ### 3. Finite Taylor expansion of `bvpMatrix` and Jordan-chain isomorphism -/

private noncomputable def taylorBase (α : Fin 2) (μ₀ : ℂ) : ℕ → IntervalH2Pi
  | 0 => baseFundSol α μ₀
  | m + 1 => -inhomKernel μ₀ (taylorBase α μ₀ m).toL2

private noncomputable def taylorInhom (q : PotentialL2) (μ₀ : ℂ) : ℕ → IntervalH2Pi
  | 0 => inhomKernel μ₀ q
  | m + 1 => -inhomKernel μ₀ (taylorInhom q μ₀ m).toL2

private lemma taylorBase_traceOrder_zero (α : Fin 2) (μ₀ : ℂ) :
    ∀ m : ℕ, IntervalH2Pi.traceOrder α 0 (taylorBase α μ₀ m) = 0
  | 0 => baseFundSol_traceOrder_zero α μ₀
  | m + 1 => by simp [taylorBase]

private lemma taylorBase_traceOrder_compl_zero (α : Fin 2) (μ₀ : ℂ) :
    ∀ m : ℕ, IntervalH2Pi.traceOrder (1 - α) 0 (taylorBase α μ₀ m) = if m = 0 then 1 else 0
  | 0 => by simp [taylorBase]
  | m + 1 => by simp [taylorBase]

private lemma taylorInhom_traceOrder_zero (q : PotentialL2) (μ₀ : ℂ) (γ : Fin 2) :
    ∀ m : ℕ, IntervalH2Pi.traceOrder γ 0 (taylorInhom q μ₀ m) = 0
  | 0 => inhomKernel_traceOrder_zero γ μ₀ q
  | m + 1 => by simp [taylorInhom]

private lemma deriv2_sum {ι : Type*} (s : Finset ι) (f : ι → IntervalH2Pi) :
    (∑ i ∈ s, f i).deriv2 = ∑ i ∈ s, (f i).deriv2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IntervalH2Pi.deriv2_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, IntervalH2Pi.deriv2_add, ih]

private lemma taylorBase_ode (α : Fin 2) (μ₀ : ℂ) (m : ℕ) :
    (taylorBase α μ₀ (m + 1)).deriv2 + μ₀ • (taylorBase α μ₀ (m + 1)).toL2 =
      -(taylorBase α μ₀ m).toL2 := by
  simp only [taylorBase, IntervalH2Pi.deriv2_neg, map_neg, smul_neg, ← neg_add,
    deriv2_add_smul_inhomKernel]

private lemma taylorInhom_ode (q : PotentialL2) (μ₀ : ℂ) (m : ℕ) :
    (taylorInhom q μ₀ (m + 1)).deriv2 + μ₀ • (taylorInhom q μ₀ (m + 1)).toL2 =
      -(taylorInhom q μ₀ m).toL2 := by
  simp only [taylorInhom, IntervalH2Pi.deriv2_neg, map_neg, smul_neg, ← neg_add,
    deriv2_add_smul_inhomKernel]

private lemma baseFundSol_taylor_rem (α : Fin 2) (μ₀ μ : ℂ) :
    ∀ m : ℕ, baseFundSol α μ =
      (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j) -
        (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorBase α μ₀ m).toL2 := by
  intro m
  have hodeS : (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j).deriv2 +
      μ • (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j).toL2 =
      (μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2 := by
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, pow_one,
        taylorBase]
      have h0 := baseFundSol_deriv2_add_smul α μ₀
      calc (baseFundSol α μ₀).deriv2 + μ • (baseFundSol α μ₀).toL2
          = ((baseFundSol α μ₀).deriv2 + μ₀ • (baseFundSol α μ₀).toL2) +
              (μ - μ₀) • (baseFundSol α μ₀).toL2 := by module
        _ = (μ - μ₀) • (baseFundSol α μ₀).toL2 := by rw [h0, zero_add]
    | succ m ih =>
      rw [Finset.sum_range_succ, IntervalH2Pi.deriv2_add, IntervalH2Pi.deriv2_smul, map_add,
        map_smul]
      have hm1 := taylorBase_ode α μ₀ m
      have hterm : ((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).deriv2 +
          μ • ((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).toL2)) =
          -(μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2 +
            (μ - μ₀) ^ (m + 2) • (taylorBase α μ₀ (m + 1)).toL2 := by
        calc (μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).deriv2 +
              μ • ((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).toL2)
            = (μ - μ₀) ^ (m + 1) • ((taylorBase α μ₀ (m + 1)).deriv2 +
                μ₀ • (taylorBase α μ₀ (m + 1)).toL2) +
              ((μ - μ₀) ^ (m + 1) * (μ - μ₀)) • (taylorBase α μ₀ (m + 1)).toL2 := by module
          _ = -(μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2 +
              (μ - μ₀) ^ (m + 2) • (taylorBase α μ₀ (m + 1)).toL2 := by
                rw [hm1, smul_neg, neg_smul, ← pow_succ]
      calc _ = ((∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j).deriv2 +
              μ • (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j).toL2) +
            ((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).deriv2 +
              μ • ((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ (m + 1)).toL2)) := by module
        _ = (μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2 +
            (-(μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2 +
              (μ - μ₀) ^ (m + 2) • (taylorBase α μ₀ (m + 1)).toL2) := by rw [ih, hterm]
        _ = (μ - μ₀) ^ (m + 2) • (taylorBase α μ₀ (m + 1)).toL2 := by module
  let S : IntervalH2Pi := ∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorBase α μ₀ j
  let D : IntervalH2Pi := baseFundSol α μ - S
  have hodeD : D.deriv2 + μ • D.toL2 = -((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2) := by
    simp only [D, IntervalH2Pi.deriv2_sub, map_sub]
    calc (baseFundSol α μ).deriv2 - S.deriv2 + μ • ((baseFundSol α μ).toL2 - S.toL2)
        = ((baseFundSol α μ).deriv2 + μ • (baseFundSol α μ).toL2) -
            (S.deriv2 + μ • S.toL2) := by module
      _ = -((μ - μ₀) ^ (m + 1) • (taylorBase α μ₀ m).toL2) := by
            rw [baseFundSol_deriv2_add_smul, hodeS, zero_sub]
  have htrα : IntervalH2Pi.traceOrder α 0 D = 0 := by
    simp only [D, S, map_sub, map_sum, map_smul, baseFundSol_traceOrder_zero,
      taylorBase_traceOrder_zero, smul_zero, Finset.sum_const_zero, sub_self]
  have htrc : IntervalH2Pi.traceOrder (1 - α) 0 D = 0 := by
    simp only [D, S, map_sub, Finset.sum_range_succ', map_add, map_sum, map_smul, pow_zero,
      one_smul, taylorBase_traceOrder_compl_zero, Nat.succ_ne_zero, ↓reduceIte, smul_zero,
      Finset.sum_const_zero, zero_add, baseFundSol_traceOrder_compl, sub_self]
  have htr0 : IntervalH2Pi.traceOrder 0 0 D = 0 ∧ IntervalH2Pi.traceOrder 1 0 D = 0 := by
    rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
    · exact ⟨htrα, by simpa using htrc⟩
    · exact ⟨by simpa using htrc, htrα⟩
  have hcomb := eq_inhomKernel_add_comb hodeD
  rw [htr0.1, htr0.2, zero_smul, zero_smul, add_zero, zero_add, map_neg, map_smul] at hcomb
  change baseFundSol α μ = S - (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorBase α μ₀ m).toL2
  dsimp only [D] at hcomb
  calc baseFundSol α μ = (baseFundSol α μ - S) + S := (sub_add_cancel _ _).symm
    _ = S - (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorBase α μ₀ m).toL2 := by rw [hcomb]; abel

private lemma inhomKernel_taylor_rem (q : PotentialL2) (μ₀ μ : ℂ) :
    ∀ m : ℕ, inhomKernel μ q =
      (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j) -
        (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorInhom q μ₀ m).toL2 := by
  intro m
  have hodeS : (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j).deriv2 +
      μ • (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j).toL2 =
      q + (μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2 := by
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, pow_one,
        taylorInhom]
      have h0 := deriv2_add_smul_inhomKernel μ₀ q
      calc (inhomKernel μ₀ q).deriv2 + μ • (inhomKernel μ₀ q).toL2
          = ((inhomKernel μ₀ q).deriv2 + μ₀ • (inhomKernel μ₀ q).toL2) +
              (μ - μ₀) • (inhomKernel μ₀ q).toL2 := by module
        _ = q + (μ - μ₀) • (inhomKernel μ₀ q).toL2 := by rw [h0]
    | succ m ih =>
      rw [Finset.sum_range_succ, IntervalH2Pi.deriv2_add, IntervalH2Pi.deriv2_smul, map_add,
        map_smul]
      have hm1 := taylorInhom_ode q μ₀ m
      have hterm : ((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).deriv2 +
          μ • ((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).toL2)) =
          -(μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2 +
            (μ - μ₀) ^ (m + 2) • (taylorInhom q μ₀ (m + 1)).toL2 := by
        calc (μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).deriv2 +
              μ • ((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).toL2)
            = (μ - μ₀) ^ (m + 1) • ((taylorInhom q μ₀ (m + 1)).deriv2 +
                μ₀ • (taylorInhom q μ₀ (m + 1)).toL2) +
              ((μ - μ₀) ^ (m + 1) * (μ - μ₀)) • (taylorInhom q μ₀ (m + 1)).toL2 := by module
          _ = -(μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2 +
              (μ - μ₀) ^ (m + 2) • (taylorInhom q μ₀ (m + 1)).toL2 := by
                rw [hm1, smul_neg, neg_smul, ← pow_succ]
      calc _ = ((∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j).deriv2 +
              μ • (∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j).toL2) +
            ((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).deriv2 +
              μ • ((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ (m + 1)).toL2)) := by module
        _ = (q + (μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2) +
            (-(μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2 +
              (μ - μ₀) ^ (m + 2) • (taylorInhom q μ₀ (m + 1)).toL2) := by rw [ih, hterm]
        _ = q + (μ - μ₀) ^ (m + 2) • (taylorInhom q μ₀ (m + 1)).toL2 := by module
  let S : IntervalH2Pi := ∑ j ∈ Finset.range (m + 1), (μ - μ₀) ^ j • taylorInhom q μ₀ j
  let D : IntervalH2Pi := inhomKernel μ q - S
  have hodeD : D.deriv2 + μ • D.toL2 = -((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2) := by
    simp only [D, IntervalH2Pi.deriv2_sub, map_sub]
    calc (inhomKernel μ q).deriv2 - S.deriv2 + μ • ((inhomKernel μ q).toL2 - S.toL2)
        = ((inhomKernel μ q).deriv2 + μ • (inhomKernel μ q).toL2) -
            (S.deriv2 + μ • S.toL2) := by module
      _ = -((μ - μ₀) ^ (m + 1) • (taylorInhom q μ₀ m).toL2) := by
            rw [deriv2_add_smul_inhomKernel, hodeS]; abel
  have htr0 : IntervalH2Pi.traceOrder 0 0 D = 0 := by
    simp only [D, S, map_sub, map_sum, map_smul, inhomKernel_traceOrder_zero,
      taylorInhom_traceOrder_zero, smul_zero, Finset.sum_const_zero, sub_self]
  have htr1 : IntervalH2Pi.traceOrder 1 0 D = 0 := by
    simp only [D, S, map_sub, map_sum, map_smul, inhomKernel_traceOrder_zero,
      taylorInhom_traceOrder_zero, smul_zero, Finset.sum_const_zero, sub_self]
  have hcomb := eq_inhomKernel_add_comb hodeD
  rw [htr0, htr1, zero_smul, zero_smul, add_zero, zero_add, map_neg, map_smul] at hcomb
  change inhomKernel μ q = S - (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorInhom q μ₀ m).toL2
  dsimp only [D] at hcomb
  calc inhomKernel μ q = (inhomKernel μ q - S) + S := (sub_add_cancel _ _).symm
    _ = S - (μ - μ₀) ^ (m + 1) • inhomKernel μ (taylorInhom q μ₀ m).toL2 := by rw [hcomb]; abel

private noncomputable def bvpTaylorCoeff (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ)
    (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => IntervalH2Pi.evalAt a (taylorBase α μ₀ m)
    | 0, 1 => IntervalH2Pi.evalAt a (taylorInhom q μ₀ m) - if m = 0 then 1 else 0
    | 1, 0 => IntervalH2Pi.traceOrder β Real.pi (taylorBase α μ₀ m)
    | 1, 1 => IntervalH2Pi.traceOrder β Real.pi (taylorInhom q μ₀ m)

private lemma bvpMatrix_taylor_rem (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ) (k : ℕ) :
    ∃ R : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, Differentiable ℂ (fun μ ↦ R μ i j)) ∧
      ∀ μ : ℂ, bvpMatrix q a α β μ =
        (∑ m ∈ Finset.range k, (μ - μ₀) ^ m • bvpTaylorCoeff q a α β μ₀ m) +
          (μ - μ₀) ^ k • R μ := by
  rcases k with _ | m
  · refine ⟨bvpMatrix q a α β, differentiable_bvpMatrix q a α β, fun μ ↦ ?_⟩
    simp
  · let R : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -IntervalH2Pi.evalAt a (inhomKernel μ (taylorBase α μ₀ m).toL2)
        | 0, 1 => -IntervalH2Pi.evalAt a (inhomKernel μ (taylorInhom q μ₀ m).toL2)
        | 1, 0 => -IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ (taylorBase α μ₀ m).toL2)
        | 1, 1 => -IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ (taylorInhom q μ₀ m).toL2)
    have hdiff_eval : ∀ f : PotentialL2,
        Differentiable ℂ (fun μ ↦ IntervalH2Pi.evalAt a (inhomKernel μ f)) := fun f ↦ by
      have heq : (fun μ ↦ IntervalH2Pi.evalAt a (inhomKernel μ f)) =
          fun μ ↦ bvpMatrix f a 0 0 μ 0 1 + 1 := by ext μ; simp [bvpMatrix_zero_one]
      rw [heq]; exact (differentiable_bvpMatrix f a 0 0 0 1).add (differentiable_const 1)
    have hdiff_tr : ∀ f : PotentialL2,
        Differentiable ℂ (fun μ ↦ IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ f)) := fun f ↦ by
      have heq : (fun μ ↦ IntervalH2Pi.traceOrder β Real.pi (inhomKernel μ f)) =
          fun μ ↦ bvpMatrix f a 0 β μ 1 1 := funext fun μ ↦ (bvpMatrix_one_one f a 0 β μ).symm
      rw [heq]; exact differentiable_bvpMatrix f a 0 β 1 1
    refine ⟨R, fun i j ↦ ?_, fun μ ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hdiff_eval _).neg
      · exact (hdiff_eval _).neg
      · exact (hdiff_tr _).neg
      · exact (hdiff_tr _).neg
    · ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, bvpMatrix_zero_zero, baseFundSol_taylor_rem α μ₀ μ m,
          map_sub, map_sum, map_smul, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, bvpTaylorCoeff, R, Matrix.of_apply]
        ring
      · simp only [Fin.zero_eta, Fin.mk_one, bvpMatrix_zero_one, inhomKernel_taylor_rem q μ₀ μ m,
          map_sub, map_sum, map_smul, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, bvpTaylorCoeff, R, Matrix.of_apply]
        rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m]
        simp only [pow_zero, one_mul, ↓reduceIte, Nat.succ_ne_zero, sub_zero]
        ring
      · simp only [Fin.mk_one, Fin.zero_eta, bvpMatrix_one_zero, baseFundSol_taylor_rem α μ₀ μ m,
          map_sub, map_sum, map_smul, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, bvpTaylorCoeff, R, Matrix.of_apply]
        ring
      · simp only [Fin.mk_one, bvpMatrix_one_one, inhomKernel_taylor_rem q μ₀ μ m,
          map_sub, map_sum, map_smul, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, bvpTaylorCoeff, R, Matrix.of_apply]
        ring

private lemma poly_coeff_eq_zero_of_pow_dvd {μ₀ : ℂ} :
    ∀ {k : ℕ} {c : ℕ → Fin 2 → ℂ} {w : ℂ → Fin 2 → ℂ},
      Continuous w →
      (∀ μ : ℂ, ∑ r ∈ Finset.range k, (μ - μ₀) ^ r • c r = (μ - μ₀) ^ k • w μ) →
      ∀ r < k, c r = 0
  | 0, _, _, _, _, r, hr => (Nat.not_lt_zero r hr).elim
  | k + 1, c, w, hw, heq, r, hr => by
    have hc0 : c 0 = 0 := by
      have h0 := heq μ₀
      rw [Finset.sum_range_succ', sub_self] at h0
      simp only [pow_succ, mul_zero, zero_smul, Finset.sum_const_zero, pow_zero, one_smul,
        zero_add] at h0
      exact h0
    have h1 : ∀ μ : ℂ, (μ - μ₀) • (∑ j ∈ Finset.range k, (μ - μ₀) ^ j • c (j + 1)) =
        (μ - μ₀) • ((μ - μ₀) ^ k • w μ) := fun μ ↦ by
      have hm := heq μ
      rw [Finset.sum_range_succ', hc0, smul_zero, add_zero] at hm
      rw [← mul_smul, ← pow_succ', ← hm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_smul]
    have hcL : Continuous (fun μ : ℂ ↦ ∑ j ∈ Finset.range k, (μ - μ₀) ^ j • c (j + 1)) := by
      refine continuous_pi fun i ↦ ?_
      have heq_sum : (fun μ : ℂ ↦ (∑ j ∈ Finset.range k, (μ - μ₀) ^ j • c (j + 1)) i) =
          fun μ : ℂ ↦ ∑ j ∈ Finset.range k, (μ - μ₀) ^ j * c (j + 1) i := by
        ext μ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq_sum]
      exact (by fun_prop : Differentiable ℂ _).continuous
    have hcR : Continuous (fun μ : ℂ ↦ (μ - μ₀) ^ k • w μ) :=
      ((continuous_id.sub continuous_const).pow k).smul hw
    have hshift := congrFun (cancel_sub_smul_entire hcL hcR μ₀ h1)
    rcases r with _ | r'
    · exact hc0
    · exact poly_coeff_eq_zero_of_pow_dvd hw hshift r' (Nat.lt_of_succ_lt_succ hr)

private def vExt {k : ℕ} (v : Fin k → Fin 2 → ℂ) (j : ℕ) : Fin 2 → ℂ :=
  if hj : j < k then v ⟨j, hj⟩ else 0

private lemma mem_matrixPolyKer_bvpMatrix_iff (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ)
    {k : ℕ} (v : Fin k → Fin 2 → ℂ) :
    v ∈ matrixPolyKer (bvpMatrix q a α β) μ₀ k ↔
      ∀ r < k, ∑ m ∈ Finset.range (r + 1),
        (bvpTaylorCoeff q a α β μ₀ m).mulVec (vExt v (r - m)) = 0 := by
  obtain ⟨R, hR, hMrem⟩ := bvpMatrix_taylor_rem q a α β μ₀ k
  let C : ℕ → Fin 2 → ℂ := fun r ↦
    ∑ m ∈ Finset.range (r + 1), (bvpTaylorCoeff q a α β μ₀ m).mulVec (vExt v (r - m))
  let pairSet : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  let lowSet : Finset (ℕ × ℕ) := pairSet.filter (fun p ↦ p.1 + p.2 < k)
  let highSet : Finset (ℕ × ℕ) := pairSet.filter (fun p ↦ ¬ (p.1 + p.2 < k))
  let H : ℂ → Fin 2 → ℂ := fun μ ↦
    (∑ p ∈ highSet, (μ - μ₀) ^ (p.1 + p.2 - k) •
      (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) +
      (R μ).mulVec (polyEval μ₀ v μ)
  have hH_diff : ∀ i, Differentiable ℂ (fun μ ↦ H μ i) := fun i ↦ by
    have hsum : Differentiable ℂ (fun μ ↦
        ∑ p ∈ highSet, ((μ - μ₀) ^ (p.1 + p.2 - k) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) i) :=
      Differentiable.fun_sum fun p _ ↦
        (((differentiable_id.sub (differentiable_const μ₀)).pow _).mul_const _)
    have heq : (fun μ ↦ H μ i) = fun μ ↦
        (∑ p ∈ highSet, ((μ - μ₀) ^ (p.1 + p.2 - k) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) i) +
        (R μ).mulVec (polyEval μ₀ v μ) i := by
      ext μ; simp [H]
    rw [heq]
    exact hsum.add (differentiable_mulVec hR (differentiable_polyEval μ₀ v) i)
  have hexpand : ∀ μ : ℂ, (bvpMatrix q a α β μ).mulVec (polyEval μ₀ v μ) =
      (∑ r ∈ Finset.range k, (μ - μ₀) ^ r • C r) + (μ - μ₀) ^ k • H μ := fun μ ↦ by
    rw [hMrem μ, Matrix.add_mulVec, Matrix.smul_mulVec]
    have h1 : (∑ m ∈ Finset.range k, (μ - μ₀) ^ m • bvpTaylorCoeff q a α β μ₀ m).mulVec
        (polyEval μ₀ v μ) =
        ∑ p ∈ pairSet, (μ - μ₀) ^ (p.1 + p.2) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2) := by
      rw [polyEval_eq_sum_range]
      simp_rw [show ∀ j, (if hj : j < k then v ⟨j, hj⟩ else 0) = vExt v j from fun _ ↦ rfl]
      ext i
      simp only [pairSet, Matrix.sum_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_product]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    have hsplit : (∑ p ∈ pairSet, (μ - μ₀) ^ (p.1 + p.2) •
        (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) =
        (∑ p ∈ lowSet, (μ - μ₀) ^ (p.1 + p.2) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) +
        ∑ p ∈ highSet, (μ - μ₀) ^ (p.1 + p.2) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2) :=
      (Finset.sum_filter_add_sum_filter_not pairSet (fun p ↦ p.1 + p.2 < k) _).symm
    have hlow : (∑ p ∈ lowSet, (μ - μ₀) ^ (p.1 + p.2) •
        (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) =
        ∑ r ∈ Finset.range k, (μ - μ₀) ^ r • C r := by
      have hsigma : (∑ r ∈ Finset.range k, (μ - μ₀) ^ r • C r) =
          ∑ x ∈ (Finset.range k).sigma (fun r ↦ Finset.range (r + 1)),
            (μ - μ₀) ^ x.1 • (bvpTaylorCoeff q a α β μ₀ x.2).mulVec (vExt v (x.1 - x.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [C]
        rw [Finset.smul_sum]
      rw [hsigma]
      refine Finset.sum_bij (fun p _ ↦ (⟨p.1 + p.2, p.1⟩ : (r : ℕ) × ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [lowSet, pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hp.2, by omega⟩
      · intro p₁ _ p₂ _ heq
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp heq
        have h2' : p₁.1 = p₂.1 := eq_of_heq h2
        exact Prod.ext h2' (by omega)
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨(x.2, x.1 - x.2), ?_, ?_⟩
        · simp only [lowSet, pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · cases x with
          | mk x1 x2 =>
            dsimp only at hx ⊢
            congr 1
            omega
      · intro p _
        dsimp only
        have hsub : p.1 + p.2 - p.1 = p.2 := by omega
        rw [hsub]
    have hhigh : (∑ p ∈ highSet, (μ - μ₀) ^ (p.1 + p.2) •
        (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2)) =
        (μ - μ₀) ^ k • ∑ p ∈ highSet, (μ - μ₀) ^ (p.1 + p.2 - k) •
          (bvpTaylorCoeff q a α β μ₀ p.1).mulVec (vExt v p.2) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [highSet, Finset.mem_filter] at hp
      have hge : k ≤ p.1 + p.2 := not_lt.mp hp.2
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le hge]
    rw [h1, hsplit, hlow, hhigh, smul_add, add_assoc]
  refine ⟨fun ⟨u, hu, heq⟩ r hr ↦ ?_, fun hC ↦ ?_⟩
  · have hpoly : ∀ μ : ℂ, ∑ j ∈ Finset.range k, (μ - μ₀) ^ j • C j =
        (μ - μ₀) ^ k • (u μ - H μ) := fun μ ↦ by
      have hm := heq μ
      rw [hexpand μ] at hm
      rw [smul_sub]
      exact eq_sub_of_add_eq hm
    have hc : Continuous (fun μ : ℂ ↦ u μ - H μ) :=
      continuous_pi fun i ↦ ((hu i).sub (hH_diff i)).continuous
    exact poly_coeff_eq_zero_of_pow_dvd hc hpoly r hr
  · refine ⟨H, hH_diff, fun μ ↦ ?_⟩
    rw [hexpand μ]
    have hsum0 : ∑ r ∈ Finset.range k, (μ - μ₀) ^ r • C r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by dsimp only [C]; rw [hC r (Finset.mem_range.mp hr), smul_zero]
    rw [hsum0, zero_add]

private noncomputable def chainElem (q : PotentialL2) (α : Fin 2) (μ₀ : ℂ) {k : ℕ}
    (v : Fin k → Fin 2 → ℂ) (r : ℕ) : IntervalH2Pi :=
  ∑ m ∈ Finset.range (r + 1),
    (vExt v (r - m) 0 • taylorBase α μ₀ m + vExt v (r - m) 1 • taylorInhom q μ₀ m)

private lemma chainElem_mem_bvpDomain (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ) {k : ℕ}
    {v : Fin k → Fin 2 → ℂ} (hv : v ∈ matrixPolyKer (bvpMatrix q a α β) μ₀ k) {r : ℕ}
    (hr : r < k) :
    chainElem q α μ₀ v r ∈ bvpDomain α β ∧
      IntervalH2Pi.evalAt a (chainElem q α μ₀ v r) = v ⟨r, hr⟩ 1 := by
  have hC := (mem_matrixPolyKer_bvpMatrix_iff q a α β μ₀ v).mp hv r hr
  have hrow0 := congrFun hC 0
  have hrow1 := congrFun hC 1
  simp only [Finset.sum_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    bvpTaylorCoeff, Matrix.of_apply] at hrow0 hrow1
  refine ⟨mem_bvpDomain_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [chainElem, map_sum, map_add, map_smul, taylorBase_traceOrder_zero,
      taylorInhom_traceOrder_zero, smul_zero, add_zero, Finset.sum_const_zero]
  · simp only [chainElem, map_sum, map_add, map_smul, smul_eq_mul]
    rw [← hrow1]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [chainElem, map_sum, map_add, map_smul, smul_eq_mul]
    rw [Finset.sum_range_succ'] at hrow0 ⊢
    simp only [Nat.sub_zero, ↓reduceIte, Nat.succ_ne_zero, sub_zero] at hrow0 ⊢
    have hv_r : vExt v r = v ⟨r, hr⟩ := by simp [vExt, hr]
    rw [hv_r] at hrow0 ⊢
    have hsum_eq : (∑ x ∈ Finset.range r,
        (vExt v (r - (x + 1)) 0 * IntervalH2Pi.evalAt a (taylorBase α μ₀ (x + 1)) +
          vExt v (r - (x + 1)) 1 * IntervalH2Pi.evalAt a (taylorInhom q μ₀ (x + 1)))) =
        ∑ x ∈ Finset.range r,
          (IntervalH2Pi.evalAt a (taylorBase α μ₀ (x + 1)) * vExt v (r - (x + 1)) 0 +
            IntervalH2Pi.evalAt a (taylorInhom q μ₀ (x + 1)) * vExt v (r - (x + 1)) 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    linear_combination hrow0

private lemma chainElem_step_ode (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ) {k : ℕ}
    {v : Fin k → Fin 2 → ℂ} (hv : v ∈ matrixPolyKer (bvpMatrix q a α β) μ₀ k) {r : ℕ}
    (hr : r < k) :
    frozenSLOp q a (chainElem q α μ₀ v r) - μ₀ • (chainElem q α μ₀ v r).toL2 =
      if r = 0 then 0 else (chainElem q α μ₀ v (r - 1)).toL2 := by
  have heva := (chainElem_mem_bvpDomain q a α β μ₀ hv hr).2
  have hderiv : (chainElem q α μ₀ v r).deriv2 + μ₀ • (chainElem q α μ₀ v r).toL2 =
      v ⟨r, hr⟩ 1 • q - if r = 0 then 0 else (chainElem q α μ₀ v (r - 1)).toL2 := by
    simp only [chainElem, deriv2_sum, IntervalH2Pi.deriv2_add,
      IntervalH2Pi.deriv2_smul, map_sum, map_add, map_smul]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have h0_term :
        (vExt v (r - 0) 0 • (taylorBase α μ₀ 0).deriv2 +
          vExt v (r - 0) 1 • (taylorInhom q μ₀ 0).deriv2) +
        μ₀ • (vExt v (r - 0) 0 • (taylorBase α μ₀ 0).toL2 +
          vExt v (r - 0) 1 • (taylorInhom q μ₀ 0).toL2) = v ⟨r, hr⟩ 1 • q := by
      simp only [Nat.sub_zero, vExt, hr, ↓reduceDIte, taylorBase, taylorInhom]
      calc (v ⟨r, hr⟩ 0 • (baseFundSol α μ₀).deriv2 +
              v ⟨r, hr⟩ 1 • (inhomKernel μ₀ q).deriv2) +
            μ₀ • (v ⟨r, hr⟩ 0 • (baseFundSol α μ₀).toL2 +
              v ⟨r, hr⟩ 1 • (inhomKernel μ₀ q).toL2)
          = v ⟨r, hr⟩ 0 • ((baseFundSol α μ₀).deriv2 + μ₀ • (baseFundSol α μ₀).toL2) +
            v ⟨r, hr⟩ 1 • ((inhomKernel μ₀ q).deriv2 + μ₀ • (inhomKernel μ₀ q).toL2) := by module
        _ = v ⟨r, hr⟩ 1 • q := by
            rw [baseFundSol_deriv2_add_smul, deriv2_add_smul_inhomKernel, smul_zero, zero_add]
    rw [h0_term]
    rcases r with _ | r'
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hsum_eq : (∑ x ∈ Finset.range (r' + 1),
          ((vExt v (r' + 1 - (x + 1)) 0 • (taylorBase α μ₀ (x + 1)).deriv2 +
              vExt v (r' + 1 - (x + 1)) 1 • (taylorInhom q μ₀ (x + 1)).deriv2) +
            μ₀ • (vExt v (r' + 1 - (x + 1)) 0 • (taylorBase α μ₀ (x + 1)).toL2 +
              vExt v (r' + 1 - (x + 1)) 1 • (taylorInhom q μ₀ (x + 1)).toL2))) =
          -(∑ m ∈ Finset.range (r' + 1),
            (vExt v (r' - m) 0 • (taylorBase α μ₀ m).toL2 +
              vExt v (r' - m) 1 • (taylorInhom q μ₀ m).toL2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hidx : r' + 1 - (m + 1) = r' - m := by omega
        rw [hidx]
        have hb := taylorBase_ode α μ₀ m
        have hk := taylorInhom_ode q μ₀ m
        calc (vExt v (r' - m) 0 • (taylorBase α μ₀ (m + 1)).deriv2 +
                vExt v (r' - m) 1 • (taylorInhom q μ₀ (m + 1)).deriv2) +
              μ₀ • (vExt v (r' - m) 0 • (taylorBase α μ₀ (m + 1)).toL2 +
                vExt v (r' - m) 1 • (taylorInhom q μ₀ (m + 1)).toL2)
            = vExt v (r' - m) 0 • ((taylorBase α μ₀ (m + 1)).deriv2 +
                μ₀ • (taylorBase α μ₀ (m + 1)).toL2) +
              vExt v (r' - m) 1 • ((taylorInhom q μ₀ (m + 1)).deriv2 +
                μ₀ • (taylorInhom q μ₀ (m + 1)).toL2) := by module
          _ = -(vExt v (r' - m) 0 • (taylorBase α μ₀ m).toL2 +
                vExt v (r' - m) 1 • (taylorInhom q μ₀ m).toL2) := by
                rw [hb, hk, smul_neg, smul_neg, neg_add]
      rw [hsum_eq]; abel
  rw [frozenSLOp_apply, heva]
  calc -(chainElem q α μ₀ v r).deriv2 + v ⟨r, hr⟩ 1 • q - μ₀ • (chainElem q α μ₀ v r).toL2
      = -((chainElem q α μ₀ v r).deriv2 + μ₀ • (chainElem q α μ₀ v r).toL2) +
          v ⟨r, hr⟩ 1 • q := by abel
    _ = if r = 0 then 0 else (chainElem q α μ₀ v (r - 1)).toL2 := by rw [hderiv]; abel

private lemma chainElem_mem_rootSubspaceStep (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ)
    {k : ℕ} {v : Fin k → Fin 2 → ℂ} (hv : v ∈ matrixPolyKer (bvpMatrix q a α β) μ₀ k) :
    ∀ (r : ℕ) (hr : r < k),
      (⟨chainElem q α μ₀ v r, (chainElem_mem_bvpDomain q a α β μ₀ hv hr).1⟩ : bvpDomain α β) ∈
        rootSubspaceStep q a α β μ₀ (r + 1)
  | 0, hr => by
    rw [mem_rootSubspaceStep_one_iff, ← sub_eq_zero]
    simpa using chainElem_step_ode q a α β μ₀ hv hr
  | r + 1, hr => by
    have hr' : r < k := Nat.lt_of_succ_lt hr
    refine mem_rootSubspaceStep_succ_iff.mpr
      ⟨⟨chainElem q α μ₀ v r, (chainElem_mem_bvpDomain q a α β μ₀ hv hr').1⟩,
        chainElem_mem_rootSubspaceStep q a α β μ₀ hv r hr', ?_⟩
    simpa using chainElem_step_ode q a α β μ₀ hv hr

private noncomputable def topRootMap (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ) :
    ∀ k : ℕ, matrixPolyKer (bvpMatrix q a α β) μ₀ k →ₗ[ℂ] rootSubspaceStep q a α β μ₀ k
  | 0 => 0
  | k + 1 =>
    { toFun := fun v ↦
        ⟨⟨chainElem q α μ₀ v.1 k,
            (chainElem_mem_bvpDomain q a α β μ₀ v.2 (Nat.lt_succ_self k)).1⟩,
          chainElem_mem_rootSubspaceStep q a α β μ₀ v.2 k (Nat.lt_succ_self k)⟩
      map_add' := fun v₁ v₂ ↦ by
        ext1; ext1
        simp only [Submodule.coe_add, chainElem]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hex : vExt (v₁.1 + v₂.1) (k - m) = vExt v₁.1 (k - m) + vExt v₂.1 (k - m) := by
          ext i; simp only [vExt]; split_ifs <;> simp
        rw [hex, Pi.add_apply, Pi.add_apply, add_smul, add_smul]
        abel
      map_smul' := fun c v ↦ by
        ext1; ext1
        simp only [SetLike.val_smul, RingHom.id_apply, chainElem, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hex : vExt (c • v.1) (k - m) = c • vExt v.1 (k - m) := by
          ext i; simp only [vExt]; split_ifs <;> simp
        rw [hex, Pi.smul_apply, Pi.smul_apply, smul_add, smul_assoc, smul_assoc] }

private lemma topRootMap_bijective (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ) (k : ℕ) :
    Function.Bijective (topRootMap q a α β μ₀ k) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    rcases k with _ | m
    · exact Subsingleton.elim v 0
    · have htop0 : chainElem q α μ₀ v.1 m = 0 := by
        simpa [topRootMap] using congrArg (fun x : rootSubspaceStep q a α β μ₀ (m + 1) ↦ x.1.1) hv
      have hall_zero : ∀ d ≤ m, chainElem q α μ₀ v.1 (m - d) = 0 := by
        intro d
        induction d with
        | zero => intro _; simpa using htop0
        | succ d ih =>
          intro hd
          have hprev := ih (Nat.le_of_succ_le hd)
          have hlt : m - d < m + 1 := by omega
          have hpos : m - d ≠ 0 := by omega
          have hstep := chainElem_step_ode q a α β μ₀ v.2 hlt
          rw [hprev, map_zero, map_zero, smul_zero, sub_zero, ite_eq_right (fun h ↦ (hpos h).elim),
            show m - d - 1 = m - (d + 1) by omega] at hstep
          exact IntervalH2Pi.toL2_injective (hstep.symm.trans (map_zero _).symm)
      have hy0 : ∀ r < m + 1, chainElem q α μ₀ v.1 r = 0 := fun r hr ↦ by
        have h := hall_zero (m - r) (by omega)
        rwa [show m - (m - r) = r by omega] at h
      have hv_zero : ∀ r : ℕ, (hr : r < m + 1) → v.1 ⟨r, hr⟩ = 0 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro hr
          have hc0 := hy0 r hr
          have heva := (chainElem_mem_bvpDomain q a α β μ₀ v.2 hr).2
          rw [hc0, map_zero] at heva
          have hv1 : v.1 ⟨r, hr⟩ 1 = 0 := heva.symm
          have hsingle : chainElem q α μ₀ v.1 r =
              v.1 ⟨r, hr⟩ 0 • baseFundSol α μ₀ + v.1 ⟨r, hr⟩ 1 • inhomKernel μ₀ q := by
            rw [chainElem, Finset.sum_range_succ']
            have htail0 : ∑ x ∈ Finset.range r,
                (vExt v.1 (r - (x + 1)) 0 • taylorBase α μ₀ (x + 1) +
                  vExt v.1 (r - (x + 1)) 1 • taylorInhom q μ₀ (x + 1)) = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hlt : r - (x + 1) < r := by
                have hxr : x < r := Finset.mem_range.mp hx
                omega
              have hlt' : r - (x + 1) < m + 1 := lt_trans hlt hr
              have hz := ihr (r - (x + 1)) hlt hlt'
              simp [vExt, hlt', hz]
            rw [htail0, zero_add]
            simp [vExt, hr, taylorBase, taylorInhom]
          rw [hsingle, hv1, zero_smul, add_zero] at hc0
          have hv0 : v.1 ⟨r, hr⟩ 0 = 0 := by
            have htr := congrArg (IntervalH2Pi.traceOrder (1 - α) 0) hc0
            simpa using htr
          ext i; fin_cases i
          · exact hv0
          · exact hv1
      ext ⟨r, hr⟩ i
      exact congrFun (hv_zero r hr) i
  · induction k with
    | zero =>
      rintro ⟨yval, hy2⟩
      refine ⟨0, ?_⟩
      rw [rootSubspaceStep_zero, Submodule.mem_bot] at hy2
      subst hy2; rfl
    | succ k ih =>
      intro y
      obtain ⟨z, hzk, heq⟩ := mem_rootSubspaceStep_succ_iff.mp y.2
      obtain ⟨w, hw⟩ := ih ⟨z, hzk⟩
      let yRest : IntervalH2Pi := ∑ x ∈ Finset.range k,
        (vExt w.1 (k - (x + 1)) 0 • taylorBase α μ₀ (x + 1) +
          vExt w.1 (k - (x + 1)) 1 • taylorInhom q μ₀ (x + 1))
      have hz_eq : z.1.toL2 = (if k = 0 then 0 else (chainElem q α μ₀ w.1 (k - 1)).toL2) := by
        rcases k with _ | m
        · have hz0 : z = 0 := by rwa [rootSubspaceStep_zero, Submodule.mem_bot] at hzk
          simp [hz0]
        · have hweq : z.1 = chainElem q α μ₀ w.1 m := by
            have := congrArg (fun u : rootSubspaceStep q a α β μ₀ (m + 1) ↦ u.1.1) hw
            simpa [topRootMap] using this.symm
          simp [hweq]
      have hyRest_ode : yRest.deriv2 + μ₀ • yRest.toL2 =
          -(if k = 0 then 0 else (chainElem q α μ₀ w.1 (k - 1)).toL2) := by
        rcases k with _ | m
        · simp [yRest]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, yRest,
            deriv2_sum, IntervalH2Pi.deriv2_add, IntervalH2Pi.deriv2_smul, map_sum,
            map_add, map_smul, chainElem]
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hidx : m + 1 - (x + 1) = m - x := by omega
          rw [hidx]
          have hb := taylorBase_ode α μ₀ x
          have hk := taylorInhom_ode q μ₀ x
          calc (vExt w.1 (m - x) 0 • (taylorBase α μ₀ (x + 1)).deriv2 +
                  vExt w.1 (m - x) 1 • (taylorInhom q μ₀ (x + 1)).deriv2) +
                μ₀ • (vExt w.1 (m - x) 0 • (taylorBase α μ₀ (x + 1)).toL2 +
                  vExt w.1 (m - x) 1 • (taylorInhom q μ₀ (x + 1)).toL2)
              = vExt w.1 (m - x) 0 • ((taylorBase α μ₀ (x + 1)).deriv2 +
                  μ₀ • (taylorBase α μ₀ (x + 1)).toL2) +
                vExt w.1 (m - x) 1 • ((taylorInhom q μ₀ (x + 1)).deriv2 +
                  μ₀ • (taylorInhom q μ₀ (x + 1)).toL2) := by module
            _ = -(vExt w.1 (m - x) 0 • (taylorBase α μ₀ x).toL2 +
                  vExt w.1 (m - x) 1 • (taylorInhom q μ₀ x).toL2) := by
                  rw [hb, hk, smul_neg, smul_neg, neg_add]
      let d := y.1.1 - yRest
      have hyDom := mem_bvpDomain_iff.mp y.1.2
      have hd_trα : IntervalH2Pi.traceOrder α 0 d = 0 := by
        simp only [d, yRest, map_sub, map_sum, map_add, map_smul, hyDom.1,
          taylorBase_traceOrder_zero, taylorInhom_traceOrder_zero, smul_zero, add_zero,
          Finset.sum_const_zero, sub_self]
      have hd_ode : d.deriv2 + μ₀ • d.toL2 = (IntervalH2Pi.evalAt a y.1.1) • q := by
        simp only [d, IntervalH2Pi.deriv2_sub, map_sub]
        have hy_ode : y.1.1.deriv2 + μ₀ • y.1.1.toL2 =
            (IntervalH2Pi.evalAt a y.1.1) • q - z.1.toL2 := by
          rw [frozenSLOp_apply] at heq
          rw [← heq]; module
        calc y.1.1.deriv2 - yRest.deriv2 + μ₀ • (y.1.1.toL2 - yRest.toL2)
            = (y.1.1.deriv2 + μ₀ • y.1.1.toL2) - (yRest.deriv2 + μ₀ • yRest.toL2) := by module
          _ = (IntervalH2Pi.evalAt a y.1.1) • q := by
                rw [hy_ode, hyRest_ode, hz_eq]; abel
      have hd_comb : d = IntervalH2Pi.traceOrder (1 - α) 0 d • baseFundSol α μ₀ +
          IntervalH2Pi.evalAt a y.1.1 • inhomKernel μ₀ q := by
        have hc := eq_inhomKernel_add_comb hd_ode
        rw [map_smul] at hc
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
        · conv_lhs => rw [hc]
          rw [hd_trα, zero_smul, zero_add, baseFundSol_zero,
            show (1 - (0 : Fin 2)) = 1 by decide]
        · conv_lhs => rw [hc]
          rw [hd_trα, zero_smul, add_zero, baseFundSol_one,
            show (1 - (1 : Fin 2)) = 0 by decide]
      let vTop : Fin 2 → ℂ := ![IntervalH2Pi.traceOrder (1 - α) 0 d, IntervalH2Pi.evalAt a y.1.1]
      let v : Fin (k + 1) → Fin 2 → ℂ := snocVec w.1 vTop
      have hv_ext : ∀ j ≤ k, vExt v j = if hj : j < k then w.1 ⟨j, hj⟩ else vTop := fun j hj ↦ by
        have hlt : j < k + 1 := Nat.lt_succ_of_le hj
        simp only [vExt, hlt, ↓reduceDIte, v, snocVec]
      have hchain_top : chainElem q α μ₀ v k = y.1.1 := by
        rw [chainElem, Finset.sum_range_succ']
        have htail_eq : ∑ x ∈ Finset.range k,
            (vExt v (k - (x + 1)) 0 • taylorBase α μ₀ (x + 1) +
              vExt v (k - (x + 1)) 1 • taylorInhom q μ₀ (x + 1)) = yRest := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hlt : k - (x + 1) < k := by
            have hxk : x < k := Finset.mem_range.mp hx
            omega
          have hv1 : vExt v (k - (x + 1)) = vExt w.1 (k - (x + 1)) := by
            rw [hv_ext _ (le_of_lt hlt)]; simp [vExt, hlt]
          rw [hv1]
        rw [htail_eq, Nat.sub_zero, hv_ext k le_rfl]
        simp only [lt_irrefl, ↓reduceDIte, vTop, Matrix.cons_val_zero, Matrix.cons_val_one,
          taylorBase, taylorInhom]
        calc yRest + (IntervalH2Pi.traceOrder (1 - α) 0 d • baseFundSol α μ₀ +
              IntervalH2Pi.evalAt a y.1.1 • inhomKernel μ₀ q)
            = yRest + d := by rw [← hd_comb]
          _ = y.1.1 := by dsimp only [d]; abel
      have hv_mem : v ∈ matrixPolyKer (bvpMatrix q a α β) μ₀ (k + 1) := by
        rw [mem_matrixPolyKer_bvpMatrix_iff]
        intro r hr
        by_cases hrk : r < k
        · have hwC := (mem_matrixPolyKer_bvpMatrix_iff q a α β μ₀ w.1).mp w.2 r hrk
          rw [← hwC]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hlt : r - m < k := by omega
          have hext : vExt v (r - m) = vExt w.1 (r - m) := by
            rw [hv_ext _ (le_of_lt hlt)]; simp [vExt, hlt]
          rw [hext]
        · have hr_eq : r = k := by omega
          subst r
          ext i; fin_cases i
          · have heva := congrArg (IntervalH2Pi.evalAt a) hchain_top
            simp only [chainElem, map_sum, map_add, map_smul, smul_eq_mul] at heva
            simp only [Fin.zero_eta, Finset.sum_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, bvpTaylorCoeff, Matrix.of_apply]
            rw [Finset.sum_range_succ', Nat.sub_zero, hv_ext k le_rfl] at heva ⊢
            simp only [lt_irrefl, ↓reduceDIte, vTop, Matrix.cons_val_zero, Matrix.cons_val_one,
              ↓reduceIte, Nat.succ_ne_zero, sub_zero] at heva ⊢
            have hsum_eq : (∑ x ∈ Finset.range k,
                (vExt v (k - (x + 1)) 0 * IntervalH2Pi.evalAt a (taylorBase α μ₀ (x + 1)) +
                  vExt v (k - (x + 1)) 1 * IntervalH2Pi.evalAt a (taylorInhom q μ₀ (x + 1)))) =
                ∑ x ∈ Finset.range k,
                  (IntervalH2Pi.evalAt a (taylorBase α μ₀ (x + 1)) * vExt v (k - (x + 1)) 0 +
                    IntervalH2Pi.evalAt a (taylorInhom q μ₀ (x + 1)) * vExt v (k - (x + 1)) 1) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsum_eq] at heva
            linear_combination heva
          · have hpi := congrArg (IntervalH2Pi.traceOrder β Real.pi) hchain_top
            rw [hyDom.2] at hpi
            simp only [chainElem, map_sum, map_add, map_smul, smul_eq_mul] at hpi
            simp only [Fin.mk_one, Finset.sum_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, bvpTaylorCoeff, Matrix.of_apply]
            rw [← hpi]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine ⟨⟨v, hv_mem⟩, ?_⟩
      ext1; ext1
      simpa [topRootMap] using hchain_top

/-- Linear isomorphism between `matrixPolyKer (bvpMatrix q a α β) μ₀ k` and
`rootSubspaceStep q a α β μ₀ k`. -/
private noncomputable def rootSubspaceStepEquiv (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ₀ : ℂ)
    (k : ℕ) : matrixPolyKer (bvpMatrix q a α β) μ₀ k ≃ₗ[ℂ] rootSubspaceStep q a α β μ₀ k :=
  LinearEquiv.ofBijective (topRootMap q a α β μ₀ k) (topRootMap_bijective q a α β μ₀ k)

/-! ### 4. Stabilization of root subspaces and multiplicity–order theorem -/

/-- Every finite Jordan step `rootSubspaceStep q a α β μ k` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_rootSubspaceStep (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ)
    (k : ℕ) : Module.Finite ℂ (rootSubspaceStep q a α β μ k) :=
  Module.Finite.equiv (rootSubspaceStepEquiv q a α β μ k)

private lemma analyticOrderNatAt_det_bvpMatrix (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) (μ : ℂ) :
    analyticOrderNatAt (fun z ↦ (bvpMatrix q a α β z).det) μ =
      analyticOrderNatAt (charFun q a α β) μ := by
  have heq : (fun z ↦ (bvpMatrix q a α β z).det) =
      (fun _ ↦ (-1 : ℂ) ^ (α : ℕ)) * charFun q a α β := by
    ext z; exact det_bvpMatrix q ha α β z
  have hc_ne : (-1 : ℂ) ^ (α : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hchar_ana : AnalyticAt ℂ (charFun q a α β) μ :=
    (differentiable_charFun q ha α β).analyticAt μ
  have hord : analyticOrderAt (fun z ↦ (bvpMatrix q a α β z).det) μ =
      analyticOrderAt (charFun q a α β) μ := by
    rw [heq, analyticOrderAt_mul analyticAt_const hchar_ana,
      (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (-1 : ℂ) ^ (α : ℕ)) μ).analyticOrderAt_eq_zero.mpr
        hc_ne, zero_add]
  simp only [analyticOrderNatAt, hord]

/-- Stabilization of the ascending Jordan-chain filtration at
`N = analyticOrderNatAt (charFun q a α β) μ`:
for all $a \in [0, \pi]$, `rootSubspace q a α β μ` equals `rootSubspaceStep q a α β μ N`. -/
theorem rootSubspace_eq_step (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) (μ : ℂ) :
    rootSubspace q a α β μ =
      rootSubspaceStep q a α β μ (analyticOrderNatAt (charFun q a α β) μ) := by
  let N := analyticOrderNatAt (charFun q a α β) μ
  have hdet_ne : (fun z ↦ (bvpMatrix q a α β z).det) ≠ 0 := fun h0 ↦ by
    apply charFun_ne_zero q ha α β
    ext z
    have hz := congrFun h0 z
    rw [det_bvpMatrix q ha α β z] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  have hord_det : analyticOrderNatAt (fun z ↦ (bvpMatrix q a α β z).det) μ = N :=
    analyticOrderNatAt_det_bvpMatrix q ha α β μ
  have hdim : ∀ k ≥ N, Module.finrank ℂ (rootSubspaceStep q a α β μ k) = N := fun k hk ↦ by
    rw [← (rootSubspaceStepEquiv q a α β μ k).finrank_eq]
    exact finrank_matrixPolyKer_eq μ N (differentiable_bvpMatrix q a α β) hdet_ne hord_det hk
  rw [rootSubspace_def]
  refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup (rootSubspaceStep q a α β μ) N)
  by_cases hk : k ≤ N
  · exact rootSubspaceStep_mono q a α β μ hk
  · have hle : N ≤ k := le_of_not_ge hk
    have : FiniteDimensional ℂ (rootSubspaceStep q a α β μ k) :=
      finiteDimensional_rootSubspaceStep q a α β μ k
    have heq := Submodule.eq_of_le_of_finrank_eq
      (rootSubspaceStep_mono q a α β μ hle) ((hdim N le_rfl).trans (hdim k hle).symm)
    rw [heq]

/-- For every $a \in [0, \pi]$, `rootSubspace q a α β μ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_rootSubspace (q : PotentialL2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) (μ : ℂ) : Module.Finite ℂ (rootSubspace q a α β μ) := by
  rw [rootSubspace_eq_step q ha α β μ]
  exact finiteDimensional_rootSubspaceStep q a α β μ _

/-- Operator-theoretic algebraic multiplicity equals the analytic vanishing order of `charFun` at
every spectral parameter $\mu \in \mathbb{C}$. -/
theorem algebraicMultiplicity_eq_analyticOrderNatAt (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) (μ : ℂ) :
    algebraicMultiplicity q a α β μ = analyticOrderNatAt (charFun q a α β) μ := by
  let N := analyticOrderNatAt (charFun q a α β) μ
  have hdet_ne : (fun z ↦ (bvpMatrix q a α β z).det) ≠ 0 := fun h0 ↦ by
    apply charFun_ne_zero q ha α β
    ext z
    have hz := congrFun h0 z
    rw [det_bvpMatrix q ha α β z] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  rw [algebraicMultiplicity_def, rootSubspace_eq_step q ha α β μ,
    ← (rootSubspaceStepEquiv q a α β μ N).finrank_eq]
  exact finrank_matrixPolyKer_eq μ N (differentiable_bvpMatrix q a α β) hdet_ne
    (analyticOrderNatAt_det_bvpMatrix q ha α β μ) le_rfl

/-- Positivity of `algebraicMultiplicity` characterizes eigenvalues of
$\mathcal{B}_{a,\alpha,\beta}(q)$. -/
theorem algebraicMultiplicity_pos_iff_isEigenvalue (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) (μ : ℂ) :
    0 < algebraicMultiplicity q a α β μ ↔ IsEigenvalue q a α β μ := by
  rw [algebraicMultiplicity_eq_analyticOrderNatAt q ha α β μ, isEigenvalue_iff_charFun_eq_zero q ha]
  have hana : AnalyticAt ℂ (charFun q a α β) μ := (differentiable_charFun q ha α β).analyticAt μ
  have htop : analyticOrderAt (charFun q a α β) μ ≠ ⊤ := fun ht ↦
    charFun_ne_zero q ha α β ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ
      (fun z ↦ (differentiable_charFun q ha α β).analyticAt z)).mp ht)
  rw [Nat.pos_iff_ne_zero, ne_eq, analyticOrderNatAt, ENat.toNat_eq_zero, or_iff_left htop,
    hana.analyticOrderAt_eq_zero, not_not]

end Papers.arxiv_2304_02090
end
