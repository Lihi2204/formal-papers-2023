module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2309_16105.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2309_16105.SNR
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Extension to Differentially Private Secure Matrix Multiplication

Formalization of Section 5 (`sec:matrix`) of `arXiv:2309.16105v1`: matrix coding schemes,
the entrywise independent matrix extension `CodingScheme.matrixExtension`, matrix `t`-node
`ε`-differential privacy (`def:edp_matrix`), matrix LMSE, Assumption 5.1 (`assumption2`),
and Theorem 5.1 (`thm:matrix`) part (i) and repaired part (ii) together with the matrix-to-scalar
accuracy SNR invariance identity.

## Main declarations

* `MatrixCodingScheme`: `N`-node matrix secure multiplication coding scheme for `M × L` by `L × K`
  real matrices.
* `CodingScheme.matrixExtension`: independent entrywise matrix extension of a scalar `CodingScheme`.
* `IsMatrixTNodeDP`: matrix `t`-node `ε`-differential privacy (`def:edp_matrix`).
* `matrixMaxNorm`, `IsMatrixInputPair`: entrywise max norm and Assumption 5.1 (`assumption2`).
* `MatrixCodingScheme.matrixLMSE`: worst-case entrywise linear mean square error.
* `thm_matrix_dp_iff`: Theorem 5.1(i), equivalence between scalar and matrix `t`-node `ε`-DP.
* `CodingScheme.matrixExtension_entryLMSE_eq_sum`: entrywise LMSE additive decomposition across
  the inner dimension `L`.
* `thm_matrix_lmse_le`, `thm_matrix_lmse_eq_of_var_eq`: repaired Theorem 5.1(ii) with the sharp
  inner-dimension factor `L` and variance parameter `η`.
* `matrix_snr_eq_scalar_snr`: determinant-ratio SNR invariance under scaling covariances by `L`.

## Source correspondence

* `matrix.tex`, Section 5 (`sec:matrix`, lines 1–192).

## Formalization notes

* `matrix.tex:85` states `LMSE(C_matrix) ≤ sup LMSE(C)` without the inner-dimension factor `L`,
  although the proof establishes `K₁ = L K̄₁` and `K₂ = L K̄₂` so the entrywise error variance
  scales by `L`. The repaired bound `thm_matrix_lmse_le` and equality `thm_matrix_lmse_eq_of_var_eq`
  include the sharp factor `L`.
* `matrix.tex:86` writes "standard deviation `η`" in the equality condition where `matrix.tex:55`
  and `matrix.tex:147` use `η` as the second-moment bound `E[A[m, l]²] = E[B[l, k]²] = η`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Papers.arxiv_2309_16105

/-! ### 1. Matrix Coding Schemes and Independent Entrywise Extension -/

/-- An `N`-node matrix secure multiplication coding scheme for multiplying an `M × L` matrix by
an `L × K` matrix (`matrix.tex:7-12`), specifying noise matrix laws `(μR, μS)`, encoding scalars
`(a, b)`, and affine matrix decoder `C ↦ ∑ i, wᵢ • Cᵢ + W₀`. -/
@[ext]
structure MatrixCodingScheme (M L K N : ℕ) where
  /-- Joint distribution of the `N` noise matrices masking the first input `A`. -/
  μR : Measure (Fin N → Matrix (Fin M) (Fin L) ℝ)
  /-- Joint distribution of the `N` noise matrices masking the second input `B`. -/
  μS : Measure (Fin N → Matrix (Fin L) (Fin K) ℝ)
  /-- Encoding coefficients multiplying input `A` at each computation node. -/
  a : Fin N → ℝ
  /-- Encoding coefficients multiplying input `B` at each computation node. -/
  b : Fin N → ℝ
  /-- Linear decoder weights applied to the `N` node matrix products. -/
  w : Fin N → ℝ
  /-- Additive constant matrix offset of the affine decoder. -/
  W₀ : Matrix (Fin M) (Fin K) ℝ
  /-- `μR` is a probability measure. -/
  isProbR : IsProbabilityMeasure μR
  /-- `μS` is a probability measure. -/
  isProbS : IsProbabilityMeasure μS

attribute [scoped instance] MatrixCodingScheme.isProbR MatrixCodingScheme.isProbS

section MatrixExtensionDefs

variable {M L K N : ℕ}

private lemma measurable_transposeNoiseR :
    Measurable (fun (f : (Fin M × Fin L) → (Fin N → ℝ)) (i : Fin N) (m : Fin M) (l : Fin L) ↦
      f (m, l) i) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval_matrix _ fun m l ↦
    (measurable_pi_apply i).comp (measurable_pi_apply (m, l))

private lemma measurable_transposeNoiseS :
    Measurable (fun (f : (Fin L × Fin K) → (Fin N → ℝ)) (i : Fin N) (l : Fin L) (k : Fin K) ↦
      f (l, k) i) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval_matrix _ fun l k ↦
    (measurable_pi_apply i).comp (measurable_pi_apply (l, k))

private lemma measurable_evalNoise (m : Fin M) (l : Fin L) :
    Measurable (fun R : Fin N → Matrix (Fin M) (Fin L) ℝ ↦ fun i ↦ R i m l) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).eval_matrix

/-- Independent entrywise matrix extension `C_matrix` of a scalar `N`-node coding scheme `C`
(`matrix.tex:7-12`). For each `(m, l)` and `(l, k)`, the length-`N` noise vectors are drawn
independently from `C.μR` and `C.μS`. -/
noncomputable def CodingScheme.matrixExtension (C : CodingScheme N) (M L K : ℕ) :
    MatrixCodingScheme M L K N where
  μR := (Measure.pi (fun _ : Fin M × Fin L ↦ C.μR)).map
    (fun f (i : Fin N) (m : Fin M) (l : Fin L) ↦ f (m, l) i)
  μS := (Measure.pi (fun _ : Fin L × Fin K ↦ C.μS)).map
    (fun f (i : Fin N) (l : Fin L) (k : Fin K) ↦ f (l, k) i)
  a := C.a
  b := C.b
  w := C.w
  W₀ := fun _ _ ↦ C.w₀
  isProbR :=
    (Measure.isProbabilityMeasure_map_iff measurable_transposeNoiseR.aemeasurable).mpr inferInstance
  isProbS :=
    (Measure.isProbabilityMeasure_map_iff measurable_transposeNoiseS.aemeasurable).mpr inferInstance

@[simp] lemma CodingScheme.matrixExtension_μR (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).μR =
      (Measure.pi (fun _ : Fin M × Fin L ↦ C.μR)).map
        (fun f (i : Fin N) (m : Fin M) (l : Fin L) ↦ f (m, l) i) := by rfl

@[simp] lemma CodingScheme.matrixExtension_μS (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).μS =
      (Measure.pi (fun _ : Fin L × Fin K ↦ C.μS)).map
        (fun f (i : Fin N) (l : Fin L) (k : Fin K) ↦ f (l, k) i) := by rfl

@[simp] lemma CodingScheme.matrixExtension_a (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).a = C.a := by rfl

@[simp] lemma CodingScheme.matrixExtension_b (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).b = C.b := by rfl

@[simp] lemma CodingScheme.matrixExtension_w (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).w = C.w := by rfl

@[simp] lemma CodingScheme.matrixExtension_W₀ (C : CodingScheme N) (M L K : ℕ) :
    (C.matrixExtension M L K).W₀ = fun _ _ ↦ C.w₀ := by rfl

/-- Joint probability measure over independent matrix inputs `(A, B)` and noise matrices
`(R̃, S̃)`. -/
noncomputable def MatrixCodingScheme.jointMeasure (MC : MatrixCodingScheme M L K N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) :
    Measure ((Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
      ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ))) :=
  (μA.prod μB).prod (MC.μR.prod MC.μS)

lemma MatrixCodingScheme.jointMeasure_def (MC : MatrixCodingScheme M L K N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) :
    MC.jointMeasure μA μB = (μA.prod μB).prod (MC.μR.prod MC.μS) := by rfl

lemma MatrixCodingScheme.isProbabilityMeasure_jointMeasure (MC : MatrixCodingScheme M L K N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ))
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] :
    IsProbabilityMeasure (MC.jointMeasure μA μB) := by
  rw [MatrixCodingScheme.jointMeasure_def]; infer_instance

/-- Node `i` matrix product `(aᵢ A + R̃ᵢ) * (bᵢ B + S̃ᵢ)` on sample `ω = ((A, B), (R, S))`. -/
def MatrixCodingScheme.nodeOutput (MC : MatrixCodingScheme M L K N) (i : Fin N)
    (ω : (Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
      ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ))) :
    Matrix (Fin M) (Fin K) ℝ :=
  (MC.a i • ω.1.1 + ω.2.1 i) * (MC.b i • ω.1.2 + ω.2.2 i)

@[simp] lemma MatrixCodingScheme.nodeOutput_apply (MC : MatrixCodingScheme M L K N) (i : Fin N)
    (ω : (Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
      ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ))) :
    MC.nodeOutput i ω = (MC.a i • ω.1.1 + ω.2.1 i) * (MC.b i • ω.1.2 + ω.2.2 i) := by rfl

/-- Decoded affine matrix output `C̃ = ∑ i, wᵢ • C̃ᵢ + W₀` (`matrix.tex:43-45`). -/
def MatrixCodingScheme.decodedOutput (MC : MatrixCodingScheme M L K N)
    (ω : (Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
      ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ))) :
    Matrix (Fin M) (Fin K) ℝ :=
  (∑ i : Fin N, MC.w i • MC.nodeOutput i ω) + MC.W₀

lemma MatrixCodingScheme.decodedOutput_def (MC : MatrixCodingScheme M L K N) :
    MC.decodedOutput = fun ω ↦ (∑ i : Fin N, MC.w i • MC.nodeOutput i ω) + MC.W₀ := by rfl

@[simp] lemma MatrixCodingScheme.decodedOutput_apply (MC : MatrixCodingScheme M L K N)
    (ω : (Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
      ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ))) :
    MC.decodedOutput ω = (∑ i : Fin N, MC.w i • MC.nodeOutput i ω) + MC.W₀ := by rfl

/-- Worst-case entrywise Matrix Linear Mean Square Error (`matrix.tex:41-46`):
`LMSE(MC) = max_{m, k} E[((AB)[m, k] - C̃[m, k])²]`. -/
noncomputable def MatrixCodingScheme.matrixLMSE (MC : MatrixCodingScheme M L K N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) : ℝ :=
  sSup { v : ℝ | ∃ (m : Fin M) (k : Fin K),
    v = ∫ ω, ((ω.1.1 * ω.1.2) m k - MC.decodedOutput ω m k) ^ 2 ∂(MC.jointMeasure μA μB) }

lemma MatrixCodingScheme.matrixLMSE_def (MC : MatrixCodingScheme M L K N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) :
    MC.matrixLMSE μA μB = sSup { v : ℝ | ∃ (m : Fin M) (k : Fin K),
      v = ∫ ω, ((ω.1.1 * ω.1.2) m k - MC.decodedOutput ω m k) ^ 2 ∂(MC.jointMeasure μA μB) } := by
  rfl

end MatrixExtensionDefs

/-! ### 2. Matrix Differential Privacy (Definition 5.1 and Theorem 5.1(i)) -/

section MatrixDP

variable {M L K N : ℕ}

/-- Distribution of the colluding set `T`'s `(m, l)`-entry observations
`(aᵢ A[m, l] + R̃ᵢ[m, l])_{i ∈ T}` (`eq:DPdefYmatrix`). -/
noncomputable def MatrixCodingScheme.viewA (MC : MatrixCodingScheme M L K N) (T : Finset (Fin N))
    (A : Matrix (Fin M) (Fin L) ℝ) (m : Fin M) (l : Fin L) : Measure (T → ℝ) :=
  MC.μR.map (fun R (i : T) ↦ MC.a i.1 * A m l + R i.1 m l)

lemma MatrixCodingScheme.viewA_def (MC : MatrixCodingScheme M L K N) (T : Finset (Fin N))
    (A : Matrix (Fin M) (Fin L) ℝ) (m : Fin M) (l : Fin L) :
    MC.viewA T A m l = MC.μR.map (fun R (i : T) ↦ MC.a i.1 * A m l + R i.1 m l) := by rfl

/-- Distribution of the colluding set `T`'s `(l, k)`-entry observations
`(bᵢ B[l, k] + S̃ᵢ[l, k])_{i ∈ T}` (`eq:DPdefZmatrix`). -/
noncomputable def MatrixCodingScheme.viewB (MC : MatrixCodingScheme M L K N) (T : Finset (Fin N))
    (B : Matrix (Fin L) (Fin K) ℝ) (l : Fin L) (k : Fin K) : Measure (T → ℝ) :=
  MC.μS.map (fun S (i : T) ↦ MC.b i.1 * B l k + S i.1 l k)

lemma MatrixCodingScheme.viewB_def (MC : MatrixCodingScheme M L K N) (T : Finset (Fin N))
    (B : Matrix (Fin L) (Fin K) ℝ) (l : Fin L) (k : Fin K) :
    MC.viewB T B l k = MC.μS.map (fun S (i : T) ↦ MC.b i.1 * B l k + S i.1 l k) := by rfl

/-- Matrix `t`-node `ε`-differential privacy (`def:edp_matrix`, `matrix.tex:13-39`): for every
colluding set `T` of size `t` and every pair of matrix inputs `(A₀, B₀)` and `(A₁, B₁)` whose
entrywise difference has max norm at most `1`, every entrywise view is `(ε, 0)`-indistinguishable.
-/
def IsMatrixTNodeDP (MC : MatrixCodingScheme M L K N) (t : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
    ∀ (A₀ A₁ : Matrix (Fin M) (Fin L) ℝ) (B₀ B₁ : Matrix (Fin L) (Fin K) ℝ),
      (∀ m l, |A₀ m l - A₁ m l| ≤ 1) → (∀ l k, |B₀ l k - B₁ l k| ≤ 1) →
      (∀ m l, InformationTheory.IsApproxIndistinguishable ε 0
        (MC.viewA T A₀ m l) (MC.viewA T A₁ m l)) ∧
      (∀ l k, InformationTheory.IsApproxIndistinguishable ε 0
        (MC.viewB T B₀ l k) (MC.viewB T B₁ l k))

lemma isMatrixTNodeDP_def (MC : MatrixCodingScheme M L K N) (t : ℕ) (ε : ℝ) :
    IsMatrixTNodeDP MC t ε =
      (0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
        ∀ (A₀ A₁ : Matrix (Fin M) (Fin L) ℝ) (B₀ B₁ : Matrix (Fin L) (Fin K) ℝ),
          (∀ m l, |A₀ m l - A₁ m l| ≤ 1) → (∀ l k, |B₀ l k - B₁ l k| ≤ 1) →
          (∀ m l, InformationTheory.IsApproxIndistinguishable ε 0
            (MC.viewA T A₀ m l) (MC.viewA T A₁ m l)) ∧
          (∀ l k, InformationTheory.IsApproxIndistinguishable ε 0
            (MC.viewB T B₀ l k) (MC.viewB T B₁ l k))) := by rfl

lemma isMatrixTNodeDP_iff (MC : MatrixCodingScheme M L K N) (t : ℕ) (ε : ℝ) :
    IsMatrixTNodeDP MC t ε ↔
      (0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
        ∀ (A₀ A₁ : Matrix (Fin M) (Fin L) ℝ) (B₀ B₁ : Matrix (Fin L) (Fin K) ℝ),
          (∀ m l, |A₀ m l - A₁ m l| ≤ 1) → (∀ l k, |B₀ l k - B₁ l k| ≤ 1) →
          (∀ m l, InformationTheory.IsApproxIndistinguishable ε 0
            (MC.viewA T A₀ m l) (MC.viewA T A₁ m l)) ∧
          (∀ l k, InformationTheory.IsApproxIndistinguishable ε 0
            (MC.viewB T B₀ l k) (MC.viewB T B₁ l k))) := by rfl

private lemma matrixExtension_map_entryR (C : CodingScheme N) (m : Fin M) (l : Fin L) :
    (C.matrixExtension M L K).μR.map (fun R (i : Fin N) ↦ R i m l) = C.μR := by
  rw [CodingScheme.matrixExtension_μR]
  exact (Measure.map_map (measurable_evalNoise m l) measurable_transposeNoiseR).trans
    (measurePreserving_eval (fun _ : Fin M × Fin L ↦ C.μR) (m, l)).map_eq

private lemma matrixExtension_map_entryS (C : CodingScheme N) (l : Fin L) (k : Fin K) :
    (C.matrixExtension M L K).μS.map (fun S (i : Fin N) ↦ S i l k) = C.μS := by
  rw [CodingScheme.matrixExtension_μS]
  exact (Measure.map_map (measurable_evalNoise l k) measurable_transposeNoiseS).trans
    (measurePreserving_eval (fun _ : Fin L × Fin K ↦ C.μS) (l, k)).map_eq

/-- For `C.matrixExtension M L K`, the `(m, l)`-entry view of `A` equals `C.viewA T (A m l)`. -/
lemma CodingScheme.matrixExtension_viewA (C : CodingScheme N) (T : Finset (Fin N))
    (A : Matrix (Fin M) (Fin L) ℝ) (m : Fin M) (l : Fin L) :
    (C.matrixExtension M L K).viewA T A m l = C.viewA T (A m l) := by
  have h1 : Measurable (fun (r : Fin N → ℝ) (i : T) ↦ C.a i.1 * A m l + r i.1) :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)
  rw [MatrixCodingScheme.viewA_def, CodingScheme.viewA_def, CodingScheme.matrixExtension_a,
    ← matrixExtension_map_entryR (K := K) C m l]
  exact (Measure.map_map h1 (measurable_evalNoise m l)).symm

/-- For `C.matrixExtension M L K`, the `(l, k)`-entry view of `B` equals `C.viewB T (B l k)`. -/
lemma CodingScheme.matrixExtension_viewB (C : CodingScheme N) (T : Finset (Fin N))
    (B : Matrix (Fin L) (Fin K) ℝ) (l : Fin L) (k : Fin K) :
    (C.matrixExtension M L K).viewB T B l k = C.viewB T (B l k) := by
  have h1 : Measurable (fun (s : Fin N → ℝ) (i : T) ↦ C.b i.1 * B l k + s i.1) :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)
  rw [MatrixCodingScheme.viewB_def, CodingScheme.viewB_def, CodingScheme.matrixExtension_b,
    ← matrixExtension_map_entryS (M := M) C l k]
  exact (Measure.map_map h1 (measurable_evalNoise l k)).symm

/-- **Theorem 5.1(i) (`thm:matrix`, `matrix.tex:83`)**: for nonempty matrix dimensions
(`0 < M`, `0 < L`, `0 < K`), a scalar scheme `C` satisfies `t`-node `ε`-DP if and only if its
independent entrywise matrix extension satisfies matrix `t`-node `ε`-DP. -/
theorem thm_matrix_dp_iff {C : CodingScheme N} (hM : 0 < M) (hL : 0 < L) (hK : 0 < K)
    (t : ℕ) (ε : ℝ) :
    IsTNodeDP C t ε ↔ IsMatrixTNodeDP (C.matrixExtension M L K) t ε := by
  rw [isTNodeDP_iff, isMatrixTNodeDP_iff]
  constructor
  · rintro ⟨hε, hDP⟩
    refine ⟨hε, fun T hT A₀ A₁ B₀ B₁ hA hB ↦ ⟨fun m l ↦ ?_, fun l k ↦ ?_⟩⟩
    · rw [C.matrixExtension_viewA, C.matrixExtension_viewA]
      exact (hDP T hT).1 (A₀ m l) (A₁ m l) (hA m l)
    · rw [C.matrixExtension_viewB, C.matrixExtension_viewB]
      exact (hDP T hT).2 (B₀ l k) (B₁ l k) (hB l k)
  · rintro ⟨hε, hMDP⟩
    refine ⟨hε, fun T hT ↦ ⟨fun a₀ a₁ ha ↦ ?_, fun b₀ b₁ hb ↦ ?_⟩⟩
    · have h := (hMDP T hT (Matrix.of fun _ _ ↦ a₀) (Matrix.of fun _ _ ↦ a₁) 0 0
        (fun _ _ ↦ ha) (fun _ _ ↦ by simp)).1 ⟨0, hM⟩ ⟨0, hL⟩
      rwa [C.matrixExtension_viewA, C.matrixExtension_viewA] at h
    · have h := (hMDP T hT 0 0 (Matrix.of fun _ _ ↦ b₀) (Matrix.of fun _ _ ↦ b₁)
        (fun _ _ ↦ by simp) (fun _ _ ↦ hb)).2 ⟨0, hL⟩ ⟨0, hK⟩
      rwa [C.matrixExtension_viewB, C.matrixExtension_viewB] at h

end MatrixDP

/-! ### 3. Entrywise Max Norm and Matrix Input Assumptions (Assumption 5.1) -/

section MatrixInputs

variable {M L K : ℕ}

/-- Entrywise maximum norm `‖A‖_max = max_{m, l} |A m l|` (equal to `0` if `M = 0` or `L = 0`). -/
noncomputable def matrixMaxNorm (A : Matrix (Fin M) (Fin L) ℝ) : ℝ :=
  sSup (Set.range fun p : Fin M × Fin L ↦ |A p.1 p.2|)

lemma matrixMaxNorm_def (A : Matrix (Fin M) (Fin L) ℝ) :
    matrixMaxNorm A = sSup (Set.range fun p : Fin M × Fin L ↦ |A p.1 p.2|) := by rfl

lemma matrixMaxNorm_nonneg (A : Matrix (Fin M) (Fin L) ℝ) : 0 ≤ matrixMaxNorm A :=
  Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact abs_nonneg _)

lemma abs_entry_le_matrixMaxNorm (A : Matrix (Fin M) (Fin L) ℝ) (m : Fin M) (l : Fin L) :
    |A m l| ≤ matrixMaxNorm A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(m, l), rfl⟩

lemma sq_entry_le_sq_matrixMaxNorm (A : Matrix (Fin M) (Fin L) ℝ) (m : Fin M) (l : Fin L) :
    A m l ^ 2 ≤ matrixMaxNorm A ^ 2 := by
  nlinarith [abs_entry_le_matrixMaxNorm A m l, abs_nonneg (A m l), sq_abs (A m l)]

private lemma matrixMaxNorm_eq_finsetSup (A : Matrix (Fin M) (Fin L) ℝ) :
    matrixMaxNorm A = (((Finset.univ : Finset (Fin M × Fin L)).sup
      (fun p ↦ ‖A p.1 p.2‖₊) : NNReal) : ℝ) := by
  rw [matrixMaxNorm_def]
  by_cases hne : (Finset.univ : Finset (Fin M × Fin L)).Nonempty
  · apply le_antisymm
    · refine csSup_le (let ⟨p, _⟩ := hne; ⟨_, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
      exact_mod_cast Finset.le_sup (f := fun q : Fin M × Fin L ↦ ‖A q.1 q.2‖₊) (Finset.mem_univ p)
    · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun q ↦ ‖A q.1 q.2‖₊)
      rw [hp]; exact le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : Set.range (fun p : Fin M × Fin L ↦ |A p.1 p.2|) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _⟩ ↦
        Finset.notMem_empty p (hne ▸ Finset.mem_univ p)
    rw [hempty, Real.sSup_empty, hne, Finset.sup_empty]; simp

private lemma measurable_matrixMaxNorm : Measurable (matrixMaxNorm (M := M) (L := L)) := by
  rw [show (matrixMaxNorm (M := M) (L := L)) = fun A ↦
      (((Finset.univ : Finset (Fin M × Fin L)).sup (fun p ↦ ‖A p.1 p.2‖₊) : NNReal) : ℝ) from
    funext matrixMaxNorm_eq_finsetSup]
  have hsup : ∀ s : Finset (Fin M × Fin L),
      Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ s.sup (fun p ↦ ‖A p.1 p.2‖₊)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s _ ih =>
      have hp : Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ ‖A p.1 p.2‖₊) :=
        (measurable_id.eval_matrix (i := p.1) (j := p.2)).nnNorm
      simpa only [Finset.sup_insert] using hp.max ih
  exact (by fun_prop : Measurable (fun x : NNReal ↦ (x : ℝ))).comp (hsup Finset.univ)

private lemma integrable_sq_matrixMaxNorm {μA : Measure (Matrix (Fin M) (Fin L) ℝ)}
    (hA : ∀ m l, MemLp (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) 2 μA) :
    Integrable (fun A ↦ matrixMaxNorm A ^ 2) μA := by
  have hsum : Integrable (fun A : Matrix (Fin M) (Fin L) ℝ ↦
      ∑ p : Fin M × Fin L, A p.1 p.2 ^ 2) μA :=
    integrable_finsetSum Finset.univ fun p _ ↦ (hA p.1 p.2).integrable_sq
  refine hsum.mono' (measurable_matrixMaxNorm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), matrixMaxNorm_eq_finsetSup]
  by_cases hne : (Finset.univ : Finset (Fin M × Fin L)).Nonempty
  · obtain ⟨p, hp_mem, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun q ↦ ‖A q.1 q.2‖₊)
    rw [hp, show ((‖A p.1 p.2‖₊ : ℝ)) ^ 2 = A p.1 p.2 ^ 2 by simp [Real.norm_eq_abs, sq_abs]]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (A q.1 q.2)) hp_mem
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sup_empty, Finset.sum_empty]; simp

/-- Matrix input pair `(μA, μB)` satisfying the standing zero-mean `L²` conditions (`model.tex:89`)
and Assumption 5.1 (`assumption2`, `matrix.tex:50-65`) with second-moment bound `η`. -/
def IsMatrixInputPair (M L K : ℕ) (η : ℝ)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) : Prop :=
  IsProbabilityMeasure μA ∧ IsProbabilityMeasure μB ∧
  (∀ m l, MemLp (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) 2 μA) ∧
  (∀ l k, MemLp (fun B : Matrix (Fin L) (Fin K) ℝ ↦ B l k) 2 μB) ∧
  (∀ m l, ∫ A, A m l ∂μA = 0) ∧ (∀ l k, ∫ B, B l k ∂μB = 0) ∧
  ∫ A, matrixMaxNorm A ^ 2 ∂μA ≤ η ∧ ∫ B, matrixMaxNorm B ^ 2 ∂μB ≤ η ∧
  (∀ (m : Fin M) (k : Fin K) (i j : Fin L), i ≠ j →
    (∫ A, A m i * A m j ∂μA) * (∫ B, B i k * B j k ∂μB) = 0)

lemma isMatrixInputPair_def (M L K : ℕ) (η : ℝ)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) :
    IsMatrixInputPair M L K η μA μB =
      (IsProbabilityMeasure μA ∧ IsProbabilityMeasure μB ∧
       (∀ m l, MemLp (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) 2 μA) ∧
       (∀ l k, MemLp (fun B : Matrix (Fin L) (Fin K) ℝ ↦ B l k) 2 μB) ∧
       (∀ m l, ∫ A, A m l ∂μA = 0) ∧ (∀ l k, ∫ B, B l k ∂μB = 0) ∧
       ∫ A, matrixMaxNorm A ^ 2 ∂μA ≤ η ∧ ∫ B, matrixMaxNorm B ^ 2 ∂μB ≤ η ∧
       (∀ (m : Fin M) (k : Fin K) (i j : Fin L), i ≠ j →
         (∫ A, A m i * A m j ∂μA) * (∫ B, B i k * B j k ∂μB) = 0)) := by rfl

lemma isMatrixInputPair_iff (M L K : ℕ) (η : ℝ)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ)) :
    IsMatrixInputPair M L K η μA μB ↔
      IsProbabilityMeasure μA ∧ IsProbabilityMeasure μB ∧
      (∀ m l, MemLp (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) 2 μA) ∧
      (∀ l k, MemLp (fun B : Matrix (Fin L) (Fin K) ℝ ↦ B l k) 2 μB) ∧
      (∀ m l, ∫ A, A m l ∂μA = 0) ∧ (∀ l k, ∫ B, B l k ∂μB = 0) ∧
      ∫ A, matrixMaxNorm A ^ 2 ∂μA ≤ η ∧ ∫ B, matrixMaxNorm B ^ 2 ∂μB ≤ η ∧
      (∀ (m : Fin M) (k : Fin K) (i j : Fin L), i ≠ j →
        (∫ A, A m i * A m j ∂μA) * (∫ B, B i k * B j k ∂μB) = 0) := by rfl

/-- Each entry marginal of `μA` under Assumption 5.1 satisfies `IsInputDist η`. -/
lemma IsMatrixInputPair.isInputDist_entryA {η : ℝ}
    {μA : Measure (Matrix (Fin M) (Fin L) ℝ)} {μB : Measure (Matrix (Fin L) (Fin K) ℝ)}
    (h : IsMatrixInputPair M L K η μA μB) (m : Fin M) (l : Fin L) :
    IsInputDist η (μA.map fun A ↦ A m l) := by
  rcases (isMatrixInputPair_iff M L K η μA μB).mp h with ⟨hPA, _, hLA, _, hA0, _, hAmax, _, _⟩
  have hm : Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) := measurable_id.eval_matrix
  rw [isInputDist_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hPA,
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 (hLA m l),
    (integral_map hm.aemeasurable aestronglyMeasurable_id).trans (hA0 m l), ?_⟩
  rw [integral_map hm.aemeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
  exact le_trans (integral_mono (hLA m l).integrable_sq (integrable_sq_matrixMaxNorm hLA)
    (fun A ↦ sq_entry_le_sq_matrixMaxNorm A m l)) hAmax

/-- Each entry marginal of `μB` under Assumption 5.1 satisfies `IsInputDist η`. -/
lemma IsMatrixInputPair.isInputDist_entryB {η : ℝ}
    {μA : Measure (Matrix (Fin M) (Fin L) ℝ)} {μB : Measure (Matrix (Fin L) (Fin K) ℝ)}
    (h : IsMatrixInputPair M L K η μA μB) (l : Fin L) (k : Fin K) :
    IsInputDist η (μB.map fun B ↦ B l k) := by
  rcases (isMatrixInputPair_iff M L K η μA μB).mp h with ⟨_, hPB, _, hLB, _, hB0, _, hBmax, _⟩
  have hm : Measurable (fun B : Matrix (Fin L) (Fin K) ℝ ↦ B l k) := measurable_id.eval_matrix
  rw [isInputDist_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hPB,
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 (hLB l k),
    (integral_map hm.aemeasurable aestronglyMeasurable_id).trans (hB0 l k), ?_⟩
  rw [integral_map hm.aemeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
  exact le_trans (integral_mono (hLB l k).integrable_sq (integrable_sq_matrixMaxNorm hLB)
    (fun B ↦ sq_entry_le_sq_matrixMaxNorm B l k)) hBmax

end MatrixInputs

/-! ### 4. Entrywise LMSE Decomposition and Repaired Theorem 5.1(ii) -/

section MatrixLMSEProof

variable {M L K N : ℕ}

private lemma map_pair_pi_eq_prod {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {u v : ι} (huv : u ≠ v) :
    (Measure.pi μ).map (fun f : ι → α ↦ (f u, f v)) = (μ u).prod (μ v) := by
  classical
  have hmeas : Measurable (fun f : ι → α ↦ (f u, f v)) :=
    (measurable_pi_apply u).prodMk (measurable_pi_apply v)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hpre : (fun f : ι → α ↦ (f u, f v)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun i ↦ if i = u then s else if i = v then t else Set.univ) := by
    ext f; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    exact ⟨fun ⟨hu, hv⟩ i ↦ by split_ifs <;> simp_all,
      fun hf ↦ ⟨by simpa using hf u, by simpa [huv.symm] using hf v⟩⟩
  rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) _
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase u).erase v,
      μ x (if x = u then s else if x = v then t else Set.univ) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  simp [huv.symm, hrest]

private lemma matrixExtension_map_pairR (C : CodingScheme N) (m : Fin M) {l₁ l₂ : Fin L}
    (hne : l₁ ≠ l₂) :
    (C.matrixExtension M L K).μR.map
      (fun R : Fin N → Matrix (Fin M) (Fin L) ℝ ↦
        ((fun i ↦ R i m l₁), (fun i ↦ R i m l₂))) = C.μR.prod C.μR := by
  rw [CodingScheme.matrixExtension_μR]
  exact (Measure.map_map ((measurable_evalNoise m l₁).prodMk (measurable_evalNoise m l₂))
    measurable_transposeNoiseR).trans
    (map_pair_pi_eq_prod (fun _ : Fin M × Fin L ↦ C.μR) fun h ↦ hne (Prod.mk.inj h).2)

private lemma matrixExtension_map_pairS (C : CodingScheme N) {l₁ l₂ : Fin L} (k : Fin K)
    (hne : l₁ ≠ l₂) :
    (C.matrixExtension M L K).μS.map
      (fun S : Fin N → Matrix (Fin L) (Fin K) ℝ ↦
        ((fun i ↦ S i l₁ k), (fun i ↦ S i l₂ k))) = C.μS.prod C.μS := by
  rw [CodingScheme.matrixExtension_μS]
  exact (Measure.map_map ((measurable_evalNoise l₁ k).prodMk (measurable_evalNoise l₂ k))
    measurable_transposeNoiseS).trans
    (map_pair_pi_eq_prod (fun _ : Fin L × Fin K ↦ C.μS) fun h ↦ hne (Prod.mk.inj h).1)

private lemma map_prod_swap_middle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [IsProbabilityMeasure μα] [IsProbabilityMeasure μβ]
    [IsProbabilityMeasure μγ] [IsProbabilityMeasure μδ] :
    ((μα.prod μβ).prod (μγ.prod μδ)).map
      (fun z : (α × β) × (γ × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) =
      (μα.prod μγ).prod (μβ.prod μδ) := by
  have h1 := measurePreserving_prodAssoc μα μβ (μγ.prod μδ)
  have h2 := (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μβ μγ μδ).symm
  have h3 := (MeasurePreserving.id μα).prod
    ((Measure.measurePreserving_swap (μ := μβ) (ν := μγ)).prod (MeasurePreserving.id μδ))
  have h4 := (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μγ μβ μδ)
  have h5 := (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).map_eq

private lemma matrixExtension_map_jointNoisePair (C : CodingScheme N) (m : Fin M) (k : Fin K)
    {l₁ l₂ : Fin L} (hne : l₁ ≠ l₂) :
    ((C.matrixExtension M L K).μR.prod (C.matrixExtension M L K).μS).map
      (fun q : (Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ) ↦
        (((fun i ↦ q.1 i m l₁), (fun i ↦ q.2 i l₁ k)),
         ((fun i ↦ q.1 i m l₂), (fun i ↦ q.2 i l₂ k)))) =
      (C.μR.prod C.μS).prod (C.μR.prod C.μS) := by
  let fR : (Fin N → Matrix (Fin M) (Fin L) ℝ) → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun R ↦ ((fun i ↦ R i m l₁), (fun i ↦ R i m l₂))
  let fS : (Fin N → Matrix (Fin L) (Fin K) ℝ) → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun S ↦ ((fun i ↦ S i l₁ k), (fun i ↦ S i l₂ k))
  let sw : ((Fin N → ℝ) × (Fin N → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) →
      ((Fin N → ℝ) × (Fin N → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) :=
    fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hfR : Measurable fR := (measurable_evalNoise m l₁).prodMk (measurable_evalNoise m l₂)
  have hfS : Measurable fS := (measurable_evalNoise l₁ k).prodMk (measurable_evalNoise l₂ k)
  have hsw : Measurable sw :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  change ((C.matrixExtension M L K).μR.prod (C.matrixExtension M L K).μS).map
    (sw ∘ Prod.map fR fS) = _
  rw [← Measure.map_map hsw (hfR.prodMap hfS), ← Measure.map_prod_map _ _ hfR hfS,
    matrixExtension_map_pairR C m hne, matrixExtension_map_pairS C k hne]
  exact map_prod_swap_middle C.μR C.μR C.μS C.μS

private lemma matrixExtension_map_entryJoint (C : CodingScheme N)
    (μA : Measure (Matrix (Fin M) (Fin L) ℝ)) (μB : Measure (Matrix (Fin L) (Fin K) ℝ))
    [IsProbabilityMeasure μB] (m : Fin M) (l : Fin L) (k : Fin K) :
    ((C.matrixExtension M L K).jointMeasure μA μB).map
      (fun ω ↦ ((ω.1.1 m l, ω.1.2 l k), ((fun i ↦ ω.2.1 i m l), (fun i ↦ ω.2.2 i l k)))) =
      C.jointMeasure (μA.map fun A ↦ A m l) (μB.map fun B ↦ B l k) := by
  have hA : Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) := measurable_id.eval_matrix
  have hB : Measurable (fun B : Matrix (Fin L) (Fin K) ℝ ↦ B l k) := measurable_id.eval_matrix
  have hR := measurable_evalNoise (N := N) m l
  have hS := measurable_evalNoise (N := N) l k
  rw [MatrixCodingScheme.jointMeasure_def, CodingScheme.jointMeasure_def]
  have h1 := Measure.map_prod_map (μA.prod μB)
    ((C.matrixExtension M L K).μR.prod (C.matrixExtension M L K).μS) (hA.prodMap hB) (hR.prodMap hS)
  have h2 := Measure.map_prod_map μA μB hA hB
  have h3 := Measure.map_prod_map (C.matrixExtension M L K).μR (C.matrixExtension M L K).μS hR hS
  calc ((μA.prod μB).prod ((C.matrixExtension M L K).μR.prod (C.matrixExtension M L K).μS)).map
        (fun ω ↦ ((ω.1.1 m l, ω.1.2 l k), ((fun i ↦ ω.2.1 i m l), (fun i ↦ ω.2.2 i l k))))
      = ((μA.prod μB).map (Prod.map (fun A ↦ A m l) (fun B ↦ B l k))).prod
          (((C.matrixExtension M L K).μR.prod (C.matrixExtension M L K).μS).map
            (Prod.map (fun R i ↦ R i m l) (fun S i ↦ S i l k))) := h1.symm
    _ = ((μA.map fun A ↦ A m l).prod (μB.map fun B ↦ B l k)).prod (C.μR.prod C.μS) := by
        rw [← h2, ← h3, matrixExtension_map_entryR C m l, matrixExtension_map_entryS C l k]

private lemma integral_scalarErr_noise {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) (x y : ℝ) :
    ∫ rs : (Fin N → ℝ) × (Fin N → ℝ),
      (x * y - ∑ i : Fin N, C.w i * ((C.a i * x + rs.1 i) * (C.b i * y + rs.2 i)))
      ∂(C.μR.prod C.μS) = (1 - ∑ i : Fin N, C.w i * (C.a i * C.b i)) * (x * y) := by
  rcases (CodingScheme.isZeroMean_iff C).mp hZm with ⟨hZmR, hZmS⟩
  rcases (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm with ⟨hSmR, hSmS⟩
  have hterm_int (i : Fin N) : Integrable (fun rs : (Fin N → ℝ) × (Fin N → ℝ) ↦
      C.w i * ((C.a i * x + rs.1 i) * (C.b i * y + rs.2 i))) (C.μR.prod C.μS) :=
    (((memLp_const (C.a i * x)).add (hSmR i)).mul_prod
      ((memLp_const (C.b i * y)).add (hSmS i))).integrable one_le_two |>.const_mul (C.w i)
  have hterm_val (i : Fin N) : ∫ rs : (Fin N → ℝ) × (Fin N → ℝ),
      C.w i * ((C.a i * x + rs.1 i) * (C.b i * y + rs.2 i)) ∂(C.μR.prod C.μS) =
      C.w i * (C.a i * C.b i) * (x * y) := by
    rw [integral_const_mul, integral_prod_mul (μ := C.μR) (ν := C.μS)
        (fun r ↦ C.a i * x + r i) (fun s ↦ C.b i * y + s i),
      integral_add (integrable_const _) ((hSmR i).integrable one_le_two),
      integral_add (integrable_const _) ((hSmS i).integrable one_le_two),
      integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, one_mul, hZmR i, hZmS i, add_zero, add_zero]; ring
  rw [integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, ← Finset.sum_mul]; ring

/-- **Entrywise LMSE additive decomposition (`matrix.tex:142-187`)**: for a zero-mean
finite-second-moment scalar scheme `C` with `C.w₀ = 0` and matrix inputs satisfying
Assumption 5.1, the squared decoding error at entry `(m, k)` decomposes as the sum over the
inner index `l : Fin L` of the scalar LMSEs on the entry marginals `(A[m, l], B[l, k])`. -/
theorem CodingScheme.matrixExtension_entryLMSE_eq_sum {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) (hw₀ : C.w₀ = 0)
    {η : ℝ} {μA : Measure (Matrix (Fin M) (Fin L) ℝ)}
    {μB : Measure (Matrix (Fin L) (Fin K) ℝ)} (hPair : IsMatrixInputPair M L K η μA μB)
    (m : Fin M) (k : Fin K) :
    ∫ ω, ((ω.1.1 * ω.1.2) m k - (C.matrixExtension M L K).decodedOutput ω m k) ^ 2
      ∂((C.matrixExtension M L K).jointMeasure μA μB) =
      ∑ l : Fin L, C.lmse (μA.map fun A ↦ A m l) (μB.map fun B ↦ B l k) := by
  rcases (isMatrixInputPair_iff M L K η μA μB).mp hPair with ⟨_, hPB, _, _, _, _, _, _, hUncorr⟩
  let MC := C.matrixExtension M L K
  let P := MC.jointMeasure μA μB
  let proj (l : Fin L) :
      (Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) ×
        ((Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ)) →
      (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) :=
    fun ω ↦ ((ω.1.1 m l, ω.1.2 l k), ((fun i ↦ ω.2.1 i m l), (fun i ↦ ω.2.2 i l k)))
  have hproj_meas (l : Fin L) : Measurable (proj l) :=
    ((measurable_fst.comp measurable_fst).eval_matrix.prodMk
      (measurable_snd.comp measurable_fst).eval_matrix).prodMk
      (((measurable_evalNoise m l).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_evalNoise l k).comp (measurable_snd.comp measurable_snd)))
  let E (l : Fin L) := fun ω ↦ (proj l ω).1.1 * (proj l ω).1.2 - C.decodedOutput (proj l ω)
  have hE_lp (l : Fin L) : MemLp (E l) 2 P := by
    have hInA := (isInputDist_iff η _).mp (hPair.isInputDist_entryA m l)
    have hInB := (isInputDist_iff η _).mp (hPair.isInputDist_entryB l k)
    have hmap := matrixExtension_map_entryJoint C μA μB m l k
    have hlp := C.memLp_sub_decodedOutput hSm hInA.2.1 hInB.2.1
    rw [← hmap] at hlp
    exact (memLp_map_measure_iff hlp.aestronglyMeasurable (hproj_meas l).aemeasurable).mp hlp
  have hpt : ∀ ω, ((ω.1.1 * ω.1.2) m k - MC.decodedOutput ω m k) ^ 2 =
      ∑ l₁ : Fin L, ∑ l₂ : Fin L, E l₁ ω * E l₂ ω := fun ω ↦ by
    have hdec : MC.decodedOutput ω m k = ∑ l : Fin L, ∑ i : Fin N,
        C.w i * ((C.a i * ω.1.1 m l + ω.2.1 i m l) * (C.b i * ω.1.2 l k + ω.2.2 i l k)) := by
      have h1 : MC.decodedOutput ω m k =
          (∑ i : Fin N, C.w i * (MC.nodeOutput i ω m k)) + C.w₀ := by
        rw [MatrixCodingScheme.decodedOutput_apply, Matrix.add_apply, Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul, MC, CodingScheme.matrixExtension_w,
          CodingScheme.matrixExtension_W₀]
      rw [h1, hw₀, add_zero]
      have h2 (i : Fin N) : C.w i * MC.nodeOutput i ω m k = ∑ l : Fin L,
          C.w i * ((C.a i * ω.1.1 m l + ω.2.1 i m l) * (C.b i * ω.1.2 l k + ω.2.2 i l k)) := by
        rw [MatrixCodingScheme.nodeOutput_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, MC,
          CodingScheme.matrixExtension_a, CodingScheme.matrixExtension_b]
      simp_rw [h2]; exact Finset.sum_comm
    have hsum : (ω.1.1 * ω.1.2) m k - MC.decodedOutput ω m k = ∑ l : Fin L, E l ω := by
      rw [Matrix.mul_apply, hdec, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [E, proj, CodingScheme.decodedOutput_apply, hw₀, add_zero]
    rw [hsum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.mul_sum _ _ _
  have hdiag (l : Fin L) :
      ∫ ω, E l ω * E l ω ∂P = C.lmse (μA.map fun A ↦ A m l) (μB.map fun B ↦ B l k) := by
    have hInA := (isInputDist_iff η _).mp (hPair.isInputDist_entryA m l)
    have hInB := (isInputDist_iff η _).mp (hPair.isInputDist_entryB l k)
    have hmap := matrixExtension_map_entryJoint C μA μB m l k
    have hint := C.integrable_sq_sub_decodedOutput hSm hInA.2.1 hInB.2.1
    rw [CodingScheme.lmse_def, ← hmap,
      integral_map (hproj_meas l).aemeasurable (by rw [hmap]; exact hint.aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [sq, E])
  have hoff {l₁ l₂ : Fin L} (hne : l₁ ≠ l₂) : ∫ ω, E l₁ ω * E l₂ ω ∂P = 0 := by
    have hint : Integrable (fun ω ↦ E l₁ ω * E l₂ ω)
        ((μA.prod μB).prod (MC.μR.prod MC.μS)) := (hE_lp l₁).integrable_mul (hE_lp l₂)
    change ∫ ω, E l₁ ω * E l₂ ω ∂((μA.prod μB).prod (MC.μR.prod MC.μS)) = 0
    rw [integral_prod _ hint]
    let g (x y : ℝ) (rs : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
      x * y - ∑ i : Fin N, C.w i * ((C.a i * x + rs.1 i) * (C.b i * y + rs.2 i))
    have hg_meas (x y : ℝ) : Measurable (g x y) :=
      measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul
          ((measurable_const.add ((measurable_pi_apply i).comp measurable_fst)).mul
            (measurable_const.add ((measurable_pi_apply i).comp measurable_snd))))
    let pairMap : (Fin N → Matrix (Fin M) (Fin L) ℝ) × (Fin N → Matrix (Fin L) (Fin K) ℝ) →
        ((Fin N → ℝ) × (Fin N → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) :=
      fun q ↦ (((fun i ↦ q.1 i m l₁), (fun i ↦ q.2 i l₁ k)),
               ((fun i ↦ q.1 i m l₂), (fun i ↦ q.2 i l₂ k)))
    have hpairMap_meas : Measurable pairMap :=
      (((measurable_evalNoise m l₁).comp measurable_fst).prodMk
        ((measurable_evalNoise l₁ k).comp measurable_snd)).prodMk
      (((measurable_evalNoise m l₂).comp measurable_fst).prodMk
        ((measurable_evalNoise l₂ k).comp measurable_snd))
    have hinner (p : Matrix (Fin M) (Fin L) ℝ × Matrix (Fin L) (Fin K) ℝ) :
        ∫ q, E l₁ (p, q) * E l₂ (p, q) ∂(MC.μR.prod MC.μS) =
          (1 - ∑ i : Fin N, C.w i * (C.a i * C.b i)) ^ 2 *
            ((p.1 m l₁ * p.1 m l₂) * (p.2 l₁ k * p.2 l₂ k)) := by
      have hFmeas : Measurable (fun z : ((Fin N → ℝ) × (Fin N → ℝ)) ×
          ((Fin N → ℝ) × (Fin N → ℝ)) ↦
          g (p.1 m l₁) (p.2 l₁ k) z.1 * g (p.1 m l₂) (p.2 l₂ k) z.2) :=
        ((hg_meas _ _).comp measurable_fst).mul ((hg_meas _ _).comp measurable_snd)
      have hmap_int := integral_map (μ := MC.μR.prod MC.μS) hpairMap_meas.aemeasurable
        hFmeas.aestronglyMeasurable
      rw [matrixExtension_map_jointNoisePair C m k hne] at hmap_int
      have hfactor : ∫ q, E l₁ (p, q) * E l₂ (p, q) ∂(MC.μR.prod MC.μS) =
          ∫ z, g (p.1 m l₁) (p.2 l₁ k) z.1 * g (p.1 m l₂) (p.2 l₂ k) z.2
            ∂((C.μR.prod C.μS).prod (C.μR.prod C.μS)) := by
        rw [hmap_int]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by
          simp only [E, proj, g, pairMap, CodingScheme.decodedOutput_apply, hw₀, add_zero])
      rw [hfactor, integral_prod_mul (μ := C.μR.prod C.μS) (ν := C.μR.prod C.μS),
        integral_scalarErr_noise hZm hSm, integral_scalarErr_noise hZm hSm]; ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_prod_mul (μ := μA) (ν := μB)
      (fun A ↦ A m l₁ * A m l₂) (fun B ↦ B l₁ k * B l₂ k), hUncorr m k l₁ l₂ hne, mul_zero]
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_finsetSum Finset.univ (f := fun l₁ ω ↦ ∑ l₂ : Fin L, E l₁ ω * E l₂ ω)
      fun l₁ _ ↦ integrable_finsetSum Finset.univ fun l₂ _ ↦
        (hE_lp l₁).integrable_mul (hE_lp l₂)]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun l₂ ω ↦ E l₁ ω * E l₂ ω)
      fun l₂ _ ↦ (hE_lp l₁).integrable_mul (hE_lp l₂), Finset.sum_eq_single l₁]
  · exact hdiag l₁
  · intro l₂ _ hne; exact hoff hne.symm
  · intro hmem; exact absurd (Finset.mem_univ l₁) hmem

/-- For any zero-mean finite-second-moment scalar scheme `C` and any input laws `μa, μb`
satisfying `IsInputDist η`, the scalar LMSE is maximized at `rademacherScaledMeasure η`. -/
lemma CodingScheme.lmse_le_rademacherScaledMeasure {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η)
    {μa μb : Measure ℝ} (ha : IsInputDist η μa) (hb : IsInputDist η μb) :
    C.lmse μa μb ≤ C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
  rcases (isInputDist_iff η μa).mp ha with ⟨_, hLa, ha0, ha2⟩
  rcases (isInputDist_iff η μb).mp hb with ⟨_, hLb, hb0, hb2⟩
  have _ := isProbabilityMeasure_rademacherScaledMeasure η
  have hMS : (Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.a).hadamard (C.posSemidef_noiseCovS hSm)
  have hMR : (Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.b).hadamard (C.posSemidef_noiseCovR hSm)
  have hS_nn : 0 ≤ C.w ⬝ᵥ ((Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j) *ᵥ C.w) := by
    simpa using hMS.dotProduct_mulVec_nonneg C.w
  have hR_nn : 0 ≤ C.w ⬝ᵥ ((Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j) *ᵥ C.w) := by
    simpa using hMR.dotProduct_mulVec_nonneg C.w
  have hprod : (∫ x, x ^ 2 ∂μa) * (∫ x, x ^ 2 ∂μb) ≤ η * η :=
    mul_le_mul ha2 hb2 (integral_nonneg fun _ ↦ sq_nonneg _) hη
  rw [C.lmse_eq_quad hZm hSm hLa hLb ha0 hb0,
    C.lmse_eq_quad hZm hSm (memLp_id_rademacherScaledMeasure η)
      (memLp_id_rademacherScaledMeasure η) (integral_id_rademacherScaledMeasure η)
      (integral_id_rademacherScaledMeasure η), integral_sq_rademacherScaledMeasure hη]
  nlinarith [sq_nonneg (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1),
    mul_le_mul_of_nonneg_right ha2 hS_nn, mul_le_mul_of_nonneg_right hb2 hR_nn]

/-- The worst-case scalar LMSE over `IsInputDist η` is achieved by the symmetric scaled Rademacher
input pair. -/
lemma CodingScheme.sSup_lmse_eq_rademacherScaledMeasure {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) :
    sSup { v : ℝ | ∃ μa μb, IsInputDist η μa ∧ IsInputDist η μb ∧ v = C.lmse μa μb } =
      C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
  have hrad := isInputDist_rademacherScaledMeasure hη
  have hle : ∀ v ∈ { v : ℝ | ∃ μa μb, IsInputDist η μa ∧ IsInputDist η μb ∧ v = C.lmse μa μb },
      v ≤ C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
    rintro v ⟨μa, μb, ha, hb, rfl⟩
    exact C.lmse_le_rademacherScaledMeasure hZm hSm hη ha hb
  exact le_antisymm (csSup_le ⟨_, ⟨_, _, hrad, hrad, rfl⟩⟩ hle)
    (le_csSup ⟨_, hle⟩ ⟨_, _, hrad, hrad, rfl⟩)

private lemma entryLMSE_le_mul_rademacher {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) (hw₀ : C.w₀ = 0) {η : ℝ} (hη : 0 ≤ η)
    {μA : Measure (Matrix (Fin M) (Fin L) ℝ)} {μB : Measure (Matrix (Fin L) (Fin K) ℝ)}
    (hPair : IsMatrixInputPair M L K η μA μB) (m : Fin M) (k : Fin K) :
    ∫ ω, ((ω.1.1 * ω.1.2) m k - (C.matrixExtension M L K).decodedOutput ω m k) ^ 2
        ∂((C.matrixExtension M L K).jointMeasure μA μB) ≤
      (L : ℝ) * C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
  rw [C.matrixExtension_entryLMSE_eq_sum hZm hSm hw₀ hPair m k]
  calc ∑ l : Fin L, C.lmse (μA.map fun A ↦ A m l) (μB.map fun B ↦ B l k)
      ≤ ∑ _l : Fin L, C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) :=
        Finset.sum_le_sum fun l _ ↦
          C.lmse_le_rademacherScaledMeasure hZm hSm hη
            (hPair.isInputDist_entryA m l) (hPair.isInputDist_entryB l k)
    _ = (L : ℝ) * C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Repaired Theorem 5.1(ii) upper bound (`thm:matrix`, `matrix.tex:84-87`)**: under
Assumption 5.1 and `C.w₀ = 0`, the matrix LMSE of `C.matrixExtension M L K` is at most `L` times
the worst-case scalar LMSE over `IsInputDist η`. (Fixes the omitted factor `L` in `matrix.tex:85`.)
-/
theorem thm_matrix_lmse_le {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) (hw₀ : C.w₀ = 0) (hM : 0 < M) (hK : 0 < K)
    {η : ℝ} (hη : 0 ≤ η)
    {μA : Measure (Matrix (Fin M) (Fin L) ℝ)} {μB : Measure (Matrix (Fin L) (Fin K) ℝ)}
    (hPair : IsMatrixInputPair M L K η μA μB) :
    (C.matrixExtension M L K).matrixLMSE μA μB ≤
      (L : ℝ) *
        sSup { v : ℝ | ∃ μa μb, IsInputDist η μa ∧ IsInputDist η μb ∧ v = C.lmse μa μb } := by
  rw [MatrixCodingScheme.matrixLMSE_def, C.sSup_lmse_eq_rademacherScaledMeasure hZm hSm hη]
  exact csSup_le ⟨_, ⟨⟨0, hM⟩, ⟨0, hK⟩, rfl⟩⟩ fun _ ⟨m, k, hv⟩ ↦
    hv ▸ entryLMSE_le_mul_rademacher hZm hSm hw₀ hη hPair m k

/-- **Repaired Theorem 5.1(ii) equality (`thm:matrix`, `matrix.tex:86-87`)**: when every entry of
`A` and `B` achieves second moment (variance) `η`, the matrix LMSE attains `L` times the worst-case
scalar LMSE with equality. (Fixes both the omitted factor `L` in `matrix.tex:85` and the wording
"standard deviation `η`" in `matrix.tex:86`.) -/
theorem thm_matrix_lmse_eq_of_var_eq {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) (hw₀ : C.w₀ = 0) (hM : 0 < M) (hK : 0 < K)
    {η : ℝ} (hη : 0 ≤ η)
    {μA : Measure (Matrix (Fin M) (Fin L) ℝ)} {μB : Measure (Matrix (Fin L) (Fin K) ℝ)}
    (hPair : IsMatrixInputPair M L K η μA μB)
    (hVarA : ∀ m l, ∫ A, A m l ^ 2 ∂μA = η)
    (hVarB : ∀ l k, ∫ B, B l k ^ 2 ∂μB = η) :
    (C.matrixExtension M L K).matrixLMSE μA μB =
      (L : ℝ) *
        sSup { v : ℝ | ∃ μa μb, IsInputDist η μa ∧ IsInputDist η μb ∧ v = C.lmse μa μb } := by
  refine le_antisymm (thm_matrix_lmse_le hZm hSm hw₀ hM hK hη hPair) ?_
  rw [MatrixCodingScheme.matrixLMSE_def, C.sSup_lmse_eq_rademacherScaledMeasure hZm hSm hη]
  have hbdd : BddAbove { v : ℝ | ∃ (m : Fin M) (k : Fin K),
      v = ∫ ω, ((ω.1.1 * ω.1.2) m k - (C.matrixExtension M L K).decodedOutput ω m k) ^ 2
        ∂((C.matrixExtension M L K).jointMeasure μA μB) } :=
    ⟨_, fun _ ⟨m, k, hv⟩ ↦ hv ▸ entryLMSE_le_mul_rademacher hZm hSm hw₀ hη hPair m k⟩
  let m₀ : Fin M := ⟨0, hM⟩
  let k₀ : Fin K := ⟨0, hK⟩
  refine le_csSup hbdd ⟨m₀, k₀, ?_⟩
  rw [C.matrixExtension_entryLMSE_eq_sum hZm hSm hw₀ hPair m₀ k₀]
  have hterm (l : Fin L) :
      C.lmse (μA.map fun A ↦ A m₀ l) (μB.map fun B ↦ B l k₀) =
        C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
    rcases (isInputDist_iff η _).mp (hPair.isInputDist_entryA m₀ l) with ⟨_, hLa, ha0, _⟩
    rcases (isInputDist_iff η _).mp (hPair.isInputDist_entryB l k₀) with ⟨_, hLb, hb0, _⟩
    have _ := isProbabilityMeasure_rademacherScaledMeasure η
    have hsqA : ∫ x, x ^ 2 ∂(μA.map fun A ↦ A m₀ l) = η :=
      (integral_map (measurable_id.eval_matrix (i := m₀) (j := l)).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).trans (hVarA m₀ l)
    have hsqB : ∫ x, x ^ 2 ∂(μB.map fun B ↦ B l k₀) = η :=
      (integral_map (measurable_id.eval_matrix (i := l) (j := k₀)).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).trans (hVarB l k₀)
    rw [C.lmse_eq_accNoiseCov hZm hSm hLa hLb ha0 hb0 hsqA hsqB,
      C.lmse_eq_accNoiseCov hZm hSm (memLp_id_rademacherScaledMeasure η)
        (memLp_id_rademacherScaledMeasure η) (integral_id_rademacherScaledMeasure η)
        (integral_id_rademacherScaledMeasure η) (integral_sq_rademacherScaledMeasure hη)
        (integral_sq_rademacherScaledMeasure hη)]
  simp [hterm, Finset.sum_const, nsmul_eq_mul]

/-- **Accuracy SNR invariance (`matrix.tex:189`)**: scaling both accuracy covariance matrices
`K₁` and `K₂` by a positive inner dimension `L` leaves the determinant-ratio accuracy SNR
unchanged. -/
theorem matrix_snr_eq_scalar_snr {C : CodingScheme N} {L : ℕ} (hL : 0 < L) (η : ℝ) :
    (L • C.accFullCov η).det / (L • C.accNoiseCov η).det - 1 = C.accSNR η := by
  rw [CodingScheme.accSNR_def, ← Nat.cast_smul_eq_nsmul ℝ L (C.accFullCov η),
    ← Nat.cast_smul_eq_nsmul ℝ L (C.accNoiseCov η), Matrix.det_smul, Matrix.det_smul,
    mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hL.ne'))]

end MatrixLMSEProof

end Papers.arxiv_2309_16105
