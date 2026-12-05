module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Roman, Roy T. Forestano,
   Konstantin T. Matchev, Katia Matcheva, Eyup B. Unlu, "Oracle-Preserving Latent Flows",
   arXiv:2302.00806 (v1), https://arxiv.org/abs/2302.00806. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Symmetry Loss Functionals and Lie-Algebra Closure (`arXiv:2302.00806`)

This module formalizes Sections 2 and 3 of Alexander Roman, Roy T. Forestano, Konstantin T.
Matchev, Katia Matcheva, and Eyup B. Unlu, *Oracle-Preserving Latent Flows* (`arXiv:2302.00806v1`,
`main.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Symmetries**: `IsDatasetSymmetry`, `isDatasetSymmetry_def`, `IsOracleSymmetry`,
  `isOracleSymmetry_def`, `isOracleSymmetry_id`, `isOracleSymmetry_comp`,
  `isOracleSymmetry_symm`, `isDatasetSymmetry_of_isOracleSymmetry`, `isDatasetSymmetry_id`,
  `isDatasetSymmetry_comp_of_invariant`.
- **Finite invariance loss**: `invarianceLoss`, `invarianceLoss_def`, `invarianceLoss_nonneg`,
  `invarianceLoss_eq_zero_of_isEmpty`, `invarianceLoss_eq_zero_iff`,
  `invarianceLoss_eq_zero_iff_isDatasetSymmetry`, `isMinOn_invarianceLoss_iff`.
- **Infinitesimal loss & directional limit**: `infinitesimalTransform`,
  `infinitesimalTransform_def`, `infinitesimalNetwork`, `infinitesimalNetwork_def`,
  `realizeEuclidVec_infinitesimalNetwork`, `infinitesimalLoss`, `infinitesimalLoss_def`,
  `infinitesimalLoss_nonneg`, `infinitesimalLoss_eq_zero_of_isEmpty`,
  `infinitesimalLoss_eq_zero_of_eps_zero`, `infinitesimalLoss_eq_zero_iff`,
  `directionalInvarianceLoss`, `directionalInvarianceLoss_def`, `directionalInvarianceLoss_nonneg`,
  `directionalInvarianceLoss_eq_zero_of_isEmpty`, `directionalInvarianceLoss_eq_zero_iff`,
  `tendsto_infinitesimalLoss_zero`.
- **Normalization loss & empirical variance**: `meanSampleNorm`, `meanSampleNorm_def`,
  `normalizationLoss`, `normalizationLoss_def`, `normalizationLoss_nonneg`,
  `normalizationLoss_eq_zero_of_isEmpty`, `variance_sampleNorm_eq`, `normalizationLoss_eq_zero_iff`,
  `isMinOn_normalizationLoss_iff`.
- **Combined generator loss, orthogonality loss & dimension bound**: `generatorLoss`,
  `generatorLoss_def`, `generatorLoss_nonneg`, `generatorLoss_eq_zero_iff`, `orthogonalityLoss`,
  `orthogonalityLoss_def`, `orthogonalityLoss_nonneg`, `orthogonalityLoss_eq_zero_of_isEmpty`,
  `orthogonalityLoss_eq_zero_iff`, `orthogonalityLoss_eq_zero_iff_ne`,
  `card_generators_le_of_norm_ortho`, `card_generators_le_of_orthogonalityLoss`.
- **Frobenius trace & matrix closure loss**: `frobeniusNormSq`, `frobeniusNormSq_def`,
  `frobeniusNormSq_eq_sum_sq`, `frobeniusNormSq_nonneg`, `frobeniusNormSq_eq_zero_iff`,
  `matrixClosureMismatch`, `matrixClosureMismatch_def`, `matrixClosureLoss`,
  `matrixClosureLoss_def`, `matrixClosureLoss_nonneg`, `matrixClosureLoss_eq_zero_iff`,
  `matrixClosureLoss_eq_zero_iff_of_skew`, `lie_mem_span_of_matrixClosureLoss_eq_zero`,
  `exists_rotation_generator_witness`, `exists_closed_and_unclosed_matrixClosureLoss`.

## Source correspondence

From `main.tex` (`arXiv:2302.00806v1`), in namespace
`Papers.arxiv_2302_00806`:

- Section 2:
  `IsDatasetSymmetry`, `IsOracleSymmetry`, `isOracleSymmetry_id`, `isOracleSymmetry_comp`,
  `isOracleSymmetry_symm`, `isDatasetSymmetry_of_isOracleSymmetry`, `isDatasetSymmetry_id`,
  `isDatasetSymmetry_comp_of_invariant`.
- Section 3: `invarianceLoss`, `invarianceLoss_nonneg`,
  `invarianceLoss_eq_zero_of_isEmpty`, `invarianceLoss_eq_zero_iff`,
  `invarianceLoss_eq_zero_iff_isDatasetSymmetry`, `isMinOn_invarianceLoss_iff`.
- Section 3:
  `infinitesimalTransform`, `infinitesimalNetwork`, `realizeEuclidVec_infinitesimalNetwork`,
  `infinitesimalLoss`, `infinitesimalLoss_nonneg`, `infinitesimalLoss_eq_zero_of_isEmpty`,
  `infinitesimalLoss_eq_zero_of_eps_zero`, `infinitesimalLoss_eq_zero_iff`,
  `directionalInvarianceLoss`, `directionalInvarianceLoss_nonneg`,
  `directionalInvarianceLoss_eq_zero_iff`, `tendsto_infinitesimalLoss_zero`.
- Section 3 (`\label{eq:LossNormInfinitesimal}`, Eq. (12)): `meanSampleNorm`,
  `normalizationLoss`, `normalizationLoss_nonneg`, `normalizationLoss_eq_zero_of_isEmpty`,
  `variance_sampleNorm_eq`, `normalizationLoss_eq_zero_iff`, `isMinOn_normalizationLoss_iff`,
  `generatorLoss`, `generatorLoss_nonneg`, `generatorLoss_eq_zero_iff`.
- Section 3: `orthogonalityLoss`, `orthogonalityLoss_nonneg`,
  `orthogonalityLoss_eq_zero_of_isEmpty`, `orthogonalityLoss_eq_zero_iff`,
  `orthogonalityLoss_eq_zero_iff_ne`, `card_generators_le_of_norm_ortho`,
  `card_generators_le_of_orthogonalityLoss`.
- Section 3:
  `frobeniusNormSq`, `frobeniusNormSq_eq_sum_sq`, `frobeniusNormSq_nonneg`,
  `frobeniusNormSq_eq_zero_iff`, `matrixClosureMismatch`, `matrixClosureLoss`,
  `matrixClosureLoss_nonneg`, `matrixClosureLoss_eq_zero_iff`,
  `matrixClosureLoss_eq_zero_iff_of_skew`, `lie_mem_span_of_matrixClosureLoss_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00806

open scoped InnerProductSpace Matrix Topology

/-! ### Oracle and Dataset Symmetries -/

section Symmetries

section

variable {m n k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))

/-- A map `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is a dataset symmetry for
oracle `φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` and samples
`x : Fin m → EuclideanSpace ℝ (Fin n)` when `φ (f (x i)) = φ (x i)` for every `i : Fin m`. -/
def IsDatasetSymmetry (x : Fin m → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, φ (f (x i)) = φ (x i)

lemma isDatasetSymmetry_def (x : Fin m → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDatasetSymmetry φ x f ↔ ∀ i : Fin m, φ (f (x i)) = φ (x i) := Iff.rfl

/-- A map `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is an oracle symmetry for
`φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` when `φ (f z) = φ z` for all `z`. -/
def IsOracleSymmetry (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin n), φ (f z) = φ z

lemma isOracleSymmetry_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOracleSymmetry φ f ↔ ∀ z : EuclideanSpace ℝ (Fin n), φ (f z) = φ z := Iff.rfl

/-- The identity transformation is an oracle symmetry for every oracle `φ`. -/
@[simp]
theorem isOracleSymmetry_id : IsOracleSymmetry φ id := fun _ ↦ rfl

/-- The identity transformation is a dataset symmetry on every dataset `(φ, x)`. -/
@[simp]
theorem isDatasetSymmetry_id (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsDatasetSymmetry φ x id := fun _ ↦ rfl

end

/-- Composition of two oracle symmetries is an oracle symmetry. -/
theorem isOracleSymmetry_comp {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOracleSymmetry φ f) (hg : IsOracleSymmetry φ g) :
    IsOracleSymmetry φ (f ∘ g) :=
  fun z ↦ (hf (g z)).trans (hg z)

/-- The inverse of a bijective oracle symmetry `e` is an oracle symmetry. -/
theorem isOracleSymmetry_symm {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {e : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)}
    (he : IsOracleSymmetry φ e) :
    IsOracleSymmetry φ e.symm :=
  fun z ↦ (he (e.symm z)).symm.trans (congrArg φ (e.apply_symm_apply z))

/-- Every oracle symmetry is a dataset symmetry on any sample family `x`. -/
theorem isDatasetSymmetry_of_isOracleSymmetry {m n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOracleSymmetry φ f) :
    IsDatasetSymmetry φ x f :=
  fun i ↦ hf (x i)

/-- If `f` and `g` are dataset symmetries and `g` maps the sample range `Set.range x` into
itself, then `f ∘ g` is also a dataset symmetry. -/
theorem isDatasetSymmetry_comp_of_invariant {m n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsDatasetSymmetry φ x f) (hg : IsDatasetSymmetry φ x g)
    (hinv : Set.MapsTo g (Set.range x) (Set.range x)) :
    IsDatasetSymmetry φ x (f ∘ g) := by
  intro i
  obtain ⟨j, hj⟩ := hinv (Set.mem_range_self i)
  rw [Function.comp_apply, ← hj, hf j, hj, hg i]

end Symmetries

/-! ### Finite Invariance Loss -/

section InvarianceLoss

variable {m n k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
  (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))

/-- Mean-squared finite invariance loss
`L_inv(φ, x, y, f) = (1 / m) ∑ i, ‖φ (f (x i)) - y i‖ ^ 2`, defined via
`NeuralNetwork.dataLoss x y (φ ∘ f)`. On an empty dataset (`m = 0`), real division totalizes
this loss to `0`. -/
noncomputable def invarianceLoss (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  NeuralNetwork.dataLoss x y (φ ∘ f)

lemma invarianceLoss_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    invarianceLoss φ x y f = NeuralNetwork.dataLoss x y (φ ∘ f) := rfl

/-- `invarianceLoss` is always nonnegative. -/
theorem invarianceLoss_nonneg (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ invarianceLoss φ x y f := NeuralNetwork.dataLoss_nonneg x y (φ ∘ f)

/-- On an empty dataset (`IsEmpty (Fin m)`), `invarianceLoss` vanishes identically. -/
theorem invarianceLoss_eq_zero_of_isEmpty [IsEmpty (Fin m)]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    invarianceLoss φ x y f = 0 := NeuralNetwork.dataLoss_eq_zero_of_isEmpty x y (φ ∘ f)

/-- On a nonempty dataset (`[NeZero m]`), `invarianceLoss` vanishes if and only if
`φ (f (x i)) = y i` at every sample `i : Fin m`. -/
theorem invarianceLoss_eq_zero_iff [NeZero m]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    invarianceLoss φ x y f = 0 ↔ ∀ i : Fin m, φ (f (x i)) = y i :=
  NeuralNetwork.dataLoss_eq_zero_iff x y (φ ∘ f)

/-- On a nonempty dataset (`[NeZero m]`) with oracle-generated labels `y i = φ (x i)`,
`invarianceLoss` vanishes if and only if `f` is a dataset symmetry. -/
theorem invarianceLoss_eq_zero_iff_isDatasetSymmetry [NeZero m]
    (hy : ∀ i : Fin m, y i = φ (x i))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    invarianceLoss φ x y f = 0 ↔ IsDatasetSymmetry φ x f := by
  rw [invarianceLoss_eq_zero_iff, isDatasetSymmetry_def]
  simp only [hy]

/-- Global optimality for `invarianceLoss`: on a nonempty dataset (`[NeZero m]`) with
oracle-generated labels `y i = φ (x i)`, a map `f` globally minimizes `invarianceLoss φ x y` over
`Set.univ` if and only if `f` is a dataset symmetry. -/
theorem isMinOn_invarianceLoss_iff [NeZero m] (hy : ∀ i : Fin m, y i = φ (x i))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsMinOn (invarianceLoss φ x y) Set.univ f ↔ IsDatasetSymmetry φ x f := by
  rw [← invarianceLoss_eq_zero_iff_isDatasetSymmetry φ x y hy f]
  constructor
  · intro hmin
    have hid : invarianceLoss φ x y id = 0 :=
      (invarianceLoss_eq_zero_iff_isDatasetSymmetry φ x y hy id).mpr (isDatasetSymmetry_id φ x)
    exact le_antisymm (hid ▸ hmin (Set.mem_univ id)) (invarianceLoss_nonneg φ x y f)
  · intro hf0 g _
    rw [hf0]
    exact invarianceLoss_nonneg φ x y g

end InvarianceLoss

/-! ### Infinitesimal Transformations, ReLU Network Realization, and Directional Limit -/

section InfinitesimalTransform

section

variable {n : ℕ} (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (z : EuclideanSpace ℝ (Fin n))

/-- Infinitesimal transformation `δF(z) = z + ε • g(z)` generated by vector field
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` with step size `ε : ℝ`. -/
def infinitesimalTransform : EuclideanSpace ℝ (Fin n) := z + ε • g z

lemma infinitesimalTransform_def : infinitesimalTransform ε g z = z + ε • g z := rfl

@[simp, grind =]
lemma infinitesimalTransform_apply (i : Fin n) :
    infinitesimalTransform ε g z i = z i + ε * g z i := rfl

end

@[simp, grind =]
lemma infinitesimalTransform_zero_step {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    infinitesimalTransform 0 g z = z := by
  simp [infinitesimalTransform_def]

@[simp, grind =]
lemma infinitesimalTransform_zero_field {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    infinitesimalTransform ε (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z = z := by
  simp [infinitesimalTransform_def]

section Network

variable (n : ℕ) (ε : ℝ) (G : NeuralNetwork.ANN) (hin : G.inDim = n) (hout : G.outDim = n)

/-- Feedforward ReLU neural network realizing `z ↦ z + ε • G(z)` on `ℝ^n` via
`NeuralNetwork.ANN.linearCombRelu` applied to `NeuralNetwork.ANN.idRelu n` and `G`. -/
def infinitesimalNetwork : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.linearCombRelu n n ![1, ε] ![NeuralNetwork.ANN.idRelu n, G]
    (fun k ↦ by fin_cases k <;> simp [hin])
    (fun k ↦ by fin_cases k <;> simp [hout])

lemma infinitesimalNetwork_def :
    infinitesimalNetwork n ε G hin hout =
      NeuralNetwork.ANN.linearCombRelu n n ![1, ε] ![NeuralNetwork.ANN.idRelu n, G]
        (fun k ↦ by fin_cases k <;> simp [hin])
        (fun k ↦ by fin_cases k <;> simp [hout]) := rfl

@[simp, grind =]
lemma inDim_infinitesimalNetwork : (infinitesimalNetwork n ε G hin hout).inDim = n := rfl

@[simp, grind =]
lemma outDim_infinitesimalNetwork : (infinitesimalNetwork n ε G hin hout).outDim = n := rfl

/-- Under `NeuralNetwork.relu`, the Euclidean vector realization of `infinitesimalNetwork n ε G`
equals `infinitesimalTransform ε (G.realizeEuclidVec NeuralNetwork.relu hin hout)`. -/
@[simp, grind =]
theorem realizeEuclidVec_infinitesimalNetwork (z : EuclideanSpace ℝ (Fin n)) :
    (infinitesimalNetwork n ε G hin hout).realizeEuclidVec NeuralNetwork.relu
        (inDim_infinitesimalNetwork n ε G hin hout)
        (outDim_infinitesimalNetwork n ε G hin hout) z =
      infinitesimalTransform ε (G.realizeEuclidVec NeuralNetwork.relu hin hout) z := by
  ext i
  have h1 := congrFun (NeuralNetwork.ANN.realize_linearCombRelu n n ![1, ε]
    ![NeuralNetwork.ANN.idRelu n, G]
    (fun k ↦ by fin_cases k <;> simp [hin])
    (fun k ↦ by fin_cases k <;> simp [hout]) z.ofLp) i
  change (infinitesimalNetwork n ε G hin hout).realize NeuralNetwork.relu z.ofLp i =
    z i + ε * G.realizeEuclidVec NeuralNetwork.relu hin hout z i
  refine h1.trans ?_
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply,
    NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.ofLp_realizeEuclidVec, smul_eq_mul,
    add_left_inj]
  exact congrFun (NeuralNetwork.ANN.realize_idRelu n z.ofLp) i

end Network

end InfinitesimalTransform

section InfinitesimalLoss

section Core

variable {m n k : ℕ} (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
  (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Infinitesimal invariance loss
`L_inf(ε, φ, x, y, g) = (1 / (m * ε ^ 2)) ∑ i, ‖φ (x i + ε • g (x i)) - y i‖ ^ 2`.
On an empty dataset (`m = 0`) or at `ε = 0`, real division totalizes this loss to `0`. -/
noncomputable def infinitesimalLoss : ℝ :=
  (∑ i : Fin m, ‖φ (infinitesimalTransform ε g (x i)) - y i‖ ^ 2) / ((m : ℝ) * ε ^ 2)

lemma infinitesimalLoss_def :
    infinitesimalLoss ε φ x y g =
      (∑ i : Fin m, ‖φ (infinitesimalTransform ε g (x i)) - y i‖ ^ 2) / ((m : ℝ) * ε ^ 2) := rfl

lemma infinitesimalLoss_eq_invarianceLoss_div :
    infinitesimalLoss ε φ x y g =
      invarianceLoss φ x y (infinitesimalTransform ε g) / ε ^ 2 := by
  rw [infinitesimalLoss_def, invarianceLoss_def, NeuralNetwork.dataLoss_def, Fintype.card_fin,
    div_div]
  rfl

/-- `infinitesimalLoss` is always nonnegative. -/
theorem infinitesimalLoss_nonneg : 0 ≤ infinitesimalLoss ε φ x y g := by
  rw [infinitesimalLoss_def]; positivity

/-- On an empty dataset (`IsEmpty (Fin m)`), `infinitesimalLoss` vanishes identically. -/
theorem infinitesimalLoss_eq_zero_of_isEmpty [IsEmpty (Fin m)] :
    infinitesimalLoss ε φ x y g = 0 := by simp [infinitesimalLoss_def]

end Core

/-- At `ε = 0`, `infinitesimalLoss` vanishes by totalized real division. -/
@[simp, grind =]
theorem infinitesimalLoss_eq_zero_of_eps_zero {m n k : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    infinitesimalLoss 0 φ x y g = 0 := by
  simp [infinitesimalLoss_def]

/-- On a nonempty dataset (`[NeZero m]`) with nonzero step size `ε ≠ 0`, `infinitesimalLoss`
vanishes if and only if `φ (infinitesimalTransform ε g (x i)) = y i` at every sample `i`. -/
theorem infinitesimalLoss_eq_zero_iff {m n k : ℕ} [NeZero m] {ε : ℝ} (hε : ε ≠ 0)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    infinitesimalLoss ε φ x y g = 0 ↔
      ∀ i : Fin m, φ (infinitesimalTransform ε g (x i)) = y i := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hden : (m : ℝ) * ε ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hε)
  rw [infinitesimalLoss_def, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

section Directional

variable {m n k : ℕ}
  (Dφ : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)))
  (x : Fin m → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- First-order directional invariance loss
`L_dir(Dφ, x, g) = (1 / m) ∑ i, ‖Dφ i (g (x i))‖ ^ 2`, obtained as the `ε → 0` limit of
`infinitesimalLoss ε φ x y g`. On an empty dataset (`m = 0`), real division totalizes this loss
to `0`. -/
noncomputable def directionalInvarianceLoss : ℝ :=
  (∑ i : Fin m, ‖Dφ i (g (x i))‖ ^ 2) / (m : ℝ)

lemma directionalInvarianceLoss_def :
    directionalInvarianceLoss Dφ x g = (∑ i : Fin m, ‖Dφ i (g (x i))‖ ^ 2) / (m : ℝ) := rfl

/-- `directionalInvarianceLoss` is always nonnegative. -/
theorem directionalInvarianceLoss_nonneg : 0 ≤ directionalInvarianceLoss Dφ x g := by
  rw [directionalInvarianceLoss_def]; positivity

/-- On an empty dataset (`IsEmpty (Fin m)`), `directionalInvarianceLoss` vanishes identically. -/
theorem directionalInvarianceLoss_eq_zero_of_isEmpty [IsEmpty (Fin m)] :
    directionalInvarianceLoss Dφ x g = 0 := by simp [directionalInvarianceLoss_def]

/-- On a nonempty dataset (`[NeZero m]`), `directionalInvarianceLoss` vanishes if and only if
`Dφ i (g (x i)) = 0` at every sample `i : Fin m`. -/
theorem directionalInvarianceLoss_eq_zero_iff [NeZero m] :
    directionalInvarianceLoss Dφ x g = 0 ↔ ∀ i : Fin m, Dφ i (g (x i)) = 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [directionalInvarianceLoss_def, div_eq_zero_iff, or_iff_left hm,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

end Directional

/-- As `ε → 0` along `𝓝[≠] 0`, when `y i = φ (x i)` and `φ` has Fréchet derivative `Dφ i` at
each sample `x i`, `infinitesimalLoss ε φ x y g` converges to `directionalInvarianceLoss Dφ x g`. -/
theorem tendsto_infinitesimalLoss_zero {m n k : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (Dφ : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hy : ∀ i : Fin m, y i = φ (x i)) (hφ : ∀ i : Fin m, HasFDerivAt φ (Dφ i) (x i)) :
    Filter.Tendsto (fun ε : ℝ ↦ infinitesimalLoss ε φ x y g) (𝓝[≠] 0)
      (𝓝 (directionalInvarianceLoss Dφ x g)) := by
  have hterm : ∀ i : Fin m,
      Filter.Tendsto
        (fun ε : ℝ ↦ ‖φ (infinitesimalTransform ε g (x i)) - y i‖ ^ 2 / ε ^ 2)
        (𝓝[≠] 0) (𝓝 (‖Dφ i (g (x i))‖ ^ 2)) := by
    intro i
    have hline : HasDerivAt (fun ε : ℝ ↦ x i + ε • g (x i)) (g (x i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g (x i))).const_add (x i)
    have hφ0 : HasFDerivAt φ (Dφ i) (x i + (0 : ℝ) • g (x i)) := by simpa using hφ i
    have hslope : Filter.Tendsto
        (slope (fun ε : ℝ ↦ φ (x i + ε • g (x i))) 0) (𝓝[≠] 0) (𝓝 (Dφ i (g (x i)))) :=
      hasDerivAt_iff_tendsto_slope.mp (hφ0.comp_hasDerivAt 0 hline)
    have hsq : Filter.Tendsto
        (fun ε : ℝ ↦ ‖slope (fun t : ℝ ↦ φ (x i + t • g (x i))) 0 ε‖ ^ 2)
        (𝓝[≠] 0) (𝓝 (‖Dφ i (g (x i))‖ ^ 2)) :=
      ((continuous_norm.tendsto _).comp hslope).pow 2
    refine hsq.congr fun ε ↦ ?_
    rw [slope_def_module, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      inv_mul_eq_div, infinitesimalTransform_def, hy i]
    simp only [zero_smul, add_zero]
  have hsum : Filter.Tendsto
      (fun ε : ℝ ↦
        (∑ i : Fin m, ‖φ (infinitesimalTransform ε g (x i)) - y i‖ ^ 2 / ε ^ 2) / (m : ℝ))
      (𝓝[≠] 0) (𝓝 ((∑ i : Fin m, ‖Dφ i (g (x i))‖ ^ 2) / (m : ℝ))) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).div_const (m : ℝ)
  refine hsum.congr fun ε ↦ ?_
  rw [← Finset.sum_div, div_div, mul_comm (ε ^ 2) (m : ℝ), infinitesimalLoss_def]

end InfinitesimalLoss

/-! ### Normalization Loss and Empirical Variance -/

section NormalizationLoss

variable {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Empirical mean of sample norms `meanSampleNorm x g = (1 / m) ∑ i, ‖g (x i)‖`.
On an empty dataset (`m = 0`), real division totalizes this quantity to `0`. -/
noncomputable def meanSampleNorm : ℝ := (∑ i : Fin m, ‖g (x i)‖) / (m : ℝ)

lemma meanSampleNorm_def :
    meanSampleNorm x g = (∑ i : Fin m, ‖g (x i)‖) / (m : ℝ) := rfl

/-- Generator normalization loss
`L_norm(x, g) = (1 / m) ∑ i, ((‖g (x i)‖ - 1) ^ 2 + (‖g (x i)‖ - meanSampleNorm x g) ^ 2)`.
On an empty dataset (`m = 0`), real division totalizes this loss to `0`. -/
noncomputable def normalizationLoss : ℝ :=
  (∑ i : Fin m, (‖g (x i)‖ - 1) ^ 2) / (m : ℝ) +
    (∑ i : Fin m, (‖g (x i)‖ - meanSampleNorm x g) ^ 2) / (m : ℝ)

lemma normalizationLoss_def :
    normalizationLoss x g =
      (∑ i : Fin m, (‖g (x i)‖ - 1) ^ 2) / (m : ℝ) +
        (∑ i : Fin m, (‖g (x i)‖ - meanSampleNorm x g) ^ 2) / (m : ℝ) := rfl

/-- `normalizationLoss` is always nonnegative. -/
theorem normalizationLoss_nonneg : 0 ≤ normalizationLoss x g := by
  rw [normalizationLoss_def]; positivity

/-- On an empty dataset (`IsEmpty (Fin m)`), `normalizationLoss` vanishes identically. -/
theorem normalizationLoss_eq_zero_of_isEmpty [IsEmpty (Fin m)] :
    normalizationLoss x g = 0 := by simp [normalizationLoss_def]

/-- Empirical variance identity for sample generator norms:
`(1 / m) ∑ i, (‖g (x i)‖ - meanSampleNorm x g) ^ 2` equals
`(1 / m) ∑ i, ‖g (x i)‖ ^ 2 - meanSampleNorm x g ^ 2`. -/
theorem variance_sampleNorm_eq :
    (∑ i : Fin m, (‖g (x i)‖ - meanSampleNorm x g) ^ 2) / (m : ℝ) =
      (∑ i : Fin m, ‖g (x i)‖ ^ 2) / (m : ℝ) - meanSampleNorm x g ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [meanSampleNorm_def]
  · have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hsum : ∑ i : Fin m, ‖g (x i)‖ = (m : ℝ) * meanSampleNorm x g := by
      rw [meanSampleNorm_def, mul_div_cancel₀ _ hm]
    set μ := meanSampleNorm x g
    have hexp : ∑ i : Fin m, (‖g (x i)‖ - μ) ^ 2 =
        (∑ i : Fin m, ‖g (x i)‖ ^ 2) - (m : ℝ) * μ ^ 2 := by
      calc ∑ i : Fin m, (‖g (x i)‖ - μ) ^ 2
          = ∑ i : Fin m, (‖g (x i)‖ ^ 2 - 2 * μ * ‖g (x i)‖ + μ ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = (∑ i : Fin m, ‖g (x i)‖ ^ 2) - 2 * μ * (∑ i : Fin m, ‖g (x i)‖) +
              (m : ℝ) * μ ^ 2 := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ i : Fin m, ‖g (x i)‖ ^ 2) - (m : ℝ) * μ ^ 2 := by
              rw [hsum]
              ring
    rw [hexp, sub_div, mul_div_cancel_left₀ _ hm]

/-- On a nonempty dataset (`[NeZero m]`), `normalizationLoss` vanishes if and only if
`‖g (x i)‖ = 1` at every sample `i : Fin m`. -/
theorem normalizationLoss_eq_zero_iff [NeZero m] :
    normalizationLoss x g = 0 ↔ ∀ i : Fin m, ‖g (x i)‖ = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h1 : 0 ≤ (∑ i : Fin m, (‖g (x i)‖ - 1) ^ 2) / (m : ℝ) := by positivity
  have h2 : 0 ≤ (∑ i : Fin m, (‖g (x i)‖ - meanSampleNorm x g) ^ 2) / (m : ℝ) := by positivity
  rw [normalizationLoss_def, add_eq_zero_iff_of_nonneg h1 h2]
  constructor
  · rintro ⟨ht1, _⟩ i
    rw [div_eq_zero_iff, or_iff_left hm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at ht1
    have hi := ht1 i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, sub_eq_zero] at hi
    exact hi
  · intro hnorm
    have hmean : meanSampleNorm x g = 1 := by
      rw [meanSampleNorm_def]
      simp [hnorm, hm]
    simp [hnorm, hmean]

/-- Global optimality for `normalizationLoss`: on a nonempty dataset (`[NeZero m]`) in a
positive-dimensional space (`[NeZero n]`), `g` globally minimizes `normalizationLoss x` over
`Set.univ` if and only if `‖g (x i)‖ = 1` at every sample `i : Fin m`. -/
theorem isMinOn_normalizationLoss_iff [NeZero m] [NeZero n] :
    IsMinOn (normalizationLoss x) Set.univ g ↔ ∀ i : Fin m, ‖g (x i)‖ = 1 := by
  rw [← normalizationLoss_eq_zero_iff x g]
  constructor
  · intro hmin
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ)
    have hg₀_norm : ∀ i : Fin m, ‖g₀ (x i)‖ = 1 := fun _ ↦ by
      simp [g₀, PiLp.norm_single]
    have hg₀ : normalizationLoss x g₀ = 0 :=
      (normalizationLoss_eq_zero_iff x g₀).mpr hg₀_norm
    exact le_antisymm (hg₀ ▸ hmin (Set.mem_univ g₀)) (normalizationLoss_nonneg x g)
  · intro hg0 h _
    rw [hg0]
    exact normalizationLoss_nonneg x h

end NormalizationLoss

/-! ### Combined Generator Loss, Orthogonality Loss, and Generator Dimension Bound -/

section GeneratorAndOrthogonality

section Generator

variable {m n k : ℕ} (ε hNorm : ℝ)
  (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
  (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Combined single-generator loss `L_gen(ε, hNorm, φ, x, y, g) = L_inf + hNorm * L_norm`. -/
noncomputable def generatorLoss : ℝ :=
  infinitesimalLoss ε φ x y g + hNorm * normalizationLoss x g

lemma generatorLoss_def :
    generatorLoss ε hNorm φ x y g =
      infinitesimalLoss ε φ x y g + hNorm * normalizationLoss x g := rfl

/-- `generatorLoss` is nonnegative whenever `0 ≤ hNorm`. -/
theorem generatorLoss_nonneg (hh : 0 ≤ hNorm) : 0 ≤ generatorLoss ε hNorm φ x y g :=
  add_nonneg (infinitesimalLoss_nonneg ε φ x y g)
    (mul_nonneg hh (normalizationLoss_nonneg x g))

end Generator

/-- On a nonempty dataset (`[NeZero m]`) with `ε ≠ 0` and `0 < hNorm`, `generatorLoss` vanishes
if and only if `g` achieves zero `ε`-step invariance error and unit sample norm at all samples. -/
theorem generatorLoss_eq_zero_iff {m n k : ℕ} [NeZero m] {ε hNorm : ℝ}
    (hε : ε ≠ 0) (hh : 0 < hNorm)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    generatorLoss ε hNorm φ x y g = 0 ↔
      (∀ i : Fin m, φ (infinitesimalTransform ε g (x i)) = y i) ∧
        (∀ i : Fin m, ‖g (x i)‖ = 1) := by
  rw [generatorLoss_def,
    add_eq_zero_iff_of_nonneg (infinitesimalLoss_nonneg ε φ x y g)
      (mul_nonneg hh.le (normalizationLoss_nonneg x g)),
    mul_eq_zero, or_iff_right hh.ne',
    infinitesimalLoss_eq_zero_iff hε, normalizationLoss_eq_zero_iff]

/-- Dimension bound on orthogonal unit-normalized generators: if `ng` generator vector fields
`g : Fin ng → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` are unit-normalized and
pairwise orthogonal at a sample point `z : EuclideanSpace ℝ (Fin n)`, then `ng ≤ n`. -/
theorem card_generators_le_of_norm_ortho {n ng : ℕ}
    (g : Fin ng → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (hnorm : ∀ α : Fin ng, ‖g α z‖ = 1)
    (hortho : ∀ α β : Fin ng, α ≠ β → ⟪g α z, g β z⟫_ℝ = 0) :
    ng ≤ n := by
  have hon : Orthonormal ℝ (fun α : Fin ng ↦ g α z) := by
    rw [orthonormal_iff_ite]
    intro α β
    split_ifs with heq
    · subst heq
      rw [real_inner_self_eq_norm_sq, hnorm α, one_pow]
    · exact hortho α β heq
  simpa using hon.linearIndependent.fintype_card_le_finrank

section OrthogonalityLoss

variable {m n ng : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
  (g : Fin ng → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Multi-generator orthogonality loss
`L_ortho(x, g) = (1 / m) ∑ i, ∑ α, ∑ β, if α < β then ⟪g α (x i), g β (x i)⟫_ℝ ^ 2 else 0`.
On an empty dataset (`m = 0`), real division totalizes this loss to `0`. -/
noncomputable def orthogonalityLoss : ℝ :=
  (∑ i : Fin m, ∑ α : Fin ng, ∑ β : Fin ng,
    if α < β then ⟪g α (x i), g β (x i)⟫_ℝ ^ 2 else 0) / (m : ℝ)

lemma orthogonalityLoss_def :
    orthogonalityLoss x g =
      (∑ i : Fin m, ∑ α : Fin ng, ∑ β : Fin ng,
        if α < β then ⟪g α (x i), g β (x i)⟫_ℝ ^ 2 else 0) / (m : ℝ) := rfl

private lemma orthoTerm_nonneg (z : EuclideanSpace ℝ (Fin n)) (α β : Fin ng) :
    0 ≤ if α < β then ⟪g α z, g β z⟫_ℝ ^ 2 else 0 := by
  split_ifs <;> positivity

/-- `orthogonalityLoss` is always nonnegative. -/
theorem orthogonalityLoss_nonneg : 0 ≤ orthogonalityLoss x g := by
  rw [orthogonalityLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ orthoTerm_nonneg g (x i) α β) (Nat.cast_nonneg m)

/-- On an empty dataset (`IsEmpty (Fin m)`), `orthogonalityLoss` vanishes identically. -/
theorem orthogonalityLoss_eq_zero_of_isEmpty [IsEmpty (Fin m)] :
    orthogonalityLoss x g = 0 := by
  simp [orthogonalityLoss_def]

/-- On a nonempty dataset (`[NeZero m]`), `orthogonalityLoss` vanishes if and only if
`⟪g α (x i), g β (x i)⟫_ℝ = 0` for all samples `i` and ordered pairs `α < β`. -/
theorem orthogonalityLoss_eq_zero_iff [NeZero m] :
    orthogonalityLoss x g = 0 ↔
      ∀ (i : Fin m) (α β : Fin ng), α < β → ⟪g α (x i), g β (x i)⟫_ℝ = 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [orthogonalityLoss_def, div_eq_zero_iff, or_iff_left hm]
  constructor
  · intro h i α β hlt
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun α' _ ↦
      Finset.sum_nonneg fun β' _ ↦ orthoTerm_nonneg g (x i') α' β').mp h i (Finset.mem_univ i)
    have hα := (Finset.sum_eq_zero_iff_of_nonneg fun α' _ ↦
      Finset.sum_nonneg fun β' _ ↦ orthoTerm_nonneg g (x i) α' β').mp hi α (Finset.mem_univ α)
    have hβ := (Finset.sum_eq_zero_iff_of_nonneg fun β' _ ↦
      orthoTerm_nonneg g (x i) α β').mp hα β (Finset.mem_univ β)
    simpa [hlt] using hβ
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    split_ifs with hlt
    · simp [h i α β hlt]
    · rfl

/-- On a nonempty dataset (`[NeZero m]`), `orthogonalityLoss` vanishes if and only if
`⟪g α (x i), g β (x i)⟫_ℝ = 0` for all samples `i` and distinct generator indices `α ≠ β`. -/
theorem orthogonalityLoss_eq_zero_iff_ne [NeZero m] :
    orthogonalityLoss x g = 0 ↔
      ∀ (i : Fin m) (α β : Fin ng), α ≠ β → ⟪g α (x i), g β (x i)⟫_ℝ = 0 := by
  rw [orthogonalityLoss_eq_zero_iff]
  constructor
  · intro h i α β hne
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact h i α β hlt
    · exact absurd rfl hne
    · rw [real_inner_comm]
      exact h i β α hgt
  · intro h i α β hlt
    exact h i α β (ne_of_lt hlt)

/-- Dataset dimension bound: on a nonempty dataset (`[NeZero m]`), if `ng` generator fields
achieve zero `normalizationLoss` individually and zero `orthogonalityLoss` jointly, then
`ng ≤ n`. -/
theorem card_generators_le_of_orthogonalityLoss [NeZero m]
    (hnorm : ∀ α : Fin ng, normalizationLoss x (g α) = 0)
    (hortho : orthogonalityLoss x g = 0) :
    ng ≤ n := by
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  exact card_generators_le_of_norm_ortho g (x i₀)
    (fun α ↦ (normalizationLoss_eq_zero_iff x (g α)).mp (hnorm α) i₀)
    ((orthogonalityLoss_eq_zero_iff_ne x g).mp hortho i₀)

end OrthogonalityLoss

end GeneratorAndOrthogonality

/-! ### Frobenius Trace and Matrix Closure Loss -/

section MatrixClosureLoss

section Frobenius

variable {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℝ)

/-- Squared Frobenius norm `‖C‖_F ^ 2 = Tr(Cᵀ * C)` of a real `p × q` matrix
`C : Matrix (Fin p) (Fin q) ℝ`. -/
def frobeniusNormSq : ℝ := Matrix.trace (Cᵀ * C)

lemma frobeniusNormSq_def : frobeniusNormSq C = Matrix.trace (Cᵀ * C) := rfl

/-- Entrywise sum-of-squares expansion of `frobeniusNormSq C`. -/
theorem frobeniusNormSq_eq_sum_sq :
    frobeniusNormSq C = ∑ i : Fin p, ∑ j : Fin q, C i j ^ 2 := by
  rw [frobeniusNormSq_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- `frobeniusNormSq C` is always nonnegative. -/
theorem frobeniusNormSq_nonneg : 0 ≤ frobeniusNormSq C := by
  rw [frobeniusNormSq_eq_sum_sq]; positivity

/-- `frobeniusNormSq C` vanishes if and only if `C = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_eq_zero_iff : frobeniusNormSq C = 0 ↔ C = 0 := by
  rw [frobeniusNormSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (C a b)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      sq_nonneg (C i b)).mp hi j (Finset.mem_univ j)
    simpa using hj
  · rintro rfl
    simp

end Frobenius

section Closure

variable {n ng : ℕ} (J : Fin ng → Matrix (Fin n) (Fin n) ℝ)
  (a : Fin ng → Fin ng → Fin ng → ℝ)

/-- Lie-algebra closure mismatch matrix
`C_{[αβ]}(a) = (J α * J β - J β * J α) - ∑ γ, a α β γ • J γ`. -/
def matrixClosureMismatch (α β : Fin ng) : Matrix (Fin n) (Fin n) ℝ :=
  (J α * J β - J β * J α) - ∑ γ : Fin ng, a α β γ • J γ

lemma matrixClosureMismatch_def (α β : Fin ng) :
    matrixClosureMismatch J a α β =
      (J α * J β - J β * J α) - ∑ γ : Fin ng, a α β γ • J γ := rfl

/-- Lie-algebra closure loss
`L_closure(J, a)` summing `frobeniusNormSq (matrixClosureMismatch J a α β)` over `α < β`.
-/
def matrixClosureLoss : ℝ :=
  ∑ α : Fin ng, ∑ β : Fin ng,
    if α < β then frobeniusNormSq (matrixClosureMismatch J a α β) else 0

lemma matrixClosureLoss_def :
    matrixClosureLoss J a =
      ∑ α : Fin ng, ∑ β : Fin ng,
        if α < β then frobeniusNormSq (matrixClosureMismatch J a α β) else 0 := rfl

private lemma closureTerm_nonneg (α β : Fin ng) :
    0 ≤ if α < β then frobeniusNormSq (matrixClosureMismatch J a α β) else 0 := by
  split_ifs
  · exact frobeniusNormSq_nonneg _
  · exact le_rfl

/-- `matrixClosureLoss` is always nonnegative. -/
theorem matrixClosureLoss_nonneg : 0 ≤ matrixClosureLoss J a := by
  rw [matrixClosureLoss_def]
  exact Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ closureTerm_nonneg J a α β

/-- `matrixClosureLoss J a` vanishes if and only if every ordered commutator
`J α * J β - J β * J α` (`α < β`) equals `∑ γ, a α β γ • J γ`. -/
theorem matrixClosureLoss_eq_zero_iff :
    matrixClosureLoss J a = 0 ↔
      ∀ α β : Fin ng, α < β → J α * J β - J β * J α = ∑ γ : Fin ng, a α β γ • J γ := by
  rw [matrixClosureLoss_def]
  constructor
  · intro h α β hlt
    have hα := (Finset.sum_eq_zero_iff_of_nonneg fun α' _ ↦
      Finset.sum_nonneg fun β' _ ↦ closureTerm_nonneg J a α' β').mp h α (Finset.mem_univ α)
    have hβ := (Finset.sum_eq_zero_iff_of_nonneg fun β' _ ↦
      closureTerm_nonneg J a α β').mp hα β (Finset.mem_univ β)
    simpa [hlt, matrixClosureMismatch_def, sub_eq_zero] using hβ
  · intro h
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    split_ifs with hlt
    · simp [matrixClosureMismatch_def, h α β hlt]
    · rfl

/-- When the structure constants `a` are antisymmetric in their first two indices
(`a α β γ = -a β α γ`), `matrixClosureLoss J a = 0` holds if and only if the Lie closure
identity `J α * J β - J β * J α = ∑ γ, a α β γ • J γ` holds for all pairs `α, β : Fin ng`. -/
theorem matrixClosureLoss_eq_zero_iff_of_skew
    (ha : ∀ α β γ : Fin ng, a α β γ = -a β α γ) :
    matrixClosureLoss J a = 0 ↔
      ∀ α β : Fin ng, J α * J β - J β * J α = ∑ γ : Fin ng, a α β γ • J γ := by
  rw [matrixClosureLoss_eq_zero_iff]
  constructor
  · intro h α β
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact h α β hlt
    · have hzero : ∀ γ : Fin ng, a α α γ = 0 := fun γ ↦ by linarith [ha α α γ]
      simp [hzero]
    · have hcomm : J α * J β - J β * J α = -(J β * J α - J α * J β) := by abel
      rw [hcomm, h β α hgt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [ha α β γ, neg_smul]
  · intro h α β _
    exact h α β

/-- Vanishing of `matrixClosureLoss J a` implies that the linear span of `{J α}` is closed
under the matrix Lie bracket `⁅J α, J β⁆ = J α * J β - J β * J α` for all `α, β : Fin ng`. -/
theorem lie_mem_span_of_matrixClosureLoss_eq_zero
    (hloss : matrixClosureLoss J a = 0) (α β : Fin ng) :
    ⁅J α, J β⁆ ∈ Submodule.span ℝ (Set.range J) := by
  have hord := (matrixClosureLoss_eq_zero_iff J a).mp hloss
  have hspan_sum : ∀ c : Fin ng → ℝ, (∑ γ : Fin ng, c γ • J γ) ∈ Submodule.span ℝ (Set.range J) :=
    fun c ↦ Submodule.sum_mem _ fun γ _ ↦
      Submodule.smul_mem _ (c γ) (Submodule.subset_span (Set.mem_range_self γ))
  rw [Ring.lie_def]
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · rw [hord α β hlt]
    exact hspan_sum (a α β)
  · simp
  · have hcomm : J α * J β - J β * J α = -(J β * J α - J α * J β) := by abel
    rw [hcomm, hord β α hgt]
    exact Submodule.neg_mem _ (hspan_sum (a β α))

end Closure

end MatrixClosureLoss

/-! ### Concrete Witnesses -/

section Witnesses

private noncomputable def rotVec2 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-z 1, z 0]

private noncomputable def radialOracle2 (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![z 0 ^ 2 + z 1 ^ 2]

private noncomputable def radialDeriv2 (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  let e2 := (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let e1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  e1.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦
    (2 * z 0) • (ContinuousLinearMap.proj (0 : Fin 2)).comp e2 +
      (2 * z 1) • (ContinuousLinearMap.proj (1 : Fin 2)).comp e2)

private lemma hasFDerivAt_radialOracle2 (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt radialOracle2 (radialDeriv2 z) z := by
  let e2 := (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv
  let e1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hsq : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2 + v 1 ^ 2)
      ((2 * z 0) • p0 + (2 * z 1) • p1) (e2 z) := by
    refine ((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
    ext u; simp [p0, p1, e2, two_mul]
  have hpi : HasFDerivAt (fun v : Fin 2 → ℝ ↦ ![v 0 ^ 2 + v 1 ^ 2])
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (2 * z 0) • p0 + (2 * z 1) • p1) (e2 z) := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j; exact hsq
  exact ((e1.hasFDerivAt.comp (e2 z) hpi).comp z e2.hasFDerivAt).congr_fderiv
    (by ext w j; fin_cases j; rfl)

/-- Non-vacuity witness on `ℝ²`: the `SO(2)` rotation generator `g(z₀, z₁) = (-z₁, z₀)`
preserves the quadratic norm oracle `φ(z₀, z₁) = z₀² + z₁²` to first order (`L_dir = 0`),
achieves zero normalization loss on unit-circle samples (`L_norm = 0`), and exhibits exact `ε²`
scaling of `infinitesimalLoss`. -/
theorem exists_rotation_generator_witness :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (Dφ : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, y i = φ (x i)) ∧
      (∀ i : Fin 2, HasFDerivAt φ (Dφ i) (x i)) ∧
      normalizationLoss x g = 0 ∧
      directionalInvarianceLoss Dφ x g = 0 ∧
      ∀ ε : ℝ, ε ≠ 0 → infinitesimalLoss ε φ x y g = ε ^ 2 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
  have hx0 : x 0 0 = 1 ∧ x 0 1 = 0 := by simp [x]
  have hx1 : x 1 0 = 0 ∧ x 1 1 = 1 := by simp [x]
  have hnorm : ∀ i : Fin 2, ‖rotVec2 (x i)‖ = 1 := by
    intro i
    have hsq : ‖rotVec2 (x i)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [rotVec2, hx0.1, hx0.2, hx1.1, hx1.2]
    nlinarith [norm_nonneg (rotVec2 (x i))]
  refine ⟨radialOracle2, fun i ↦ radialDeriv2 (x i), x, fun i ↦ radialOracle2 (x i), rotVec2,
    fun _ ↦ rfl, fun i ↦ hasFDerivAt_radialOracle2 (x i),
    (normalizationLoss_eq_zero_iff x rotVec2).mpr hnorm, ?_, ?_⟩
  · rw [directionalInvarianceLoss_eq_zero_iff]
    intro i; ext j; fin_cases j
    fin_cases i <;> simp [radialDeriv2, rotVec2, hx0.1, hx0.2, hx1.1, hx1.2]
  · intro ε hε
    have ht : ∀ i : Fin 2,
        ‖radialOracle2 (infinitesimalTransform ε rotVec2 (x i)) - radialOracle2 (x i)‖ ^ 2 =
          ε ^ 4 := by
      intro i
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      fin_cases i <;>
        · simp [radialOracle2, infinitesimalTransform_apply, rotVec2, hx0.1, hx0.2, hx1.1, hx1.2]
          ring
    rw [infinitesimalLoss_def, Fin.sum_univ_two, ht 0, ht 1]
    simp only [Nat.cast_ofNat]
    field_simp
    norm_num

/-- Sharpness witness for `matrixClosureLoss`: a closed pair of `2 × 2` matrices achieves
`matrixClosureLoss = 0`, whereas the non-closed pair `(E₀₁, E₁₀)` has strictly positive
`matrixClosureLoss` for every choice of candidate structure constants `a`. -/
theorem exists_closed_and_unclosed_matrixClosureLoss :
    (∃ (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → Fin 2 → Fin 2 → ℝ),
      matrixClosureLoss J a = 0) ∧
    (∃ (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ∀ a : Fin 2 → Fin 2 → Fin 2 → ℝ, 0 < matrixClosureLoss J a) := by
  refine ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ 0, (matrixClosureLoss_eq_zero_iff _ _).mpr fun _ _ _ ↦ by simp⟩,
    ⟨![Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]]], fun a ↦ ?_⟩⟩
  refine lt_of_le_of_ne (matrixClosureLoss_nonneg _ a) (fun h0 ↦ ?_)
  have hcomm := (matrixClosureLoss_eq_zero_iff _ a).mp h0.symm 0 1 (by decide)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcomm
  simp [Fin.sum_univ_two] at h00

end Witnesses

end Papers.arxiv_2302_00806
