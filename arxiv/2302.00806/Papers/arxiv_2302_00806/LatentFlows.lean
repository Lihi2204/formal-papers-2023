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

public import Papers.arxiv_2302_00806.LossFunctionals
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Latent-Space Flows, Ignorable Coordinates, and Dimension Bounds (`arXiv:2302.00806`)

This module formalizes Sections 4 and 5 (and Figure 2) of Alexander Roman, Roy T. Forestano,
Konstantin T. Matchev, Katia Matcheva, and Eyup B. Unlu, *Oracle-Preserving Latent Flows*
(`arXiv:2302.00806v1`, `main.tex`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Prediction vs. logit-oracle symmetries**: `argmaxCoords`, `argmaxCoords_def`,
  `IsPredictionSymmetry`, `isPredictionSymmetry_def`, `isPredictionSymmetry_id`,
  `isPredictionSymmetry_comp`, `isPredictionSymmetry_of_isOracleSymmetry`,
  `isPredictionSymmetry_of_pos_smul`, `exists_predictionSymmetry_not_isOracleSymmetry`.
- **Ignorable (cyclic) features**: `IsIgnorableCoordSet`, `isIgnorableCoordSet_def`,
  `isOracleSymmetry_of_fixes_nonIgnorable`, `isDatasetSymmetry_of_fixes_nonIgnorable`,
  `isIgnorableCoordSet_of_fderiv_single_eq_zero`.
- **Autoencoder latent-to-feature symmetry transfer**: `latentSamples`, `latentSamples_def`,
  `liftLatentTransform`, `liftLatentTransform_def`, `descendFeatureTransform`,
  `descendFeatureTransform_def`, `isOracleSymmetry_liftLatentTransform`,
  `isDatasetSymmetry_liftLatentTransform`, `isOracleSymmetry_descendFeatureTransform`,
  `invarianceLoss_latent_eq_zero_iff`.
- **Level-set tangency and latent dimension obstruction (`ℓ = 2` vs. `ℓ = 3`)**:
  `IsLevelSetTangent`, `isLevelSetTangent_def`, `isLevelSetTangent_iff_inner_dual_eq_zero`,
  `tendsto_scalar_infinitesimal_zero_iff_tangent`, `card_tangent_generators_le`,
  `not_exists_two_ortho_tangent_generators_dim2`,
  `no_zero_joint_tangent_loss_dim2`, `exists_two_ortho_tangent_generators_dim3`.

## Source correspondence

From `main.tex` (`arXiv:2302.00806v1`), in namespace
`Papers.arxiv_2302_00806`:

- Section 4: `argmaxCoords`, `IsPredictionSymmetry`,
  `isPredictionSymmetry_of_isOracleSymmetry`, `isPredictionSymmetry_of_pos_smul`,
  `exists_predictionSymmetry_not_isOracleSymmetry`.
- Section 4.1: `IsIgnorableCoordSet`,
  `isOracleSymmetry_of_fixes_nonIgnorable`, `isDatasetSymmetry_of_fixes_nonIgnorable`,
  `isIgnorableCoordSet_of_fderiv_single_eq_zero`.
- Section 4.2 & Figure 2: `latentSamples`,
  `liftLatentTransform`, `descendFeatureTransform`, `isOracleSymmetry_liftLatentTransform`,
  `isDatasetSymmetry_liftLatentTransform`, `isOracleSymmetry_descendFeatureTransform`,
  `invarianceLoss_latent_eq_zero_iff`.
- Section 5.1 & Section 5.2:
  `IsLevelSetTangent`, `isLevelSetTangent_iff_inner_dual_eq_zero`,
  `tendsto_scalar_infinitesimal_zero_iff_tangent`, `card_tangent_generators_le`,
  `not_exists_two_ortho_tangent_generators_dim2`, `no_zero_joint_tangent_loss_dim2`,
  `exists_two_ortho_tangent_generators_dim3`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00806

open scoped InnerProductSpace Topology

/-! ### Prediction-Preserving (`argmax`) vs. Logit-Preserving Symmetries -/

section PredictionSymmetry

/-- Set of maximizing class indices `{j : Fin k | ∀ j' : Fin k, v j' ≤ v j}` of a logit vector
`v : EuclideanSpace ℝ (Fin k)`. -/
def argmaxCoords {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Set (Fin k) :=
  {j : Fin k | ∀ j' : Fin k, v j' ≤ v j}

lemma argmaxCoords_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    argmaxCoords v = {j : Fin k | ∀ j' : Fin k, v j' ≤ v j} := rfl

@[simp]
lemma mem_argmaxCoords_iff {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    j ∈ argmaxCoords v ↔ ∀ j' : Fin k, v j' ≤ v j := Iff.rfl

@[simp]
lemma argmaxCoords_pos_smul {k : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin k)) :
    argmaxCoords (c • v) = argmaxCoords v := by
  ext j
  simp only [mem_argmaxCoords_iff, PiLp.smul_apply, smul_eq_mul]
  exact ⟨fun h j' ↦ le_of_mul_le_mul_left (h j') hc,
    fun h j' ↦ mul_le_mul_of_nonneg_left (h j') hc.le⟩

section

variable {n k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))

/-- A transformation `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is a prediction
symmetry for logit oracle `φ` when `argmaxCoords (φ (f x)) = argmaxCoords (φ x)` for every
`x : EuclideanSpace ℝ (Fin n)`. -/
def IsPredictionSymmetry (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), argmaxCoords (φ (f x)) = argmaxCoords (φ x)

lemma isPredictionSymmetry_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPredictionSymmetry φ f ↔
      ∀ x : EuclideanSpace ℝ (Fin n), argmaxCoords (φ (f x)) = argmaxCoords (φ x) := Iff.rfl

/-- The identity map is a prediction symmetry for every oracle `φ`. -/
@[simp]
theorem isPredictionSymmetry_id : IsPredictionSymmetry φ id := fun _ ↦ rfl

end

/-- Composition of two prediction symmetries is a prediction symmetry. -/
theorem isPredictionSymmetry_comp {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsPredictionSymmetry φ f) (hg : IsPredictionSymmetry φ g) :
    IsPredictionSymmetry φ (f ∘ g) :=
  fun x ↦ (hf (g x)).trans (hg x)

/-- Every full logit-preserving oracle symmetry (`φ (f x) = φ x`) is a prediction symmetry
(`argmaxCoords (φ (f x)) = argmaxCoords (φ x)`). -/
theorem isPredictionSymmetry_of_isOracleSymmetry {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOracleSymmetry φ f) :
    IsPredictionSymmetry φ f :=
  fun x ↦ by rw [hf x]

/-- Any transformation `f` that rescales the logit vector `φ x` by a pointwise positive scalar
`c > 0` preserves `argmaxCoords` and is therefore a prediction symmetry. -/
theorem isPredictionSymmetry_of_pos_smul {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hscale : ∀ x : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, 0 < c ∧ φ (f x) = c • φ x) :
    IsPredictionSymmetry φ f := by
  intro x
  obtain ⟨c, hc, hfx⟩ := hscale x
  rw [hfx, argmaxCoords_pos_smul hc]

/-- Prediction symmetry is strictly weaker than full logit-oracle symmetry: on `ℝ¹ → ℝ²`,
positive scaling yields a prediction symmetry that fails to preserve the logit vector. -/
theorem exists_predictionSymmetry_not_isOracleSymmetry :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsPredictionSymmetry φ f ∧ ¬ IsOracleSymmetry φ f := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, 0]
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • x
  refine ⟨φ, f, isPredictionSymmetry_of_pos_smul fun x ↦ ⟨2, two_pos, ?_⟩, fun horacle ↦ ?_⟩
  · ext j
    fin_cases j <;> simp [φ, f]
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (horacle (EuclideanSpace.single 0 (1 : ℝ)))
    simp [φ, f] at h1

end PredictionSymmetry

/-! ### Ignorable (Cyclic) Coordinates -/

section IgnorableCoordinates

section

variable {n k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))

/-- A coordinate subset `I : Set (Fin n)` is ignorable (cyclic) for oracle `φ` when `φ x = φ x'`
whenever `x` and `x'` agree on all coordinates outside `I`. -/
def IsIgnorableCoordSet (I : Set (Fin n)) : Prop :=
  ∀ x x' : EuclideanSpace ℝ (Fin n), (∀ j : Fin n, j ∉ I → x j = x' j) → φ x = φ x'

lemma isIgnorableCoordSet_def (I : Set (Fin n)) :
    IsIgnorableCoordSet φ I ↔
      ∀ x x' : EuclideanSpace ℝ (Fin n), (∀ j : Fin n, j ∉ I → x j = x' j) → φ x = φ x' :=
  Iff.rfl

/-- Any transformation `f` that fixes all non-ignorable coordinates (`j ∉ I → f x j = x j`) is
automatically an oracle symmetry of `φ`. -/
theorem isOracleSymmetry_of_fixes_nonIgnorable {I : Set (Fin n)}
    (hI : IsIgnorableCoordSet φ I)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfix : ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin n), j ∉ I → f x j = x j) :
    IsOracleSymmetry φ f :=
  fun x ↦ hI (f x) x (hfix x)

/-- Any transformation `f` fixing all non-ignorable coordinates is a dataset symmetry on every
sample family `x`. -/
theorem isDatasetSymmetry_of_fixes_nonIgnorable {m : ℕ} {I : Set (Fin n)}
    (hI : IsIgnorableCoordSet φ I)
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfix : ∀ (z : EuclideanSpace ℝ (Fin n)) (j : Fin n), j ∉ I → f z j = z j) :
    IsDatasetSymmetry φ x f :=
  isDatasetSymmetry_of_isOracleSymmetry x (isOracleSymmetry_of_fixes_nonIgnorable φ hI hfix)

end

private noncomputable def coordBlend {n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j : Fin n ↦ if j ∈ S then x' j else x j)

private lemma coordBlend_empty {n : ℕ} (x x' : EuclideanSpace ℝ (Fin n)) :
    coordBlend x x' ∅ = x := by
  ext j
  simp [coordBlend]

private lemma coordBlend_insert {n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) :
    coordBlend x x' (insert j S) =
      coordBlend x x' S + (x' j - x j) • EuclideanSpace.single j (1 : ℝ) := by
  classical
  ext i
  by_cases hi : i = j
  · subst hi
    simp [coordBlend, hj, EuclideanSpace.single]
  · simp [coordBlend, hi, EuclideanSpace.single]

/-- Differential criterion for ignorable coordinates: if `φ` is differentiable everywhere and its
directional derivative along every coordinate vector `e_j` (`j ∈ I`) vanishes everywhere, then
`I` is an ignorable coordinate set for `φ`. -/
theorem isIgnorableCoordSet_of_fderiv_single_eq_zero {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hdiff : Differentiable ℝ φ) {I : Set (Fin n)}
    (hzero : ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin n),
      j ∈ I → fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) = 0) :
    IsIgnorableCoordSet φ I := by
  classical
  intro x x' hagree
  have hsub : ∀ S : Finset (Fin n), (∀ j ∈ S, j ∈ I) → φ (coordBlend x x' S) = φ x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [coordBlend_empty]
    | @insert j S hj ih =>
      intro hSI
      have hjI : j ∈ I := hSI j (Finset.mem_insert_self j S)
      have hS' : ∀ i ∈ S, i ∈ I := fun i hi ↦ hSI i (Finset.mem_insert_of_mem hi)
      let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t ↦ coordBlend x x' S + t • EuclideanSpace.single j (1 : ℝ)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt (φ ∘ γ) 0 t := by
        intro t
        have hline : HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) t := by
          simpa [γ] using
            ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
              (coordBlend x x' S)
        have hcomp := (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t hline
        simpa [hzero (γ t) j hjI] using hcomp
      have hconst : (φ ∘ γ) (x' j - x j) = (φ ∘ γ) 0 :=
        is_const_of_deriv_eq_zero (fun t ↦ (hγ_deriv t).differentiableAt)
          (fun t ↦ (hγ_deriv t).deriv) (x' j - x j) 0
      have hstep : φ (coordBlend x x' (insert j S)) = φ (coordBlend x x' S) := by
        rw [coordBlend_insert x x' S hj]
        simpa [γ] using hconst
      exact hstep.trans (ih hS')
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j ≠ x' j)
  have hS₀I : ∀ j ∈ S₀, j ∈ I := by
    intro j hj
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjI
    exact hj (hagree j hjI)
  have hblend : coordBlend x x' S₀ = x' := by
    ext j
    change (if j ∈ S₀ then x' j else x j) = x' j
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hne
    · rfl
    · exact not_ne_iff.mp hne
  rw [← hblend]
  exact (hsub S₀ hS₀I).symm

end IgnorableCoordinates

/-! ### Autoencoder Dimensionality Reduction and Latent-to-Feature Symmetry Transfer -/

section AutoencoderTransfer

section Defs

variable {m n l : ℕ}
  (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
  (D : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))

/-- Encoded latent dataset `z_i = E(x_i)` for encoder `E : ℝ^n → ℝ^ℓ`. -/
def latentSamples (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin m → EuclideanSpace ℝ (Fin l) :=
  fun i ↦ E (x i)

lemma latentSamples_def (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    latentSamples E x = fun i ↦ E (x i) := rfl

@[simp]
lemma latentSamples_apply (x : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    latentSamples E x i = E (x i) := rfl

/-- Feature-space transformation `f = D ∘ g ∘ E` lifted from a latent-space transformation
`g : ℝ^ℓ → ℝ^ℓ` via encoder `E` and decoder `D`. -/
def liftLatentTransform (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  D ∘ g ∘ E

lemma liftLatentTransform_def (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) :
    liftLatentTransform E D g = D ∘ g ∘ E := rfl

@[simp]
lemma liftLatentTransform_apply (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftLatentTransform E D g x = D (g (E x)) := rfl

/-- Latent-space transformation `g = E ∘ f ∘ D` induced from a feature-space transformation
`f : ℝ^n → ℝ^n` via encoder `E` and decoder `D`. -/
def descendFeatureTransform (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l) :=
  E ∘ f ∘ D

lemma descendFeatureTransform_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    descendFeatureTransform E D f = E ∘ f ∘ D := rfl

@[simp]
lemma descendFeatureTransform_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin l)) :
    descendFeatureTransform E D f z = E (f (D z)) := rfl

end Defs

/-- Lifting a latent oracle symmetry `g` of `ψ` produces a feature-space oracle symmetry
`D ∘ g ∘ E` of `φ` whenever `φ = ψ ∘ E` and `ψ ∘ E ∘ D = ψ` (e.g. `E ∘ D = id`). -/
theorem isOracleSymmetry_liftLatentTransform {n l k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin k)}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {D : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    (hfactor : ∀ x : EuclideanSpace ℝ (Fin n), φ x = ψ (E x))
    (hsec : ∀ z : EuclideanSpace ℝ (Fin l), ψ (E (D z)) = ψ z)
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)}
    (hg : IsOracleSymmetry ψ g) :
    IsOracleSymmetry φ (liftLatentTransform E D g) := by
  intro x
  rw [liftLatentTransform_apply, hfactor (D (g (E x))), hsec (g (E x)), hg (E x), ← hfactor x]

/-- Lifting a latent dataset symmetry `g` of `(ψ, E ∘ x)` yields a feature-space dataset symmetry
`D ∘ g ∘ E` of `(φ, x)` when `φ` agrees with `ψ ∘ E` on the samples and decoded orbits. -/
theorem isDatasetSymmetry_liftLatentTransform {m n l k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin k)}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {D : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)}
    (hfactor_x : ∀ i : Fin m, φ (x i) = ψ (E (x i)))
    (hfactor_orbit : ∀ i : Fin m, φ (D (g (E (x i)))) = ψ (g (E (x i))))
    (hg : IsDatasetSymmetry ψ (latentSamples E x) g) :
    IsDatasetSymmetry φ x (liftLatentTransform E D g) := by
  intro i
  have hgi : ψ (g (E (x i))) = ψ (E (x i)) := hg i
  rw [liftLatentTransform_apply, hfactor_orbit i, hgi, ← hfactor_x i]

/-- Descending a feature-space oracle symmetry `f` of `φ` yields a latent oracle symmetry
`E ∘ f ∘ D` of `ψ` whenever `ψ = φ ∘ D` and `φ ∘ D ∘ E = φ`. -/
theorem isOracleSymmetry_descendFeatureTransform {n l k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin k)}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {D : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    (hfactor : ∀ z : EuclideanSpace ℝ (Fin l), ψ z = φ (D z))
    (hrec : ∀ x : EuclideanSpace ℝ (Fin n), φ (D (E x)) = φ x)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOracleSymmetry φ f) :
    IsOracleSymmetry ψ (descendFeatureTransform E D f) := by
  intro z
  rw [descendFeatureTransform_apply, hfactor (E (f (D z))), hrec (f (D z)), hf (D z), ← hfactor z]

/-- On a nonempty dataset (`[NeZero m]`) with induced latent labels `y i = ψ (E (x i))`, the
latent invariance loss vanishes if and only if `g` is a dataset symmetry on the encoded latent
vectors `latentSamples E x`. -/
theorem invarianceLoss_latent_eq_zero_iff {m n l k : ℕ} [NeZero m]
    (ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin k))
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin k))
    (hy : ∀ i : Fin m, y i = ψ (E (x i)))
    (g : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) :
    invarianceLoss ψ (latentSamples E x) y g = 0 ↔
      IsDatasetSymmetry ψ (latentSamples E x) g :=
  invarianceLoss_eq_zero_iff_isDatasetSymmetry ψ (latentSamples E x) y hy g

end AutoencoderTransfer

/-! ### Level-Set Tangency and Latent Dimension Bounds (`ℓ = 2` vs. `ℓ = 3`) -/

section LevelSetDimensionBound

/-- A tangent vector `v : EuclideanSpace ℝ (Fin l)` is first-order invariant (tangent to the
level set) for a scalar functional with Fréchet derivative `Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ`
when `Dψ v = 0`. -/
def IsLevelSetTangent {l : ℕ} (Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin l)) : Prop :=
  Dψ v = 0

lemma isLevelSetTangent_def {l : ℕ} (Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    IsLevelSetTangent Dψ v ↔ Dψ v = 0 := Iff.rfl

/-- Via Riesz representation `InnerProductSpace.toDual`, first-order level-set tangency
`IsLevelSetTangent Dψ v` is equivalent to orthogonality to the gradient vector
`(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm Dψ`. -/
theorem isLevelSetTangent_iff_inner_dual_eq_zero {l : ℕ}
    (Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin l)) :
    IsLevelSetTangent Dψ v ↔
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm Dψ, v⟫_ℝ = 0 := by
  rw [isLevelSetTangent_def, InnerProductSpace.toDual_symm_apply]

/-- For a scalar latent oracle `ψ : EuclideanSpace ℝ (Fin l) → ℝ` with Fréchet derivative `Dψ`
at `z`, the first-order finite difference `(ψ (z + ε • v) - ψ z) / ε` tends to `0` as `ε → 0`
along `𝓝[≠] 0` if and only if `IsLevelSetTangent Dψ v`. -/
theorem tendsto_scalar_infinitesimal_zero_iff_tangent {l : ℕ}
    {ψ : EuclideanSpace ℝ (Fin l) → ℝ} {Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ}
    {z v : EuclideanSpace ℝ (Fin l)} (hψ : HasFDerivAt ψ Dψ z) :
    Filter.Tendsto (fun ε : ℝ ↦ (ψ (z + ε • v) - ψ z) / ε) (𝓝[≠] 0) (𝓝 0) ↔
      IsLevelSetTangent Dψ v := by
  have hline : HasDerivAt (fun ε : ℝ ↦ z + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hψ0 : HasFDerivAt ψ Dψ (z + (0 : ℝ) • v) := by simpa using hψ
  have hslope : Filter.Tendsto (slope (fun ε : ℝ ↦ ψ (z + ε • v)) 0) (𝓝[≠] 0) (𝓝 (Dψ v)) :=
    hasDerivAt_iff_tendsto_slope.mp (hψ0.comp_hasDerivAt 0 hline)
  have hslope_eq : slope (fun ε : ℝ ↦ ψ (z + ε • v)) 0 =
      fun ε : ℝ ↦ (ψ (z + ε • v) - ψ z) / ε := by
    ext ε
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_eq_inv_mul]
  rw [hslope_eq] at hslope
  constructor
  · intro h0
    exact tendsto_nhds_unique hslope h0
  · intro htan
    rw [isLevelSetTangent_def] at htan
    rwa [htan] at hslope

/-- Degree-of-freedom dimension bound for level-set tangent generators: if `Dψ ≠ 0` is a
nondegenerate scalar Fréchet derivative on `ℝ^ℓ` and `ng` generator vector fields
`g : Fin ng → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)` are unit-normalized,
pairwise orthogonal, and tangent to the level set at `z`, then `ng + 1 ≤ l`. -/
theorem card_tangent_generators_le {l ng : ℕ}
    {Dψ : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ} (hDψ : Dψ ≠ 0)
    (g : Fin ng → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l))
    (z : EuclideanSpace ℝ (Fin l))
    (hnorm : ∀ α : Fin ng, ‖g α z‖ = 1)
    (hortho : ∀ α β : Fin ng, α ≠ β → ⟪g α z, g β z⟫_ℝ = 0)
    (htan : ∀ α : Fin ng, IsLevelSetTangent Dψ (g α z)) :
    ng + 1 ≤ l := by
  let grad : EuclideanSpace ℝ (Fin l) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm Dψ
  have hgrad_ne : grad ≠ 0 := by
    intro h0
    apply hDψ
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm.injective
      (h0.trans (map_zero _).symm)
  let u : EuclideanSpace ℝ (Fin l) := ‖grad‖⁻¹ • grad
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hgrad_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad_ne)]
  have hu_ortho : ∀ α : Fin ng, ⟪u, g α z⟫_ℝ = 0 := by
    intro α
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, htan α, mul_zero]
  let fam : Fin (ng + 1) → EuclideanSpace ℝ (Fin l) :=
    Fin.snoc (fun α : Fin ng ↦ g α z) u
  have hon : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun α ↦ ?_) i
    · refine Fin.lastCases ?_ (fun β ↦ ?_) j
      · simp [fam, hu_norm]
      · simp [fam, (Fin.castSucc_ne_last (i := β)).symm, hu_ortho β]
    · refine Fin.lastCases ?_ (fun β ↦ ?_) j
      · simp only [fam, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
        rw [real_inner_comm]
        exact hu_ortho α
      · simp only [fam, Fin.snoc_castSucc, Fin.castSucc_inj]
        split_ifs with heq
        · subst heq
          rw [real_inner_self_eq_norm_sq, hnorm α, one_pow]
        · exact hortho α β heq
  simpa using hon.linearIndependent.fintype_card_le_finrank

/-- Two-dimensional latent space obstruction (`ℓ = 2, N_g = 2`, Section 5.1): in a `2`-dimensional
latent space at any point where `Dψ ≠ 0`, there do not exist two unit-normalized, pairwise
orthogonal generator vector fields tangent to the level set of `ψ`. -/
theorem not_exists_two_ortho_tangent_generators_dim2
    {Dψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hDψ : Dψ ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ α : Fin 2, ‖g α z‖ = 1) ∧
      (∀ α β : Fin 2, α ≠ β → ⟪g α z, g β z⟫_ℝ = 0) ∧
      (∀ α : Fin 2, IsLevelSetTangent Dψ (g α z)) := by
  rintro ⟨g, hnorm, hortho, htan⟩
  have hle := card_tangent_generators_le hDψ g z hnorm hortho htan
  omega

/-- Loss-functional incompatibility in `ℓ = 2` latent dimensions (`N_g = 2`, Section 5.1): on a
nonempty dataset (`[NeZero m]`) where the scalar oracle derivative `Dψ i₀ ≠ 0` at some sample
`x i₀`, no pair of generator fields `g : Fin 2 → ℝ² → ℝ²` can simultaneously achieve zero
directional invariance loss, zero normalization loss, and zero orthogonality loss. -/
theorem no_zero_joint_tangent_loss_dim2 {m : ℕ} [NeZero m]
    (Dψ : Fin m → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (x : Fin m → EuclideanSpace ℝ (Fin 2))
    {i₀ : Fin m} (hDψ : Dψ i₀ ≠ 0)
    (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ ((∀ α : Fin 2,
          directionalInvarianceLoss
            (fun i ↦
              ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
                |>.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦ Dψ i)) x (g α) = 0) ∧
       (∀ α : Fin 2, normalizationLoss x (g α) = 0) ∧
       orthogonalityLoss x g = 0) := by
  rintro ⟨hdir, hnorm, hortho⟩
  apply not_exists_two_ortho_tangent_generators_dim2 hDψ (x i₀)
  refine ⟨g,
    fun α ↦ (normalizationLoss_eq_zero_iff x (g α)).mp (hnorm α) i₀,
    (orthogonalityLoss_eq_zero_iff_ne x g).mp hortho i₀,
    fun α ↦ ?_⟩
  have h0 := ((directionalInvarianceLoss_eq_zero_iff _ x (g α)).mp (hdir α)) i₀
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  simpa [isLevelSetTangent_def] using hcoord

/-- Three-dimensional latent space feasibility (`ℓ = 3, N_g = 2`, Section 5.2): in a
`3`-dimensional latent space, for any nondegenerate scalar derivative `Dψ ≠ 0`, there exist two
unit-normalized, pairwise orthogonal constant generator vector fields tangent to the level set
at every point `z : EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_two_ortho_tangent_generators_dim3
    {Dψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hDψ : Dψ ≠ 0) :
    ∃ g : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ (α : Fin 2) (z : EuclideanSpace ℝ (Fin 3)), ‖g α z‖ = 1) ∧
      (∀ (α β : Fin 2) (z : EuclideanSpace ℝ (Fin 3)), α ≠ β → ⟪g α z, g β z⟫_ℝ = 0) ∧
      (∀ (α : Fin 2) (z : EuclideanSpace ℝ (Fin 3)), IsLevelSetTangent Dψ (g α z)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let grad : E := (InnerProductSpace.toDual ℝ E).symm Dψ
  have hgrad_ne : grad ≠ 0 := by
    intro h0
    apply hDψ
    exact (InnerProductSpace.toDual ℝ E).symm.injective (h0.trans (map_zero _).symm)
  let K : Submodule ℝ E := (ℝ ∙ grad)ᗮ
  have hfinrank_sum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ grad)
  have hfinrank_line : Module.finrank ℝ (ℝ ∙ grad) = 1 := finrank_span_singleton hgrad_ne
  have hfinrank_E : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hfinrank_K : Module.finrank ℝ K = 2 := by
    change Module.finrank ℝ (ℝ ∙ grad)ᗮ = 2
    omega
  let b := stdOrthonormalBasis ℝ K
  let e : Fin 2 ≃ Fin (Module.finrank ℝ K) := finCongr hfinrank_K.symm
  let v : Fin 2 → E := fun α ↦ (b (e α) : E)
  refine ⟨fun α _ ↦ v α, ?_, ?_, ?_⟩
  · intro α _
    dsimp only [v]
    rw [Submodule.norm_coe]
    exact b.orthonormal.1 (e α)
  · intro α β _ hne
    have hne' : e α ≠ e β := e.injective.ne hne
    dsimp only [v]
    exact b.orthonormal.2 hne'
  · intro α _
    rw [isLevelSetTangent_iff_inner_dual_eq_zero]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_span_singleton_self grad) (b (e α)).2

end LevelSetDimensionBound

end Papers.arxiv_2302_00806
