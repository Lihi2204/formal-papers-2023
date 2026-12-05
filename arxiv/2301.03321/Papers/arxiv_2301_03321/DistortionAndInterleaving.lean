module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Papers.arxiv_2301_03321.PowerBalls

/-!
# Weighted Čech Filtrations, Multiplicative Interleaving, and Simplex Distortion

Formalization of Sections 2.1, 2.2, and 4.2 of Boissonnat and Dutta (`arXiv:2301.03321v1`) under
standard Lean axioms:

1. **Weighted Čech complexes and filtrations (Section 2.1, Definition 2)**:
   `weightedCechComplex`, `euclideanWeightedCechComplex`, `gkpdCechComplex`, and
   `rkhsCechComplex`, together with the minimum enclosing power ball radius characterizations
   (`mem_weightedCechComplex_iff_mebPowerRadSq_le`, `mem_rkhsCechComplex_iff_liftedGKPDRadSq_le`)
   and scale monotonicity (`weightedCechComplex_mono_of_sq_le`, `weightedCechComplex_mono`).
2. **Log-scale `ZMod 2` persistent homology functor and interleaving bridge (Section 2.1)**:
   `IsMultInterleaved`, `logScaleFiltrationFunctor`, `logScalePHDiagram`, construction of an
   additive `Real.log β`-interleaving in `CategoryTheory.Interleaving` from a multiplicative
   `β`-interleaving (`interleaving_logScalePHDiagram_of_isMultInterleaved`), and the resulting upper
   bound on `CategoryTheory.realInterleavingDist` (`realInterleavingDist_logScalePHDiagram_le`).
3. **Definition 8 distortion, sign discrepancy counterexample, and corrected weight distortion
   (Section 4)**: `IsPairwiseSqDistortion`, `IsPaperWeightDistortion`, proof that Definition 8's
   literal weight bound `|wY (f x) - wX x| ≤ ε * wX x` is unsatisfiable whenever `wX x < 0` and
   `ε > 0` (`not_isPaperWeightDistortion_of_pos_of_neg`) with a concrete Gaussian kernel weight
   witness (`not_isPaperWeightDistortion_gkpd`), and the sign-corrected relative and additive
   weight distortion predicates `IsWeightRelDistortion` and `IsWeightAddDistortion`.
4. **Simplex Distortion Lemma (`\label{l:rad-eps-distortion}`, Section 4.2)**:
   `simplexDistortion_of_powerDistortion`, `simplexDistortion_rkhs_relWeight`, and
   `simplexDistortion_rkhs_addWeight`.
5. **Weighted Čech filtration stability (`\label{thm:inner-prod-dimred-gauss-kern}`, Theorem 12,
   Section 4.2)**: multiplicative `(1 - ε)⁻¹`-interleaving and `realInterleavingDist` bound for
   the lifted RKHS weighted Čech filtration (`innerProdDimredGaussKern_lifted`,
   `realInterleavingDist_rkhs_euclidean_le`), together with an explicit `ε = 0` counterexample
   showing that multiplicative interleaving fails when `rkhsCechComplex` is replaced by the ambient
   Euclidean `gkpdCechComplex` (`not_innerProdDimredGaussKern_ambient`).

## Main declarations

* `Papers.arxiv_2301_03321.weightedCechComplex`,
  `Papers.arxiv_2301_03321.euclideanWeightedCechComplex`,
  `Papers.arxiv_2301_03321.gkpdCechComplex`,
  `Papers.arxiv_2301_03321.rkhsCechComplex`.
* `Papers.arxiv_2301_03321.mem_weightedCechComplex_iff_mebPowerRadSq_le`,
  `Papers.arxiv_2301_03321.mem_rkhsCechComplex_iff_liftedGKPDRadSq_le`,
  `Papers.arxiv_2301_03321.weightedCechComplex_mono_of_sq_le`,
  `Papers.arxiv_2301_03321.weightedCechComplex_mono`.
* `Papers.arxiv_2301_03321.IsMultInterleaved`,
  `Papers.arxiv_2301_03321.logScaleFiltrationFunctor`,
  `Papers.arxiv_2301_03321.logScalePHDiagram`,
  `Papers.arxiv_2301_03321.interleaving_logScalePHDiagram_of_isMultInterleaved`,
  `Papers.arxiv_2301_03321.realInterleavingDist_logScalePHDiagram_le`.
* `Papers.arxiv_2301_03321.IsPairwiseSqDistortion`,
  `Papers.arxiv_2301_03321.IsPaperWeightDistortion`,
  `Papers.arxiv_2301_03321.not_isPaperWeightDistortion_of_pos_of_neg`,
  `Papers.arxiv_2301_03321.not_isPaperWeightDistortion_gkpd`,
  `Papers.arxiv_2301_03321.IsWeightRelDistortion`,
  `Papers.arxiv_2301_03321.IsWeightAddDistortion`.
* `Papers.arxiv_2301_03321.simplexDistortion_of_powerDistortion`,
  `Papers.arxiv_2301_03321.simplexDistortion_rkhs_relWeight`,
  `Papers.arxiv_2301_03321.simplexDistortion_rkhs_addWeight`.
* `Papers.arxiv_2301_03321.innerProdDimredGaussKern_lifted`,
  `Papers.arxiv_2301_03321.realInterleavingDist_rkhs_euclidean_le`,
  `Papers.arxiv_2301_03321.not_innerProdDimredGaussKern_ambient`.

## Source correspondence

* `KernelsSocg23Arxiv.tex` (`arXiv:2301.03321v1`):
  - Section 2.1, Section 2.2: `weightedCechComplex`, `euclideanWeightedCechComplex`,
    `gkpdCechComplex`, `rkhsCechComplex`, `mem_weightedCechComplex_iff_mebPowerRadSq_le`,
    `mem_rkhsCechComplex_iff_liftedGKPDRadSq_le`, `IsMultInterleaved`,
    `logScaleFiltrationFunctor`, `logScalePHDiagram`,
    `interleaving_logScalePHDiagram_of_isMultInterleaved`,
    `realInterleavingDist_logScalePHDiagram_le`.
  - Section 4: Definition 8 (`IsPairwiseSqDistortion`,
    `IsPaperWeightDistortion`, `IsWeightRelDistortion`, `IsWeightAddDistortion`).
  - Section 4.2:
    - `\label{l:rad-eps-distortion}` — `simplexDistortion_of_powerDistortion`,
      `simplexDistortion_rkhs_relWeight`, `simplexDistortion_rkhs_addWeight`.
    - `\label{thm:inner-prod-dimred-gauss-kern}` — `innerProdDimredGaussKern_lifted`,
      `realInterleavingDist_rkhs_euclidean_le`, `not_innerProdDimredGaussKern_ambient`.

## Formalization notes

* In `arXiv:2301.03321v1`, Section 4, Definition 8 writes the weight distortion bound as
  `|w_Y(f(x)) - w_X(x)| ≤ ε w_X(x)` without absolute values on the right-hand side `w_X(x)`.
  Because Gaussian kernel weights `w_P(p)` are nonpositive (`gaussianKernelWeight_nonpos`) and
  strictly negative whenever `P` contains distinct points (`σ ≠ 0`), the right-hand side
  `ε w_X(x)` is strictly negative for `ε > 0`, making the literal inequality unsatisfiable
  (`not_isPaperWeightDistortion_of_pos_of_neg`, `not_isPaperWeightDistortion_gkpd`). Replacing the
  right-hand side by `ε |w_X(x)|` (`IsWeightRelDistortion`) restores the intended relative weight
  distortion bound used in the Simplex Distortion Lemma (`simplexDistortion_rkhs_relWeight`).
* In `arXiv:2301.03321v1`, Section 4.2, Theorem 12,
  the proof lifts `P` to the Gaussian RKHS `ℋ_K` and applies the Simplex Distortion Lemma.
  Consequently, the multiplicative `(1 - ε)⁻¹`-interleaving holds
  between the lifted RKHS weighted Čech filtration (`rkhsCechComplex`) and the image Euclidean
  weighted Čech filtration (`innerProdDimredGaussKern_lifted`), whereas for the ambient Euclidean
  GKPD Čech filtration (`gkpdCechComplex`) on `σ = 1`, `P = {-2, 2} ⊂ ℝ¹` with an exact (`ε = 0`)
  isometric embedding into `ℝ²`, the edge `{q₀, q₁}` enters the image filtration at `α = 1`
  (`rad² < 1`) while failing to enter `gkpdCechComplex 1 P β` for any `β ≤ √(3 / 2)`
  (`not_innerProdDimredGaussKern_ambient`).
-/

@[expose] public section

namespace CategoryTheory
export PaperLib.CategoryTheory (Interleaving realInterleavingDist realInterleavingDist_def
  interleavingDist_le_of_interleaving)
end CategoryTheory

open CategoryTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2301_03321

/-! ### Section 2.1 & 2.2: Weighted Čech Complexes and Filtrations -/

section WeightedCechComplex

/-- Weighted `α`-Čech precomplex on vertex type `V` with centers `p : V → H` and weights
`w : V → ℝ` (`arXiv:2301.03321v1`, Section 2.1, Definition 2): a finite vertex subset `s` is a
simplex iff `s` is nonempty and there exists `x : H` with `‖x - p v‖ ^ 2 ≤ w v + α ^ 2` for all
`v ∈ s`. -/
def weightedCechComplex {V H : Type*} [SeminormedAddCommGroup H]
    (p : V → H) (w : V → ℝ) (α : ℝ) : PreAbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ ∃ x : H, ∀ v ∈ s, ‖x - p v‖ ^ 2 ≤ w v + α ^ 2}
  isRelLowerSet_faces := fun {_} ⟨hsne, x, hx⟩ ↦
    ⟨hsne, fun _ hts htne ↦ ⟨htne, x, fun v hv ↦ hx v (hts hv)⟩⟩

/-- Definitional unfolding of `weightedCechComplex`. -/
theorem weightedCechComplex_def {V H : Type*} [SeminormedAddCommGroup H]
    (p : V → H) (w : V → ℝ) (α : ℝ) :
    weightedCechComplex p w α =
      { faces := {s : Finset V | s.Nonempty ∧ ∃ x : H, ∀ v ∈ s, ‖x - p v‖ ^ 2 ≤ w v + α ^ 2}
        isRelLowerSet_faces := (weightedCechComplex p w α).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `weightedCechComplex`. -/
@[simp, grind =]
theorem mem_weightedCechComplex_iff {V H : Type*} [SeminormedAddCommGroup H]
    {p : V → H} {w : V → ℝ} {α : ℝ} {s : Finset V} :
    s ∈ weightedCechComplex p w α ↔
      s.Nonempty ∧ ∃ x : H, ∀ v ∈ s, ‖x - p v‖ ^ 2 ≤ w v + α ^ 2 :=
  Iff.rfl

/-- The empty set is never a face of `weightedCechComplex`. -/
theorem empty_notMem_weightedCechComplex {V H : Type*} [SeminormedAddCommGroup H]
    (p : V → H) (w : V → ℝ) (α : ℝ) :
    (∅ : Finset V) ∉ weightedCechComplex p w α :=
  fun h ↦ Finset.not_nonempty_empty h.1

/-- Euclidean weighted `α`-Čech precomplex on a finite point set
`P : Finset (EuclideanSpace ℝ (Fin D))` mapped by `f` with weights `w`. -/
noncomputable def euclideanWeightedCechComplex {D : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D) → ℝ) (α : ℝ) : PreAbstractSimplicialComplex P :=
  weightedCechComplex (fun p : P ↦ f p.1) (fun p : P ↦ w p.1) α

/-- Definitional unfolding of `euclideanWeightedCechComplex`. -/
theorem euclideanWeightedCechComplex_def {D : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D) → ℝ) (α : ℝ) :
    euclideanWeightedCechComplex P f w α =
      weightedCechComplex (fun p : P ↦ f p.1) (fun p : P ↦ w p.1) α := rfl

/-- Face membership characterization for `euclideanWeightedCechComplex`. -/
@[simp, grind =]
theorem mem_euclideanWeightedCechComplex_iff {D : ℕ} {P : Finset (EuclideanSpace ℝ (Fin D))}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {w : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {s : Finset P} :
    s ∈ euclideanWeightedCechComplex P f w α ↔
      s.Nonempty ∧ ∃ x : EuclideanSpace ℝ (Fin D), ∀ p ∈ s, ‖x - f p.1‖ ^ 2 ≤ w p.1 + α ^ 2 :=
  Iff.rfl

/-- Ambient Gaussian kernel power distance (GKPD) `α`-Čech precomplex on `P : Finset E`, using
ambient centers `x : E` and squared Gaussian kernel distances `gaussianKernelDistSq σ x p.1`. -/
def gkpdCechComplex {E : Type*} [SeminormedAddCommGroup E]
    (σ : ℝ) (P : Finset E) (α : ℝ) : PreAbstractSimplicialComplex P where
  faces := {s : Finset P | s.Nonempty ∧
    ∃ x : E, ∀ p ∈ s, gaussianKernelDistSq σ x p.1 ≤ gaussianKernelWeight σ P p.1 + α ^ 2}
  isRelLowerSet_faces := fun {_} ⟨hsne, x, hx⟩ ↦
    ⟨hsne, fun _ hts htne ↦ ⟨htne, x, fun p hp ↦ hx p (hts hp)⟩⟩

/-- Definitional unfolding of `gkpdCechComplex`. -/
theorem gkpdCechComplex_def {E : Type*} [SeminormedAddCommGroup E]
    (σ : ℝ) (P : Finset E) (α : ℝ) :
    gkpdCechComplex σ P α =
      { faces := {s : Finset P | s.Nonempty ∧
          ∃ x : E, ∀ p ∈ s, gaussianKernelDistSq σ x p.1 ≤ gaussianKernelWeight σ P p.1 + α ^ 2}
        isRelLowerSet_faces := (gkpdCechComplex σ P α).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `gkpdCechComplex`. -/
@[simp, grind =]
theorem mem_gkpdCechComplex_iff {E : Type*} [SeminormedAddCommGroup E]
    {σ : ℝ} {P : Finset E} {α : ℝ} {s : Finset P} :
    s ∈ gkpdCechComplex σ P α ↔
      s.Nonempty ∧
        ∃ x : E, ∀ p ∈ s, gaussianKernelDistSq σ x p.1 ≤ gaussianKernelWeight σ P p.1 + α ^ 2 :=
  Iff.rfl

/-- Lifted Gaussian RKHS weighted `α`-Čech precomplex on `P : Finset E`, with centers
`gaussianFeatureMap σ p.1` in `GaussianRKHS σ E` and weights `gaussianKernelWeight σ P p.1`. -/
noncomputable def rkhsCechComplex {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (P : Finset E) (α : ℝ) : PreAbstractSimplicialComplex P :=
  weightedCechComplex (fun p : P ↦ gaussianFeatureMap σ p.1)
    (fun p : P ↦ gaussianKernelWeight σ P p.1) α

/-- Definitional unfolding of `rkhsCechComplex`. -/
theorem rkhsCechComplex_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (P : Finset E) (α : ℝ) :
    rkhsCechComplex σ P α =
      weightedCechComplex (fun p : P ↦ gaussianFeatureMap σ p.1)
        (fun p : P ↦ gaussianKernelWeight σ P p.1) α := rfl

/-- Face membership characterization for `rkhsCechComplex`. -/
@[simp, grind =]
theorem mem_rkhsCechComplex_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} {P : Finset E} {α : ℝ} {s : Finset P} :
    s ∈ rkhsCechComplex σ P α ↔
      s.Nonempty ∧ ∃ z : GaussianRKHS σ E,
        ∀ p ∈ s, ‖z - gaussianFeatureMap σ p.1‖ ^ 2 ≤ gaussianKernelWeight σ P p.1 + α ^ 2 :=
  Iff.rfl

/-- **Radius characterization of weighted Čech simplices**: in any real inner product space `H`,
a nonempty finite simplex `s` belongs to `weightedCechComplex p w α` if and only if its minimum
enclosing power ball squared radius `mebPowerRadSq p w s hs` is at most `α ^ 2`. -/
theorem mem_weightedCechComplex_iff_mebPowerRadSq_le {V H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : V → H) (w : V → ℝ) (α : ℝ)
    (s : Finset V) (hs : s.Nonempty) :
    s ∈ weightedCechComplex p w α ↔ mebPowerRadSq p w s hs ≤ α ^ 2 := by
  rw [mem_weightedCechComplex_iff]
  refine ⟨fun ⟨_, x, hx⟩ ↦ ?_, fun hrad ↦ ?_⟩
  · have hobj : mebPowerObj p w s hs x ≤ α ^ 2 :=
      (mebPowerObj_le_iff p w s hs x (α ^ 2)).mpr fun v hv ↦ by linarith [hx v hv]
    rw [mebPowerRadSq_def]
    exact (mebPowerCenter_le p w s hs x).trans hobj
  · refine ⟨hs, mebPowerCenter p w s hs, fun v hv ↦ ?_⟩
    have hv_le := le_mebPowerRadSq_of_mem p w s hs hv
    linarith

private lemma liftedGKPDRadSq_eq_mebPowerRadSq {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) :
    liftedGKPDRadSq σ P p s hs =
      mebPowerRadSq (fun i ↦ gaussianFeatureMap σ (p i))
        (fun i ↦ gaussianKernelWeight σ P (p i)) s hs := by
  refine le_antisymm ?_ ?_
  · obtain ⟨lam, h0, hsum, hrad⟩ := liftedGKPDRadSq_decomposition σ P p s hs
    rw [hrad]
    simpa only [powerDist_def, norm_sub_sq_gaussianFeatureMap] using
      half_sum_powerDist_le_mebPowerRadSq (fun i ↦ gaussianFeatureMap σ (p i))
        (fun i ↦ gaussianKernelWeight σ P (p i)) s hs lam (fun i _ ↦ h0 i) hsum
  · obtain ⟨lam, h0, _, hsum, hrad⟩ :=
      mebPowerRadSq_eq_half_sum_powerDist (fun i ↦ gaussianFeatureMap σ (p i))
        (fun i ↦ gaussianKernelWeight σ P (p i)) s hs
    rw [hrad]
    simpa only [powerDist_def, norm_sub_sq_gaussianFeatureMap] using
      liftedGKPDRadSq_minimax_dual σ P p s hs lam (fun i _ ↦ h0 i) hsum

/-- **Radius characterization of lifted RKHS Čech simplices**: a nonempty finite simplex `s`
belongs to `rkhsCechComplex σ P α` if and only if `liftedGKPDRadSq σ P Subtype.val s hs ≤ α ^ 2`. -/
theorem mem_rkhsCechComplex_iff_liftedGKPDRadSq_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) (α : ℝ) (s : Finset P) (hs : s.Nonempty) :
    s ∈ rkhsCechComplex σ P α ↔ liftedGKPDRadSq σ P Subtype.val s hs ≤ α ^ 2 := by
  rw [liftedGKPDRadSq_eq_mebPowerRadSq]
  exact mem_weightedCechComplex_iff_mebPowerRadSq_le _ _ α s hs

/-- Monotonicity of `weightedCechComplex` with respect to squared radius parameter
`α₁ ^ 2 ≤ α₂ ^ 2`. -/
theorem weightedCechComplex_mono_of_sq_le {V H : Type*} [SeminormedAddCommGroup H]
    (p : V → H) (w : V → ℝ) {α₁ α₂ : ℝ} (hsq : α₁ ^ 2 ≤ α₂ ^ 2) :
    weightedCechComplex p w α₁ ≤ weightedCechComplex p w α₂ := by
  rintro s ⟨hs, x, hx⟩
  exact ⟨hs, x, fun v hv ↦ by linarith [hx v hv]⟩

/-- Monotonicity of `weightedCechComplex` for `0 ≤ α₁ ≤ α₂`. -/
theorem weightedCechComplex_mono {V H : Type*} [SeminormedAddCommGroup H]
    (p : V → H) (w : V → ℝ) {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (hle : α₁ ≤ α₂) :
    weightedCechComplex p w α₁ ≤ weightedCechComplex p w α₂ :=
  weightedCechComplex_mono_of_sq_le p w (by nlinarith)

/-- Monotonicity of `rkhsCechComplex` for `0 ≤ α₁ ≤ α₂`. -/
theorem rkhsCechComplex_mono {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (P : Finset E) {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (hle : α₁ ≤ α₂) :
    rkhsCechComplex σ P α₁ ≤ rkhsCechComplex σ P α₂ :=
  weightedCechComplex_mono _ _ h0 hle

/-- Monotonicity of `euclideanWeightedCechComplex` for `0 ≤ α₁ ≤ α₂`. -/
theorem euclideanWeightedCechComplex_mono {D : ℕ} (P : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D) → ℝ) {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (hle : α₁ ≤ α₂) :
    euclideanWeightedCechComplex P f w α₁ ≤ euclideanWeightedCechComplex P f w α₂ :=
  weightedCechComplex_mono _ _ h0 hle

end WeightedCechComplex

/-! ### Section 2.1 (cont.): Log-Scale Persistent Homology and Multiplicative Interleaving -/

section MultiplicativeInterleaving

universe u

/-- Multiplicative `β`-interleaving (`1 ≤ β`) between two `(0, ∞)`-filtrations
`G H : ℝ → PreAbstractSimplicialComplex V` (`arXiv:2301.03321v1`, Section 2.1): for every
`α > 0`, `G (α / β) ≤ H α` and `H α ≤ G (α * β)`. -/
def IsMultInterleaved {V : Type*} (G H : ℝ → PreAbstractSimplicialComplex V) (β : ℝ) : Prop :=
  1 ≤ β ∧ ∀ α : ℝ, 0 < α → G (α / β) ≤ H α ∧ H α ≤ G (α * β)

/-- Unfolding characterization of `IsMultInterleaved`. -/
theorem isMultInterleaved_def {V : Type*} (G H : ℝ → PreAbstractSimplicialComplex V) (β : ℝ) :
    IsMultInterleaved G H β ↔
      1 ≤ β ∧ ∀ α : ℝ, 0 < α → G (α / β) ≤ H α ∧ H α ≤ G (α * β) :=
  Iff.rfl

/-- Functor `ℝ ⥤ PreAbstractSimplicialComplex V` obtained by reindexing a monotone
`(0, ∞)`-filtration `F` onto logarithmic scale `u ↦ F (Real.exp u)`. -/
noncomputable def logScaleFiltrationFunctor {V : Type*}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) :
    ℝ ⥤ PreAbstractSimplicialComplex V where
  obj u := F (Real.exp u)
  map h := homOfLE (hmono (Real.exp_pos _) (Real.exp_le_exp.mpr h.le))

/-- Object evaluation of `logScaleFiltrationFunctor` at `u : ℝ`. -/
@[simp, grind =]
lemma logScaleFiltrationFunctor_obj {V : Type*}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) (u : ℝ) :
    (logScaleFiltrationFunctor F hmono).obj u = F (Real.exp u) := rfl

/-- Morphism action of `logScaleFiltrationFunctor` on `h : u ⟶ v`. -/
@[simp]
lemma logScaleFiltrationFunctor_map {V : Type*}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) {u v : ℝ} (h : u ⟶ v) :
    (logScaleFiltrationFunctor F hmono).map h =
      homOfLE (hmono (Real.exp_pos u) (Real.exp_le_exp.mpr h.le)) := rfl

/-- Degree-`k` unoriented `ZMod 2` persistent homology diagram of a monotone filtration `F` on
logarithmic scale `u ↦ H_k(F (Real.exp u); ZMod 2)`. -/
noncomputable def logScalePHDiagram {V : Type u}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) (k : ℕ) :
    ℝ ⥤ ModuleCat.{u} (ZMod 2) :=
  logScaleFiltrationFunctor F hmono ⋙ PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k

/-- Object evaluation of `logScalePHDiagram` at `u : ℝ`. -/
@[simp, grind =]
lemma logScalePHDiagram_obj {V : Type u}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) (k : ℕ) (u : ℝ) :
    (logScalePHDiagram F hmono k).obj u =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).obj (F (Real.exp u)) := rfl

/-- Morphism action of `logScalePHDiagram` on `h : u ⟶ v`. -/
@[simp]
lemma logScalePHDiagram_map {V : Type u}
    (F : ℝ → PreAbstractSimplicialComplex V)
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → F a ≤ F b) (k : ℕ) {u v : ℝ} (h : u ⟶ v) :
    (logScalePHDiagram F hmono k).map h =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).map
        (homOfLE (hmono (Real.exp_pos u) (Real.exp_le_exp.mpr h.le))) := rfl

/-- A multiplicative `β`-interleaving (`1 ≤ β`) between monotone filtrations `G` and `H` induces
an additive `Real.log β`-interleaving between `logScaleFiltrationFunctor G hG` and
`logScaleFiltrationFunctor H hH`. -/
noncomputable def interleaving_logScaleFiltrationFunctor_of_isMultInterleaved {V : Type*}
    {G H : ℝ → PreAbstractSimplicialComplex V}
    (hG : ∀ {a b : ℝ}, 0 < a → a ≤ b → G a ≤ G b)
    (hH : ∀ {a b : ℝ}, 0 < a → a ≤ b → H a ≤ H b)
    {β : ℝ} (hGH : IsMultInterleaved G H β) :
    CategoryTheory.Interleaving (logScaleFiltrationFunctor G hG)
      (logScaleFiltrationFunctor H hH) (Real.log_nonneg hGH.1) where
  φ u := homOfLE <| by
    have hβ_pos : 0 < β := zero_lt_one.trans_le hGH.1
    have hdiv : Real.exp (u + Real.log β) / β = Real.exp u := by
      rw [Real.exp_add, Real.exp_log hβ_pos, mul_div_cancel_right₀ _ hβ_pos.ne']
    rw [logScaleFiltrationFunctor_obj, logScaleFiltrationFunctor_obj, ← hdiv]
    exact (hGH.2 (Real.exp (u + Real.log β)) (Real.exp_pos _)).1
  ψ u := homOfLE <| by
    have hβ_pos : 0 < β := zero_lt_one.trans_le hGH.1
    have hmul : Real.exp u * β = Real.exp (u + Real.log β) := by
      rw [Real.exp_add, Real.exp_log hβ_pos]
    rw [logScaleFiltrationFunctor_obj, logScaleFiltrationFunctor_obj, ← hmul]
    exact (hGH.2 (Real.exp u) (Real.exp_pos u)).2
  naturality_φ _ := Subsingleton.elim _ _
  naturality_ψ _ := Subsingleton.elim _ _
  φ_ψ _ := Subsingleton.elim _ _
  ψ_φ _ := Subsingleton.elim _ _

/-- **Multiplicative-to-additive persistent homology interleaving bridge**: a multiplicative
`β`-interleaving (`1 ≤ β`) between monotone filtrations `G` and `H` induces an additive
`Real.log β`-interleaving between their degree-`k` `ZMod 2` persistent homology diagrams
`logScalePHDiagram G hG k` and `logScalePHDiagram H hH k`. -/
noncomputable def interleaving_logScalePHDiagram_of_isMultInterleaved {V : Type u}
    {G H : ℝ → PreAbstractSimplicialComplex V}
    (hG : ∀ {a b : ℝ}, 0 < a → a ≤ b → G a ≤ G b)
    (hH : ∀ {a b : ℝ}, 0 < a → a ≤ b → H a ≤ H b)
    {β : ℝ} (hGH : IsMultInterleaved G H β) (k : ℕ) :
    CategoryTheory.Interleaving (logScalePHDiagram G hG k)
      (logScalePHDiagram H hH k) (Real.log_nonneg hGH.1) :=
  (interleaving_logScaleFiltrationFunctor_of_isMultInterleaved hG hH hGH).whiskerRight
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k)

/-- **Interleaving distance bound from multiplicative interleaving**: if `G` and `H` are
multiplicatively `β`-interleaved (`1 ≤ β`), then the 1-parameter interleaving distance between
`logScalePHDiagram G hG k` and `logScalePHDiagram H hH k` is at most
`ENNReal.ofReal (Real.log β)`. -/
theorem realInterleavingDist_logScalePHDiagram_le {V : Type u}
    {G H : ℝ → PreAbstractSimplicialComplex V}
    (hG : ∀ {a b : ℝ}, 0 < a → a ≤ b → G a ≤ G b)
    (hH : ∀ {a b : ℝ}, 0 < a → a ≤ b → H a ≤ H b)
    {β : ℝ} (hGH : IsMultInterleaved G H β) (k : ℕ) :
    CategoryTheory.realInterleavingDist (logScalePHDiagram G hG k) (logScalePHDiagram H hH k) ≤
      ENNReal.ofReal (Real.log β) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.log_nonneg hGH.1), CategoryTheory.realInterleavingDist_def]
  exact CategoryTheory.interleavingDist_le_of_interleaving
    (interleaving_logScalePHDiagram_of_isMultInterleaved hG hH hGH k)

end MultiplicativeInterleaving

/-! ### Section 4: Distortion Definitions and Erratum 2 Sign Discrepancy -/

section DistortionDefinitions

/-- Pairwise squared-distance `ε`-distortion on a subset `P ⊆ X` under `f : X → Y`
(`arXiv:2301.03321v1`, Section 4, Definition 8):
`(1 - ε) * dXSq x y ≤ dYSq (f x) (f y) ≤ (1 + ε) * dXSq x y` for all `x, y ∈ P`. -/
def IsPairwiseSqDistortion {X Y : Type*} (dXSq : X → X → ℝ) (dYSq : Y → Y → ℝ)
    (P : Set X) (f : X → Y) (ε : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (1 - ε) * dXSq x y ≤ dYSq (f x) (f y) ∧
    dYSq (f x) (f y) ≤ (1 + ε) * dXSq x y

/-- Unfolding characterization of `IsPairwiseSqDistortion`. -/
theorem isPairwiseSqDistortion_def {X Y : Type*} (dXSq : X → X → ℝ) (dYSq : Y → Y → ℝ)
    (P : Set X) (f : X → Y) (ε : ℝ) :
    IsPairwiseSqDistortion dXSq dYSq P f ε ↔
      ∀ x ∈ P, ∀ y ∈ P, (1 - ε) * dXSq x y ≤ dYSq (f x) (f y) ∧
        dYSq (f x) (f y) ≤ (1 + ε) * dXSq x y :=
  Iff.rfl

/-- Literal weight distortion condition `|wY (f x) - wX x| ≤ ε * wX x` from Definition 8 of
`arXiv:2301.03321v1` (Section 4), which omits absolute value bars on `wX x` on the right-hand
side. -/
def IsPaperWeightDistortion {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (ε : ℝ) : Prop :=
  ∀ x ∈ P, |wY (f x) - wX x| ≤ ε * wX x

/-- Unfolding characterization of `IsPaperWeightDistortion`. -/
theorem isPaperWeightDistortion_def {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (ε : ℝ) :
    IsPaperWeightDistortion P wX wY f ε ↔ ∀ x ∈ P, |wY (f x) - wX x| ≤ ε * wX x :=
  Iff.rfl

/-- **Erratum 2 (general impossibility for negative weights)**: whenever `0 < ε` and `wX x < 0`
at some `x ∈ P`, no map `f` and target weight function `wY` can satisfy the literal Definition 8
inequality `IsPaperWeightDistortion P wX wY f ε`, because `ε * wX x < 0 ≤ |wY (f x) - wX x|`. -/
theorem not_isPaperWeightDistortion_of_pos_of_neg {X Y : Type*} {P : Set X} {wX : X → ℝ}
    {wY : Y → ℝ} {f : X → Y} {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ P) (hw : wX x < 0) :
    ¬ IsPaperWeightDistortion P wX wY f ε := by
  intro h
  have h1 := h x hx
  have h2 : ε * wX x < 0 := mul_neg_of_pos_of_neg hε hw
  linarith [abs_nonneg (wY (f x) - wX x)]

/-- **Erratum 2 (concrete Gaussian kernel weight counterexample)**: for `σ = 1` and
`P = {0, 1} ⊂ ℝ¹`, `gaussianKernelWeight 1 P q₀ < 0` and `gaussianKernelWeight 1 P q₁ < 0`, so
for every `ε > 0` (in particular every `ε ∈ (0, 1)`), target space `Y`, weight function `wY`, and
map `f`, the literal Definition 8 inequality `IsPaperWeightDistortion` fails. -/
theorem not_isPaperWeightDistortion_gkpd :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {q₀, q₁}
    gaussianKernelWeight 1 P q₀ < 0 ∧ gaussianKernelWeight 1 P q₁ < 0 ∧
      ∀ {Y : Type*} (wY : Y → ℝ) (f : EuclideanSpace ℝ (Fin 1) → Y) {ε : ℝ},
        0 < ε → ¬ IsPaperWeightDistortion (P : Set (EuclideanSpace ℝ (Fin 1)))
          (gaussianKernelWeight 1 P) wY f ε := by
  intro q₀ q₁ P
  have hne : q₀ ≠ q₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [q₀, q₁] at h0
  have hnorm : ‖q₀ - q₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [q₀, q₁]
  have hdk_pos : 0 < gaussianKernelDistSq 1 q₀ q₁ := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm]
    have hexp : Real.exp (-(1 : ℝ) / (2 * 1 ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith
  have hdk_comm : gaussianKernelDistSq 1 q₁ q₀ = gaussianKernelDistSq 1 q₀ q₁ :=
    gaussianKernelDistSq_comm 1 q₁ q₀
  have hw₀ : gaussianKernelWeight 1 P q₀ = -(1 / 4 : ℝ) * gaussianKernelDistSq 1 q₀ q₁ := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_comm]
    norm_num
    ring
  have hw₁ : gaussianKernelWeight 1 P q₁ = -(1 / 4 : ℝ) * gaussianKernelDistSq 1 q₀ q₁ := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_comm]
    norm_num
    ring
  have hw₀_neg : gaussianKernelWeight 1 P q₀ < 0 := by linarith
  have hw₁_neg : gaussianKernelWeight 1 P q₁ < 0 := by linarith
  refine ⟨hw₀_neg, hw₁_neg, ?_⟩
  intro Y wY f ε hε
  exact not_isPaperWeightDistortion_of_pos_of_neg hε
    (Finset.mem_coe.mpr (Finset.mem_insert_self q₀ {q₁})) hw₀_neg

/-- Sign-corrected relative `ε`-distortion of weights `|wY (f x) - wX x| ≤ ε * |wX x|` on `P`. -/
def IsWeightRelDistortion {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (ε : ℝ) : Prop :=
  ∀ x ∈ P, |wY (f x) - wX x| ≤ ε * |wX x|

/-- Unfolding characterization of `IsWeightRelDistortion`. -/
theorem isWeightRelDistortion_def {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (ε : ℝ) :
    IsWeightRelDistortion P wX wY f ε ↔ ∀ x ∈ P, |wY (f x) - wX x| ≤ ε * |wX x| :=
  Iff.rfl

/-- Additive `η`-distortion of weights `|wY (f x) - wX x| ≤ η` on `P`. -/
def IsWeightAddDistortion {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (η : ℝ) : Prop :=
  ∀ x ∈ P, |wY (f x) - wX x| ≤ η

/-- Unfolding characterization of `IsWeightAddDistortion`. -/
theorem isWeightAddDistortion_def {X Y : Type*} (P : Set X) (wX : X → ℝ) (wY : Y → ℝ)
    (f : X → Y) (η : ℝ) :
    IsWeightAddDistortion P wX wY f η ↔ ∀ x ∈ P, |wY (f x) - wX x| ≤ η :=
  Iff.rfl

private lemma neg_weight_rel_bounds {w₁ w₂ ε : ℝ} (hw₁ : w₁ ≤ 0) (hrel : |w₂ - w₁| ≤ ε * |w₁|) :
    (1 - ε) * (-w₁) ≤ -w₂ ∧ -w₂ ≤ (1 + ε) * (-w₁) := by
  rw [abs_of_nonpos hw₁] at hrel
  obtain ⟨hlo, hhi⟩ := abs_le.mp hrel
  constructor <;> linarith

private lemma neg_weight_add_bounds {w₁ w₂ ε η : ℝ} (hε : 0 ≤ ε) (hw₁ : w₁ ≤ 0)
    (hadd : |w₂ - w₁| ≤ η) :
    (1 - ε) * (-w₁) - η ≤ -w₂ ∧ -w₂ ≤ (1 + ε) * (-w₁) + η := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hadd
  have hεw : ε * w₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε hw₁
  constructor <;> linarith

end DistortionDefinitions

/-! ### Section 4.2: Simplex Distortion Lemma -/

section SimplexDistortion

private lemma sum_prod_eq_one {V : Type*} (s : Finset V) (lam : V → ℝ) (hsum : ∑ u ∈ s, lam u = 1) :
    ∑ u ∈ s, ∑ v ∈ s, lam u * lam v = 1 := by
  simp_rw [← Finset.mul_sum, hsum, mul_one]
  exact hsum

private lemma half_sum_aff_ge {V : Type*} (s : Finset V) (lam : V → ℝ)
    (h0 : ∀ u ∈ s, 0 ≤ lam u) (hsum : ∑ u ∈ s, lam u = 1) (D₁ D₂ : V → V → ℝ) (c b : ℝ)
    (hc : 0 ≤ c) (hbound : ∀ u ∈ s, ∀ v ∈ s, c * D₁ u v + b ≤ D₂ u v) :
    c * ((1 / 2 : ℝ) * ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₁ u v) + b / 2 ≤
      (1 / 2 : ℝ) * ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₂ u v := by
  have hle :
      ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * (c * D₁ u v + b) ≤
        ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₂ u v :=
    Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hbound u hu v hv) (mul_nonneg (h0 u hu) (h0 v hv))
  have hexp :
      ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * (c * D₁ u v + b) =
        c * (∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₁ u v) + b := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * (c * D₁ u v) =
          c * ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₁ u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have h2 : ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * b = b := by
      simp_rw [← Finset.sum_mul]
      rw [sum_prod_eq_one s lam hsum, one_mul]
    rw [h1, h2]
  have hnonneg_half : 0 ≤ (1 / 2 : ℝ) * (c + 1) := by linarith
  linarith

private lemma half_sum_aff_le {V : Type*} (s : Finset V) (lam : V → ℝ)
    (h0 : ∀ u ∈ s, 0 ≤ lam u) (hsum : ∑ u ∈ s, lam u = 1) (D₁ D₂ : V → V → ℝ) (c b : ℝ)
    (hc : 0 ≤ c) (hbound : ∀ u ∈ s, ∀ v ∈ s, D₂ u v ≤ c * D₁ u v + b) :
    (1 / 2 : ℝ) * ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₂ u v ≤
      c * ((1 / 2 : ℝ) * ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₁ u v) + b / 2 := by
  have h := half_sum_aff_ge s lam h0 hsum (fun u v ↦ -D₁ u v) (fun u v ↦ -D₂ u v) c (-b) hc
    fun u hu v hv ↦ by linarith [hbound u hu v hv]
  have hneg1 :
      ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * (-D₁ u v) =
        -(∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₁ u v) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hneg2 :
      ∑ u ∈ s, ∑ v ∈ s, lam u * lam v * (-D₂ u v) =
        -(∑ u ∈ s, ∑ v ∈ s, lam u * lam v * D₂ u v) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [hneg1, hneg2] at h
  linarith

/-- **Simplex Distortion Lemma (general pairwise power-distance form)**: if `0 ≤ ε < 1` and `f :
V → H₂` preserves pairwise power
distances on a nonempty simplex `s` up to `(1 ± ε)`, then the minimum enclosing power ball
squared radii satisfy `(1 - ε) * r₁² ≤ r₂² ≤ (1 + ε) * r₁²`. -/
theorem simplexDistortion_of_powerDistortion {V H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (p₁ : V → H₁) (w₁ : V → ℝ) (p₂ : V → H₂) (w₂ : V → ℝ)
    (s : Finset V) (hs : s.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdist : ∀ u ∈ s, ∀ v ∈ s,
      (1 - ε) * powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v) ≤ powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ∧
      powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ≤ (1 + ε) * powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v)) :
    (1 - ε) * mebPowerRadSq p₁ w₁ s hs ≤ mebPowerRadSq p₂ w₂ s hs ∧
      mebPowerRadSq p₂ w₂ s hs ≤ (1 + ε) * mebPowerRadSq p₁ w₁ s hs := by
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, hlam0, _, hlam1, hrad₁⟩ := mebPowerRadSq_eq_half_sum_powerDist p₁ w₁ s hs
    have haff := half_sum_aff_ge s lam (fun u _ ↦ hlam0 u) hlam1
      (fun u v ↦ powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v))
      (fun u v ↦ powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v))
      (1 - ε) 0 (sub_nonneg.mpr hε1.le) (fun u hu v hv ↦ by linarith [(hdist u hu v hv).1])
    have hmin₂ := half_sum_powerDist_le_mebPowerRadSq p₂ w₂ s hs lam (fun u _ ↦ hlam0 u) hlam1
    rw [← hrad₁] at haff
    linarith
  · obtain ⟨mu, hmu0, _, hmu1, hrad₂⟩ := mebPowerRadSq_eq_half_sum_powerDist p₂ w₂ s hs
    have haff := half_sum_aff_le s mu (fun u _ ↦ hmu0 u) hmu1
      (fun u v ↦ powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v))
      (fun u v ↦ powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v))
      (1 + ε) 0 (by linarith) (fun u hu v hv ↦ by linarith [(hdist u hu v hv).2])
    have hmin₁ := half_sum_powerDist_le_mebPowerRadSq p₁ w₁ s hs mu (fun u _ ↦ hmu0 u) hmu1
    have hmul := mul_le_mul_of_nonneg_left hmin₁ (by linarith : 0 ≤ 1 + ε)
    linarith

/-- **Simplex Distortion Lemma (sign-corrected RKHS-to-Euclidean form)**: under pairwise squared
Gaussian kernel distance `ε`-distortion
(`0 ≤ ε < 1`) and sign-corrected relative weight `ε`-distortion
(`|wY (G p) - w_P(p)| ≤ ε * |w_P(p)|`), the image Euclidean minimum enclosing power ball squared
radius satisfies `(1 - ε) * liftedGKPDRadSq ≤ r_Euc² ≤ (1 + ε) * liftedGKPDRadSq`. -/
theorem simplexDistortion_rkhs_relWeight {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) (s : Finset P) (hs : s.Nonempty)
    {t : ℕ} (G : E → EuclideanSpace ℝ (Fin t)) (wY : EuclideanSpace ℝ (Fin t) → ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set E) G ε)
    (hw : IsWeightRelDistortion (P : Set E) (gaussianKernelWeight σ P) wY G ε) :
    (1 - ε) * liftedGKPDRadSq σ P Subtype.val s hs ≤
        mebPowerRadSq (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) s hs ∧
      mebPowerRadSq (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) s hs ≤
        (1 + ε) * liftedGKPDRadSq σ P Subtype.val s hs := by
  rw [liftedGKPDRadSq_eq_mebPowerRadSq]
  refine simplexDistortion_of_powerDistortion
    (fun p : P ↦ gaussianFeatureMap σ p.1) (fun p : P ↦ gaussianKernelWeight σ P p.1)
    (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) s hs hε0 hε1 fun u _ v _ ↦ ?_
  have hd := hG u.1 (Finset.mem_coe.mpr u.2) v.1 (Finset.mem_coe.mpr v.2)
  have hwu := neg_weight_rel_bounds (gaussianKernelWeight_nonpos σ P u.1)
    (hw u.1 (Finset.mem_coe.mpr u.2))
  have hwv := neg_weight_rel_bounds (gaussianKernelWeight_nonpos σ P v.1)
    (hw v.1 (Finset.mem_coe.mpr v.2))
  simp only [powerDist_def, norm_sub_sq_gaussianFeatureMap]
  refine ⟨?_, ?_⟩ <;> linarith [hd.1, hd.2, hwu.1, hwu.2, hwv.1, hwv.2]

/-- **Simplex Distortion Lemma (additive weight distortion form)**: under pairwise squared
Gaussian kernel distance `ε`-distortion (`0 ≤ ε < 1`) and additive weight `η`-distortion
(`|wY (G p) - w_P(p)| ≤ η`), the image Euclidean squared radius satisfies
`(1 - ε) * liftedGKPDRadSq - 2 * η ≤ r_Euc² ≤ (1 + ε) * liftedGKPDRadSq + 2 * η`. -/
theorem simplexDistortion_rkhs_addWeight {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) (s : Finset P) (hs : s.Nonempty)
    {t : ℕ} (G : E → EuclideanSpace ℝ (Fin t)) (wY : EuclideanSpace ℝ (Fin t) → ℝ)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set E) G ε)
    (hw : IsWeightAddDistortion (P : Set E) (gaussianKernelWeight σ P) wY G η) :
    (1 - ε) * liftedGKPDRadSq σ P Subtype.val s hs - 2 * η ≤
        mebPowerRadSq (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) s hs ∧
      mebPowerRadSq (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) s hs ≤
        (1 + ε) * liftedGKPDRadSq σ P Subtype.val s hs + 2 * η := by
  rw [liftedGKPDRadSq_eq_mebPowerRadSq]
  let p₁ : P → GaussianRKHS σ E := fun p ↦ gaussianFeatureMap σ p.1
  let w₁ : P → ℝ := fun p ↦ gaussianKernelWeight σ P p.1
  let p₂ : P → EuclideanSpace ℝ (Fin t) := fun p ↦ G p.1
  let w₂ : P → ℝ := fun p ↦ wY (G p.1)
  have hη : 0 ≤ η := by
    obtain ⟨u₀, _⟩ := hs
    exact (abs_nonneg _).trans (hw u₀.1 (Finset.mem_coe.mpr u₀.2))
  have hdist : ∀ u ∈ s, ∀ v ∈ s,
      (1 - ε) * powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v) + (-2 * η) ≤
        powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ∧
      powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v) ≤
        (1 + ε) * powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v) + 2 * η := by
    intro u _ v _
    have hd := hG u.1 (Finset.mem_coe.mpr u.2) v.1 (Finset.mem_coe.mpr v.2)
    have hwu := neg_weight_add_bounds hε0 (gaussianKernelWeight_nonpos σ P u.1)
      (hw u.1 (Finset.mem_coe.mpr u.2))
    have hwv := neg_weight_add_bounds hε0 (gaussianKernelWeight_nonpos σ P v.1)
      (hw v.1 (Finset.mem_coe.mpr v.2))
    simp only [p₁, w₁, p₂, w₂, powerDist_def, norm_sub_sq_gaussianFeatureMap]
    refine ⟨?_, ?_⟩ <;> linarith [hd.1, hd.2, hwu.1, hwu.2, hwv.1, hwv.2]
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, hlam0, _, hlam1, hrad₁⟩ := mebPowerRadSq_eq_half_sum_powerDist p₁ w₁ s hs
    have haff := half_sum_aff_ge s lam (fun u _ ↦ hlam0 u) hlam1
      (fun u v ↦ powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v))
      (fun u v ↦ powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v))
      (1 - ε) (-2 * η) (sub_nonneg.mpr hε1.le) (fun u hu v hv ↦ (hdist u hu v hv).1)
    have hmin₂ := half_sum_powerDist_le_mebPowerRadSq p₂ w₂ s hs lam (fun u _ ↦ hlam0 u) hlam1
    have hdiv : (-2 * η) / 2 = -η := by ring
    rw [← hrad₁, hdiv] at haff
    dsimp only [p₁, w₁, p₂, w₂] at *
    linarith
  · obtain ⟨mu, hmu0, _, hmu1, hrad₂⟩ := mebPowerRadSq_eq_half_sum_powerDist p₂ w₂ s hs
    have haff := half_sum_aff_le s mu (fun u _ ↦ hmu0 u) hmu1
      (fun u v ↦ powerDist (p₁ u) (p₁ v) (w₁ u) (w₁ v))
      (fun u v ↦ powerDist (p₂ u) (p₂ v) (w₂ u) (w₂ v))
      (1 + ε) (2 * η) (by linarith) (fun u hu v hv ↦ (hdist u hu v hv).2)
    have hmin₁ := half_sum_powerDist_le_mebPowerRadSq p₁ w₁ s hs mu (fun u _ ↦ hmu0 u) hmu1
    have hmul := mul_le_mul_of_nonneg_left hmin₁ (by linarith : 0 ≤ 1 + ε)
    have hdiv : (2 * η) / 2 = η := by ring
    rw [hdiv] at haff
    dsimp only [p₁, w₁, p₂, w₂] at *
    linarith

end SimplexDistortion

/-! ### Section 4.2 (cont.): Theorem 12 -/

section Theorem12

universe u

/-- **Theorem 12 (lifted RKHS version)**: for
`0 < ε < 1`, under pairwise squared Gaussian kernel distance `ε`-distortion and sign-corrected
relative weight `ε`-distortion, the lifted RKHS weighted Čech filtration `rkhsCechComplex σ P`
and the image Euclidean weighted Čech filtration in `EuclideanSpace ℝ (Fin t)` are
multiplicatively `(1 - ε)⁻¹`-interleaved. -/
theorem innerProdDimredGaussKern_lifted {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) {t : ℕ}
    (G : E → EuclideanSpace ℝ (Fin t)) (wY : EuclideanSpace ℝ (Fin t) → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set E) G ε)
    (hw : IsWeightRelDistortion (P : Set E) (gaussianKernelWeight σ P) wY G ε) :
    IsMultInterleaved (rkhsCechComplex σ P)
      (weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1))) ((1 - ε)⁻¹) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hβ_ge : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ h1ε_pos).mpr (by linarith)
  refine ⟨hβ_ge, fun α _ ↦ ⟨?_, ?_⟩⟩
  · intro s hs_mem
    have hs : s.Nonempty := hs_mem.1
    have hs' : s ∈ rkhsCechComplex σ P (α / (1 - ε)⁻¹) := hs_mem
    rw [mem_rkhsCechComplex_iff_liftedGKPDRadSq_le (hs := hs)] at hs'
    change s ∈ weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) α
    rw [mem_weightedCechComplex_iff_mebPowerRadSq_le _ _ α s hs]
    have hdist := (simplexDistortion_rkhs_relWeight σ P s hs G wY hε0.le hε1 hG hw).2
    have hdiv : α / (1 - ε)⁻¹ = α * (1 - ε) := div_inv_eq_mul α (1 - ε)
    rw [hdiv] at hs'
    have hmul : (1 + ε) * liftedGKPDRadSq σ P Subtype.val s hs ≤ (1 + ε) * (α * (1 - ε)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs' (by linarith)
    have hbound : (1 + ε) * (α * (1 - ε)) ^ 2 ≤ α ^ 2 := by
      have hid : α ^ 2 - (1 + ε) * (α * (1 - ε)) ^ 2 = α ^ 2 * ε * (1 + ε - ε ^ 2) := by ring
      have hpoly : 0 ≤ α ^ 2 * ε * (1 + ε - ε ^ 2) := by
        have hpos : 0 ≤ 1 + ε - ε ^ 2 := by nlinarith
        exact mul_nonneg (mul_nonneg (sq_nonneg α) hε0.le) hpos
      linarith
    exact hdist.trans (hmul.trans hbound)
  · intro s hs_mem
    have hs : s.Nonempty := hs_mem.1
    have hs' : s ∈ weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) α := hs_mem
    rw [mem_weightedCechComplex_iff_mebPowerRadSq_le _ _ α s hs] at hs'
    change s ∈ rkhsCechComplex σ P (α * (1 - ε)⁻¹)
    rw [mem_rkhsCechComplex_iff_liftedGKPDRadSq_le (hs := hs)]
    have hdist := (simplexDistortion_rkhs_relWeight σ P s hs G wY hε0.le hε1 hG hw).1
    have hle1 : (1 - ε) * liftedGKPDRadSq σ P Subtype.val s hs ≤ α ^ 2 := hdist.trans hs'
    have hle2 : liftedGKPDRadSq σ P Subtype.val s hs ≤ (1 - ε)⁻¹ * α ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1ε_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1ε_pos.ne', one_mul] at hmul
    have hbound : (1 - ε)⁻¹ * α ^ 2 ≤ (α * (1 - ε)⁻¹) ^ 2 := by
      have hid : (α * (1 - ε)⁻¹) ^ 2 - (1 - ε)⁻¹ * α ^ 2 =
          α ^ 2 * (1 - ε)⁻¹ * ((1 - ε)⁻¹ - 1) := by ring
      have hpos : 0 ≤ α ^ 2 * (1 - ε)⁻¹ * ((1 - ε)⁻¹ - 1) :=
        mul_nonneg (mul_nonneg (sq_nonneg α) (inv_nonneg.mpr h1ε_pos.le)) (sub_nonneg.mpr hβ_ge)
      linarith
    exact hle2.trans hbound

/-- **Persistent homology stability corollary of Theorem 12**: under the hypotheses of
`innerProdDimredGaussKern_lifted`, the 1-parameter `ZMod 2` persistent homology diagrams of
`rkhsCechComplex σ P` and the image Euclidean weighted Čech filtration on logarithmic scale have
interleaving distance at most `ENNReal.ofReal (Real.log ((1 - ε)⁻¹))`. -/
theorem realInterleavingDist_rkhs_euclidean_le {E : Type u} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) {t : ℕ}
    (G : E → EuclideanSpace ℝ (Fin t)) (wY : EuclideanSpace ℝ (Fin t) → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hG : IsPairwiseSqDistortion (gaussianKernelDistSq σ) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set E) G ε)
    (hw : IsWeightRelDistortion (P : Set E) (gaussianKernelWeight σ P) wY G ε)
    (k : ℕ) :
    CategoryTheory.realInterleavingDist
      (logScalePHDiagram (rkhsCechComplex σ P)
        (fun h0 hle ↦ rkhsCechComplex_mono σ P h0.le hle) k)
      (logScalePHDiagram (weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)))
        (fun h0 hle ↦ weightedCechComplex_mono _ _ h0.le hle) k) ≤
      ENNReal.ofReal (Real.log ((1 - ε)⁻¹)) :=
  realInterleavingDist_logScalePHDiagram_le _ _
    (innerProdDimredGaussKern_lifted σ P G wY hε0 hε1 hG hw) k

/-- **Ambient Euclidean counterexample for Theorem 12**: for `σ = 1` and `P = {-2, 2} ⊂ ℝ¹`,
there is an exact (`ε = 0`) isometric map `G : ℝ¹ → ℝ²` of the Gaussian kernel metric on `P`
with matching weights `wY` (satisfying `IsPairwiseSqDistortion` and `IsWeightRelDistortion` for
every `ε ≥ 0`), yet at `α = 1` the full edge `Finset.univ` belongs to the image Euclidean
weighted Čech complex while `Finset.univ ∉ gkpdCechComplex 1 P β` for every `β` with
`β ^ 2 ≤ 3 / 2`. Hence `gkpdCechComplex 1 P` and the image Euclidean weighted Čech filtration
are not multiplicatively `β`-interleaved for any `1 ≤ β` with `β ^ 2 ≤ 3 / 2` (in particular
for `β = 1 = (1 - 0)⁻¹`). -/
theorem not_innerProdDimredGaussKern_ambient :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {q₀, q₁}
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 ∧ 0 ≤ x 0 then Real.sqrt (2 * (1 - Real.exp (-8))) else 0
    let wY : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -(1 / 2 : ℝ) * (1 - Real.exp (-8))
    (∀ {ε : ℝ}, 0 ≤ ε →
      IsPairwiseSqDistortion (gaussianKernelDistSq 1) (fun u v ↦ ‖u - v‖ ^ 2) (P : Set _) G ε ∧
      IsWeightRelDistortion (P : Set _) (gaussianKernelWeight 1 P) wY G ε) ∧
    (Finset.univ : Finset P) ∈
      weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) 1 ∧
    ∀ β : ℝ, 1 ≤ β → β ^ 2 ≤ 3 / 2 →
      ¬ IsMultInterleaved (gkpdCechComplex 1 P)
        (weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1))) β := by
  intro q₀ q₁ P G wY
  have hne : q₀ ≠ q₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [q₀, q₁] at h0
  have hexp8_pos : 0 < Real.exp (-8) := Real.exp_pos _
  have hexp8_lt1 : Real.exp (-8) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hdk_nonneg : 0 ≤ 2 * (1 - Real.exp (-8)) := by linarith
  have hnorm_pair : ‖q₀ - q₁‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [q₀, q₁]
    norm_num
  have hdk_pair : gaussianKernelDistSq 1 q₀ q₁ = 2 * (1 - Real.exp (-8)) := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def, hnorm_pair]
    norm_num
  have hdk_pair_rev : gaussianKernelDistSq 1 q₁ q₀ = 2 * (1 - Real.exp (-8)) := by
    rw [gaussianKernelDistSq_comm, hdk_pair]
  have hw₀ : gaussianKernelWeight 1 P q₀ = -(1 / 2 : ℝ) * (1 - Real.exp (-8)) := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_pair, hdk_pair_rev]
    norm_num
    ring
  have hw₁ : gaussianKernelWeight 1 P q₁ = -(1 / 2 : ℝ) * (1 - Real.exp (-8)) := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_pair, hdk_pair_rev]
    norm_num
    ring
  have hG_pair : ‖G q₀ - G q₁‖ ^ 2 = 2 * (1 - Real.exp (-8)) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [G, q₀, q₁, WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue, one_ne_zero, false_and,
      ↓reduceIte, sub_self, norm_zero]
    have hq0 : ¬ (0 ≤ (-2 : ℝ)) := by norm_num
    have hq1 : (0 ≤ (2 : ℝ)) := by norm_num
    simp only [hq0, hq1, and_false, and_true, ↓reduceIte, zero_sub, norm_neg, Real.norm_eq_abs,
      sq_abs]
    rw [Real.sq_sqrt hdk_nonneg]
    ring
  have hG_exact : ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ y ∈ (P : Set (EuclideanSpace ℝ (Fin 1))), ‖G x - G y‖ ^ 2 = gaussianKernelDistSq 1 x y := by
    intro x hx y hy
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · rw [hG_pair, hdk_pair]
    · rw [norm_sub_rev, hG_pair, hdk_pair_rev]
    · simp
  have hw_exact : ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin 1))),
      wY (G x) = gaussianKernelWeight 1 P x := by
    intro x hx
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hw₀.symm
    · exact hw₁.symm
  have hP_ne : P.Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
  have huniv_ne : (Finset.univ : Finset P).Nonempty :=
    ⟨⟨q₀, Finset.mem_insert_self _ _⟩, Finset.mem_univ _⟩
  have huniv_mem : (Finset.univ : Finset P) ∈
      weightedCechComplex (fun p : P ↦ G p.1) (fun p : P ↦ wY (G p.1)) 1 := by
    refine ⟨huniv_ne, (1 / 2 : ℝ) • G q₀ + (1 / 2 : ℝ) • G q₁, fun p _ ↦ ?_⟩
    have hp_cases : p.1 = q₀ ∨ p.1 = q₁ := by
      rcases Finset.mem_insert.mp p.2 with hp0 | hp1
      · exact Or.inl hp0
      · exact Or.inr (Finset.mem_singleton.mp hp1)
    have hdist_mid : ‖((1 / 2 : ℝ) • G q₀ + (1 / 2 : ℝ) • G q₁) - G p.1‖ ^ 2 =
        (1 / 4 : ℝ) * ‖G q₀ - G q₁‖ ^ 2 := by
      rcases hp_cases with hp0 | hp1
      · rw [hp0]
        have heq : (1 / 2 : ℝ) • G q₀ + (1 / 2 : ℝ) • G q₁ - G q₀ =
            (-(1 / 2 : ℝ)) • (G q₀ - G q₁) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      · rw [hp1]
        have heq : (1 / 2 : ℝ) • G q₀ + (1 / 2 : ℝ) • G q₁ - G q₁ =
            (1 / 2 : ℝ) • (G q₀ - G q₁) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    rw [hdist_mid, hG_pair]
    dsimp [wY]
    linarith
  refine ⟨fun {ε} hε ↦ ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩, huniv_mem, fun β hβ1 hβ2 hmult ↦ ?_⟩
  · dsimp only
    rw [hG_exact x hx y hy]
    have hnonneg : 0 ≤ gaussianKernelDistSq 1 x y := gaussianKernelDistSq_nonneg 1 x y
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rw [hw_exact x hx, sub_self, abs_zero]
    exact mul_nonneg hε (abs_nonneg _)
  · have hsub := (hmult.2 1 zero_lt_one).2 huniv_mem
    obtain ⟨_, x, hx⟩ := hsub
    have hobj_le : ambientGKPDObj 1 P id P hP_ne x ≤ (1 * β) ^ 2 := by
      rw [ambientGKPDObj_def, Finset.sup'_le_iff]
      intro q hq
      have hq_mem := hx ⟨q, hq⟩ (Finset.mem_univ _)
      dsimp only [id_eq] at hq_mem ⊢
      linarith
    have hobj_gt : 3 / 2 < ambientGKPDObj 1 P id P hP_ne x := not_ambientGKPD_decomposition_real.1 x
    have hsq : (1 * β) ^ 2 ≤ 3 / 2 := by simpa using hβ2
    linarith

end Theorem12

end Papers.arxiv_2301_03321
