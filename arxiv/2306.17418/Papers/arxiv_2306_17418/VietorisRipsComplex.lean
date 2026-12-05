module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Sample Distance Matrices, Threshold Graphs, and Vietoris–Rips Homology

Formalizes the pairwise distance matrices, `{0, 1}` threshold adjacency matrices `A(t)`, threshold
graphs `G(t)`, Vietoris–Rips clique complexes `CL(t)` (with comparison to open-ball
`AbstractSimplicialComplex.vietorisRipsComplex`), functorial induced chain and simplicial homology
maps, and finite-dimensionality over fields on finite vertex sets from Section 4.1 of
Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`,
`arXiv.tex`, lines 426–441).

## Main declarations

- **Sample distance matrices**: `sampleDistMatrix`, `sampleDistMatrix_def`,
  `sampleDistMatrix_apply`, `sampleDistMatrix_dist_diag`, `sampleDistMatrix_dist_comm`,
  `isSymm_sampleDistMatrix_dist`, `sampleDistMatrix_dist_nonneg`,
  `sampleDistMatrix_dist_triangle`, `sampleDistMatrix_comp_isometry`,
  `sampleDistMatrix_dist_pos_of_injective`, `sampleDistMatrix_dist_eq_zero_iff_of_injective`.
- **Threshold graphs, adjacency matrices, and Vietoris–Rips complexes**: `thresholdGraph`,
  `thresholdGraph_mono`, `metricThresholdGraph`, `vietorisRipsComplex`,
  `isFlag_vietorisRipsComplex`, `vietorisRipsComplex_mono`, `monotone_vietorisRipsComplex`,
  `vietorisRipsComplex_le_metricVietorisRipsComplex`, `thresholdAdjMatrix`,
  `thresholdAdjMatrix_mono`, `isAdjMatrix_thresholdAdjMatrix`, `adjMatrix_thresholdGraph`,
  `toGraph_thresholdAdjMatrix`, `vietorisRipsInclusion`.
- **Induced chain and homology maps**: `vietorisRipsChainMap`, `simplicialHomologyMap`,
  `vietorisRipsHomologyMap`, `finiteDimensional_simplicialHomology`,
  `finiteDimensional_vietorisRipsComplex_simplicialHomology`.

## Source correspondence

- Section 4.1 (`\label{sec:pers-hom}`, `arXiv.tex` lines 426–441):
  `sampleDistMatrix`, `thresholdAdjMatrix`, `thresholdGraph`, `vietorisRipsComplex`,
  `vietorisRipsInclusion`, `vietorisRipsChainMap`, `simplicialHomologyMap`,
  `vietorisRipsHomologyMap`, `finiteDimensional_simplicialHomology`.

## Formalization notes

None.
-/

public section

noncomputable section
open CategoryTheory
universe u v

namespace Papers.arxiv_2306_17418

/-! ### 1. Sample distance matrices and pseudometric properties -/

section SampleDistMatrix
variable {C ι : Type*}

/-- Pairwise distance matrix `D_{i, j} = d (x i) (x j)` of a sample `x : ι → C`. -/
@[expose] def sampleDistMatrix (d : C → C → ℝ) (x : ι → C) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ d (x i) (x j)

theorem sampleDistMatrix_def (d : C → C → ℝ) (x : ι → C) :
    sampleDistMatrix d x = Matrix.of fun i j ↦ d (x i) (x j) := rfl

@[simp, grind =] theorem sampleDistMatrix_apply (d : C → C → ℝ) (x : ι → C) (i j : ι) :
    sampleDistMatrix d x i j = d (x i) (x j) := rfl
end SampleDistMatrix

section PseudoMetricSample
variable {C ι : Type*} [PseudoMetricSpace C]

/-- Diagonal entries of `sampleDistMatrix dist x` vanish. -/
theorem sampleDistMatrix_dist_diag (x : ι → C) (i : ι) :
    sampleDistMatrix dist x i i = 0 := dist_self (x i)

/-- Symmetry of `sampleDistMatrix dist x` entrywise. -/
theorem sampleDistMatrix_dist_comm (x : ι → C) (i j : ι) :
    sampleDistMatrix dist x i j = sampleDistMatrix dist x j i := dist_comm (x i) (x j)

/-- `sampleDistMatrix dist x` is a symmetric matrix. -/
theorem isSymm_sampleDistMatrix_dist (x : ι → C) : (sampleDistMatrix dist x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ dist_comm (x j) (x i)

/-- Every entry of `sampleDistMatrix dist x` is non-negative. -/
theorem sampleDistMatrix_dist_nonneg (x : ι → C) (i j : ι) :
    0 ≤ sampleDistMatrix dist x i j := dist_nonneg

/-- Triangle inequality for entries of `sampleDistMatrix dist x`. -/
theorem sampleDistMatrix_dist_triangle (x : ι → C) (i j k : ι) :
    sampleDistMatrix dist x i k ≤ sampleDistMatrix dist x i j + sampleDistMatrix dist x j k :=
  dist_triangle (x i) (x j) (x k)

/-- Applying an isometry `f` preserves the pairwise distance matrix of a sample `x`. -/
theorem sampleDistMatrix_comp_isometry {C' : Type*} [PseudoMetricSpace C'] {f : C → C'}
    (hf : Isometry f) (x : ι → C) : sampleDistMatrix dist (f ∘ x) = sampleDistMatrix dist x := by
  ext i j; exact hf.dist_eq (x i) (x j)
end PseudoMetricSample

section MetricSample
variable {C ι : Type*} [MetricSpace C]

/-- Off-diagonal entries of `sampleDistMatrix dist x` are positive for injective `x`. -/
theorem sampleDistMatrix_dist_pos_of_injective {x : ι → C} (hx : Function.Injective x) {i j : ι}
    (hij : i ≠ j) : 0 < sampleDistMatrix dist x i j := dist_pos.mpr (hx.ne hij)

theorem sampleDistMatrix_dist_eq_zero_iff_of_injective {x : ι → C} (hx : Function.Injective x)
    {i j : ι} : sampleDistMatrix dist x i j = 0 ↔ i = j := by
  rw [sampleDistMatrix_apply, dist_eq_zero, hx.eq_iff]
end MetricSample

/-! ### 2. Threshold `{0, 1}`-matrices `A(t)`, graphs `G(t)`, and Vietoris–Rips complexes `CL(t)` -/

section ThresholdGraphAndVR
variable {ι : Type*}

/-- Threshold simple graph `G(t)` associated to `D : Matrix ι ι ℝ` at scale `t : ℝ`. -/
@[expose] def thresholdGraph (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ D i j ≤ t
  symm := ⟨fun i j ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [hSymm.apply i j]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem thresholdGraph_def (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    thresholdGraph D hSymm t =
      { Adj := fun i j ↦ i ≠ j ∧ D i j ≤ t
        symm := ⟨fun i j ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [hSymm.apply i j]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem thresholdGraph_adj {D : Matrix ι ι ℝ} {hSymm : D.IsSymm} {t : ℝ}
    {i j : ι} : (thresholdGraph D hSymm t).Adj i j ↔ i ≠ j ∧ D i j ≤ t := Iff.rfl

/-- Threshold graph monotonicity: `G(t₁) ≤ G(t₂)` whenever `t₁ ≤ t₂`. -/
theorem thresholdGraph_mono {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    thresholdGraph D hSymm t₁ ≤ thresholdGraph D hSymm t₂ :=
  fun _ _ ⟨hne, hle⟩ ↦ ⟨hne, hle.trans ht⟩

/-- Metric threshold graph on `ι` determined by a sample `x : ι → C` in a pseudometric space. -/
@[expose] def metricThresholdGraph {C : Type*} [PseudoMetricSpace C] (x : ι → C) (t : ℝ) :
    SimpleGraph ι :=
  thresholdGraph (sampleDistMatrix dist x) (isSymm_sampleDistMatrix_dist x) t

theorem metricThresholdGraph_def {C : Type*} [PseudoMetricSpace C] (x : ι → C) (t : ℝ) :
    metricThresholdGraph x t =
      thresholdGraph (sampleDistMatrix dist x) (isSymm_sampleDistMatrix_dist x) t := rfl

@[simp, grind =] theorem metricThresholdGraph_adj {C : Type*} [PseudoMetricSpace C] {x : ι → C}
    {t : ℝ} {i j : ι} :
    (metricThresholdGraph x t).Adj i j ↔ i ≠ j ∧ dist (x i) (x j) ≤ t := Iff.rfl

/-- Vietoris–Rips clique complex `CL(t)` of a symmetric matrix `D` at closed threshold `t`. -/
@[expose] def vietorisRipsComplex (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    AbstractSimplicialComplex ι := (thresholdGraph D hSymm t).cliqueComplex

theorem vietorisRipsComplex_def (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    vietorisRipsComplex D hSymm t = (thresholdGraph D hSymm t).cliqueComplex := rfl

@[simp, grind =] theorem mem_vietorisRipsComplex_iff {D : Matrix ι ι ℝ} {hSymm : D.IsSymm} {t : ℝ}
    {σ : Finset ι} :
    σ ∈ vietorisRipsComplex D hSymm t ↔
      σ.Nonempty ∧ ∀ ⦃u : ι⦄, u ∈ σ → ∀ ⦃v : ι⦄, v ∈ σ → u ≠ v → D u v ≤ t := by
  rw [vietorisRipsComplex_def, SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.isClique_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h u hu v hv hne ↦ (h hu hv hne).2, fun h u hu v hv hne ↦ ⟨hne, h hu hv hne⟩⟩

@[simp] theorem oneSkeleton_vietorisRipsComplex (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    (vietorisRipsComplex D hSymm t).oneSkeleton = thresholdGraph D hSymm t := by
  rw [vietorisRipsComplex_def, SimpleGraph.oneSkeleton_cliqueComplex]

/-- Every Vietoris–Rips complex `vietorisRipsComplex D hSymm t` is a flag complex. -/
theorem isFlag_vietorisRipsComplex (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    (vietorisRipsComplex D hSymm t).IsFlag := by
  rw [vietorisRipsComplex_def]; exact SimpleGraph.isFlag_cliqueComplex _

/-- Filtration monotonicity: `CL(t₁) ≤ CL(t₂)` whenever `t₁ ≤ t₂`. -/
theorem vietorisRipsComplex_mono {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : vietorisRipsComplex D hSymm t₁ ≤ vietorisRipsComplex D hSymm t₂ :=
  SimpleGraph.cliqueComplex_mono (thresholdGraph_mono hSymm ht)

/-- Monotonicity of `vietorisRipsComplex D hSymm` as a `Monotone` function on `ℝ`. -/
theorem monotone_vietorisRipsComplex {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) :
    Monotone (vietorisRipsComplex D hSymm) := fun _ _ ht ↦ vietorisRipsComplex_mono hSymm ht

/-- Comparison with the open-threshold metric Vietoris–Rips complex
`AbstractSimplicialComplex.vietorisRipsComplex`: for `t < r` with `0 < r`, the closed-threshold
complex at `t` embeds in the open-threshold complex at `r`. -/
theorem vietorisRipsComplex_le_metricVietorisRipsComplex {X : Type*} [PseudoMetricSpace X]
    {t r : ℝ} (hr : 0 < r) (htr : t < r) :
    vietorisRipsComplex (sampleDistMatrix dist (id : X → X))
        (isSymm_sampleDistMatrix_dist (id : X → X)) t ≤
      AbstractSimplicialComplex.vietorisRipsComplex X r hr := by
  intro σ hσ
  change σ ∈ vietorisRipsComplex (sampleDistMatrix dist (id : X → X))
      (isSymm_sampleDistMatrix_dist (id : X → X)) t at hσ
  rw [mem_vietorisRipsComplex_iff] at hσ
  change σ ∈ AbstractSimplicialComplex.vietorisRipsComplex X r hr
  rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
  refine ⟨hσ.1, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simpa using hr
  · exact lt_of_le_of_lt (hσ.2 hu hv huv) htr
end ThresholdGraphAndVR

section ThresholdAdjAndInclusion
variable {ι : Type*} [DecidableEq ι]

/-- Decidability of adjacency in `thresholdGraph D hSymm t` over `[DecidableEq ι]`. -/
instance instDecidableRelThresholdGraphAdj (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    DecidableRel (thresholdGraph D hSymm t).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ D i j ≤ t))

/-- `{0, 1}` threshold adjacency matrix `A(t)` associated to `D` at scale `t`. -/
@[expose] def thresholdAdjMatrix (D : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if D i j > t ∨ i = j then 0 else 1

theorem thresholdAdjMatrix_def (D : Matrix ι ι ℝ) (t : ℝ) :
    thresholdAdjMatrix D t = Matrix.of fun i j ↦ if D i j > t ∨ i = j then 0 else 1 := rfl

@[simp, grind =] theorem thresholdAdjMatrix_apply (D : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    thresholdAdjMatrix D t i j = if D i j > t ∨ i = j then 0 else 1 := rfl

/-- Diagonal entries of `thresholdAdjMatrix D t` vanish. -/
theorem thresholdAdjMatrix_diag (D : Matrix ι ι ℝ) (t : ℝ) (i : ι) :
    thresholdAdjMatrix D t i i = 0 := by simp [thresholdAdjMatrix_apply]

/-- Characterization of zero entries in `thresholdAdjMatrix D t`. -/
theorem thresholdAdjMatrix_eq_zero_iff {D : Matrix ι ι ℝ} {t : ℝ} {i j : ι} :
    thresholdAdjMatrix D t i j = 0 ↔ D i j > t ∨ i = j := by
  rw [thresholdAdjMatrix_apply]; by_cases h : D i j > t ∨ i = j <;> simp [h]

/-- Characterization of unit entries in `thresholdAdjMatrix D t`. -/
theorem thresholdAdjMatrix_eq_one_iff {D : Matrix ι ι ℝ} {t : ℝ} {i j : ι} :
    thresholdAdjMatrix D t i j = 1 ↔ i ≠ j ∧ D i j ≤ t := by
  rw [thresholdAdjMatrix_apply]
  by_cases h : D i j > t ∨ i = j
  · rw [ite_eq_left h]
    refine ⟨fun h01 ↦ absurd h01 zero_ne_one, fun ⟨hne, hle⟩ ↦ ?_⟩
    rcases h with hgt | heq <;> [linarith; exact (hne heq).elim]
  · rw [ite_eq_right h]; push Not at h; exact ⟨fun _ ↦ ⟨h.2, h.1⟩, fun _ ↦ rfl⟩

/-- Every entry of `thresholdAdjMatrix D t` lies in `{0, 1}`. -/
theorem thresholdAdjMatrix_zero_or_one (D : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    thresholdAdjMatrix D t i j = 0 ∨ thresholdAdjMatrix D t i j = 1 := by
  rw [thresholdAdjMatrix_apply]; by_cases h : D i j > t ∨ i = j <;> simp [h]

/-- Entrywise monotonicity of `thresholdAdjMatrix D` in the threshold `t`. -/
theorem thresholdAdjMatrix_mono (D : Matrix ι ι ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (i j : ι) :
    thresholdAdjMatrix D t₁ i j ≤ thresholdAdjMatrix D t₂ i j := by
  simp only [thresholdAdjMatrix_apply]
  by_cases h₁ : D i j > t₁ ∨ i = j <;> by_cases h₂ : D i j > t₂ ∨ i = j
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · exfalso; rcases h₂ with hgt | rfl
    · exact h₁ (Or.inl (lt_of_le_of_lt ht hgt))
    · exact h₁ (Or.inr rfl)
  · simp [h₁, h₂]

/-- Symmetry of `thresholdAdjMatrix D t` when `D` is symmetric. -/
theorem isSymm_thresholdAdjMatrix {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (t : ℝ) :
    (thresholdAdjMatrix D t).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [thresholdAdjMatrix_apply, hSymm.apply j i, eq_comm (a := j) (b := i)]

/-- `thresholdAdjMatrix D t` satisfies `Matrix.IsAdjMatrix` whenever `D` is symmetric. -/
theorem isAdjMatrix_thresholdAdjMatrix {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (t : ℝ) :
    (thresholdAdjMatrix D t).IsAdjMatrix where
  zero_or_one := thresholdAdjMatrix_zero_or_one D t
  symm := isSymm_thresholdAdjMatrix hSymm t
  apply_diag := thresholdAdjMatrix_diag D t

@[simp] theorem adjMatrix_thresholdGraph (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    (thresholdGraph D hSymm t).adjMatrix ℝ = thresholdAdjMatrix D t := by
  ext i j; simp only [SimpleGraph.adjMatrix_apply, thresholdGraph_adj, thresholdAdjMatrix_apply]
  by_cases h₁ : i ≠ j ∧ D i j ≤ t
  · have h₂ : ¬ (D i j > t ∨ i = j) := fun h ↦ by
      rcases h with hgt | rfl <;> [linarith [h₁.2]; exact h₁.1 rfl]
    simp [h₁]
  · have h₂ : D i j > t ∨ i = j := by by_contra hn; push Not at hn; exact h₁ ⟨hn.2, hn.1⟩
    simp [h₁, h₂]

@[simp] theorem toGraph_thresholdAdjMatrix (D : Matrix ι ι ℝ) (hSymm : D.IsSymm) (t : ℝ) :
    (isAdjMatrix_thresholdAdjMatrix hSymm t).toGraph = thresholdGraph D hSymm t := by
  ext i j; change thresholdAdjMatrix D t i j = 1 ↔ i ≠ j ∧ D i j ≤ t
  exact thresholdAdjMatrix_eq_one_iff

/-- Canonical simplicial inclusion map `CL(t₁) ↪ CL(t₂)` for `t₁ ≤ t₂`. -/
@[expose] def vietorisRipsInclusion {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    PreAbstractSimplicialComplex.SimplicialMap
      (vietorisRipsComplex D hSymm t₁).toPreAbstractSimplicialComplex
      (vietorisRipsComplex D hSymm t₂).toPreAbstractSimplicialComplex :=
  SimpleGraph.cliqueComplexMap id fun _ _ hadj ↦ Or.inr (thresholdGraph_mono hSymm ht hadj)

theorem vietorisRipsInclusion_def {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    vietorisRipsInclusion hSymm ht = SimpleGraph.cliqueComplexMap id
      (fun _ _ hadj ↦ Or.inr (thresholdGraph_mono hSymm ht hadj)) := rfl

@[simp, grind =] theorem vietorisRipsInclusion_apply {D : Matrix ι ι ℝ} (hSymm : D.IsSymm)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (v : ι) : vietorisRipsInclusion hSymm ht v = v := rfl

@[simp] theorem coe_vietorisRipsInclusion {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : ⇑(vietorisRipsInclusion hSymm ht) = id := rfl

@[simp] theorem vietorisRipsInclusion_refl {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (t : ℝ) :
    vietorisRipsInclusion hSymm (le_refl t) = PreAbstractSimplicialComplex.SimplicialMap.id
      (vietorisRipsComplex D hSymm t).toPreAbstractSimplicialComplex := by
  apply DFunLike.ext; intro v; simp

@[simp] theorem vietorisRipsInclusion_comp {D : Matrix ι ι ℝ} (hSymm : D.IsSymm)
    {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) :
    (vietorisRipsInclusion hSymm ht₂₃).comp (vietorisRipsInclusion hSymm ht₁₂) =
      vietorisRipsInclusion hSymm (ht₁₂.trans ht₂₃) := by
  apply DFunLike.ext; intro v; simp
end ThresholdAdjAndInclusion

/-! ### 3. Induced chain maps, simplicial homology functoriality, and finite-dimensionality -/

section ChainAndHomologyMaps
variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]

/-- Chain map on ordered simplicial chain complexes induced by `vietorisRipsInclusion hSymm ht`. -/
@[expose] def vietorisRipsChainMap {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (R : Type v) [Ring R]
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    TauCeti.orderedSimplicialChainComplex (vietorisRipsComplex D hSymm t₁) R ⟶
      TauCeti.orderedSimplicialChainComplex (vietorisRipsComplex D hSymm t₂) R :=
  TauCeti.orderedSimplicialChainComplexMap R (vietorisRipsInclusion hSymm ht)

theorem vietorisRipsChainMap_def {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (R : Type v) [Ring R]
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    vietorisRipsChainMap hSymm R ht =
      TauCeti.orderedSimplicialChainComplexMap R (vietorisRipsInclusion hSymm ht) := rfl

@[simp] theorem vietorisRipsChainMap_refl {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (R : Type v)
    [Ring R] (t : ℝ) : vietorisRipsChainMap hSymm R (le_refl t) = 𝟙 _ := by
  rw [vietorisRipsChainMap_def, vietorisRipsInclusion_refl,
    TauCeti.orderedSimplicialChainComplexMap_id]

@[simp] theorem vietorisRipsChainMap_comp {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (R : Type v)
    [Ring R] {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) :
    vietorisRipsChainMap hSymm R ht₁₂ ≫ vietorisRipsChainMap hSymm R ht₂₃ =
      vietorisRipsChainMap hSymm R (ht₁₂.trans ht₂₃) := by
  rw [vietorisRipsChainMap_def, vietorisRipsChainMap_def, vietorisRipsChainMap_def,
    ← TauCeti.orderedSimplicialChainComplexMap_comp, vietorisRipsInclusion_comp]

/-- Induced `R`-linear map on `i`-th simplicial homology associated to a simplicial map `f`. -/
@[expose] def simplicialHomologyMap {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (i : ℕ) : K.SimplicialHomology R i →ₗ[R] L.SimplicialHomology R i :=
  (L.orderedSimplicialChainComplexHomologyEquiv R i).toLinearMap ∘ₗ
    (HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R f) i).hom ∘ₗ
    (K.orderedSimplicialChainComplexHomologyEquiv R i).symm.toLinearMap

theorem simplicialHomologyMap_def {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (i : ℕ) :
    simplicialHomologyMap R f i =
      (L.orderedSimplicialChainComplexHomologyEquiv R i).toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R f) i).hom ∘ₗ
        (K.orderedSimplicialChainComplexHomologyEquiv R i).symm.toLinearMap := rfl

@[simp] theorem simplicialHomologyMap_orderedSimplicialChainComplexHomologyEquiv
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (i : ℕ) (x : (TauCeti.orderedSimplicialChainComplex K R).homology i) :
    simplicialHomologyMap R f i (K.orderedSimplicialChainComplexHomologyEquiv R i x) =
      L.orderedSimplicialChainComplexHomologyEquiv R i
        ((HomologicalComplex.homologyMap
          (TauCeti.orderedSimplicialChainComplexMap R f) i).hom x) := by
  simp [simplicialHomologyMap_def]

@[simp] theorem simplicialHomologyMap_id (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (i : ℕ) :
    simplicialHomologyMap R
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) i =
      LinearMap.id := by ext x; simp [simplicialHomologyMap_def]

@[simp] theorem simplicialHomologyMap_comp {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} {P : AbstractSimplicialComplex τ} (R : Type v) [Ring R]
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (i : ℕ) :
    simplicialHomologyMap R (g.comp f) i =
      simplicialHomologyMap R g i ∘ₗ simplicialHomologyMap R f i := by
  ext x
  simp [simplicialHomologyMap_def, TauCeti.orderedSimplicialChainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- Induced `R`-linear map `H_i(CL(t₁); R) →ₗ[R] H_i(CL(t₂); R)` on Vietoris–Rips homology. -/
@[expose] def vietorisRipsHomologyMap (R : Type v) [Ring R] {D : Matrix ι ι ℝ} (hSymm : D.IsSymm)
    (i : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (vietorisRipsComplex D hSymm t₁).SimplicialHomology R i →ₗ[R]
      (vietorisRipsComplex D hSymm t₂).SimplicialHomology R i :=
  simplicialHomologyMap R (vietorisRipsInclusion hSymm ht) i

theorem vietorisRipsHomologyMap_def (R : Type v) [Ring R] {D : Matrix ι ι ℝ} (hSymm : D.IsSymm)
    (i : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    vietorisRipsHomologyMap R hSymm i ht =
      simplicialHomologyMap R (vietorisRipsInclusion hSymm ht) i := rfl

@[simp] theorem vietorisRipsHomologyMap_orderedSimplicialChainComplexHomologyEquiv
    (R : Type v) [Ring R] {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (i : ℕ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (x : (TauCeti.orderedSimplicialChainComplex (vietorisRipsComplex D hSymm t₁) R).homology i) :
    vietorisRipsHomologyMap R hSymm i ht
        ((vietorisRipsComplex D hSymm t₁).orderedSimplicialChainComplexHomologyEquiv R i x) =
      (vietorisRipsComplex D hSymm t₂).orderedSimplicialChainComplexHomologyEquiv R i
        ((HomologicalComplex.homologyMap (vietorisRipsChainMap hSymm R ht) i).hom x) := by
  rw [vietorisRipsHomologyMap_def, vietorisRipsChainMap_def,
    simplicialHomologyMap_orderedSimplicialChainComplexHomologyEquiv]

@[simp] theorem vietorisRipsHomologyMap_refl (R : Type v) [Ring R] {D : Matrix ι ι ℝ}
    (hSymm : D.IsSymm) (i : ℕ) (t : ℝ) :
    vietorisRipsHomologyMap R hSymm i (le_refl t) = LinearMap.id := by
  rw [vietorisRipsHomologyMap_def, vietorisRipsInclusion_refl, simplicialHomologyMap_id]

@[simp] theorem vietorisRipsHomologyMap_comp (R : Type v) [Ring R] {D : Matrix ι ι ℝ}
    (hSymm : D.IsSymm) (i : ℕ) {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) :
    vietorisRipsHomologyMap R hSymm i ht₂₃ ∘ₗ vietorisRipsHomologyMap R hSymm i ht₁₂ =
      vietorisRipsHomologyMap R hSymm i (ht₁₂.trans ht₂₃) := by
  rw [vietorisRipsHomologyMap_def, vietorisRipsHomologyMap_def, vietorisRipsHomologyMap_def,
    ← simplicialHomologyMap_comp, vietorisRipsInclusion_comp]
end ChainAndHomologyMaps

section FiniteDimensionalHomology
variable {ι : Type u} [Finite ι] [LinearOrder ι] (𝔽 : Type v) [Field 𝔽]

/-- Over a field `𝔽` and finite vertex type `ι`, `K.SimplicialHomology 𝔽 i` is
finite-dimensional. -/
theorem finiteDimensional_simplicialHomology (K : AbstractSimplicialComplex ι) (i : ℕ) :
    FiniteDimensional 𝔽 (K.SimplicialHomology 𝔽 i) := by
  have : Finite (K.RealizationCell i) := K.finite_realizationCell_of_finite (Set.toFinite K.faces)
  infer_instance

/-- Every Vietoris–Rips homology group `H_i(CL(t); 𝔽)` on a finite vertex set is
finite-dimensional over `𝔽`. -/
theorem finiteDimensional_vietorisRipsComplex_simplicialHomology
    {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (t : ℝ) (i : ℕ) :
    FiniteDimensional 𝔽 ((vietorisRipsComplex D hSymm t).SimplicialHomology 𝔽 i) :=
  finiteDimensional_simplicialHomology 𝔽 (vietorisRipsComplex D hSymm t) i
end FiniteDimensionalHomology

end Papers.arxiv_2306_17418
