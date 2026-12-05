module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension
public import PaperLib.Dynamics.ThermodynamicFormalism.MetricPressure

/-!
# Core Definitions for Non-Dense Orbit Sets and Moran-Like Fractals (`arXiv:2306.05005`)

Shared definitions for Jiao Yang, Ercai Chen, and Xiaoyao Zhou, *"Non-dense orbit sets carry full
metric mean dimension"* (`arXiv:2306.05005v2`): `nonDenseOrbitSet`, `strictBowenSepMaxcard`,
`strictScaleEntropySep`, `strictUpperMetricMeanDim`, `strictLowerMetricMeanDim`, `MoranSchedule`
(with `chunks`, `hatLen`, `levelTime`, `blockStart`, `chunkLen`, `chunkRelStart`, `markerRelPos`,
`Prefix`, `restrictPrefix`), `blockShadowSet`, `cylinderShadowSet`, `moranLevel`, and
`moranFractal`.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics Set Filter Topology Bornology ExpGrowth ENNReal
open scoped NNReal ENNReal

section NonDenseOrbitSet

/-- The non-dense forward orbit set
`E(z₀) = {x : X | z₀ ∉ forwardOrbitClosure f x}` relative to a target point `z₀ : X`. -/
def nonDenseOrbitSet {X : Type*} [TopologicalSpace X] (f : X → X) (z₀ : X) : Set X :=
  {x : X | z₀ ∉ forwardOrbitClosure f x}

lemma nonDenseOrbitSet_def {X : Type*} [TopologicalSpace X] (f : X → X) (z₀ : X) :
    nonDenseOrbitSet f z₀ = {x : X | z₀ ∉ forwardOrbitClosure f x} := by rfl

@[simp, grind =]
lemma mem_nonDenseOrbitSet_iff {X : Type*} [TopologicalSpace X] {f : X → X} {z₀ x : X} :
    x ∈ nonDenseOrbitSet f z₀ ↔ z₀ ∉ forwardOrbitClosure f x := by rfl

lemma mem_nonDenseOrbitSet_iff_range {X : Type*} [TopologicalSpace X] {f : X → X} {z₀ x : X} :
    x ∈ nonDenseOrbitSet f z₀ ↔ z₀ ∉ closure (Set.range fun n : ℕ ↦ f^[n] x) := by
  rw [mem_nonDenseOrbitSet_iff, forwardOrbitClosure_def, forwardOrbit_def]

end NonDenseOrbitSet

section StrictMetricMeanDimension

variable {X : Type*} [PseudoMetricSpace X]

/-- Maximum cardinality `s(f, Z, n, ε)` of a finite strictly `(n, ε)`-Bowen-separated subset of
`Z`, matching `main.tex:175–177` (`d_n(x, y) > ε`). -/
noncomputable def strictBowenSepMaxcard (f : X → X) (Z : Set X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsStrictBowenSeparated f Z n ε s), (s.card : ℕ∞)

lemma strictBowenSepMaxcard_def (f : X → X) (Z : Set X) (n : ℕ) (ε : ℝ) :
    strictBowenSepMaxcard f Z n ε =
      ⨆ (s : Finset X) (_ : IsStrictBowenSeparated f Z n ε s), (s.card : ℕ∞) := by rfl

/-- Strict separated scale entropy at scale `ε`:
`(expGrowthSup (n ↦ strictBowenSepMaxcard f Z n ε)).toENNReal`. -/
noncomputable def strictScaleEntropySep (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (strictBowenSepMaxcard f Z n ε : ℝ≥0∞)).toENNReal

lemma strictScaleEntropySep_def (f : X → X) (Z : Set X) (ε : ℝ) :
    strictScaleEntropySep f Z ε =
      (expGrowthSup fun n ↦ (strictBowenSepMaxcard f Z n ε : ℝ≥0∞)).toENNReal := by rfl

/-- Classical upper metric mean dimension formulated with strict `(n, ε)`-separated sets. -/
noncomputable def strictUpperMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

lemma strictUpperMetricMeanDim_def (f : X → X) (Z : Set X) :
    strictUpperMetricMeanDim f Z =
      limsup (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by rfl

/-- Classical lower metric mean dimension formulated with strict `(n, ε)`-separated sets. -/
noncomputable def strictLowerMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

lemma strictLowerMetricMeanDim_def (f : X → X) (Z : Set X) :
    strictLowerMetricMeanDim f Z =
      liminf (fun ε : ℝ ↦ strictScaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by rfl

end StrictMetricMeanDimension

section MoranDefs

/-- Combinatorial schedule parametrizing the recursive Moran-like construction: chunk size `M`,
specification gap `m`, separated-orbit horizon `n i`, block multiplicity `N i`, and chosen finite
separated sets `S i` at each level `i : ℕ`. -/
@[ext]
structure MoranSchedule (X : Type*) where
  /-- Maximum chunk length per sub-block. -/
  M : ℕ
  /-- Specification gap between consecutive shadowing segments. -/
  m : ℕ
  /-- Separated orbit horizon `n i` at level `i`. -/
  n : ℕ → ℕ
  /-- Number of blocks `N i` concatenated at level `i`. -/
  N : ℕ → ℕ
  /-- Finite separated subset `S i` at level `i`. -/
  S : ℕ → Finset X

namespace MoranSchedule

variable {X : Type*} (G : MoranSchedule X)

/-- Combinatorial sub-chunk count `(G.n i - 1) / G.M + 1` in each level-`i` block; equals
`⌈G.n i / G.M⌉` when `1 ≤ G.M` and `1 ≤ G.n i`. -/
def chunks (i : ℕ) : ℕ := (G.n i - 1) / G.M + 1

lemma chunks_def (i : ℕ) : G.chunks i = (G.n i - 1) / G.M + 1 := by rfl

/-- Total shadowed length `n̂_i = n_i + (c_i - 1)(2m + 1)` of one level-`i` block. -/
def hatLen (i : ℕ) : ℕ := G.n i + (G.chunks i - 1) * (2 * G.m + 1)

lemma hatLen_def (i : ℕ) : G.hatLen i = G.n i + (G.chunks i - 1) * (2 * G.m + 1) := by rfl

/-- Cumulative duration `t_k` after finishing levels `0, ..., k - 1`, with `t_0 = 0` and
`t_{k+1} = t_k + N_k (n̂_k + m)`. -/
def levelTime (G : MoranSchedule X) : ℕ → ℕ
  | 0 => 0
  | k + 1 => G.levelTime k + G.N k * (G.hatLen k + G.m)

@[simp, grind =]
lemma levelTime_zero : G.levelTime 0 = 0 := by rfl

@[simp, grind =]
lemma levelTime_succ (k : ℕ) :
    G.levelTime (k + 1) = G.levelTime k + G.N k * (G.hatLen k + G.m) := by rfl

/-- Start time `t_i + j (n̂_i + m)` of block `j` at level `i`. -/
def blockStart (i j : ℕ) : ℕ := G.levelTime i + j * (G.hatLen i + G.m)

lemma blockStart_def (i j : ℕ) :
    G.blockStart i j = G.levelTime i + j * (G.hatLen i + G.m) := by rfl

/-- Length of sub-chunk `r < G.chunks i` within a level-`i` block (`M` except possibly the last
remainder chunk). -/
def chunkLen (i r : ℕ) : ℕ :=
  if r + 1 < G.chunks i then G.M else G.n i - (G.chunks i - 1) * G.M

lemma chunkLen_def (i r : ℕ) :
    G.chunkLen i r = if r + 1 < G.chunks i then G.M else G.n i - (G.chunks i - 1) * G.M := by rfl

/-- Relative start time within a block of sub-chunk `r`. -/
def chunkRelStart (r : ℕ) : ℕ := r * (G.M + 2 * G.m + 1)

lemma chunkRelStart_def (r : ℕ) : G.chunkRelStart r = r * (G.M + 2 * G.m + 1) := by rfl

/-- Relative time within a block of the `r`-th `y`-marker (`r < G.chunks i - 1`). -/
def markerRelPos (r : ℕ) : ℕ := r * (G.M + 2 * G.m + 1) + G.M + G.m

lemma markerRelPos_def (r : ℕ) :
    G.markerRelPos r = r * (G.M + 2 * G.m + 1) + G.M + G.m := by rfl

/-- Finite level-`k` coding words `(i : Fin k) → Fin (G.N i) → G.S i`. -/
abbrev Prefix (k : ℕ) : Type _ := (i : Fin k) → Fin (G.N i) → G.S i

lemma prefix_def (k : ℕ) : G.Prefix k = ((i : Fin k) → Fin (G.N i) → G.S i) := by rfl

/-- Restrict a level-`m` word prefix to a shorter level `k ≤ m`. -/
def restrictPrefix {k m : ℕ} (h : k ≤ m) (w : G.Prefix m) : G.Prefix k :=
  fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 h⟩

@[simp, grind =]
lemma restrictPrefix_apply {k m : ℕ} (h : k ≤ m) (w : G.Prefix m) (i : Fin k) :
    G.restrictPrefix h w i = w ⟨i.1, lt_of_lt_of_le i.2 h⟩ := by rfl

end MoranSchedule

variable {X : Type*} [PseudoMetricSpace X]

/-- Single level-`i` block shadowing set `B(u, n_i, ε; y)`. -/
def blockShadowSet (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) (i : ℕ) (u : X) :
    Set X :=
  {x : X |
    (∀ r < G.chunks i, ∀ s < G.chunkLen i r,
      dist (f^[G.chunkRelStart r + s] x) (f^[r * G.M + s] u) < ε) ∧
    (∀ r < G.chunks i - 1, dist (f^[G.markerRelPos r] x) y < ε)}

lemma blockShadowSet_def (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) (i : ℕ) (u : X) :
    blockShadowSet G f ε y i u =
      {x : X |
        (∀ r < G.chunks i, ∀ s < G.chunkLen i r,
          dist (f^[G.chunkRelStart r + s] x) (f^[r * G.M + s] u) < ε) ∧
        (∀ r < G.chunks i - 1, dist (f^[G.markerRelPos r] x) y < ε)} := by rfl

@[simp, grind =]
lemma mem_blockShadowSet_iff {G : MoranSchedule X} {f : X → X} {ε : ℝ} {y : X} {i : ℕ}
    {u x : X} :
    x ∈ blockShadowSet G f ε y i u ↔
      (∀ r < G.chunks i, ∀ s < G.chunkLen i r,
        dist (f^[G.chunkRelStart r + s] x) (f^[r * G.M + s] u) < ε) ∧
      (∀ r < G.chunks i - 1, dist (f^[G.markerRelPos r] x) y < ε) := by rfl

/-- Cylinder shadowing set `B(w; y)` of points shadowing all level `0..k-1` blocks of `w`. -/
def cylinderShadowSet (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) {k : ℕ}
    (w : G.Prefix k) : Set X :=
  ⋂ (i : Fin k) (j : Fin (G.N i)),
    (f^[G.blockStart i j]) ⁻¹' blockShadowSet G f ε y i (w i j).1

lemma cylinderShadowSet_def (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) {k : ℕ}
    (w : G.Prefix k) :
    cylinderShadowSet G f ε y w =
      ⋂ (i : Fin k) (j : Fin (G.N i)),
        (f^[G.blockStart i j]) ⁻¹' blockShadowSet G f ε y i (w i j).1 := by rfl

@[simp, grind =]
lemma mem_cylinderShadowSet_iff {G : MoranSchedule X} {f : X → X} {ε : ℝ} {y : X} {k : ℕ}
    {w : G.Prefix k} {x : X} :
    x ∈ cylinderShadowSet G f ε y w ↔
      ∀ (i : Fin k) (j : Fin (G.N i)),
        f^[G.blockStart i j] x ∈ blockShadowSet G f ε y i (w i j).1 := by
  simp only [cylinderShadowSet, mem_iInter, mem_preimage]

/-- Closed level-`k` approximation `ℱ_k = ⋃ w : G.Prefix k, closure (cylinderShadowSet ... w)`. -/
def moranLevel (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) (k : ℕ) : Set X :=
  ⋃ w : G.Prefix k, closure (cylinderShadowSet G f ε y w)

lemma moranLevel_def (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) (k : ℕ) :
    moranLevel G f ε y k = ⋃ w : G.Prefix k, closure (cylinderShadowSet G f ε y w) := by rfl

@[simp, grind =]
lemma mem_moranLevel_iff {G : MoranSchedule X} {f : X → X} {ε : ℝ} {y : X} {k : ℕ} {x : X} :
    x ∈ moranLevel G f ε y k ↔
      ∃ w : G.Prefix k, x ∈ closure (cylinderShadowSet G f ε y w) := by
  simp only [moranLevel, mem_iUnion]

/-- The Moran-like fractal `ℱ = ⋂ k : ℕ, moranLevel G f ε y k`. -/
def moranFractal (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) : Set X :=
  ⋂ k : ℕ, moranLevel G f ε y k

lemma moranFractal_def (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) :
    moranFractal G f ε y = ⋂ k : ℕ, moranLevel G f ε y k := by rfl

@[simp, grind =]
lemma mem_moranFractal_iff {G : MoranSchedule X} {f : X → X} {ε : ℝ} {y : X} {x : X} :
    x ∈ moranFractal G f ε y ↔ ∀ k : ℕ, x ∈ moranLevel G f ε y k := by
  simp only [moranFractal, mem_iInter]

end MoranDefs
end Papers.arxiv_2306_05005
