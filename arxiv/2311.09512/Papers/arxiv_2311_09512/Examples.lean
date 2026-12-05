module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, "Covers
   of fractal interpolation surfaces with finite families of octahedrons", arXiv:2311.09512v1,
   https://arxiv.org/abs/2311.09512. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09512.SurfaceCover

/-!
# Section 5 Examples 1 & 2 and Compiled-Source Discrepancy Counterexamples

This module formalizes Section 5 (*Some graphical representations*, Examples 1 and 2) and the
compiled-source discrepancy counterexamples (documented in `Papers/arxiv_2311_09512/README.md`
under `## Formalization Notes`) for Bogdan Anghelina and Radu Miculescu, *"Covers of fractal
interpolation surfaces with finite families of octahedrons"* (`arXiv:2311.09512v1`):

1. **Section 5, Example 1 (`Surfaces.tex:456-516`)**:
   - `Papers.arxiv_2311_09512.example1X`, `Papers.arxiv_2311_09512.example1Y`,
     `Papers.arxiv_2311_09512.example1Z`, `Papers.arxiv_2311_09512.example1G`, and
     `Papers.arxiv_2311_09512.example1Data`: the concrete $2 \times 2$ interpolation grid dataset
     on $[0, 200] \times [0, 200]$ with collinear boundary edges $(\ast)$.
   - `Papers.arxiv_2311_09512.example1Data_continuousOn_interpSurface`,
     `Papers.arxiv_2311_09512.example1Data_interpSurface_node`,
     `Papers.arxiv_2311_09512.example1Data_image_slabAttractor_eq_surfaceGraph`,
     `Papers.arxiv_2311_09512.exists_example1_octahedronCover`, and
     `Papers.arxiv_2311_09512.exists_example1_iteratedOctahedronCover`: Dalla Proposition 2.2,
     Theorem 4.1, and the level-$p$ covers $\mathcal{C}_p$ (in particular $p \in \{1, 3, 5, 7, 9\}$)
     for Example 1.
2. **Section 5, Example 2 (`Surfaces.tex:518-580`)**:
   - `Papers.arxiv_2311_09512.example2X`, `Papers.arxiv_2311_09512.example2Y`,
     `Papers.arxiv_2311_09512.example2Z`, `Papers.arxiv_2311_09512.example2G`, and
     `Papers.arxiv_2311_09512.example2Data`: the concrete $3 \times 3$ interpolation grid dataset
     on $[0, 300] \times [0, 300]$ with collinear boundary edges $(\ast)$.
   - `Papers.arxiv_2311_09512.example2Data_continuousOn_interpSurface`,
     `Papers.arxiv_2311_09512.example2Data_interpSurface_node`,
     `Papers.arxiv_2311_09512.example2Data_image_slabAttractor_eq_surfaceGraph`,
     `Papers.arxiv_2311_09512.exists_example2_octahedronCover`, and
     `Papers.arxiv_2311_09512.exists_example2_iteratedOctahedronCover`: Dalla Proposition 2.2,
     Theorem 4.1, and the level-$p$ covers $\mathcal{C}_p$ (in particular $p \in \{1, 2, 3, 4, 5\}$)
     for Example 2.
3. **Compiled-Source Discrepancy Counterexamples and Non-Vacuity Witnesses**:
   - `Papers.arxiv_2311_09512.GridInterpolationData.literalCartesianOctahedronCover`,
     `Papers.arxiv_2311_09512.counterexampleGridData`, and
     `Papers.arxiv_2311_09512.not_surfaceGraph_subset_literalCartesianOctahedronCover`:
     counterexample showing that if the stacked subscript
     $k \in \{1, \dots, n\} \setminus \{k'\},\; l \in \{1, \dots, m\} \setminus \{l'\}$ in
     `Surfaces.tex:437, 441` is read literally as the Cartesian product
     $(\{1, \dots, n\} \setminus \{k'\}) \times (\{1, \dots, m\} \setminus \{l'\})$ (omitting the
     same-row and same-column pairs $(k', l)$ and $(k, l')$) rather than the pair complement
     $(\{1, \dots, n\} \times \{1, \dots, m\}) \setminus \{(k', l')\}$ of Theorem 3.1 and Appendix
     Algorithm 4 (`Surfaces.tex:850`), the resulting octahedron union fails to cover $G_f$.
   - `Papers.arxiv_2311_09512.GridInterpolationData.swappedBk` and
     `Papers.arxiv_2311_09512.example1Data_ak_mul_a_add_swappedBk_ne`: counterexample showing that
     the swapped-index formula `(x(i)*x(n) - x(i-1)*x(0))/(x(n)-x(0))` in Appendix Algorithm 1
     (`Surfaces.tex:614`) fails the unnumbered Section 4 endpoint interpolation equation
     $a_k x_0 + b_k = x_{k-1}$ (`Surfaces.tex:243`) on Example 1, whereas the unnumbered Section 4
     display equation at `Surfaces.tex:268` (`GridInterpolationData.bk`) satisfies it.
   - `Papers.arxiv_2311_09512.nonvacuity_isRadiusSystemSolution` and
     `Papers.arxiv_2311_09512.nonvacuity_gridInterpolationData`: unconditional non-degenerate
     witnesses for the Section 3 radius system and Section 4 grid interpolation framework.
-/

public section

namespace Papers.arxiv_2311_09512

open Set Filter Metric TopologicalSpace Dynamics
open scoped NNReal Topology

/-! ## Section 5, Example 1 (`Surfaces.tex:456-516`) -/

section Example1

/-- Grid $x$-nodes $x_0 = 0,\; x_1 = 100,\; x_2 = 200$ of Example 1 (`Surfaces.tex:460`). -/
def example1X : Fin 3 → ℝ
  | 0 => 0
  | 1 => 100
  | 2 => 200

/-- Grid $y$-nodes $y_0 = 0,\; y_1 = 100,\; y_2 = 200$ of Example 1 (`Surfaces.tex:461`). -/
def example1Y : Fin 3 → ℝ
  | 0 => 0
  | 1 => 100
  | 2 => 200

/-- Prescribed vertical values $z_{k, l}$ of Example 1 (`Surfaces.tex:463-470`):
- Row $l = 0$: $z_{0, 0} = 0,\; z_{1, 0} = -10,\; z_{2, 0} = -20$,
- Row $l = 1$: $z_{0, 1} = 10,\; z_{1, 1} = -30,\; z_{2, 1} = -10$,
- Row $l = 2$: $z_{0, 2} = 20,\; z_{1, 2} = 10,\; z_{2, 2} = 0$. -/
def example1Z : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 1, 0 => -10
  | 2, 0 => -20
  | 0, 1 => 10
  | 1, 1 => -30
  | 2, 1 => -10
  | 0, 2 => 20
  | 1, 2 => 10
  | 2, 2 => 0

/-- Vertical scaling factors $g_{k, l}$ of Example 1 (`Surfaces.tex:473-479`):
$g_{1, 1} = 0.7,\; g_{2, 1} = 0.5,\; g_{1, 2} = 0.6,\; g_{2, 2} = 0.6$. -/
noncomputable def example1G : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 7 / 10
  | 1, 0 => 5 / 10
  | 0, 1 => 6 / 10
  | 1, 1 => 6 / 10

lemma strictMono_example1X : StrictMono example1X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, example1X]; norm_num

lemma strictMono_example1Y : StrictMono example1Y := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, example1Y]; norm_num

lemma example1G_pos (k l : Fin 2) : 0 < example1G k l := by
  fin_cases k <;> fin_cases l <;> (dsimp [example1G]; norm_num)

lemma example1G_lt_one (k l : Fin 2) : example1G k l < 1 := by
  fin_cases k <;> fin_cases l <;> (dsimp [example1G]; norm_num)

/-- The concrete $2 \times 2$ grid interpolation dataset $\mathcal{D}$ of Section 5, Example 1
(`Surfaces.tex:456-480`). -/
noncomputable def example1Data : GridInterpolationData 2 2 where
  hn := le_rfl
  hm := le_rfl
  x := example1X
  y := example1Y
  z := example1Z
  g := example1G
  strictMono_x := strictMono_example1X
  strictMono_y := strictMono_example1Y
  g_pos := example1G_pos
  g_lt_one := example1G_lt_one
  collinear_left := by
    refine collinear_vertical_edge (example1X 0) example1Y (example1Z 0) ?_ ?_
    · change example1Y 2 - example1Y 0 ≠ 0
      dsimp [example1Y]; norm_num
    · intro l
      fin_cases l <;> simp [example1Y, example1Z]; norm_num
  collinear_right := by
    refine collinear_vertical_edge (example1X (Fin.last 2)) example1Y
      (example1Z (Fin.last 2)) ?_ ?_
    · change example1Y 2 - example1Y 0 ≠ 0
      dsimp [example1Y]; norm_num
    · intro l
      fin_cases l <;> simp [example1Y, example1Z]; norm_num
  collinear_bottom := by
    refine collinear_horizontal_edge example1X (fun k ↦ example1Z k 0) (example1Y 0) ?_ ?_
    · change example1X 2 - example1X 0 ≠ 0
      dsimp [example1X]; norm_num
    · intro k
      fin_cases k <;> simp [example1X, example1Z]; norm_num
  collinear_top := by
    refine collinear_horizontal_edge example1X (fun k ↦ example1Z k (Fin.last 2))
      (example1Y (Fin.last 2)) ?_ ?_
    · change example1X 2 - example1X 0 ≠ 0
      dsimp [example1X]; norm_num
    · intro k
      fin_cases k <;> simp [example1X, example1Z]; norm_num

@[simp]
lemma example1Data_a : example1Data.a = 0 := by
  rw [example1Data.a_def]; rfl

@[simp]
lemma example1Data_b : example1Data.b = 200 := by
  rw [example1Data.b_def]; rfl

@[simp]
lemma example1Data_c : example1Data.c = 0 := by
  rw [example1Data.c_def]; rfl

@[simp]
lemma example1Data_d : example1Data.d = 200 := by
  rw [example1Data.d_def]; rfl

@[simp]
lemma example1Data_delta : example1Data.delta = 200 := by
  rw [example1Data.delta_def, example1Data_a, example1Data_b, example1Data_c, example1Data_d]
  norm_num

lemma example1Data_ak (k : Fin 2) : example1Data.ak k = 1 / 2 := by
  rw [example1Data.ak_def, example1Data_a, example1Data_b]
  fin_cases k <;> (dsimp [example1Data, example1X]; norm_num)

lemma example1Data_cl (l : Fin 2) : example1Data.cl l = 1 / 2 := by
  rw [example1Data.cl_def, example1Data_c, example1Data_d]
  fin_cases l <;> (dsimp [example1Data, example1Y]; norm_num)

/-- **Dalla Proposition 2.2 on Example 1 (`Surfaces.tex:481`)**: Continuity of the fractal
interpolation surface $f$ of Example 1 on $[0, 200] \times [0, 200]$. -/
theorem example1Data_continuousOn_interpSurface :
    ContinuousOn example1Data.interpSurface example1Data.domainRect :=
  example1Data.continuousOn_interpSurface

/-- **Dalla Proposition 2.2 on Example 1 (`Surfaces.tex:459-470`)**: The fractal interpolation
surface of Example 1 interpolates all nine data points $(x_k, y_l, z_{k, l})$. -/
theorem example1Data_interpSurface_node (K L : Fin 3) :
    example1Data.interpSurface (example1X K, example1Y L) = example1Z K L :=
  example1Data.interpSurface_node K L

/-- **Dalla Proposition 2.2 on Example 1 (`Surfaces.tex:481`)**: The graph $G_f$ of the Example 1
interpolation surface equals the projection of the IFS attractor $\mathcal{A}_{\mathscr{S}}$. -/
theorem example1Data_image_slabAttractor_eq_surfaceGraph :
    (fun u : example1Data.RhoSlab ↦ u.1.toTriple) ''
        (example1Data.slabAttractor : Set example1Data.RhoSlab) =
      example1Data.surfaceGraph :=
  example1Data.image_slabAttractor_eq_surfaceGraph

/-- **Theorem 4.1 instantiated on Example 1 (`Surfaces.tex:492-500`)**: There exist
maximizing and second-maximizing branch indices `idx'`, `idx''` such that the finite octahedron
family $\mathcal{C}_1 = \mathcal{C}_{\mathscr{S}}$ covers the Example 1 surface graph $G_f$. -/
theorem exists_example1_octahedronCover :
    ∃ idx' idx'' : Fin 2 × Fin 2, idx'' ≠ idx' ∧
      example1Data.surfaceGraph ⊆ example1Data.octahedronCover idx' idx'' := by
  have : Nontrivial (Fin 2 × Fin 2) := example1Data.nontrivial_prod
  obtain ⟨idx', idx'', hne, h1, h2⟩ := exists_two_max_indices example1Data.indexedContractionConst
  simp only [GridInterpolationData.indexedContractionConst_apply] at h1 h2
  exact ⟨idx', idx'', hne, example1Data.surfaceGraph_subset_octahedronCover hne h1 h2⟩

/-- **Section 5, Example 1 level-$p$ covers $\mathcal{C}_p$ (`Surfaces.tex:492-516`, Figures
(I)–(V) for $p \in \{1, 3, 5, 7, 9\}$)**: For every $p \ge 1$, there exist maximizing and
second-maximizing words $\omega', \omega'' : \mathrm{Fin}\,p \to \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2$ such that the finite family $\mathcal{C}_p$ of $4^p$ octahedrons covers the Example
1 surface graph $G_f$. -/
theorem exists_example1_iteratedOctahedronCover {p : ℕ} (hp : 1 ≤ p) :
    ∃ ω' ω'' : Fin p → Fin 2 × Fin 2, ω'' ≠ ω' ∧
      example1Data.surfaceGraph ⊆ example1Data.iteratedOctahedronCover hp ω' ω'' := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (Fin 2 × Fin 2) := example1Data.nontrivial_prod
  obtain ⟨ω', ω'', hne, h1, h2⟩ :=
    exists_two_max_indices (example1Data.iteratedContractionConst (p := p))
  exact ⟨ω', ω'', hne, example1Data.surfaceGraph_subset_iteratedOctahedronCover hp hne h1 h2⟩

end Example1

/-! ## Section 5, Example 2 (`Surfaces.tex:518-580`) -/

section Example2

/-- Grid $x$-nodes $x_0 = 0,\; x_1 = 100,\; x_2 = 200,\; x_3 = 300$ of Example 2
(`Surfaces.tex:522`). -/
def example2X : Fin 4 → ℝ
  | 0 => 0
  | 1 => 100
  | 2 => 200
  | 3 => 300

/-- Grid $y$-nodes $y_0 = 0,\; y_1 = 100,\; y_2 = 200,\; y_3 = 300$ of Example 2
(`Surfaces.tex:523`). -/
def example2Y : Fin 4 → ℝ
  | 0 => 0
  | 1 => 100
  | 2 => 200
  | 3 => 300

/-- Prescribed vertical values $z_{k, l}$ of Example 2 (`Surfaces.tex:525-533`):
- Row $l = 0$: $0, 15, 30, 45$,
- Row $l = 1$: $-10, 20, -30, 35$,
- Row $l = 2$: $-20, 30, 10, 25$,
- Row $l = 3$: $-30, -15, 0, 15$. -/
def example2Z : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 1, 0 => 15
  | 2, 0 => 30
  | 3, 0 => 45
  | 0, 1 => -10
  | 1, 1 => 20
  | 2, 1 => -30
  | 3, 1 => 35
  | 0, 2 => -20
  | 1, 2 => 30
  | 2, 2 => 10
  | 3, 2 => 25
  | 0, 3 => -30
  | 1, 3 => -15
  | 2, 3 => 0
  | 3, 3 => 15

/-- Vertical scaling factors $g_{k, l}$ of Example 2 (`Surfaces.tex:536-543`):
- Row $l = 1$: $0.3, 0.2, 0.5$,
- Row $l = 2$: $0.4, 0.7, 0.6$,
- Row $l = 3$: $0.3, 0.6, 0.4$. -/
noncomputable def example2G : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 3 / 10
  | 1, 0 => 2 / 10
  | 2, 0 => 5 / 10
  | 0, 1 => 4 / 10
  | 1, 1 => 7 / 10
  | 2, 1 => 6 / 10
  | 0, 2 => 3 / 10
  | 1, 2 => 6 / 10
  | 2, 2 => 4 / 10

lemma strictMono_example2X : StrictMono example2X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, example2X] <;> norm_num

lemma strictMono_example2Y : StrictMono example2Y := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, example2Y] <;> norm_num

lemma example2G_pos (k l : Fin 3) : 0 < example2G k l := by
  fin_cases k <;> fin_cases l <;> (dsimp [example2G]; norm_num)

lemma example2G_lt_one (k l : Fin 3) : example2G k l < 1 := by
  fin_cases k <;> fin_cases l <;> (dsimp [example2G]; norm_num)

/-- The concrete $3 \times 3$ grid interpolation dataset $\mathcal{D}$ of Section 5, Example 2
(`Surfaces.tex:518-544`). -/
noncomputable def example2Data : GridInterpolationData 3 3 where
  hn := by omega
  hm := by omega
  x := example2X
  y := example2Y
  z := example2Z
  g := example2G
  strictMono_x := strictMono_example2X
  strictMono_y := strictMono_example2Y
  g_pos := example2G_pos
  g_lt_one := example2G_lt_one
  collinear_left := by
    refine collinear_vertical_edge (example2X 0) example2Y (example2Z 0) ?_ ?_
    · change example2Y 3 - example2Y 0 ≠ 0
      dsimp [example2Y]; norm_num
    · intro l
      fin_cases l <;> simp [example2Y, example2Z] <;> norm_num
  collinear_right := by
    refine collinear_vertical_edge (example2X (Fin.last 3)) example2Y
      (example2Z (Fin.last 3)) ?_ ?_
    · change example2Y 3 - example2Y 0 ≠ 0
      dsimp [example2Y]; norm_num
    · intro l
      fin_cases l <;> simp [example2Y, example2Z] <;> norm_num
  collinear_bottom := by
    refine collinear_horizontal_edge example2X (fun k ↦ example2Z k 0) (example2Y 0) ?_ ?_
    · change example2X 3 - example2X 0 ≠ 0
      dsimp [example2X]; norm_num
    · intro k
      fin_cases k <;> simp [example2X, example2Z] <;> norm_num
  collinear_top := by
    refine collinear_horizontal_edge example2X (fun k ↦ example2Z k (Fin.last 3))
      (example2Y (Fin.last 3)) ?_ ?_
    · change example2X 3 - example2X 0 ≠ 0
      dsimp [example2X]; norm_num
    · intro k
      fin_cases k <;> simp [example2X, example2Z] <;> norm_num

@[simp]
lemma example2Data_a : example2Data.a = 0 := by
  rw [example2Data.a_def]; rfl

@[simp]
lemma example2Data_b : example2Data.b = 300 := by
  rw [example2Data.b_def]; rfl

@[simp]
lemma example2Data_c : example2Data.c = 0 := by
  rw [example2Data.c_def]; rfl

@[simp]
lemma example2Data_d : example2Data.d = 300 := by
  rw [example2Data.d_def]; rfl

@[simp]
lemma example2Data_delta : example2Data.delta = 300 := by
  rw [example2Data.delta_def, example2Data_a, example2Data_b, example2Data_c, example2Data_d]
  norm_num

lemma example2Data_ak (k : Fin 3) : example2Data.ak k = 1 / 3 := by
  rw [example2Data.ak_def, example2Data_a, example2Data_b]
  fin_cases k <;> (dsimp [example2Data, example2X]; norm_num)

lemma example2Data_cl (l : Fin 3) : example2Data.cl l = 1 / 3 := by
  rw [example2Data.cl_def, example2Data_c, example2Data_d]
  fin_cases l <;> (dsimp [example2Data, example2Y]; norm_num)

/-- **Dalla Proposition 2.2 on Example 2 (`Surfaces.tex:545`)**: Continuity of the fractal
interpolation surface $f$ of Example 2 on $[0, 300] \times [0, 300]$. -/
theorem example2Data_continuousOn_interpSurface :
    ContinuousOn example2Data.interpSurface example2Data.domainRect :=
  example2Data.continuousOn_interpSurface

/-- **Dalla Proposition 2.2 on Example 2 (`Surfaces.tex:521-533`)**: The fractal interpolation
surface of Example 2 interpolates all sixteen data points $(x_k, y_l, z_{k, l})$. -/
theorem example2Data_interpSurface_node (K L : Fin 4) :
    example2Data.interpSurface (example2X K, example2Y L) = example2Z K L :=
  example2Data.interpSurface_node K L

/-- **Dalla Proposition 2.2 on Example 2 (`Surfaces.tex:545`)**: The graph $G_f$ of the Example 2
interpolation surface equals the projection of the IFS attractor $\mathcal{A}_{\mathscr{S}}$. -/
theorem example2Data_image_slabAttractor_eq_surfaceGraph :
    (fun u : example2Data.RhoSlab ↦ u.1.toTriple) ''
        (example2Data.slabAttractor : Set example2Data.RhoSlab) =
      example2Data.surfaceGraph :=
  example2Data.image_slabAttractor_eq_surfaceGraph

/-- **Theorem 4.1 instantiated on Example 2 (`Surfaces.tex:556-564`)**: There exist
maximizing and second-maximizing branch indices `idx'`, `idx''` such that the finite octahedron
family $\mathcal{C}_1 = \mathcal{C}_{\mathscr{S}}$ covers the Example 2 surface graph $G_f$. -/
theorem exists_example2_octahedronCover :
    ∃ idx' idx'' : Fin 3 × Fin 3, idx'' ≠ idx' ∧
      example2Data.surfaceGraph ⊆ example2Data.octahedronCover idx' idx'' := by
  have : Nontrivial (Fin 3 × Fin 3) := example2Data.nontrivial_prod
  obtain ⟨idx', idx'', hne, h1, h2⟩ := exists_two_max_indices example2Data.indexedContractionConst
  simp only [GridInterpolationData.indexedContractionConst_apply] at h1 h2
  exact ⟨idx', idx'', hne, example2Data.surfaceGraph_subset_octahedronCover hne h1 h2⟩

/-- **Section 5, Example 2 level-$p$ covers $\mathcal{C}_p$ (`Surfaces.tex:556-580`, Figures
(I)–(V) for $p \in \{1, 2, 3, 4, 5\}$)**: For every $p \ge 1$, there exist maximizing and
second-maximizing words $\omega', \omega'' : \mathrm{Fin}\,p \to \mathrm{Fin}\,3 \times
\mathrm{Fin}\,3$ such that the finite family $\mathcal{C}_p$ of $9^p$ octahedrons covers the Example
2 surface graph $G_f$. -/
theorem exists_example2_iteratedOctahedronCover {p : ℕ} (hp : 1 ≤ p) :
    ∃ ω' ω'' : Fin p → Fin 3 × Fin 3, ω'' ≠ ω' ∧
      example2Data.surfaceGraph ⊆ example2Data.iteratedOctahedronCover hp ω' ω'' := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (Fin 3 × Fin 3) := example2Data.nontrivial_prod
  obtain ⟨ω', ω'', hne, h1, h2⟩ :=
    exists_two_max_indices (example2Data.iteratedContractionConst (p := p))
  exact ⟨ω', ω'', hne, example2Data.surfaceGraph_subset_iteratedOctahedronCover hp hne h1 h2⟩

end Example2

/-! ## Compiled-Source Discrepancy Counterexamples -/

section SourceDiscrepancyCounterexamples

namespace GridInterpolationData

variable {n m : ℕ} (D : GridInterpolationData n m)

/-- The literal Cartesian-product reading of the stacked-subscript octahedron family in Theorem 4.1
(`Surfaces.tex:437, 441`), where the first union ranges only over pairs $(k, l)$ satisfying both
$k \ne k'$ and $l \ne l'$ (thereby omitting all $(n - 1) + (m - 1)$ octahedrons in row $k'$ and
column $l'$ other than $(k', l')$, in contrast to the pair complement $(k, l) \ne (k', l')$ of
Theorem 3.1 and Appendix Algorithm 4 `Surfaces.tex:850` formalized in
`GridInterpolationData.octahedronCover`). -/
noncomputable def literalCartesianOctahedronCover
    (idx' idx'' : Fin n × Fin m) : Set (ℝ × ℝ × ℝ) :=
  (⋃ (idx : Fin n × Fin m) (_ : idx.1 ≠ idx'.1 ∧ idx.2 ≠ idx'.2),
    octahedron D.theta (D.fixedPoint idx.1 idx.2)
      (D.maxFixedPointRhoDist * D.contractionConst idx.1 idx.2 *
        (1 + D.contractionConst idx'.1 idx'.2) /
        (1 - D.contractionConst idx'.1 idx'.2 * D.contractionConst idx''.1 idx''.2))) ∪
    octahedron D.theta (D.fixedPoint idx'.1 idx'.2)
      (D.maxFixedPointRhoDist * D.contractionConst idx'.1 idx'.2 *
        (1 + D.contractionConst idx''.1 idx''.2) /
        (1 - D.contractionConst idx'.1 idx'.2 * D.contractionConst idx''.1 idx''.2))

/-- The swapped-numerator formula `(x(i)*x(n) - x(i-1)*x(0))/(x(n)-x(0))` printed in line 614 of
Appendix Algorithm 1 (`coeff`, `Surfaces.tex:614`), which exchanges $x_k$ (`D.x k.succ`) and
$x_{k-1}$ (`D.x k.castSucc`) relative to the unnumbered Section 4 display equation at
`Surfaces.tex:268` (`GridInterpolationData.bk`). -/
noncomputable def swappedBk (k : Fin n) : ℝ :=
  (D.x k.succ * D.b - D.x k.castSucc * D.a) / (D.b - D.a)

end GridInterpolationData

/-- **Discrepancy Counterexample 2 (`Surfaces.tex:614`, Appendix Algorithm 1 `coeff`)**: On the
Section 5 Example 1 dataset `example1Data` at the first subinterval $k = 0$ ($[x_0, x_1] =
[0, 100]$), the swapped-index formula `swappedBk` of Algorithm 1 line 614 gives
$a_1 x_0 + b_1^{\text{swapped}} = 100 \ne 0 = x_0$, violating the unnumbered Section 4 left
endpoint interpolation equation (`Surfaces.tex:243`), whereas `Surfaces.tex:268` (`example1Data.bk`)
satisfies `example1Data.ak_mul_a_add_bk`. -/
theorem example1Data_ak_mul_a_add_swappedBk_ne :
    example1Data.ak 0 * example1Data.a + example1Data.swappedBk 0 ≠ example1Data.x 0 := by
  dsimp [GridInterpolationData.swappedBk]
  rw [example1Data_ak, example1Data_a, example1Data_b]
  dsimp [example1Data, example1X]
  norm_num

/-- Grid nodes $x = [0, 3, 6, 9, 12, 20]$ on $[0, 20]$ ($n = 5$) for the Theorem 4.1 stacked-index
counterexample. -/
def counterexampleGridX : Fin 6 → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | 3 => 9
  | 4 => 12
  | 5 => 20

lemma strictMono_counterexampleGridX : StrictMono counterexampleGridX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, counterexampleGridX] <;> norm_num

/-- Genuine $5 \times 5$ `GridInterpolationData 5 5` dataset on $[0, 20] \times [0, 20]$ with nodes
$x = y = [0, 3, 6, 9, 12, 20]$, flat vertical data $z_{k, l} = 0$, and vertical scaling factors
$g_{k, l} = 3 / 20 \in (0, 1)$, satisfying all standing assumptions of Section 4. -/
noncomputable def counterexampleGridData : GridInterpolationData 5 5 where
  hn := by omega
  hm := by omega
  x := counterexampleGridX
  y := counterexampleGridX
  z := fun _ _ ↦ 0
  g := fun _ _ ↦ 3 / 20
  strictMono_x := strictMono_counterexampleGridX
  strictMono_y := strictMono_counterexampleGridX
  g_pos := fun _ _ ↦ by norm_num
  g_lt_one := fun _ _ ↦ by norm_num
  collinear_left := by
    refine collinear_vertical_edge (counterexampleGridX 0) counterexampleGridX (fun _ ↦ 0) ?_ ?_
    · change counterexampleGridX 5 - counterexampleGridX 0 ≠ 0
      dsimp [counterexampleGridX]; norm_num
    · intro _; ring
  collinear_right := by
    refine collinear_vertical_edge (counterexampleGridX (Fin.last 5)) counterexampleGridX
      (fun _ ↦ 0) ?_ ?_
    · change counterexampleGridX 5 - counterexampleGridX 0 ≠ 0
      dsimp [counterexampleGridX]; norm_num
    · intro _; ring
  collinear_bottom := by
    refine collinear_horizontal_edge counterexampleGridX (fun _ ↦ 0) (counterexampleGridX 0) ?_ ?_
    · change counterexampleGridX 5 - counterexampleGridX 0 ≠ 0
      dsimp [counterexampleGridX]; norm_num
    · intro _; ring
  collinear_top := by
    refine collinear_horizontal_edge counterexampleGridX (fun _ ↦ 0)
      (counterexampleGridX (Fin.last 5)) ?_ ?_
    · change counterexampleGridX 5 - counterexampleGridX 0 ≠ 0
      dsimp [counterexampleGridX]; norm_num
    · intro _; ring

private lemma counterexampleGridData_a : counterexampleGridData.a = 0 := by
  rw [counterexampleGridData.a_def]; rfl

private lemma counterexampleGridData_b : counterexampleGridData.b = 20 := by
  rw [counterexampleGridData.b_def]; rfl

private lemma counterexampleGridData_c : counterexampleGridData.c = 0 := by
  rw [counterexampleGridData.c_def]; rfl

private lemma counterexampleGridData_d : counterexampleGridData.d = 20 := by
  rw [counterexampleGridData.d_def]; rfl

private lemma counterexampleGridData_pkl (k l : Fin 5) :
    counterexampleGridData.pkl k l = 0 := by
  rw [counterexampleGridData.pkl_def]; dsimp [counterexampleGridData]; ring

private lemma counterexampleGridData_qkl (k l : Fin 5) :
    counterexampleGridData.qkl k l = 0 := by
  rw [counterexampleGridData.qkl_def]; dsimp [counterexampleGridData]; ring

private lemma counterexampleGridData_rkl (k l : Fin 5) :
    counterexampleGridData.rkl k l = 0 := by
  rw [counterexampleGridData.rkl_def]; dsimp [counterexampleGridData]; ring

private lemma counterexampleGridData_tkl (k l : Fin 5) :
    counterexampleGridData.tkl k l = 0 := by
  rw [counterexampleGridData.tkl_def]; dsimp [counterexampleGridData]; ring

private lemma counterexampleGridData_alphakl (k l : Fin 5) :
    counterexampleGridData.alphakl k l = 0 := by
  rw [counterexampleGridData.alphakl_def, counterexampleGridData_pkl, counterexampleGridData_qkl,
    counterexampleGridData_rkl, counterexampleGridData_tkl]
  ring

private lemma counterexampleGridData_ekl (k l : Fin 5) :
    counterexampleGridData.ekl k l = 0 := by
  rw [counterexampleGridData.ekl_def, counterexampleGridData_pkl, counterexampleGridData_qkl,
    counterexampleGridData_rkl, counterexampleGridData_tkl]
  ring

private lemma counterexampleGridData_fkl (k l : Fin 5) :
    counterexampleGridData.fkl k l = 0 := by
  rw [counterexampleGridData.fkl_def, counterexampleGridData_pkl, counterexampleGridData_qkl,
    counterexampleGridData_rkl, counterexampleGridData_tkl]
  ring

private lemma counterexampleGridData_betakl (k l : Fin 5) :
    counterexampleGridData.betakl k l = 0 := by
  rw [counterexampleGridData.betakl_def, counterexampleGridData_pkl, counterexampleGridData_qkl,
    counterexampleGridData_rkl, counterexampleGridData_tkl]
  ring

private lemma counterexampleGridData_theta : counterexampleGridData.theta = 1 := by
  have h1 : counterexampleGridData.theta1 = 1 :=
    counterexampleGridData.theta1_eq_one_of_zero fun k l ↦
      ⟨counterexampleGridData_ekl k l, counterexampleGridData_alphakl k l⟩
  have h2 : counterexampleGridData.theta2 = 1 :=
    counterexampleGridData.theta2_eq_one_of_zero fun k l ↦
      ⟨counterexampleGridData_fkl k l, counterexampleGridData_alphakl k l⟩
  rw [counterexampleGridData.theta_def, h1, h2, min_self]

private lemma counterexampleGridData_ak_of_ne_four {k : Fin 5} (hk : k ≠ 4) :
    counterexampleGridData.ak k = 3 / 20 := by
  rw [counterexampleGridData.ak_def, counterexampleGridData_a, counterexampleGridData_b]
  fin_cases k <;> first
    | contradiction
    | (dsimp [counterexampleGridData, counterexampleGridX]; norm_num)

private lemma counterexampleGridData_ak_four :
    counterexampleGridData.ak 4 = 2 / 5 := by
  rw [counterexampleGridData.ak_def, counterexampleGridData_a, counterexampleGridData_b]
  dsimp [counterexampleGridData, counterexampleGridX]; norm_num

private lemma counterexampleGridData_cl_of_ne_four {l : Fin 5} (hl : l ≠ 4) :
    counterexampleGridData.cl l = 3 / 20 := by
  rw [counterexampleGridData.cl_def, counterexampleGridData_c, counterexampleGridData_d]
  fin_cases l <;> first
    | contradiction
    | (dsimp [counterexampleGridData, counterexampleGridX]; norm_num)

private lemma counterexampleGridData_cl_four :
    counterexampleGridData.cl 4 = 2 / 5 := by
  rw [counterexampleGridData.cl_def, counterexampleGridData_c, counterexampleGridData_d]
  dsimp [counterexampleGridData, counterexampleGridX]; norm_num

private lemma counterexampleGridData_contractionConst_of_ne_four {k l : Fin 5}
    (hk : k ≠ 4) (hl : l ≠ 4) :
    counterexampleGridData.contractionConst k l = 3 / 20 := by
  rw [counterexampleGridData.contractionConst_def, counterexampleGridData_ak_of_ne_four hk,
    counterexampleGridData_cl_of_ne_four hl, counterexampleGridData_ekl,
    counterexampleGridData_fkl, counterexampleGridData_alphakl]
  dsimp [counterexampleGridData]
  norm_num

private lemma counterexampleGridData_contractionConst_four_four :
    counterexampleGridData.contractionConst 4 4 = 2 / 5 := by
  rw [counterexampleGridData.contractionConst_def, counterexampleGridData_ak_four,
    counterexampleGridData_cl_four, counterexampleGridData_ekl, counterexampleGridData_fkl,
    counterexampleGridData_alphakl]
  dsimp [counterexampleGridData]
  norm_num

private lemma counterexampleGridData_contractionConst_le_four_four (k l : Fin 5) :
    counterexampleGridData.contractionConst k l ≤
      counterexampleGridData.contractionConst 4 4 := by
  rw [counterexampleGridData_contractionConst_four_four,
    counterexampleGridData.contractionConst_def, counterexampleGridData_ekl,
    counterexampleGridData_fkl, counterexampleGridData_alphakl]
  have hak : counterexampleGridData.ak k ≤ 2 / 5 := by
    by_cases hk : k = 4
    · subst hk; rw [counterexampleGridData_ak_four]
    · rw [counterexampleGridData_ak_of_ne_four hk]; norm_num
  have hcl : counterexampleGridData.cl l ≤ 2 / 5 := by
    by_cases hl : l = 4
    · subst hl; rw [counterexampleGridData_cl_four]
    · rw [counterexampleGridData_cl_of_ne_four hl]; norm_num
  dsimp [counterexampleGridData]
  simp only [abs_zero, mul_zero, add_zero]
  exact max_le (max_le hak hcl) (by norm_num)

private lemma counterexampleGridData_fixedPoint_snd_snd (k l : Fin 5) :
    (counterexampleGridData.fixedPoint k l).2.2 = 0 := by
  rw [counterexampleGridData.fixedPoint_def, fixedPointBilinearSkew_def,
    counterexampleGridData.branchCoeffs_def]
  dsimp
  rw [counterexampleGridData_ekl, counterexampleGridData_fkl, counterexampleGridData_alphakl,
    counterexampleGridData_betakl]
  ring

private lemma counterexampleGridData_fixedPoint_four_four :
    counterexampleGridData.fixedPoint 4 4 = (20, 20, 0) := by
  rw [counterexampleGridData.fixedPoint_def, fixedPointBilinearSkew_def,
    counterexampleGridData.branchCoeffs_def]
  dsimp
  rw [counterexampleGridData_ak_four, counterexampleGridData_cl_four,
    counterexampleGridData_ekl, counterexampleGridData_fkl, counterexampleGridData_alphakl,
    counterexampleGridData_betakl, counterexampleGridData.bk_def, counterexampleGridData.dl_def,
    counterexampleGridData_a, counterexampleGridData_b, counterexampleGridData_c,
    counterexampleGridData_d]
  dsimp [counterexampleGridData, counterexampleGridX]
  ext <;> norm_num

private lemma counterexampleGridData_fixedPoint_fst_le_of_ne_four {k : Fin 5} (hk : k ≠ 4)
    (l : Fin 5) :
    (counterexampleGridData.fixedPoint k l).1 ≤ 180 / 17 := by
  rw [counterexampleGridData.fixedPoint_def, fixedPointBilinearSkew_def,
    counterexampleGridData.branchCoeffs_def]
  dsimp
  rw [counterexampleGridData_ak_of_ne_four hk, counterexampleGridData.bk_def,
    counterexampleGridData_a, counterexampleGridData_b]
  fin_cases k <;> first
    | contradiction
    | (dsimp [counterexampleGridData, counterexampleGridX]; norm_num)

private lemma counterexampleGridData_maxFixedPointRhoDist_le :
    counterexampleGridData.maxFixedPointRhoDist ≤ 40 := by
  rw [counterexampleGridData.maxFixedPointRhoDist_le_iff]
  intro i k j l
  have hmem₁ := counterexampleGridData.fixedPoint_mem_domainSlab i j
  have hmem₂ := counterexampleGridData.fixedPoint_mem_domainSlab k l
  rw [counterexampleGridData.domainSlab_def, counterexampleGridData.intervalI_def,
    counterexampleGridData.intervalJ_def, counterexampleGridData_a, counterexampleGridData_b,
    counterexampleGridData_c, counterexampleGridData_d] at hmem₁ hmem₂
  have hz₁ := counterexampleGridData_fixedPoint_snd_snd i j
  have hz₂ := counterexampleGridData_fixedPoint_snd_snd k l
  rw [rhoDist_def, hz₁, hz₂, sub_self, abs_zero, mul_zero, add_zero]
  have hx : |(counterexampleGridData.fixedPoint i j).1 -
      (counterexampleGridData.fixedPoint k l).1| ≤ 20 := by
    rw [abs_le]
    exact ⟨by linarith [hmem₁.1.1, hmem₂.1.2], by linarith [hmem₁.1.2, hmem₂.1.1]⟩
  have hy : |(counterexampleGridData.fixedPoint i j).2.1 -
      (counterexampleGridData.fixedPoint k l).2.1| ≤ 20 := by
    rw [abs_le]
    exact ⟨by linarith [hmem₁.2.1, hmem₂.2.2], by linarith [hmem₁.2.2, hmem₂.2.1]⟩
  linarith

/-- **Discrepancy Counterexample 1 (`Surfaces.tex:437, 441`, Theorem 4.1)**:
On the genuine dataset `counterexampleGridData : GridInterpolationData 5 5`, the index pair
`idx' = (4, 4)` maximizes $C_{k, l}$ over all $(k, l) \in \mathrm{Fin}\,5 \times \mathrm{Fin}\,5$
and `idx'' = (0, 0)` maximizes $C_{k, l}$ over all $(k, l)$ satisfying the literal stacked-subscript
condition $k \ne k' \land l \ne l'$, yet the surface graph $G_f$ is **not** contained in
`counterexampleGridData.literalCartesianOctahedronCover (4, 4) (0, 0)` (specifically, the corner
data point $(x_5, y_0, z_{5, 0}) = (20, 0, 0) \in G_f$ lies outside every octahedron in that
restricted union). In contrast, the intended pair-complement cover
`counterexampleGridData.octahedronCover` over $(k, l) \ne (k', l')$ (matching Theorem 3.1 and
Appendix Algorithm 4 `Surfaces.tex:850`) covers $G_f$ by
`GridInterpolationData.surfaceGraph_subset_octahedronCover`. -/
theorem not_surfaceGraph_subset_literalCartesianOctahedronCover :
    (∀ idx : Fin 5 × Fin 5,
      counterexampleGridData.contractionConst idx.1 idx.2 ≤
        counterexampleGridData.contractionConst (4 : Fin 5) (4 : Fin 5)) ∧
    (∀ idx : Fin 5 × Fin 5, idx.1 ≠ (4 : Fin 5) ∧ idx.2 ≠ (4 : Fin 5) →
      counterexampleGridData.contractionConst idx.1 idx.2 ≤
        counterexampleGridData.contractionConst (0 : Fin 5) (0 : Fin 5)) ∧
    ¬(counterexampleGridData.surfaceGraph ⊆
      counterexampleGridData.literalCartesianOctahedronCover
        ((4 : Fin 5), (4 : Fin 5)) ((0 : Fin 5), (0 : Fin 5))) := by
  have h04 : (0 : Fin 5) ≠ (4 : Fin 5) := by decide
  refine ⟨fun idx ↦ counterexampleGridData_contractionConst_le_four_four idx.1 idx.2,
    fun idx ⟨hk, hl⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [counterexampleGridData_contractionConst_of_ne_four hk hl,
      counterexampleGridData_contractionConst_of_ne_four h04 h04]
  · have hnode : ((20 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ counterexampleGridData.surfaceGraph := by
      simpa [counterexampleGridData, counterexampleGridX] using
        counterexampleGridData.node_mem_surfaceGraph (Fin.last 5) 0
    have hmem := hsub hnode
    dsimp [GridInterpolationData.literalCartesianOctahedronCover] at hmem
    have hM : counterexampleGridData.maxFixedPointRhoDist ≤ 40 :=
      counterexampleGridData_maxFixedPointRhoDist_le
    rcases hmem with hleft | hright
    · simp only [mem_iUnion, exists_prop] at hleft
      rcases hleft with ⟨⟨k, l⟩, ⟨hk, hl⟩, hoct⟩
      rw [mem_octahedron_iff, counterexampleGridData_contractionConst_of_ne_four hk hl,
        counterexampleGridData_contractionConst_four_four,
        counterexampleGridData_contractionConst_of_ne_four h04 h04] at hoct
      dsimp only at hoct
      have hxk : (counterexampleGridData.fixedPoint k l).1 ≤ 180 / 17 :=
        counterexampleGridData_fixedPoint_fst_le_of_ne_four hk l
      have hθ : 0 ≤ counterexampleGridData.theta := counterexampleGridData.theta_pos.le
      have hdist_lo : (160 : ℝ) / 17 ≤
          |20 - (counterexampleGridData.fixedPoint k l).1| +
            |0 - (counterexampleGridData.fixedPoint k l).2.1| +
            counterexampleGridData.theta *
              |0 - (counterexampleGridData.fixedPoint k l).2.2| := by
        have h1 : 20 - (counterexampleGridData.fixedPoint k l).1 ≤
            |20 - (counterexampleGridData.fixedPoint k l).1| := le_abs_self _
        have h2 : 0 ≤ |0 - (counterexampleGridData.fixedPoint k l).2.1| := abs_nonneg _
        have h3 : 0 ≤ counterexampleGridData.theta *
            |0 - (counterexampleGridData.fixedPoint k l).2.2| :=
          mul_nonneg hθ (abs_nonneg _)
        linarith
      norm_num at hoct hdist_lo
      linarith
    · rw [mem_octahedron_iff, counterexampleGridData_fixedPoint_four_four,
        counterexampleGridData_contractionConst_four_four,
        counterexampleGridData_contractionConst_of_ne_four h04 h04] at hright
      norm_num at hright
      linarith

end SourceDiscrepancyCounterexamples

/-! ## Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional non-degenerate witness for the Section 3 radius system $\mathfrak{S}$ and
Theorem 3.1 (`attractor_subset_twoMaxBallCover`) on $(\mathbb{R}, |\cdot|)$ with two distinct
contractions $f_0(x) = x / 3$ and $f_1(x) = x / 2 + 1 / 2$. -/
theorem nonvacuity_isRadiusSystemSolution :
    ∃ (f : Fin 2 → ℝ → ℝ) (hf : IsHyperbolicIFS f) (γ : Fin 2 → ℝ) (c : Fin 2 → ℝ),
      (∀ i, f i (γ i) = γ i) ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, c i < 1) ∧
      (∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y) ∧
      IsRadiusSystemSolution c (maxFixedPointDist γ) (twoMaxRadius c (maxFixedPointDist γ) 1 0) ∧
      (hf.attractor : Set ℝ) ⊆ twoMaxBallCover γ c 1 0 := by
  let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x / 3, fun x ↦ x / 2 + 1 / 2]
  let γ : Fin 2 → ℝ := ![0, 1]
  let c : Fin 2 → ℝ := ![1 / 3, 1 / 2]
  have hfix : ∀ i, f i (γ i) = γ i := by
    intro i; fin_cases i <;> (dsimp [f, γ]; norm_num)
  have hc₀ : ∀ i, 0 ≤ c i := by
    intro i; fin_cases i <;> (dsimp [c]; norm_num)
  have hc₁ : ∀ i, c i < 1 := by
    intro i; fin_cases i <;> (dsimp [c]; norm_num)
  have hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y := by
    intro i x y
    fin_cases i
    · dsimp [f, c]
      rw [Real.dist_eq, Real.dist_eq, show x / 3 - y / 3 = (1 / 3) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num)]
    · dsimp [f, c]
      rw [Real.dist_eq, Real.dist_eq,
        show (x / 2 + 1 / 2) - (y / 2 + 1 / 2) = (1 / 2) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num)]
  have hf : IsHyperbolicIFS f := isHyperbolicIFS_of_contractions hc₀ hc₁ hlip
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hi' : ∀ i : Fin 2, c i ≤ c 1 := by
    intro i; fin_cases i <;> (dsimp [c]; norm_num)
  have hi'' : ∀ i : Fin 2, i ≠ 1 → c i ≤ c 0 := by
    intro i hi; fin_cases i
    · exact le_rfl
    · exact absurd rfl hi
  exact ⟨f, hf, γ, c, hfix, hc₀, hc₁, hlip,
    isRadiusSystemSolution_twoMaxRadius hc₀ hc₁ (maxFixedPointDist_nonneg γ) hne hi' hi'',
    attractor_subset_twoMaxBallCover hf hfix hc₀ hc₁ hlip hne hi' hi''⟩

/-- Unconditional non-degenerate witness for `GridInterpolationData` (Section 4), inhabited by
`example1Data : GridInterpolationData 2 2`. -/
theorem nonvacuity_gridInterpolationData : Nonempty (GridInterpolationData 2 2) :=
  ⟨example1Data⟩

end NonVacuity

end Papers.arxiv_2311_09512
