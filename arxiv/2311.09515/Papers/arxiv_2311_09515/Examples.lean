module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, María
   Antonia Navascués, "On the range of fractal interpolation functions", arXiv:2311.09515,
   https://arxiv.org/abs/2311.09515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09515.IteratedCoverings

/-!
# Concrete Frameworks and Range Enclosures

Formalizes Section 4 (*Examples*) of Bogdan Anghelina, Radu Miculescu, and María Antonia
Navascués, *On the range of fractal interpolation functions* (`arXiv:2311.09515`):
1. **Framework 1**: interpolation data $\{(0, 3), (1, 2), (2, 4), (3, 3), (4, 4)\}$ with
   $d_k = \frac{3}{10}$ for $k \in \{1, \dots, 4\}$, together with the exact rational metric
   weight $\theta = \frac{15}{17}$, sorted Lipschitz constants
   $\left(\frac{55}{136}, \frac{73}{136}, \frac{73}{136}, \frac{5}{8}\right)$, and range
   enclosures $\mathrm{Im}(f_1) \subseteq [A, B] \subseteq [-6, 11]$ and
   $\mathrm{Im}(f_1) \subseteq [A_i, B_i]$ for $\mathcal{S}_i$ ($i \in \{1, \dots, 5\}$).
2. **Framework 2**: interpolation data
   $\{(0, 4), (1, 2), (2, 1), (3, 5), (4, 7), (5, 4), (6, 5), (7, 2), (8, 4), (9, 5)\}$ with
   $d_k = \frac{1}{4}$ for $k \in \{1, \dots, 9\}$, and range enclosures for $\mathcal{S}_i$
   ($i \in \{1, \dots, 5\}$).
3. **Framework 3**: interpolation data $\{(0, 0), (30, 50), (60, 40), (100, -10)\}$ with
   $d_1 = \frac{1}{2}$, $d_2 = \frac{1}{2}$, $d_3 = \frac{23}{100}$, and range enclosures for
   $\mathcal{S}_i$ ($i \in \{1, \dots, 5\}$).

## Main declarations

- `Papers.arxiv_2311_09515.framework1X`, `Papers.arxiv_2311_09515.framework1Y`,
  `Papers.arxiv_2311_09515.framework1D`, `Papers.arxiv_2311_09515.framework1FIF`,
  `Papers.arxiv_2311_09515.weightTheta_framework1`,
  `Papers.arxiv_2311_09515.image_framework1FIF_subset_Icc`,
  `Papers.arxiv_2311_09515.image_framework1FIF_subset_iterated_Icc`.
- `Papers.arxiv_2311_09515.framework2X`, `Papers.arxiv_2311_09515.framework2Y`,
  `Papers.arxiv_2311_09515.framework2D`, `Papers.arxiv_2311_09515.framework2FIF`,
  `Papers.arxiv_2311_09515.image_framework2FIF_subset_Icc`,
  `Papers.arxiv_2311_09515.image_framework2FIF_subset_iterated_Icc`.
- `Papers.arxiv_2311_09515.framework3X`, `Papers.arxiv_2311_09515.framework3Y`,
  `Papers.arxiv_2311_09515.framework3D`, `Papers.arxiv_2311_09515.framework3FIF`,
  `Papers.arxiv_2311_09515.image_framework3FIF_subset_Icc`,
  `Papers.arxiv_2311_09515.image_framework3FIF_subset_iterated_Icc`.

## Source correspondence

- `On_the_range_of_fractal_interpolation_functions.tex`:
  - Section 4, Framework 1: `framework1X`, `framework1Y`, `framework1D`, `framework1FIF`,
    `weightTheta_framework1`, `image_framework1FIF_subset_Icc`,
    `image_framework1FIF_subset_iterated_Icc`
  - Section 4, Framework 2: `framework2X`, `framework2Y`, `framework2D`, `framework2FIF`,
    `image_framework2FIF_subset_Icc`, `image_framework2FIF_subset_iterated_Icc`
  - Section 4, Framework 3: `framework3X`, `framework3Y`, `framework3D`, `framework3FIF`,
    `image_framework3FIF_subset_Icc`, `image_framework3FIF_subset_iterated_Icc`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09515

section Framework1

open Set

/-- Abscissae $x_0, \dots, x_4$ of Framework 1: $(0, 1, 2, 3, 4)$. -/
@[expose] def framework1X : Fin 5 → ℝ :=
  ![0, 1, 2, 3, 4]

/-- Ordinates $y_0, \dots, y_4$ of Framework 1: $(3, 2, 4, 3, 4)$. -/
@[expose] def framework1Y : Fin 5 → ℝ :=
  ![3, 2, 4, 3, 4]

/-- Vertical scaling factors $d_k = \frac{3}{10}$ ($k \in \{1, 2, 3, 4\}$) of Framework 1. -/
@[expose] noncomputable def framework1D : Fin 4 → ℝ :=
  fun _ ↦ 3 / 10

/-- Strict monotonicity of the abscissae in Framework 1. -/
theorem strictMono_framework1X : StrictMono framework1X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [framework1X] <;> norm_num

/-- Nonnegativity $0 \le d_k$ in Framework 1. -/
lemma framework1D_nonneg (k : Fin 4) : 0 ≤ framework1D k := by
  norm_num [framework1D]

/-- Contractivity $d_k < 1$ in Framework 1. -/
lemma framework1D_lt_one (k : Fin 4) : framework1D k < 1 := by
  norm_num [framework1D]

/-- The affine fractal interpolation function $f_1 : \mathbb{R} \to \mathbb{R}$ of Framework 1. -/
@[expose] noncomputable def framework1FIF : ℝ → ℝ :=
  affineFIF strictMono_framework1X framework1Y framework1D_nonneg framework1D_lt_one

/-- Interpolation at the five nodes of Framework 1. -/
theorem framework1FIF_node (k : Fin 5) :
    framework1FIF (framework1X k) = framework1Y k :=
  affineFIF_node strictMono_framework1X framework1Y framework1D_nonneg framework1D_lt_one k

/-- Exact rational metric weight $\theta = \frac{15}{17}$ in Framework 1. -/
theorem weightTheta_framework1 :
    weightTheta framework1X framework1Y framework1D = 15 / 17 := by
  have hc0 : coeffC framework1X framework1Y framework1D 0 = -13 / 40 := by
    norm_num [coeffC_apply, framework1X, framework1Y, framework1D, Fin.last]
  have hc1 : coeffC framework1X framework1Y framework1D 1 = 17 / 40 := by
    norm_num [coeffC_apply, framework1X, framework1Y, framework1D, Fin.last]
  have hc2 : coeffC framework1X framework1Y framework1D 2 = -13 / 40 := by
    norm_num [coeffC_apply, framework1X, framework1Y, framework1D, Fin.last]
  have hc3 : coeffC framework1X framework1Y framework1D 3 = 7 / 40 := by
    norm_num [coeffC_apply, framework1X, framework1Y, framework1D, Fin.last]
  have ha : ∀ k : Fin 4, coeffA framework1X k = 1 / 4 := by
    intro k
    fin_cases k <;> norm_num [coeffA_apply, framework1X, Fin.last]
  have hnot : ¬ ∀ k : Fin 4, coeffC framework1X framework1Y framework1D k = 0 := by
    intro hall
    have h1 := hall 1
    linarith
  rw [weightTheta_def]
  split_ifs with hc
  · exact False.elim (hnot hc)
  have hsupA : (Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 4 ↦ coeffA framework1X k) = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro k _
      rw [ha k]
    · calc (1 / 4 : ℝ) = coeffA framework1X 0 := (ha 0).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (coeffA framework1X) :=
            Finset.le_sup' (coeffA framework1X) (Finset.mem_univ 0)
  have hsupC : (Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 4 ↦ |coeffC framework1X framework1Y framework1D k|) = 17 / 40 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro k _
      fin_cases k <;> simp [hc0, hc1, hc2, hc3] <;> norm_num
    · calc (17 / 40 : ℝ) = |coeffC framework1X framework1Y framework1D 1| := by
            rw [hc1]; norm_num
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun k : Fin 4 ↦ |coeffC framework1X framework1Y framework1D k|) :=
            Finset.le_sup' (fun k : Fin 4 ↦ |coeffC framework1X framework1Y framework1D k|)
              (Finset.mem_univ 1)
  rw [hsupA, hsupC]
  norm_num

/-- Range enclosure $\mathrm{Im}(f_1) \subseteq [A, B]$ for Framework 1 via Theorem 3.2. -/
theorem image_framework1FIF_subset_Icc :
    let σ := Tuple.sort (branchLip framework1X framework1Y framework1D)
    framework1FIF '' Icc 0 4 ⊆
      Icc (rangeLowerBound framework1X framework1Y framework1D σ)
        (rangeUpperBound framework1X framework1Y framework1D σ) := by
  dsimp only
  have h0 : framework1X 0 = 0 := by norm_num [framework1X]
  have h4 : framework1X (Fin.last 4) = 4 := by norm_num [framework1X, Fin.last]
  rw [← h0, ← h4]
  exact image_affineFIF_subset_Icc strictMono_framework1X framework1Y
    framework1D_nonneg framework1D_lt_one
    (Tuple.sort (branchLip framework1X framework1Y framework1D))
    (Tuple.monotone_sort (branchLip framework1X framework1Y framework1D))

/-- Iterated range enclosures $\mathrm{Im}(f_1) \subseteq [A_{p+1}, B_{p+1}]$ for Framework 1
for every composition order $p + 1$ (in particular $p \in \{0, 1, 2, 3, 4\}$, corresponding to
$\mathcal{S}_1, \dots, \mathcal{S}_5$). -/
theorem image_framework1FIF_subset_iterated_Icc (p : ℕ) :
    framework1FIF '' Icc 0 4 ⊆
      Icc (iteratedRangeLowerBound framework1X framework1Y framework1D p)
        (iteratedRangeUpperBound framework1X framework1Y framework1D p) := by
  have h0 : framework1X 0 = 0 := by norm_num [framework1X]
  have h4 : framework1X (Fin.last 4) = 4 := by norm_num [framework1X, Fin.last]
  rw [← h0, ← h4]
  exact image_affineFIF_subset_iterated_Icc strictMono_framework1X framework1Y
    framework1D_nonneg framework1D_lt_one p

end Framework1

section Framework2

open Set

/-- Abscissae $x_0, \dots, x_9$ of Framework 2: $(0, 1, 2, 3, 4, 5, 6, 7, 8, 9)$. -/
@[expose] def framework2X : Fin 10 → ℝ :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Ordinates $y_0, \dots, y_9$ of Framework 2: $(4, 2, 1, 5, 7, 4, 5, 2, 4, 5)$. -/
@[expose] def framework2Y : Fin 10 → ℝ :=
  ![4, 2, 1, 5, 7, 4, 5, 2, 4, 5]

/-- Vertical scaling factors $d_k = \frac{1}{4}$ ($k \in \{1, \dots, 9\}$) of Framework 2. -/
@[expose] noncomputable def framework2D : Fin 9 → ℝ :=
  fun _ ↦ 1 / 4

/-- Strict monotonicity of the abscissae in Framework 2. -/
theorem strictMono_framework2X : StrictMono framework2X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [framework2X] <;> norm_num

/-- Nonnegativity $0 \le d_k$ in Framework 2. -/
lemma framework2D_nonneg (k : Fin 9) : 0 ≤ framework2D k := by
  norm_num [framework2D]

/-- Contractivity $d_k < 1$ in Framework 2. -/
lemma framework2D_lt_one (k : Fin 9) : framework2D k < 1 := by
  norm_num [framework2D]

/-- The affine fractal interpolation function $f_2 : \mathbb{R} \to \mathbb{R}$ of Framework 2. -/
@[expose] noncomputable def framework2FIF : ℝ → ℝ :=
  affineFIF strictMono_framework2X framework2Y framework2D_nonneg framework2D_lt_one

/-- Interpolation at the ten nodes of Framework 2. -/
theorem framework2FIF_node (k : Fin 10) :
    framework2FIF (framework2X k) = framework2Y k :=
  affineFIF_node strictMono_framework2X framework2Y framework2D_nonneg framework2D_lt_one k

/-- Range enclosure $\mathrm{Im}(f_2) \subseteq [A, B]$ for Framework 2 via Theorem 3.2. -/
theorem image_framework2FIF_subset_Icc :
    let σ := Tuple.sort (branchLip framework2X framework2Y framework2D)
    framework2FIF '' Icc 0 9 ⊆
      Icc (rangeLowerBound framework2X framework2Y framework2D σ)
        (rangeUpperBound framework2X framework2Y framework2D σ) := by
  dsimp only
  have h0 : framework2X 0 = 0 := by norm_num [framework2X]
  have h9 : framework2X (Fin.last 9) = 9 := by norm_num [framework2X, Fin.last]
  rw [← h0, ← h9]
  exact image_affineFIF_subset_Icc strictMono_framework2X framework2Y
    framework2D_nonneg framework2D_lt_one
    (Tuple.sort (branchLip framework2X framework2Y framework2D))
    (Tuple.monotone_sort (branchLip framework2X framework2Y framework2D))

/-- Iterated range enclosures $\mathrm{Im}(f_2) \subseteq [A_{p+1}, B_{p+1}]$ for Framework 2
for every composition order $p + 1$ (in particular $p \in \{0, 1, 2, 3, 4\}$, corresponding to
$\mathcal{S}_1, \dots, \mathcal{S}_5$). -/
theorem image_framework2FIF_subset_iterated_Icc (p : ℕ) :
    framework2FIF '' Icc 0 9 ⊆
      Icc (iteratedRangeLowerBound framework2X framework2Y framework2D p)
        (iteratedRangeUpperBound framework2X framework2Y framework2D p) := by
  have h0 : framework2X 0 = 0 := by norm_num [framework2X]
  have h9 : framework2X (Fin.last 9) = 9 := by norm_num [framework2X, Fin.last]
  rw [← h0, ← h9]
  exact image_affineFIF_subset_iterated_Icc strictMono_framework2X framework2Y
    framework2D_nonneg framework2D_lt_one p

end Framework2

section Framework3

open Set

/-- Abscissae $x_0, \dots, x_3$ of Framework 3: $(0, 30, 60, 100)$. -/
@[expose] def framework3X : Fin 4 → ℝ :=
  ![0, 30, 60, 100]

/-- Ordinates $y_0, \dots, y_3$ of Framework 3: $(0, 50, 40, -10)$. -/
@[expose] def framework3Y : Fin 4 → ℝ :=
  ![0, 50, 40, -10]

/-- Vertical scaling factors $d_1 = 0.5, d_2 = 0.5, d_3 = 0.23$ of Framework 3. -/
@[expose] noncomputable def framework3D : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 23 / 100]

/-- Strict monotonicity of the abscissae in Framework 3. -/
theorem strictMono_framework3X : StrictMono framework3X := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [framework3X] <;> norm_num

/-- Nonnegativity $0 \le d_k$ in Framework 3. -/
lemma framework3D_nonneg (k : Fin 3) : 0 ≤ framework3D k := by
  fin_cases k <;> norm_num [framework3D]

/-- Contractivity $d_k < 1$ in Framework 3. -/
lemma framework3D_lt_one (k : Fin 3) : framework3D k < 1 := by
  fin_cases k <;> norm_num [framework3D]

/-- The affine fractal interpolation function $f_3 : \mathbb{R} \to \mathbb{R}$ of Framework 3. -/
@[expose] noncomputable def framework3FIF : ℝ → ℝ :=
  affineFIF strictMono_framework3X framework3Y framework3D_nonneg framework3D_lt_one

/-- Interpolation at the four nodes of Framework 3. -/
theorem framework3FIF_node (k : Fin 4) :
    framework3FIF (framework3X k) = framework3Y k :=
  affineFIF_node strictMono_framework3X framework3Y framework3D_nonneg framework3D_lt_one k

/-- Range enclosure $\mathrm{Im}(f_3) \subseteq [A, B]$ for Framework 3 via Theorem 3.2. -/
theorem image_framework3FIF_subset_Icc :
    let σ := Tuple.sort (branchLip framework3X framework3Y framework3D)
    framework3FIF '' Icc 0 100 ⊆
      Icc (rangeLowerBound framework3X framework3Y framework3D σ)
        (rangeUpperBound framework3X framework3Y framework3D σ) := by
  dsimp only
  have h0 : framework3X 0 = 0 := by norm_num [framework3X]
  have h3 : framework3X (Fin.last 3) = 100 := by norm_num [framework3X, Fin.last]
  rw [← h0, ← h3]
  exact image_affineFIF_subset_Icc strictMono_framework3X framework3Y
    framework3D_nonneg framework3D_lt_one
    (Tuple.sort (branchLip framework3X framework3Y framework3D))
    (Tuple.monotone_sort (branchLip framework3X framework3Y framework3D))

/-- Iterated range enclosures $\mathrm{Im}(f_3) \subseteq [A_{p+1}, B_{p+1}]$ for Framework 3
for every composition order $p + 1$ (in particular $p \in \{0, 1, 2, 3, 4\}$, corresponding to
$\mathcal{S}_1, \dots, \mathcal{S}_5$). -/
theorem image_framework3FIF_subset_iterated_Icc (p : ℕ) :
    framework3FIF '' Icc 0 100 ⊆
      Icc (iteratedRangeLowerBound framework3X framework3Y framework3D p)
        (iteratedRangeUpperBound framework3X framework3Y framework3D p) := by
  have h0 : framework3X 0 = 0 := by norm_num [framework3X]
  have h3 : framework3X (Fin.last 3) = 100 := by norm_num [framework3X, Fin.last]
  rw [← h0, ← h3]
  exact image_affineFIF_subset_iterated_Icc strictMono_framework3X framework3Y
    framework3D_nonneg framework3D_lt_one p

end Framework3

end Papers.arxiv_2311_09515
