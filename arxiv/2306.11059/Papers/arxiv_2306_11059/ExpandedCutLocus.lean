module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.Orbifold
public import PaperLib.Topology.Homotopy.GeodesicComplexity

/-!
# Expanded Cut Locus and Dirichlet Fundamental Hexagon of the Regular Tetrahedron

This module formalizes Section 2 of Donald M. Davis, *Geodesic complexity of a
tetrahedron* (`arXiv:2306.11059`), specifically Theorem `\label{thm1}` (`(\ref{UL})`), Figure
`\label{figC}`, Figure `\label{figB}`, and the exact minimal-geodesic classifications on the
Dirichlet fundamental hexagon $G_P$ and at the opposite edge midpoints $(M, B_0)$.

## Main declarations

- `Papers.arxiv_2306_11059.ptA`, `Papers.arxiv_2306_11059.ptB`,
  `Papers.arxiv_2306_11059.ptC`, `Papers.arxiv_2306_11059.ptD`,
  `Papers.arxiv_2306_11059.ptDPlus`, `Papers.arxiv_2306_11059.ptDMinus`,
  `Papers.arxiv_2306_11059.ptCentroid`, `Papers.arxiv_2306_11059.ptMidAC`,
  `Papers.arxiv_2306_11059.ptMidBD`, `Papers.arxiv_2306_11059.ptBDown`,
  `Papers.arxiv_2306_11059.ptBUp`, `Papers.arxiv_2306_11059.ptBLeft`,
  `Papers.arxiv_2306_11059.ptBRight`: flat-model coordinates of the tetrahedron vertices,
  centroid, and opposite edge midpoints.
- `Papers.arxiv_2306_11059.InInteriorACM`, `Papers.arxiv_2306_11059.pointP`,
  `Papers.arxiv_2306_11059.uPlus`, `Papers.arxiv_2306_11059.uMinus`,
  `Papers.arxiv_2306_11059.uZero`, `Papers.arxiv_2306_11059.lPlus`,
  `Papers.arxiv_2306_11059.lMinus`, `Papers.arxiv_2306_11059.lZero`: the interior of
  subtriangle $aCM$ and the expanded cut-locus vertices `(\ref{UL})`.
- `Papers.arxiv_2306_11059.inClosedHexagon`, `Papers.arxiv_2306_11059.inOpenHexagon`,
  `Papers.arxiv_2306_11059.dist_pointP_eq_of_inClosedHexagon`,
  `Papers.arxiv_2306_11059.unique_geodesicPath_of_inOpenHexagon`: Dirichlet fundamental domain
  characterization of the red hexagon $G_P$ and uniqueness of interior geodesics.
- `Papers.arxiv_2306_11059.three_geodesicPaths_at_uZero`,
  `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_dPlus_uPlus`,
  `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_a_uZero`,
  `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_uPlus_lPlus`,
  `Papers.arxiv_2306_11059.four_geodesicPaths_ptMidAC_ptMidBD`: exact multiplicity and lift
  classifications along the expanded cut locus and at $(M, B_0)$.

## Source correspondence

- `arXiv:2306.11059v1`, Section 2, Figure `\label{figC}`, Figure `\label{figB}`,
  and Theorem `\label{thm1}` (`(\ref{UL})`, `main.tex`).

## Formalization Notes

None.
-/

public section

open Filter Metric MulAction PaperLib Set Topology
open scoped unitInterval InnerProductSpace

namespace Papers.arxiv_2306_11059

/-! ### Flat-model vertices, centroid, and edge midpoints -/

/-- Vertex $a = (0, \sqrt{3})$ in the flat model of the regular tetrahedron. -/
noncomputable def ptA : EuclideanSpace ℝ (Fin 2) := vec2 0 (Real.sqrt 3)

/-- Vertex $b = (-1, 0)$ in the flat model of the regular tetrahedron. -/
def ptB : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0

/-- Vertex $c = (1, 0)$ in the flat model of the regular tetrahedron. -/
def ptC : EuclideanSpace ℝ (Fin 2) := vec2 1 0

/-- Vertex $d = (0, -\sqrt{3})$ in the flat model of the regular tetrahedron. -/
noncomputable def ptD : EuclideanSpace ℝ (Fin 2) := vec2 0 (-Real.sqrt 3)

/-- Upper-right copy $d_+ = (2, \sqrt{3})$ of vertex $d$ in Figure `\ref{figC}`. -/
noncomputable def ptDPlus : EuclideanSpace ℝ (Fin 2) := vec2 2 (Real.sqrt 3)

/-- Upper-left copy $d_- = (-2, \sqrt{3})$ of vertex $d$ in Figure `\ref{figC}`. -/
noncomputable def ptDMinus : EuclideanSpace ℝ (Fin 2) := vec2 (-2) (Real.sqrt 3)

/-- Centroid $C = (0, \sqrt{3}/3)$ of face $abc$. -/
noncomputable def ptCentroid : EuclideanSpace ℝ (Fin 2) := vec2 0 (Real.sqrt 3 / 3)

/-- Midpoint $M = (1/2, \sqrt{3}/2)$ of edge $ac$. -/
noncomputable def ptMidAC : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) (Real.sqrt 3 / 2)

/-- Midpoint $B_0 = (-1/2, -\sqrt{3}/2)$ of edge $bd$. -/
noncomputable def ptMidBD : EuclideanSpace ℝ (Fin 2) := vec2 (-1 / 2) (-Real.sqrt 3 / 2)

/-- Downward copy $B_{\mathrm{down}} = (-1/2, -\sqrt{3}/2)$ of $B_0$ relative to $M$. -/
noncomputable def ptBDown : EuclideanSpace ℝ (Fin 2) := ptMidBD

/-- Upward copy $B_{\mathrm{up}} = (3/2, 3\sqrt{3}/2)$ of $B_0$ relative to $M$. -/
noncomputable def ptBUp : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 2) (3 * Real.sqrt 3 / 2)

/-- Leftward copy $B_{\mathrm{left}} = (-3/2, \sqrt{3}/2)$ of $B_0$ relative to $M$. -/
noncomputable def ptBLeft : EuclideanSpace ℝ (Fin 2) := vec2 (-3 / 2) (Real.sqrt 3 / 2)

/-- Rightward copy $B_{\mathrm{right}} = (5/2, \sqrt{3}/2)$ of $B_0$ relative to $M$. -/
noncomputable def ptBRight : EuclideanSpace ℝ (Fin 2) := vec2 (5 / 2) (Real.sqrt 3 / 2)

private theorem vec2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption

private theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem dist_sq_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (vec2 x₁ y₁) (vec2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem ptA_mem_vertexLattice : ptA ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨0, 1, by apply vec2_ext <;> simp [ptA]⟩

theorem ptB_mem_vertexLattice : ptB ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨0, 0, by apply vec2_ext <;> simp [ptB]⟩

theorem ptC_mem_vertexLattice : ptC ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨1, 0, by apply vec2_ext <;> simp [ptC]; norm_num⟩

theorem ptD_mem_vertexLattice : ptD ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨1, -1, by apply vec2_ext <;> simp [ptD]; ring⟩

theorem ptDPlus_mem_vertexLattice : ptDPlus ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨1, 1, by apply vec2_ext <;> simp [ptDPlus]⟩

theorem ptDMinus_mem_vertexLattice : ptDMinus ∈ vertexLattice :=
  (mem_vertexLattice_iff _).mpr ⟨-1, 1, by apply vec2_ext <;> simp [ptDMinus]⟩

private theorem notMem_vertexLattice_of_not_int_zero {z : EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ k : ℤ, z 0 ≠ (k : ℝ)) : z ∉ vertexLattice := by
  intro hz
  rcases (mem_vertexLattice_iff _).mp hz with ⟨m, n, rfl⟩
  exact h0 (2 * m + n - 1) (by simp)

theorem ptMidAC_notMem_vertexLattice : ptMidAC ∉ vertexLattice :=
  notMem_vertexLattice_of_not_int_zero fun k hk ↦ by
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by
      have : (1 / 2 : ℝ) = (k : ℝ) := by simpa [ptMidAC] using hk
      linarith
    exact absurd (by exact_mod_cast h2 : (1 : ℤ) = 2 * k) (by omega)

theorem ptMidBD_notMem_vertexLattice : ptMidBD ∉ vertexLattice :=
  notMem_vertexLattice_of_not_int_zero fun k hk ↦ by
    have h2 : (-1 : ℝ) = 2 * (k : ℝ) := by
      have : (-1 / 2 : ℝ) = (k : ℝ) := by simpa [ptMidBD] using hk
      linarith
    exact absurd (by exact_mod_cast h2 : (-1 : ℤ) = 2 * k) (by omega)

/-- Straight-line path in `TetraOrbifold` connecting the projections of two planar points. -/
noncomputable def lineMapPath (x y : EuclideanSpace ℝ (Fin 2)) : C(I, TetraOrbifold) :=
  ⟨fun t : I ↦ (⟦AffineMap.lineMap x y (t : ℝ)⟧ : TetraOrbifold),
    continuous_quotient_mk'.comp (by simp only [AffineMap.lineMap_apply_module]; fun_prop)⟩

@[simp] theorem lineMapPath_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    lineMapPath x y 0 = ⟦x⟧ := by
  change (⟦AffineMap.lineMap x y ((0 : I) : ℝ)⟧ : TetraOrbifold) = ⟦x⟧
  simp

@[simp] theorem lineMapPath_one (x y : EuclideanSpace ℝ (Fin 2)) :
    lineMapPath x y 1 = ⟦y⟧ := by
  change (⟦AffineMap.lineMap x y ((1 : I) : ℝ)⟧ : TetraOrbifold) = ⟦y⟧
  simp

/-! ### Expanded cut-locus formulas `(\ref{UL})` and Theorem `\ref{thm1}` -/

/-- Coordinate domain of points $P = (x, \alpha\sqrt{3})$ in the interior of subtriangle $aCM$
in Theorem `\ref{thm1}`: $0 < x < 1/2$ and $\frac{1}{3} + \frac{1}{3}x < \alpha < 1 - x$. -/
def InInteriorACM (x α : ℝ) : Prop :=
  0 < x ∧ x < 1 / 2 ∧ 1 / 3 + x / 3 < α ∧ α < 1 - x

/-- Point $P = (x, \alpha\sqrt{3})$ in the flat model of face $abc$. -/
noncomputable def pointP (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 x (α * Real.sqrt 3)

/-- Upper cut-locus vertex $U_+(P)$ from `(\ref{UL})`. -/
noncomputable def uPlus (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 + x) (Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α))))

/-- Upper cut-locus vertex $U_-(P)$ from `(\ref{UL})`. -/
noncomputable def uMinus (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-2 + x) (Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α))))

/-- Upper cut-locus vertex $U_0(P)$ from `(\ref{UL})`. -/
noncomputable def uZero (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 - x) (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))))

/-- Lower cut-locus vertex $L_+(P)$ from `(\ref{UL})`. -/
noncomputable def lPlus (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 + x) (Real.sqrt 3 * ((1 - x ^ 2) / (3 * α)))

/-- Lower cut-locus vertex $L_-(P)$ from `(\ref{UL})`. -/
noncomputable def lMinus (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-2 + x) (Real.sqrt 3 * ((1 - x ^ 2) / (3 * α)))

/-- Lower cut-locus vertex $L_0(P)$ from `(\ref{UL})`. -/
noncomputable def lZero (x α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-x) (Real.sqrt 3 * ((x ^ 2 - 1) / (3 * α)))

theorem pointP_notMem_vertexLattice {x α : ℝ} (h : InInteriorACM x α) :
    pointP x α ∉ vertexLattice :=
  notMem_vertexLattice_of_not_int_zero fun k hk ↦ by
    have hxk : x = (k : ℝ) := by simpa [pointP] using hk
    rcases h with ⟨hx0, hx1, -, -⟩
    have hk0_r : (0 : ℝ) < (k : ℝ) := hxk ▸ hx0
    have hk1_r : (k : ℝ) < (1 : ℝ) := (hxk ▸ hx1).trans (by norm_num)
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk0_r
    have hk1 : k < (1 : ℤ) := by exact_mod_cast hk1_r
    omega

theorem midpoint_uZero_uMinus (x α : ℝ) : midpoint ℝ (uZero x α) (uMinus x α) = ptA := by
  apply vec2_ext <;> simp [midpoint_eq_smul_add, uZero, uMinus, ptA] <;> ring

theorem midpoint_uZero_uPlus (x α : ℝ) : midpoint ℝ (uZero x α) (uPlus x α) = ptDPlus := by
  apply vec2_ext <;> simp [midpoint_eq_smul_add, uZero, uPlus, ptDPlus] <;> ring

theorem midpoint_lMinus_lZero (x α : ℝ) : midpoint ℝ (lMinus x α) (lZero x α) = ptB := by
  apply vec2_ext <;> simp [midpoint_eq_smul_add, lMinus, lZero, ptB] <;> ring

theorem midpoint_lZero_lPlus (x α : ℝ) : midpoint ℝ (lZero x α) (lPlus x α) = ptC := by
  apply vec2_ext <;> simp [midpoint_eq_smul_add, lZero, lPlus, ptC] <;> ring

theorem inner_pointP_sub_ptA_uZero_sub_ptA {x α : ℝ} (hα : α ≠ 1) :
    ⟪pointP x α - ptA, uZero x α - ptA⟫_ℝ = 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, PiLp.sub_apply, pointP, ptA, uZero, vec2_zero, vec2_one]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  calc (2 - x - 0) * (x - 0) +
        (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) - Real.sqrt 3) *
          (α * Real.sqrt 3 - Real.sqrt 3)
      = x * (2 - x) + (Real.sqrt 3 * Real.sqrt 3) * (α - 1) * (x * (2 - x) / (3 * (1 - α))) := by
        ring
    _ = x * (2 - x) + 3 * (α - 1) * (x * (2 - x) / (3 * (1 - α))) := by rw [hsq]
    _ = 0 := by field_simp; ring

theorem inner_pointP_sub_ptDPlus_uZero_sub_ptDPlus {x α : ℝ} (hα : α ≠ 1) :
    ⟪pointP x α - ptDPlus, uZero x α - ptDPlus⟫_ℝ = 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, PiLp.sub_apply, pointP, ptDPlus, uZero, vec2_zero, vec2_one]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  calc (2 - x - 2) * (x - 2) +
        (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) - Real.sqrt 3) *
          (α * Real.sqrt 3 - Real.sqrt 3)
      = -x * (x - 2) + (Real.sqrt 3 * Real.sqrt 3) * (α - 1) * (x * (2 - x) / (3 * (1 - α))) := by
        ring
    _ = x * (2 - x) + 3 * (α - 1) * (x * (2 - x) / (3 * (1 - α))) := by rw [hsq]; ring
    _ = 0 := by field_simp; ring

theorem inner_pointP_sub_ptB_lZero_sub_ptB {x α : ℝ} (hα : α ≠ 0) :
    ⟪pointP x α - ptB, lZero x α - ptB⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, PiLp.sub_apply, pointP, ptB, lZero, vec2_zero, vec2_one]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  calc (-x - -1) * (x - -1) +
        (Real.sqrt 3 * ((x ^ 2 - 1) / (3 * α)) - 0) * (α * Real.sqrt 3 - 0)
      = (1 - x ^ 2) + (Real.sqrt 3 * Real.sqrt 3) * α * ((x ^ 2 - 1) / (3 * α)) := by ring
    _ = (1 - x ^ 2) + 3 * α * ((x ^ 2 - 1) / (3 * α)) := by rw [hsq]
    _ = 0 := by field_simp; ring

theorem inner_pointP_sub_ptC_lZero_sub_ptC {x α : ℝ} (hα : α ≠ 0) :
    ⟪pointP x α - ptC, lZero x α - ptC⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, PiLp.sub_apply, pointP, ptC, lZero, vec2_zero, vec2_one]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  calc (-x - 1) * (x - 1) +
        (Real.sqrt 3 * ((x ^ 2 - 1) / (3 * α)) - 0) * (α * Real.sqrt 3 - 0)
      = (1 - x ^ 2) + (Real.sqrt 3 * Real.sqrt 3) * α * ((x ^ 2 - 1) / (3 * α)) := by ring
    _ = (1 - x ^ 2) + 3 * α * ((x ^ 2 - 1) / (3 * α)) := by rw [hsq]
    _ = 0 := by field_simp; ring

private lemma uPlus_zero (x α : ℝ) : uPlus x α 0 = 2 + x := rfl
private lemma uPlus_one (x α : ℝ) :
    uPlus x α 1 = Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α))) := rfl
private lemma uMinus_zero (x α : ℝ) : uMinus x α 0 = -2 + x := rfl
private lemma uMinus_one (x α : ℝ) :
    uMinus x α 1 = Real.sqrt 3 * (1 - x * (2 - x) / (3 * (1 - α))) := rfl
private lemma uZero_zero (x α : ℝ) : uZero x α 0 = 2 - x := rfl
private lemma uZero_one (x α : ℝ) :
    uZero x α 1 = Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) := rfl
private lemma lPlus_zero (x α : ℝ) : lPlus x α 0 = 2 + x := rfl
private lemma lPlus_one (x α : ℝ) : lPlus x α 1 = Real.sqrt 3 * ((1 - x ^ 2) / (3 * α)) := rfl
private lemma lMinus_zero (x α : ℝ) : lMinus x α 0 = -2 + x := rfl
private lemma lMinus_one (x α : ℝ) : lMinus x α 1 = Real.sqrt 3 * ((1 - x ^ 2) / (3 * α)) := rfl
private lemma lZero_zero (x α : ℝ) : lZero x α 0 = -x := rfl
private lemma lZero_one (x α : ℝ) : lZero x α 1 = Real.sqrt 3 * ((x ^ 2 - 1) / (3 * α)) := rfl
private lemma pointP_zero (x α : ℝ) : pointP x α 0 = x := rfl
private lemma pointP_one (x α : ℝ) : pointP x α 1 = α * Real.sqrt 3 := rfl

private lemma inInteriorACM_params {x α : ℝ} (h : InInteriorACM x α) :
    0 < x ∧ x < 1 / 2 ∧ 1 / 3 + x / 3 < α ∧ α < 1 - x ∧
      1 - α ≠ 0 ∧ 0 < 1 - α ∧ 0 < α ∧ Real.sqrt 3 * Real.sqrt 3 = 3 := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  exact ⟨hx0, hx1, hα_lo, hα_hi, by linarith, by linarith, by linarith,
    by rw [← sq]; exact sq_sqrt3⟩

theorem trans_one_zero_smul_uMinus (x α : ℝ) : trans 1 0 • uMinus x α = uPlus x α := by
  apply vec2_ext <;> simp [uMinus_zero, uMinus_one, uPlus_zero, uPlus_one]; ring

theorem halfTurn_neg_one_one_smul_uZero (x α : ℝ) :
    halfTurn (-1) 1 • uZero x α = uMinus x α := by
  apply vec2_ext <;> simp [uZero_zero, uZero_one, uMinus_zero, uMinus_one] <;> ring

theorem halfTurn_zero_one_smul_uZero (x α : ℝ) :
    halfTurn 0 1 • uZero x α = uPlus x α := by
  apply vec2_ext <;> simp [uZero_zero, uZero_one, uPlus_zero, uPlus_one]; ring

theorem trans_one_zero_smul_lMinus (x α : ℝ) : trans 1 0 • lMinus x α = lPlus x α := by
  apply vec2_ext <;> simp [lMinus_zero, lMinus_one, lPlus_zero, lPlus_one]; ring

theorem halfTurn_neg_one_zero_smul_lZero (x α : ℝ) :
    halfTurn (-1) 0 • lZero x α = lMinus x α := by
  apply vec2_ext <;> simp [lZero_zero, lZero_one, lMinus_zero, lMinus_one] <;> ring

theorem halfTurn_zero_zero_smul_lZero (x α : ℝ) :
    halfTurn 0 0 • lZero x α = lPlus x α := by
  apply vec2_ext <;> simp [lZero_zero, lZero_one, lPlus_zero, lPlus_one]; ring

theorem trans_one_zero_smul_lineMap_uMinus_lMinus (x α s : ℝ) :
    trans 1 0 • AffineMap.lineMap (uMinus x α) (lMinus x α) s =
      AffineMap.lineMap (uPlus x α) (lPlus x α) s := by
  rw [smul_lineMap, trans_one_zero_smul_uMinus, trans_one_zero_smul_lMinus]

theorem dist_pointP_lineMap_uMinus_lMinus_eq (x α s : ℝ) :
    dist (pointP x α) (AffineMap.lineMap (uMinus x α) (lMinus x α) s) =
      dist (pointP x α) (AffineMap.lineMap (uPlus x α) (lPlus x α) s) := by
  have hsq : dist (pointP x α) (AffineMap.lineMap (uMinus x α) (lMinus x α) s) ^ 2 =
      dist (pointP x α) (AffineMap.lineMap (uPlus x α) (lPlus x α) s) ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, AffineMap.lineMap_apply_module',
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pointP_zero, pointP_one,
      uMinus_zero, uMinus_one, lMinus_zero, lMinus_one, uPlus_zero, uPlus_one, lPlus_zero,
      lPlus_one, Real.dist_eq, sq_abs]
    ring
  nlinarith [dist_nonneg (x := pointP x α) (y := AffineMap.lineMap (uMinus x α) (lMinus x α) s),
    dist_nonneg (x := pointP x α) (y := AffineMap.lineMap (uPlus x α) (lPlus x α) s)]

/-! ### Dirichlet Voronoi hexagon $G_P$ and minimal-geodesic uniqueness -/

/-- Closed Dirichlet Voronoi hexagon $G_P$ in Figure `\ref{figC}` bounded by the six
perpendicular bisectors between $P$ and its six adjacent `TetraGroup` images. -/
def inClosedHexagon (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x - 2 ≤ z 0 ∧
  z 0 ≤ x + 2 ∧
  0 ≤ z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
  0 ≤ (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
  0 ≤ (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α ∧
  0 ≤ (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α

/-- Open interior of the Dirichlet Voronoi hexagon $G_P$, where all six defining bisector
inequalities hold strictly. -/
def inOpenHexagon (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x - 2 < z 0 ∧
  z 0 < x + 2 ∧
  0 < z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
  0 < (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) ∧
  0 < (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α ∧
  0 < (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α

private theorem dist_sq_sub_trans_smul (x α p q : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (vec2 (x + 4 * p + 2 * q) ((α + 2 * q) * Real.sqrt 3)) ^ 2 -
      dist z (pointP x α) ^ 2 =
      4 * ((2 * p + q) * (2 * p + q + x - z 0) +
        3 * q * (q + α - z 1 * Real.sqrt 3 / 3)) := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, pointP, vec2_zero, vec2_one,
    Real.dist_eq, sq_abs]
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  calc (z 0 - (x + 4 * p + 2 * q)) ^ 2 + (z 1 - (α + 2 * q) * Real.sqrt 3) ^ 2 -
        ((z 0 - x) ^ 2 + (z 1 - α * Real.sqrt 3) ^ 2)
      = 4 * (2 * p + q) * (2 * p + q + x - z 0) +
          4 * q * (q + α) * Real.sqrt 3 ^ 2 - 4 * q * (z 1 * Real.sqrt 3) := by ring
    _ = 4 * ((2 * p + q) * (2 * p + q + x - z 0) +
          3 * q * (q + α - z 1 * Real.sqrt 3 / 3)) := by rw [hsq]; ring

private theorem dist_sq_sub_halfTurn_smul (x α p q : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (vec2 (2 + 4 * p + 2 * q - x) ((2 * q - α) * Real.sqrt 3)) ^ 2 -
      dist z (pointP x α) ^ 2 =
      4 * ((2 * p + q + 1 - x) * (2 * p + q + 1 - z 0) +
        3 * (q - α) * (q - z 1 * Real.sqrt 3 / 3)) := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, pointP, vec2_zero, vec2_one,
    Real.dist_eq, sq_abs]
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  calc (z 0 - (2 + 4 * p + 2 * q - x)) ^ 2 + (z 1 - (2 * q - α) * Real.sqrt 3) ^ 2 -
        ((z 0 - x) ^ 2 + (z 1 - α * Real.sqrt 3) ^ 2)
      = 4 * (2 * p + q + 1 - x) * (2 * p + q + 1 - z 0) +
          4 * q * (q - α) * Real.sqrt 3 ^ 2 - 4 * (q - α) * (z 1 * Real.sqrt 3) := by ring
    _ = 4 * ((2 * p + q + 1 - x) * (2 * p + q + 1 - z 0) +
          3 * (q - α) * (q - z 1 * Real.sqrt 3 / 3)) := by rw [hsq]; ring

private theorem inClosedHexagon_y_bounds {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) :
    -3 < z 1 * Real.sqrt 3 ∧ z 1 * Real.sqrt 3 < 5 ∧
      0 ≤ (1 - x ^ 2) + z 1 * Real.sqrt 3 * α ∧
      0 ≤ x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  rcases hz with ⟨hz0_lo, hz0_hi, h1, h2, h5, h6⟩
  have h1x_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have h2x_pos : 0 < 2 - x := by linarith
  have hlow_sum : 0 ≤ (1 - x ^ 2) + z 1 * Real.sqrt 3 * α := by
    have hcomb : 0 ≤ (1 - x) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
        (1 + x) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) :=
      add_nonneg (mul_nonneg h1x_pos.le h5) (mul_nonneg h1px_pos.le h6)
    linarith [show (1 - x) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
        (1 + x) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) =
        2 * ((1 - x ^ 2) + z 1 * Real.sqrt 3 * α) by ring]
  have hup_sum : 0 ≤ x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    have hcomb : 0 ≤ (2 - x) * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        x * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) :=
      add_nonneg (mul_nonneg h2x_pos.le h1) (mul_nonneg hx0.le h2)
    linarith [show (2 - x) * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
        x * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) =
        2 * (x * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) by ring]
  have hy_lo : -3 < z 1 * Real.sqrt 3 := by
    by_contra hle; push Not at hle
    have hα_pos : 0 < α := by linarith
    have hmul : z 1 * Real.sqrt 3 * α ≤ (-3) * α := mul_le_mul_of_nonneg_right hle hα_pos.le
    nlinarith
  have hy_hi : z 1 * Real.sqrt 3 < 5 := by
    by_contra hge; push Not at hge
    have h1α : 0 < 1 - α := by linarith
    have hmul : (3 - z 1 * Real.sqrt 3) * (1 - α) ≤ (-2) * (1 - α) :=
      mul_le_mul_of_nonneg_right (by linarith) h1α.le
    nlinarith
  exact ⟨hy_lo, hy_hi, hlow_sum, hup_sum⟩

private theorem neg_one_le_mul_sub_of_mem_Icc {x z₀ k : ℝ}
    (hlo : x - 2 ≤ z₀) (hhi : z₀ ≤ x + 2) : -1 ≤ (k - x) * (k - z₀) := by
  rcases le_or_gt 0 (k - x) with hu | hu
  · have h1 : (k - x) * ((k - x) - 2) ≤ (k - x) * (k - z₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hu
    nlinarith [sq_nonneg (k - x - 1)]
  · have h1 : (k - x) * ((k - x) + 2) ≤ (k - x) * (k - z₀) :=
      mul_le_mul_of_nonpos_left (by linarith) hu.le
    nlinarith [sq_nonneg (k - x + 1)]

private theorem neg_one_le_mul_add_sub_of_mem_Icc {x z₀ k : ℝ}
    (hlo : x - 2 ≤ z₀) (hhi : z₀ ≤ x + 2) : -1 ≤ k * (k + x - z₀) := by
  rcases le_or_gt 0 k with hk | hk
  · have h1 : k * (k - 2) ≤ k * (k + x - z₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hk
    nlinarith [sq_nonneg (k - 1)]
  · have h1 : k * (k + 2) ≤ k * (k + x - z₀) :=
      mul_le_mul_of_nonpos_left (by linarith) hk.le
    nlinarith [sq_nonneg (k + 1)]

private theorem dist_sq_halfTurn_neg_one_one (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (halfTurn (-1) 1 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      4 * (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) := by
  have heq : halfTurn (-1) 1 • pointP x α =
      vec2 (2 + 4 * (-1 : ℝ) + 2 * (1 : ℝ) - x) ((2 * (1 : ℝ) - α) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one] <;> ring
  rw [heq, dist_sq_sub_halfTurn_smul]; ring

private theorem dist_sq_halfTurn_zero_one (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (halfTurn 0 1 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      4 * ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) := by
  have heq : halfTurn 0 1 • pointP x α =
      vec2 (2 + 4 * (0 : ℝ) + 2 * (1 : ℝ) - x) ((2 * (1 : ℝ) - α) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one]; ring
  rw [heq, dist_sq_sub_halfTurn_smul]; ring

private theorem dist_sq_trans_neg_one_zero (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (trans (-1) 0 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      8 * (z 0 - (x - 2)) := by
  have heq : trans (-1) 0 • pointP x α =
      vec2 (x + 4 * (-1 : ℝ) + 2 * (0 : ℝ)) ((α + 2 * (0 : ℝ)) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one]
  rw [heq, dist_sq_sub_trans_smul]; ring

private theorem dist_sq_trans_one_zero (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (trans 1 0 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      8 * ((x + 2) - z 0) := by
  have heq : trans 1 0 • pointP x α =
      vec2 (x + 4 * (1 : ℝ) + 2 * (0 : ℝ)) ((α + 2 * (0 : ℝ)) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one]
  rw [heq, dist_sq_sub_trans_smul]; ring

private theorem dist_sq_halfTurn_neg_one_zero (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (halfTurn (-1) 0 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      4 * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) := by
  have heq : halfTurn (-1) 0 • pointP x α =
      vec2 (2 + 4 * (-1 : ℝ) + 2 * (0 : ℝ) - x) ((2 * (0 : ℝ) - α) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one]
  rw [heq, dist_sq_sub_halfTurn_smul]; ring

private theorem dist_sq_halfTurn_zero_zero (x α : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    dist z (halfTurn 0 0 • pointP x α) ^ 2 - dist z (pointP x α) ^ 2 =
      4 * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) := by
  have heq : halfTurn 0 0 • pointP x α =
      vec2 (2 + 4 * (0 : ℝ) + 2 * (0 : ℝ) - x) ((2 * (0 : ℝ) - α) * Real.sqrt 3) := by
    apply vec2_ext <;> simp [pointP_zero, pointP_one]
  rw [heq, dist_sq_sub_halfTurn_smul]; ring

private theorem inClosedHexagon_voronoi_strict_trans {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) {p q : ℤ}
    (hne : ¬(q = 0 ∧ (p = 0 ∨ p = -1 ∨ p = 1))) :
    0 < (2 * (p : ℝ) + q) * (2 * p + q + x - z 0) +
      3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) := by
  obtain ⟨hy_lo, hy_hi, hlow_sum, hup_sum⟩ := inClosedHexagon_y_bounds h hz
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  rcases hz with ⟨hz0_lo, hz0_hi, h1, h2, h5, h6⟩
  have h1α : 0 < 1 - α := by linarith
  have hα_pos : 0 < α := by linarith
  have h3a : 0 < 3 * α - 1 - x := by linarith
  have h1ax : 0 < 1 - α - x := by linarith
  have h1xa : 0 < 1 - x - α := by linarith
  rcases eq_or_ne q 0 with rfl | hq0
  · push Not at hne
    have hp2 : (p : ℝ) ≤ -2 ∨ 2 ≤ (p : ℝ) := by
      rcases show p ≤ -2 ∨ 2 ≤ p by omega with h' | h'
      · left; exact_mod_cast h'
      · right; exact_mod_cast h'
    push_cast
    rcases hp2 with hp2 | hp2
    · have h1m : 2 * (p : ℝ) + 0 ≤ -4 := by linarith
      have h2m : 2 * (p : ℝ) + 0 + x - z 0 ≤ -2 := by linarith
      have hmul : (-4 : ℝ) * (-2) ≤ (2 * (p : ℝ) + 0) * (2 * p + 0 + x - z 0) :=
        calc (-4 : ℝ) * (-2) ≤ (-4) * (2 * (p : ℝ) + 0 + x - z 0) := by linarith
          _ ≤ (2 * (p : ℝ) + 0) * (2 * p + 0 + x - z 0) :=
            mul_le_mul_of_nonpos_right h1m (by linarith)
      linarith
    · have h1m : 4 ≤ 2 * (p : ℝ) + 0 := by linarith
      have h2m : 2 ≤ 2 * (p : ℝ) + 0 + x - z 0 := by linarith
      have hmul : (4 : ℝ) * 2 ≤ (2 * (p : ℝ) + 0) * (2 * p + 0 + x - z 0) :=
        calc (4 : ℝ) * 2 ≤ 4 * (2 * (p : ℝ) + 0 + x - z 0) := by linarith
          _ ≤ (2 * (p : ℝ) + 0) * (2 * p + 0 + x - z 0) :=
            mul_le_mul_of_nonneg_right h1m (by linarith)
      linarith
  · rcases eq_or_ne q 1 with rfl | hq1
    · push_cast
      have hq1_bound : -1 < 3 * (1 : ℝ) * (1 + α - z 1 * Real.sqrt 3 / 3) := by linarith
      rcases show p ≤ -2 ∨ p = -1 ∨ p = 0 ∨ 1 ≤ p by omega with hp | rfl | rfl | hp
      · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
        have h1m : 2 * (p : ℝ) + 1 ≤ -3 := by linarith
        have hmul : (-3 : ℝ) * (-1) ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
          calc (-3 : ℝ) * (-1) ≤ (-3) * (2 * (p : ℝ) + 1 + x - z 0) := by linarith
            _ ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
              mul_le_mul_of_nonpos_right h1m (by linarith)
        linarith
      · push_cast
        have hpos : 0 < (z 0 - (x - 2)) * (1 - α - x) + (1 - α) * (3 * α - 1) + x * (2 - x) :=
          add_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1ax.le)
            (mul_pos h1α (by linarith))) (mul_pos hx0 (by linarith))
        have hid : (1 - α) * ((2 * (-1 : ℝ) + 1) * (2 * (-1) + 1 + x - z 0) +
            3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
            (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
            ((z 0 - (x - 2)) * (1 - α - x) + (1 - α) * (3 * α - 1) + x * (2 - x)) := by ring
        have hmul : 0 < (1 - α) * ((2 * (-1 : ℝ) + 1) * (2 * (-1) + 1 + x - z 0) +
            3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
        exact pos_of_mul_pos_right hmul h1α.le
      · push_cast
        rcases le_or_gt (z 0) (2 - x) with hz_le | hz_gt
        · have hpos : 0 < (2 - x - z 0) * (1 - α + x) + (3 * α - 1 - x) * (1 - α - x) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos h3a h1ax)
          have hid : (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
              (z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
              ((2 - x - z 0) * (1 - α + x) + (3 * α - 1 - x) * (1 - α - x)) := by ring
          have hmul : 0 < (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
          exact pos_of_mul_pos_right hmul h1α.le
        · have hpos : 0 < (z 0 - (2 - x)) * (1 + α - x) + (3 * α - 1 - x) * (1 - α - x) :=
            add_pos (mul_pos (by linarith) (by linarith)) (mul_pos h3a h1ax)
          have hid : (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) =
              ((2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) +
              ((z 0 - (2 - x)) * (1 + α - x) + (3 * α - 1 - x) * (1 - α - x)) := by ring
          have hmul : 0 < (1 - α) * ((2 * (0 : ℝ) + 1) * (2 * 0 + 1 + x - z 0) +
              3 * 1 * (1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
          exact pos_of_mul_pos_right hmul h1α.le
      · have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have h1m : 3 ≤ 2 * (p : ℝ) + 1 := by linarith
        have hmul : (3 : ℝ) * 1 ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
          calc (3 : ℝ) * 1 ≤ 3 * (2 * (p : ℝ) + 1 + x - z 0) := by linarith
            _ ≤ (2 * (p : ℝ) + 1) * (2 * p + 1 + x - z 0) :=
              mul_le_mul_of_nonneg_right h1m (by linarith)
        linarith
    · rcases eq_or_ne q (-1) with rfl | hqm1
      · push_cast
        have hqm1_bound : -3 < 3 * (-1 : ℝ) * (-1 + α - z 1 * Real.sqrt 3 / 3) := by linarith
        rcases show p ≤ -1 ∨ p = 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | rfl | hp
        · have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast hp
          have h1m : 2 * (p : ℝ) + -1 ≤ -3 := by linarith
          have hmul : (-3 : ℝ) * (-1) ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
            calc (-3 : ℝ) * (-1) ≤ (-3) * (2 * (p : ℝ) + -1 + x - z 0) := by linarith
              _ ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
                mul_le_mul_of_nonpos_right h1m (by linarith)
          linarith
        · push_cast
          rcases le_or_gt (z 0) (-x) with hz_le | hz_gt
          · have hpos : 0 < (-x - z 0) * (1 + x - α) + (3 * α - 1 - x) * (1 - x - α) :=
              add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos h3a h1xa)
            have hid : α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                ((-x - z 0) * (1 + x - α) + (3 * α - 1 - x) * (1 - x - α)) := by ring
            have hmul : 0 < α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
          · have hpos : 0 < (z 0 + x) * (1 - x + α) + (3 * α - 1 - x) * (1 - x - α) :=
              add_pos (mul_pos (by linarith) (by linarith)) (mul_pos h3a h1xa)
            have hid : α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                ((z 0 + x) * (1 - x + α) + (3 * α - 1 - x) * (1 - x - α)) := by ring
            have hmul : 0 < α * ((2 * (0 : ℝ) + -1) * (2 * 0 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
        · push_cast
          rcases le_or_gt (z 0) (-x) with hz_le | hz_gt
          · have hpos : 0 < (-x - z 0) * (1 + x + α) +
                (3 * α - 1 - x) * (1 - x - α) + 4 * α * x :=
              add_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
                (mul_pos h3a h1xa)) (by positivity)
            have hid : α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                ((-x - z 0) * (1 + x + α) + (3 * α - 1 - x) * (1 - x - α) + 4 * α * x) := by ring
            have hmul : 0 < α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
          · have hpos : 0 < (z 0 + x) * (1 - x - α) +
                (3 * α - 1 - x) * (1 - x - α) + 4 * α * x :=
              add_pos (add_pos (mul_pos (by linarith) h1xa) (mul_pos h3a h1xa)) (by positivity)
            have hid : α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) =
                ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                ((z 0 + x) * (1 - x - α) + (3 * α - 1 - x) * (1 - x - α) + 4 * α * x) := by ring
            have hmul : 0 < α * ((2 * (1 : ℝ) + -1) * (2 * 1 + -1 + x - z 0) +
                3 * (-1) * (-1 + α - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
        · have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have h1m : 3 ≤ 2 * (p : ℝ) + -1 := by linarith
          have hmul : (3 : ℝ) * 1 ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
            calc (3 : ℝ) * 1 ≤ 3 * (2 * (p : ℝ) + -1 + x - z 0) := by linarith
              _ ≤ (2 * (p : ℝ) + -1) * (2 * p + -1 + x - z 0) :=
                mul_le_mul_of_nonneg_right h1m (by linarith)
          linarith
      · have hm_bound := neg_one_le_mul_add_sub_of_mem_Icc (k := 2 * (p : ℝ) + q) hz0_lo hz0_hi
        rcases show q ≤ -3 ∨ q = -2 ∨ q = 2 ∨ 3 ≤ q by omega with hq3 | rfl | rfl | hq3'
        · have hq' : (q : ℝ) ≤ -3 := by exact_mod_cast hq3
          have hfac : 3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3 ≤ -3 := by linarith
          have hmul : (-3 : ℝ) * (-3) ≤ (q : ℝ) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) :=
            calc (-3 : ℝ) * (-3) ≤ (-3) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) := by linarith
              _ ≤ (q : ℝ) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonpos_right hq' (by linarith)
          have hid : 3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) =
              q * (3 * q + 3 * α - z 1 * Real.sqrt 3) := by ring
          linarith
        · push_cast
          have hm0 : 0 ≤ (2 * (p : ℝ) + -2) * (2 * p + -2 + x - z 0) := by
            rcases show p ≤ 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | hp
            · have hp' : (p : ℝ) ≤ 0 := by exact_mod_cast hp
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            · push_cast; ring_nf; norm_num
            · have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              exact mul_nonneg (by linarith) (by linarith)
          have hid : 3 * (-2 : ℝ) * (-2 + α - z 1 * Real.sqrt 3 / 3) =
              2 * (6 - 3 * α + z 1 * Real.sqrt 3) := by ring
          linarith
        · push_cast
          have hm0 : 0 ≤ (2 * (p : ℝ) + 2) * (2 * p + 2 + x - z 0) := by
            rcases show p ≤ -2 ∨ p = -1 ∨ 0 ≤ p by omega with hp | rfl | hp
            · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            · push_cast; ring_nf; norm_num
            · have hp' : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              exact mul_nonneg (by linarith) (by linarith)
          have hid : 3 * (2 : ℝ) * (2 + α - z 1 * Real.sqrt 3 / 3) =
              2 * (6 + 3 * α - z 1 * Real.sqrt 3) := by ring
          linarith
        · have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3'
          have hfac : 4 ≤ 3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3 := by linarith
          have hmul : (3 : ℝ) * 4 ≤ (q : ℝ) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) :=
            calc (3 : ℝ) * 4 ≤ 3 * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) := by linarith
              _ ≤ (q : ℝ) * (3 * (q : ℝ) + 3 * α - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonneg_right hq' (by linarith)
          have hid : 3 * (q : ℝ) * (q + α - z 1 * Real.sqrt 3 / 3) =
              q * (3 * q + 3 * α - z 1 * Real.sqrt 3) := by ring
          linarith

private theorem inClosedHexagon_voronoi_strict_halfTurn {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) {p q : ℤ}
    (hne : ¬((q = 0 ∨ q = 1) ∧ (p = -1 ∨ p = 0))) :
    0 < (2 * (p : ℝ) + q + 1 - x) * (2 * p + q + 1 - z 0) +
      3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) := by
  obtain ⟨hy_lo, hy_hi, hlow_sum, hup_sum⟩ := inClosedHexagon_y_bounds h hz
  rcases h with ⟨hx0, hx1, hα_lo, hα_hi⟩
  rcases hz with ⟨hz0_lo, hz0_hi, h1, h2, h5, h6⟩
  have h1α : 0 < 1 - α := by linarith
  have hα_pos : 0 < α := by linarith
  have h3a : 0 < 3 * α - 1 - x := by linarith
  have h1ax : 0 < 1 - α - x := by linarith
  have h1xa : 0 < 1 - x - α := by linarith
  have hm_bound := neg_one_le_mul_sub_of_mem_Icc (k := 2 * (p : ℝ) + q + 1) hz0_lo hz0_hi
  rcases eq_or_ne q 0 with rfl | hq0
  · have hp_cases : p ≤ -2 ∨ 1 ≤ p := by omega
    push_cast
    have hid0 : 3 * ((0 : ℝ) - α) * (0 - z 1 * Real.sqrt 3 / 3) = z 1 * Real.sqrt 3 * α := by
      ring
    rcases hp_cases with hp | hp
    · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
      have h1m : 2 * (p : ℝ) + 0 + 1 - x ≤ -3 - x := by linarith
      have h2m : 2 * (p : ℝ) + 0 + 1 - z 0 ≤ -1 - x := by linarith
      have hmul : (-3 - x) * (-1 - x) ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
        calc (-3 - x) * (-1 - x) ≤ (-3 - x) * (2 * (p : ℝ) + 0 + 1 - z 0) :=
              mul_le_mul_of_nonpos_left h2m (by linarith)
          _ ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
              mul_le_mul_of_nonpos_right h1m (by linarith)
      have hgap : 0 < 2 * (1 + x) ^ 2 := by positivity
      linarith
    · have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have h1m : 3 - x ≤ 2 * (p : ℝ) + 0 + 1 - x := by linarith
      have h2m : 1 - x ≤ 2 * (p : ℝ) + 0 + 1 - z 0 := by linarith
      have hmul : (3 - x) * (1 - x) ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
        calc (3 - x) * (1 - x) ≤ (3 - x) * (2 * (p : ℝ) + 0 + 1 - z 0) :=
              mul_le_mul_of_nonneg_left h2m (by linarith)
          _ ≤ (2 * (p : ℝ) + 0 + 1 - x) * (2 * p + 0 + 1 - z 0) :=
              mul_le_mul_of_nonneg_right h1m (by linarith)
      have hgap : 0 < 2 * (1 - x) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
      linarith
  · rcases eq_or_ne q 1 with rfl | hq1
    · have hp_cases : p ≤ -2 ∨ 1 ≤ p := by omega
      push_cast
      have hid1 : 3 * ((1 : ℝ) - α) * (1 - z 1 * Real.sqrt 3 / 3) =
          (3 - z 1 * Real.sqrt 3) * (1 - α) := by ring
      rcases hp_cases with hp | hp
      · have hp' : (p : ℝ) ≤ -2 := by exact_mod_cast hp
        have h1m : 2 * (p : ℝ) + 1 + 1 - x ≤ -2 - x := by linarith
        have h2m : 2 * (p : ℝ) + 1 + 1 - z 0 ≤ -x := by linarith
        have hmul : (-2 - x) * (-x) ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
          calc (-2 - x) * (-x) ≤ (-2 - x) * (2 * (p : ℝ) + 1 + 1 - z 0) :=
                mul_le_mul_of_nonpos_left h2m (by linarith)
            _ ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
                mul_le_mul_of_nonpos_right h1m (by linarith)
        have hgap : 0 < 2 * x ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hx0)
        linarith
      · have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have h1m : 4 - x ≤ 2 * (p : ℝ) + 1 + 1 - x := by linarith
        have h2m : 2 - x ≤ 2 * (p : ℝ) + 1 + 1 - z 0 := by linarith
        have hmul : (4 - x) * (2 - x) ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
          calc (4 - x) * (2 - x) ≤ (4 - x) * (2 * (p : ℝ) + 1 + 1 - z 0) :=
                mul_le_mul_of_nonneg_left h2m (by linarith)
            _ ≤ (2 * (p : ℝ) + 1 + 1 - x) * (2 * p + 1 + 1 - z 0) :=
                mul_le_mul_of_nonneg_right h1m (by linarith)
        have hgap : 0 < 2 * (2 - x) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
        linarith
    · rcases eq_or_ne q (-1) with rfl | hqm1
      · push_cast
        have hy_a : 0 < 3 * α + z 1 * Real.sqrt 3 * α := by
          have hxsq : 0 ≤ x * (1 + x) := by positivity
          have : x ^ 2 = x * (1 + x) - x := by ring
          linarith
        have hsec : 0 < 3 * ((-1 : ℝ) - α) * (-1 - z 1 * Real.sqrt 3 / 3) := by
          have hid : α * (3 * ((-1 : ℝ) - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
              (1 + α) * (3 * α + z 1 * Real.sqrt 3 * α) := by ring
          have hmul : 0 < α * (3 * ((-1 : ℝ) - α) * (-1 - z 1 * Real.sqrt 3 / 3)) := by
            rw [hid]; exact mul_pos (by linarith) hy_a
          exact pos_of_mul_pos_right hmul hα_pos.le
        rcases show p ≤ -1 ∨ p = 0 ∨ p = 1 ∨ 2 ≤ p by omega with hp | rfl | rfl | hp
        · have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast hp
          have h1p : 0 < (2 * (p : ℝ) + -1 + 1 - x) * (2 * p + -1 + 1 - z 0) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          exact add_pos h1p hsec
        · push_cast
          rcases le_or_gt (z 0) 0 with hz_le | hz_gt
          · have hfac : 0 < (1 + α) * (1 + x) - α * x := by
              have : (1 + α) * (1 + x) - α * x = 1 + α + x := by ring
              linarith
            have hpos : 0 < (-z 0) * ((1 + α) * (1 + x) - α * x) +
                (1 + α) * (3 * α - 1 - x) :=
              add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hfac.le)
                (mul_pos (by linarith) h3a)
            have h1p5 : 0 ≤ (1 + α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) :=
              mul_nonneg (by linarith) h5
            have hid : α * ((2 * (0 : ℝ) + -1 + 1 - x) * (2 * 0 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
                (1 + α) * ((z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) +
                ((-z 0) * ((1 + α) * (1 + x) - α * x) + (1 + α) * (3 * α - 1 - x)) := by ring
            have hmul : 0 < α * ((2 * (0 : ℝ) + -1 + 1 - x) * (2 * 0 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
          · have hxz : 0 < (2 * (0 : ℝ) + -1 + 1 - x) * (2 * 0 + -1 + 1 - z 0) :=
              mul_pos_of_neg_of_neg (by linarith) (by linarith)
            exact add_pos hxz hsec
        · push_cast
          rcases le_or_gt (z 0) 2 with hz_le | hz_gt
          · have h2x : 0 ≤ (2 * (1 : ℝ) + -1 + 1 - x) * (2 * 1 + -1 + 1 - z 0) :=
              mul_nonneg (by linarith) (by linarith)
            exact add_pos_of_nonneg_of_pos h2x hsec
          · have hpos : 0 < (z 0 - 2) * (1 - α - x) + (1 + α) * (3 * α + 1 - x) :=
              add_pos (mul_pos (by linarith) h1ax) (mul_pos (by linarith) (by linarith))
            have h1p6 : 0 ≤ (1 + α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) :=
              mul_nonneg (by linarith) h6
            have hid : α * ((2 * (1 : ℝ) + -1 + 1 - x) * (2 * 1 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) =
                (1 + α) * ((1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) +
                ((z 0 - 2) * (1 - α - x) + (1 + α) * (3 * α + 1 - x)) := by ring
            have hmul : 0 < α * ((2 * (1 : ℝ) + -1 + 1 - x) * (2 * 1 + -1 + 1 - z 0) +
                3 * (-1 - α) * (-1 - z 1 * Real.sqrt 3 / 3)) := by rw [hid]; linarith
            exact pos_of_mul_pos_right hmul hα_pos.le
        · have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have h1p : 0 < (2 * (p : ℝ) + -1 + 1 - x) * (2 * p + -1 + 1 - z 0) :=
            mul_pos (by linarith) (by linarith)
          exact add_pos h1p hsec
      · rcases show q ≤ -2 ∨ q = 2 ∨ 3 ≤ q by omega with hq2 | rfl | hq3
        · have hq' : (q : ℝ) ≤ -2 := by exact_mod_cast hq2
          have hfac1 : (q : ℝ) - α ≤ -7 / 3 := by linarith
          have hfac2 : 3 * (q : ℝ) - z 1 * Real.sqrt 3 ≤ -3 := by linarith
          have hmul : (-7 / 3 : ℝ) * (-3) ≤ ((q : ℝ) - α) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) :=
            calc (-7 / 3 : ℝ) * (-3) ≤ (-7 / 3) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) := by linarith
              _ ≤ ((q : ℝ) - α) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonpos_right hfac1 (by linarith)
          have hid : 3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) =
              (q - α) * (3 * q - z 1 * Real.sqrt 3) := by ring
          linarith
        · push_cast
          have hpos : 0 < (2 - α) * (1 - x - α) * (1 - x + α) + (1 - α) ^ 2 * (3 - α) :=
            add_pos (mul_pos (mul_pos (by linarith) h1xa) (by linarith))
              (mul_pos (sq_pos_of_pos h1α) (by linarith))
          have hstep : (1 - α) < (2 - α) * (3 * (1 - α) - x * (2 - x)) := by
            have hid : (2 - α) * (3 * (1 - α) - x * (2 - x)) - (1 - α) =
                (2 - α) * (1 - x - α) * (1 - x + α) + (1 - α) ^ 2 * (3 - α) := by ring
            linarith
          have hy3 : -x * (2 - x) ≤ (3 - z 1 * Real.sqrt 3) * (1 - α) := by linarith
          have h2a_pos : 0 < 2 - α := by linarith
          have hmul : (2 - α) * (3 * (1 - α) - x * (2 - x)) ≤
              (2 - α) * (3 * (1 - α) + (3 - z 1 * Real.sqrt 3) * (1 - α)) :=
            mul_le_mul_of_nonneg_left (by linarith) h2a_pos.le
          have hid : (1 - α) * (3 * (2 - α) * (2 - z 1 * Real.sqrt 3 / 3)) =
              (2 - α) * (3 * (1 - α) + (3 - z 1 * Real.sqrt 3) * (1 - α)) := by ring
          have hid2 : -(1 - α) ≤
              (1 - α) * ((2 * (p : ℝ) + 2 + 1 - x) * (2 * p + 2 + 1 - z 0)) := by
            have hbound : -1 ≤ (2 * (p : ℝ) + 2 + 1 - x) * (2 * p + 2 + 1 - z 0) := by
              simpa [add_assoc] using hm_bound
            simpa [mul_neg_one] using mul_le_mul_of_nonneg_left hbound h1α.le
          have hpos_rhs : 0 < (1 - α) * ((2 * (p : ℝ) + 2 + 1 - x) * (2 * p + 2 + 1 - z 0) +
              3 * (2 - α) * (2 - z 1 * Real.sqrt 3 / 3)) := by
            rw [mul_add]; linarith
          exact pos_of_mul_pos_right hpos_rhs h1α.le
        · have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
          have hfac1 : (2 : ℝ) ≤ (q : ℝ) - α := by linarith
          have hfac2 : 4 ≤ 3 * (q : ℝ) - z 1 * Real.sqrt 3 := by linarith
          have hmul : (2 : ℝ) * 4 ≤ ((q : ℝ) - α) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) :=
            calc (2 : ℝ) * 4 ≤ 2 * (3 * (q : ℝ) - z 1 * Real.sqrt 3) := by linarith
              _ ≤ ((q : ℝ) - α) * (3 * (q : ℝ) - z 1 * Real.sqrt 3) :=
                mul_le_mul_of_nonneg_right hfac1 (by linarith)
          have hid : 3 * ((q : ℝ) - α) * (q - z 1 * Real.sqrt 3 / 3) =
              (q - α) * (3 * q - z 1 * Real.sqrt 3) := by ring
          linarith

private theorem inClosedHexagon_voronoi {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) (g : TetraGroup) :
    dist z (pointP x α) ≤ dist z (g • pointP x α) ∧
      (dist z (g • pointP x α) = dist z (pointP x α) →
        g = 1 ∨ g = halfTurn (-1) 1 ∨ g = halfTurn 0 1 ∨
        g = trans (-1) 0 ∨ g = trans 1 0 ∨ g = halfTurn (-1) 0 ∨ g = halfTurn 0 0) := by
  suffices hsq : dist z (pointP x α) ^ 2 ≤ dist z (g • pointP x α) ^ 2 ∧
      (dist z (g • pointP x α) ^ 2 ≤ dist z (pointP x α) ^ 2 →
        g = 1 ∨ g = halfTurn (-1) 1 ∨ g = halfTurn 0 1 ∨
        g = trans (-1) 0 ∨ g = trans 1 0 ∨ g = halfTurn (-1) 0 ∨ g = halfTurn 0 0) by
    refine ⟨?_, fun heq ↦ hsq.2 (by rw [heq])⟩
    nlinarith [dist_nonneg (x := z) (y := pointP x α), dist_nonneg (x := z) (y := g • pointP x α)]
  cases hrot : g.rot
  · by_cases hcase : g.q = 0 ∧ (g.p = 0 ∨ g.p = -1 ∨ g.p = 1)
    · rcases hcase with ⟨hq0, hp0 | hpm1 | hp1⟩
      · have hg1 : g = 1 := by ext <;> simp [hp0, hq0, hrot]
        rw [hg1, one_smul]; exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
      · have hg3 : g = trans (-1) 0 := by ext <;> simp [hpm1, hq0, hrot]
        rw [hg3]; have hdiff := dist_sq_trans_neg_one_zero x α z
        exact ⟨by linarith [hz.1], fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · have hg4 : g = trans 1 0 := by ext <;> simp [hp1, hq0, hrot]
        rw [hg4]; have hdiff := dist_sq_trans_one_zero x α z
        exact ⟨by linarith [hz.2.1], fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · have hgt := inClosedHexagon_voronoi_strict_trans h hz hcase
      have hg_eq : g • pointP x α =
          vec2 (x + 4 * (g.p : ℝ) + 2 * (g.q : ℝ)) ((α + 2 * (g.q : ℝ)) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, pointP_zero, pointP_one] <;> ring
      rw [hg_eq]
      have hdiff := dist_sq_sub_trans_smul x α g.p g.q z
      exact ⟨by linarith, fun hle ↦ by exfalso; linarith⟩
  · by_cases hcase : (g.q = 0 ∨ g.q = 1) ∧ (g.p = -1 ∨ g.p = 0)
    · rcases hcase with ⟨hq0 | hq1, hpm1 | hp0⟩
      · have hg5 : g = halfTurn (-1) 0 := by ext <;> simp [hpm1, hq0, hrot]
        rw [hg5]; have hdiff := dist_sq_halfTurn_neg_one_zero x α z
        exact ⟨by linarith [hz.2.2.2.2.1],
          fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
      · have hg6 : g = halfTurn 0 0 := by ext <;> simp [hp0, hq0, hrot]
        rw [hg6]; have hdiff := dist_sq_halfTurn_zero_zero x α z
        exact ⟨by linarith [hz.2.2.2.2.2],
          fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
      · have hg1 : g = halfTurn (-1) 1 := by ext <;> simp [hpm1, hq1, hrot]
        rw [hg1]; have hdiff := dist_sq_halfTurn_neg_one_one x α z
        exact ⟨by linarith [hz.2.2.1], fun _ ↦ Or.inr (Or.inl rfl)⟩
      · have hg2 : g = halfTurn 0 1 := by ext <;> simp [hp0, hq1, hrot]
        rw [hg2]; have hdiff := dist_sq_halfTurn_zero_one x α z
        exact ⟨by linarith [hz.2.2.2.1], fun _ ↦ Or.inr (Or.inr (Or.inl rfl))⟩
    · have hgt := inClosedHexagon_voronoi_strict_halfTurn h hz hcase
      have hg_eq : g • pointP x α =
          vec2 (2 + 4 * (g.p : ℝ) + 2 * (g.q : ℝ) - x) ((2 * (g.q : ℝ) - α) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, pointP_zero, pointP_one] <;> ring
      rw [hg_eq]
      have hdiff := dist_sq_sub_halfTurn_smul x α g.p g.q z
      exact ⟨by linarith, fun hle ↦ by exfalso; linarith⟩

/-- For every point $z$ in the closed Dirichlet hexagon $G_P$, the Euclidean distance `dist P z`
equals the orbifold distance between their projections in `TetraOrbifold`. -/
theorem dist_pointP_eq_of_inClosedHexagon {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) :
    dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z⟧ = dist (pointP x α) z := by
  rw [tetraOrbifold_dist_eq_orbitDist]
  refine le_antisymm (MulAction.orbitDist_mk_le_dist (pointP x α) z) ?_
  obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist (pointP x α) z
  rw [← hg, dist_comm (g • pointP x α) z, dist_comm (pointP x α) z]
  exact (inClosedHexagon_voronoi h hz g).1

theorem inOpenHexagon_inClosedHexagon {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : inOpenHexagon x α z) : inClosedHexagon x α z :=
  ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le, hz.2.2.2.2.2.le⟩

private theorem classify_geodesicPaths_from_nonVertex {x₀ y₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : C(I, TetraOrbifold)} (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦x₀⟧ : TetraOrbifold)) (hγ1 : γ 1 = (⟦y₀⟧ : TetraOrbifold)) :
    ∃ g : TetraGroup,
      dist x₀ (g • y₀) = dist (⟦x₀⟧ : TetraOrbifold) ⟦y₀⟧ ∧
      γ = lineMapPath x₀ (g • y₀) := by
  obtain ⟨x', y', hx', hy', hd', hline'⟩ := exists_lineMap_of_mem_geodesicPaths hγ
  obtain ⟨g₁, hg₁⟩ := Quotient.exact (hγ0.symm.trans hx')
  have hx'eq : g₁ • x' = x₀ := by simpa using hg₁
  have hy'_mk : (⟦g₁ • y'⟧ : TetraOrbifold) = ⟦y₀⟧ := by
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq, ← hy', hγ1]
  obtain ⟨g, hg⟩ := Quotient.exact hy'_mk
  have hy'eq : g • y₀ = g₁ • y' := by simpa using hg
  refine ⟨g, ?_, ?_⟩
  · calc dist x₀ (g • y₀) = dist (g₁ • x') (g₁ • y') := by rw [hx'eq, hy'eq]
      _ = dist x' y' := dist_smul g₁ x' y'
      _ = dist (γ 0) (γ 1) := hd'
      _ = dist (⟦x₀⟧ : TetraOrbifold) ⟦y₀⟧ := by rw [hγ0, hγ1]
  · ext t; rw [hline' t]
    change (⟦AffineMap.lineMap x' y' (t : ℝ)⟧ : TetraOrbifold) =
      ⟦AffineMap.lineMap x₀ (g • y₀) (t : ℝ)⟧
    rw [← hx'eq, hy'eq, ← smul_lineMap]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm

private theorem pointP_voronoi_eq_cases {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hcl : inClosedHexagon x α z)
    {γ : C(I, TetraOrbifold)} (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold)) (hγ1 : γ 1 = (⟦z⟧ : TetraOrbifold)) :
    ∃ g : TetraGroup,
      dist z (g⁻¹ • pointP x α) = dist z (pointP x α) ∧
      γ = lineMapPath (pointP x α) (g • z) ∧
      (g⁻¹ = 1 ∨ g⁻¹ = halfTurn (-1) 1 ∨ g⁻¹ = halfTurn 0 1 ∨
        g⁻¹ = trans (-1) 0 ∨ g⁻¹ = trans 1 0 ∨
        g⁻¹ = halfTurn (-1) 0 ∨ g⁻¹ = halfTurn 0 0) := by
  obtain ⟨g, hgd, hgp⟩ :=
    classify_geodesicPaths_from_nonVertex hγ hγ0 hγ1
  have hdist := dist_pointP_eq_of_inClosedHexagon h hcl
  have hd_eq : dist z (g⁻¹ • pointP x α) = dist z (pointP x α) := by
    calc dist z (g⁻¹ • pointP x α) = dist (g • z) (g • (g⁻¹ • pointP x α)) :=
          (dist_smul g _ _).symm
      _ = dist (g • z) (pointP x α) := by rw [smul_inv_smul]
      _ = dist (pointP x α) (g • z) := dist_comm _ _
      _ = dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z⟧ := hgd
      _ = dist z (pointP x α) := by rw [hdist, dist_comm]
  exact ⟨g, hd_eq, hgp, (inClosedHexagon_voronoi h hcl g⁻¹).2 hd_eq⟩

private theorem not_dist_eq_halfTurn_neg_one_one {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = halfTurn (-1) 1) (hz : 0 < z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α)) :
    False := by
  have hsq : dist z (halfTurn (-1) 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_halfTurn_neg_one_one x α z
  linarith

private theorem not_dist_eq_halfTurn_zero_one {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = halfTurn 0 1) (hz : 0 < (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α)) :
    False := by
  have hsq : dist z (halfTurn 0 1 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_halfTurn_zero_one x α z
  linarith

private theorem not_dist_eq_trans_neg_one_zero {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = trans (-1) 0) (hz : x - 2 < z 0) : False := by
  have hsq : dist z (trans (-1) 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_trans_neg_one_zero x α z
  linarith

private theorem not_dist_eq_trans_one_zero {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = trans 1 0) (hz : z 0 < x + 2) : False := by
  have hsq : dist z (trans 1 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_trans_one_zero x α z
  linarith

private theorem not_dist_eq_halfTurn_neg_one_zero {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = halfTurn (-1) 0) (hz : 0 < (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α) :
    False := by
  have hsq : dist z (halfTurn (-1) 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_halfTurn_neg_one_zero x α z
  linarith

private theorem not_dist_eq_halfTurn_zero_zero {x α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {g : TetraGroup} (hd : dist z (g⁻¹ • pointP x α) = dist z (pointP x α))
    (hg : g⁻¹ = halfTurn 0 0) (hz : 0 < (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α) :
    False := by
  have hsq : dist z (halfTurn 0 0 • pointP x α) ^ 2 = dist z (pointP x α) ^ 2 := by
    rw [← hg, hd]
  have hdiff := dist_sq_halfTurn_zero_zero x α z
  linarith

/-- Every point $z$ in the open Dirichlet hexagon $G_P^\circ$ is joined to $P$ by a **unique**
minimal geodesic in `TetraOrbifold`, namely the projected Euclidean line segment `lineMapPath P z`.
-/
theorem unique_geodesicPath_of_inOpenHexagon {x α : ℝ} (h : InInteriorACM x α)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : inOpenHexagon x α z) :
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = (⟦pointP x α⟧ : TetraOrbifold) ∧ γ 1 = ⟦z⟧ := by
  have hcl := inOpenHexagon_inClosedHexagon hz
  have hdist := dist_pointP_eq_of_inClosedHexagon h hcl
  refine ⟨lineMapPath (pointP x α) z,
    ⟨lineMap_mem_geodesicPaths_of_dist_eq hdist.symm, lineMapPath_zero _ _, lineMapPath_one _ _⟩,
    fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
  obtain ⟨g, hd_eq, hgp, hg_cases⟩ := pointP_voronoi_eq_cases h hcl hγ hγ0 hγ1
  rcases hg_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · simpa [inv_eq_one.mp h0] using hgp
  · exact (not_dist_eq_halfTurn_neg_one_one hd_eq h1 hz.2.2.1).elim
  · exact (not_dist_eq_halfTurn_zero_one hd_eq h2 hz.2.2.2.1).elim
  · exact (not_dist_eq_trans_neg_one_zero hd_eq h3 hz.1).elim
  · exact (not_dist_eq_trans_one_zero hd_eq h4 hz.2.1).elim
  · exact (not_dist_eq_halfTurn_neg_one_zero hd_eq h5 hz.2.2.2.2.1).elim
  · exact (not_dist_eq_halfTurn_zero_zero hd_eq h6 hz.2.2.2.2.2).elim

/-! ### Exact minimal-geodesic classifications on the expanded cut locus and at $(M, B_0)$ -/

/-- For $P \in \triangle_{\mathrm{int}}$, the multiplicity-3 cut point
$U(P) = \llbracket U_0(P) \rrbracket$ admits **exactly three** minimal geodesics from
$\llbracket P \rrbracket$, corresponding to $U_0(P)$ (`up`), $U_+(P)$ (`right`), and
$U_-(P)$ (`left`). -/
theorem three_geodesicPaths_at_uZero {x α : ℝ} (h : InInteriorACM x α)
    {γ : C(I, TetraOrbifold)} (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold)) (hγ1 : γ 1 = (⟦uZero x α⟧ : TetraOrbifold)) :
    γ = lineMapPath (pointP x α) (uZero x α) ∨
    γ = lineMapPath (pointP x α) (uPlus x α) ∨
    γ = lineMapPath (pointP x α) (uMinus x α) := by
  obtain ⟨hx0, hx1, hα_lo, hα_hi, h1α, h1α_pos, hα_pos, hsq⟩ := inInteriorACM_params h
  have hpos_q : 0 < x * (2 - x) / (3 * (1 - α)) := div_pos (by nlinarith) (by linarith)
  have hterm : Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 =
      3 * (1 + x * (2 - x) / (3 * (1 - α))) := by
    calc Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3
        = (Real.sqrt 3 * Real.sqrt 3) * (1 + x * (2 - x) / (3 * (1 - α))) := by ring
      _ = 3 * (1 + x * (2 - x) / (3 * (1 - α))) := by rw [hsq]
  have hid1 : uZero x α 0 * x + (3 - uZero x α 1 * Real.sqrt 3) * (1 - α) = 0 := by
    simp only [uZero_zero, uZero_one]; rw [hterm]; field_simp; ring
  have hid2 : (2 - uZero x α 0) * (2 - x) + (3 - uZero x α 1 * Real.sqrt 3) * (1 - α) = 0 := by
    simp only [uZero_zero, uZero_one]; rw [hterm]; field_simp; ring
  have hid3 : 0 < (uZero x α 0 + 1) * (1 + x) + uZero x α 1 * Real.sqrt 3 * α := by
    simp only [uZero_zero, uZero_one]
    have hmul : Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 * α =
        3 * α * (1 + x * (2 - x) / (3 * (1 - α))) := by
      calc Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 * α
          = (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3) * α := by ring
        _ = 3 * (1 + x * (2 - x) / (3 * (1 - α))) * α := by rw [hterm]
        _ = 3 * α * (1 + x * (2 - x) / (3 * (1 - α))) := by ring
    rw [hmul]; nlinarith
  have hid4 : 0 < (1 - uZero x α 0) * (1 - x) + uZero x α 1 * Real.sqrt 3 * α := by
    simp only [uZero_zero, uZero_one]
    have hmul : Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 * α =
        3 * α * (1 + x * (2 - x) / (3 * (1 - α))) := by
      calc Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3 * α
          = (Real.sqrt 3 * (1 + x * (2 - x) / (3 * (1 - α))) * Real.sqrt 3) * α := by ring
        _ = 3 * (1 + x * (2 - x) / (3 * (1 - α))) * α := by rw [hterm]
        _ = 3 * α * (1 + x * (2 - x) / (3 * (1 - α))) := by ring
    rw [hmul]; nlinarith
  have hcl : inClosedHexagon x α (uZero x α) := by
    refine ⟨?_, ?_, hid1.ge, hid2.ge, hid3.le, hid4.le⟩ <;> simp only [uZero_zero] <;> linarith
  obtain ⟨g, hd_eq, hgp, hg_cases⟩ := pointP_voronoi_eq_cases h hcl hγ hγ0 hγ1
  rcases hg_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · left; simpa [inv_eq_one.mp h0] using hgp
  · have hg1 : g = halfTurn (-1) 1 := by rw [← inv_inv g, h1, inv_halfTurn]
    right; right; rwa [hg1, halfTurn_neg_one_one_smul_uZero] at hgp
  · have hg2 : g = halfTurn 0 1 := by rw [← inv_inv g, h2, inv_halfTurn]
    right; left; rwa [hg2, halfTurn_zero_one_smul_uZero] at hgp
  · exact (not_dist_eq_trans_neg_one_zero hd_eq h3 (by simp only [uZero_zero]; linarith)).elim
  · exact (not_dist_eq_trans_one_zero hd_eq h4 (by simp only [uZero_zero]; linarith)).elim
  · exact (not_dist_eq_halfTurn_neg_one_zero hd_eq h5 hid3).elim
  · exact (not_dist_eq_halfTurn_zero_zero hd_eq h6 hid4).elim

/-- On the open cut-locus segment $(d_+, U_+(P))$ ($s \in (0, 1)$), every minimal geodesic from
$\llbracket P \rrbracket$ goes either `right` (toward $d_+ U_+$) or `up` (toward $d_+ U_0$). -/
theorem two_geodesicPaths_on_open_dPlus_uPlus {x α s : ℝ} (h : InInteriorACM x α)
    (hs0 : 0 < s) (hs1 : s < 1) {γ : C(I, TetraOrbifold)}
    (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold))
    (hγ1 : γ 1 = (⟦AffineMap.lineMap ptDPlus (uPlus x α) s⟧ : TetraOrbifold)) :
    γ = lineMapPath (pointP x α) (AffineMap.lineMap ptDPlus (uPlus x α) s) ∨
    γ = lineMapPath (pointP x α) (AffineMap.lineMap ptDPlus (uZero x α) s) := by
  let z := AffineMap.lineMap ptDPlus (uPlus x α) s
  obtain ⟨hx0, hx1, hα_lo, hα_hi, h1α, h1α_pos, hα_pos, hsq⟩ := inInteriorACM_params h
  have hz0_eq : z 0 = 2 + s * x := by
    simp [z, AffineMap.lineMap_apply_module', ptDPlus, uPlus_zero]; ring
  have hz1_eq : z 1 = Real.sqrt 3 * (1 - s * (x * (2 - x) / (3 * (1 - α)))) := by
    simp [z, AffineMap.lineMap_apply_module', ptDPlus, uPlus_one]; ring
  have hpos_q : 0 < x * (2 - x) / (3 * (1 - α)) := div_pos (by nlinarith) (by linarith)
  have hq_lt : x * (2 - x) / (3 * (1 - α)) < 2 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hz1_sqrt : z 1 * Real.sqrt 3 = 3 * (1 - s * (x * (2 - x) / (3 * (1 - α)))) := by
    rw [hz1_eq]
    calc Real.sqrt 3 * (1 - s * (x * (2 - x) / (3 * (1 - α)))) * Real.sqrt 3
        = (Real.sqrt 3 * Real.sqrt 3) * (1 - s * (x * (2 - x) / (3 * (1 - α)))) := by ring
      _ = 3 * (1 - s * (x * (2 - x) / (3 * (1 - α)))) := by rw [hsq]
  have hid1 : 0 < z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    rw [hz0_eq, hz1_sqrt]
    have hid : (2 + s * x) * x + (3 - 3 * (1 - s * (x * (2 - x) / (3 * (1 - α))))) * (1 - α) =
        2 * x * (1 + s) := by field_simp; ring
    have hpos : 0 < 1 + s := by linarith
    rw [hid]; positivity
  have hid2 : (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 := by
    rw [hz0_eq, hz1_sqrt]; field_simp; ring
  have hid3 : 0 < (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]
    have h1 : s * (x * (2 - x) / (3 * (1 - α))) < 1 := by nlinarith
    have : 0 < 3 * α * (1 - s * (x * (2 - x) / (3 * (1 - α)))) := by nlinarith
    have : 0 < (2 + s * x + 1) * (1 + x) := by positivity
    linarith
  have hid4 : 0 < (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]
    have hid_eq : (1 - α) * ((1 - (2 + s * x)) * (1 - x) +
        3 * (1 - s * (x * (2 - x) / (3 * (1 - α)))) * α) =
        (1 - s) * ((1 - α) * (3 * α - 1 + x)) + s * ((3 * α - 1 - x) * (1 - α - x)) := by
      field_simp; ring
    have hterm1 : 0 ≤ (1 - s) * ((1 - α) * (3 * α - 1 + x)) :=
      mul_nonneg (by linarith) (mul_nonneg h1α_pos.le (by linarith))
    have hterm2 : 0 < s * ((3 * α - 1 - x) * (1 - α - x)) :=
      mul_pos hs0 (mul_pos (by linarith) (by linarith))
    nlinarith
  have hcl : inClosedHexagon x α z := by
    refine ⟨?_, ?_, hid1.le, hid2.ge, hid3.le, hid4.le⟩ <;> rw [hz0_eq] <;> nlinarith
  obtain ⟨g, hd_eq, hgp, hg_cases⟩ := pointP_voronoi_eq_cases h hcl hγ hγ0 hγ1
  rcases hg_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · left; simpa [inv_eq_one.mp h0, z] using hgp
  · exact (not_dist_eq_halfTurn_neg_one_one hd_eq h1 hid1).elim
  · have hg2 : g = halfTurn 0 1 := by rw [← inv_inv g, h2, inv_halfTurn]
    have hgz : g • z = AffineMap.lineMap ptDPlus (uZero x α) s := by
      rw [hg2]; apply vec2_ext <;>
        simp [z, AffineMap.lineMap_apply_module', ptDPlus, uPlus_zero, uPlus_one,
          uZero_zero, uZero_one] <;> ring
    right; rw [hgp, ← hgz]
  · exact (not_dist_eq_trans_neg_one_zero hd_eq h3 (by rw [hz0_eq]; nlinarith)).elim
  · exact (not_dist_eq_trans_one_zero hd_eq h4 (by rw [hz0_eq]; nlinarith)).elim
  · exact (not_dist_eq_halfTurn_neg_one_zero hd_eq h5 hid3).elim
  · exact (not_dist_eq_halfTurn_zero_zero hd_eq h6 hid4).elim

/-- On the open cut-locus segment $(a, U_0(P))$ ($s \in (0, 1)$), every minimal geodesic from
$\llbracket P \rrbracket$ goes either `up` (toward $a U_0$) or `left` (toward $a U_-$). -/
theorem two_geodesicPaths_on_open_a_uZero {x α s : ℝ} (h : InInteriorACM x α)
    (hs0 : 0 < s) (hs1 : s < 1) {γ : C(I, TetraOrbifold)}
    (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold))
    (hγ1 : γ 1 = (⟦AffineMap.lineMap ptA (uZero x α) s⟧ : TetraOrbifold)) :
    γ = lineMapPath (pointP x α) (AffineMap.lineMap ptA (uZero x α) s) ∨
    γ = lineMapPath (pointP x α) (AffineMap.lineMap ptA (uMinus x α) s) := by
  let z := AffineMap.lineMap ptA (uZero x α) s
  obtain ⟨hx0, hx1, hα_lo, hα_hi, h1α, h1α_pos, hα_pos, hsq⟩ := inInteriorACM_params h
  have hz0_eq : z 0 = s * (2 - x) := by
    simp [z, AffineMap.lineMap_apply_module', ptA, uZero_zero]
  have hz1_eq : z 1 = Real.sqrt 3 * (1 + s * (x * (2 - x) / (3 * (1 - α)))) := by
    simp [z, AffineMap.lineMap_apply_module', ptA, uZero_one]; ring
  have hpos_q : 0 < x * (2 - x) / (3 * (1 - α)) := div_pos (by nlinarith) (by linarith)
  have hz1_sqrt : z 1 * Real.sqrt 3 = 3 * (1 + s * (x * (2 - x) / (3 * (1 - α)))) := by
    rw [hz1_eq]
    calc Real.sqrt 3 * (1 + s * (x * (2 - x) / (3 * (1 - α)))) * Real.sqrt 3
        = (Real.sqrt 3 * Real.sqrt 3) * (1 + s * (x * (2 - x) / (3 * (1 - α)))) := by ring
      _ = 3 * (1 + s * (x * (2 - x) / (3 * (1 - α)))) := by rw [hsq]
  have hid1 : z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) = 0 := by
    rw [hz0_eq, hz1_sqrt]; field_simp; ring
  have hid2 : 0 < (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    rw [hz0_eq, hz1_sqrt]
    have hid : (2 - s * (2 - x)) * (2 - x) +
        (3 - 3 * (1 + s * (x * (2 - x) / (3 * (1 - α))))) * (1 - α) =
        2 * (2 - x) * (1 - s) := by field_simp; ring
    rw [hid]; exact mul_pos (by linarith) (sub_pos.mpr hs1)
  have hid3 : 0 < (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]; nlinarith
  have hid4 : 0 < (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]; nlinarith
  have hcl : inClosedHexagon x α z := by
    refine ⟨?_, ?_, hid1.ge, hid2.le, hid3.le, hid4.le⟩ <;> rw [hz0_eq] <;> nlinarith
  obtain ⟨g, hd_eq, hgp, hg_cases⟩ := pointP_voronoi_eq_cases h hcl hγ hγ0 hγ1
  rcases hg_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · left; simpa [inv_eq_one.mp h0, z] using hgp
  · have hg1 : g = halfTurn (-1) 1 := by rw [← inv_inv g, h1, inv_halfTurn]
    have hgz : g • z = AffineMap.lineMap ptA (uMinus x α) s := by
      rw [hg1]; apply vec2_ext <;>
        simp [z, AffineMap.lineMap_apply_module', ptA, uZero_zero, uZero_one,
          uMinus_zero, uMinus_one] <;> ring
    right; rw [hgp, ← hgz]
  · exact (not_dist_eq_halfTurn_zero_one hd_eq h2 hid2).elim
  · exact (not_dist_eq_trans_neg_one_zero hd_eq h3 (by rw [hz0_eq]; nlinarith)).elim
  · exact (not_dist_eq_trans_one_zero hd_eq h4 (by rw [hz0_eq]; nlinarith)).elim
  · exact (not_dist_eq_halfTurn_neg_one_zero hd_eq h5 hid3).elim
  · exact (not_dist_eq_halfTurn_zero_zero hd_eq h6 hid4).elim

/-- On the open vertical cut-locus segment $(U_+(P), L_+(P))$ ($s \in (0, 1)$), every minimal
geodesic from $\llbracket P \rrbracket$ goes either `right` (toward $U_+ L_+$) or `left`
(toward $U_- L_-$). -/
theorem two_geodesicPaths_on_open_uPlus_lPlus {x α s : ℝ} (h : InInteriorACM x α)
    (hs0 : 0 < s) (hs1 : s < 1) {γ : C(I, TetraOrbifold)}
    (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦pointP x α⟧ : TetraOrbifold))
    (hγ1 : γ 1 = (⟦AffineMap.lineMap (uPlus x α) (lPlus x α) s⟧ : TetraOrbifold)) :
    γ = lineMapPath (pointP x α) (AffineMap.lineMap (uPlus x α) (lPlus x α) s) ∨
    γ = lineMapPath (pointP x α) (AffineMap.lineMap (uMinus x α) (lMinus x α) s) := by
  let z := AffineMap.lineMap (uPlus x α) (lPlus x α) s
  obtain ⟨hx0, hx1, hα_lo, hα_hi, h1α, h1α_pos, hα_pos, hsq⟩ := inInteriorACM_params h
  let yU := 1 - x * (2 - x) / (3 * (1 - α))
  let yL := (1 - x ^ 2) / (3 * α)
  have hyU_eq : (3 - 3 * yU) * (1 - α) = x * (2 - x) := by dsimp [yU]; field_simp; ring
  have hyL_eq : 3 * yL * α = 1 - x ^ 2 := by dsimp [yL]; field_simp
  have hy_gap : 0 < yU - yL := by
    have hprod : 0 < 3 * α * (1 - α) := by positivity
    have hscaled : 0 < 3 * α * (1 - α) * (yU - yL) := by
      have hid : 3 * α * (1 - α) * (yU - yL) = (3 * α - 1 - x) * (1 - x - α) := by
        linear_combination -α * hyU_eq - (1 - α) * hyL_eq
      nlinarith
    nlinarith
  have hz0_eq : z 0 = 2 + x := by
    simp [z, AffineMap.lineMap_apply_module', uPlus_zero, lPlus_zero]
  have hz1_eq : z 1 = Real.sqrt 3 * ((1 - s) * yU + s * yL) := by
    simp [z, AffineMap.lineMap_apply_module', uPlus_one, lPlus_one, yU, yL]; ring
  have hz1_sqrt : z 1 * Real.sqrt 3 = 3 * ((1 - s) * yU + s * yL) := by
    rw [hz1_eq]
    calc Real.sqrt 3 * ((1 - s) * yU + s * yL) * Real.sqrt 3
        = (Real.sqrt 3 * Real.sqrt 3) * ((1 - s) * yU + s * yL) := by ring
      _ = 3 * ((1 - s) * yU + s * yL) := by rw [hsq]
  have hpU : 0 < 3 * (yU - yL) * (1 - α) * s := by positivity
  have hpL : 0 < 3 * (yU - yL) * α * (1 - s) := by positivity
  have hid1 : 0 < z 0 * x + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    rw [hz0_eq, hz1_sqrt]; have : (2 + x) * x + (3 - 3 * ((1 - s) * yU + s * yL)) * (1 - α) =
      4 * x + 3 * (yU - yL) * (1 - α) * s := by linear_combination hyU_eq
    linarith
  have hid2 : 0 < (2 - z 0) * (2 - x) + (3 - z 1 * Real.sqrt 3) * (1 - α) := by
    rw [hz0_eq, hz1_sqrt]; have : (2 - (2 + x)) * (2 - x) +
      (3 - 3 * ((1 - s) * yU + s * yL)) * (1 - α) = 3 * (yU - yL) * (1 - α) * s := by
        linear_combination hyU_eq
    linarith
  have hid3 : 0 < (z 0 + 1) * (1 + x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]; have : (2 + x + 1) * (1 + x) + 3 * ((1 - s) * yU + s * yL) * α =
      4 + 4 * x + 3 * (yU - yL) * α * (1 - s) := by linear_combination hyL_eq
    linarith
  have hid4 : 0 < (1 - z 0) * (1 - x) + z 1 * Real.sqrt 3 * α := by
    rw [hz0_eq, hz1_sqrt]; have : (1 - (2 + x)) * (1 - x) + 3 * ((1 - s) * yU + s * yL) * α =
      3 * (yU - yL) * α * (1 - s) := by linear_combination hyL_eq
    linarith
  have hcl : inClosedHexagon x α z := by
    refine ⟨?_, ?_, hid1.le, hid2.le, hid3.le, hid4.le⟩ <;> rw [hz0_eq] <;> linarith
  obtain ⟨g, hd_eq, hgp, hg_cases⟩ := pointP_voronoi_eq_cases h hcl hγ hγ0 hγ1
  rcases hg_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · left; simpa [inv_eq_one.mp h0, z] using hgp
  · exact (not_dist_eq_halfTurn_neg_one_one hd_eq h1 hid1).elim
  · exact (not_dist_eq_halfTurn_zero_one hd_eq h2 hid2).elim
  · exact (not_dist_eq_trans_neg_one_zero hd_eq h3 (by rw [hz0_eq]; linarith)).elim
  · have hg4 : g = trans (-1) 0 := by rw [← inv_inv g, h4, inv_trans]; rfl
    have hgz : g • z = AffineMap.lineMap (uMinus x α) (lMinus x α) s := by
      rw [hg4]; apply vec2_ext
      · simp [z, AffineMap.lineMap_apply_module', uPlus_zero, lPlus_zero,
          uMinus_zero, lMinus_zero]; ring
      · simp [z, AffineMap.lineMap_apply_module', uPlus_one, lPlus_one,
          uMinus_one, lMinus_one]
    right; rw [hgp, ← hgz]
  · exact (not_dist_eq_halfTurn_neg_one_zero hd_eq h5 hid3).elim
  · exact (not_dist_eq_halfTurn_zero_zero hd_eq h6 hid4).elim

private lemma ptMidAC_zero : ptMidAC 0 = 1 / 2 := rfl
private lemma ptMidAC_one : ptMidAC 1 = Real.sqrt 3 / 2 := rfl
private lemma ptMidBD_zero : ptMidBD 0 = -1 / 2 := rfl
private lemma ptMidBD_one : ptMidBD 1 = -Real.sqrt 3 / 2 := rfl
private lemma ptBUp_zero : ptBUp 0 = 3 / 2 := rfl
private lemma ptBUp_one : ptBUp 1 = 3 * Real.sqrt 3 / 2 := rfl
private lemma ptBLeft_zero : ptBLeft 0 = -3 / 2 := rfl
private lemma ptBLeft_one : ptBLeft 1 = Real.sqrt 3 / 2 := rfl
private lemma ptBRight_zero : ptBRight 0 = 5 / 2 := rfl
private lemma ptBRight_one : ptBRight 1 = Real.sqrt 3 / 2 := rfl

/-- The opposite edge midpoints $\llbracket M \rrbracket$ and $\llbracket B_0 \rrbracket$ lie at
orbital distance $2$, and every minimal geodesic between them is one of the **four** straight-line
segments from $M$ to $B_{\mathrm{down}}$, $B_{\mathrm{up}}$, $B_{\mathrm{left}}$, or
$B_{\mathrm{right}}$. -/
theorem dist_ptMidAC_ptMidBD : dist (⟦ptMidAC⟧ : TetraOrbifold) ⟦ptMidBD⟧ = 2 := by
  rw [tetraOrbifold_dist_eq_orbitDist]
  refine le_antisymm ?_ ?_
  · calc MulAction.orbitDist TetraGroup (⟦ptMidAC⟧ : TetraOrbifold) ⟦ptMidBD⟧
        ≤ dist ptMidAC ptMidBD := MulAction.orbitDist_mk_le_dist _ _
      _ = 2 := by
        have hsq : dist ptMidAC ptMidBD ^ 2 = 2 ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          simp only [ptMidAC_zero, ptMidAC_one, ptMidBD_zero, ptMidBD_one, Real.dist_eq, sq_abs]
          calc (1 / 2 - -1 / 2) ^ 2 + (Real.sqrt 3 / 2 - -Real.sqrt 3 / 2) ^ 2
              = 1 + Real.sqrt 3 ^ 2 := by ring
            _ = 2 ^ 2 := by rw [sq_sqrt3]; norm_num
        nlinarith [dist_nonneg (x := ptMidAC) (y := ptMidBD)]
  · obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist ptMidBD ptMidAC
    rw [MulAction.orbitDist_comm, ← hg, dist_comm]
    suffices hsq : (2 : ℝ) ^ 2 ≤ dist ptMidAC (g • ptMidBD) ^ 2 by
      nlinarith [dist_nonneg (x := ptMidAC) (y := g • ptMidBD)]
    cases hrot : g.rot
    · have hvec : g • ptMidBD - ptMidAC =
          vec2 (4 * (g.p : ℝ) + 2 * (g.q : ℝ) - 1) ((2 * (g.q : ℝ) - 1) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, ptMidAC_zero, ptMidAC_one,
          ptMidBD_zero, ptMidBD_one] <;> ring
      rw [dist_comm ptMidAC, dist_eq_norm_sub, hvec, norm_sq_vec2, mul_pow, sq_sqrt3]
      have hint : (4 : ℤ) ≤ (4 * g.p + 2 * g.q - 1) ^ 2 + (2 * g.q - 1) ^ 2 * 3 := by
        rcases eq_or_ne g.q 0 with hq0 | hq0
        · rw [hq0]
          rcases show g.p ≤ -1 ∨ g.p = 0 ∨ 1 ≤ g.p by omega with hp | hp | hp <;>
            [nlinarith; (rw [hp]; norm_num); nlinarith]
        · rcases eq_or_ne g.q 1 with hq1 | hq1
          · rw [hq1]
            rcases show g.p ≤ -1 ∨ g.p = 0 ∨ 1 ≤ g.p by omega with hp | hp | hp <;>
              [nlinarith; (rw [hp]; norm_num); nlinarith]
          · rcases show g.q ≤ -1 ∨ 2 ≤ g.q by omega with hq2 | hq2 <;>
              nlinarith [sq_nonneg (4 * g.p + 2 * g.q - 1)]
      exact_mod_cast hint
    · have hvec : g • ptMidBD - ptMidAC =
          vec2 (4 * (g.p : ℝ) + 2 * (g.q : ℝ) + 2) ((2 * (g.q : ℝ)) * Real.sqrt 3) := by
        apply vec2_ext <;> simp [smul_def, hrot, ptMidAC_zero, ptMidAC_one,
          ptMidBD_zero, ptMidBD_one] <;> ring
      rw [dist_comm ptMidAC, dist_eq_norm_sub, hvec, norm_sq_vec2, mul_pow, sq_sqrt3]
      have hint : (4 : ℤ) ≤ (4 * g.p + 2 * g.q + 2) ^ 2 + (2 * g.q) ^ 2 * 3 := by
        rcases eq_or_ne g.q 0 with hq0 | hq0
        · rw [hq0]
          rcases show g.p ≤ -1 ∨ 0 ≤ g.p by omega with hp | hp <;> nlinarith
        · rcases show g.q ≤ -1 ∨ 1 ≤ g.q by omega with hq1 | hq1 <;>
            nlinarith [sq_nonneg (4 * g.p + 2 * g.q + 2)]
      exact_mod_cast hint

theorem four_geodesicPaths_ptMidAC_ptMidBD {γ : C(I, TetraOrbifold)}
    (hγ : γ ∈ TauCeti.geodesicPaths TetraOrbifold)
    (hγ0 : γ 0 = (⟦ptMidAC⟧ : TetraOrbifold)) (hγ1 : γ 1 = (⟦ptMidBD⟧ : TetraOrbifold)) :
    γ = lineMapPath ptMidAC ptBDown ∨
    γ = lineMapPath ptMidAC ptBUp ∨
    γ = lineMapPath ptMidAC ptBLeft ∨
    γ = lineMapPath ptMidAC ptBRight := by
  obtain ⟨g, hgd, hgp⟩ :=
    classify_geodesicPaths_from_nonVertex hγ hγ0 hγ1
  rw [dist_ptMidAC_ptMidBD] at hgd
  have hsq : dist ptMidAC (g • ptMidBD) ^ 2 = 4 := by rw [hgd]; norm_num
  cases hrot : g.rot
  · have hvec : g • ptMidBD - ptMidAC =
        vec2 (4 * (g.p : ℝ) + 2 * (g.q : ℝ) - 1) ((2 * (g.q : ℝ) - 1) * Real.sqrt 3) := by
      apply vec2_ext <;> simp [smul_def, hrot, ptMidAC_zero, ptMidAC_one,
        ptMidBD_zero, ptMidBD_one] <;> ring
    rw [dist_comm ptMidAC, dist_eq_norm_sub, hvec, norm_sq_vec2, mul_pow, sq_sqrt3] at hsq
    have hint : (4 * g.p + 2 * g.q - 1) ^ 2 + (2 * g.q - 1) ^ 2 * 3 = 4 := by
      exact_mod_cast hsq
    rcases show (g.p = 0 ∧ g.q = 0) ∨ (g.p = 0 ∧ g.q = 1) by
      rcases show g.q ≤ -1 ∨ g.q = 0 ∨ g.q = 1 ∨ 2 ≤ g.q by omega with
        hq | hq | hq | hq
      · exfalso; nlinarith [sq_nonneg (4 * g.p + 2 * g.q - 1)]
      · left; refine ⟨?_, hq⟩; rw [hq] at hint
        rcases show g.p ≤ -1 ∨ g.p = 0 ∨ 1 ≤ g.p by omega with hp | hp | hp <;>
          [nlinarith; exact hp; nlinarith]
      · right; refine ⟨?_, hq⟩; rw [hq] at hint
        rcases show g.p ≤ -1 ∨ g.p = 0 ∨ 1 ≤ g.p by omega with hp | hp | hp <;>
          [nlinarith; exact hp; nlinarith]
      · exfalso; nlinarith [sq_nonneg (4 * g.p + 2 * g.q - 1)] with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hg : g = 1 := by ext <;> simp [hp, hq, hrot]
      left; simpa [hg, ptBDown] using hgp
    · have hg : g = trans 0 1 := by ext <;> simp [hp, hq, hrot]
      have hvec_up : g • ptMidBD = ptBUp := by
        apply vec2_ext <;>
          simp [hg, ptMidBD_zero, ptMidBD_one, ptBUp_zero, ptBUp_one] <;> ring
      right; left; rwa [hvec_up] at hgp
  · have hvec : g • ptMidBD - ptMidAC =
        vec2 (4 * (g.p : ℝ) + 2 * (g.q : ℝ) + 2) ((2 * (g.q : ℝ)) * Real.sqrt 3) := by
      apply vec2_ext <;> simp [smul_def, hrot, ptMidAC_zero, ptMidAC_one,
        ptMidBD_zero, ptMidBD_one] <;> ring
    rw [dist_comm ptMidAC, dist_eq_norm_sub, hvec, norm_sq_vec2, mul_pow, sq_sqrt3] at hsq
    have hint : (4 * g.p + 2 * g.q + 2) ^ 2 + (2 * g.q) ^ 2 * 3 = 4 := by
      exact_mod_cast hsq
    rcases show (g.p = -1 ∧ g.q = 0) ∨ (g.p = 0 ∧ g.q = 0) by
      rcases show g.q ≤ -1 ∨ g.q = 0 ∨ 1 ≤ g.q by omega with hq | hq | hq
      · exfalso; nlinarith [sq_nonneg (4 * g.p + 2 * g.q + 2)]
      · rw [hq] at hint
        rcases show g.p ≤ -2 ∨ g.p = -1 ∨ g.p = 0 ∨ 1 ≤ g.p by omega with
          hp | hp | hp | hp
        · exfalso; nlinarith
        · left; exact ⟨hp, hq⟩
        · right; exact ⟨hp, hq⟩
        · exfalso; nlinarith
      · exfalso; nlinarith [sq_nonneg (4 * g.p + 2 * g.q + 2)] with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hg : g = halfTurn (-1) 0 := by ext <;> simp [hp, hq, hrot]
      have hvec_left : g • ptMidBD = ptBLeft := by
        apply vec2_ext <;>
          simp [hg, ptMidBD_zero, ptMidBD_one, ptBLeft_zero, ptBLeft_one] <;> ring
      right; right; left; rwa [hvec_left] at hgp
    · have hg : g = halfTurn 0 0 := by ext <;> simp [hp, hq, hrot]
      have hvec_right : g • ptMidBD = ptBRight := by
        apply vec2_ext <;>
          simp [hg, ptMidBD_zero, ptMidBD_one, ptBRight_zero, ptBRight_one] <;> ring
      right; right; right; rwa [hvec_right] at hgp

end Papers.arxiv_2306_11059
