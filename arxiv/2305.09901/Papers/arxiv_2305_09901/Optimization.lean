module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import Papers.arxiv_2305_09901.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Optimization, Halfspace Disjointness, Multi-Affine Corner Attainment, and Bipartization

Formalizes Section 3 of `arXiv:2305.09901v1` prior to the Turing-machine reduction:
- **Linear optimization over polynomial zonotopes**: decomposition of
  $\inf_{x \in \mathcal{PZ}} x^T d$ into the closed-form zonotope minimum
  $c^T d - \sum_j |G_I(\cdot, j)^T d|$ and the dependent polynomial objective, together with
  attainment on the compact carrier.
- **Halfspace intersection equivalence**: $\mathcal{PZ} \cap \{x \mid x^T d \le c\} = \emptyset$
  if and only if $c < \inf_{x \in \mathcal{PZ}} x^T d$, illustrated on the planar example where
  the minimum along $[1, 1]^T$ equals $2 > 0$.
- **Multi-affine corner attainment and bilinear polynomial zonotopes**: proof that every
  multi-affine polynomial on $[-1, 1]^r$ attains its minimum at a hypercube corner $\{-1, 1\}^r$,
  specialization to bilinear polynomial zonotopes (`PolynomialZonotope.IsBilinear`), and the exact
  variational identity $\delta_G = |E| / 2 + \inf_{y \in \mathcal{PZ}(G)} y_0$ for minimum
  edge-deletion graph bipartization.

## Main declarations

- `unitBox`, `unitCorners`: hypercube $[-1, 1]^r$ and corner set $\{-1, 1\}^r$.
- `Zonotope.sInf_dotProduct_eq`, `PolynomialZonotope.sInf_dotProduct_eq_add`,
  `PolynomialZonotope.exists_mem_dotProduct_eq_sInf`: linear optimization decomposition and
  attainment.
- `Halfspace`, `PolynomialZonotope.disjoint_halfspace_iff_lt_sInf`,
  `example2Halfspace`, `example1PZ_sInf_dotProduct_eq`,
  `disjoint_example1PZ_example2Halfspace`: halfspace disjointness equivalence and Example 2.
- `multiAffineEval`, `multiAffineEval_attains_corner`,
  `sInf_multiAffineEval_unitBox_eq`: 1-D multi-affine polynomial optimization and corner
  attainment.
- `PolynomialZonotope.IsBilinear`, `PolynomialZonotope.IsBilinear.sInf_dotProduct_eq`,
  `bilinearFormEval`, `sInf_bilinearFormEval_unitBox_eq`: bilinear polynomial
  zonotopes and bilinear corner optimization.
- `minEdgeDeletionBipartite`, `bipartiteOptPZ`,
  `isBilinear_bipartiteOptPZ`, `minEdgeDeletionBipartite_eq_add_sInf`: exact
  variational identity connecting minimum edge-deletion graph bipartization to bilinear polynomial
  zonotope optimization.

## Source correspondence

- `problem_formulation.tex` (Section 3, `arXiv:2305.09901v1`):
  - Linear optimization `\eqref{Polynomial_Optimization}` (lines 6–10) and halfspace check
    (lines 15–16): `PolynomialZonotope.sInf_dotProduct_eq_add`,
    `PolynomialZonotope.disjoint_halfspace_iff_lt_sInf`.
  - Example 2 (lines 20–59): `example2Halfspace`, `example1PZ_sInf_dotProduct_eq`,
    `disjoint_example1PZ_example2Halfspace`.
  - Definition 3 (`\label{multi-affine-def}`, `\eqref{MultiAffine}`, lines 74–93):
    `multiAffineEval`, `multiAffineEval_attains_corner`,
    `sInf_multiAffineEval_unitBox_eq`.
  - Bilinear polynomial zonotopes and `\eqref{eq:bilinear_opt}` (lines 69, 96–102):
    `PolynomialZonotope.IsBilinear`,
    `PolynomialZonotope.IsBilinear.sInf_dotProduct_eq`,
    `bilinearFormEval`, `sInf_bilinearFormEval_unitBox_eq`.
  - Variational reduction `\eqref{eq:opt_delta}` in Theorem 1 (lines 113–166):
    `minEdgeDeletionBipartite`, `bipartiteOptPZ`,
    `minEdgeDeletionBipartite_eq_add_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2305_09901

/-! ### Unit Box, Hypercube Corners, and Linear Optimization -/

/-- The `r`-dimensional unit hypercube $[-1, 1]^r \subseteq \mathbb{R}^r$. -/
def unitBox (r : ℕ) : Set (Fin r → ℝ) :=
  {α | ∀ k, α k ∈ Set.Icc (-1 : ℝ) 1}

lemma unitBox_def (r : ℕ) :
    unitBox r = {α : Fin r → ℝ | ∀ k, α k ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =]
lemma mem_unitBox_iff (r : ℕ) (α : Fin r → ℝ) :
    α ∈ unitBox r ↔ ∀ k, α k ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The set of corners $\{-1, 1\}^r$ of the `r`-dimensional unit hypercube. -/
def unitCorners (r : ℕ) : Set (Fin r → ℝ) :=
  {α | ∀ k, α k = -1 ∨ α k = 1}

lemma unitCorners_def (r : ℕ) :
    unitCorners r = {α : Fin r → ℝ | ∀ k, α k = -1 ∨ α k = 1} := rfl

@[simp, grind =]
lemma mem_unitCorners_iff (r : ℕ) (α : Fin r → ℝ) :
    α ∈ unitCorners r ↔ ∀ k, α k = -1 ∨ α k = 1 := Iff.rfl

/-- Every corner in $\{-1, 1\}^r$ belongs to $[-1, 1]^r$. -/
theorem unitCorners_subset_unitBox (r : ℕ) : unitCorners r ⊆ unitBox r := by
  intro α hα k
  rcases hα k with h | h <;> rw [h] <;> constructor <;> norm_num

/-- `unitCorners r` is nonempty (contains `fun _ ↦ 1`). -/
theorem unitCorners_nonempty (r : ℕ) : (unitCorners r).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl⟩

/-- `unitBox r` is nonempty (contains `0`). -/
theorem unitBox_nonempty (r : ℕ) : (unitBox r).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

private lemma continuous_dotProduct_right {n : ℕ} (d : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ dotProduct x d) := by
  simp only [dotProduct]
  fun_prop

private lemma bddBelow_dotProduct_image {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_cmp : IsCompact S) (d : Fin n → ℝ) :
    BddBelow ((fun y ↦ dotProduct y d) '' S) :=
  (hS_cmp.image (continuous_dotProduct_right d)).bddBelow

private lemma exists_mem_sInf_image_of_isCompact {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_ne : S.Nonempty) (hS_cmp : IsCompact S) (d : Fin n → ℝ) :
    ∃ x ∈ S, dotProduct x d = sInf ((fun y ↦ dotProduct y d) '' S) := by
  have himg_cmp : IsCompact ((fun y ↦ dotProduct y d) '' S) :=
    hS_cmp.image (continuous_dotProduct_right d)
  have himg_ne : ((fun y ↦ dotProduct y d) '' S).Nonempty := hS_ne.image _
  obtain ⟨x, hxS, hx_eq⟩ := IsClosed.csInf_mem himg_cmp.isClosed himg_ne
    (bddBelow_dotProduct_image hS_cmp d)
  exact ⟨x, hxS, hx_eq⟩

namespace Zonotope

/-- Evaluation of `(Z.eval α) ⬝ᵥ d` as $c^T d + \sum_j \alpha_j (G(\cdot, j)^T d)$. -/
theorem eval_dotProduct {n p : ℕ} (Z : Zonotope n p) (d : Fin n → ℝ) (α : Fin p → ℝ) :
    dotProduct (Z.eval α) d =
      dotProduct Z.center d + ∑ j : Fin p, α j * dotProduct (Z.col j) d := by
  simp only [dotProduct, eval_apply, col_apply]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Closed-form minimum of a linear objective over a zonotope:
$\inf_{x \in \mathcal{Z}} x^T d = c^T d - \sum_{j=1}^p |G(\cdot, j)^T d|$. -/
theorem sInf_dotProduct_eq {n p : ℕ} (Z : Zonotope n p) (d : Fin n → ℝ) :
    sInf ((fun x ↦ dotProduct x d) '' Z.toSet) =
      dotProduct Z.center d - ∑ j : Fin p, |dotProduct (Z.col j) d| := by
  have himg_ne : ((fun x ↦ dotProduct x d) '' Z.toSet).Nonempty := Z.toSet_nonempty.image _
  apply le_antisymm
  · refine csInf_le (bddBelow_dotProduct_image Z.isCompact d) ?_
    let α : Fin p → ℝ := fun j ↦ if 0 ≤ dotProduct (Z.col j) d then -1 else 1
    have hα : ∀ j, α j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
      dsimp only [α]
      split_ifs <;> constructor <;> norm_num
    refine ⟨Z.eval α, (Z.mem_toSet_iff _).mpr ⟨α, hα, rfl⟩, ?_⟩
    dsimp only
    rw [Z.eval_dotProduct]
    have hterm : ∀ j : Fin p, α j * dotProduct (Z.col j) d = -|dotProduct (Z.col j) d| :=
      fun j ↦ by
        dsimp only [α]
        split_ifs with hj
        · rw [abs_of_nonneg hj]; ring
        · rw [abs_of_neg (lt_of_not_ge hj)]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, sub_eq_add_neg]
  · refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨α, hα, rfl⟩ := (Z.mem_toSet_iff x).mp hx
    dsimp only
    rw [Z.eval_dotProduct]
    have hterm : ∀ j : Fin p, -|dotProduct (Z.col j) d| ≤ α j * dotProduct (Z.col j) d :=
      fun j ↦ by
        have h1 := (hα j).1
        have h2 := (hα j).2
        rcases le_total 0 (dotProduct (Z.col j) d) with hj | hj
        · rw [abs_of_nonneg hj]; nlinarith
        · rw [abs_of_nonpos hj]; nlinarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    simp_rw [Finset.sum_neg_distrib] at hsum
    linarith

end Zonotope

namespace PolynomialZonotope

@[simp]
private lemma depPart_monomial {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (α : Fin r → ℝ) (i : Fin h) :
    pz.depPart.monomial α i = pz.monomial α i := rfl

/-- Dot product `(pz.eval α β) ⬝ᵥ d` decomposes into independent zonotope and dependent
polynomial contributions. -/
theorem eval_dotProduct {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (d : Fin n → ℝ)
    (α : Fin r → ℝ) (β : Fin q → ℝ) :
    dotProduct (pz.eval α β) d =
      dotProduct (pz.indepZonotope.eval β) d + dotProduct (pz.depPart.eval α 0) d := by
  simp only [dotProduct, eval_apply, indepZonotope_center, indepZonotope_gen, Zonotope.eval_apply,
    depPart_center, depPart_depGen, depPart_monomial, Pi.zero_apply, zero_add,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- Minimum attainment for linear optimization over a compact polynomial zonotope. -/
theorem exists_mem_dotProduct_eq_sInf {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (d : Fin n → ℝ) :
    ∃ x ∈ pz.toSet, dotProduct x d = sInf ((fun y ↦ dotProduct y d) '' pz.toSet) :=
  exists_mem_sInf_image_of_isCompact pz.toSet_nonempty pz.isCompact d

/-- **Linear optimization decomposition**:
$\inf_{x \in \mathcal{PZ}} x^T d = \inf_{x_1 \in \mathcal{Z}_I} x_1^T d +
\inf_{x_2 \in \mathcal{PZ}_D} x_2^T d$. -/
theorem sInf_dotProduct_eq_add {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (d : Fin n → ℝ) :
    sInf ((fun x ↦ dotProduct x d) '' pz.toSet) =
      sInf ((fun x₁ ↦ dotProduct x₁ d) '' pz.indepZonotope.toSet) +
        sInf ((fun x₂ ↦ dotProduct x₂ d) '' pz.depPart.toSet) := by
  have h1_cmp := pz.indepZonotope.isCompact
  have h2_cmp := pz.depPart.isCompact
  obtain ⟨x₁, hx₁, hmin₁⟩ :=
    exists_mem_sInf_image_of_isCompact pz.indepZonotope.toSet_nonempty h1_cmp d
  obtain ⟨x₂, hx₂, hmin₂⟩ :=
    exists_mem_sInf_image_of_isCompact pz.depPart.toSet_nonempty h2_cmp d
  have himg_ne : ((fun x ↦ dotProduct x d) '' pz.toSet).Nonempty := pz.toSet_nonempty.image _
  apply le_antisymm
  · refine csInf_le (bddBelow_dotProduct_image pz.isCompact d) ?_
    have hsum_mem : x₁ + x₂ ∈ pz.toSet := by
      rw [pz.toSet_eq_add]
      exact Set.add_mem_add hx₁ hx₂
    refine ⟨x₁ + x₂, hsum_mem, ?_⟩
    dsimp only
    rw [add_dotProduct, hmin₁, hmin₂]
  · refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [pz.toSet_eq_add] at hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.mp hx
    have le₁ : sInf ((fun u ↦ dotProduct u d) '' pz.indepZonotope.toSet) ≤ dotProduct y₁ d :=
      csInf_le (bddBelow_dotProduct_image h1_cmp d) ⟨y₁, hy₁, rfl⟩
    have le₂ : sInf ((fun u ↦ dotProduct u d) '' pz.depPart.toSet) ≤ dotProduct y₂ d :=
      csInf_le (bddBelow_dotProduct_image h2_cmp d) ⟨y₂, hy₂, rfl⟩
    dsimp only
    rw [add_dotProduct]
    linarith

end PolynomialZonotope

/-! ### Halfspace Disjointness Equivalence and Example 2 -/

/-- A closed halfspace $\mathcal{H} = \{x \in \mathbb{R}^n \mid x^T d \le c\}$ in $\mathbb{R}^n$. -/
@[ext]
structure Halfspace (n : ℕ) where
  /-- Normal vector $d \in \mathbb{R}^n$. -/
  normal : Fin n → ℝ
  /-- Right-hand side threshold $c \in \mathbb{R}$. -/
  rhs : ℝ

namespace Halfspace

/-- The subset $\{x \in \mathbb{R}^n \mid x^T d \le c\}$ defined by a halfspace `H`. -/
def toSet {n : ℕ} (H : Halfspace n) : Set (Fin n → ℝ) :=
  {x | dotProduct x H.normal ≤ H.rhs}

lemma toSet_def {n : ℕ} (H : Halfspace n) :
    H.toSet = {x : Fin n → ℝ | dotProduct x H.normal ≤ H.rhs} := rfl

@[simp, grind =]
lemma mem_toSet_iff {n : ℕ} (H : Halfspace n) (x : Fin n → ℝ) :
    x ∈ H.toSet ↔ dotProduct x H.normal ≤ H.rhs := Iff.rfl

end Halfspace

namespace PolynomialZonotope

/-- **Halfspace disjointness equivalence**: a polynomial zonotope `pz` is disjoint from a closed
halfspace `H = {x | x ⬝ᵥ d ≤ c}` if and only if `c < sInf ((fun x ↦ x ⬝ᵥ d) '' pz.toSet)`. -/
theorem disjoint_halfspace_iff_lt_sInf {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (H : Halfspace n) :
    Disjoint pz.toSet H.toSet ↔
      H.rhs < sInf ((fun x ↦ dotProduct x H.normal) '' pz.toSet) := by
  obtain ⟨x_min, hx_min, hmin⟩ := pz.exists_mem_dotProduct_eq_sInf H.normal
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    rw [← hmin]
    exact lt_of_not_ge fun hle ↦ hdisj hx_min ((H.mem_toSet_iff x_min).mpr hle)
  · intro hlt x hx hmem
    have hle : sInf ((fun y ↦ dotProduct y H.normal) '' pz.toSet) ≤ dotProduct x H.normal :=
      csInf_le (bddBelow_dotProduct_image pz.isCompact H.normal) ⟨x, hx, rfl⟩
    have hxr : dotProduct x H.normal ≤ H.rhs := (H.mem_toSet_iff x).mp hmem
    linarith

/-- Complementary intersection equivalence: `pz.toSet` intersects `H.toSet` if and only if
`sInf ((fun x ↦ x ⬝ᵥ H.normal) '' pz.toSet) ≤ H.rhs`. -/
theorem not_disjoint_halfspace_iff_sInf_le {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (H : Halfspace n) :
    ¬ Disjoint pz.toSet H.toSet ↔
      sInf ((fun x ↦ dotProduct x H.normal) '' pz.toSet) ≤ H.rhs := by
  rw [pz.disjoint_halfspace_iff_lt_sInf H, not_lt]

end PolynomialZonotope

/-- Halfspace $\mathcal{H} = \{x \in \mathbb{R}^2 \mid x^T [1, 1]^T \le 0\}$ from Example 2. -/
def example2Halfspace : Halfspace 2 where
  normal := ![1, 1]
  rhs := 0

lemma example2Halfspace_def : example2Halfspace = ⟨![1, 1], 0⟩ := rfl

@[simp, grind =]
lemma example2Halfspace_normal : example2Halfspace.normal = ![1, 1] := rfl

@[simp, grind =]
lemma example2Halfspace_rhs : example2Halfspace.rhs = 0 := rfl

private lemma example2_poly_ge_neg_five {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (-1 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (-5 : ℝ) ≤ 2 * α₁ + 3 * α₂ + 4 * α₁ ^ 3 * α₂ := by
  have h1l : -1 ≤ α₁ := hα₁.1
  have h1u : α₁ ≤ 1 := hα₁.2
  have h2l : -1 ≤ α₂ := hα₂.1
  have h2u : α₂ ≤ 1 := hα₂.2
  have hsq : 0 ≤ α₁ ^ 2 - α₁ + 1 := by nlinarith
  have hcube_lo : -1 ≤ α₁ ^ 3 := by
    have hfac : α₁ ^ 3 + 1 = (α₁ + 1) * (α₁ ^ 2 - α₁ + 1) := by ring
    nlinarith
  have hcube_hi : α₁ ^ 3 ≤ 1 := by
    have hfac : 1 - α₁ ^ 3 = (1 - α₁) * (α₁ ^ 2 + α₁ + 1) := by ring
    have hsq2 : 0 ≤ α₁ ^ 2 + α₁ + 1 := by nlinarith
    nlinarith
  rcases le_total 0 (3 + 4 * α₁ ^ 3) with hc | hc
  · have hmul : (3 + 4 * α₁ ^ 3) * (-1) ≤ (3 + 4 * α₁ ^ 3) * α₂ :=
      mul_le_mul_of_nonneg_left h2l hc
    have hmul' : -3 - 4 * α₁ ^ 3 ≤ 3 * α₂ + 4 * α₁ ^ 3 * α₂ := by linarith
    have hpoly1 : (0 : ℝ) ≤ 2 + 2 * α₁ - 4 * α₁ ^ 3 := by
      have hfac : 2 + 2 * α₁ - 4 * α₁ ^ 3 = (1 - α₁) * (4 * α₁ ^ 2 + 4 * α₁ + 2) := by ring
      have hq : 0 ≤ 4 * α₁ ^ 2 + 4 * α₁ + 2 := by nlinarith
      nlinarith
    linarith
  · have hmul : (3 + 4 * α₁ ^ 3) * 1 ≤ (3 + 4 * α₁ ^ 3) * α₂ :=
      mul_le_mul_of_nonpos_left h2u hc
    have hmul' : 3 + 4 * α₁ ^ 3 ≤ 3 * α₂ + 4 * α₁ ^ 3 * α₂ := by linarith
    linarith

/-- Exact minimum value $\min_{x \in \mathcal{PZ}} x^T [1, 1]^T = 2$ for Example 2. -/
theorem example1PZ_sInf_dotProduct_eq :
    sInf ((fun x ↦ dotProduct x ![1, 1]) '' example1PZ.toSet) = 2 := by
  have himg_ne : ((fun x ↦ dotProduct x ![1, 1]) '' example1PZ.toSet).Nonempty :=
    example1PZ.toSet_nonempty.image _
  apply le_antisymm
  · refine csInf_le (bddBelow_dotProduct_image example1PZ.isCompact ![1, 1]) ?_
    refine ⟨![2, 0], ?_, ?_⟩
    · rw [example1PZ_toSet_eq]
      refine ⟨1, -1, -1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp <;> norm_num
    · simp [dotProduct, Fin.sum_univ_two]
  · refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [example1PZ_toSet_eq] at hx
    obtain ⟨α₁, α₂, β₁, hα₁, hα₂, hβ₁, hx0, hx1⟩ := hx
    have hpoly := example2_poly_ge_neg_five hα₁ hα₂
    have hβl : -1 ≤ β₁ := hβ₁.1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Non-intersection certificate for Example 2: `example1PZ` is disjoint from
`example2Halfspace`. -/
theorem disjoint_example1PZ_example2Halfspace :
    Disjoint example1PZ.toSet example2Halfspace.toSet := by
  rw [example1PZ.disjoint_halfspace_iff_lt_sInf example2Halfspace,
    example2Halfspace_normal, example2Halfspace_rhs, example1PZ_sInf_dotProduct_eq]
  norm_num

/-! ### Multi-Affine Polynomial Optimization and Corner Attainment -/

/-- Evaluation of a 1-D multi-affine polynomial
$p(x_1, \dots, x_r) = \sum_{I \subseteq \{1, \dots, r\}} a_I \prod_{i \in I} x_i$. -/
def multiAffineEval (r : ℕ) (a : Finset (Fin r) → ℝ) (x : Fin r → ℝ) : ℝ :=
  ∑ I : Finset (Fin r), a I * ∏ i ∈ I, x i

lemma multiAffineEval_def (r : ℕ) (a : Finset (Fin r) → ℝ) (x : Fin r → ℝ) :
    multiAffineEval r a x = ∑ I : Finset (Fin r), a I * ∏ i ∈ I, x i := rfl

private lemma multiAffineEval_update_eq (r : ℕ) (a : Finset (Fin r) → ℝ)
    (x : Fin r → ℝ) (s : Fin r) (t : ℝ) :
    multiAffineEval r a (Function.update x s t) =
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ s ∉ I), a I * ∏ i ∈ I, x i) +
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ s ∈ I),
        a I * ∏ i ∈ I.erase s, x i) * t := by
  rw [multiAffineEval_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin r))) (fun I ↦ s ∈ I)
    (fun I ↦ a I * ∏ i ∈ I, Function.update x s t i)
  rw [← hsplit, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hs : s ∉ I := (Finset.mem_filter.mp hI).2
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi hs) t x
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hs : s ∈ I := (Finset.mem_filter.mp hI).2
    rw [← Finset.mul_prod_erase I (Function.update x s t) hs, Function.update_self]
    have hprod : ∏ i ∈ I.erase s, Function.update x s t i = ∏ i ∈ I.erase s, x i :=
      Finset.prod_congr rfl fun i hi ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hi) t x
    rw [hprod]
    ring

private lemma multiAffineEval_step_coord (r : ℕ) (a : Finset (Fin r) → ℝ)
    {x : Fin r → ℝ} (hx : x ∈ unitBox r) (s : Fin r) :
    ∃ y ∈ unitBox r,
      (y s = -1 ∨ y s = 1) ∧
      (∀ j, (x j = -1 ∨ x j = 1) → (y j = -1 ∨ y j = 1)) ∧
      multiAffineEval r a y ≤ multiAffineEval r a x := by
  let A : ℝ := ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ s ∉ I), a I * ∏ i ∈ I, x i
  let B : ℝ := ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ s ∈ I),
    a I * ∏ i ∈ I.erase s, x i
  have hxt : ∀ t : ℝ, multiAffineEval r a (Function.update x s t) = A + B * t :=
    fun t ↦ multiAffineEval_update_eq r a x s t
  have hx_self : Function.update x s (x s) = x := Function.update_eq_self s x
  have hxs_l : -1 ≤ x s := (hx s).1
  have hxs_u : x s ≤ 1 := (hx s).2
  rcases le_total 0 B with hB | hB
  · refine ⟨Function.update x s (-1), fun j ↦ ?_, ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases hj : j = s
      · subst hj; rw [Function.update_self]; constructor <;> norm_num
      · rw [Function.update_of_ne hj]; exact hx j
    · left; simp
    · by_cases hjs : j = s
      · subst hjs; left; simp
      · rw [Function.update_of_ne hjs]; exact hj
    · rw [hxt (-1), ← hx_self, hxt (x s)]
      nlinarith
  · refine ⟨Function.update x s 1, fun j ↦ ?_, ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases hj : j = s
      · subst hj; rw [Function.update_self]; constructor <;> norm_num
      · rw [Function.update_of_ne hj]; exact hx j
    · right; simp
    · by_cases hjs : j = s
      · subst hjs; right; simp
      · rw [Function.update_of_ne hjs]; exact hj
    · rw [hxt 1, ← hx_self, hxt (x s)]
      nlinarith

/-- **Corner attainment for multi-affine polynomials**: for every `x ∈ [-1, 1]^r`, there exists a
hypercube corner `y ∈ {-1, 1}^r` with `multiAffineEval r a y ≤ multiAffineEval r a x`. -/
theorem multiAffineEval_attains_corner (r : ℕ) (a : Finset (Fin r) → ℝ)
    {x : Fin r → ℝ} (hx : x ∈ unitBox r) :
    ∃ y ∈ unitCorners r, multiAffineEval r a y ≤ multiAffineEval r a x := by
  have hprefix : ∀ m : ℕ, m ≤ r →
      ∃ y ∈ unitBox r,
        (∀ j : Fin r, j.1 < m → (y j = -1 ∨ y j = 1)) ∧
        multiAffineEval r a y ≤ multiAffineEval r a x := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨x, hx, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, le_rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨y, hy_box, hy_prev, hy_le⟩ := ih (Nat.le_of_succ_le hm)
      let s : Fin r := ⟨m, hm⟩
      obtain ⟨z, hz_box, hz_s, hz_keep, hz_le⟩ := multiAffineEval_step_coord r a hy_box s
      refine ⟨z, hz_box, fun j hj ↦ ?_, hz_le.trans hy_le⟩
      by_cases hjm : j.1 < m
      · exact hz_keep j (hy_prev j hjm)
      · have hjs : j = s := Fin.ext (by dsimp only [s]; omega)
        subst hjs
        exact hz_s
  obtain ⟨y, _, hy_all, hy_le⟩ := hprefix r le_rfl
  exact ⟨y, fun j ↦ hy_all j j.2, hy_le⟩

/-- **Multi-affine optimization equivalence**:
$\inf_{x \in [-1, 1]^r} p(x) = \inf_{x \in \{-1, 1\}^r} p(x)$. -/
theorem sInf_multiAffineEval_unitBox_eq (r : ℕ) (a : Finset (Fin r) → ℝ) :
    sInf (multiAffineEval r a '' unitBox r) = sInf (multiAffineEval r a '' unitCorners r) := by
  have hne_corners : (multiAffineEval r a '' unitCorners r).Nonempty :=
    (unitCorners_nonempty r).image _
  have hne_box : (multiAffineEval r a '' unitBox r).Nonempty :=
    (unitBox_nonempty r).image _
  have hcont : Continuous (fun x : Fin r → ℝ ↦ multiAffineEval r a x) := by
    change Continuous (fun x : Fin r → ℝ ↦ ∑ I : Finset (Fin r), a I * ∏ i ∈ I, x i)
    fun_prop
  have hcmp_box : IsCompact (unitBox r) := by
    have heq : unitBox r = Set.pi Set.univ fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1 := by
      ext x
      dsimp only [unitBox]
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbdd_box : BddBelow (multiAffineEval r a '' unitBox r) :=
    (hcmp_box.image hcont).bddBelow
  have hbdd_corners : BddBelow (multiAffineEval r a '' unitCorners r) :=
    hbdd_box.mono (Set.image_mono (unitCorners_subset_unitBox r))
  apply le_antisymm
  · refine le_csInf hne_corners ?_
    rintro _ ⟨y, hy, rfl⟩
    exact csInf_le hbdd_box ⟨y, unitCorners_subset_unitBox r hy, rfl⟩
  · refine le_csInf hne_box ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hle⟩ := multiAffineEval_attains_corner r a hx
    exact (csInf_le hbdd_corners ⟨y, hy, rfl⟩).trans hle

/-! ### Bilinear Polynomial Zonotopes and Bilinear Optimization -/

namespace PolynomialZonotope

/-- A sparse polynomial zonotope `pz` is **bilinear** if every dependent term contains two
distinct dependent factors each with exponent `1`: $\forall k\, i, E(k, i) \le 1$ and
$\forall i, \sum_k E(k, i) = 2$. -/
def IsBilinear {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : Prop :=
  (∀ k i, pz.exp k i ≤ 1) ∧ (∀ i, ∑ k : Fin r, pz.exp k i = 2)

lemma isBilinear_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.IsBilinear = ((∀ k i, pz.exp k i ≤ 1) ∧ (∀ i, ∑ k : Fin r, pz.exp k i = 2)) := rfl

@[simp, grind =]
lemma isBilinear_iff {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.IsBilinear ↔ (∀ k i, pz.exp k i ≤ 1) ∧ (∀ i, ∑ k : Fin r, pz.exp k i = 2) := Iff.rfl

private lemma monomial_eq_prod_support {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (hle : ∀ k i, pz.exp k i ≤ 1) (α : Fin r → ℝ) (i : Fin h) :
    pz.monomial α i = ∏ k ∈ Finset.univ.filter (fun k : Fin r ↦ pz.exp k i = 1), α k := by
  rw [monomial_def]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin r)) (fun k ↦ pz.exp k i = 1) (fun k ↦ α k ^ pz.exp k i)
  rw [← hsplit]
  have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin r ↦ pz.exp k i = 1), α k ^ pz.exp k i =
      ∏ k ∈ Finset.univ.filter (fun k : Fin r ↦ pz.exp k i = 1), α k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2, pow_one]
  have h0 : ∏ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ pz.exp k i = 1), α k ^ pz.exp k i = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hne : pz.exp k i ≠ 1 := (Finset.mem_filter.mp hk).2
    have hk_le : pz.exp k i ≤ 1 := hle k i
    have hk0 : pz.exp k i = 0 := by omega
    rw [hk0, pow_zero]
  rw [h1, h0, mul_one]

/-- Every bilinear polynomial zonotope has two distinct rows `k₁ < k₂` with exponent `1` in each
dependent column `i`. -/
theorem IsBilinear.exists_pair_eq_one {n r h q : ℕ} {pz : PolynomialZonotope n r h q}
    (hpz : pz.IsBilinear) (i : Fin h) :
    ∃ k₁ k₂ : Fin r, k₁ < k₂ ∧ pz.exp k₁ i = 1 ∧ pz.exp k₂ i = 1 ∧
      ∀ k : Fin r, k ≠ k₁ → k ≠ k₂ → pz.exp k i = 0 := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ pz.exp k i = 1)
  have hsum : ∑ k : Fin r, pz.exp k i = S.card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun k ↦ pz.exp k i = 1)]
    have hs1 : ∑ k ∈ S, pz.exp k i = S.card := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have hs0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ pz.exp k i = 1), pz.exp k i = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : pz.exp k i ≠ 1 := (Finset.mem_filter.mp hk).2
      have hk_le : pz.exp k i ≤ 1 := hpz.1 k i
      omega
    rw [hs1, hs0, add_zero]
  have hcard : S.card = 2 := hsum.symm.trans (hpz.2 i)
  obtain ⟨k₁, k₂, hne, hS_eq⟩ := Finset.card_eq_two.mp hcard
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, k₂, hlt, ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · have hk₁ : k₁ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp hk₁).2
    · have hk₂ : k₂ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp hk₂).2
    · by_contra hk0
      have hk_le : pz.exp k i ≤ 1 := hpz.1 k i
      have hk1' : pz.exp k i = 1 := by omega
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1'⟩
      rw [hS_eq] at hkS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkS
      rcases hkS with rfl | rfl <;> contradiction
  · exact (hne rfl).elim
  · refine ⟨k₂, k₁, hgt, ?_, ?_, fun k hk2 hk1 ↦ ?_⟩
    · have hk₂ : k₂ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp hk₂).2
    · have hk₁ : k₁ ∈ S := by rw [hS_eq]; simp
      exact (Finset.mem_filter.mp hk₁).2
    · by_contra hk0
      have hk_le : pz.exp k i ≤ 1 := hpz.1 k i
      have hk1' : pz.exp k i = 1 := by omega
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1'⟩
      rw [hS_eq] at hkS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkS
      rcases hkS with rfl | rfl <;> contradiction

private lemma depPart_eval_dotProduct {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (d : Fin n → ℝ) (α : Fin r → ℝ) :
    dotProduct (pz.depPart.eval α 0) d =
      ∑ i : Fin h, dotProduct (pz.depCol i) d * pz.monomial α i := by
  simp only [dotProduct, eval_apply, depPart_center, depPart_depGen, depPart_monomial,
    Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [depCol_apply]
  ring

/-- Exact corner reduction for linear optimization over any bilinear polynomial zonotope:
$\inf_{x \in \mathcal{PZ}} x^T d = c^T d - \sum_j |G_I(\cdot, j)^T d| +
\inf_{\alpha \in \{-1, 1\}^r} \sum_i (G_D(\cdot, i)^T d) \prod_k \alpha_k^{E(k,i)}$. -/
theorem IsBilinear.sInf_dotProduct_eq {n r h q : ℕ} {pz : PolynomialZonotope n r h q}
    (hpz : pz.IsBilinear) (d : Fin n → ℝ) :
    sInf ((fun x ↦ dotProduct x d) '' pz.toSet) =
      dotProduct pz.center d - ∑ j : Fin q, |dotProduct (pz.indepCol j) d| +
        sInf ((fun α : Fin r → ℝ ↦
          ∑ i : Fin h, dotProduct (pz.depCol i) d * pz.monomial α i) '' unitCorners r) := by
  classical
  rw [pz.sInf_dotProduct_eq_add, pz.indepZonotope.sInf_dotProduct_eq]
  simp only [indepZonotope_center]
  have hcol : ∀ j : Fin q, pz.indepZonotope.col j = pz.indepCol j := fun _ ↦ rfl
  simp_rw [hcol]
  congr 1
  let supp : Fin h → Finset (Fin r) := fun i ↦
    Finset.univ.filter (fun k : Fin r ↦ pz.exp k i = 1)
  let a : Finset (Fin r) → ℝ := fun I ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ supp i = I), dotProduct (pz.depCol i) d
  have hpoly_eq : ∀ α : Fin r → ℝ,
      (∑ i : Fin h, dotProduct (pz.depCol i) d * pz.monomial α i) = multiAffineEval r a α := by
    intro α
    rw [multiAffineEval_def]
    simp_rw [a, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp [monomial_eq_prod_support pz hpz.1 α i, supp]
  have himg_dep : (fun x₂ ↦ dotProduct x₂ d) '' pz.depPart.toSet =
      multiAffineEval r a '' unitBox r := by
    ext y
    simp only [Set.mem_image, mem_toSet_iff, mem_unitBox_iff]
    constructor
    · rintro ⟨_, ⟨α, _, hα, _, rfl⟩, rfl⟩
      exact ⟨α, hα, ((depPart_eval_dotProduct pz d α).trans (hpoly_eq α)).symm⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨pz.depPart.eval α 0, ⟨α, 0, hα, fun j ↦ Fin.elim0 j, rfl⟩,
        (depPart_eval_dotProduct pz d α).trans (hpoly_eq α)⟩
  have himg_cor : (fun α : Fin r → ℝ ↦
      ∑ i : Fin h, dotProduct (pz.depCol i) d * pz.monomial α i) '' unitCorners r =
      multiAffineEval r a '' unitCorners r := by
    ext y
    simp only [Set.mem_image, hpoly_eq]
  rw [himg_dep, himg_cor, sInf_multiAffineEval_unitBox_eq]

end PolynomialZonotope

/-- Objective function $\sum_{i < j} a_{i, j} x_i x_j$ of the bilinear optimization problem. -/
def bilinearFormEval (r : ℕ) (a : Fin r → Fin r → ℝ) (x : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j then a i j * x i * x j else 0

lemma bilinearFormEval_def (r : ℕ) (a : Fin r → Fin r → ℝ) (x : Fin r → ℝ) :
    bilinearFormEval r a x = ∑ i : Fin r, ∑ j : Fin r, if i < j then a i j * x i * x j else 0 :=
  rfl

/-- Corner attainment for bilinear forms on $[-1, 1]^r$:
$\inf_{x \in [-1, 1]^r} \sum_{i < j} a_{i, j} x_i x_j =
\inf_{x \in \{-1, 1\}^r} \sum_{i < j} a_{i, j} x_i x_j$. -/
theorem sInf_bilinearFormEval_unitBox_eq (r : ℕ) (a : Fin r → Fin r → ℝ) :
    sInf (bilinearFormEval r a '' unitBox r) = sInf (bilinearFormEval r a '' unitCorners r) := by
  classical
  let coeff : Finset (Fin r) → ℝ := fun I ↦
    ∑ i : Fin r, ∑ j : Fin r, if i < j ∧ ({i, j} : Finset (Fin r)) = I then a i j else 0
  have heq : ∀ x : Fin r → ℝ, bilinearFormEval r a x = multiAffineEval r coeff x := by
    intro x
    rw [bilinearFormEval_def, multiAffineEval_def]
    simp_rw [coeff, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun I i ↦
      ∑ j : Fin r, (if i < j ∧ ({i, j} : Finset (Fin r)) = I then a i j else 0) *
        ∏ k ∈ I, x k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (f := fun I j ↦
      (if i < j ∧ ({i, j} : Finset (Fin r)) = I then a i j else 0) * ∏ k ∈ I, x k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · have hne : i ≠ j := ne_of_lt hij
      simp only [hij, ↓reduceIte, true_and]
      simp [Finset.prod_pair hne, mul_assoc]
    · simp [hij]
  have hb1 : bilinearFormEval r a '' unitBox r = multiAffineEval r coeff '' unitBox r := by
    ext y; simp [heq]
  have hb2 : bilinearFormEval r a '' unitCorners r = multiAffineEval r coeff '' unitCorners r := by
    ext y; simp [heq]
  rw [hb1, hb2, sInf_multiAffineEval_unitBox_eq]

/-! ### Minimum Edge-Deletion Graph Bipartization and Variational Identity -/

/-- Ordered edge set $\{(i, j) \in V \times V \mid i < j \wedge \{i, j\} \in E\}$ of a finite
simple graph `G`. -/
def orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2

lemma orderedEdges_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    orderedEdges G = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 :=
  rfl

@[simp, grind =]
lemma mem_orderedEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n × Fin n) :
    p ∈ orderedEdges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  simp [orderedEdges]

private lemma orderedEdges_pair_injOn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) (hS : S ⊆ orderedEdges G) :
    Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) S := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := (mem_orderedEdges_iff G p₁).mp (hS hp₁)
  have h2 := (mem_orderedEdges_iff G p₂).mp (hS hp₂)
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · exfalso; exact lt_asymm h1.1 (ha ▸ hb ▸ h2.1)

/-- Cardinality of `orderedEdges G` equals `G.edgeFinset.card`. -/
theorem card_orderedEdges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (orderedEdges G).card = G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact G.mem_edgeFinset.mpr ((mem_orderedEdges_iff G p).mp hp).2
  · exact orderedEdges_pair_injOn G (orderedEdges G) Finset.Subset.rfl
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact ⟨(u, v), (mem_orderedEdges_iff G (u, v)).mpr ⟨huv, hadj⟩, rfl⟩
      · exact (G.ne_of_adj hadj rfl).elim
      · exact ⟨(v, u), (mem_orderedEdges_iff G (v, u)).mpr ⟨hvu, hadj.symm⟩, Sym2.eq_swap⟩

private lemma bot_isBipartite (n : ℕ) : (⊥ : SimpleGraph (Fin n)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ h.elim⟩

/-- Minimum number $\delta_G$ of edges that must be deleted from `G` to obtain a bipartite
graph. -/
noncomputable def minEdgeDeletionBipartite {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 (Fin n)),
    F ⊆ G.edgeFinset ∧ (G.deleteEdges (F : Set (Sym2 (Fin n)))).IsBipartite ∧ F.card = k}

private lemma exists_bipartition_of_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (c : Fin n → Bool) :
    ∃ F : Finset (Sym2 (Fin n)), F ⊆ G.edgeFinset ∧
      (G.deleteEdges (F : Set (Sym2 (Fin n)))).IsBipartite ∧
      F.card = ((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card := by
  classical
  let E_mono : Finset (Fin n × Fin n) := (orderedEdges G).filter fun p ↦ c p.1 == c p.2
  let F : Finset (Sym2 (Fin n)) := E_mono.image fun p ↦ s(p.1, p.2)
  have hF_sub : F ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr ((mem_orderedEdges_iff G p).mp (Finset.mem_filter.mp hp).1).2
  have hcol : (G.deleteEdges (F : Set (Sym2 (Fin n)))).Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v ↦ if c v then 1 else 0) fun {u v} hadj ↦ by
      rw [SimpleGraph.deleteEdges_adj] at hadj
      rcases hadj with ⟨hG, hnF⟩
      intro heq
      have hceq : c u = c v := by
        cases hcu : c u <;> cases hcv : c v <;> simp_all
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hp : (u, v) ∈ E_mono := Finset.mem_filter.mpr
          ⟨(mem_orderedEdges_iff G (u, v)).mpr ⟨huv, hG⟩, beq_iff_eq.mpr hceq⟩
        exact hnF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), hp, rfl⟩))
      · exact G.ne_of_adj hG rfl
      · have hp : (v, u) ∈ E_mono := Finset.mem_filter.mpr
          ⟨(mem_orderedEdges_iff G (v, u)).mpr ⟨hvu, hG.symm⟩, beq_iff_eq.mpr hceq.symm⟩
        exact hnF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, u), hp, Sym2.eq_swap⟩))
  exact ⟨F, hF_sub, ⟨hcol⟩,
    Finset.card_image_of_injOn (orderedEdges_pair_injOn G E_mono (Finset.filter_subset _ _))⟩

/-- Characterization of `minEdgeDeletionBipartite G ≤ b` via 2-colorings of `Fin n`. -/
theorem minEdgeDeletionBipartite_le_iff_exists_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : ℕ) :
    minEdgeDeletionBipartite G ≤ b ↔
      ∃ c : Fin n → Bool, ((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card ≤ b := by
  classical
  constructor
  · intro hle
    have hne : {k : ℕ | ∃ F : Finset (Sym2 (Fin n)),
        F ⊆ G.edgeFinset ∧ (G.deleteEdges (F : Set (Sym2 (Fin n)))).IsBipartite ∧
        F.card = k}.Nonempty :=
      ⟨G.edgeFinset.card, G.edgeFinset, Finset.Subset.rfl, by simpa using bot_isBipartite n, rfl⟩
    obtain ⟨F, _, hbipart, hcard⟩ := Nat.sInf_mem hne
    change F.card = minEdgeDeletionBipartite G at hcard
    obtain ⟨col⟩ := hbipart
    let c : Fin n → Bool := fun v ↦ decide (col v = 0)
    have hsub : (orderedEdges G).filter (fun p ↦ c p.1 == c p.2) ⊆
        (orderedEdges G).filter (fun p ↦ s(p.1, p.2) ∈ F) := by
      intro p hp
      rw [Finset.mem_filter, mem_orderedEdges_iff] at hp ⊢
      refine ⟨hp.1, ?_⟩
      by_contra hnF
      have hadj : (G.deleteEdges (F : Set (Sym2 (Fin n)))).Adj p.1 p.2 :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hp.1.2, hnF⟩
      have hne_col : col p.1 ≠ col p.2 := col.valid hadj
      have hceq : decide (col p.1 = 0) = decide (col p.2 = 0) := beq_iff_eq.mp hp.2
      have h1 : (col p.1).1 < 2 := (col p.1).2
      have h2 : (col p.2).1 < 2 := (col p.2).2
      by_cases h10 : col p.1 = 0
      · have h20 : col p.2 = 0 := by simpa [h10] using hceq.symm
        exact hne_col (h10.trans h20.symm)
      · have h20 : col p.2 ≠ 0 := by simpa [h10] using hceq
        have h1v : (col p.1).1 = 1 := by have : (col p.1).1 ≠ 0 := fun h ↦ h10 (Fin.ext h); omega
        have h2v : (col p.2).1 = 1 := by have : (col p.2).1 ≠ 0 := fun h ↦ h20 (Fin.ext h); omega
        exact hne_col (Fin.ext (h1v.trans h2v.symm))
    have hcard_flt : ((orderedEdges G).filter (fun p ↦ s(p.1, p.2) ∈ F)).card ≤ F.card :=
      Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2))
        (fun _ hp ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hp).2)
        (orderedEdges_pair_injOn G _ (Finset.filter_subset _ _))
    exact ⟨c, (Finset.card_le_card hsub).trans (hcard_flt.trans (hcard.le.trans hle))⟩
  · rintro ⟨c, hc⟩
    obtain ⟨F, hF_sub, hbip, hcard⟩ := exists_bipartition_of_coloring G c
    have hle : minEdgeDeletionBipartite G ≤ F.card :=
      Nat.sInf_le ⟨F, hF_sub, hbip, rfl⟩
    exact hle.trans (hcard.le.trans hc)

/-- List of ordered edges `(i, j)` (`i < j`) of `G`. -/
noncomputable def orderedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (orderedEdges G).toList

lemma orderedEdgeList_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    orderedEdgeList G = (orderedEdges G).toList := rfl

@[simp, grind =]
lemma length_orderedEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (orderedEdgeList G).length = G.edgeFinset.card := by
  rw [orderedEdgeList_def, Finset.length_toList, card_orderedEdges_eq]

private lemma sum_orderedEdgeList_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n × Fin n → ℝ) :
    (∑ i : Fin (orderedEdgeList G).length, f (orderedEdgeList G)[i]) =
      ∑ p ∈ orderedEdges G, f p := by
  have h1 : (∑ i : Fin (orderedEdgeList G).length, f (orderedEdgeList G)[i]) =
      ((orderedEdgeList G).map f).sum := by
    simp
  rw [h1, orderedEdgeList_def, ← List.sum_toFinset f (orderedEdges G).nodup_toList,
    Finset.toList_toFinset]

/-- The 1-dimensional bilinear polynomial zonotope $\mathcal{PZ}(G)$ associated with a graph `G`,
having $n$ dependent factors, $|E|$ dependent generators with weight $1/2$, and exponent `1` on
each edge's two endpoints. -/
noncomputable def bipartiteOptPZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    PolynomialZonotope 1 n (orderedEdgeList G).length 0 where
  center := ![0]
  depGen := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
  exp := Matrix.of fun k i ↦
    if k = (orderedEdgeList G)[i].1 ∨ k = (orderedEdgeList G)[i].2 then 1 else 0

lemma bipartiteOptPZ_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    bipartiteOptPZ G =
      { center := ![0]
        depGen := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
        indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
        exp := Matrix.of fun k i ↦
          if k = (orderedEdgeList G)[i].1 ∨ k = (orderedEdgeList G)[i].2 then 1 else 0 } := rfl

@[simp, grind =]
lemma bipartiteOptPZ_center {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (bipartiteOptPZ G).center = ![0] := rfl

@[simp, grind =]
lemma bipartiteOptPZ_depGen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin 1) (i : Fin (orderedEdgeList G).length) :
    (bipartiteOptPZ G).depGen l i = (1 / 2 : ℝ) := rfl

@[simp, grind =]
lemma bipartiteOptPZ_exp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin n) (i : Fin (orderedEdgeList G).length) :
    (bipartiteOptPZ G).exp k i =
      if k = (orderedEdgeList G)[i].1 ∨ k = (orderedEdgeList G)[i].2 then 1 else 0 := rfl

/-- `bipartiteOptPZ G` is a bilinear polynomial zonotope. -/
theorem isBilinear_bipartiteOptPZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (bipartiteOptPZ G).IsBilinear := by
  classical
  rw [PolynomialZonotope.isBilinear_iff]
  refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
  · simp only [bipartiteOptPZ_exp]
    split_ifs <;> omega
  · have hmem : (orderedEdgeList G)[i] ∈ orderedEdges G :=
      Finset.mem_toList.mp (List.getElem_mem i.2)
    have hne : (orderedEdgeList G)[i].1 ≠ (orderedEdgeList G)[i].2 :=
      ne_of_lt ((mem_orderedEdges_iff G _).mp hmem).1
    have hflt : (Finset.univ.filter
        (fun k : Fin n ↦ k = (orderedEdgeList G)[i].1 ∨ k = (orderedEdgeList G)[i].2)) =
        {(orderedEdgeList G)[i].1, (orderedEdgeList G)[i].2} := by
      ext k; simp
    simp only [bipartiteOptPZ_exp, ← Finset.sum_filter, hflt]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hne]

private lemma bipartiteOptPZ_monomial_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Fin n → ℝ) (i : Fin (orderedEdgeList G).length) :
    (bipartiteOptPZ G).monomial α i =
      α (orderedEdgeList G)[i].1 * α (orderedEdgeList G)[i].2 := by
  classical
  rw [PolynomialZonotope.monomial_def]
  have hmem : (orderedEdgeList G)[i] ∈ orderedEdges G :=
    Finset.mem_toList.mp (List.getElem_mem i.2)
  have hne : (orderedEdgeList G)[i].1 ≠ (orderedEdgeList G)[i].2 :=
    ne_of_lt ((mem_orderedEdges_iff G _).mp hmem).1
  let p := (orderedEdgeList G)[i]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun k ↦ k = p.1 ∨ k = p.2) (fun k ↦ α k ^ (bipartiteOptPZ G).exp k i)
  rw [← hsplit]
  have hflt : Finset.univ.filter (fun k : Fin n ↦ k = p.1 ∨ k = p.2) = {p.1, p.2} := by
    ext k; simp
  have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k = p.1 ∨ k = p.2),
      α k ^ (bipartiteOptPZ G).exp k i) = α p.1 * α p.2 := by
    rw [hflt, Finset.prod_pair hne]
    simp [p]
  have h0 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k = p.1 ∨ k = p.2)),
      α k ^ (bipartiteOptPZ G).exp k i) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hnot : ¬ (k = p.1 ∨ k = p.2) := (Finset.mem_filter.mp hk).2
    dsimp only [p] at hnot
    rw [bipartiteOptPZ_exp, ite_eq_right fun h ↦ (hnot h).elim, pow_zero]
  rw [h1, h0, mul_one]

private lemma coloring_mono_card_eq_half_add {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (c : Fin n → Bool) :
    (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) =
      (G.edgeFinset.card : ℝ) / 2 +
        ∑ p ∈ orderedEdges G,
          (1 / 2 : ℝ) * ((if c p.1 then (1 : ℝ) else -1) * (if c p.2 then 1 else -1)) := by
  let α : Fin n → ℝ := fun v ↦ if c v then 1 else -1
  have hterm : ∀ p ∈ orderedEdges G,
      (if c p.1 == c p.2 then (1 : ℝ) else 0) = (1 / 2 : ℝ) + (1 / 2 : ℝ) * (α p.1 * α p.2) := by
    intro p _
    cases h1 : c p.1 <;> cases h2 : c p.2 <;> simp [α, h1, h2] <;> norm_num
  have hcard : (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) =
      ∑ p ∈ orderedEdges G, (if c p.1 == c p.2 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hcard, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, card_orderedEdges_eq]
  ring

private lemma corner_coloring_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Fin n → ℝ} (hα : α ∈ unitCorners n) :
    ∃ c : Fin n → Bool,
      (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) =
        (G.edgeFinset.card : ℝ) / 2 +
          ∑ p ∈ orderedEdges G, (1 / 2 : ℝ) * (α p.1 * α p.2) := by
  refine ⟨fun v ↦ decide (α v = 1), ?_⟩
  have hαc : ∀ v, (if decide (α v = 1) then (1 : ℝ) else -1) = α v := fun v ↦ by
    rcases hα v with h | h <;> rw [h] <;> norm_num
  have hc_eq := coloring_mono_card_eq_half_add G (fun v ↦ decide (α v = 1))
  simp_rw [hαc] at hc_eq
  exact hc_eq

/-- **Exact variational identity for minimum edge-deletion graph bipartization**:
$\delta_G = \frac{|E|}{2} + \inf_{y \in \mathcal{PZ}(G)} y_0$. -/
theorem minEdgeDeletionBipartite_eq_add_sInf {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (minEdgeDeletionBipartite G : ℝ) =
      (G.edgeFinset.card : ℝ) / 2 +
        sInf ((fun y ↦ dotProduct y ![1]) '' (bipartiteOptPZ G).toSet) := by
  have hbilin := isBilinear_bipartiteOptPZ G
  rw [hbilin.sInf_dotProduct_eq ![1]]
  simp only [bipartiteOptPZ_center, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hzero : dotProduct (![0] : Fin 1 → ℝ) ![1] = 0 := by simp [dotProduct]
  rw [hzero, zero_add]
  let obj : (Fin n → ℝ) → ℝ := fun α ↦ ∑ p ∈ orderedEdges G, (1 / 2 : ℝ) * (α p.1 * α p.2)
  have hobj_eq : ∀ α : Fin n → ℝ,
      (∑ i : Fin (orderedEdgeList G).length,
        dotProduct ((bipartiteOptPZ G).depCol i) ![1] * (bipartiteOptPZ G).monomial α i) =
      obj α := by
    intro α
    have hterm : ∀ i : Fin (orderedEdgeList G).length,
        dotProduct ((bipartiteOptPZ G).depCol i) ![1] * (bipartiteOptPZ G).monomial α i =
          (1 / 2 : ℝ) * (α (orderedEdgeList G)[i].1 * α (orderedEdgeList G)[i].2) := by
      intro i
      rw [bipartiteOptPZ_monomial_eq]
      simp [dotProduct, PolynomialZonotope.depCol_apply]
    simp_rw [hterm]
    exact sum_orderedEdgeList_eq G fun p ↦ (1 / 2 : ℝ) * (α p.1 * α p.2)
  have himg_eq : (fun α : Fin n → ℝ ↦
      ∑ i : Fin (orderedEdgeList G).length,
        dotProduct ((bipartiteOptPZ G).depCol i) ![1] * (bipartiteOptPZ G).monomial α i) ''
      unitCorners n = obj '' unitCorners n := by
    ext z; simp only [Set.mem_image, hobj_eq]
  rw [himg_eq]
  have hne_cor : (obj '' unitCorners n).Nonempty := (unitCorners_nonempty n).image _
  have hbdd_cor : BddBelow (obj '' unitCorners n) := by
    refine ⟨-((G.edgeFinset.card : ℝ) / 2), ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨c, hc_eq⟩ := corner_coloring_identity G hα
    have h0 : (0 : ℝ) ≤ (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) :=
      Nat.cast_nonneg _
    change -((G.edgeFinset.card : ℝ) / 2) ≤ obj α
    linarith
  have hle1 : (minEdgeDeletionBipartite G : ℝ) ≤
      (G.edgeFinset.card : ℝ) / 2 + sInf (obj '' unitCorners n) := by
    have hsub : (minEdgeDeletionBipartite G : ℝ) - (G.edgeFinset.card : ℝ) / 2 ≤
        sInf (obj '' unitCorners n) := by
      refine le_csInf hne_cor ?_
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨c, hc_eq⟩ := corner_coloring_identity G hα
      have hmin_le : minEdgeDeletionBipartite G ≤
          ((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card :=
        (minEdgeDeletionBipartite_le_iff_exists_coloring G _).mpr ⟨c, le_rfl⟩
      have hmin_real : (minEdgeDeletionBipartite G : ℝ) ≤
          (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) :=
        Nat.cast_le.mpr hmin_le
      change (minEdgeDeletionBipartite G : ℝ) - (G.edgeFinset.card : ℝ) / 2 ≤ obj α
      linarith
    linarith
  have hle2 : (G.edgeFinset.card : ℝ) / 2 + sInf (obj '' unitCorners n) ≤
      (minEdgeDeletionBipartite G : ℝ) := by
    obtain ⟨c, hc⟩ :=
      (minEdgeDeletionBipartite_le_iff_exists_coloring G (minEdgeDeletionBipartite G)).mp le_rfl
    let α : Fin n → ℝ := fun v ↦ if c v then 1 else -1
    have hα : α ∈ unitCorners n := fun v ↦ by
      dsimp only [α]
      split_ifs <;> simp
    have hsInf_le : sInf (obj '' unitCorners n) ≤ obj α :=
      csInf_le hbdd_cor ⟨α, hα, rfl⟩
    have hc_eq := coloring_mono_card_eq_half_add G c
    have hc_real : (((orderedEdges G).filter fun p ↦ c p.1 == c p.2).card : ℝ) ≤
        (minEdgeDeletionBipartite G : ℝ) := Nat.cast_le.mpr hc
    change (G.edgeFinset.card : ℝ) / 2 + sInf (obj '' unitCorners n) ≤ _
    linarith
  exact le_antisymm hle1 hle2

end Papers.arxiv_2305_09901

