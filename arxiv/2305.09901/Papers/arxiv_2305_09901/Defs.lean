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

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Zonotopes and Polynomial Zonotopes

Formalizes zonotopes, sparse polynomial zonotopes, their Minkowski sum decomposition into
independent zonotope and dependent polynomial parts, their $\ell_1$-normed embeddings in
`PiLp 1 (fun _ : Fin n ↦ ℝ)`, and the running planar example.

## Main declarations

- `Zonotope`: `n`-dimensional zonotope with `p` generators, evaluation map `Zonotope.eval`,
  carrier set `Zonotope.toSet`, bridge `Zonotope.toSet_eq_vadd_zonotope` to `Convex.zonotope`,
  convexity `Zonotope.convex`, and compactness `Zonotope.isCompact`.
- `PolynomialZonotope`: `n`-dimensional sparse polynomial zonotope with center `center`,
  dependent generator matrix `depGen`, independent generator matrix `indepGen`, and nonnegative
  integer exponent matrix `exp`.
- `PolynomialZonotope.indepZonotope`, `PolynomialZonotope.depOnly`, `PolynomialZonotope.depPart`,
  `PolynomialZonotope.toSet_eq_add`: Minkowski sum decomposition
  $\mathcal{PZ} = \mathcal{Z}_I \oplus \mathcal{PZ}_D$.
- `Zonotope.toSetLp`, `PolynomialZonotope.toSetLp`: embeddings into `PiLp 1` equipped with the
  $\ell_1$ vector norm $\|x\|_1 = \sum_i |x_i|$.
- `example1PZ`, `example1PZ_toSet_eq`, `example1PZ_minkowski_eq`: the 2-dimensional polynomial
  zonotope example with $q = 1$, $r = 2$, $h = 3$.

## Source correspondence

- `prelimary.tex` (Section 2, `arXiv:2305.09901v1`):
  - Definition 1 (`Zonotope`): `Zonotope`, `Zonotope.toSet`.
  - Definition 2: `PolynomialZonotope`,
    `PolynomialZonotope.toSet`.
  - Minkowski decomposition $\mathcal{PZ} = \mathcal{Z}_I \oplus \mathcal{PZ}_D$ (lines 59–69) and
    dependent-only shorthand $\langle G_D, E \rangle_{\mathcal{PZ}}$ (line 75):
    `PolynomialZonotope.indepZonotope`, `PolynomialZonotope.depOnly`,
    `PolynomialZonotope.depPart`, `PolynomialZonotope.toSet_eq_add`.
  - Example 1: `example1PZ`, `example1PZ_toSet_eq`,
    `example1PZ_minkowski_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2305_09901

/-! ### Zonotopes -/

/-- An `n`-dimensional **zonotope** with `p` generators, represented by a center vector
`center : Fin n → ℝ` and a generator matrix `gen : Matrix (Fin n) (Fin p) ℝ`. -/
@[ext]
structure Zonotope (n p : ℕ) where
  /-- Center vector $c \in \mathbb{R}^n$. -/
  center : Fin n → ℝ
  /-- Generator matrix $G \in \mathbb{R}^{n \times p}$ whose columns are the generators. -/
  gen : Matrix (Fin n) (Fin p) ℝ

namespace Zonotope

/-- The `j`-th generator column $G(\cdot, j) \in \mathbb{R}^n$ of a zonotope `Z`. -/
def col {n p : ℕ} (Z : Zonotope n p) (j : Fin p) : Fin n → ℝ := fun i ↦ Z.gen i j

lemma col_def {n p : ℕ} (Z : Zonotope n p) (j : Fin p) :
    Z.col j = fun i ↦ Z.gen i j := rfl

@[simp, grind =]
lemma col_apply {n p : ℕ} (Z : Zonotope n p) (j : Fin p) (i : Fin n) :
    Z.col j i = Z.gen i j := rfl

/-- Evaluation of the affine map $c + \sum_{j=1}^p \alpha_j G(\cdot, j)$ at factor vector
`α : Fin p → ℝ`. -/
def eval {n p : ℕ} (Z : Zonotope n p) (α : Fin p → ℝ) : Fin n → ℝ :=
  fun i ↦ Z.center i + ∑ j : Fin p, α j * Z.gen i j

lemma eval_def {n p : ℕ} (Z : Zonotope n p) (α : Fin p → ℝ) :
    Z.eval α = fun i ↦ Z.center i + ∑ j : Fin p, α j * Z.gen i j := rfl

@[simp, grind =]
lemma eval_apply {n p : ℕ} (Z : Zonotope n p) (α : Fin p → ℝ) (i : Fin n) :
    Z.eval α i = Z.center i + ∑ j : Fin p, α j * Z.gen i j := rfl

lemma eval_eq_add_sum_col {n p : ℕ} (Z : Zonotope n p) (α : Fin p → ℝ) :
    Z.eval α = Z.center + ∑ j : Fin p, α j • Z.col j := by
  ext i
  simp [eval_apply, col_apply]

lemma continuous_eval {n p : ℕ} (Z : Zonotope n p) : Continuous Z.eval := by
  refine continuous_pi fun i ↦ ?_
  simp only [eval_apply]
  fun_prop

/-- The subset of $\mathbb{R}^n$ represented by a zonotope `Z`, namely the image of $[-1, 1]^p$
under `Z.eval`. -/
def toSet {n p : ℕ} (Z : Zonotope n p) : Set (Fin n → ℝ) :=
  {x | ∃ α : Fin p → ℝ, (∀ j, α j ∈ Set.Icc (-1 : ℝ) 1) ∧ Z.eval α = x}

lemma toSet_def {n p : ℕ} (Z : Zonotope n p) :
    Z.toSet = {x | ∃ α : Fin p → ℝ, (∀ j, α j ∈ Set.Icc (-1 : ℝ) 1) ∧ Z.eval α = x} := rfl

@[simp, grind =]
lemma mem_toSet_iff {n p : ℕ} (Z : Zonotope n p) (x : Fin n → ℝ) :
    x ∈ Z.toSet ↔ ∃ α : Fin p → ℝ, (∀ j, α j ∈ Set.Icc (-1 : ℝ) 1) ∧ Z.eval α = x := Iff.rfl

/-- The center `Z.center` belongs to `Z.toSet`. -/
theorem center_mem_toSet {n p : ℕ} (Z : Zonotope n p) : Z.center ∈ Z.toSet :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, by ext i; simp [eval_apply]⟩

/-- Every zonotope `Z.toSet` is nonempty. -/
theorem toSet_nonempty {n p : ℕ} (Z : Zonotope n p) : Z.toSet.Nonempty :=
  ⟨Z.center, Z.center_mem_toSet⟩

/-- Exact relation between $[-1, 1]$-weighted zonotopes `Z.toSet` and $[0, 1]$-weighted
`Convex.zonotope`: translating `(Z.center - ∑ j, Z.col j) +ᵥ Convex.zonotope univ (2 • Z.col)`
yields `Z.toSet`. -/
theorem toSet_eq_vadd_zonotope {n p : ℕ} (Z : Zonotope n p) :
    Z.toSet =
      (Z.center - ∑ j : Fin p, Z.col j) +ᵥ
        Convex.zonotope Finset.univ (fun j ↦ (2 : ℝ) • Z.col j) := by
  ext x
  simp only [mem_toSet_iff, Set.mem_vadd_set, Convex.mem_zonotope_iff, Finset.mem_univ,
    forall_true_left, vadd_eq_add]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨_, ⟨fun j ↦ (α j + 1) / 2, fun j ↦ ?_, rfl⟩, ?_⟩
    · have h1 := (hα j).1
      have h2 := (hα j).2
      constructor <;> linarith
    · rw [eval_eq_add_sum_col]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        col_apply]
      have hterm : ∀ j : Fin p, (α j + 1) / 2 * (2 * Z.gen i j) = α j * Z.gen i j + Z.gen i j :=
        fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      ring
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun j ↦ 2 * w j - 1, fun j ↦ ?_, ?_⟩
    · have h1 := (hw j).1
      have h2 := (hw j).2
      constructor <;> linarith
    · rw [eval_eq_add_sum_col]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        col_apply]
      have hterm : ∀ j : Fin p, (2 * w j - 1) * Z.gen i j = w j * (2 * Z.gen i j) - Z.gen i j :=
        fun j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      ring

/-- Every zonotope `Z.toSet` is convex. -/
theorem convex {n p : ℕ} (Z : Zonotope n p) : Convex ℝ Z.toSet := by
  rw [toSet_eq_vadd_zonotope]
  exact (Convex.convex_zonotope Finset.univ (fun j ↦ (2 : ℝ) • Z.col j)).vadd _

/-- Every zonotope `Z.toSet` is compact. -/
theorem isCompact {n p : ℕ} (Z : Zonotope n p) : IsCompact Z.toSet := by
  rw [toSet_eq_vadd_zonotope]
  exact (Convex.isPolytope_zonotope Finset.univ (fun j ↦ (2 : ℝ) • Z.col j)).isCompact.vadd _

/-- Image of `Z.toSet` in `PiLp 1 (fun _ : Fin n ↦ ℝ)` under the $\ell_1$ norm. -/
def toSetLp {n p : ℕ} (Z : Zonotope n p) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  (WithLp.equiv 1 (Fin n → ℝ)).symm '' Z.toSet

lemma toSetLp_def {n p : ℕ} (Z : Zonotope n p) :
    Z.toSetLp = (WithLp.equiv 1 (Fin n → ℝ)).symm '' Z.toSet := rfl

@[simp, grind =]
lemma mem_toSetLp_iff {n p : ℕ} (Z : Zonotope n p) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    x ∈ Z.toSetLp ↔ WithLp.equiv 1 (Fin n → ℝ) x ∈ Z.toSet :=
  ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.equiv 1 (Fin n → ℝ) x, hx, rfl⟩⟩

end Zonotope

/-! ### Sparse Polynomial Zonotopes -/

/-- An `n`-dimensional **sparse polynomial zonotope** with `r` dependent factors, `h` dependent
generator terms, and `q` independent factors, represented by center $c \in \mathbb{R}^n$,
dependent generator matrix $G_D \in \mathbb{R}^{n \times h}$, independent generator matrix
$G_I \in \mathbb{R}^{n \times q}$, and exponent matrix $E \in \mathbb{N}^{r \times h}$. -/
@[ext]
structure PolynomialZonotope (n r h q : ℕ) where
  /-- Center vector $c \in \mathbb{R}^n$. -/
  center : Fin n → ℝ
  /-- Dependent generator matrix $G_D \in \mathbb{R}^{n \times h}$. -/
  depGen : Matrix (Fin n) (Fin h) ℝ
  /-- Independent generator matrix $G_I \in \mathbb{R}^{n \times q}$. -/
  indepGen : Matrix (Fin n) (Fin q) ℝ
  /-- Nonnegative integer exponent matrix $E \in \mathbb{N}^{r \times h}$. -/
  exp : Matrix (Fin r) (Fin h) ℕ

namespace PolynomialZonotope

/-- The `i`-th dependent generator column $G_D(\cdot, i) \in \mathbb{R}^n$. -/
def depCol {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (i : Fin h) : Fin n → ℝ :=
  fun l ↦ pz.depGen l i

lemma depCol_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (i : Fin h) :
    pz.depCol i = fun l ↦ pz.depGen l i := rfl

@[simp, grind =]
lemma depCol_apply {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (i : Fin h) (l : Fin n) :
    pz.depCol i l = pz.depGen l i := rfl

/-- The `j`-th independent generator column $G_I(\cdot, j) \in \mathbb{R}^n$. -/
def indepCol {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (j : Fin q) : Fin n → ℝ :=
  fun l ↦ pz.indepGen l j

lemma indepCol_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (j : Fin q) :
    pz.indepCol j = fun l ↦ pz.indepGen l j := rfl

@[simp, grind =]
lemma indepCol_apply {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (j : Fin q) (l : Fin n) :
    pz.indepCol j l = pz.indepGen l j := rfl

/-- The `i`-th dependent monomial $\prod_{k=1}^r \alpha_k^{E(k, i)}$ evaluated at `α`. -/
def monomial {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (α : Fin r → ℝ) (i : Fin h) : ℝ :=
  ∏ k : Fin r, α k ^ pz.exp k i

lemma monomial_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (α : Fin r → ℝ) (i : Fin h) :
    pz.monomial α i = ∏ k : Fin r, α k ^ pz.exp k i := rfl

/-- Evaluation of the polynomial zonotope map
$c + \sum_{i=1}^h (\prod_k \alpha_k^{E(k,i)}) G_D(\cdot, i) + \sum_{j=1}^q \beta_j G_I(\cdot, j)$
at factor vectors `α : Fin r → ℝ` and `β : Fin q → ℝ`. -/
def eval {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (α : Fin r → ℝ) (β : Fin q → ℝ) : Fin n → ℝ :=
  fun l ↦ pz.center l + ∑ i : Fin h, pz.monomial α i * pz.depGen l i +
    ∑ j : Fin q, β j * pz.indepGen l j

lemma eval_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (α : Fin r → ℝ) (β : Fin q → ℝ) :
    pz.eval α β = fun l ↦ pz.center l + ∑ i : Fin h, pz.monomial α i * pz.depGen l i +
      ∑ j : Fin q, β j * pz.indepGen l j := rfl

@[simp, grind =]
lemma eval_apply {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (α : Fin r → ℝ) (β : Fin q → ℝ) (l : Fin n) :
    pz.eval α β l = pz.center l + ∑ i : Fin h, pz.monomial α i * pz.depGen l i +
      ∑ j : Fin q, β j * pz.indepGen l j := rfl

lemma continuous_eval {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    Continuous (fun p : (Fin r → ℝ) × (Fin q → ℝ) ↦ pz.eval p.1 p.2) := by
  refine continuous_pi fun l ↦ ?_
  simp only [eval_apply, monomial_def]
  fun_prop

/-- The subset of $\mathbb{R}^n$ represented by a polynomial zonotope `pz`, namely the image of
$[-1, 1]^r \times [-1, 1]^q$ under `pz.eval`. -/
def toSet {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : Set (Fin n → ℝ) :=
  {x | ∃ (α : Fin r → ℝ) (β : Fin q → ℝ),
    (∀ k, α k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j, β j ∈ Set.Icc (-1 : ℝ) 1) ∧ pz.eval α β = x}

lemma toSet_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSet = {x | ∃ (α : Fin r → ℝ) (β : Fin q → ℝ),
      (∀ k, α k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j, β j ∈ Set.Icc (-1 : ℝ) 1) ∧ pz.eval α β = x} := rfl

@[simp, grind =]
lemma mem_toSet_iff {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (x : Fin n → ℝ) :
    x ∈ pz.toSet ↔ ∃ (α : Fin r → ℝ) (β : Fin q → ℝ),
      (∀ k, α k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j, β j ∈ Set.Icc (-1 : ℝ) 1) ∧
      pz.eval α β = x := Iff.rfl

/-- Every point `pz.eval α β` with `α ∈ [-1, 1]^r` and `β ∈ [-1, 1]^q` belongs to `pz.toSet`. -/
theorem eval_mem_toSet {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    {α : Fin r → ℝ} {β : Fin q → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (-1 : ℝ) 1) (hβ : ∀ j, β j ∈ Set.Icc (-1 : ℝ) 1) :
    pz.eval α β ∈ pz.toSet :=
  ⟨α, β, hα, hβ, rfl⟩

/-- Every polynomial zonotope `pz.toSet` is nonempty. -/
theorem toSet_nonempty {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : pz.toSet.Nonempty :=
  ⟨pz.eval 0 0, pz.eval_mem_toSet (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)⟩

/-- Every polynomial zonotope `pz.toSet` is compact as the continuous image of the compact box
$[-1, 1]^r \times [-1, 1]^q$. -/
theorem isCompact {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : IsCompact pz.toSet := by
  let B₁ : Set (Fin r → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  let B₂ : Set (Fin q → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hB : IsCompact (B₁ ×ˢ B₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have himg : (fun p : (Fin r → ℝ) × (Fin q → ℝ) ↦ pz.eval p.1 p.2) '' (B₁ ×ˢ B₂) = pz.toSet := by
    ext x
    dsimp only [B₁, B₂]
    simp only [Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
      Prod.exists, PolynomialZonotope.mem_toSet_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, b, ha, hb, h⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩
  rw [← himg]
  exact hB.image pz.continuous_eval

/-- The independent zonotope part $\mathcal{Z}_I = \langle c, G_I \rangle_{\mathcal{Z}}$ of `pz`. -/
def indepZonotope {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : Zonotope n q where
  center := pz.center
  gen := pz.indepGen

lemma indepZonotope_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.indepZonotope = ⟨pz.center, pz.indepGen⟩ := rfl

@[simp, grind =]
lemma indepZonotope_center {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.indepZonotope.center = pz.center := rfl

@[simp, grind =]
lemma indepZonotope_gen {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.indepZonotope.gen = pz.indepGen := rfl

/-- Shorthand $\langle G_D, E \rangle_{\mathcal{PZ}}$ for a polynomial zonotope with zero center
and zero independent generators (`q = 0`). -/
def depOnly {n r h : ℕ} (depGen : Matrix (Fin n) (Fin h) ℝ)
    (exp : Matrix (Fin r) (Fin h) ℕ) : PolynomialZonotope n r h 0 where
  center := 0
  depGen := depGen
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
  exp := exp

lemma depOnly_def {n r h : ℕ} (depGen : Matrix (Fin n) (Fin h) ℝ)
    (exp : Matrix (Fin r) (Fin h) ℕ) :
    depOnly depGen exp = ⟨0, depGen, Matrix.of fun _ j ↦ Fin.elim0 j, exp⟩ := rfl

@[simp, grind =]
lemma depOnly_center {n r h : ℕ} (depGen : Matrix (Fin n) (Fin h) ℝ)
    (exp : Matrix (Fin r) (Fin h) ℕ) : (depOnly depGen exp).center = 0 := rfl

@[simp, grind =]
lemma depOnly_depGen {n r h : ℕ} (depGen : Matrix (Fin n) (Fin h) ℝ)
    (exp : Matrix (Fin r) (Fin h) ℕ) : (depOnly depGen exp).depGen = depGen := rfl

@[simp, grind =]
lemma depOnly_exp {n r h : ℕ} (depGen : Matrix (Fin n) (Fin h) ℝ)
    (exp : Matrix (Fin r) (Fin h) ℕ) : (depOnly depGen exp).exp = exp := rfl

/-- The dependent polynomial part
$\mathcal{PZ}_D = \langle G_D, E \rangle_{\mathcal{PZ}}$ of `pz`. -/
def depPart {n r h q : ℕ} (pz : PolynomialZonotope n r h q) : PolynomialZonotope n r h 0 :=
  depOnly pz.depGen pz.exp

lemma depPart_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.depPart = depOnly pz.depGen pz.exp := rfl

@[simp, grind =]
lemma depPart_center {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.depPart.center = 0 := rfl

@[simp, grind =]
lemma depPart_depGen {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.depPart.depGen = pz.depGen := rfl

@[simp, grind =]
lemma depPart_exp {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.depPart.exp = pz.exp := rfl

/-- **Minkowski sum decomposition**: every sparse polynomial zonotope decomposes as
$\mathcal{PZ} = \mathcal{Z}_I \oplus \mathcal{PZ}_D$, the Minkowski sum of its independent
zonotope part and its dependent polynomial part. -/
theorem toSet_eq_add {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSet = pz.indepZonotope.toSet + pz.depPart.toSet := by
  ext x
  simp only [mem_toSet_iff, Set.mem_add, Zonotope.mem_toSet_iff]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨pz.indepZonotope.eval β, ⟨β, hβ, rfl⟩, pz.depPart.eval α 0,
      ⟨α, 0, hα, fun j ↦ Fin.elim0 j, rfl⟩, ?_⟩
    ext l
    simp [eval_apply, Zonotope.eval_apply, depPart_def, depOnly_def, monomial_def]
    ring
  · rintro ⟨_, ⟨β, hβ, rfl⟩, _, ⟨α, _, hα, _, rfl⟩, rfl⟩
    refine ⟨α, β, hα, hβ, ?_⟩
    ext l
    simp [eval_apply, Zonotope.eval_apply, depPart_def, depOnly_def, monomial_def]
    ring

/-- Image of `pz.toSet` in `PiLp 1 (fun _ : Fin n ↦ ℝ)` under the $\ell_1$ vector norm
$\|x\|_1 = \sum_{i=1}^n |x_i|$. -/
def toSetLp {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  (WithLp.equiv 1 (Fin n → ℝ)).symm '' pz.toSet

lemma toSetLp_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSetLp = (WithLp.equiv 1 (Fin n → ℝ)).symm '' pz.toSet := rfl

@[simp, grind =]
lemma mem_toSetLp_iff {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    x ∈ pz.toSetLp ↔ WithLp.equiv 1 (Fin n → ℝ) x ∈ pz.toSet :=
  ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.equiv 1 (Fin n → ℝ) x, hx, rfl⟩⟩

/-- Every `pz.toSetLp` is nonempty in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem toSetLp_nonempty {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSetLp.Nonempty :=
  pz.toSet_nonempty.image _

/-- Every `pz.toSetLp` is compact in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem isCompact_toSetLp {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    IsCompact pz.toSetLp :=
  pz.isCompact.image (PiLp.continuous_toLp 1 (fun _ : Fin n ↦ ℝ))

end PolynomialZonotope

/-! ### Running Planar Example -/

/-- Planar polynomial zonotope with center $[4, 4]^T$, one independent generator $[1, 0]^T$,
and three dependent generators $[2, 0]^T, [1, 2]^T, [2, 2]^T$ with exponent matrix
$\begin{bmatrix} 1 & 0 & 3 \\ 0 & 1 & 1 \end{bmatrix}$. -/
def example1PZ : PolynomialZonotope 2 2 3 1 where
  center := ![4, 4]
  depGen := Matrix.of fun
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 2
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 2
  indepGen := Matrix.of fun
    | 0, 0 => 1
    | 1, 0 => 0
  exp := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 3
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 1

lemma example1PZ_def :
    example1PZ =
      { center := ![4, 4]
        depGen := Matrix.of fun
          | 0, 0 => 2
          | 0, 1 => 1
          | 0, 2 => 2
          | 1, 0 => 0
          | 1, 1 => 2
          | 1, 2 => 2
        indepGen := Matrix.of fun
          | 0, 0 => 1
          | 1, 0 => 0
        exp := Matrix.of fun
          | 0, 0 => 1
          | 0, 1 => 0
          | 0, 2 => 3
          | 1, 0 => 0
          | 1, 1 => 1
          | 1, 2 => 1 } := rfl

@[simp, grind =]
lemma example1PZ_center : example1PZ.center = ![4, 4] := rfl

@[simp, grind =]
lemma example1PZ_depGen (l : Fin 2) (i : Fin 3) :
    example1PZ.depGen l i =
      match l, i with
      | 0, 0 => 2
      | 0, 1 => 1
      | 0, 2 => 2
      | 1, 0 => 0
      | 1, 1 => 2
      | 1, 2 => 2 := rfl

@[simp, grind =]
lemma example1PZ_indepGen (l : Fin 2) (j : Fin 1) :
    example1PZ.indepGen l j = match l, j with | 0, 0 => 1 | 1, 0 => 0 := rfl

@[simp, grind =]
lemma example1PZ_exp (k : Fin 2) (i : Fin 3) :
    example1PZ.exp k i =
      match k, i with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => 3
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 1 := rfl

/-- Explicit coordinate characterization of `example1PZ.toSet`:
$\{[4 + \beta_1 + 2\alpha_1 + \alpha_2 + 2\alpha_1^3\alpha_2,
4 + 2\alpha_2 + 2\alpha_1^3\alpha_2]^T \mid \alpha_1, \alpha_2, \beta_1 \in [-1, 1]\}$. -/
theorem example1PZ_toSet_eq :
    example1PZ.toSet =
      {x : Fin 2 → ℝ | ∃ α₁ α₂ β₁ : ℝ,
        α₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ α₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ β₁ ∈ Set.Icc (-1 : ℝ) 1 ∧
        x 0 = 4 + β₁ + 2 * α₁ + α₂ + 2 * α₁ ^ 3 * α₂ ∧
        x 1 = 4 + 2 * α₂ + 2 * α₁ ^ 3 * α₂} := by
  ext x
  simp only [PolynomialZonotope.mem_toSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨α 0, α 1, β 0, hα 0, hα 1, hβ 0, ?_, ?_⟩
    · simp [PolynomialZonotope.eval_apply, PolynomialZonotope.monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two]
      ring
    · simp [PolynomialZonotope.eval_apply, PolynomialZonotope.monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two]
      ring
  · rintro ⟨α₁, α₂, β₁, hα₁, hα₂, hβ₁, hx0, hx1⟩
    refine ⟨![α₁, α₂], ![β₁], Fin.forall_fin_two.mpr ⟨hα₁, hα₂⟩,
      Fin.forall_fin_one.mpr hβ₁, ?_⟩
    ext l
    fin_cases l
    · simp [PolynomialZonotope.eval_apply, PolynomialZonotope.monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two, hx0]
      ring
    · simp [PolynomialZonotope.eval_apply, PolynomialZonotope.monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two, hx1]
      ring

/-- Minkowski sum decomposition $\mathcal{PZ} = \mathcal{Z}_I \oplus \mathcal{PZ}_D$ of
`example1PZ` into its independent zonotope part and dependent polynomial part. -/
theorem example1PZ_minkowski_eq :
    example1PZ.toSet = example1PZ.indepZonotope.toSet + example1PZ.depPart.toSet :=
  example1PZ.toSet_eq_add

end Papers.arxiv_2305_09901
