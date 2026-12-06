module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin,
"Segre's theorem on ovals in Desarguesian projective planes", arXiv:2301.05171,
https://arxiv.org/abs/2301.05171 (Irish Math. Soc. Bull. 91 (2023) 37-47,
DOI: 10.33232/bims.0091.37.47). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.Combinatorics.Configuration.Desargues
public import PaperLib.Combinatorics.Configuration.Oval
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SmoothConic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Axiomatic Projective Planes, Smooth Conics, Tangents, and Ovals (`arXiv:2301.05171`)

Formalization of the Introduction and Section 1 of Patrick J. Browne, Steven T. Dougherty, and
Padraig Ó Catháin, *Segre's theorem on ovals in Desarguesian projective planes*
(`arXiv:2301.05171`, `Segre.tex`, lines 89–260), over `Mathlib`,
`TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations

- **Four-point axiom & frame** (`Papers.«arxiv-2301.05171»`):
  `exists_four_points_no_three_collinear`, `projectivePlaneOfFourPoints`,
  `stdFourPoints_no_three_collinear`.
- **Varieties, gradients, smooth conics & tangents** (`Papers.«arxiv-2301.05171»`):
  `projectiveZeroSet_eq_zeroLocus`, `formalGrad`, `formalGrad_smul`, `formalGrad_linearSubst`,
  `dotProduct_formalGrad_eq`, `mem_formalGrad_tangentLine_self`, `IsSmoothConic`,
  `IsSmoothConic.linearSubst`, `IsLineFreeNonemptyConic`, `isOval_projectiveZeroSet_of_lineFree`,
  `not_line_subset_of_isSmoothConic`, `isTangentLine_formalGrad_of_isSmoothConic`,
  `eq_formalGrad_of_isTangentLine_of_isSmoothConic`, `existsUnique_tangentLine_of_isSmoothConic`.
- **Finite-field conics, maximal ovals & counterexample** (`Papers.«arxiv-2301.05171»`):
  `isSmoothConic_iff_hasNonsingularCone`, `IsSmoothConic.ncard_projectiveZeroSet_eq`,
  `IsSmoothConic.isOval_projectiveZeroSet`, `IsSmoothConic.isLineFreeNonemptyConic_of_finite`,
  `IsSmoothConic.isMaximalOval_of_odd`, `sumSqConic_zmodThree_counterexample`.
- **Conic models** (`Papers.«arxiv-2301.05171»`): `segreConic`, `isSmoothConic_segreConic`,
  `parabolaConic`, `isSmoothConic_parabolaConic`, `parabolaConic_tangent_at_ones`,
  `parabolaConic_secant_ones_e2`, `parabolaConic_tangent_at_e2`, `parabolaConic_secant_at_e2`,
  `parabolaConic_projectiveZeroSet_eq_param`.

## Source correspondence

- Intro, Def. 1 (`Segre.tex`, lines 89–110): `exists_four_points_no_three_collinear`,
  `projectivePlaneOfFourPoints`, `stdFourPoints_no_three_collinear`.
- §1, Prop. 3 (`Segre.tex`, lines 135–160): `projectiveZeroSet_eq_zeroLocus`, `formalGrad`,
  `dotProduct_formalGrad_eq`, `mem_formalGrad_tangentLine_self`,
  `isTangentLine_formalGrad_of_isSmoothConic`, `eq_formalGrad_of_isTangentLine_of_isSmoothConic`,
  `existsUnique_tangentLine_of_isSmoothConic`.
- §1, Examples 4 & 8 (`Segre.tex`, lines 164–174, 216–232): `parabolaConic`,
  `isSmoothConic_parabolaConic`, `parabolaConic_tangent_at_ones`, `parabolaConic_secant_ones_e2`,
  `parabolaConic_tangent_at_e2`, `parabolaConic_secant_at_e2`,
  `parabolaConic_projectiveZeroSet_eq_param`.
- §1, Def. 5, Prop. 6, Cor. 11 (`Segre.tex`, lines 178–202, 258–260):
  `IsSmoothConic`, `IsLineFreeNonemptyConic`, `isSmoothConic_iff_hasNonsingularCone`,
  `IsSmoothConic.ncard_projectiveZeroSet_eq`, `IsSmoothConic.isOval_projectiveZeroSet`,
  `IsSmoothConic.isMaximalOval_of_odd`, `sumSqConic_zmodThree_counterexample`,
  `segreConic`, `isSmoothConic_segreConic`.
- §1, Def. 9 & Prop. 10 (`Segre.tex`, lines 236–254): `Configuration.IsOval`,
  `Configuration.ProjectivePlane.ncard_le_of_isOval`.
-/

public section

namespace Papers.arxiv_2301_05171

open Configuration Configuration.ofField
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Axiomatic projective planes and the four-point axiom -/

section ProjectivePlaneFourPoints

/-- Every `Configuration.ProjectivePlane` contains four pairwise distinct points with no three
collinear. -/
theorem exists_four_points_no_three_collinear
    {P L : Type*} [Membership P L] [ProjectivePlane P L] :
    ∃ p₁ p₂ p₃ p₄ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      IsTriangle L p₁ p₂ p₃ ∧ IsTriangle L p₁ p₂ p₄ ∧
      IsTriangle L p₁ p₃ p₄ ∧ IsTriangle L p₂ p₃ p₄ := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (P := P) (L := L)
  obtain ⟨p₁, p₂, p₃, _, l₂, _, h₁₂, _, _, h₂₂, h₂₃, _, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hp₂₃ : p₂ ≠ p₃ := fun h ↦ h₃₃ (h ▸ h₂₃)
  have ht₁₂₃ : IsTriangle L p₁ p₂ p₃ := by
    rw [isTriangle_iff, collinearTriple_iff]
    exact fun ⟨l, hl₁, hl₂, hl₃⟩ ↦ h₁₂ (PartialLinear.eq_of_ne_point hp₂₃ hl₂ hl₃ h₂₂ h₃₂ ▸ hl₁)
  let l₁₂ := HasLines.mkLine (L := L) ht₁₂₃.ne₁₂; let l₁₃ := HasLines.mkLine (L := L) ht₁₂₃.ne₁₃
  have hl₁₂ := HasLines.mkLine_ax (L := L) ht₁₂₃.ne₁₂
  have hl₁₃ := HasLines.mkLine_ax (L := L) ht₁₂₃.ne₁₃
  obtain ⟨m₁, m₂, m₃, hm₁₂, hm₁₃, hm₂₃, hp₁m₁, hp₁m₂, hp₁m₃⟩ :=
    ProjectivePlane.exists_three_lines_mem (P := P) (L := L) p₁
  obtain ⟨m, hp₁m, hml₁₂, hml₁₃⟩ : ∃ m : L, p₁ ∈ m ∧ m ≠ l₁₂ ∧ m ≠ l₁₃ := by
    by_contra hnone; push Not at hnone
    have hor {k : L} (hk : p₁ ∈ k) : k = l₁₂ ∨ k = l₁₃ := or_iff_not_imp_left.mpr (hnone k hk)
    rcases hor hp₁m₁ with rfl | rfl <;> rcases hor hp₁m₂ with h2 | h2 <;>
      rcases hor hp₁m₃ with h3 | h3 <;>
      first | exact hm₁₂ h2.symm | exact hm₁₃ h3.symm | exact hm₂₃ (h2.trans h3.symm)
  obtain ⟨q₁, q₂, q₃, hq₁₂, hq₁₃, hq₂₃, hq₁m, hq₂m, hq₃m⟩ :=
    ProjectivePlane.exists_three_points_mem (P := P) (L := L) m
  obtain ⟨p₄, hp₄m, hp₄₁, hp₄l₂⟩ : ∃ p₄ : P, p₄ ∈ m ∧ p₄ ≠ p₁ ∧ p₄ ∉ l₂ := by
    by_contra! hall
    have hq {x y : P} (hx : x ∈ m) (hy : y ∈ m) (hx1 : x ≠ p₁) (hy1 : y ≠ p₁) : x = y :=
      PartialLinear.eq_of_ne_line (fun (h : m = l₂) ↦ h₁₂ (h ▸ hp₁m)) hx hy (hall x hx hx1)
        (hall y hy hy1)
    by_cases h1 : q₁ = p₁
    · exact hq₂₃ (hq hq₂m hq₃m (fun h ↦ hq₁₂ (h1.trans h.symm)) (fun h ↦ hq₁₃ (h1.trans h.symm)))
    · by_cases h2 : q₂ = p₁
      · exact hq₁₃ (hq hq₁m hq₃m h1 (fun h ↦ hq₂₃ (h2.trans h.symm)))
      · exact hq₁₂ (hq hq₁m hq₂m h1 h2)
  have htri {x : P} {lx : L} (hne : p₁ ≠ x) (hxm : x ∈ lx) (hp₁lx : p₁ ∈ lx) (hmlx : m ≠ lx) :
      IsTriangle L p₁ x p₄ := by
    rw [isTriangle_iff, collinearTriple_iff]; rintro ⟨l, hl₁, hlx, hl₄⟩
    exact hp₄₁ (PartialLinear.eq_of_ne_line hmlx hp₄m hp₁m
      (PartialLinear.eq_of_ne_point hne hl₁ hlx hp₁lx hxm ▸ hl₄) hp₁lx)
  have ht₁₂₄ := htri ht₁₂₃.ne₁₂ hl₁₂.2 hl₁₂.1 hml₁₂
  have ht₁₃₄ := htri ht₁₂₃.ne₁₃ hl₁₃.2 hl₁₃.1 hml₁₃
  have ht₂₃₄ : IsTriangle L p₂ p₃ p₄ := by
    rw [isTriangle_iff, collinearTriple_iff]
    exact fun ⟨l, hl₂, hl₃, hl₄⟩ ↦ hp₄l₂ (PartialLinear.eq_of_ne_point hp₂₃ hl₂ hl₃ h₂₂ h₃₂ ▸ hl₄)
  exact ⟨p₁, p₂, p₃, p₄, ht₁₂₃.ne₁₂, ht₁₂₃.ne₁₃, ht₁₂₄.ne₁₃, ht₁₂₃.ne₂₃, ht₁₂₄.ne₂₃,
    ht₁₃₄.ne₂₃, ht₁₂₃, ht₁₂₄, ht₁₃₄, ht₂₃₄⟩

/-- Construct a `Configuration.ProjectivePlane` from unique joining lines, unique intersection
points, and four points with no three collinear. -/
@[instance_reducible]
noncomputable def projectivePlaneOfFourPoints {P L : Type*} [Membership P L]
    (hjoin : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l)
    (hmeet : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂)
    (hfour : ∃ p₁ p₂ p₃ p₄ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      IsTriangle L p₁ p₂ p₃ ∧ IsTriangle L p₁ p₂ p₄ ∧
      IsTriangle L p₁ p₃ p₄ ∧ IsTriangle L p₂ p₃ p₄) : ProjectivePlane P L :=
  { exists_point := fun l ↦ by
      classical
      obtain ⟨p₁, p₂, p₃, _, _, _, _, _, _, _, ht₁₂₃, _, _, _⟩ := hfour
      exact if h₁ : p₁ ∈ l then if h₂ : p₂ ∈ l then if h₃ : p₃ ∈ l then
        False.elim (ht₁₂₃ ((collinearTriple_iff L).mpr ⟨l, h₁, h₂, h₃⟩))
        else ⟨p₃, h₃⟩ else ⟨p₂, h₂⟩ else ⟨p₁, h₁⟩
    exists_line := fun p ↦ by
      classical
      obtain ⟨p₁, p₂, p₃, _, h₁₂, h₁₃, _, h₂₃, _, _, ht₁₂₃, _, _, _⟩ := hfour
      obtain ⟨l₁₂, hl₁₂, -⟩ := hjoin h₁₂; obtain ⟨l₁₃, hl₁₃, -⟩ := hjoin h₁₃
      obtain ⟨l₂₃, hl₂₃, -⟩ := hjoin h₂₃
      refine if h₁ : p ∈ l₁₂ then if h₂ : p ∈ l₁₃ then if h₃ : p ∈ l₂₃ then
        if hp₁ : p = p₁ then
          False.elim (ht₁₂₃ ((collinearTriple_iff L).mpr ⟨l₂₃, hp₁ ▸ h₃, hl₂₃.1, hl₂₃.2⟩))
        else False.elim (ht₁₂₃ ((collinearTriple_iff L).mpr
          ⟨l₁₂, hl₁₂.1, hl₁₂.2, ((hjoin hp₁).unique ⟨h₁, hl₁₂.1⟩ ⟨h₂, hl₁₃.1⟩) ▸ hl₁₃.2⟩))
        else ⟨l₂₃, h₃⟩ else ⟨l₁₃, h₂⟩ else ⟨l₁₂, h₁⟩
    eq_or_eq := fun {a₁ a₂ _ _} h₁₁ h₂₁ h₁₂' h₂₂ ↦
      (eq_or_ne a₁ a₂).elim Or.inl fun hne ↦ Or.inr ((hjoin hne).unique ⟨h₁₁, h₂₁⟩ ⟨h₁₂', h₂₂⟩)
    mkPoint := fun hm ↦ Classical.choose (hmeet hm)
    mkPoint_ax := fun hm ↦ (Classical.choose_spec (hmeet hm)).1
    mkLine := fun ha ↦ Classical.choose (hjoin ha)
    mkLine_ax := fun ha ↦ (Classical.choose_spec (hjoin ha)).1
    exists_config := by
      obtain ⟨p₁, p₂, p₃, p₄, _, _, h₁₄, h₂₃, h₂₄, _, ht₁₂₃, ht₁₂₄, ht₁₃₄, ht₂₃₄⟩ := hfour
      obtain ⟨l₁₄, hl₁₄, -⟩ := hjoin h₁₄; obtain ⟨l₂₃, hl₂₃, -⟩ := hjoin h₂₃
      obtain ⟨l₂₄, hl₂₄, -⟩ := hjoin h₂₄
      have hc {a b c : P} {l : L} (ht : IsTriangle L a b c) (ha : a ∈ l) (hb : b ∈ l)
          (hc : c ∈ l) : False := ht ((collinearTriple_iff L).mpr ⟨l, ha, hb, hc⟩)
      exact ⟨p₁, p₂, p₃, l₁₄, l₂₃, l₂₄, fun h ↦ hc ht₁₂₃ h hl₂₃.1 hl₂₃.2,
        fun h ↦ hc ht₁₂₄ h hl₂₄.1 hl₂₄.2, fun h ↦ hc ht₁₂₄ hl₁₄.1 h hl₁₄.2, hl₂₃.1, hl₂₄.1,
        fun h ↦ hc ht₁₃₄ hl₁₄.1 h hl₁₄.2, hl₂₃.2, fun h ↦ hc ht₂₃₄ hl₂₄.1 h hl₂₄.2⟩ }

end ProjectivePlaneFourPoints

section StandardFourPointsAndVarieties

private lemma det_rows_fin3 {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    Matrix.det (Matrix.of ![u, v, w]) = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

/-- Over any field `K`, `[1:0:0]`, `[0:1:0]`, `[0:0:1]`, `[1:1:1]` in `ℙ K (Fin 3 → K)` are
pairwise distinct with no three collinear. -/
theorem stdFourPoints_no_three_collinear (K : Type*) [Field K] :
    let p₁ := Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)
    let p₂ := Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)
    let p₃ := Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)
    let p₄ := Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp)
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ∧ IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₄ ∧
      IsTriangle (ℙ K (Fin 3 → K)) p₁ p₃ p₄ ∧ IsTriangle (ℙ K (Fin 3 → K)) p₂ p₃ p₄ := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) := ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  have htri {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
      (hdet : Matrix.det (Matrix.of ![u, v, w]) ≠ 0) :=
    (isTriangle_mk_iff_det_ne_zero hu hv hw).mpr hdet
  have ht₁₂₃ := isTriangle_stdBasis K
  have ht₁₂₄ := htri (u := ![1, 0, 0]) (v := ![0, 1, 0]) (w := ![1, 1, 1]) (by simp) (by simp)
    (by simp) (by rw [det_rows_fin3]; simp)
  have ht₁₃₄ := htri (u := ![1, 0, 0]) (v := ![0, 0, 1]) (w := ![1, 1, 1]) (by simp) (by simp)
    (by simp) (by rw [det_rows_fin3]; simp)
  have ht₂₃₄ := htri (u := ![0, 1, 0]) (v := ![0, 0, 1]) (w := ![1, 1, 1]) (by simp) (by simp)
    (by simp) (by rw [det_rows_fin3]; simp)
  exact ⟨ht₁₂₃.ne₁₂, ht₁₂₃.ne₁₃, ht₁₂₄.ne₁₃, ht₁₂₃.ne₂₃, ht₁₂₄.ne₂₃, ht₁₃₄.ne₂₃,
    ht₁₂₃, ht₁₂₄, ht₁₃₄, ht₂₃₄⟩

/-- For homogeneous `F` over a field `K`, `F.projectiveZeroSet K` equals `zeroLocus`. -/
theorem projectiveZeroSet_eq_zeroLocus {K σ : Type*} [Field K] {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    F.projectiveZeroSet K = Projectivization.zeroLocus (fun _ : Unit ↦ F) := by
  ext x; induction x using Projectivization.ind with | h v hv =>
  rw [hF.mem_projectiveZeroSet_mk_iff hv,
    Projectivization.mk_mem_zeroLocus_iff (d := fun _ ↦ d) (fun _ ↦ hF) v hv]
  simp [MvPolynomial.aeval_eq_eval]

end StandardFourPointsAndVarieties

/-! ### 2. Formal gradient, Euler's identity, smooth conics, and tangent lines -/

section FormalGradientAndTangents

/-- Formal gradient vector `(∂F/∂X₀(v), ∂F/∂X₁(v), ∂F/∂X₂(v))` of `F ∈ K[X₀, X₁, X₂]` at `v`. -/
@[expose] noncomputable def formalGrad {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (v : Fin 3 → K) : Fin 3 → K := fun i ↦ MvPolynomial.eval v (MvPolynomial.pderiv i F)
/-- Definitional unfolding of `Configuration.ofField.formalGrad`. -/
private lemma formalGrad_def {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 3) K)
    (v : Fin 3 → K) :
    formalGrad F v = fun i ↦ MvPolynomial.eval v (MvPolynomial.pderiv i F) := rfl
@[simp, grind =] lemma formalGrad_apply {K : Type*} [CommSemiring K]
    (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) (i : Fin 3) :
    formalGrad F v i = MvPolynomial.eval v (MvPolynomial.pderiv i F) := rfl

/-- Scaling `v` scales `formalGrad F` of a degree-`(d + 1)` homogeneous polynomial by `c ^ d`. -/
theorem formalGrad_smul {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K} {d : ℕ}
    (hF : F.IsHomogeneous (d + 1)) (c : K) (v : Fin 3 → K) :
    formalGrad F (c • v) = c ^ d • formalGrad F v := by
  ext i; have hpi : (MvPolynomial.pderiv i F).IsHomogeneous d := by simpa using hF.pderiv (i := i)
  rw [formalGrad_apply, Pi.smul_apply, formalGrad_apply, hpi.eval_smul, smul_eq_mul]

/-- Chain rule for `formalGrad` under a linear substitution `MvPolynomial.linearSubst M`. -/
theorem formalGrad_linearSubst {K : Type*} [CommSemiring K] (M : Matrix (Fin 3) (Fin 3) K)
    (F : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    formalGrad (MvPolynomial.linearSubst M F) v = Mᵀ *ᵥ formalGrad F (M *ᵥ v) := by
  ext j; rw [formalGrad_apply, MvPolynomial.pderiv_linearSubst, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_linearSubst, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, formalGrad_apply]

/-- Euler's identity: `v ⬝ᵥ formalGrad F v = d * eval v F` for degree-`d` homogeneous `F`. -/
theorem dotProduct_formalGrad_eq {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : Fin 3 → K) :
    v ⬝ᵥ formalGrad F v = (d : K) * MvPolynomial.eval v F := by
  simpa [dotProduct, formalGrad_apply, map_sum, map_mul, nsmul_eq_mul] using
    congrArg (MvPolynomial.eval v) hF.sum_X_mul_pderiv

/-- Every projective zero `[v]` with nonvanishing formal gradient lies on `[formalGrad F v]`. -/
theorem mem_formalGrad_tangentLine_self {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    {d : ℕ} (hF : F.IsHomogeneous d) {v : Fin 3 → K} (hv : v ≠ 0)
    (hvF : MvPolynomial.eval v F = 0) (hg : formalGrad F v ≠ 0) :
    Projectivization.mk K v hv ∈ Projectivization.mk K (formalGrad F v) hg := by
  rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_formalGrad_eq hF, hvF, mul_zero]

/-- A homogeneous quadratic `F ∈ K[X₀, X₁, X₂]` is a *smooth conic* over `K` if its formal
gradient does not vanish at any nonzero `K`-rational zero of `F`. -/
@[expose] def IsSmoothConic {K : Type*} [Field K] (F : MvPolynomial (Fin 3) K) : Prop :=
  F.IsHomogeneous 2 ∧ ∀ v : Fin 3 → K, v ≠ 0 → MvPolynomial.eval v F = 0 → formalGrad F v ≠ 0
/-- Definitional unfolding of `Configuration.ofField.IsSmoothConic`. -/
private lemma isSmoothConic_def {K : Type*} [Field K] (F : MvPolynomial (Fin 3) K) :
    IsSmoothConic F =
      (F.IsHomogeneous 2 ∧ ∀ v : Fin 3 → K, v ≠ 0 → MvPolynomial.eval v F = 0 →
        formalGrad F v ≠ 0) :=
  rfl
@[simp, grind =] lemma isSmoothConic_iff {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K} :
    IsSmoothConic F ↔ F.IsHomogeneous 2 ∧
      ∀ v : Fin 3 → K, v ≠ 0 → MvPolynomial.eval v F = 0 → formalGrad F v ≠ 0 := Iff.rfl
/-- Homogeneity of degree `2` extracted from `IsSmoothConic F`. -/
lemma IsSmoothConic.hom {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    (hF : IsSmoothConic F) : F.IsHomogeneous 2 := hF.1
/-- Nonvanishing of the formal gradient at a nonzero zero of a smooth conic. -/
lemma IsSmoothConic.grad_ne_zero {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    (hF : IsSmoothConic F) {v : Fin 3 → K} (hv : v ≠ 0) (hvF : MvPolynomial.eval v F = 0) :
    formalGrad F v ≠ 0 := hF.2 v hv hvF

/-- Smoothness of a conic is preserved by invertible linear substitutions `M` (`M.det ≠ 0`). -/
theorem IsSmoothConic.linearSubst {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    (hF : IsSmoothConic F) {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    IsSmoothConic (MvPolynomial.linearSubst M F) := by
  refine ⟨hF.1.linearSubst M, fun v hv hvF ↦ ?_⟩
  rw [MvPolynomial.eval_linearSubst] at hvF
  have hgrad := hF.2 (M *ᵥ v) (fun h0 ↦ hv (Matrix.eq_zero_of_mulVec_eq_zero hM h0)) hvF
  rw [formalGrad_linearSubst]
  exact fun h0 ↦ hgrad (Matrix.eq_zero_of_mulVec_eq_zero (by simpa using hM) h0)

/-- A homogeneous quadratic `F ∈ K[X₀, X₁, X₂]` is a *line-free nonempty conic* if its projective
zero set is nonempty and contains no projective line. -/
def IsLineFreeNonemptyConic {K : Type*} [Field K] (F : MvPolynomial (Fin 3) K) : Prop :=
  F.IsHomogeneous 2 ∧ (F.projectiveZeroSet K).Nonempty ∧
    ∀ l : ℙ K (Fin 3 → K), ¬ ({p : ℙ K (Fin 3 → K) | p ∈ l} ⊆ F.projectiveZeroSet K)
/-- Definitional unfolding of `Configuration.ofField.IsLineFreeNonemptyConic`. -/
private lemma isLineFreeNonemptyConic_def {K : Type*} [Field K] (F : MvPolynomial (Fin 3) K) :
    IsLineFreeNonemptyConic F = (F.IsHomogeneous 2 ∧ (F.projectiveZeroSet K).Nonempty ∧
      ∀ l : ℙ K (Fin 3 → K), ¬ ({p : ℙ K (Fin 3 → K) | p ∈ l} ⊆ F.projectiveZeroSet K)) := rfl
@[simp, grind =] lemma isLineFreeNonemptyConic_iff {K : Type*} [Field K]
    {F : MvPolynomial (Fin 3) K} :
    IsLineFreeNonemptyConic F ↔ F.IsHomogeneous 2 ∧ (F.projectiveZeroSet K).Nonempty ∧
      ∀ l : ℙ K (Fin 3 → K), ¬ ({p : ℙ K (Fin 3 → K) | p ∈ l} ⊆ F.projectiveZeroSet K) :=
  Iff.rfl

private lemma mem_span_two_of_orthogonal_fin3 {K : Type*} [Field K] {u v w n : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) (hwn : w ⬝ᵥ n = 0) (hn : n ≠ 0) :
    ∃ a b : K, w = a • u + b • v := by
  let f : (Fin 3 → K) →ₗ[K] K :=
    { toFun := (· ⬝ᵥ n), map_add' := fun x y ↦ add_dotProduct x y n
      map_smul' := fun c x ↦ by simp [smul_dotProduct] }
  have hsurj : Function.Surjective f := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact fun y ↦ ⟨(y / n i) • Pi.single i 1, by simp [f, div_mul_cancel₀ _ hi]⟩
  have hker_dim : Module.finrank K (LinearMap.ker f) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn; omega
  have hli : LinearIndependent K ![u, v] := (LinearIndependent.pair_iff' hu).mpr fun a ha ↦
    huv ((Projectivization.mk_eq_mk_iff' K v u hv hu).mpr ⟨a, ha⟩).symm
  have hle : Submodule.span K (Set.range ![u, v]) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]; rintro x ⟨i, rfl⟩; fin_cases i <;> simp [f, hun, hvn]
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, hker_dim])
  have hpair : Set.range ![u, v] = {u, v} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (by rw [← hpair, heq]; exact hwn)
  exact ⟨a, b, hab.symm⟩

/-- Any homogeneous conic over a field `K` containing no projective line meets every line in at
most two points (i.e., forms an oval in `PG₂(K)`). -/
theorem isOval_projectiveZeroSet_of_lineFree {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 2)
    (hfree : ∀ l : ℙ K (Fin 3 → K), ¬ ({p : ℙ K (Fin 3 → K) | p ∈ l} ⊆ F.projectiveZeroSet K)) :
    Configuration.IsOval (ℙ K (Fin 3 → K)) (F.projectiveZeroSet K) := by
  intro l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃; by_contra hne; push Not at hne
  rcases hne with ⟨h12, h13, h23⟩
  induction l using Projectivization.ind with | h n hn =>
  induction p₁ using Projectivization.ind with | h u hu =>
  induction p₂ using Projectivization.ind with | h v hv =>
  induction p₃ using Projectivization.ind with | h w hw =>
  rw [ofField.mem_iff, Projectivization.orthogonal_mk] at hl₁ hl₂ hl₃
  rw [hF.mem_projectiveZeroSet_mk_iff hu, MvPolynomial.aeval_eq_eval] at hp₁
  rw [hF.mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval] at hp₂
  rw [hF.mem_projectiveZeroSet_mk_iff hw, MvPolynomial.aeval_eq_eval] at hp₃
  obtain ⟨a, b, rfl⟩ := mem_span_two_of_orthogonal_fin3 hu hv h12 hl₁ hl₂ hl₃ hn
  have ha0 : a ≠ 0 := fun ha ↦ h23.symm
    ((Projectivization.mk_eq_mk_iff' K (a • u + b • v) v hw hv).mpr ⟨b, by simp [ha]⟩)
  have hb0 : b ≠ 0 := fun hb ↦ h13.symm
    ((Projectivization.mk_eq_mk_iff' K (a • u + b • v) u hw hu).mpr ⟨a, by simp [hb]⟩)
  have hpol : ∑ r : Fin 3, v r * MvPolynomial.eval u (MvPolynomial.pderiv r F) = 0 := by
    have hsm := hF.eval_smul_add_smul_two u v a b
    simp only [hp₁, hp₂, hp₃, mul_zero, zero_add, add_zero] at hsm
    exact (mul_eq_zero.mp hsm.symm).resolve_left (mul_ne_zero ha0 hb0)
  apply hfree (Projectivization.mk K n hn); intro q hql
  induction q using Projectivization.ind with | h z hz =>
  rw [Set.mem_ofPred_eq, ofField.mem_iff, Projectivization.orthogonal_mk] at hql
  obtain ⟨s, t, rfl⟩ := mem_span_two_of_orthogonal_fin3 hu hv h12 hl₁ hl₂ hql hn
  rw [hF.mem_projectiveZeroSet_mk_iff hz, MvPolynomial.aeval_eq_eval,
    hF.eval_smul_add_smul_two u v s t, hp₁, hp₂, hpol]; simp

private lemma eq_zero_of_isHomogeneous_two_fin2 {K : Type*} [CommRing K]
    {R : MvPolynomial (Fin 2) K} (hR : R.IsHomogeneous 2) (h10 : MvPolynomial.eval ![1, 0] R = 0)
    (h01 : MvPolynomial.eval ![0, 1] R = 0) (h11 : MvPolynomial.eval ![1, 1] R = 0) : R = 0 := by
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hc20 : R.coeff (Finsupp.single 0 2) = 0 := by
    rw [hR.coeff_single_eq_eval 0, show Pi.single (0 : Fin 2) (1 : K) = ![1, 0] by
      ext j; fin_cases j <;> rfl, h10]
  have hc02 : R.coeff (Finsupp.single 1 2) = 0 := by
    rw [hR.coeff_single_eq_eval 1, show Pi.single (1 : Fin 2) (1 : K) = ![0, 1] by
      ext j; fin_cases j <;> rfl, h01]
  have hsupp : ∀ d ∈ R.support, d = d11 := fun d hd ↦ by
    have hc : R.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdeg := hR hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_two] at hdeg
    rcases hd0 : d 0 with _ | _ | _ | _
    · exact absurd (by convert hc02; ext j; fin_cases j <;> simp [hd0, show d 1 = 2 by omega]) hc
    · ext j; fin_cases j <;> simp [d11, hd0, show d 1 = 1 by omega]
    · exact absurd (by convert hc20; ext j; fin_cases j <;> simp [hd0, show d 1 = 0 by omega]) hc
    · omega
  have hRm : R = MvPolynomial.monomial d11 (R.coeff d11) := by
    ext d; rw [MvPolynomial.coeff_monomial]; split_ifs with hd
    · exact hd ▸ rfl
    · by_contra hc; exact hd (hsupp d (MvPolynomial.mem_support_iff.mpr hc)).symm
  rw [hRm, show R.coeff d11 = 0 from by
    have hev := h11; conv_lhs at hev => rw [hRm, MvPolynomial.eval_monomial]
    simpa [d11] using hev, MvPolynomial.monomial_zero]

private lemma dotProduct_cons3 {K : Type*} [CommSemiring K] (a b c d e f : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ ![d, e, f] = a * d + b * e + c * f := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_assoc]

private lemma exists_matrix_orth_basis {K : Type*} [Field K] {n : Fin 3 → K} (hn : n ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, M.det ≠ 0 ∧ ∀ s t : K, (M *ᵥ ![s, t, 0]) ⬝ᵥ n = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, n i₀ ≠ 0 := Function.ne_iff.mp hn
  have hbuild (u v w : Fin 3 → K) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0)
      (hdet : Matrix.det (Matrix.of ![u, v, w]) ≠ 0) :
      ∃ M : Matrix (Fin 3) (Fin 3) K, M.det ≠ 0 ∧ ∀ s t : K, (M *ᵥ ![s, t, 0]) ⬝ᵥ n = 0 := by
    refine ⟨(Matrix.of ![u, v, w])ᵀ, by rwa [Matrix.det_transpose], fun s t ↦ ?_⟩
    have hmul : (Matrix.of ![u, v, w])ᵀ *ᵥ ![s, t, 0] = s • u + t • v := by
      ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmul, add_dotProduct, smul_dotProduct, smul_dotProduct, hun, hvn, smul_zero, smul_zero,
      add_zero]
  have hdot {a b c : K} (h : a * n 0 + b * n 1 + c * n 2 = 0) : ![a, b, c] ⬝ᵥ n = 0 := by
    simpa only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_assoc] using h
  fin_cases i₀
  · exact hbuild ![-n 1, n 0, 0] ![-n 2, 0, n 0] ![1, 0, 0] (hdot (by ring)) (hdot (by ring))
      (by rw [det_rows_fin3]; simpa using mul_ne_zero hi₀ hi₀)
  · exact hbuild ![n 1, -n 0, 0] ![0, -n 2, n 1] ![0, 1, 0] (hdot (by ring)) (hdot (by ring))
      (by rw [det_rows_fin3]; simpa using neg_ne_zero.mpr (mul_ne_zero hi₀ hi₀))
  · exact hbuild ![n 2, 0, -n 0] ![0, n 2, -n 1] ![0, 0, 1] (hdot (by ring)) (hdot (by ring))
      (by rw [det_rows_fin3]; simpa using mul_ne_zero hi₀ hi₀)

/-- Every smooth conic over a field `K` contains no entire projective line. -/
theorem not_line_subset_of_isSmoothConic {K : Type*} [Field K] {F : MvPolynomial (Fin 3) K}
    (hF : IsSmoothConic F) (l : ℙ K (Fin 3 → K)) :
    ¬ ({p : ℙ K (Fin 3 → K) | p ∈ l} ⊆ F.projectiveZeroSet K) := by
  intro hsub; classical
  induction l using Projectivization.ind with | h n hn =>
  obtain ⟨M, hM, hMorth⟩ := exists_matrix_orth_basis hn
  let G := MvPolynomial.linearSubst M F
  have hGsm : IsSmoothConic G := hF.linearSubst hM
  have hev_G (s t : K) : MvPolynomial.eval ![s, t, 0] G = 0 := by
    rw [MvPolynomial.eval_linearSubst]
    by_cases hst : s = 0 ∧ t = 0
    · rcases hst with ⟨rfl, rfl⟩
      rw [show (![0, 0, 0] : Fin 3 → K) = 0 from by ext i; fin_cases i <;> rfl,
        Matrix.mulVec_zero, show (0 : Fin 3 → K) = (0 : K) • 0 by simp, hF.1.eval_smul]; simp
    · have hv0 : (![s, t, 0] : Fin 3 → K) ≠ 0 :=
        fun h0 ↦ hst ⟨by simpa using congr_fun h0 0, by simpa using congr_fun h0 1⟩
      have hMv : M *ᵥ ![s, t, 0] ≠ 0 := fun h0 ↦ hv0 (Matrix.eq_zero_of_mulVec_eq_zero hM h0)
      simpa [hF.1.mem_projectiveZeroSet_mk_iff hMv, MvPolynomial.aeval_eq_eval] using
        hsub (Set.mem_ofPred_eq.mpr (show Projectivization.mk K (M *ᵥ ![s, t, 0]) hMv ∈
          Projectivization.mk K n hn from by
          rw [ofField.mem_iff, Projectivization.orthogonal_mk]; exact hMorth s t))
  have hev_R2 (s t : K) : MvPolynomial.eval ![s, t] (TauCeti.restrictCoordZero 2 G) = 0 := by
    rw [TauCeti.eval_restrictCoordZero, show Fin.insertNth (α := fun _ ↦ K) 2 0 ![s, t] =
      ![s, t, 0] from by ext j; fin_cases j <;> rfl]; exact hev_G s t
  obtain ⟨L, hGL⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 2 G).mp
    (eq_zero_of_isHomogeneous_two_fin2 (hGsm.1.restrictCoordZero 2)
      (hev_R2 1 0) (hev_R2 0 1) (hev_R2 1 1))
  by_cases hG0 : G = 0
  · exact hGsm.2 ![1, 0, 0] (by simp) (by simp [hG0]) (by ext i; simp [hG0])
  · have hGL_ne : MvPolynomial.X 2 * L ≠ 0 := by rw [← hGL]; exact hG0
    have hLdeg : L.totalDegree = 1 := by
      have htot := hGsm.1.totalDegree hG0
      rw [hGL, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 2)
        (right_ne_zero_of_mul hGL_ne), MvPolynomial.totalDegree_X] at htot; omega
    have hL1 : L.IsHomogeneous 1 := by
      have hLh := (hGL ▸ hGsm.1).of_mul_right (MvPolynomial.X_ne_zero 2); rwa [hLdeg] at hLh
    let a := L.coeff (Finsupp.single 0 1); let b := L.coeff (Finsupp.single 1 1)
    let v₀ : Fin 3 → K := if a = 0 ∧ b = 0 then ![1, 0, 0] else ![-b, a, 0]
    have hv₀_ne : v₀ ≠ 0 := by
      by_cases hab : a = 0 ∧ b = 0 <;> simp only [v₀, hab, ↓reduceIte]
      · simp
      · intro h0; exact hab
          ⟨by simpa using congr_fun h0 1, neg_eq_zero.mp (by simpa using congr_fun h0 0)⟩
    have hv₀_2 : v₀ 2 = 0 := by by_cases hab : a = 0 ∧ b = 0 <;> simp [v₀, hab]
    have hv₀_L : MvPolynomial.eval v₀ L = 0 := by
      rw [(MvPolynomial.homogeneousComponent_eq_self hL1).symm,
        MvPolynomial.homogeneousComponent_one_eq_sum, map_sum]
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [Fin.sum_univ_three]
      change a * v₀ 0 + b * v₀ 1 + L.coeff (Finsupp.single 2 1) * v₀ 2 = 0
      rw [hv₀_2, mul_zero, add_zero]
      by_cases hab : a = 0 ∧ b = 0
      · simp [v₀, hab.1, hab.2]
      · simp only [v₀, hab, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    exact hGsm.2 v₀ hv₀_ne (by rw [hGL, map_mul, MvPolynomial.eval_X, hv₀_2, zero_mul])
      (by ext i; simp [formalGrad_apply, hGL, hv₀_L, hv₀_2])

/-- For any smooth conic `F` over any field `K` and any nonzero zero `v` of `F`, the line normal
to `formalGrad F v` is a tangent line to `F.projectiveZeroSet K` at `[v]`. -/
theorem isTangentLine_formalGrad_of_isSmoothConic {K : Type*} [Field K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) {v : Fin 3 → K} (hv : v ≠ 0)
    (hvF : MvPolynomial.eval v F = 0) (hg : formalGrad F v ≠ 0 := hF.2 v hv hvF) :
    Configuration.IsTangentLine (F.projectiveZeroSet K)
      (Projectivization.mk K (formalGrad F v) hg) := by
  have hpF : Projectivization.mk K v hv ∈ F.projectiveZeroSet K :=
    (hF.1.mem_projectiveZeroSet_mk_iff hv).mpr (by simpa using hvF)
  rw [isTangentLine_of_mem_iff hpF (mem_formalGrad_tangentLine_self hF.1 hv hvF hg)]
  intro r hrF hrt; by_contra hrne
  induction r using Projectivization.ind with | h w hw =>
  have hwF : MvPolynomial.eval w F = 0 := by
    simpa using (hF.1.mem_projectiveZeroSet_mk_iff hw).mp hrF
  rw [ofField.mem_iff, Projectivization.orthogonal_mk] at hrt
  have hB : ∑ r : Fin 3, w r * MvPolynomial.eval v (MvPolynomial.pderiv r F) = 0 := by
    simpa [dotProduct, formalGrad_apply] using hrt
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) := ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  let l := HasLines.mkLine (L := ℙ K (Fin 3 → K)) hrne
  have hl_ax : Projectivization.mk K w hw ∈ l ∧ Projectivization.mk K v hv ∈ l :=
    HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) hrne
  rw [← l.mk_rep, ofField.mem_iff, ofField.mem_iff, Projectivization.orthogonal_mk,
    Projectivization.orthogonal_mk] at hl_ax
  apply not_line_subset_of_isSmoothConic hF (Projectivization.mk K l.rep l.rep_ne_zero)
  intro q hql; induction q using Projectivization.ind with | h z hz =>
  rw [Set.mem_ofPred_eq, ofField.mem_iff, Projectivization.orthogonal_mk] at hql
  obtain ⟨s, t, rfl⟩ := mem_span_two_of_orthogonal_fin3 hw hv hrne hl_ax.1 hl_ax.2 hql l.rep_ne_zero
  have hB' : ∑ r : Fin 3, v r * MvPolynomial.eval w (MvPolynomial.pderiv r F) = 0 := by
    have h11 := hF.1.eval_smul_add_smul_two v w 1 1
    have h11' := hF.1.eval_smul_add_smul_two w v 1 1
    rw [add_comm (1 • w) (1 • v), h11] at h11'; simpa [hvF, hwF, hB] using h11'.symm
  rw [hF.1.mem_projectiveZeroSet_mk_iff hz, MvPolynomial.aeval_eq_eval,
    hF.1.eval_smul_add_smul_two w v s t, hwF, hvF, hB']; simp

/-- Over any field `K`, the only tangent line to a smooth conic `F` through `[v] ∈ V(F)` is
`[formalGrad F v]`. -/
theorem eq_formalGrad_of_isTangentLine_of_isSmoothConic {K : Type*} [Field K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) {v : Fin 3 → K} (hv : v ≠ 0)
    (hvF : MvPolynomial.eval v F = 0) (hg : formalGrad F v ≠ 0 := hF.2 v hv hvF)
    {l : ℙ K (Fin 3 → K)} (hvl : Projectivization.mk K v hv ∈ l)
    (hl : Configuration.IsTangentLine (F.projectiveZeroSet K) l) :
    l = Projectivization.mk K (formalGrad F v) hg := by
  classical
  let _ := ofField.projectivePlane K
  obtain ⟨q₁, q₂, _, hq₁₂, _, _, hq₁l, hq₂l, _⟩ :=
    ProjectivePlane.exists_three_points_mem (P := ℙ K (Fin 3 → K)) (L := ℙ K (Fin 3 → K)) l
  obtain ⟨q, hql, hqne⟩ : ∃ q : ℙ K (Fin 3 → K), q ∈ l ∧ q ≠ Projectivization.mk K v hv :=
    if h1 : q₁ = Projectivization.mk K v hv then ⟨q₂, hq₂l, fun h2 ↦ hq₁₂ (h1.trans h2.symm)⟩
    else ⟨q₁, hq₁l, h1⟩
  induction q using Projectivization.ind with | h w hw =>
  set B := w ⬝ᵥ formalGrad F v
  by_cases hB : B = 0
  · exact PartialLinear.eq_of_ne_point hqne hql hvl
      (by rw [ofField.mem_iff, Projectivization.orthogonal_mk]; exact hB)
      (mem_formalGrad_tangentLine_self hF.1 hv hvF hg)
  · exfalso; let z := (-MvPolynomial.eval w F) • v + B • w
    have hsmul_ne (c : K) (hc : B • w = c • v) : False := hqne <|
      (Projectivization.mk_eq_mk_iff' K w v hw hv).mpr
        ⟨B⁻¹ * c, ((inv_smul_smul₀ hB w).symm.trans (by rw [hc, smul_smul])).symm⟩
    have hz_ne : z ≠ 0 := fun hz0 ↦ hsmul_ne (MvPolynomial.eval w F)
      (by simpa [z, neg_smul] using eq_neg_of_add_eq_zero_right hz0)
    have hzne : Projectivization.mk K z hz_ne ≠ Projectivization.mk K v hv := fun heq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K z v hz_ne hv).mp heq
      refine hsmul_ne (c + MvPolynomial.eval w F) (funext fun i ↦ ?_)
      have hi := congr_fun hc i
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination -hi
    have hzl : Projectivization.mk K z hz_ne ∈ l := by
      induction l using Projectivization.ind with | h n hn =>
      rw [ofField.mem_iff, Projectivization.orthogonal_mk] at hvl hql ⊢
      simp [z, add_dotProduct, smul_dotProduct, hvl, hql]
    have hzF : Projectivization.mk K z hz_ne ∈ F.projectiveZeroSet K := by
      rw [hF.1.mem_projectiveZeroSet_mk_iff hz_ne, MvPolynomial.aeval_eq_eval,
        hF.1.eval_smul_add_smul_two v w (-MvPolynomial.eval w F) B, hvF]
      change (-MvPolynomial.eval w F) ^ 2 * 0 + (-MvPolynomial.eval w F) * B * B +
        B ^ 2 * MvPolynomial.eval w F = 0
      ring
    exact hzne ((isTangentLine_of_mem_iff
      ((hF.1.mem_projectiveZeroSet_mk_iff hv).mpr (by simpa using hvF)) hvl).mp hl _ hzF hzl)

/-- Over any field `K`, through every point `p` on a smooth conic `F.projectiveZeroSet K` there
passes a unique tangent line. -/
theorem existsUnique_tangentLine_of_isSmoothConic {K : Type*} [Field K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) {p : ℙ K (Fin 3 → K)}
    (hp : p ∈ F.projectiveZeroSet K) :
    ∃! l : ℙ K (Fin 3 → K), p ∈ l ∧ Configuration.IsTangentLine (F.projectiveZeroSet K) l := by
  induction p using Projectivization.ind with | h v hv =>
  have hvF : MvPolynomial.eval v F = 0 := by
    simpa using (hF.1.mem_projectiveZeroSet_mk_iff hv).mp hp
  exact ⟨Projectivization.mk K (formalGrad F v) (hF.2 v hv hvF),
    ⟨mem_formalGrad_tangentLine_self hF.1 hv hvF (hF.2 v hv hvF),
      isTangentLine_formalGrad_of_isSmoothConic hF hv hvF (hF.2 v hv hvF)⟩,
    fun l ⟨hvl, hl⟩ ↦ eq_formalGrad_of_isTangentLine_of_isSmoothConic hF hv hvF
      (hF.2 v hv hvF) hvl hl⟩

end FormalGradientAndTangents

/-! ### 3. Finite-field smooth conics, odd-order maximal ovals, and counterexample -/

section FiniteFieldConics

private noncomputable def conicJacMatrix {K : Type*} [CommRing K] (F : MvPolynomial (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ (MvPolynomial.pderiv i F).coeff (Finsupp.single j 1)

private lemma aeval_pderiv_eq_mulVec {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 2) (w : Fin 3 → S) (i : Fin 3) :
    MvPolynomial.aeval w (MvPolynomial.pderiv i F) =
      ((conicJacMatrix F).map (algebraMap K S) *ᵥ w) i := by
  have hp_eq : MvPolynomial.pderiv i F =
      ∑ j : Fin 3, (MvPolynomial.pderiv i F).coeff (Finsupp.single j 1) • MvPolynomial.X j := by
    rw [← MvPolynomial.homogeneousComponent_one_eq_sum]
    exact (MvPolynomial.homogeneousComponent_eq_self (by simpa using hF.pderiv (i := i))).symm
  conv_lhs => rw [hp_eq]
  simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Matrix.mulVec, dotProduct, Matrix.map_apply, conicJacMatrix,
    Matrix.of_apply]

private lemma conicJacMatrix_symm_and_diag_zero_of_two_eq_zero {K : Type*} [Field K]
    (h2 : (2 : K) = 0) (F : MvPolynomial (Fin 3) K) :
    (∀ i : Fin 3, conicJacMatrix F i i = 0) ∧
      (∀ i j : Fin 3, conicJacMatrix F i j = conicJacMatrix F j i) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [conicJacMatrix, Matrix.of_apply, MvPolynomial.coeff_pderiv,
      Finsupp.single_eq_same, Nat.cast_one]
    rw [one_add_one_eq_two, h2, mul_zero]
  · by_cases hij : i = j
    · subst hij; rfl
    · simp only [conicJacMatrix, Matrix.of_apply, MvPolynomial.coeff_pderiv,
        Finsupp.single_apply, hij, Ne.symm hij, ↓reduceIte, add_comm]

private lemma aeval_comp_eq_map_eval {K Ω : Type*} [CommSemiring K] [CommSemiring Ω]
    [Algebra K Ω] (v : Fin 3 → K) (P : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval (algebraMap K Ω ∘ v) P = algebraMap K Ω (MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]

private lemma hasNonsingularCone_charTwo {K Ω : Type*} [Field K] [Finite K] [Field Ω] [Algebra K Ω]
    {F : MvPolynomial (Fin 3) K} (hsm : IsSmoothConic F) (h2 : (2 : K) = 0) {w : Fin 3 → Ω}
    (hw : w ≠ 0) (hwF : MvPolynomial.aeval w F = 0)
    (hJw : (conicJacMatrix F).map (algebraMap K Ω) *ᵥ w = 0) : False := by
  let ι : K →+* Ω := algebraMap K Ω
  obtain ⟨hdiag, hsymm⟩ := conicJacMatrix_symm_and_diag_zero_of_two_eq_zero h2 F
  let δ := conicJacMatrix F 0 1; let ε := conicJacMatrix F 0 2; let ζ := conicJacMatrix F 1 2
  by_cases hzero : δ = 0 ∧ ε = 0 ∧ ζ = 0
  · have hJ0 : conicJacMatrix F = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hdiag, hzero.1, hzero.2.1, hzero.2.2, ← hsymm 0 1, ← hsymm 0 2, ← hsymm 1 2, δ, ε, ζ]
    obtain ⟨p, hp⟩ := hsm.1.nonempty_projectiveZeroSet_of_conic
    exact hsm.2 p.rep p.rep_ne_zero
      (by simpa using (hsm.1.mem_projectiveZeroSet_iff_aeval_rep p).mp hp)
      (by ext i; rw [formalGrad_apply, ← MvPolynomial.aeval_eq_eval, aeval_pderiv_eq_mulVec hsm.1]
          simp [hJ0, Algebra.algebraMap_self])
  · let v₀ : Fin 3 → K := ![ζ, ε, δ]
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hzero ⟨by simpa [v₀] using congr_fun h0 2,
      by simpa [v₀] using congr_fun h0 1, by simpa [v₀] using congr_fun h0 0⟩
    have hv₀0 : v₀ 0 = ζ := rfl; have hv₀1 : v₀ 1 = ε := rfl; have hv₀2 : v₀ 2 = δ := rfl
    have h11K : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    have hv₀_grad : formalGrad F v₀ = 0 := by
      ext i; rw [formalGrad_apply, ← MvPolynomial.aeval_eq_eval, aeval_pderiv_eq_mulVec hsm.1 v₀ i]
      simp only [Algebra.algebraMap_self, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.map_apply, RingHom.id_apply, Pi.zero_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, hv₀0, hv₀1, hv₀2,
          hdiag, hsymm 1 0, hsymm 2 0, hsymm 2 1, zero_mul, zero_add, add_zero] <;>
        first | exact (show δ * ε + ε * δ = 0 by linear_combination (δ * ε) * h11K)
              | exact (show δ * ζ + ζ * δ = 0 by linear_combination (δ * ζ) * h11K)
              | exact (show ε * ζ + ζ * ε = 0 by linear_combination (ε * ζ) * h11K)
    have h11Ω : (1 : Ω) + 1 = 0 := by
      rw [one_add_one_eq_two, show (2 : Ω) = 0 by rw [← map_ofNat ι 2, h2, map_zero]]
    have hrow (i : Fin 3) : ∑ k : Fin 3, ι (conicJacMatrix F i k) * w k = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congr_fun hJw i
    have h0 := hrow 0; have h1 := hrow 1; have h2' := hrow 2
    simp only [Fin.sum_univ_three, hdiag, map_zero, zero_mul, zero_add, add_zero] at h0 h1 h2'
    rw [hsymm 1 0] at h1; rw [hsymm 2 0, hsymm 2 1] at h2'
    have hcross (i j : Fin 3) : w i * ι (v₀ j) = w j * ι (v₀ i) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, hv₀0, hv₀1, hv₀2] <;>
        first | linear_combination h2' - (w 1 * ι ζ) * h11Ω
              | linear_combination h2' - (w 0 * ι ε) * h11Ω
              | linear_combination h1 - (w 2 * ι ζ) * h11Ω
              | linear_combination h1 - (w 0 * ι δ) * h11Ω
              | linear_combination h0 - (w 2 * ι ε) * h11Ω
              | linear_combination h0 - (w 1 * ι δ) * h11Ω
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₀_ne
    have hij₀ : ι (v₀ j₀) ≠ 0 := fun h ↦ hj₀ (ι.injective (by simpa using h))
    let c := w j₀ / ι (v₀ j₀)
    have hw_eq : w = c • (ι ∘ v₀) := by
      ext i; simp only [c, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      field_simp [hij₀]; exact hcross i j₀
    have hv₀_F : MvPolynomial.eval v₀ F = 0 := ι.injective <| by
      have haev : c ^ 2 * ι (MvPolynomial.eval v₀ F) = 0 := by
        have h1 : MvPolynomial.aeval (c • (ι ∘ v₀)) F =
            c ^ 2 * MvPolynomial.aeval (ι ∘ v₀) F := by
          rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, (hsm.1.map ι).eval_smul,
            MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
        rw [← hwF, hw_eq, h1, aeval_comp_eq_map_eval]
      rw [map_zero]
      exact (mul_eq_zero.mp haev).resolve_left (pow_ne_zero 2 fun hc ↦ hw (by simp [hw_eq, hc]))
    exact hsm.2 v₀ hv₀_ne hv₀_F hv₀_grad

/-- Over a finite field `K`, `IsSmoothConic F` is equivalent to homogeneity of degree `2` together
with `MvPolynomial.HasNonsingularCone F`. -/
theorem isSmoothConic_iff_hasNonsingularCone {K : Type*} [Field K] [Finite K]
    (F : MvPolynomial (Fin 3) K) :
    IsSmoothConic F ↔ F.IsHomogeneous 2 ∧ F.HasNonsingularCone := by
  refine ⟨fun hsm ↦ ⟨hsm.1, MvPolynomial.hasNonsingularCone_iff.mpr fun Ω _ _ _ w hw hwF ↦ ?_⟩,
    fun ⟨hF2, hcone⟩ ↦ ⟨hF2, fun v hv hvF hgrad ↦ ?_⟩⟩
  · by_contra hall; push Not at hall
    let ι : K →+* Ω := algebraMap K Ω; let J := conicJacMatrix F
    have hJw : J.map ι *ᵥ w = 0 := by ext i; rw [← aeval_pderiv_eq_mulVec hsm.1 w i]; exact hall i
    have hJdet : J.det = 0 := ι.injective <| by
      rw [map_zero, (RingHom.map_det ι J).trans (congrArg Matrix.det (RingHom.mapMatrix_apply ι J))]
      exact (Matrix.exists_mulVec_eq_zero_iff (M := J.map ι)).mp ⟨w, hw, hJw⟩
    by_cases h2 : (2 : K) = 0
    · exact hasNonsingularCone_charTwo hsm h2 hw hwF hJw
    · obtain ⟨v, hv, hJv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := J)).mpr hJdet
      have hv_grad : formalGrad F v = 0 := by
        ext i; rw [formalGrad_apply, ← MvPolynomial.aeval_eq_eval, aeval_pderiv_eq_mulVec hsm.1 v i]
        simpa [J, Algebra.algebraMap_self] using congr_fun hJv i
      have hvF : MvPolynomial.eval v F = 0 := by
        have heul := dotProduct_formalGrad_eq hsm.1 v; rw [hv_grad, dotProduct_zero] at heul
        exact (mul_eq_zero.mp heul.symm).resolve_left (by simpa using h2)
      exact hsm.2 v hv hvF hv_grad
  · let Ω := AlgebraicClosure K; let vΩ := algebraMap K Ω ∘ v
    have hvΩ : vΩ ≠ 0 := fun h0 ↦ hv (_root_.funext fun i ↦
      (algebraMap K Ω).injective (by simpa [vΩ] using congr_fun h0 i))
    have hev_Ω (P : MvPolynomial (Fin 3) K) (hP0 : MvPolynomial.eval v P = 0) :
        MvPolynomial.aeval vΩ P = 0 := by rw [aeval_comp_eq_map_eval, hP0, map_zero]
    obtain ⟨i, hi⟩ := hcone.exists_aeval_pderiv_ne_zero Ω vΩ hvΩ (hev_Ω F hvF)
    exact hi (hev_Ω (MvPolynomial.pderiv i F) (by simpa [formalGrad_apply] using congr_fun hgrad i))

/-- Over finite `K`, any smooth conic `F` has `Nat.card K + 1` projective points. -/
theorem IsSmoothConic.ncard_projectiveZeroSet_eq {K : Type*} [Field K] [Finite K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) :
    (F.projectiveZeroSet K).ncard = Nat.card K + 1 := by
  obtain ⟨hF2, _⟩ := (isSmoothConic_iff_hasNonsingularCone F).mp hF
  rw [← Nat.card_coe_set_eq]; exact hF2.natCard_projectiveZeroSet_conic_eq

/-- Over any field `K`, the projective zero set of any smooth conic `F` is an oval in `PG₂(K)`. -/
theorem IsSmoothConic.isOval_projectiveZeroSet {K : Type*} [Field K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) :
    Configuration.IsOval (ℙ K (Fin 3 → K)) (F.projectiveZeroSet K) :=
  isOval_projectiveZeroSet_of_lineFree hF.1 (not_line_subset_of_isSmoothConic hF)

/-- Every smooth conic over a finite field is nonempty and line-free. -/
theorem IsSmoothConic.isLineFreeNonemptyConic_of_finite {K : Type*} [Field K] [Finite K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) : IsLineFreeNonemptyConic F :=
  ⟨hF.1, hF.1.nonempty_projectiveZeroSet_of_conic, not_line_subset_of_isSmoothConic hF⟩

/-- Over a finite field `K` of odd order, any smooth conic is a complete oval of cardinality
`Nat.card K + 1`, attaining the odd-order Bose–Qvist bound. -/
theorem IsSmoothConic.isMaximalOval_of_odd {K : Type*} [Field K] [Finite K]
    (hodd : Odd (Nat.card K)) {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) :
    Configuration.IsOval (ℙ K (Fin 3 → K)) (F.projectiveZeroSet K) ∧
      (F.projectiveZeroSet K).ncard = Nat.card K + 1 ∧
      Configuration.IsCompleteOval (ℙ K (Fin 3 → K)) (F.projectiveZeroSet K) := by
  let _ := ofField.projectivePlane K; have hord := ofField.order_eq_card K
  exact ⟨hF.isOval_projectiveZeroSet, hF.ncard_projectiveZeroSet_eq,
    ProjectivePlane.isCompleteOval_of_isOval_ncard_eq_add_one_of_odd hF.isOval_projectiveZeroSet
      (hord ▸ hodd) (hF.ncard_projectiveZeroSet_eq.trans (congrArg (· + 1) hord.symm))⟩

/-- Over `ZMod 3`, `X₀^2 + X₁^2` is nonempty and line-free (`IsLineFreeNonemptyConic`), yet its
projective zero set is `{[0 : 0 : 1]}` of size `1 ≠ 3 + 1`, its gradient vanishes at `[0 : 0 : 1]`,
and it is neither smooth nor a complete oval. -/
theorem sumSqConic_zmodThree_counterexample :
    let F : MvPolynomial (Fin 3) (ZMod 3) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    IsLineFreeNonemptyConic F ∧
      F.projectiveZeroSet (ZMod 3) =
        {Projectivization.mk (ZMod 3) (![0, 0, 1] : Fin 3 → ZMod 3) (by simp)} ∧
      (F.projectiveZeroSet (ZMod 3)).ncard = 1 ∧
      (F.projectiveZeroSet (ZMod 3)).ncard ≠ Nat.card (ZMod 3) + 1 ∧
      formalGrad F ![0, 0, 1] = 0 ∧ ¬ IsSmoothConic F ∧
      ¬ Configuration.IsCompleteOval (ℙ (ZMod 3) (Fin 3 → ZMod 3))
          (F.projectiveZeroSet (ZMod 3)) := by
  intro F
  have hF2 : F.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2)
  have hz_eq : F.projectiveZeroSet (ZMod 3) =
      {Projectivization.mk (ZMod 3) (![0, 0, 1] : Fin 3 → ZMod 3) (by simp)} := by
    ext p; induction p using Projectivization.ind with | h v hv =>
    rw [hF2.mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval, Set.mem_singleton_iff]
    refine ⟨fun hvF ↦ ?_, fun hpeq ↦ ?_⟩
    · have h01 := (by decide : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) (v 0) (v 1)
        (by simpa [F] using hvF)
      exact (Projectivization.mk_eq_mk_iff' (ZMod 3) v ![0, 0, 1] hv (by simp)).mpr
        ⟨v 2, by ext i; fin_cases i <;> simp [h01.1, h01.2]⟩
    · obtain ⟨_, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) v ![0, 0, 1] hv (by simp)).mp hpeq
      simp [F, show v 0 = 0 from by simpa using congr_fun hc.symm 0,
        show v 1 = 0 from by simpa using congr_fun hc.symm 1]
  have hfree : ∀ l : ℙ (ZMod 3) (Fin 3 → ZMod 3),
      ¬ ({p : ℙ (ZMod 3) (Fin 3 → ZMod 3) | p ∈ l} ⊆ F.projectiveZeroSet (ZMod 3)) := by
    let _ := ofField.projectivePlane (ZMod 3); intro l hsub
    obtain ⟨q₁, q₂, _, hq₁₂, _, _, hq₁, hq₂, _⟩ :=
      ProjectivePlane.exists_three_points_mem (P := ℙ (ZMod 3) (Fin 3 → ZMod 3)) l
    exact hq₁₂ (by have h1 := hsub hq₁; have h2 := hsub hq₂
                   rw [hz_eq, Set.mem_singleton_iff] at h1 h2; exact h1.trans h2.symm)
  have hcard : (F.projectiveZeroSet (ZMod 3)).ncard = 1 := by rw [hz_eq, Set.ncard_singleton]
  have hgrad0 : formalGrad F ![0, 0, 1] = 0 := by
    ext i; fin_cases i <;> simp [F, formalGrad_apply, MvPolynomial.pderiv_X]
  refine ⟨⟨hF2, by rw [hz_eq]; exact Set.singleton_nonempty _, hfree⟩, hz_eq, hcard,
    by rw [hcard, Nat.card_zmod]; decide, hgrad0,
    fun hsm ↦ hsm.2 ![0, 0, 1] (by simp) (by simp [F]) hgrad0, fun hcomp ↦ ?_⟩
  let p₀ := Projectivization.mk (ZMod 3) (![0, 0, 1] : Fin 3 → ZMod 3) (by simp)
  let p₁ := Projectivization.mk (ZMod 3) (![1, 0, 0] : Fin 3 → ZMod 3) (by simp)
  have hp₁ : p₁ ∈ F.projectiveZeroSet (ZMod 3) := by
    rw [← (isCompleteOval_iff.mp hcomp).2 {p₀, p₁} (by rw [hz_eq]; simp [p₀])
      (Configuration.isOval_pair p₀ p₁)]; simp
  rw [hz_eq, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff'] at hp₁
  obtain ⟨_, hc⟩ := hp₁; simpa using congr_fun hc 0

/-- The canonical Segre conic `X₀ X₁ + X₁ X₂ + X₂ X₀` in `K[X₀, X₁, X₂]`. -/
noncomputable def segreConic (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 2 * MvPolynomial.X 0
/-- Definitional unfolding of `Configuration.ofField.segreConic`. -/
private lemma segreConic_def (K : Type*) [CommRing K] :
    segreConic K = MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 2 * MvPolynomial.X 0 := rfl
@[simp, grind =] theorem eval_segreConic_eq {K : Type*} [CommRing K] (v : Fin 3 → K) :
    MvPolynomial.eval v (segreConic K) = v 0 * v 1 + v 1 * v 2 + v 2 * v 0 := by simp [segreConic]
/-- `segreConic K` is homogeneous of degree `2`. -/
lemma isHomogeneous_segreConic (K : Type*) [CommRing K] : (segreConic K).IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)).add
    ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 2))
    |>.add ((MvPolynomial.isHomogeneous_X K 2).mul (MvPolynomial.isHomogeneous_X K 0))
@[simp, grind =] theorem formalGrad_segreConic {K : Type*} [CommRing K] (v : Fin 3 → K) :
    formalGrad (segreConic K) v = ![v 1 + v 2, v 0 + v 2, v 1 + v 0] := by
  ext i; fin_cases i <;> simp [segreConic, formalGrad_apply, MvPolynomial.pderiv_X]

/-- Over any field `K` (including `char(K) = 2`), `segreConic K` is a smooth conic. -/
theorem isSmoothConic_segreConic (K : Type*) [Field K] : IsSmoothConic (segreConic K) := by
  refine ⟨isHomogeneous_segreConic K, fun v hv hvF hgrad ↦ ?_⟩
  rw [formalGrad_segreConic] at hgrad
  have hv1 : v 1 = -v 2 := eq_neg_of_add_eq_zero_left (by simpa using congr_fun hgrad 0)
  have hv0 : v 0 = -v 2 := eq_neg_of_add_eq_zero_left (by simpa using congr_fun hgrad 1)
  rw [eval_segreConic_eq, hv0, hv1] at hvF
  have hv2 : v 2 = 0 := mul_self_eq_zero.mp (by
    calc v 2 * v 2 = -((-v 2) * (-v 2) + (-v 2) * v 2 + v 2 * (-v 2)) := by ring
      _ = 0 := by rw [hvF, neg_zero])
  apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]

end FiniteFieldConics

/-! ### 4. Standard parabola conic `X₀² - X₁ X₂`, tangents, secants, and parametrization -/

section ParabolaExamples

/-- The standard conic `X₀^2 - X₁ X₂` in `K[X₀, X₁, X₂]`. -/
noncomputable def parabolaConic (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2
/-- Definitional unfolding of `Configuration.ofField.parabolaConic`. -/
private lemma parabolaConic_def (K : Type*) [CommRing K] :
    parabolaConic K = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2 := rfl
@[simp, grind =] theorem eval_parabolaConic_eq {K : Type*} [CommRing K] (v : Fin 3 → K) :
    MvPolynomial.eval v (parabolaConic K) = v 0 ^ 2 - v 1 * v 2 := by simp [parabolaConic]
/-- `parabolaConic K` is homogeneous of degree `2`. -/
lemma isHomogeneous_parabolaConic (K : Type*) [CommRing K] : (parabolaConic K).IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X_pow 0 2).sub
    ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 2))
@[simp, grind =] theorem formalGrad_parabolaConic {K : Type*} [CommRing K] (v : Fin 3 → K) :
    formalGrad (parabolaConic K) v = ![2 * v 0, -v 2, -v 1] := by
  ext i; fin_cases i <;> simp [parabolaConic, formalGrad_apply, MvPolynomial.pderiv_X]

/-- Over any field `K` (including `char(K) = 2`), `parabolaConic K` is a smooth conic. -/
theorem isSmoothConic_parabolaConic (K : Type*) [Field K] : IsSmoothConic (parabolaConic K) := by
  refine ⟨isHomogeneous_parabolaConic K, fun v hv hvF hgrad ↦ ?_⟩
  rw [formalGrad_parabolaConic] at hgrad
  have hv2 : v 2 = 0 := neg_eq_zero.mp (by simpa using congr_fun hgrad 1)
  have hv1 : v 1 = 0 := neg_eq_zero.mp (by simpa using congr_fun hgrad 2)
  rw [eval_parabolaConic_eq, hv1, hv2, mul_zero, sub_zero] at hvF
  apply hv; ext i; fin_cases i <;> simp [sq_eq_zero_iff.mp hvF, hv1, hv2]

/-- Every `[α : α ^ 2 : 1]` lies on `(parabolaConic K).projectiveZeroSet K`. -/
theorem mem_parabolaConic_param (K : Type*) [Field K] (α : K) :
    Projectivization.mk K (![α, α ^ 2, 1] : Fin 3 → K) (by simp) ∈
      (parabolaConic K).projectiveZeroSet K := by
  rw [(isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff, MvPolynomial.aeval_eq_eval,
    eval_parabolaConic_eq]; simp
/-- `[0 : 1 : 0]` lies on `(parabolaConic K).projectiveZeroSet K`. -/
theorem mem_parabolaConic_infty (K : Type*) [Field K] :
    Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈
      (parabolaConic K).projectiveZeroSet K := by
  rw [(isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff, MvPolynomial.aeval_eq_eval,
    eval_parabolaConic_eq]; simp
/-- `[1 : 1 : 1]` lies on `(parabolaConic K).projectiveZeroSet K`. -/
theorem mem_parabolaConic_ones (K : Type*) [Field K] :
    Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp) ∈
      (parabolaConic K).projectiveZeroSet K := by simpa using mem_parabolaConic_param K 1
/-- `[0 : 0 : 1]` lies on `(parabolaConic K).projectiveZeroSet K`. -/
theorem mem_parabolaConic_e2 (K : Type*) [Field K] :
    Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈
      (parabolaConic K).projectiveZeroSet K := by simpa using mem_parabolaConic_param K 0

/-- On `parabolaConic K`, `[2 : -1 : -1]` is the unique tangent line at `[1 : 1 : 1]`,
parameterized by `[1 : 1 + s : 1 - s]` (`s : K`), meeting the conic uniquely at `s = 0`. -/
theorem parabolaConic_tangent_at_ones (K : Type*) [Field K] :
    formalGrad (parabolaConic K) ![1, 1, 1] = ![2, -1, -1] ∧
      let t := Projectivization.mk K (![2, -1, -1] : Fin 3 → K)
        (by intro h; simpa using congr_fun h 1)
      Configuration.IsTangentLine ((parabolaConic K).projectiveZeroSet K) t ∧
        (∀ q ∈ (parabolaConic K).projectiveZeroSet K,
          q ∈ t → q = Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp)) ∧
        ∀ s : K,
          Projectivization.mk K (![1, 1 + s, 1 - s] : Fin 3 → K)
            (by intro h; simpa using congr_fun h 0) ∈ t ∧
          (Projectivization.mk K (![1, 1 + s, 1 - s] : Fin 3 → K)
            (by intro h; simpa using congr_fun h 0) ∈ (parabolaConic K).projectiveZeroSet K ↔
              s = 0) := by
  let t := Projectivization.mk K (![2, -1, -1] : Fin 3 → K) (by intro h; simpa using congr_fun h 1)
  have htan : Configuration.IsTangentLine ((parabolaConic K).projectiveZeroSet K) t := by
    simpa only [show formalGrad (parabolaConic K) ![1, 1, 1] = ![2, -1, -1] by simp] using
      isTangentLine_formalGrad_of_isSmoothConic (isSmoothConic_parabolaConic K)
        (v := ![1, 1, 1]) (by simp) (by simp)
  refine ⟨by simp, htan, (isTangentLine_of_mem_iff (mem_parabolaConic_ones K) (by
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring)).mp htan,
    fun s ↦ ⟨by rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring, ?_⟩⟩
  rw [(isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff, MvPolynomial.aeval_eq_eval,
    eval_parabolaConic_eq, show (![1, 1 + s, 1 - s] : Fin 3 → K) 0 ^ 2 -
      ![1, 1 + s, 1 - s] 1 * ![1, 1 + s, 1 - s] 2 = s ^ 2 by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; ring, sq_eq_zero_iff]

/-- The line `[1 : -1 : 0]` joins `[1 : 1 : 1]` and `[0 : 0 : 1]`, contains `[1 + s : 1 + s : 1]`
for all `s : K`, and meets `(parabolaConic K).projectiveZeroSet K` iff `s = 0 ∨ s = -1`. -/
theorem parabolaConic_secant_ones_e2 (K : Type*) [Field K] :
    let l := Projectivization.mk K (![1, -1, 0] : Fin 3 → K)
      (by intro h; simpa using congr_fun h 0)
    Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp) ∈ l ∧
      Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ l ∧
      ∀ s : K,
        Projectivization.mk K (![1 + s, 1 + s, 1] : Fin 3 → K)
          (by intro h; simpa using congr_fun h 2) ∈ l ∧
        (Projectivization.mk K (![1 + s, 1 + s, 1] : Fin 3 → K)
          (by intro h; simpa using congr_fun h 2) ∈ (parabolaConic K).projectiveZeroSet K ↔
            s = 0 ∨ s = -1) := by
  intro l; refine ⟨?_, ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring
  · rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring
  · rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring
  · rw [(isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff, MvPolynomial.aeval_eq_eval,
      eval_parabolaConic_eq, show (![1 + s, 1 + s, 1] : Fin 3 → K) 0 ^ 2 -
        ![1 + s, 1 + s, 1] 1 * ![1 + s, 1 + s, 1] 2 = s * (s + 1) by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; ring, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- At `[0 : 0 : 1]`, `formalGrad (parabolaConic K)` is `[0 : -1 : 0]`, giving the tangent line
`[0 : 1 : 0]` meeting `(parabolaConic K).projectiveZeroSet K` uniquely at `[0 : 0 : 1]`. -/
theorem parabolaConic_tangent_at_e2 (K : Type*) [Field K] :
    formalGrad (parabolaConic K) ![0, 0, 1] = ![0, -1, 0] ∧
      Projectivization.mk K (![0, -1, 0] : Fin 3 → K) (by intro h; simpa using congr_fun h 1) =
        Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∧
      Configuration.IsTangentLine ((parabolaConic K).projectiveZeroSet K)
        (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)) ∧
      ∀ q ∈ (parabolaConic K).projectiveZeroSet K,
        q ∈ Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) →
          q = Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) := by
  have hl_eq : Projectivization.mk K (![0, -1, 0] : Fin 3 → K)
      (by intro h; simpa using congr_fun h 1) =
      Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) :=
    (Projectivization.mk_eq_mk_iff' K _ _ _ (by simp)).mpr ⟨-1, by ext i; fin_cases i <;> simp⟩
  have htan : Configuration.IsTangentLine ((parabolaConic K).projectiveZeroSet K)
      (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)) := by
    simpa only [show formalGrad (parabolaConic K) ![0, 0, 1] = ![0, -1, 0] by simp, hl_eq] using
      isTangentLine_formalGrad_of_isSmoothConic (isSmoothConic_parabolaConic K)
        (v := ![0, 0, 1]) (by simp) (by simp)
  refine ⟨by simp, hl_eq, htan, (isTangentLine_of_mem_iff (mem_parabolaConic_e2 K) (by
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring)).mp htan⟩

/-- The line `[-α : 1 : 0]` (`y = α x`) through `[0 : 0 : 1]` contains `[t : α t : 1]` for all
`t : K` and meets `(parabolaConic K).projectiveZeroSet K` iff `t = 0 ∨ t = α`
(`Segre.tex`, lines 230–232). -/
theorem parabolaConic_secant_at_e2 (K : Type*) [Field K] (α : K) :
    let l := Projectivization.mk K (![-α, 1, 0] : Fin 3 → K)
      (by intro h; simpa using congr_fun h 1)
    Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ l ∧
      ∀ t : K,
        Projectivization.mk K (![t, α * t, 1] : Fin 3 → K)
          (by intro h; simpa using congr_fun h 2) ∈ l ∧
        (Projectivization.mk K (![t, α * t, 1] : Fin 3 → K)
          (by intro h; simpa using congr_fun h 2) ∈ (parabolaConic K).projectiveZeroSet K ↔
            t = 0 ∨ t = α) := by
  intro l; refine ⟨?_, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring
  · rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_cons3]; ring
  · rw [(isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff, MvPolynomial.aeval_eq_eval,
      eval_parabolaConic_eq, show (![t, α * t, 1] : Fin 3 → K) 0 ^ 2 -
        ![t, α * t, 1] 1 * ![t, α * t, 1] 2 = t * (t - α) by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; ring, mul_eq_zero, sub_eq_zero]

/-- Over any field `K`, `(parabolaConic K).projectiveZeroSet K` consists precisely of
`{[α : α^2 : 1] | α : K}` together with `[0 : 1 : 0]`. -/
theorem parabolaConic_projectiveZeroSet_eq_param (K : Type*) [Field K] :
    (parabolaConic K).projectiveZeroSet K =
      {p | ∃ α : K, p = Projectivization.mk K ![α, α ^ 2, 1]
        (by intro h; simpa using congr_fun h 2)} ∪
      {Projectivization.mk K ![0, 1, 0] (by simp)} := by
  ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun ⟨α, hα⟩ ↦ hα ▸ mem_parabolaConic_param K α)
    (fun h ↦ h ▸ mem_parabolaConic_infty K)⟩
  induction p using Projectivization.ind with | h v hv =>
  have hvF : v 0 ^ 2 - v 1 * v 2 = 0 := by
    simpa [eval_parabolaConic_eq] using
      ((isHomogeneous_parabolaConic K).mem_projectiveZeroSet_mk_iff hv).mp hp
  by_cases hv2 : v 2 = 0
  · right; rw [hv2, mul_zero, sub_zero] at hvF
    exact (Projectivization.mk_eq_mk_iff' K v ![0, 1, 0] hv (by simp)).mpr
      ⟨v 1, by ext i; fin_cases i <;> simp [sq_eq_zero_iff.mp hvF, hv2]⟩
  · left; refine ⟨v 0 / v 2, (Projectivization.mk_eq_mk_iff' K v ![v 0 / v 2, (v 0 / v 2) ^ 2, 1]
      hv (by intro h; simpa using congr_fun h 2)).mpr ⟨v 2, ?_⟩⟩
    have hv1 : v 1 = v 2 * (v 0 / v 2) ^ 2 := mul_right_cancel₀ hv2 (by
      calc v 1 * v 2 = v 0 ^ 2 := (sub_eq_zero.mp hvF).symm
        _ = v 2 * (v 0 / v 2) ^ 2 * v 2 := by field_simp [hv2])
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv2, hv1]

end ParabolaExamples

end Papers.arxiv_2301_05171

end
