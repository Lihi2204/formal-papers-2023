module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt

/-!
# McCormick Bilinear Envelope and Convex Hull for Polar Quadratic Sets

This module formalizes the convex hull of the polar quadratic set $\mathcal{H}_{ij}$ arising in
semidefinite relaxations of complex quadratic programming problems, together with its
second-order cone reformulation, its unit-modulus specialization, a counterexample to the literal
defining equation omitting nonnegativity of $R_{ij}$, and a non-degenerate strict-relaxation
witness.

## Main declarations

- `Papers.arxiv_2305_09934.mccormickLowerIneq`,
  `Papers.arxiv_2305_09934.mccormickLowerIneq_def`,
  `Papers.arxiv_2305_09934.mccormickLowerIneq_iff`: lower McCormick linear inequality.
- `Papers.arxiv_2305_09934.mccormickUpperIneq`,
  `Papers.arxiv_2305_09934.mccormickUpperIneq_def`,
  `Papers.arxiv_2305_09934.mccormickUpperIneq_iff`: upper McCormick linear inequality.
- `Papers.arxiv_2305_09934.hSet`, `Papers.arxiv_2305_09934.hSet_def`,
  `Papers.arxiv_2305_09934.mem_hSet_iff`: polar quadratic set with nonnegativity constraint
  $0 \le R_{ij}$.
- `Papers.arxiv_2305_09934.hSetLiteral`, `Papers.arxiv_2305_09934.hSetLiteral_def`,
  `Papers.arxiv_2305_09934.mem_hSetLiteral_iff`: literal quadratic set without $0 \le R_{ij}$.
- `Papers.arxiv_2305_09934.hHullDesc`, `Papers.arxiv_2305_09934.hHullDesc_def`,
  `Papers.arxiv_2305_09934.mem_hHullDesc_iff`: convex-hull description via box bounds, the
  rotated second-order cone inequality $R_{ij}^2 \le R_{ii} R_{jj}$, and the two McCormick
  inequalities.
- `Papers.arxiv_2305_09934.mem_hSet_iff_exists_radii`: polar radius parameterization of
  `Papers.arxiv_2305_09934.hSet`.
- `Papers.arxiv_2305_09934.mccormickLowerIneq_of_mem_hSet`,
  `Papers.arxiv_2305_09934.mccormickUpperIneq_of_mem_hSet`: validity of the McCormick
  inequalities on `Papers.arxiv_2305_09934.hSet`.
- `Papers.arxiv_2305_09934.nonneg_of_mem_hHullDesc`,
  `Papers.arxiv_2305_09934.convex_hHullDesc`,
  `Papers.arxiv_2305_09934.convexHull_hSet_eq`: nonnegativity, convexity, and exact convex hull
  equality `convexHull ℝ (hSet li ui lj uj) = hHullDesc li ui lj uj`.
- `Papers.arxiv_2305_09934.sq_le_mul_iff_sqrt_le_add`: second-order cone reformulation of
  $R_{ij}^2 \le R_{ii} R_{jj}$.
- `Papers.arxiv_2305_09934.bounds_of_unit_right`,
  `Papers.arxiv_2305_09934.mem_hHullDesc_unit_right_iff`: unit-right specialization
  $l_j = u_j = 1$ recovering the linear modulus bounds.
- `Papers.arxiv_2305_09934.hSetLiteral_counterexample`: refutation of the McCormick
  inequalities and convex hull description on the literal set
  `Papers.arxiv_2305_09934.hSetLiteral`.
- `Papers.arxiv_2305_09934.hHullDesc_nondegenerate_witness`: non-degenerate joint-hypothesis
  and strict-relaxation witness on `[1, 2] × [1, 2]`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Eq. `(2)` (line 188) and the defining equation of $\mathcal{H}_{ij}$ (lines 203–205):
  `Papers.arxiv_2305_09934.hSet`, `Papers.arxiv_2305_09934.hSetLiteral`,
  `Papers.arxiv_2305_09934.mem_hSet_iff_exists_radii`.
- Theorem 2.1, Eqs. `(4)`–`(5)` (lines 207–220):
  `Papers.arxiv_2305_09934.mccormickLowerIneq`,
  `Papers.arxiv_2305_09934.mccormickUpperIneq`, `Papers.arxiv_2305_09934.hHullDesc`,
  `Papers.arxiv_2305_09934.mccormickLowerIneq_of_mem_hSet`,
  `Papers.arxiv_2305_09934.mccormickUpperIneq_of_mem_hSet`,
  `Papers.arxiv_2305_09934.nonneg_of_mem_hHullDesc`,
  `Papers.arxiv_2305_09934.convex_hHullDesc`, `Papers.arxiv_2305_09934.convexHull_hSet_eq`.
- Second-order cone reformulation (line 222):
  `Papers.arxiv_2305_09934.sq_le_mul_iff_sqrt_le_add`.
- `(ECSDP4)` unit-bound specialization $l_{n+1} = u_{n+1} = 1$ (Section 3.2, lines 564,
  568–569): `Papers.arxiv_2305_09934.bounds_of_unit_right`,
  `Papers.arxiv_2305_09934.mem_hHullDesc_unit_right_iff`.

## Formalization notes

In `CSDR.tex` (`arXiv:2305.09934v1`), Eq. `(3)` of the bilinear
relaxation setup (the display defining $\mathcal{H}_{ij}$ at lines 203–205) omits the
polar sign condition $0 \le R_{ij}$ inherited from $|X_{ij}| = R_{ij}$ in Eq. `(2)`.
Without $0 \le R_{ij}$, points with $R_{ij} = -\sqrt{R_{ii} R_{jj}}$ belong to the literal set
`Papers.arxiv_2305_09934.hSetLiteral`, violating Eqs. `(4)` and `(5)` and the convex
hull characterization in Theorem 2.1, as witnessed by
`Papers.arxiv_2305_09934.hSetLiteral_counterexample`. Restoring $0 \le R_{ij}$ in
`Papers.arxiv_2305_09934.hSet` makes Theorem 2.1 hold unconditionally for all
$0 \le l_i \le u_i$ and $0 \le l_j \le u_j$.
-/

public section

namespace Papers.arxiv_2305_09934

/-! ### McCormick inequalities and polar quadratic sets -/

/-- Lower McCormick linear inequality for the bilinear product `rij` on `[li, ui] × [lj, uj]`. -/
def mccormickLowerIneq (li ui lj uj rii rjj rij : ℝ) : Prop :=
  (lj ^ 2 + lj * uj) * rii + (li ^ 2 + li * ui) * rjj + li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
    (li + ui) * (lj + uj) * rij

/-- Definitional equality for `Papers.arxiv_2305_09934.mccormickLowerIneq`. -/
lemma mccormickLowerIneq_def (li ui lj uj rii rjj rij : ℝ) :
    mccormickLowerIneq li ui lj uj rii rjj rij =
      ((lj ^ 2 + lj * uj) * rii + (li ^ 2 + li * ui) * rjj +
        li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤ (li + ui) * (lj + uj) * rij) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.mccormickLowerIneq`. -/
@[simp, grind =]
lemma mccormickLowerIneq_iff {li ui lj uj rii rjj rij : ℝ} :
    mccormickLowerIneq li ui lj uj rii rjj rij ↔
      (lj ^ 2 + lj * uj) * rii + (li ^ 2 + li * ui) * rjj +
        li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤ (li + ui) * (lj + uj) * rij := by
  rw [mccormickLowerIneq_def]

/-- Upper McCormick linear inequality for the bilinear product `rij` on `[li, ui] × [lj, uj]`. -/
def mccormickUpperIneq (li ui lj uj rii rjj rij : ℝ) : Prop :=
  (uj ^ 2 + lj * uj) * rii + (ui ^ 2 + li * ui) * rjj + li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤
    (li + ui) * (lj + uj) * rij

/-- Definitional equality for `Papers.arxiv_2305_09934.mccormickUpperIneq`. -/
lemma mccormickUpperIneq_def (li ui lj uj rii rjj rij : ℝ) :
    mccormickUpperIneq li ui lj uj rii rjj rij =
      ((uj ^ 2 + lj * uj) * rii + (ui ^ 2 + li * ui) * rjj +
        li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤ (li + ui) * (lj + uj) * rij) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.mccormickUpperIneq`. -/
@[simp, grind =]
lemma mccormickUpperIneq_iff {li ui lj uj rii rjj rij : ℝ} :
    mccormickUpperIneq li ui lj uj rii rjj rij ↔
      (uj ^ 2 + lj * uj) * rii + (ui ^ 2 + li * ui) * rjj +
        li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤ (li + ui) * (lj + uj) * rij := by
  rw [mccormickUpperIneq_def]

/-- Polar quadratic set `{(rii, rjj, rij) | li^2 ≤ rii ≤ ui^2, lj^2 ≤ rjj ≤ uj^2, 0 ≤ rij,
rij^2 = rii * rjj}`. -/
def hSet (li ui lj uj : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
    0 ≤ p.2.2 ∧ p.2.2 ^ 2 = p.1 * p.2.1}

/-- Definitional equality for `Papers.arxiv_2305_09934.hSet`. -/
lemma hSet_def (li ui lj uj : ℝ) :
    hSet li ui lj uj = {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
      0 ≤ p.2.2 ∧ p.2.2 ^ 2 = p.1 * p.2.1} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.hSet`. -/
@[simp, grind =]
lemma mem_hSet_iff {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ hSet li ui lj uj ↔
      li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
        0 ≤ p.2.2 ∧ p.2.2 ^ 2 = p.1 * p.2.1 := by
  rw [hSet_def, Set.mem_ofPred_eq]

/-- Literal quadratic set without the polar nonnegativity condition `0 ≤ rij`. -/
def hSetLiteral (li ui lj uj : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
    p.2.2 ^ 2 = p.1 * p.2.1}

/-- Definitional equality for `Papers.arxiv_2305_09934.hSetLiteral`. -/
lemma hSetLiteral_def (li ui lj uj : ℝ) :
    hSetLiteral li ui lj uj = {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧
      p.2.1 ≤ uj ^ 2 ∧ p.2.2 ^ 2 = p.1 * p.2.1} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.hSetLiteral`. -/
@[simp, grind =]
lemma mem_hSetLiteral_iff {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ hSetLiteral li ui lj uj ↔
      li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
        p.2.2 ^ 2 = p.1 * p.2.1 := by
  rw [hSetLiteral_def, Set.mem_ofPred_eq]

/-- Convex-hull description via box bounds, the rotated cone inequality `rij^2 ≤ rii * rjj`, and
the two McCormick inequalities `mccormickLowerIneq` and `mccormickUpperIneq`. -/
def hHullDesc (li ui lj uj : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
    p.2.2 ^ 2 ≤ p.1 * p.2.1 ∧ mccormickLowerIneq li ui lj uj p.1 p.2.1 p.2.2 ∧
      mccormickUpperIneq li ui lj uj p.1 p.2.1 p.2.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.hHullDesc`. -/
lemma hHullDesc_def (li ui lj uj : ℝ) :
    hHullDesc li ui lj uj =
      {p | li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
        p.2.2 ^ 2 ≤ p.1 * p.2.1 ∧ mccormickLowerIneq li ui lj uj p.1 p.2.1 p.2.2 ∧
          mccormickUpperIneq li ui lj uj p.1 p.2.1 p.2.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.hHullDesc`. -/
@[simp, grind =]
lemma mem_hHullDesc_iff {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ hHullDesc li ui lj uj ↔
      li ^ 2 ≤ p.1 ∧ p.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ p.2.1 ∧ p.2.1 ≤ uj ^ 2 ∧
        p.2.2 ^ 2 ≤ p.1 * p.2.1 ∧ mccormickLowerIneq li ui lj uj p.1 p.2.1 p.2.2 ∧
          mccormickUpperIneq li ui lj uj p.1 p.2.1 p.2.2 := by
  rw [hHullDesc_def, Set.mem_ofPred_eq]

/-! ### Polar parameterization and validity of McCormick inequalities -/

/-- Under nonnegative bounds `0 ≤ li ≤ ui` and `0 ≤ lj ≤ uj`, membership in
`Papers.arxiv_2305_09934.hSet` is equivalent to the existence of radii `ri ∈ [li, ui]` and
`rj ∈ [lj, uj]` with `p = (ri ^ 2, rj ^ 2, ri * rj)`. -/
theorem mem_hSet_iff_exists_radii {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj) :
    p ∈ hSet li ui lj uj ↔
      ∃ ri rj : ℝ, li ≤ ri ∧ ri ≤ ui ∧ lj ≤ rj ∧ rj ≤ uj ∧ p = (ri ^ 2, rj ^ 2, ri * rj) := by
  rw [mem_hSet_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hr1 : 0 ≤ p.1 := (sq_nonneg li).trans h1
    have hr2 : 0 ≤ p.2.1 := (sq_nonneg lj).trans h3
    refine ⟨Real.sqrt p.1, Real.sqrt p.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.le_sqrt_of_sq_le h1
    · exact Real.sqrt_le_left (hli.trans hui) |>.mpr h2
    · exact Real.le_sqrt_of_sq_le h3
    · exact Real.sqrt_le_left (hlj.trans huj) |>.mpr h4
    · have hprod : Real.sqrt p.1 * Real.sqrt p.2.1 = p.2.2 := by
        refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h5).mp ?_
        rw [mul_pow, Real.sq_sqrt hr1, Real.sq_sqrt hr2, h6]
      refine Prod.ext (Real.sq_sqrt hr1).symm (Prod.ext (Real.sq_sqrt hr2).symm hprod.symm)
  · rintro ⟨ri, rj, hri1, hri2, hrj1, hrj2, rfl⟩
    have hri0 : 0 ≤ ri := hli.trans hri1
    have hrj0 : 0 ≤ rj := hlj.trans hrj1
    refine ⟨?_, ?_, ?_, ?_, mul_nonneg hri0 hrj0, by ring⟩
    · exact (sq_le_sq₀ hli hri0).mpr hri1
    · exact (sq_le_sq₀ hri0 (hli.trans hui)).mpr hri2
    · exact (sq_le_sq₀ hlj hrj0).mpr hrj1
    · exact (sq_le_sq₀ hrj0 (hlj.trans huj)).mpr hrj2

/-- Validity of `Papers.arxiv_2305_09934.mccormickLowerIneq` on
`Papers.arxiv_2305_09934.hSet` for nonnegative bounds `0 ≤ li ≤ ui` and `0 ≤ lj ≤ uj`. -/
theorem mccormickLowerIneq_of_mem_hSet {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (hp : p ∈ hSet li ui lj uj) :
    mccormickLowerIneq li ui lj uj p.1 p.2.1 p.2.2 := by
  obtain ⟨ri, rj, hri1, hri2, hrj1, hrj2, rfl⟩ :=
    (mem_hSet_iff_exists_radii hli hui hlj huj).mp hp
  rw [mccormickLowerIneq_iff]
  have hid :
      (li + ui) * (lj + uj) * (ri * rj) -
        ((lj ^ 2 + lj * uj) * ri ^ 2 + (li ^ 2 + li * ui) * rj ^ 2 +
          li * lj * ui * uj - li ^ 2 * lj ^ 2) =
        lj * (lj + uj) * (ri - li) * (ui - ri) +
          li * (li + ui) * (rj - lj) * (uj - rj) +
          (li + ui) * (lj + uj) * (ri - li) * (rj - lj) := by
    ring
  have hnonneg :
      0 ≤ lj * (lj + uj) * (ri - li) * (ui - ri) +
        li * (li + ui) * (rj - lj) * (uj - rj) +
        (li + ui) * (lj + uj) * (ri - li) * (rj - lj) := by
    have h1 : 0 ≤ lj * (lj + uj) * (ri - li) * (ui - ri) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg hlj (by linarith)) (sub_nonneg.mpr hri1))
        (sub_nonneg.mpr hri2)
    have h2 : 0 ≤ li * (li + ui) * (rj - lj) * (uj - rj) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg hli (by linarith)) (sub_nonneg.mpr hrj1))
        (sub_nonneg.mpr hrj2)
    have h3 : 0 ≤ (li + ui) * (lj + uj) * (ri - li) * (rj - lj) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hri1))
        (sub_nonneg.mpr hrj1)
    linarith
  linarith

/-- Validity of `Papers.arxiv_2305_09934.mccormickUpperIneq` on
`Papers.arxiv_2305_09934.hSet` for nonnegative bounds `0 ≤ li ≤ ui` and `0 ≤ lj ≤ uj`. -/
theorem mccormickUpperIneq_of_mem_hSet {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (hp : p ∈ hSet li ui lj uj) :
    mccormickUpperIneq li ui lj uj p.1 p.2.1 p.2.2 := by
  obtain ⟨ri, rj, hri1, hri2, hrj1, hrj2, rfl⟩ :=
    (mem_hSet_iff_exists_radii hli hui hlj huj).mp hp
  rw [mccormickUpperIneq_iff]
  have hid :
      (li + ui) * (lj + uj) * (ri * rj) -
        ((uj ^ 2 + lj * uj) * ri ^ 2 + (ui ^ 2 + li * ui) * rj ^ 2 +
          li * lj * ui * uj - ui ^ 2 * uj ^ 2) =
        uj * (lj + uj) * (ri - li) * (ui - ri) +
          ui * (li + ui) * (rj - lj) * (uj - rj) +
          (li + ui) * (lj + uj) * (ui - ri) * (uj - rj) := by
    ring
  have hnonneg :
      0 ≤ uj * (lj + uj) * (ri - li) * (ui - ri) +
        ui * (li + ui) * (rj - lj) * (uj - rj) +
        (li + ui) * (lj + uj) * (ui - ri) * (uj - rj) := by
    have hui0 : 0 ≤ ui := hli.trans hui
    have huj0 : 0 ≤ uj := hlj.trans huj
    have h1 : 0 ≤ uj * (lj + uj) * (ri - li) * (ui - ri) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg huj0 (by linarith)) (sub_nonneg.mpr hri1))
        (sub_nonneg.mpr hri2)
    have h2 : 0 ≤ ui * (li + ui) * (rj - lj) * (uj - rj) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg hui0 (by linarith)) (sub_nonneg.mpr hrj1))
        (sub_nonneg.mpr hrj2)
    have h3 : 0 ≤ (li + ui) * (lj + uj) * (ui - ri) * (uj - rj) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hri2))
        (sub_nonneg.mpr hrj2)
    linarith
  linarith

/-! ### Convexity and exact convex hull of `Papers.arxiv_2305_09934.hSet` -/

/-- Every point in `Papers.arxiv_2305_09934.hHullDesc` has nonnegative third coordinate when
`0 ≤ li ≤ ui` and `0 ≤ lj ≤ uj`. -/
theorem nonneg_of_mem_hHullDesc {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (hp : p ∈ hHullDesc li ui lj uj) : 0 ≤ p.2.2 := by
  rw [mem_hHullDesc_iff] at hp
  rcases hp with ⟨h1, h2, h3, h4, h5, hlow, _⟩
  by_cases hui0 : ui = 0
  · have hli0 : li = 0 := le_antisymm (hui.trans hui0.le) hli
    have hp1 : p.1 = 0 := by
      have hsq1 : p.1 ≤ 0 := by simpa [hui0] using h2
      have hsq0 : 0 ≤ p.1 := by simpa [hli0] using h1
      exact le_antisymm hsq1 hsq0
    have hp3 : p.2.2 ^ 2 ≤ 0 := by simpa [hp1] using h5
    have hp3eq : p.2.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hp3 (sq_nonneg p.2.2))
    exact hp3eq.ge
  · by_cases huj0 : uj = 0
    · have hlj0 : lj = 0 := le_antisymm (huj.trans huj0.le) hlj
      have hp2 : p.2.1 = 0 := by
        have hsq1 : p.2.1 ≤ 0 := by simpa [huj0] using h4
        have hsq0 : 0 ≤ p.2.1 := by simpa [hlj0] using h3
        exact le_antisymm hsq1 hsq0
      have hp3 : p.2.2 ^ 2 ≤ 0 := by simpa [hp2] using h5
      have hp3eq : p.2.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hp3 (sq_nonneg p.2.2))
      exact hp3eq.ge
    · have huipos : 0 < ui := lt_of_le_of_ne (hli.trans hui) (Ne.symm hui0)
      have hujpos : 0 < uj := lt_of_le_of_ne (hlj.trans huj) (Ne.symm huj0)
      have hden : 0 < (li + ui) * (lj + uj) := mul_pos (by linarith) (by linarith)
      rw [mccormickLowerIneq_iff] at hlow
      have hc1 : 0 ≤ lj ^ 2 + lj * uj := add_nonneg (sq_nonneg lj) (mul_nonneg hlj hujpos.le)
      have hc2 : 0 ≤ li ^ 2 + li * ui := add_nonneg (sq_nonneg li) (mul_nonneg hli huipos.le)
      have hbox :
          (lj ^ 2 + lj * uj) * li ^ 2 + (li ^ 2 + li * ui) * lj ^ 2 +
            li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
            (lj ^ 2 + lj * uj) * p.1 + (li ^ 2 + li * ui) * p.2.1 +
              li * lj * ui * uj - li ^ 2 * lj ^ 2 := by
        have hm1 : (lj ^ 2 + lj * uj) * li ^ 2 ≤ (lj ^ 2 + lj * uj) * p.1 :=
          mul_le_mul_of_nonneg_left h1 hc1
        have hm2 : (li ^ 2 + li * ui) * lj ^ 2 ≤ (li ^ 2 + li * ui) * p.2.1 :=
          mul_le_mul_of_nonneg_left h3 hc2
        linarith
      have hnonneg_lhs :
          0 ≤ (lj ^ 2 + lj * uj) * li ^ 2 + (li ^ 2 + li * ui) * lj ^ 2 +
            li * lj * ui * uj - li ^ 2 * lj ^ 2 := by
        have heq :
            (lj ^ 2 + lj * uj) * li ^ 2 + (li ^ 2 + li * ui) * lj ^ 2 +
              li * lj * ui * uj - li ^ 2 * lj ^ 2 =
              li ^ 2 * lj ^ 2 + li ^ 2 * lj * uj + li * ui * lj ^ 2 + li * lj * ui * uj := by
          ring
        rw [heq]
        have ht1 : 0 ≤ li ^ 2 * lj ^ 2 := mul_nonneg (sq_nonneg li) (sq_nonneg lj)
        have ht2 : 0 ≤ li ^ 2 * lj * uj :=
          mul_nonneg (mul_nonneg (sq_nonneg li) hlj) hujpos.le
        have ht3 : 0 ≤ li * ui * lj ^ 2 :=
          mul_nonneg (mul_nonneg hli huipos.le) (sq_nonneg lj)
        have ht4 : 0 ≤ li * lj * ui * uj :=
          mul_nonneg (mul_nonneg (mul_nonneg hli hlj) huipos.le) hujpos.le
        linarith
      have hmul_nonneg : 0 ≤ (li + ui) * (lj + uj) * p.2.2 := hnonneg_lhs.trans (hbox.trans hlow)
      exact nonneg_of_mul_nonneg_right hmul_nonneg hden

private lemma convex_linear_ineq {c1 c2 c0 c3 x1 x2 x3 y1 y2 y3 a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c1 * x1 + c2 * x2 + c0 ≤ c3 * x3)
    (hy : c1 * y1 + c2 * y2 + c0 ≤ c3 * y3) :
    c1 * (a * x1 + b * y1) + c2 * (a * x2 + b * y2) + c0 ≤ c3 * (a * x3 + b * y3) := by
  have hcomb :
      a * (c1 * x1 + c2 * x2 + c0) + b * (c1 * y1 + c2 * y2 + c0) ≤
        a * (c3 * x3) + b * (c3 * y3) :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hl :
      c1 * (a * x1 + b * y1) + c2 * (a * x2 + b * y2) + c0 =
        a * (c1 * x1 + c2 * x2 + c0) + b * (c1 * y1 + c2 * y2 + c0) := by
    calc
      c1 * (a * x1 + b * y1) + c2 * (a * x2 + b * y2) + c0
          = c1 * (a * x1 + b * y1) + c2 * (a * x2 + b * y2) + (a + b) * c0 := by rw [hab, one_mul]
      _ = a * (c1 * x1 + c2 * x2 + c0) + b * (c1 * y1 + c2 * y2 + c0) := by ring
  have hr : c3 * (a * x3 + b * y3) = a * (c3 * x3) + b * (c3 * y3) := by ring
  rw [hl, hr]
  exact hcomb

/-- Convexity of `Papers.arxiv_2305_09934.hHullDesc` for nonnegative bounds `0 ≤ li ≤ ui` and
`0 ≤ lj ≤ uj`. -/
theorem convex_hHullDesc {li ui lj uj : ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj) :
    Convex ℝ (hHullDesc li ui lj uj) := by
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x.2.2 := nonneg_of_mem_hHullDesc hli hui hlj huj hx
  have hy0 : 0 ≤ y.2.2 := nonneg_of_mem_hHullDesc hli hui hlj huj hy
  rw [mem_hHullDesc_iff] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hxlow, hxup⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hylow, hyup⟩
  rw [mccormickLowerIneq_iff] at hxlow hylow ⊢
  rw [mccormickUpperIneq_iff] at hxup hyup ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change li ^ 2 ≤ a * x.1 + b * y.1
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    calc
      li ^ 2 = (a + b) * li ^ 2 := by rw [hab, one_mul]
      _ = a * li ^ 2 + b * li ^ 2 := by ring
      _ ≤ a * x.1 + b * y.1 := hcomb
  · change a * x.1 + b * y.1 ≤ ui ^ 2
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
    calc
      a * x.1 + b * y.1 ≤ a * ui ^ 2 + b * ui ^ 2 := hcomb
      _ = (a + b) * ui ^ 2 := by ring
      _ = ui ^ 2 := by rw [hab, one_mul]
  · change lj ^ 2 ≤ a * x.2.1 + b * y.2.1
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx3 ha) (mul_le_mul_of_nonneg_left hy3 hb)
    calc
      lj ^ 2 = (a + b) * lj ^ 2 := by rw [hab, one_mul]
      _ = a * lj ^ 2 + b * lj ^ 2 := by ring
      _ ≤ a * x.2.1 + b * y.2.1 := hcomb
  · change a * x.2.1 + b * y.2.1 ≤ uj ^ 2
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx4 ha) (mul_le_mul_of_nonneg_left hy4 hb)
    calc
      a * x.2.1 + b * y.2.1 ≤ a * uj ^ 2 + b * uj ^ 2 := hcomb
      _ = (a + b) * uj ^ 2 := by ring
      _ = uj ^ 2 := by rw [hab, one_mul]
  · change (a * x.2.2 + b * y.2.2) ^ 2 ≤ (a * x.1 + b * y.1) * (a * x.2.1 + b * y.2.1)
    have hx1pos : 0 ≤ x.1 := (sq_nonneg li).trans hx1
    have hx2pos : 0 ≤ x.2.1 := (sq_nonneg lj).trans hx3
    have hy1pos : 0 ≤ y.1 := (sq_nonneg li).trans hy1
    have hy2pos : 0 ≤ y.2.1 := (sq_nonneg lj).trans hy3
    have hmul : (x.2.2 ^ 2) * (y.2.2 ^ 2) ≤ (x.1 * x.2.1) * (y.1 * y.2.1) :=
      mul_le_mul hx5 hy5 (sq_nonneg y.2.2) (mul_nonneg hx1pos hx2pos)
    have hsq_xy : (2 * x.2.2 * y.2.2) ^ 2 ≤ (x.1 * y.2.1 + y.1 * x.2.1) ^ 2 := by
      calc
        (2 * x.2.2 * y.2.2) ^ 2 = 4 * (x.2.2 ^ 2 * y.2.2 ^ 2) := by ring
        _ ≤ 4 * ((x.1 * x.2.1) * (y.1 * y.2.1)) := by linarith
        _ = (x.1 * y.2.1 + y.1 * x.2.1) ^ 2 - (x.1 * y.2.1 - y.1 * x.2.1) ^ 2 := by ring
        _ ≤ (x.1 * y.2.1 + y.1 * x.2.1) ^ 2 := sub_le_self _ (sq_nonneg _)
    have hsum_nonneg : 0 ≤ x.1 * y.2.1 + y.1 * x.2.1 :=
      add_nonneg (mul_nonneg hx1pos hy2pos) (mul_nonneg hy1pos hx2pos)
    have hcross : 2 * x.2.2 * y.2.2 ≤ x.1 * y.2.1 + y.1 * x.2.1 :=
      (sq_le_sq₀ (mul_nonneg (mul_nonneg zero_le_two hx0) hy0) hsum_nonneg).mp hsq_xy
    have hdiff :
        (a * x.1 + b * y.1) * (a * x.2.1 + b * y.2.1) - (a * x.2.2 + b * y.2.2) ^ 2 =
          a ^ 2 * (x.1 * x.2.1 - x.2.2 ^ 2) + b ^ 2 * (y.1 * y.2.1 - y.2.2 ^ 2) +
            a * b * (x.1 * y.2.1 + y.1 * x.2.1 - 2 * x.2.2 * y.2.2) := by
      ring
    have hd1 : 0 ≤ a ^ 2 * (x.1 * x.2.1 - x.2.2 ^ 2) :=
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hx5)
    have hd2 : 0 ≤ b ^ 2 * (y.1 * y.2.1 - y.2.2 ^ 2) :=
      mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hy5)
    have hd3 : 0 ≤ a * b * (x.1 * y.2.1 + y.1 * x.2.1 - 2 * x.2.2 * y.2.2) :=
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hcross)
    linarith
  · change (lj ^ 2 + lj * uj) * (a * x.1 + b * y.1) +
        (li ^ 2 + li * ui) * (a * x.2.1 + b * y.2.1) + li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
      (li + ui) * (lj + uj) * (a * x.2.2 + b * y.2.2)
    have hxlow' :
        (lj ^ 2 + lj * uj) * x.1 + (li ^ 2 + li * ui) * x.2.1 +
            (li * lj * ui * uj - li ^ 2 * lj ^ 2) ≤
          (li + ui) * (lj + uj) * x.2.2 := by
      linarith
    have hylow' :
        (lj ^ 2 + lj * uj) * y.1 + (li ^ 2 + li * ui) * y.2.1 +
            (li * lj * ui * uj - li ^ 2 * lj ^ 2) ≤
          (li + ui) * (lj + uj) * y.2.2 := by
      linarith
    have hres := convex_linear_ineq ha hb hab hxlow' hylow'
    linarith
  · change (uj ^ 2 + lj * uj) * (a * x.1 + b * y.1) +
        (ui ^ 2 + li * ui) * (a * x.2.1 + b * y.2.1) + li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤
      (li + ui) * (lj + uj) * (a * x.2.2 + b * y.2.2)
    have hxup' :
        (uj ^ 2 + lj * uj) * x.1 + (ui ^ 2 + li * ui) * x.2.1 +
            (li * lj * ui * uj - ui ^ 2 * uj ^ 2) ≤
          (li + ui) * (lj + uj) * x.2.2 := by
      linarith
    have hyup' :
        (uj ^ 2 + lj * uj) * y.1 + (ui ^ 2 + li * ui) * y.2.1 +
            (li * lj * ui * uj - ui ^ 2 * uj ^ 2) ≤
          (li + ui) * (lj + uj) * y.2.2 := by
      linarith
    have hres := convex_linear_ineq ha hb hab hxup' hyup'
    linarith

private lemma mem_convexHull_three {s : Set (ℝ × ℝ × ℝ)} {x₁ x₂ x₃ : ℝ × ℝ × ℝ}
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hx₃ : x₃ ∈ s) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    α • x₁ + β • x₂ + γ • x₃ ∈ convexHull ℝ s := by
  by_cases hab : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    rw [hα0, hβ0, hγ1, zero_smul, zero_smul, add_zero, zero_add, one_smul]
    exact subset_convexHull ℝ s hx₃
  · have hpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hab)
    have h12 : (α / (α + β)) • x₁ + (β / (α + β)) • x₂ ∈ convexHull ℝ s := by
      refine (convex_convexHull ℝ s) (subset_convexHull ℝ s hx₁) (subset_convexHull ℝ s hx₂)
        (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) ?_
      rw [← add_div, div_self hab]
    have hcomb :
        (α + β) • ((α / (α + β)) • x₁ + (β / (α + β)) • x₂) + γ • x₃ =
          α • x₁ + β • x₂ + γ • x₃ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab]
    rw [← hcomb]
    exact (convex_convexHull ℝ s) h12 (subset_convexHull ℝ s hx₃) hpos.le hγ hsum

private lemma mem_convexHull_between_z {s : Set (ℝ × ℝ × ℝ)} {a b z₁ z₂ c : ℝ}
    (hz₁ : (a, b, z₁) ∈ convexHull ℝ s) (hz₂ : (a, b, z₂) ∈ convexHull ℝ s)
    (h₁ : z₁ ≤ c) (h₂ : c ≤ z₂) : (a, b, c) ∈ convexHull ℝ s := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with heq | hlt
  · have hc : c = z₁ := le_antisymm (h₂.trans heq.symm.le) h₁
    simpa [hc] using hz₁
  · have hden : 0 < z₂ - z₁ := sub_pos.mpr hlt
    have ht0 : 0 ≤ (c - z₁) / (z₂ - z₁) := div_nonneg (sub_nonneg.mpr h₁) hden.le
    have ht1 : 0 ≤ (z₂ - c) / (z₂ - z₁) := div_nonneg (sub_nonneg.mpr h₂) hden.le
    have htsum : (z₂ - c) / (z₂ - z₁) + (c - z₁) / (z₂ - z₁) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hpt :
        ((z₂ - c) / (z₂ - z₁)) • (a, b, z₁) + ((c - z₁) / (z₂ - z₁)) • (a, b, z₂) = (a, b, c) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (z₂ - c) / (z₂ - z₁) * a + (c - z₁) / (z₂ - z₁) * a = a
        field_simp
        ring
      · change (z₂ - c) / (z₂ - z₁) * b + (c - z₁) / (z₂ - z₁) * b = b
        field_simp
        ring
      · change (z₂ - c) / (z₂ - z₁) * z₁ + (c - z₁) / (z₂ - z₁) * z₂ = c
        field_simp
        ring
    rw [← hpt]
    exact (convex_convexHull ℝ s) hz₁ hz₂ ht1 ht0 htsum

private lemma corner_mem_hSet {li ui lj uj ri rj : ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (hri1 : li ≤ ri) (hri2 : ri ≤ ui) (hrj1 : lj ≤ rj) (hrj2 : rj ≤ uj) :
    (ri ^ 2, rj ^ 2, ri * rj) ∈ hSet li ui lj uj :=
  (mem_hSet_iff_exists_radii hli hui hlj huj).mpr
    ⟨ri, rj, hri1, hri2, hrj1, hrj2, rfl⟩

/-- Exact convex hull characterization of `Papers.arxiv_2305_09934.hSet` under nonnegative
bounds `0 ≤ li ≤ ui` and `0 ≤ lj ≤ uj`. -/
theorem convexHull_hSet_eq {li ui lj uj : ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj) :
    convexHull ℝ (hSet li ui lj uj) = hHullDesc li ui lj uj := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_hHullDesc hli hui hlj huj)
    intro p hp
    have hlow := mccormickLowerIneq_of_mem_hSet hli hui hlj huj hp
    have hup := mccormickUpperIneq_of_mem_hSet hli hui hlj huj hp
    rw [mem_hSet_iff] at hp
    rw [mem_hHullDesc_iff]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.le, hlow, hup⟩
  · intro p hp
    have hp0 : 0 ≤ p.2.2 := nonneg_of_mem_hHullDesc hli hui hlj huj hp
    rw [mem_hHullDesc_iff] at hp
    rcases hp with ⟨h1, h2, h3, h4, h5, hlow, hup⟩
    rcases eq_or_lt_of_le (hli.trans hui) with hui0 | huipos
    · have hp1 : p.1 = 0 := by
        have hsq1 : p.1 ≤ 0 := by simpa [← hui0] using h2
        have hsq0 : 0 ≤ p.1 := (sq_nonneg li).trans h1
        exact le_antisymm hsq1 hsq0
      have hp3 : p.2.2 = 0 := by
        have hsq : p.2.2 ^ 2 ≤ 0 := by simpa [hp1] using h5
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg p.2.2))
      exact subset_convexHull ℝ (hSet li ui lj uj)
        (mem_hSet_iff.mpr ⟨h1, h2, h3, h4, hp0, by rw [hp1, hp3]; ring⟩)
    · rcases eq_or_lt_of_le (hlj.trans huj) with huj0 | hujpos
      · have hp2 : p.2.1 = 0 := by
          have hsq1 : p.2.1 ≤ 0 := by simpa [← huj0] using h4
          have hsq0 : 0 ≤ p.2.1 := (sq_nonneg lj).trans h3
          exact le_antisymm hsq1 hsq0
        have hp3 : p.2.2 = 0 := by
          have hsq : p.2.2 ^ 2 ≤ 0 := by simpa [hp2] using h5
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg p.2.2))
        exact subset_convexHull ℝ (hSet li ui lj uj)
          (mem_hSet_iff.mpr ⟨h1, h2, h3, h4, hp0, by rw [hp2, hp3]; ring⟩)
      · have hprod_pos : 0 < (li + ui) * (lj + uj) := mul_pos (by linarith) (by linarith)
        have hA : (li ^ 2, lj ^ 2, li * lj) ∈ hSet li ui lj uj :=
          corner_mem_hSet hli hui hlj huj le_rfl hui le_rfl huj
        have hB : (li ^ 2, uj ^ 2, li * uj) ∈ hSet li ui lj uj :=
          corner_mem_hSet hli hui hlj huj le_rfl hui huj le_rfl
        have hC : (ui ^ 2, lj ^ 2, ui * lj) ∈ hSet li ui lj uj :=
          corner_mem_hSet hli hui hlj huj hui le_rfl le_rfl huj
        have hD : (ui ^ 2, uj ^ 2, ui * uj) ∈ hSet li ui lj uj :=
          corner_mem_hSet hli hui hlj huj hui le_rfl huj le_rfl
        have hr1 : 0 ≤ p.1 := (sq_nonneg li).trans h1
        have hr2 : 0 ≤ p.2.1 := (sq_nonneg lj).trans h3
        have hzhigh : (p.1, p.2.1, Real.sqrt (p.1 * p.2.1)) ∈ convexHull ℝ (hSet li ui lj uj) := by
          refine subset_convexHull ℝ (hSet li ui lj uj) (mem_hSet_iff.mpr ?_)
          exact ⟨h1, h2, h3, h4, Real.sqrt_nonneg _, Real.sq_sqrt (mul_nonneg hr1 hr2)⟩
        have hle_high : p.2.2 ≤ Real.sqrt (p.1 * p.2.1) := Real.le_sqrt_of_sq_le h5
        have hu_ex : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u * (ui ^ 2 - li ^ 2) = p.1 - li ^ 2 := by
          rcases eq_or_lt_of_le hui with rfl | hlt
          · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
          · have hden : 0 < ui ^ 2 - li ^ 2 := by
              have hfac : ui ^ 2 - li ^ 2 = (ui - li) * (ui + li) := by ring
              rw [hfac]
              exact mul_pos (sub_pos.mpr hlt) (by linarith)
            refine ⟨(p.1 - li ^ 2) / (ui ^ 2 - li ^ 2), div_nonneg (sub_nonneg.mpr h1) hden.le,
              (div_le_one hden).mpr (by linarith), div_mul_cancel₀ _ hden.ne'⟩
        have hv_ex : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ v * (uj ^ 2 - lj ^ 2) = p.2.1 - lj ^ 2 := by
          rcases eq_or_lt_of_le huj with rfl | hlt
          · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
          · have hden : 0 < uj ^ 2 - lj ^ 2 := by
              have hfac : uj ^ 2 - lj ^ 2 = (uj - lj) * (uj + lj) := by ring
              rw [hfac]
              exact mul_pos (sub_pos.mpr hlt) (by linarith)
            refine ⟨(p.2.1 - lj ^ 2) / (uj ^ 2 - lj ^ 2), div_nonneg (sub_nonneg.mpr h3) hden.le,
              (div_le_one hden).mpr (by linarith), div_mul_cancel₀ _ hden.ne'⟩
        obtain ⟨u, hu0, hu1, hueq⟩ := hu_ex
        obtain ⟨v, hv0, hv1, hveq⟩ := hv_ex
        have hp1_eq : p.1 = li ^ 2 + u * (ui ^ 2 - li ^ 2) := by linarith
        have hp2_eq : p.2.1 = lj ^ 2 + v * (uj ^ 2 - lj ^ 2) := by linarith
        rcases le_or_gt (u + v) 1 with huv | huv
        · let z := (1 - u - v) * (li * lj) + v * (li * uj) + u * (ui * lj)
          have hz_comb :
              (1 - u - v) • (li ^ 2, lj ^ 2, li * lj) +
                  v • (li ^ 2, uj ^ 2, li * uj) +
                  u • (ui ^ 2, lj ^ 2, ui * lj) =
                (p.1, p.2.1, z) := by
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · change (1 - u - v) * li ^ 2 + v * li ^ 2 + u * ui ^ 2 = p.1
              rw [hp1_eq]
              ring
            · change (1 - u - v) * lj ^ 2 + v * uj ^ 2 + u * lj ^ 2 = p.2.1
              rw [hp2_eq]
              ring
          have hzlow : (p.1, p.2.1, z) ∈ convexHull ℝ (hSet li ui lj uj) := by
            rw [← hz_comb]
            exact mem_convexHull_three hA hB hC (by linarith) hv0 hu0 (by ring)
          have hz_id :
              (li + ui) * (lj + uj) * z =
                (lj ^ 2 + lj * uj) * p.1 + (li ^ 2 + li * ui) * p.2.1 +
                  li * lj * ui * uj - li ^ 2 * lj ^ 2 := by
            dsimp [z]
            rw [hp1_eq, hp2_eq]
            ring
          rw [mccormickLowerIneq_iff] at hlow
          have hz_le : z ≤ p.2.2 := by
            have hmul : (li + ui) * (lj + uj) * z ≤ (li + ui) * (lj + uj) * p.2.2 := by
              rw [hz_id]
              exact hlow
            exact le_of_mul_le_mul_left hmul hprod_pos
          have hp_mem : (p.1, p.2.1, p.2.2) ∈ convexHull ℝ (hSet li ui lj uj) :=
            mem_convexHull_between_z hzlow hzhigh hz_le hle_high
          simpa using hp_mem
        · let z := (u + v - 1) * (ui * uj) + (1 - u) * (li * uj) + (1 - v) * (ui * lj)
          have hz_comb :
              (u + v - 1) • (ui ^ 2, uj ^ 2, ui * uj) +
                  (1 - u) • (li ^ 2, uj ^ 2, li * uj) +
                  (1 - v) • (ui ^ 2, lj ^ 2, ui * lj) =
                (p.1, p.2.1, z) := by
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · change (u + v - 1) * ui ^ 2 + (1 - u) * li ^ 2 + (1 - v) * ui ^ 2 = p.1
              rw [hp1_eq]
              ring
            · change (u + v - 1) * uj ^ 2 + (1 - u) * uj ^ 2 + (1 - v) * lj ^ 2 = p.2.1
              rw [hp2_eq]
              ring
          have hzlow : (p.1, p.2.1, z) ∈ convexHull ℝ (hSet li ui lj uj) := by
            rw [← hz_comb]
            exact mem_convexHull_three hD hB hC (by linarith) (by linarith) (by linarith)
              (by ring)
          have hz_id :
              (li + ui) * (lj + uj) * z =
                (uj ^ 2 + lj * uj) * p.1 + (ui ^ 2 + li * ui) * p.2.1 +
                  li * lj * ui * uj - ui ^ 2 * uj ^ 2 := by
            dsimp [z]
            rw [hp1_eq, hp2_eq]
            ring
          rw [mccormickUpperIneq_iff] at hup
          have hz_le : z ≤ p.2.2 := by
            have hmul : (li + ui) * (lj + uj) * z ≤ (li + ui) * (lj + uj) * p.2.2 := by
              rw [hz_id]
              exact hup
            exact le_of_mul_le_mul_left hmul hprod_pos
          have hp_mem : (p.1, p.2.1, p.2.2) ∈ convexHull ℝ (hSet li ui lj uj) :=
            mem_convexHull_between_z hzlow hzhigh hz_le hle_high
          simpa using hp_mem

/-! ### Second-order cone reformulation and unit-right specialization -/

/-- Second-order cone reformulation of `rij ^ 2 ≤ rii * rjj` when `0 ≤ rii` and `0 ≤ rjj`:
`rij ^ 2 ≤ rii * rjj ↔ Real.sqrt (2 * rij ^ 2 + rii ^ 2 + rjj ^ 2) ≤ rii + rjj`. -/
theorem sq_le_mul_iff_sqrt_le_add {rii rjj rij : ℝ} (hrii : 0 ≤ rii) (hrjj : 0 ≤ rjj) :
    rij ^ 2 ≤ rii * rjj ↔ Real.sqrt (2 * rij ^ 2 + rii ^ 2 + rjj ^ 2) ≤ rii + rjj := by
  rw [Real.sqrt_le_left (add_nonneg hrii hrjj)]
  constructor <;> intro h <;> linarith [show (rii + rjj) ^ 2 = rii ^ 2 + 2 * (rii * rjj) + rjj ^ 2
    by ring]

/-- Under nonnegative bounds `0 ≤ li ≤ ui`, the quadratic and McCormick inequalities
`rij ^ 2 ≤ rii` and `rii - (li + ui) * rij + li * ui ≤ 0` automatically imply the modulus and
squared-modulus bounds `li ≤ rij ≤ ui` and `li ^ 2 ≤ rii ≤ ui ^ 2`. -/
theorem bounds_of_unit_right {li ui rii rij : ℝ} (hli : 0 ≤ li) (hui : li ≤ ui)
    (hsq : rij ^ 2 ≤ rii) (hlin : rii - (li + ui) * rij + li * ui ≤ 0) :
    li ≤ rij ∧ rij ≤ ui ∧ li ^ 2 ≤ rii ∧ rii ≤ ui ^ 2 := by
  have hprod : (rij - li) * (rij - ui) ≤ 0 := by
    have heq : (rij - li) * (rij - ui) = (rij ^ 2 - rii) + (rii - (li + ui) * rij + li * ui) := by
      ring
    linarith
  have hrij1 : li ≤ rij := by
    by_contra hlt
    push Not at hlt
    have h1 : rij - li < 0 := sub_neg.mpr hlt
    have h2 : rij - ui < 0 := sub_neg.mpr (hlt.trans_le hui)
    have hpos : 0 < (rij - li) * (rij - ui) := mul_pos_of_neg_of_neg h1 h2
    linarith
  have hrij2 : rij ≤ ui := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < rij - li := sub_pos.mpr (hui.trans_lt hlt)
    have h2 : 0 < rij - ui := sub_pos.mpr hlt
    have hpos : 0 < (rij - li) * (rij - ui) := mul_pos h1 h2
    linarith
  have hrii1 : li ^ 2 ≤ rii := ((sq_le_sq₀ hli (hli.trans hrij1)).mpr hrij1).trans hsq
  have hrii2 : rii ≤ ui ^ 2 := by
    have hdiff : ui ^ 2 - ((li + ui) * rij - li * ui) = (li + ui) * (ui - rij) := by ring
    have hnonneg : 0 ≤ (li + ui) * (ui - rij) := mul_nonneg (by linarith) (sub_nonneg.mpr hrij2)
    linarith
  exact ⟨hrij1, hrij2, hrii1, hrii2⟩

/-- Unit-right specialization `lj = uj = 1` of `Papers.arxiv_2305_09934.hHullDesc`:
`(rii, 1, rij) ∈ hHullDesc li ui 1 1 ↔ rij ^ 2 ≤ rii ∧ rii - (li + ui) * rij + li * ui ≤ 0`. -/
theorem mem_hHullDesc_unit_right_iff {li ui rii rij : ℝ} (hli : 0 ≤ li) (hui : li ≤ ui) :
    (rii, (1 : ℝ), rij) ∈ hHullDesc li ui 1 1 ↔
      rij ^ 2 ≤ rii ∧ rii - (li + ui) * rij + li * ui ≤ 0 := by
  rw [mem_hHullDesc_iff, mccormickLowerIneq_iff, mccormickUpperIneq_iff]
  have hlow_eq :
      ((1 : ℝ) ^ 2 + 1 * 1) * rii + (li ^ 2 + li * ui) * 1 +
          li * 1 * ui * 1 - li ^ 2 * 1 ^ 2 =
        2 * (rii + li * ui) := by
    ring
  have hup_eq :
      ((1 : ℝ) ^ 2 + 1 * 1) * rii + (ui ^ 2 + li * ui) * 1 +
          li * 1 * ui * 1 - ui ^ 2 * 1 ^ 2 =
        2 * (rii + li * ui) := by
    ring
  have hrhs_eq : (li + ui) * ((1 : ℝ) + 1) * rij = 2 * ((li + ui) * rij) := by ring
  constructor
  · rintro ⟨_, _, _, _, hsq, hlow, _⟩
    rw [hlow_eq, hrhs_eq] at hlow
    exact ⟨by simpa using hsq, by linarith⟩
  · rintro ⟨hsq, hlin⟩
    obtain ⟨_, _, hrii1, hrii2⟩ := bounds_of_unit_right hli hui hsq hlin
    refine ⟨hrii1, hrii2, by norm_num, by norm_num, by simpa using hsq, ?_, ?_⟩
    · rw [hlow_eq, hrhs_eq]
      linarith
    · rw [hup_eq, hrhs_eq]
      linarith

/-! ### Counterexample to omitting `0 ≤ R_{ij}` in `Papers.arxiv_2305_09934.hSetLiteral` -/

/-- Counterexample showing that omitting the polar nonnegativity constraint `0 ≤ R_{ij}` allows
`((1 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ hSetLiteral 1 2 1 2`, which violates both McCormick inequalities
and separates `convexHull ℝ (hSetLiteral 1 2 1 2)` from `hHullDesc 1 2 1 2`. -/
theorem hSetLiteral_counterexample :
    ((1 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ hSetLiteral 1 2 1 2 ∧
      ¬ mccormickLowerIneq 1 2 1 2 1 1 (-1) ∧
      ¬ mccormickUpperIneq 1 2 1 2 1 1 (-1) ∧
      convexHull ℝ (hSetLiteral 1 2 1 2) ≠ hHullDesc 1 2 1 2 := by
  have hmem : ((1 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ hSetLiteral 1 2 1 2 := by
    rw [mem_hSetLiteral_iff]
    norm_num
  have hnotlow : ¬ mccormickLowerIneq 1 2 1 2 1 1 (-1) := by
    rw [mccormickLowerIneq_iff]
    norm_num
  have hnotup : ¬ mccormickUpperIneq 1 2 1 2 1 1 (-1) := by
    rw [mccormickUpperIneq_iff]
    norm_num
  have hne : convexHull ℝ (hSetLiteral 1 2 1 2) ≠ hHullDesc 1 2 1 2 := by
    intro heq
    have hin : ((1 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ hHullDesc 1 2 1 2 := by
      rw [← heq]
      exact subset_convexHull ℝ (hSetLiteral 1 2 1 2) hmem
    rw [mem_hHullDesc_iff] at hin
    exact hnotlow hin.2.2.2.2.2.1
  exact ⟨hmem, hnotlow, hnotup, hne⟩

/-! ### Non-degenerate strict-relaxation witness -/

/-- Non-degenerate joint-hypothesis and strict-relaxation witness on `[1, 2] × [1, 2]`
(`0 < 1 ∧ 1 < 2`): `((1 : ℝ), (4 : ℝ), (2 : ℝ))` belongs to
`Papers.arxiv_2305_09934.hSet 1 2 1 2`, while `((5 / 2 : ℝ), (5 / 2 : ℝ), (2 : ℝ))` belongs to
`Papers.arxiv_2305_09934.hHullDesc 1 2 1 2` (`= convexHull ℝ (hSet 1 2 1 2)`) but not to
`Papers.arxiv_2305_09934.hSet 1 2 1 2`. -/
theorem hHullDesc_nondegenerate_witness :
    ((1 : ℝ), (4 : ℝ), (2 : ℝ)) ∈ hSet 1 2 1 2 ∧
      ((5 / 2 : ℝ), (5 / 2 : ℝ), (2 : ℝ)) ∈ hHullDesc 1 2 1 2 ∧
      ((5 / 2 : ℝ), (5 / 2 : ℝ), (2 : ℝ)) ∉ hSet 1 2 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_hSet_iff]
    norm_num
  · rw [mem_hHullDesc_iff, mccormickLowerIneq_iff, mccormickUpperIneq_iff]
    norm_num
  · rw [mem_hSet_iff]
    norm_num

end Papers.arxiv_2305_09934
