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

public import Papers.arxiv_2305_09934.LiftedRelaxation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Pairwise Lifted Sets and Convex-Hull Projection Theorems

This module formalizes the pairwise polar-complex lifted set $\mathcal{F}_{ij}$, its projected
matrix-entry set $\mathcal{J}_{ij}$, the vector-parameterized pairwise set $\mathcal{J}_{ij}^x$,
their equivalence under nonnegative modulus bounds and nonempty phase sets, the convex-hull
inclusion theorems for feasible solutions of `(ECSDP1)`, the exact projection description of
$\mathrm{Conv}(\mathcal{J}_{ij})$ via the auxiliary modulus variable $R_{ij}$, and a
non-degenerate joint witness on `[1, 2] × [1, 3]` with `Aij = [-π / 4, π / 4]`.

All proofs in this module use only standard Lean axioms.

## Main declarations

- **Pairwise sets**:
  `Papers.arxiv_2305_09934.fSet`, `Papers.arxiv_2305_09934.fSet_def`,
  `Papers.arxiv_2305_09934.mem_fSet_iff`, `Papers.arxiv_2305_09934.jSet`,
  `Papers.arxiv_2305_09934.jSet_def`, `Papers.arxiv_2305_09934.mem_jSet_iff`,
  `Papers.arxiv_2305_09934.jxSet`, `Papers.arxiv_2305_09934.jxSet_def`,
  `Papers.arxiv_2305_09934.mem_jxSet_iff`, `Papers.arxiv_2305_09934.jSet_eq_jxSet`.
- **Convex-hull inclusion and exact projection theorems**:
  `Papers.arxiv_2305_09934.mem_convexHull_fSet_of_mem_hulls`,
  `Papers.arxiv_2305_09934.mem_convexHull_fSet_of_isECSDP1Feasible`,
  `Papers.arxiv_2305_09934.mem_convexHull_jSet_of_isECSDP1Feasible`,
  `Papers.arxiv_2305_09934.convexHull_jSet_eq`.
- **Non-vacuity witness**:
  `Papers.arxiv_2305_09934.pairwiseConvexHulls_nonempty_witness`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 1 (line 139): vector-parameterized pairwise set $\mathcal{J}_{ij}^x$
  (`Papers.arxiv_2305_09934.jxSet`) and equivalence with $\mathcal{J}_{ij}$ (lines 386–387,
  `Papers.arxiv_2305_09934.jSet_eq_jxSet`).
- Section 2 (lines 282–290) and Theorem 2 (`\label{thm3}`, lines 293–343):
  $\mathcal{F}_{ij}$ (`Papers.arxiv_2305_09934.fSet`),
  `Papers.arxiv_2305_09934.mem_convexHull_fSet_of_mem_hulls`, and
  `Papers.arxiv_2305_09934.mem_convexHull_fSet_of_isECSDP1Feasible`.
- Section 2 (`\label{Jij}`, lines 354–361) and Theorem 3 (`\label{thm4}`, lines 364–387):
  $\mathcal{J}_{ij}$ (`Papers.arxiv_2305_09934.jSet`),
  `Papers.arxiv_2305_09934.mem_convexHull_jSet_of_isECSDP1Feasible`, and
  `Papers.arxiv_2305_09934.convexHull_jSet_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open scoped Pointwise

/-! ### Pairwise sets and vector parameterization -/

section PairwiseSets

/-- Pairwise lifted polar-complex set `{(xii, xjj, rij, xij) | li^2 ≤ xii ≤ ui^2,
lj^2 ≤ xjj ≤ uj^2, xii * xjj = rij^2 = ‖xij‖^2, phaseMem xij Aij}`. -/
def fSet (li ui lj uj : ℝ) (Aij : Set ℝ) : Set (ℝ × ℝ × ℝ × ℂ) :=
  {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
    q.1 * q.2.1 = q.2.2.1 ^ 2 ∧ q.2.2.1 ^ 2 = ‖q.2.2.2‖ ^ 2 ∧ phaseMem q.2.2.2 Aij}

/-- Definitional equality for `Papers.arxiv_2305_09934.fSet`. -/
lemma fSet_def (li ui lj uj : ℝ) (Aij : Set ℝ) :
    fSet li ui lj uj Aij =
      {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
        q.1 * q.2.1 = q.2.2.1 ^ 2 ∧ q.2.2.1 ^ 2 = ‖q.2.2.2‖ ^ 2 ∧ phaseMem q.2.2.2 Aij} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.fSet`. -/
@[simp, grind =]
lemma mem_fSet_iff {li ui lj uj : ℝ} {Aij : Set ℝ} {q : ℝ × ℝ × ℝ × ℂ} :
    q ∈ fSet li ui lj uj Aij ↔
      li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
        q.1 * q.2.1 = q.2.2.1 ^ 2 ∧ q.2.2.1 ^ 2 = ‖q.2.2.2‖ ^ 2 ∧ phaseMem q.2.2.2 Aij :=
  Iff.rfl

/-- Projected pairwise complex matrix-entry set `{(xii, xjj, xij) | li^2 ≤ xii ≤ ui^2,
lj^2 ≤ xjj ≤ uj^2, xii * xjj = ‖xij‖^2, phaseMem xij Aij}`. -/
def jSet (li ui lj uj : ℝ) (Aij : Set ℝ) : Set (ℝ × ℝ × ℂ) :=
  {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
    q.1 * q.2.1 = ‖q.2.2‖ ^ 2 ∧ phaseMem q.2.2 Aij}

/-- Definitional equality for `Papers.arxiv_2305_09934.jSet`. -/
lemma jSet_def (li ui lj uj : ℝ) (Aij : Set ℝ) :
    jSet li ui lj uj Aij =
      {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
        q.1 * q.2.1 = ‖q.2.2‖ ^ 2 ∧ phaseMem q.2.2 Aij} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.jSet`. -/
@[simp, grind =]
lemma mem_jSet_iff {li ui lj uj : ℝ} {Aij : Set ℝ} {q : ℝ × ℝ × ℂ} :
    q ∈ jSet li ui lj uj Aij ↔
      li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
        q.1 * q.2.1 = ‖q.2.2‖ ^ 2 ∧ phaseMem q.2.2 Aij :=
  Iff.rfl

/-- Vector-parameterized pairwise set `{(‖xi‖^2, ‖xj‖^2, xi * star xj)}` over `xi, xj : ℂ`
satisfying `li ≤ ‖xi‖ ≤ ui`, `lj ≤ ‖xj‖ ≤ uj`, and `phaseMem (xi * star xj) Aij`. -/
def jxSet (li ui lj uj : ℝ) (Aij : Set ℝ) : Set (ℝ × ℝ × ℂ) :=
  {q | ∃ xi xj : ℂ, li ≤ ‖xi‖ ∧ ‖xi‖ ≤ ui ∧ lj ≤ ‖xj‖ ∧ ‖xj‖ ≤ uj ∧
    phaseMem (xi * star xj) Aij ∧ q = (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj)}

/-- Definitional equality for `Papers.arxiv_2305_09934.jxSet`. -/
lemma jxSet_def (li ui lj uj : ℝ) (Aij : Set ℝ) :
    jxSet li ui lj uj Aij =
      {q | ∃ xi xj : ℂ, li ≤ ‖xi‖ ∧ ‖xi‖ ≤ ui ∧ lj ≤ ‖xj‖ ∧ ‖xj‖ ≤ uj ∧
        phaseMem (xi * star xj) Aij ∧ q = (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.jxSet`. -/
@[simp, grind =]
lemma mem_jxSet_iff {li ui lj uj : ℝ} {Aij : Set ℝ} {q : ℝ × ℝ × ℂ} :
    q ∈ jxSet li ui lj uj Aij ↔
      ∃ xi xj : ℂ, li ≤ ‖xi‖ ∧ ‖xi‖ ≤ ui ∧ lj ≤ ‖xj‖ ∧ ‖xj‖ ≤ uj ∧
        phaseMem (xi * star xj) Aij ∧ q = (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj) :=
  Iff.rfl

/-- Under nonnegative modulus bounds `0 ≤ li ≤ ui`, `0 ≤ lj ≤ uj`, and nonempty angle set `Aij`,
the matrix-entry pairwise set `jSet` coincides with the vector-parameterized set `jxSet`. -/
theorem jSet_eq_jxSet {li ui lj uj : ℝ} {Aij : Set ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj) (hA : Aij.Nonempty) :
    jSet li ui lj uj Aij = jxSet li ui lj uj Aij := by
  ext ⟨xii, xjj, xij⟩
  rw [mem_jSet_iff, mem_jxSet_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, hprod, hph⟩
    have hxii0 : 0 ≤ xii := (sq_nonneg li).trans h1
    have hxjj0 : 0 ≤ xjj := (sq_nonneg lj).trans h3
    let ri : ℝ := Real.sqrt xii
    let rj : ℝ := Real.sqrt xjj
    have hri0 : 0 ≤ ri := Real.sqrt_nonneg xii
    have hrj0 : 0 ≤ rj := Real.sqrt_nonneg xjj
    obtain ⟨θ, hθ, hxij_eq⟩ := (phaseMem_iff_exists_polar hA).mp hph
    let xi : ℂ := (ri : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let xj : ℂ := (rj : ℂ)
    have hnorm_xi : ‖xi‖ = ri := by
      dsimp [xi]
      rw [norm_mul, Complex.norm_of_nonneg hri0, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_xj : ‖xj‖ = rj := by
      dsimp [xj]
      exact Complex.norm_of_nonneg hrj0
    have hrirj : ri * rj = ‖xij‖ := by
      refine (sq_eq_sq₀ (mul_nonneg hri0 hrj0) (norm_nonneg xij)).mp ?_
      rw [mul_pow, Real.sq_sqrt hxii0, Real.sq_sqrt hxjj0, hprod]
    have hmul_eq : xi * star xj = xij := by
      change (ri : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * star (rj : ℂ) = xij
      rw [Complex.star_def, Complex.conj_ofReal]
      calc
        (ri : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (rj : ℂ)
            = ((ri * rj : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
        _ = xij := by rw [hrirj, ← hxij_eq]
    refine ⟨xi, xj, ?_, ?_, ?_, ?_, hmul_eq.symm ▸ hph, ?_⟩
    · rw [hnorm_xi]
      exact Real.le_sqrt_of_sq_le h1
    · rw [hnorm_xi]
      exact (Real.sqrt_le_left (hli.trans hui)).mpr h2
    · rw [hnorm_xj]
      exact Real.le_sqrt_of_sq_le h3
    · rw [hnorm_xj]
      exact (Real.sqrt_le_left (hlj.trans huj)).mpr h4
    · rw [hnorm_xi, hnorm_xj, hmul_eq]
      exact Prod.ext (Real.sq_sqrt hxii0).symm (Prod.ext (Real.sq_sqrt hxjj0).symm rfl)
  · rintro ⟨xi, xj, hxi1, hxi2, hxj1, hxj2, hph, heq⟩
    injection heq with h1eq hrest
    injection hrest with h2eq h3eq
    subst h1eq h2eq h3eq
    refine ⟨(sq_le_sq₀ hli (norm_nonneg xi)).mpr hxi1,
      (sq_le_sq₀ (norm_nonneg xi) (hli.trans hui)).mpr hxi2,
      (sq_le_sq₀ hlj (norm_nonneg xj)).mpr hxj1,
      (sq_le_sq₀ (norm_nonneg xj) (hlj.trans huj)).mpr hxj2, ?_, hph⟩
    rw [norm_mul, norm_star, mul_pow]

end PairwiseSets

/-! ### Convex-hull inclusion and exact projection theorems -/

section PairwiseHulls

private lemma argMem_smul_pos {A : Set ℝ} {z : ℂ} {c : ℝ} (hc : 0 < c) :
    argMem (c • z) A ↔ argMem z A := by
  rw [argMem_iff, Complex.real_smul, Complex.arg_real_mul z hc, ← argMem_iff]

private lemma phaseMem_smul_nonneg {A : Set ℝ} {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hz : phaseMem z A) : phaseMem (c • z) A := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · by_cases hz0 : z = 0
    · simp [hz0]
    · have hne : c • z ≠ 0 := smul_ne_zero hcpos.ne' hz0
      rw [phaseMem_of_ne_zero hne, argMem_smul_pos hcpos]
      exact (phaseMem_of_ne_zero hz0).mp hz

private lemma mem_gSet_of_norm_eq_of_phaseMem {A : Set ℝ} {r : ℝ} {z : ℂ}
    (hnorm : ‖z‖ = r) (hph : phaseMem z A) : z ∈ gSet A r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hz0 : z = 0 := norm_eq_zero.mp hnorm
    simp [hz0]
  · have hrpos : 0 < r := lt_of_le_of_ne (hnorm ▸ norm_nonneg z) (Ne.symm hr0)
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hrpos)
    exact (mem_gSet_of_pos hrpos).mpr ⟨hnorm, (phaseMem_of_ne_zero hz0).mp hph⟩

private lemma nonneg_third_of_mem_convexHull_hSet {li ui lj uj : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (hSet li ui lj uj)) : 0 ≤ p.2.2 := by
  have hconv : Convex ℝ {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2} := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (fun q hq ↦ (mem_hSet_iff.mp hq).2.2.2.2.1) hconv hp

private lemma mem_convexHull_hSet_inter_zero {li ui lj uj xii xjj : ℝ}
    (hH : (xii, xjj, (0 : ℝ)) ∈ convexHull ℝ (hSet li ui lj uj)) :
    (xii, xjj, (0 : ℝ)) ∈ convexHull ℝ (hSet li ui lj uj ∩ {p | p.2.2 = 0}) := by
  classical
  rw [convexHull_eq] at hH
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩ := hH
  have hcm_eq : t.centerMass w z = ∑ i ∈ t, w i • z i :=
    t.centerMass_eq_of_sum_1 z hw1
  rw [hcm_eq] at hcm
  have hsum3 : ∑ i ∈ t, w i * (z i).2.2 = 0 := by
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hcm
    simpa [Prod.snd_sum] using h3
  have hterm_zero : ∀ i ∈ t, w i * (z i).2.2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      mul_nonneg (hw0 i hi) (mem_hSet_iff.mp (hz i hi)).2.2.2.2.1).mp hsum3
  let t' : Finset ι := t.filter fun i ↦ w i ≠ 0
  have hsum_t' : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ t) ?_
    intro i hi hnot
    rw [Finset.mem_filter, not_and_or, not_not] at hnot
    exact hnot.resolve_left (not_not.mpr hi)
  have hcm_t' : t'.centerMass w z = (xii, xjj, (0 : ℝ)) := by
    rw [t'.centerMass_eq_of_sum_1 z hsum_t', ← hcm]
    refine Finset.sum_subset (Finset.filter_subset _ t) ?_
    intro i hi hnot
    rw [Finset.mem_filter, not_and_or, not_not] at hnot
    rw [hnot.resolve_left (not_not.mpr hi), zero_smul]
  rw [← hcm_t']
  refine t'.centerMass_mem_convexHull (fun i hi ↦ hw0 i (Finset.mem_of_mem_filter i hi))
    (by linarith) fun i hi ↦ ?_
  have hit : i ∈ t := Finset.mem_of_mem_filter i hi
  have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact ⟨hz i hit, (mul_eq_zero.mp (hterm_zero i hit)).resolve_left hwi⟩

/-- If `(xii, xjj, rij)` lies in `convexHull ℝ (hSet li ui lj uj)` and `xij` lies in
`convexHull ℝ (gSet Aij rij)`, then the combined quadruple `(xii, xjj, rij, xij)` lies in
`convexHull ℝ (fSet li ui lj uj Aij)`. -/
theorem mem_convexHull_fSet_of_mem_hulls {li ui lj uj xii xjj rij : ℝ} {Aij : Set ℝ} {xij : ℂ}
    (hH : (xii, xjj, rij) ∈ convexHull ℝ (hSet li ui lj uj))
    (hG : xij ∈ convexHull ℝ (gSet Aij rij)) :
    (xii, xjj, rij, xij) ∈ convexHull ℝ (fSet li ui lj uj Aij) := by
  have hrij0 : 0 ≤ rij := nonneg_third_of_mem_convexHull_hSet hH
  rcases hrij0.eq_or_lt with rfl | hrij_pos
  · rw [gSet_zero, convexHull_singleton, Set.mem_singleton_iff] at hG
    subst hG
    have hH0 := mem_convexHull_hSet_inter_zero hH
    let L₀ : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ × ℂ :=
      { toFun := fun p ↦ (p.1, p.2.1, p.2.2, 0)
        map_add' := fun p q ↦ by ext <;> simp
        map_smul' := fun c p ↦ by ext <;> simp }
    have himg : L₀ (xii, xjj, 0) ∈ L₀ '' convexHull ℝ (hSet li ui lj uj ∩ {p | p.2.2 = 0}) :=
      ⟨(xii, xjj, 0), hH0, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨⟨a, b, r⟩, ⟨hpH, rfl⟩, rfl⟩
    rw [mem_hSet_iff] at hpH
    rw [mem_fSet_iff]
    exact ⟨hpH.1, hpH.2.1, hpH.2.2.1, hpH.2.2.2.1, hpH.2.2.2.2.2.symm,
      by change (0 : ℝ) ^ 2 = ‖(0 : ℂ)‖ ^ 2; simp,
      phaseMem_zero Aij⟩
  · have hconv_slice : Convex ℝ {z : ℂ | (xii, xjj, rij, z) ∈
        convexHull ℝ (fSet li ui lj uj Aij)} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have hcomb := (convex_convexHull ℝ (fSet li ui lj uj Aij)) hz₁ hz₂ ha hb hab
      have hpt : a • (xii, xjj, rij, z₁) + b • (xii, xjj, rij, z₂) =
          (xii, xjj, rij, a • z₁ + b • z₂) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · change a * xii + b * xii = xii
          linear_combination xii * hab
        · change a * xjj + b * xjj = xjj
          linear_combination xjj * hab
        · change a * rij + b * rij = rij
          linear_combination rij * hab
      rwa [hpt] at hcomb
    refine convexHull_min ?_ hconv_slice hG
    intro z hz
    rw [mem_gSet_of_pos hrij_pos] at hz
    rcases hz with ⟨hznorm, hzarg⟩
    let u : ℂ := rij⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      change ‖rij⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrij_pos.le), hznorm,
        inv_mul_cancel₀ hrij_pos.ne']
    have hu_phase : phaseMem u Aij := by
      have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0, norm_zero] at hu_norm
        exact zero_ne_one hu_norm
      rw [phaseMem_of_ne_zero hu_ne]
      exact (argMem_smul_pos (inv_pos.mpr hrij_pos)).mpr hzarg
    let Lu : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ × ℂ :=
      { toFun := fun p ↦ (p.1, p.2.1, p.2.2, p.2.2 • u)
        map_add' := fun p q ↦ by
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          exact add_smul p.2.2 q.2.2 u
        map_smul' := fun c p ↦ by
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          exact mul_smul c p.2.2 u }
    have hLu_pt : Lu (xii, xjj, rij) = (xii, xjj, rij, z) := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      change rij • (rij⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ hrij_pos.ne', one_smul]
    have himg : Lu (xii, xjj, rij) ∈ Lu '' convexHull ℝ (hSet li ui lj uj) :=
      ⟨(xii, xjj, rij), hH, rfl⟩
    rw [hLu_pt, LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨⟨a, b, r⟩, hpH, rfl⟩
    rw [mem_hSet_iff] at hpH
    rw [mem_fSet_iff]
    have hr0 : 0 ≤ r := hpH.2.2.2.2.1
    have hrnorm : ‖r • u‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0, hu_norm, mul_one]
    exact ⟨hpH.1, hpH.2.1, hpH.2.2.1, hpH.2.2.2.1, hpH.2.2.2.2.2.symm,
      by change r ^ 2 = ‖r • u‖ ^ 2; rw [hrnorm],
      phaseMem_smul_nonneg hr0 hu_phase⟩

/-- For every feasible solution `(X, R)` of `(ECSDP1)` and every pair `p ∈ E`, the quadruple
`((X p.1 p.1).re, (X p.2 p.2).re, R p.1 p.2, X p.1 p.2)` belongs to the convex hull of `fSet`. -/
theorem mem_convexHull_fSet_of_isECSDP1Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hXR : IsECSDP1Feasible Q b l u E A X R) {p : Fin n × Fin n} (hp : p ∈ E) :
    ((X p.1 p.1).re, (X p.2 p.2).re, R p.1 p.2, X p.1 p.2) ∈
      convexHull ℝ (fSet (l p.1) (u p.1) (l p.2) (u p.2) (A p.1 p.2)) := by
  rcases isECSDP1Feasible_iff.mp hXR with ⟨_, hdiag, hg, hh, _⟩
  have hH : ((X p.1 p.1).re, (X p.2 p.2).re, R p.1 p.2) ∈
      convexHull ℝ (hSet (l p.1) (u p.1) (l p.2) (u p.2)) := by
    rw [← (hdiag p.1).2.1, ← (hdiag p.2).2.1]
    exact hh p hp
  exact mem_convexHull_fSet_of_mem_hulls hH (hg p hp)

private def projFJ : ℝ × ℝ × ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℂ where
  toFun q := (q.1, q.2.1, q.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projFJ_image_fSet_subset_jSet (li ui lj uj : ℝ) (Aij : Set ℝ) :
    projFJ '' fSet li ui lj uj Aij ⊆ jSet li ui lj uj Aij := by
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_fSet_iff] at hq
  rw [mem_jSet_iff]
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1.trans hq.2.2.2.2.2.1,
    hq.2.2.2.2.2.2⟩

/-- For every feasible solution `(X, R)` of `(ECSDP1)` and every pair `p ∈ E`, the matrix-entry
triple `((X p.1 p.1).re, (X p.2 p.2).re, X p.1 p.2)` belongs to the convex hull of `jSet`. -/
theorem mem_convexHull_jSet_of_isECSDP1Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hXR : IsECSDP1Feasible Q b l u E A X R) {p : Fin n × Fin n} (hp : p ∈ E) :
    ((X p.1 p.1).re, (X p.2 p.2).re, X p.1 p.2) ∈
      convexHull ℝ (jSet (l p.1) (u p.1) (l p.2) (u p.2) (A p.1 p.2)) := by
  have hf := mem_convexHull_fSet_of_isECSDP1Feasible hXR hp
  have himg : projFJ ((X p.1 p.1).re, (X p.2 p.2).re, R p.1 p.2, X p.1 p.2) ∈
      projFJ '' convexHull ℝ (fSet (l p.1) (u p.1) (l p.2) (u p.2) (A p.1 p.2)) :=
    ⟨_, hf, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  exact convexHull_mono (projFJ_image_fSet_subset_jSet _ _ _ _ _) himg

private lemma smul_gSet_pos {A : Set ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    c • gSet A t = gSet A (c * t) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_gSet_of_pos ht] at hz
    rw [mem_gSet_of_pos (mul_pos hc ht)]
    exact ⟨by rw [norm_smul, Real.norm_of_nonneg hc.le, hz.1],
      (argMem_smul_pos hc).mpr hz.2⟩
  · intro hw
    rw [mem_gSet_of_pos (mul_pos hc ht)] at hw
    refine ⟨c⁻¹ • w, ?_, smul_inv_smul₀ hc.ne' w⟩
    rw [mem_gSet_of_pos ht]
    refine ⟨?_, (argMem_smul_pos (inv_pos.mpr hc)).mpr hw.2⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hw.1, inv_mul_cancel_left₀ hc.ne']

private lemma smul_mem_convexHull_gSet {A : Set ℝ} {c t : ℝ} {z : ℂ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hz : z ∈ convexHull ℝ (gSet A t)) :
    c • z ∈ convexHull ℝ (gSet A (c * t)) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [gSet_zero]
  · rcases ht.eq_or_lt with rfl | htpos
    · rw [gSet_zero, convexHull_singleton, Set.mem_singleton_iff] at hz
      subst hz
      simp [gSet_zero]
    · rw [← smul_gSet_pos hcpos htpos, convexHull_smul]
      exact Set.smul_mem_smul_set hz

private lemma add_mem_convexHull_gSet {A : Set ℝ} {s₁ s₂ : ℝ} {w₁ w₂ : ℂ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hw₁ : w₁ ∈ convexHull ℝ (gSet A s₁)) (hw₂ : w₂ ∈ convexHull ℝ (gSet A s₂)) :
    w₁ + w₂ ∈ convexHull ℝ (gSet A (s₁ + s₂)) := by
  rcases hs₁.eq_or_lt with rfl | hs₁pos
  · rw [gSet_zero, convexHull_singleton, Set.mem_singleton_iff] at hw₁
    subst hw₁
    simpa using hw₂
  · rcases hs₂.eq_or_lt with rfl | hs₂pos
    · rw [gSet_zero, convexHull_singleton, Set.mem_singleton_iff] at hw₂
      subst hw₂
      simpa using hw₁
    · let s : ℝ := s₁ + s₂
      have hspos : 0 < s := add_pos hs₁pos hs₂pos
      have h1 : (s / s₁) • w₁ ∈ convexHull ℝ (gSet A s) := by
        have h := smul_mem_convexHull_gSet (div_pos hspos hs₁pos).le hs₁pos.le hw₁
        rwa [div_mul_cancel₀ s hs₁pos.ne'] at h
      have h2 : (s / s₂) • w₂ ∈ convexHull ℝ (gSet A s) := by
        have h := smul_mem_convexHull_gSet (div_pos hspos hs₂pos).le hs₂pos.le hw₂
        rwa [div_mul_cancel₀ s hs₂pos.ne'] at h
      have hcomb := (convex_convexHull ℝ (gSet A s)) h1 h2
        (div_nonneg hs₁pos.le hspos.le) (div_nonneg hs₂pos.le hspos.le)
        (by rw [← add_div, div_self hspos.ne'])
      have hpt : (s₁ / s) • ((s / s₁) • w₁) + (s₂ / s) • ((s / s₂) • w₂) = w₁ + w₂ := by
        rw [smul_smul, smul_smul]
        have hm1 : (s₁ / s) * (s / s₁) = 1 := by field_simp [hspos.ne', hs₁pos.ne']
        have hm2 : (s₂ / s) * (s / s₂) = 1 := by field_simp [hspos.ne', hs₂pos.ne']
        rw [hm1, hm2, one_smul, one_smul]
      rwa [hpt] at hcomb

/-- Exact projection characterization of `convexHull ℝ (jSet li ui lj uj Aij)` via the auxiliary
lifted modulus variable `rij` coupling `convexHull ℝ (hSet li ui lj uj)` and
`convexHull ℝ (gSet Aij rij)`. -/
theorem convexHull_jSet_eq (li ui lj uj : ℝ) (Aij : Set ℝ) :
    convexHull ℝ (jSet li ui lj uj Aij) =
      {q : ℝ × ℝ × ℂ | ∃ rij : ℝ,
        (q.1, q.2.1, rij) ∈ convexHull ℝ (hSet li ui lj uj) ∧
          q.2.2 ∈ convexHull ℝ (gSet Aij rij)} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro ⟨xii, xjj, xij⟩ hq
      rw [mem_jSet_iff] at hq
      refine ⟨‖xij‖, subset_convexHull ℝ _ (mem_hSet_iff.mpr ?_),
        subset_convexHull ℝ _ (mem_gSet_of_norm_eq_of_phaseMem rfl hq.2.2.2.2.2)⟩
      exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, norm_nonneg xij, hq.2.2.2.2.1.symm⟩
    · rintro ⟨a₁, b₁, z₁⟩ ⟨r₁, hr₁H, hz₁G⟩ ⟨a₂, b₂, z₂⟩ ⟨r₂, hr₂H, hz₂G⟩ α β hα hβ hαβ
      have hr₁0 : 0 ≤ r₁ := nonneg_third_of_mem_convexHull_hSet hr₁H
      have hr₂0 : 0 ≤ r₂ := nonneg_third_of_mem_convexHull_hSet hr₂H
      refine ⟨α * r₁ + β * r₂, ?_, ?_⟩
      · exact (convex_convexHull ℝ (hSet li ui lj uj)) hr₁H hr₂H hα hβ hαβ
      · exact add_mem_convexHull_gSet (mul_nonneg hα hr₁0) (mul_nonneg hβ hr₂0)
          (smul_mem_convexHull_gSet hα hr₁0 hz₁G) (smul_mem_convexHull_gSet hβ hr₂0 hz₂G)
  · rintro ⟨xii, xjj, xij⟩ ⟨rij, hH, hG⟩
    have hf := mem_convexHull_fSet_of_mem_hulls hH hG
    have himg : projFJ (xii, xjj, rij, xij) ∈
        projFJ '' convexHull ℝ (fSet li ui lj uj Aij) :=
      ⟨_, hf, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    exact convexHull_mono (projFJ_image_fSet_subset_jSet _ _ _ _ _) himg

end PairwiseHulls

/-! ### Non-degenerate joint witness -/

section Witness

/-- Non-degenerate joint witness on `[1, 2] × [1, 3]` with phase interval `[-π / 4, π / 4]`:
there exist strictly interior non-real `xi, xj : ℂ` with non-real Hermitian product `xi * star xj`
realizing `fSet`, `jSet`, and `jxSet`, together with a strict convex-hull point `pF` in
`convexHull ℝ (fSet ...)` outside `fSet ...` whose projection lies in `convexHull ℝ (jSet ...)`
outside `jSet ...`. -/
theorem pairwiseConvexHulls_nonempty_witness :
    let Aij : Set ℝ := Set.Icc (-Real.pi / 4) (Real.pi / 4)
    ∃ (xi xj : ℂ) (pF : ℝ × ℝ × ℝ × ℂ),
      xi.im ≠ 0 ∧ xj.im ≠ 0 ∧ (xi * star xj).im ≠ 0 ∧
      1 < ‖xi‖ ∧ ‖xi‖ < 2 ∧ 1 < ‖xj‖ ∧ ‖xj‖ < 3 ∧
      (‖xi‖ ^ 2, ‖xj‖ ^ 2, ‖xi * star xj‖, xi * star xj) ∈ fSet 1 2 1 3 Aij ∧
      (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj) ∈ jSet 1 2 1 3 Aij ∧
      (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj) ∈ jxSet 1 2 1 3 Aij ∧
      pF ∈ convexHull ℝ (fSet 1 2 1 3 Aij) ∧
      pF ∉ fSet 1 2 1 3 Aij ∧
      (pF.1, pF.2.1, pF.2.2.2) ∈ convexHull ℝ (jSet 1 2 1 3 Aij) ∧
      (pF.1, pF.2.1, pF.2.2.2) ∉ jSet 1 2 1 3 Aij := by
  intro Aij
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA : Aij.Nonempty := ⟨0, by constructor <;> linarith⟩
  let xi : ℂ := ((3 / 2 : ℝ) : ℂ) * Complex.I
  let xj : ℂ := (2 : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  have hxi_im : xi.im ≠ 0 := by simp [xi]
  have hxj_im : xj.im ≠ 0 := by
    have him : xj.im = 2 * Real.sin (Real.pi / 3) := by
      dsimp [xj]
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]; simp
    rw [him, Real.sin_pi_div_three]; positivity
  have hnorm_xi : ‖xi‖ = 3 / 2 := by
    dsimp [xi]
    rw [norm_mul, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), Complex.norm_I, mul_one]
  have hnorm_xj : ‖xj‖ = 2 := by
    dsimp [xj]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hprod_eq : xi * star xj = (3 : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    have hstar_xj : star xj = (2 : ℂ) * Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def]; dsimp [xj]
      rw [map_mul, ← Complex.exp_conj]; simp [Complex.conj_ofReal, map_ofNat]
    have hxi_polar :
        xi = ((3 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp [xi]; push_cast; rw [Complex.exp_pi_div_two_mul_I]
    rw [hxi_polar, hstar_xj]
    calc
      ((3 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          ((2 : ℂ) * Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I))
          = (3 : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = (3 : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hprod_im : (xi * star xj).im ≠ 0 := by
    rw [hprod_eq, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
      Real.sin_pi_div_six]; norm_num
  have hprod_norm : ‖xi * star xj‖ = 3 := by
    rw [hprod_eq, norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hprod_phase : phaseMem (xi * star xj) Aij := by
    rw [phaseMem_iff_exists_polar hA]
    refine ⟨Real.pi / 6, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hprod_norm, hprod_eq]; norm_num
  have hf_mem : (‖xi‖ ^ 2, ‖xj‖ ^ 2, ‖xi * star xj‖, xi * star xj) ∈ fSet 1 2 1 3 Aij := by
    rw [mem_fSet_iff, hnorm_xi, hnorm_xj, hprod_norm]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, hprod_phase⟩
  have hj_mem : (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj) ∈ jSet 1 2 1 3 Aij := by
    rw [mem_jSet_iff, hnorm_xi, hnorm_xj, hprod_norm]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hprod_phase⟩
  have hjx_mem : (‖xi‖ ^ 2, ‖xj‖ ^ 2, xi * star xj) ∈ jxSet 1 2 1 3 Aij := by
    rw [mem_jxSet_iff]
    refine ⟨xi, xj, ?_, ?_, ?_, ?_, hprod_phase, rfl⟩ <;> linarith [hnorm_xi, hnorm_xj]
  let z₁ : ℂ := Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)
  let z₂ : ℂ := (6 : ℂ) * Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)
  have hz₁_norm : ‖z₁‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 6)
  have hz₂_norm : ‖z₂‖ = 6 := by
    dsimp [z₂]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hq₁ : ((1 : ℝ), (1 : ℝ), (1 : ℝ), z₁) ∈ fSet 1 2 1 3 Aij := by
    rw [mem_fSet_iff, hz₁_norm]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [phaseMem_iff_exists_polar hA]
    exact ⟨Real.pi / 6, ⟨by linarith, by linarith⟩, by rw [hz₁_norm]; simp [z₁]⟩
  have hq₂ : ((4 : ℝ), (9 : ℝ), (6 : ℝ), z₂) ∈ fSet 1 2 1 3 Aij := by
    rw [mem_fSet_iff, hz₂_norm]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [phaseMem_iff_exists_polar hA]
    exact ⟨-(Real.pi / 6), ⟨by linarith, by linarith⟩, by rw [hz₂_norm]; norm_num [z₂]⟩
  let pF : ℝ × ℝ × ℝ × ℂ :=
    (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ), (1 : ℝ), z₁) +
      (1 / 2 : ℝ) • ((4 : ℝ), (9 : ℝ), (6 : ℝ), z₂)
  have hpF_hull : pF ∈ convexHull ℝ (fSet 1 2 1 3 Aij) :=
    (convex_convexHull ℝ (fSet 1 2 1 3 Aij)) (subset_convexHull ℝ _ hq₁)
      (subset_convexHull ℝ _ hq₂) (by norm_num) (by norm_num) (by norm_num)
  have hpF1 : pF.1 = 5 / 2 := by change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 4 = 5 / 2; norm_num
  have hpF2 : pF.2.1 = 5 := by change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9 = 5; norm_num
  have hpF3 : pF.2.2.1 = 7 / 2 := by change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 6 = 7 / 2; norm_num
  have hpF_not : pF ∉ fSet 1 2 1 3 Aij := by
    intro hmem; rw [mem_fSet_iff, hpF1, hpF2, hpF3] at hmem; norm_num at hmem
  have hpJ_hull : (pF.1, pF.2.1, pF.2.2.2) ∈ convexHull ℝ (jSet 1 2 1 3 Aij) := by
    have himg : projFJ pF ∈ projFJ '' convexHull ℝ (fSet 1 2 1 3 Aij) := ⟨pF, hpF_hull, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    exact convexHull_mono (projFJ_image_fSet_subset_jSet 1 2 1 3 Aij) himg
  have hpJ_not : (pF.1, pF.2.1, pF.2.2.2) ∉ jSet 1 2 1 3 Aij := by
    intro hmem; rw [mem_jSet_iff, hpF1, hpF2] at hmem
    have hnorm_le : ‖pF.2.2.2‖ ≤ 7 / 2 := by
      calc ‖pF.2.2.2‖ = ‖(1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂‖ := rfl
        _ ≤ ‖(1 / 2 : ℝ) • z₁‖ + ‖(1 / 2 : ℝ) • z₂‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖z₁‖ + (1 / 2 : ℝ) * ‖z₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ = 7 / 2 := by rw [hz₁_norm, hz₂_norm]; norm_num
    have hsq_le : ‖pF.2.2.2‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm_le
    linarith [hmem.2.2.2.2.1]
  exact ⟨xi, xj, pF, hxi_im, hxj_im, hprod_im, by linarith, by linarith, by linarith, by linarith,
    hf_mem, hj_mem, hjx_mem, hpF_hull, hpF_not, hpJ_hull, hpJ_not⟩

end Witness

end Papers.arxiv_2305_09934
