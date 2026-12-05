module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12215.SkolemConstruction
public import Papers.arxiv_2302_12215.StageInvariants

import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Transfinite Coloring Construction, Claim 1, and Main Theorem under CH

Transfinite $\omega_1$-recursion constructing the global planar coloring $f : \mathbb{R}^2 \to
\mathbb{N}$ and curve available-color map $\phi : \mathcal{E} \to [\mathbb{N}]^\omega$ along a
`PlanarSkolemDecomposition`, verification of global conditions (8)--(11), Claim 1 (no right
triangle is monocolored under (8) and (9)), the main theorem under the Continuum Hypothesis
(`Cardinal.ContinuumHypothesis`), and concrete geometric witnesses for Balázs Bursics and Péter
Komjáth, `arXiv:2302.12215v1` (`main.tex`).

## Main declarations

* `Papers.arxiv_2302_12215.coloring`, `Papers.arxiv_2302_12215.curveColors`: global planar
  coloring $f : \mathbb{R}^2 \to \mathbb{N}$ and curve available-color assignment $\phi$ built by
  transfinite recursion along a `PlanarSkolemDecomposition`.
* `Papers.arxiv_2302_12215.coloring_injOn_succ_diff`,
  `Papers.arxiv_2302_12215.coloring_mem_curveColors_of_mem_succ_diff`,
  `Papers.arxiv_2302_12215.coloring_ne_of_perpLineThrough_inter`,
  `Papers.arxiv_2302_12215.curveColors_infinite_of_mem_succ_diff`: unconditional stage properties
  (6), (7), (12), and Claim 3 for `(coloring D, curveColors D)` at every $\alpha < \omega_1$.
* `Papers.arxiv_2302_12215.coloring_stageCond8`, `Papers.arxiv_2302_12215.coloring_stageCond9`,
  `Papers.arxiv_2302_12215.coloring_stageCond10`,
  `Papers.arxiv_2302_12215.coloring_stageCond11`: unconditional stage invariants (8)--(11)
  (Claims 4--7 across all $\alpha < \omega_1$) for `(coloring D, curveColors D)`.
* `Papers.arxiv_2302_12215.curveColors_infinite`: infiniteness of `curveColors D e` for every
  planar curve `e ∈ planarCurves`.
* `Papers.arxiv_2302_12215.coloring_cond8`, `Papers.arxiv_2302_12215.coloring_cond9`,
  `Papers.arxiv_2302_12215.coloring_cond10`, `Papers.arxiv_2302_12215.coloring_cond11`: global
  invariants (8)--(11) for `(coloring D, curveColors D)`.
* `Papers.arxiv_2302_12215.coloring_no_monochromatic_rightTriangle`: Claim 1, proving that no
  right triangle is monocolored by `coloring D`.
* `Papers.arxiv_2302_12215.exists_coloring_no_monochromatic_rightTriangle`,
  `Papers.arxiv_2302_12215.exists_coloring_no_monochromatic_rightAngle`: main theorem under
  `Cardinal.ContinuumHypothesis`, constructing a countable coloring of `EuclideanSpace ℝ (Fin 2)`
  with no monochromatic right triangle / right angle.
* `Papers.arxiv_2302_12215.isRightTriangle_witness`,
  `Papers.arxiv_2302_12215.not_isRightTriangle_collinear_witness`,
  `Papers.arxiv_2302_12215.exists_stage_rightTriangle_of_decomposition`: concrete geometric and
  decomposition non-vacuity witnesses.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Transfinite construction of $f : \mathbb{R}^2 \to \omega$ and $\phi : \mathcal{E} \to
    [\omega]^\omega$ satisfying (6)--(12) and Claims 3--7 (`main.tex:236-248, 272-496`):
    `coloring`, `curveColors`, `coloring_injOn_succ_diff`,
    `coloring_mem_curveColors_of_mem_succ_diff`, `coloring_ne_of_perpLineThrough_inter`,
    `curveColors_infinite_of_mem_succ_diff`, `coloring_stageCond8`, `coloring_stageCond9`,
    `coloring_stageCond10`, `coloring_stageCond11`, `curveColors_infinite`, `coloring_cond8`,
    `coloring_cond9`, `coloring_cond10`, `coloring_cond11`.
  - Claim 1 (`main.tex:250-260`): `coloring_no_monochromatic_rightTriangle`.
  - Theorem (`main.tex:216-218`): `exists_coloring_no_monochromatic_rightTriangle`,
    `exists_coloring_no_monochromatic_rightAngle`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Set
open scoped Real Cardinal Ordinal

/-! ### Transfinite recursion along `PlanarSkolemDecomposition` -/

section TransfiniteColoring

private noncomputable def stageColorPair (D : PlanarSkolemDecomposition) (α : Ordinal.{0}) :
    (EuclideanSpace ℝ (Fin 2) → ℕ) × (Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :=
  Ordinal.limitRecOn α
    (fun _ ↦ 0, fun _ ↦ Set.univ)
    (fun β prev ↦
      let fNext := stepPointColor D β prev.1 prev.2
      let φNext := fun e ↦
        @ite _ (e ∈ D.curves (β + 1) \ D.curves β) (Classical.propDecidable _)
          (stepCurveAvail D β fNext e) (prev.2 e)
      (fNext, φNext))
    (fun o _ ih ↦
      (fun x ↦
        @dite _ (D.birthPoint x + 1 < o) (Classical.propDecidable _)
          (fun h ↦ (ih (D.birthPoint x + 1) h).1 x)
          (fun _ ↦ 0),
       fun e ↦
        @dite _ (e ∈ planarCurves ∧ D.birthCurve e + 1 < o) (Classical.propDecidable _)
          (fun h ↦ (ih (D.birthCurve e + 1) h.2).2 e)
          (fun _ ↦ Set.univ)))

private lemma stageColorPair_zero (D : PlanarSkolemDecomposition) :
    stageColorPair D 0 = (fun _ ↦ 0, fun _ ↦ Set.univ) :=
  Ordinal.limitRecOn_zero ..

private lemma stageColorPair_add_one (D : PlanarSkolemDecomposition) (β : Ordinal.{0}) :
    stageColorPair D (β + 1) =
      let prev := stageColorPair D β
      let fNext := stepPointColor D β prev.1 prev.2
      let φNext := fun e ↦
        @ite _ (e ∈ D.curves (β + 1) \ D.curves β) (Classical.propDecidable _)
          (stepCurveAvail D β fNext e) (prev.2 e)
      (fNext, φNext) :=
  Ordinal.limitRecOn_add_one ..

private lemma stageColorPair_limit (D : PlanarSkolemDecomposition) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) :
    stageColorPair D o =
      (fun x ↦
        @dite _ (D.birthPoint x + 1 < o) (Classical.propDecidable _)
          (fun _ ↦ (stageColorPair D (D.birthPoint x + 1)).1 x)
          (fun _ ↦ 0),
       fun e ↦
        @dite _ (e ∈ planarCurves ∧ D.birthCurve e + 1 < o) (Classical.propDecidable _)
          (fun _ ↦ (stageColorPair D (D.birthCurve e + 1)).2 e)
          (fun _ ↦ Set.univ)) :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

private lemma stageColorPair_fst_eq_birth (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points α) :
    (stageColorPair D α).1 x = (stageColorPair D (D.birthPoint x + 1)).1 x := by
  revert hx
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro hx
    rw [D.points_zero] at hx
    exact hx.elim
  · intro β ih hx1
    rw [stageColorPair_add_one]
    by_cases hx0 : x ∈ D.points β
    · have hx_not : x ∉ D.points (β + 1) \ D.points β := fun h ↦ h.2 hx0
      dsimp only
      rw [stepPointColor_of_notMem D β _ _ hx_not]
      exact ih hx0
    · have hbirth : D.birthPoint x = β := D.birthPoint_eq_of_mem_succ_diff ⟨hx1, hx0⟩
      rw [hbirth, stageColorPair_add_one]
  · intro o ho _ hxo
    have hlt : D.birthPoint x < o := D.birthPoint_lt_of_mem_points hxo
    have hsucc_lt : D.birthPoint x + 1 < o := by
      rw [← Order.succ_eq_add_one]
      exact ho.succ_lt hlt
    rw [stageColorPair_limit D ho]
    dsimp only
    rw [dite_eq_left hsucc_lt]

private lemma stageColorPair_snd_eq_birth (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves α) :
    (stageColorPair D α).2 e = (stageColorPair D (D.birthCurve e + 1)).2 e := by
  revert hα he
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _ he
    rw [D.curves_zero] at he
    exact he.elim
  · intro β ih hβ1 he1
    have hβ : β < ω₁ := lt_trans (lt_add_one β) hβ1
    rw [stageColorPair_add_one]
    by_cases he0 : e ∈ D.curves β
    · have he_not : e ∉ D.curves (β + 1) \ D.curves β := fun h ↦ h.2 he0
      dsimp only
      split_ifs
      exact ih hβ he0
    · have hbirth : D.birthCurve e = β := D.birthCurve_eq_of_mem_succ_diff hβ ⟨he1, he0⟩
      rw [hbirth, stageColorPair_add_one]
  · intro o ho _ ho_lt heo
    have he_pl : e ∈ planarCurves := D.curves_subset ho_lt heo
    have hlt : D.birthCurve e < o := D.birthCurve_lt_of_mem_curves ho_lt heo
    have hsucc_lt : D.birthCurve e + 1 < o := by
      rw [← Order.succ_eq_add_one]
      exact ho.succ_lt hlt
    rw [stageColorPair_limit D ho]
    dsimp only
    rw [dite_eq_left ⟨he_pl, hsucc_lt⟩]

/-- Global planar coloring $f : \mathbb{R}^2 \to \mathbb{N}$ extracted at each point's birth stage
from the transfinite recursion along `D`. -/
noncomputable def coloring (D : PlanarSkolemDecomposition)
    (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (stageColorPair D (D.birthPoint x + 1)).1 x

/-- Global curve available-color map $\phi$ on `planarCurves` (defaulting to `Set.univ` off
`planarCurves`) extracted at each curve's birth stage along `D`. -/
noncomputable def curveColors (D : PlanarSkolemDecomposition)
    (e : Set (EuclideanSpace ℝ (Fin 2))) : Set ℕ :=
  @ite _ (e ∈ planarCurves) (Classical.propDecidable _)
    ((stageColorPair D (D.birthCurve e + 1)).2 e) Set.univ

private lemma coloring_eq_stageColorPair (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points α) :
    coloring D x = (stageColorPair D α).1 x :=
  (stageColorPair_fst_eq_birth D α hx).symm

private lemma curveColors_eq_stageColorPair (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves α) :
    curveColors D e = (stageColorPair D α).2 e := by
  have he_pl : e ∈ planarCurves := D.curves_subset hα he
  dsimp [curveColors]
  split_ifs
  exact (stageColorPair_snd_eq_birth D hα he).symm

private lemma stepCurveAvail_congr (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    {f g : EuclideanSpace ℝ (Fin 2) → ℕ}
    (hfg : ∀ x ∈ D.points (α + 1), f x = g x)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    stepCurveAvail D α f e = stepCurveAvail D α g e := by
  classical
  have hfg0 : ∀ x ∈ D.points α, f x = g x := fun x hx ↦ hfg x (D.points_mono le_self_add hx)
  have himg_old : f '' (e ∩ D.points α) = g '' (e ∩ D.points α) := by
    ext c
    constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (hfg0 x hx.2).symm⟩
    · exact ⟨x, hx, hfg0 x hx.2⟩
  have himg_new :
      f '' (e ∩ (D.points (α + 1) \ D.points α)) =
        g '' (e ∩ (D.points (α + 1) \ D.points α)) := by
    ext c
    constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (hfg x hx.2.1).symm⟩
    · exact ⟨x, hx, hfg x hx.2.1⟩
  have himg_all : f '' (e ∩ D.points (α + 1)) = g '' (e ∩ D.points (α + 1)) := by
    ext c
    constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (hfg x hx.2).symm⟩
    · exact ⟨x, hx, hfg x hx.2⟩
  rcases mem_planarCurves_iff.mp he with hL | hC
  · rw [stepCurveAvail_line_eq D α f hL, stepCurveAvail_line_eq D α g hL]
    have hcond :
        (∃ y ∈ e ∩ D.points α, f y ∈ f '' (e ∩ (D.points (α + 1) \ D.points α))) ↔
          (∃ y ∈ e ∩ D.points α, g y ∈ g '' (e ∩ (D.points (α + 1) \ D.points α))) := by
      constructor <;> rintro ⟨y, hy, hyimg⟩
      · refine ⟨y, hy, ?_⟩
        rw [← himg_new, ← hfg0 y hy.2]
        exact hyimg
      · refine ⟨y, hy, ?_⟩
        rw [himg_new, hfg0 y hy.2]
        exact hyimg
    split_ifs with h1 h2 h2
    · rw [himg_new, himg_old]
    · exact False.elim (h2 (hcond.mp h1))
    · exact False.elim (h1 (hcond.mpr h2))
    · exact congrArg compl himg_all
  · rw [stepCurveAvail_circle_eq D α f hC, stepCurveAvail_circle_eq D α g hC]
    have hcond :
        (∃ x ∈ e ∩ D.points α, ∃ y ∈ e ∩ D.points α, x ≠ y ∧ f x = f y) ↔
          (∃ x ∈ e ∩ D.points α, ∃ y ∈ e ∩ D.points α, x ≠ y ∧ g x = g y) := by
      constructor <;> rintro ⟨x, hx, y, hy, hxy, heq⟩
      · exact ⟨x, hx, y, hy, hxy, (hfg0 x hx.2).symm.trans (heq.trans (hfg0 y hy.2))⟩
      · exact ⟨x, hx, y, hy, hxy, (hfg0 x hx.2).trans (heq.trans (hfg0 y hy.2).symm)⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hcond.mp h1))
    · exact False.elim (h1 (hcond.mpr h2))
    · exact congrArg compl himg_old

private lemma stage_invariants (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁) :
    (∀ e ∈ D.curves α, (curveColors D e).Infinite) ∧
      StageCond8 D α (coloring D) (curveColors D) ∧
      StageCond9 D α (coloring D) (curveColors D) ∧
      StageCond10 D α (coloring D) (curveColors D) ∧
      StageCond11 D α (coloring D) (curveColors D) := by
  revert hα
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _
    refine ⟨fun e he ↦ ?_,
      stageCond8_zero D _ _, stageCond9_zero D _ _,
      stageCond10_zero D _ _, stageCond11_zero D _ _⟩
    rw [D.curves_zero] at he
    exact he.elim
  · intro β ih hβ1
    have hβ : β < ω₁ := lt_trans (lt_add_one β) hβ1
    obtain ⟨hφ_prev, h8_prev, h9_prev, h10_prev, h11_prev⟩ := ih hβ
    let fPrev := (stageColorPair D β).1
    let φPrev := (stageColorPair D β).2
    let fNext := (stageColorPair D (β + 1)).1
    have hfNext_eq : fNext = stepPointColor D β fPrev φPrev := by
      dsimp [fNext]
      rw [stageColorPair_add_one]
    have hφ_stage : ∀ e ∈ D.curves β, (φPrev e).Infinite := fun e he ↦ by
      dsimp only [φPrev]
      rw [← curveColors_eq_stageColorPair D hβ he]
      exact hφ_prev e he
    have h6 : (D.points (β + 1) \ D.points β).InjOn (coloring D) := by
      intro x hx y hy hxy
      rw [coloring_eq_stageColorPair D (β + 1) hx.1,
        coloring_eq_stageColorPair D (β + 1) hy.1] at hxy
      change fNext x = fNext y at hxy
      rw [hfNext_eq] at hxy
      exact stepPointColor_injOn D hβ fPrev φPrev hφ_stage hx hy hxy
    have h7 : ∀ ⦃x⦄, x ∈ D.points (β + 1) \ D.points β →
        ∀ ⦃e⦄, e ∈ D.curves β → x ∈ e → coloring D x ∈ curveColors D e := by
      intro x hx e he hxe
      rw [coloring_eq_stageColorPair D (β + 1) hx.1,
        curveColors_eq_stageColorPair D hβ he]
      change fNext x ∈ φPrev e
      rw [hfNext_eq]
      exact stepPointColor_mem_prev D hβ fPrev φPrev hφ_stage hx he hxe
    have h12 : ∀ ⦃x⦄, x ∈ D.points (β + 1) \ D.points β →
        ∀ ⦃L⦄, IsPlanarLine L → L ∈ D.curves β → x ∈ L →
        ∀ ⦃y⦄, y ∈ perpLineThrough L x ∩ D.points β → coloring D x ≠ coloring D y := by
      intro x hx L hL hL_mem hxL y hy
      rw [coloring_eq_stageColorPair D (β + 1) hx.1,
        coloring_eq_stageColorPair D β hy.2]
      change fNext x ≠ fPrev y
      rw [hfNext_eq]
      exact stepPointColor_ne_perp_inter D hβ fPrev φPrev hφ_stage hx hL hL_mem hxL hy
    have hφ_step : ∀ ⦃e⦄, e ∈ D.curves (β + 1) \ D.curves β →
        curveColors D e = stepCurveAvail D β (coloring D) e := by
      intro e he
      rw [curveColors_eq_stageColorPair D hβ1 he.1, stageColorPair_add_one]
      dsimp only
      split_ifs
      rw [← hfNext_eq]
      exact stepCurveAvail_congr D β
        (fun x hx ↦ (coloring_eq_stageColorPair D (β + 1) hx).symm)
        (D.curves_subset hβ1 he.1)
    have hφ_next : ∀ e ∈ D.curves (β + 1), (curveColors D e).Infinite := by
      intro e he
      by_cases he0 : e ∈ D.curves β
      · exact hφ_prev e he0
      · have he_diff : e ∈ D.curves (β + 1) \ D.curves β := ⟨he, he0⟩
        rw [hφ_step he_diff]
        have hcoinf_stage : (fNext '' (D.points (β + 1) \ D.points β))ᶜ.Infinite := by
          rw [hfNext_eq]
          exact stepPointColor_image_compl_infinite D hβ fPrev φPrev hφ_stage
        have himg_eq :
            coloring D '' (D.points (β + 1) \ D.points β) =
              fNext '' (D.points (β + 1) \ D.points β) := by
          ext c
          constructor <;> rintro ⟨x, hx, rfl⟩
          · exact ⟨x, hx, (coloring_eq_stageColorPair D (β + 1) hx.1).symm⟩
          · exact ⟨x, hx, coloring_eq_stageColorPair D (β + 1) hx.1⟩
        have hcoinf : (coloring D '' (D.points (β + 1) \ D.points β))ᶜ.Infinite := by
          rw [himg_eq]
          exact hcoinf_stage
        exact stepCurveAvail_infinite D hβ (coloring D) hcoinf he_diff
    have h8_next : StageCond8 D (β + 1) (coloring D) (curveColors D) :=
      stageCond8_succ D hβ h6 h7 (fun _ he _ ↦ hφ_step he) h8_prev h10_prev h11_prev
    have h9_next : StageCond9 D (β + 1) (coloring D) (curveColors D) :=
      stageCond9_succ D h6 h7 (fun _ he _ ↦ hφ_step he) h9_prev
    have h10_next : StageCond10 D (β + 1) (coloring D) (curveColors D) :=
      stageCond10_succ D hβ h6 h7 (fun _ he _ ↦ hφ_step he) h10_prev
    have h11_next : StageCond11 D (β + 1) (coloring D) (curveColors D) :=
      stageCond11_succ D hβ h6 h12 (fun _ he _ ↦ hφ_step he) h11_prev h8_next h9_next
    exact ⟨hφ_next, h8_next, h9_next, h10_next, h11_next⟩
  · intro o ho ih ho_lt
    have hφ_o : ∀ e ∈ D.curves o, (curveColors D e).Infinite := by
      intro e he
      rw [D.curves_limit ho_lt ho] at he
      obtain ⟨⟨γ, hγ⟩, heγ⟩ := Set.mem_iUnion.mp he
      exact (ih γ hγ (hγ.trans ho_lt)).1 e heγ
    exact ⟨hφ_o,
      stageCond8_limit D ho_lt ho (fun γ hγ ↦ (ih γ hγ (hγ.trans ho_lt)).2.1),
      stageCond9_limit D ho_lt ho (fun γ hγ ↦ (ih γ hγ (hγ.trans ho_lt)).2.2.1),
      stageCond10_limit D ho_lt ho (fun γ hγ ↦ (ih γ hγ (hγ.trans ho_lt)).2.2.2.1),
      stageCond11_limit D ho_lt ho (fun γ hγ ↦ (ih γ hγ (hγ.trans ho_lt)).2.2.2.2)⟩

/-! ### Unconditional stage invariants (6)--(12) and global invariants (8)--(11) -/

/-- Stage-by-stage satisfaction of `StageCond8` by `(coloring D, curveColors D)` for every
countable ordinal $\alpha < \omega_1$. -/
theorem coloring_stageCond8 (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁) :
    StageCond8 D α (coloring D) (curveColors D) :=
  (stage_invariants D hα).2.1

/-- Stage-by-stage satisfaction of `StageCond9` by `(coloring D, curveColors D)` for every
countable ordinal $\alpha < \omega_1$. -/
theorem coloring_stageCond9 (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁) :
    StageCond9 D α (coloring D) (curveColors D) :=
  (stage_invariants D hα).2.2.1

/-- Stage-by-stage satisfaction of `StageCond10` by `(coloring D, curveColors D)` for every
countable ordinal $\alpha < \omega_1$. -/
theorem coloring_stageCond10 (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁) :
    StageCond10 D α (coloring D) (curveColors D) :=
  (stage_invariants D hα).2.2.2.1

/-- Stage-by-stage satisfaction of `StageCond11` by `(coloring D, curveColors D)` for every
countable ordinal $\alpha < \omega_1$. -/
theorem coloring_stageCond11 (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁) :
    StageCond11 D α (coloring D) (curveColors D) :=
  (stage_invariants D hα).2.2.2.2

/-- Condition (6) on `coloring D`: for every $\alpha < \omega_1$, `coloring D` is injective on
$H_{\alpha+1} \setminus H_\alpha$. -/
theorem coloring_injOn_succ_diff (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) :
    (D.points (α + 1) \ D.points α).InjOn (coloring D) := by
  have hφ_stage : ∀ e ∈ D.curves α, ((stageColorPair D α).2 e).Infinite := fun e he ↦ by
    rw [← curveColors_eq_stageColorPair D hα he]
    exact (stage_invariants D hα).1 e he
  intro x hx y hy hxy
  rw [coloring_eq_stageColorPair D (α + 1) hx.1,
    coloring_eq_stageColorPair D (α + 1) hy.1, stageColorPair_add_one] at hxy
  exact stepPointColor_injOn D hα (stageColorPair D α).1 (stageColorPair D α).2 hφ_stage hx hy hxy

/-- Condition (7) on `(coloring D, curveColors D)`: if $x \in H_{\alpha+1} \setminus H_\alpha$
($\alpha < \omega_1$) lies on $e \in \mathcal{E}_\alpha$, then
`coloring D x ∈ curveColors D e`. -/
theorem coloring_mem_curveColors_of_mem_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves α) (hxe : x ∈ e) :
    coloring D x ∈ curveColors D e := by
  have hφ_stage : ∀ e' ∈ D.curves α, ((stageColorPair D α).2 e').Infinite := fun e' he' ↦ by
    rw [← curveColors_eq_stageColorPair D hα he']
    exact (stage_invariants D hα).1 e' he'
  rw [coloring_eq_stageColorPair D (α + 1) hx.1, curveColors_eq_stageColorPair D hα he,
    stageColorPair_add_one]
  exact stepPointColor_mem_prev D hα (stageColorPair D α).1 (stageColorPair D α).2 hφ_stage
    hx he hxe

/-- Condition (12) on `coloring D`: if $x \in H_{\alpha+1} \setminus H_\alpha$ ($\alpha < \omega_1$)
lies on a planar line $L \in \mathcal{E}_\alpha$ and
$y \in (\mathrm{perpLineThrough}\; L\; x) \cap H_\alpha$, then `coloring D x ≠ coloring D y`. -/
theorem coloring_ne_of_perpLineThrough_inter (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L) (hL_mem : L ∈ D.curves α)
    (hxL : x ∈ L) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ perpLineThrough L x ∩ D.points α) :
    coloring D x ≠ coloring D y := by
  have hφ_stage : ∀ e ∈ D.curves α, ((stageColorPair D α).2 e).Infinite := fun e he ↦ by
    rw [← curveColors_eq_stageColorPair D hα he]
    exact (stage_invariants D hα).1 e he
  rw [coloring_eq_stageColorPair D (α + 1) hx.1, coloring_eq_stageColorPair D α hy.2,
    stageColorPair_add_one]
  exact stepPointColor_ne_perp_inter D hα (stageColorPair D α).1 (stageColorPair D α).2 hφ_stage
    hx hL hL_mem hxL hy

/-- For every curve $e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), the available-color set `curveColors D e` is infinite. -/
theorem curveColors_infinite_of_mem_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves (α + 1) \ D.curves α) :
    (curveColors D e).Infinite :=
  (stage_invariants D (add_one_lt_omega_one hα)).1 e he.1

/-- For every planar line or circle `e ∈ planarCurves`, the set `curveColors D e` of available
colors is infinite. -/
theorem curveColors_infinite (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    (curveColors D e).Infinite := by
  obtain ⟨α, hα, heα⟩ := D.curves_exhaustive he
  exact (stage_invariants D hα).1 e heα

/-- Global antipodal-avoidance invariant on planar circles: for any planar circle `C` and
`i ∈ curveColors D C`, no two antipodal points of `C` both receive color `i`. -/
theorem coloring_cond8 (D : PlanarSkolemDecomposition)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {i : ℕ} (hi : i ∈ curveColors D C)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) (hy : y ∈ C)
    (hfx : coloring D x = i) (hfy : coloring D y = i) :
    ¬ AreAntipodalOn C x y := by
  obtain ⟨α₀, hα₀, hC₀⟩ := D.curves_exhaustive (mem_planarCurves_iff.mpr (Or.inr hC))
  obtain ⟨α₁, hα₁, hx₁⟩ := D.points_exhaustive x
  obtain ⟨α₂, hα₂, hy₂⟩ := D.points_exhaustive y
  let α : Ordinal.{0} := max α₀ (max α₁ α₂)
  have hα : α < ω₁ := max_lt hα₀ (max_lt hα₁ hα₂)
  exact stageCond8_iff.mp (stage_invariants D hα).2.1 hC (D.curves_mono (le_max_left _ _) hC₀) hi
    ⟨hx, D.points_mono ((le_max_left _ _).trans (le_max_right _ _)) hx₁⟩
    ⟨hy, D.points_mono ((le_max_right _ _).trans (le_max_right _ _)) hy₂⟩
    hfx hfy

/-- Global circle multiplicity bound: for any planar circle `C` and `i ∉ curveColors D C`, at most
two points of `C` receive color `i`. -/
theorem coloring_cond9 (D : PlanarSkolemDecomposition)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {i : ℕ} (hi : i ∉ curveColors D C) :
    ((coloring D) ⁻¹' {i} ∩ C).encard ≤ 2 := by
  rw [encard_le_two_iff]
  intro a ha b hb c hc
  obtain ⟨α₀, hα₀, hC₀⟩ := D.curves_exhaustive (mem_planarCurves_iff.mpr (Or.inr hC))
  obtain ⟨α₁, hα₁, ha₁⟩ := D.points_exhaustive a
  obtain ⟨α₂, hα₂, hb₂⟩ := D.points_exhaustive b
  obtain ⟨α₃, hα₃, hc₃⟩ := D.points_exhaustive c
  let α : Ordinal.{0} := max α₀ (max α₁ (max α₂ α₃))
  have hα : α < ω₁ := max_lt hα₀ (max_lt hα₁ (max_lt hα₂ hα₃))
  have hle := stageCond9_iff.mp (stage_invariants D hα).2.2.1 hC
    (D.curves_mono (le_max_left _ _) hC₀) hi
  exact encard_le_two_iff.mp hle
    a ⟨ha.1, ha.2, D.points_mono ((le_max_left _ _).trans (le_max_right _ _)) ha₁⟩
    b ⟨hb.1, hb.2, D.points_mono (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hb₂⟩
    c ⟨hc.1, hc.2, D.points_mono (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hc₃⟩

/-- Global line multiplicity bound: for any planar line `L` and `i ∉ curveColors D L`, at most one
point of `L` receives color `i`. -/
theorem coloring_cond10 (D : PlanarSkolemDecomposition)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L)
    {i : ℕ} (hi : i ∉ curveColors D L) :
    ((coloring D) ⁻¹' {i} ∩ L).Subsingleton := by
  intro a ha b hb
  obtain ⟨α₀, hα₀, hL₀⟩ := D.curves_exhaustive (mem_planarCurves_iff.mpr (Or.inl hL))
  obtain ⟨α₁, hα₁, ha₁⟩ := D.points_exhaustive a
  obtain ⟨α₂, hα₂, hb₂⟩ := D.points_exhaustive b
  let α : Ordinal.{0} := max α₀ (max α₁ α₂)
  have hα : α < ω₁ := max_lt hα₀ (max_lt hα₁ hα₂)
  exact stageCond10_iff.mp (stage_invariants D hα).2.2.2.1 hL (D.curves_mono (le_max_left _ _) hL₀)
    hi ⟨ha.1, ha.2, D.points_mono ((le_max_left _ _).trans (le_max_right _ _)) ha₁⟩
    ⟨hb.1, hb.2, D.points_mono ((le_max_right _ _).trans (le_max_right _ _)) hb₂⟩

/-- Global perpendicular-intersection invariant: for perpendicular planar lines `L` and `L'` meeting
at `x`, `coloring D x ∉ curveColors D L ∩ curveColors D L'`. -/
theorem coloring_cond11 (D : PlanarSkolemDecomposition)
    {L L' : Set (EuclideanSpace ℝ (Fin 2))} (hperp : ArePerpLines L L')
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L ∩ L') :
    coloring D x ∉ curveColors D L ∩ curveColors D L' := by
  obtain ⟨α₁, hα₁, hL₁⟩ :=
    D.curves_exhaustive (mem_planarCurves_iff.mpr (Or.inl hperp.isPlanarLine_left))
  obtain ⟨α₂, hα₂, hL'₂⟩ :=
    D.curves_exhaustive (mem_planarCurves_iff.mpr (Or.inl hperp.isPlanarLine_right))
  let α : Ordinal.{0} := max α₁ α₂
  have hα : α < ω₁ := max_lt hα₁ hα₂
  exact stageCond11_iff.mp (stage_invariants D hα).2.2.2.2 hperp
    (D.curves_mono (le_max_left _ _) hL₁) (D.curves_mono (le_max_right _ _) hL'₂) hx

end TransfiniteColoring

/-! ### Claim 1 and main theorem under CH -/

section MainResults

private lemma no_monochromatic_rightTriangle_of_circle_conditions
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h8 : ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C →
      ∀ ⦃i : ℕ⦄, i ∈ φ C → ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      x ∈ C → y ∈ C → f x = i → f y = i → ¬ AreAntipodalOn C x y)
    (h9 : ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C →
      ∀ ⦃i : ℕ⦄, i ∉ φ C → (f ⁻¹' {i} ∩ C).encard ≤ 2)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hrt : IsRightTriangle x y z) :
    ¬ (f x = f y ∧ f y = f z) := by
  rintro ⟨hxy, hyz⟩
  let i : ℕ := f x
  let C : Set (EuclideanSpace ℝ (Fin 2)) := circumcircleOfTriple x y z
  have hnc := hrt.not_collinear
  have hC : IsPlanarCircle C := isPlanarCircle_circumcircleOfTriple hnc
  obtain ⟨hxC, hyC, hzC⟩ := mem_circumcircleOfTriple hnc
  by_cases hi : i ∈ φ C
  · have hanti : AreAntipodalOn C x z :=
      areAntipodalOn_of_mem_circle_of_isRightTriangle hC hxC hyC hzC hrt
    exact h8 hC hi hxC hzC rfl (hxy.trans hyz).symm hanti
  · have htri := encard_le_two_iff.mp (h9 hC hi)
      x ⟨rfl, hxC⟩ y ⟨hxy.symm, hyC⟩ z ⟨(hxy.trans hyz).symm, hzC⟩
    rcases htri with h | h | h
    · exact (isRightTriangle_iff.mp hrt).1 h
    · exact hrt.ne_hypotenuse h
    · exact (isRightTriangle_iff.mp hrt).2.1 h.symm

/-- The transfinite coloring `coloring D` admits no monochromatic right triangle. -/
theorem coloring_no_monochromatic_rightTriangle (D : PlanarSkolemDecomposition)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hrt : IsRightTriangle x y z) :
    ¬ (coloring D x = coloring D y ∧ coloring D y = coloring D z) :=
  no_monochromatic_rightTriangle_of_circle_conditions
    (fun _ hC _ hi _ _ hx hy hfx hfy ↦ coloring_cond8 D hC hi hx hy hfx hfy)
    (fun _ hC _ hi ↦ coloring_cond9 D hC hi)
    hrt

/-- Under the Continuum Hypothesis, there exists a countable coloring `f : ℝ² → ℕ` with no
monochromatic right triangle. -/
theorem exists_coloring_no_monochromatic_rightTriangle
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℕ,
      ∀ x y z : EuclideanSpace ℝ (Fin 2),
        IsRightTriangle x y z → ¬ (f x = f y ∧ f y = f z) :=
  ⟨coloring (planarSkolemDecomposition hch),
    fun _ _ _ hrt ↦ coloring_no_monochromatic_rightTriangle (planarSkolemDecomposition hch) hrt⟩

/-- Under the Continuum Hypothesis, there exists a countable coloring `f : ℝ² → ℕ` with no
monochromatic right angle `∠ x y z = π / 2` (`x ≠ y`, `z ≠ y`). -/
theorem exists_coloring_no_monochromatic_rightAngle
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℕ,
      ∀ x y z : EuclideanSpace ℝ (Fin 2),
        x ≠ y → z ≠ y → ∠ x y z = π / 2 → ¬ (f x = f y ∧ f y = f z) := by
  obtain ⟨f, hf⟩ := exists_coloring_no_monochromatic_rightTriangle hch
  exact ⟨f, fun x y z hxy hzy hang ↦ hf x y z (isRightTriangle_iff_angle.mpr ⟨hxy, hzy, hang⟩)⟩

end MainResults

/-! ### Non-vacuity and concrete geometric witnesses -/

section Witnesses

private lemma fin2_inner_planarPoint (a b c d : ℝ) :
    inner ℝ (planarPoint a b) (planarPoint c d) = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarPoint_apply_zero, planarPoint_apply_one, mul_comm]

/-- Positive geometric witness: `(1, 0)`, `(0, 0)`, `(0, 1)` form a genuine right triangle in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isRightTriangle_witness :
    ∃ x y z : EuclideanSpace ℝ (Fin 2), IsRightTriangle x y z := by
  refine ⟨planarPoint 1 0, planarPoint 0 0, planarPoint 0 1, ?_⟩
  refine isRightTriangle_iff.mpr ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := (planarPoint_inj.mp h).1
    norm_num at h0
  · intro h
    have h1 := (planarPoint_inj.mp h).2
    norm_num at h1
  · have hsub1 : planarPoint (1 : ℝ) 0 - planarPoint 0 0 = planarPoint 1 0 := by
      ext i
      fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
    have hsub2 : planarPoint (0 : ℝ) 1 - planarPoint 0 0 = planarPoint 0 1 := by
      ext i
      fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
    rw [hsub1, hsub2, fin2_inner_planarPoint]
    norm_num

/-- Negative geometric witness: collinear points `(1, 0)`, `(0, 0)`, `(2, 0)` do not form a right
triangle. -/
theorem not_isRightTriangle_collinear_witness :
    ∃ x y z : EuclideanSpace ℝ (Fin 2),
      x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ ¬ IsRightTriangle x y z := by
  refine ⟨planarPoint 1 0, planarPoint 0 0, planarPoint 2 0, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := (planarPoint_inj.mp h).1
    norm_num at h0
  · intro h
    have h0 := (planarPoint_inj.mp h).1
    norm_num at h0
  · intro h
    have h0 := (planarPoint_inj.mp h).1
    norm_num at h0
  · intro hrt
    have hsub1 : planarPoint (1 : ℝ) 0 - planarPoint 0 0 = planarPoint 1 0 := by
      ext i
      fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
    have hsub2 : planarPoint (2 : ℝ) 0 - planarPoint 0 0 = planarPoint 2 0 := by
      ext i
      fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
    have hzero := (isRightTriangle_iff.mp hrt).2.2
    rw [hsub1, hsub2, fin2_inner_planarPoint] at hzero
    norm_num at hzero

/-- Non-vacuity witness for `PlanarSkolemDecomposition`: under `Cardinal.ContinuumHypothesis`,
there exists a decomposition and a countable stage `α < ω₁` containing the vertices of a genuine
right triangle together with its circumcircle. -/
theorem exists_stage_rightTriangle_of_decomposition
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ D : PlanarSkolemDecomposition, ∃ α < ω₁,
      ∃ x y z : EuclideanSpace ℝ (Fin 2),
        x ∈ D.points α ∧ y ∈ D.points α ∧ z ∈ D.points α ∧
        IsRightTriangle x y z ∧ circumcircleOfTriple x y z ∈ D.curves α := by
  let D := planarSkolemDecomposition hch
  obtain ⟨x, y, z, hrt⟩ := isRightTriangle_witness
  obtain ⟨α₁, hα₁, hx⟩ := D.points_exhaustive x
  obtain ⟨α₂, hα₂, hy⟩ := D.points_exhaustive y
  obtain ⟨α₃, hα₃, hz⟩ := D.points_exhaustive z
  let α : Ordinal.{0} := max α₁ (max α₂ α₃)
  have hα : α < ω₁ := max_lt hα₁ (max_lt hα₂ hα₃)
  have hxα : x ∈ D.points α := D.points_mono (le_max_left _ _) hx
  have hyα : y ∈ D.points α :=
    D.points_mono ((le_max_left _ _).trans (le_max_right _ _)) hy
  have hzα : z ∈ D.points α :=
    D.points_mono ((le_max_right _ _).trans (le_max_right _ _)) hz
  exact ⟨D, α, hα, x, y, z, hxα, hyα, hzα, hrt,
    D.circumcircle_mem_curves hα hxα hyα hzα hrt.not_collinear⟩

end Witnesses

end Papers.arxiv_2302_12215
