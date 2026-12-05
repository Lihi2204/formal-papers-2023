module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun,
   "A new subspace minimization conjugate gradient method for unconstrained minimization",
   arXiv:2303.13345, https://arxiv.org/abs/2303.13345. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13345.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal Projection Properties of the SMCG Search Direction

Orthogonal-projection optimality of `smcgDir0` onto `span{g, s}`, equivalence of the direct and
Dai–Kou-like coefficient forms (`\eqref{eq:newukvk}`), exact line-search reductions to Hestenes–
Stiefel and Polak–Ribière–Polyak, repaired Dai–Liao conjugacy plus a
counterexample to the literal typo in `\label{Remark2}`, and the BB scaling comparison
`τ_k^B ≤ τ_k^H`.

## Main declarations

- `Papers.arxiv_2303_13345.smcgPSDir_inner_y`: Dai–Liao conjugacy of `smcgPSDir`.
- `Papers.arxiv_2303_13345.smcgDelta_pos_of_omegaBar_lt_one`: positivity of `smcgDelta` and
  `1 - smcgOmegaBar` when `g ≠ 0`, `s ≠ 0`, and `smcgOmegaBar g s < 1`.
- `Papers.arxiv_2303_13345.smcgU_eq_alt`, `smcgV_eq_alt`: algebraic equivalence of `smcgU`,
  `smcgV` with `smcgUAlt`, `smcgVAlt` (`\eqref{eq:newukvk}`).
- `Papers.arxiv_2303_13345.smcgDir0_isMinOn_subspace`: orthogonal-projection optimality of
  `smcgDir0` onto `span{g, s}` (`\eqref{eq:projectionminPro}`).
- `Papers.arxiv_2303_13345.smcgDir0_exact_line_search_hs`,
  `Papers.arxiv_2303_13345.smcgDir0_exact_line_search_prp`: exact line-search reductions to HS
  and PRP.
- `Papers.arxiv_2303_13345.smcgDir0_daiLiao_repaired`: repaired Dai–Liao conjugacy of
  `smcgDir0` with `‖g‖^2`.
- `Papers.arxiv_2303_13345.not_smcgDir0_daiLiao_literal`: counterexample in
  `EuclideanSpace ℝ (Fin 2)` refuting the literal `‖gPrev‖^2` formula in `\label{Remark2}`.
- `Papers.arxiv_2303_13345.smcgTau_B_le_H`:
  `smcgTau s y TauChoice.tauB ≤ smcgTau s y TauChoice.tauH`.

## Source correspondence

Read against `ProSMCG.tex` (arXiv:2303.13345v1):
- `\eqref{eq:d(PS)}`–`\eqref{eq:newukvk}`, `\eqref{eq:sometauk}`,
  `\label{Remark2}`.

## Formalization Notes

- `\label{Remark2}` (`ProSMCG.tex:353-355`): the literal numerator term
  `+ ‖g_{k-1}‖^2 s_{k-1}^T y_{k-1}` is false (`not_smcgDir0_daiLiao_literal`); the true coefficient
  uses `+ ‖g_k‖^2 s_{k-1}^T y_{k-1}` (`smcgDir0_daiLiao_repaired`).
-/

namespace Papers.arxiv_2303_13345

open scoped InnerProductSpace RealInnerProductSpace

public section

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaled Perry–Shanno direction `smcgPSDir` satisfies the Dai–Liao conjugacy identity
`⟪smcgPSDir g s y τ, y⟫_ℝ = -τ * ⟪g, s⟫_ℝ` whenever `⟪s, y⟫_ℝ ≠ 0` (`ProSMCG.tex:281`). -/
theorem smcgPSDir_inner_y {g s y : E} {τ : ℝ} (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ⟪smcgPSDir g s y τ, y⟫_ℝ = -τ * ⟪g, s⟫_ℝ := by
  rw [smcgPSDir_def, inner_add_left, inner_add_left, inner_neg_left, inner_smul_left,
    inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp [hsy]
  ring

/-- When `g ≠ 0`, `s ≠ 0`, and `smcgOmegaBar g s < 1`, both the Gram determinant `smcgDelta g s`
and `1 - smcgOmegaBar g s` are strictly positive. -/
theorem smcgDelta_pos_of_omegaBar_lt_one {g s : E} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) :
    0 < smcgDelta g s ∧ 0 < 1 - smcgOmegaBar g s := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hgs2 : 0 < ‖g‖ ^ 2 * ‖s‖ ^ 2 := mul_pos hg2 hs2
  have hω_lt : ⟪g, s⟫_ℝ ^ 2 / (‖g‖ ^ 2 * ‖s‖ ^ 2) < 1 := by
    rw [← smcgOmegaBar_def]
    exact hω
  have hlt : ⟪g, s⟫_ℝ ^ 2 < ‖g‖ ^ 2 * ‖s‖ ^ 2 := (div_lt_one hgs2).mp hω_lt
  refine ⟨?_, sub_pos.mpr hω⟩
  rw [smcgDelta_def]
  linarith

/-- Relation between `smcgDelta g s` and `1 - smcgOmegaBar g s` for nonzero `g` and `s`. -/
theorem smcgDelta_eq_mul_one_sub_omegaBar {g s : E} (hg : g ≠ 0) (hs : s ≠ 0) :
    smcgDelta g s = (1 - smcgOmegaBar g s) * (‖g‖ ^ 2 * ‖s‖ ^ 2) := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hgs2 : ‖g‖ ^ 2 * ‖s‖ ^ 2 ≠ 0 := ne_of_gt (mul_pos hg2 hs2)
  rw [smcgDelta_def, smcgOmegaBar_def]
  field_simp [hgs2]

/-- Algebraic equivalence `smcgU g s y = smcgUAlt g s y` (`\eqref{eq:newukvk}`). -/
theorem smcgU_eq_alt {g s y : E} (hg : g ≠ 0) (hs : s ≠ 0) (hω : smcgOmegaBar g s < 1)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    smcgU g s y = smcgUAlt g s y := by
  obtain ⟨hΔ, h1ω⟩ := smcgDelta_pos_of_omegaBar_lt_one hg hs hω
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hs2 : ‖s‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hs))
  rw [smcgU_def, smcgUAlt_def, smcgOmegaBar_def, smcgDelta_def]
  rw [smcgDelta_def] at hΔ
  rw [smcgOmegaBar_def] at h1ω
  field_simp [hsy, hg2, hs2, hΔ.ne', h1ω.ne']
  ring

/-- Algebraic equivalence `smcgV g s y τ = smcgVAlt g s y τ` (`\eqref{eq:newukvk}`). -/
theorem smcgV_eq_alt {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0) (hω : smcgOmegaBar g s < 1)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    smcgV g s y τ = smcgVAlt g s y τ := by
  obtain ⟨hΔ, h1ω⟩ := smcgDelta_pos_of_omegaBar_lt_one hg hs hω
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hs2 : ‖s‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hs))
  rw [smcgV_def, smcgVAlt_def, smcgOmegaBar_def, smcgDelta_def]
  rw [smcgDelta_def] at hΔ
  rw [smcgOmegaBar_def] at h1ω
  field_simp [hsy, hg2, hs2, hΔ.ne', h1ω.ne']
  ring

private theorem smcgPSDir_sub_smcgDir0_inner_g {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ⟪smcgPSDir g s y τ - smcgDir0 g s y τ, g⟫_ℝ = 0 := by
  obtain ⟨hΔ, _⟩ := smcgDelta_pos_of_omegaBar_lt_one hg hs hω
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  rw [inner_sub_left, smcgPSDir_def, smcgDir0_def]
  simp only [inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm g s, real_inner_comm g y]
  rw [smcgU_def, smcgV_def, smcgDelta_def]
  rw [smcgDelta_def] at hΔ
  field_simp [hsy, hg2, hΔ.ne']
  ring

private theorem smcgPSDir_sub_smcgDir0_inner_s {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ⟪smcgPSDir g s y τ - smcgDir0 g s y τ, s⟫_ℝ = 0 := by
  obtain ⟨hΔ, _⟩ := smcgDelta_pos_of_omegaBar_lt_one hg hs hω
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  rw [inner_sub_left, smcgPSDir_def, smcgDir0_def]
  simp only [inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm s y]
  rw [smcgU_def, smcgV_def]
  field_simp [hsy, hg2, hΔ.ne']
  rw [smcgDelta_def]
  ring

/-- Orthogonal-projection optimality of `smcgDir0 g s y τ`: `smcgDir0 g s y τ` minimizes the
squared Euclidean distance to `smcgPSDir g s y τ` over `span{g, s}`
(`\eqref{eq:projectionminPro}`). -/
theorem smcgDir0_isMinOn_subspace {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ∀ u v : ℝ,
      ‖smcgPSDir g s y τ - smcgDir0 g s y τ‖ ^ 2 ≤
        ‖smcgPSDir g s y τ - (u • g + v • s)‖ ^ 2 := by
  intro u v
  let r := smcgPSDir g s y τ - smcgDir0 g s y τ
  let w := smcgDir0 g s y τ - (u • g + v • s)
  have hrw_eq : smcgPSDir g s y τ - (u • g + v • s) = r + w := by
    simp only [r, w]
    abel
  have hrg : ⟪r, g⟫_ℝ = 0 := smcgPSDir_sub_smcgDir0_inner_g hg hs hω hsy
  have hrs : ⟪r, s⟫_ℝ = 0 := smcgPSDir_sub_smcgDir0_inner_s hg hs hω hsy
  have hrw : ⟪r, w⟫_ℝ = 0 := by
    have hw : w = (smcgU g s y - u) • g + (smcgV g s y τ - v) • s := by
      simp only [w, smcgDir0_def]
      rw [sub_smul, sub_smul]
      abel
    rw [hw, inner_add_right, inner_smul_right, inner_smul_right, hrg, hrs]
    ring
  rw [hrw_eq, norm_add_sq_real, hrw]
  nlinarith [sq_nonneg ‖w‖]

/-- Under an exact line search (`⟪g, s⟫_ℝ = 0`), `smcgDir0` reduces to the Hestenes–Stiefel
conjugate gradient direction. -/
theorem smcgDir0_exact_line_search_hs {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) (hgs : ⟪g, s⟫_ℝ = 0) :
    smcgU g s y = -1 ∧ smcgV g s y τ = ⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ ∧
      smcgDir0 g s y τ = -g + (⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ) • s := by
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hs2 : ‖s‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hs))
  have hΔ : smcgDelta g s = ‖g‖ ^ 2 * ‖s‖ ^ 2 := by
    rw [smcgDelta_def, hgs]
    ring
  have hΔne : smcgDelta g s ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero hg2 hs2
  have hu : smcgU g s y = -1 := by
    rw [smcgU_def, hgs]
    field_simp [hsy, hg2, hΔne]
    ring
  have hv : smcgV g s y τ = ⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ := by
    rw [smcgV_def, hgs]
    field_simp [hsy, hΔne]
    ring
  refine ⟨hu, hv, ?_⟩
  rw [smcgDir0_def, hu, hv, neg_one_smul]

/-- When `⟪g, s⟫_ℝ = 0` and the preceding step itself satisfies exact line-search orthogonality
`s = αPrev • (-gPrev + vPrev • sPrev₂)` with `⟪gPrev, sPrev₂⟫_ℝ = 0` and `y = g - gPrev`,
`smcgDir0` reduces to the Polak–Ribière–Polyak conjugate gradient direction. -/
theorem smcgDir0_exact_line_search_prp {g gPrev s y sPrev₂ : E} {τ αPrev vPrev : ℝ}
    (hg : g ≠ 0) (hs : s ≠ 0) (hgPrev : gPrev ≠ 0) (hα : αPrev ≠ 0)
    (hs_eq : s = αPrev • (-gPrev + vPrev • sPrev₂)) (hgs : ⟪g, s⟫_ℝ = 0)
    (hgsPrev : ⟪gPrev, sPrev₂⟫_ℝ = 0) (hy : y = g - gPrev) :
    ⟪s, y⟫_ℝ = αPrev * ‖gPrev‖ ^ 2 ∧
      smcgV g s y τ = ⟪g, y⟫_ℝ / (αPrev * ‖gPrev‖ ^ 2) ∧
      smcgDir0 g s y τ = -g + (⟪g, y⟫_ℝ / (αPrev * ‖gPrev‖ ^ 2)) • s := by
  have hsy_eq : ⟪s, y⟫_ℝ = αPrev * ‖gPrev‖ ^ 2 := by
    rw [hy, inner_sub_right, real_inner_comm g s, hgs, zero_sub, hs_eq, inner_smul_left,
      inner_add_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm gPrev sPrev₂, hgsPrev]
    simp only [conj_trivial]
    ring
  have hsy_ne : ⟪s, y⟫_ℝ ≠ 0 := by
    rw [hsy_eq]
    exact mul_ne_zero hα (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hgPrev)))
  obtain ⟨_, hv, hd⟩ := smcgDir0_exact_line_search_hs hg hs hsy_ne hgs (τ := τ)
  rw [hsy_eq] at hv hd
  exact ⟨hsy_eq, hv, hd⟩

/-- Repaired Dai–Liao conjugate identity for `smcgDir0` (`\label{Remark2}` with the corrected
numerator term `+ ‖g‖^2 * ⟪s, y⟫_ℝ`). -/
theorem smcgDir0_daiLiao_repaired {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ⟪smcgDir0 g s y τ, y⟫_ℝ =
      ((⟪g, y⟫_ℝ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ - 2 * ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ +
          ‖g‖ ^ 2 * ⟪s, y⟫_ℝ) / smcgDelta g s -
        (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ)) * ⟪g, s⟫_ℝ := by
  obtain ⟨hΔ, _⟩ := smcgDelta_pos_of_omegaBar_lt_one hg hs hω
  have hg2 : ‖g‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hg))
  rw [smcgDir0_def, inner_add_left, inner_smul_left, inner_smul_left, smcgU_def, smcgV_def,
    smcgDelta_def]
  simp only [conj_trivial]
  rw [smcgDelta_def] at hΔ
  field_simp [hsy, hg2, hΔ.ne']
  ring

/-- The Barzilai–Borwein scaling choice `τ_k^B` never exceeds `τ_k^H` when `0 < ⟪s, y⟫_ℝ`
(`\eqref{eq:sometauk}`). -/
theorem smcgTau_B_le_H {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) :
    smcgTau s y TauChoice.tauB ≤ smcgTau s y TauChoice.tauH := by
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, inner_zero_left] at hsy
    exact lt_irrefl 0 hsy
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  rw [smcgTau_tauB, smcgTau_tauH, div_le_div_iff₀ hs2 hsy]
  have hcs := abs_real_inner_le_norm s y
  have hsq : ⟪s, y⟫_ℝ ^ 2 ≤ (‖s‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs ⟪s, y⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  nlinarith

end GeneralInnerProduct

section Remark2Counterexample

/-- Concrete `EuclideanSpace ℝ (Fin 2)` counterexample refuting the literal formula in
`\label{Remark2}` (`ProSMCG.tex:353-355`), which wrote `‖g_{k-1}‖^2` instead of `‖g_k‖^2`. -/
theorem not_smcgDir0_daiLiao_literal :
    ∃ (g gPrev s : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      g ≠ 0 ∧ gPrev ≠ 0 ∧ s ≠ 0 ∧ smcgOmegaBar g s < 1 ∧ 0 < ⟪s, g - gPrev⟫_ℝ ∧ 0 < τ ∧
      let y := g - gPrev
      ⟪smcgDir0 g s y τ, y⟫_ℝ ≠
        ((⟪g, y⟫_ℝ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ - 2 * ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ +
            ‖gPrev‖ ^ 2 * ⟪s, y⟫_ℝ) / smcgDelta g s -
          (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ)) * ⟪g, s⟫_ℝ := by
  let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 1]
  let gPrev : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let s : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let τ : ℝ := 1
  let y : EuclideanSpace ℝ (Fin 2) := g - gPrev
  have hg_sq : ‖g‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [g, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hgPrev_sq : ‖gPrev‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [gPrev, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hs_sq : ‖s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [s, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hy_sq : ‖y‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [y, g, gPrev, PiLp.sub_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hgs : ⟪g, s⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [g, s, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hgy : ⟪g, y⟫_ℝ = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [y, g, gPrev, PiLp.sub_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hsy : ⟪s, y⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [y, g, gPrev, s, PiLp.sub_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg_sq
    norm_num at hg_sq
  have hgPrev_ne : gPrev ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgPrev_sq
    norm_num at hgPrev_sq
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hs_sq
    norm_num at hs_sq
  have hω : smcgOmegaBar g s < 1 := by
    rw [smcgOmegaBar_def, hgs, hg_sq, hs_sq]
    norm_num
  have hsy_pos : 0 < ⟪s, y⟫_ℝ := by
    rw [hsy]
    norm_num
  have hΔ : smcgDelta g s = 1 := by
    rw [smcgDelta_def, hg_sq, hs_sq, hgs]
    norm_num
  have hrep := smcgDir0_daiLiao_repaired (τ := τ) hg_ne hs_ne hω hsy_pos.ne'
  refine ⟨g, gPrev, s, τ, hg_ne, hgPrev_ne, hs_ne, hω, hsy_pos, zero_lt_one, ?_⟩
  change ⟪smcgDir0 g s y τ, y⟫_ℝ ≠
    ((⟪g, y⟫_ℝ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ - 2 * ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ +
        ‖gPrev‖ ^ 2 * ⟪s, y⟫_ℝ) / smcgDelta g s -
      (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ)) * ⟪g, s⟫_ℝ
  rw [hrep, hgy, hs_sq, hsy, hgs, hg_sq, hΔ, hy_sq]
  norm_num [τ]

end Remark2Counterexample

end

end Papers.arxiv_2303_13345
