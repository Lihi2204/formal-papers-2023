module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2303_02539.TropicalTorus
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Minimum Enclosing Tropical Balls and Euclidean Volume of Tropical Balls

This module develops the theory and linear programming characterization of minimum enclosing
tropical balls in the tropical projective torus $\mathbb{R}^e / \mathbb{R}\mathbf{1}$, together
with the Euclidean volume measure on $\mathbb{R}^{d+1} / \mathbb{R}\mathbf{1}$ and the exact
analytic volume formula for tropical balls, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02539.enclosingObjective`,
  `Papers.arxiv_2303_02539.IsMinBallLPFeasible`,
  `Papers.arxiv_2303_02539.isMinBallLPFeasible_iff_tconv_subset_tropBall`,
  `Papers.arxiv_2303_02539.isMinEnclosingBall_iff_isMinBallLPOptimal`
* `Papers.arxiv_2303_02539.exists_isMinEnclosingBall_of_subset_tropBall`,
  `Papers.arxiv_2303_02539.exists_isMinEnclosingBall_of_isCompact`,
  `Papers.arxiv_2303_02539.exists_isMinEnclosingBall_tconv`,
  `Papers.arxiv_2303_02539.IsMinEnclosingBall.radius_unique`,
  `Papers.arxiv_2303_02539.minEnclosingRadius`,
  `Papers.arxiv_2303_02539.IsMinEnclosingBall.eq_minEnclosingRadius`,
  `Papers.arxiv_2303_02539.minEnclosingRadius_mono`
* `Papers.arxiv_2303_02539.half_sup_tropDist_le_of_isMinEnclosingBall`,
  `Papers.arxiv_2303_02539.unitTriangleVertices`,
  `Papers.arxiv_2303_02539.skewTriangleVertices`,
  `Papers.arxiv_2303_02539.planarQuadVertices`,
  `Papers.arxiv_2303_02539.planarQuadPrintedVertices`,
  `Papers.arxiv_2303_02539.spatialQuadVertices`
* `Papers.arxiv_2303_02539.tropVol`,
  `Papers.arxiv_2303_02539.coordChartLinearEquiv`,
  `Papers.arxiv_2303_02539.tropVol_eq_coordChart_volume`,
  `Papers.arxiv_2303_02539.tropVol_tropBall`,
  `Papers.arxiv_2303_02539.tropVol_openTropBall`

## Source correspondence

* Section 3.2, `\eqref{eq:minball1}`, `\eqref{eq:minball}`--`\eqref{eq:minball3}`:
  `enclosingObjective`, `enclosingObjective_eq_sup_offDiag`, `enclosingObjective_eq_sup_abs_lt`,
  `IsMinBallLPFeasible`, `isMinBallLPFeasible_iff_abs_lt`,
  `isMinBallLPFeasible_iff_tconv_subset_tropBall`, `isMinEnclosingBall_iff_isMinBallLPOptimal`,
  `exists_isMinEnclosingBall_of_isCompact`, `exists_isMinEnclosingBall_tconv`,
  `IsMinEnclosingBall.radius_unique`, `minEnclosingRadius`.
* Section 3.2, `\eqref{eq:t_ballmin1}`:
  `half_tropDist_le_of_isMinEnclosingBall`, `half_sup_tropDist_le_of_isMinEnclosingBall`,
  `half_sup_tropDist_le_minEnclosingRadius`.
* Section 3.2, `\label{ex:ex4}`:
  `isMinEnclosingBall_tconv_unitTriangleVertices`,
  `isMinEnclosingBall_tconv_skewTriangleVertices`,
  `isMinEnclosingBall_tconv_planarQuadVertices`,
  `isMinEnclosingBall_tconv_planarQuadPrintedVertices`,
  `isMinEnclosingBall_tconv_spatialQuadVertices`,
  `strict_lt_minEnclosingRadius_spatialQuadVertices`.
* Section 4.1, `\eqref{eq:t_ball_vol}`, `\label{tab:tball_volumes}`:
  `tropVol`, `tropVol_eq_coordChart_volume`, `tropVol_tropBall`, `tropVol_openTropBall`,
  `tropVol_tropBall_dim3_rad2`, `tropVol_tropBall_dim3_rad4`,
  `tropVol_tropBall_dim4_rad2`, `tropVol_tropBall_dim4_rad4`,
  `tropVol_tropBall_dim5_rad2`, `tropVol_tropBall_dim5_rad4`,
  `tropVol_tropBall_dim6_rad2`, `tropVol_tropBall_dim6_rad4`,
  `tropVol_tropBall_dim10_rad2`, `tropVol_tropBall_dim10_rad4`.

## Formalization Notes

* In `\label{ex:ex2}`, the vertex list prints $(0, 1, 1)$ as the fourth generator while the
  following sentence evaluates $d_{\mathrm{tr}}((0, -2, 5), (0, 1, 0)) = 8$ and concludes
  $r \ge 4$. For the printed generator set $\{(0, -2, 3), (0, -2, 5), (0, 2, 2), (0, 1, 1)\}$,
  the maximum pairwise tropical distance is $7$ and the minimum enclosing radius is $7 / 2 < 4$
  (`isMinEnclosingBall_tconv_planarQuadPrintedVertices`,
  `minEnclosingRadius_planarQuadPrintedVertices_lt_four`), whereas replacing $(0, 1, 1)$ by
  $(0, 1, 0)$ yields maximum pairwise distance $8$ and minimum enclosing radius $4$
  (`isMinEnclosingBall_tconv_planarQuadVertices`).
* In `\label{ex:ex4}`, the optimal center in $\mathbb{R}^4 / \mathbb{R}\mathbf{1}$ is printed with
  five coordinates $(0, 0, 2, 3.333, 1.667)$; the exact four-coordinate center attaining the
  minimum enclosing radius $10 / 3$ is $(0, 2, 10 / 3, 5 / 3)$
  (`isMinEnclosingBall_tconv_spatialQuadVertices`).
* In `\label{tab:tball_volumes}`, the entry for $n = 3$ and $l = 2$ prints $6$, whereas
  `\eqref{eq:t_ball_vol}` evaluates to $3 \times 2^{3 - 1} = 12$ (`tropVol_tropBall_dim3_rad2`,
  `tropVol_tropBall_dim3_rad2_ne_six`).
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

/-! ### 1. Minimum Enclosing Tropical Ball Minimax Objective and Linear Program -/

/-- Minimax enclosing objective $\max_{v \in V} d_{\mathrm{tr}}(y_0, v)$ measuring the smallest
closed tropical ball radius around `y₀` needed to cover a nonempty finite vertex set `V`. -/
noncomputable def enclosingObjective {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) (y₀ : TropProjTorus e) : ℝ :=
  V.sup' hV (fun v ↦ tropDist y₀ v)

theorem enclosingObjective_def {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) (y₀ : TropProjTorus e) :
    enclosingObjective V hV y₀ = V.sup' hV (fun v ↦ tropDist y₀ v) := rfl

@[simp, grind =]
theorem enclosingObjective_apply {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) (y₀ : TropProjTorus e) :
    enclosingObjective V hV y₀ = V.sup' hV (fun v ↦ tropDist y₀ v) := rfl

/-- Nonnegativity of `enclosingObjective V hV y₀`. -/
theorem enclosingObjective_nonneg {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) (y₀ : TropProjTorus e) :
    0 ≤ enclosingObjective V hV y₀ := by
  obtain ⟨v₀, hv₀⟩ := hV
  exact (tropDist_nonneg y₀ v₀).trans (Finset.le_sup' (fun v ↦ tropDist y₀ v) hv₀)

/-- Every vertex `v ∈ V` lies within `enclosingObjective V hV y₀` of `y₀`. -/
theorem tropDist_le_enclosingObjective {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) (y₀ : TropProjTorus e)
    {v : TropProjTorus e} (hv : v ∈ V) :
    tropDist y₀ v ≤ enclosingObjective V hV y₀ :=
  Finset.le_sup' (fun u ↦ tropDist y₀ u) hv

/-- Monotonicity of `enclosingObjective` with respect to inclusion of nonempty finite subsets. -/
theorem enclosingObjective_mono_subset {e : ℕ} [NeZero e]
    {V₁ V₂ : Finset (TropProjTorus e)} (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hsub : V₁ ⊆ V₂) (y₀ : TropProjTorus e) :
    enclosingObjective V₁ hV₁ y₀ ≤ enclosingObjective V₂ hV₂ y₀ := by
  rw [enclosingObjective_def, enclosingObjective_def, Finset.sup'_le_iff]
  exact fun _ hv ↦ Finset.le_sup' (fun u ↦ tropDist y₀ u) (hsub hv)

/-- The minimax objective `enclosingObjective V hV` is `1`-Lipschitz with respect to `tropDist`. -/
theorem abs_enclosingObjective_sub_le {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) (y₁ y₂ : TropProjTorus e) :
    |enclosingObjective V hV y₁ - enclosingObjective V hV y₂| ≤ tropDist y₁ y₂ := by
  have bound : ∀ a b : TropProjTorus e,
      enclosingObjective V hV a - enclosingObjective V hV b ≤ tropDist a b := fun a b ↦ by
    rw [sub_le_iff_le_add', enclosingObjective_def, Finset.sup'_le_iff]
    exact fun v hv ↦ by linarith [tropDist_triangle a b v, tropDist_le_enclosingObjective hV b hv]
  exact abs_sub_le_iff.mpr ⟨bound y₁ y₂, by rw [tropDist_comm]; exact bound y₂ y₁⟩

/-- Continuity of `enclosingObjective V hV` on `TropProjTorus e`. -/
theorem continuous_enclosingObjective {e : ℕ} [NeZero e]
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty) :
    Continuous (enclosingObjective V hV) := by
  classical
  induction hV using Finset.Nonempty.cons_induction with
  | singleton v =>
    have heq : enclosingObjective {v} (Finset.singleton_nonempty v) =
        fun y₀ ↦ tropDist y₀ v := funext fun y₀ ↦ by simp
    rw [heq]; exact continuous_tropDist.comp (continuous_id.prodMk continuous_const)
  | cons v t hvt ht ih =>
    have heq : enclosingObjective (Finset.cons v t hvt) (Finset.cons_nonempty hvt) =
        fun y₀ ↦ max (tropDist y₀ v) (enclosingObjective t ht y₀) := funext fun y₀ ↦ by
      rw [enclosingObjective_apply, enclosingObjective_apply, Finset.sup'_cons ht]
    rw [heq]; exact (continuous_tropDist.comp (continuous_id.prodMk continuous_const)).max ih

/-- Off-diagonal linear minimax expression for `enclosingObjective` when `2 ≤ e`, matching the
minimax formulation over `v ∈ V` and distinct coordinate indices `j ≠ k`. -/
theorem enclosingObjective_eq_sup_offDiag {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    {rep : TropProjTorus e → Fin e → ℝ} (hrep : ∀ v ∈ V, mkProj (rep v) = v)
    (y₀ : Fin e → ℝ) :
    enclosingObjective V hV (mkProj y₀) =
      V.sup' hV (fun v ↦
        (Finset.univ : Finset (Fin e)).offDiag.sup' (offDiag_univ_nonempty he)
          (fun p ↦ rep v p.1 - y₀ p.1 - rep v p.2 + y₀ p.2)) := by
  rw [enclosingObjective_def]
  refine Finset.sup'_congr hV rfl fun v hv ↦ ?_
  calc tropDist (mkProj y₀) v
      = tropDist (mkProj (rep v)) (mkProj y₀) := by rw [hrep v hv, tropDist_comm]
    _ = rawTropDist (rep v) y₀ := tropDist_mkProj _ _
    _ = _ := rawTropDist_eq_sup_offDiag he (rep v) y₀

/-- Upper-triangular absolute-difference minimax expression for `enclosingObjective` when
`2 ≤ e`. -/
theorem enclosingObjective_eq_sup_abs_lt {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (V : Finset (TropProjTorus e)) (hV : V.Nonempty)
    {rep : TropProjTorus e → Fin e → ℝ} (hrep : ∀ v ∈ V, mkProj (rep v) = v)
    (y₀ : Fin e → ℝ) :
    enclosingObjective V hV (mkProj y₀) =
      V.sup' hV (fun v ↦
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin e × Fin e ↦ p.1 < p.2)).sup'
          (upperTriPairs_nonempty he)
          (fun p ↦ |rep v p.1 - y₀ p.1 - rep v p.2 + y₀ p.2|)) := by
  rw [enclosingObjective_def]
  refine Finset.sup'_congr hV rfl fun v hv ↦ ?_
  calc tropDist (mkProj y₀) v
      = tropDist (mkProj (rep v)) (mkProj y₀) := by rw [hrep v hv, tropDist_comm]
    _ = rawTropDist (rep v) y₀ := tropDist_mkProj _ _
    _ = _ := rawTropDist_eq_sup_abs_lt he (rep v) y₀

/-- A closed tropical ball contains `tconv V` if and only if it contains every vertex of `V`. -/
theorem tconv_subset_tropBall_iff {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ} :
    tconv V ⊆ tropBall y₀ r ↔ (V : Set (TropProjTorus e)) ⊆ tropBall y₀ r :=
  ⟨(subset_tconv V).trans, tconv_minimal (isTropConvex_tropBall y₀ r)⟩

/-- For a nonempty vertex set `V`, `tconv V ⊆ tropBall y₀ r` holds if and only if
`enclosingObjective V hV y₀ ≤ r`. -/
theorem tconv_subset_tropBall_iff_enclosingObjective_le {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {y₀ : TropProjTorus e} {r : ℝ} :
    tconv V ⊆ tropBall y₀ r ↔ enclosingObjective V hV y₀ ≤ r := by
  rw [tconv_subset_tropBall_iff, enclosingObjective_def, Finset.sup'_le_iff]
  exact ⟨fun h v hv ↦ mem_tropBall_iff.mp (h hv), fun h v hv ↦ mem_tropBall_iff.mpr (h v hv)⟩

/-- At any minimum enclosing tropical ball `(y₀, r)` of `tconv V`, the radius `r` equals
`enclosingObjective V hV y₀`. -/
theorem enclosingObjective_eq_of_isMinEnclosingBall {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {y₀ : TropProjTorus e} {r : ℝ}
    (h : IsMinEnclosingBall (tconv V) y₀ r) :
    enclosingObjective V hV y₀ = r := by
  rw [isMinEnclosingBall_iff] at h
  exact le_antisymm ((tconv_subset_tropBall_iff_enclosingObjective_le hV).mp h.2.1)
    (h.2.2 y₀ (enclosingObjective V hV y₀) (enclosingObjective_nonneg V hV y₀)
      ((tconv_subset_tropBall_iff_enclosingObjective_le hV).mpr le_rfl))

/-- Equivalence between `IsMinEnclosingBall (tconv V) y₀ r` and global minimization of
`enclosingObjective V hV` at `y₀` with optimal value `r`. -/
theorem isMinEnclosingBall_tconv_iff_enclosingObjective {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {y₀ : TropProjTorus e} {r : ℝ} :
    IsMinEnclosingBall (tconv V) y₀ r ↔
      r = enclosingObjective V hV y₀ ∧
        ∀ y : TropProjTorus e, enclosingObjective V hV y₀ ≤ enclosingObjective V hV y := by
  constructor
  · intro h
    have hr := (enclosingObjective_eq_of_isMinEnclosingBall hV h).symm
    rw [isMinEnclosingBall_iff] at h
    refine ⟨hr, fun y ↦ ?_⟩
    rw [← hr]
    exact h.2.2 y (enclosingObjective V hV y) (enclosingObjective_nonneg V hV y)
      ((tconv_subset_tropBall_iff_enclosingObjective_le hV).mpr le_rfl)
  · rintro ⟨rfl, hmin⟩
    rw [isMinEnclosingBall_iff]
    refine ⟨enclosingObjective_nonneg V hV y₀,
      (tconv_subset_tropBall_iff_enclosingObjective_le hV).mpr le_rfl, fun y _ _ hsub ↦ ?_⟩
    exact (hmin y).trans ((tconv_subset_tropBall_iff_enclosingObjective_le hV).mp hsub)

/-- Feasibility predicate for the minimum enclosing tropical ball linear program associated with an
indexed family of vertex representatives `v : ι → Fin e → ℝ` over `s : Finset ι`. -/
def IsMinBallLPFeasible {e : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin e → ℝ)
    (r : ℝ) (y₀ : Fin e → ℝ) : Prop :=
  (∀ i ∈ s, ∀ j k : Fin e, j ≠ k → v i j - y₀ j - v i k + y₀ k ≤ r) ∧ 0 ≤ r

theorem isMinBallLPFeasible_def {e : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin e → ℝ)
    (r : ℝ) (y₀ : Fin e → ℝ) :
    IsMinBallLPFeasible s v r y₀ ↔
      (∀ i ∈ s, ∀ j k : Fin e, j ≠ k → v i j - y₀ j - v i k + y₀ k ≤ r) ∧ 0 ≤ r := Iff.rfl

@[simp, grind =]
theorem isMinBallLPFeasible_iff {e : ℕ} {ι : Type*} {s : Finset ι} {v : ι → Fin e → ℝ}
    {r : ℝ} {y₀ : Fin e → ℝ} :
    IsMinBallLPFeasible s v r y₀ ↔
      (∀ i ∈ s, ∀ j k : Fin e, j ≠ k → v i j - y₀ j - v i k + y₀ k ≤ r) ∧ 0 ≤ r := Iff.rfl

/-- Shifting `y₀` by any scalar multiple of `allOnes e` preserves `IsMinBallLPFeasible`. -/
theorem isMinBallLPFeasible_add_smul_allOnes {e : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin e → ℝ) (r : ℝ) (y₀ : Fin e → ℝ) (c : ℝ) :
    IsMinBallLPFeasible s v r (y₀ + c • allOnes e) ↔ IsMinBallLPFeasible s v r y₀ := by
  simp only [isMinBallLPFeasible_iff, Pi.add_apply, smul_allOnes_apply]
  exact and_congr ⟨fun h i hi j k hjk ↦ by linarith [h i hi j k hjk],
    fun h i hi j k hjk ↦ by linarith [h i hi j k hjk]⟩ Iff.rfl

/-- When `2 ≤ e` and `s` is nonempty, the off-diagonal linear inequalities in `IsMinBallLPFeasible`
automatically imply `0 ≤ r`. -/
theorem nonneg_of_minBallLP_constraints {e : ℕ} (he : 2 ≤ e) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {v : ι → Fin e → ℝ} {r : ℝ} {y₀ : Fin e → ℝ}
    (h : ∀ i ∈ s, ∀ j k : Fin e, j ≠ k → v i j - y₀ j - v i k + y₀ k ≤ r) :
    0 ≤ r := by
  obtain ⟨i, hi⟩ := hs
  have hne : (⟨0, by omega⟩ : Fin e) ≠ ⟨1, by omega⟩ := fun heq ↦ by
    have hv : (0 : ℕ) = 1 := congr_arg Fin.val heq; omega
  linarith [h i hi ⟨0, by omega⟩ ⟨1, by omega⟩ hne, h i hi ⟨1, by omega⟩ ⟨0, by omega⟩ hne.symm]

/-- Equivalence of `IsMinBallLPFeasible` with the upper-triangular absolute-difference constraint
system `|v i j - y₀ j - v i k + y₀ k| ≤ r` for `j < k`. -/
theorem isMinBallLPFeasible_iff_abs_lt {e : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin e → ℝ) (r : ℝ) (y₀ : Fin e → ℝ) :
    IsMinBallLPFeasible s v r y₀ ↔
      (∀ i ∈ s, ∀ j k : Fin e, j < k → |v i j - y₀ j - v i k + y₀ k| ≤ r) ∧ 0 ≤ r := by
  rw [isMinBallLPFeasible_iff]
  refine and_congr ⟨fun h i hi j k hjk ↦ abs_le.mpr
    ⟨by linarith [h i hi k j (ne_of_gt hjk)], h i hi j k (ne_of_lt hjk)⟩,
    fun h i hi j k hjk ↦ ?_⟩ Iff.rfl
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (le_abs_self _).trans (h i hi j k hlt)
  · linarith [h i hi k j hgt, neg_le_abs (v i k - y₀ k - v i j + y₀ j)]

/-- For `2 ≤ e`, `(r, y₀)` is feasible for the minimum enclosing ball linear program if and only if
`0 ≤ r` and `tropBall (mkProj y₀) r` encloses `tconv (s.image fun i ↦ mkProj (v i))`. -/
theorem isMinBallLPFeasible_iff_tconv_subset_tropBall {e : ℕ} [NeZero e] (he : 2 ≤ e)
    [DecidableEq (TropProjTorus e)] {ι : Type*} (s : Finset ι) (v : ι → Fin e → ℝ)
    (r : ℝ) (y₀ : Fin e → ℝ) :
    IsMinBallLPFeasible s v r y₀ ↔
      0 ≤ r ∧ tconv (s.image fun i ↦ mkProj (v i)) ⊆ tropBall (mkProj y₀) r := by
  rw [isMinBallLPFeasible_iff, and_comm, tconv_subset_tropBall_iff, Finset.coe_image,
    Set.image_subset_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi j k hjk ↦ ?_⟩
  · rw [Set.mem_preimage, mem_tropBall_iff, tropDist_comm, tropDist_mkProj,
      rawTropDist_eq_sup_offDiag he, Finset.sup'_le_iff]
    exact fun p hp ↦ h i hi p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  · have hmem := h hi
    rw [Set.mem_preimage, mem_tropBall_iff, tropDist_comm, tropDist_mkProj,
      rawTropDist_eq_sup_offDiag he, Finset.sup'_le_iff] at hmem
    exact hmem (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)

/-- For `2 ≤ e`, `tropBall (mkProj y₀) r` is a minimum enclosing tropical ball of
`tconv (s.image fun i ↦ mkProj (v i))` if and only if `(r, y₀)` is an optimal solution of the
minimum enclosing ball linear program. -/
theorem isMinEnclosingBall_iff_isMinBallLPOptimal {e : ℕ} [NeZero e] (he : 2 ≤ e)
    [DecidableEq (TropProjTorus e)] {ι : Type*} (s : Finset ι) (v : ι → Fin e → ℝ)
    (r : ℝ) (y₀ : Fin e → ℝ) :
    IsMinEnclosingBall (tconv (s.image fun i ↦ mkProj (v i))) (mkProj y₀) r ↔
      IsMinBallLPFeasible s v r y₀ ∧
        ∀ (r' : ℝ) (y₀' : Fin e → ℝ), IsMinBallLPFeasible s v r' y₀' → r ≤ r' := by
  rw [isMinEnclosingBall_iff, isMinBallLPFeasible_iff_tconv_subset_tropBall he]
  constructor
  · rintro ⟨hr, hsub, hmin⟩
    refine ⟨⟨hr, hsub⟩, fun r' y₀' hfeas' ↦ ?_⟩
    rw [isMinBallLPFeasible_iff_tconv_subset_tropBall he] at hfeas'
    exact hmin (mkProj y₀') r' hfeas'.1 hfeas'.2
  · rintro ⟨⟨hr, hsub⟩, hmin⟩
    refine ⟨hr, hsub, fun y r' hr' hsub' ↦ ?_⟩
    obtain ⟨y₀', rfl⟩ := mkProj_surjective y
    exact hmin r' y₀' ((isMinBallLPFeasible_iff_tconv_subset_tropBall he s v r' y₀').mpr
      ⟨hr', hsub'⟩)

/-! ### 2. Existence, Uniqueness of Radius, and `minEnclosingRadius` -/

/-- Every nonempty subset `P ⊆ TropProjTorus e` contained in some tropical ball admits a minimum
enclosing tropical ball. -/
theorem exists_isMinEnclosingBall_of_subset_tropBall {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : P.Nonempty)
    {x₀ : TropProjTorus e} {R : ℝ} (hsub : P ⊆ tropBall x₀ R) :
    ∃ (y₀ : TropProjTorus e) (r : ℝ), IsMinEnclosingBall P y₀ r := by
  obtain ⟨p₀, hp₀⟩ := hP
  have hbdd : ∀ y : TropProjTorus e, BddAbove ((fun p ↦ tropDist y p) '' P) := fun y ↦ by
    refine ⟨tropDist y x₀ + R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith [mem_tropBall_iff.mp (hsub hp), tropDist_triangle y x₀ p]
  let obj : TropProjTorus e → ℝ := fun y ↦ sSup ((fun p ↦ tropDist y p) '' P)
  have hobj_nonneg : ∀ y, 0 ≤ obj y := fun y ↦
    (tropDist_nonneg y p₀).trans (le_csSup (hbdd y) ⟨p₀, hp₀, rfl⟩)
  have hobj_le_iff : ∀ (y : TropProjTorus e) (r' : ℝ), P ⊆ tropBall y r' ↔ obj y ≤ r' := by
    intro y r'
    rw [show obj y ≤ r' ↔ ∀ d ∈ (fun p ↦ tropDist y p) '' P, d ≤ r' from
      csSup_le_iff (hbdd y) ⟨tropDist y p₀, p₀, hp₀, rfl⟩]
    constructor
    · rintro h _ ⟨p, hp, rfl⟩; exact mem_tropBall_iff.mp (h hp)
    · intro h p hp; exact mem_tropBall_iff.mpr (h (tropDist y p) ⟨p, hp, rfl⟩)
  have hobj_lip : ∀ y₁ y₂ : TropProjTorus e, |obj y₁ - obj y₂| ≤ tropDist y₁ y₂ := by
    have one_side : ∀ a b : TropProjTorus e, obj a - obj b ≤ tropDist a b := fun a b ↦ by
      rw [sub_le_iff_le_add']
      refine csSup_le ⟨tropDist a p₀, p₀, hp₀, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hbp : tropDist b p ≤ obj b := le_csSup (hbdd b) ⟨p, hp, rfl⟩
      linarith [tropDist_triangle a b p]
    exact fun y₁ y₂ ↦ abs_sub_le_iff.mpr ⟨one_side y₁ y₂, by
      rw [tropDist_comm]; exact one_side y₂ y₁⟩
  have hobj_cont : Continuous obj := by
    rw [continuous_iff_continuousAt]; intro y
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hd_cont : ContinuousAt (fun z ↦ tropDist y z) y :=
      (continuous_tropDist.comp (continuous_const.prodMk continuous_id)).continuousAt
    have h0 : tropDist y y < ε := by simpa using hε
    refine (hd_cont.eventually (isOpen_Iio.mem_nhds h0)).mono fun z hz ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (hobj_lip y z).trans_lt hz
  let R₀ : ℝ := obj p₀
  have hp₀_mem : p₀ ∈ tropBall p₀ R₀ := center_mem_tropBall p₀ (hobj_nonneg p₀)
  obtain ⟨y₀, _, hy₀_min⟩ :=
    (isCompact_tropBall p₀ R₀).exists_isMinOn ⟨p₀, hp₀_mem⟩ hobj_cont.continuousOn
  refine ⟨y₀, obj y₀, ?_⟩
  rw [isMinEnclosingBall_iff]
  refine ⟨hobj_nonneg y₀, (hobj_le_iff y₀ (obj y₀)).mpr le_rfl, fun y r' _ hyr' ↦ ?_⟩
  have hy_ge : obj y₀ ≤ obj y := by
    by_cases hy_ball : y ∈ tropBall p₀ R₀
    · exact hy₀_min hy_ball
    · have hlt : R₀ < tropDist p₀ y := not_le.mp (hy_ball ∘ mem_tropBall_iff.mpr)
      have hy₀_le_R₀ : obj y₀ ≤ R₀ := hy₀_min hp₀_mem
      have hyp₀ : tropDist p₀ y ≤ obj y := by
        rw [tropDist_comm]; exact le_csSup (hbdd y) ⟨p₀, hp₀, rfl⟩
      linarith
  exact hy_ge.trans ((hobj_le_iff y r').mp hyr')

/-- Every nonempty compact subset `P ⊆ TropProjTorus e` admits a minimum enclosing tropical
ball. -/
theorem exists_isMinEnclosingBall_of_isCompact {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : P.Nonempty) (hK : IsCompact P) :
    ∃ (y₀ : TropProjTorus e) (r : ℝ), IsMinEnclosingBall P y₀ r := by
  obtain ⟨p₀, hp₀⟩ := hP
  have hcont : Continuous (fun y : TropProjTorus e ↦ tropDist p₀ y) :=
    continuous_tropDist.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R, hR⟩ := (hK.image hcont).bddAbove
  exact exists_isMinEnclosingBall_of_subset_tropBall ⟨p₀, hp₀⟩ (x₀ := p₀) (R := R)
    fun p hp ↦ mem_tropBall_iff.mpr (hR ⟨p, hp, rfl⟩)

/-- Every tropical polytope `tconv V` generated by a nonempty finite set `V` admits a minimum
enclosing tropical ball. -/
theorem exists_isMinEnclosingBall_tconv {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) :
    ∃ (y₀ : TropProjTorus e) (r : ℝ), IsMinEnclosingBall (tconv V) y₀ r :=
  exists_isMinEnclosingBall_of_isCompact ⟨hV.choose, mem_tconv_of_mem hV.choose_spec⟩
    (isCompact_tconv V)

/-- Every `IsTropicalPolytope P` in `TropProjTorus e` admits a minimum enclosing tropical ball. -/
theorem IsTropicalPolytope.exists_isMinEnclosingBall {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : IsTropicalPolytope P) :
    ∃ (y₀ : TropProjTorus e) (r : ℝ), IsMinEnclosingBall P y₀ r := by
  obtain ⟨V, hV, rfl⟩ := hP; exact exists_isMinEnclosingBall_tconv hV

/-- Existence of an optimal solution `(r, y₀)` with normalized zeroth coordinate `y₀ 0 = 0` for the
minimum enclosing tropical ball linear program when `2 ≤ e` and `s` is nonempty. -/
theorem exists_isMinBallLPOptimal {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (v : ι → Fin e → ℝ) :
    ∃ (r : ℝ) (y₀ : Fin e → ℝ),
      y₀ 0 = 0 ∧ IsMinBallLPFeasible s v r y₀ ∧
        ∀ (r' : ℝ) (y₀' : Fin e → ℝ), IsMinBallLPFeasible s v r' y₀' → r ≤ r' := by
  classical
  obtain ⟨c, r, hc⟩ := exists_isMinEnclosingBall_tconv (hs.image fun i ↦ mkProj (v i))
  refine ⟨r, normVec c, normVec_zero_apply c, ?_⟩
  rwa [← isMinEnclosingBall_iff_isMinBallLPOptimal he, mkProj_normVec]

/-- Uniqueness of the radius of a minimum enclosing tropical ball of `P`. -/
theorem IsMinEnclosingBall.radius_unique {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    {y₁ y₂ : TropProjTorus e} {r₁ r₂ : ℝ}
    (h₁ : IsMinEnclosingBall P y₁ r₁) (h₂ : IsMinEnclosingBall P y₂ r₂) :
    r₁ = r₂ := by
  rw [isMinEnclosingBall_iff] at h₁ h₂
  exact le_antisymm (h₁.2.2 y₂ r₂ h₂.1 h₂.2.1) (h₂.2.2 y₁ r₁ h₁.1 h₁.2.1)

/-- The minimum enclosing tropical ball radius of a subset `P ⊆ TropProjTorus e`, defined as the
infimum of all nonnegative radii `r` for which some closed tropical ball of radius `r` contains
`P`. -/
noncomputable def minEnclosingRadius {e : ℕ} [NeZero e] (P : Set (TropProjTorus e)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ y₀, P ⊆ tropBall y₀ r}

theorem minEnclosingRadius_def {e : ℕ} [NeZero e] (P : Set (TropProjTorus e)) :
    minEnclosingRadius P = sInf {r : ℝ | 0 ≤ r ∧ ∃ y₀, P ⊆ tropBall y₀ r} := rfl

/-- Nonnegativity of `minEnclosingRadius P` for every subset `P ⊆ TropProjTorus e`. -/
theorem minEnclosingRadius_nonneg {e : ℕ} [NeZero e] (P : Set (TropProjTorus e)) :
    0 ≤ minEnclosingRadius P :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- If `IsMinEnclosingBall P y₀ r`, then `r` is the least element of the set of enclosing tropical
ball radii of `P`. -/
theorem IsMinEnclosingBall.isLeast_enclosingRadius {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ}
    (h : IsMinEnclosingBall P y₀ r) :
    IsLeast {r' : ℝ | 0 ≤ r' ∧ ∃ y, P ⊆ tropBall y r'} r := by
  rw [isMinEnclosingBall_iff] at h
  exact ⟨⟨h.1, y₀, h.2.1⟩, fun r' ⟨hr', y, hy⟩ ↦ h.2.2 y r' hr' hy⟩

/-- Every minimum enclosing tropical ball of `P` has radius equal to `minEnclosingRadius P`. -/
theorem IsMinEnclosingBall.eq_minEnclosingRadius {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ}
    (h : IsMinEnclosingBall P y₀ r) :
    r = minEnclosingRadius P :=
  h.isLeast_enclosingRadius.csInf_eq.symm

/-- Monotonicity of `minEnclosingRadius` under set inclusion when the larger set is contained in at
least one tropical ball. -/
theorem minEnclosingRadius_mono {e : ℕ} [NeZero e]
    {P₁ P₂ : Set (TropProjTorus e)} (hsub : P₁ ⊆ P₂)
    (hbdd : ∃ (y₀ : TropProjTorus e) (r : ℝ), 0 ≤ r ∧ P₂ ⊆ tropBall y₀ r) :
    minEnclosingRadius P₁ ≤ minEnclosingRadius P₂ := by
  obtain ⟨y₀, r, hr, hP₂⟩ := hbdd
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ⟨r, hr, y₀, hP₂⟩ fun _ ⟨hr', y, hy⟩ ↦
    ⟨hr', y, hsub.trans hy⟩

/-- Monotonicity of `minEnclosingRadius` across finite subsets generating tropical polytopes. -/
theorem minEnclosingRadius_tconv_mono {e : ℕ} [NeZero e]
    {V₁ V₂ : Finset (TropProjTorus e)} (hsub : V₁ ⊆ V₂) :
    minEnclosingRadius (tconv V₁) ≤ minEnclosingRadius (tconv V₂) := by
  rcases V₂.eq_empty_or_nonempty with rfl | hV₂
  · rw [Finset.subset_empty.mp hsub]
  · obtain ⟨y₀, r, hmin⟩ := exists_isMinEnclosingBall_tconv hV₂
    rw [isMinEnclosingBall_iff] at hmin
    exact minEnclosingRadius_mono (tconv_mono hsub) ⟨y₀, r, hmin.1, hmin.2.1⟩

/-- A singleton `{x₀}` has minimum enclosing tropical ball `tropBall x₀ 0` of radius `0`. -/
theorem isMinEnclosingBall_singleton {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) :
    IsMinEnclosingBall ({x₀} : Set (TropProjTorus e)) x₀ 0 := by
  rw [isMinEnclosingBall_iff]
  exact ⟨le_rfl, Set.singleton_subset_iff.mpr (center_mem_tropBall x₀ le_rfl),
    fun _ _ hr' _ ↦ hr'⟩

@[simp]
theorem minEnclosingRadius_singleton {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) :
    minEnclosingRadius ({x₀} : Set (TropProjTorus e)) = 0 :=
  (isMinEnclosingBall_singleton x₀).eq_minEnclosingRadius.symm

/-- For `2 ≤ e` and `0 ≤ l`, `tropBall x₀ l` is its own minimum enclosing tropical ball. -/
theorem isMinEnclosingBall_tropBall {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    IsMinEnclosingBall (tropBall x₀ l) x₀ l := by
  rw [isMinEnclosingBall_iff]
  refine ⟨hl, Set.Subset.rfl, fun y r' _ hsub ↦ ?_⟩
  let u₁ : Fin e → ℝ := fun k ↦ normVec x₀ k + if k = 0 then l else 0
  let u₂ : Fin e → ℝ := fun k ↦ normVec x₀ k - if k = 0 then l else 0
  have hu₁ : mkProj u₁ ∈ tropBall x₀ l := by
    rw [mem_tropBall_iff, ← mkProj_normVec x₀, tropDist_mkProj, rawTropDist_le_iff]
    intro i j; dsimp [u₁]; split_ifs <;> linarith
  have hu₂ : mkProj u₂ ∈ tropBall x₀ l := by
    rw [mem_tropBall_iff, ← mkProj_normVec x₀, tropDist_mkProj, rawTropDist_le_iff]
    intro i j; dsimp [u₂]; split_ifs <;> linarith
  have hk₁_ne : (⟨1, by omega⟩ : Fin e) ≠ 0 := fun h ↦ by
    have hv : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  have hu₁0 : u₁ 0 = normVec x₀ 0 + l := by simp [u₁]
  have hu₂0 : u₂ 0 = normVec x₀ 0 - l := by simp [u₂]
  have hu₁1 : u₁ ⟨1, by omega⟩ = normVec x₀ ⟨1, by omega⟩ := by simp [u₁, hk₁_ne]
  have hu₂1 : u₂ ⟨1, by omega⟩ = normVec x₀ ⟨1, by omega⟩ := by simp [u₂, hk₁_ne]
  have h2l : 2 * l ≤ tropDist (mkProj u₁) (mkProj u₂) := by
    rw [tropDist_mkProj]
    linarith [coord_diff_le_rawTropDist u₁ u₂ 0 ⟨1, by omega⟩]
  have hy₁ : tropDist y (mkProj u₁) ≤ r' := mem_tropBall_iff.mp (hsub hu₁)
  have hy₂ : tropDist y (mkProj u₂) ≤ r' := mem_tropBall_iff.mp (hsub hu₂)
  have htri : tropDist (mkProj u₁) (mkProj u₂) ≤
      tropDist y (mkProj u₁) + tropDist y (mkProj u₂) := by
    rw [tropDist_comm y (mkProj u₁)]; exact tropDist_triangle (mkProj u₁) y (mkProj u₂)
  linarith

/-- For `2 ≤ e` and `0 ≤ l`, the minimum enclosing radius of `tropBall x₀ l` equals `l`. -/
theorem minEnclosingRadius_tropBall {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    minEnclosingRadius (tropBall x₀ l) = l :=
  (isMinEnclosingBall_tropBall he x₀ hl).eq_minEnclosingRadius.symm

/-! ### 3. Half-Diameter Lower Bound and Concrete Tropical Polytope Benchmarks -/

/-- Any two points contained in a closed tropical ball of radius `r` have half-distance at most
`r`. -/
theorem half_tropDist_le_of_subset_tropBall {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ}
    (hsub : P ⊆ tropBall y₀ r) {u v : TropProjTorus e} (hu : u ∈ P) (hv : v ∈ P) :
    tropDist u v / 2 ≤ r := by
  have htri : tropDist u v ≤ tropDist y₀ u + tropDist y₀ v := by
    rw [tropDist_comm y₀ u]; exact tropDist_triangle u y₀ v
  linarith [mem_tropBall_iff.mp (hsub hu), mem_tropBall_iff.mp (hsub hv)]

/-- Pairwise half-distance lower bound for vertices of a tropical polytope `tconv V` with respect
to any minimum enclosing tropical ball `(y₀, r)`. -/
theorem half_tropDist_le_of_isMinEnclosingBall {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ}
    (h : IsMinEnclosingBall (tconv V) y₀ r) {u v : TropProjTorus e}
    (hu : u ∈ V) (hv : v ∈ V) :
    tropDist u v / 2 ≤ r := by
  rw [isMinEnclosingBall_iff] at h
  exact half_tropDist_le_of_subset_tropBall h.2.1 (mem_tconv_of_mem hu) (mem_tconv_of_mem hv)

/-- Half-diameter lower bound for the radius `r` of a minimum enclosing tropical ball of a tropical
polytope `tconv V`: $\max_{u, v \in V} d_{\mathrm{tr}}(u, v) / 2 \le r$. -/
theorem half_sup_tropDist_le_of_isMinEnclosingBall {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {y₀ : TropProjTorus e} {r : ℝ}
    (h : IsMinEnclosingBall (tconv V) y₀ r) :
    (V ×ˢ V).sup' (hV.product hV) (fun p ↦ tropDist p.1 p.2 / 2) ≤ r := by
  rw [Finset.sup'_le_iff]
  exact fun p hp ↦ half_tropDist_le_of_isMinEnclosingBall h
    (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2

/-- Half-diameter lower bound phrased directly in terms of `minEnclosingRadius (tconv V)`. -/
theorem half_sup_tropDist_le_minEnclosingRadius {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) :
    (V ×ˢ V).sup' (hV.product hV) (fun p ↦ tropDist p.1 p.2 / 2) ≤
      minEnclosingRadius (tconv V) := by
  obtain ⟨y₀, r, h⟩ := exists_isMinEnclosingBall_tconv hV
  rw [← h.eq_minEnclosingRadius]
  exact half_sup_tropDist_le_of_isMinEnclosingBall hV h

/-- Sufficient optimality criterion: if `tropDist y₀ v ≤ r` for every `v ∈ V` and some pair of
vertices `u₀, v₀ ∈ V` attains `tropDist u₀ v₀ = 2 * r`, then `tropBall y₀ r` is a minimum
enclosing tropical ball of `tconv V`. -/
theorem isMinEnclosingBall_of_enclosing_of_exists_pair {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {y₀ : TropProjTorus e} {r : ℝ}
    (henc : ∀ v ∈ V, tropDist y₀ v ≤ r)
    {u₀ v₀ : TropProjTorus e} (hu₀ : u₀ ∈ V) (hv₀ : v₀ ∈ V)
    (hpair : tropDist u₀ v₀ = 2 * r) :
    IsMinEnclosingBall (tconv V) y₀ r := by
  rw [isMinEnclosingBall_iff]
  refine ⟨by linarith [tropDist_nonneg u₀ v₀],
    tconv_subset_tropBall_iff.mpr fun v hv ↦ mem_tropBall_iff.mpr (henc v hv),
    fun _ r' _ hsub ↦ ?_⟩
  linarith [half_tropDist_le_of_subset_tropBall hsub (mem_tconv_of_mem hu₀) (mem_tconv_of_mem hv₀)]

/-- Under the hypotheses of `isMinEnclosingBall_of_enclosing_of_exists_pair`, the maximum pairwise
tropical distance among vertices of `V` equals `2 * r`. -/
theorem sup_tropDist_eq_two_mul_of_enclosing_of_exists_pair {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {y₀ : TropProjTorus e} {r : ℝ}
    (henc : ∀ v ∈ V, tropDist y₀ v ≤ r)
    {u₀ v₀ : TropProjTorus e} (hu₀ : u₀ ∈ V) (hv₀ : v₀ ∈ V)
    (hpair : tropDist u₀ v₀ = 2 * r) :
    (V ×ˢ V).sup' (hV.product hV) (fun p ↦ tropDist p.1 p.2) = 2 * r := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p hp; rw [Finset.mem_product] at hp
    have htri : tropDist p.1 p.2 ≤ tropDist y₀ p.1 + tropDist y₀ p.2 := by
      rw [tropDist_comm y₀ p.1]; exact tropDist_triangle p.1 y₀ p.2
    linarith [henc p.1 hp.1, henc p.2 hp.2]
  · have hle := Finset.le_sup' (fun p : TropProjTorus e × TropProjTorus e ↦ tropDist p.1 p.2)
      (Finset.mem_product.mpr ⟨hu₀, hv₀⟩ : (u₀, v₀) ∈ V ×ˢ V)
    linarith

private lemma rawTropDist_fin3 (v w : Fin 3 → ℝ) :
    rawTropDist v w = max (v 0 - w 0) (max (v 1 - w 1) (v 2 - w 2)) -
      min (v 0 - w 0) (min (v 1 - w 1) (v 2 - w 2)) := by
  rw [rawTropDist_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ v i - w i) =
      max (v 0 - w 0) (max (v 1 - w 1) (v 2 - w 2)) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
      fin_cases i
      exacts [le_max_left _ _, le_max_of_le_right (le_max_left _ _),
        le_max_of_le_right (le_max_right _ _)])
      (max_le (Finset.le_sup' (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 0))
        (max_le (Finset.le_sup' (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 1))
          (Finset.le_sup' (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 2))))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 ↦ v i - w i) =
      min (v 0 - w 0) (min (v 1 - w 1) (v 2 - w 2)) :=
    le_antisymm (le_min (Finset.inf'_le (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 0))
        (le_min (Finset.inf'_le (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 1))
          (Finset.inf'_le (fun i : Fin 3 ↦ v i - w i) (Finset.mem_univ 2))))
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i
        exacts [min_le_left _ _, min_le_of_right_le (min_le_left _ _),
          min_le_of_right_le (min_le_right _ _)])
  rw [hsup, hinf]

private lemma rawTropDist_fin4 (v w : Fin 4 → ℝ) :
    rawTropDist v w = max (v 0 - w 0) (max (v 1 - w 1) (max (v 2 - w 2) (v 3 - w 3))) -
      min (v 0 - w 0) (min (v 1 - w 1) (min (v 2 - w 2) (v 3 - w 3))) := by
  rw [rawTropDist_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ v i - w i) =
      max (v 0 - w 0) (max (v 1 - w 1) (max (v 2 - w 2) (v 3 - w 3))) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
      fin_cases i
      exacts [le_max_left _ _, le_max_of_le_right (le_max_left _ _),
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
        le_max_of_le_right (le_max_of_le_right (le_max_right _ _))])
      (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 0))
        (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 1))
          (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 2))
            (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 3)))))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ v i - w i) =
      min (v 0 - w 0) (min (v 1 - w 1) (min (v 2 - w 2) (v 3 - w 3))) :=
    le_antisymm (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 0))
        (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 1))
          (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 2))
            (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 3)))))
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i
        exacts [min_le_left _ _, min_le_of_right_le (min_le_left _ _),
          min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
          min_le_of_right_le (min_le_of_right_le (min_le_right _ _))])
  rw [hsup, hinf]

/-- Vertex set `{(0, 0, 0), (0, 1, 0), (0, 0, 1)}` in `TropProjTorus 3`. -/
noncomputable def unitTriangleVertices : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, 0, 0], mkProj ![0, 1, 0], mkProj ![0, 0, 1]}

private lemma mem_unitTriangleVertices_iff {v : TropProjTorus 3} :
    v ∈ unitTriangleVertices ↔
      v = mkProj ![0, 0, 0] ∨ v = mkProj ![0, 1, 0] ∨ v = mkProj ![0, 0, 1] := by
  classical simp [unitTriangleVertices]

theorem unitTriangleVertices_nonempty :
    unitTriangleVertices.Nonempty :=
  ⟨mkProj ![0, 0, 0], mem_unitTriangleVertices_iff.mpr (Or.inl rfl)⟩

/-- For `unitTriangleVertices = {(0, 0, 0), (0, 1, 0), (0, 0, 1)}` in `TropProjTorus 3`,
`tropBall (mkProj ![0, 0, 0]) 1` is a minimum enclosing tropical ball and the maximum pairwise
vertex distance is `2` (attained between `(0, 1, 0)` and `(0, 0, 1)`). -/
theorem isMinEnclosingBall_tconv_unitTriangleVertices :
    tropDist (mkProj ![0, 1, 0]) (mkProj ![0, 0, 1]) = 2 ∧
      (unitTriangleVertices ×ˢ unitTriangleVertices).sup'
        (unitTriangleVertices_nonempty.product unitTriangleVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2) = 2 ∧
      IsMinEnclosingBall (tconv unitTriangleVertices) (mkProj ![0, 0, 0]) 1 ∧
      minEnclosingRadius (tconv unitTriangleVertices) = 1 := by
  have hpair : tropDist (mkProj (![0, 1, 0] : Fin 3 → ℝ)) (mkProj ![0, 0, 1]) = 2 := by
    rw [tropDist_mkProj, rawTropDist_fin3]; norm_num
  have henc : ∀ v ∈ unitTriangleVertices, tropDist (mkProj ![0, 0, 0]) v ≤ 1 := by
    intro v hv; rw [mem_unitTriangleVertices_iff] at hv
    rcases hv with rfl | rfl | rfl <;> (rw [tropDist_mkProj, rawTropDist_fin3]; norm_num)
  have hu := mem_unitTriangleVertices_iff.mpr (Or.inr (Or.inl rfl))
  have hv := mem_unitTriangleVertices_iff.mpr (Or.inr (Or.inr rfl))
  have hmin := isMinEnclosingBall_of_enclosing_of_exists_pair henc hu hv (r := 1) (by linarith)
  have hdiam := sup_tropDist_eq_two_mul_of_enclosing_of_exists_pair
    unitTriangleVertices_nonempty henc hu hv (r := 1) (by linarith)
  exact ⟨hpair, by linarith, hmin, hmin.eq_minEnclosingRadius.symm⟩

/-- Vertex set `{(0, 0, 0), (0, 2, 5), (0, 3, 1)}` in `TropProjTorus 3`. -/
noncomputable def skewTriangleVertices : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, 0, 0], mkProj ![0, 2, 5], mkProj ![0, 3, 1]}

private lemma mem_skewTriangleVertices_iff {v : TropProjTorus 3} :
    v ∈ skewTriangleVertices ↔
      v = mkProj ![0, 0, 0] ∨ v = mkProj ![0, 2, 5] ∨ v = mkProj ![0, 3, 1] := by
  classical simp [skewTriangleVertices]

theorem skewTriangleVertices_nonempty :
    skewTriangleVertices.Nonempty :=
  ⟨mkProj ![0, 0, 0], mem_skewTriangleVertices_iff.mpr (Or.inl rfl)⟩

/-- For `skewTriangleVertices = {(0, 0, 0), (0, 2, 5), (0, 3, 1)}` in `TropProjTorus 3`,
the maximum pairwise vertex distance is `5` and `tropBall (mkProj ![0, 2, 5 / 2]) (5 / 2)` is a
minimum enclosing tropical ball attaining the half-diameter bound `5 / 2`. -/
theorem isMinEnclosingBall_tconv_skewTriangleVertices :
    tropDist (mkProj ![0, 0, 0]) (mkProj ![0, 2, 5]) = 5 ∧
      tropDist (mkProj ![0, 3, 1]) (mkProj ![0, 2, 5]) = 5 ∧
      (skewTriangleVertices ×ˢ skewTriangleVertices).sup'
        (skewTriangleVertices_nonempty.product skewTriangleVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2) = 5 ∧
      IsMinEnclosingBall (tconv skewTriangleVertices) (mkProj ![0, 2, 5 / 2]) (5 / 2) ∧
      minEnclosingRadius (tconv skewTriangleVertices) = 5 / 2 := by
  have hp1 : tropDist (mkProj (![0, 0, 0] : Fin 3 → ℝ)) (mkProj ![0, 2, 5]) = 5 := by
    rw [tropDist_mkProj, rawTropDist_fin3]; norm_num
  have hp2 : tropDist (mkProj (![0, 3, 1] : Fin 3 → ℝ)) (mkProj ![0, 2, 5]) = 5 := by
    rw [tropDist_mkProj, rawTropDist_fin3]; norm_num
  have henc : ∀ v ∈ skewTriangleVertices, tropDist (mkProj ![0, 2, 5 / 2]) v ≤ 5 / 2 := by
    intro v hv; rw [mem_skewTriangleVertices_iff] at hv
    rcases hv with rfl | rfl | rfl <;> (rw [tropDist_mkProj, rawTropDist_fin3]; norm_num)
  have hu := mem_skewTriangleVertices_iff.mpr (Or.inl rfl)
  have hv := mem_skewTriangleVertices_iff.mpr (Or.inr (Or.inl rfl))
  have hmin := isMinEnclosingBall_of_enclosing_of_exists_pair henc hu hv (r := 5 / 2) (by linarith)
  have hdiam := sup_tropDist_eq_two_mul_of_enclosing_of_exists_pair
    skewTriangleVertices_nonempty henc hu hv (r := 5 / 2) (by linarith)
  exact ⟨hp1, hp2, by linarith, hmin, hmin.eq_minEnclosingRadius.symm⟩

/-- Vertex set `{(0, -2, 3), (0, -2, 5), (0, 2, 2), (0, 1, 0)}` in `TropProjTorus 3`, matching the
distance witness `d_tr((0, -2, 5), (0, 1, 0)) = 8` and minimum enclosing radius `4`. -/
noncomputable def planarQuadVertices : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, -2, 3], mkProj ![0, -2, 5], mkProj ![0, 2, 2], mkProj ![0, 1, 0]}

@[simp]
theorem mem_planarQuadVertices_iff {v : TropProjTorus 3} :
    v ∈ planarQuadVertices ↔ v = mkProj ![0, -2, 3] ∨ v = mkProj ![0, -2, 5] ∨
      v = mkProj ![0, 2, 2] ∨ v = mkProj ![0, 1, 0] := by
  classical simp [planarQuadVertices]

theorem planarQuadVertices_nonempty : planarQuadVertices.Nonempty :=
  ⟨mkProj ![0, -2, 3], mem_planarQuadVertices_iff.mpr (Or.inl rfl)⟩

/-- For `planarQuadVertices = {(0, -2, 3), (0, -2, 5), (0, 2, 2), (0, 1, 0)}` in
`TropProjTorus 3`, the maximum pairwise vertex distance is `8` and
`tropBall (mkProj ![0, 0, 3]) 4` is a minimum enclosing tropical ball of radius `4`. -/
theorem isMinEnclosingBall_tconv_planarQuadVertices :
    tropDist (mkProj ![0, -2, 5]) (mkProj ![0, 1, 0]) = 8 ∧
      (planarQuadVertices ×ˢ planarQuadVertices).sup'
        (planarQuadVertices_nonempty.product planarQuadVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2) = 8 ∧
      IsMinEnclosingBall (tconv planarQuadVertices) (mkProj ![0, 0, 3]) 4 ∧
      minEnclosingRadius (tconv planarQuadVertices) = 4 := by
  have hpair : tropDist (mkProj (![0, -2, 5] : Fin 3 → ℝ)) (mkProj ![0, 1, 0]) = 8 := by
    rw [tropDist_mkProj, rawTropDist_fin3]; norm_num
  have henc : ∀ v ∈ planarQuadVertices, tropDist (mkProj ![0, 0, 3]) v ≤ 4 := by
    intro v hv; rw [mem_planarQuadVertices_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (rw [tropDist_mkProj, rawTropDist_fin3]; norm_num)
  have hu := mem_planarQuadVertices_iff.mpr (Or.inr (Or.inl rfl))
  have hv := mem_planarQuadVertices_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hmin := isMinEnclosingBall_of_enclosing_of_exists_pair henc hu hv (r := 4) (by linarith)
  have hdiam := sup_tropDist_eq_two_mul_of_enclosing_of_exists_pair
    planarQuadVertices_nonempty henc hu hv (r := 4) (by linarith)
  exact ⟨hpair, by linarith, hmin, hmin.eq_minEnclosingRadius.symm⟩

/-- Vertex set `{(0, -2, 3), (0, -2, 5), (0, 2, 2), (0, 1, 1)}` in `TropProjTorus 3` with the
literally printed fourth generator `(0, 1, 1)`. -/
noncomputable def planarQuadPrintedVertices :
    Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, -2, 3], mkProj ![0, -2, 5], mkProj ![0, 2, 2], mkProj ![0, 1, 1]}

private lemma mem_planarQuadPrintedVertices_iff
    {v : TropProjTorus 3} :
    v ∈ planarQuadPrintedVertices ↔ v = mkProj ![0, -2, 3] ∨ v = mkProj ![0, -2, 5] ∨
      v = mkProj ![0, 2, 2] ∨ v = mkProj ![0, 1, 1] := by
  classical simp [planarQuadPrintedVertices]

theorem planarQuadPrintedVertices_nonempty :
    planarQuadPrintedVertices.Nonempty :=
  ⟨mkProj ![0, -2, 3], mem_planarQuadPrintedVertices_iff.mpr (Or.inl rfl)⟩

/-- For `planarQuadPrintedVertices = {(0, -2, 3), (0, -2, 5), (0, 2, 2), (0, 1, 1)}` in
`TropProjTorus 3`, the maximum pairwise vertex distance is `7` and
`tropBall (mkProj ![0, 0, 7 / 2]) (7 / 2)` is a minimum enclosing tropical ball of radius
`7 / 2`. -/
theorem isMinEnclosingBall_tconv_planarQuadPrintedVertices :
    tropDist (mkProj ![0, -2, 5]) (mkProj ![0, 1, 1]) = 7 ∧
      (planarQuadPrintedVertices ×ˢ planarQuadPrintedVertices).sup'
        (planarQuadPrintedVertices_nonempty.product planarQuadPrintedVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2) = 7 ∧
      IsMinEnclosingBall (tconv planarQuadPrintedVertices) (mkProj ![0, 0, 7 / 2]) (7 / 2) ∧
      minEnclosingRadius (tconv planarQuadPrintedVertices) = 7 / 2 := by
  have hpair : tropDist (mkProj (![0, -2, 5] : Fin 3 → ℝ)) (mkProj ![0, 1, 1]) = 7 := by
    rw [tropDist_mkProj, rawTropDist_fin3]; norm_num
  have henc : ∀ v ∈ planarQuadPrintedVertices, tropDist (mkProj ![0, 0, 7 / 2]) v ≤ 7 / 2 := by
    intro v hv; rw [mem_planarQuadPrintedVertices_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (rw [tropDist_mkProj, rawTropDist_fin3]; norm_num)
  have hu := mem_planarQuadPrintedVertices_iff.mpr (Or.inr (Or.inl rfl))
  have hv := mem_planarQuadPrintedVertices_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hmin := isMinEnclosingBall_of_enclosing_of_exists_pair henc hu hv (r := 7 / 2) (by linarith)
  have hdiam := sup_tropDist_eq_two_mul_of_enclosing_of_exists_pair
    planarQuadPrintedVertices_nonempty henc hu hv (r := 7 / 2) (by linarith)
  exact ⟨hpair, by linarith, hmin, hmin.eq_minEnclosingRadius.symm⟩

/-- Discrepancy witness: for `planarQuadPrintedVertices`, the minimum enclosing radius is strictly
less than `4`. -/
theorem minEnclosingRadius_planarQuadPrintedVertices_lt_four :
    minEnclosingRadius (tconv planarQuadPrintedVertices) < 4 := by
  rw [isMinEnclosingBall_tconv_planarQuadPrintedVertices.2.2.2]; norm_num

/-- Four-vertex set `{(0, 0, 0, 0), (0, 2, 5, 0), (0, 3, 1, 0), (0, 2, 5, 5)}` in
`TropProjTorus 4` demonstrating strict inequality between the half-diameter lower bound and the
minimum enclosing tropical ball radius. -/
noncomputable def spatialQuadVertices : Finset (TropProjTorus 4) := by
  classical exact
    {mkProj ![0, 0, 0, 0], mkProj ![0, 2, 5, 0], mkProj ![0, 3, 1, 0], mkProj ![0, 2, 5, 5]}

private lemma mem_spatialQuadVertices_iff {v : TropProjTorus 4} :
    v ∈ spatialQuadVertices ↔ v = mkProj ![0, 0, 0, 0] ∨ v = mkProj ![0, 2, 5, 0] ∨
      v = mkProj ![0, 3, 1, 0] ∨ v = mkProj ![0, 2, 5, 5] := by
  classical simp [spatialQuadVertices]

theorem spatialQuadVertices_nonempty :
    spatialQuadVertices.Nonempty :=
  ⟨mkProj ![0, 0, 0, 0], mem_spatialQuadVertices_iff.mpr (Or.inl rfl)⟩

/-- Maximum pairwise tropical distance on `spatialQuadVertices` equals `6`, attained between
`(0, 3, 1, 0)` and `(0, 2, 5, 5)`. -/
theorem sup_tropDist_spatialQuadVertices :
    tropDist (mkProj ![0, 3, 1, 0]) (mkProj ![0, 2, 5, 5]) = 6 ∧
      (spatialQuadVertices ×ˢ spatialQuadVertices).sup'
        (spatialQuadVertices_nonempty.product spatialQuadVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2) = 6 := by
  have hpair : tropDist (mkProj (![0, 3, 1, 0] : Fin 4 → ℝ)) (mkProj ![0, 2, 5, 5]) = 6 := by
    rw [tropDist_mkProj, rawTropDist_fin4]; norm_num
  refine ⟨hpair, le_antisymm ?_ ?_⟩
  · rw [Finset.sup'_le_iff]; rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_product, mem_spatialQuadVertices_iff, mem_spatialQuadVertices_iff] at hp
    rcases hp with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
      (rw [tropDist_mkProj, rawTropDist_fin4]; norm_num)
  · have hmem : (mkProj (![0, 3, 1, 0] : Fin 4 → ℝ), mkProj ![0, 2, 5, 5]) ∈
        spatialQuadVertices ×ˢ spatialQuadVertices :=
      Finset.mem_product.mpr ⟨mem_spatialQuadVertices_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
        mem_spatialQuadVertices_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    linarith [Finset.le_sup' (fun p : TropProjTorus 4 × TropProjTorus 4 ↦ tropDist p.1 p.2) hmem]

/-- For `spatialQuadVertices` in `TropProjTorus 4`, `tropBall (mkProj ![0, 2, 10 / 3, 5 / 3])`
with radius `10 / 3` is a minimum enclosing tropical ball, and `minEnclosingRadius = 10 / 3`. -/
theorem isMinEnclosingBall_tconv_spatialQuadVertices :
    IsMinEnclosingBall (tconv spatialQuadVertices) (mkProj ![0, 2, 10 / 3, 5 / 3]) (10 / 3) ∧
      minEnclosingRadius (tconv spatialQuadVertices) = 10 / 3 := by
  have hmin :
      IsMinEnclosingBall (tconv spatialQuadVertices) (mkProj ![0, 2, 10 / 3, 5 / 3]) (10 / 3) := by
    rw [isMinEnclosingBall_iff]
    refine ⟨by norm_num, tconv_subset_tropBall_iff.mpr ?_, fun y r' _ hsub ↦ ?_⟩
    · intro v hv; rw [Finset.mem_coe, mem_spatialQuadVertices_iff] at hv; rw [mem_tropBall_iff]
      rcases hv with rfl | rfl | rfl | rfl <;> (rw [tropDist_mkProj, rawTropDist_fin4]; norm_num)
    · have hv₁ := hsub (mem_tconv_of_mem (mem_spatialQuadVertices_iff.mpr (Or.inl rfl)))
      have hv₂ := hsub (mem_tconv_of_mem (mem_spatialQuadVertices_iff.mpr (Or.inr (Or.inl rfl))))
      have hv₄ := hsub (mem_tconv_of_mem
        (mem_spatialQuadVertices_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [mem_tropBall_iff, tropDist_def] at hv₁ hv₂ hv₄
      have c1 := (coord_diff_le_rawTropDist (normVec y)
        (normVec (mkProj (![0, 0, 0, 0] : Fin 4 → ℝ))) 2 0).trans hv₁
      have c2 := (coord_diff_le_rawTropDist (normVec y)
        (normVec (mkProj (![0, 2, 5, 0] : Fin 4 → ℝ))) 3 2).trans hv₂
      have c4 := (coord_diff_le_rawTropDist (normVec y)
        (normVec (mkProj (![0, 2, 5, 5] : Fin 4 → ℝ))) 0 3).trans hv₄
      simp only [normVec_mkProj_apply, Matrix.cons_val] at c1 c2 c4; linarith
  exact ⟨hmin, hmin.eq_minEnclosingRadius.symm⟩

/-- Strict gap between the half-diameter lower bound `3` and the exact minimum enclosing radius
`10 / 3` on `spatialQuadVertices`. -/
theorem strict_lt_minEnclosingRadius_spatialQuadVertices :
    (spatialQuadVertices ×ˢ spatialQuadVertices).sup'
        (spatialQuadVertices_nonempty.product spatialQuadVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2 / 2) = 3 ∧
      (spatialQuadVertices ×ˢ spatialQuadVertices).sup'
        (spatialQuadVertices_nonempty.product spatialQuadVertices_nonempty)
        (fun p ↦ tropDist p.1 p.2 / 2) < minEnclosingRadius (tconv spatialQuadVertices) := by
  have hdiam := sup_tropDist_spatialQuadVertices.2
  have hhalf : (spatialQuadVertices ×ˢ spatialQuadVertices).sup'
      (spatialQuadVertices_nonempty.product spatialQuadVertices_nonempty)
      (fun p ↦ tropDist p.1 p.2 / 2) = 3 :=
    le_antisymm (Finset.sup'_le _ _ fun p hp ↦ by
      linarith [Finset.le_sup' (fun q : TropProjTorus 4 × TropProjTorus 4 ↦ tropDist q.1 q.2) hp])
      (by
        obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup'
          (spatialQuadVertices_nonempty.product spatialQuadVertices_nonempty)
          (fun q : TropProjTorus 4 × TropProjTorus 4 ↦ tropDist q.1 q.2)
        linarith [Finset.le_sup'
          (fun q : TropProjTorus 4 × TropProjTorus 4 ↦ tropDist q.1 q.2 / 2) hp])
  rw [isMinEnclosingBall_tconv_spatialQuadVertices.2]; exact ⟨hhalf, by linarith⟩

/-! ### 4. Euclidean Volume on `TropProjTorus (d + 1)`, Chart Invariance, and Ball Volume -/

/-- Standard `d`-dimensional Euclidean volume on `TropProjTorus (d + 1)` pushed forward along the
coordinate normalization chart `chartLinearEquiv d : TropProjTorus (d + 1) ≃ₗ[ℝ] (Fin d → ℝ)`. -/
noncomputable def tropVol {d : ℕ} (S : Set (TropProjTorus (d + 1))) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume (chartLinearEquiv d '' S)

theorem tropVol_def {d : ℕ} (S : Set (TropProjTorus (d + 1))) :
    tropVol S = MeasureTheory.Measure.real MeasureTheory.volume (chartLinearEquiv d '' S) := rfl

/-- Nonnegativity of `tropVol S`. -/
theorem tropVol_nonneg {d : ℕ} (S : Set (TropProjTorus (d + 1))) : 0 ≤ tropVol S :=
  MeasureTheory.measureReal_nonneg

@[simp]
theorem tropVol_empty (d : ℕ) : tropVol (∅ : Set (TropProjTorus (d + 1))) = 0 := by
  simp [tropVol_def]

/-- Measurability of the chart image of every closed tropical ball `tropBall x₀ l`. -/
theorem measurableSet_chart_tropBall {d : ℕ} (x₀ : TropProjTorus (d + 1)) (l : ℝ) :
    MeasurableSet (chartLinearEquiv d '' tropBall x₀ l) :=
  ((isCompact_tropBall x₀ l).image (chartContinuousLinearEquiv d).continuous).isClosed.measurableSet

/-- Measurability of the chart image of every open tropical ball `openTropBall x₀ l`. -/
theorem measurableSet_chart_openTropBall {d : ℕ} (x₀ : TropProjTorus (d + 1)) (l : ℝ) :
    MeasurableSet (chartLinearEquiv d '' openTropBall x₀ l) :=
  ((chartContinuousLinearEquiv d).toHomeomorph.isOpenMap _ (isOpen_openTropBall x₀ l)).measurableSet

/-- Measurability of the chart image of every tropical polytope `tconv V`. -/
theorem measurableSet_chart_tconv {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    MeasurableSet (chartLinearEquiv d '' tconv V) :=
  ((isCompact_tconv V).image (chartContinuousLinearEquiv d).continuous).isClosed.measurableSet

/-- Every closed tropical ball has finite Euclidean chart measure `< ⊤`. -/
theorem volume_chart_tropBall_lt_top {d : ℕ} (x₀ : TropProjTorus (d + 1)) (l : ℝ) :
    MeasureTheory.volume (chartLinearEquiv d '' tropBall x₀ l) < ⊤ :=
  ((isCompact_tropBall x₀ l).image (chartContinuousLinearEquiv d).continuous).measure_lt_top

/-- Every tropical polytope `tconv V` has finite Euclidean chart measure `< ⊤`. -/
theorem volume_chart_tconv_lt_top {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    MeasureTheory.volume (chartLinearEquiv d '' tconv V) < ⊤ :=
  ((isCompact_tconv V).image (chartContinuousLinearEquiv d).continuous).measure_lt_top

/-- Monotonicity of `tropVol` when the larger set has finite Euclidean chart measure. -/
theorem tropVol_mono {d : ℕ} {S T : Set (TropProjTorus (d + 1))}
    (hST : S ⊆ T) (hT : MeasureTheory.volume (chartLinearEquiv d '' T) ≠ ⊤) :
    tropVol S ≤ tropVol T :=
  MeasureTheory.measureReal_mono (Set.image_mono hST) hT

/-- Preimage translation invariance of `tropVol` on `TropProjTorus (d + 1)`. -/
@[simp]
theorem tropVol_preimage_add_left {d : ℕ} (x₀ : TropProjTorus (d + 1))
    (S : Set (TropProjTorus (d + 1))) :
    tropVol ((x₀ + ·) ⁻¹' S) = tropVol S := by
  rw [tropVol_def, tropVol_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  have himg : chartLinearEquiv d '' ((x₀ + ·) ⁻¹' S) =
      (chartLinearEquiv d x₀ + ·) ⁻¹' (chartLinearEquiv d '' S) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x₀ + x, hx, by rw [map_add, hxy]⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨z - x₀, by rwa [add_sub_cancel],
        by rw [map_sub, hzy, add_sub_cancel_left]⟩⟩
  rw [himg, MeasureTheory.measure_preimage_add]

/-- Translation invariance of `tropVol` on `TropProjTorus (d + 1)`. -/
theorem tropVol_add_left {d : ℕ} (x₀ : TropProjTorus (d + 1)) (S : Set (TropProjTorus (d + 1))) :
    tropVol ((x₀ + ·) '' S) = tropVol S := by
  rw [Set.image_add_left, tropVol_preimage_add_left]

private lemma abs_det_eq_one_of_comp_self_eq_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E →ₗ[ℝ] E} (hf : f.comp f = LinearMap.id) : |LinearMap.det f| = 1 := by
  have hsq : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, hf, LinearMap.det_id]
  have habs : |LinearMap.det f| * |LinearMap.det f| = 1 := by rw [← abs_mul, hsq, abs_one]
  rcases mul_self_eq_one_iff.mp habs with h | h
  · exact h
  · linarith [abs_nonneg (LinearMap.det f)]

/-- Coordinate-normalization chart `TropProjTorus (d + 1) ≃ₗ[ℝ] (Fin d → ℝ)` normalizing an
arbitrary coordinate `k : Fin (d + 1)` to `0` and retaining the remaining coordinates via
`k.succAbove`. -/
def coordChartLinearEquiv (d : ℕ) (k : Fin (d + 1)) :
    TropProjTorus (d + 1) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := normVec x (k.succAbove i) - normVec x k
  map_add' x y := by ext i; simp [add_sub_add_comm]
  map_smul' c x := by ext i; simp [mul_sub]
  invFun y := mkProj (k.insertNth 0 y)
  left_inv x := by
    rw [← mkProj_normVec x, mkProj_eq_mkProj_iff]
    exact ⟨-normVec x k, fun j ↦ k.succAboveCases (by simp) (fun i ↦ by simp [sub_eq_add_neg]) j⟩
  right_inv y := by ext i; simp [normVec_mkProj_apply]

@[simp, grind =]
theorem coordChartLinearEquiv_apply {d : ℕ} (k : Fin (d + 1))
    (x : TropProjTorus (d + 1)) (i : Fin d) :
    coordChartLinearEquiv d k x i = normVec x (k.succAbove i) - normVec x k := rfl

@[simp, grind =]
theorem coordChartLinearEquiv_symm_apply {d : ℕ} (k : Fin (d + 1)) (y : Fin d → ℝ) :
    (coordChartLinearEquiv d k).symm y = mkProj (k.insertNth 0 y) := rfl

/-- At `k = 0`, `coordChartLinearEquiv d 0` agrees with `chartLinearEquiv d`. -/
theorem coordChartLinearEquiv_zero (d : ℕ) : coordChartLinearEquiv d 0 = chartLinearEquiv d :=
  LinearEquiv.ext fun x ↦ funext fun i ↦ by simp

private def sectorShear (d : ℕ) (k : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun y i := if i = k then -y k else y i - y k
  map_add' x y := funext fun i ↦ by dsimp; split_ifs <;> ring
  map_smul' c x := funext fun i ↦ by dsimp; split_ifs <;> ring

private lemma sectorShear_comp_self (d : ℕ) (k : Fin d) :
    (sectorShear d k).comp (sectorShear d k) = LinearMap.id := by
  refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
  change sectorShear d k (sectorShear d k y) i = y i
  by_cases hik : i = k
  · subst hik; simp [sectorShear]
  · simp [sectorShear, hik]

private lemma abs_det_sectorShear (d : ℕ) (k : Fin d) :
    |LinearMap.det (sectorShear d k)| = 1 :=
  abs_det_eq_one_of_comp_self_eq_id (sectorShear_comp_self d k)

private def permLinearMap {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun y i := y (σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma abs_det_permLinearMap {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    |LinearMap.det (permLinearMap σ)| = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have hid : permLinearMap (1 : Equiv.Perm (Fin d)) = LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    rw [hid, LinearMap.det_id, abs_one]
  | swap_mul f a b _ ih =>
    have hcomp : permLinearMap (Equiv.swap a b * f) =
        (permLinearMap f).comp (permLinearMap (Equiv.swap a b)) :=
      LinearMap.ext fun _ ↦ rfl
    have hswap_inv : (permLinearMap (Equiv.swap a b)).comp (permLinearMap (Equiv.swap a b)) =
        LinearMap.id :=
      LinearMap.ext fun y ↦ funext fun i ↦ by
        change y (Equiv.swap a b (Equiv.swap a b i)) = y i; rw [Equiv.swap_apply_self]
    rw [hcomp, LinearMap.det_comp, abs_mul, ih,
      abs_det_eq_one_of_comp_self_eq_id hswap_inv, mul_one]

private def cycleShiftPerm {d : ℕ} (m : Fin d) : Equiv.Perm (Fin d) where
  toFun i :=
    if i.val = 0 then m
    else if hm : i ≤ m then ⟨i.val - 1, by have := m.isLt; have := Fin.le_def.mp hm; omega⟩
    else i
  invFun j :=
    if j = m then ⟨0, (Nat.zero_le m.val).trans_lt m.isLt⟩
    else if hjm : j < m then ⟨j.val + 1, by have := m.isLt; have := Fin.lt_def.mp hjm; omega⟩
    else j
  left_inv i := by
    have := m.isLt; have := i.isLt
    apply Fin.ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hm : i ≤ m
      · have hmv := Fin.le_def.mp hm
        let i' : Fin d := ⟨i.val - 1, by omega⟩
        have hlt : i' < m := Fin.lt_def.mpr (by dsimp [i']; omega)
        have hne : i' ≠ m := ne_of_lt hlt
        simp only [h0, ↓reduceIte, hm, dite_true]
        change (if i' = m then (⟨0, (Nat.zero_le m.val).trans_lt m.isLt⟩ : Fin d)
          else if hjm : i' < m then ⟨i'.val + 1, _⟩ else i').val = i.val
        simp only [hne, ↓reduceIte, hlt, dite_true]; dsimp [i']; omega
      · have hgt : m < i := lt_of_not_ge hm
        have hne : i ≠ m := ne_of_gt hgt
        have hnlt : ¬ i < m := not_lt_of_gt hgt
        simp [h0, hm, hne, hnlt]
  right_inv j := by
    have := m.isLt; have := j.isLt
    apply Fin.ext
    by_cases hjm_eq : j = m
    · subst hjm_eq; simp
    · by_cases hjm : j < m
      · have hjv := Fin.lt_def.mp hjm
        let j' : Fin d := ⟨j.val + 1, by omega⟩
        have hne0 : ¬ j'.val = 0 := by dsimp [j']; omega
        have hle : j' ≤ m := Fin.le_def.mpr (by dsimp [j']; omega)
        simp only [hjm_eq, ↓reduceIte, hjm, dite_true]
        change (if j'.val = 0 then m else if hm : j' ≤ m then ⟨j'.val - 1, _⟩ else j').val = j.val
        simp only [hne0, ↓reduceIte, hle, dite_true]; dsimp [j']
      · have hgt : m < j := lt_of_le_of_ne (not_lt.mp hjm) (Ne.symm hjm_eq)
        have hne0 : ¬ j.val = 0 := by have := Fin.lt_def.mp hgt; omega
        have hnle : ¬ j ≤ m := not_le_of_gt hgt
        simp [hjm_eq, hjm, hne0, hnle]

/-- Unimodularity of the coordinate-change isomorphism `(chartLinearEquiv d).symm.trans
(coordChartLinearEquiv d k)` for every choice of normalized coordinate `k : Fin (d + 1)`. -/
theorem abs_det_coordChartTransition (d : ℕ) (k : Fin (d + 1)) :
    |LinearMap.det
      (((chartLinearEquiv d).symm.trans (coordChartLinearEquiv d k)) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1 := by
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · have hid : (((chartLinearEquiv d).symm.trans (coordChartLinearEquiv d 0)) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = LinearMap.id :=
      LinearMap.ext fun y ↦ funext fun i ↦ by simp
    rw [hid, LinearMap.det_id, abs_one]
  · have hfactor : (((chartLinearEquiv d).symm.trans (coordChartLinearEquiv d m.succ)) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        (permLinearMap (cycleShiftPerm m)).comp (sectorShear d m) := by
      refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
      change coordChartLinearEquiv d m.succ ((chartLinearEquiv d).symm y) i =
        sectorShear d m y (cycleShiftPerm m i)
      rw [chartLinearEquiv_symm_apply, coordChartLinearEquiv_apply, normVec_mkProj_apply,
        normVec_mkProj_apply]
      simp only [Fin.cons_zero, sub_zero, Fin.cons_succ]
      by_cases hm : i ≤ m
      · rw [Fin.succAbove_succ_of_le m i hm]
        by_cases h0 : i.val = 0
        · have hcast : i.castSucc = 0 := Fin.ext (by simpa using h0)
          have hperm : cycleShiftPerm m i = m := by simp [cycleShiftPerm, h0]
          rw [hcast, Fin.cons_zero, hperm]; simp [sectorShear]
        · have hmv := Fin.le_def.mp hm; have := m.isLt
          let j : Fin d := ⟨i.val - 1, by omega⟩
          have hcast : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
          have hperm : cycleShiftPerm m i = j := by simp [cycleShiftPerm, h0, hm, j]
          have hne : j ≠ m := fun heq ↦ by
            have hv := congr_arg Fin.val heq; dsimp [j] at hv; omega
          rw [hcast, Fin.cons_succ, hperm]; simp [sectorShear, hne]
      · have hgt : m < i := lt_of_not_ge hm
        have h0 : ¬ i.val = 0 := by have := Fin.lt_def.mp hgt; omega
        have hperm : cycleShiftPerm m i = i := by simp [cycleShiftPerm, h0, hm]
        have hne : i ≠ m := ne_of_gt hgt
        rw [Fin.succAbove_succ_of_lt m i hgt, Fin.cons_succ, hperm]; simp [sectorShear, hne]
    rw [hfactor, LinearMap.det_comp, abs_mul, abs_det_permLinearMap, abs_det_sectorShear, mul_one]

/-- Coordinate-normalization invariance of Lebesgue measure on `TropProjTorus (d + 1)`:
normalizing any coordinate `k : Fin (d + 1)` to `0` produces the exact same `ℝ≥0∞`-valued
Euclidean volume as `chartLinearEquiv d`. -/
theorem volume_coordChartLinearEquiv_eq {d : ℕ} (k : Fin (d + 1))
    (S : Set (TropProjTorus (d + 1))) :
    MeasureTheory.volume (coordChartLinearEquiv d k '' S) =
      MeasureTheory.volume (chartLinearEquiv d '' S) := by
  let Φ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ((chartLinearEquiv d).symm.trans (coordChartLinearEquiv d k) :
      (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
  have himg : coordChartLinearEquiv d k '' S = Φ '' (chartLinearEquiv d '' S) := by
    ext z; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by simp [Φ]
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap, abs_det_coordChartTransition d k,
    ENNReal.ofReal_one, one_mul]

/-- Coordinate-normalization invariance of `tropVol` across all `k : Fin (d + 1)`. -/
theorem tropVol_eq_coordChart_volume {d : ℕ} (k : Fin (d + 1))
    (S : Set (TropProjTorus (d + 1))) :
    tropVol S =
      MeasureTheory.Measure.real MeasureTheory.volume (coordChartLinearEquiv d k '' S) := by
  rw [tropVol_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    volume_coordChartLinearEquiv_eq k S]

private def consZero {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  @Fin.cons d (fun _ ↦ ℝ) 0 y

@[simp]
private lemma consZero_zero {d : ℕ} (y : Fin d → ℝ) : consZero y 0 = 0 := rfl

@[simp]
private lemma consZero_succ {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    consZero y i.succ = y i := rfl

private def sectorMap (d : ℕ) (m : Fin (d + 1)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Fin.cases LinearMap.id (sectorShear d) m

private lemma sectorMap_comp_self (d : ℕ) (m : Fin (d + 1)) :
    (sectorMap d m).comp (sectorMap d m) = LinearMap.id :=
  Fin.cases rfl (sectorShear_comp_self d) m

private lemma abs_det_sectorMap (d : ℕ) (m : Fin (d + 1)) :
    |LinearMap.det (sectorMap d m)| = 1 :=
  abs_det_eq_one_of_comp_self_eq_id (sectorMap_comp_self d m)

private lemma mem_sectorMap_image_Icc_iff {d : ℕ} (m : Fin (d + 1)) {l : ℝ} (hl : 0 ≤ l)
    (y : Fin d → ℝ) :
    y ∈ sectorMap d m '' Set.Icc (0 : Fin d → ℝ) (fun _ ↦ l) ↔
      ∀ p : Fin (d + 1),
        0 ≤ consZero y p - consZero y m ∧ consZero y p - consZero y m ≤ l := by
  have hinv : y ∈ sectorMap d m '' Set.Icc (0 : Fin d → ℝ) (fun _ ↦ l) ↔
      sectorMap d m y ∈ Set.Icc (0 : Fin d → ℝ) (fun _ ↦ l) := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzz : sectorMap d m (sectorMap d m z) = z :=
        LinearMap.congr_fun (sectorMap_comp_self d m) z
      rwa [hzz]
    · exact fun hy ↦ ⟨sectorMap d m y, hy, LinearMap.congr_fun (sectorMap_comp_self d m) y⟩
  rw [hinv, Set.mem_Icc, Pi.le_def, Pi.le_def]
  refine Fin.cases ?_ (fun k ↦ ?_) m
  · simp only [sectorMap, Fin.cases_zero, LinearMap.id_apply, Pi.zero_apply, consZero_zero,
      sub_zero]
    exact ⟨fun ⟨h0, hl'⟩ p ↦ Fin.cases ⟨le_rfl, hl⟩ (fun i ↦ ⟨h0 i, hl' i⟩) p,
      fun h ↦ ⟨fun i ↦ (h i.succ).1, fun i ↦ (h i.succ).2⟩⟩
  · simp only [sectorMap, Fin.cases_succ, Pi.zero_apply, consZero_succ]
    constructor
    · rintro ⟨h0, hl'⟩ p
      refine Fin.cases ?_ (fun i ↦ ?_) p
      · have h0k := h0 k; have hlk := hl' k
        simp only [sectorShear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, consZero_zero,
          zero_sub] at h0k hlk ⊢
        exact ⟨h0k, hlk⟩
      · by_cases hik : i = k
        · subst hik; simp [hl]
        · have h0i := h0 i; have hli := hl' i
          simp only [sectorShear, LinearMap.coe_mk, AddHom.coe_mk, hik, ↓reduceIte,
            consZero_succ] at h0i hli ⊢
          exact ⟨h0i, hli⟩
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hik : i = k
        · subst hik; simpa [sectorShear] using (h 0).1
        · simpa [sectorShear, hik] using (h i.succ).1
      · by_cases hik : i = k
        · subst hik; simpa [sectorShear] using (h 0).2
        · simpa [sectorShear, hik] using (h i.succ).2

private lemma chart_tropBall_zero_eq_iUnion_sectors {d : ℕ} {l : ℝ} (hl : 0 ≤ l) :
    chartLinearEquiv d '' tropBall (0 : TropProjTorus (d + 1)) l =
      ⋃ m : Fin (d + 1), sectorMap d m '' Set.Icc (0 : Fin d → ℝ) (fun _ ↦ l) := by
  ext y
  have hy_ball : y ∈ chartLinearEquiv d '' tropBall (0 : TropProjTorus (d + 1)) l ↔
      ∀ p q : Fin (d + 1), consZero y p - consZero y q ≤ l := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_tropBall_iff, ← map_zero mkProj, ← mkProj_normVec x, tropDist_mkProj,
        rawTropDist_comm, rawTropDist_le_iff] at hx
      intro p q
      have hcons : ∀ r : Fin (d + 1), consZero (chartLinearEquiv d x) r = normVec x r :=
        fun r ↦ Fin.cases (by simp) (fun i ↦ by simp) r
      rw [hcons p, hcons q]; simpa using hx p q
    · intro h
      refine ⟨(chartLinearEquiv d).symm y, ?_, (chartLinearEquiv d).apply_symm_apply y⟩
      rw [chartLinearEquiv_symm_apply, mem_tropBall_iff, ← map_zero mkProj, tropDist_mkProj,
        rawTropDist_comm, rawTropDist_le_iff]
      intro p q; simpa [consZero] using h p q
  rw [hy_ball, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (consZero y)
    refine ⟨m, (mem_sectorMap_image_Icc_iff m hl y).mpr fun p ↦ ⟨?_, h p m⟩⟩
    linarith [Finset.inf'_le (consZero y) (Finset.mem_univ p)]
  · rintro ⟨m, hm⟩ p q
    have hp := (mem_sectorMap_image_Icc_iff m hl y).mp hm p
    have hq := (mem_sectorMap_image_Icc_iff m hl y).mp hm q
    linarith

private def consZeroDiffLinearMap (d : ℕ) (m₁ m₂ : Fin (d + 1)) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun y := consZero y m₁ - consZero y m₂
  map_add' x y := by
    have hcons : ∀ r : Fin (d + 1), consZero (x + y) r = consZero x r + consZero y r :=
      fun r ↦ Fin.cases (by simp) (fun i ↦ by simp) r
    rw [hcons m₁, hcons m₂]; ring
  map_smul' c x := by
    have hcons : ∀ r : Fin (d + 1), consZero (c • x) r = c * consZero x r :=
      fun r ↦ Fin.cases (by simp) (fun i ↦ by simp) r
    rw [hcons m₁, hcons m₂]
    simp only [RingHom.id_apply, smul_eq_mul, mul_sub]

private lemma ker_consZeroDiffLinearMap_ne_top {d : ℕ} {m₁ m₂ : Fin (d + 1)} (hne : m₁ ≠ m₂) :
    LinearMap.ker (consZeroDiffLinearMap d m₁ m₂) ≠ ⊤ := by
  intro htop
  have eval_zero : ∀ y : Fin d → ℝ, consZero y m₁ - consZero y m₂ = 0 := fun y ↦
    LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  revert hne eval_zero
  refine Fin.cases ?_ (fun i ↦ ?_) m₁ <;> refine Fin.cases ?_ (fun j ↦ ?_) m₂
  · intro hne _; exact hne rfl
  · intro _ eval_zero
    have hj := eval_zero (Pi.single j (1 : ℝ))
    simp at hj
  · intro _ eval_zero
    have hi := eval_zero (Pi.single i (1 : ℝ))
    simp at hi
  · intro hne eval_zero
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    have hi := eval_zero (Pi.single i (1 : ℝ))
    simp [hij] at hi

/-- Exact Euclidean volume formula for a closed tropical ball in `TropProjTorus (d + 1)`:
$\mathrm{Vol}(B_l(x_0)) = (d + 1) \, l^d$ for every center `x₀` and radius `0 ≤ l`. -/
theorem tropVol_tropBall {d : ℕ} (x₀ : TropProjTorus (d + 1)) {l : ℝ} (hl : 0 ≤ l) :
    tropVol (tropBall x₀ l) = ((d : ℝ) + 1) * l ^ d := by
  have hshift : tropBall x₀ l = (x₀ + ·) '' tropBall 0 l := by
    ext y; simp only [Set.mem_image, mem_tropBall_iff]
    constructor
    · intro hy
      refine ⟨y - x₀, ?_, add_sub_cancel x₀ y⟩
      have htr := tropDist_add_left x₀ 0 (y - x₀)
      rw [add_zero, add_sub_cancel] at htr
      exact htr ▸ hy
    · rintro ⟨z, hz, rfl⟩
      have htr := tropDist_add_left x₀ 0 z
      rw [add_zero] at htr
      exact htr.symm ▸ hz
  rw [hshift, tropVol_add_left, tropVol_def, chart_tropBall_zero_eq_iUnion_sectors hl,
    MeasureTheory.measureReal_def]
  let Q : Set (Fin d → ℝ) := Set.Icc 0 (fun _ ↦ l)
  have hmeas : ∀ m : Fin (d + 1),
      MeasureTheory.NullMeasurableSet (sectorMap d m '' Q) MeasureTheory.volume := fun m ↦
    (isCompact_Icc.image (sectorMap d m).continuous_of_finiteDimensional).isClosed.measurableSet
      |>.nullMeasurableSet
  have hdisj : Pairwise
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume)
        fun m : Fin (d + 1) ↦ sectorMap d m '' Q) := by
    intro m₁ m₂ hne
    change MeasureTheory.volume ((sectorMap d m₁ '' Q) ∩ (sectorMap d m₂ '' Q)) = 0
    have hsub : (sectorMap d m₁ '' Q) ∩ (sectorMap d m₂ '' Q) ⊆
        (LinearMap.ker (consZeroDiffLinearMap d m₁ m₂) : Set (Fin d → ℝ)) := by
      rintro y ⟨hy₁, hy₂⟩
      have h1 := ((mem_sectorMap_image_Icc_iff m₁ hl y).mp hy₁ m₂).1
      have h2 := ((mem_sectorMap_image_Icc_iff m₂ hl y).mp hy₂ m₁).1
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change consZero y m₁ - consZero y m₂ = 0
      linarith
    exact MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _
        (ker_consZeroDiffLinearMap_ne_top hne))
  have hvolQ : MeasureTheory.volume Q = ENNReal.ofReal (l ^ d) := by
    rw [Real.volume_Icc_pi]
    simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hl]
  rw [MeasureTheory.measure_iUnion₀ hdisj hmeas, tsum_fintype]
  have hsec : ∀ m : Fin (d + 1),
      MeasureTheory.volume (sectorMap d m '' Q) = ENNReal.ofReal (l ^ d) := fun m ↦ by
    rw [MeasureTheory.Measure.addHaar_image_linearMap, abs_det_sectorMap d m, ENNReal.ofReal_one,
      one_mul, hvolQ]
  simp only [hsec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hl d)]
  push_cast; rfl

/-- Exact Euclidean volume formula for an open tropical ball of positive radius `0 < l`:
$\mathrm{Vol}(B_l^\circ(x_0)) = (d + 1) \, l^d$. -/
theorem tropVol_openTropBall {d : ℕ} (x₀ : TropProjTorus (d + 1)) {l : ℝ} (hl : 0 < l) :
    tropVol (openTropBall x₀ l) = ((d : ℝ) + 1) * l ^ d := by
  apply le_antisymm
  · rw [← tropVol_tropBall x₀ hl.le]
    exact tropVol_mono (openTropBall_subset_tropBall x₀ l) (volume_chart_tropBall_lt_top x₀ l).ne
  · by_contra hlt; push Not at hlt
    let v : ℝ := tropVol (openTropBall x₀ l)
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((d : ℝ) + 1) * (((n : ℝ) / ((n : ℝ) + 1)) * l) ^ d)
        Filter.atTop (nhds (((d : ℝ) + 1) * ((1 : ℝ) * l) ^ d)) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hcoef : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds (1 : ℝ)) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (nhds ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnat)
        simpa [sub_zero] using h1.congr fun n ↦ by
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]; ring
      exact tendsto_const_nhds.mul ((hcoef.mul tendsto_const_nhds).pow d)
    rw [one_mul] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (isOpen_Ioi.mem_nhds hlt)).exists
    let r : ℝ := ((n : ℝ) / ((n : ℝ) + 1)) * l
    have hr_lt : r < l := by
      have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc r < 1 * l := mul_lt_mul_of_pos_right hfrac hl
        _ = l := one_mul l
    have hsub : tropBall x₀ r ⊆ openTropBall x₀ l := fun y hy ↦
      mem_openTropBall_iff.mpr ((mem_tropBall_iff.mp hy).trans_lt hr_lt)
    have hfin : MeasureTheory.volume (chartLinearEquiv d '' openTropBall x₀ l) ≠ ⊤ :=
      ((MeasureTheory.measure_mono (Set.image_mono (openTropBall_subset_tropBall x₀ l))).trans_lt
        (volume_chart_tropBall_lt_top x₀ l)).ne
    have hmono := tropVol_mono hsub hfin
    rw [tropVol_tropBall x₀ (by positivity)] at hmono
    dsimp [v, r] at hn hmono; linarith

/-- Positivity of `tropVol (tropBall x₀ l)` for positive radius `0 < l`. -/
theorem tropVol_tropBall_pos {d : ℕ} (x₀ : TropProjTorus (d + 1)) {l : ℝ} (hl : 0 < l) :
    0 < tropVol (tropBall x₀ l) := by
  rw [tropVol_tropBall x₀ hl.le]; positivity

/-! ### 5. Explicit Evaluations of Tropical Ball Volumes across Dimensions -/

/-- In `TropProjTorus 3`, `tropVol (tropBall x₀ 2) = 12`. -/
theorem tropVol_tropBall_dim3_rad2 (x₀ : TropProjTorus 3) :
    tropVol (tropBall x₀ 2) = 12 := by
  rw [tropVol_tropBall (d := 2) x₀ (by norm_num)]; norm_num

/-- Discrepancy witness: in `TropProjTorus 3`, `tropVol (tropBall x₀ 2)` is `12`, not `6`. -/
theorem tropVol_tropBall_dim3_rad2_ne_six (x₀ : TropProjTorus 3) :
    tropVol (tropBall x₀ 2) ≠ 6 := by
  rw [tropVol_tropBall_dim3_rad2 x₀]; norm_num

/-- In `TropProjTorus 3`, `tropVol (tropBall x₀ 4) = 48`. -/
theorem tropVol_tropBall_dim3_rad4 (x₀ : TropProjTorus 3) :
    tropVol (tropBall x₀ 4) = 48 := by
  rw [tropVol_tropBall (d := 2) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 4`, `tropVol (tropBall x₀ 2) = 32`. -/
theorem tropVol_tropBall_dim4_rad2 (x₀ : TropProjTorus 4) :
    tropVol (tropBall x₀ 2) = 32 := by
  rw [tropVol_tropBall (d := 3) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 4`, `tropVol (tropBall x₀ 4) = 256`. -/
theorem tropVol_tropBall_dim4_rad4 (x₀ : TropProjTorus 4) :
    tropVol (tropBall x₀ 4) = 256 := by
  rw [tropVol_tropBall (d := 3) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 5`, `tropVol (tropBall x₀ 2) = 80`. -/
theorem tropVol_tropBall_dim5_rad2 (x₀ : TropProjTorus 5) :
    tropVol (tropBall x₀ 2) = 80 := by
  rw [tropVol_tropBall (d := 4) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 5`, `tropVol (tropBall x₀ 4) = 1280`. -/
theorem tropVol_tropBall_dim5_rad4 (x₀ : TropProjTorus 5) :
    tropVol (tropBall x₀ 4) = 1280 := by
  rw [tropVol_tropBall (d := 4) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 6`, `tropVol (tropBall x₀ 2) = 192`. -/
theorem tropVol_tropBall_dim6_rad2 (x₀ : TropProjTorus 6) :
    tropVol (tropBall x₀ 2) = 192 := by
  rw [tropVol_tropBall (d := 5) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 6`, `tropVol (tropBall x₀ 4) = 6144`. -/
theorem tropVol_tropBall_dim6_rad4 (x₀ : TropProjTorus 6) :
    tropVol (tropBall x₀ 4) = 6144 := by
  rw [tropVol_tropBall (d := 5) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 10`, `tropVol (tropBall x₀ 2) = 5120`. -/
theorem tropVol_tropBall_dim10_rad2 (x₀ : TropProjTorus 10) :
    tropVol (tropBall x₀ 2) = 5120 := by
  rw [tropVol_tropBall (d := 9) x₀ (by norm_num)]; norm_num

/-- In `TropProjTorus 10`, `tropVol (tropBall x₀ 4) = 2621440` (approximated as
$2.62 \times 10^6$). -/
theorem tropVol_tropBall_dim10_rad4 (x₀ : TropProjTorus 10) :
    tropVol (tropBall x₀ 4) = 2621440 ∧
      |tropVol (tropBall x₀ 4) - 2.62 * 10 ^ 6| < 2000 := by
  have heq : tropVol (tropBall x₀ 4) = 2621440 := by
    rw [tropVol_tropBall (d := 9) x₀ (by norm_num)]; norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

end Papers.arxiv_2303_02539
