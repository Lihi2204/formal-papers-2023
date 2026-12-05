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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2303_02539.TropicalTorus

import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.FinCases

/-!
# Tropical Simplices, Hyperplane Representations, and Maximum Inscribed Tropical Balls

This module formalizes the vertex and hyperplane ($h^*$-)representations of tropical simplices and
the linear programming theory of maximum inscribed tropical balls for tropical simplices and
general tropical polytopes under standard Lean axioms. Worked concrete examples in
$\mathbb{R}^3 / \mathbb{R}\mathbf{1}$ and $\mathbb{R}^4 / \mathbb{R}\mathbf{1}$ are formalized in
`Papers.arxiv_2303_02539.InscribedBallsExamples`.

## Main declarations

* `Papers.arxiv_2303_02539.IsTropicalSimplex`, `tropBallVertex`, `tropBallVertices`
* `Papers.arxiv_2303_02539.tropDet`, `realTropDet`, `IsTropSingularRect`, `HasUniqueTropDetPerm`,
  `reorderedMatrix`, `simplexWeightMatrix`, `IsKleeneStarMatrix`, `kleeneStarMatrix`,
  `hStarRepSet`, `hStarTorusSet`
* `Papers.arxiv_2303_02539.IsMaxBallLPFeasible`, `isMaxBallLPFeasible_iff_forall_ne`,
  `isMaxBallLPFeasible_simplex_iff`, `exists_isMaxBallLPFeasible_optimal_simplex`,
  `tropSimplicialComplex`, `tconv_eq_biUnion_powersetCard`,
  `tropBall_subset_tconv_iff_exists_powersetCard`,
  `closure_interior_tconv_eq_biUnion_powersetCard`, `exists_isMaxInscribedBall_of_powersetCard`

## Source correspondence

* `\label{sec:balls}`, `\label{fig:Ball_ag}`: `IsTropicalSimplex`,
  `tropBallVertex`, `tropBallVertices`, `tconv_tropBallVertices`, `isPolytrope_tropBall`,
  `isMinVertexSet_tropBallVertices`, `isTropicalSimplex_tropBall`, `tropBallVertices_dim3_eq`,
  `displayedBallSet_not_isMinVertexSet`.
* `\label{def:h_rep}`, `\eqref{eq:maxhyperp}`,
  `\label{alg:hyperplane_rep}`: `tropDet`, `realTropDet`, `IsTropSingularRect`,
  `HasUniqueTropDetPerm`, `reorderedMatrix`, `simplexWeightMatrix`, `IsKleeneStarMatrix`,
  `kleeneStarMatrix`, `hStarRepSet`, `hStarTorusSet`, `hStarTorusSet_eq_closure_interior_simplex`.
* `\label{sec:max_balls}`, `\eqref{eq:maxball}`–`\eqref{eq:maxball4}`, `\label{def:trop_simp_comp}`:
  `IsMaxBallLPFeasible`, `isMaxBallLPFeasible_iff_tropBall_subset_hStarTorusSet`,
  `isMaxBallLPFeasible_simplex_iff`, `exists_isMaxBallLPFeasible_optimal_simplex`,
  `tropSimplicialComplex`, `tconv_eq_biUnion_powersetCard`,
  `closure_interior_tconv_eq_biUnion_powersetCard`, `exists_isMaxInscribedBall_of_powersetCard`.

## Formalization Notes

* Section 3.1.1 (arXiv:2303.02539, lines 676–680): the general displayed vertex formula for
  $B_l(x_0)$ adjoins $(x_0^1 - l, \ldots, x_0^e - l) \equiv x_0$ to $x_0 + l e_k$ ($k = 1, \ldots,
  e$), yielding a non-minimal $(e + 1)$-element set (`displayedBallSet_not_isMinVertexSet`); the $e$
  unit-shifted vectors `tropBallVertices x₀ l` form the minimal vertex set.
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

/-! ### 1. Tropical Simplices and Vertex Representation of Tropical Balls -/

/-- A tropical simplex in `TropProjTorus e` possesses a minimum vertex set of cardinality `e`. -/
def IsTropicalSimplex {e : ℕ} (P : Set (TropProjTorus e)) : Prop :=
  ∃ V' : Finset (TropProjTorus e), IsMinVertexSet V' P ∧ V'.card = e

theorem isTropicalSimplex_def {e : ℕ} (P : Set (TropProjTorus e)) :
    IsTropicalSimplex P ↔ ∃ V' : Finset (TropProjTorus e), IsMinVertexSet V' P ∧ V'.card = e :=
  Iff.rfl

theorem isTropicalSimplex_iff {e : ℕ} {P : Set (TropProjTorus e)} :
    IsTropicalSimplex P ↔ ∃ V' : Finset (TropProjTorus e), IsMinVertexSet V' P ∧ V'.card = e :=
  Iff.rfl

/-- Every tropical simplex in `TropProjTorus e` (`e ≥ 1`) is a tropical polytope. -/
theorem IsTropicalSimplex.isTropicalPolytope {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    (hP : IsTropicalSimplex P) : IsTropicalPolytope P := by
  obtain ⟨V', hmin, hcard⟩ := hP
  exact ⟨V', Finset.card_pos.mp (by rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne e)),
    hmin.1.symm⟩

/-- The `k`-th canonical vertex `x₀ + mkProj (Pi.single k l)` of `tropBall x₀ l`. -/
noncomputable def tropBallVertex {e : ℕ} (x₀ : TropProjTorus e) (l : ℝ)
    (k : Fin e) : TropProjTorus e := x₀ + mkProj (Pi.single k l)

theorem tropBallVertex_def {e : ℕ} (x₀ : TropProjTorus e) (l : ℝ) (k : Fin e) :
    tropBallVertex x₀ l k = x₀ + mkProj (Pi.single k l) := rfl

theorem mkProj_normVec_add_single {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) (l : ℝ) (k : Fin e) :
    mkProj (normVec x₀ + Pi.single k l) = tropBallVertex x₀ l k := by
  rw [map_add, mkProj_normVec, tropBallVertex_def]

/-- Every ball vertex `tropBallVertex x₀ l k` lies at distance `≤ l` from `x₀` (`0 ≤ l`). -/
theorem tropDist_center_tropBallVertex_le {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 ≤ l) (k : Fin e) : tropDist x₀ (tropBallVertex x₀ l k) ≤ l := by
  let s : Fin e → ℝ := Pi.single k l
  rw [tropBallVertex_def, show tropDist x₀ (x₀ + mkProj s) = tropDist 0 (mkProj s) by
    simpa using tropDist_add_left x₀ 0 (mkProj s),
    show (0 : TropProjTorus e) = mkProj 0 from (map_zero mkProj).symm,
    tropDist_mkProj, rawTropDist_le_iff]; intro i j
  have hi : 0 ≤ s i := by dsimp [s]; by_cases hik : i = k <;> simp [hik, hl]
  have hj : s j ≤ l := by dsimp [s]; by_cases hjk : j = k <;> simp [hjk, hl]
  simp only [Pi.zero_apply]; linarith

theorem tropBallVertex_mem_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 ≤ l) (k : Fin e) : tropBallVertex x₀ l k ∈ tropBall x₀ l :=
  mem_tropBall_iff.mpr (tropDist_center_tropBallVertex_le x₀ hl k)

/-- For `2 ≤ e` and `0 ≤ l`, `tropDist x₀ (tropBallVertex x₀ l k) = l`. -/
theorem tropDist_center_tropBallVertex {e : ℕ} [NeZero e] (he : 2 ≤ e) (x₀ : TropProjTorus e)
    {l : ℝ} (hl : 0 ≤ l) (k : Fin e) : tropDist x₀ (tropBallVertex x₀ l k) = l := by
  let s : Fin e → ℝ := Pi.single k l
  apply le_antisymm (tropDist_center_tropBallVertex_le x₀ hl k)
  rw [tropBallVertex_def, show tropDist x₀ (x₀ + mkProj s) = tropDist 0 (mkProj s) by
    simpa using tropDist_add_left x₀ 0 (mkProj s),
    show (0 : TropProjTorus e) = mkProj 0 from (map_zero mkProj).symm, tropDist_mkProj]
  let i : Fin e := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hik : i ≠ k := by
    intro h; have hv := congr_arg Fin.val h; dsimp [i] at hv
    split_ifs at hv with hk0 <;> simp at hv <;> omega
  have hcoord := coord_diff_le_rawTropDist (0 : Fin e → ℝ) s i k
  simp only [s, Pi.zero_apply, Pi.single_eq_of_ne hik, Pi.single_eq_same] at hcoord; linarith

/-- For `0 ≤ l` and `j ≠ k`, `tropDist (tropBallVertex x₀ l j) (tropBallVertex x₀ l k) = 2 * l`. -/
theorem tropDist_tropBallVertex_eq_two_mul {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 ≤ l) {j k : Fin e} (hjk : j ≠ k) :
    tropDist (tropBallVertex x₀ l j) (tropBallVertex x₀ l k) = 2 * l := by
  let sj : Fin e → ℝ := Pi.single j l; let sk : Fin e → ℝ := Pi.single k l
  rw [tropBallVertex_def, tropBallVertex_def, tropDist_add_left, tropDist_mkProj]
  change rawTropDist sj sk = 2 * l; apply le_antisymm
  · rw [rawTropDist_le_iff]; intro a b
    have haj : sj a ≤ l := by dsimp [sj]; by_cases h : a = j <;> simp [h, hl]
    have hak : 0 ≤ sk a := by dsimp [sk]; by_cases h : a = k <;> simp [h, hl]
    have hbj : 0 ≤ sj b := by dsimp [sj]; by_cases h : b = j <;> simp [h, hl]
    have hbk : sk b ≤ l := by dsimp [sk]; by_cases h : b = k <;> simp [h, hl]
    linarith
  · have hcoord := coord_diff_le_rawTropDist sj sk j k
    simp only [sj, sk, Pi.single_eq_same, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm]
      at hcoord; linarith

/-- For `0 < l`, `tropBallVertex x₀ l : Fin e → TropProjTorus e` is injective. -/
theorem tropBallVertex_injective {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 < l) : Function.Injective (tropBallVertex x₀ l) := by
  intro j k hjk_eq; by_contra hne
  have hd := tropDist_tropBallVertex_eq_two_mul x₀ hl.le hne
  rw [hjk_eq, tropDist_self] at hd; linarith

/-- The canonical finite vertex set `{tropBallVertex x₀ l k | k : Fin e}` of `tropBall x₀ l`. -/
noncomputable def tropBallVertices {e : ℕ} (x₀ : TropProjTorus e) (l : ℝ) :
    Finset (TropProjTorus e) := by classical exact Finset.univ.image (tropBallVertex x₀ l)

theorem tropBallVertices_eq_image {e : ℕ} [DecidableEq (TropProjTorus e)]
    (x₀ : TropProjTorus e) (l : ℝ) :
    tropBallVertices x₀ l = Finset.univ.image (tropBallVertex x₀ l) := by
  ext y; simp [tropBallVertices]

@[simp, grind =] theorem mem_tropBallVertices_iff {e : ℕ} {x₀ y : TropProjTorus e}
    {l : ℝ} : y ∈ tropBallVertices x₀ l ↔ ∃ k : Fin e, tropBallVertex x₀ l k = y := by
  classical simp [tropBallVertices]

theorem tropBallVertex_mem_tropBallVertices {e : ℕ} (x₀ : TropProjTorus e) (l : ℝ)
    (k : Fin e) : tropBallVertex x₀ l k ∈ tropBallVertices x₀ l :=
  mem_tropBallVertices_iff.mpr ⟨k, rfl⟩

/-- For `0 < l`, `tropBallVertices x₀ l` has cardinality `e`. -/
theorem card_tropBallVertices {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 < l) :
    (tropBallVertices x₀ l).card = e := by
  classical rw [tropBallVertices_eq_image,
    Finset.card_image_of_injective _ (tropBallVertex_injective x₀ hl), Finset.card_univ,
    Fintype.card_fin]

/-- For `0 ≤ l`, `tconv (tropBallVertices x₀ l) = tropBall x₀ l`. -/
theorem tconv_tropBallVertices {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    tconv (tropBallVertices x₀ l) = tropBall x₀ l := by
  apply Set.Subset.antisymm
  · refine tconv_minimal (isTropConvex_tropBall x₀ l) fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := mem_tropBallVertices_iff.mp (Finset.mem_coe.mp hy)
    exact tropBallVertex_mem_tropBall x₀ hl k
  · intro y hy; rw [mem_tropBall_iff, tropDist_def, rawTropDist_le_iff] at hy
    let a : Fin e → ℝ := fun k ↦ normVec y k - normVec x₀ k - l
    let v : Fin e → Fin e → ℝ := fun k ↦ normVec x₀ + Pi.single k l
    have hcomb : tropLinComb Finset.univ Finset.univ_nonempty a v = normVec y := by
      ext i; rw [tropLinComb_apply]; apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro k _
        by_cases hik : i = k
        · subst hik; simp [a, v]
        · simp only [a, v, Pi.add_apply, Pi.single_eq_of_ne hik, add_zero]; linarith [hy i k]
      · have hle := Finset.le_sup' (fun k ↦ a k + v k i) (Finset.mem_univ i)
        have hvi : a i + v i i = normVec y i := by simp [a, v]
        linarith
    rw [← mkProj_normVec y, ← hcomb]
    refine mkProj_tropLinComb_mem_of_isTropConvex (isTropConvex_tconv _)
      Finset.univ Finset.univ_nonempty a v fun k _ ↦ ?_
    rw [show v k = normVec x₀ + Pi.single k l from rfl, mkProj_normVec_add_single]
    exact mem_tconv_of_mem (tropBallVertex_mem_tropBallVertices x₀ l k)

/-- Inclusion of `tropBall x₀ l` (`0 ≤ l`) in a tropically convex set reduces to its vertices. -/
theorem tropBall_subset_iff_forall_tropBallVertex_mem {e : ℕ} [NeZero e]
    {S : Set (TropProjTorus e)} (hS : IsTropConvex S) (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    tropBall x₀ l ⊆ S ↔ ∀ k : Fin e, tropBallVertex x₀ l k ∈ S :=
  ⟨fun hsub k ↦ hsub (tropBallVertex_mem_tropBall x₀ hl k), fun hk ↦ by
    rw [← tconv_tropBallVertices x₀ hl]; refine tconv_minimal hS fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := mem_tropBallVertices_iff.mp (Finset.mem_coe.mp hy); exact hk k⟩

/-- Every closed tropical ball `tropBall x₀ l` (`0 ≤ l`) is a tropical polytope. -/
theorem isTropicalPolytope_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 ≤ l) : IsTropicalPolytope (tropBall x₀ l) :=
  ⟨tropBallVertices x₀ l, ⟨_, tropBallVertex_mem_tropBallVertices x₀ l 0⟩,
    (tconv_tropBallVertices x₀ hl).symm⟩

/-- Every closed tropical ball `tropBall x₀ l` (`0 ≤ l`) is a polytrope. -/
theorem isPolytrope_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ} (hl : 0 ≤ l) :
    IsPolytrope (tropBall x₀ l) := ⟨isTropicalPolytope_tropBall x₀ hl, convex_tropBall x₀ l⟩

/-- Helly-type vertex extraction: if `0 < l` and `tropBall x₀ l ⊆ tconv W`, some `e`-element subset
`V_Δ ⊆ W` satisfies `tropBall x₀ l ⊆ tconv V_Δ`. -/
theorem exists_subset_card_eq_and_tropBall_subset {e : ℕ} [NeZero e] {x₀ : TropProjTorus e}
    {l : ℝ} (hl : 0 < l) {W : Finset (TropProjTorus e)} (hsub : tropBall x₀ l ⊆ tconv W) :
    ∃ V_Δ ⊆ W, V_Δ.card = e ∧ tropBall x₀ l ⊆ tconv V_Δ := by
  classical
  have hW : W.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have hx := hsub (center_mem_tropBall x₀ hl.le); rw [he, tconv_empty] at hx; exact hx
  have hcoord : ∀ k : Fin e, ∃ v ∈ W, ∀ i : Fin e, i ≠ k →
      (normVec x₀ k - normVec x₀ i) + l ≤ normVec v k - normVec v i := fun k ↦ by
    let p : Fin e → ℝ := normVec x₀ + Pi.single k l
    have hp : mkProj p ∈ tconv W := by
      rw [mkProj_normVec_add_single]; exact hsub (tropBallVertex_mem_tropBall x₀ hl.le k)
    obtain ⟨v, hvW, hv_min⟩ := (mem_tconv_iff_forall_coord_exists_min hW).mp hp k
    refine ⟨v, hvW, fun i hik ↦ ?_⟩
    have hle : p k - normVec v k ≤ p i - normVec v i :=
      hv_min ▸ Finset.inf'_le (fun j ↦ p j - normVec v j) (Finset.mem_univ i)
    simp only [p, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik, add_zero] at hle
    linarith
  choose v hvW hv_bound using hcoord
  have hv_inj : Function.Injective v := fun j k hjk_eq ↦ by
    by_contra hne; have h1 := hv_bound k j hne; have h2 := hv_bound j k (Ne.symm hne)
    rw [hjk_eq] at h2; linarith
  let V_Δ : Finset (TropProjTorus e) := Finset.univ.image v
  refine ⟨V_Δ, Finset.image_subset_iff.mpr fun k _ ↦ hvW k,
    by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin],
    fun y hy ↦ ?_⟩
  rw [mem_tropBall_iff, tropDist_def, rawTropDist_le_iff] at hy
  let a : Fin e → ℝ := fun k ↦ normVec y k - normVec (v k) k
  have hcomb : tropLinComb Finset.univ Finset.univ_nonempty a (fun k ↦ normVec (v k)) =
      normVec y := by
    ext i; rw [tropLinComb_apply]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro k _; by_cases hik : i = k
      · subst hik; simp [a]
      · dsimp [a]; linarith [hy i k, hv_bound k i hik]
    · have hle := Finset.le_sup' (fun k ↦ a k + normVec (v k) i) (Finset.mem_univ i)
      have hai : a i + normVec (v i) i = normVec y i := by simp [a]
      linarith
  rw [← mkProj_normVec y, ← hcomb]
  refine mkProj_tropLinComb_mem_of_isTropConvex (isTropConvex_tconv V_Δ)
    Finset.univ Finset.univ_nonempty a (fun k ↦ normVec (v k)) fun k _ ↦ ?_
  rw [mkProj_normVec]; exact mem_tconv_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- Any finite set `W` whose `tconv` contains a positive-radius ball satisfies `e ≤ W.card`. -/
theorem card_le_of_tropBall_subset_tconv {e : ℕ} [NeZero e] {x₀ : TropProjTorus e} {l : ℝ}
    (hl : 0 < l) {W : Finset (TropProjTorus e)} (hsub : tropBall x₀ l ⊆ tconv W) : e ≤ W.card := by
  obtain ⟨V_Δ, hV_sub, hcard, -⟩ := exists_subset_card_eq_and_tropBall_subset hl hsub
  have hle := Finset.card_le_card hV_sub; omega

/-- For `0 < l`, `tropBallVertices x₀ l` is a minimum generating vertex set of `tropBall x₀ l`. -/
theorem isMinVertexSet_tropBallVertices {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 < l) : IsMinVertexSet (tropBallVertices x₀ l) (tropBall x₀ l) :=
  ⟨tconv_tropBallVertices x₀ hl.le, fun _ hW ↦ by
    rw [card_tropBallVertices x₀ hl]; exact card_le_of_tropBall_subset_tconv hl hW.symm.subset⟩

/-- Every closed tropical ball `tropBall x₀ l` (`0 < l`) is a tropical simplex. -/
theorem isTropicalSimplex_tropBall {e : ℕ} [NeZero e] (x₀ : TropProjTorus e) {l : ℝ}
    (hl : 0 < l) : IsTropicalSimplex (tropBall x₀ l) :=
  ⟨tropBallVertices x₀ l, isMinVertexSet_tropBallVertices x₀ hl, card_tropBallVertices x₀ hl⟩

/-- Normalized three-vertex formula for `tropBall (mkProj ![0, a, b]) l` in `TropProjTorus 3`. -/
theorem tropBallVertices_dim3_eq (a b l : ℝ) :
    (by classical exact
        ({mkProj ![0, a - l, b - l], mkProj ![0, a, b + l], mkProj ![0, a + l, b]} :
          Finset (TropProjTorus 3))) = tropBallVertices (mkProj ![0, a, b]) l := by
  classical
  have hv0 : tropBallVertex (mkProj ![0, a, b]) l 0 = mkProj ![0, a - l, b - l] := by
    rw [tropBallVertex_def, ← map_add, mkProj_eq_mkProj_iff]
    exact ⟨l, fun i ↦ by fin_cases i <;> simp⟩
  have hv1 : tropBallVertex (mkProj ![0, a, b]) l 1 = mkProj ![0, a + l, b] := by
    rw [tropBallVertex_def, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  have hv2 : tropBallVertex (mkProj ![0, a, b]) l 2 = mkProj ![0, a, b + l] := by
    rw [tropBallVertex_def, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  ext y; simp only [Finset.mem_insert, Finset.mem_singleton, mem_tropBallVertices_iff]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases h with rfl | rfl | rfl
    · exact ⟨0, hv0⟩
    · exact ⟨2, hv2⟩
    · exact ⟨1, hv1⟩
  · subst hk; fin_cases k; exacts [Or.inl hv0, Or.inr (Or.inr hv1), Or.inr (Or.inl hv2)]

/-- Adjoining `mkProj (fun i ↦ x₀ i - l)` (`= mkProj x₀`) to `tropBallVertices (mkProj x₀) l`
produces a non-minimal `(e + 1)`-element generating set (`2 ≤ e`, `0 < l`). -/
theorem displayedBallSet_not_isMinVertexSet {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (he : 2 ≤ e) (x₀ : Fin e → ℝ) {l : ℝ} (hl : 0 < l) :
    let S := insert (mkProj (fun i ↦ x₀ i - l)) (tropBallVertices (mkProj x₀) l)
    mkProj (fun i ↦ x₀ i - l) = mkProj x₀ ∧ S.card = e + 1 ∧
      tconv S = tropBall (mkProj x₀) l ∧ ¬ IsMinVertexSet S (tropBall (mkProj x₀) l) := by
  intro S
  have hproj : mkProj (fun i ↦ x₀ i - l) = mkProj x₀ :=
    mkProj_eq_mkProj_iff.mpr ⟨-l, fun _ ↦ by ring⟩
  have hnot_mem : mkProj (fun i ↦ x₀ i - l) ∉ tropBallVertices (mkProj x₀) l := by
    rw [hproj, mem_tropBallVertices_iff]; rintro ⟨k, hk⟩
    have hd := tropDist_center_tropBallVertex he (mkProj x₀) hl.le k; rw [hk, tropDist_self] at hd
    linarith
  have hcard : S.card = e + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem, card_tropBallVertices (mkProj x₀) hl]
  have htconv : tconv S = tropBall (mkProj x₀) l := Set.Subset.antisymm
    (tconv_minimal (isTropConvex_tropBall (mkProj x₀) l) fun y hy ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · rw [hproj]; exact center_mem_tropBall (mkProj x₀) hl.le
      · obtain ⟨k, rfl⟩ := mem_tropBallVertices_iff.mp hy'
        exact tropBallVertex_mem_tropBall (mkProj x₀) hl.le k)
    (tconv_tropBallVertices (mkProj x₀) hl.le ▸ tconv_mono (Finset.subset_insert _ _))
  refine ⟨hproj, hcard, htconv, fun hmin ↦ ?_⟩
  have hle := hmin.2 (tropBallVertices (mkProj x₀) l) (tconv_tropBallVertices (mkProj x₀) hl.le)
  rw [hcard, card_tropBallVertices (mkProj x₀) hl] at hle; omega

/-! ### 2. Tropical Determinant, Reordering, and $h^*$-Representation of Tropical Simplices -/

/-- Tropical determinant `tdet(A) = max_{σ ∈ S_q} ∑_i A_{σ(i), i}` over `WithBot ℝ`. -/
noncomputable def tropDet {q : ℕ} (A : Matrix (Fin q) (Fin q) (WithBot ℝ)) : WithBot ℝ :=
  Finset.univ.sup (fun σ : Equiv.Perm (Fin q) ↦ ∑ i : Fin q, A (σ i) i)

theorem tropDet_def {q : ℕ} (A : Matrix (Fin q) (Fin q) (WithBot ℝ)) :
    tropDet A = Finset.univ.sup (fun σ : Equiv.Perm (Fin q) ↦ ∑ i : Fin q, A (σ i) i) := rfl

/-- Real-valued tropical determinant `max_{σ ∈ S_q} ∑_i A_{σ(i), i}` of a real square matrix. -/
noncomputable def realTropDet {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin q) ↦ ∑ i : Fin q, A (σ i) i)

theorem realTropDet_def {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    realTropDet A =
      Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin q) ↦ ∑ i : Fin q, A (σ i) i) :=
  rfl

/-- Embedding a finite real square matrix into `WithBot ℝ` commutes with `tropDet`. -/
theorem tropDet_map_coe {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    tropDet (A.map WithBot.some) = (realTropDet A : WithBot ℝ) := by
  have hsum : ∀ σ : Equiv.Perm (Fin q),
      (∑ i : Fin q, A.map WithBot.some (σ i) i) = ((∑ i : Fin q, A (σ i) i : ℝ) : WithBot ℝ) :=
    fun σ ↦ (WithBot.coe_sum Finset.univ (fun i ↦ A (σ i) i)).symm
  refine le_antisymm (Finset.sup_le fun σ _ ↦ ?_) ?_
  · rw [hsum σ]; exact WithBot.coe_le_coe.mpr
      (Finset.le_sup' (fun τ : Equiv.Perm (Fin q) ↦ ∑ i, A (τ i) i) (Finset.mem_univ σ))
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun τ : Equiv.Perm (Fin q) ↦ ∑ i : Fin q, A (τ i) i)
    rw [realTropDet_def, hσ, ← hsum σ]
    exact Finset.le_sup (f := fun τ : Equiv.Perm (Fin q) ↦ ∑ i, A.map WithBot.some (τ i) i)
      (Finset.mem_univ σ)

/-- Tropical singularity of a rectangular matrix `A : Matrix (Fin m) (Fin n) (WithBot ℝ)`. -/
def IsTropSingularRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) : Prop :=
  m ≠ n ∨ ∃ h : m = n, tropDet (h ▸ A) = ⊥ ∨ ∃ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ ∧
    (∑ i : Fin n, (h ▸ A) (σ₁ i) i) = tropDet (h ▸ A) ∧
    (∑ i : Fin n, (h ▸ A) (σ₂ i) i) = tropDet (h ▸ A)

theorem isTropSingularRect_square_iff {e : ℕ} (A : Matrix (Fin e) (Fin e) (WithBot ℝ)) :
    IsTropSingularRect A ↔ tropDet A = ⊥ ∨ ∃ σ₁ σ₂ : Equiv.Perm (Fin e), σ₁ ≠ σ₂ ∧
      (∑ i : Fin e, A (σ₁ i) i) = tropDet A ∧ (∑ i : Fin e, A (σ₂ i) i) = tropDet A := by
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩; rintro (hne | ⟨h, hcases⟩)
  · exact absurd rfl hne
  · obtain rfl : h = rfl := Subsingleton.elim h rfl; exact hcases

/-- `HasUniqueTropDetPerm A σ` states that `σ` strictly dominates all other permutations. -/
def HasUniqueTropDetPerm {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) : Prop :=
  ∀ τ : Equiv.Perm (Fin e), τ ≠ σ → ∑ i : Fin e, A (τ i) i < ∑ i : Fin e, A (σ i) i

theorem hasUniqueTropDetPerm_def {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) :
    HasUniqueTropDetPerm A σ ↔
      ∀ τ : Equiv.Perm (Fin e), τ ≠ σ → ∑ i : Fin e, A (τ i) i < ∑ i : Fin e, A (σ i) i := Iff.rfl

/-- If `HasUniqueTropDetPerm A σ`, then `realTropDet A = ∑ i, A (σ i) i`. -/
theorem HasUniqueTropDetPerm.realTropDet_eq {e : ℕ} {A : Matrix (Fin e) (Fin e) ℝ}
    {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ) :
    realTropDet A = ∑ i : Fin e, A (σ i) i := by
  rw [realTropDet_def]; refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun τ _ ↦ ?_)
    (Finset.le_sup' (fun τ : Equiv.Perm (Fin e) ↦ ∑ i, A (τ i) i) (Finset.mem_univ σ))
  by_cases hτ : τ = σ
  · subst hτ; exact le_rfl
  · exact (hσ τ hτ).le

/-- Uniqueness of the permutation achieving a strict tropical determinant maximum. -/
theorem HasUniqueTropDetPerm.unique {e : ℕ} {A : Matrix (Fin e) (Fin e) ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin e)} (h₁ : HasUniqueTropDetPerm A σ₁)
    (h₂ : HasUniqueTropDetPerm A σ₂) : σ₁ = σ₂ := by
  by_contra hne; linarith [h₁ σ₂ (Ne.symm hne), h₂ σ₁ hne]

/-- Dual potential criterion for `HasUniqueTropDetPerm`. -/
theorem hasUniqueTropDetPerm_of_potential {e : ℕ} {A : Matrix (Fin e) (Fin e) ℝ}
    {σ : Equiv.Perm (Fin e)} (z : Fin e → ℝ)
    (hz : ∀ i j : Fin e, j ≠ σ i → A j i - A (σ i) i < z j - z (σ i)) :
    HasUniqueTropDetPerm A σ := by
  intro τ hτ
  have hex : ∃ i₀ : Fin e, τ i₀ ≠ σ i₀ := by
    by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hlt : ∑ i : Fin e, (A (τ i) i - A (σ i) i) < ∑ i : Fin e, (z (τ i) - z (σ i)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hz i₀ (τ i₀) hi₀⟩
    by_cases hi : τ i = σ i
    · rw [hi, sub_self, sub_self]
    · exact (hz i (τ i) hi).le
  have hsum_z : ∑ i : Fin e, (z (τ i) - z (σ i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ z, Equiv.sum_comp σ z, sub_self]
  rw [Finset.sum_sub_distrib, hsum_z] at hlt; linarith

/-- A finite real square matrix `A` is tropically non-singular over `WithBot ℝ` iff it admits a
unique maximizing tropical determinant permutation. -/
theorem not_isTropSingularRect_map_some_iff {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) :
    ¬ IsTropSingularRect (A.map WithBot.some) ↔
      ∃ σ : Equiv.Perm (Fin e), HasUniqueTropDetPerm A σ := by
  rw [isTropSingularRect_square_iff, tropDet_map_coe]
  have hsum : ∀ σ : Equiv.Perm (Fin e),
      (∑ i : Fin e, A.map WithBot.some (σ i) i) = ((∑ i : Fin e, A (σ i) i : ℝ) : WithBot ℝ) :=
    fun σ ↦ (WithBot.coe_sum Finset.univ (fun i ↦ A (σ i) i)).symm
  refine ⟨fun hns ↦ ?_, ?_⟩
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun τ : Equiv.Perm (Fin e) ↦ ∑ i : Fin e, A (τ i) i)
    refine ⟨σ, fun τ hτ ↦ lt_of_le_of_ne ?_ fun heq ↦ hns (Or.inr ⟨τ, σ, hτ, ?_, ?_⟩)⟩
    · rw [← hσ]; exact Finset.le_sup' (fun π : Equiv.Perm (Fin e) ↦ ∑ i, A (π i) i)
        (Finset.mem_univ τ)
    · rw [hsum τ, realTropDet_def, hσ, heq]
    · rw [hsum σ, realTropDet_def, hσ]
  · rintro ⟨σ, hσ⟩ (hbot | ⟨σ₁, σ₂, hne, h1, h2⟩)
    · exact WithBot.coe_ne_bot hbot
    · rw [hsum σ₁, hσ.realTropDet_eq, WithBot.coe_eq_coe] at h1
      rw [hsum σ₂, hσ.realTropDet_eq, WithBot.coe_eq_coe] at h2
      by_cases h1σ : σ₁ = σ
      · subst h1σ; linarith [hσ σ₂ hne.symm]
      · linarith [hσ σ₁ h1σ]

/-- Column-reordered matrix `A'_{j, k} = A_{j, σ⁻¹(k)}` placing `A_{σ(i), i}` on the diagonal. -/
def reorderedMatrix {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) :
    Matrix (Fin e) (Fin e) ℝ := fun j k ↦ A j (σ.symm k)

@[simp, grind =] theorem reorderedMatrix_apply {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ)
    (σ : Equiv.Perm (Fin e)) (j k : Fin e) : reorderedMatrix A σ j k = A j (σ.symm k) := rfl

theorem reorderedMatrix_diag_apply {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ)
    (σ : Equiv.Perm (Fin e)) (i : Fin e) : reorderedMatrix A σ (σ i) (σ i) = A (σ i) i := by simp

/-- The trace of `reorderedMatrix A σ` equals `∑ i, A (σ i) i`. -/
theorem sum_diag_reorderedMatrix {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) :
    ∑ k : Fin e, reorderedMatrix A σ k k = ∑ i : Fin e, A (σ i) i := by
  rw [← Equiv.sum_comp σ (fun k ↦ reorderedMatrix A σ k k)]; simp

/-- Diagonal-normalized simplex weight matrix `m_{j, k} = A'_{j, k} - A'_{k, k}`. -/
def simplexWeightMatrix {e : ℕ} (A' : Matrix (Fin e) (Fin e) ℝ) : Matrix (Fin e) (Fin e) ℝ :=
  fun j k ↦ A' j k - A' k k

@[simp, grind =] theorem simplexWeightMatrix_apply {e : ℕ} (A' : Matrix (Fin e) (Fin e) ℝ)
    (j k : Fin e) : simplexWeightMatrix A' j k = A' j k - A' k k := rfl

/-- Every diagonal entry of `simplexWeightMatrix A'` vanishes. -/
theorem simplexWeightMatrix_diag {e : ℕ} (A' : Matrix (Fin e) (Fin e) ℝ) (k : Fin e) :
    simplexWeightMatrix A' k k = 0 := sub_self (A' k k)

theorem mkProj_col_simplexWeightMatrix {e : ℕ} (A' : Matrix (Fin e) (Fin e) ℝ) (k : Fin e) :
    mkProj (fun j ↦ simplexWeightMatrix A' j k) = mkProj (fun j ↦ A' j k) :=
  mkProj_eq_mkProj_iff.mpr ⟨-A' k k, fun _ ↦ by simp [sub_eq_add_neg]⟩

theorem image_mkProj_col_simplexWeightMatrix_reordered {e : ℕ} [DecidableEq (TropProjTorus e)]
    (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) :
    (Finset.univ.image fun k : Fin e ↦
        mkProj (fun j ↦ simplexWeightMatrix (reorderedMatrix A σ) j k)) =
      Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mkProj_col_simplexWeightMatrix,
    reorderedMatrix_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ.symm k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩

/-- Non-identity permutations have negative sum on `simplexWeightMatrix (reorderedMatrix A σ)`. -/
theorem sum_perm_simplexWeightMatrix_lt_zero {e : ℕ} {A : Matrix (Fin e) (Fin e) ℝ}
    {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ)
    {ρ : Equiv.Perm (Fin e)} (hρ : ρ ≠ 1) :
    ∑ k : Fin e, simplexWeightMatrix (reorderedMatrix A σ) (ρ k) k < 0 := by
  have hlt := hσ (ρ * σ) (fun heq ↦ hρ (mul_right_cancel (heq.trans (one_mul σ).symm)))
  rw [← Equiv.sum_comp σ (fun k ↦ simplexWeightMatrix (reorderedMatrix A σ) (ρ k) k)]
  simp only [simplexWeightMatrix_apply, reorderedMatrix_apply, Equiv.symm_apply_apply,
    Finset.sum_sub_distrib]
  change (∑ x : Fin e, A ((ρ * σ) x) x) - ∑ x : Fin e, A (σ x) x < 0; linarith

/-- A real `e × e` matrix `m` is a max-plus Kleene star matrix if `m i i = 0` and
`m i j + m j k ≤ m i k`. -/
def IsKleeneStarMatrix {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) : Prop :=
  (∀ i : Fin e, m i i = 0) ∧ ∀ i j k : Fin e, m i j + m j k ≤ m i k

theorem isKleeneStarMatrix_def {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) :
    IsKleeneStarMatrix m ↔
      (∀ i : Fin e, m i i = 0) ∧ ∀ i j k : Fin e, m i j + m j k ≤ m i k := Iff.rfl

/-- Weight of a directed walk `i → l_1 → ... → l_r → j` on `Fin e` under edge weights `m`. -/
def walkWeight {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) : Fin e → List (Fin e) → Fin e → ℝ
  | i, [], j => m i j
  | i, k :: ks, j => m i k + walkWeight m k ks j

@[simp] theorem walkWeight_nil {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) (i j : Fin e) :
    walkWeight m i [] j = m i j := rfl

@[simp] theorem walkWeight_cons {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) (i k : Fin e)
    (ks : List (Fin e)) (j : Fin e) : walkWeight m i (k :: ks) j = m i k + walkWeight m k ks j :=
  rfl

theorem walkWeight_append_cons {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) (i : Fin e)
    (l₁ : List (Fin e)) (k : Fin e) (l₂ : List (Fin e)) (j : Fin e) :
    walkWeight m i (l₁ ++ k :: l₂) j = walkWeight m i l₁ k + walkWeight m k l₂ j := by
  induction l₁ generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [ih, add_assoc]

/-- Absence of positive-weight directed cycles in `m`. -/
def HasNoPosCycles {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ) : Prop :=
  ∀ (i : Fin e) (l : List (Fin e)), walkWeight m i l i ≤ 0

/-- Real max-plus matrix multiplication `(A ⊙ B)_{i, j} = max_k (A_{i, k} + B_{k, j})`. -/
noncomputable def realTropMatMul {e : ℕ} [NeZero e] (A B : Matrix (Fin e) (Fin e) ℝ) :
    Matrix (Fin e) (Fin e) ℝ :=
  fun i j ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin e ↦ A i k + B k j)

/-- Iterated real max-plus matrix power `m^{\odot (k + 1)}`. -/
noncomputable def realTropPowSucc {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    ℕ → Matrix (Fin e) (Fin e) ℝ
  | 0 => m
  | k + 1 => realTropMatMul m (realTropPowSucc m k)

/-- Real Kleene star matrix extracted from the `(e - 1)`-th max-plus tropical power of `m`. -/
noncomputable def kleeneStarMatrix {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    Matrix (Fin e) (Fin e) ℝ := if e = 1 then 0 else realTropPowSucc m (e - 2)

private theorem map_trop_realTropPowSucc {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ)
    (k : ℕ) : (realTropPowSucc m k).map (MaxTropical.trop ∘ WithBot.some) =
      (m.map (MaxTropical.trop ∘ WithBot.some)) ^ (k + 1) := by
  induction k with
  | zero => simp [realTropPowSucc]
  | succ k ih =>
    rw [realTropPowSucc, pow_succ', ← ih]; ext i j
    exact toMaxTropVec_tropLinComb Finset.univ Finset.univ_nonempty (m i) (realTropPowSucc m k) j

/-- Embedding `kleeneStarMatrix m` into `Matrix (Fin e) (Fin e) (MaxTropical (WithBot ℝ))` equals
`((m.map (MaxTropical.trop ∘ WithBot.some)) ^ (e - 1))`. -/
theorem kleeneStarMatrix_map_trop_eq_pow {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    (kleeneStarMatrix m).map (MaxTropical.trop ∘ WithBot.some) =
      (m.map (MaxTropical.trop ∘ WithBot.some)) ^ (e - 1) := by
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (NeZero.ne e)
  unfold kleeneStarMatrix; split_ifs with he1
  · subst he1; simp only [Nat.sub_self, pow_zero]; ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0; rfl
  · rw [map_trop_realTropPowSucc, show e - 2 + 1 = e - 1 by omega]

private lemma exists_append_cons_of_not_nodup {α : Type*} {xs : List α} (h : ¬ xs.Nodup) :
    ∃ l₁ v l₂ l₃, xs = l₁ ++ v :: l₂ ++ v :: l₃ := by
  induction xs with
  | nil => exact absurd List.nodup_nil h
  | cons a as ih =>
    rw [List.nodup_cons] at h; by_cases ha : a ∈ as
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha; exact ⟨[], a, l₂, l₃, rfl⟩
    · obtain ⟨l₁, v, l₂, l₃, rfl⟩ := ih (fun hnd ↦ h ⟨ha, hnd⟩); exact ⟨a :: l₁, v, l₂, l₃, rfl⟩

private lemma exists_shorter_walk_of_not_nodup {e : ℕ} {m : Matrix (Fin e) (Fin e) ℝ}
    {i j : Fin e} {l : List (Fin e)} (hnd : ¬ (i :: l).Nodup)
    (hcyc : ∀ (v : Fin e) (mid : List (Fin e)), mid.length < l.length → walkWeight m v mid v ≤ 0) :
    ∃ l' : List (Fin e), l'.length < l.length ∧ walkWeight m i l j ≤ walkWeight m i l' j := by
  obtain ⟨l₁, v, l₂, l₃, heq⟩ := exists_append_cons_of_not_nodup hnd
  cases l₁ with
  | nil =>
    rw [List.nil_append, List.cons_append] at heq; obtain ⟨rfl, htl⟩ := List.cons.inj heq
    have hl2 : l₂.length < l.length := by have := congr_arg List.length htl; simp at this; omega
    have hl3 : l₃.length < l.length := by have := congr_arg List.length htl; simp at this; omega
    exact ⟨l₃, hl3, by rw [htl, walkWeight_append_cons]; linarith [hcyc i l₂ hl2]⟩
  | cons a as =>
    have ha : i = a := (List.cons.inj heq).1; subst ha
    have htl : l = as ++ v :: l₂ ++ v :: l₃ := by
      simpa [List.cons_append, List.append_assoc] using (List.cons.inj heq).2
    have hlen_eq := congr_arg List.length htl
    simp only [List.length_append, List.length_cons] at hlen_eq
    refine ⟨as ++ v :: l₃, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
    have hwt : walkWeight m i l j = walkWeight m i (as ++ v :: l₃) j + walkWeight m v l₂ v := by
      rw [htl, List.append_assoc, List.cons_append, walkWeight_append_cons, walkWeight_append_cons,
        walkWeight_append_cons]; ring
    linarith [hcyc v l₂ (by omega)]

private lemma walkWeight_le_realTropPowSucc {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    (hdiag : ∀ i, m i i = 0) : ∀ (k : ℕ) (i j : Fin e) (l : List (Fin e)),
      l.length ≤ k → walkWeight m i l j ≤ realTropPowSucc m k i j
  | 0, i, j, l, hl => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; simp [realTropPowSucc]
  | k + 1, i, j, [], _ => by
    have hih := walkWeight_le_realTropPowSucc hdiag k i j [] (Nat.zero_le k)
    have hle := Finset.le_sup' (fun u ↦ m i u + realTropPowSucc m k u j) (Finset.mem_univ i)
    simp only [realTropPowSucc, realTropMatMul]; linarith [hdiag i, walkWeight_nil m i j]
  | k + 1, i, j, u :: ls, hl => by
    have hih := walkWeight_le_realTropPowSucc hdiag k u j ls (Nat.le_of_succ_le_succ hl)
    have hle := Finset.le_sup' (fun q ↦ m i q + realTropPowSucc m k q j) (Finset.mem_univ u)
    simp only [realTropPowSucc, realTropMatMul, walkWeight_cons]; linarith

private lemma exists_walkWeight_eq_realTropPowSucc {e : ℕ} [NeZero e]
    (m : Matrix (Fin e) (Fin e) ℝ) : ∀ (k : ℕ) (i j : Fin e),
      ∃ l : List (Fin e), l.length = k ∧ realTropPowSucc m k i j = walkWeight m i l j
  | 0, _, _ => ⟨[], rfl, rfl⟩
  | k + 1, i, j => by
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun q : Fin e ↦ m i q + realTropPowSucc m k q j)
    obtain ⟨ls, hlen, hls⟩ := exists_walkWeight_eq_realTropPowSucc m k u j
    exact ⟨u :: ls, by simp [hlen], by simp [realTropPowSucc, realTropMatMul, hu, hls]⟩

private lemma walkWeight_le_short_of_hasNoPosCycles {e : ℕ} (he : 2 ≤ e)
    {m : Matrix (Fin e) (Fin e) ℝ} (hdiag : ∀ i, m i i = 0) (hcyc : HasNoPosCycles m) :
    ∀ (n : ℕ) (i j : Fin e) (l : List (Fin e)), l.length = n →
      ∃ l' : List (Fin e), l'.length ≤ e - 2 ∧ walkWeight m i l j ≤ walkWeight m i l' j := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j l hlen; by_cases hshort : n ≤ e - 2
    · exact ⟨l, hlen ▸ hshort, le_rfl⟩
    · by_cases hij : i = j
      · subst hij; exact ⟨[], Nat.zero_le _, by rw [walkWeight_nil, hdiag i]; exact hcyc i l⟩
      · by_cases hj_mem : j ∈ l
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hj_mem
          obtain ⟨l', hl'_len, hl'_wt⟩ := ih l₁.length (by simp at hlen; omega) i j l₁ rfl
          exact ⟨l', hl'_len, by rw [walkWeight_append_cons]; linarith [hcyc j l₂]⟩
        · have hnot_nd : ¬ (i :: l).Nodup := fun hnd ↦ by
            have hcard := Finset.card_le_card (s := (i :: l).toFinset) (t := Finset.univ.erase j)
              fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ by
                subst hxj; rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with h | h
                · exact hij h.symm
                · exact hj_mem h, Finset.mem_univ x⟩
            rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin] at hcard
            simp only [List.length_cons, hlen] at hcard; omega
          obtain ⟨l₁, hl₁, hwt⟩ := exists_shorter_walk_of_not_nodup hnot_nd fun v mid _ ↦ hcyc v mid
          obtain ⟨l', hl'_len, hl'_wt⟩ := ih l₁.length (hlen ▸ hl₁) i j l₁ rfl
          exact ⟨l', hl'_len, hwt.trans hl'_wt⟩

/-- If `m` has zero diagonal and no positive cycles, `kleeneStarMatrix m` is a Kleene star matrix
dominating `m`. -/
theorem isKleeneStarMatrix_kleeneStarMatrix {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    (hdiag : ∀ i : Fin e, m i i = 0) (hcyc : HasNoPosCycles m) :
    IsKleeneStarMatrix (kleeneStarMatrix m) ∧ ∀ i j : Fin e, m i j ≤ kleeneStarMatrix m i j := by
  by_cases he1 : e = 1
  · subst he1; refine ⟨⟨fun _ ↦ by simp [kleeneStarMatrix], fun _ _ _ ↦ by simp [kleeneStarMatrix]⟩,
      fun i j ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0; simp [kleeneStarMatrix, hdiag 0]
  · have he2 : 2 ≤ e := by have := Nat.pos_of_ne_zero (NeZero.ne e); omega
    have hks_eq : kleeneStarMatrix m = realTropPowSucc m (e - 2) := by
      unfold kleeneStarMatrix; split_ifs; rfl
    have hdom_all : ∀ (i j : Fin e) (l : List (Fin e)),
        walkWeight m i l j ≤ kleeneStarMatrix m i j := fun i j l ↦ by
      obtain ⟨l', hl'_len, hl'_wt⟩ := walkWeight_le_short_of_hasNoPosCycles he2 hdiag hcyc
        l.length i j l rfl
      rw [hks_eq]; exact hl'_wt.trans (walkWeight_le_realTropPowSucc hdiag (e - 2) i j l' hl'_len)
    have hex_wit : ∀ i j : Fin e, ∃ l : List (Fin e),
        kleeneStarMatrix m i j = walkWeight m i l j := fun i j ↦ by
      rw [hks_eq]; obtain ⟨l, -, hl⟩ := exists_walkWeight_eq_realTropPowSucc m (e - 2) i j
      exact ⟨l, hl⟩
    refine ⟨⟨fun i ↦ le_antisymm ?_ (by simpa [hdiag i] using hdom_all i i []), fun i j k ↦ ?_⟩,
      fun i j ↦ by simpa using hdom_all i j []⟩
    · obtain ⟨l, hl⟩ := hex_wit i i; rw [hl]; exact hcyc i l
    · obtain ⟨l₁, hl₁⟩ := hex_wit i j; obtain ⟨l₂, hl₂⟩ := hex_wit j k
      rw [hl₁, hl₂, ← walkWeight_append_cons]; exact hdom_all i k (l₁ ++ j :: l₂)

/-- Idempotence of Kleene star on `IsKleeneStarMatrix m`. -/
theorem kleeneStarMatrix_eq_self_of_isKleeneStarMatrix {e : ℕ} [NeZero e]
    {m : Matrix (Fin e) (Fin e) ℝ} (hm : IsKleeneStarMatrix m) :
    kleeneStarMatrix m = m ∧ (m.map (MaxTropical.trop ∘ WithBot.some)) ^ (e - 1) =
      m.map (MaxTropical.trop ∘ WithBot.some) := by
  have hmul : realTropMatMul m m = m := by
    ext i j; simp only [realTropMatMul]; refine le_antisymm ((Finset.sup'_le_iff _ _).mpr
      fun k _ ↦ hm.2 i k j) ?_
    have hle := Finset.le_sup' (fun k ↦ m i k + m k j) (Finset.mem_univ j)
    linarith [hm.1 j]
  have hpow : ∀ k : ℕ, realTropPowSucc m k = m := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [realTropPowSucc, ih, hmul]
  have hkeq : kleeneStarMatrix m = m := by
    unfold kleeneStarMatrix; split_ifs with he1
    · subst he1; ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0; simp [hm.1 0]
    · exact hpow (e - 2)
  exact ⟨hkeq, by rw [← kleeneStarMatrix_map_trop_eq_pow m, hkeq]⟩

/-- Normalized $h^*$-representation `{y ∈ ℝ^e | y 0 = 0 ∧ ∀ i ≠ j, y j - y i ≤ -m i j}`. -/
def hStarRepSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) : Set (Fin e → ℝ) :=
  {y | y 0 = 0 ∧ ∀ i j : Fin e, i ≠ j → y j - y i ≤ -m i j}

/-- Projection of `hStarRepSet m` to `TropProjTorus e`. -/
def hStarTorusSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) : Set (TropProjTorus e) :=
  mkProj '' hStarRepSet m

@[simp, grind =] theorem mem_hStarRepSet_iff {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    {y : Fin e → ℝ} :
    y ∈ hStarRepSet m ↔ y 0 = 0 ∧ ∀ i j : Fin e, i ≠ j → y j - y i ≤ -m i j := Iff.rfl

@[simp, grind =] theorem mem_hStarTorusSet_iff {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    {x : TropProjTorus e} :
    x ∈ hStarTorusSet m ↔ ∀ i j : Fin e, i ≠ j → normVec x j - normVec x i ≤ -m i j :=
  ⟨fun ⟨_, ⟨hy0, hy⟩, hxy⟩ i j hij ↦ by
      subst hxy; simpa [normVec_mkProj_apply, hy0] using hy i j hij,
    fun hx ↦ ⟨normVec x, ⟨normVec_zero_apply x, hx⟩, mkProj_normVec x⟩⟩

theorem mkProj_mem_hStarTorusSet_iff {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    {u : Fin e → ℝ} :
    mkProj u ∈ hStarTorusSet m ↔ ∀ i j : Fin e, i ≠ j → u j - u i ≤ -m i j := by
  rw [mem_hStarTorusSet_iff]; refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simp only [normVec_mkProj_apply]; constructor <;> intro h <;> linarith

/-- Classical `ℝ`-convexity of `hStarTorusSet m`. -/
theorem convex_hStarTorusSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    Convex ℝ (hStarTorusSet m) := by
  intro x hx y hy a b ha hb hab; rw [mem_hStarTorusSet_iff] at hx hy ⊢; intro i j hij
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha' := mul_le_mul_of_nonneg_left (hx i j hij) ha
  have hb' := mul_le_mul_of_nonneg_left (hy i j hij) hb
  have hrhs : -m i j = a * (-m i j) + b * (-m i j) := by rw [← add_mul, hab, one_mul]
  linarith

/-- Closedness of `hStarTorusSet m` in `TropProjTorus e`. -/
theorem isClosed_hStarTorusSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    IsClosed (hStarTorusSet m) := by
  have heq : hStarTorusSet m = ⋂ i : Fin e, ⋂ j : Fin e,
      if i ≠ j then {x | normVec x j - normVec x i ≤ -m i j} else Set.univ := by
    ext x; simp only [mem_hStarTorusSet_iff, Set.mem_iInter]
    refine forall₂_congr fun i j ↦ ?_; by_cases hij : i ≠ j <;> simp [hij]
  rw [heq]; refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_; split_ifs
  · exact isClosed_le (((continuous_apply j).comp continuous_normVec).sub
      ((continuous_apply i).comp continuous_normVec)) continuous_const
  · exact isClosed_univ

/-- Tropical convexity of `hStarTorusSet m` for any weight matrix `m`. -/
theorem isTropConvex_hStarTorusSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    IsTropConvex (hStarTorusSet m) := by
  rw [isTropConvex_iff_sup_closed]; intro v w hv hw
  rw [mkProj_mem_hStarTorusSet_iff] at hv hw ⊢; intro i j hij; simp only [Pi.sup_apply]
  rcases le_total (v j) (w j) with hj | hj
  · rw [max_eq_right hj]; linarith [le_max_right (v i) (w i), hw i j hij]
  · rw [max_eq_left hj]; linarith [le_max_left (v i) (w i), hv i j hij]

/-- For any zero-diagonal matrix `m`, `hStarTorusSet m` lies in `tconv` of the columns of `m`. -/
theorem hStarTorusSet_subset_tconv_of_diag_zero {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] {m : Matrix (Fin e) (Fin e) ℝ} (hdiag : ∀ i, m i i = 0) :
    hStarTorusSet m ⊆ tconv (Finset.univ.image fun k : Fin e ↦ mkProj (fun j ↦ m j k)) := by
  intro x hx; rw [mem_hStarTorusSet_iff] at hx
  let col : Fin e → Fin e → ℝ := fun k j ↦ m j k
  have hcomb : tropLinComb Finset.univ Finset.univ_nonempty (normVec x) col = normVec x := by
    ext i; rw [tropLinComb_apply]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro k _
      by_cases hik : i = k
      · subst hik; simp [col, hdiag i]
      · linarith [hx i k hik]
    · have hle := Finset.le_sup' (fun k ↦ normVec x k + col k i) (Finset.mem_univ i)
      have hii : normVec x i + col i i = normVec x i := by simp [col, hdiag i]
      linarith
  rw [← mkProj_normVec x, ← hcomb]
  exact mkProj_tropLinComb_mem_of_isTropConvex (isTropConvex_tconv _)
    Finset.univ Finset.univ_nonempty (normVec x) col fun k _ ↦
      mem_tconv_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- If `IsKleeneStarMatrix m`, `hStarTorusSet m` equals `tconv` of the columns of `m`. -/
theorem hStarTorusSet_eq_tconv_of_isKleeneStarMatrix {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] {m : Matrix (Fin e) (Fin e) ℝ} (hm : IsKleeneStarMatrix m) :
    hStarTorusSet m = tconv (Finset.univ.image fun k : Fin e ↦ mkProj (fun j ↦ m j k)) := by
  apply Set.Subset.antisymm (hStarTorusSet_subset_tconv_of_diag_zero hm.1)
  refine tconv_minimal (isTropConvex_hStarTorusSet m) fun y hy ↦ ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rw [mkProj_mem_hStarTorusSet_iff]; intro i j _; linarith [hm.2 i j k]

/-- For every Kleene star matrix `m`, `hStarTorusSet m` is a polytrope. -/
theorem isPolytrope_hStarTorusSet_of_isKleeneStarMatrix {e : ℕ} [NeZero e]
    {m : Matrix (Fin e) (Fin e) ℝ} (hm : IsKleeneStarMatrix m) :
    IsPolytrope (hStarTorusSet m) := by
  classical
  exact ⟨⟨Finset.univ.image fun k : Fin e ↦ mkProj (fun j ↦ m j k),
    Finset.univ_nonempty.image _, hStarTorusSet_eq_tconv_of_isKleeneStarMatrix hm⟩,
    convex_hStarTorusSet m⟩

private lemma exists_tieFree_ray_param {e : ℕ} {U : Set (Fin e → ℝ)} (hU : IsOpen U)
    {u₀ : Fin e → ℝ} (hu₀ : u₀ ∈ U) (A : Matrix (Fin e) (Fin e) ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀, u₀ + t • (fun k : Fin e ↦ (k.val : ℝ)) ∈ U ∧
      ∀ (i a b : Fin e), a ≠ b → (u₀ + t • (fun k : Fin e ↦ (k.val : ℝ))) a -
        (u₀ + t • (fun k : Fin e ↦ (k.val : ℝ))) b ≠ A a i - A b i := by
  classical
  let w : Fin e → ℝ := fun k ↦ (k.val : ℝ)
  have hcont : Continuous (fun t : ℝ ↦ u₀ + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun t : ℝ ↦ u₀ + t • w) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hcont.continuousAt (hU.mem_nhds (by simpa using hu₀))
  rw [Metric.mem_nhds_iff] at hnhds; obtain ⟨ε, hε, hball⟩ := hnhds
  let bad : Finset ℝ := (Finset.univ : Finset (Fin e × Fin e × Fin e)).image
    (fun p ↦ ((A p.2.1 p.1 - A p.2.2 p.1) - (u₀ p.2.1 - u₀ p.2.2)) / (w p.2.1 - w p.2.2))
  let posBad : Finset ℝ := bad.filter (fun r ↦ 0 < r)
  let t₀ : ℝ := if h : posBad.Nonempty then min ε (posBad.inf' h id) else ε
  have ht₀_pos : 0 < t₀ := by
    dsimp [t₀]; split_ifs with h
    · exact lt_min hε ((Finset.lt_inf'_iff h).mpr fun r hr ↦ (Finset.mem_filter.mp hr).2)
    · exact hε
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ⟨?_, fun i a b hab heq ↦ ?_⟩⟩
  · apply hball; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (by dsimp [t₀]; split_ifs <;> simp)
  · have hw_ne : w a - w b ≠ 0 := fun hsub ↦ hab (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp hsub)))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
    have ht_eq : t = ((A a i - A b i) - (u₀ a - u₀ b)) / (w a - w b) := by
      rw [eq_div_iff hw_ne]; dsimp [w]; linarith
    have ht_bad : t ∈ posBad := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i, a, b), Finset.mem_univ _, ht_eq.symm⟩, ht.1⟩
    have hle : t₀ ≤ posBad.inf' ⟨t, ht_bad⟩ id := by
      dsimp [t₀]; split_ifs with h
      · exact min_le_right _ _
      · exact absurd ⟨t, ht_bad⟩ h
    have hinf : posBad.inf' ⟨t, ht_bad⟩ id ≤ t := Finset.inf'_le id ht_bad
    linarith [ht.2.trans_le hle]

private lemma exists_uniquePerm_of_tieFree_mem_simplex {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] {A : Matrix (Fin e) (Fin e) ℝ} {z : Fin e → ℝ}
    (hz_mem : mkProj z ∈ tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)))
    (h_notie : ∀ (i a b : Fin e), a ≠ b → z a - z b ≠ A a i - A b i) :
    ∃ σ : Equiv.Perm (Fin e), HasUniqueTropDetPerm A σ ∧
      ∀ (i j : Fin e), z (σ i) - A (σ i) i ≤ z j - A j i := by
  let V_A := Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)
  have hVA : V_A.Nonempty := Finset.univ_nonempty.image _
  have hchoose : ∀ i : Fin e, ∃ r : Fin e, ∀ j : Fin e, z r - A r i ≤ z j - A j i := fun i ↦ by
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ z j - A j i)
    exact ⟨r, fun j ↦ hr ▸ Finset.inf'_le (fun k ↦ z k - A k i) (Finset.mem_univ j)⟩
  choose τ hτ using hchoose
  have hτ_uniq : ∀ (i r : Fin e), (∀ j : Fin e, z r - A r i ≤ z j - A j i) → r = τ i :=
    fun i r hr ↦ by by_contra hne; exact h_notie i r (τ i) hne (by linarith [hr (τ i), hτ i r])
  have hτ_surj : Function.Surjective τ := fun r ↦ by
    obtain ⟨v, hv, hv_min⟩ := (mem_tconv_iff_forall_coord_exists_min hVA).mp hz_mem r
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨i, (hτ_uniq i r fun j ↦ ?_).symm⟩
    have hle : z r - normVec (mkProj fun k ↦ A k i) r ≤ z j - normVec (mkProj fun k ↦ A k i) j :=
      hv_min ▸ Finset.inf'_le (fun k ↦ z k - normVec (mkProj fun q ↦ A q i) k) (Finset.mem_univ j)
    simp only [normVec_mkProj_apply] at hle; linarith
  let σ : Equiv.Perm (Fin e) :=
    Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hτ_surj, hτ_surj⟩
  refine ⟨σ, hasUniqueTropDetPerm_of_potential z fun i j hj ↦ ?_, fun i j ↦ hτ i j⟩
  have hle : z (σ i) - A (σ i) i ≤ z j - A j i := hτ i j
  exact lt_of_le_of_ne (by linarith) (fun heq ↦ h_notie i j (σ i) hj (by linarith))

private lemma formPerm_apply_of_append_cons_cons {α : Type*} [DecidableEq α]
    {pre tl : List α} {y z : α} (h : (pre ++ y :: z :: tl).Nodup) :
    (pre ++ y :: z :: tl).formPerm y = z := by
  induction pre with
  | nil => exact List.formPerm_apply_head y z tl h
  | cons a pre ih =>
    cases pre with
    | nil =>
      rw [List.singleton_append, List.formPerm_cons_cons, Equiv.Perm.mul_apply,
        List.formPerm_apply_head y z tl h.of_cons]
      exact Equiv.swap_apply_of_ne_of_ne (fun hza ↦ h.notMem (by simp [hza]))
        (fun hzy ↦ h.of_cons.notMem (by simp [hzy]))
    | cons b pre' =>
      rw [List.cons_append, List.cons_append, List.formPerm_cons_cons, Equiv.Perm.mul_apply,
        ← List.cons_append, ih h.of_cons]
      exact Equiv.swap_apply_of_ne_of_ne (fun hza ↦ h.notMem (by simp [hza]))
        (fun hzb ↦ h.of_cons.notMem (by simp [hzb]))

private lemma list_sum_map_perm_eq_walkWeight {e : ℕ} (m : Matrix (Fin e) (Fin e) ℝ)
    (ρ : Fin e → Fin e) (v : Fin e) : ∀ (pre : List (Fin e)) (y : Fin e) (tl : List (Fin e)),
      (∀ p a b s, pre ++ y :: tl = p ++ a :: b :: s → ρ a = b) →
      ρ ((y :: tl).getLast (List.cons_ne_nil y tl)) = v →
      ((y :: tl).map (fun x ↦ m x (ρ x))).sum = walkWeight m y tl v := by
  intro pre y tl; induction tl generalizing pre y with
  | nil => intro _ hlast; simp only [List.getLast_singleton] at hlast; simp [hlast]
  | cons z zs ih =>
    intro hadj hlast; simp only [List.map_cons, List.sum_cons, hadj pre y z zs rfl, walkWeight_cons]
    refine congr_arg _ (ih (pre ++ [y]) z (fun p a b s heq ↦ ?_) (by simpa using hlast))
    rw [List.append_assoc, List.singleton_append] at heq; exact hadj p a b s heq

private lemma hasNoPosCycles_of_sum_perm_neg {e : ℕ} {B : Matrix (Fin e) (Fin e) ℝ}
    (hdiag : ∀ i, B i i = 0)
    (hperm : ∀ ρ : Equiv.Perm (Fin e), ρ ≠ 1 → ∑ k : Fin e, B (ρ k) k ≤ 0) :
    HasNoPosCycles B := by
  intro v mid
  suffices ∀ n : ℕ, ∀ u : Fin e, ∀ l : List (Fin e), l.length = n → walkWeight B u l u ≤ 0 from
    this mid.length v mid rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u l hlen; cases l with
    | nil => simp [hdiag u]
    | cons w ws =>
      by_cases hnd : (u :: w :: ws).Nodup
      · let γ : Equiv.Perm (Fin e) := (u :: w :: ws).formPerm
        have hγ_ne : γ.symm ≠ 1 := fun h1 ↦ by
          have hhead : γ u = w := List.formPerm_apply_head u w ws hnd
          have huw : u = w := (γ.symm_apply_apply u).symm.trans (by rw [h1, hhead]; rfl)
          exact hnd.notMem (by simp [huw])
        have hsum_le := hperm γ.symm hγ_ne
        rw [← Equiv.sum_comp γ (fun k ↦ B (γ.symm k) k)] at hsum_le
        simp only [Equiv.symm_apply_apply] at hsum_le
        have hsum_eq : (∑ x : Fin e, B x (γ x)) = ∑ x ∈ (u :: w :: ws).toFinset, B x (γ x) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
          rw [List.mem_toFinset] at hx; rw [List.formPerm_apply_of_notMem hx, hdiag x]
        rw [hsum_eq, List.sum_toFinset _ hnd] at hsum_le
        have hmap_eq := list_sum_map_perm_eq_walkWeight B γ u [] u (w :: ws)
          (fun p a b s heq ↦ by
            simp only [List.nil_append] at heq; change (u :: w :: ws).formPerm a = b; rw [heq]
            exact formPerm_apply_of_append_cons_cons (heq ▸ hnd))
          (List.formPerm_apply_getLast u (w :: ws))
        linarith
      · obtain ⟨l', hl', hwt⟩ := exists_shorter_walk_of_not_nodup (j := u) hnd
          fun y mid hlt ↦ ih mid.length (hlen ▸ hlt) y mid rfl
        exact hwt.trans (ih l'.length (hlen ▸ hl') u l' rfl)

private def strictHStarSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    Set (TropProjTorus e) :=
  ⋂ i : Fin e, ⋂ j : Fin e, if i ≠ j then {x | normVec x j - normVec x i < -m i j} else Set.univ

private lemma isOpen_strictHStarSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    IsOpen (strictHStarSet m) :=
  isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ by
    split_ifs
    · exact isOpen_lt (((continuous_apply j).comp continuous_normVec).sub
        ((continuous_apply i).comp continuous_normVec)) continuous_const
    · exact isOpen_univ

private lemma mem_strictHStarSet_iff {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    {x : TropProjTorus e} :
    x ∈ strictHStarSet m ↔ ∀ i j : Fin e, i ≠ j → normVec x j - normVec x i < -m i j := by
  simp only [strictHStarSet, Set.mem_iInter]
  refine forall₂_congr fun i j ↦ ?_; by_cases hij : i ≠ j <;> simp [hij]

private theorem exists_strict_hStar_of_hasUniqueTropDetPerm {e : ℕ} [NeZero e]
    {A : Matrix (Fin e) (Fin e) ℝ} {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ) :
    ∃ z₀ : TropProjTorus e, z₀ ∈ strictHStarSet (simplexWeightMatrix (reorderedMatrix A σ)) := by
  let m := simplexWeightMatrix (reorderedMatrix A σ)
  by_cases he1 : e = 1
  · subst he1
    exact ⟨0, mem_strictHStarSet_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · classical
    have he2 : 2 ≤ e := by have := Nat.pos_of_ne_zero (NeZero.ne e); omega
    let nonId : Finset (Equiv.Perm (Fin e)) := Finset.univ.erase 1
    have hnonId : nonId.Nonempty := ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
      Finset.mem_erase.mpr ⟨fun h1 ↦ by
        have hv : (Equiv.swap (⟨0, by omega⟩ : Fin e) ⟨1, by omega⟩) ⟨0, by omega⟩ =
            ⟨0, by omega⟩ := by rw [h1]; rfl
        rw [Equiv.swap_apply_left] at hv; have hv0 := congr_arg Fin.val hv; simp at hv0,
        Finset.mem_univ _⟩⟩
    let M : ℝ := nonId.sup' hnonId (fun ρ ↦ ∑ k : Fin e, m (ρ k) k)
    have hM_neg : M < 0 := (Finset.sup'_lt_iff hnonId).mpr fun ρ hρ ↦
      sum_perm_simplexWeightMatrix_lt_zero hσ (Finset.mem_erase.mp hρ).1
    let δ : ℝ := (-M) / (2 * (e : ℝ))
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    let mδ : Matrix (Fin e) (Fin e) ℝ := fun i j ↦ if i = j then 0 else m i j + δ
    have hmδ_diag : ∀ i, mδ i i = 0 := fun i ↦ by simp [mδ]
    have hmδ_cyc : HasNoPosCycles mδ := hasNoPosCycles_of_sum_perm_neg hmδ_diag fun ρ hρ ↦ by
      have hle_sum : ∑ k : Fin e, mδ (ρ k) k ≤ ∑ k : Fin e, (m (ρ k) k + δ) :=
        Finset.sum_le_sum fun k _ ↦ by
          dsimp [mδ]; split_ifs with hk
          · rw [hk]; simp [m, hδ_pos.le]
          · exact le_rfl
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hle_sum
      have hρ_le : ∑ k : Fin e, m (ρ k) k ≤ M := Finset.le_sup' (fun τ ↦ ∑ k : Fin e, m (τ k) k)
        (Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ ρ⟩)
      have hed : (e : ℝ) * δ = (-M) / 2 := by
        dsimp [δ]
        field_simp [Nat.cast_ne_zero.mpr (NeZero.ne e)]
      linarith
    obtain ⟨hks, hdom⟩ := isKleeneStarMatrix_kleeneStarMatrix hmδ_diag hmδ_cyc
    refine ⟨mkProj (fun j ↦ kleeneStarMatrix mδ j 0), mem_strictHStarSet_iff.mpr fun i j hij ↦ ?_⟩
    simp only [normVec_mkProj_apply]
    have hij_dom : m i j + δ ≤ kleeneStarMatrix mδ i j := by simpa [mδ, hij] using hdom i j
    linarith [hks.2 i j 0]

/-- Inclusion `hStarTorusSet (simplexWeightMatrix (reorderedMatrix A σ)) ⊆ P_Δ` for any `A`, `σ`. -/
theorem hStarTorusSet_subset_simplex {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (A : Matrix (Fin e) (Fin e) ℝ) (σ : Equiv.Perm (Fin e)) :
    hStarTorusSet (simplexWeightMatrix (reorderedMatrix A σ)) ⊆
      tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) := by
  rw [← image_mkProj_col_simplexWeightMatrix_reordered A σ]
  exact hStarTorusSet_subset_tconv_of_diag_zero (simplexWeightMatrix_diag _)

/-- `interior P_Δ` is nonempty iff `A` admits a unique tropical-determinant permutation `σ`. -/
theorem interior_simplex_nonempty_iff_exists_uniquePerm {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] (A : Matrix (Fin e) (Fin e) ℝ) :
    (interior (tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)))).Nonempty ↔
      ∃ σ : Equiv.Perm (Fin e), HasUniqueTropDetPerm A σ := by
  let P_Δ := tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))
  refine ⟨fun ⟨x₀, hx₀⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hu₀ : normVec x₀ ∈ mkProj ⁻¹' interior P_Δ := by
      rw [Set.mem_preimage, mkProj_normVec]; exact hx₀
    obtain ⟨t₀, ht₀, hray⟩ :=
      exists_tieFree_ray_param (isOpen_interior.preimage continuous_mkProj) hu₀ A
    obtain ⟨z_in, hnotie⟩ := hray (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩
    obtain ⟨σ, hσ, -⟩ := exists_uniquePerm_of_tieFree_mem_simplex (interior_subset z_in) hnotie
    exact ⟨σ, hσ⟩
  · obtain ⟨z₀, hz₀⟩ := exists_strict_hStar_of_hasUniqueTropDetPerm hσ
    refine ⟨z₀, interior_maximal (fun _ hx ↦ hStarTorusSet_subset_simplex A σ
      (mem_hStarTorusSet_iff.mpr fun i j hij ↦ (mem_strictHStarSet_iff.mp hx i j hij).le))
      (isOpen_strictHStarSet _) hz₀⟩

/-- When `HasUniqueTropDetPerm A σ`, `hStarTorusSet (simplexWeightMatrix (reorderedMatrix A σ))`
equals `closure (interior P_Δ)`. -/
theorem hStarTorusSet_eq_closure_interior_simplex {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] {A : Matrix (Fin e) (Fin e) ℝ} {σ : Equiv.Perm (Fin e)}
    (hσ : HasUniqueTropDetPerm A σ) :
    hStarTorusSet (simplexWeightMatrix (reorderedMatrix A σ)) =
      closure (interior (tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)))) := by
  let m := simplexWeightMatrix (reorderedMatrix A σ)
  let P_Δ := tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))
  apply Set.Subset.antisymm
  · obtain ⟨z₀, hz₀⟩ := exists_strict_hStar_of_hasUniqueTropDetPerm hσ
    have hO_int : strictHStarSet m ⊆ interior P_Δ := interior_maximal
      (fun _ hx ↦ hStarTorusSet_subset_simplex A σ (mem_hStarTorusSet_iff.mpr fun i j hij ↦
        (mem_strictHStarSet_iff.mp hx i j hij).le)) (isOpen_strictHStarSet m)
    intro x hx; rw [mem_closure_iff]; intro U hU hxU
    let γ : ℝ → TropProjTorus e := fun t ↦ mkProj ((1 - t) • normVec x + t • normVec z₀)
    have hγ_cont : Continuous γ := continuous_mkProj.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hnhds : γ ⁻¹' U ∈ nhds 0 :=
      hγ_cont.continuousAt (hU.mem_nhds (by simpa [γ] using hxU))
    rw [Metric.mem_nhds_iff] at hnhds; obtain ⟨ε, hε, hball⟩ := hnhds
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have htU : γ t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε))
    refine ⟨γ t, htU, hO_int (mem_strictHStarSet_iff.mpr fun i j hij ↦ ?_)⟩
    simp only [γ, normVec_mkProj_apply, Pi.add_apply, Pi.smul_apply, normVec_zero_apply,
      smul_eq_mul, mul_zero, add_zero, sub_zero]
    have hx_le := mul_le_mul_of_nonneg_left (mem_hStarTorusSet_iff.mp hx i j hij)
      (sub_nonneg.mpr ht1.le)
    have hz_lt := mul_lt_mul_of_pos_left (mem_strictHStarSet_iff.mp hz₀ i j hij) ht0
    have hrhs : -m i j = (1 - t) * (-m i j) + t * (-m i j) := by ring
    linarith
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_hStarTorusSet m)
    have hux : normVec x ∈ mkProj ⁻¹' interior P_Δ := by
      rw [Set.mem_preimage, mkProj_normVec]; exact hx
    obtain ⟨t₀, ht₀, hray⟩ :=
      exists_tieFree_ray_param (isOpen_interior.preimage continuous_mkProj) hux A
    rw [mem_hStarTorusSet_iff]; intro i j _; by_contra hgt; push Not at hgt
    let w : Fin e → ℝ := fun k ↦ (k.val : ℝ)
    let δ : ℝ := (normVec x j - normVec x i) - (-m i j)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let t : ℝ := min (t₀ / 2) (δ / (2 * (|w j - w i| + 1)))
    have ht_pos : 0 < t := lt_min (half_pos ht₀) (div_pos hδ (by positivity))
    obtain ⟨hz_in, hnotie⟩ :=
      hray t ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self ht₀)⟩
    obtain ⟨σ_z, hσ_z, hz_min⟩ :=
      exists_uniquePerm_of_tieFree_mem_simplex (interior_subset hz_in) hnotie
    rw [hσ_z.unique hσ] at hz_min; have hmin_ij := hz_min (σ.symm j) i
    simp only [Equiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmin_ij
    have hm_ij : -m i j = A j (σ.symm j) - A i (σ.symm j) := by
      simp [m, simplexWeightMatrix_apply, reorderedMatrix_apply]
    have ht_bound : t * |w j - w i| < δ := by
      have hden : 0 < 2 * (|w j - w i| + 1) := by positivity
      have h2 := (le_div_iff₀ hden).mp (min_le_right (t₀ / 2) (δ / (2 * (|w j - w i| + 1))))
      have h3 : 0 ≤ |w j - w i| := abs_nonneg _; nlinarith
    have h4 : -(t * |w j - w i|) ≤ t * (w j - w i) := by have := neg_abs_le (w j - w i); nlinarith
    dsimp [δ, w] at ht_bound h4 ⊢; linarith

/-! ### 3. Maximum Inscribed Ball Linear Program for Simplices & General Polytopes -/

/-- Feasibility of `(R, x₀)` for the maximum inscribed tropical ball linear program of `m`. -/
def IsMaxBallLPFeasible {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ)
    (R : ℝ) (x₀ : Fin e → ℝ) : Prop :=
  (∀ i : Fin e, i ≠ 0 → (x₀ i + R) - x₀ 0 ≤ -m 0 i) ∧
    (∀ j : Fin e, j ≠ 0 → x₀ 0 - (x₀ j - R) ≤ -m j 0) ∧
    (∀ i j : Fin e, i ≠ 0 → j ≠ 0 → i ≠ j → (x₀ j + R) - x₀ i ≤ -m i j) ∧ x₀ 0 = 0

theorem isMaxBallLPFeasible_def {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ)
    (R : ℝ) (x₀ : Fin e → ℝ) : IsMaxBallLPFeasible m R x₀ ↔
      (∀ i : Fin e, i ≠ 0 → (x₀ i + R) - x₀ 0 ≤ -m 0 i) ∧
      (∀ j : Fin e, j ≠ 0 → x₀ 0 - (x₀ j - R) ≤ -m j 0) ∧
      (∀ i j : Fin e, i ≠ 0 → j ≠ 0 → i ≠ j → (x₀ j + R) - x₀ i ≤ -m i j) ∧ x₀ 0 = 0 := Iff.rfl

/-- Uniform off-diagonal characterization of `IsMaxBallLPFeasible m R x₀`. -/
theorem isMaxBallLPFeasible_iff_forall_ne {e : ℕ} [NeZero e]
    {m : Matrix (Fin e) (Fin e) ℝ} {R : ℝ} {x₀ : Fin e → ℝ} :
    IsMaxBallLPFeasible m R x₀ ↔ x₀ 0 = 0 ∧ ∀ a b : Fin e, a ≠ b → (x₀ b - x₀ a) + R ≤ -m a b := by
  refine ⟨fun ⟨h1, h2, h3, hx0⟩ ↦ ⟨hx0, fun a b hab ↦ ?_⟩, fun ⟨hx0, hall⟩ ↦
    ⟨fun i hi ↦ by linarith [hall 0 i hi.symm], fun j hj ↦ by linarith [hall j 0 hj],
      fun i j _ _ hij ↦ by linarith [hall i j hij], hx0⟩⟩
  by_cases ha : a = 0
  · subst ha; linarith [h1 b hab.symm]
  · by_cases hb : b = 0
    · subst hb; linarith [h2 a ha]
    · linarith [h3 a b ha hb hab]

/-- Equivalence between `IsMaxBallLPFeasible m R x₀` and `tropBall (mkProj x₀) R ⊆ hStarTorusSet m`
(`0 ≤ R`). -/
theorem isMaxBallLPFeasible_iff_tropBall_subset_hStarTorusSet {e : ℕ} [NeZero e]
    (m : Matrix (Fin e) (Fin e) ℝ) {R : ℝ} (hR : 0 ≤ R) (x₀ : Fin e → ℝ) :
    IsMaxBallLPFeasible m R x₀ ↔ x₀ 0 = 0 ∧ tropBall (mkProj x₀) R ⊆ hStarTorusSet m := by
  rw [isMaxBallLPFeasible_iff_forall_ne]
  refine and_congr_right fun _ ↦ ⟨fun hall y hy ↦ ?_, fun hsub a b hab ↦ ?_⟩
  · rw [mem_tropBall_iff, ← mkProj_normVec y, tropDist_mkProj, rawTropDist_le_iff] at hy
    exact mem_hStarTorusSet_iff.mpr fun a b hab ↦ by linarith [hy a b, hall a b hab]
  · have hmem := hsub (tropBallVertex_mem_tropBall (mkProj x₀) hR b)
    rw [tropBallVertex_def, ← map_add, mkProj_mem_hStarTorusSet_iff] at hmem
    have hab' := hmem a b hab
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab] at hab'; linarith

/-- Pairwise upper bound `2 * R ≤ -m a b - m b a` for any LP-feasible radius `R` (`a ≠ b`). -/
theorem two_mul_le_of_isMaxBallLPFeasible {e : ℕ} [NeZero e] {m : Matrix (Fin e) (Fin e) ℝ}
    {R : ℝ} {x₀ : Fin e → ℝ} (hfeas : IsMaxBallLPFeasible m R x₀) {a b : Fin e} (hab : a ≠ b) :
    2 * R ≤ -m a b - m b a := by
  have hall := (isMaxBallLPFeasible_iff_forall_ne.mp hfeas).2
  linarith [hall a b hab, hall b a hab.symm]

/-- For closed `S` and `0 < R`, `tropBall x₀ R ⊆ closure (interior S) ↔ tropBall x₀ R ⊆ S`. -/
theorem tropBall_subset_closure_interior_iff {e : ℕ} [NeZero e] {S : Set (TropProjTorus e)}
    (hS : IsClosed S) {x₀ : TropProjTorus e} {R : ℝ} (hR : 0 < R) :
    tropBall x₀ R ⊆ closure (interior S) ↔ tropBall x₀ R ⊆ S :=
  ⟨fun h ↦ h.trans ((closure_mono interior_subset).trans hS.closure_eq.subset), fun h ↦ by
    rw [← closure_openTropBall_eq_tropBall x₀ hR]
    exact closure_mono (interior_maximal ((openTropBall_subset_tropBall x₀ R).trans h)
      (isOpen_openTropBall x₀ R))⟩

/-- Maximum inscribed tropical balls of closed `S` coincide with those of `closure (interior S)`. -/
theorem isMaxInscribedBall_closure_interior_iff {e : ℕ} [NeZero e] {S : Set (TropProjTorus e)}
    (hS : IsClosed S) {x₀ : TropProjTorus e} {R : ℝ} :
    IsMaxInscribedBall (closure (interior S)) x₀ R ↔ IsMaxInscribedBall S x₀ R := by
  simp only [isMaxInscribedBall_iff]
  refine and_congr_right fun hR ↦ and_congr (tropBall_subset_closure_interior_iff hS hR) ?_
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun hR' ↦
    by rw [tropBall_subset_closure_interior_iff hS hR']

private lemma exists_pos_tropBall_subset_of_mem_interior {e : ℕ} [NeZero e]
    {S : Set (TropProjTorus e)} {x : TropProjTorus e} (hx : x ∈ interior S) :
    ∃ r : ℝ, 0 < r ∧ tropBall x r ⊆ S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  have hx_nhds : (chartContinuousLinearEquiv d).symm ⁻¹' S ∈
      nhds (chartContinuousLinearEquiv d x) :=
    (chartContinuousLinearEquiv d).symm.continuous.continuousAt (by
      rw [(chartContinuousLinearEquiv d).symm_apply_apply]; exact mem_interior_iff_mem_nhds.mp hx)
  rw [Metric.mem_nhds_iff] at hx_nhds; obtain ⟨ε, hε, hsub⟩ := hx_nhds
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  have hdist : dist (chartContinuousLinearEquiv d y) (chartContinuousLinearEquiv d x) < ε := by
    rw [dist_eq_norm, norm_sub_rev, chartContinuousLinearEquiv_apply,
      chartContinuousLinearEquiv_apply]
    exact ((norm_chartLinearEquiv_sub_le_tropDist x y).trans (mem_tropBall_iff.mp hy)).trans_lt
      (half_lt_self hε)
  have hpre := hsub hdist
  rwa [Set.mem_preimage, (chartContinuousLinearEquiv d).symm_apply_apply] at hpre

/-- Existence of a maximum inscribed tropical ball for any compact closed tropically convex subset
`P ⊆ TropProjTorus e` (`2 ≤ e`) with nonempty interior. -/
theorem exists_isMaxInscribedBall_of_isCompact {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {P : Set (TropProjTorus e)} (hK : IsCompact P) (hC : IsClosed P) (hconv : IsTropConvex P)
    (hne : (interior P).Nonempty) : ∃ x₀ R, IsMaxInscribedBall P x₀ R := by
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨r₁, hr₁, hsub₁⟩ := exists_pos_tropBall_subset_of_mem_interior hx₁
  obtain ⟨B, hB⟩ :=
    (hK.image (continuous_tropDist.comp (continuous_const.prodMk continuous_id))).bddAbove
  let D : ℝ := max B 0
  have hP_bound : ∀ y ∈ P, tropDist x₁ y ≤ D := fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)
  let vertMap : Fin e → TropProjTorus e × ℝ → TropProjTorus e :=
    fun k p ↦ mkProj (normVec p.1 + p.2 • (Pi.single k (1 : ℝ) : Fin e → ℝ))
  have hv_eq : ∀ (k : Fin e) (p : TropProjTorus e × ℝ), vertMap k p = tropBallVertex p.1 p.2 k := by
    intro k p; simp only [vertMap, map_add, mkProj_normVec, tropBallVertex_def]
    congr 2; ext i; by_cases hik : i = k <;> simp [hik]
  have hv_cont : ∀ k : Fin e, Continuous (vertMap k) := fun k ↦ continuous_mkProj.comp
    ((continuous_normVec.comp continuous_fst).add (continuous_snd.smul continuous_const))
  let F : Set (TropProjTorus e × ℝ) := {p | 0 ≤ p.2} ∩ ⋂ k : Fin e, vertMap k ⁻¹' P
  have hF_iff : ∀ p : TropProjTorus e × ℝ, p ∈ F ↔ 0 ≤ p.2 ∧ tropBall p.1 p.2 ⊆ P := fun p ↦ by
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, hv_eq]
    exact ⟨fun ⟨hr, hk⟩ ↦ ⟨hr, (tropBall_subset_iff_forall_tropBallVertex_mem hconv p.1 hr).mpr hk⟩,
      fun ⟨hr, hsub⟩ ↦ ⟨hr, (tropBall_subset_iff_forall_tropBallVertex_mem hconv p.1 hr).mp hsub⟩⟩
  have hF_closed : IsClosed F := (isClosed_le continuous_const continuous_snd).inter
    (isClosed_iInter fun k ↦ hC.preimage (hv_cont k))
  have hF_sub : F ⊆ P ×ˢ Set.Icc 0 D := fun p hp ↦ by
    obtain ⟨hr, hsub⟩ := (hF_iff p).mp hp; refine ⟨hsub (center_mem_tropBall p.1 hr), hr, ?_⟩
    let j0 : Fin e := ⟨0, by omega⟩; let j1 : Fin e := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have hv := congr_arg Fin.val h; simp [j0, j1] at hv
    have hd2 := tropDist_tropBallVertex_eq_two_mul p.1 hr hj01
    have hv0 := hP_bound _ (hsub (tropBallVertex_mem_tropBall p.1 hr j0))
    have hv1 := hP_bound _ (hsub (tropBallVertex_mem_tropBall p.1 hr j1))
    have htri :=
      tropDist_triangle (tropBallVertex p.1 p.2 j0) x₁ (tropBallVertex p.1 p.2 j1)
    rw [tropDist_comm _ x₁] at htri; linarith
  have hF_comp : IsCompact F := (hK.prod isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  have hx₁_F : (x₁, r₁) ∈ F := (hF_iff (x₁, r₁)).mpr ⟨hr₁.le, hsub₁⟩
  obtain ⟨⟨x₀, R⟩, hopt_mem, hopt_max⟩ :=
    hF_comp.exists_isMaxOn ⟨(x₁, r₁), hx₁_F⟩ continuous_snd.continuousOn
  have hr₁_le : r₁ ≤ R := hopt_max hx₁_F
  exact ⟨x₀, R, by linarith, ((hF_iff (x₀, R)).mp hopt_mem).2,
    fun x R' hR' hsub' ↦ hopt_max ((hF_iff (x, R')).mpr ⟨hR'.le, hsub'⟩)⟩

/-- Simplex Maximum Inscribed Ball LP Equivalence (`0 < R`, `x₀ 0 = 0`, `HasUniqueTropDetPerm`). -/
theorem isMaxBallLPFeasible_simplex_iff {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    {A : Matrix (Fin e) (Fin e) ℝ} {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ)
    {R : ℝ} (hR : 0 < R) {x₀ : Fin e → ℝ} (hx₀ : x₀ 0 = 0) :
    let m := simplexWeightMatrix (reorderedMatrix A σ)
    let P_Δ := tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))
    (IsMaxBallLPFeasible m R x₀ ↔ tropBall (mkProj x₀) R ⊆ closure (interior P_Δ)) ∧
      (IsMaxBallLPFeasible m R x₀ ↔ tropBall (mkProj x₀) R ⊆ P_Δ) := by
  intro m P_Δ
  have h1 : IsMaxBallLPFeasible m R x₀ ↔ tropBall (mkProj x₀) R ⊆ closure (interior P_Δ) := by
    rw [isMaxBallLPFeasible_iff_tropBall_subset_hStarTorusSet m hR.le,
      hStarTorusSet_eq_closure_interior_simplex hσ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx₀, h⟩⟩
  exact ⟨h1, h1.trans (tropBall_subset_closure_interior_iff (isClosed_tconv _) hR)⟩

/-- Optimal attainment for the Simplex Maximum Inscribed Ball Linear Program (`2 ≤ e`). -/
theorem exists_isMaxBallLPFeasible_optimal_simplex {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] (he : 2 ≤ e) {A : Matrix (Fin e) (Fin e) ℝ}
    {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ) :
    let m := simplexWeightMatrix (reorderedMatrix A σ)
    let P_Δ := tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))
    ∃ (R : ℝ) (x₀ : Fin e → ℝ),
      0 < R ∧ IsMaxBallLPFeasible m R x₀ ∧ (∀ R' x₀', IsMaxBallLPFeasible m R' x₀' → R' ≤ R) ∧
      IsMaxInscribedBall P_Δ (mkProj x₀) R ∧
      IsMaxInscribedBall (closure (interior P_Δ)) (mkProj x₀) R := by
  intro m P_Δ
  obtain ⟨c, R, hmax⟩ := exists_isMaxInscribedBall_of_isCompact he (isCompact_tconv _)
    (isClosed_tconv _) (isTropConvex_tconv _)
    ((interior_simplex_nonempty_iff_exists_uniquePerm A).mpr ⟨σ, hσ⟩)
  let x₀ : Fin e → ℝ := normVec c
  have hmax_proj : IsMaxInscribedBall P_Δ (mkProj x₀) R := by rwa [mkProj_normVec]
  have hfeas : IsMaxBallLPFeasible m R x₀ :=
    (isMaxBallLPFeasible_simplex_iff hσ hmax_proj.1 (normVec_zero_apply c)).2.mpr hmax_proj.2.1
  refine ⟨R, x₀, hmax_proj.1, hfeas, fun R' x₀' hfeas' ↦ ?_, hmax_proj,
    (isMaxInscribedBall_closure_interior_iff (isClosed_tconv _)).mpr hmax_proj⟩
  rcases le_or_gt R' 0 with hle | hgt
  · linarith [hmax_proj.1]
  · exact hmax_proj.2.2 (mkProj x₀') R' hgt
      ((isMaxBallLPFeasible_simplex_iff hσ hgt hfeas'.2.2.2).2.mp hfeas')

/-- The tropical simplicial complex `Δ_P` generated by nonempty subsets of `V` of size `≤ e`. -/
noncomputable def tropSimplicialComplex {e : ℕ} (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) := by
  classical exact (V.powerset.filter fun V' ↦ V'.Nonempty ∧ V'.card ≤ e).image tconv

@[simp, grind =] theorem mem_tropSimplicialComplex_iff {e : ℕ} {V : Finset (TropProjTorus e)}
    {P' : Set (TropProjTorus e)} :
    P' ∈ tropSimplicialComplex V ↔ ∃ V' ⊆ V, V'.Nonempty ∧ V'.card ≤ e ∧ tconv V' = P' := by
  classical simp [tropSimplicialComplex, and_assoc]

/-- Tropical Carathéodory Theorem: for `e ≤ V.card`,
`tconv V = ⋃ V_Δ ∈ V.powersetCard e, tconv V_Δ`. -/
theorem tconv_eq_biUnion_powersetCard {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : e ≤ V.card) : tconv V = ⋃ V_Δ ∈ V.powersetCard e, tconv V_Δ := by
  apply Set.Subset.antisymm _ (Set.iUnion₂_subset fun V_Δ hVΔ ↦
    tconv_mono (Finset.mem_powersetCard.mp hVΔ).1)
  intro x hx; classical
  have hVne : V.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne e)) hV)
  obtain ⟨a, rfl⟩ := (mem_tconv_iff_exists_tropLinComb hVne).mp hx
  have hach : ∀ i : Fin e, ∃ u ∈ V,
      V.sup' hVne (fun q ↦ a q + normVec q i) = a u + normVec u i := fun i ↦
    Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q i)
  choose f hfV hf_eq using hach
  let W₀ : Finset (TropProjTorus e) := Finset.univ.image f
  obtain ⟨V_Δ, hW₀_VΔ, hVΔ_V, hVΔ_card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.image_subset_iff.mpr fun i _ ↦ hfV i)
    (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])) hV
  have hVΔ_ne : V_Δ.Nonempty :=
    Finset.card_pos.mp (by rw [hVΔ_card]; exact Nat.pos_of_ne_zero (NeZero.ne e))
  refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hVΔ_V, hVΔ_card⟩) ?_
  rw [mem_tconv_iff_exists_tropLinComb hVΔ_ne]
  refine ⟨a, congr_arg mkProj (funext fun i ↦ ?_)⟩
  simp only [tropLinComb_apply]; refine le_antisymm ?_ ((Finset.sup'_le_iff hVΔ_ne _).mpr
    fun u hu ↦ Finset.le_sup' (fun q ↦ a q + normVec q i) (hVΔ_V hu))
  rw [hf_eq i]; exact Finset.le_sup' (fun q ↦ a q + normVec q i)
    (hW₀_VΔ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

/-- Tropical Helly-Ball Reduction (`0 < R`). -/
theorem tropBall_subset_tconv_iff_exists_powersetCard {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {x₀ : TropProjTorus e} {R : ℝ} (hR : 0 < R) :
    tropBall x₀ R ⊆ tconv V ↔ ∃ V_Δ ∈ V.powersetCard e, tropBall x₀ R ⊆ tconv V_Δ :=
  ⟨fun hsub ↦ by
    obtain ⟨V_Δ, hsubV, hcard, hball⟩ := exists_subset_card_eq_and_tropBall_subset hR hsub
    exact ⟨V_Δ, Finset.mem_powersetCard.mpr ⟨hsubV, hcard⟩, hball⟩,
    fun ⟨V_Δ, hmem, hball⟩ ↦ hball.trans (tconv_mono (Finset.mem_powersetCard.mp hmem).1)⟩

/-- If `interior (tconv W)` is nonempty, then `e ≤ W.card`. -/
theorem card_le_of_interior_tconv_nonempty {e : ℕ} [NeZero e] {W : Finset (TropProjTorus e)}
    (hne : (interior (tconv W)).Nonempty) : e ≤ W.card := by
  obtain ⟨_, hx⟩ := hne; obtain ⟨_, hr, hsub⟩ := exists_pos_tropBall_subset_of_mem_interior hx
  exact card_le_of_tropBall_subset_tconv hr hsub

/-- Any `e`-element set `V_Δ` whose `tconv` contains a positive-radius ball generates a simplex. -/
theorem isTropicalSimplex_tconv_of_tropBall_subset {e : ℕ} [NeZero e]
    {V_Δ : Finset (TropProjTorus e)} (hcard : V_Δ.card = e) {x₀ : TropProjTorus e} {R : ℝ}
    (hR : 0 < R) (hsub : tropBall x₀ R ⊆ tconv V_Δ) : IsTropicalSimplex (tconv V_Δ) :=
  ⟨V_Δ, ⟨rfl, fun _ hW ↦ by
    have hle := card_le_of_tropBall_subset_tconv hR (hsub.trans hW.symm.subset); omega⟩, hcard⟩

/-- Decomposition of `closure (interior (tconv V))` over `V_Δ ∈ V.powersetCard e`. -/
theorem closure_interior_tconv_eq_biUnion_powersetCard {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (V : Finset (TropProjTorus e)) :
    closure (interior (tconv V)) = ⋃ V_Δ ∈ V.powersetCard e, closure (interior (tconv V_Δ)) := by
  apply Set.Subset.antisymm _ (Set.iUnion₂_subset fun V_Δ hVΔ ↦
    closure_mono (interior_mono (tconv_mono (Finset.mem_powersetCard.mp hVΔ).1)))
  refine closure_minimal (fun x hx ↦ ?_)
    (Set.Finite.isClosed_biUnion (V.powersetCard e).finite_toSet fun _ _ ↦ isClosed_closure)
  obtain ⟨r, hr, hsub⟩ := exists_pos_tropBall_subset_of_mem_interior hx
  obtain ⟨V_Δ, hmem, hball⟩ := (tropBall_subset_tconv_iff_exists_powersetCard hr).mp hsub
  refine Set.mem_biUnion hmem (subset_closure (interior_mono hball ?_))
  rw [interior_tropBall_eq_openTropBall he]; exact center_mem_openTropBall x hr

/-- Maximum Inscribed Ball Reduction to `e`-Element Simplices (`2 ≤ e`). -/
theorem exists_isMaxInscribedBall_of_powersetCard {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {V : Finset (TropProjTorus e)} (hne : (interior (tconv V)).Nonempty) :
    ∃ V_Δ ∈ V.powersetCard e, ∃ (x₀ : TropProjTorus e) (R : ℝ),
      IsMaxInscribedBall (tconv V_Δ) x₀ R ∧ IsMaxInscribedBall (tconv V) x₀ R ∧
      IsMaxInscribedBall (closure (interior (tconv V))) x₀ R := by
  obtain ⟨x₀, R, hmax⟩ := exists_isMaxInscribedBall_of_isCompact he (isCompact_tconv V)
    (isClosed_tconv V) (isTropConvex_tconv V) hne
  obtain ⟨V_Δ, hmem, hball⟩ := (tropBall_subset_tconv_iff_exists_powersetCard hmax.1).mp hmax.2.1
  exact ⟨V_Δ, hmem, x₀, R, ⟨hmax.1, hball, fun x R' hR' hsub' ↦
    hmax.2.2 x R' hR' (hsub'.trans (tconv_mono (Finset.mem_powersetCard.mp hmem).1))⟩,
    hmax, (isMaxInscribedBall_closure_interior_iff (isClosed_tconv V)).mpr hmax⟩

end Papers.arxiv_2303_02539
