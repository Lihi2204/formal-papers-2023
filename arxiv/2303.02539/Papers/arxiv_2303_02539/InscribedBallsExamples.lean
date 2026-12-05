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

public import Papers.arxiv_2303_02539.InscribedBalls

import Mathlib.Tactic.FinCases

/-!
# Worked Concrete Inscribed-Ball Examples in Dimensions 3 and 4

This module formalizes the paper's worked maximum inscribed tropical ball examples in
$\mathbb{R}^3 / \mathbb{R}\mathbf{1}$ and $\mathbb{R}^4 / \mathbb{R}\mathbf{1}$
(`ex36Matrix`, `ex310Vertices`, `ex311Matrix`), including the source erratum on the printed
center in `\label{ex:ncpoly2}` (`ex311_printedCenter_not_feasible`, `ex311_isMaxInscribedBall_iff`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02539.ex36Matrix`, `Papers.arxiv_2303_02539.ex36Vertices`,
  `Papers.arxiv_2303_02539.ex36_realTropDet`, `Papers.arxiv_2303_02539.ex36_weightMatrix`,
  `Papers.arxiv_2303_02539.ex36_isMaxInscribedBall_iff`
* `Papers.arxiv_2303_02539.ex310Vertices`, `Papers.arxiv_2303_02539.ex310_isMaxInscribedBall`
* `Papers.arxiv_2303_02539.ex311Matrix`, `Papers.arxiv_2303_02539.ex311Vertices`,
  `Papers.arxiv_2303_02539.ex311_realTropDet`, `Papers.arxiv_2303_02539.ex311_weightMatrix`,
  `Papers.arxiv_2303_02539.ex311_isMaxInscribedBall_iff`,
  `Papers.arxiv_2303_02539.ex311_printedCenter_not_feasible`

## Source correspondence

* `\label{ex:tdet}`,
  `\label{ex:ncpoly2}`: `ex36_realTropDet`, `ex36_weightMatrix`, `ex36_isMaxInscribedBall_iff`,
  `ex310_isMaxInscribedBall`, `ex311_realTropDet`, `ex311_weightMatrix`,
  `ex311_isMaxInscribedBall_iff`, `ex311_printedCenter_not_feasible`.

## Formalization Notes

* In `\label{ex:ncpoly2}` (arXiv:2303.02539, line 897), the printed center $(0, 0.5, 2, 0.5)$ for
  $R = 0.5$ violates $(x_0^2 + R) - x_0^4 \le -4$ and lies outside $P_\Delta$
  (`ex311_printedCenter_not_feasible`); optimal centers $(0, 1/2, 2, t)$ hold iff $t \in [5, 13/2]$
  (`ex311_isMaxInscribedBall_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

private lemma isMaxInscribedBall_simplex_iff_lp {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    {A : Matrix (Fin e) (Fin e) ℝ} {σ : Equiv.Perm (Fin e)} (hσ : HasUniqueTropDetPerm A σ)
    {R : ℝ} (hR : 0 < R) {a b : Fin e} (hab : a ≠ b)
    (htight : -simplexWeightMatrix (reorderedMatrix A σ) a b -
      simplexWeightMatrix (reorderedMatrix A σ) b a = 2 * R)
    {x₀ : Fin e → ℝ} (hx₀ : x₀ 0 = 0) :
    IsMaxInscribedBall (tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)))
      (mkProj x₀) R ↔ IsMaxBallLPFeasible (simplexWeightMatrix (reorderedMatrix A σ)) R x₀ := by
  have hball := (isMaxBallLPFeasible_simplex_iff hσ hR hx₀).2
  rw [isMaxInscribedBall_iff]; refine ⟨fun h ↦ hball.mpr h.2.1, fun hf ↦ ⟨hR, hball.mp hf, ?_⟩⟩
  intro x R' hR' hsub; rw [← mkProj_normVec x] at hsub
  have hf' := (isMaxBallLPFeasible_simplex_iff hσ hR' (normVec_zero_apply x)).2.mpr hsub
  linarith [two_mul_le_of_isMaxBallLPFeasible hf' hab]

/-- Column matrix `A` for the polytrope simplex `{(0,0,0), (0,2,5), (0,3,1)}` in
`TropProjTorus 3`. -/
def ex36Matrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 2, 3], ![0, 5, 1]]

/-- Vertex set of `ex36Matrix` in `TropProjTorus 3`. -/
noncomputable def ex36Vertices : Finset (TropProjTorus 3) := by
  classical exact Finset.univ.image (fun i : Fin 3 ↦ mkProj (fun j ↦ ex36Matrix j i))

/-- `Equiv.swap 1 2` is the unique tropical-determinant permutation of `ex36Matrix` (`tdet = 8`). -/
theorem ex36_realTropDet :
    HasUniqueTropDetPerm ex36Matrix (Equiv.swap 1 2) ∧ realTropDet ex36Matrix = 8 := by
  have hσ : HasUniqueTropDetPerm ex36Matrix (Equiv.swap 1 2) :=
    hasUniqueTropDetPerm_of_potential ![0, 3 / 2, 2] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [ex36Matrix, Equiv.swap_apply_def] <;> norm_num
  refine ⟨hσ, ?_⟩
  rw [hσ.realTropDet_eq, Fin.sum_univ_three]; simp [ex36Matrix, Equiv.swap_apply_def]; norm_num

/-- Kleene star weight matrix `[[0, -3, -5], [0, 0, -3], [0, -2, 0]]` for `ex36Matrix`. -/
theorem ex36_weightMatrix :
    simplexWeightMatrix (reorderedMatrix ex36Matrix (Equiv.swap 1 2)) =
      Matrix.of ![![0, -3, -5], ![0, 0, -3], ![0, -2, 0]] := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [ex36Matrix, Equiv.swap_apply_def] <;> norm_num

/-- Characterization of maximum inscribed balls of `tconv ex36Vertices` along `(0, 3/2, t)`. -/
theorem ex36_isMaxInscribedBall_iff (t : ℝ) :
    IsMaxInscribedBall (tconv ex36Vertices) (mkProj ![0, 3 / 2, t]) (3 / 2) ↔
      t ∈ Set.Icc (3 / 2) 3 := by
  classical
  have hV : ex36Vertices =
      Finset.univ.image (fun i : Fin 3 ↦ mkProj (fun j ↦ ex36Matrix j i)) := by
    ext y; simp [ex36Vertices]
  rw [hV, isMaxInscribedBall_simplex_iff_lp ex36_realTropDet.1 (by norm_num)
    (by decide : (0 : Fin 3) ≠ 1) (by rw [ex36_weightMatrix]; norm_num) rfl,
    ex36_weightMatrix, isMaxBallLPFeasible_iff_forall_ne, Set.mem_Icc]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ⟨rfl, fun a b hab ↦ ?_⟩⟩
  · have h20 := hall 2 0 (by decide); have h12 := hall 1 2 (by decide)
    norm_num at h20 h12; exact ⟨by linarith, by linarith⟩
  · fin_cases a <;> fin_cases b <;> simp_all <;> linarith

/-- Non-convex tropical polytope `{(0,-2,5), (0,-2,3), (0,2,2), (0,1,0)}` in `TropProjTorus 3`. -/
noncomputable def ex310Vertices : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, -2, 5], mkProj ![0, -2, 3], mkProj ![0, 2, 2], mkProj ![0, 1, 0]}

theorem ex310Vertices_def :
    ex310Vertices = by
      classical exact
        {mkProj ![0, -2, 5], mkProj ![0, -2, 3], mkProj ![0, 2, 2], mkProj ![0, 1, 0]} := rfl

@[simp]
theorem mem_ex310Vertices_iff {v : TropProjTorus 3} :
    v ∈ ex310Vertices ↔
      v = mkProj ![0, -2, 5] ∨ v = mkProj ![0, -2, 3] ∨
        v = mkProj ![0, 2, 2] ∨ v = mkProj ![0, 1, 0] := by
  classical
  simp [ex310Vertices]

/-- `tropBall (mkProj ![0, -1, 4]) 1` is a maximum inscribed ball of `tconv ex310Vertices`. -/
theorem ex310_isMaxInscribedBall :
    IsMaxInscribedBall (tconv ex310Vertices) (mkProj ![0, -1, 4]) 1 := by
  classical
  let u0 : TropProjTorus 3 := mkProj ![0, -2, 5]; let u1 : TropProjTorus 3 := mkProj ![0, -2, 3]
  let u2 : TropProjTorus 3 := mkProj ![0, 2, 2]; let u3 : TropProjTorus 3 := mkProj ![0, 1, 0]
  have hmem_V : ∀ y, y ∈ ex310Vertices ↔ y = u0 ∨ y = u1 ∨ y = u2 ∨ y = u3 :=
    fun y ↦ by simp [ex310Vertices, u0, u1, u2, u3]
  have hu0 : u0 ∈ tconv ex310Vertices := mem_tconv_of_mem ((hmem_V u0).mpr (Or.inl rfl))
  have hu1 : u1 ∈ tconv ex310Vertices := mem_tconv_of_mem ((hmem_V u1).mpr (Or.inr (Or.inl rfl)))
  have hu3 : u3 ∈ tconv ex310Vertices :=
    mem_tconv_of_mem ((hmem_V u3).mpr (Or.inr (Or.inr (Or.inr rfl))))
  have hsub : tropBall (mkProj ![0, -1, 4]) 1 ⊆ tconv ex310Vertices := by
    rw [← tconv_tropBallVertices (mkProj ![0, -1, 4]) (by norm_num : (0 : ℝ) ≤ 1),
      ← tropBallVertices_dim3_eq (-1) 4 1]
    refine tconv_minimal (isTropConvex_tconv _) fun y hy ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · convert hu1 using 2; norm_num
    · convert isTropConvex_tconv ex310Vertices 0 (-2) ![0, -2, 5] ![0, 1, 0] hu0 hu3 using 1
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    · have hc1 := isTropConvex_tconv ex310Vertices (-1) (-1) ![0, -2, 5] ![0, 1, 0] hu0 hu3
      convert isTropConvex_tconv ex310Vertices 0 0 ![0, -2, 3] _ hu1 hc1 using 1
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hpoly_bounds : ∀ p ∈ tconv ex310Vertices,
      normVec p 1 ≤ 2 ∧ normVec p 2 ≤ 5 ∧ (1 ≤ normVec p 1 ∨ 3 ≤ normVec p 2) := fun p hp ↦ by
    have hVne : ex310Vertices.Nonempty := ⟨u0, (hmem_V u0).mpr (Or.inl rfl)⟩
    obtain ⟨a, rfl⟩ := (mem_tconv_iff_exists_tropLinComb hVne).mp hp
    let c := tropLinComb ex310Vertices hVne a normVec
    have hc_le : ∀ u ∈ ex310Vertices, ∀ i : Fin 3, a u + normVec u i ≤ c i := fun u hu i ↦
      Finset.le_sup' (fun q ↦ a q + normVec q i) hu
    obtain ⟨w, hw, hmax0⟩ := Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q 0)
    have hc0 : c 0 = a w := by
      change ex310Vertices.sup' hVne (fun q ↦ a q + normVec q 0) = a w; simpa using hmax0
    have ha_le : ∀ u ∈ ex310Vertices, a u ≤ c 0 := fun u hu ↦ by simpa using hc_le u hu 0
    have hc1_le : c 1 ≤ c 0 + 2 := (Finset.sup'_le_iff hVne _).mpr fun u hu ↦ by
      have hau := ha_le u hu; rcases (hmem_V u).mp hu with rfl | rfl | rfl | rfl <;>
        (simp only [u0, u1, u2, u3, normVec_mkProj_apply]; norm_num; linarith)
    have hc2_le : c 2 ≤ c 0 + 5 := (Finset.sup'_le_iff hVne _).mpr fun u hu ↦ by
      have hau := ha_le u hu; rcases (hmem_V u).mp hu with rfl | rfl | rfl | rfl <;>
        (simp only [u0, u1, u2, u3, normVec_mkProj_apply]; norm_num; linarith)
    change c 1 - c 0 ≤ 2 ∧ c 2 - c 0 ≤ 5 ∧ (1 ≤ c 1 - c 0 ∨ 3 ≤ c 2 - c 0)
    refine ⟨by linarith, by linarith, ?_⟩
    have hw1 := hc_le w hw 1; have hw2 := hc_le w hw 2
    rcases (hmem_V w).mp hw with rfl | rfl | rfl | rfl
    · right; simp only [u0, normVec_mkProj_apply] at hc0 hw2; norm_num at hw2; linarith
    · right; simp only [u1, normVec_mkProj_apply] at hc0 hw2; norm_num at hw2; linarith
    · left; simp only [u2, normVec_mkProj_apply] at hc0 hw1; norm_num at hw1; linarith
    · left; simp only [u3, normVec_mkProj_apply] at hc0 hw1; norm_num at hw1; linarith
  refine ⟨by norm_num, hsub, fun x R' hR' hsub' ↦ ?_⟩; let q := normVec x
  have hxq : mkProj ![0, q 1, q 2] = x := by
    rw [← mkProj_normVec x]; congr 1; ext i; fin_cases i <;> simp [q]
  rw [← hxq, ← tconv_tropBallVertices _ hR'.le, ← tropBallVertices_dim3_eq (q 1) (q 2) R'] at hsub'
  have hb0 := hpoly_bounds _ (hsub' (mem_tconv_of_mem (Finset.mem_insert_self _ _)))
  have hb2 := hpoly_bounds _
    (hsub' (mem_tconv_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hb1 := hpoly_bounds _ (hsub' (mem_tconv_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  simp only [normVec_mkProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hb0 hb1 hb2
  rcases hb0.2.2 with hcase | hcase <;> linarith

/-- Column matrix `A` for the non-polytrope simplex in `TropProjTorus 4`. -/
def ex311Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 1, 1, 2], ![0, 3, 2, 5], ![0, 1, 5, 10]]

/-- Vertex set of `ex311Matrix` in `TropProjTorus 4`. -/
noncomputable def ex311Vertices : Finset (TropProjTorus 4) := by
  classical exact Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex311Matrix j i))

/-- `Equiv.swap 1 2` is the unique tropical-determinant permutation of `ex311Matrix`
(`tdet = 14`). -/
theorem ex311_realTropDet :
    HasUniqueTropDetPerm ex311Matrix (Equiv.swap 1 2) ∧ realTropDet ex311Matrix = 14 := by
  have hσ : HasUniqueTropDetPerm ex311Matrix (Equiv.swap 1 2) :=
    hasUniqueTropDetPerm_of_potential ![0, 1 / 2, 2, 11 / 2] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [ex311Matrix, Equiv.swap_apply_def] <;> norm_num
  refine ⟨hσ, ?_⟩
  rw [hσ.realTropDet_eq, Fin.sum_univ_four]; simp [ex311Matrix, Equiv.swap_apply_def]; norm_num

/-- Normalized weight matrix `m^*` for `ex311Matrix`. -/
theorem ex311_weightMatrix :
    simplexWeightMatrix (reorderedMatrix ex311Matrix (Equiv.swap 1 2)) =
      Matrix.of ![![0, -1, -3, -10], ![0, 0, -2, -8], ![0, 1, 0, -5], ![0, 4, -2, 0]] := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [ex311Matrix, Equiv.swap_apply_def] <;> norm_num

/-- Characterization of maximum inscribed balls of `tconv ex311Vertices` along
`(0, 1/2, 2, t)`. -/
theorem ex311_isMaxInscribedBall_iff (t : ℝ) :
    IsMaxInscribedBall (tconv ex311Vertices) (mkProj ![0, 1 / 2, 2, t]) (1 / 2) ↔
      t ∈ Set.Icc 5 (13 / 2) := by
  classical
  have hV : ex311Vertices =
      Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex311Matrix j i)) := by
    ext y; simp [ex311Vertices]
  rw [hV, isMaxInscribedBall_simplex_iff_lp ex311_realTropDet.1 (by norm_num)
    (by decide : (0 : Fin 4) ≠ 1) (by rw [ex311_weightMatrix]; norm_num) rfl,
    ex311_weightMatrix, isMaxBallLPFeasible_iff_forall_ne, Set.mem_Icc]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ⟨rfl, fun a b hab ↦ ?_⟩⟩
  · have h31 := hall 3 1 (by decide); have h23 := hall 2 3 (by decide)
    norm_num at h31 h23; exact ⟨by linarith, by linarith⟩
  · fin_cases a <;> fin_cases b <;> simp_all <;> linarith

/-- Disproof of LP feasibility and polytope membership for `(0, 1/2, 2, 1/2)` in
`ex311Vertices`. -/
theorem ex311_printedCenter_not_feasible :
    ¬ IsMaxBallLPFeasible (simplexWeightMatrix (reorderedMatrix ex311Matrix (Equiv.swap 1 2)))
        (1 / 2) ![0, 1 / 2, 2, 1 / 2] ∧
      mkProj ![0, 1 / 2, 2, 1 / 2] ∉ tconv ex311Vertices := by
  refine ⟨fun hfeas ↦ ?_, fun hmem ↦ ?_⟩
  · rw [ex311_weightMatrix] at hfeas
    have h31 := (isMaxBallLPFeasible_iff_forall_ne.mp hfeas).2 3 1 (by decide); norm_num at h31
  · classical
    have hVne : ex311Vertices.Nonempty := by simp [ex311Vertices, Finset.univ_nonempty]
    obtain ⟨v, hv, hmin⟩ := (mem_tconv_iff_forall_coord_exists_min hVne).mp hmem 1
    simp only [ex311Vertices, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv; let p0 : Fin 4 → ℝ := ![0, 1 / 2, 2, 1 / 2]
    have check_col : ∀ (i j₀ : Fin 4),
        p0 j₀ - normVec (mkProj fun k ↦ ex311Matrix k i) j₀ <
          p0 1 - normVec (mkProj fun k ↦ ex311Matrix k i) 1 →
        p0 1 - normVec (mkProj fun k ↦ ex311Matrix k i) 1 ≠
          Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ p0 j - normVec (mkProj fun k ↦ ex311Matrix k i) j) := fun i j₀ hlt heq ↦ by
      have hle := Finset.inf'_le (fun j : Fin 4 ↦
        p0 j - normVec (mkProj fun k ↦ ex311Matrix k i) j) (Finset.mem_univ j₀)
      linarith
    fin_cases i
    · exact check_col 0 0 (by simp [p0, ex311Matrix]) hmin
    · exact check_col 1 2 (by simp [p0, ex311Matrix]; norm_num) hmin
    · exact check_col 2 3 (by simp [p0, ex311Matrix]) hmin
    · exact check_col 3 3 (by simp [p0, ex311Matrix]; norm_num) hmin

end Papers.arxiv_2303_02539
