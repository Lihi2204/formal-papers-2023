module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.PolytopicControl

/-!
# Section 6.8 Numerical Illustration: Polytopic Geometry, Exact Costs, and Counterexamples

Formalization of Section 6.8 (`paper.tex` lines 1373--1497) of Boris Houska, *Intrinsic Separation
Principles* (`arXiv:2307.04146v1`), under standard Lean axioms.

## Main declarations

- Constraint sets and initial ensemble: `ex68Z₂`, `ex68Z_eq_blockMatrix`, `ex68X`, `ex68U`, `ex68W`,
  `ex68V`, `ex68X0`, `coe_ex68W`, `coe_ex68X0`, `convex_ex68U`, `isClosed_ex68X`, `convex_ex68X`,
  `isObservable_ex68`, `ex68Z0`, `ex68X0_ensembleUnion_eq`.
- Exact polytopic sensor intersection:
  `ex68_sensorEnsemble_eq`, `ex68_tightBlockIntersection`, `ex68_intersection_exact`.
- Extrinsic risk & intrinsic deviation: `ex68Risk`, `ex68Risk_extrinsic`,
  `ex68Risk_not_monotone_counterexample`, `ex68RiskPos`, `ex68RiskPos_monotone_and_eq_of_zero_mem`,
  `ex68Intrinsic`, `ex68Intrinsic_isIntrinsic`.
- Quadratic cost formulas on `metaCone ex68H` and `ex68Z0`: `ex68R`, `ex68D`, `ex68C_cost`,
  `ex68StageCost`, `ex68TerminalCost`, `ex68_metaCone_witness`,
  `ex68Risk_eq_ex68R_of_mem_metaCone`, `ex68Intrinsic_eq_ex68D_of_mem_metaCone`,
  `ex68StageCost_eq_of_mem_metaCone`, `ex68Risk_ex68Z0_eq`, `ex68Intrinsic_ex68Z0_eq`,
  `ex68StageCost_ex68Z0_eq`, `convexOn_ex68R`, `convexOn_ex68D`, `convexOn_ex68C_cost`,
  `convexOn_ex68StageCost`, `polytopicSetFamily_subset_of_ex68TerminalCost_eq_zero`.
- General-`z` counterexamples outside `metaCone ex68H`:
  `ex68_quadratic_identities_counterexample_inactive`,
  `ex68_quadratic_identities_counterexample_strict`, `ex68Risk_gt_ex68R_counterexample`.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric
open scoped Matrix

/-! ### Section 6.8: Numerical illustration geometry, intersection, cost, and non-vacuity -/

section NumericalIllustration68

/-- Remaining block matrix `Z₂ ∈ ℝ^{7×6}` (rows 1..7 of `ex68Z`). -/
def ex68Z₂ : Matrix (Fin 7) (Fin 6) ℝ := Matrix.of fun i j ↦ ex68Z i.succ j

/-- Unapplied unfolding of `ex68Z₂`. -/
theorem ex68Z₂_def : ex68Z₂ = Matrix.of (fun i j ↦ ex68Z i.succ j) := by
  unfold ex68Z₂; rfl

/-- Block decomposition `ex68Z = blockMatrix ex68Z₁ ex68Z₂`. -/
theorem ex68Z_eq_blockMatrix : ex68Z = blockMatrix ex68Z₁ ex68Z₂ := by
  ext (i : Fin (1 + 7)) j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with r | r
  · fin_cases r; dsimp
    rw [blockMatrix_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq,
      Matrix.fromRows_apply_inl, ex68Z₁_def, Matrix.of_apply]
    have h0 : finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 7) = (0 : Fin 8) := by
      rw [finSumFinEquiv_apply_left]; rfl
    rw [h0]
  · rw [blockMatrix_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq,
      Matrix.fromRows_apply_inr, ex68Z₂_def, Matrix.of_apply]
    have hidx : finSumFinEquiv (Sum.inr r) = r.succ := by
      rw [finSumFinEquiv_apply_right]; ext; simp only [Fin.val_natAdd, Fin.val_succ, Nat.add_comm]
    rw [hidx]

/-- State constraint set `𝕏 = {x ∈ ℝ² | x₂ ≥ -45}` (`paper.tex` line 1389). -/
def ex68X : Set (StateSpace 2) := {x | -45 ≤ x 1}

/-- Membership characterization for `ex68X`. -/
@[simp, grind =]
theorem mem_ex68X_iff {x : StateSpace 2} : x ∈ ex68X ↔ -45 ≤ x 1 := by unfold ex68X; rfl

/-- Input constraint set `𝕌 = [-55, 55]` (`paper.tex` line 1389). -/
noncomputable def ex68U : Compacts (StateSpace 1) := closedBallCompact 55

/-- Disturbance set `𝕎 = P(w̄) = [-1/2, 1/2]²` (`paper.tex` line 1390). -/
noncomputable def ex68W : Compacts (StateSpace 2) :=
  polytopeCompact ex68Y ex68WBar (isBounded_polytopeSet_ex68Y ex68WBar)

/-- Sensor measurement noise set `𝕍 = [-1, 1]` (`paper.tex` line 1390). -/
noncomputable def ex68V : Compacts (StateSpace 1) := closedBallCompact 1

/-- Facet offset parameter `y₀ = [23, 46, 23, -17, -34, -17]ᵀ` representing `[17, 23]²`. -/
noncomputable def ex68X0Bar : Fin 6 → ℝ := ![23, 46, 23, -17, -34, -17]

/-- Initial information set `X₀ = [17, 23] × [17, 23]` (`paper.tex` line 1486). -/
noncomputable def ex68X0 : Compacts (StateSpace 2) :=
  polytopeCompact ex68Y ex68X0Bar (isBounded_polytopeSet_ex68Y ex68X0Bar)

/-- Facet equality `P(w̄) = 𝕎` matching Theorem 3 (`paper.tex` line 1441). -/
theorem polytopeSet_ex68Y_ex68WBar_eq :
    polytopeSet ex68Y ex68WBar = (ex68W : Set (StateSpace 2)) :=
  (coe_polytopeCompact ex68Y ex68WBar _).symm

/-- Coordinate box characterization of `ex68W` as `[-1/2, 1/2]²`. -/
theorem coe_ex68W :
    (ex68W : Set (StateSpace 2)) =
      {x : StateSpace 2 | ∀ i : Fin 2, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  rw [← polytopeSet_ex68Y_ex68WBar_eq, polytopeSet_ex68Y_ex68WBar]

/-- Coordinate box characterization of `ex68X0` as `[17, 23]²`. -/
theorem coe_ex68X0 :
    (ex68X0 : Set (StateSpace 2)) =
      {x : StateSpace 2 | ∀ i : Fin 2, x i ∈ Set.Icc (17 : ℝ) 23} := by
  ext x; dsimp only [ex68X0]; rw [coe_polytopeCompact, mem_polytopeSet_iff]
  simp only [mem_ofPred_eq, mem_Icc, Fin.forall_fin_two]
  refine ⟨fun h ↦ ?_, fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ i ↦ ?_⟩
  · have h0 := h 0; have h2 := h 2; have h3 := h 3; have h5 := h 5
    simp [ex68Y_def, ex68X0Bar, Matrix.mulVec, dotProduct] at h0 h2 h3 h5
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · fin_cases i <;> simp [ex68Y_def, ex68X0Bar, Matrix.mulVec, dotProduct] <;> linarith

private lemma ex68G_mulVec_unpack {y : Fin 6 → ℝ} (hy : y ∈ configCone ex68G) :
    y 1 ≤ y 0 + y 2 ∧ y 2 ≤ y 1 + y 3 ∧ y 3 ≤ y 2 + y 4 ∧
      y 4 ≤ y 3 + y 5 ∧ y 5 ≤ y 0 + y 4 ∧ y 0 ≤ y 1 + y 5 := by
  rw [mem_configCone_iff] at hy
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
  have h3 := hy 3; have h4 := hy 4; have h5 := hy 5
  simp [ex68G_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma ex68G_mulVec_of_bounds {y : Fin 6 → ℝ}
    (h0 : y 1 ≤ y 0 + y 2) (h1 : y 2 ≤ y 1 + y 3) (h2 : y 3 ≤ y 2 + y 4)
    (h3 : y 4 ≤ y 3 + y 5) (h4 : y 5 ≤ y 0 + y 4) (h5 : y 0 ≤ y 1 + y 5) :
    y ∈ configCone ex68G := by
  rw [mem_configCone_iff]; intro r
  fin_cases r <;> simp [ex68G_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith

private lemma ex68_tighten_cone {yA : Fin 6 → ℝ} (hyA : yA ∈ configCone ex68G) {a : ℝ}
    (hlo : -yA 3 ≤ a + 1) (hhi : a - 1 ≤ yA 0) :
    ∃ y' ∈ configCone ex68G, (∀ i : Fin 6, y' i ≤ yA i) ∧ y' 0 ≤ a + 1 ∧ y' 3 ≤ 1 - a ∧
      (∀ x : StateSpace 2, x ∈ polytopeSet ex68Y yA → a - 1 ≤ x 0 → x 0 ≤ a + 1 →
        x ∈ polytopeSet ex68Y y') := by
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩ := ex68G_mulVec_unpack hyA
  let y0 := min (yA 0) (a + 1); let y3 := min (yA 3) (1 - a)
  let y1 := min (yA 1) (y0 + yA 2); let y4 := min (yA 4) (y3 + yA 5)
  let y2 := min (yA 2) (y1 + y3); let y5 := min (yA 5) (y0 + y4)
  let y' : Fin 6 → ℝ := ![y0, y1, y2, y3, y4, y5]
  have hy'0 : y' 0 = y0 := rfl; have hy'1 : y' 1 = y1 := rfl
  have hy'2 : y' 2 = y2 := rfl; have hy'3 : y' 3 = y3 := rfl
  have hy'4 : y' 4 = y4 := rfl; have hy'5 : y' 5 = y5 := rfl
  have hy0_lb : -yA 3 ≤ y0 := le_min (by linarith) hlo
  have hy3_lb : -yA 0 ≤ y3 := le_min (by linarith) (by linarith)
  have h03 : 0 ≤ y0 + y3 := by
    have h0_lo : a - 1 ≤ y0 := le_min hhi (by linarith)
    have h' : -y0 ≤ y3 := le_min (by linarith [hy0_lb]) (by linarith [h0_lo])
    linarith [h']
  have hy1_lb : -yA 4 ≤ y1 := le_min (by linarith) (by linarith [hy0_lb])
  have h135 : 0 ≤ y1 + y3 + yA 5 := by
    have h' : -y3 - yA 5 ≤ y1 := le_min (by linarith [hy3_lb]) (by linarith [h03])
    linarith [h']
  have h14 : 0 ≤ y1 + y4 := by
    have h' : -y1 ≤ y4 := le_min (by linarith [hy1_lb]) (by linarith [h135])
    linarith [h']
  refine ⟨y', ex68G_mulVec_of_bounds ?_ ?_ ?_ ?_ ?_ ?_, fun i ↦ ?_,
    min_le_right _ _, min_le_right _ _, fun x hx hxl hxu ↦ ?_⟩
  · rw [hy'1, hy'0, hy'2]
    have h : y1 - y0 ≤ y2 :=
      le_min (by linarith [min_le_right (yA 1) (y0 + yA 2)]) (by linarith [h03])
    linarith
  · rw [hy'2, hy'1, hy'3]; exact min_le_right _ _
  · rw [hy'3, hy'2, hy'4]
    have h34 : y3 - yA 2 ≤ y4 := le_min (by linarith [min_le_left (yA 3) (1 - a)]) (by linarith)
    have h : y3 - y4 ≤ y2 := le_min (by linarith [h34]) (by linarith [h14])
    linarith
  · rw [hy'4, hy'3, hy'5]
    have h : y4 - y3 ≤ y5 :=
      le_min (by linarith [min_le_right (yA 4) (y3 + yA 5)]) (by linarith [h03])
    linarith
  · rw [hy'5, hy'0, hy'4]; exact min_le_right _ _
  · rw [hy'0, hy'1, hy'5]
    have h01 : y0 - yA 5 ≤ y1 := le_min (by linarith [min_le_left (yA 0) (a + 1)]) (by linarith)
    have h : y0 - y1 ≤ y5 := le_min (by linarith [h01]) (by linarith [h14])
    linarith
  · fin_cases i <;> exact min_le_left _ _
  · rw [mem_polytopeSet_iff] at hx ⊢
    have hx0 : x 0 ≤ yA 0 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 0
    have hx1 : x 0 + x 1 ≤ yA 1 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 1
    have hx2 : x 1 ≤ yA 2 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 2
    have hx3 : -x 0 ≤ yA 3 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 3
    have hx4 : -x 0 ≤ yA 4 + x 1 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 4
    have hx5 : -x 1 ≤ yA 5 := by simpa [ex68Y_def, Matrix.mulVec, dotProduct] using hx 5
    have b0 : x 0 ≤ y0 := le_min hx0 hxu
    have b3 : -x 0 ≤ y3 := le_min hx3 (by linarith)
    have b1 : x 0 + x 1 ≤ y1 := le_min hx1 (by linarith)
    have b4 : -x 0 - x 1 ≤ y4 := le_min (by linarith) (by linarith)
    have b2 : x 1 ≤ y2 := le_min hx2 (by linarith)
    have b5 : -x 1 ≤ y5 := le_min hx5 (by linarith)
    intro i; fin_cases i <;> dsimp
    · rw [hy'0]; simpa [ex68Y_def, Matrix.mulVec, dotProduct] using b0
    · rw [hy'1]; simpa [ex68Y_def, Matrix.mulVec, dotProduct] using b1
    · rw [hy'2]; simpa [ex68Y_def, Matrix.mulVec, dotProduct] using b2
    · rw [hy'3]; simpa [ex68Y_def, Matrix.mulVec, dotProduct] using b3
    · rw [hy'4]
      simpa [ex68Y_def, Matrix.mulVec, dotProduct] using (by linarith [b4] : -x 0 ≤ y4 + x 1)
    · rw [hy'5]; simpa [ex68Y_def, Matrix.mulVec, dotProduct] using b5

/-- Polytopic representation of the Section 6.8 sensor ensemble (`paper.tex` lines 1094, 1439). -/
theorem ex68_sensorEnsemble_eq :
    IsPolytopicSensorEnsemble ex68Y ex68G ex68C ex68V ex68Z₁ ex68VBar := by
  rw [isPolytopicSensorEnsemble_iff]
  have hCx : ∀ x : StateSpace 2, (matLin ex68C x) 0 = x 0 := fun x ↦ by
    rw [matLin_apply_coord]; simp [ex68C_def, Matrix.mulVec, dotProduct]
  intro X; rw [mem_sensorEnsemble_iff]; constructor
  · rintro ⟨η, hη⟩
    obtain ⟨R, hR⟩ := X.isCompact.isBounded.subset_closedBall (0 : StateSpace 2)
    let M : ℝ := max R 0; let a : ℝ := η 0
    let y : Fin 6 → ℝ := ![a + 1, a + 1 + M, M, 1 - a, 1 - a + M, M]
    have hM : 0 ≤ M := le_max_right R 0
    refine ⟨y, ?_, fun x hx ↦ mem_polytopeSet_iff.mpr fun i ↦ ?_, fun r ↦ ?_⟩
    · rw [mem_configCone_iff]; intro r
      fin_cases r <;>
        simp [ex68G_def, y, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith
    · have hmem := mem_closedBallCompact_one_iff.mp (hη x hx)
      simp only [PiLp.sub_apply, hCx] at hmem
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      obtain ⟨_, _⟩ := abs_le.mp ((by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans
        (hx_norm.trans (le_max_left R 0)))
      fin_cases i <;> simp [ex68Y_def, y, Matrix.mulVec, dotProduct] <;> linarith [hmem.1, hmem.2]
    · fin_cases r; simp [ex68Z₁_def, ex68Z_def, y, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      linarith
  · rintro ⟨y, _, hXy, hy1⟩
    have hv : y 0 + y 3 ≤ 2 := by
      simpa [ex68Z₁_def, ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using hy1 0
    refine ⟨EuclideanSpace.single 0 ((y 0 - y 3) / 2), fun x hx ↦ ?_⟩
    apply mem_closedBallCompact_one_iff.mpr
    have hx0 : x 0 ≤ y 0 := by
      simpa [ex68Y_def, Matrix.mulVec, dotProduct] using (mem_polytopeSet_iff.mp (hXy hx)) 0
    have hx3 : -x 0 ≤ y 3 := by
      simpa [ex68Y_def, Matrix.mulVec, dotProduct] using (mem_polytopeSet_iff.mp (hXy hx)) 3
    have hη0 : (EuclideanSpace.single (0 : Fin 1) ((y 0 - y 3) / 2) : StateSpace 1) 0 =
        (y 0 - y 3) / 2 := by simp
    rw [PiLp.sub_apply, hCx, hη0]; constructor <;> linarith

/-- Tight block intersection for the Section 6.8 template matrices
(`paper.tex` lines 1100, 1439). -/
theorem ex68_tightBlockIntersection :
    HasTightBlockIntersection ex68Y ex68G ex68C ex68V ex68Z₁ ex68Z₂ ex68VBar := by
  rw [hasTightBlockIntersection_iff]
  intro z₁ z₂ X hP hV
  obtain ⟨yA, hyA, hXyA⟩ := mem_polytopicSetFamily_iff.mp hP
  obtain ⟨hyAG, hZ⟩ := mem_paramPolytope_iff.mp hyA
  obtain ⟨hZ1, hZ2⟩ := blockMatrix_mulVec_le_iff.mp hZ
  obtain ⟨η, hη⟩ := mem_sensorEnsemble_iff.mp hV
  have hCx : ∀ x : StateSpace 2, (matLin ex68C x) 0 = x 0 := fun x ↦ by
    rw [matLin_apply_coord]; simp [ex68C_def, Matrix.mulVec, dotProduct]
  have h_sens : ∀ x ∈ (X : Set (StateSpace 2)), η 0 - 1 ≤ x 0 ∧ x 0 ≤ η 0 + 1 := fun x hx ↦ by
    have hmem := mem_closedBallCompact_one_iff.mp (hη x hx)
    simp only [PiLp.sub_apply, hCx] at hmem; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have ha_choice : ∃ a : ℝ, -yA 3 ≤ a + 1 ∧ a - 1 ≤ yA 0 ∧
      ∀ x ∈ (X : Set (StateSpace 2)), a - 1 ≤ x 0 ∧ x 0 ≤ a + 1 := by
    rcases (X : Set (StateSpace 2)).eq_empty_or_nonempty with hXe | ⟨x₀, hx₀⟩
    · have h03 := ex68G_mulVec_unpack hyAG
      exact ⟨(yA 0 - yA 3) / 2, by linarith, by linarith,
        fun x hx ↦ False.elim (by rw [hXe] at hx; exact hx)⟩
    · have hs0 := h_sens x₀ hx₀
      have hp0 := (mem_polytopeSet_iff.mp (hXyA hx₀)) 0
      have hp3 := (mem_polytopeSet_iff.mp (hXyA hx₀)) 3
      simp [ex68Y_def, Matrix.mulVec, dotProduct] at hp0 hp3
      exact ⟨η 0, by linarith, by linarith, h_sens⟩
  obtain ⟨a, hlo, hhi, hX_a⟩ := ha_choice
  obtain ⟨y', hy'G, hy'_le, hy'0, hy'3, hX_y'⟩ := ex68_tighten_cone hyAG hlo hhi
  have hZ1_eval : ∀ w : Fin 6 → ℝ, (ex68Z₁ *ᵥ w) 0 = w 0 + w 3 := fun w ↦ by
    simp [ex68Z₁_def, ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hZ_nn : ∀ (i : Fin 8) (j : Fin 6), 0 ≤ ex68Z i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex68Z_def]
  refine ⟨y', hy'G, fun x hx ↦ hX_y' x (hXyA hx) (hX_a x hx).1 (hX_a x hx).2,
    fun r ↦ ?_, fun r ↦ ?_⟩
  · fin_cases r; dsimp; rw [hZ1_eval y']
    have hz10 := hZ1 0; rw [hZ1_eval yA] at hz10
    exact le_min (by linarith [hy'_le 0, hy'_le 3]) (by linarith [ex68VBar_apply 0])
  · calc (ex68Z₂ *ᵥ y') r = ∑ j : Fin 6, ex68Z r.succ j * y' j := by
          simp [Matrix.mulVec, dotProduct, ex68Z₂_def]
      _ ≤ ∑ j : Fin 6, ex68Z r.succ j * yA j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy'_le j) (hZ_nn r.succ j)
      _ = (ex68Z₂ *ᵥ yA) r := by simp [Matrix.mulVec, dotProduct, ex68Z₂_def]
      _ ≤ z₂ r := hZ2 r

/-- **Exact Section 6.8 intersection identity** (`paper.tex` lines 1100, 1439):
`𝔓(z₁, z₂) ∩ 𝔙 = 𝔓(min z₁ v̄, z₂)`. -/
theorem ex68_intersection_exact (z₁ : Fin 1 → ℝ) (z₂ : Fin 7 → ℝ) :
    polytopicSetFamily ex68Y ex68G ex68Z (blockVec z₁ z₂) ∩
        (sensorEnsemble ex68C ex68V : Set (Compacts (StateSpace 2))) =
      polytopicSetFamily ex68Y ex68G ex68Z
        (blockVec (fun r ↦ min (z₁ r) (ex68VBar r)) z₂) := by
  rw [ex68Z_eq_blockMatrix]
  exact polytopicSetFamily_inter_sensorEnsemble_eq ex68_sensorEnsemble_eq
    ex68_tightBlockIntersection z₁ z₂

private lemma singleton_mem_iff_mem_ensembleUnion {n : ℕ}
    (𝔛 : CompactEnsemble (StateSpace n)) (x : StateSpace n) :
    ({x} : Compacts (StateSpace n)) ∈ (𝔛 : Set (Compacts (StateSpace n))) ↔
      x ∈ (ensembleUnion 𝔛 : Set (StateSpace n)) := by
  refine ⟨fun hx ↦ mem_ensembleUnion_iff.mpr ⟨{x}, hx, mem_singleton x⟩, fun hx ↦ ?_⟩
  obtain ⟨X, hX, hxX⟩ := mem_ensembleUnion_iff.mp hx
  have hle : ({x} : Compacts (StateSpace n)) ≤ X :=
    fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hxX
  rw [← inf_of_le_right hle]
  exact 𝔛.isEnsemble.inf_mem X hX {x}

private lemma bddAbove_ex68Y_vals (S : Compacts (StateSpace 2)) (i : Fin 6) :
    BddAbove {r : ℝ | ∃ x ∈ (S : Set (StateSpace 2)), r = (ex68Y *ᵥ x.ofLp) i} := by
  obtain ⟨R, hR⟩ := S.isCompact.isBounded.subset_closedBall (0 : StateSpace 2)
  refine ⟨2 * max R 0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  obtain ⟨_, _⟩ := abs_le.mp ((by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans
    (hx_norm.trans (le_max_left R 0)))
  obtain ⟨_, _⟩ := abs_le.mp ((by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans
    (hx_norm.trans (le_max_left R 0)))
  fin_cases i <;> simp [ex68Y_def, Matrix.mulVec, dotProduct] <;> linarith

private lemma bddAbove_ex68DiffSq (S : Compacts (StateSpace 2)) (j : Fin 2) :
    BddAbove {r : ℝ | ∃ x x' : StateSpace 2,
      x ∈ (S : Set (StateSpace 2)) ∧ x' ∈ (S : Set (StateSpace 2)) ∧ r = (x j - x' j) ^ 2} := by
  refine ⟨Metric.diam (S : Set (StateSpace 2)) ^ 2, ?_⟩
  rintro _ ⟨x, x', hx, hx', rfl⟩
  have hdiff : |x j - x' j| ≤ Metric.diam (S : Set (StateSpace 2)) := by
    have h1 : |(x - x') j| ≤ ‖x - x'‖ := by simpa using PiLp.norm_apply_le (x - x') j
    rw [PiLp.sub_apply, ← dist_eq_norm] at h1
    exact h1.trans (Metric.dist_le_diam_of_mem S.isCompact.isBounded hx hx')
  nlinarith [abs_nonneg (x j - x' j), Metric.diam_nonneg (s := (S : Set (StateSpace 2))),
    abs_le.mp hdiff]

/-- Extrinsic risk measure `𝔑(𝔛)` of Section 6.8 (`paper.tex` line 1445). -/
noncomputable def ex68Risk (𝔛 : CompactEnsemble (StateSpace 2)) : ℝ :=
  (∑ i : Fin 6, (sSup {r : ℝ | ∃ x : StateSpace 2,
    ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
      r = (ex68Y *ᵥ x.ofLp) i}) ^ 2) +
  50 * ∑ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
    ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
    ({x'} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
      r = (x j - x' j) ^ 2}

/-- `ex68Risk` is an extrinsic information measure (`IsExtrinsicMeasure`). -/
theorem ex68Risk_extrinsic : IsExtrinsicMeasure ex68Risk := by
  rw [isExtrinsicMeasure_iff]
  refine ⟨fun S ↦ (∑ i : Fin 6, (sSup {r : ℝ | ∃ x ∈ (S : Set (StateSpace 2)),
      r = (ex68Y *ᵥ x.ofLp) i}) ^ 2) +
    50 * ∑ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
      x ∈ (S : Set (StateSpace 2)) ∧ x' ∈ (S : Set (StateSpace 2)) ∧
        r = (x j - x' j) ^ 2}, fun 𝔛 ↦ ?_⟩
  simp only [ex68Risk, singleton_mem_iff_mem_ensembleUnion]

/-- Counterexample showing literal `ex68Risk` (`paper.tex` line 1445) fails ensemble monotonicity:
for `{(-100, 0)} ⊆ {(-100, 0), (-99, 0)}`, `ex68Risk` drops from `40000` to `39652`. -/
theorem ex68Risk_not_monotone_counterexample :
    ∃ 𝔛₁ 𝔛₂ : CompactEnsemble (StateSpace 2),
      (𝔛₁ : Set (Compacts (StateSpace 2))) ⊆ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
        ex68Risk 𝔛₂ < ex68Risk 𝔛₁ := by
  let p : StateSpace 2 := WithLp.toLp 2 ![-100, 0]
  let q : StateSpace 2 := WithLp.toLp 2 ![-99, 0]
  let 𝔛₁ : CompactEnsemble (StateSpace 2) := singletonEnsemble p
  let 𝔛₂ : CompactEnsemble (StateSpace 2) :=
    { carrier := ⟨{(⊥ : Compacts (StateSpace 2)), {p}, {q}},
        (isCompact_singleton.insert _).insert _⟩
      isEnsemble := ⟨Or.inl rfl, fun X hX K ↦ by
        rcases hX with rfl | rfl | rfl
        · simp
        · by_cases hp : p ∈ (K : Set (StateSpace 2))
          · right; left; ext z; simp [hp]
          · left; ext z; simp [hp]
        · by_cases hq : q ∈ (K : Set (StateSpace 2))
          · right; right; ext z; simp [hq]
          · left; ext z; simp [hq]⟩ }
  have hsub : (𝔛₁ : Set (Compacts (StateSpace 2))) ⊆ (𝔛₂ : Set (Compacts (StateSpace 2))) := by
    intro X hX; change X ∈ singletonEnsemble p at hX; rw [mem_singletonEnsemble_iff] at hX
    rcases hX with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  have hsing_ne_bot : ∀ x : StateSpace 2, ({x} : Compacts (StateSpace 2)) ≠ ⊥ := fun x h ↦ by
    have hx : x ∈ ({x} : Compacts (StateSpace 2)) := mem_singleton x; rw [h] at hx; exact hx
  have hmem1 : ∀ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ↔ x = p := fun x ↦ by
    change ({x} : Compacts (StateSpace 2)) ∈ singletonEnsemble p ↔ x = p
    rw [mem_singletonEnsemble_iff]
    exact ⟨fun h ↦ h.elim (fun hb ↦ False.elim (hsing_ne_bot x hb)) Compacts.singleton_inj.mp,
      fun h ↦ Or.inr (by subst h; rfl)⟩
  have hmem2 : ∀ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ↔
        x = p ∨ x = q := fun x ↦ by
    change ({x} : Compacts (StateSpace 2)) ∈ ({⊥, {p}, {q}} : Set (Compacts (StateSpace 2))) ↔ _
    simp only [mem_insert_iff, mem_singleton_iff, hsing_ne_bot x, false_or,
      Compacts.singleton_inj]
  have hr1 : ex68Risk 𝔛₁ = 40000 := by
    unfold ex68Risk
    have h1 : ∀ i : Fin 6, {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i} = {(ex68Y *ᵥ p.ofLp) i} := fun i ↦ by
      ext r; simp [hmem1]
    have h2 : ∀ j : Fin 2, {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
          r = (x j - x' j) ^ 2} = {0} := fun j ↦ by ext r; simp [hmem1]
    simp_rw [h1, h2, csSup_singleton]
    simp [Fin.sum_univ_six, Fin.sum_univ_two, ex68Y_def, p, Matrix.mulVec, dotProduct]; norm_num
  have hr2 : ex68Risk 𝔛₂ = 39652 := by
    unfold ex68Risk
    have h1 : ∀ i : Fin 6, {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i} = {(ex68Y *ᵥ p.ofLp) i, (ex68Y *ᵥ q.ofLp) i} := fun i ↦ by
      ext r; simp only [mem_ofPred_eq, hmem2, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨x, hx, hr⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hx with rfl | rfl <;> [left; right] <;> exact hr
      · rcases h with rfl | rfl
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr rfl, rfl⟩
    have h20 : {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
          r = (x 0 - x' 0) ^ 2} = {0, 1} := by
      ext r; simp only [mem_ofPred_eq, hmem2, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨x, x', hx, hx', hr⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
        · left; simpa using hr
        · right; have h' : r = (-100 - -99) ^ 2 := by simpa [p, q] using hr
          rw [h']; norm_num
        · right; have h' : r = (-99 - -100) ^ 2 := by simpa [p, q] using hr
          rw [h']; norm_num
        · left; simpa using hr
      · rcases h with rfl | rfl
        · exact ⟨p, p, Or.inl rfl, Or.inl rfl, by simp⟩
        · exact ⟨p, q, Or.inl rfl, Or.inr rfl, by simp [p, q]; norm_num⟩
    have h21 : {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
          r = (x 1 - x' 1) ^ 2} = {0} := by
      ext r; simp only [mem_ofPred_eq, hmem2, mem_singleton_iff]
      refine ⟨fun ⟨x, x', hx, hx', hr⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
        · simpa using hr
        · simpa [p, q] using hr
        · simpa [p, q] using hr
        · simpa using hr
      · subst h; exact ⟨p, p, Or.inl rfl, Or.inl rfl, by simp⟩
    simp_rw [h1, Fin.sum_univ_two, h20, h21, csSup_pair, csSup_singleton]
    simp [Fin.sum_univ_six, ex68Y_def, p, q, Matrix.mulVec, dotProduct]; norm_num
  exact ⟨𝔛₁, 𝔛₂, hsub, by linarith⟩

/-- Monotone positive-part variant of the Section 6.8 extrinsic risk measure. -/
noncomputable def ex68RiskPos (𝔛 : CompactEnsemble (StateSpace 2)) : ℝ :=
  (∑ i : Fin 6, (max 0 (sSup {r : ℝ | ∃ x : StateSpace 2,
    ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
      r = (ex68Y *ᵥ x.ofLp) i})) ^ 2) +
  50 * ∑ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
    ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
    ({x'} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
      r = (x j - x' j) ^ 2}

/-- `ex68RiskPos` is monotone under ensemble inclusion, and coincides with `ex68Risk` whenever
`0 ∈ ensembleUnion 𝔛`. -/
theorem ex68RiskPos_monotone_and_eq_of_zero_mem :
    (∀ 𝔛₁ 𝔛₂ : CompactEnsemble (StateSpace 2),
      (𝔛₁ : Set (Compacts (StateSpace 2))) ⊆ (𝔛₂ : Set (Compacts (StateSpace 2))) →
        ex68RiskPos 𝔛₁ ≤ ex68RiskPos 𝔛₂) ∧
    (∀ 𝔛 : CompactEnsemble (StateSpace 2),
      (0 : StateSpace 2) ∈ (ensembleUnion 𝔛 : Set (StateSpace 2)) →
        ex68RiskPos 𝔛 = ex68Risk 𝔛) := by
  refine ⟨fun 𝔛₁ 𝔛₂ hsub ↦ ?_, fun 𝔛 h0 ↦ ?_⟩
  · unfold ex68RiskPos
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num))
    · set A := {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i}
      set B := {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i}
      have hAB : A ⊆ B := fun r ⟨x, hx, hr⟩ ↦ ⟨x, hsub hx, hr⟩
      have hB_bdd : BddAbove B := by
        simpa only [B, singleton_mem_iff_mem_ensembleUnion] using
          bddAbove_ex68Y_vals (ensembleUnion 𝔛₂) i
      have hs : max 0 (sSup A) ≤ max 0 (sSup B) := by
        rcases A.eq_empty_or_nonempty with hAe | hAne
        · simp [hAe]
        · exact max_le_max_left 0 (csSup_le_csSup hB_bdd hAne hAB)
      nlinarith [le_max_left 0 (sSup A), le_max_left 0 (sSup B)]
    · set A := {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔛₁ : Set (Compacts (StateSpace 2))) ∧
          r = (x j - x' j) ^ 2}
      set B := {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔛₂ : Set (Compacts (StateSpace 2))) ∧
          r = (x j - x' j) ^ 2}
      have hAB : A ⊆ B := fun r ⟨x, x', hx, hx', hr⟩ ↦ ⟨x, x', hsub hx, hsub hx', hr⟩
      have hB_bdd : BddAbove B := by
        simpa only [B, singleton_mem_iff_mem_ensembleUnion] using
          bddAbove_ex68DiffSq (ensembleUnion 𝔛₂) j
      rcases A.eq_empty_or_nonempty with hAe | hAne
      · rw [hAe, Real.sSup_empty]
        rcases B.eq_empty_or_nonempty with hBe | ⟨b, hb⟩
        · rw [hBe, Real.sSup_empty]
        · obtain ⟨x, x', hx, hx', rfl⟩ := hb
          exact (sq_nonneg _).trans (le_csSup hB_bdd ⟨x, x', hx, hx', rfl⟩)
      · exact csSup_le_csSup hB_bdd hAne hAB
  · unfold ex68RiskPos ex68Risk; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem0 : (0 : ℝ) ∈ {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i} :=
      ⟨0, (singleton_mem_iff_mem_ensembleUnion 𝔛 0).mpr h0, by simp⟩
    have hbdd : BddAbove {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔛 : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i} := by
      simpa only [singleton_mem_iff_mem_ensembleUnion] using
        bddAbove_ex68Y_vals (ensembleUnion 𝔛) i
    rw [max_eq_right (le_csSup hbdd hmem0)]

/-- Intrinsic information measure `𝔇°(𝔛)` of Section 6.8 (`paper.tex` line 1449). -/
noncomputable def ex68Intrinsic (𝔛 : CompactEnsemble (StateSpace 2)) : ℝ :=
  ∑ i : Fin 2, (sSup {r : ℝ | ∃ X ∈ (𝔛 : Set (Compacts (StateSpace 2))),
    ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}) ^ 2

/-- `ex68Intrinsic` is an intrinsic information measure (`IsIntrinsicMeasure`). -/
theorem ex68Intrinsic_isIntrinsic : IsIntrinsicMeasure ex68Intrinsic := by
  rw [isIntrinsicMeasure_iff_invariant]
  intro 𝔛 𝔜 heq
  rw [isIntrinsicallyEquiv_iff] at heq
  unfold ex68Intrinsic
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; ext r; simp only [mem_ofPred_eq]; constructor
  · rintro ⟨X, hX, x, hx, x', hx', rfl⟩
    obtain ⟨a, ha⟩ := heq.1 X hX
    refine ⟨compactTranslate X a, ha, x + a, ?_, x' + a, ?_,
      by simp only [PiLp.add_apply]; ring_nf⟩
    · change x + a ∈ compactTranslate X a; rw [mem_compactTranslate_iff, add_sub_cancel_right]
      exact hx
    · change x' + a ∈ compactTranslate X a; rw [mem_compactTranslate_iff, add_sub_cancel_right]
      exact hx'
  · rintro ⟨Y, hY, y, hy, y', hy', rfl⟩
    obtain ⟨b, hb⟩ := heq.2 Y hY
    refine ⟨compactTranslate Y b, hb, y + b, ?_, y' + b, ?_,
      by simp only [PiLp.add_apply]; ring_nf⟩
    · change y + b ∈ compactTranslate Y b; rw [mem_compactTranslate_iff, add_sub_cancel_right]
      exact hy
    · change y' + b ∈ compactTranslate Y b; rw [mem_compactTranslate_iff, add_sub_cancel_right]
      exact hy'

/-- Explicit quadratic form `r(z)` (`paper.tex` line 1457). -/
def ex68R (z : Fin 8 → ℝ) : ℝ :=
  (∑ i : Fin 6, (z ⟨i.1 + 2, by omega⟩) ^ 2) + 50 * ((z 2 + z 5) ^ 2 + (z 4 + z 7) ^ 2)

/-- Explicit quadratic form `d°(z) = z₀² + z₁²` (`paper.tex` line 1458). -/
def ex68D (z : Fin 8 → ℝ) : ℝ := z 0 ^ 2 + z 1 ^ 2

/-- Control penalty `c(u)` (`paper.tex` line 1462). -/
noncomputable def ex68C_cost {kJ : ℕ} (u : Fin kJ → StateSpace 1) : ℝ :=
  ∑ i : Fin kJ, ((u i 0) ^ 2 + 50 * (u i 0 - (1 / (kJ : ℝ)) * ∑ j : Fin kJ, u j 0) ^ 2)

/-- Stage cost `l(z, u) = r(z) + 0.01 * d°(z) + c(u)` (`paper.tex` line 1466). -/
noncomputable def ex68StageCost {kJ : ℕ} (z : Fin 8 → ℝ) (u : Fin kJ → StateSpace 1) : ℝ :=
  ex68R z + (1 / 100 : ℝ) * ex68D z + ex68C_cost u

/-- Extended-real terminal cost `m(z_N) = 0` if `z_N ≤ zˢ` else `⊤` (`paper.tex` line 1490). -/
noncomputable def ex68TerminalCost (zS zN : Fin 8 → ℝ) : EReal := by
  classical
  exact if ∀ r : Fin 8, zN r ≤ zS r then 0 else ⊤

/-- Non-negativity of `ex68R`. -/
theorem ex68R_nonneg (z : Fin 8 → ℝ) : 0 ≤ ex68R z := by
  unfold ex68R
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Non-negativity of `ex68D`. -/
theorem ex68D_nonneg (z : Fin 8 → ℝ) : 0 ≤ ex68D z := by
  unfold ex68D; positivity

/-- Non-negativity of `ex68C_cost`. -/
theorem ex68C_cost_nonneg {kJ : ℕ} (u : Fin kJ → StateSpace 1) : 0 ≤ ex68C_cost u := by
  unfold ex68C_cost
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Non-negativity of `ex68StageCost`. -/
theorem ex68StageCost_nonneg {kJ : ℕ} (z : Fin 8 → ℝ) (u : Fin kJ → StateSpace 1) :
    0 ≤ ex68StageCost z u := by
  unfold ex68StageCost
  exact add_nonneg (add_nonneg (ex68R_nonneg z) (mul_nonneg (by norm_num) (ex68D_nonneg z)))
    (ex68C_cost_nonneg u)

/-- `ex68C_cost u = 0 ↔ ∀ i, u i = 0`. -/
theorem ex68C_cost_eq_zero_iff {kJ : ℕ} (u : Fin kJ → StateSpace 1) :
    ex68C_cost u = 0 ↔ ∀ i : Fin kJ, u i = 0 := by
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin kJ)),
        0 ≤ (u j 0) ^ 2 + 50 * (u j 0 - (1 / (kJ : ℝ)) * ∑ k : Fin kJ, u k 0) ^ 2 :=
      fun _ _ ↦ by positivity
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    have hsq : (u i 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u i 0 - (1 / (kJ : ℝ)) * ∑ k : Fin kJ, u k 0)]
    ext q; fin_cases q; exact sq_eq_zero_iff.mp hsq
  · intro h
    unfold ex68C_cost
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : u i 0 = 0 := by rw [h i]; simp
    have hsum : (∑ j : Fin kJ, u j 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [h j]; simp
    simp [hi, hsum]

private lemma convexOn_sq_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ (L x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have hsq : 0 ≤ a * b * (L x - L y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hab2 : (a + b) * (a * (L x) ^ 2 + b * (L y) ^ 2) - (a * L x + b * L y) ^ 2 =
      a * b * (L x - L y) ^ 2 := by ring
  rw [hab, one_mul] at hab2
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s has ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
        ext x; rw [Finset.sum_insert has]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convexity of `ex68R` on `ℝ^8`. -/
theorem convexOn_ex68R : ConvexOn ℝ Set.univ ex68R := by
  let p (j : Fin 8) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hsum6 : ConvexOn ℝ Set.univ
      (fun z : Fin 8 → ℝ ↦ ∑ i : Fin 6, (z ⟨i.1 + 2, by omega⟩) ^ 2) :=
    convexOn_finset_sum Finset.univ
      (fun (i : Fin 6) (z : Fin 8 → ℝ) ↦ (z ⟨i.1 + 2, by omega⟩) ^ 2)
      fun i _ ↦ convexOn_sq_linear (p ⟨i.1 + 2, by omega⟩)
  have h25 : ConvexOn ℝ Set.univ (fun z : Fin 8 → ℝ ↦ (z 2 + z 5) ^ 2) := by
    simpa [p, LinearMap.proj_apply] using convexOn_sq_linear (p 2 + p 5)
  have h47 : ConvexOn ℝ Set.univ (fun z : Fin 8 → ℝ ↦ (z 4 + z 7) ^ 2) := by
    simpa [p, LinearMap.proj_apply] using convexOn_sq_linear (p 4 + p 7)
  unfold ex68R
  exact hsum6.add ((h25.add h47).smul (by norm_num))

/-- Convexity of `ex68D` on `ℝ^8`. -/
theorem convexOn_ex68D : ConvexOn ℝ Set.univ ex68D := by
  unfold ex68D
  exact (convexOn_sq_linear (LinearMap.proj 0 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ)).add
    (convexOn_sq_linear (LinearMap.proj 1 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ))

/-- Convexity of `ex68C_cost`. -/
theorem convexOn_ex68C_cost {kJ : ℕ} : ConvexOn ℝ Set.univ (ex68C_cost (kJ := kJ)) := by
  let eval : Fin kJ → (Fin kJ → StateSpace 1) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun u ↦ u i 0
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  let avg : (Fin kJ → StateSpace 1) →ₗ[ℝ] ℝ :=
    (1 / (kJ : ℝ)) • ∑ j : Fin kJ, eval j
  have hterm : ∀ i : Fin kJ, ConvexOn ℝ Set.univ (fun u : Fin kJ → StateSpace 1 ↦
      (eval i u) ^ 2 + 50 * ((eval i - avg) u) ^ 2) := fun i ↦
    (convexOn_sq_linear (eval i)).add ((convexOn_sq_linear (eval i - avg)).smul (by norm_num))
  have hsum := convexOn_finset_sum (Finset.univ : Finset (Fin kJ)) _ fun i _ ↦ hterm i
  have heq : (fun u : Fin kJ → StateSpace 1 ↦
      ∑ i : Fin kJ, ((eval i u) ^ 2 + 50 * ((eval i - avg) u) ^ 2)) = ex68C_cost := by
    ext u; unfold ex68C_cost
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : ∀ j : Fin kJ, eval j u = u j 0 := fun _ ↦ rfl
    have havg : avg u = (1 / (kJ : ℝ)) * ∑ j : Fin kJ, u j 0 := by
      change ((1 / (kJ : ℝ)) • ∑ j : Fin kJ, eval j) u = _
      rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
      simp_rw [hev]
    rw [LinearMap.sub_apply, hev, havg]
  rwa [← heq]

/-- Joint convexity of `ex68StageCost` on `(z, u)`. -/
theorem convexOn_ex68StageCost {kJ : ℕ} :
    ConvexOn ℝ Set.univ
      (fun p : (Fin 8 → ℝ) × (Fin kJ → StateSpace 1) ↦ ex68StageCost p.1 p.2) := by
  have hz : ConvexOn ℝ Set.univ (fun p : (Fin 8 → ℝ) × (Fin kJ → StateSpace 1) ↦
      ex68R p.1 + (1 / 100 : ℝ) * ex68D p.1) :=
    (convexOn_ex68R.comp_linearMap (LinearMap.fst ℝ (Fin 8 → ℝ) (Fin kJ → StateSpace 1))).add
      ((convexOn_ex68D.comp_linearMap
        (LinearMap.fst ℝ (Fin 8 → ℝ) (Fin kJ → StateSpace 1))).smul (by norm_num))
  have hu : ConvexOn ℝ Set.univ (fun p : (Fin 8 → ℝ) × (Fin kJ → StateSpace 1) ↦
      ex68C_cost p.2) :=
    convexOn_ex68C_cost.comp_linearMap (LinearMap.snd ℝ (Fin 8 → ℝ) (Fin kJ → StateSpace 1))
  have heq : (fun p : (Fin 8 → ℝ) × (Fin kJ → StateSpace 1) ↦
      (ex68R p.1 + (1 / 100 : ℝ) * ex68D p.1) + ex68C_cost p.2) =
      fun p ↦ ex68StageCost p.1 p.2 := by
    ext p; unfold ex68StageCost; rfl
  rw [← heq]
  exact hz.add hu

/-- Finiteness characterization of `ex68TerminalCost`. -/
theorem ex68TerminalCost_lt_top_iff (zS zN : Fin 8 → ℝ) :
    ex68TerminalCost zS zN < ⊤ ↔ ∀ r : Fin 8, zN r ≤ zS r := by
  unfold ex68TerminalCost
  split_ifs with h <;> simp [h]

/-- Zero-cost characterization of `ex68TerminalCost`. -/
theorem ex68TerminalCost_eq_zero_iff (zS zN : Fin 8 → ℝ) :
    ex68TerminalCost zS zN = 0 ↔ ∀ r : Fin 8, zN r ≤ zS r := by
  unfold ex68TerminalCost
  split_ifs with h <;> simp [h]

/-- Terminal constraint `ex68TerminalCost zS zN = 0` enforces `𝔓(zN) ⊆ 𝔓(zS)`. -/
theorem polytopicSetFamily_subset_of_ex68TerminalCost_eq_zero {zS zN : Fin 8 → ℝ}
    (h : ex68TerminalCost zS zN = 0) :
    polytopicSetFamily ex68Y ex68G ex68Z zN ⊆ polytopicSetFamily ex68Y ex68G ex68Z zS :=
  polytopicSetFamily_mono ex68Y ex68G ex68Z ((ex68TerminalCost_eq_zero_iff zS zN).mp h)

/-- Upper bound `ex68Intrinsic (𝔓(z)) ≤ ex68D z` when `0 ≤ z 0` and `0 ≤ z 1`
(`paper.tex` line 1458). -/
theorem ex68Intrinsic_le_ex68D {z : Fin 8 → ℝ}
    (hne : (paramPolytope ex68G ex68Z z).Nonempty) (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) :
    ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z hne
      (isCompact_polytopicSetFamily_ex68 z)) ≤ ex68D z := by
  unfold ex68Intrinsic ex68D; rw [Fin.sum_univ_two]
  have hle : ∀ i : Fin 2, (sSup {r : ℝ | ∃ X ∈ (polytopicEnsemble ex68Y ex68G ex68Z z hne
      (isCompact_polytopicSetFamily_ex68 z) : Set (Compacts (StateSpace 2))),
      ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)),
        r = |x i - x' i|}) ^ 2 ≤ (z ⟨i.1, by omega⟩) ^ 2 := by
    intro i
    set A := {r : ℝ | ∃ X ∈ (polytopicEnsemble ex68Y ex68G ex68Z z hne
      (isCompact_polytopicSetFamily_ex68 z) : Set (Compacts (StateSpace 2))),
      ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}
    have hzi : 0 ≤ z ⟨i.1, by omega⟩ := by fin_cases i <;> [exact hz0; exact hz1]
    have hA_le : ∀ r ∈ A, r ≤ z ⟨i.1, by omega⟩ := by
      rintro _ ⟨X, hX, x, hx, x', hx', rfl⟩
      rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff] at hX
      obtain ⟨y, hy, hXy⟩ := hX; obtain ⟨_, hZy⟩ := mem_paramPolytope_iff.mp hy
      have hx_mem := mem_polytopeSet_iff.mp (hXy hx)
      have hx'_mem := mem_polytopeSet_iff.mp (hXy hx')
      have h0x := hx_mem 0; have h2x := hx_mem 2; have h3x := hx_mem 3; have h5x := hx_mem 5
      have h0x' := hx'_mem 0; have h2x' := hx'_mem 2
      have h3x' := hx'_mem 3; have h5x' := hx'_mem 5
      have hz0y := hZy 0; have hz1y := hZy 1
      simp [ex68Y_def, Matrix.mulVec, dotProduct] at h0x h2x h3x h5x h0x' h2x' h3x' h5x'
      simp [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hz0y hz1y
      fin_cases i <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · rw [hAe, Real.sSup_empty]; nlinarith
    · have hs_nonneg : 0 ≤ sSup A := by
        obtain ⟨_, X, hX, x, hx, x', hx', rfl⟩ := hAne
        exact (abs_nonneg _).trans
          (le_csSup ⟨z ⟨i.1, by omega⟩, hA_le⟩ ⟨X, hX, x, hx, x', hx', rfl⟩)
      have hs_le : sSup A ≤ z ⟨i.1, by omega⟩ := csSup_le hAne hA_le
      nlinarith
  exact add_le_add (hle 0) (hle 1)

private lemma ex68H_unpack {z : Fin 8 → ℝ} (hz : z ∈ metaCone ex68H) :
    0 ≤ z 0 ∧ z 0 ≤ z 1 ∧ 0 ≤ z 1 ∧
      (z 3 ≤ z 2 + z 4 ∧ z 4 ≤ z 3 + z 5 ∧ z 5 ≤ z 4 + z 6 ∧
        z 6 ≤ z 5 + z 7 ∧ z 7 ≤ z 2 + z 6 ∧ z 2 ≤ z 3 + z 7) ∧
      2 * z 0 ≤ z 2 + z 5 ∧ 2 * z 0 ≤ z 4 + z 7 ∧
      z 1 ≤ z 4 + z 7 ∧ z 0 + z 1 ≤ z 3 + z 6 ∧
      z 0 ≤ z 3 + z 5 + z 7 ∧ z 0 ≤ z 2 + z 4 + z 6 ∧ 2 * z 0 ≤ z 2 + z 3 + z 5 + z 6 ∧
      z 1 ≤ z 2 + z 4 + z 6 ∧ z 1 ≤ z 2 + z 3 + z 5 + z 6 ∧ z 1 ≤ z 3 + z 5 + z 7 := by
  rw [mem_metaCone_iff] at hz
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
  have h6 := hz 6; have h7 := hz 7; have h8 := hz 8
  simp [ex68H_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hz0 : 0 ≤ z 0 := by linarith
  have hz01 : z 0 ≤ z 1 := by linarith
  have hz1 : 0 ≤ z 1 := hz0.trans hz01
  refine ⟨hz0, hz01, hz1,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma mem_polytopicSet_ex68Y_iff {y : Fin 6 → ℝ} {x : StateSpace 2} :
    x ∈ polytopeSet ex68Y y ↔
      x 0 ≤ y 0 ∧ x 0 + x 1 ≤ y 1 ∧ x 1 ≤ y 2 ∧
      -x 0 ≤ y 3 ∧ -x 0 - x 1 ≤ y 4 ∧ -x 1 ≤ y 5 := by
  rw [mem_polytopeSet_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [ex68Y_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, one_mul, zero_mul, neg_mul,
      add_zero, zero_add] at h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, h3, by linarith, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> simp [ex68Y_def, Matrix.mulVec, dotProduct] <;> linarith

/-- Every singleton `{x} ∈ 𝔓(z)` corresponds exactly to `x ∈ P(z_{2..7})` when
`0 ≤ z 0` and `0 ≤ z 1`. -/
theorem mem_polytopicSetFamily_ex68_singleton_iff {z : Fin 8 → ℝ}
    (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) (x : StateSpace 2) :
    ({x} : Compacts (StateSpace 2)) ∈ polytopicSetFamily ex68Y ex68G ex68Z z ↔
      x ∈ polytopeSet ex68Y ![z 2, z 3, z 4, z 5, z 6, z 7] := by
  rw [mem_polytopicSetFamily_iff]
  constructor
  · rintro ⟨y, hy, hXy⟩
    have hZ := (mem_paramPolytope_iff.mp hy).2
    have hxy : x ∈ polytopeSet ex68Y y := hXy (mem_singleton x)
    exact polytopeSet_mono ex68Y (fun i ↦ by
      have hi := hZ ⟨i.1 + 2, by omega⟩
      fin_cases i <;>
        simpa [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using hi) hxy
  · intro hx
    refine ⟨ex68Y *ᵥ x.ofLp, mem_paramPolytope_iff.mpr ⟨?_, fun r ↦ ?_⟩, ?_⟩
    · rw [mem_configCone_iff]; intro r
      rw [Matrix.mulVec_mulVec, ex68G_mul_ex68Y, Matrix.zero_mulVec]; rfl
    · have hmem := mem_polytopicSet_ex68Y_iff.mp hx
      change x 0 ≤ z 2 ∧ x 0 + x 1 ≤ z 3 ∧ x 1 ≤ z 4 ∧
        -x 0 ≤ z 5 ∧ -x 0 - x 1 ≤ z 6 ∧ -x 1 ≤ z 7 at hmem
      fin_cases r <;> dsimp <;>
        simp only [ex68Z_def, ex68Y_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_six,
          Fin.sum_univ_two] <;>
        linarith
    · intro p hp
      rw [mem_singleton_iff.mp hp]
      exact mem_polytopeSet_iff.mpr fun _ ↦ le_rfl

private lemma ex68_diff_sq_le {y : Fin 6 → ℝ} {x x' : StateSpace 2}
    (hx : x ∈ polytopeSet ex68Y y) (hx' : x' ∈ polytopeSet ex68Y y) :
    (x 0 - x' 0) ^ 2 ≤ (y 0 + y 3) ^ 2 ∧ (x 1 - x' 1) ^ 2 ≤ (y 2 + y 5) ^ 2 := by
  obtain ⟨hx0, _, hx2, hx3, _, hx5⟩ := mem_polytopicSet_ex68Y_iff.mp hx
  obtain ⟨hx'0, _, hx'2, hx'3, _, hx'5⟩ := mem_polytopicSet_ex68Y_iff.mp hx'
  constructor
  · have hlo : -(y 0 + y 3) ≤ x 0 - x' 0 := by linarith
    have hhi : x 0 - x' 0 ≤ y 0 + y 3 := by linarith
    nlinarith
  · have hlo : -(y 2 + y 5) ≤ x 1 - x' 1 := by linarith
    have hhi : x 1 - x' 1 ≤ y 2 + y 5 := by linarith
    nlinarith

private lemma ex68_intrinsic_elem_le {z : Fin 8 → ℝ}
    (hne : (paramPolytope ex68G ex68Z z).Nonempty) (i : Fin 2)
    {X : Compacts (StateSpace 2)}
    (hX : X ∈ (polytopicEnsemble ex68Y ex68G ex68Z z hne
      (isCompact_polytopicSetFamily_ex68 z) : Set (Compacts (StateSpace 2))))
    {x x' : StateSpace 2} (hx : x ∈ (X : Set (StateSpace 2)))
    (hx' : x' ∈ (X : Set (StateSpace 2))) :
    |x i - x' i| ≤ z ⟨i.1, by omega⟩ := by
  rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff] at hX
  obtain ⟨y, hy, hXy⟩ := hX; have hZy := (mem_paramPolytope_iff.mp hy).2
  have hxm := mem_polytopicSet_ex68Y_iff.mp (hXy hx)
  have hx'm := mem_polytopicSet_ex68Y_iff.mp (hXy hx')
  have hz0y := hZy 0; have hz1y := hZy 1
  simp [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hz0y hz1y
  fin_cases i <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith

/-- Every `z ∈ metaCone ex68H` yields a nonempty parameter polytope
`paramPolytope ex68G ex68Z z`. -/
theorem ex68_paramPolytope_nonempty_of_mem_metaCone {z : Fin 8 → ℝ} (hz : z ∈ metaCone ex68H) :
    (paramPolytope ex68G ex68Z z).Nonempty := by
  obtain ⟨hz0, _, hz1, ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩, _⟩ := ex68H_unpack hz
  let v₀ : StateSpace 2 := WithLp.toLp 2 ![z 2, z 3 - z 2]
  have hv₀ : v₀ ∈ polytopeSet ex68Y ![z 2, z 3, z 4, z 5, z 6, z 7] := by
    rw [mem_polytopicSet_ex68Y_iff]
    change z 2 ≤ z 2 ∧ z 2 + (z 3 - z 2) ≤ z 3 ∧ z 3 - z 2 ≤ z 4 ∧
      -z 2 ≤ z 5 ∧ -z 2 - (z 3 - z 2) ≤ z 6 ∧ -(z 3 - z 2) ≤ z 7
    exact ⟨le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨y, hy, _⟩ := mem_polytopicSetFamily_iff.mp
    ((mem_polytopicSetFamily_ex68_singleton_iff hz0 hz1 v₀).mpr hv₀)
  exact ⟨y, hy⟩

/-- Exact Section 6.8 extrinsic risk identity `ex68Risk (𝔓(z)) = ex68R z` for all
`z ∈ metaCone ex68H` (`paper.tex` line 1457). -/
theorem ex68Risk_eq_ex68R_of_mem_metaCone {z : Fin 8 → ℝ} (hz : z ∈ metaCone ex68H) :
    ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z
      (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) =
      ex68R z := by
  obtain ⟨hz0, _, hz1, ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩, _⟩ := ex68H_unpack hz
  let 𝔓 := polytopicEnsemble ex68Y ex68G ex68Z z
    (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)
  let yTop : Fin 6 → ℝ := ![z 2, z 3, z 4, z 5, z 6, z 7]
  have hmemS : ∀ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ↔
        x ∈ polytopeSet ex68Y yTop := fun x ↦ by
    dsimp [𝔓]; rw [coe_polytopicEnsemble]
    exact mem_polytopicSetFamily_ex68_singleton_iff hz0 hz1 x
  let v₀ : StateSpace 2 := WithLp.toLp 2 ![z 2, z 3 - z 2]
  let v₁ : StateSpace 2 := WithLp.toLp 2 ![z 3 - z 4, z 4]
  let v₂ : StateSpace 2 := WithLp.toLp 2 ![-z 5, z 4]
  let v₃ : StateSpace 2 := WithLp.toLp 2 ![-z 5, z 5 - z 6]
  let v₄ : StateSpace 2 := WithLp.toLp 2 ![z 7 - z 6, -z 7]
  have hY : ∀ a b : ℝ, a ≤ z 2 → a + b ≤ z 3 → b ≤ z 4 → -a ≤ z 5 → -a - b ≤ z 6 → -b ≤ z 7 →
      (WithLp.toLp 2 ![a, b] : StateSpace 2) ∈ polytopeSet ex68Y yTop :=
    fun _ _ h0 h1 h2 h3 h4 h5 ↦ mem_polytopicSet_ex68Y_iff.mpr ⟨h0, h1, h2, h3, h4, h5⟩
  have hv₀ : v₀ ∈ polytopeSet ex68Y yTop :=
    hY _ _ le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hv₁ : v₁ ∈ polytopeSet ex68Y yTop :=
    hY _ _ (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have hv₂ : v₂ ∈ polytopeSet ex68Y yTop :=
    hY _ _ (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have hv₃ : v₃ ∈ polytopeSet ex68Y yTop :=
    hY _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hv₄ : v₄ ∈ polytopeSet ex68Y yTop :=
    hY _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hsup_row : ∀ i : Fin 6, sSup {r : ℝ | ∃ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (ex68Y *ᵥ x.ofLp) i} = yTop i := fun i ↦ by
    apply le_antisymm
    · refine csSup_le ⟨(ex68Y *ᵥ v₀.ofLp) i, v₀, (hmemS v₀).mpr hv₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; exact (mem_polytopeSet_iff.mp ((hmemS x).mp hx)) i
    · have hwit : ∃ x ∈ polytopeSet ex68Y yTop, (ex68Y *ᵥ x.ofLp) i = yTop i := by
        fin_cases i
        · exact ⟨v₀, hv₀, by simp [ex68Y_def, v₀, yTop, Matrix.mulVec, dotProduct]⟩
        · exact ⟨v₀, hv₀, by simp [ex68Y_def, v₀, yTop, Matrix.mulVec, dotProduct]⟩
        · exact ⟨v₁, hv₁, by simp [ex68Y_def, v₁, yTop, Matrix.mulVec, dotProduct]⟩
        · exact ⟨v₂, hv₂, by simp [ex68Y_def, v₂, yTop, Matrix.mulVec, dotProduct]⟩
        · exact ⟨v₃, hv₃, by simp [ex68Y_def, v₃, yTop, Matrix.mulVec, dotProduct]⟩
        · exact ⟨v₄, hv₄, by simp [ex68Y_def, v₄, yTop, Matrix.mulVec, dotProduct]⟩
      obtain ⟨x, hx, hxeq⟩ := hwit
      have hbdd : BddAbove {r : ℝ | ∃ x : StateSpace 2,
          ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
            r = (ex68Y *ᵥ x.ofLp) i} :=
        ⟨yTop i, fun _ ⟨w, hw, hwr⟩ ↦ hwr ▸ (mem_polytopeSet_iff.mp ((hmemS w).mp hw)) i⟩
      exact hxeq ▸ le_csSup hbdd ⟨x, (hmemS x).mpr hx, rfl⟩
  have hdiff : ∀ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
      ({x'} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2} = if j = 0 then (z 2 + z 5) ^ 2 else (z 4 + z 7) ^ 2 := fun j ↦ by
    set A := {r : ℝ | ∃ x x' : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
      ({x'} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2}
    have hle : ∀ r ∈ A, r ≤ if j = 0 then (z 2 + z 5) ^ 2 else (z 4 + z 7) ^ 2 := by
      rintro _ ⟨x, x', hx, hx', rfl⟩
      have hd := ex68_diff_sq_le ((hmemS x).mp hx) ((hmemS x').mp hx')
      fin_cases j <;> dsimp <;> [exact hd.1; exact hd.2]
    have hwit : (if j = 0 then (z 2 + z 5) ^ 2 else (z 4 + z 7) ^ 2) ∈ A := by
      fin_cases j <;> dsimp
      · exact ⟨v₀, v₂, (hmemS v₀).mpr hv₀, (hmemS v₂).mpr hv₂, by simp [v₀, v₂]⟩
      · exact ⟨v₁, v₄, (hmemS v₁).mpr hv₁, (hmemS v₄).mpr hv₄, by simp [v₁, v₄]⟩
    exact le_antisymm (csSup_le ⟨0, v₀, v₀, (hmemS v₀).mpr hv₀, (hmemS v₀).mpr hv₀, by simp⟩ hle)
      (le_csSup ⟨_, hle⟩ hwit)
  change ex68Risk 𝔓 = ex68R z
  unfold ex68Risk ex68R
  simp_rw [hsup_row, Fin.sum_univ_two, hdiff, Fin.sum_univ_six]
  simp [yTop]

/-- Exact Section 6.8 intrinsic deviation identity `ex68Intrinsic (𝔓(z)) = ex68D z` for all
`z ∈ metaCone ex68H` (`paper.tex` line 1458). -/
theorem ex68Intrinsic_eq_ex68D_of_mem_metaCone {z : Fin 8 → ℝ} (hz : z ∈ metaCone ex68H) :
    ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z
      (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) =
      ex68D z := by
  obtain ⟨hz0, _, hz1, ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩, hz25, hz47, hz1_47, hz01_36, hz0_357,
    hz0_246, hz0_2356, hz1_246, hz1_2356, hz1_357⟩ := ex68H_unpack hz
  let 𝔓 := polytopicEnsemble ex68Y ex68G ex68Z z
    (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)
  apply le_antisymm (ex68Intrinsic_le_ex68D (ex68_paramPolytope_nonempty_of_mem_metaCone hz)
    hz0 hz1)
  have hge : ∀ i : Fin 2, (z ⟨i.1, by omega⟩) ^ 2 ≤ (sSup {r : ℝ |
      ∃ X ∈ (𝔓 : Set (Compacts (StateSpace 2))), ∃ x ∈ (X : Set (StateSpace 2)),
      ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}) ^ 2 := by
    intro i
    set A := {r : ℝ | ∃ X ∈ (𝔓 : Set (Compacts (StateSpace 2))),
      ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}
    have hA_bdd : BddAbove A :=
      ⟨z ⟨i.1, by omega⟩, fun _ ⟨_, hX, _, hx, _, hx', hr⟩ ↦
        hr ▸ ex68_intrinsic_elem_le _ i hX hx hx'⟩
    have hmem_z : z ⟨i.1, by omega⟩ ∈ A := by
      fin_cases i
      · let c := min (z 4) (z 3 + z 5 - z 0)
        let a := min (z 2 - z 0) (z 3 - z 0 - c)
        let y0 : Fin 6 → ℝ := ![a + z 0, a + z 0 + c, c, -a, -a - c, -c]
        have hy0G : y0 ∈ configCone ex68G :=
          ex68G_mulVec_of_bounds (by dsimp [y0]; linarith) (by dsimp [y0]; linarith)
            (by dsimp [y0]; linarith) (by dsimp [y0]; linarith) (by dsimp [y0]; linarith)
            (by dsimp [y0]; linarith)
        have hy0Z : y0 ∈ paramPolytope ex68G ex68Z z := by
          refine mem_paramPolytope_iff.mpr ⟨hy0G, fun r ↦ ?_⟩
          have hc1 : c ≤ z 4 := min_le_left _ _; have hc2 : c ≤ z 3 + z 5 - z 0 := min_le_right _ _
          have hc3 : -z 7 ≤ c := le_min (by linarith) (by linarith)
          have hc4 : z 0 - z 2 - z 6 ≤ c := le_min (by linarith) (by linarith)
          have ha1 : a ≤ z 2 - z 0 := min_le_left _ _
          have ha2 : a ≤ z 3 - z 0 - c := min_le_right _ _
          have ha3 : -z 5 ≤ a := le_min (by linarith) (by linarith)
          have ha4 : -z 6 - c ≤ a := le_min (by linarith) (by linarith)
          fin_cases r <;> dsimp [y0] <;>
            simp [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith
        let X : Compacts (StateSpace 2) :=
          polytopeCompact ex68Y y0 (isBounded_polytopeSet_ex68Y y0)
        have hX_mem : X ∈ (𝔓 : Set (Compacts (StateSpace 2))) := by
          rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff]
          exact ⟨y0, hy0Z, by dsimp [X]; rw [coe_polytopeCompact]⟩
        let p₀ : StateSpace 2 := WithLp.toLp 2 ![a, c]
        let p₁ : StateSpace 2 := WithLp.toLp 2 ![a + z 0, c]
        have hp₀ : p₀ ∈ (X : Set (StateSpace 2)) := by
          dsimp [X]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [p₀, y0]
          exact ⟨by linarith, by linarith, le_rfl, le_rfl, le_rfl, le_rfl⟩
        have hp₁ : p₁ ∈ (X : Set (StateSpace 2)) := by
          dsimp [X]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [p₁, y0]
          exact ⟨le_rfl, le_rfl, le_rfl, by linarith, by linarith, le_rfl⟩
        refine ⟨X, hX_mem, p₁, hp₁, p₀, hp₀, ?_⟩
        simp [p₀, p₁, abs_of_nonneg hz0]
      · let b := min (z 4 - z 1) (z 3 + z 5 - z 1)
        let d := min (z 2) (z 3 - z 1 - b)
        let y1 : Fin 6 → ℝ := ![d, d + b + z 1, b + z 1, -d, -d - b, -b]
        have hy1G : y1 ∈ configCone ex68G :=
          ex68G_mulVec_of_bounds (by dsimp [y1]; linarith) (by dsimp [y1]; linarith)
            (by dsimp [y1]; linarith) (by dsimp [y1]; linarith) (by dsimp [y1]; linarith)
            (by dsimp [y1]; linarith)
        have hy1Z : y1 ∈ paramPolytope ex68G ex68Z z := by
          refine mem_paramPolytope_iff.mpr ⟨hy1G, fun r ↦ ?_⟩
          have hb1 : b ≤ z 4 - z 1 := min_le_left _ _
          have hb2 : b ≤ z 3 + z 5 - z 1 := min_le_right _ _
          have hb3 : -z 7 ≤ b := le_min (by linarith) (by linarith)
          have hb4 : -z 2 - z 6 ≤ b := le_min (by linarith) (by linarith)
          have hd1 : d ≤ z 2 := min_le_left _ _; have hd2 : d ≤ z 3 - z 1 - b := min_le_right _ _
          have hd3 : -z 5 ≤ d := le_min (by linarith) (by linarith)
          have hd4 : -z 6 - b ≤ d := le_min (by linarith) (by linarith)
          fin_cases r <;> dsimp [y1] <;>
            simp [ex68Z_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith
        let X : Compacts (StateSpace 2) :=
          polytopeCompact ex68Y y1 (isBounded_polytopeSet_ex68Y y1)
        have hX_mem : X ∈ (𝔓 : Set (Compacts (StateSpace 2))) := by
          rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff]
          exact ⟨y1, hy1Z, by dsimp [X]; rw [coe_polytopeCompact]⟩
        let q₀ : StateSpace 2 := WithLp.toLp 2 ![d, b]
        let q₁ : StateSpace 2 := WithLp.toLp 2 ![d, b + z 1]
        have hq₀ : q₀ ∈ (X : Set (StateSpace 2)) := by
          dsimp [X]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [q₀, y1]
          exact ⟨le_rfl, by linarith, by linarith, le_rfl, le_rfl, le_rfl⟩
        have hq₁ : q₁ ∈ (X : Set (StateSpace 2)) := by
          dsimp [X]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [q₁, y1]
          exact ⟨le_rfl, by linarith, le_rfl, le_rfl, by linarith, by linarith⟩
        refine ⟨X, hX_mem, q₁, hq₁, q₀, hq₀, ?_⟩
        simp [q₀, q₁, abs_of_nonneg hz1]
    have hz_nonneg : 0 ≤ z ⟨i.1, by omega⟩ := by fin_cases i <;> [exact hz0; exact hz1]
    have hle_sup := le_csSup hA_bdd hmem_z
    nlinarith
  unfold ex68Intrinsic ex68D
  rw [Fin.sum_univ_two]
  exact add_le_add (hge 0) (hge 1)

/-- Exact stage cost equality `l(z, u) = ℜ(𝔓(z)) + 0.01 * 𝔇°(𝔓(z)) + c(u)` for all
`z ∈ metaCone ex68H` (`paper.tex` line 1466). -/
theorem ex68StageCost_eq_of_mem_metaCone {kJ : ℕ} {z : Fin 8 → ℝ} (hz : z ∈ metaCone ex68H)
    (u : Fin kJ → StateSpace 1) :
    ex68StageCost z u =
      ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z
        (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) +
      (1 / 100 : ℝ) * ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z
        (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) +
      ex68C_cost u := by
  rw [ex68Risk_eq_ex68R_of_mem_metaCone hz, ex68Intrinsic_eq_ex68D_of_mem_metaCone hz]
  rfl

/-- Nontrivial joint non-vacuity witness inside `metaCone ex68H`: `z = ![1, 2, 2, 2, 2, 2, 2, 2]`
belongs to `metaCone ex68H`, instantiating `ex68Risk_eq_ex68R_of_mem_metaCone`,
`ex68Intrinsic_eq_ex68D_of_mem_metaCone`, and `ex68StageCost_eq_of_mem_metaCone` off zero. -/
theorem ex68_metaCone_witness {kJ : ℕ} (u : Fin kJ → StateSpace 1) :
    let z : Fin 8 → ℝ := ![1, 2, 2, 2, 2, 2, 2, 2]
    ∃ hz : z ∈ metaCone ex68H,
      ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z
        (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) =
        1624 ∧
      ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z
        (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) =
        5 ∧
      ex68StageCost z u =
        ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z
          (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) +
        (1 / 100 : ℝ) * ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z
          (ex68_paramPolytope_nonempty_of_mem_metaCone hz) (isCompact_polytopicSetFamily_ex68 z)) +
        ex68C_cost u := by
  intro z
  have hz : z ∈ metaCone ex68H := by
    rw [mem_metaCone_iff]; intro r
    fin_cases r <;> norm_num [ex68H_def, z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  refine ⟨hz, ?_, ?_, ex68StageCost_eq_of_mem_metaCone hz u⟩
  · rw [ex68Risk_eq_ex68R_of_mem_metaCone hz]; norm_num [ex68R, z, Fin.sum_univ_six]
  · rw [ex68Intrinsic_eq_ex68D_of_mem_metaCone hz]; norm_num [ex68D, z]

/-- Convexity of the Section 6.8 input constraint set `ex68U`. -/
theorem convex_ex68U : Convex ℝ (ex68U : Set (StateSpace 1)) := by
  dsimp only [ex68U]; rw [coe_closedBallCompact]; exact convex_closedBall 0 55

/-- Closedness of the Section 6.8 state constraint set `ex68X`. -/
theorem isClosed_ex68X : IsClosed ex68X :=
  isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- Convexity of the Section 6.8 state constraint set `ex68X`. -/
theorem convex_ex68X : Convex ℝ ex68X := fun x hx y hy a b ha hb _ ↦ by
  rw [mem_ex68X_iff] at hx hy ⊢
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; nlinarith

/-- Observability of the Section 6.8 linear pair `(ex68A, ex68C)`. -/
theorem isObservable_ex68 : Matrix.IsObservable ex68A ex68C := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0' : x 0 = 0 := by
    have h0 := congrFun (hx 0) 0
    simpa [pow_zero, ex68C_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have h1' : (3 / 2 : ℝ) * x 0 + x 1 = 0 := by
    have h1 := congrFun (hx 1) 0
    simpa [pow_one, ex68C_def, ex68A_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using h1
  ext i; fin_cases i <;> dsimp <;> linarith

/-- Explicit initial ensemble parameter `z₀ = [6, 6, 23, 46, 23, -17, -34, -17]ᵀ` for
`ex68X0 = [17, 23]²`. -/
noncomputable def ex68Z0 : Fin 8 → ℝ := ![6, 6, 23, 46, 23, -17, -34, -17]

/-- Non-vacuity check: `ex68X0Bar ∈ paramPolytope ex68G ex68Z ex68Z0`. -/
theorem ex68X0Bar_mem_paramPolytope_ex68Z0 :
    ex68X0Bar ∈ paramPolytope ex68G ex68Z ex68Z0 := by
  rw [mem_paramPolytope_iff, mem_configCone_iff]; constructor
  · intro r; fin_cases r <;>
      norm_num [ex68G_def, ex68X0Bar, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · intro r; fin_cases r <;>
      norm_num [ex68Z_def, ex68X0Bar, ex68Z0, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Row 2 of `ex68H *ᵥ ex68Z0` equals `6 > 0`, so `ex68Z0 ∉ metaCone ex68H` even though the exact
cost identities `ex68Risk_ex68Z0_eq` and `ex68Intrinsic_ex68Z0_eq` hold on `ex68Z0`. -/
theorem ex68Z0_not_mem_metaCone : ex68Z0 ∉ metaCone ex68H := by
  intro hz
  have h2 := (mem_metaCone_iff.mp hz) 2
  norm_num [ex68H_def, ex68Z0, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h2

/-- Non-vacuity witness: `paramPolytope ex68G ex68Z ex68Z0` is nonempty. -/
theorem ex68Z0_paramPolytope_nonempty :
    (paramPolytope ex68G ex68Z ex68Z0).Nonempty :=
  ⟨ex68X0Bar, ex68X0Bar_mem_paramPolytope_ex68Z0⟩

/-- Non-vacuity check: `ex68X0 ∈ polytopicSetFamily ex68Y ex68G ex68Z ex68Z0`. -/
theorem ex68X0_mem_polytopicSetFamily_ex68Z0 :
    ex68X0 ∈ polytopicSetFamily ex68Y ex68G ex68Z ex68Z0 := by
  refine mem_polytopicSetFamily_iff.mpr ⟨ex68X0Bar, ex68X0Bar_mem_paramPolytope_ex68Z0, ?_⟩
  dsimp only [ex68X0]; rw [coe_polytopeCompact]

/-- Exact extrinsic identity (`paper.tex` line 1475): `ensembleUnion (𝔓(z₀)) = X₀ = [17, 23]²`. -/
theorem ex68X0_ensembleUnion_eq :
    ensembleUnion (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
      ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) = ex68X0 := by
  ext x
  change x ∈ ensembleUnion (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
      ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) ↔
    x ∈ ex68X0
  rw [mem_ensembleUnion_iff, coe_polytopicEnsemble]
  refine ⟨fun ⟨X, hX, hxX⟩ ↦ ?_, fun hx ↦ ⟨ex68X0, ex68X0_mem_polytopicSetFamily_ex68Z0, hx⟩⟩
  obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
  have hZy := (mem_paramPolytope_iff.mp hy).2
  have hle : ∀ i : Fin 6, y i ≤ ex68X0Bar i := fun i ↦ by
    have hr := hZy ⟨i.1 + 2, by omega⟩
    fin_cases i <;>
      simpa [ex68Z_def, ex68X0Bar, ex68Z0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using hr
  change x ∈ (ex68X0 : Set (StateSpace 2))
  dsimp only [ex68X0]; rw [coe_polytopeCompact]
  exact polytopeSet_mono ex68Y hle (hXy hxX)

private lemma mem_polytopicEnsemble_ex68Z0_singleton_iff (x : StateSpace 2) :
    ({x} : Compacts (StateSpace 2)) ∈
        (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
          ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0) :
          Set (Compacts (StateSpace 2))) ↔
      17 ≤ x 0 ∧ x 0 ≤ 23 ∧ 17 ≤ x 1 ∧ x 1 ≤ 23 := by
  rw [coe_polytopicEnsemble, mem_polytopicSetFamily_ex68_singleton_iff (by norm_num [ex68Z0])
    (by norm_num [ex68Z0]) x]
  have hbar : ![ex68Z0 2, ex68Z0 3, ex68Z0 4, ex68Z0 5, ex68Z0 6, ex68Z0 7] = ex68X0Bar := by
    ext i; fin_cases i <;> simp [ex68Z0, ex68X0Bar]
  rw [hbar, ← coe_polytopeCompact ex68Y ex68X0Bar (isBounded_polytopeSet_ex68Y ex68X0Bar)]
  change x ∈ (ex68X0 : Set (StateSpace 2)) ↔ _
  rw [coe_ex68X0]; simp only [mem_ofPred_eq, Fin.forall_fin_two, Set.mem_Icc]; tauto

/-- Exact extrinsic risk on `ex68Z0`: `ex68Risk (𝔓(ex68Z0)) = ex68R ex68Z0 = 8508`. -/
theorem ex68Risk_ex68Z0_eq :
    ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
      ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) = 8508 := by
  let 𝔓0 := polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
    ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)
  let c23 : StateSpace 2 := WithLp.toLp 2 ![23, 23]
  let c17 : StateSpace 2 := WithLp.toLp 2 ![17, 17]
  have hc23 : ({c23} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) :=
    (mem_polytopicEnsemble_ex68Z0_singleton_iff c23).mpr (by dsimp [c23]; norm_num)
  have hc17 : ({c17} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) :=
    (mem_polytopicEnsemble_ex68Z0_singleton_iff c17).mpr (by dsimp [c17]; norm_num)
  have hrow : ∀ i : Fin 6, sSup {r : ℝ | ∃ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
        r = (ex68Y *ᵥ x.ofLp) i} = ex68X0Bar i := fun i ↦ by
    set A := {r : ℝ | ∃ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
        r = (ex68Y *ᵥ x.ofLp) i}
    have hA_le : ∀ r ∈ A, r ≤ ex68X0Bar i := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, _, _, _⟩ := (mem_polytopicEnsemble_ex68Z0_singleton_iff x).mp hx
      fin_cases i <;> norm_num [ex68Y_def, ex68X0Bar, Matrix.mulVec, dotProduct] <;> linarith
    have hwit : ex68X0Bar i ∈ A := by
      have hc (x) (hx : ({x} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))))
          (heq : (ex68Y *ᵥ x.ofLp) i = ex68X0Bar i) : ex68X0Bar i ∈ A := ⟨x, hx, heq.symm⟩
      fin_cases i
      · exact hc c23 hc23 (by norm_num [ex68Y_def, c23, ex68X0Bar, Matrix.mulVec, dotProduct])
      · exact hc c23 hc23 (by norm_num [ex68Y_def, c23, ex68X0Bar, Matrix.mulVec, dotProduct])
      · exact hc c23 hc23 (by norm_num [ex68Y_def, c23, ex68X0Bar, Matrix.mulVec, dotProduct])
      · exact hc c17 hc17 (by norm_num [ex68Y_def, c17, ex68X0Bar, Matrix.mulVec, dotProduct])
      · exact hc c17 hc17 (by norm_num [ex68Y_def, c17, ex68X0Bar, Matrix.mulVec, dotProduct])
      · exact hc c17 hc17 (by norm_num [ex68Y_def, c17, ex68X0Bar, Matrix.mulVec, dotProduct])
    exact le_antisymm (csSup_le ⟨ex68X0Bar i, hwit⟩ hA_le) (le_csSup ⟨ex68X0Bar i, hA_le⟩ hwit)
  have hdiff : ∀ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
      ({x'} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2} = 36 := fun j ↦ by
    set A := {r : ℝ | ∃ x x' : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
      ({x'} : Compacts (StateSpace 2)) ∈ (𝔓0 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2}
    have hA_le : ∀ r ∈ A, r ≤ 36 := by
      rintro _ ⟨x, x', hx, hx', rfl⟩
      obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := (mem_polytopicEnsemble_ex68Z0_singleton_iff x).mp hx
      obtain ⟨hx'0l, hx'0u, hx'1l, hx'1u⟩ := (mem_polytopicEnsemble_ex68Z0_singleton_iff x').mp hx'
      have hsq : ∀ {a b : ℝ}, 17 ≤ a → a ≤ 23 → 17 ≤ b → b ≤ 23 → (a - b) ^ 2 ≤ 36 :=
        fun h1 h2 h3 h4 ↦ by nlinarith
      fin_cases j <;> [exact hsq hx0l hx0u hx'0l hx'0u; exact hsq hx1l hx1u hx'1l hx'1u]
    have h36 : (36 : ℝ) ∈ A :=
      ⟨c23, c17, hc23, hc17, by fin_cases j <;> norm_num [c23, c17]⟩
    exact le_antisymm (csSup_le ⟨36, h36⟩ hA_le) (le_csSup ⟨36, hA_le⟩ h36)
  change ex68Risk 𝔓0 = 8508
  unfold ex68Risk; simp_rw [hrow, Fin.sum_univ_two, hdiff, Fin.sum_univ_six]; norm_num [ex68X0Bar]

/-- Exact intrinsic deviation on `ex68Z0`: `ex68Intrinsic (𝔓(ex68Z0)) = ex68D ex68Z0 = 72`. -/
theorem ex68Intrinsic_ex68Z0_eq :
    ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
      ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) = 72 := by
  let 𝔓0 := polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
    ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)
  have hle : ex68Intrinsic 𝔓0 ≤ 72 := by
    have h1 := ex68Intrinsic_le_ex68D ex68Z0_paramPolytope_nonempty
      (by norm_num [ex68Z0]) (by norm_num [ex68Z0])
    have hD : ex68D ex68Z0 = 72 := by norm_num [ex68D, ex68Z0]
    exact hD ▸ h1
  have hge : 72 ≤ ex68Intrinsic 𝔓0 := by
    let c23 : StateSpace 2 := WithLp.toLp 2 ![23, 23]
    let c17 : StateSpace 2 := WithLp.toLp 2 ![17, 17]
    have hX0 : ex68X0 ∈ (𝔓0 : Set (Compacts (StateSpace 2))) := by
      dsimp [𝔓0]; rw [coe_polytopicEnsemble]; exact ex68X0_mem_polytopicSetFamily_ex68Z0
    have hc23 : c23 ∈ (ex68X0 : Set (StateSpace 2)) := by
      rw [coe_ex68X0]; intro i; fin_cases i <;> norm_num [c23]
    have hc17 : c17 ∈ (ex68X0 : Set (StateSpace 2)) := by
      rw [coe_ex68X0]; intro i; fin_cases i <;> norm_num [c17]
    have hcoord : ∀ i : Fin 2, 36 ≤ (sSup {r : ℝ |
        ∃ X ∈ (𝔓0 : Set (Compacts (StateSpace 2))), ∃ x ∈ (X : Set (StateSpace 2)),
        ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}) ^ 2 := fun i ↦ by
      set A := {r : ℝ | ∃ X ∈ (𝔓0 : Set (Compacts (StateSpace 2))),
        ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}
      have hA_bdd : BddAbove A := by
        refine ⟨6, ?_⟩
        rintro _ ⟨_, hX, _, hx, _, hx', rfl⟩
        have h := ex68_intrinsic_elem_le _ i hX hx hx'
        fin_cases i <;> exact h.trans (by simp [ex68Z0])
      have h6 : (6 : ℝ) ∈ A :=
        ⟨ex68X0, hX0, c23, hc23, c17, hc17, by fin_cases i <;> norm_num [c23, c17]⟩
      have hs : 6 ≤ sSup A := le_csSup hA_bdd h6
      nlinarith
    change 72 ≤ ex68Intrinsic 𝔓0
    unfold ex68Intrinsic; rw [Fin.sum_univ_two]; linarith [hcoord 0, hcoord 1]
  exact le_antisymm hle hge

/-- Exact stage cost equality on `ex68Z0`, even though `ex68Z0 ∉ metaCone ex68H`. -/
theorem ex68StageCost_ex68Z0_eq {kJ : ℕ} (u : Fin kJ → StateSpace 1) :
    ex68StageCost ex68Z0 u =
      ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
        ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) +
      (1 / 100 : ℝ) * ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z ex68Z0
        ex68Z0_paramPolytope_nonempty (isCompact_polytopicSetFamily_ex68 ex68Z0)) +
      ex68C_cost u := by
  have hR : ex68R ex68Z0 = 8508 := by norm_num [ex68R, ex68Z0, Fin.sum_univ_six]
  have hD : ex68D ex68Z0 = 72 := by norm_num [ex68D, ex68Z0]
  unfold ex68StageCost
  rw [hR, hD, ex68Risk_ex68Z0_eq, ex68Intrinsic_ex68Z0_eq]

/-- Counterexample showing `ex68Intrinsic (𝔓(z)) = ex68D z` fails outside `metaCone ex68H` when
coordinate-width bounds are inactive (`z = ![1, 1, 0, 0, 0, 0, 0, 0]` gives `0 < 2`). -/
theorem ex68_quadratic_identities_counterexample_inactive :
    let z : Fin 8 → ℝ := ![1, 1, 0, 0, 0, 0, 0, 0]
    ∃ hne : (paramPolytope ex68G ex68Z z).Nonempty,
      ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z hne
        (isCompact_polytopicSetFamily_ex68 z)) = 0 ∧
      ex68D z = 2 ∧
      ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z hne
        (isCompact_polytopicSetFamily_ex68 z)) < ex68D z := by
  intro z
  have hne : (paramPolytope ex68G ex68Z z).Nonempty :=
    ⟨0, mem_paramPolytope_iff.mpr ⟨zero_mem_configCone ex68G, fun r ↦ by
      fin_cases r <;> simp [z]⟩⟩
  have hint : ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z hne
      (isCompact_polytopicSetFamily_ex68 z)) = 0 := by
    apply le_antisymm
    · unfold ex68Intrinsic
      have h0 : ∀ i : Fin 2, (sSup {r : ℝ |
          ∃ X ∈ (polytopicEnsemble ex68Y ex68G ex68Z z hne
            (isCompact_polytopicSetFamily_ex68 z) : Set (Compacts (StateSpace 2))),
          ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)),
            r = |x i - x' i|}) ^ 2 ≤ 0 := fun i ↦ by
        set A := {r : ℝ | ∃ X ∈ (polytopicEnsemble ex68Y ex68G ex68Z z hne
          (isCompact_polytopicSetFamily_ex68 z) : Set (Compacts (StateSpace 2))),
          ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}
        have hA_le0 : ∀ r ∈ A, r ≤ 0 := by
          rintro _ ⟨X, hX, x, hx, x', hx', rfl⟩
          rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff] at hX
          obtain ⟨y, hy, hXy⟩ := hX; have hZy := (mem_paramPolytope_iff.mp hy).2
          have hx_m := mem_polytopicSet_ex68Y_iff.mp (hXy hx)
          have hx'_m := mem_polytopicSet_ex68Y_iff.mp (hXy hx')
          have hz2 := hZy 2; have hz4 := hZy 4; have hz5 := hZy 5; have hz7 := hZy 7
          simp [ex68Z_def, z, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hz2 hz4 hz5 hz7
          fin_cases i <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith
        rcases A.eq_empty_or_nonempty with hAe | hAne
        · rw [hAe, Real.sSup_empty]; norm_num
        · have hs0 : sSup A = 0 := le_antisymm (csSup_le hAne hA_le0) (by
            obtain ⟨_, X, hX, x, hx, x', hx', rfl⟩ := hAne
            exact (abs_nonneg _).trans (le_csSup ⟨0, hA_le0⟩ ⟨X, hX, x, hx, x', hx', rfl⟩))
          rw [hs0]; norm_num
      rw [Fin.sum_univ_two]; linarith [h0 0, h0 1]
    · unfold ex68Intrinsic; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : ex68D z = 2 := by norm_num [ex68D, z]
  exact ⟨hne, hint, hD, by linarith⟩

/-- Counterexample showing both `ex68Intrinsic (𝔓(z)) < ex68D z` (`8 < 72`) and
`ex68Risk (𝔓(z)) < ex68R z` (`412 < 604`) hold strictly on a nonempty `𝔓(z)` outside
`metaCone ex68H` (`z = ![6, 6, 1, 10, 1, 1, 10, 1]`). -/
theorem ex68_quadratic_identities_counterexample_strict :
    let z : Fin 8 → ℝ := ![6, 6, 1, 10, 1, 1, 10, 1]
    ∃ hne : (paramPolytope ex68G ex68Z z).Nonempty,
      ex68Intrinsic (polytopicEnsemble ex68Y ex68G ex68Z z hne
        (isCompact_polytopicSetFamily_ex68 z)) = 8 ∧
      ex68D z = 72 ∧
      ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z hne
        (isCompact_polytopicSetFamily_ex68 z)) = 412 ∧
      ex68R z = 604 := by
  intro z
  let y₀ : Fin 6 → ℝ := ![1, 2, 1, 1, 2, 1]
  have hy₀G : y₀ ∈ configCone ex68G := by
    rw [mem_configCone_iff]; intro r
    fin_cases r <;> norm_num [ex68G_def, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hy₀ : y₀ ∈ paramPolytope ex68G ex68Z z := by
    refine mem_paramPolytope_iff.mpr ⟨hy₀G, fun r ↦ ?_⟩
    fin_cases r <;> norm_num [ex68Z_def, y₀, z, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hne : (paramPolytope ex68G ex68Z z).Nonempty := ⟨y₀, hy₀⟩
  let 𝔓 := polytopicEnsemble ex68Y ex68G ex68Z z hne (isCompact_polytopicSetFamily_ex68 z)
  let X₀ : Compacts (StateSpace 2) := polytopeCompact ex68Y y₀ (isBounded_polytopeSet_ex68Y y₀)
  have hX₀ : X₀ ∈ (𝔓 : Set (Compacts (StateSpace 2))) := by
    rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff]
    exact ⟨y₀, hy₀, by dsimp [X₀]; rw [coe_polytopeCompact]⟩
  let p1_1 : StateSpace 2 := WithLp.toLp 2 ![1, 1]
  let pm1_1 : StateSpace 2 := WithLp.toLp 2 ![-1, 1]
  let p1_m1 : StateSpace 2 := WithLp.toLp 2 ![1, -1]
  let pm1_m1 : StateSpace 2 := WithLp.toLp 2 ![-1, -1]
  have hp1_1 : p1_1 ∈ (X₀ : Set (StateSpace 2)) := by
    dsimp [X₀]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [p1_1, y₀]; norm_num
  have hpm1_1 : pm1_1 ∈ (X₀ : Set (StateSpace 2)) := by
    dsimp [X₀]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [pm1_1, y₀]; norm_num
  have hp1_m1 : p1_m1 ∈ (X₀ : Set (StateSpace 2)) := by
    dsimp [X₀]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [p1_m1, y₀]; norm_num
  have hpm1_m1 : pm1_m1 ∈ (X₀ : Set (StateSpace 2)) := by
    dsimp [X₀]; rw [coe_polytopeCompact, mem_polytopicSet_ex68Y_iff]; dsimp [pm1_m1, y₀]; norm_num
  have hint : ex68Intrinsic 𝔓 = 8 := by
    have hsup : ∀ i : Fin 2, sSup {r : ℝ | ∃ X ∈ (𝔓 : Set (Compacts (StateSpace 2))),
        ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)),
        r = |x i - x' i|} = 2 := fun i ↦ by
      set A := {r : ℝ | ∃ X ∈ (𝔓 : Set (Compacts (StateSpace 2))),
        ∃ x ∈ (X : Set (StateSpace 2)), ∃ x' ∈ (X : Set (StateSpace 2)), r = |x i - x' i|}
      have hA_le : ∀ r ∈ A, r ≤ 2 := by
        rintro _ ⟨X, hX, x, hx, x', hx', rfl⟩
        rw [coe_polytopicEnsemble, mem_polytopicSetFamily_iff] at hX
        obtain ⟨y, hy, hXy⟩ := hX; have hZy := (mem_paramPolytope_iff.mp hy).2
        have hxm := mem_polytopicSet_ex68Y_iff.mp (hXy hx)
        have hx'm := mem_polytopicSet_ex68Y_iff.mp (hXy hx')
        have hz2 := hZy 2; have hz4 := hZy 4; have hz5 := hZy 5; have hz7 := hZy 7
        simp [ex68Z_def, z, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hz2 hz4 hz5 hz7
        fin_cases i <;> dsimp <;> rw [abs_le] <;> constructor <;> linarith
      have hmem2 : (2 : ℝ) ∈ A := by
        fin_cases i
        · exact ⟨X₀, hX₀, p1_1, hp1_1, pm1_1, hpm1_1, by norm_num [p1_1, pm1_1]⟩
        · exact ⟨X₀, hX₀, p1_1, hp1_1, p1_m1, hp1_m1, by norm_num [p1_1, p1_m1]⟩
      exact le_antisymm (csSup_le ⟨2, hmem2⟩ hA_le) (le_csSup ⟨2, hA_le⟩ hmem2)
    unfold ex68Intrinsic; rw [Fin.sum_univ_two, hsup 0, hsup 1]; norm_num
  have hD : ex68D z = 72 := by norm_num [ex68D, z]
  have hmemS : ∀ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ↔
        x ∈ polytopeSet ex68Y ![z 2, z 3, z 4, z 5, z 6, z 7] := fun x ↦ by
    dsimp [𝔓]; rw [coe_polytopicEnsemble]
    exact mem_polytopicSetFamily_ex68_singleton_iff (by simp [z]) (by simp [z]) x
  have hbox : ∀ x : StateSpace 2,
      x ∈ polytopeSet ex68Y ![z 2, z 3, z 4, z 5, z 6, z 7] →
      -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 := fun x hx ↦ by
    have hm := mem_polytopicSet_ex68Y_iff.mp hx
    change x 0 ≤ 1 ∧ x 0 + x 1 ≤ 10 ∧ x 1 ≤ 1 ∧ -x 0 ≤ 1 ∧ -x 0 - x 1 ≤ 10 ∧ -x 1 ≤ 1 at hm
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsubX₀ : ∀ x ∈ (X₀ : Set (StateSpace 2)),
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) := fun x hx ↦ by
    rw [hmemS]; dsimp [X₀] at hx; rw [coe_polytopeCompact] at hx
    exact polytopeSet_mono ex68Y (fun i ↦ by fin_cases i <;> norm_num [y₀, z]) hx
  have hrisk : ex68Risk 𝔓 = 412 := by
    let target : Fin 6 → ℝ := ![1, 2, 1, 1, 2, 1]
    have hrow : ∀ i : Fin 6, sSup {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (ex68Y *ᵥ x.ofLp) i} = target i := fun i ↦ by
      set A := {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (ex68Y *ᵥ x.ofLp) i}
      have hA_le : ∀ r ∈ A, r ≤ target i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := hbox x ((hmemS x).mp hx)
        fin_cases i <;> simp [ex68Y_def, target, Matrix.mulVec, dotProduct] <;> linarith
      have hw {p} (hp : p ∈ (X₀ : Set (StateSpace 2)))
          (h : target i = (ex68Y *ᵥ p.ofLp) i) : target i ∈ A := ⟨p, hsubX₀ p hp, h⟩
      have hwit : target i ∈ A := by
        fin_cases i
        · exact hw hp1_1 (by norm_num [ex68Y_def, p1_1, target, Matrix.mulVec, dotProduct])
        · exact hw hp1_1 (by norm_num [ex68Y_def, p1_1, target, Matrix.mulVec, dotProduct])
        · exact hw hp1_1 (by norm_num [ex68Y_def, p1_1, target, Matrix.mulVec, dotProduct])
        · exact hw hpm1_1 (by norm_num [ex68Y_def, pm1_1, target, Matrix.mulVec, dotProduct])
        · exact hw hpm1_m1 (by norm_num [ex68Y_def, pm1_m1, target, Matrix.mulVec, dotProduct])
        · exact hw hp1_m1 (by norm_num [ex68Y_def, p1_m1, target, Matrix.mulVec, dotProduct])
      exact le_antisymm (csSup_le ⟨target i, hwit⟩ hA_le) (le_csSup ⟨target i, hA_le⟩ hwit)
    have hdiff : ∀ j : Fin 2, sSup {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2} = 4 := fun j ↦ by
      set A := {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        r = (x j - x' j) ^ 2}
      have hA_le : ∀ r ∈ A, r ≤ 4 := by
        rintro _ ⟨x, x', hx, hx', rfl⟩
        obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := hbox x ((hmemS x).mp hx)
        obtain ⟨hx'0l, hx'0u, hx'1l, hx'1u⟩ := hbox x' ((hmemS x').mp hx')
        have hsq : ∀ {a b : ℝ}, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → (a - b) ^ 2 ≤ 4 :=
          fun h1 h2 h3 h4 ↦ by nlinarith
        fin_cases j <;> [exact hsq hx0l hx0u hx'0l hx'0u; exact hsq hx1l hx1u hx'1l hx'1u]
      have h4 : (4 : ℝ) ∈ A := by
        fin_cases j
        · exact ⟨p1_1, pm1_1, hsubX₀ p1_1 hp1_1, hsubX₀ pm1_1 hpm1_1, by norm_num [p1_1, pm1_1]⟩
        · exact ⟨p1_1, p1_m1, hsubX₀ p1_1 hp1_1, hsubX₀ p1_m1 hp1_m1, by norm_num [p1_1, p1_m1]⟩
      exact le_antisymm (csSup_le ⟨4, h4⟩ hA_le) (le_csSup ⟨4, hA_le⟩ h4)
    unfold ex68Risk; simp_rw [hrow, Fin.sum_univ_two, hdiff, Fin.sum_univ_six]; norm_num [target]
  have hR : ex68R z = 604 := by norm_num [ex68R, z, Fin.sum_univ_six]
  exact ⟨hne, hint, hD, hrisk, hR⟩

/-- Counterexample showing `ex68R z < ex68Risk (𝔓(z))` (`39851 < 40000`) can also fail in the
opposite direction outside `metaCone ex68H` when `0 ∉ ensembleUnion 𝔓(z)`
(`z = ![0, 0, -99, -100, 0, 100, 100, 0]`). -/
theorem ex68Risk_gt_ex68R_counterexample :
    let z : Fin 8 → ℝ := ![0, 0, -99, -100, 0, 100, 100, 0]
    ∃ hne : (paramPolytope ex68G ex68Z z).Nonempty,
      ex68R z = 39851 ∧
      ex68Risk (polytopicEnsemble ex68Y ex68G ex68Z z hne
        (isCompact_polytopicSetFamily_ex68 z)) = 40000 := by
  intro z
  let y₀ : Fin 6 → ℝ := ![-100, -100, 0, 100, 100, 0]
  have hy₀ : y₀ ∈ paramPolytope ex68G ex68Z z := by
    refine mem_paramPolytope_iff.mpr ⟨?_, fun r ↦ ?_⟩
    · rw [mem_configCone_iff]; intro r
      fin_cases r <;> norm_num [ex68G_def, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    · fin_cases r <;> norm_num [ex68Z_def, y₀, z, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hne : (paramPolytope ex68G ex68Z z).Nonempty := ⟨y₀, hy₀⟩
  let 𝔓 := polytopicEnsemble ex68Y ex68G ex68Z z hne (isCompact_polytopicSetFamily_ex68 z)
  let p : StateSpace 2 := WithLp.toLp 2 ![-100, 0]
  have hsing : ∀ x : StateSpace 2,
      ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ↔ x = p := fun x ↦ by
    dsimp [𝔓]; rw [coe_polytopicEnsemble, mem_polytopicSetFamily_ex68_singleton_iff
      (by simp [z]) (by simp [z]) x, mem_polytopicSet_ex68Y_iff]
    change x 0 ≤ -99 ∧ x 0 + x 1 ≤ -100 ∧ x 1 ≤ 0 ∧
      -x 0 ≤ 100 ∧ -x 0 - x 1 ≤ 100 ∧ -x 1 ≤ 0 ↔ x = p
    constructor
    · rintro ⟨_, h1, h2, h3, _, _⟩
      have hx1 : x 1 = 0 := by linarith
      have hx0 : x 0 = -100 := by linarith
      ext i; fin_cases i <;> [exact hx0; exact hx1]
    · rintro rfl; dsimp [p]; norm_num
  have hR : ex68R z = 39851 := by norm_num [ex68R, z, Fin.sum_univ_six]
  have hrisk : ex68Risk 𝔓 = 40000 := by
    unfold ex68Risk
    have h1 : ∀ i : Fin 6, {r : ℝ | ∃ x : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
          r = (ex68Y *ᵥ x.ofLp) i} = {(ex68Y *ᵥ p.ofLp) i} := fun i ↦ by ext r; simp [hsing]
    have h2 : ∀ j : Fin 2, {r : ℝ | ∃ x x' : StateSpace 2,
        ({x} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
        ({x'} : Compacts (StateSpace 2)) ∈ (𝔓 : Set (Compacts (StateSpace 2))) ∧
          r = (x j - x' j) ^ 2} = {0} := fun j ↦ by ext r; simp [hsing]
    simp_rw [h1, h2, csSup_singleton]
    norm_num [Fin.sum_univ_six, Fin.sum_univ_two, ex68Y_def, p, Matrix.mulVec, dotProduct]
  exact ⟨hne, hR, hrisk⟩

end NumericalIllustration68

end Papers.arxiv_2307_04146
