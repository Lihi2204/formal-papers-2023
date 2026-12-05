module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12277.FixedPointBounds
public import Papers.arxiv_2307_12277.SafetyConstraints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV Genuine-Carrier Counterexamples (`README.md#formalization-notes` Backing)

Formalizes two genuine-carrier counterexamples for Section IV of Kin Cheong Sou and Henrik
Sandberg, *Resilient Scheduling of Control
Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`), under standard
Lean axioms:

1. `hbMat_non_singleton_feasible_counterexample`: a 3-bus (`N = 2`, `0 → 1 → 2`) radial instance
   with strictly positive impedances and capacities `C = ![1/10, 1/10]` where `(hbMat, hbVec)`
   contains strictly negative entries, admits a 1-slot bin-packing and makespan-`0` continuous
   rollout schedule, yet violates `IsSingletonFeasible`.
2. `hbMat_zero_capacity_bfdRawRun_defect`: a 2-bus (`N = 1`) zero-capacity (`C = ![0]`) radial
   instance where `hbMat = 0` and the literal un-guarded loop `bfdRawRun` outputs `numUsed = 0`,
   `y = 0`, and `x 0 0 = 1`.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private def twoBusLineTree : RadialTreeTopology 2 :=
  ⟨![0, 1], fun n ↦ by fin_cases n <;> decide⟩

private lemma twoBusLineTree_parent :
    twoBusLineTree.parent 0 = 0 ∧ twoBusLineTree.parent 1 = 1 := ⟨rfl, rfl⟩

private lemma twoBusLineTree_isAncestor (i j : Fin 2) :
    twoBusLineTree.IsAncestor i j ↔ i = j ∨ i = 0 := by
  refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
  · rcases fin2_cases j with rfl | rfl
    · have hle := twoBusLineTree.isAncestor_le hij
      exact Or.inl (Fin.ext (by omega))
    · rcases fin2_cases i with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rcases h with rfl | rfl
    · exact twoBusLineTree.isAncestor_self _
    · rcases fin2_cases j with rfl | rfl
      · exact twoBusLineTree.isAncestor_self 0
      · exact (twoBusLineTree.isAncestor_iff _ _).mpr
          (Or.inr ⟨0, twoBusLineTree_parent.2, twoBusLineTree.isAncestor_self 0⟩)

private lemma twoBusLineTree_descendantMatrix (i j : Fin 2) :
    twoBusLineTree.descendantMatrix i j = if i = j ∨ i = 0 then 1 else 0 := by
  rw [twoBusLineTree.descendantMatrix_apply, if_congr (twoBusLineTree_isAncestor i j) rfl rfl]

private lemma twoBus_desc00 : twoBusLineTree.descendantMatrix 0 0 = 1 := by
  rw [twoBusLineTree_descendantMatrix]; simp

private lemma twoBus_desc01 : twoBusLineTree.descendantMatrix 0 1 = 1 := by
  rw [twoBusLineTree_descendantMatrix]; simp

private lemma twoBus_desc10 : twoBusLineTree.descendantMatrix 1 0 = 0 := by
  rw [twoBusLineTree_descendantMatrix]; simp

private lemma twoBus_desc11 : twoBusLineTree.descendantMatrix 1 1 = 1 := by
  rw [twoBusLineTree_descendantMatrix]; simp

private noncomputable abbrev twoBusR : Fin 2 → ℝ := ![1 / 1000, 1 / 1000]
private noncomputable abbrev twoBusX : Fin 2 → ℝ := ![1 / 1000, 1 / 1000]
private noncomputable abbrev twoBusPL (pL1 : ℝ) : Fin 2 → ℝ := ![0, pL1]
private noncomputable abbrev twoBusQL (qL1 : ℝ) : Fin 2 → ℝ := ![0, qL1]
private noncomputable abbrev twoBusPGNom : Fin 2 → ℝ := ![0, 3 / 50]
private noncomputable abbrev twoBusQGNom : Fin 2 → ℝ := ![0, 4 / 50]
private noncomputable abbrev twoBusC : Fin 2 → ℝ := ![1 / 10, 1 / 10]
private noncomputable abbrev twoBusNuFloor : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable abbrev twoBusVHatL : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable abbrev twoBusIHatU : Fin 2 → ℝ := ![1, 1]
private noncomputable abbrev twoBusNuMin : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable abbrev twoBusNuMax : Fin 2 → ℝ := ![3 / 2, 3 / 2]
private noncomputable abbrev twoBusLMax : Fin 2 → ℝ := ![81 / 400, 1 / 4]

private lemma twoBus_R_ub (n i : Fin 2) :
    twoBusLineTree.resistanceMatrix twoBusR n i ≤ 2 / 1000 := by
  rcases fin2_cases n with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
  · simp only [RadialTreeTopology.resistanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc10]; norm_num [twoBusR]
  · simp only [RadialTreeTopology.resistanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc01, twoBus_desc10, twoBus_desc11]; norm_num [twoBusR]
  · simp only [RadialTreeTopology.resistanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc01, twoBus_desc10, twoBus_desc11]; norm_num [twoBusR]
  · simp only [RadialTreeTopology.resistanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc01, twoBus_desc11]; norm_num [twoBusR]

private lemma twoBus_X_ub (n i : Fin 2) :
    twoBusLineTree.reactanceMatrix twoBusX n i ≤ 2 / 1000 := by
  rcases fin2_cases n with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
  · simp only [RadialTreeTopology.reactanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc10]; norm_num [twoBusX]
  · simp only [RadialTreeTopology.reactanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc01, twoBus_desc10, twoBus_desc11]; norm_num [twoBusX]
  · simp only [RadialTreeTopology.reactanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc00, twoBus_desc01, twoBus_desc10, twoBus_desc11]; norm_num [twoBusX]
  · simp only [RadialTreeTopology.reactanceMatrix_apply, Fin.sum_univ_two,
      twoBus_desc01, twoBus_desc11]; norm_num [twoBusX]

private lemma twoBus_M_ge (n m : Fin 2) :
    -(1 : ℝ) / 1000 ≤ twoBusLineTree.lossVoltageMatrix twoBusR twoBusX n m := by
  rcases fin2_cases n with rfl | rfl <;> rcases fin2_cases m with rfl | rfl <;>
    · simp only [RadialTreeTopology.lossVoltageMatrix_def, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, twoBus_desc00, twoBus_desc01,
        twoBus_desc10, twoBus_desc11, show ((0 : Fin 2) = 1) = False by decide,
        show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      norm_num [twoBusR, twoBusX]

private lemma norm_ofReal_add_I_le_abs (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
  calc ‖(a : ℂ) + Complex.I * (b : ℂ)‖
      ≤ ‖(a : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
    _ = |a| + |b| := by simp [Complex.norm_real, Real.norm_eq_abs]

private lemma halfDiskMaxVal_le_abs_add_abs_add (a b r : ℝ) (hr : 0 ≤ r) :
    halfDiskMaxVal a b r ≤ |a| + |b| + r := by
  obtain ⟨⟨w, hw, heq⟩, _⟩ := isGreatest_halfDisk_dist_complex a b hr
  rw [← heq]
  have h1 := norm_sub_le ((a : ℂ) + Complex.I * (b : ℂ)) w
  have h2 := norm_ofReal_add_I_le_abs a b
  have h3 := (mem_halfDisk_iff.mp hw).2
  linarith

private lemma sqrt_sq_add_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith⟩

private lemma fpLossTerm_le_add {N : ℕ} (T : RadialTreeTopology N)
    {r x ell : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hell : ∀ k, 0 ≤ ell k) (n : Fin N) :
    fpLossTerm T r x ell n ≤
      (((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n +
        (((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n := by
  rw [fpLossTerm_eq_norm_real_im]
  have h1 := norm_ofReal_add_I_le_abs
    ((((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n)
    ((((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n)
  have hnn_r : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hr n m) (hell m)
  have hnn_x : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hx n m) (hell m)
  linarith [h1, abs_of_nonneg hnn_r, abs_of_nonneg hnn_x]

private lemma poly_four_cos_sin :
    polyCosVec 4 0 = 1 ∧ polySinVec 4 0 = 1 ∧
      polyCosVec 4 2 = -1 ∧ polySinVec 4 2 = -1 := by
  have hd : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  have hc_ne : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hs_eq : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have ha0 : (2 * (((0 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      Real.pi / 4 := by norm_num
  have ha2 : (2 * (((2 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      Real.pi / 4 + Real.pi := by norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polyCosVec_apply, ha0, hd, div_self hc_ne]
  · rw [polySinVec_apply, ha0, hd, hs_eq, div_self hc_ne]
  · rw [polyCosVec_apply, ha2, hd, Real.cos_add_pi, neg_div, div_self hc_ne]
  · rw [polySinVec_apply, ha2, hd, Real.sin_add_pi, hs_eq, neg_div, div_self hc_ne]

private lemma twoBus_ds :
    twoBusLineTree.descendantSet 0 = {0, 1} ∧ twoBusLineTree.descendantSet 1 = {1} := by
  constructor <;>
  · ext m; rw [twoBusLineTree.mem_descendantSet_iff, twoBusLineTree_isAncestor]
    rcases fin2_cases m with rfl | rfl <;> simp

private lemma twoBus_nom_feasible :
    IsInverterFeasible twoBusC twoBusPGNom twoBusQGNom := by
  rw [isInverterFeasible_iff]; intro n
  rcases fin2_cases n with rfl | rfl
  · simp
  · refine ⟨by norm_num, ?_⟩
    simp only [twoBusPGNom, twoBusQGNom, twoBusC]
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_le_iff]
    norm_num

private lemma twoBus_s_bounds (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000) :
    sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC 1 ≤ 11 / 100 ∧
      0 ≤ sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom 1 ∧
      sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom 1 ≤ 3 / 20 ∧
      sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom 0 = 0 ∧
      sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC 0 = 1 / 10 := by
  have hp1_nn : 0 ≤ twoBusPL pL1 1 := by
    simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpL1_bounds.1]
  have hq1_nn : 0 ≤ twoBusQL qL1 1 := by
    simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hqL1_bounds.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sStarVec_apply]
    refine (halfDiskMaxVal_le_abs_add_abs_add _ _ _ (by norm_num [twoBusC])).trans ?_
    rw [abs_of_nonneg hp1_nn, abs_of_nonneg hq1_nn]
    norm_num [twoBusC, twoBusPL, twoBusQL]; linarith [hpL1_bounds.2, hqL1_bounds.2]
  · rw [sNomVec_apply]; exact norm_nonneg _
  · rw [sNomVec_apply]
    refine (norm_ofReal_add_I_le_abs _ _).trans ?_
    have hp1 : |twoBusPGNom 1 - twoBusPL pL1 1| ≤ 3 / 50 := by
      rw [abs_le]; constructor <;> norm_num [twoBusPGNom, twoBusPL] <;>
        linarith [hpL1_bounds.1, hpL1_bounds.2]
    have hq1 : |twoBusQGNom 1 - twoBusQL qL1 1| ≤ 4 / 50 := by
      rw [abs_le]; constructor <;> norm_num [twoBusQGNom, twoBusQL] <;>
        linarith [hqL1_bounds.1, hqL1_bounds.2]
    linarith
  · simp [sNomVec_apply, twoBusPGNom, twoBusQGNom, twoBusPL, twoBusQL]
  · rw [sStarVec_apply, show twoBusPL pL1 0 = 0 from rfl, show twoBusQL qL1 0 = 0 from rfl,
      show twoBusC 0 = 1 / 10 from rfl, halfDiskMaxVal_zero_left (by norm_num)]

private lemma twoBus_neg_singleton_iub2 (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000)
    (u : Fin 2 → ℝ) (hu01 : u = 0 ∨ u = 1) :
    iub2Vec 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
      iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u ≤
      kroneckerVec (fun _ : Fin 4 ↦ (1 : ℝ))
        (kroneckerVec (fun _ : Fin 4 ↦ (1 : ℝ)) (fun n ↦ Real.sqrt (twoBusLMax n))) := by
  obtain ⟨hds0, hds1⟩ := twoBus_ds
  have hnom := twoBus_nom_feasible
  obtain ⟨hsStar1_ub, _, hsNom1_ub, _, _⟩ :=
    twoBus_s_bounds pL1 qL1 hpL1_bounds hqL1_bounds
  have hp1_nn : 0 ≤ twoBusPL pL1 1 := by
    simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpL1_bounds.1]
  have hq1_nn : 0 ≤ twoBusQL qL1 1 := by
    simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hqL1_bounds.1]
  have hr0 : ∀ k, 0 ≤ twoBusR k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hx0 : ∀ k, 0 ≤ twoBusX k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hv_nn : ∀ m, 0 ≤ twoBusVHatL m := fun m ↦ by rcases fin2_cases m with rfl | rfl <;> norm_num
  rw [← polygonal_sum_le_iff_iub2_con Finset.univ_nonempty Finset.univ_nonempty
    twoBusLineTree hv_nn twoBusR twoBusX twoBusIHatU (twoBusPL pL1) (twoBusQL qL1)
    twoBusPGNom twoBusQGNom twoBusC twoBusLMax u]
  intro n
  simp_rw [polygonal_four_eq_abs_add_abs]
  have hiub1_1 : (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
        twoBusPGNom twoBusQGNom +
      iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
        twoBusPGNom twoBusQGNom twoBusC *ᵥ u) 1 ≤ 3 / 10 := by
    rw [iub1Vec_def, iub1Mat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      twoBusLineTree.descendantMatrix_mulVec_apply, hds1, Finset.sum_singleton, Pi.add_apply,
      Matrix.mulVec_diagonal]
    have hv1 : (twoBusVHatL 1)⁻¹ = 2 := by norm_num
    rw [hv1]
    rcases hu01 with rfl | rfl
    · simp only [Pi.zero_apply, mul_zero, add_zero]; linarith [hsNom1_ub]
    · simp only [Pi.one_apply, mul_one]; linarith [hsStar1_ub]
  have hiub1_1_nn : 0 ≤ (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
        twoBusPGNom twoBusQGNom +
      iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
        twoBusPGNom twoBusQGNom twoBusC *ᵥ u) 1 := by
    have hnn : ∀ i, 0 ≤ u i := by rcases hu01 with rfl | rfl <;> simp
    refine add_nonneg
      (iub1Vec_nonneg twoBusLineTree hv_nn (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom 1)
      ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (iub1Mat_nonneg twoBusLineTree hv_nn hnom 1 i) (hnn i)
  have hloss_d : ∀ d : Fin 2 → ℝ, (∀ k, 0 ≤ d k) → d 1 = 1 / 1000 →
      0 ≤ (((twoBusLineTree.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ d m * twoBusIHatU m)) *ᵥ
        (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom +
          iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n ∧
      (((twoBusLineTree.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ d m * twoBusIHatU m)) *ᵥ
        (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom +
          iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n ≤ 1 / 1000 := by
    intro d _ hd1
    rcases fin2_cases n with rfl | rfl
    · have heq : (((twoBusLineTree.descendantMatrix - 1) *
            Matrix.diagonal (fun m ↦ d m * twoBusIHatU m)) *ᵥ
          (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom +
            iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) 0 =
          (1 / 1000) * (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom +
            iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC *ᵥ u) 1 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          twoBus_desc00, twoBus_desc01, show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
        norm_num [hd1, twoBusIHatU]
      rw [heq]; constructor <;> linarith
    · have heq : (((twoBusLineTree.descendantMatrix - 1) *
            Matrix.diagonal (fun m ↦ d m * twoBusIHatU m)) *ᵥ
          (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom +
            iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) 1 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          twoBus_desc10, twoBus_desc11, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
        norm_num
      rw [heq]; constructor <;> norm_num
  rcases hloss_d twoBusR hr0 rfl with ⟨hr_nn, hr_ub⟩
  rcases hloss_d twoBusX hx0 rfl with ⟨hx_nn, hx_ub⟩
  have hDp_Dq_C :
      |((twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) n +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ u) n)| ≤ 7 / 100 ∧
      |((twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) n +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ u) n)| ≤ 9 / 100 ∧
      ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusC) *ᵥ u) n ≤
        if u = 0 then 0 else if n = 0 then 1 / 5 else 1 / 10 := by
    rcases hu01 with rfl | rfl
    · simp only [Matrix.mulVec_zero, ↓reduceIte]
      rcases fin2_cases n with rfl | rfl
      · rw [twoBusLineTree.descendantMatrix_mulVec_apply,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds0,
          Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp only [Pi.sub_apply, show twoBusPL pL1 0 = 0 from rfl, show twoBusPGNom 0 = 0 from rfl,
          show twoBusQL qL1 0 = 0 from rfl, show twoBusQGNom 0 = 0 from rfl, sub_self, zero_add]
        refine ⟨?_, ?_, le_rfl⟩
        · rw [abs_le]; constructor <;> norm_num [twoBusPGNom, twoBusPL] <;>
            linarith [hpL1_bounds.1, hpL1_bounds.2]
        · rw [abs_le]; constructor <;> norm_num [twoBusQGNom, twoBusQL] <;>
            linarith [hqL1_bounds.1, hqL1_bounds.2]
      · rw [twoBusLineTree.descendantMatrix_mulVec_apply,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds1,
          Finset.sum_singleton, Finset.sum_singleton]
        simp only [Pi.sub_apply]
        refine ⟨?_, ?_, le_rfl⟩
        · rw [abs_le]; constructor <;> norm_num [twoBusPGNom, twoBusPL] <;>
            linarith [hpL1_bounds.1, hpL1_bounds.2]
        · rw [abs_le]; constructor <;> norm_num [twoBusQGNom, twoBusQL] <;>
            linarith [hqL1_bounds.1, hqL1_bounds.2]
    · have h1_not_zero : (1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp at this
      simp only [h1_not_zero, ↓reduceIte]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Pi.add_apply, ← Pi.add_apply, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
        twoBusLineTree.descendantMatrix_mulVec_apply,
        twoBusLineTree.descendantMatrix_mulVec_apply,
        twoBusLineTree.descendantMatrix_mulVec_apply]
      have hps : ∀ m, (twoBusPL pL1 - twoBusPGNom +
          Matrix.diagonal twoBusPGNom *ᵥ (1 : Fin 2 → ℝ)) m = twoBusPL pL1 m := fun m ↦ by
        rcases fin2_cases m with rfl | rfl <;> simp [Matrix.mulVec_diagonal]
      have hqs : ∀ m, (twoBusQL qL1 - twoBusQGNom +
          Matrix.diagonal twoBusQGNom *ᵥ (1 : Fin 2 → ℝ)) m = twoBusQL qL1 m := fun m ↦ by
        rcases fin2_cases m with rfl | rfl <;> simp [Matrix.mulVec_diagonal]
      have hcs : ∀ m, (Matrix.diagonal twoBusC *ᵥ (1 : Fin 2 → ℝ)) m = twoBusC m :=
        fun m ↦ by simp [Matrix.mulVec_diagonal]
      simp_rw [hps, hqs, hcs]
      rcases fin2_cases n with rfl | rfl
      · simp_rw [hds0, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        simp only [show twoBusPL pL1 0 = 0 from rfl, show twoBusQL qL1 0 = 0 from rfl,
          zero_add, ↓reduceIte]
        rw [abs_of_nonneg hp1_nn, abs_of_nonneg hq1_nn]
        refine ⟨?_, ?_, by norm_num [twoBusC]⟩
        · simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith [hpL1_bounds.2]
        · simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith [hqL1_bounds.2]
      · simp_rw [hds1, Finset.sum_singleton]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [abs_of_nonneg hp1_nn, abs_of_nonneg hq1_nn]
        refine ⟨?_, ?_, by norm_num [twoBusC]⟩
        · simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith [hpL1_bounds.2]
        · simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith [hqL1_bounds.2]
  have hv_inv : (twoBusVHatL n)⁻¹ = 2 := by rcases fin2_cases n with rfl | rfl <;> norm_num
  rw [hv_inv]
  have habs_rx :
      |(((twoBusLineTree.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m)) *ᵥ
        (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom +
          iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n| ≤ 1 / 1000 ∧
      |(((twoBusLineTree.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ twoBusX m * twoBusIHatU m)) *ᵥ
        (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom +
          iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
            twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n| ≤ 1 / 1000 :=
    ⟨(abs_of_nonneg hr_nn).symm ▸ hr_ub, (abs_of_nonneg hx_nn).symm ▸ hx_ub⟩
  rcases fin2_cases n with rfl | rfl
  · have hs : Real.sqrt (twoBusLMax 0) = 9 / 20 := by
      rw [show twoBusLMax 0 = (9 / 20 : ℝ) ^ 2 by norm_num [twoBusLMax], Real.sqrt_sq (by norm_num)]
    rw [hs]
    rcases hu01 with rfl | rfl
    · simp only [↓reduceIte] at hDp_Dq_C
      linarith [hDp_Dq_C.1, hDp_Dq_C.2.1, hDp_Dq_C.2.2, habs_rx.1, habs_rx.2]
    · have hne0 : (1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
      simp only [hne0, ↓reduceIte] at hDp_Dq_C
      have hp1 : |((twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) 0 +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ
            (1 : Fin 2 → ℝ)) 0)| ≤ 3 / 1000 := by
        rw [← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds0, Finset.sum_pair (by decide)]
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.one_apply, mul_one,
          sub_add_cancel, show twoBusPL pL1 0 = 0 from rfl, zero_add]
        rw [abs_of_nonneg hp1_nn]
        simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpL1_bounds.2]
      have hq1 : |((twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) 0 +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ
            (1 : Fin 2 → ℝ)) 0)| ≤ 3 / 1000 := by
        rw [← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds0, Finset.sum_pair (by decide)]
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.one_apply, mul_one,
          sub_add_cancel, show twoBusQL qL1 0 = 0 from rfl, zero_add]
        rw [abs_of_nonneg hq1_nn]
        simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hqL1_bounds.2]
      linarith [hp1, hq1, hDp_Dq_C.2.2, habs_rx.1, habs_rx.2]
  · have hs : Real.sqrt (twoBusLMax 1) = 1 / 2 := by
      rw [show twoBusLMax 1 = (1 / 2 : ℝ) ^ 2 by norm_num [twoBusLMax], Real.sqrt_sq (by norm_num)]
    rw [hs]
    rcases hu01 with rfl | rfl
    · simp only [↓reduceIte] at hDp_Dq_C
      linarith [hDp_Dq_C.1, hDp_Dq_C.2.1, hDp_Dq_C.2.2, habs_rx.1, habs_rx.2]
    · have hne0 : (1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
      simp only [hne0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hDp_Dq_C
      have hp1 : |((twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) 1 +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ
            (1 : Fin 2 → ℝ)) 1)| ≤ 3 / 1000 := by
        rw [← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds1, Finset.sum_singleton]
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.one_apply, mul_one,
          sub_add_cancel]
        rw [abs_of_nonneg hp1_nn]
        simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpL1_bounds.2]
      have hq1 : |((twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) 1 +
          ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ
            (1 : Fin 2 → ℝ)) 1)| ≤ 3 / 1000 := by
        rw [← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add,
          twoBusLineTree.descendantMatrix_mulVec_apply, hds1, Finset.sum_singleton]
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.one_apply, mul_one,
          sub_add_cancel]
        rw [abs_of_nonneg hq1_nn]
        simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hqL1_bounds.2]
      linarith [hp1, hq1, hDp_Dq_C.2.2, habs_rx.1, habs_rx.2]

private lemma twoBus_neg_singleton_vub (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000)
    (u : Fin 2 → ℝ) (hu01 : u = 0 ∨ u = 1) :
    vNomVec twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
      vubMat twoBusLineTree twoBusR twoBusX twoBusPGNom twoBusQGNom twoBusC *ᵥ u ≤
      twoBusNuMax := by
  intro n
  have hnom := twoBus_nom_feasible
  have hr0 : ∀ k, 0 ≤ twoBusR k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hx0 : ∀ k, 0 ≤ twoBusX k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  rw [Pi.add_apply]
  have hvnom_ub : vNomVec twoBusLineTree 1 twoBusR twoBusX
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom n ≤ 11 / 10 := by
    rw [vNomVec_apply]
    have hRp :
        (twoBusLineTree.resistanceMatrix twoBusR *ᵥ (twoBusPGNom - twoBusPL pL1)) n ≤ 1 / 500 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 :
          twoBusLineTree.resistanceMatrix twoBusR n 0 * (twoBusPGNom - twoBusPL pL1) 0 = 0 := by
        simp [Pi.sub_apply, twoBusPGNom, twoBusPL]
      have h1 : twoBusLineTree.resistanceMatrix twoBusR n 1 * (twoBusPGNom - twoBusPL pL1) 1 ≤
          (2 / 1000) * (3 / 50) :=
        mul_le_mul (twoBus_R_ub n 1)
          (by simp only [Pi.sub_apply, twoBusPGNom, twoBusPL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hpL1_bounds.1])
          (by simp only [Pi.sub_apply, twoBusPGNom, twoBusPL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hpL1_bounds.2]) (by norm_num)
      linarith
    have hXq :
        (twoBusLineTree.reactanceMatrix twoBusX *ᵥ (twoBusQGNom - twoBusQL qL1)) n ≤ 1 / 500 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 :
          twoBusLineTree.reactanceMatrix twoBusX n 0 * (twoBusQGNom - twoBusQL qL1) 0 = 0 := by
        simp [Pi.sub_apply, twoBusQGNom, twoBusQL]
      have h1 : twoBusLineTree.reactanceMatrix twoBusX n 1 * (twoBusQGNom - twoBusQL qL1) 1 ≤
          (2 / 1000) * (4 / 50) :=
        mul_le_mul (twoBus_X_ub n 1)
          (by simp only [Pi.sub_apply, twoBusQGNom, twoBusQL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hqL1_bounds.1])
          (by simp only [Pi.sub_apply, twoBusQGNom, twoBusQL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hqL1_bounds.2]) (by norm_num)
      linarith
    linarith
  have hvub_ub : (vubMat twoBusLineTree twoBusR twoBusX twoBusPGNom twoBusQGNom twoBusC *ᵥ u) n ≤
      1 / 100 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu_le : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
      rcases hu01 with rfl | rfl <;> intro i <;> constructor <;> norm_num
    have hpt : ∀ i : Fin 2,
        vubMat twoBusLineTree twoBusR twoBusX twoBusPGNom twoBusQGNom twoBusC n i * u i ≤
          1 / 200 := fun i ↦ by
      have hnn := vubMat_nonneg twoBusLineTree (r := twoBusR) (x := twoBusX) hnom n i
      have hle1 : vubMat twoBusLineTree twoBusR twoBusX twoBusPGNom twoBusQGNom twoBusC n i * u i ≤
          vubMat twoBusLineTree twoBusR twoBusX twoBusPGNom twoBusQGNom twoBusC n i := by
        nlinarith [(hu_le i).2]
      refine hle1.trans ?_
      rw [vubMat_apply, impedanceMagMat_apply]
      have hz := sqrt_sq_add_sq_le_add (twoBusLineTree.resistanceMatrix_nonneg hr0 n i)
        (twoBusLineTree.reactanceMatrix_nonneg hx0 n i)
      have hRp : 0 ≤ twoBusLineTree.resistanceMatrix twoBusR n i * twoBusPGNom i :=
        mul_nonneg (twoBusLineTree.resistanceMatrix_nonneg hr0 n i)
          (by rcases fin2_cases i with rfl | rfl <;> norm_num [twoBusPGNom])
      have hXq : 0 ≤ twoBusLineTree.reactanceMatrix twoBusX n i * twoBusQGNom i :=
        mul_nonneg (twoBusLineTree.reactanceMatrix_nonneg hx0 n i)
          (by rcases fin2_cases i with rfl | rfl <;> norm_num [twoBusQGNom])
      have hCi : twoBusC i = 1 / 10 := by rcases fin2_cases i with rfl | rfl <;> norm_num
      rw [hCi]
      nlinarith [twoBus_R_ub n i, twoBus_X_ub n i]
    linarith [hpt 0, hpt 1]
  have hνMax : twoBusNuMax n = 3 / 2 := by rcases fin2_cases n with rfl | rfl <;> norm_num
  linarith

private lemma twoBus_neg_singleton_vlb (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000)
    (u : Fin 2 → ℝ) (hu01 : u = 0 ∨ u = 1) :
    twoBusNuMin ≤
      (vNomVec twoBusLineTree 1 twoBusR twoBusX
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
        twoBusLineTree.lossVoltageMatrix twoBusR twoBusX *ᵥ fun m ↦
          twoBusIHatU m * iub1Vec twoBusLineTree twoBusVHatL
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom m) -
      vlbMat twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u := by
  intro n
  have hnom := twoBus_nom_feasible
  obtain ⟨hsStar1_ub, hsNom1_nn, hsNom1_ub, hsNom0, hsStar0⟩ :=
    twoBus_s_bounds pL1 qL1 hpL1_bounds hqL1_bounds
  have hr0 : ∀ k, 0 ≤ twoBusR k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hx0 : ∀ k, 0 ≤ twoBusX k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hv_nn : ∀ m, 0 ≤ twoBusVHatL m := fun m ↦ by rcases fin2_cases m with rfl | rfl <;> norm_num
  have hi_nn : ∀ m, 0 ≤ twoBusIHatU m := fun m ↦ by rcases fin2_cases m with rfl | rfl <;> norm_num
  rw [Pi.sub_apply, Pi.add_apply]
  have hvnom_lb : 9 / 10 ≤ vNomVec twoBusLineTree 1 twoBusR twoBusX
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom n := by
    rw [vNomVec_apply]
    have hR0 : (twoBusLineTree.resistanceMatrix twoBusR *ᵥ (twoBusPGNom - twoBusPL pL1)) n ≥ 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 :
          twoBusLineTree.resistanceMatrix twoBusR n 0 * (twoBusPGNom - twoBusPL pL1) 0 = 0 := by
        simp [Pi.sub_apply, twoBusPGNom, twoBusPL]
      have h1 : 0 ≤ twoBusLineTree.resistanceMatrix twoBusR n 1 *
          (twoBusPGNom - twoBusPL pL1) 1 :=
        mul_nonneg (twoBusLineTree.resistanceMatrix_nonneg hr0 n 1)
          (by simp only [Pi.sub_apply, twoBusPGNom, twoBusPL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hpL1_bounds.2])
      linarith
    have hX0 : (twoBusLineTree.reactanceMatrix twoBusX *ᵥ (twoBusQGNom - twoBusQL qL1)) n ≥ 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 :
          twoBusLineTree.reactanceMatrix twoBusX n 0 * (twoBusQGNom - twoBusQL qL1) 0 = 0 := by
        simp [Pi.sub_apply, twoBusQGNom, twoBusQL]
      have h1 : 0 ≤ twoBusLineTree.reactanceMatrix twoBusX n 1 *
          (twoBusQGNom - twoBusQL qL1) 1 :=
        mul_nonneg (twoBusLineTree.reactanceMatrix_nonneg hx0 n 1)
          (by simp only [Pi.sub_apply, twoBusQGNom, twoBusQL, Matrix.cons_val_one,
                Matrix.cons_val_zero]; linarith [hqL1_bounds.2])
      linarith
    linarith
  have hloss_lb : -1 / 100 ≤ (twoBusLineTree.lossVoltageMatrix twoBusR twoBusX *ᵥ
      fun m ↦ twoBusIHatU m * iub1Vec twoBusLineTree twoBusVHatL
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom m) n := by
    have hl1_ub : ∀ m : Fin 2, iub1Vec twoBusLineTree twoBusVHatL
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom m ≤ 1 := fun m ↦ by
      rw [iub1Vec_def, twoBusLineTree.descendantMatrix_mulVec_apply]
      have hpt : ∀ k : Fin 2,
          (twoBusVHatL k)⁻¹ * sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom k ≤
            1 / 2 := fun k ↦ by
        have hvk : (twoBusVHatL k)⁻¹ = 2 := by rcases fin2_cases k with rfl | rfl <;> norm_num
        rw [hvk]
        rcases fin2_cases k with rfl | rfl
        · rw [hsNom0]; norm_num
        · linarith [hsNom1_ub]
      refine (Finset.sum_le_sum fun k _ ↦ hpt k).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (twoBusLineTree.descendantSet m).card ≤ 2 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      have : ((twoBusLineTree.descendantSet m).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      linarith
    have hM_lb : ∀ m : Fin 2,
        -1 / 200 ≤ twoBusLineTree.lossVoltageMatrix twoBusR twoBusX n m * 1 := fun m ↦ by
      linarith [twoBus_M_ge n m]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : ∀ m : Fin 2, -1 / 200 ≤ twoBusLineTree.lossVoltageMatrix twoBusR twoBusX n m *
        (twoBusIHatU m * iub1Vec twoBusLineTree twoBusVHatL
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom m) := fun m ↦ by
      have hm1 : twoBusIHatU m * iub1Vec twoBusLineTree twoBusVHatL
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom m ≤ 1 := by
        have : twoBusIHatU m = 1 := by rcases fin2_cases m with rfl | rfl <;> norm_num
        rw [this, one_mul]; exact hl1_ub m
      have hge := mul_le_mul_of_nonpos_left hm1
        (twoBusLineTree.lossVoltageMatrix_nonpos hr0 hx0 n m)
      have hm_lb := hM_lb m
      linarith
    linarith [h1 0, h1 1]
  have hvlb_ub : (vlbMat twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u) n ≤ 1 / 100 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu_le : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
      rcases hu01 with rfl | rfl <;> intro i <;> constructor <;> norm_num
    have hpt : ∀ i : Fin 2,
        vlbMat twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC n i * u i ≤
          1 / 200 := fun i ↦ by
      have hnn := vlbMat_nonneg twoBusLineTree (twoBusPL pL1) (twoBusQL qL1)
        hnom hr0 hx0 hv_nn hi_nn n i
      have hle1 : vlbMat twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC n i * u i ≤
          vlbMat twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC n i := by
        nlinarith [(hu_le i).2]
      refine hle1.trans ?_
      rw [vlbMat_apply]
      have htilde_ub : vlbTildeMat twoBusLineTree twoBusR twoBusX
          twoBusPGNom twoBusQGNom twoBusC n i ≤ 1 / 1000 := by
        rw [vlbTildeMat_apply]
        have hCi : twoBusC i = 1 / 10 := by rcases fin2_cases i with rfl | rfl <;> norm_num
        have hpGi : twoBusPGNom i ≤ 3 / 50 := by rcases fin2_cases i with rfl | rfl <;> norm_num
        have hqGi : twoBusQGNom i ≤ 4 / 50 := by rcases fin2_cases i with rfl | rfl <;> norm_num
        nlinarith [twoBus_R_ub n i, twoBus_X_ub n i,
          twoBusLineTree.resistanceMatrix_nonneg hr0 n i,
          twoBusLineTree.reactanceMatrix_nonneg hx0 n i]
      have hM_diag : -(twoBusLineTree.lossVoltageMatrix twoBusR twoBusX *
          Matrix.diagonal twoBusIHatU * iub1Mat twoBusLineTree twoBusVHatL
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC) n i ≤ 1 / 1000 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        have hm_le : ∀ m : Fin 2,
            -(twoBusLineTree.lossVoltageMatrix twoBusR twoBusX * Matrix.diagonal twoBusIHatU) n m *
              iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                twoBusPGNom twoBusQGNom twoBusC m i ≤ 1 / 2000 := fun m ↦ by
          rw [Matrix.mul_diagonal]
          have hiub_ub : iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC m i ≤ 1 / 2 := by
            rw [iub1Mat_apply]
            have hd1 : twoBusLineTree.descendantMatrix m i ≤ 1 := by
              rw [twoBusLineTree.descendantMatrix_apply]; split_ifs <;> norm_num
            have hdiff_nn : 0 ≤ (twoBusVHatL i)⁻¹ *
                (sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC i -
                  sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom i) :=
              mul_nonneg (inv_nonneg.mpr (hv_nn i))
                (sub_nonneg.mpr (sNomVec_le_sStarVec hnom i))
            have hdiff_ub : (twoBusVHatL i)⁻¹ *
                (sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC i -
                  sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom i) ≤ 1 / 2 := by
              have hvi : (twoBusVHatL i)⁻¹ = 2 := by rcases fin2_cases i with rfl | rfl <;> norm_num
              rw [hvi]
              rcases fin2_cases i with rfl | rfl
              · rw [hsStar0, hsNom0]; norm_num
              · linarith [hsStar1_ub, hsNom1_nn]
            calc twoBusLineTree.descendantMatrix m i *
                  ((twoBusVHatL i)⁻¹ * (sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC i -
                    sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom i))
                ≤ 1 * ((twoBusVHatL i)⁻¹ * (sStarVec (twoBusPL pL1) (twoBusQL qL1) twoBusC i -
                    sNomVec (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom i)) :=
                  mul_le_mul_of_nonneg_right hd1 hdiff_nn
              _ ≤ 1 / 2 := by linarith
          have hM_neg : -(twoBusLineTree.lossVoltageMatrix twoBusR twoBusX n m *
              twoBusIHatU m) ≤ 1 / 1000 := by
            have hi1 : twoBusIHatU m = 1 := by rcases fin2_cases m with rfl | rfl <;> norm_num
            rw [hi1, mul_one]
            linarith [twoBus_M_ge n m]
          have hM_nn : 0 ≤ -(twoBusLineTree.lossVoltageMatrix twoBusR twoBusX n m *
              twoBusIHatU m) :=
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
              (twoBusLineTree.lossVoltageMatrix_nonpos hr0 hx0 n m) (hi_nn m))
          have hiub_nn : 0 ≤ iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC m i :=
            iub1Mat_nonneg twoBusLineTree hv_nn hnom m i
          nlinarith
        have h0 := hm_le 0; have h1 := hm_le 1
        ring_nf at h0 h1 ⊢; linarith
      linarith
    linarith [hpt 0, hpt 1]
  have hνMin : twoBusNuMin n = 1 / 2 := by rcases fin2_cases n with rfl | rfl <;> norm_num
  linarith

private lemma twoBus_neg_singleton_not_sing (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000) :
    ¬ IsSingletonFeasible
      (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
      (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
        twoBusNuMin twoBusNuMax twoBusLMax) := by
  intro hsing
  obtain ⟨hds0, _⟩ := twoBus_ds
  have hnom := twoBus_nom_feasible
  obtain ⟨hcos0, hsin0, hcos2, hsin2⟩ := poly_four_cos_sin
  have hr0 : ∀ k, 0 ≤ twoBusR k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hx0 : ∀ k, 0 ≤ twoBusX k := fun k ↦ by rcases fin2_cases k with rfl | rfl <;> norm_num
  have hv_nn : ∀ m, 0 ≤ twoBusVHatL m := fun m ↦ by rcases fin2_cases m with rfl | rfl <;> norm_num
  have hi_nn : ∀ m, 0 ≤ twoBusIHatU m := fun m ↦ by rcases fin2_cases m with rfl | rfl <;> norm_num
  have hrow := (isSingletonFeasible_iff.mp hsing) 0 (hbRowEquiv 2 4 4 (Sum.inl (0, 2, 0)))
  have hcol : (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ
        indicatorVec ({0} : Finset (Fin 2))) (hbRowEquiv 2 4 4 (Sum.inl (0, 2, 0))) ≤
      hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
        twoBusNuMin twoBusNuMax twoBusLMax
        (hbRowEquiv 2 4 4 (Sum.inl (0, 2, 0))) := by
    rwa [mulVec_indicatorVec_singleton]
  have hvec : (iub2Vec 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
      iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ
        indicatorVec ({0} : Finset (Fin 2))) (0, 2, 0) ≤ Real.sqrt (twoBusLMax 0) := by
    simp only [hbVec_iub2] at hcol
    have hmv : (iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ
        indicatorVec ({0} : Finset (Fin 2))) (0, 2, 0) =
        (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ
        indicatorVec ({0} : Finset (Fin 2))) (hbRowEquiv 2 4 4 (Sum.inl (0, 2, 0))) := by
      simp only [Matrix.mulVec, dotProduct, hbMat_iub2]
    rw [Pi.add_apply, hmv]
    linarith only [hcol]
  have hiub1_0 : ∀ m : Fin 2,
      0 ≤ (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom +
        iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom twoBusC *ᵥ indicatorVec ({0} : Finset (Fin 2))) m :=
    fun m ↦ add_nonneg
      (iub1Vec_nonneg twoBusLineTree hv_nn (twoBusPL pL1) (twoBusQL qL1)
        twoBusPGNom twoBusQGNom m)
      (by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (iub1Mat_nonneg twoBusLineTree hv_nn hnom m i) (indicatorVec_nonneg {0} i))
  have hloss_r_nn : 0 ≤ (((twoBusLineTree.descendantMatrix - 1) *
        Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m)) *ᵥ
      (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom +
        iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom twoBusC *ᵥ indicatorVec ({0} : Finset (Fin 2)))) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (twoBusLineTree.descendantMatrix_sub_one_mul_diagonal_nonneg
        (fun j ↦ mul_nonneg (hr0 j) (hi_nn j)) 0 m)
      (hiub1_0 m)
  have hloss_x_nn : 0 ≤ (((twoBusLineTree.descendantMatrix - 1) *
        Matrix.diagonal (fun m ↦ twoBusX m * twoBusIHatU m)) *ᵥ
      (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom +
        iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom twoBusC *ᵥ indicatorVec ({0} : Finset (Fin 2)))) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (twoBusLineTree.descendantMatrix_sub_one_mul_diagonal_nonneg
        (fun j ↦ mul_nonneg (hx0 j) (hi_nn j)) 0 m)
      (hiub1_0 m)
  have haff : (iub2Vec 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
      iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ
        indicatorVec ({0} : Finset (Fin 2))) (0, 2, 0) =
      ((twoBusVHatL 0)⁻¹ * (polyCosVec 4 2 *
          ((twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) 0 +
            ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ
              indicatorVec ({0} : Finset (Fin 2))) 0) +
        polySinVec 4 2 *
          ((twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) 0 +
            ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ
              indicatorVec ({0} : Finset (Fin 2))) 0)) +
        (twoBusVHatL 0)⁻¹ * ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusC) *ᵥ
          indicatorVec ({0} : Finset (Fin 2))) 0) +
      (twoBusVHatL 0)⁻¹ * (polyCosVec 4 0 *
          (((twoBusLineTree.descendantMatrix - 1) *
              Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m)) *ᵥ
            (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                twoBusPGNom twoBusQGNom +
              iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                twoBusPGNom twoBusQGNom twoBusC *ᵥ
                indicatorVec ({0} : Finset (Fin 2)))) 0 +
        polySinVec 4 0 *
          (((twoBusLineTree.descendantMatrix - 1) *
              Matrix.diagonal (fun m ↦ twoBusX m * twoBusIHatU m)) *ᵥ
            (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                twoBusPGNom twoBusQGNom +
              iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                twoBusPGNom twoBusQGNom twoBusC *ᵥ
                indicatorVec ({0} : Finset (Fin 2)))) 0) := by
    have ha : ∀ k'' k' n u,
        (iub2Vec 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom +
          iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u)
          (k'', (k', n)) =
        ((twoBusVHatL n)⁻¹ * (polyCosVec 4 k' *
            ((twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) n +
              ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ u) n) +
          polySinVec 4 k' *
            ((twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) n +
              ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ u) n)) +
          (twoBusVHatL n)⁻¹ *
            ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusC) *ᵥ u) n) +
        (twoBusVHatL n)⁻¹ * (polyCosVec 4 k'' *
            (((twoBusLineTree.descendantMatrix - 1) *
                Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m)) *ᵥ
              (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                  twoBusPGNom twoBusQGNom +
                iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                  twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n +
          polySinVec 4 k'' *
            (((twoBusLineTree.descendantMatrix - 1) *
                Matrix.diagonal (fun m ↦ twoBusX m * twoBusIHatU m)) *ᵥ
              (iub1Vec twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                  twoBusPGNom twoBusQGNom +
                iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
                  twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n) := by
      intro k'' k' n u
      rw [Pi.add_apply, iub2Vec_apply]
      have hmv : (iub2Mat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
            (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u)
          (k'', (k', n)) =
          (polyCosVec 4 k' * ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
              twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ u) n +
            polySinVec 4 k' * ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
              twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ u) n +
            ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
              twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusC) *ᵥ u) n) +
          polyCosVec 4 k'' * ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
            (twoBusLineTree.descendantMatrix - 1) *
            Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m) *
            iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC) *ᵥ u) n +
          polySinVec 4 k'' * ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
            (twoBusLineTree.descendantMatrix - 1) *
            Matrix.diagonal (fun m ↦ twoBusX m * twoBusIHatU m) *
            iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC) *ᵥ u) n := by
        simp only [Matrix.mulVec, dotProduct, iub2Mat_apply, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiag_a : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ),
          ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) * A * B) *ᵥ u) n =
          (twoBusVHatL n)⁻¹ * ((A * B) *ᵥ u) n := fun A B ↦ by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      have hdiag_b : ∀ (w : Fin 2 → ℝ),
          ((Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) * (twoBusLineTree.descendantMatrix - 1) *
            Matrix.diagonal w * iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC) *ᵥ u) n =
          (twoBusVHatL n)⁻¹ * (((twoBusLineTree.descendantMatrix - 1) * Matrix.diagonal w) *ᵥ
            (iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
              twoBusPGNom twoBusQGNom twoBusC *ᵥ u)) n := fun w ↦ by
        rw [← Matrix.mulVec_mulVec,
          Matrix.mul_assoc (Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹)),
          ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      simp_rw [hmv, hdiag_a, hdiag_b, Matrix.mulVec_add, Pi.add_apply]
      ring
    exact ha 0 2 0 (indicatorVec {0})
  rw [haff, hcos2, hsin2, hcos0, hsin0] at hvec
  have hDp0 : (twoBusLineTree.descendantMatrix *ᵥ (twoBusPL pL1 - twoBusPGNom)) 0 +
      ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusPGNom) *ᵥ
        indicatorVec {0}) 0 = twoBusPL pL1 1 - 3 / 50 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, twoBus_desc00, twoBus_desc01, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, indicatorVec_apply,
      Finset.mem_singleton]
    norm_num [twoBusPL, twoBusPGNom]
  have hDq0 : (twoBusLineTree.descendantMatrix *ᵥ (twoBusQL qL1 - twoBusQGNom)) 0 +
      ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusQGNom) *ᵥ
        indicatorVec {0}) 0 = twoBusQL qL1 1 - 4 / 50 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, twoBus_desc00, twoBus_desc01, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, indicatorVec_apply,
      Finset.mem_singleton]
    norm_num [twoBusQL, twoBusQGNom]
  have hDC0 : ((twoBusLineTree.descendantMatrix * Matrix.diagonal twoBusC) *ᵥ
      indicatorVec {0}) 0 = 1 / 10 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      twoBus_desc00, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      indicatorVec_apply, Finset.mem_singleton]
    norm_num [twoBusC]
  have hs920 : Real.sqrt (twoBusLMax 0) = 9 / 20 := by
    rw [show twoBusLMax 0 = (9 / 20 : ℝ) ^ 2 by norm_num [twoBusLMax], Real.sqrt_sq (by norm_num)]
  rw [hDp0, hDq0, hDC0, hs920, show (twoBusVHatL 0)⁻¹ = 2 from by norm_num [twoBusVHatL]] at hvec
  simp only [twoBusPL, twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero] at hvec
  linarith only [hvec, hpL1_bounds.2, hqL1_bounds.2, hloss_r_nn, hloss_x_nn]

private lemma twoBus_neg_singleton_core (pL1 qL1 : ℝ)
    (hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000)
    (hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000)
    (PNom QNom νNom lNom : Fin 2 → ℝ)
    (hradNom : IsRadialDistFlow twoBusLineTree 1 twoBusR twoBusX
      (twoBusPGNom - twoBusPL pL1) (twoBusQGNom - twoBusQL qL1) PNom QNom νNom lNom)
    (hν_lb : ∀ m, 1 / 2 ≤ νNom m) (hν_ub : ∀ m, νNom m ≤ 3 / 2)
    (hl_nn : ∀ m, 0 ≤ lNom m) (hl_ub : ∀ m, lNom m ≤ 1 / 100) :
    (∀ m, 0 < twoBusR m ∧ 0 < twoBusX m ∧ 0 ≤ twoBusPL pL1 m ∧
        0 ≤ twoBusQL qL1 m ∧ 0 < twoBusC m) ∧
      IsInverterFeasible twoBusC twoBusPGNom twoBusQGNom ∧
      ((∀ m, 0 < νNom m ∧ twoBusNuFloor m ≤ νNom m) ∧
        IsGridCodeSafe twoBusNuMin twoBusNuMax twoBusLMax νNom lNom) ∧
      IsPostFixedVI twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusVHatL twoBusIHatU ∧
      (∀ m, twoBusVHatL m ≤ Real.sqrt (nuLowerOn twoBusLineTree 1 twoBusR twoBusX
          (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor m) ∧
        Real.sqrt (ellUpperOn twoBusLineTree 1 twoBusR twoBusX
          (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor m) ≤ twoBusIHatU m) ∧
      (∃ k i, hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC k i < 0) ∧
      IsVectorBinPackingFeasible
        (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
        (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
          twoBusNuMin twoBusNuMax twoBusLMax)
        (fun _ : Fin 1 ↦ Finset.univ) ∧
      (∀ Δτ > 0, IsContinuousRolloutFeasible
        (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
        (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
          twoBusNuMin twoBusNuMax twoBusLMax) Δτ 0) ∧
      ¬ IsSingletonFeasible
        (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
        (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
          (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
          twoBusNuMin twoBusNuMax twoBusLMax) := by
  obtain ⟨hds0, hds1⟩ := twoBus_ds
  have hnom := twoBus_nom_feasible
  obtain ⟨hsStar1_ub, hsNom1_nn, _, _, _⟩ := twoBus_s_bounds pL1 qL1 hpL1_bounds hqL1_bounds
  have hparams : ∀ m : Fin 2, 0 < twoBusR m ∧ 0 < twoBusX m ∧ 0 ≤ twoBusPL pL1 m ∧
      0 ≤ twoBusQL qL1 m ∧ 0 < twoBusC m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl
    · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num,
        by simp only [twoBusPL, Matrix.cons_val_one, Matrix.cons_val_zero]
           linarith [hpL1_bounds.1],
        by simp only [twoBusQL, Matrix.cons_val_one, Matrix.cons_val_zero]
           linarith [hqL1_bounds.1],
        by norm_num⟩
  have hνNom_floor : ∀ m : Fin 2, 0 < νNom m ∧ twoBusNuFloor m ≤ νNom m := fun m ↦ by
    have hm := hν_lb m
    rcases fin2_cases m with rfl | rfl <;>
      exact ⟨by linarith, by norm_num [twoBusNuFloor]; linarith⟩
  have hsafeNom : IsGridCodeSafe twoBusNuMin twoBusNuMax twoBusLMax νNom lNom := by
    rw [isGridCodeSafe_iff, isVoltageBounded_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rcases fin2_cases n with rfl | rfl <;> exact ⟨by simpa using hν_lb _, by simpa using hν_ub _⟩
    · rcases fin2_cases n with rfl | rfl
      · exact ⟨hl_nn 0, by norm_num [twoBusLMax]; linarith [hl_ub 0]⟩
      · exact ⟨hl_nn 1, by norm_num [twoBusLMax]; linarith [hl_ub 1]⟩
  have hr0 : ∀ k, 0 ≤ twoBusR k := fun k ↦ (hparams k).1.le
  have hx0 : ∀ k, 0 ≤ twoBusX k := fun k ↦ (hparams k).2.1.le
  have hC0 : ∀ k, 0 ≤ twoBusC k := fun k ↦ (hparams k).2.2.2.2.le
  have hpost : IsPostFixedVI twoBusLineTree 1 twoBusR twoBusX
      (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusVHatL twoBusIHatU := by
    rw [isPostFixedVI_iff]; intro n
    have hv_pos : 0 < twoBusVHatL n := by rcases fin2_cases n with rfl | rfl <;> norm_num
    have hi_nn : 0 ≤ twoBusIHatU n := by rcases fin2_cases n with rfl | rfl <;> norm_num
    have hv_le : twoBusVHatL n ≤ fpStepV twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusIHatU n := by
      rw [fpStepV_apply, ← Real.sqrt_sq hv_pos.le]
      refine Real.sqrt_le_sqrt ?_
      rw [fpRadicand_apply]
      rcases fin2_cases n with rfl | rfl <;>
        · simp only [RadialTreeTopology.resistanceMatrix_apply,
            RadialTreeTopology.reactanceMatrix_apply, RadialTreeTopology.lossVoltageMatrix_def,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, twoBus_desc00, twoBus_desc01, twoBus_desc10,
            twoBus_desc11, show ((0 : Fin 2) = 1) = False by decide,
            show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
          norm_num [twoBusR, twoBusX, twoBusC, twoBusVHatL, twoBusIHatU, twoBusPL, twoBusQL]
          linarith [hpL1_bounds.1, hpL1_bounds.2, hqL1_bounds.1, hqL1_bounds.2]
    have hi_le : fpStepI twoBusLineTree twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusVHatL twoBusIHatU n ≤ twoBusIHatU n := by
      rw [fpStepI_apply]
      have hbarS : fpBarS twoBusLineTree (twoBusPL pL1) (twoBusQL qL1) twoBusC n ≤
          |(twoBusLineTree.descendantMatrix *ᵥ twoBusPL pL1) n| +
            |(twoBusLineTree.descendantMatrix *ᵥ twoBusQL qL1) n| +
            (twoBusLineTree.descendantMatrix *ᵥ twoBusC) n := by
        rw [fpBarS_apply]
        exact halfDiskMaxVal_le_abs_add_abs_add _ _ _ (by
          rw [twoBusLineTree.descendantMatrix_mulVec_apply]
          exact Finset.sum_nonneg fun m _ ↦ hC0 m)
      have hloss : fpLossTerm twoBusLineTree twoBusR twoBusX (fun m ↦ (twoBusIHatU m) ^ 2) n ≤
          (((twoBusLineTree.descendantMatrix - 1) * Matrix.diagonal twoBusR) *ᵥ
            (fun m ↦ (twoBusIHatU m) ^ 2)) n +
          (((twoBusLineTree.descendantMatrix - 1) * Matrix.diagonal twoBusX) *ᵥ
            (fun m ↦ (twoBusIHatU m) ^ 2)) n :=
        fpLossTerm_le_add twoBusLineTree hr0 hx0 (fun _ ↦ sq_nonneg _) n
      have hmul_le := mul_le_mul_of_nonneg_left (add_le_add hbarS hloss) (inv_nonneg.mpr hv_pos.le)
      refine hmul_le.trans ?_
      rcases fin2_cases n with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply, twoBus_desc00, twoBus_desc01,
          show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
        norm_num [twoBusR, twoBusX, twoBusC, twoBusVHatL, twoBusIHatU, twoBusPL, twoBusQL]
        rw [abs_of_nonneg (by linarith [hpL1_bounds.1]),
          abs_of_nonneg (by linarith [hqL1_bounds.1])]
        linarith [hpL1_bounds.2, hqL1_bounds.2]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.diagonal_apply, twoBus_desc10, twoBus_desc11,
          show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
        norm_num [twoBusR, twoBusX, twoBusC, twoBusVHatL, twoBusIHatU, twoBusPL, twoBusQL]
        rw [abs_of_nonneg (by linarith [hpL1_bounds.1]),
          abs_of_nonneg (by linarith [hqL1_bounds.1])]
        linarith [hpL1_bounds.2, hqL1_bounds.2]
    exact ⟨hv_pos, hi_nn, hv_le, hi_le⟩
  have hne_univ : ∀ n : Fin 2,
      (slotCurrentSetOn twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) 0 0 twoBusC twoBusNuFloor Finset.univ n).Nonempty := fun n ↦
    ⟨lNom n, mem_slotCurrentSetOn_iff.mpr
      ⟨twoBusPGNom - twoBusPL pL1, twoBusQGNom - twoBusQL qL1, PNom, QNom, νNom, lNom,
        mem_failureInjectionSet_univ_iff.mpr ⟨twoBusPGNom, twoBusQGNom, rfl, rfl, hnom⟩,
        hνNom_floor, hradNom, rfl⟩⟩
  have hfloor_pos : ∀ m : Fin 2, 0 < twoBusNuFloor m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;> norm_num
  have hiHat_cert : ∀ m : Fin 2,
      Real.sqrt (ellUpperOn twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor m) ≤ twoBusIHatU m := fun m ↦ by
    refine (ellUpperOn_le_of_pos_floor twoBusLineTree zero_lt_one twoBusR twoBusX
      (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor hfloor_pos m (hne_univ m)).trans ?_
    have hk_ub : ∀ k : Fin 2,
        halfDiskMaxVal (twoBusPL pL1 k) (twoBusQL qL1 k) (twoBusC k) /
            Real.sqrt (twoBusNuFloor k) ≤
          (|twoBusPL pL1 k| + |twoBusQL qL1 k| + twoBusC k) / (1 / 2) := fun k ↦ by
      have hsq12 : (1 / 2 : ℝ) ≤ Real.sqrt (twoBusNuFloor k) := by
        rw [Real.le_sqrt (by norm_num) (hfloor_pos k).le]
        rcases fin2_cases k with rfl | rfl <;> norm_num
      have hnum_nn : 0 ≤ |twoBusPL pL1 k| + |twoBusQL qL1 k| + twoBusC k := by positivity [hC0 k]
      exact (div_le_div_of_nonneg_right (halfDiskMaxVal_le_abs_add_abs_add _ _ _ (hC0 k))
        (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left hnum_nn (by norm_num) hsq12)
    refine (Finset.sum_le_sum fun k _ ↦ hk_ub k).trans ?_
    rcases fin2_cases m with rfl | rfl
    · rw [hds0, Finset.sum_pair (by decide), abs_of_nonneg (hparams 0).2.2.1,
        abs_of_nonneg (hparams 0).2.2.2.1, abs_of_nonneg (hparams 1).2.2.1,
        abs_of_nonneg (hparams 1).2.2.2.1]
      norm_num [twoBusPL, twoBusQL, twoBusC, twoBusIHatU]; linarith [hpL1_bounds.2, hqL1_bounds.2]
    · rw [hds1, Finset.sum_singleton, abs_of_nonneg (hparams 1).2.2.1,
        abs_of_nonneg (hparams 1).2.2.2.1]
      norm_num [twoBusPL, twoBusQL, twoBusC, twoBusIHatU]; linarith [hpL1_bounds.2, hqL1_bounds.2]
  have hvHat_cert : ∀ m : Fin 2,
      twoBusVHatL m ≤ Real.sqrt (nuLowerOn twoBusLineTree 1 twoBusR twoBusX
        (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor m) := fun m ↦ by
    refine (isPostFixedVI_iff.mp hpost m).2.2.1.trans ?_
    exact fpStepV_le_sqrt_nuLowerOn twoBusLineTree zero_lt_one (fun k ↦ (hparams k).1)
      (fun k ↦ (hparams k).2.1) (twoBusPL pL1) (twoBusQL qL1) twoBusC twoBusNuFloor
      twoBusIHatU m
      ⟨νNom m, mem_slotVoltageSetOn_iff.mpr
        ⟨twoBusPGNom - twoBusPL pL1, twoBusQGNom - twoBusQL qL1, PNom, QNom, νNom, lNom,
          mem_failureInjectionSet_univ_iff.mpr ⟨twoBusPGNom, twoBusQGNom, rfl, rfl, hnom⟩,
          hνNom_floor, hradNom, rfl⟩⟩ hiHat_cert
  obtain ⟨hcos0, hsin0, hcos2, hsin2⟩ := poly_four_cos_sin
  have hw1_11_ub : iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
      twoBusPGNom twoBusQGNom twoBusC 1 1 ≤ 1 := by
    rw [iub1Mat_apply, twoBusLineTree.descendantMatrix_diag 1, one_mul,
      show (twoBusVHatL 1)⁻¹ = 2 from by norm_num]
    linarith [hsStar1_ub, hsNom1_nn]
  have hneg_entry : hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC
      ((hbRowEquiv 2 4 4) (Sum.inl (0, 2, 0))) 1 < 0 := by
    rw [hbMat_iub2, iub2Mat_apply, hcos0, hsin0, hcos2, hsin2]
    have h1 : (Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) * twoBusLineTree.descendantMatrix *
        Matrix.diagonal twoBusPGNom) 0 1 = 3 / 25 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        twoBus_desc00, twoBus_desc01, show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
      norm_num [twoBusVHatL, twoBusPGNom]
    have h2 : (Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) * twoBusLineTree.descendantMatrix *
        Matrix.diagonal twoBusQGNom) 0 1 = 4 / 25 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        twoBus_desc00, twoBus_desc01, show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
      norm_num [twoBusVHatL, twoBusQGNom]
    have h3 : (Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) * twoBusLineTree.descendantMatrix *
        Matrix.diagonal twoBusC) 0 1 = 1 / 5 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        twoBus_desc00, twoBus_desc01, show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
      norm_num [twoBusVHatL, twoBusC]
    have h4 : (Matrix.diagonal (fun m ↦ (twoBusVHatL m)⁻¹) *
        (twoBusLineTree.descendantMatrix - 1) *
        Matrix.diagonal (fun m ↦ twoBusR m * twoBusIHatU m) *
        iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom twoBusC) 0 1 =
        (1 / 500) * iub1Mat twoBusLineTree twoBusVHatL (twoBusPL pL1) (twoBusQL qL1)
          twoBusPGNom twoBusQGNom twoBusC 1 1 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
        Fin.sum_univ_two, twoBus_desc00, twoBus_desc01,
        show ((0 : Fin 2) = 1) = False by decide,
        show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul]
      norm_num [twoBusVHatL, twoBusR, twoBusIHatU]
    rw [h1, h2, h3, h4]; linarith only [hw1_11_ub]
  have h10_u : ∀ u : Fin 2 → ℝ, (u = 0 ∨ u = 1) →
      hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC *ᵥ u ≤
      hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
        twoBusNuMin twoBusNuMax twoBusLMax := fun u hu01 ↦
    (hbMat_mulVec_le_hbVec_iff 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC
      twoBusNuMin twoBusNuMax twoBusLMax u).mpr
      ⟨twoBus_neg_singleton_iub2 pL1 qL1 hpL1_bounds hqL1_bounds u hu01,
       twoBus_neg_singleton_vub pL1 qL1 hpL1_bounds hqL1_bounds u hu01,
       twoBus_neg_singleton_vlb pL1 qL1 hpL1_bounds hqL1_bounds u hu01⟩
  have h0 := h10_u 0 (Or.inl rfl)
  have h1 := h10_u 1 (Or.inr rfl)
  have hb_nn : 0 ≤ hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
      (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
      twoBusNuMin twoBusNuMax twoBusLMax := by
    rwa [Matrix.mulVec_zero] at h0
  have hbin : IsVectorBinPackingFeasible
      (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
      (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
        twoBusNuMin twoBusNuMax twoBusLMax)
      (fun _ : Fin 1 ↦ Finset.univ) :=
    ⟨⟨fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne, fun i ↦ ⟨0, Finset.mem_univ i⟩⟩,
      fun _ ↦ by rwa [indicatorVec_univ]⟩
  have hcont : ∀ Δτ > 0, IsContinuousRolloutFeasible
      (hbMat 4 4 twoBusLineTree twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom twoBusC)
      (hbVec 4 4 twoBusLineTree 1 twoBusR twoBusX twoBusVHatL twoBusIHatU
        (twoBusPL pL1) (twoBusQL qL1) twoBusPGNom twoBusQGNom
        twoBusNuMin twoBusNuMax twoBusLMax) Δτ 0 := fun Δτ hΔ ↦ by
    refine ⟨fun _ ↦ le_rfl, fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t ∧ t < Δτ
    · have hact : activeUpdates Δτ (0 : Fin 2 → ℝ) t = Finset.univ := by
        ext i; simp [mem_activeUpdates_iff, ht]
      rwa [hact, indicatorVec_univ]
    · have hact : activeUpdates Δτ (0 : Fin 2 → ℝ) t = ∅ := by
        ext i; simp only [mem_activeUpdates_iff, Pi.zero_apply, Finset.notMem_empty, iff_false]
        exact fun ⟨h1, h2⟩ ↦ ht ⟨h1, by simpa only [zero_add] using h2⟩
      rwa [hact, indicatorVec_empty, Matrix.mulVec_zero]
  exact ⟨hparams, hnom, ⟨hνNom_floor, hsafeNom⟩, hpost, fun m ↦ ⟨hvHat_cert m, hiHat_cert m⟩,
    ⟨hbRowEquiv 2 4 4 (Sum.inl (0, 2, 0)), 1, hneg_entry⟩, hbin, hcont,
    twoBus_neg_singleton_not_sing pL1 qL1 hpL1_bounds hqL1_bounds⟩

/-- **Errata Counterexample 3 (Section IV Feasibility Equivalence & Algorithm 2 Line 1)**:
on a concrete 3-bus radial feeder (`N = 2`, `0 → 1 → 2`) with strictly positive impedances, positive
inverter capacities `C = ![1/10, 1/10]`, feasible nominal operating point, valid `IsPostFixedVI` and
certified operating-regime `(vHatL, iHatU)` bounds, `(hbMat, hbVec)` (with `N' = N'' = 4`):
1. contains strictly negative matrix entries (`H k i < 0`),
2. is feasible in 1 time slot for `\eqref{opt:bin_packing}` (and continuous makespan `0`),
3. yet **violates `IsSingletonFeasible`** (`¬ IsSingletonFeasible hbMat hbVec`), refuting the
   Section IV claim that `(H, b)` is feasible iff singleton-feasible and causing Algorithm 2 line 1
   to falsely reject a feasible instance. -/
theorem hbMat_non_singleton_feasible_counterexample :
    ∃ (T : RadialTreeTopology 2) (v₀ : ℝ)
      (r x pL qL pGNom qGNom C νFloor vHatL iHatU νMin νMax lMax : Fin 2 → ℝ),
      0 < v₀ ∧
      (∀ m, 0 < r m ∧ 0 < x m ∧ 0 ≤ pL m ∧ 0 ≤ qL m ∧ 0 < C m) ∧
      IsInverterFeasible C pGNom qGNom ∧
      (∃ P Q ν l : Fin 2 → ℝ,
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧
        IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) P Q ν l ∧
        IsGridCodeSafe νMin νMax lMax ν l) ∧
      IsPostFixedVI T v₀ r x pL qL C vHatL iHatU ∧
      (∀ m, vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m) ∧
        Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iHatU m) ∧
      (∃ k i, hbMat 4 4 T r x vHatL iHatU pL qL pGNom qGNom C k i < 0) ∧
      IsVectorBinPackingFeasible (hbMat 4 4 T r x vHatL iHatU pL qL pGNom qGNom C)
        (hbVec 4 4 T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax)
        (fun _ : Fin 1 ↦ Finset.univ) ∧
      (∀ Δτ > 0, IsContinuousRolloutFeasible (hbMat 4 4 T r x vHatL iHatU pL qL pGNom qGNom C)
        (hbVec 4 4 T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) Δτ 0) ∧
      ¬ IsSingletonFeasible (hbMat 4 4 T r x vHatL iHatU pL qL pGNom qGNom C)
        (hbVec 4 4 T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) := by
  let P0 : ℝ := -29 / 500
  let Q0 : ℝ := -39 / 500
  let l0 : ℝ := P0 ^ 2 + Q0 ^ 2
  let P1 : ℝ := P0 - (1 / 1000) * l0
  let Q1 : ℝ := Q0 - (1 / 1000) * l0
  let ν0 : ℝ := 1 - 2 * (1 / 1000) * P0 - 2 * (1 / 1000) * Q0 +
    ((1 / 1000) ^ 2 + (1 / 1000) ^ 2) * l0
  let l1 : ℝ := (P1 ^ 2 + Q1 ^ 2) / ν0
  let ν1 : ℝ := ν0 - 2 * (1 / 1000) * P1 - 2 * (1 / 1000) * Q1 +
    ((1 / 1000) ^ 2 + (1 / 1000) ^ 2) * l1
  let PNom : Fin 2 → ℝ := ![P0, P1]
  let QNom : Fin 2 → ℝ := ![Q0, Q1]
  let νNom : Fin 2 → ℝ := ![ν0, ν1]
  let lNom : Fin 2 → ℝ := ![l0, l1]
  let pL1 : ℝ := 3 / 50 - (-P1 + (1 / 1000) * l1)
  let qL1 : ℝ := 4 / 50 - (-Q1 + (1 / 1000) * l1)
  have hν0_bounds : 1 ≤ ν0 ∧ ν0 ≤ 101 / 100 := by dsimp [ν0, l0, P0, Q0]; norm_num
  have hP1_val : P1 = -58009448 / 1000000000 := by dsimp [P1, P0, l0, Q0]; norm_num
  have hQ1_val : Q1 = -78009448 / 1000000000 := by dsimp [Q1, Q0, l0, P0]; norm_num
  have hl1_bounds : 0 < l1 ∧ l1 ≤ 1 / 100 := by
    have hnum_pos : 0 < P1 ^ 2 + Q1 ^ 2 := by rw [hP1_val, hQ1_val]; norm_num
    have hnum_ub : P1 ^ 2 + Q1 ^ 2 ≤ 1 / 100 := by rw [hP1_val, hQ1_val]; norm_num
    exact ⟨div_pos hnum_pos (by linarith), (div_le_self hnum_pos.le hν0_bounds.1).trans hnum_ub⟩
  have hpL1_bounds : 1 / 1000 ≤ pL1 ∧ pL1 ≤ 3 / 1000 := by
    dsimp [pL1]; rw [hP1_val]; constructor <;> linarith [hl1_bounds.1, hl1_bounds.2]
  have hqL1_bounds : 1 / 1000 ≤ qL1 ∧ qL1 ≤ 3 / 1000 := by
    dsimp [qL1]; rw [hQ1_val]; constructor <;> linarith [hl1_bounds.1, hl1_bounds.2]
  have hν1_bounds : 1 ≤ ν1 ∧ ν1 ≤ 102 / 100 := by
    dsimp [ν1]; constructor <;>
      nlinarith [hν0_bounds.1, hν0_bounds.2, hl1_bounds.1, hl1_bounds.2, hP1_val, hQ1_val]
  obtain ⟨hp0, hp1⟩ := twoBusLineTree_parent
  have hradNom : IsRadialDistFlow twoBusLineTree 1 twoBusR twoBusX
      (twoBusPGNom - twoBusPL pL1) (twoBusQGNom - twoBusQL qL1) PNom QNom νNom lNom := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n
      rcases fin2_cases n with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, Matrix.transpose_apply, Pi.add_apply,
          Pi.sub_apply, hp0, hp1, PNom, lNom]
        dsimp [P1]; norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, Matrix.transpose_apply, Pi.add_apply,
          Pi.sub_apply, hp0, hp1, PNom, lNom]
        dsimp [pL1]; ring
    · ext n
      rcases fin2_cases n with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, Matrix.transpose_apply, Pi.add_apply,
          Pi.sub_apply, hp0, hp1, QNom, lNom]
        dsimp [Q1]; norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, Matrix.transpose_apply, Pi.add_apply,
          Pi.sub_apply, hp0, hp1, QNom, lNom]
        dsimp [qL1]; ring
    · ext n
      rcases fin2_cases n with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, twoBusLineTree.referenceIncidenceCol_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, νNom, PNom, QNom, lNom]
        dsimp [ν0]; norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          twoBusLineTree.incidenceSubmatrix_apply, twoBusLineTree.referenceIncidenceCol_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp1, νNom, PNom, QNom, lNom]
        dsimp [ν1]; norm_num
    · intro m
      have hb0 : twoBusLineTree.busVoltage 1 νNom 0 = 1 := twoBusLineTree.busVoltage_zero 1 νNom
      have hb1 : twoBusLineTree.busVoltage 1 νNom 1 = ν0 := by
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, twoBusLineTree.busVoltage_succ]; rfl
      rcases fin2_cases m with rfl | rfl
      · simp only [hp0, hb0, PNom, QNom, lNom, Matrix.cons_val_zero, div_one]; rfl
      · simp only [hp1, hb1, PNom, QNom, lNom, Matrix.cons_val_one]; rfl
  have hν_lb : ∀ m : Fin 2, 1 / 2 ≤ νNom m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;>
      · simp only [νNom, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hν0_bounds.1, hν1_bounds.1]
  have hν_ub : ∀ m : Fin 2, νNom m ≤ 3 / 2 := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;>
      · simp only [νNom, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hν0_bounds.2, hν1_bounds.2]
  have hl_nn : ∀ m : Fin 2, 0 ≤ lNom m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl
    · simp only [lNom, Matrix.cons_val_zero, l0]; positivity
    · simp only [lNom, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hl1_bounds.1.le
  have hl_ub : ∀ m : Fin 2, lNom m ≤ 1 / 100 := fun m ↦ by
    rcases fin2_cases m with rfl | rfl
    · simp only [lNom, Matrix.cons_val_zero]; norm_num [l0, P0, Q0]
    · simp only [lNom, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hl1_bounds.2]
  obtain ⟨hparams, hnom, ⟨hνf, hsafe⟩, hpost, hcert, hneg, hbin, hcont, hnot_sing⟩ :=
    twoBus_neg_singleton_core pL1 qL1 hpL1_bounds hqL1_bounds PNom QNom νNom lNom
      hradNom hν_lb hν_ub hl_nn hl_ub
  exact ⟨twoBusLineTree, 1, twoBusR, twoBusX, twoBusPL pL1, twoBusQL qL1,
    twoBusPGNom, twoBusQGNom, twoBusC, twoBusNuFloor, twoBusVHatL, twoBusIHatU,
    twoBusNuMin, twoBusNuMax, twoBusLMax,
    zero_lt_one, hparams, hnom, ⟨PNom, QNom, νNom, lNom, hνf, hradNom, hsafe⟩,
    hpost, hcert, hneg, hbin, hcont, hnot_sing⟩

/-- **Errata Counterexample 4 (Algorithm 2 Zero-Capacity Unopened-Slot Defect)**:
on a concrete 2-bus (`N = 1`) zero-inverter-capacity radial distribution line (`C = ![0]`,
`pGNom = 0`, `qGNom = 0`), `hbMat` vanishes identically (`hbMat = 0`), `(hbMat, hbVec)` is
singleton-feasible, and the literal un-guarded Algorithm 2 loop `bfdRawRun` outputs
`numUsed = 0` and `y = 0` while assigning `x 0 0 = 1`. -/
theorem hbMat_zero_capacity_bfdRawRun_defect :
    let T : RadialTreeTopology 1 := ⟨![0], fun n ↦ by fin_cases n; decide⟩
    let v₀ : ℝ := 1
    let r : Fin 1 → ℝ := ![1 / 20]
    let x : Fin 1 → ℝ := ![1 / 20]
    let C : Fin 1 → ℝ := ![0]
    let vHatL : Fin 1 → ℝ := ![1 / 2]
    let iHatU : Fin 1 → ℝ := ![1]
    let νMin : Fin 1 → ℝ := ![1 / 2]
    let νMax : Fin 1 → ℝ := ![3 / 2]
    let lMax : Fin 1 → ℝ := ![1]
    let H := hbMat 4 4 T r x vHatL iHatU 0 0 0 0 C
    let b := hbVec 4 4 T v₀ r x vHatL iHatU 0 0 0 0 νMin νMax lMax
    H = 0 ∧ IsSingletonFeasible H b ∧
      (bfdRawRun H b).numUsed = 0 ∧ (bfdRawRun H b).y = 0 ∧ (bfdRawRun H b).x 0 0 = 1 := by
  intro T v₀ r x C vHatL iHatU νMin νMax lMax H b
  have hnom : IsInverterFeasible C 0 0 := by
    rw [isInverterFeasible_iff]; intro n; obtain rfl : n = 0 := Subsingleton.elim n 0
    simp [C]
  have hH0 : H = 0 := by
    ext k i; obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hbMat_col_eq_zero_of_capacity_zero 4 4 T r x vHatL iHatU 0 0 0 0 hnom
      (show C 0 = 0 from rfl) k
  have hb_nn : 0 ≤ b := by
    intro k
    obtain ⟨s, rfl⟩ := (hbRowEquiv 1 4 4).surjective k
    have hiub1 : ∀ m, iub1Vec T vHatL (0 : Fin 1 → ℝ) 0 0 0 m = 0 := fun m ↦ by
      simp [iub1Vec_def, Matrix.mulVec, dotProduct]
    have hiub2 : ∀ p, iub2Vec 4 4 T r x vHatL iHatU (0 : Fin 1 → ℝ) 0 0 0 p = 0 := fun p ↦ by
      rcases p with ⟨k'', k', n⟩
      simp [iub2Vec_apply, Matrix.mulVec, dotProduct, hiub1]
    dsimp only [b]
    rcases s with p | (n | n)
    · rw [hbVec_iub2, hiub2]; norm_num [lMax]
    · obtain rfl : n = 0 := Subsingleton.elim n 0
      rw [hbVec_vub, vNomVec_apply]
      norm_num [v₀, νMax]
    · obtain rfl : n = 0 := Subsingleton.elim n 0
      rw [hbVec_vlb, vNomVec_apply]
      have hvec0 : (fun m : Fin 1 ↦ iHatU m * iub1Vec T vHatL (0 : Fin 1 → ℝ) 0 0 0 m) = 0 :=
        funext fun m ↦ by simp [hiub1]
      rw [hvec0, Matrix.mulVec_zero]
      norm_num [v₀, νMin]
  have hdef := bfdRawRun_zero_defect (K := 4 * (4 * 1) + (1 + 1)) (N := 1) (b := b)
    zero_lt_one hb_nn
  refine ⟨hH0, hH0 ▸ hdef.1, ?_, ?_, ?_⟩
  · rw [hH0]; exact hdef.2.1
  · rw [hH0]; exact hdef.2.2.1
  · rw [hH0]; exact hdef.2.2.2 0

end Papers.arxiv_2307_12277
