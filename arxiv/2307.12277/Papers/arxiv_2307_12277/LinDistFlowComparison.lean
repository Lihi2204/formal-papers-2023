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
# Linearized DistFlow Rollout Comparison and Joint 4-Bus Y-Tree Witness

Formalizes:
1. Section V-C (`\label{subsec:CIGRE_HL}`,
   `fig:CIGRE_HL_violation_LDF`): a concrete 1-slot feasible linearized DistFlow schedule
   `(ldfHbMat, ldfHbVec)` whose worst-case failure admits an exact nonlinear DistFlow operating
   point violating both squared voltage lower and squared branch-current upper grid-code limits.
2. A concrete 4-bus branching Y-tree (`fourBusYTree`) witness satisfying all standing,
   fixed-point (`IsPostFixedVI`), and singleton-feasibility hypotheses jointly (`IsGridCodeSafe`
   across all BFD slots).

From Kin Cheong Sou and Henrik Sandberg, *Resilient Scheduling of Control Software Updates in
Radial Power Distribution Systems* (`arXiv:2307.12277v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-- Concrete 4-bus branching Y-tree topology (`0 → 1`, `1 → 2`, `1 → 3`, so non-reference bus `0`
branches into two leaf buses `1` and `2`). -/
def fourBusYTree : RadialTreeTopology 3 :=
  ⟨![0, 1, 1], fun n ↦ by fin_cases n <;> decide⟩

private lemma fourBusYTree_parent :
    fourBusYTree.parent 0 = 0 ∧ fourBusYTree.parent 1 = 1 ∧ fourBusYTree.parent 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

private lemma fourBusYTree_isAncestor (i j : Fin 3) :
    fourBusYTree.IsAncestor i j ↔ i = j ∨ i = 0 := by
  refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have hle := fourBusYTree.isAncestor_le hij
      exact Or.inl (Fin.ext (by omega))
    · rw [fourBusYTree.isAncestor_iff] at hij
      rcases hij with rfl | ⟨p, hp, hpi⟩
      · exact Or.inl rfl
      · have hp0 : p = 0 := Fin.succ_inj.mp (hp.symm.trans fourBusYTree_parent.2.1)
        subst p
        have hle := fourBusYTree.isAncestor_le hpi
        exact Or.inr (Fin.ext (by omega))
    · rw [fourBusYTree.isAncestor_iff] at hij
      rcases hij with rfl | ⟨p, hp, hpi⟩
      · exact Or.inl rfl
      · have hp0 : p = 0 := Fin.succ_inj.mp (hp.symm.trans fourBusYTree_parent.2.2)
        subst p
        have hle := fourBusYTree.isAncestor_le hpi
        exact Or.inr (Fin.ext (by omega))
  · rcases h with rfl | rfl
    · exact fourBusYTree.isAncestor_self _
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact fourBusYTree.isAncestor_self 0
      · exact (fourBusYTree.isAncestor_iff _ _).mpr
          (Or.inr ⟨0, fourBusYTree_parent.2.1, fourBusYTree.isAncestor_self 0⟩)
      · exact (fourBusYTree.isAncestor_iff _ _).mpr
          (Or.inr ⟨0, fourBusYTree_parent.2.2, fourBusYTree.isAncestor_self 0⟩)

private lemma fourBusYTree_descendantMatrix (i j : Fin 3) :
    fourBusYTree.descendantMatrix i j = if i = j ∨ i = 0 then 1 else 0 := by
  rw [fourBusYTree.descendantMatrix_apply, if_congr (fourBusYTree_isAncestor i j) rfl rfl]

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

/-! ### 1. Section V-C Linearized DistFlow False-Safety Witness -/

/-- **Section V-C Linearized DistFlow Comparison (`opt:bin_packing_LDF`,
`fig:CIGRE_HL_violation_LDF`)**: on a concrete 2-bus (`N = 1`) radial line with `v₀ = 1`,
`r = ![1/5]`, `x = ![1/5]`, `pL = ![3/5]`, `qL = 0`, nominal generation `pGNom = ![3/5]`,
`qGNom = 0`, `C = ![3/5]`, and limits `νMin = ![1/2]`, `νMax = ![3/2]`, `lMax = ![1]`:
- Nominal operation (`ν = ![1]`, `l = ![0]`) is DistFlow-exact and `IsGridCodeSafe`;
- Every update schedules into 1 slot for `(ldfHbMat, ldfHbVec)` (both bin-packing and continuous
  makespan-`0` rollout);
- Yet the worst-case failure `(p = ![-3/5], q = ![-3/5]) ∈ failureInjectionSet ... Finset.univ`
  yields an exact nonlinear DistFlow solution (`ν = ![9/25]`, `l = ![2]`) strictly violating both
  `νMin 0` (`9/25 < 1/2`) and `lMax 0` (`1 < 2`). -/
theorem ldf_feasible_but_nonlinear_gridCode_unsafe :
    let T : RadialTreeTopology 1 := ⟨![0], fun n ↦ by fin_cases n; decide⟩
    let v₀ : ℝ := 1
    let r : Fin 1 → ℝ := ![1 / 5]
    let x : Fin 1 → ℝ := ![1 / 5]
    let pL : Fin 1 → ℝ := ![3 / 5]
    let qL : Fin 1 → ℝ := 0
    let pGNom : Fin 1 → ℝ := ![3 / 5]
    let qGNom : Fin 1 → ℝ := 0
    let C : Fin 1 → ℝ := ![3 / 5]
    let νMin : Fin 1 → ℝ := ![1 / 2]
    let νMax : Fin 1 → ℝ := ![3 / 2]
    let lMax : Fin 1 → ℝ := ![1]
    IsInverterFeasible C pGNom qGNom ∧
      IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) 0 0 ![1] ![0] ∧
      IsGridCodeSafe νMin νMax lMax ![1] ![0] ∧
      IsVectorBinPackingFeasible (ldfHbMat T r x pGNom qGNom C)
        (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) (fun _ : Fin 1 ↦ Finset.univ) ∧
      (∀ Δτ > 0, IsContinuousRolloutFeasible (ldfHbMat T r x pGNom qGNom C)
        (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) Δτ 0) ∧
      ∃ p q P Q ν l : Fin 1 → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C Finset.univ ∧
        (∀ m, 0 < ν m) ∧
        IsRadialDistFlow T v₀ r x p q P Q ν l ∧
        ν 0 < νMin 0 ∧ lMax 0 < l 0 ∧ ¬ IsGridCodeSafe νMin νMax lMax ν l := by
  intro T v₀ r x pL qL pGNom qGNom C νMin νMax lMax
  have hnom : IsInverterFeasible C pGNom qGNom := by
    rw [isInverterFeasible_iff]; intro n; obtain rfl : n = 0 := Subsingleton.elim n 0
    refine ⟨by norm_num [pGNom], ?_⟩
    simp only [pGNom, qGNom, C, Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_zero,
      mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hradNom : IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) 0 0 ![1] ![0] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, pGNom, pL, Matrix.mulVec, dotProduct]
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, qGNom, qL, Matrix.mulVec, dotProduct]
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, v₀, Matrix.mulVec, dotProduct]
    · intro m; obtain rfl : m = 0 := Subsingleton.elim m 0
      have hp0 : T.parent 0 = 0 := rfl
      rw [hp0, T.busVoltage_zero]; norm_num [v₀]
  have hsafeNom : IsGridCodeSafe νMin νMax lMax ![1] ![0] := by
    rw [isGridCodeSafe_iff, isVoltageBounded_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      · obtain rfl : n = 0 := Subsingleton.elim n 0
        norm_num [νMin, νMax, lMax]
  have hR00 : T.resistanceMatrix r 0 0 = 1 / 5 := by
    simp [T.resistanceMatrix_apply, r]
  have hX00 : T.reactanceMatrix x 0 0 = 1 / 5 := by
    simp [T.reactanceMatrix_apply, x]
  have hvNom0 : vNomVec T v₀ r x pL qL pGNom qGNom 0 = 1 := by
    simp [vNomVec_apply, pGNom, pL, qGNom, qL, v₀]
  have hvub0 : vubMat T r x pGNom qGNom C 0 0 ≤ 9 / 25 - 6 / 25 := by
    rw [vubMat_apply, impedanceMagMat_apply, hR00, hX00]
    have hsqrt : Real.sqrt ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) ≤ 3 / 10 := by
      rw [Real.sqrt_le_iff]; norm_num
    simp only [pGNom, qGNom, C, Matrix.cons_val_zero, Pi.zero_apply]
    linarith
  have hvlb0 : vlbTildeMat T r x pGNom qGNom C 0 0 = 12 / 25 := by
    simp [vlbTildeMat_apply, hR00, hX00, pGNom, qGNom, C]; norm_num
  have hldf1 : ldfHbMat T r x pGNom qGNom C *ᵥ indicatorVec (Finset.univ : Finset (Fin 1)) ≤
      ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax := by
    rw [ldfHbMat_mulVec_le_ldfHbVec_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      · obtain rfl : n = 0 := Subsingleton.elim n 0
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          indicatorVec_apply, Finset.mem_univ, ↓reduceIte, mul_one, hvNom0]
        linarith [hvub0, hvlb0, show νMin 0 = 1 / 2 from rfl, show νMax 0 = 3 / 2 from rfl]
  have hldf_bins : IsVectorBinPackingFeasible (ldfHbMat T r x pGNom qGNom C)
      (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) (fun _ : Fin 1 ↦ Finset.univ) :=
    ⟨⟨fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne,
      fun i ↦ ⟨0, Finset.mem_univ i⟩⟩, fun _ ↦ hldf1⟩
  have hldf_cont : ∀ Δτ > 0, IsContinuousRolloutFeasible (ldfHbMat T r x pGNom qGNom C)
      (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) Δτ 0 := fun Δτ hΔ ↦ by
    refine ⟨fun _ ↦ le_rfl, fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t ∧ t < Δτ
    · have hact : activeUpdates Δτ (0 : Fin 1 → ℝ) t = Finset.univ := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [ht]
      rw [hact]; exact hldf1
    · have hact : activeUpdates Δτ (0 : Fin 1 → ℝ) t = ∅ := by
        ext i; simp only [mem_activeUpdates_iff, Pi.zero_apply, Finset.notMem_empty, iff_false]
        exact fun ⟨h1, h2⟩ ↦ ht ⟨h1, by linarith⟩
      rw [hact, indicatorVec_empty, Matrix.mulVec_zero]
      intro k
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      rcases s with n | n <;>
        · obtain rfl : n = 0 := Subsingleton.elim n 0
          simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
            ldfHbVec_vub, ldfHbVec_vlb, hvNom0]
          norm_num [νMin, νMax]
  let pFail : Fin 1 → ℝ := ![-3 / 5]
  let qFail : Fin 1 → ℝ := ![-3 / 5]
  let νFail : Fin 1 → ℝ := ![9 / 25]
  let lFail : Fin 1 → ℝ := ![2]
  have hpqFail : (pFail, qFail) ∈ failureInjectionSet pL qL pGNom qGNom C Finset.univ := by
    rw [mem_failureInjectionSet_univ_iff]
    refine ⟨0, -C, ?_, ?_, isInverterFeasible_iff.mpr fun n ↦ ?_⟩
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num [pFail, pL]
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      simp only [qFail, C, qL, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Matrix.cons_val_zero]
      norm_num
    · obtain rfl : n = 0 := Subsingleton.elim n 0
      refine ⟨le_rfl, ?_⟩
      simp only [Pi.zero_apply, Pi.neg_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_neg,
        mul_neg, norm_neg, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, C, Matrix.cons_val_zero]
      norm_num
  have hradFail : IsRadialDistFlow T v₀ r x pFail qFail ![1] ![1] νFail lFail := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, pFail, r, lFail, Matrix.mulVec, dotProduct]
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, qFail, x, lFail, Matrix.mulVec, dotProduct]
    · ext n; obtain rfl : n = 0 := Subsingleton.elim n 0
      norm_num [T, v₀, νFail, r, x, lFail, Matrix.mulVec, dotProduct]
    · intro m; obtain rfl : m = 0 := Subsingleton.elim m 0
      have hp0 : T.parent 0 = 0 := rfl
      rw [hp0, T.busVoltage_zero]; norm_num [v₀, lFail]
  have hνFail_pos : ∀ m : Fin 1, 0 < νFail m := fun m ↦ by
    obtain rfl : m = 0 := Subsingleton.elim m 0; norm_num [νFail]
  have hν_viol : νFail 0 < νMin 0 := by norm_num [νFail, νMin]
  have hl_viol : lMax 0 < lFail 0 := by norm_num [lMax, lFail]
  have hunsafe : ¬ IsGridCodeSafe νMin νMax lMax νFail lFail := fun hsafe ↦ by
    have hv0 := (((isVoltageBounded_iff νMin νMax νFail).mp (isGridCodeSafe_iff.mp hsafe).1) 0).1
    linarith
  exact ⟨hnom, hradNom, hsafeNom, hldf_bins, hldf_cont,
    pFail, qFail, ![1], ![1], νFail, lFail, hpqFail, hνFail_pos, hradFail,
    hν_viol, hl_viol, hunsafe⟩

/-! ### 2. Concrete 4-Bus Branching Y-Tree Joint Non-Vacuity Witness -/

/-- **Joint Non-Vacuity Witness on `fourBusYTree`**: on the concrete 4-bus Y-tree (`N = 3`),
explicit rational parameters satisfy every hypothesis of Algorithm 1 (`IsPostFixedVI`),
operating-regime bounding (`vHatL ≤ √(nuLowerOn)`, `√(ellUpperOn) ≤ iHatU`), stacked rollout
constraints (`IsSingletonFeasible hbMat hbVec`, `0 ≤ hbVec`), nominal `IsRadialDistFlow`
safety, and end-to-end `IsGridCodeSafe` across every slot of `bfdBins`. -/
theorem fourBusYTree_joint_safety_witness :
    let T := fourBusYTree
    let v₀ : ℝ := 1
    let r : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let x : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let pL : Fin 3 → ℝ := ![1 / 80, 437 / 2980, 437 / 2980]
    let qL : Fin 3 → ℝ := ![1 / 80, 293 / 1490, 293 / 1490]
    let pGNom : Fin 3 → ℝ := ![1 / 40, 0, 0]
    let qGNom : Fin 3 → ℝ := ![1 / 40, 0, 0]
    let C : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let νFloor : Fin 3 → ℝ := ![9 / 16, 9 / 16, 9 / 16]
    let vHatL : Fin 3 → ℝ := ![3 / 4, 3 / 4, 3 / 4]
    let iHatU : Fin 3 → ℝ := ![2, 1, 1]
    let νMin : Fin 3 → ℝ := ![9 / 16, 9 / 16, 9 / 16]
    let νMax : Fin 3 → ℝ := ![2, 2, 2]
    let lMax : Fin 3 → ℝ := ![4, 4, 4]
    let H := hbMat 4 4 T r x vHatL iHatU pL qL pGNom qGNom C
    let b := hbVec 4 4 T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax
    IsInverterFeasible C pGNom qGNom ∧
      (∃ P Q ν l : Fin 3 → ℝ,
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧
        IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) P Q ν l ∧
        IsGridCodeSafe νMin νMax lMax ν l) ∧
      IsPostFixedVI T v₀ r x pL qL C vHatL iHatU ∧
      (∀ m, vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m) ∧
        Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iHatU m) ∧
      (0 ≤ b) ∧ IsSingletonFeasible H b ∧ IsVectorBinPackingFeasible H b (bfdBins H b) ∧
      (∀ j : Fin (bfdRun H b).numUsed, ∀ p q P Q ν l : Fin 3 → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C (bfdBins H b j) →
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
        IsRadialDistFlow T v₀ r x p q P Q ν l →
        IsGridCodeSafe νMin νMax lMax ν l) := by
  intro T v₀ r x pL qL pGNom qGNom C νFloor vHatL iHatU νMin νMax lMax H b
  have hnom : IsInverterFeasible C pGNom qGNom := by
    rw [isInverterFeasible_iff]; intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      refine ⟨by norm_num [pGNom], ?_⟩
    · simp only [pGNom, qGNom, C, Matrix.cons_val_zero]
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩; norm_num
    · simp [pGNom, qGNom, C]
    · simp [pGNom, qGNom, C]
  let PNom : Fin 3 → ℝ := ![3 / 10, 3 / 20, 3 / 20]
  let QNom : Fin 3 → ℝ := ![4 / 10, 1 / 5, 1 / 5]
  let νNom : Fin 3 → ℝ := ![149 / 160, 106873 / 119200, 106873 / 119200]
  let lNom : Fin 3 → ℝ := ![1 / 4, 10 / 149, 10 / 149]
  have hTp : ∀ k : Fin 3, T.parent k = if k = 0 then 0 else 1 := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
  have hTd : ∀ i j : Fin 3, T.descendantMatrix i j = if i = j ∨ i = 0 then 1 else 0 :=
    fourBusYTree_descendantMatrix
  have hradNom : IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) PNom QNom νNom lNom := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            T.incidenceSubmatrix_apply, Matrix.transpose_apply, pGNom, pL, PNom, r, lNom, hTp]
          norm_num
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            T.incidenceSubmatrix_apply, Matrix.transpose_apply, qGNom, qL, QNom, x, lNom, hTp]
          norm_num
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, T.incidenceSubmatrix_apply, T.referenceIncidenceCol_apply,
            v₀, νNom, r, x, PNom, QNom, lNom, hTp]
          norm_num
    · intro m
      have hb0 : T.busVoltage 1 νNom 0 = 1 := T.busVoltage_zero 1 νNom
      have hb1 : T.busVoltage 1 νNom 1 = 149 / 160 := by
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, T.busVoltage_succ]
        norm_num [νNom]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        · rw [hTp]
          norm_num [v₀, hb0, hb1, lNom, PNom, QNom]
  have hνNom_floor : ∀ m : Fin 3, 0 < νNom m ∧ νFloor m ≤ νNom m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      constructor <;> norm_num [νNom, νFloor]
  have hsafeNom : IsGridCodeSafe νMin νMax lMax νNom lNom := by
    rw [isGridCodeSafe_iff, isVoltageBounded_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
          norm_num [νNom, lNom, νMin, νMax, lMax]
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [r]
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [x]
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [r]
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [x]
  have hC0 : ∀ k, 0 ≤ C k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [C]
  have hds0 : T.descendantSet 0 = {0, 1, 2} := by
    ext m; rw [T.mem_descendantSet_iff, fourBusYTree_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hds1 : T.descendantSet 1 = {1} := by
    ext m; rw [T.mem_descendantSet_iff, fourBusYTree_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hds2 : T.descendantSet 2 = {2} := by
    ext m; rw [T.mem_descendantSet_iff, fourBusYTree_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hfpRad_ge : ∀ n : Fin 3,
      (vHatL n) ^ 2 ≤ fpRadicand T v₀ r x pL qL C (fun m ↦ (iHatU m) ^ 2) n := by
    intro n; rw [fpRadicand_apply]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      · simp only [T.resistanceMatrix_apply, T.reactanceMatrix_apply, T.lossVoltageMatrix_def,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, hTd]
        norm_num [v₀, r, x, pL, qL, C, vHatL, iHatU]
  have hbarS_le : ∀ n : Fin 3, fpBarS T pL qL C n ≤
      |(T.descendantMatrix *ᵥ pL) n| + |(T.descendantMatrix *ᵥ qL) n| +
        (T.descendantMatrix *ᵥ C) n := by
    intro n; rw [fpBarS_apply]
    exact halfDiskMaxVal_le_abs_add_abs_add _ _ _ (by
      rw [T.descendantMatrix_mulVec_apply]; exact Finset.sum_nonneg fun m _ ↦ hC0 m)
  have hloss_le : ∀ n : Fin 3, fpLossTerm T r x (fun m ↦ (iHatU m) ^ 2) n ≤
      (((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ (fun m ↦ (iHatU m) ^ 2)) n +
        (((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ (fun m ↦ (iHatU m) ^ 2)) n :=
    fun n ↦ fpLossTerm_le_add T hr0 hx0 (fun _ ↦ sq_nonneg _) n
  have hpost : IsPostFixedVI T v₀ r x pL qL C vHatL iHatU := by
    rw [isPostFixedVI_iff]; intro n
    have hv_pos : 0 < vHatL n := by
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
    have hi_nn : 0 ≤ iHatU n := by
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [iHatU]
    have hv_le : vHatL n ≤ fpStepV T v₀ r x pL qL C iHatU n := by
      rw [fpStepV_apply, ← Real.sqrt_sq hv_pos.le]
      exact Real.sqrt_le_sqrt (hfpRad_ge n)
    have hi_le : fpStepI T r x pL qL C vHatL iHatU n ≤ iHatU n := by
      rw [fpStepI_apply]
      have hsum_ub := add_le_add (hbarS_le n) (hloss_le n)
      have hmul_ub := mul_le_mul_of_nonneg_left hsum_ub (inv_nonneg.mpr hv_pos.le)
      refine hmul_ub.trans ?_
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
            Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, hTd]
          norm_num [r, x, pL, qL, C, vHatL, iHatU]
    exact ⟨hv_pos, hi_nn, hv_le, hi_le⟩
  have hne_univ : ∀ n : Fin 3,
      (slotCurrentSetOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n).Nonempty := fun n ↦
    ⟨lNom n, mem_slotCurrentSetOn_iff.mpr
      ⟨pGNom - pL, qGNom - qL, PNom, QNom, νNom, lNom,
        mem_failureInjectionSet_univ_iff.mpr ⟨pGNom, qGNom, rfl, rfl, hnom⟩,
        hνNom_floor, hradNom, rfl⟩⟩
  have hfloor_pos : ∀ m : Fin 3, 0 < νFloor m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [νFloor]
  have hiHat_cert : ∀ m : Fin 3,
      Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iHatU m := fun m ↦ by
    refine (ellUpperOn_le_of_pos_floor T zero_lt_one r x pL qL C νFloor hfloor_pos m
      (hne_univ m)).trans ?_
    have hk_ub : ∀ k : Fin 3,
        halfDiskMaxVal (pL k) (qL k) (C k) / Real.sqrt (νFloor k) ≤
          (|pL k| + |qL k| + C k) / (3 / 4) := fun k ↦ by
      have hsq34 : Real.sqrt (νFloor k) = 3 / 4 := by
        have hv : νFloor k = (3 / 4 : ℝ) ^ 2 := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [νFloor]
        rw [hv, Real.sqrt_sq (by norm_num)]
      rw [hsq34]
      exact div_le_div_of_nonneg_right (halfDiskMaxVal_le_abs_add_abs_add _ _ _ (hC0 k))
        (by norm_num)
    refine (Finset.sum_le_sum fun k _ ↦ hk_ub k).trans ?_
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rw [hds0]; norm_num [pL, qL, C, iHatU]
    · rw [hds1]; norm_num [pL, qL, C, iHatU]
    · rw [hds2]; norm_num [pL, qL, C, iHatU]
  have hvHat_cert : ∀ m : Fin 3,
      vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m) := fun m ↦ by
    refine (isPostFixedVI_iff.mp hpost m).2.2.1.trans ?_
    exact fpStepV_le_sqrt_nuLowerOn T zero_lt_one hr_pos hx_pos pL qL C νFloor iHatU m
      ⟨νNom m, mem_slotVoltageSetOn_iff.mpr
        ⟨pGNom - pL, qGNom - qL, PNom, QNom, νNom, lNom,
          mem_failureInjectionSet_univ_iff.mpr ⟨pGNom, qGNom, rfl, rfl, hnom⟩,
          hνNom_floor, hradNom, rfl⟩⟩ hiHat_cert
  have hv_nn : ∀ m, 0 ≤ vHatL m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
  have hi_nn : ∀ m, 0 ≤ iHatU m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [iHatU]
  have hsNom_ub : ∀ m : Fin 3, sNomVec pL qL pGNom qGNom m ≤ 1 / 2 := fun m ↦ by
    rw [sNomVec_apply]
    refine (norm_ofReal_add_I_le_abs _ _).trans ?_
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      norm_num [pGNom, qGNom, pL, qL]
  have hsStar_ub : ∀ m : Fin 3, sStarVec pL qL C m ≤ 1 / 2 := fun m ↦ by
    rw [sStarVec_apply]
    refine (halfDiskMaxVal_le_abs_add_abs_add _ _ _ (hC0 m)).trans ?_
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [pL, qL, C]
  have hsub_u_con : ∀ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) →
      H *ᵥ u ≤ b := fun u hu ↦ by
    have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (hu i).1
    have hu_le1 : ∀ i, u i ≤ 1 := fun i ↦ (hu i).2
    rw [hbMat_mulVec_le_hbVec_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← polygonal_sum_le_iff_iub2_con Finset.univ_nonempty Finset.univ_nonempty T hv_nn
        r x iHatU pL qL pGNom qGNom C lMax u]
      intro n
      simp_rw [polygonal_four_eq_abs_add_abs]
      have hiub1_ub : ∀ m : Fin 3,
          (iub1Vec T vHatL pL qL pGNom qGNom +
            iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u) m ≤ 2 := fun m ↦ by
        rw [iub1Vec_def, iub1Mat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
          T.descendantMatrix_mulVec_apply]
        have hterm : ∀ k ∈ T.descendantSet m,
            ((fun j ↦ (vHatL j)⁻¹ * sNomVec pL qL pGNom qGNom j) +
              Matrix.diagonal (fun j ↦ (vHatL j)⁻¹ *
                (sStarVec pL qL C j - sNomVec pL qL pGNom qGNom j)) *ᵥ u) k ≤ 2 / 3 := by
          intro k _
          rw [Pi.add_apply, Matrix.mulVec_diagonal]
          have hvk : (vHatL k)⁻¹ = 4 / 3 := by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
          rw [hvk]
          have hsn : sStarVec pL qL C k - sNomVec pL qL pGNom qGNom k ≥ 0 :=
            sub_nonneg.mpr (sNomVec_le_sStarVec hnom k)
          have hdiff_le : (4 / 3 : ℝ) * (sStarVec pL qL C k - sNomVec pL qL pGNom qGNom k) *
              u k ≤ (4 / 3 : ℝ) * (sStarVec pL qL C k - sNomVec pL qL pGNom qGNom k) := by
            have h1 : 0 ≤ (4 / 3 : ℝ) * (sStarVec pL qL C k - sNomVec pL qL pGNom qGNom k) :=
              mul_nonneg (by norm_num) hsn
            nlinarith [hu_le1 k]
          linarith [hsStar_ub k]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (T.descendantSet m).card ≤ 3 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
        have : ((T.descendantSet m).card : ℝ) ≤ 3 := by exact_mod_cast hcard
        linarith
      have hloss_r : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
          (iub1Vec T vHatL pL qL pGNom qGNom + iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonneg fun m _ ↦ mul_nonneg
          (T.descendantMatrix_sub_one_mul_diagonal_nonneg (fun j ↦ mul_nonneg (hr0 j) (hi_nn j))
            n m)
          (add_nonneg (iub1Vec_nonneg T hv_nn pL qL pGNom qGNom m) ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (iub1Mat_nonneg T hv_nn hnom m i) (hu_nn i)
      have hloss_x : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
          (iub1Vec T vHatL pL qL pGNom qGNom + iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonneg fun m _ ↦ mul_nonneg
          (T.descendantMatrix_sub_one_mul_diagonal_nonneg (fun j ↦ mul_nonneg (hx0 j) (hi_nn j))
            n m)
          (add_nonneg (iub1Vec_nonneg T hv_nn pL qL pGNom qGNom m) ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (iub1Mat_nonneg T hv_nn hnom m i) (hu_nn i)
      have hloss_r_ub :
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n ≤ 1 / 5 := by
        simp only [Matrix.mulVec, dotProduct]
        have h1 : ∀ m : Fin 3,
            ((T.descendantMatrix - 1) * Matrix.diagonal (fun j ↦ r j * iHatU j)) n m *
              (iub1Vec T vHatL pL qL pGNom qGNom +
                iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u) m ≤
            ((T.descendantMatrix - 1) * Matrix.diagonal (fun j ↦ r j * iHatU j)) n m * 2 :=
          fun m ↦ mul_le_mul_of_nonneg_left (hiub1_ub m)
            (T.descendantMatrix_sub_one_mul_diagonal_nonneg
              (fun j ↦ mul_nonneg (hr0 j) (hi_nn j)) n m)
        refine (Finset.sum_le_sum fun m _ ↦ h1 m).trans ?_
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
          · simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hTd]
            norm_num [r, iHatU]
      have hloss_x_ub :
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n ≤ 1 / 5 := by
        simp only [Matrix.mulVec, dotProduct]
        have h1 : ∀ m : Fin 3,
            ((T.descendantMatrix - 1) * Matrix.diagonal (fun j ↦ x j * iHatU j)) n m *
              (iub1Vec T vHatL pL qL pGNom qGNom +
                iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u) m ≤
            ((T.descendantMatrix - 1) * Matrix.diagonal (fun j ↦ x j * iHatU j)) n m * 2 :=
          fun m ↦ mul_le_mul_of_nonneg_left (hiub1_ub m)
            (T.descendantMatrix_sub_one_mul_diagonal_nonneg
              (fun j ↦ mul_nonneg (hx0 j) (hi_nn j)) n m)
        refine (Finset.sum_le_sum fun m _ ↦ h1 m).trans ?_
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
          · simp only [Fin.sum_univ_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hTd]
            norm_num [x, iHatU]
      have hsqrt_lmax : Real.sqrt (lMax n) = 2 := by
        have hl4 : lMax n = 2 ^ 2 := by
          rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [lMax]
        rw [hl4, Real.sqrt_sq (by norm_num)]
      have hDp : |((T.descendantMatrix *ᵥ (pL - pGNom)) n +
          ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ u) n)| ≤ 7 / 20 := by
        have h1 : (T.descendantMatrix *ᵥ (pL - pGNom)) n +
            ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ u) n =
            ∑ m ∈ T.descendantSet n, (pL m + (u m - 1) * pGNom m) := by
          rw [T.descendantMatrix_mulVec_apply, ← Matrix.mulVec_mulVec,
            T.descendantMatrix_mulVec_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.mulVec_diagonal]; simp only [Pi.sub_apply]; ring
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ m : Fin 3, |pL m + (u m - 1) * pGNom m| ≤ pL m + pGNom m := fun m ↦ by
          have hpLm : 0 ≤ pL m := by
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [pL]
          have hpGm : 0 ≤ pGNom m := by
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [pGNom]
          rw [abs_le]; constructor <;> nlinarith [hu_nn m, hu_le1 m]
        refine (Finset.sum_le_sum fun m _ ↦ hpt m).trans ?_
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
        · rw [hds0]; norm_num [pL, pGNom]
        · rw [hds1]; norm_num [pL, pGNom]
        · rw [hds2]; norm_num [pL, pGNom]
      have hDq : |((T.descendantMatrix *ᵥ (qL - qGNom)) n +
          ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ u) n)| ≤ 9 / 20 := by
        have h1 : (T.descendantMatrix *ᵥ (qL - qGNom)) n +
            ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ u) n =
            ∑ m ∈ T.descendantSet n, (qL m + (u m - 1) * qGNom m) := by
          rw [T.descendantMatrix_mulVec_apply, ← Matrix.mulVec_mulVec,
            T.descendantMatrix_mulVec_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.mulVec_diagonal]; simp only [Pi.sub_apply]; ring
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ m : Fin 3, |qL m + (u m - 1) * qGNom m| ≤ qL m + qGNom m := fun m ↦ by
          have hqLm : 0 ≤ qL m := by
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [qL]
          have hqGm : 0 ≤ qGNom m := by
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [qGNom]
          rw [abs_le]; constructor <;> nlinarith [hu_nn m, hu_le1 m]
        refine (Finset.sum_le_sum fun m _ ↦ hpt m).trans ?_
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
        · rw [hds0]; norm_num [qL, qGNom]
        · rw [hds1]; norm_num [qL, qGNom]
        · rw [hds2]; norm_num [qL, qGNom]
      have hDC : ((T.descendantMatrix * Matrix.diagonal C) *ᵥ u) n ≤ 3 / 20 := by
        rw [← Matrix.mulVec_mulVec, T.descendantMatrix_mulVec_apply]
        have hpt : ∀ m : Fin 3, (Matrix.diagonal C *ᵥ u) m ≤ 1 / 20 := fun m ↦ by
          rw [Matrix.mulVec_diagonal]
          have hCm : C m = 1 / 20 := by
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [C]
          nlinarith [hu_nn m, hu_le1 m]
        refine (Finset.sum_le_sum fun m _ ↦ hpt m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (T.descendantSet n).card ≤ 3 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
        have : ((T.descendantSet n).card : ℝ) ≤ 3 := by exact_mod_cast hcard
        linarith
      have hv_inv : (vHatL n)⁻¹ = 4 / 3 := by
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
      rw [hsqrt_lmax, hv_inv]
      linarith [abs_of_nonneg hloss_r, abs_of_nonneg hloss_x]
    · intro n
      rw [Pi.add_apply]
      have hvub_le : (vubMat T r x pGNom qGNom C *ᵥ u) n ≤
          ∑ i : Fin 3, 2 * ((T.resistanceMatrix r n i + T.reactanceMatrix x n i) * C i) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 ≤ vubMat T r x pGNom qGNom C n i := vubMat_nonneg T hnom n i
        have h1 : vubMat T r x pGNom qGNom C n i * u i ≤ vubMat T r x pGNom qGNom C n i := by
          nlinarith [hu_le1 i]
        refine h1.trans ?_
        rw [vubMat_apply, impedanceMagMat_apply]
        have hz : Real.sqrt ((T.resistanceMatrix r n i) ^ 2 + (T.reactanceMatrix x n i) ^ 2) ≤
            T.resistanceMatrix r n i + T.reactanceMatrix x n i :=
          sqrt_sq_add_sq_le_add (T.resistanceMatrix_nonneg hr0 n i)
            (T.reactanceMatrix_nonneg hx0 n i)
        have hpGi : 0 ≤ T.resistanceMatrix r n i * pGNom i :=
          mul_nonneg (T.resistanceMatrix_nonneg hr0 n i)
            (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [pGNom])
        have hqGi : 0 ≤ T.reactanceMatrix x n i * qGNom i :=
          mul_nonneg (T.reactanceMatrix_nonneg hx0 n i)
            (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [qGNom])
        have hCi : 0 ≤ C i := hC0 i
        nlinarith
      refine (add_le_add le_rfl hvub_le).trans ?_
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [vNomVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            T.resistanceMatrix_apply, T.reactanceMatrix_apply, hTd]
          norm_num [v₀, r, x, pL, qL, pGNom, qGNom, C, νMax]
    · intro n
      rw [Pi.sub_apply, Pi.add_apply]
      have hl1_ub : ∀ m : Fin 3, iub1Vec T vHatL pL qL pGNom qGNom m ≤ 2 := fun m ↦ by
        rw [iub1Vec_def, T.descendantMatrix_mulVec_apply]
        have hpt : ∀ k ∈ T.descendantSet m, (vHatL k)⁻¹ * sNomVec pL qL pGNom qGNom k ≤ 2 / 3 := by
          intro k _
          have hvk : (vHatL k)⁻¹ = 4 / 3 := by
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
          rw [hvk]; linarith [hsNom_ub k]
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (T.descendantSet m).card ≤ 3 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
        have : ((T.descendantSet m).card : ℝ) ≤ 3 := by exact_mod_cast hcard
        linarith
      have hloss_ge : (T.lossVoltageMatrix r x *ᵥ
          fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) n ≥
          (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * 2) n := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonpos_left
          (mul_le_mul_of_nonneg_left (hl1_ub m) (hi_nn m)) (T.lossVoltageMatrix_nonpos hr0 hx0 n m)
      have hvlb_ub : (vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) n ≤
          ∑ i : Fin 3, vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun i _ ↦ by
          nlinarith [vlbMat_nonneg T pL qL hnom hr0 hx0 hv_nn hi_nn n i, hu_le1 i]
      have hvlb_sum_ub : (∑ i : Fin 3, vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i) ≤
          (∑ i : Fin 3, vlbTildeMat T r x pGNom qGNom C n i) -
            (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * 2) n := by
        simp_rw [vlbMat_apply, Finset.sum_sub_distrib]
        have hloss2 :
            -(∑ i : Fin 3, (T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
              iub1Mat T vHatL pL qL pGNom qGNom C) n i) ≤
            -(T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * 2) n := by
          have hsum_col :
              ∑ i : Fin 3, (T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
                iub1Mat T vHatL pL qL pGNom qGNom C) n i =
              (T.lossVoltageMatrix r x *ᵥ fun m ↦
                iHatU m * ∑ i : Fin 3, iub1Mat T vHatL pL qL pGNom qGNom C m i) n := by
            have h1 : ∀ i : Fin 3, (T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
                iub1Mat T vHatL pL qL pGNom qGNom C) n i =
                ∑ m : Fin 3, T.lossVoltageMatrix r x n m *
                  (iHatU m * iub1Mat T vHatL pL qL pGNom qGNom C m i) := fun i ↦ by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Matrix.mul_diagonal, mul_assoc]
            simp_rw [h1]
            rw [Finset.sum_comm]
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [hsum_col]
          have hcol_le : ∀ m : Fin 3,
              iHatU m * ∑ i : Fin 3, iub1Mat T vHatL pL qL pGNom qGNom C m i ≤ iHatU m * 2 := by
            intro m
            refine mul_le_mul_of_nonneg_left ?_ (hi_nn m)
            have hiub_sum : ∑ i : Fin 3, iub1Mat T vHatL pL qL pGNom qGNom C m i ≤
                ∑ i : Fin 3, (vHatL i)⁻¹ * sStarVec pL qL C i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [iub1Mat_apply]
              have hd1 : T.descendantMatrix m i ≤ 1 := by
                rw [T.descendantMatrix_apply]; split_ifs <;> norm_num
              have hdiff_nn : 0 ≤ (vHatL i)⁻¹ *
                  (sStarVec pL qL C i - sNomVec pL qL pGNom qGNom i) :=
                mul_nonneg (inv_nonneg.mpr (hv_nn i))
                  (sub_nonneg.mpr (sNomVec_le_sStarVec hnom i))
              have hs_nn : 0 ≤ sNomVec pL qL pGNom qGNom i := by
                rw [sNomVec_apply]; exact norm_nonneg _
              calc T.descendantMatrix m i *
                    ((vHatL i)⁻¹ * (sStarVec pL qL C i - sNomVec pL qL pGNom qGNom i))
                  ≤ 1 * ((vHatL i)⁻¹ * (sStarVec pL qL C i - sNomVec pL qL pGNom qGNom i)) :=
                    mul_le_mul_of_nonneg_right hd1 hdiff_nn
                _ ≤ (vHatL i)⁻¹ * sStarVec pL qL C i := by
                    rw [one_mul]; nlinarith [inv_nonneg.mpr (hv_nn i)]
            refine hiub_sum.trans ?_
            have hpt : ∀ i : Fin 3, (vHatL i)⁻¹ * sStarVec pL qL C i ≤ 2 / 3 := fun i ↦ by
              have hvi : (vHatL i)⁻¹ = 4 / 3 := by
                rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [vHatL]
              rw [hvi]; linarith [hsStar_ub i]
            exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans (by norm_num)
          have hmv : (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * 2) n ≤
              (T.lossVoltageMatrix r x *ᵥ
                fun m ↦ iHatU m * ∑ i : Fin 3, iub1Mat T vHatL pL qL pGNom qGNom C m i) n := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonpos_left (hcol_le m) (T.lossVoltageMatrix_nonpos hr0 hx0 n m)
          linarith
        linarith
      have htot : νMin n ≤ vNomVec T v₀ r x pL qL pGNom qGNom n +
          2 * (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * 2) n -
          ∑ i : Fin 3, vlbTildeMat T r x pGNom qGNom C n i := by
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
          · simp only [vNomVec_apply, vlbTildeMat_apply, Fin.sum_univ_three, Matrix.mulVec,
              dotProduct, T.resistanceMatrix_apply, T.reactanceMatrix_apply,
              T.lossVoltageMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
              smul_eq_mul, hTd]
            norm_num [v₀, r, x, pL, qL, pGNom, qGNom, C, iHatU, νMin]
      linarith
  have hb_nn : 0 ≤ b := by
    have h0 := hsub_u_con 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    rwa [Matrix.mulVec_zero] at h0
  have hsing : IsSingletonFeasible H b := by
    rw [isSingletonFeasible_iff]
    intro i k
    have hcol := hsub_u_con (indicatorVec {i})
      (fun m ↦ ⟨(indicatorVec_nonneg {i}) m, by by_cases hm : m = i <;> simp [hm]⟩) k
    rwa [mulVec_indicatorVec_singleton] at hcol
  have hpack : IsVectorBinPackingFeasible H b (bfdBins H b) :=
    bfdRun_isVectorBinPackingFeasible hsing
  have hsafe_slots : ∀ j : Fin (bfdRun H b).numUsed, ∀ p q P Q ν l : Fin 3 → ℝ,
      (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C (bfdBins H b j) →
      (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
      IsRadialDistFlow T v₀ r x p q P Q ν l →
      IsGridCodeSafe νMin νMax lMax ν l := fun j p q P Q ν l hpq hν hrad ↦ by
    have hpq0 : (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ :=
      mem_failureInjectionSet_univ_iff.mpr (mem_failureInjectionSet_univ_iff.mp
        (failureInjectionSet_mono hnom (Finset.subset_univ _) hpq))
    exact isGridCodeSafe_of_hbMat_mulVec_le_hbVec (by omega) (by omega) zero_lt_one hr0 hx0
      (fun n ↦ by
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [lMax])
      (fun m ↦ by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [vHatL])
      (hpack.2 j) hpq (fun m ↦ (hν m).1) hrad (fun m ↦ ⟨by
        have h1 : vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m) := hvHat_cert m
        have h2 : nuLowerOn T v₀ r x pL qL C νFloor m ≤ ν m := by
          rw [nuLowerOn_apply]
          exact slotNuLowerOn_le_of_isRadialDistFlow hpq0 hν hrad m
        exact h1.trans (Real.sqrt_le_sqrt h2),
        by
        have hl1 : l m ≤ ellUpperOn T v₀ r x pL qL C νFloor m := by
          rw [ellUpperOn_apply]
          exact le_slotEllUpperOn_of_isRadialDistFlow zero_lt_one hr_pos hx_pos hpq0 hν hrad m
        exact (Real.sqrt_le_sqrt hl1).trans (hiHat_cert m)⟩)
  exact ⟨hnom, ⟨PNom, QNom, νNom, lNom, hνNom_floor, hradNom, hsafeNom⟩, hpost,
    fun m ↦ ⟨hvHat_cert m, hiHat_cert m⟩, hb_nn, hsing, hpack, hsafe_slots⟩

end Papers.arxiv_2307_12277
