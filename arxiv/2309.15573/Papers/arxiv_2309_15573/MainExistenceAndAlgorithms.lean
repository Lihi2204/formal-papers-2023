module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.SectionAreaFormula

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuity, Global Maximum Existence, and Algorithm 2 Disproof (`arXiv:2309.15573v1`)

Formalization of `lemma:Exstance_Max`, global existence for `prob:Max_Inter_Prob`, the repaired
finite breakpoint-cell reduction, the refutation and repair of `Case 1` (`archive.tex:1604-1605`),
and the concrete refutation of `Alg:Max_Inter_Dir_theta` and Theorem 3 (`archive.tex:1539-1616`) of
*The Maximum Cover with Rotating Field of View* (`arXiv:2309.15573v1`), proved under standard Lean
axioms:

* **Continuity and global maximum existence (`lemma:Exstance_Max`, `prob:Max_Inter_Prob`)**:
  `continuous_interArea`, `exists_max_on_lmrDomain`, `exists_max_on_lmrDomain_forall`,
  `exists_maxIntersectionDirection`, and `repaired_maxIntersection_cell_reduction`.
* **Refutation and repair of Theorem 3 Case 1 (`archive.tex:1604-1605`)**:
  `case1_condition_impossible` (proving `φ < θ_Q - θ₁` always), `case1_theta1_zero_area` (proving
  `interArea = 0` at `θ₁`), and `case1_repaired_containment` (proving full containment and global
  optimality at `θ₀ + ang[0]` whenever `ang.last - ang[0] ≤ φ < π`).
* **Disproof of `Alg:Max_Inter_Dir_theta` and Theorem 3 (`archive.tex:1539-1570`)**:
  `paperAlgMaxInterDirTheta`, `paperAlgMaxInterDirTheta_mem_last_cell`, and
  `paperAlgMaxInterDirTheta_pentagon_disproof` showing line 8 (`max(local_max_i)`) always returns
  a direction in the final cell `[θ_{Q-1}, θ_Q]` with intersection area `≤ 4` while `θ = π / 4`
  achieves area `≥ 5`.
* **Joint non-vacuity (`standing_hypotheses_nonvacuous`)**: simultaneous realization of all
  standing convexity, exterior-center, sector-aperture, LMR-domain, and positive-optimum hypotheses
  on `pentagon` (`C = 0`, `φ = arctan (1 / 2)`).

## Main declarations

* `continuous_interArea`, `exists_max_on_lmrDomain`, `exists_max_on_lmrDomain_forall`,
  `exists_maxIntersectionDirection`, `repaired_maxIntersection_cell_reduction`.
* `case1_condition_impossible`, `case1_theta1_zero_area`, `case1_repaired_containment`.
* `paperAlgMaxInterDirTheta`, `paperAlgMaxInterDirTheta_def`,
  `paperAlgMaxInterDirTheta_mem_last_cell`, `paperAlgMaxInterDirTheta_pentagon_disproof`.
* `standing_hypotheses_nonvacuous`, `theorInterTwoSectors_false`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 2 (`prob:Max_Inter_Prob`, L308-311) & Section 5 (`lemma:Exstance_Max`, L1582-1592):
    `continuous_interArea`, `exists_max_on_lmrDomain`, `exists_max_on_lmrDomain_forall`,
    `exists_maxIntersectionDirection`, `repaired_maxIntersection_cell_reduction`.
  - Section 3.1 (`Theor:Inter_Two_Sectors`, L935-939): `theorInterTwoSectors_false`.
  - Section 5 (`Case 1`, L1604-1605): `case1_condition_impossible`, `case1_theta1_zero_area`,
    `case1_repaired_containment`.
  - Section 5 (`Alg:Max_Inter_Dir_theta` & Theorem 3, L1539-1616): `paperAlgMaxInterDirTheta`,
    `paperAlgMaxInterDirTheta_mem_last_cell`, `paperAlgMaxInterDirTheta_pentagon_disproof`.

## Formalization Notes

* Theorem 3 Case 1 (`archive.tex:1604-1605`) tests `φ > θ_Q - θ₁`, which is impossible since
  `θ_Q - θ₁ = (ψ_max - ψ_min) + φ > φ`, and returns `θ₁`, where `interArea = 0`.
* `Alg:Max_Inter_Dir_theta` (`archive.tex:1558`) computes `θ_max = max(local_max_i)` instead of
  `argmax f(local_max_i)`, forcing the returned angle into `[θ_{Q-1}, θ_Q]` and missing global
  maxima by a fixed constant gap on `pentagon` (`C = 0`, `φ = arctan (1 / 2)`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set Filter
open scoped Real EuclideanGeometry Topology

/-! ### Section 1: Continuity and Global Maximum Existence (`lemma:Exstance_Max`) -/

section ContinuityAndExistence

private lemma continuous_areaForm_unitDir_left (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ stdPlaneOrientation.areaForm (unitDir θ) v) := by
  have heq : (fun θ : ℝ ↦ stdPlaneOrientation.areaForm (unitDir θ) v) =
      fun θ ↦ Real.cos θ * v 1 - Real.sin θ * v 0 := by
    funext θ
    rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one]
  rw [heq]
  exact (Real.continuous_cos.mul continuous_const).sub
    (Real.continuous_sin.mul continuous_const)

private lemma continuous_areaForm_unitDir_right (v : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    Continuous (fun θ : ℝ ↦ stdPlaneOrientation.areaForm v (unitDir (θ + φ))) := by
  have heq : (fun θ : ℝ ↦ stdPlaneOrientation.areaForm v (unitDir (θ + φ))) =
      fun θ ↦ v 0 * Real.sin (θ + φ) - v 1 * Real.cos (θ + φ) := by
    funext θ
    rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one]
  rw [heq]
  exact (continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))).sub
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.add continuous_const)))

/-- `interArea P C · φ` is continuous on `ℝ` for every measurable set `P` of finite planar
Lebesgue measure and every aperture `0 < φ < π`. -/
theorem continuous_interArea_of_finite {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hPm : MeasurableSet P) (hPfin : volume P < ⊤) (C : EuclideanSpace ℝ (Fin 2))
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    Continuous (fun θ : ℝ ↦ interArea P C θ φ) := by
  rw [continuous_iff_seqContinuous]
  intro u θ hu
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ (P ∩ openSector C (u k) φ).indicator (fun _ ↦ (1 : ℝ)) x
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (P ∩ openSector C θ φ).indicator (fun _ ↦ (1 : ℝ))
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := P.indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦
    (measurable_const.indicator
      (hPm.inter (measurableSet_openSector C hφ0 hφπ))).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hPm).mpr (integrableOn_const (hs := hPfin.ne))
  have h_bound : ∀ k : ℕ, ∀ᵐ x ∂volume, ‖F k x‖ ≤ bound x := fun k ↦ by
    refine ae_of_all volume fun x ↦ ?_
    dsimp only [F, bound]
    by_cases hx : x ∈ P ∩ openSector C (u k) φ
    · simp [hx, hx.1]
    · simp [hx]
      by_cases hxP : x ∈ P <;> simp [hxP]
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
    refine ae_iff.mpr (measure_mono_null ?_
      (volume_closedSector_sdiff_openSector C (θ := θ) hφ0 hφπ))
    intro x hx_not
    by_contra hx_sdiff
    have hx_tend : Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
      by_cases hxP : x ∈ P
      · by_cases hxO : x ∈ openSector C θ φ
        · have ho := (mem_openSector_iff_areaForm hφ0 hφπ).mp hxO
          have h1 : ∀ᶠ k in atTop,
              0 < stdPlaneOrientation.areaForm (unitDir (u k)) (x - C) :=
            ((continuous_areaForm_unitDir_left (x - C)).tendsto θ |>.comp hu).eventually
              (lt_mem_nhds ho.1)
          have h2 : ∀ᶠ k in atTop,
              0 < stdPlaneOrientation.areaForm (x - C) (unitDir (u k + φ)) :=
            ((continuous_areaForm_unitDir_right (x - C) φ).tendsto θ |>.comp hu).eventually
              (lt_mem_nhds ho.2)
          have hev : ∀ᶠ k in atTop, F k x = f x :=
            (h1.and h2).mono fun k ⟨hk1, hk2⟩ ↦ by
              have hmem : x ∈ openSector C (u k) φ :=
                (mem_openSector_iff_areaForm hφ0 hφπ).mpr ⟨hk1, hk2⟩
              simp [F, f, hxP, hxO, hmem]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hxC : x ∉ closedSector C θ φ := fun hc ↦ hx_sdiff ⟨hc, hxO⟩
          have hc := (mem_closedSector_iff_areaForm hφ0 hφπ).not.mp hxC
          push Not at hc
          have hev_not : ∀ᶠ k in atTop, x ∉ openSector C (u k) φ := by
            by_cases h1 : 0 ≤ stdPlaneOrientation.areaForm (unitDir θ) (x - C)
            · have h2 : stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) < 0 := hc h1
              have hlt : ∀ᶠ k in atTop,
                  stdPlaneOrientation.areaForm (x - C) (unitDir (u k + φ)) < 0 :=
                ((continuous_areaForm_unitDir_right (x - C) φ).tendsto θ |>.comp hu).eventually
                  (gt_mem_nhds h2)
              exact hlt.mono fun k hk hmem ↦
                hk.not_gt ((mem_openSector_iff_areaForm hφ0 hφπ).mp hmem).2
            · have h1' : stdPlaneOrientation.areaForm (unitDir θ) (x - C) < 0 := not_le.mp h1
              have hlt : ∀ᶠ k in atTop,
                  stdPlaneOrientation.areaForm (unitDir (u k)) (x - C) < 0 :=
                ((continuous_areaForm_unitDir_left (x - C)).tendsto θ |>.comp hu).eventually
                  (gt_mem_nhds h1')
              exact hlt.mono fun k hk hmem ↦
                hk.not_gt ((mem_openSector_iff_areaForm hφ0 hφπ).mp hmem).1
          have hev : ∀ᶠ k in atTop, F k x = f x :=
            hev_not.mono fun k hk ↦ by simp [F, f, hxO, hk]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ k, F k x = f x := fun k ↦ by simp [F, f, hxP]
        simp [hev]
    exact hx_not hx_tend
  have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
    bound hF_meas hbound_int h_bound h_lim
  have hF_int : ∀ k : ℕ, ∫ x, F k x ∂volume = interArea P C (u k) φ := fun k ↦ by
    rw [interArea_def]
    exact MeasureTheory.integral_indicator_one (hPm.inter (measurableSet_openSector C hφ0 hφπ))
  have hf_int : ∫ x, f x ∂volume = interArea P C θ φ := by
    rw [interArea_def]
    exact MeasureTheory.integral_indicator_one (hPm.inter (measurableSet_openSector C hφ0 hφπ))
  dsimp only [Function.comp_def]
  simpa only [hF_int, hf_int] using ht

/-- `fun θ ↦ interArea (poly.hull ℝ) C θ φ` is continuous on `ℝ` for `0 < φ < π`. -/
theorem continuous_interArea {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    Continuous (fun θ : ℝ ↦ interArea (poly.hull ℝ) C θ φ) :=
  continuous_interArea_of_finite poly.isCompact_hull.isClosed.measurableSet
    poly.isCompact_hull.measure_lt_top C hφ0 hφπ

/-- **Global maximum on `𝒟_G` (`lemma:Exstance_Max`, `archive.tex:1582-1592`)**: for `0 < φ < π`,
`interArea (poly.hull ℝ) C · φ` attains a maximum on `lmrDomain poly C hconv hC φ`. -/
theorem exists_max_on_lmrDomain {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    ∃ θ_star ∈ lmrDomain poly C hconv hC φ,
      IsMaxOn (fun θ : ℝ ↦ interArea (poly.hull ℝ) C θ φ) (lmrDomain poly C hconv hC φ) θ_star :=
  (isCompact_lmrDomain poly C hconv hC φ).exists_isMaxOn
    (nonempty_lmrDomain poly C hconv hC hφ0)
    (continuous_interArea poly C hφ0 hφπ).continuousOn

/-- Any maximizer on `lmrDomain poly C hconv hC φ` maximizes `interArea (poly.hull ℝ) C · φ`
over all `θ : ℝ`. -/
theorem exists_max_on_lmrDomain_forall {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    ∃ θ_star ∈ lmrDomain poly C hconv hC φ,
      ∀ θ : ℝ, interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ_star φ := by
  obtain ⟨θ_star, hmem, hmax⟩ := exists_max_on_lmrDomain poly C hconv hC hφ0 hφπ
  refine ⟨θ_star, hmem, fun θ ↦ ?_⟩
  by_cases hne : (poly.hull ℝ ∩ openSector C θ φ).Nonempty
  · obtain ⟨k, _, hk_mem⟩ :=
      exists_zsmul_two_pi_mem_lmrDomain_of_nonempty poly C hconv hC hφ0 hφπ hne
    rw [← interArea_add_zsmul_two_pi (poly.hull ℝ) C θ φ k]
    exact hmax hk_mem
  · have hemp : poly.hull ℝ ∩ openSector C θ φ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [interArea_def, hemp, measureReal_empty]
    exact interArea_nonneg (poly.hull ℝ) C θ_star φ

/-- **Global maximum existence for Problem 1 (`prob:Max_Inter_Prob`, `archive.tex:308-311`)**:
for any polygon `poly`, center `C`, and `0 < φ < π`, there exists
`θ_star ∈ [0, 2π]` satisfying `IsMaxIntersectionDirection poly C φ θ_star`. -/
theorem exists_maxIntersectionDirection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    ∃ θ_star : ℝ, IsMaxIntersectionDirection poly C φ θ_star := by
  obtain ⟨θ_star, hmem, hmax⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * π))).exists_isMaxOn
      ⟨0, left_mem_Icc.mpr (by positivity)⟩
      (continuous_interArea poly C hφ0 hφπ).continuousOn
  exact ⟨θ_star, isMaxIntersectionDirection_iff.mpr ⟨hmem, fun θ hθ ↦ hmax hθ⟩⟩

/-- **Repaired finite breakpoint-cell reduction (`archive.tex:1573-1596`)**: `lmrDomain` equals
the union of the `b.length - 1 ≤ 2n` closed breakpoint cells `Icc b[a] b[a + 1]`, and global
maximization over all `θ : ℝ` reduces to maximizing over those finitely many closed cells
(on each open interior `Ioo b[a] b[a + 1]`, `eq_Func_whole_analytical` holds). -/
theorem repaired_maxIntersection_cell_reduction {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    let b := sortedLMRBreakpoints poly C hconv hC φ
    b.length ≤ 2 * n ∧
      lmrDomain poly C hconv hC φ =
        ⋃ a : Fin (b.length - 1),
          Icc (b[a.1]'(lt_of_lt_of_le a.isLt (Nat.sub_le _ 1)))
            (b[a.1 + 1]'(Nat.add_lt_of_lt_sub a.isLt)) ∧
      ∃ a : Fin (b.length - 1), ∃ θ_star ∈
          Icc (b[a.1]'(lt_of_lt_of_le a.isLt (Nat.sub_le _ 1)))
            (b[a.1 + 1]'(Nat.add_lt_of_lt_sub a.isLt)),
        ∀ θ : ℝ, interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ_star φ := by
  intro b
  have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
  have hslt : b.SortedLT := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  have hcov : lmrDomain poly C hconv hC φ =
      ⋃ a : Fin (b.length - 1),
        Icc (b[a.1]'(lt_of_lt_of_le a.isLt (Nat.sub_le _ 1)))
          (b[a.1 + 1]'(Nat.add_lt_of_lt_sub a.isLt)) := by
    rw [lmrDomain_eq_Icc_endpoints poly C hconv hC hφ0]
    ext θ
    simp only [mem_Icc, mem_iUnion]
    constructor
    · rintro ⟨hlo, hhi⟩
      by_cases htop : θ = b[b.length - 1]'(by omega)
      · refine ⟨⟨b.length - 2, by omega⟩, ?_⟩
        have hle := (hslt.getElem_le_getElem_iff (hi := by omega) (hj := by omega)).mpr
          (show b.length - 2 ≤ b.length - 1 by omega)
        have hidx : (b.length - 2) + 1 = b.length - 1 := by omega
        refine ⟨by rw [htop]; exact hle, ?_⟩
        simpa [hidx] using htop.le
      · have hlt_top : θ < b[b.length - 1]'(by omega) := lt_of_le_of_ne hhi htop
        let S_hi : Finset (Fin b.length) :=
          Finset.univ.filter fun k : Fin b.length ↦ θ < b[k.1]'k.isLt
        have hS_ne : S_hi.Nonempty := ⟨⟨b.length - 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt_top⟩⟩
        let k := S_hi.min' hS_ne
        have hk_mem : k ∈ S_hi := Finset.min'_mem S_hi hS_ne
        have hk_lt : θ < b[k.1]'k.isLt := (Finset.mem_filter.mp hk_mem).2
        have hk_pos : 0 < k.1 := by
          by_contra h0
          have hk0 : k.1 = 0 := by omega
          have : b[k.1]'k.isLt = b[0]'(by omega) := by congr 1
          linarith
        refine ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩
        · by_contra hgt
          have hlt' : θ < b[k.1 - 1]'(by omega) := not_le.mp hgt
          have hmem' : (⟨k.1 - 1, by omega⟩ : Fin b.length) ∈ S_hi :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
          have := S_hi.min'_le _ hmem'
          exact absurd this (by simp [Fin.le_def]; omega)
        · have hidx : (k.1 - 1) + 1 = k.1 := by omega
          simpa [hidx] using hk_lt.le
    · rintro ⟨a, ha_lo, ha_hi⟩
      have h0a := (hslt.getElem_le_getElem_iff (hi := by omega)
        (hj := lt_of_lt_of_le a.isLt (Nat.sub_le _ 1))).mpr (Nat.zero_le a.1)
      have hal := (hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub a.isLt)
        (hj := by omega)).mpr (Nat.le_sub_one_of_lt (Nat.add_lt_of_lt_sub a.isLt))
      exact ⟨h0a.trans ha_lo, ha_hi.trans hal⟩
  obtain ⟨θ_star, hmem, hmax⟩ := exists_max_on_lmrDomain_forall poly C hconv hC hφ0 hφπ
  rw [hcov, mem_iUnion] at hmem
  obtain ⟨a, ha_mem⟩ := hmem
  exact ⟨sortedLMRBreakpoints_length_le poly C hconv hC φ, hcov, a, θ_star, ha_mem, hmax⟩

end ContinuityAndExistence

/-! ### Section 2: Refutation and Repair of Theorem 3 Case 1 (`archive.tex:1604-1605`) -/

section CaseOneDisproofAndRepair

/-- **Disproof of Theorem 3 Case 1 (`archive.tex:1604-1605`)**: the paper's containment test
`φ > θ_Q - θ₁` is impossible for every strictly positively convex polygon when `0 < φ`, because
`θ_Q - θ₁ = (ang.last - ang[0]) + φ > φ`. -/
theorem case1_condition_impossible {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) :
    let b := sortedLMRBreakpoints poly C hconv hC φ
    have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
    φ < b[b.length - 1]'(by omega) - b[0]'(by omega) := by
  intro b h2
  have h2a := two_le_sortedVertexAngles_length poly C hconv hC
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  have h_ang : (sortedVertexAngles poly C hconv hC)[0]'(by omega) <
      (sortedVertexAngles poly C hconv hC)[
        (sortedVertexAngles poly C hconv hC).length - 1]'(by omega) :=
    (hslt.getElem_lt_getElem_iff (hi := by omega) (hj := by omega)).mpr (by omega)
  have hdom : Icc (b[0]'(by omega)) (b[b.length - 1]'(by omega)) =
      Icc (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ)
        (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[
            (sortedVertexAngles poly C hconv hC).length - 1]'(by omega)) := by
    rw [← lmrDomain_eq_Icc_endpoints poly C hconv hC hφ0,
      lmrDomain_eq_Icc_min_max poly C hconv hC hφ0]
  have hslt_b : b.SortedLT := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  have hle : b[0]'(by omega) ≤ b[b.length - 1]'(by omega) :=
    (hslt_b.getElem_le_getElem_iff (hi := by omega) (hj := by omega)).mpr (by omega)
  have h1 : b[0]'(by omega) = exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ := by
    have := congrArg sInf hdom
    rwa [csInf_Icc hle, csInf_Icc (by linarith)] at this
  have h2' : b[b.length - 1]'(by omega) = exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[
        (sortedVertexAngles poly C hconv hC).length - 1]'(by omega) := by
    have := congrArg sSup hdom
    rwa [csSup_Icc hle, csSup_Icc (by linarith)] at this
  linarith

/-- **Disproof of Theorem 3 Case 1 return value `θ₁` (`archive.tex:1605`)**: at the left domain
endpoint `θ₁ = b[0]`, the open sector does not meet `poly.hull ℝ`, so `interArea = 0`. -/
theorem case1_theta1_zero_area {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    let b := sortedLMRBreakpoints poly C hconv hC φ
    have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
    interArea (poly.hull ℝ) C (b[0]'(by omega)) φ = 0 := by
  intro b h2
  have h2a := two_le_sortedVertexAngles_length poly C hconv hC
  have hdom : Icc (b[0]'(by omega)) (b[b.length - 1]'(by omega)) =
      Icc (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ)
        (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[
            (sortedVertexAngles poly C hconv hC).length - 1]'(by omega)) := by
    rw [← lmrDomain_eq_Icc_endpoints poly C hconv hC hφ0,
      lmrDomain_eq_Icc_min_max poly C hconv hC hφ0]
  have hslt_b : b.SortedLT := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  have hle : b[0]'(by omega) ≤ b[b.length - 1]'(by omega) :=
    (hslt_b.getElem_le_getElem_iff (hi := by omega) (hj := by omega)).mpr (by omega)
  have h_ang : (sortedVertexAngles poly C hconv hC)[0]'(by omega) <
      (sortedVertexAngles poly C hconv hC)[
        (sortedVertexAngles poly C hconv hC).length - 1]'(by omega) :=
    ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_lt_getElem_iff
      (hi := by omega) (hj := by omega)).mpr (by omega)
  have hb0 : b[0]'(by omega) = exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ := by
    have := congrArg sInf hdom
    rwa [csInf_Icc hle, csInf_Icc (by linarith [h_ang])] at this
  have hmem_dom : b[0]'(by omega) ∈ lmrDomain poly C hconv hC φ := by
    rw [lmrDomain_eq_Icc_endpoints poly C hconv hC hφ0]
    exact left_mem_Icc.mpr hle
  have hθI : b[0]'(by omega) ∈
      Ioo (exteriorRefAngle poly C hconv hC - π) (exteriorRefAngle poly C hconv hC + π) :=
    lmrDomain_subset_Ioo_pi poly C hconv hC hφ0 hφπ hmem_dom
  have hemp : poly.hull ℝ ∩ openSector C (b[0]'(by omega)) φ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxH, hxO⟩ ↦ by
      have ho := (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθI
        hxH).mp hxO
      have hccw := (ccwAngle_hull_mem_Icc_first_last poly C hconv hC hxH).1
      rw [hb0] at ho
      linarith [ho.2, hccw]
  rw [interArea_def, hemp, measureReal_empty]

/-- **Sharp repair of Theorem 3 Case 1**: when the angular span of `poly` from `C` fits inside `φ`
(`ang.last - ang[0] ≤ φ` and `φ < π`), the direction `θ' = θ₀ + ang[0]` satisfies
`sectorContainsPolygon poly C θ' φ` and achieves the global maximum `volume.real (poly.hull ℝ)`. -/
theorem case1_repaired_containment {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφπ : φ < π)
    (hspan :
      (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length - 1]'(by
        have := two_le_sortedVertexAngles_length poly C hconv hC; omega) -
      (sortedVertexAngles poly C hconv hC)[0]'(by
        have := two_le_sortedVertexAngles_length poly C hconv hC; omega) ≤ φ) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let ang := sortedVertexAngles poly C hconv hC
    let θ' := θ₀ + ang[0]'(by
      have : 2 ≤ ang.length := two_le_sortedVertexAngles_length poly C hconv hC; omega)
    0 < φ ∧ sectorContainsPolygon poly C θ' φ ∧
      interArea (poly.hull ℝ) C θ' φ = volume.real (poly.hull ℝ) ∧
      ∀ θ : ℝ, interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ' φ := by
  intro θ₀ ang θ'
  have h2a : 2 ≤ ang.length := two_le_sortedVertexAngles_length poly C hconv hC
  have hslt_ang : ang.SortedLT := sortedLT_sortedVertexAngles poly C hconv hC
  have h_ang : ang[0]'(by omega) < ang[ang.length - 1]'(by omega) :=
    (hslt_ang.getElem_lt_getElem_iff (hi := by omega) (hj := by omega)).mpr (by omega)
  have hφ0 : 0 < φ := by linarith
  have hm0 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := ang) (n := 0) (by omega))
  have hml := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := ang) (n := ang.length - 1) (by omega))
  have hsub : sectorContainsPolygon poly C θ' φ := by
    rw [sectorContainsPolygon_iff]
    intro x hxH
    have hx_ne := ne_of_mem_hull hC hxH
    have hnorm : 0 < ‖x - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    have hccw := ccwAngle_hull_mem_Icc_first_last poly C hconv hC hxH
    let ψ := ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
    have hvec : x - C = ‖x - C‖ • unitDir (θ₀ + ψ) := sub_eq_norm_smul_unitDir C x θ₀
    rw [mem_closedSector_iff_areaForm hφ0 hφπ]
    refine ⟨?_, ?_⟩
    · rw [hvec, map_smul, areaForm_unitDir_unitDir, smul_eq_mul]
      have h1 : 0 ≤ Real.sin ((θ₀ + ψ) - θ') :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ']; linarith [hccw.1])
          (by dsimp [θ']; linarith [hccw.2, hml.2, hm0.1])
      exact mul_nonneg hnorm.le h1
    · rw [hvec, map_smul, LinearMap.smul_apply, areaForm_unitDir_unitDir, smul_eq_mul]
      have h2 : 0 ≤ Real.sin ((θ' + φ) - (θ₀ + ψ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ']; linarith [hccw.2, hspan])
          (by dsimp [θ']; linarith [hccw.1, hφπ])
      exact mul_nonneg hnorm.le h2
  have heq : interArea (poly.hull ℝ) C θ' φ = volume.real (poly.hull ℝ) :=
    interArea_eq_measureReal_of_subset hφ0 hφπ (sectorContainsPolygon_iff.mp hsub)
  refine ⟨hφ0, hsub, heq, fun θ ↦ ?_⟩
  rw [heq]
  exact interArea_le_measureReal poly.isCompact_hull.measure_lt_top.ne C θ φ

end CaseOneDisproofAndRepair

/-! ### Section 3: Disproof of `Alg:Max_Inter_Dir_theta` and Theorem 3 (`archive.tex:1539-1616`) -/

section AlgMaxInterDirDisproof

/-- Literal angle-selection output of `Alg:Max_Inter_Dir_theta` (`archive.tex:1553-1559`): given
step offsets `r i ∈ [0, θ_{i+1} - θ_i]`, line 8 sets `θ_max = max (θ_i + r_i)`. -/
noncomputable def paperAlgMaxInterDirTheta {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {φ : ℝ} (hφ0 : 0 < φ)
    (r : Fin ((sortedLMRBreakpoints poly C hconv hC φ).length - 1) → ℝ) : ℝ :=
  let b := sortedLMRBreakpoints poly C hconv hC φ
  have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
  have hne : (Finset.univ : Finset (Fin (b.length - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  Finset.sup' Finset.univ hne fun i ↦
    b[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) + r i

/-- Definitional unfolding of `paperAlgMaxInterDirTheta`. -/
theorem paperAlgMaxInterDirTheta_def {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {φ : ℝ} (hφ0 : 0 < φ)
    (r : Fin ((sortedLMRBreakpoints poly C hconv hC φ).length - 1) → ℝ) :
    paperAlgMaxInterDirTheta poly C hconv hC hφ0 r =
      let b := sortedLMRBreakpoints poly C hconv hC φ
      Finset.sup' (Finset.univ : Finset (Fin (b.length - 1)))
        ⟨⟨0, by
            have : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
            omega⟩,
          Finset.mem_univ _⟩
        fun i ↦ b[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) + r i := by rfl

/-- Regardless of how per-cell offsets `r i ∈ [0, θ_{i+1} - θ_i]` are computed, line 8 of
`Alg:Max_Inter_Dir_theta` (`θ_max = max(local_max_i)`) always forces the output into the final
cell `[θ_{Q-1}, θ_Q]`. -/
theorem paperAlgMaxInterDirTheta_mem_last_cell {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {φ : ℝ} (hφ0 : 0 < φ)
    {r : Fin ((sortedLMRBreakpoints poly C hconv hC φ).length - 1) → ℝ}
    (hr : ∀ i : Fin ((sortedLMRBreakpoints poly C hconv hC φ).length - 1),
      let b := sortedLMRBreakpoints poly C hconv hC φ
      r i ∈ Icc 0 (b[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        b[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))) :
    let b := sortedLMRBreakpoints poly C hconv hC φ
    have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
    paperAlgMaxInterDirTheta poly C hconv hC hφ0 r ∈
      Icc (b[b.length - 2]'(by omega)) (b[b.length - 1]'(by omega)) := by
  intro b h2
  have hslt : b.SortedLT := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  let i_last : Fin (b.length - 1) := ⟨b.length - 2, by omega⟩
  rw [paperAlgMaxInterDirTheta_def]
  constructor
  · have h_lo : b[i_last.1]'(lt_of_lt_of_le i_last.isLt (Nat.sub_le _ 1)) ≤
        b[i_last.1]'(lt_of_lt_of_le i_last.isLt (Nat.sub_le _ 1)) + r i_last :=
      le_add_of_nonneg_right (hr i_last).1
    have h_sup : b[i_last.1]'(lt_of_lt_of_le i_last.isLt (Nat.sub_le _ 1)) + r i_last ≤
        Finset.sup' (Finset.univ : Finset (Fin (b.length - 1))) _ _ :=
      Finset.le_sup' (f := fun i : Fin (b.length - 1) ↦
        b[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) + r i) (Finset.mem_univ i_last)
    exact h_lo.trans h_sup
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h1 : b[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) + r i ≤
        b[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) := by linarith [(hr i).2]
    have h2' : b[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ≤ b[b.length - 1]'(by omega) :=
      (hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub i.isLt) (hj := by omega)).mpr
        (Nat.le_sub_one_of_lt (Nat.add_lt_of_lt_sub i.isLt))
    exact h1.trans h2'

private noncomputable abbrev pentRefAngle : ℝ :=
  exteriorRefAngle pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull

private noncomputable abbrev pentPsi0 : ℝ :=
  ccwAngle (planeToComplexL2 (unitDir pentRefAngle)) (planeToComplexL2 (pentagon 0 - 0))

private lemma sin_arctan_one_half :
    Real.sin (Real.arctan (1 / 2)) = (1 / 2) * Real.cos (Real.arctan (1 / 2)) := by
  rw [Real.sin_arctan, Real.cos_arctan]; ring

private lemma cos_pi_div_four_add (α : ℝ) :
    Real.cos (π / 4 + α) = (Real.sqrt 2 / 2) * (Real.cos α - Real.sin α) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private lemma sin_pi_div_four_add (α : ℝ) :
    Real.sin (π / 4 + α) = (Real.sqrt 2 / 2) * (Real.cos α + Real.sin α) := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring

private lemma arctan_five_sub_half_lt_arctan_four :
    Real.arctan 5 - Real.arctan (1 / 2) < Real.arctan 4 := by
  have h4 := Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 4)
  have h12 := Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)
  have h4' := Real.arctan_lt_pi_div_two 4
  have h12' := Real.arctan_lt_pi_div_two (1 / 2)
  have hcos : Real.cos (Real.arctan 4 + Real.arctan (1 / 2)) < 0 := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan]
    have hsq : 0 < Real.sqrt (1 + 4 ^ 2) * Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := by positivity
    rw [show 1 / Real.sqrt (1 + 4 ^ 2) * (1 / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) -
        4 / Real.sqrt (1 + 4 ^ 2) * ((1 / 2 : ℝ) / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) =
        (-1 : ℝ) / (Real.sqrt (1 + 4 ^ 2) * Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) by ring]
    exact div_neg_of_neg_of_pos (by norm_num) hsq
  have hpi2 : π / 2 < Real.arctan 4 + Real.arctan (1 / 2) := by
    by_contra hle
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, not_lt.mp hle⟩
    linarith
  linarith [Real.arctan_lt_pi_div_two 5]

private lemma ccwAngle_pentagon_formula {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ pentagon.hull ℝ) :
    ccwAngle (planeToComplexL2 (unitDir pentRefAngle)) (planeToComplexL2 (x - 0)) =
      pentPsi0 + Real.arctan (x 1 / x 0) := by
  set u₀ := planeToComplexL2 (unitDir pentRefAngle)
  set v₀ := planeToComplexL2 (pentagon 0 - 0)
  set vx := planeToComplexL2 (x - 0)
  have hb := pentagon_hull_bounds hx
  have hx0 : 0 < x 0 := by linarith
  set σ := Real.arctan (x 1 / x 0)
  have hcσ := Real.cos_arctan_pos (x 1 / x 0)
  have hsσ : Real.sin σ = (x 1 / x 0) * Real.cos σ := by
    dsimp [σ]; rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hx_exp : vx = (x 0 / Real.cos σ) • ((1 : ℂ) * Complex.exp ((σ : ℂ) * Complex.I)) := by
    rw [Complex.real_smul, one_mul]
    refine Complex.ext ?_ ?_ <;>
      simp only [vx, sub_zero, planeToComplexL2_apply, Fin.isValue, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    · exact (div_mul_cancel₀ _ hcσ.ne').symm
    · have hcs : Real.cos σ ≠ 0 := hcσ.ne'
      rw [hsσ]; field_simp [hx0.ne', hcs]
  have hv₀_eq : v₀ = (10 : ℝ) • (1 : ℂ) := Complex.ext (by simp [v₀]) (by simp [v₀])
  have hv₀_ne : v₀ ≠ 0 := by intro h; simp [v₀] at h
  have hvx_ne : vx ≠ 0 := fun h ↦ zero_notMem_pentagon_hull <|
    (norm_eq_zero.mp <| by simpa [vx] using congrArg norm h) ▸ hx
  have hccw0x : ccwAngle v₀ vx = σ := by
    rw [hv₀_eq, ← one_smul ℝ vx, ccwAngle_smul (by norm_num) zero_lt_one, hx_exp]
    exact ccwAngle_smul_mul_exp one_ne_zero (div_pos hx0 hcσ)
      (Real.arctan_nonneg.mpr (div_nonneg hb.2.2.1 hx0.le))
      (by dsimp [σ]; linarith [Real.arctan_lt_pi_div_two (x 1 / x 0), Real.pi_pos])
  rcases eq_or_lt_of_le hb.2.2.1 with hx1_0 | hx1_pos
  · have hsmul : vx = (x 0 / 10) • v₀ :=
      Complex.ext (by simp [vx, v₀]) (by simp [vx, v₀, ← hx1_0])
    rw [show σ = 0 by simp [σ, ← hx1_0], add_zero, hsmul, ← one_smul ℝ u₀]
    exact ccwAngle_smul zero_lt_one (div_pos hx0 (by norm_num)) u₀ v₀
  · have hle : ccwAngle u₀ v₀ ≤ ccwAngle u₀ vx := le_of_not_gt fun hgt ↦ by
      have := ccwAngle_add_ccwAngle (planeToComplexL2_unitDir_ne_zero pentRefAngle)
        hv₀_ne hvx_ne hgt.le
      have := ccwAngle_add_symm hv₀_ne hvx_ne
        (by linarith [hccw0x, Real.arctan_pos.mpr (div_pos hx1_pos hx0)])
      have h0m := ccwAngle_exteriorRefAngle_mem_Ioo pentagon 0 pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull (pentagon.apply_mem_hull ℝ 0)
      linarith [ccwAngle_nonneg u₀ vx, Real.arctan_lt_pi_div_two (x 1 / x 0), h0m.2]
    rw [← ccwAngle_add_ccwAngle (planeToComplexL2_unitDir_ne_zero pentRefAngle)
        hvx_ne hv₀_ne hle, hccw0x]

private lemma unitDir_pentRef_add (α : ℝ) : unitDir (pentRefAngle + pentPsi0 + α) = unitDir α := by
  have hp0 : pentagon 0 - (0 : EuclideanSpace ℝ (Fin 2)) =
      (10 : ℝ) • unitDir (pentRefAngle + pentPsi0) := by
    have hs := sub_eq_norm_smul_unitDir 0 (pentagon 0) pentRefAngle
    have hn : ‖pentagon 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ = 10 := by
      rw [sub_zero, norm_euclideanSpace_fin_two, pentagon_zero]
      simp
    rw [hn] at hs
    exact hs
  have h10 : unitDir (pentRefAngle + pentPsi0) = unitDir 0 := by
    have hdir : (10 : ℝ) • unitDir (pentRefAngle + pentPsi0) = (10 : ℝ) • unitDir 0 := by
      rw [← hp0]; ext i; fin_cases i <;> simp [pentagon_zero]
    exact smul_right_injective _ (by norm_num : (10 : ℝ) ≠ 0) hdir
  have hcos : Real.cos (pentRefAngle + pentPsi0) = 1 := by
    simpa [unitDir_apply_zero] using congrArg (· 0) h10
  have hsin : Real.sin (pentRefAngle + pentPsi0) = 0 := by
    simpa [unitDir_apply_one] using congrArg (· 1) h10
  ext i; fin_cases i
  · simp [unitDir_apply_zero, Real.cos_add, hcos, hsin]
  · simp [unitDir_apply_one, Real.sin_add, hcos, hsin]

private lemma openSector_pentRef_shift (α φ : ℝ) :
    openSector 0 (pentRefAngle + pentPsi0 + α) φ = openSector 0 α φ := by
  ext x
  simp only [mem_openSector_iff]
  rw [unitDir_pentRef_add α, show pentRefAngle + pentPsi0 + α + φ =
      pentRefAngle + pentPsi0 + (α + φ) by ring, unitDir_pentRef_add (α + φ)]

private lemma pentagon_last_cell_endpoints :
    let b := sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
      zero_notMem_pentagon_hull (Real.arctan (1 / 2))
    have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length pentagon 0
      pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull (Real.arctan_pos.mpr (by norm_num))
    b[b.length - 2]'(by omega) = pentRefAngle + pentPsi0 + Real.arctan 4 ∧
      b[b.length - 1]'(by omega) = pentRefAngle + pentPsi0 + Real.arctan 5 := by
  intro b h2
  have hslt : b.SortedLT := sortedLT_sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull (Real.arctan (1 / 2))
  have h4_mem : pentRefAngle + pentPsi0 + Real.arctan 4 ∈ b := by
    rw [mem_sortedLMRBreakpoints_iff]
    refine ⟨3, Or.inl ?_⟩
    rw [ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ 3)]
    simp [pentagon_three]; norm_num; ring
  have h5_mem : pentRefAngle + pentPsi0 + Real.arctan 5 ∈ b := by
    rw [mem_sortedLMRBreakpoints_iff]
    refine ⟨4, Or.inl ?_⟩
    rw [ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ 4)]
    simp [pentagon_four]; ring
  have hmem_cases : ∀ y ∈ b, y = pentRefAngle + pentPsi0 + Real.arctan 5 ∨
      y ≤ pentRefAngle + pentPsi0 + Real.arctan 4 := fun y hy ↦ by
    obtain ⟨k, hk | hk⟩ := mem_sortedLMRBreakpoints_iff.mp hy
    · rw [hk, ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ k)]
      dsimp only [pentRefAngle]
      fin_cases k
      · right; simp [pentagon_zero, add_assoc]
      · right; simp [pentagon_one, add_assoc]; norm_num
      · right
        simp only [Fin.reduceFinMk, pentagon_two, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, div_self, add_assoc, add_le_add_iff_left]
        exact (Real.arctan_strictMono (by norm_num : (1 : ℝ) < 4)).le
      · right; simp [pentagon_three, add_assoc]; norm_num
      · left; simp [pentagon_four, add_assoc]
    · rw [hk, ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ k)]
      right
      have harctan_le : Real.arctan ((pentagon k) 1 / (pentagon k) 0) ≤ Real.arctan 5 := by
        fin_cases k
        · simp [pentagon_zero]
        · simp [pentagon_one]; norm_num
        · simp only [Fin.isValue, Fin.reduceFinMk, pentagon_two, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, div_self]
          exact (Real.arctan_strictMono (by norm_num : (1 : ℝ) < 5)).le
        · simp [pentagon_three]; norm_num
        · simp [pentagon_four]
      dsimp only [pentRefAngle] at *
      linarith [arctan_five_sub_half_lt_arctan_four]
  have hlt45 : pentRefAngle + pentPsi0 + Real.arctan 4 < pentRefAngle + pentPsi0 + Real.arctan 5 :=
    by linarith [Real.arctan_strictMono (by norm_num : (4 : ℝ) < 5)]
  have hb_top : b[b.length - 1]'(by omega) = pentRefAngle + pentPsi0 + Real.arctan 5 := by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h5_mem
    have hle_j := (hslt.getElem_le_getElem_iff (hi := hj) (hj := by omega)).mpr
      (Nat.le_sub_one_of_lt hj)
    rcases hmem_cases _ (List.getElem_mem (l := b) (n := b.length - 1) (by omega)) with h5 | h4
    · exact h5
    · change b[j]'hj = _ at hj_eq; rw [hj_eq] at hle_j; linarith
  have hb_prev : b[b.length - 2]'(by omega) = pentRefAngle + pentPsi0 + Real.arctan 4 := by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h4_mem
    have hlt_j : b[j]'hj < b[b.length - 1]'(by omega) := by
      change b[j]'hj = _ at hj_eq; rw [hj_eq, hb_top]; exact hlt45
    have hj_lt : j < b.length - 1 :=
      (hslt.getElem_lt_getElem_iff (hi := hj) (hj := by omega)).mp hlt_j
    have hle_j := (hslt.getElem_le_getElem_iff (i := j) (j := b.length - 2)
      (hi := hj) (hj := by omega)).mpr (by omega)
    have hlt_top := (hslt.getElem_lt_getElem_iff (hi := by omega) (hj := by omega)).mpr
      (show b.length - 2 < b.length - 1 by omega)
    rcases hmem_cases _ (List.getElem_mem (l := b) (n := b.length - 2) (by omega)) with h5 | h4
    · rw [h5, hb_top] at hlt_top; linarith
    · change b[j]'hj = _ at hj_eq; rw [hj_eq] at hle_j; exact le_antisymm h4 hle_j
  exact ⟨hb_prev, hb_top⟩

private lemma measureReal_euclideanBox (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    volume.real {x : EuclideanSpace ℝ (Fin 2) |
        x₀ ≤ x 0 ∧ x 0 ≤ x₁ ∧ y₀ ≤ x 1 ∧ x 1 ≤ y₁} =
      (x₁ - x₀) * (y₁ - y₀) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let a : Fin 2 → ℝ := ![x₀, y₀]
  let b : Fin 2 → ℝ := ![x₁, y₁]
  have hab : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b, hx, hy]
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x₀ ≤ x 0 ∧ x 0 ≤ x₁ ∧ y₀ ≤ x 1 ∧ x 1 ≤ y₁} =
      e ⁻¹' Icc a b := by
    ext x
    simp only [mem_preimage, mem_Icc, Set.mem_ofPred_eq, Pi.le_def, e]
    constructor
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [a, b, hx0, hx1, hy0, hy1]
    · rintro ⟨hlo, hhi⟩
      have h0l := hlo 0; have h0h := hhi 0
      have h1l := hlo 1; have h1h := hhi 1
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
        MeasurableEquiv.coe_toLp_symm] at h0l h0h h1l h1h
      exact ⟨h0l, h0h, h1l, h1h⟩
  rw [hpre, measureReal_def, hmp.measure_preimage_emb e.measurableEmbedding,
    Real.volume_Icc_pi_toReal hab, Fin.prod_univ_two]
  simp [a, b]

/-- **Disproof of `Alg:Max_Inter_Dir_theta` and Theorem 3 (`archive.tex:1539-1570`) on
`pentagon`**: for `C = 0` and `φ = arctan (1 / 2)` (`0 < φ < π`), every choice of per-cell offsets
`r i ∈ [0, θ_{i+1} - θ_i]` makes `θ_max = paperAlgMaxInterDirTheta pentagon 0 ... r` fall into the
last cell `[θ_{Q-1}, θ_Q]`, yielding intersection area `≤ 4`, whereas `θ' = π / 4` achieves
intersection area `≥ 5`. Thus `interArea ... θ_opt φ - interArea ... θ_max φ ≥ 1`, refuting any
approximation accuracy `< 1` (`|apx - opt| < 10^{-ε}` for `ε > 1`). -/
theorem paperAlgMaxInterDirTheta_pentagon_disproof :
    let φ : ℝ := Real.arctan (1 / 2)
    0 < φ ∧ φ < π ∧
      ∃ θ_opt : ℝ, IsMaxIntersectionDirection pentagon 0 φ θ_opt ∧
        5 ≤ interArea (pentagon.hull ℝ) 0 θ_opt φ ∧
        ∀ r : Fin ((sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
            zero_notMem_pentagon_hull φ).length - 1) → ℝ,
          (∀ i : Fin ((sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
              zero_notMem_pentagon_hull φ).length - 1),
            r i ∈ Icc (0 : ℝ) ((sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
                zero_notMem_pentagon_hull φ)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
              (sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
                zero_notMem_pentagon_hull φ)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))) →
          let θ_alg := paperAlgMaxInterDirTheta pentagon 0 pentagon_isStrictlyPosConvex
            zero_notMem_pentagon_hull (Real.arctan_pos.mpr (by norm_num)) r
          interArea (pentagon.hull ℝ) 0 θ_alg φ ≤ 4 ∧
            1 ≤ interArea (pentagon.hull ℝ) 0 θ_opt φ - interArea (pentagon.hull ℝ) 0 θ_alg φ := by
  intro φ
  have hφ0 : 0 < φ := Real.arctan_pos.mpr (by norm_num)
  have hφπ : φ < π := (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])
  let box_hi : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 3 ≤ x 0 ∧ x 0 ≤ 11 / 2 ∧ 6 ≤ x 1 ∧ x 1 ≤ 8}
  have hbox_hi_sub : box_hi ⊆ pentagon.hull ℝ ∩ openSector 0 (π / 4) φ := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [pentagon_isStrictlyPosConvex.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter]
      intro e
      rw [mem_closedEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        stdPlaneOrientation_areaForm_apply]
      fin_cases e <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
          show (0 + 1 : Fin 5) = 1 from rfl, show (1 + 1 : Fin 5) = 2 from rfl,
          show (2 + 1 : Fin 5) = 3 from rfl, show (3 + 1 : Fin 5) = 4 from rfl,
          show (4 + 1 : Fin 5) = 0 from rfl,
          pentagon_zero, pentagon_one, pentagon_two, pentagon_three, pentagon_four,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · rw [mem_openSector_iff_areaForm hφ0 hφπ, sub_zero]
      have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
      have hc12 : 0 < Real.cos (Real.arctan (1 / 2)) := Real.cos_arctan_pos (1 / 2)
      refine ⟨?_, ?_⟩
      · rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        nlinarith [hx.2.1, hx.2.2.1]
      · rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
          sin_pi_div_four_add, cos_pi_div_four_add, sin_arctan_one_half]
        have heq : x 0 * (Real.sqrt 2 / 2 * (Real.cos φ + 1 / 2 * Real.cos φ)) -
            x 1 * (Real.sqrt 2 / 2 * (Real.cos φ - 1 / 2 * Real.cos φ)) =
            (Real.sqrt 2 / 4 * Real.cos φ) * (3 * x 0 - x 1) := by ring
        rw [heq]
        exact mul_pos (by dsimp [φ]; positivity) (by linarith [hx.1, hx.2.2.2])
  have h5_le : 5 ≤ interArea (pentagon.hull ℝ) 0 (π / 4) φ := by
    have hvol_box : volume.real box_hi = 5 := by
      dsimp [box_hi]
      rw [measureReal_euclideanBox 3 (11 / 2) 6 8 (by norm_num) (by norm_num)]
      norm_num
    have hfin : volume (pentagon.hull ℝ ∩ openSector 0 (π / 4) φ) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt pentagon.isCompact_hull.measure_lt_top).ne
    rw [← hvol_box, interArea_def]
    exact measureReal_mono hbox_hi_sub hfin
  obtain ⟨θ_opt, hopt⟩ := exists_maxIntersectionDirection pentagon 0 hφ0 hφπ
  have hopt_5 : 5 ≤ interArea (pentagon.hull ℝ) 0 θ_opt φ := by
    have hpi4 : (π / 4 : ℝ) ∈ Icc 0 (2 * π) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact h5_le.trans ((isMaxIntersectionDirection_iff.mp hopt).2 (π / 4) hpi4)
  refine ⟨hφ0, hφπ, θ_opt, hopt, hopt_5, fun r hr ↦ ?_⟩
  intro θ_alg
  have hlast := paperAlgMaxInterDirTheta_mem_last_cell pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull hφ0 hr
  obtain ⟨hb_prev, hb_top⟩ := pentagon_last_cell_endpoints
  have h_cell : θ_alg ∈ Icc (pentRefAngle + pentPsi0 + Real.arctan 4)
      (pentRefAngle + pentPsi0 + Real.arctan 5) := by
    rw [← hb_prev, ← hb_top]; exact hlast
  let α : ℝ := θ_alg - (pentRefAngle + pentPsi0)
  have hα_mem : α ∈ Icc (Real.arctan 4) (Real.arctan 5) :=
    ⟨by linarith [h_cell.1], by linarith [h_cell.2]⟩
  have hα_Ioo : α ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨lt_of_lt_of_le (by linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 4)])
        hα_mem.1,
      lt_of_le_of_lt hα_mem.2 (Real.arctan_lt_pi_div_two 5)⟩
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα_Ioo
  have htanα : 4 ≤ Real.tan α := by
    rw [← Real.tan_arctan 4]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 4)],
        Real.arctan_lt_pi_div_two 4⟩ hα_Ioo hα_mem.1
  let box_lo : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 4 ≤ x 1 ∧ x 1 ≤ 8}
  have hsub_lo : pentagon.hull ℝ ∩ openSector 0 θ_alg φ ⊆ box_lo := by
    intro x ⟨hxH, hxO⟩
    have hxO' : x ∈ openSector 0 α φ := by
      rwa [← openSector_pentRef_shift α φ,
        show pentRefAngle + pentPsi0 + α = θ_alg by dsimp [α]; ring]
    have hx_af := ((mem_openSector_iff_areaForm hφ0 hφπ).mp hxO').1
    rw [sub_zero, stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one]
      at hx_af
    have htan_x : Real.tan α * x 0 < x 1 := by
      rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ hcosα]
      linarith
    have hb := pentagon_hull_bounds hxH
    have hx4 : 4 * x 0 < x 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right htanα (by linarith)) htan_x
    exact ⟨hb.1, by linarith, by linarith, hb.2.2.2.1⟩
  have hvol_lo : volume.real box_lo = 4 := by
    dsimp [box_lo]
    rw [measureReal_euclideanBox 1 2 4 8 (by norm_num) (by norm_num)]
    norm_num
  have hfin_box : volume box_lo ≠ ⊤ := by
    intro htop
    have := congrArg ENNReal.toReal htop
    rw [← measureReal_def, hvol_lo] at this
    norm_num at this
  have h_le4 : interArea (pentagon.hull ℝ) 0 θ_alg φ ≤ 4 := by
    rw [interArea_def, ← hvol_lo]
    exact measureReal_mono hsub_lo hfin_box
  exact ⟨h_le4, by linarith⟩

end AlgMaxInterDirDisproof

/-! ### Section 4: Joint Non-Vacuity of Standing Hypotheses -/

section NonVacuity

/-- **Joint non-vacuity**: all standing hypotheses across Sections 2–5 (strictly positively convex
polygon, exterior center, aperture `0 < φ < π`, nonempty `lmrDomain`, nonempty positive-area cell
under `eq_Func_whole_analytical`, and strictly positive global maximum direction) hold
simultaneously on `pentagon` (`C = 0`, `φ = Real.arctan (1 / 2)`). -/
theorem standing_hypotheses_nonvacuous :
    let φ : ℝ := Real.arctan (1 / 2)
    pentagon.IsStrictlyPosConvex stdPlaneOrientation ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ pentagon.hull ℝ ∧
      0 < φ ∧ φ < π ∧
      (lmrDomain pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull φ).Nonempty ∧
      3 ≤ (sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull φ).length ∧
      ∃ θ_star : ℝ, IsMaxIntersectionDirection pentagon 0 φ θ_star ∧
        0 < interArea (pentagon.hull ℝ) 0 θ_star φ := by
  intro φ
  obtain ⟨hφ0, hφπ, θ_opt, hopt, hopt5, _⟩ := paperAlgMaxInterDirTheta_pentagon_disproof
  have hne := nonempty_lmrDomain pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull hφ0
  have hb_len : 3 ≤ (sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
      zero_notMem_pentagon_hull φ).length := by
    have h4 : pentRefAngle + pentPsi0 + Real.arctan 4 ∈
        sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
          zero_notMem_pentagon_hull φ := by
      rw [mem_sortedLMRBreakpoints_iff]
      refine ⟨3, Or.inl ?_⟩
      rw [ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ 3)]
      simp [pentagon_three]; norm_num; ring
    have h5 : pentRefAngle + pentPsi0 + Real.arctan 5 ∈
        sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
          zero_notMem_pentagon_hull φ := by
      rw [mem_sortedLMRBreakpoints_iff]
      refine ⟨4, Or.inl ?_⟩
      rw [ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ 4)]
      simp [pentagon_four]; ring
    have h0 : pentRefAngle + pentPsi0 + Real.arctan 0 ∈
        sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
          zero_notMem_pentagon_hull φ := by
      rw [mem_sortedLMRBreakpoints_iff]
      refine ⟨0, Or.inl ?_⟩
      rw [ccwAngle_pentagon_formula (pentagon.apply_mem_hull ℝ 0)]
      simp [pentagon_zero]
    have hsub : [pentRefAngle + pentPsi0 + Real.arctan 0,
        pentRefAngle + pentPsi0 + Real.arctan 4,
        pentRefAngle + pentPsi0 + Real.arctan 5] ⊆
        sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull φ :=
      fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    have hnd3 : ([pentRefAngle + pentPsi0 + Real.arctan 0,
        pentRefAngle + pentPsi0 + Real.arctan 4,
        pentRefAngle + pentPsi0 + Real.arctan 5] : List ℝ).Nodup := by
      have h04 : Real.arctan 0 < Real.arctan 4 := Real.arctan_strictMono (by norm_num)
      have h45 : Real.arctan 4 < Real.arctan 5 := Real.arctan_strictMono (by norm_num)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    classical
    have h3 : ([pentRefAngle + pentPsi0 + Real.arctan 0,
        pentRefAngle + pentPsi0 + Real.arctan 4,
        pentRefAngle + pentPsi0 + Real.arctan 5] : List ℝ).toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hnd3]; rfl
    have hcard : 3 ≤ (sortedLMRBreakpoints pentagon 0 pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull φ).toFinset.card :=
      h3 ▸ Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
    exact hcard.trans (List.toFinset_card_le _)
  exact ⟨pentagon_isStrictlyPosConvex, zero_notMem_pentagon_hull, hφ0, hφπ, hne, hb_len,
    θ_opt, hopt, by linarith⟩

/-- **Universal negation disproving bounded/finite-measure intersection in
`Theor:Inter_Two_Sectors` (`archive.tex:935-939`)**: even requiring `0 < φ_K < π`,
`C ∉ closedSector K θ_K φ_K`, `[a, b] ⊆ [0, π]`, and `0 < φ < π`, omitting a boundedness
hypothesis allows `volume (openSector K θ_K φ_K ∩ openSector C θ φ) = ⊤` for `θ ∈ [a, b]`. -/
theorem theorInterTwoSectors_false :
    ¬ (∀ (C K : EuclideanSpace ℝ (Fin 2)) (θ_K φ_K a b φ : ℝ),
      0 < φ_K → φ_K < π → C ∉ closedSector K θ_K φ_K →
      Icc a b ⊆ Icc 0 π → 0 < φ → φ < π →
      ∀ θ ∈ Icc a b, volume (openSector K θ_K φ_K ∩ openSector C θ φ) ≠ ⊤) := by
  intro h
  have hφK0 : 0 < π / 2 := by linarith [Real.pi_pos]
  have hφKπ : π / 2 < π := by linarith [Real.pi_pos]
  have hC_not : (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) ∉
      closedSector (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 (π / 2) := by
    intro hmem
    rw [mem_closedSector_iff_areaForm hφK0 hφKπ, stdPlaneOrientation_areaForm_apply] at hmem
    have h1 := hmem.1
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero] at h1
    linarith
  have hsub_Icc : Icc (0 : ℝ) (π / 4) ⊆ Icc 0 π :=
    fun _ hx ↦ ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hφ0 : 0 < π / 4 := by linarith [Real.pi_pos]
  have hφπ : π / 4 < π := by linarith [Real.pi_pos]
  have htop := h !₂[-1, -1] !₂[0, 0] 0 (π / 2) 0 (π / 4) (π / 4)
    hφK0 hφKπ hC_not hsub_Icc hφ0 hφπ (π / 4) (right_mem_Icc.mpr (by linarith [Real.pi_pos]))
  apply htop
  have hsub_sec : openSector (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (π / 4) (π / 4) ⊆
      openSector !₂[0, 0] 0 (π / 2) ∩ openSector !₂[-1, -1] (π / 4) (π / 4) := by
    intro x hx
    rcases mem_openSector_iff.mp hx with ⟨p, q, hp, hq, hvec⟩
    have hx0 : x 0 = p * (Real.sqrt 2 / 2) := by
      have h0 := congrArg (· 0) hvec
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, sub_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitDir_apply_zero, Real.cos_pi_div_four,
        show (π / 4 : ℝ) + π / 4 = π / 2 by ring, Real.cos_pi_div_two, mul_zero, add_zero] at h0
      exact h0
    have hx1 : x 1 = p * (Real.sqrt 2 / 2) + q := by
      have h1 := congrArg (· 1) hvec
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
        Real.sin_pi_div_four, show (π / 4 : ℝ) + π / 4 = π / 2 by ring, Real.sin_pi_div_two,
        mul_one] at h1
      exact h1
    have hx0_pos : 0 < x 0 := by rw [hx0]; positivity
    have hx1_pos : 0 < x 1 := by rw [hx1]; positivity
    refine ⟨?_, ?_⟩
    · rw [mem_openSector_iff_areaForm hφK0 hφKπ, stdPlaneOrientation_areaForm_apply,
        stdPlaneOrientation_areaForm_apply]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, sub_zero, unitDir_apply_zero, unitDir_apply_one,
        zero_add, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
        one_mul, zero_mul, mul_one, mul_zero]
      exact ⟨hx1_pos, hx0_pos⟩
    · rw [mem_openSector_iff_areaForm hφ0 hφπ, stdPlaneOrientation_areaForm_apply,
        stdPlaneOrientation_areaForm_apply]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        unitDir_apply_zero, unitDir_apply_one, Real.cos_pi_div_four, Real.sin_pi_div_four,
        show (π / 4 : ℝ) + π / 4 = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
      refine ⟨?_, ?_⟩
      · have heq : (Real.sqrt 2 / 2) * (x 1 - -1) - (Real.sqrt 2 / 2) * (x 0 - -1) =
            (Real.sqrt 2 / 2) * q := by rw [hx0, hx1]; ring
        rw [heq]; positivity
      · linarith
  have hle : volume (openSector (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (π / 4) (π / 4)) ≤
      volume (openSector !₂[0, 0] 0 (π / 2) ∩ openSector !₂[-1, -1] (π / 4) (π / 4)) :=
    measure_mono hsub_sec
  rw [volume_openSector_eq_top !₂[0, 0] hφ0 hφπ, top_le_iff] at hle
  exact hle

end NonVacuity

end Papers.arxiv_2309_15573
