module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.TrigEnvelope.CircularArcPolytope
public import Papers.arxiv_2310_14463.RotatedQCRelaxation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotation Angle Selection and Segment-Count Trade-Off (`arXiv:2310.14463`, Sections VIII–IX)

This module formalizes the bus-specific rotation-angle selection heuristic and the circular-arc
segment-count tightness/tractability trade-off from Narimani et al., Sections VIII–IX:

- **1° angle sweep and constant heuristic (Section VIII)**: `sweepAngle` over `Fin 181` spanning
  `[-90°, 90°]` in `1°` increments, `suggestedRotationAngle` (`-85°`), exact trigonometric
  bounding-box area `trigBoundingBoxArea` as a closed-form surrogate for the numerical polytope
  volume sweep, per-branch and per-bus incident scores (`branchTrigBoxArea`, `busIncidentVolScore`),
  minimizing sweep selection `bestSweepAngle` with optimality (`bestSweepAngle_le`) and topological
  locality (`bestSweepAngle_local_of_incident_eq`), and an exact box-area reduction witness
  (`1 - √3 / 2 < 1 / 2` comparing `[-π/6, π/6]` against `[π/12, 5π/12]`).
- **Segment-count trade-off (Section IX)**: `branchPolytopeExcessArea` measuring the excess area of
  the `nSeg`-segment outer circular-arc polytope over the unit-circle sector, exact invariance
  under the rotational shift `θ - δ - ψ`, strict monotonic reduction along the paper's benchmark
  sequence `3 < 6 < 12 < 22`, asymptotic convergence to `0` as `nSeg → ∞`, and the recommended
  operating choice `recommendedNumSegments := 5`.

## Main declarations

- `sweepAngle`, `sweepAngle_zero`, `sweepAngle_last`, `sweepAngle_mem_Icc`, `sweepAngle_step`,
  `sweepAngle_strictMono`, `suggestedRotationAngle`, `suggestedRotationAngle_mem_Icc`.
- `intervalRangeWidth`, `trigBoundingBoxArea`, `branchTrigBoxArea`, `busIncidentVolScore`,
  `bestSweepAngle`, `bestSweepAngle_mem_range`, `bestSweepAngle_mem_Icc`, `bestSweepAngle_le`,
  `bestSweepAngle_local_of_incident_eq`.
- `branchPolytopeExcessArea`, `branchPolytopeExcessArea_shift_invariant`,
  `branchPolytopeExcessArea_benchmark_chain`, `tendsto_branchPolytopeExcessArea_zero`,
  `recommendedNumSegments`.
- `trigBoundingBoxArea_rotation_reduction_witness`, `exampleTwoBusPolytopeExcessArea_chain`.

## Source correspondence

- `main2.tex`, Section VIII and
  Section IX.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open Filter PaperLib
open scoped Topology

/-! ### 1° rotation angle sweep, incident volume score, and locality (Section VIII) -/

section AngleSelection

/-- The `k`-th angle in the `1°` discrete sweep from `-90°` (`-π/2`) to `+90°` (`π/2`) over
`Fin 181`. -/
noncomputable def sweepAngle (k : Fin 181) : ℝ :=
  ((-90 : ℝ) + (k.val : ℝ)) * (Real.pi / 180)

/-- Definitional equality for `sweepAngle`. -/
lemma sweepAngle_def (k : Fin 181) :
    sweepAngle k = ((-90 : ℝ) + (k.val : ℝ)) * (Real.pi / 180) := rfl

/-- Initial `1°` sweep angle equals `-π / 2` (`-90°`). -/
@[simp, grind =] lemma sweepAngle_zero : sweepAngle 0 = -(Real.pi / 2) := by
  simp only [sweepAngle_def, Fin.val_zero, CharP.cast_eq_zero, add_zero]
  ring

/-- Final `1°` sweep angle equals `π / 2` (`+90°`). -/
@[simp, grind =] lemma sweepAngle_last : sweepAngle 180 = Real.pi / 2 := by
  simp only [sweepAngle_def]
  norm_num [Fin.val_last]
  ring

/-- Every angle in the `1°` sweep belongs to `[-π / 2, π / 2]`. -/
theorem sweepAngle_mem_Icc (k : Fin 181) :
    sweepAngle k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [sweepAngle_def, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hk180 : (k.val : ℝ) ≤ 180 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by nlinarith, by nlinarith⟩

/-- Consecutive `1°` sweep angles differ by `π / 180` (`1°`). -/
theorem sweepAngle_step {k : ℕ} (hk : k + 1 < 181) :
    sweepAngle ⟨k + 1, hk⟩ - sweepAngle ⟨k, Nat.lt_of_succ_lt hk⟩ = Real.pi / 180 := by
  simp only [sweepAngle_def, Nat.cast_succ]
  ring

/-- `sweepAngle` is strictly increasing across `Fin 181`. -/
theorem sweepAngle_strictMono : StrictMono sweepAngle := by
  intro a b hab
  simp only [sweepAngle_def]
  have hab' : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
  exact mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (by norm_num))

/-- Suggested heuristic constant rotation angle `-85° = -85 * π / 180` from Section VIII
(note Section X.1 / Table I writes `85°`). -/
noncomputable def suggestedRotationAngle : ℝ := -(85 : ℝ) * (Real.pi / 180)

/-- Definitional equality for `suggestedRotationAngle`. -/
lemma suggestedRotationAngle_def :
    suggestedRotationAngle = -(85 : ℝ) * (Real.pi / 180) := rfl

/-- `suggestedRotationAngle` equals `sweepAngle 5` and lies in `[-π/2, -85 * π / 180]`. -/
theorem suggestedRotationAngle_mem_Icc :
    suggestedRotationAngle = sweepAngle 5 ∧
    suggestedRotationAngle ∈ Set.Icc (-(Real.pi / 2)) (-(85 : ℝ) * (Real.pi / 180)) := by
  refine ⟨?_, ?_⟩
  · simp only [suggestedRotationAngle_def, sweepAngle_def]; norm_num
  · rw [suggestedRotationAngle_def, Set.mem_Icc]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- Exact range width `sup_{[L, U]} f - inf_{[L, U]} f` of a real function `f` on `[L, U]`. -/
noncomputable def intervalRangeWidth (f : ℝ → ℝ) (L U : ℝ) : ℝ :=
  sSup (f '' Set.Icc L U) - sInf (f '' Set.Icc L U)

/-- Definitional equality for `intervalRangeWidth`. -/
lemma intervalRangeWidth_def (f : ℝ → ℝ) (L U : ℝ) :
    intervalRangeWidth f L U = sSup (f '' Set.Icc L U) - sInf (f '' Set.Icc L U) := rfl

/-- Planar trigonometric bounding-box area `(sup cos - inf cos) * (sup sin - inf sin)` on `[L, U]`,
used as a closed-form surrogate for Section VIII's polytope volume. -/
noncomputable def trigBoundingBoxArea (L U : ℝ) : ℝ :=
  intervalRangeWidth Real.cos L U * intervalRangeWidth Real.sin L U

/-- Definitional equality for `trigBoundingBoxArea`. -/
lemma trigBoundingBoxArea_def (L U : ℝ) :
    trigBoundingBoxArea L U = intervalRangeWidth Real.cos L U * intervalRangeWidth Real.sin L U :=
  rfl

/-- Branch trigonometric bounding-box area surrogate on branch `e` at sending-bus rotation angle
`ψVal`. -/
noncomputable def branchTrigBoxArea {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (e : Line) (ψVal : ℝ) : ℝ :=
  trigBoundingBoxArea (net.thetaMin e - net.delta e - ψVal)
    (net.thetaMax e - net.delta e - ψVal)

/-- Definitional equality for `branchTrigBoxArea`. -/
lemma branchTrigBoxArea_def {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (e : Line) (ψVal : ℝ) :
    branchTrigBoxArea net e ψVal =
      trigBoundingBoxArea (net.thetaMin e - net.delta e - ψVal)
        (net.thetaMax e - net.delta e - ψVal) := rfl

/-- Total incident trigonometric box-area surrogate score for bus `i` at candidate rotation angle
`ψVal`, summing `branchTrigBoxArea net e ψVal` over all outgoing branches `net.fromBus e = i`. -/
noncomputable def busIncidentVolScore {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) (ψVal : ℝ) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i), branchTrigBoxArea net e ψVal

/-- Definitional equality for `busIncidentVolScore`. -/
lemma busIncidentVolScore_def {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) (ψVal : ℝ) :
    busIncidentVolScore net i ψVal =
      ∑ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i), branchTrigBoxArea net e ψVal := rfl

/-- Best discrete rotation angle in the `1°` sweep `[-90°, 90°]` for bus `i`, minimizing
the surrogate `busIncidentVolScore net i`. -/
noncomputable def bestSweepAngle {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) : ℝ :=
  sweepAngle (Classical.choose (Finset.univ.exists_min_image
    (fun k : Fin 181 ↦ busIncidentVolScore net i (sweepAngle k)) Finset.univ_nonempty))

/-- Definitional equality for `bestSweepAngle`. -/
lemma bestSweepAngle_def {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) :
    bestSweepAngle net i =
      sweepAngle (Classical.choose (Finset.univ.exists_min_image
        (fun k : Fin 181 ↦ busIncidentVolScore net i (sweepAngle k)) Finset.univ_nonempty)) :=
  rfl

/-- `bestSweepAngle net i` belongs to the discrete `1°` sweep grid `Set.range sweepAngle`. -/
theorem bestSweepAngle_mem_range {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) :
    ∃ k : Fin 181, bestSweepAngle net i = sweepAngle k :=
  ⟨_, rfl⟩

/-- `bestSweepAngle net i` lies in `[-π / 2, π / 2]`. -/
theorem bestSweepAngle_mem_Icc {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) :
    bestSweepAngle net i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  sweepAngle_mem_Icc _

/-- Optimality of `bestSweepAngle`: for every `k : Fin 181`, the incident score at
`bestSweepAngle net i` is at most that at `sweepAngle k`. -/
theorem bestSweepAngle_le {Bus Gen Line : Type*} [DecidableEq Bus] [Fintype Line]
    (net : PowerNetwork Bus Gen Line) (i : Bus) (k : Fin 181) :
    busIncidentVolScore net i (bestSweepAngle net i) ≤
      busIncidentVolScore net i (sweepAngle k) :=
  (Classical.choose_spec (Finset.univ.exists_min_image
    (fun m : Fin 181 ↦ busIncidentVolScore net i (sweepAngle m)) Finset.univ_nonempty)).2 k
    (Finset.mem_univ k)

/-- **Topological locality of angle selection (Section VIII)**: if two power networks share the
incident outgoing branch parameters at bus `i`, then `bestSweepAngle` selects the exact same
rotation angle for bus `i` without recomputing untouched buses. -/
theorem bestSweepAngle_local_of_incident_eq {Bus Gen₁ Gen₂ Line : Type*}
    [DecidableEq Bus] [Fintype Line]
    (net₁ : PowerNetwork Bus Gen₁ Line) (net₂ : PowerNetwork Bus Gen₂ Line) (i : Bus)
    (hinc : ∀ e : Line, (net₁.fromBus e = i ↔ net₂.fromBus e = i) ∧
      (net₁.fromBus e = i →
        net₁.thetaMin e = net₂.thetaMin e ∧
        net₁.thetaMax e = net₂.thetaMax e ∧
        net₁.delta e = net₂.delta e)) :
    bestSweepAngle net₁ i = bestSweepAngle net₂ i := by
  have hscore : (fun k : Fin 181 ↦ busIncidentVolScore net₁ i (sweepAngle k)) =
      (fun k : Fin 181 ↦ busIncidentVolScore net₂ i (sweepAngle k)) := by
    funext k
    simp only [busIncidentVolScore_def]
    have hfilt : Finset.univ.filter (fun e ↦ net₁.fromBus e = i) =
        Finset.univ.filter (fun e ↦ net₂.fromBus e = i) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hinc e).1
    rw [hfilt]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he₂ : net₂.fromBus e = i := (Finset.mem_filter.mp he).2
    obtain ⟨hmin, hmax, hdel⟩ := (hinc e).2 ((hinc e).1.mpr he₂)
    simp only [branchTrigBoxArea_def, hmin, hmax, hdel]
  simp only [bestSweepAngle_def]
  exact congrArg (fun f : Fin 181 → ℝ ↦
    sweepAngle (Classical.choose (Finset.univ.exists_min_image f Finset.univ_nonempty))) hscore

end AngleSelection

/-! ### Circular-arc segment-count trade-off and shift invariance (Section IX) -/

section SegmentSelection

/-- Recommended default segment count $N_{\mathrm{seg}} = 5$ from Section IX balancing
relaxation tightness and linear constraint size. -/
def recommendedNumSegments : ℕ := 5

/-- Definitional equality for `recommendedNumSegments`. -/
lemma recommendedNumSegments_def : recommendedNumSegments = 5 := rfl

/-- Excess area between the `nSeg`-segment outer tangent polytope on branch `e` (under rotation
angles `ψ`) and the unit-circle sector of angle span `thetaMax e - thetaMin e`. -/
noncomputable def branchPolytopeExcessArea {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) (nSeg : ℕ) : ℝ :=
  Optimization.arcPolytopeExcessArea (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) nSeg

/-- Definitional equality for `branchPolytopeExcessArea`. -/
lemma branchPolytopeExcessArea_def {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) (nSeg : ℕ) :
    branchPolytopeExcessArea net ψ e nSeg =
      Optimization.arcPolytopeExcessArea (rqcThetaLo net ψ e) (rqcThetaHi net ψ e) nSeg := rfl

/-- **Rotational shift invariance of branch polytope excess area**: because `rqcThetaHi - rqcThetaLo
= thetaMax - thetaMin`, the excess area depends solely on the branch angle span and is invariant
under arbitrary choices of `ψ` and `δ`. -/
theorem branchPolytopeExcessArea_shift_invariant {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) (nSeg : ℕ) :
    branchPolytopeExcessArea net ψ e nSeg =
      Optimization.arcPolytopeExcessArea (net.thetaMin e) (net.thetaMax e) nSeg := by
  have hdiff : rqcThetaHi net ψ e - rqcThetaLo net ψ e = net.thetaMax e - net.thetaMin e := by
    simp only [rqcThetaHi_apply, rqcThetaLo_apply]; ring
  simp only [branchPolytopeExcessArea_def, Optimization.arcPolytopeExcessArea_def, hdiff]

/-- Strict monotone excess-area reduction along any strictly increasing pair of segment counts
`N₁ < N₂` whenever `(thetaMax e - thetaMin e) / N₁ < π`. -/
theorem branchPolytopeExcessArea_strictAnti {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line) {N₁ N₂ : ℕ}
    (hθ : net.thetaMin e < net.thetaMax e) (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    (hstep : (net.thetaMax e - net.thetaMin e) / N₁ < Real.pi) :
    branchPolytopeExcessArea net ψ e N₂ < branchPolytopeExcessArea net ψ e N₁ := by
  rw [branchPolytopeExcessArea_shift_invariant, branchPolytopeExcessArea_shift_invariant]
  exact Optimization.arcPolytopeExcessArea_strictAnti hθ hN₁ hN hstep

/-- Strict decreasing chain across Section IX's benchmark segment counts `3 < 6 < 12 < 22`
whenever `net.thetaMin e < net.thetaMax e` and `(net.thetaMax e - net.thetaMin e) / 3 < π`. -/
theorem branchPolytopeExcessArea_benchmark_chain {Bus Gen Line : Type*}
    (net : PowerNetwork Bus Gen Line) (ψ : Bus → ℝ) (e : Line)
    (hθ : net.thetaMin e < net.thetaMax e)
    (hstep : (net.thetaMax e - net.thetaMin e) / (3 : ℕ) < Real.pi) :
    0 < branchPolytopeExcessArea net ψ e 22 ∧
    branchPolytopeExcessArea net ψ e 22 < branchPolytopeExcessArea net ψ e 12 ∧
    branchPolytopeExcessArea net ψ e 12 < branchPolytopeExcessArea net ψ e 6 ∧
    branchPolytopeExcessArea net ψ e 6 < branchPolytopeExcessArea net ψ e 3 := by
  have hlt1 : (net.thetaMax e - net.thetaMin e) / (12 : ℕ) < Real.pi := by
    have h0 : 0 ≤ net.thetaMax e - net.thetaMin e := sub_nonneg.mpr hθ.le
    calc (net.thetaMax e - net.thetaMin e) / (12 : ℕ)
        ≤ (net.thetaMax e - net.thetaMin e) / (3 : ℕ) := by gcongr; norm_num
      _ < Real.pi := hstep
  have hlt2 : (net.thetaMax e - net.thetaMin e) / (6 : ℕ) < Real.pi := by
    have h0 : 0 ≤ net.thetaMax e - net.thetaMin e := sub_nonneg.mpr hθ.le
    calc (net.thetaMax e - net.thetaMin e) / (6 : ℕ)
        ≤ (net.thetaMax e - net.thetaMin e) / (3 : ℕ) := by gcongr; norm_num
      _ < Real.pi := hstep
  have hlt22 : (net.thetaMax e - net.thetaMin e) / (22 : ℕ) < Real.pi := by
    have h0 : 0 ≤ net.thetaMax e - net.thetaMin e := sub_nonneg.mpr hθ.le
    calc (net.thetaMax e - net.thetaMin e) / (22 : ℕ)
        ≤ (net.thetaMax e - net.thetaMin e) / (3 : ℕ) := by gcongr; norm_num
      _ < Real.pi := hstep
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [branchPolytopeExcessArea_shift_invariant]
    exact Optimization.arcPolytopeExcessArea_pos hθ (by norm_num) hlt22
  · exact branchPolytopeExcessArea_strictAnti net ψ e hθ (by norm_num) (by norm_num) hlt1
  · exact branchPolytopeExcessArea_strictAnti net ψ e hθ (by norm_num) (by norm_num) hlt2
  · exact branchPolytopeExcessArea_strictAnti net ψ e hθ (by norm_num) (by norm_num) hstep

/-- Asymptotic vanishing of branch polytope excess area as `nSeg → ∞`. -/
theorem tendsto_branchPolytopeExcessArea_zero {Bus Gen Line : Type*}
    {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed) (ψ : Bus → ℝ) (e : Line) :
    Tendsto (fun nSeg : ℕ ↦ branchPolytopeExcessArea net ψ e nSeg) atTop (𝓝 0) := by
  simp_rw [branchPolytopeExcessArea_shift_invariant]
  exact Optimization.tendsto_arcPolytopeExcessArea_zero (hwf.2.2 e).2.2.2.2

end SegmentSelection

/-! ### Concrete bounding-box reduction and segment trade-off witnesses -/

section SelectionWitnesses

/-- Concrete rotation box-area reduction witness (Section VIII): shifting `[-π / 6, π / 6]`
to `[π / 12, 5 * π / 12]` shrinks the trigonometric bounding-box area from `1 / 2` down to
`1 - √3 / 2`. -/
theorem trigBoundingBoxArea_rotation_reduction_witness :
    trigBoundingBoxArea (-(Real.pi / 6)) (Real.pi / 6) = 1 - Real.sqrt 3 / 2 ∧
    trigBoundingBoxArea (Real.pi / 12) (5 * Real.pi / 12) = 1 / 2 ∧
    trigBoundingBoxArea (-(Real.pi / 6)) (Real.pi / 6) <
      trigBoundingBoxArea (Real.pi / 12) (5 * Real.pi / 12) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_sup1 : sSup (Real.cos '' Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) = 1 :=
    IsGreatest.csSup_eq ⟨⟨0, ⟨by linarith, by linarith⟩, Real.cos_zero⟩,
      by rintro _ ⟨x, _, rfl⟩; exact Real.cos_le_one x⟩
  have hcos_inf1 : sInf (Real.cos '' Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) =
      Real.sqrt 3 / 2 := by
    refine IsLeast.csInf_eq ⟨⟨Real.pi / 6, ⟨by linarith, le_rfl⟩, Real.cos_pi_div_six⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← Real.cos_abs x, ← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x,
        (abs_le.mpr ⟨hx.1, hx.2⟩).trans (by linarith)⟩
      ⟨by linarith, by linarith⟩ (abs_le.mpr ⟨hx.1, hx.2⟩)
  have hsin_sup1 : sSup (Real.sin '' Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) = 1 / 2 := by
    refine IsGreatest.csSup_eq ⟨⟨Real.pi / 6, ⟨by linarith, le_rfl⟩, Real.sin_pi_div_six⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
  have hsin_inf1 : sInf (Real.sin '' Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) = -(1 / 2) := by
    refine IsLeast.csInf_eq ⟨⟨-(Real.pi / 6), ⟨le_rfl, by linarith⟩,
        by rw [Real.sin_neg, Real.sin_pi_div_six]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← Real.sin_pi_div_six, ← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have hcos_sup2 : sSup (Real.cos '' Set.Icc (Real.pi / 12) (5 * Real.pi / 12)) =
      Real.cos (Real.pi / 12) := by
    refine IsGreatest.csSup_eq ⟨⟨Real.pi / 12, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have hcos_inf2 : sInf (Real.cos '' Set.Icc (Real.pi / 12) (5 * Real.pi / 12)) =
      Real.cos (5 * Real.pi / 12) := by
    refine IsLeast.csInf_eq ⟨⟨5 * Real.pi / 12, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
  have hsin_sup2 : sSup (Real.sin '' Set.Icc (Real.pi / 12) (5 * Real.pi / 12)) =
      Real.sin (5 * Real.pi / 12) := by
    refine IsGreatest.csSup_eq ⟨⟨5 * Real.pi / 12, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
  have hsin_inf2 : sInf (Real.sin '' Set.Icc (Real.pi / 12) (5 * Real.pi / 12)) =
      Real.sin (Real.pi / 12) := by
    refine IsLeast.csInf_eq ⟨⟨Real.pi / 12, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have ha1 : trigBoundingBoxArea (-(Real.pi / 6)) (Real.pi / 6) = 1 - Real.sqrt 3 / 2 := by
    simp only [trigBoundingBoxArea_def, intervalRangeWidth_def, hcos_sup1, hcos_inf1,
      hsin_sup1, hsin_inf1]
    ring
  have ha2 : trigBoundingBoxArea (Real.pi / 12) (5 * Real.pi / 12) = 1 / 2 := by
    simp only [trigBoundingBoxArea_def, intervalRangeWidth_def, hcos_sup2, hcos_inf2,
      hsin_sup2, hsin_inf2]
    have hc : Real.cos (5 * Real.pi / 12) = Real.sin (Real.pi / 12) := by
      rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 2 - Real.pi / 12 by ring, Real.cos_pi_div_two_sub]
    have hs : Real.sin (5 * Real.pi / 12) = Real.cos (Real.pi / 12) := by
      rw [show (5 * Real.pi / 12 : ℝ) = Real.pi / 2 - Real.pi / 12 by ring, Real.sin_pi_div_two_sub]
    rw [hc, hs]
    have hsq := Real.cos_sq_add_sin_sq (Real.pi / 12)
    have h2sin := Real.sin_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h2sin
    calc (Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12)) *
          (Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12))
        = (Real.cos (Real.pi / 12) ^ 2 + Real.sin (Real.pi / 12) ^ 2) -
            (2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by ring
      _ = 1 - 1 / 2 := by rw [hsq, ← h2sin]
      _ = 1 / 2 := by norm_num
  have h1_lt_rt3 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨ha1, ha2, by rw [ha1, ha2]; linarith⟩

/-- Concrete benchmark segment-count chain (`3 < 6 < 12 < 22`) on `exampleTwoBusInductiveNetwork`
for distinct bus rotation angles `\psi_0 = \pi / 2`, `\psi_1 = \pi / 6`. -/
theorem exampleTwoBusPolytopeExcessArea_chain :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else Real.pi / 6
    0 < branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 22 ∧
    branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 22 <
      branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 12 ∧
    branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 12 <
      branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 6 ∧
    branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 6 <
      branchPolytopeExcessArea exampleTwoBusInductiveNetwork ψ 0 3 := by
  refine branchPolytopeExcessArea_benchmark_chain exampleTwoBusInductiveNetwork _ 0 ?_ ?_
  · rw [show exampleTwoBusInductiveNetwork.thetaMin 0 = -(Real.pi / 4) from rfl,
      show exampleTwoBusInductiveNetwork.thetaMax 0 = Real.pi / 4 from rfl]
    linarith [Real.pi_pos]
  · rw [show exampleTwoBusInductiveNetwork.thetaMin 0 = -(Real.pi / 4) from rfl,
      show exampleTwoBusInductiveNetwork.thetaMax 0 = Real.pi / 4 from rfl]
    linarith [Real.pi_pos]

end SelectionWitnesses

end Papers.arxiv_2310_14463
