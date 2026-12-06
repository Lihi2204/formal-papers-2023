module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import Papers.arxiv_2306_06478.LSCategory

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Explicit Counterexamples to Literal Source Claims in `arXiv:2306.06478v1`

This module formalizes compiling Lean counterexamples under standard Lean axioms establishing the
five mathematical discrepancies documented in `Papers/arxiv_2306_06478/README.md`
(`## Formalization Notes`) for Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham
cohomology in diffeological spaces* (`arXiv:2306.06478v1`):

1. **Lemma `BUILD` (`main.tex:476-478`)**: omitting the $\alpha_j$-horizontality requirement (i.e.
   $i = j$ self-pullbacks) fails even for the single generating plot `circleExpOpenPlot` of
   `Circle`, and even for horizontal forms on three injective generating charts
   `circleThreeCharts`, agreement on the total 3-ary pullback `TotalPullback` holds vacuously
   while gluing fails.
2. **Unlabelled Lemma (`main.tex:496-501`) and Theorem `GENER-COHOM` (`main.tex:508-511`)**:
   $\alpha \circ h = \alpha \circ h' \implies h = h'$,
   $\Omega(\alpha) = \Omega(U_1 * \cdots * U_n)$, and $H^1(X) \cong H^1(U_1 * \cdots * U_n)$
   fail when $\alpha$ is not injective (witnessed on `Circle` with `circleExpOpenPlot`, and also
   on the two-plot family `![circleExpOpenPlot, circlePlotPos]`).
3. **Lemma (`main.tex:594-598`), proof step (`main.tex:609`), `DEF2-CUP`, and `SPANIER`**: the
   product projection equation $p_2^* \theta_2 = p_1^* \theta$ fails on `ℝ × ℝ` for both $0$-forms
   and $1$-forms; `θPos(t) = t` on `circlePlotPos` has no extension along `joinInl` on `Circle`;
   `joinMap* circleVol` is not exact on `Join` of `circleCharts`; and no natural relative cup
   product satisfying Spanier's identity can exist on `nhCharts` over `NonHausdorffManifold`.
4. **Theorem `BOUND` (`main.tex:786-811`) and `SPANIER`**: literal `cupLength X ≤ hcat X` fails on
   `Circle` and `DiffeologicalTorus a` (`0 < 1`); even `cupLength X ≤ hcatHoriz X` fails on
   `NonHausdorffManifold` (`1 < 2`), where `nhCharts` fails `HasMayerVietorisSurj`.
5. **Irrational torus example (`main.tex:817-824`)**: the first Lie algebra cohomology of the
   abelian Lie algebra `ℝ` with trivial coefficients is isomorphic to `ℝ`, hence nontrivial, and
   for irrational `a`, `H^1(DiffeologicalTorus a)` is nontrivial and
   `cupLength (DiffeologicalTorus a) ≠ 0`.

## Main declarations

* `Papers.arxiv_2306_06478.build_single_plot_counterexample`,
  `Papers.arxiv_2306_06478.build_totalPullback_counterexample`.
* `Papers.arxiv_2306_06478.lemma_iterJoin_injective_counterexample`,
  `Papers.arxiv_2306_06478.lemma_two_plot_join_injective_counterexample`,
  `Papers.arxiv_2306_06478.gener_cohom_counterexample`.
* `Papers.arxiv_2306_06478.prod_snd_pullback_eq_fst_pullback_zeroForm_false`,
  `Papers.arxiv_2306_06478.prod_snd_pullback_eq_fst_pullback_oneForm_false`,
  `Papers.arxiv_2306_06478.lemma11_1_join_extension_false`,
  `Papers.arxiv_2306_06478.prop11_3_step_joinMap_pullback_exact_false`,
  `Papers.arxiv_2306_06478.no_natural_secondRelCup_on_nhCharts`.
* `Papers.arxiv_2306_06478.not_cupLength_le_hcat_circle`,
  `Papers.arxiv_2306_06478.not_cupLength_le_hcat_irrationalTorus`,
  `Papers.arxiv_2306_06478.not_cupLength_le_hcatHoriz_nonHausdorffManifold`,
  `Papers.arxiv_2306_06478.not_hasMayerVietorisSurj_nhCharts`.
* `Papers.arxiv_2306_06478.abelianRealLieFirstCohomologyEquiv`,
  `Papers.arxiv_2306_06478.nontrivial_abelianRealLieFirstCohomology`,
  `Papers.arxiv_2306_06478.nontrivial_irrationalTorus_cohomOne`,
  `Papers.arxiv_2306_06478.cupLength_irrationalTorus_ne_zero`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 9 (Lemma 9.2, lines 476–486; Lemma 9.4 and Theorem 9.5, lines 496–511),
  Section 11 (lines 594–754),
  Section 12 (Theorem 12.5, lines 786–811; Example 12.7, lines 817–824).

## Formalization Notes

Collects the compiling counterexamples for all five discrepancies documented in
`Papers/arxiv_2306_06478/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. Counterexamples for Lemma `BUILD` (`main.tex:476-478`) -/

section Erratum1Build

/-- Coordinate `0`-form `t ↦ t 0` on `circleExpOpenPlot.domain`, which is smooth on `ℝ` but not
`circleExpOpenPlot`-horizontal. -/
def circleExpCoordZeroForm : RealDifferentialForm 0 circleExpOpenPlot.domain :=
  DifferentialForm.ofDSmoothMap
    ⟨fun t : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) ↦ t.1 0,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val⟩

/-- Counterexample to Lemma `BUILD` (`main.tex:476-478`) when $\alpha_j$-horizontality ($i = j$
self-pullbacks) is omitted: the single-chart generating family `fun _ : Fin 1 ↦ circleExpOpenPlot`
of `Circle` satisfies pairwise pullback compatibility for all `i ≠ j` vacuously, yet
`circleExpCoordZeroForm` (`t ↦ t.1 0`) is not `circleExpOpenPlot`-horizontal and does not descend
to `Circle`. -/
theorem build_single_plot_counterexample :
    IsGeneratingFamily (fun _ : Fin 1 ↦ circleExpOpenPlot) ∧
      (∀ i j : Fin 1, i ≠ j →
        DifferentialForm.pullback
            (dSmooth_pbFst (α := circleExpOpenPlot.toFun) (β := circleExpOpenPlot.toFun))
            circleExpCoordZeroForm =
          DifferentialForm.pullback
            (dSmooth_pbSnd (α := circleExpOpenPlot.toFun) (β := circleExpOpenPlot.toFun))
            circleExpCoordZeroForm) ∧
      circleExpCoordZeroForm ∉ horizForms 0 circleExpOpenPlot.toFun ∧
      ¬ ∃ ω : RealDifferentialForm 0 Circle,
        DifferentialForm.pullback circleExpOpenPlot.dSmooth_toFun ω = circleExpCoordZeroForm := by
  have hnot_horiz : circleExpCoordZeroForm ∉ horizForms 0 circleExpOpenPlot.toFun := by
    intro hhoriz
    let p₁ : EuclideanSpace ℝ (Fin 0) → circleExpOpenPlot.domain :=
      fun _ ↦ ⟨EuclideanSpace.single (0 : Fin 1) 0, trivial⟩
    let p₂ : EuclideanSpace ℝ (Fin 0) → circleExpOpenPlot.domain :=
      fun _ ↦ ⟨EuclideanSpace.single (0 : Fin 1) (2 * Real.pi), trivial⟩
    have hcomp : circleExpOpenPlot.toFun ∘ p₁ = circleExpOpenPlot.toFun ∘ p₂ := by
      funext _
      change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0) =
        Circle.exp ((EuclideanSpace.single (0 : Fin 1) (2 * Real.pi)) 0)
      simp only [PiLp.single_apply, ↓reduceIte]
      exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
    have hev := congrArg (fun A ↦ A ![])
      (congrFun (hhoriz p₁ p₂ isPlot_const isPlot_const hcomp) 0)
    simp only [circleExpCoordZeroForm, DifferentialForm.ofDSmoothMap_evalPlot,
      ContinuousAlternatingMap.constOfIsEmpty_apply] at hev
    change (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (2 * Real.pi)) 0 at hev
    simp only [PiLp.single_apply, ↓reduceIte] at hev
    linarith [Real.pi_pos]
  refine ⟨isGeneratingFamily_circleExpOpenPlot,
    fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), hnot_horiz, ?_⟩
  rintro ⟨ω, hω⟩
  exact hnot_horiz (hω ▸ pullback_mem_horizForms circleExpOpenPlot.dSmooth_toFun ω)

/-- Total fiber product `P = { u : ∀ i, U i // ∀ i j, α i (u i) = α j (u j) }` of a family of
maps into `X`. -/
@[expose]
def TotalPullback {ι : Type*} {U : ι → Type*} {X : Type*} (α : ∀ i, U i → X) : Type _ :=
  { u : ∀ i, U i // ∀ i j, α i (u i) = α j (u j) }

/-- Subspace diffeology on `TotalPullback α` induced from the product diffeology on `∀ i, U i`. -/
instance instDiffeologicalSpaceTotalPullback {ι : Type*} {U : ι → Type*} {X : Type*}
    [∀ i, DiffeologicalSpace (U i)] (α : ∀ i, U i → X) :
    DiffeologicalSpace (TotalPullback α) :=
  instDiffeologicalSpaceSubtype

/-- Canonical `i`-th coordinate projection `TotalPullback α → U i`. -/
@[expose] def totalPbProj {ι : Type*} {U : ι → Type*} {X : Type*} (α : ∀ i, U i → X) (i : ι)
    (u : TotalPullback α) : U i :=
  u.1 i

/-- Each canonical projection `totalPbProj α i` is diffeologically smooth. -/
theorem dSmooth_totalPbProj {ι : Type*} {U : ι → Type*} {X : Type*}
    [∀ i, DiffeologicalSpace (U i)] (α : ∀ i, U i → X) (i : ι) :
    DSmooth (totalPbProj α i) :=
  (dSmooth_apply i).comp dSmooth_subtype_val

/-- Open chart domains `(2πi/3, 2πi/3 + π)` for `i : Fin 3` covering `Circle` with empty triple
intersection. -/
@[expose]
def circleThreeDom (i : Fin 3) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{ t | 2 * Real.pi * (i : ℝ) / 3 < t 0 ∧ t 0 < 2 * Real.pi * (i : ℝ) / 3 + Real.pi },
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)⟩

private lemma mem_circleThreeDom_iff (i : Fin 3) (t : EuclideanSpace ℝ (Fin 1)) :
    t ∈ circleThreeDom i ↔
      2 * Real.pi * (i : ℝ) / 3 < t 0 ∧ t 0 < 2 * Real.pi * (i : ℝ) / 3 + Real.pi :=
  Iff.rfl

/-- Three injective open plots `circleThreeCharts : Fin 3 → OpenPlot Circle` on `(0, π)`,
`(2π/3, 5π/3)`, and `(4π/3, 7π/3)` via `Circle.exp`. -/
def circleThreeCharts (i : Fin 3) : OpenPlot Circle where
  dim := 1
  domain := circleThreeDom i
  toFun t := Circle.exp (t.1 0)
  dSmooth_toFun := dSmooth_circleExp.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val)

/-- Each chart in `circleThreeCharts` is injective. -/
theorem circleThreeCharts_injective (i : Fin 3) :
    Function.Injective (circleThreeCharts i).toFun := by
  intro t₁ t₂ h
  let x₁ : EuclideanSpace ℝ (Fin 1) := t₁.1
  let x₂ : EuclideanSpace ℝ (Fin 1) := t₂.1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hdiff : x₁ 0 - x₂ 0 = (m : ℝ) * (2 * Real.pi) := by
    change x₁ 0 = x₂ 0 + (m : ℝ) * (2 * Real.pi) at hm
    linarith
  have h1 := (mem_circleThreeDom_iff i x₁).mp t₁.2
  have h2 := (mem_circleThreeDom_iff i x₂).mp t₂.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 1 := by nlinarith
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
  have hm0 : m = 0 := by
    have hlt : m < 1 := by exact_mod_cast hm_lt
    have hgt : -1 < m := by exact_mod_cast hm_gt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul] at hdiff
  have hx : x₁ = x₂ := by
    ext j; rw [Fin.fin_one_eq_zero j]; linarith
  exact Subtype.ext hx

/-- The three-chart atlas `circleThreeCharts` generates the diffeology of `Circle`. -/
theorem isGeneratingFamily_circleThreeCharts : IsGeneratingFamily circleThreeCharts := by
  intro m p hp z
  obtain ⟨v, hv_open, hzv, -, lift, hlift, hEq⟩ :=
    locallyLifts_iff.mp (isSubduction_circleExp.locallyLifts hp) z (mem_univ z)
  let k : ℤ := ⌊(lift z - Real.pi / 3) / (2 * Real.pi)⌋
  let lift' : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ lift y - (k : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hfloor_le : (k : ℝ) ≤ (lift z - Real.pi / 3) / (2 * Real.pi) := Int.floor_le _
  have hlt_floor : (lift z - Real.pi / 3) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : Real.pi / 3 ≤ lift' z := by
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ lift z - Real.pi / 3 :=
      (le_div_iff₀ h2pi_pos).mp hfloor_le
    dsimp only [lift']; linarith
  have hhi : lift' z < 7 * Real.pi / 3 := by
    have hmul : lift z - Real.pi / 3 < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi_pos).mp hlt_floor
    dsimp only [lift']; linarith
  have hchoice : ∃ i : Fin 3,
      2 * Real.pi * (i : ℝ) / 3 < lift' z ∧ lift' z < 2 * Real.pi * (i : ℝ) / 3 + Real.pi := by
    by_cases h1 : lift' z < Real.pi
    · exact ⟨0, by norm_num; linarith [Real.pi_pos], by norm_num; exact h1⟩
    · by_cases h2 : lift' z < 5 * Real.pi / 3
      · exact ⟨1, by norm_num; linarith [Real.pi_pos], by norm_num; linarith⟩
      · exact ⟨2, by norm_num; linarith [Real.pi_pos], by norm_num; linarith⟩
  obtain ⟨i, ha_lt, hlt_b⟩ := hchoice
  have hlift_cd : ContDiffOn ℝ (⊤ : ℕ∞) lift v :=
    (dSmooth_open_iff_contDiffOn hv_open).mp (isPlotOn_iff_dSmooth_domRestrict.mp hlift)
  have hlift'_cont : ContinuousAt lift' z :=
    (hlift_cd.contDiffAt (hv_open.mem_nhds hzv)).continuousAt.sub continuousAt_const
  have hpre_nhds : lift' ⁻¹' Set.Ioo (2 * Real.pi * (i : ℝ) / 3)
      (2 * Real.pi * (i : ℝ) / 3 + Real.pi) ∈ 𝓝 z :=
    hlift'_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨ha_lt, hlt_b⟩)
  obtain ⟨w, hw_sub, hw_open, hzw⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hv_open.mem_nhds hzv) hpre_nhds)
  have hlift'_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin m) ↦ EuclideanSpace.single (0 : Fin 1) (lift' y)) w := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL : (fun y : EuclideanSpace ℝ (Fin m) ↦ EuclideanSpace.single (0 : Fin 1) (lift' y)) =
        ⇑L ∘ lift' := by
      funext y; ext j; rw [Fin.fin_one_eq_zero j]; simp [L]
    rw [hL]
    exact L.contDiff.comp_contDiffOn
      (((hlift_cd.mono fun y hy ↦ (hw_sub hy).1).sub contDiffOn_const))
  have hw_mem : ∀ y : w, EuclideanSpace.single (0 : Fin 1) (lift' y.1) ∈ circleThreeDom i := by
    intro y
    have hy := (hw_sub y.2).2
    rw [mem_circleThreeDom_iff]; simp only [PiLp.single_apply, ↓reduceIte]; exact hy
  let h : w → (circleThreeCharts i).domain := fun y ↦
    ⟨EuclideanSpace.single (0 : Fin 1) (lift' y.1), hw_mem y⟩
  refine ⟨w, hw_open, hzw, i, h, ((dSmooth_open_iff_contDiffOn hw_open).mpr hlift'_cd).subtype_mk
    hw_mem, fun y hy ↦ ?_⟩
  change Circle.exp (lift' y) = p y
  have hexp : Circle.exp (lift' y) = Circle.exp (lift y) :=
    Circle.exp_eq_exp.mpr ⟨-k, by dsimp only [lift']; push_cast; ring⟩
  exact hexp.trans (hEq (hw_sub hy).1)

/-- The total 3-ary pullback `TotalPullback (fun i ↦ (circleThreeCharts i).toFun)` is empty. -/
theorem isEmpty_totalPullback_circleThreeCharts :
    IsEmpty (TotalPullback fun i ↦ (circleThreeCharts i).toFun) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_⟩
  let u0 : EuclideanSpace ℝ (Fin 1) := (u 0).1
  let u1 : EuclideanSpace ℝ (Fin 1) := (u 1).1
  let u2 : EuclideanSpace ℝ (Fin 1) := (u 2).1
  have h0 := (mem_circleThreeDom_iff 0 u0).mp (u 0).2
  have h1 := (mem_circleThreeDom_iff 1 u1).mp (u 1).2
  have h2 := (mem_circleThreeDom_iff 2 u2).mp (u 2).2
  norm_num at h0 h1 h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hu 1 0)
  have hm_eq : u1 0 - u0 0 = (m : ℝ) * (2 * Real.pi) := by
    change u1 0 = u0 0 + (m : ℝ) * (2 * Real.pi) at hm
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_lt : (m : ℝ) < 1 := by nlinarith
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
  have hm0 : m = 0 := by
    have hlt : m < 1 := by exact_mod_cast hm_lt
    have hgt : -1 < m := by exact_mod_cast hm_gt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul] at hm_eq
  have hu01 : u1 0 = u0 0 := by linarith
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (hu 2 0)
  have hn_eq : u2 0 - u0 0 = (n : ℝ) * (2 * Real.pi) := by
    change u2 0 = u0 0 + (n : ℝ) * (2 * Real.pi) at hn
    linarith
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_gt : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt' : n < 1 := by exact_mod_cast hn_lt
  have hn_gt' : 0 < n := by exact_mod_cast hn_gt
  omega

/-- Counterexample to Lemma `BUILD` (`main.tex:476-478`) under the total $n$-ary pullback even
when all $\theta_i$ are $\alpha_i$-horizontal: for `circleThreeCharts`, `TotalPullback` is empty so
all pullbacks `totalPbProj` agree vacuously, yet gluing fails across `(0, π)` and `(2π/3, 5π/3)`
at `5π/6`. -/
theorem build_totalPullback_counterexample :
    ∃ θ : ∀ i : Fin 3, horizForms 0 (circleThreeCharts i).toFun,
      (∀ i j : Fin 3,
        DifferentialForm.pullback
            (dSmooth_totalPbProj (fun k ↦ (circleThreeCharts k).toFun) i) (θ i).1 =
          DifferentialForm.pullback
            (dSmooth_totalPbProj (fun k ↦ (circleThreeCharts k).toFun) j) (θ j).1) ∧
      ¬ ∃ ω : RealDifferentialForm 0 Circle,
        ∀ i : Fin 3,
          DifferentialForm.pullback (circleThreeCharts i).dSmooth_toFun ω = (θ i).1 := by
  let θ : ∀ i : Fin 3, horizForms 0 (circleThreeCharts i).toFun := fun i ↦
    (horizFormsEquivOfInjective 0 (circleThreeCharts_injective i)).symm
      (if i = 0 then DifferentialForm.one _ else 0)
  refine ⟨θ, fun i j ↦ ?_, ?_⟩
  · ext m p
    exact (isEmpty_totalPullback_circleThreeCharts.false (p 0)).elim
  · rintro ⟨ω, hω⟩
    let t₀ : (circleThreeCharts 0).domain :=
      ⟨EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 6), by
        change EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 6) ∈ circleThreeDom 0
        rw [mem_circleThreeDom_iff]; simp only [PiLp.single_apply, ↓reduceIte]; norm_num
        constructor <;> linarith [Real.pi_pos]⟩
    let t₁ : (circleThreeCharts 1).domain :=
      ⟨EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 6), by
        change EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 6) ∈ circleThreeDom 1
        rw [mem_circleThreeDom_iff]; simp only [PiLp.single_apply, ↓reduceIte]; norm_num
        constructor <;> linarith [Real.pi_pos]⟩
    have hpt : (circleThreeCharts 0).toFun t₀ = (circleThreeCharts 1).toFun t₁ := rfl
    have h0 := congrArg (fun f : RealDifferentialForm 0 _ ↦
        f.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) isPlot_const 0 ![]) (hω 0)
    have h1 := congrArg (fun f : RealDifferentialForm 0 _ ↦
        f.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₁) isPlot_const 0 ![]) (hω 1)
    have heq : (DifferentialForm.pullback (circleThreeCharts 0).dSmooth_toFun ω).evalPlot
          (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) isPlot_const 0 ![] =
        (DifferentialForm.pullback (circleThreeCharts 1).dSmooth_toFun ω).evalPlot
          (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₁) isPlot_const 0 ![] := by
      simp only [DifferentialForm.pullback_evalPlot]
      have hcomp : (circleThreeCharts 0).toFun ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) =
          (circleThreeCharts 1).toFun ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₁) :=
        funext fun _ ↦ hpt
      exact congrArg (fun A ↦ A ![]) (congrFun (ω.evalPlot_congr hcomp) 0)
    rw [h0, h1] at heq
    have hlhs : (θ 0).1.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) isPlot_const 0 ![] = 1 :=
      rfl
    have hrhs : (θ 1).1.evalPlot (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₁) isPlot_const 0 ![] = 0 :=
      rfl
    rw [hlhs, hrhs] at heq
    exact one_ne_zero heq

end Erratum1Build

/-! ### 2. Counterexamples for Unlabelled Lemma (`main.tex:496`) and `GENER-COHOM` -/

section Erratum2GenerCohom

/-- Counterexample to the unlabelled lemma (`main.tex:496-501`) for the single non-injective
generating plot `circleExpOpenPlot` of `Circle`: `iterJoinMap α ∘ h = iterJoinMap α ∘ h'` holds
for distinct constant plots `h ≠ h'`, and `horizForms 0 (iterJoinMap α) ≠ ⊤`. -/
theorem lemma_iterJoin_injective_counterexample :
    let α : Fin 1 → OpenPlot Circle := fun _ ↦ circleExpOpenPlot
    let f := iterJoinMap (fun i ↦ (α i).toFun)
    (∃ (h h' : EuclideanSpace ℝ (Fin 0) → IterJoin (fun i ↦ (α i).toFun)),
      IsPlot h ∧ IsPlot h' ∧ f ∘ h = f ∘ h' ∧ h ≠ h') ∧
    horizForms 0 f ≠ ⊤ := by
  dsimp only
  let α : Fin 1 → OpenPlot Circle := fun _ ↦ circleExpOpenPlot
  let f := iterJoinMap (fun i ↦ (α i).toFun)
  let h : EuclideanSpace ℝ (Fin 0) → IterJoin (fun i ↦ (α i).toFun) :=
    fun _ ↦ ⟨EuclideanSpace.single (0 : Fin 1) 0, trivial⟩
  let h' : EuclideanSpace ℝ (Fin 0) → IterJoin (fun i ↦ (α i).toFun) :=
    fun _ ↦ ⟨EuclideanSpace.single (0 : Fin 1) (2 * Real.pi), trivial⟩
  have hcomp : f ∘ h = f ∘ h' := by
    funext _
    change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0) =
      Circle.exp ((EuclideanSpace.single (0 : Fin 1) (2 * Real.pi)) 0)
    simp only [PiLp.single_apply, ↓reduceIte]
    exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  have hne : h ≠ h' := by
    intro heq
    have h0 := congrArg
      (fun φ : EuclideanSpace ℝ (Fin 0) → IterJoin (fun i ↦ (α i).toFun) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (φ 0).1) heq
    dsimp only [h, h'] at h0
    change (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (2 * Real.pi)) 0 at h0
    simp only [PiLp.single_apply, ↓reduceIte] at h0
    linarith [Real.pi_pos]
  refine ⟨⟨h, h', isPlot_const, isPlot_const, hcomp, hne⟩, ?_⟩
  intro htop
  have hmem : circleExpCoordZeroForm ∈ horizForms 0 f := htop.ge Submodule.mem_top
  exact build_single_plot_counterexample.2.2.1 hmem

/-- Counterexample to literal Theorem `GENER-COHOM` (`main.tex:508-511`): for the generating family
`fun _ : Fin 1 ↦ circleExpOpenPlot` of `Circle`, `H^1(Circle) ≃ ℝ` is nontrivial whereas
`H^1(IterJoin _)` and `H^1(MultiJoin _)` are both trivial (`Subsingleton`), so neither can be
linearly isomorphic to `H^1(Circle)`. -/
theorem gener_cohom_counterexample :
    let α : Fin 1 → OpenPlot Circle := fun _ ↦ circleExpOpenPlot
    IsGeneratingFamily α ∧
      IsEmpty (RealDeRhamCohomology 1 Circle ≃ₗ[ℝ]
        RealDeRhamCohomology 1 (IterJoin fun i ↦ (α i).toFun)) ∧
      IsEmpty (RealDeRhamCohomology 1 Circle ≃ₗ[ℝ]
        RealDeRhamCohomology 1 (MultiJoin fun i ↦ (α i).toFun)) := by
  dsimp only
  let α : Fin 1 → OpenPlot Circle := fun _ ↦ circleExpOpenPlot
  have hsub_iter : Subsingleton (RealDeRhamCohomology 1 (IterJoin fun i ↦ (α i).toFun)) :=
    DeRhamCohomology.subsingleton_of_starConvex isOpen_univ (starConvex_univ 0)
  have hsub_multi : Subsingleton (RealDeRhamCohomology 1 (MultiJoin fun i ↦ (α i).toFun)) :=
    ((iterJoinEquivMultiJoin (fun i ↦ (α i).toFun)).deRhamCohomologyLinearEquiv
      (k := 1) (V := ℝ)).toEquiv.subsingleton
  refine ⟨isGeneratingFamily_circleExpOpenPlot, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · exact circleVol_cohom_ne_zero (e.injective (hsub_iter.elim _ _))
  · exact circleVol_cohom_ne_zero (e.injective (hsub_multi.elim _ _))

/-- Two-plot counterexample to the unlabelled lemma (`main.tex:496-501`) using the generating family
`![circleExpOpenPlot, circlePlotPos]` of `Circle`: distinct points in `circleExpOpenPlot` lying over
`Circle.exp (π/2)` remain distinct in `Join circleExpOpenPlot.toFun circlePlotPos.toFun`. -/
theorem lemma_two_plot_join_injective_counterexample :
    let α : Fin 2 → OpenPlot Circle := ![circleExpOpenPlot, circlePlotPos]
    IsGeneratingFamily α ∧
      ∃ (h h' : EuclideanSpace ℝ (Fin 0) →
          Join circleExpOpenPlot.toFun circlePlotPos.toFun),
        IsPlot h ∧ IsPlot h' ∧
          joinMap circleExpOpenPlot.toFun circlePlotPos.toFun ∘ h =
            joinMap circleExpOpenPlot.toFun circlePlotPos.toFun ∘ h' ∧ h ≠ h' := by
  dsimp only
  have hgen :
      IsGeneratingFamily (![circleExpOpenPlot, circlePlotPos] : Fin 2 → OpenPlot Circle) := by
    intro m p hp z
    obtain ⟨w, hw, hzw, _, h0, hh0, hfac⟩ := isGeneratingFamily_circleExpOpenPlot p hp z
    exact ⟨w, hw, hzw, 0, h0, hh0, hfac⟩
  refine ⟨hgen, ?_⟩
  let u₁ : circleExpOpenPlot.domain := ⟨EuclideanSpace.single (0 : Fin 1) (Real.pi / 2), trivial⟩
  let u₂ : circleExpOpenPlot.domain :=
    ⟨EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 2), trivial⟩
  let h : EuclideanSpace ℝ (Fin 0) → Join circleExpOpenPlot.toFun circlePlotPos.toFun :=
    fun _ ↦ joinInl circleExpOpenPlot.toFun circlePlotPos.toFun u₁
  let h' : EuclideanSpace ℝ (Fin 0) → Join circleExpOpenPlot.toFun circlePlotPos.toFun :=
    fun _ ↦ joinInl circleExpOpenPlot.toFun circlePlotPos.toFun u₂
  have hcomp :
      joinMap circleExpOpenPlot.toFun circlePlotPos.toFun ∘ h =
        joinMap circleExpOpenPlot.toFun circlePlotPos.toFun ∘ h' := by
    funext _
    change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (Real.pi / 2)) 0) =
      Circle.exp ((EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 2)) 0)
    simp only [PiLp.single_apply, ↓reduceIte]
    exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  have hnot_miss : ∀ v : circlePlotPos.domain,
      circlePlotPos.toFun v ≠ Circle.exp (Real.pi / 2) := by
    intro v hv
    let v0 : EuclideanSpace ℝ (Fin 1) := v.1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hv
    have hv' : v0 0 = (k : ℝ) * (2 * Real.pi) := by
      change v0 0 + Real.pi / 2 = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) at hk
      linarith
    have hv_dom := (mem_circleChartDomain_iff v0).mp v.2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hlt : k < 1 := by exact_mod_cast hk_lt
    have hgt : 0 < k := by exact_mod_cast hk_gt
    omega
  have hne : h ≠ h' := by
    classical
    intro heq
    let sep := joinDesc
      (fun u : circleExpOpenPlot.domain ↦
        if circleExpOpenPlot.toFun u = Circle.exp (Real.pi / 2) then
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u.1
        else 0)
      (fun _ : circlePlotPos.domain ↦ (0 : ℝ))
      (fun p ↦ ite_eq_right_iff.mpr fun hc ↦ False.elim ((p.2.trans_ne (hnot_miss p.1.2)) hc))
    have hval := congrArg (fun φ : EuclideanSpace ℝ (Fin 0) → _ ↦ sep (φ 0)) heq
    simp only [h, h', sep, joinDesc_joinInl] at hval
    have he1 : circleExpOpenPlot.toFun u₁ = Circle.exp (Real.pi / 2) := by
      change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (Real.pi / 2)) 0) =
        Circle.exp (Real.pi / 2)
      simp only [PiLp.single_apply, ↓reduceIte]
    have he2 : circleExpOpenPlot.toFun u₂ = Circle.exp (Real.pi / 2) := by
      change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 2)) 0) =
        Circle.exp (Real.pi / 2)
      simp only [PiLp.single_apply, ↓reduceIte]
      exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
    simp only [he1, he2, ↓reduceIte, u₁, u₂] at hval
    change (EuclideanSpace.single (0 : Fin 1) (Real.pi / 2)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (5 * Real.pi / 2)) 0 at hval
    simp only [PiLp.single_apply, ↓reduceIte] at hval
    linarith [Real.pi_pos]
  exact ⟨h, h', isPlot_const, isPlot_const, hcomp, hne⟩

end Erratum2GenerCohom

/-! ### 3. Counterexamples for Lemma (`main.tex:594`), `DEF2-CUP`, and `SPANIER` -/

section Erratum3CupAndSpanier

/-- Counterexample to the proof step (`main.tex:609`) for $0$-forms: on `ℝ × ℝ`, the projection
pullback $p_1^* (\mathrm{id}_{\mathbb{R}})$ does not factor as $p_2^* \theta_2$. -/
theorem prod_snd_pullback_eq_fst_pullback_zeroForm_false :
    ¬ ∃ θ₂ : RealDifferentialForm 0 ℝ,
      DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_snd θ₂ =
        DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_fst
          ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ)) := by
  rintro ⟨θ₂, hθ₂⟩
  let q₀ : EuclideanSpace ℝ (Fin 0) → ℝ × ℝ := fun _ ↦ (0, 0)
  let q₁ : EuclideanSpace ℝ (Fin 0) → ℝ × ℝ := fun _ ↦ (1, 0)
  have h0 := congrArg (fun f : RealDifferentialForm 0 (ℝ × ℝ) ↦ f.evalPlot q₀ isPlot_const 0 ![])
    hθ₂
  have h1 := congrArg (fun f : RealDifferentialForm 0 (ℝ × ℝ) ↦ f.evalPlot q₁ isPlot_const 0 ![])
    hθ₂
  have heq :
      (DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_snd θ₂).evalPlot q₀ isPlot_const 0 ![] =
      (DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_snd θ₂).evalPlot q₁ isPlot_const 0 ![] := by
    simp only [DifferentialForm.pullback_evalPlot]
    rfl
  rw [h0, h1] at heq
  change (0 : ℝ) = 1 at heq
  exact zero_ne_one heq

/-- Counterexample to the proof step (`main.tex:609`) for $1$-forms: on `ℝ × ℝ`, the projection
pullback $p_1^* dx$ does not factor as $p_2^* \theta_2$. -/
theorem prod_snd_pullback_eq_fst_pullback_oneForm_false :
    ¬ ∃ θ₂ : RealDifferentialForm 1 ℝ,
      DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_snd θ₂ =
        DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_fst DifferentialForm.dx := by
  rintro ⟨θ₂, hθ₂⟩
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let q : EuclideanSpace ℝ (Fin 1) → ℝ × ℝ := fun z ↦ (proj₀ z, 0)
  have hq : IsPlot q := (proj₀.contDiff.dSmooth.prodMk dSmooth_const).isPlot
  have hval := congrArg (fun f : RealDifferentialForm 1 (ℝ × ℝ) ↦ f.evalPlot q hq 0 (fun _ ↦ e₀))
    hθ₂
  have hsnd : Prod.snd ∘ q = (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := rfl
  have hfst : Prod.fst ∘ q = ⇑proj₀ := rfl
  have hlhs : (DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_snd θ₂).evalPlot q hq 0
      (fun _ ↦ e₀) = 0 := by
    rw [DifferentialForm.pullback_evalPlot, θ₂.evalPlot_congr (hp₂ := isPlot_const) hsnd,
      θ₂.evalPlot_const_succ]
    rfl
  have hrhs : (DifferentialForm.pullback (X := ℝ × ℝ) dSmooth_fst DifferentialForm.dx).evalPlot
      q hq 0 (fun _ ↦ e₀) = 1 := by
    rw [DifferentialForm.pullback_evalPlot, DifferentialForm.dx_evalPlot_apply, hfst, proj₀.fderiv]
    simp [proj₀, e₀]
  rw [hlhs, hrhs] at hval
  exact zero_ne_one hval

/-- Coordinate `0`-form `t ↦ t 0` on `circlePlotPos.domain = (0, 2π)`. -/
def circleThetaPosForm : RealDifferentialForm 0 circlePlotPos.domain :=
  DifferentialForm.ofDSmoothMap
    ⟨fun t : circleChartDomain ↦ t.1 0,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val⟩

/-- `circleThetaPosForm` viewed as a `circlePlotPos`-horizontal `0`-form. -/
def circleThetaPosHoriz : horizForms 0 circlePlotPos.toFun :=
  (horizFormsEquivOfInjective 0 circlePlotPos_injective).symm circleThetaPosForm

private lemma extDeriv_circleThetaPos :
    DifferentialForm.extDeriv circleThetaPosHoriz.1 =
      DifferentialForm.pullback circlePlotPos.dSmooth_toFun circleVol := by
  have hcoord_aux : DSmooth (fun t : circleChartDomain ↦ t.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val
  let coord : circlePlotPos.domain → ℝ := fun t : circleChartDomain ↦ t.1 0
  have hcoord : DSmooth coord := hcoord_aux
  have h1 : circleThetaPosHoriz.1 = circleThetaPosForm := rfl
  have h2 : circleThetaPosForm =
      DifferentialForm.pullback hcoord
        ((DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ)) := by
    ext m p hp z v
    dsimp only [circleThetaPosForm]
    rw [DifferentialForm.ofDSmoothMap_evalPlot, DifferentialForm.pullback_evalPlot,
      DifferentialForm.zeroFormLinearEquiv_symm_evalPlot]
    rfl
  have hshift_aux : DSmooth (fun t : circleChartDomain ↦ t.1 0 + Real.pi / 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.add
      contDiff_const).dSmooth.comp dSmooth_subtype_val)
  let shift : circlePlotPos.domain → ℝ := fun t : circleChartDomain ↦ t.1 0 + Real.pi / 2
  have hshift_ds : DSmooth shift := hshift_aux
  have hshift :
      DifferentialForm.pullback circlePlotPos.dSmooth_toFun circleVol =
        DifferentialForm.pullback hshift_ds DifferentialForm.dx := by
    rw [← pullback_circleExp_circleVol,
      ← DifferentialForm.pullback_comp_apply hshift_ds dSmooth_circleExp]
    rfl
  rw [h1, h2, ← DifferentialForm.pullback_extDeriv,
    DifferentialForm.extDeriv_zeroFormLinearEquiv_symm_id, hshift]
  ext m p hp z v
  simp only [DifferentialForm.pullback_evalPlot]
  change fderiv ℝ (fun y ↦ coord (p y)) z (v 0) =
    fderiv ℝ (fun y ↦ coord (p y) + Real.pi / 2) z (v 0)
  rw [fderiv_add_const]

/-- `(circleVol, circleThetaPosHoriz)` is a valid second relative $1$-cocycle for `circlePlotPos`.
-/
theorem circleCocyclePos_mem_closed :
    ((circleVol, circleThetaPosHoriz) : SecondRelForms 1 circlePlotPos.toFun) ∈
      secondRelClosedForms 1 circlePlotPos.toFun circlePlotPos.dSmooth_toFun := by
  rw [mem_secondRelClosedForms_iff_components]
  refine ⟨circleVol_mem_closedForms, ?_⟩
  dsimp only
  rw [horizShiftExtDeriv_succ 0]
  exact Subtype.ext extDeriv_circleThetaPos.symm

/-- Counterexample to Lemma `main.tex:594-598` on `circleCharts`: the `circlePlotPos`-horizontal
$0$-form `circleThetaPosHoriz` (`θ(t) = t` on `(0, 2π)`) does not extend to any $0$-form on
`Join circlePlotPos.toFun circlePlotNeg.toFun`. -/
theorem lemma11_1_join_extension_false :
    ¬ ∃ θtilde : RealDifferentialForm 0 (Join circlePlotPos.toFun circlePlotNeg.toFun),
      DifferentialForm.pullback dSmooth_joinInl θtilde = circleThetaPosHoriz.1 := by
  rintro ⟨θtilde, hθtilde⟩
  let s : ℝ → ℝ := fun x ↦ Real.pi + x / (1 + x ^ 2)
  have hs_bounds : ∀ x : ℝ, Real.pi - 1 / 2 ≤ s x ∧ s x ≤ Real.pi + 1 / 2 := fun x ↦ by
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hup : x / (1 + x ^ 2) ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (x - 1)])
    have hlo : -(1 / 2 : ℝ) ≤ x / (1 + x ^ 2) :=
      (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (x + 1)])
    dsimp only [s]; constructor <;> linarith
  have hs_mem : ∀ x : ℝ, EuclideanSpace.single (0 : Fin 1) (s x) ∈ circleChartDomain := fun x ↦ by
    rw [mem_circleChartDomain_iff]; simp only [PiLp.single_apply, ↓reduceIte]
    have hb := hs_bounds x; constructor <;> linarith [Real.pi_gt_three]
  let qs : ℝ → circlePlotNeg.domain := fun x ↦ ⟨EuclideanSpace.single (0 : Fin 1) (s x), hs_mem x⟩
  have hqs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (s x)) := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (s x)) = ⇑L ∘ s := by
      funext x; ext j; rw [Fin.fin_one_eq_zero j]; simp [L]
    rw [hL]
    have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s :=
      contDiff_const.add (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
        fun x ↦ by positivity)
    exact L.contDiff.comp hs_cd
  have hqs_ds : DSmooth qs := hqs_cd.dSmooth.subtype_mk hs_mem
  let f : DSmoothMap (Join circlePlotPos.toFun circlePlotNeg.toFun) ℝ :=
    DifferentialForm.zeroFormLinearEquiv (Join circlePlotPos.toFun circlePlotNeg.toFun) ℝ θtilde
  have hf_cont : Continuous (fun x : ℝ ↦ f (joinInr _ _ (qs x))) := by
    let g : ℝ → ℝ := fun x ↦ f (joinInr _ _ (qs x))
    have hg_ds : DSmooth g := f.dSmooth.comp (dSmooth_joinInr.comp hqs_ds)
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have heq : g = (g ∘ ⇑proj₀) ∘ ⇑L := funext fun x ↦ by simp [proj₀, L]
    change Continuous g
    rw [heq]
    exact ((isPlot_iff_contDiff.mp
      (hg_ds 1 proj₀ proj₀.contDiff.isPlot)).comp L.contDiff).continuous
  have hpos_val : ∀ x : ℝ, 0 < x → f (joinInr _ _ (qs x)) = x / (1 + x ^ 2) := fun x hx ↦ by
    have hden : 0 < 1 + x ^ 2 := by positivity
    have hrat_pos : 0 < x / (1 + x ^ 2) := div_pos hx hden
    have hs_sub_mem : EuclideanSpace.single (0 : Fin 1) (s x - Real.pi) ∈ circleChartDomain := by
      rw [mem_circleChartDomain_iff]; simp only [PiLp.single_apply, ↓reduceIte]
      have hb := hs_bounds x
      have hsx : s x - Real.pi = x / (1 + x ^ 2) := by dsimp only [s]; ring
      rw [hsx]; constructor <;> linarith [Real.pi_gt_three]
    let t₀ : circlePlotPos.domain :=
      ⟨EuclideanSpace.single (0 : Fin 1) (s x - Real.pi), hs_sub_mem⟩
    have hjoin : joinInr circlePlotPos.toFun circlePlotNeg.toFun (qs x) =
        joinInl circlePlotPos.toFun circlePlotNeg.toFun t₀ := by
      refine (joinInl_eq_joinInr ?_).symm
      change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (s x - Real.pi)) 0 + Real.pi / 2) =
        Circle.exp ((EuclideanSpace.single (0 : Fin 1) (s x)) 0 - Real.pi / 2)
      simp only [PiLp.single_apply, ↓reduceIte]
      congr 1; ring
    rw [hjoin]
    have hf_eq : f (joinInl _ _ t₀) =
        (DifferentialForm.pullback dSmooth_joinInl θtilde).evalPlot
          (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) isPlot_const 0 ![] := by
      simp only [f, DifferentialForm.zeroFormLinearEquiv_apply, DifferentialForm.pullback_evalPlot]
      rfl
    rw [hf_eq, hθtilde]
    simp only [circleThetaPosHoriz, horizFormsEquivOfInjective_symm_coe, circleThetaPosForm,
      DifferentialForm.ofDSmoothMap_evalPlot, ContinuousAlternatingMap.constOfIsEmpty_apply]
    change (EuclideanSpace.single (0 : Fin 1) (s x - Real.pi)) 0 = x / (1 + x ^ 2)
    simp only [PiLp.single_apply, ↓reduceIte, s]
    ring
  have hneg_val : ∀ x : ℝ, x < 0 → f (joinInr _ _ (qs x)) = 2 * Real.pi + x / (1 + x ^ 2) :=
    fun x hx ↦ by
      have hden : 0 < 1 + x ^ 2 := by positivity
      have hrat_neg : x / (1 + x ^ 2) < 0 := div_neg_of_neg_of_pos hx hden
      have hs_add_mem : EuclideanSpace.single (0 : Fin 1) (s x + Real.pi) ∈ circleChartDomain := by
        rw [mem_circleChartDomain_iff]; simp only [PiLp.single_apply, ↓reduceIte]
        have hb := hs_bounds x
        have hsx : s x + Real.pi = 2 * Real.pi + x / (1 + x ^ 2) := by dsimp only [s]; ring
        rw [hsx]; constructor <;> linarith [Real.pi_gt_three]
      let t₀ : circlePlotPos.domain :=
        ⟨EuclideanSpace.single (0 : Fin 1) (s x + Real.pi), hs_add_mem⟩
      have hjoin : joinInr circlePlotPos.toFun circlePlotNeg.toFun (qs x) =
          joinInl circlePlotPos.toFun circlePlotNeg.toFun t₀ := by
        refine (joinInl_eq_joinInr ?_).symm
        change Circle.exp ((EuclideanSpace.single (0 : Fin 1) (s x + Real.pi)) 0 + Real.pi / 2) =
          Circle.exp ((EuclideanSpace.single (0 : Fin 1) (s x)) 0 - Real.pi / 2)
        simp only [PiLp.single_apply, ↓reduceIte]
        exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
      rw [hjoin]
      have hf_eq : f (joinInl _ _ t₀) =
          (DifferentialForm.pullback dSmooth_joinInl θtilde).evalPlot
            (fun _ : EuclideanSpace ℝ (Fin 0) ↦ t₀) isPlot_const 0 ![] := by
        simp only [f, DifferentialForm.zeroFormLinearEquiv_apply,
          DifferentialForm.pullback_evalPlot]
        rfl
      rw [hf_eq, hθtilde]
      simp only [circleThetaPosHoriz, horizFormsEquivOfInjective_symm_coe, circleThetaPosForm,
        DifferentialForm.ofDSmoothMap_evalPlot, ContinuousAlternatingMap.constOfIsEmpty_apply]
      change (EuclideanSpace.single (0 : Fin 1) (s x + Real.pi)) 0 = 2 * Real.pi + x / (1 + x ^ 2)
      simp only [PiLp.single_apply, ↓reduceIte, s]
      ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) 1 one_pos
  let ε : ℝ := min δ 1 / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_δ : ε < δ := by
    have hpos_min : 0 < min δ 1 := lt_min hδ_pos one_pos
    dsimp only [ε]
    linarith [min_le_left δ 1]
  have h1 : |f (joinInr _ _ (qs ε)) - f (joinInr _ _ (qs 0))| < 1 :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_δ)
  have h2 : |f (joinInr _ _ (qs (-ε))) - f (joinInr _ _ (qs 0))| < 1 :=
    hδ (by simpa [Real.dist_eq, abs_neg, abs_of_pos hε_pos] using hε_lt_δ)
  have hdiff : |f (joinInr _ _ (qs (-ε))) - f (joinInr _ _ (qs ε))| < 2 := by
    have htri := abs_add_le (f (joinInr _ _ (qs (-ε))) - f (joinInr _ _ (qs 0)))
      (f (joinInr _ _ (qs 0)) - f (joinInr _ _ (qs ε)))
    rw [show (f (joinInr _ _ (qs (-ε))) - f (joinInr _ _ (qs 0))) +
        (f (joinInr _ _ (qs 0)) - f (joinInr _ _ (qs ε))) =
        f (joinInr _ _ (qs (-ε))) - f (joinInr _ _ (qs ε)) by ring,
      abs_sub_comm (f (joinInr _ _ (qs 0))) (f (joinInr _ _ (qs ε)))] at htri
    linarith
  rw [hneg_val (-ε) (by linarith), hpos_val ε hε_pos] at hdiff
  have hden : 0 < 1 + ε ^ 2 := by positivity
  have hε_div : ε / (1 + ε ^ 2) ≤ 1 / 2 :=
    (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (ε - 1)])
  have hneg_eq : (-ε) / (1 + (-ε) ^ 2) = -(ε / (1 + ε ^ 2)) := by ring
  rw [hneg_eq] at hdiff
  have hge : 2 * Real.pi - 1 ≤ |2 * Real.pi + -(ε / (1 + ε ^ 2)) - ε / (1 + ε ^ 2)| := by
    have hle := le_abs_self (2 * Real.pi + -(ε / (1 + ε ^ 2)) - ε / (1 + ε ^ 2))
    linarith
  linarith [Real.pi_gt_three]

/-- `joinMap circlePlotPos.toFun circlePlotNeg.toFun` is injective on the binary join of the two
circle charts. -/
theorem joinMap_circleCharts_injective :
    Function.Injective (joinMap circlePlotPos.toFun circlePlotNeg.toFun) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ (h :
      joinMap circlePlotPos.toFun circlePlotNeg.toFun (joinProj _ _ s₁) =
        joinMap circlePlotPos.toFun circlePlotNeg.toFun (joinProj _ _ s₂)) ↦ ?_) h
  cases s₁ with
  | inl u₁ =>
    cases s₂ with
    | inl u₂ => exact congrArg (joinInl _ _) (circlePlotPos_injective h)
    | inr v₂ => exact joinInl_eq_joinInr h
  | inr v₁ =>
    cases s₂ with
    | inl u₂ =>
      change circlePlotNeg.toFun v₁ = circlePlotPos.toFun u₂ at h
      exact (joinInl_eq_joinInr h.symm).symm
    | inr v₂ => exact congrArg (joinInr _ _) (circlePlotNeg_injective h)

/-- Counterexample to the exactness step (`main.tex:687-706`) in the printed well-definedness proof
for `DEF2-CUP`: `circleVol` pulled back to `Join circlePlotPos.toFun circlePlotNeg.toFun` is not
exact in either horizontal or full differential forms (`[circleVol] ≠ 0` in `H^1(Circle)`). -/
theorem prop11_3_step_joinMap_pullback_exact_false :
    (¬ ∃ θtilde : horizForms 0 (joinMap circlePlotPos.toFun circlePlotNeg.toFun),
      horizPullback 1 (joinMap circlePlotPos.toFun circlePlotNeg.toFun)
          (dSmooth_joinMap circlePlotPos.dSmooth_toFun circlePlotNeg.dSmooth_toFun) circleVol =
        horizExtDeriv 0 (joinMap circlePlotPos.toFun circlePlotNeg.toFun) θtilde) ∧
    (¬ ∃ θtilde : RealDifferentialForm 0 (Join circlePlotPos.toFun circlePlotNeg.toFun),
      DifferentialForm.pullback
          (dSmooth_joinMap circlePlotPos.dSmooth_toFun circlePlotNeg.dSmooth_toFun) circleVol =
        DifferentialForm.extDeriv θtilde) := by
  have hsub : IsSubduction (joinMap circlePlotPos.toFun circlePlotNeg.toFun) := by
    have hsub_iter := isSubduction_iterJoinMap_of_isGeneratingFamily circleCharts
      isGeneratingFamily_circleCharts
    exact hsub_iter
  have h1 : ¬ ∃ θtilde : horizForms 0 (joinMap circlePlotPos.toFun circlePlotNeg.toFun),
      horizPullback 1 (joinMap circlePlotPos.toFun circlePlotNeg.toFun)
          (dSmooth_joinMap circlePlotPos.dSmooth_toFun circlePlotNeg.dSmooth_toFun) circleVol =
        horizExtDeriv 0 (joinMap circlePlotPos.toFun circlePlotNeg.toFun) θtilde := by
    rintro ⟨θtilde, hθ⟩
    have hcoh : horizPullbackCohom 1 (joinMap circlePlotPos.toFun circlePlotNeg.toFun)
        (dSmooth_joinMap circlePlotPos.dSmooth_toFun circlePlotNeg.dSmooth_toFun)
        (DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩) = 0 := by
      rw [horizPullbackCohom_mk, horizCohomMk_eq_zero_iff, mem_horizExactForms_succ_iff]
      exact ⟨θtilde, hθ.symm⟩
    have h0 : DeRhamCohomology.mk ⟨circleVol, circleVol_mem_closedForms⟩ = 0 :=
      (subductionHorizCohomEquiv 1 hsub).injective (hcoh.trans (map_zero _).symm)
    exact circleVol_cohom_ne_zero h0
  refine ⟨h1, fun ⟨θtilde, hθ⟩ ↦ h1 ⟨⟨θtilde, ?_⟩, Subtype.ext hθ⟩⟩
  rw [horizForms_eq_top_of_injective (k := 0) joinMap_circleCharts_injective]
  exact Submodule.mem_top

/-- **No-go counterexample for literal `DEF2-CUP` (`main.tex:646`) and `SPANIER` (`main.tex:740`)**:
on the 4D non-Hausdorff manifold `NonHausdorffManifold` with the two injective contractible charts
`nhOpenPlot₀`, `nhOpenPlot₁`, there exists no bilinear (or even arbitrary) product
`SecondRelCohomology 1 nhOpenPlot₀ → SecondRelCohomology 1 nhOpenPlot₁ → SecondRelCohomology 2 ...`
compatible with the absolute cup product via `secondRelProjCohom`. -/
theorem no_natural_secondRelCup_on_nhCharts :
    ¬ ∃ cup :
        SecondRelCohomology 1 nhOpenPlot₀.toFun nhOpenPlot₀.dSmooth_toFun →
        SecondRelCohomology 1 nhOpenPlot₁.toFun nhOpenPlot₁.dSmooth_toFun →
        SecondRelCohomology 2 (joinMap nhOpenPlot₀.toFun nhOpenPlot₁.toFun)
          (dSmooth_joinMap nhOpenPlot₀.dSmooth_toFun nhOpenPlot₁.dSmooth_toFun),
        ∀ a b,
          secondRelProjCohom 2 (joinMap nhOpenPlot₀.toFun nhOpenPlot₁.toFun)
              (dSmooth_joinMap nhOpenPlot₀.dSmooth_toFun nhOpenPlot₁.dSmooth_toFun) (cup a b) =
            DeRhamCohomology.cup
              (secondRelProjCohom 1 nhOpenPlot₀.toFun nhOpenPlot₀.dSmooth_toFun a)
              (secondRelProjCohom 1 nhOpenPlot₁.toFun nhOpenPlot₁.dSmooth_toFun b) := by
  rintro ⟨cup, hspanier⟩
  have hsurj₀ : Function.Surjective
      (secondRelProjCohom 1 nhOpenPlot₀.toFun nhOpenPlot₀.dSmooth_toFun) :=
    secondRelProjCohom_surjective_of_horizPullbackCohom_eq_zero 1 nhOpenPlot₀.toFun
      nhOpenPlot₀.dSmooth_toFun (horizPullbackCohom_nhCharts_eq_zero 0 0)
  have hsurj₁ : Function.Surjective
      (secondRelProjCohom 1 nhOpenPlot₁.toFun nhOpenPlot₁.dSmooth_toFun) :=
    secondRelProjCohom_surjective_of_horizPullbackCohom_eq_zero 1 nhOpenPlot₁.toFun
      nhOpenPlot₁.dSmooth_toFun (horizPullbackCohom_nhCharts_eq_zero 1 0)
  obtain ⟨a, ha⟩ := hsurj₀ (DeRhamCohomology.mk ⟨nhForm₀, nhForm₀_mem_closedForms⟩)
  obtain ⟨b, hb⟩ := hsurj₁ (DeRhamCohomology.mk ⟨nhForm₁, nhForm₁_mem_closedForms⟩)
  have hsub : Subsingleton (SecondRelCohomology 2 (joinMap nhOpenPlot₀.toFun nhOpenPlot₁.toFun)
      (dSmooth_joinMap nhOpenPlot₀.dSmooth_toFun nhOpenPlot₁.dSmooth_toFun)) :=
    subsingleton_secondRelCohomology_iterJoin_of_isGeneratingFamily nhCharts
      isGeneratingFamily_nhCharts 2
  have hzero : cup a b = 0 := hsub.elim _ _
  have hcup := hspanier a b
  rw [hzero, map_zero, ha, hb] at hcup
  exact cup_nhForm₀_nhForm₁_ne_zero hcup.symm

end Erratum3CupAndSpanier

/-! ### 4. Counterexamples for literal Theorem `BOUND` (`main.tex:786`) -/

section Erratum4Bound

/-- Literal `cupLength Circle ≤ hcat Circle` fails because `hcat Circle = 0 < 1 = cupLength Circle`.
-/
theorem not_cupLength_le_hcat_circle : ¬ cupLength Circle ≤ hcat Circle := by
  rw [cupLength_circle_eq_one, hcat_circle_eq_zero]
  norm_num

/-- Literal `cupLength (DiffeologicalTorus a) ≤ hcat (DiffeologicalTorus a)` fails for
irrational `a` because
`hcat (DiffeologicalTorus a) = 0 < 1 = cupLength (DiffeologicalTorus a)`. -/
theorem not_cupLength_le_hcat_irrationalTorus {a : ℝ} (ha : Irrational a) :
    ¬ cupLength (DiffeologicalTorus a) ≤ hcat (DiffeologicalTorus a) := by
  rw [cupLength_irrationalTorus_eq_one ha, hcat_irrationalTorus_eq_zero a]
  norm_num

/-- Even using horizontal cohomology and injective Euclidean charts,
`cupLength X ≤ hcatHoriz X` fails on `NonHausdorffManifold` (`hcatHoriz ≤ 1 < 2 ≤ cupLength`). -/
theorem not_cupLength_le_hcatHoriz_nonHausdorffManifold :
    ¬ cupLength NonHausdorffManifold ≤ hcatHoriz NonHausdorffManifold :=
  not_le_of_gt hcatHoriz_lt_cupLength_nonHausdorffManifold

/-- The two-chart atlas `nhCharts` of `NonHausdorffManifold` does not satisfy horizontal
Mayer-Vietoris surjectivity `HasMayerVietorisSurj`. -/
theorem not_hasMayerVietorisSurj_nhCharts :
    ¬ HasMayerVietorisSurj nhOpenPlot₀.toFun nhOpenPlot₁.toFun := by
  intro hmv
  have hmv_le : hcatMV NonHausdorffManifold ≤ 1 :=
    hcatMV_le nhCharts isGeneratingFamily_nhCharts isHorizCohomNull_nhCharts
      ((hasIterMayerVietorisSurj_two_iff (fun i ↦ (nhCharts i).toFun)).mpr hmv)
  have hbad : (2 : ℕ∞) ≤ 1 :=
    two_le_cupLength_nonHausdorffManifold.trans
      ((cupLength_le_hcatMV NonHausdorffManifold).trans hmv_le)
  norm_num at hbad

end Erratum4Bound

/-! ### 5. Counterexamples for Example 12.7 (`main.tex:817-824`) -/

section Erratum5IrrationalTorus

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The first Lie algebra cohomology of the abelian real Lie algebra `ℝ` with coefficients in the
trivial Lie module `TrivialLieModule ℝ ℝ ℝ` is isomorphic to `ℝ` (not `0` as stated in
`main.tex:819`). -/
def abelianRealLieFirstCohomologyEquiv :
    TauCeti.LieModule.Cohomology.firstCohomology ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) ≃ₗ[ℝ] ℝ :=
  let evalCocycle :
      TauCeti.LieModule.Cohomology.oneCocycle ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ TrivialLieModule.equiv ℝ ℝ ℝ (f.1 1)
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
  let eval :
      TauCeti.LieModule.Cohomology.firstCohomology ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) →ₗ[ℝ] ℝ :=
    TauCeti.LieModule.Cohomology.firstCohomologyLift ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) evalCocycle
      fun m ↦ by
        simp only [evalCocycle, LinearMap.coe_mk, AddHom.coe_mk,
          TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe, TauCeti.LieModule.Cohomology.d₀₁_apply,
          trivial_lie_zero, map_zero]
  LinearEquiv.ofBijective eval ⟨by
    intro c₁ c₂ hc
    rw [← sub_eq_zero]
    obtain ⟨f, hf⟩ :=
      TauCeti.LieModule.Cohomology.firstCohomologyMk_surjective ℝ ℝ (TrivialLieModule ℝ ℝ ℝ)
        (c₁ - c₂)
    have h0 : eval (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
    rw [← hf] at h0 ⊢
    dsimp only [eval] at h0
    rw [TauCeti.LieModule.Cohomology.firstCohomologyLift_mk] at h0
    dsimp only [evalCocycle, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hf1 : f.1 1 = 0 := (TrivialLieModule.equiv ℝ ℝ ℝ).injective (by simp [h0])
    have hf0 : f = 0 := by
      apply Subtype.ext
      refine LinearMap.ext fun x ↦ ?_
      have hx : f.1 (x • (1 : ℝ)) = 0 := by rw [LinearMap.map_smul, hf1, smul_zero]
      simpa using hx
    rw [hf0, map_zero],
    fun r ↦ by
      let l : LieModule.Cohomology.oneCochain ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) :=
        (TrivialLieModule.equiv ℝ ℝ ℝ).symm.toLinearMap
      have hl : l ∈ TauCeti.LieModule.Cohomology.oneCocycle ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) := by
        rw [TauCeti.LieModule.Cohomology.mem_oneCocycle_iff]
        intro x y
        rw [trivial_lie_zero ℝ (TrivialLieModule ℝ ℝ ℝ) x (l y),
          trivial_lie_zero ℝ (TrivialLieModule ℝ ℝ ℝ) y (l x), sub_self,
          show (⁅x, y⁆ : ℝ) = 0 by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self],
          map_zero]
      refine ⟨TauCeti.LieModule.Cohomology.firstCohomologyMk ℝ ℝ (TrivialLieModule ℝ ℝ ℝ)
        (r • ⟨l, hl⟩), ?_⟩
      dsimp only [eval]
      rw [TauCeti.LieModule.Cohomology.firstCohomologyLift_mk]
      simp [evalCocycle, l]⟩

/-- The first Lie algebra cohomology `H^1(ℝ, ℝ)` with trivial coefficients is nontrivial. -/
theorem nontrivial_abelianRealLieFirstCohomology :
    Nontrivial (TauCeti.LieModule.Cohomology.firstCohomology ℝ ℝ (TrivialLieModule ℝ ℝ ℝ)) :=
  abelianRealLieFirstCohomologyEquiv.symm.injective.nontrivial

/-- For irrational `a`, `H^1(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ` is nontrivial (refuting
`H^1(𝕋_a) = 0` in `main.tex:820-822`). -/
theorem nontrivial_irrationalTorus_cohomOne {a : ℝ} (ha : Irrational a) :
    Nontrivial (RealDeRhamCohomology 1 (DiffeologicalTorus a)) :=
  (irrationalTorusCohomOneEquiv ha).symm.injective.nontrivial

/-- For irrational `a`, `cupLength (DiffeologicalTorus a) ≠ 0` (refuting `cup 𝕋_a = 0` in
`main.tex:822`). -/
theorem cupLength_irrationalTorus_ne_zero {a : ℝ} (ha : Irrational a) :
    cupLength (DiffeologicalTorus a) ≠ 0 := by
  rw [cupLength_irrationalTorus_eq_one ha]
  exact one_ne_zero

end Erratum5IrrationalTorus

end Papers.arxiv_2306_06478
