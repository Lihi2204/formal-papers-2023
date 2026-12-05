module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.GreenFramework

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Open-Domain Elliptic Dirichlet BVP and General FAP–Green Identity (`arXiv:2306.08353v1`)

This module formalizes the unbounded-domain extension of the Section III-B (`section3.tex`,
lines 159–281) Dirichlet BVP framework of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v1`) under
standard Lean axioms:

- **Continuous linear projection/embedding helpers** (`verticalPartCLM`, `parallelPartCLM`,
  `joinAmbientZeroCLM`, `isOpen_channelHalfSpace`),
- **General open-domain elliptic Dirichlet BVP expectation theorem**
  (`integral_stopped_eq_of_solvesEllipticDirichletBVP`, `\label{main-1}`): extends the
  bounded-domain Dynkin theorem `integral_stopped_eq_of_solvesEllipticDirichletBVP_of_isBounded`
  from `DynkinFormula` via interior bounded open exhaustion and dominated convergence to arbitrary
  open domains `U ⊆ ℝ^D` (including the unbounded absorbing half-space `channelHalfSpace d`) for
  bounded continuous-to-the-boundary `C²` solutions of `SolvesEllipticDirichletBVP U v σ₀ g ϕ`,
- **Fundamental FAP density / elliptic Green normal-derivative theorem**
  (`fapDensity_eq_abs_greenNormalDeriv`, `\label{general-green-2}`, `\label{eq:main}`): derives
  `fapDensity d (v / σ₀²) lam (y - xPar) = |∂G(x, (y, 0))/∂n_y|` from purely deterministic PDE
  Dirichlet BVP solvability and Green boundary integral representation.

The concrete 3D planar half-space PDE verification and end-to-end instantiation on
`driftDiffusionGreen3D` are formalized in `Papers.«arxiv-2306.08353».Green3DPoissonExt` and
`Papers.«arxiv-2306.08353».HalfSpaceGreenBVP`.

## Main declarations

- `Papers.«arxiv-2306.08353».verticalPartCLM`,
  `Papers.«arxiv-2306.08353».parallelPartCLM`,
  `Papers.«arxiv-2306.08353».joinAmbientZeroCLM`,
  `Papers.«arxiv-2306.08353».isOpen_channelHalfSpace`
- `Papers.«arxiv-2306.08353».integral_stopped_eq_of_solvesEllipticDirichletBVP`
- `Papers.«arxiv-2306.08353».fapDensity_eq_abs_greenNormalDeriv`

## Source correspondence

- `section3.tex`, lines 231–281 (`\label{main-1}`, `\label{general-green}`, `\label{eq:H2}`,
  `\label{general-green-2}`, `\label{eq:main}`).

## Formalization notes

See `README.md#formalization-notes` §1 for the inward-drift requirement `verticalPart v < 0`
ensuring almost sure boundary hitting (`P^x(τ < ∞) = 1`) on `channelHalfSpace d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Bornology Filter InformationTheory InnerProductSpace MeasureTheory Metric ProbabilityTheory
  Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Open-Domain Elliptic Dirichlet BVP via Bounded Interior Exhaustion -/

section OpenDomainDirichletBVP

private lemma firstExitTime_drifted_congr' {D : ℕ} {Ω : Type*}
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (U : Set (EuclideanSpace ℝ (Fin D)))
    {B W : Fin D → ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ i t, B i t ω = W i t ω) :
    firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω =
      firstExitTime (driftedIsotropicBrownian x v σ₀ W) U ω := by
  have hp : ∀ t, driftedIsotropicBrownian x v σ₀ B t ω = driftedIsotropicBrownian x v σ₀ W t ω :=
    fun t ↦ by ext i; simp [driftedIsotropicBrownian_apply, h i t]
  simp only [firstExitTime_apply, hp]

private lemma coe_untopD_of_ne_top {α : Type*} (d : α) {x : WithTop α} (hx : x ≠ ⊤) :
    ((x.untopD d : α) : WithTop α) = x := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [← ha, WithTop.untopD_coe]

/-- Continuous linear map extracting the vertical coordinate `verticalPart`. -/
def verticalPartCLM (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  { toFun := verticalPart
    map_add' := fun _ _ ↦ by simp [verticalPart_apply]
    map_smul' := fun _ _ ↦ by simp [verticalPart_apply] :
      EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ }.toContinuousLinearMap

/-- Coercion of `verticalPartCLM d` to `verticalPart`. -/
@[simp]
theorem coe_verticalPartCLM (d : ℕ) :
    (verticalPartCLM d : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) = verticalPart := by rfl

/-- Continuous linear map extracting the parallel projection `parallelPart`. -/
def parallelPartCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := parallelPart
    map_add' := fun _ _ ↦ by ext j; simp
    map_smul' := fun _ _ ↦ by ext j; simp :
      EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) }.toContinuousLinearMap

/-- Coercion of `parallelPartCLM d` to `parallelPart`. -/
@[simp]
theorem coe_parallelPartCLM (d : ℕ) :
    (parallelPartCLM d : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =
      parallelPart := by rfl

/-- Continuous linear map embedding `yPar ∈ ℝ^d` into the boundary plane `yPar ↦ (yPar, 0)`. -/
def joinAmbientZeroCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { toFun := fun yPar ↦ joinAmbient yPar 0
    map_add' := fun a b ↦ by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change verticalPart (joinAmbient (a + b) 0) =
          verticalPart (joinAmbient a 0) + verticalPart (joinAmbient b 0)
        simp
      · change parallelPart (joinAmbient (a + b) 0) j =
          parallelPart (joinAmbient a 0) j + parallelPart (joinAmbient b 0) j
        simp
    map_smul' := fun r a ↦ by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change verticalPart (joinAmbient (r • a) 0) = r * verticalPart (joinAmbient a 0)
        simp
      · change parallelPart (joinAmbient (r • a) 0) j = r * parallelPart (joinAmbient a 0) j
        simp :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) }.toContinuousLinearMap

/-- Coercion of `joinAmbientZeroCLM d` to `fun yPar ↦ joinAmbient yPar 0`. -/
@[simp]
theorem coe_joinAmbientZeroCLM (d : ℕ) :
    (joinAmbientZeroCLM d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))) =
      fun yPar ↦ joinAmbient yPar 0 := by rfl

/-- Openness of the absorbing upper half-space `channelHalfSpace d`. -/
theorem isOpen_channelHalfSpace (d : ℕ) : IsOpen (channelHalfSpace d) :=
  isOpen_lt continuous_const (verticalPartCLM d).continuous

/-- **General Open-Domain Elliptic Dirichlet BVP Boundary Representation**: for `[NeZero D]`,
`σ₀ ≠ 0`, arbitrary constant drift `v`, any open set `U ⊆ ℝ^D` (bounded or unbounded) with `x ∈ U`
and almost surely finite exit time `firstExitTime (driftedIsotropicBrownian x v σ₀ B) U < ⊤`, and
any `ϕ` of class `C²` on `U` that is uniformly bounded on `closure U` and solves
`SolvesEllipticDirichletBVP U v σ₀ g ϕ`, the stopped diffusion satisfies `E^x[g(X_τ)] = ϕ(x)`. -/
theorem integral_stopped_eq_of_solvesEllipticDirichletBVP {D : ℕ} [NeZero D]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin D))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ U)
    (hτ_fin : ∀ᵐ ω ∂P, firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω < ⊤)
    {g ϕ : EuclideanSpace ℝ (Fin D) → ℝ} (hcd : ContDiffOn ℝ 2 ϕ U)
    (hbdd : ∃ M : ℝ, ∀ z ∈ closure U, ‖ϕ z‖ ≤ M)
    (hBVP : SolvesEllipticDirichletBVP U v σ₀ g ϕ) :
    ∫ ω, g (driftedIsotropicBrownian x v σ₀ B
      ((firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω).untopD 0) ω) ∂P = ϕ x := by
  have : IsProbabilityMeasure P := hB.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hbdd
  have hUc : Uᶜ.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    subst hne
    obtain ⟨ω, hω⟩ := hτ_fin.exists
    have htop := firstExitTime_univ (driftedIsotropicBrownian x v σ₀ B) ω
    rw [htop] at hω
    exact lt_irrefl ⊤ hω
  have hx_dist : 0 < Metric.infDist x Uᶜ :=
    (hUo.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not_intro hx)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hx_dist
  let V : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun n ↦
    {z | 1 / ((n : ℝ) + 1) < Metric.infDist z Uᶜ} ∩ Metric.ball x ((n : ℝ) + 1)
  let W : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun k ↦ V (k + N₀)
  have hVo (n : ℕ) : IsOpen (V n) :=
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)).inter Metric.isOpen_ball
  have hVb (n : ℕ) : IsBounded (V n) := Metric.isBounded_ball.subset inter_subset_right
  have hclV (n : ℕ) : closure (V n) ⊆ U := fun z hz ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ Metric.infDist z Uᶜ :=
      closure_minimal (fun w (hw : w ∈ V n) ↦ hw.1.le)
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)) hz
    by_contra hzU
    have hzero : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzU
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hV_mono : Monotone V := fun m n hmn z hz ↦ by
    have hmn_r : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hmn_r) hz.1,
      Metric.ball_subset_ball hmn_r hz.2⟩
  have hxW (k : ℕ) : x ∈ W k := hV_mono (Nat.le_add_left N₀ k)
    ⟨hN₀, Metric.mem_ball_self (by positivity)⟩
  have hstep (k : ℕ) : ∫ ω, ϕ (driftedIsotropicBrownian x v σ₀ B
      ((firstExitTime (driftedIsotropicBrownian x v σ₀ B) (W k) ω).untopD 0) ω) ∂P = ϕ x := by
    have hcl_sub : closure (W k) ⊆ closure U := (hclV (k + N₀)).trans subset_closure
    have hBVP_k : SolvesEllipticDirichletBVP (W k) v σ₀ ϕ ϕ :=
      ⟨hBVP.1.mono hcl_sub, fun z hz ↦ hBVP.2.1 z (hclV (k + N₀) (subset_closure hz)),
        fun _ _ ↦ rfl⟩
    exact integral_stopped_eq_of_solvesEllipticDirichletBVP_of_isBounded hB v hσ₀
      (hVo (k + N₀)) (hVb (k + N₀)) hUo (hclV (k + N₀)) (hxW k) hcd hBVP_k
  obtain ⟨W_br, _, _, _, hW_cont, hW_zero, hW_meas, hBW⟩ := hB.exists_clean_filtered_version
  let X := driftedIsotropicBrownian x v σ₀ B
  let X' := driftedIsotropicBrownian x v σ₀ W_br
  have hX'_cont (ω : Ω) : Continuous (X' · ω) :=
    (continuous_const.add (NNReal.continuous_coe.smul continuous_const)).add
      ((continuous_euclideanDisplacedProcess 0 fun i ↦ hW_cont i ω).const_smul σ₀)
  have hX'_zero (ω : Ω) : X' 0 ω = x := by
    ext i; simp [X', driftedIsotropicBrownian_apply, hW_zero i ω]
  have hX'_meas (t : ℝ≥0) : Measurable (X' t) :=
    (measurable_const.add measurable_const).add
      ((measurable_euclideanDisplacedProcess 0 hW_meas t).const_smul σ₀)
  let F : ℕ → Ω → ℝ := fun k ω ↦ ϕ (X ((firstExitTime X (W k) ω).untopD 0) ω)
  let F_lim : Ω → ℝ := fun ω ↦ g (X ((firstExitTime X U ω).untopD 0) ω)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) P := by
    let τk := firstExitTime X' (W k)
    let cℱ : Filtration ℝ≥0 mΩ :=
      { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    have hX'_adp : Adapted cℱ X' := fun t ↦ hX'_meas t
    have hτk_st : IsStoppingTime cℱ τk :=
      hX'_adp.isStoppingTime_firstExitTime hX'_cont (hVo (k + N₀))
    have hstop_meas : Measurable (fun ω ↦ X' ((τk ω).untopD 0) ω) :=
      (measurable_stopped_untopD hX'_adp hX'_cont hτk_st).mono hτk_st.measurableSpace_le le_rfl
    have hmem_cl (ω : Ω) : X' ((τk ω).untopD 0) ω ∈ closure U := by
      refine (hclV (k + N₀)).trans subset_closure ?_
      by_cases htop : τk ω = ⊤
      · have h0 : X' ((τk ω).untopD 0) ω = x := by rw [htop, WithTop.untopD_top, hX'_zero ω]
        rw [h0]; exact subset_closure (hxW k)
      · exact frontier_subset_closure (mem_frontier_of_firstExitTime_lt_top (hVo (k + N₀))
          (hX'_cont ω) ((hX'_zero ω).symm ▸ hxW k) (lt_top_iff_ne_top.mpr htop))
    have hϕ_meas : Measurable (fun ω ↦ ϕ (X' ((τk ω).untopD 0) ω)) :=
      (continuousOn_iff_continuous_domRestrict.mp hBVP.1).measurable.comp
        (hstop_meas.subtype_mk (h := hmem_cl))
    refine hϕ_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hBW] with ω hω
    have hp : ∀ t, X t ω = X' t ω := fun t ↦ by
      ext i; simp [X, X', driftedIsotropicBrownian_apply, hω i t]
    dsimp only [F, τk]
    rw [firstExitTime_drifted_congr' x v σ₀ (W k) hω, hp]
  have hF_bdd (k : ℕ) : ∀ᵐ ω ∂P, ‖F k ω‖ ≤ max M 0 := by
    filter_upwards [hBW] with ω hω
    have hp : ∀ t, X t ω = X' t ω := fun t ↦ by
      ext i; simp [X, X', driftedIsotropicBrownian_apply, hω i t]
    dsimp only [F]
    rw [firstExitTime_drifted_congr' x v σ₀ (W k) hω, hp]
    refine (hM _ ((hclV (k + N₀)).trans subset_closure ?_)).trans (le_max_left M 0)
    by_cases htop : firstExitTime X' (W k) ω = ⊤
    · have h0 : X' ((firstExitTime X' (W k) ω).untopD 0) ω = x := by
        rw [htop, WithTop.untopD_top, hX'_zero ω]
      rw [h0]; exact subset_closure (hxW k)
    · have hX'0 : X' 0 ω ∈ W k := by rw [hX'_zero ω]; exact hxW k
      exact frontier_subset_closure (mem_frontier_of_firstExitTime_lt_top (hVo (k + N₀))
        (hX'_cont ω) hX'0 (lt_top_iff_ne_top.mpr htop))
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [hBW, hτ_fin] with ω hω hfin
    have hp : ∀ t, X t ω = X' t ω := fun t ↦ by
      ext i; simp [X, X', driftedIsotropicBrownian_apply, hω i t]
    have hX_cont : Continuous (X · ω) := by simpa only [← hp] using hX'_cont ω
    have hX_zero : X 0 ω = x := by rw [hp 0, hX'_zero ω]
    let τU : ℝ≥0 := (firstExitTime X U ω).untopD 0
    have hτU_coe : (τU : WithTop ℝ≥0) = firstExitTime X U ω :=
      coe_untopD_of_ne_top 0 hfin.ne
    let τW : ℕ → ℝ≥0 := fun k ↦ (firstExitTime X (W k) ω).untopD 0
    have hWk_lt (k : ℕ) : firstExitTime X (W k) ω < ⊤ :=
      lt_of_le_of_lt (firstExitTime_mono (subset_closure.trans (hclV (k + N₀))) ω) hfin
    have hτW_le (k : ℕ) : τW k ≤ τU := by
      have hle := firstExitTime_mono (X := X) (subset_closure.trans (hclV (k + N₀))) ω
      rwa [← coe_untopD_of_ne_top 0 (hWk_lt k).ne, ← hτU_coe, WithTop.coe_le_coe] at hle
    have hτW_lim : Tendsto τW atTop (𝓝 τU) := by
      refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦
        (hτW_le k).trans_lt hb⟩
      obtain ⟨c, hbc, hc⟩ := exists_between hb
      let K : Set (EuclideanSpace ℝ (Fin D)) := (fun t ↦ X t ω) '' Icc 0 c
      have hKc : IsCompact K := isCompact_Icc.image hX_cont
      have hKne : K.Nonempty := ⟨X 0 ω, 0, ⟨le_rfl, bot_le⟩, rfl⟩
      have hKU : K ⊆ U := by
        rintro _ ⟨t, ⟨_, htc⟩, rfl⟩
        exact mem_of_lt_firstExitTime
          ((WithTop.coe_le_coe.mpr htc).trans_lt ((WithTop.coe_lt_coe.mpr hc).trans_eq hτU_coe))
      obtain ⟨z₀, hz₀K, hz₀_min⟩ := hKc.exists_isMinOn hKne
        (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hδ : 0 < Metric.infDist z₀ Uᶜ :=
        (hUo.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not_intro (hKU hz₀K))
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hδ
      obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_ball x
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt R₀
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ hbc.trans_le ?_⟩
      have hc_le : (c : WithTop ℝ≥0) ≤ firstExitTime X (W k) ω := by
        refine le_sInf ?_
        rintro _ ⟨r, rfl, hr_not⟩
        by_contra hlt; push Not at hlt
        have hrK : X r ω ∈ K := ⟨r, ⟨bot_le, (WithTop.coe_lt_coe.mp hlt).le⟩, rfl⟩
        have h1 : 1 / (((k + N₀ : ℕ) : ℝ) + 1) < Metric.infDist (X r ω) Uᶜ := by
          have hk1 : (N₁ : ℝ) + 1 ≤ ((k + N₀ : ℕ) : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right
              ((le_max_left N₁ N₂).trans hk |>.trans (Nat.le_add_right k N₀)) 1
          exact (one_div_le_one_div_of_le (by positivity) hk1).trans_lt
            (hN₁.trans_le (hz₀_min hrK))
        have h2 : X r ω ∈ Metric.ball x (((k + N₀ : ℕ) : ℝ) + 1) := by
          have hk2 : R₀ ≤ ((k + N₀ : ℕ) : ℝ) + 1 :=
            hN₂.le.trans (by
              have hn2 : N₂ ≤ k + N₀ + 1 :=
                ((le_max_right N₁ N₂).trans hk).trans (Nat.le_add_right k N₀ |>.trans
                  (Nat.le_succ _))
              exact_mod_cast hn2)
          exact Metric.ball_subset_ball hk2 (hR₀ hrK)
        exact hr_not ⟨h1, h2⟩
      change c ≤ τW k
      rwa [← coe_untopD_of_ne_top 0 (hWk_lt k).ne, WithTop.coe_le_coe] at hc_le
    have hfrU : X τU ω ∈ frontier U :=
      mem_frontier_of_firstExitTime_lt_top hUo hX_cont (hX_zero.symm ▸ hx) hfin
    have hmem_cl (k : ℕ) : X (τW k) ω ∈ closure U :=
      ((hclV (k + N₀)).trans subset_closure) (frontier_subset_closure
        (mem_frontier_of_firstExitTime_lt_top (hVo (k + N₀)) hX_cont (hX_zero.symm ▸ hxW k)
          (hWk_lt k)))
    have hlim_X : Tendsto (fun k ↦ X (τW k) ω) atTop (𝓝[closure U] (X τU ω)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hX_cont.tendsto τU).comp hτW_lim) (Eventually.of_forall hmem_cl)
    have hlim_ϕ := (hBVP.1 (X τU ω) (frontier_subset_closure hfrU)).tendsto.comp hlim_X
    change Tendsto (fun k ↦ ϕ (X (τW k) ω)) atTop (𝓝 (g (X τU ω)))
    exact (hBVP.2.2 (X τU ω) hfrU) ▸ hlim_ϕ
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0) hF_meas
    (integrable_const (max M 0)) hF_bdd hF_tendsto
  have hconst_lim : Tendsto (fun k ↦ ∫ ω, F k ω ∂P) atTop (𝓝 (ϕ x)) := by
    have hstep' (k : ℕ) : ∫ ω, F k ω ∂P = ϕ x := hstep k
    simp_rw [hstep']
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_int hconst_lim

/-- **Fundamental FAP Density / Elliptic Green Normal-Derivative Relation**: whenever smooth
compactly supported boundary data `g ∈ C^∞_c(ℝ^{d+1})` admits a `C²` bounded classical solution `ϕ`
of `SolvesEllipticDirichletBVP (channelHalfSpace d) v σ₀ g ϕ` given at `x = (xPar, lam)` by the
Green normal-derivative boundary integral with continuous kernel `y ↦ |∂G(x, (y, 0))/∂n_y|`, we
have `fapDensity d (v / σ₀²) lam (y - xPar) = |∂G(x, (y, 0))/∂n_y|` for every `y ∈ ℝ^d`. -/
theorem fapDensity_eq_abs_greenNormalDeriv {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin (d + 1) → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (xPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hK_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
        (joinAmbient xPar lam) (joinAmbient y 0)|))
    (hGreenBVP : ∀ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ∃ ϕ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
        ContDiffOn ℝ 2 ϕ (channelHalfSpace d) ∧
        (∃ M : ℝ, ∀ z ∈ closure (channelHalfSpace d), ‖ϕ z‖ ≤ M) ∧
        SolvesEllipticDirichletBVP (channelHalfSpace d) v σ₀ g ϕ ∧
        ϕ (joinAmbient xPar lam) = ∫ y : EuclideanSpace ℝ (Fin d),
          |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
            (joinAmbient xPar lam) (joinAmbient y 0)| * g (joinAmbient y 0))
    (y : EuclideanSpace ℝ (Fin d)) :
    fapDensity d (normalizedDrift v σ₀) lam (y - xPar) =
      |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
        (joinAmbient xPar lam) (joinAmbient y 0)| := by
  have hu_vert : verticalPart (normalizedDrift v σ₀) < 0 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]
    exact div_neg_of_neg_of_pos hv (sq_pos_of_ne_zero hσ₀)
  have hu_ne : normalizedDrift v σ₀ ≠ 0 := fun h0 ↦ hu_vert.ne (by simp [h0])
  have hfap_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      fapDensity d (normalizedDrift v σ₀) lam (z - xPar)) :=
    (continuous_fapDensity d hu_ne hlam).comp (continuous_id.sub continuous_const)
  refine congrFun (eq_of_forall_integral_contDiff_hasCompactSupport_eq (μ := volume)
    hfap_cont hK_cont fun g₀ hg₀_cd hg₀_cs ↦ ?_) y
  let χ₁ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ g₀ (parallelPart z) * χ₁ (verticalPart z)
  have hg_cd := (hg₀_cd.comp (parallelPartCLM d).contDiff).mul
    (χ₁.contDiff.comp (verticalPartCLM d).contDiff)
  have hg_cs : HasCompactSupport g := by
    obtain ⟨R₀, hR₀⟩ := hg₀_cs.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (√(max R₀ 0 ^ 2 + 2 ^ 2)))
      fun z (hz : g₀ (parallelPart z) * χ₁ (verticalPart z) ≠ 0) ↦ ?_
    have h1 : ‖parallelPart z‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp
      (hR₀ (subset_tsupport _ (left_ne_zero_of_mul hz)))).trans (le_max_left R₀ 0)
    have h2 : |verticalPart z| ≤ 2 := by
      have hz2 := subset_tsupport _ (right_ne_zero_of_mul hz)
      rw [χ₁.tsupport_eq] at hz2; simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hz2
    rw [mem_closedBall_zero_iff, ← sqrt_sq (norm_nonneg z),
      norm_sq_eq_parallelPart_add_verticalPart]
    exact sqrt_le_sqrt (add_le_add (by nlinarith [norm_nonneg (parallelPart z), le_max_right R₀ 0])
      (by nlinarith [sq_abs (verticalPart z), abs_nonneg (verticalPart z)]))
  obtain ⟨Cg, hCg⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_cs
  have h1 := integral_stopped_channelHalfSpace_eq_fapDensity hB xPar hlam hv hσ₀
    hg_cd.continuous ⟨Cg, hCg⟩
  obtain ⟨ϕ, hϕ_cd, hϕ_bdd, hϕ_bvp, hϕ_green⟩ := hGreenBVP g hg_cd hg_cs
  have hx_mem : joinAmbient xPar lam ∈ channelHalfSpace d := by
    change 0 < verticalPart (joinAmbient xPar lam); simp [hlam]
  have hmain1 := integral_stopped_eq_of_solvesEllipticDirichletBVP hB v hσ₀
    (isOpen_channelHalfSpace d) hx_mem
    (ae_firstExitTime_channelHalfSpace_lt_top hB xPar hlam hv hσ₀)
    hϕ_cd hϕ_bdd hϕ_bvp
  have hg_bdry : ∀ z : EuclideanSpace ℝ (Fin d), g (joinAmbient z 0) = g₀ z := fun z ↦ by
    dsimp only [g]; rw [parallelPart_joinAmbient, verticalPart_joinAmbient,
      χ₁.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), mul_one]
  calc ∫ z, fapDensity d (normalizedDrift v σ₀) lam (z - xPar) * g₀ z
      = ∫ z, g (joinAmbient z 0) * fapDensity d (normalizedDrift v σ₀) lam (z - xPar) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hg_bdry, mul_comm])
    _ = ∫ z, |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
          (joinAmbient xPar lam) (joinAmbient z 0)| * g (joinAmbient z 0) :=
          h1.symm.trans (hmain1.trans hϕ_green)
    _ = ∫ z, |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
          (joinAmbient xPar lam) (joinAmbient z 0)| * g₀ z :=
          integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hg_bdry])

end OpenDomainDirichletBVP

end Papers.arxiv_2306_08353
end
