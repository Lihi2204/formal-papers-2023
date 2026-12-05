module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Basic
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

/-!
# Core Definitions for Catching-Up Algorithm with Approximate Projections

This module defines the variational-analysis objects, hypotheses, and catching-up algorithm with
approximate projections from Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Optimization.proximalNormalCone`, `Optimization.IsUniformlyProxRegular`,
`VariationalAnalysis.clarkeTangentCone`, `VariationalAnalysis.clarkeNormalCone`,
`VariationalAnalysis.clarkeGradSubdiff`, `VariationalAnalysis.innerFrechetNormalCone`, and
`ODE.IsAbsolutelyContinuousOn`).
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory

public section

section MetricDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The `ρ`-enlargement `U_ρ(S) := {x ∈ H | d_S(x) < ρ}` for `ρ ∈ (0, +∞]`. Using `Metric.infEDist`
faithfully returns `∅` when `S = ∅` and agrees with `{x | infDist x S < ρ}` for nonempty `S`. -/
def enlargement (S : Set H) (ρ : ℝ≥0∞) : Set H :=
  {x : H | Metric.infEDist x S < ρ}

@[simp]
theorem mem_enlargement_iff {S : Set H} {ρ : ℝ≥0∞} {x : H} :
    x ∈ enlargement S ρ ↔ Metric.infEDist x S < ρ := Iff.rfl

/-- The `γρ`-enlargement `U_ρ^γ(S) := {x ∈ H | d_S(x) < γ * ρ}` for `ρ ∈ (0, +∞]` and `γ > 0`. -/
def enlargementScale (S : Set H) (ρ : ℝ≥0∞) (γ : ℝ) : Set H :=
  {x : H | Metric.infEDist x S < ENNReal.ofReal γ * ρ}

@[simp]
theorem mem_enlargementScale_iff {S : Set H} {ρ : ℝ≥0∞} {γ : ℝ} {x : H} :
    x ∈ enlargementScale S ρ γ ↔ Metric.infEDist x S < ENNReal.ofReal γ * ρ := Iff.rfl

theorem enlargementScale_subset_enlargement {S : Set H} {ρ : ℝ≥0∞} {γ : ℝ}
    (hγ : γ ≤ 1) : enlargementScale S ρ γ ⊆ enlargement S ρ := by
  intro x hx
  have hle : ENNReal.ofReal γ * ρ ≤ ρ := by
    calc ENNReal.ofReal γ * ρ ≤ 1 * ρ := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr hγ
      _ = ρ := one_mul ρ
  exact lt_of_lt_of_le hx hle

/-- A set `S ⊆ H` is *ball-compact* if `S ∩ closedBall 0 r` is compact for every `r > 0`. -/
def IsBallCompact (S : Set H) : Prop :=
  ∀ r : ℝ, 0 < r → IsCompact (S ∩ Metric.closedBall 0 r)

@[simp]
theorem isBallCompact_iff {S : Set H} :
    IsBallCompact S ↔ ∀ r : ℝ, 0 < r → IsCompact (S ∩ Metric.closedBall 0 r) := Iff.rfl

/-- Every ball-compact subset of a normed space is closed. -/
theorem IsBallCompact.isClosed {S : Set H} (hS : IsBallCompact S) : IsClosed S := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  obtain ⟨r, hr, hru⟩ : ∃ r : ℝ, 0 < r ∧ ∀ n, u n ∈ Metric.closedBall (0 : H) r := by
    have hbd := Metric.isBounded_range_of_tendsto u hux
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : H)
    refine ⟨max R 1, by positivity, fun n ↦ ?_⟩
    have hn : u n ∈ Metric.closedBall (0 : H) R := hR ⟨n, rfl⟩
    exact Metric.closedBall_subset_closedBall (le_max_left R 1) hn
  have hcomp : IsCompact (S ∩ Metric.closedBall (0 : H) r) := hS r hr
  have hxmem : x ∈ S ∩ Metric.closedBall (0 : H) r :=
    hcomp.isClosed.mem_of_tendsto hux (Eventually.of_forall fun n ↦ ⟨hu n, hru n⟩)
  exact hxmem.1

/-- Every nonempty ball-compact subset of `H` admits an exact nearest point to every `x ∈ H`. -/
theorem IsBallCompact.exists_mem_metricProjSet {S : Set H} (hS : IsBallCompact S)
    (hne : S.Nonempty) (x : H) : ∃ z ∈ S, ‖x - z‖ = Metric.infDist x S := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨s₀, hs₀⟩ := hne
  let r : ℝ := ‖x‖ + ‖x - s₀‖ + 1
  have hr : 0 < r := by positivity
  let K : Set H := S ∩ Metric.closedBall (0 : H) r
  have hK_comp : IsCompact K := hS r hr
  have hs₀K : s₀ ∈ K := by
    refine ⟨hs₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖s₀‖ = ‖x - (x - s₀)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - s₀‖ := norm_sub_le x (x - s₀)
      _ ≤ r := by linarith
  have hcont : ContinuousOn (fun y : H ↦ ‖x - y‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨z, hzK, hzmin⟩ := hK_comp.exists_isMinOn ⟨s₀, hs₀K⟩ hcont
  refine ⟨z, hzK.1, le_antisymm ?_ ?_⟩
  · rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ?_
    rw [dist_eq_norm]
    by_cases hyK : (y : H) ∈ K
    · exact hzmin hyK
    · have hnorm_gt : r < ‖(y : H)‖ := by
        by_contra hle
        push Not at hle
        exact hyK ⟨y.2, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
      have h1 : ‖x - z‖ ≤ ‖x - s₀‖ := hzmin hs₀K
      have h2 : ‖x - s₀‖ ≤ ‖x - (y : H)‖ := by
        have htri : ‖(y : H)‖ ≤ ‖x‖ + ‖x - (y : H)‖ := by
          calc ‖(y : H)‖ = ‖x - (x - (y : H))‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - (y : H)‖ := norm_sub_le x (x - (y : H))
        linarith
      exact h1.trans h2
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hzK.1

/-- The set of `ε`-approximate projections of `x ∈ H` onto `S ⊆ H`:
`proj_S^ε(x) := {z ∈ S | ‖x - z‖² < d_S(x)² + ε}` (Section 2, p. 4). -/
def approxProjSet (S : Set H) (ε : ℝ) (x : H) : Set H :=
  {z : H | z ∈ S ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε}

@[simp]
theorem mem_approxProjSet_iff {S : Set H} {ε : ℝ} {x z : H} :
    z ∈ approxProjSet S ε x ↔ z ∈ S ∧ ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε := Iff.rfl

/-- For any nonempty set `S ⊆ H` and `ε > 0`, the approximate projection set `proj_S^ε(x)` is
nonempty. -/
theorem approxProjSet_nonempty {S : Set H} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) (x : H) :
    (approxProjSet S ε x).Nonempty := by
  have hd_nn : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  have hlt : Metric.infDist x S < Real.sqrt (Metric.infDist x S ^ 2 + ε) := by
    rw [Real.lt_sqrt hd_nn]; linarith
  obtain ⟨z, hzS, hdist⟩ := (Metric.infDist_lt_iff hS).mp hlt
  refine ⟨z, hzS, ?_⟩
  rw [dist_eq_norm] at hdist
  have hsq : ‖x - z‖ ^ 2 < (Real.sqrt (Metric.infDist x S ^ 2 + ε)) ^ 2 := by
    nlinarith [norm_nonneg (x - z), Real.sqrt_nonneg (Metric.infDist x S ^ 2 + ε)]
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- Any `z ∈ proj_S^ε(x)` (with `0 ≤ ε`) satisfies `‖x - z‖ ≤ d_S(x) + √ε`. -/
theorem norm_sub_le_of_mem_approxProjSet {S : Set H} {ε : ℝ} (hε : 0 ≤ ε) {x z : H}
    (hz : z ∈ approxProjSet S ε x) :
    ‖x - z‖ ≤ Metric.infDist x S + Real.sqrt ε := by
  have h1 : ‖x - z‖ ^ 2 < Metric.infDist x S ^ 2 + ε := hz.2
  have h2 : Metric.infDist x S ^ 2 + ε ≤ (Metric.infDist x S + Real.sqrt ε) ^ 2 := by
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
    nlinarith [Metric.infDist_nonneg (x := x) (s := S), Real.sqrt_nonneg ε]
  have hle : ‖x - z‖ ^ 2 ≤ (Metric.infDist x S + Real.sqrt ε) ^ 2 := le_of_lt (lt_of_lt_of_le h1 h2)
  nlinarith [norm_nonneg (x - z), Metric.infDist_nonneg (x := x) (s := S), Real.sqrt_nonneg ε]

/-- Standing hypothesis `(ℋ_2^F)` (Section 3, p. 8): there exists a nonnegative `L_h`-Lipschitz
function `h : H → ℝ` (`L_h ≥ 0`) such that `d(0, F(t, x)) ≤ h(x)` for a.e. `t ∈ [0, T]` and all
`x ∈ H`. -/
def HypH2 (T : ℝ) (F : ℝ → H → Set H) (h : H → ℝ) (L_h : ℝ) : Prop :=
  0 ≤ L_h ∧ (∀ x : H, 0 ≤ h x) ∧
    (∀ x y : H, |h x - h y| ≤ L_h * ‖x - y‖) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ x : H, Metric.infDist 0 (F t x) ≤ h x

@[simp]
theorem hypH2_iff {T : ℝ} {F : ℝ → H → Set H} {h : H → ℝ} {L_h : ℝ} :
    HypH2 T F h L_h ↔
      0 ≤ L_h ∧ (∀ x : H, 0 ≤ h x) ∧
        (∀ x y : H, |h x - h y| ≤ L_h * ‖x - y‖) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ x : H, Metric.infDist 0 (F t x) ≤ h x :=
  Iff.rfl

/-- Standing hypothesis `(ℋ_3^F)` (Section 3, p. 8): there exist `γ > 0` and a selection
`f : [0, T] × H → H` of `proj_{F(t, x)}^γ(0)` such that `f(·, x)` is Bochner-measurable on
`[0, T]` for every `x ∈ H`. -/
def HypH3 (T : ℝ) (F : ℝ → H → Set H) (γ : ℝ) (f : ℝ → H → H) : Prop :=
  0 < γ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : H, f t x ∈ approxProjSet (F t x) γ 0) ∧
    ∀ x : H, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc (0 : ℝ) T))

@[simp]
theorem hypH3_iff {T : ℝ} {F : ℝ → H → Set H} {γ : ℝ} {f : ℝ → H → H} :
    HypH3 T F γ f ↔
      0 < γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : H, f t x ∈ approxProjSet (F t x) γ 0) ∧
        ∀ x : H, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Set.Icc (0 : ℝ) T)) :=
  Iff.rfl

/-- Hausdorff-Lipschitz moving set `C : [0, T] ⇉ H` with nonempty closed values and constant
`L_C ≥ 0`: `d_H(C(t), C(s)) ≤ L_C |t - s|` for all `t, s ∈ [0, T]` (Theorem 1, eq. (4)).
Using `Metric.hausdorffEDist` faithfully handles possibly unbounded closed sets. -/
def IsHausdorffLipschitz (T L_C : ℝ) (C : ℝ → Set H) : Prop :=
  0 ≤ L_C ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, (C t).Nonempty ∧ IsClosed (C t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Metric.hausdorffEDist (C t) (C s) ≤ ENNReal.ofReal (L_C * |t - s|)

@[simp]
theorem isHausdorffLipschitz_iff {T L_C : ℝ} {C : ℝ → Set H} :
    IsHausdorffLipschitz T L_C C ↔
      0 ≤ L_C ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (C t).Nonempty ∧ IsClosed (C t)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
          Metric.hausdorffEDist (C t) (C s) ≤ ENNReal.ofReal (L_C * |t - s|) := Iff.rfl

/-- From Hausdorff-Lipschitz continuity, for every `x ∈ C s`, `d_{C(t)}(x) ≤ L_C |t - s|`. -/
theorem IsHausdorffLipschitz.infDist_le_of_mem {T L_C : ℝ} {C : ℝ → Set H}
    (hC : IsHausdorffLipschitz T L_C C) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {x : H} (hx : x ∈ C s) :
    Metric.infDist x (C t) ≤ L_C * |t - s| := by
  have h1 : Metric.infEDist x (C t) ≤ Metric.hausdorffEDist (C s) (C t) :=
    Metric.infEDist_le_hausdorffEDist_of_mem hx
  have h2 : Metric.hausdorffEDist (C s) (C t) ≤ ENNReal.ofReal (L_C * |s - t|) :=
    hC.2.2 s hs t ht
  have h3 : Metric.infEDist x (C t) ≤ ENNReal.ofReal (L_C * |t - s|) := by
    rw [abs_sub_comm] at h2
    exact h1.trans h2
  rw [Metric.infDist]
  have hnn : 0 ≤ L_C * |t - s| := mul_nonneg hC.1 (abs_nonneg _)
  calc (Metric.infEDist x (C t)).toReal
      ≤ (ENNReal.ofReal (L_C * |t - s|)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    _ = L_C * |t - s| := ENNReal.toReal_ofReal hnn

/-- From Hausdorff-Lipschitz continuity, `d_{C(t)}(x) ≤ d_{C(s)}(x) + L_C |t - s|` for all `x`. -/
theorem IsHausdorffLipschitz.infDist_le_infDist_add {T L_C : ℝ} {C : ℝ → Set H}
    (hC : IsHausdorffLipschitz T L_C C) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (x : H) :
    Metric.infDist x (C t) ≤ Metric.infDist x (C s) + L_C * |t - s| := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hyS, hxy⟩ := (Metric.infDist_lt_iff (hC.2.1 s hs).1).mp
    (show Metric.infDist x (C s) < Metric.infDist x (C s) + ε by linarith)
  have htri : Metric.infDist x (C t) ≤ Metric.infDist y (C t) + dist x y :=
    Metric.infDist_le_infDist_add_dist
  have hyCt : Metric.infDist y (C t) ≤ L_C * |t - s| := hC.infDist_le_of_mem ht hs hyS
  linarith

end MetricDefs

section VariationalDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The extended-real support function `σ(ξ, S) := sup_{z ∈ S} ⟪ξ, z⟫` of a subset `S ⊆ H` in
direction `ξ ∈ H`. Using `EReal` faithfully handles possibly unbounded closed convex sets. -/
noncomputable def supportFun (ξ : H) (S : Set H) : EReal :=
  ⨆ z ∈ S, (⟪ξ, z⟫_ℝ : EReal)

theorem supportFun_def (ξ : H) (S : Set H) :
    supportFun ξ S = ⨆ z ∈ S, (⟪ξ, z⟫_ℝ : EReal) := by
  rw [supportFun]

theorem le_supportFun_of_mem {ξ : H} {S : Set H} {z : H} (hz : z ∈ S) :
    (⟪ξ, z⟫_ℝ : EReal) ≤ supportFun ξ S := by
  rw [supportFun_def]
  exact le_iSup₂_of_le z hz le_rfl

theorem supportFun_le_iff {ξ : H} {S : Set H} {c : EReal} :
    supportFun ξ S ≤ c ↔ ∀ z ∈ S, (⟪ξ, z⟫_ℝ : EReal) ≤ c := by
  simp [supportFun_def]

/-- The proximal subdifferential `∂_P f(x)` of a real-valued function `f : H → ℝ` at `x ∈ H`. -/
def proximalSubdiff (f : H → ℝ) (x : H) : Set H :=
  {ζ : H | ∃ σ : ℝ, 0 ≤ σ ∧ ∃ η : ℝ, 0 < η ∧
    ∀ y ∈ Metric.ball x η, f x + ⟪ζ, y - x⟫_ℝ - σ * ‖y - x‖ ^ 2 ≤ f y}

@[simp]
theorem mem_proximalSubdiff_iff {f : H → ℝ} {x ζ : H} :
    ζ ∈ proximalSubdiff f x ↔
      ∃ σ : ℝ, 0 ≤ σ ∧ ∃ η : ℝ, 0 < η ∧
        ∀ y ∈ Metric.ball x η, f x + ⟪ζ, y - x⟫_ℝ - σ * ‖y - x‖ ^ 2 ≤ f y := Iff.rfl

/-- Definition 2 (local): a closed subset `S ⊆ H` is *subsmooth* at `x₀ ∈ S`. -/
def IsSubsmoothAt (S : Set H) (x₀ : H) : Prop :=
  IsClosed S ∧ x₀ ∈ S ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₁ ∈ Metric.closedBall x₀ δ ∩ S, ∀ x₂ ∈ Metric.closedBall x₀ δ ∩ S,
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ

@[simp]
theorem isSubsmoothAt_iff {S : Set H} {x₀ : H} :
    IsSubsmoothAt S x₀ ↔
      IsClosed S ∧ x₀ ∈ S ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₁ ∈ Metric.closedBall x₀ δ ∩ S, ∀ x₂ ∈ Metric.closedBall x₀ δ ∩ S,
          ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
          ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
            -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ := Iff.rfl

/-- Definition 2: a closed subset `S ⊆ H` is *subsmooth* if it is subsmooth at every point. -/
def IsSubsmooth (S : Set H) : Prop :=
  IsClosed S ∧ ∀ x₀ ∈ S, IsSubsmoothAt S x₀

@[simp]
theorem isSubsmooth_iff {S : Set H} :
    IsSubsmooth S ↔ IsClosed S ∧ ∀ x₀ ∈ S, IsSubsmoothAt S x₀ := Iff.rfl

/-- Definition 2: a closed subset `S ⊆ H` is *uniformly subsmooth*. -/
def IsUniformlySubsmooth (S : Set H) : Prop :=
  IsClosed S ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ δ →
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ

@[simp]
theorem isUniformlySubsmooth_iff {S : Set H} :
    IsUniformlySubsmooth S ↔
      IsClosed S ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ δ →
          ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone S x₁ ∩ Metric.closedBall 0 1,
          ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone S x₂ ∩ Metric.closedBall 0 1,
            -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ := Iff.rfl

/-- Definition 2: a family `(S i)_{i ∈ I}` of closed subsets of `H` is *equi-uniformly subsmooth*.
-/
def IsEquiUniformlySubsmooth {ι : Type*} (S : ι → Set H) : Prop :=
  (∀ i, IsClosed (S i)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i : ι, ∀ x₁ ∈ S i, ∀ x₂ ∈ S i, ‖x₁ - x₂‖ ≤ δ →
      ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone (S i) x₁ ∩ Metric.closedBall 0 1,
      ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone (S i) x₂ ∩ Metric.closedBall 0 1,
        -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ

@[simp]
theorem isEquiUniformlySubsmooth_iff {ι : Type*} {S : ι → Set H} :
    IsEquiUniformlySubsmooth S ↔
      (∀ i, IsClosed (S i)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ i : ι, ∀ x₁ ∈ S i, ∀ x₂ ∈ S i, ‖x₁ - x₂‖ ≤ δ →
          ∀ ξ₁ ∈ VariationalAnalysis.clarkeNormalCone (S i) x₁ ∩ Metric.closedBall 0 1,
          ∀ ξ₂ ∈ VariationalAnalysis.clarkeNormalCone (S i) x₂ ∩ Metric.closedBall 0 1,
            -(ε * ‖x₂ - x₁‖) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ := Iff.rfl

/-- Upper semicontinuity of a set-valued map `F : H → Set H` from strong `H` into weak `H_w`:
the inverse image `{x | (F x ∩ C).Nonempty}` of every weakly closed set `C` is strongly closed. -/
def IsUpperSemicontWeak (F : H → Set H) : Prop :=
  ∀ C : Set H, IsClosed ((toWeakSpace ℝ H).symm ⁻¹' C) →
    IsClosed {x : H | (F x ∩ C).Nonempty}

@[simp]
theorem isUpperSemicontWeak_iff {F : H → Set H} :
    IsUpperSemicontWeak F ↔
      ∀ C : Set H, IsClosed ((toWeakSpace ℝ H).symm ⁻¹' C) →
        IsClosed {x : H | (F x ∩ C).Nonempty} := Iff.rfl

/-- Standing hypothesis `(ℋ_1^F)` (Section 3, p. 8): for every `t ∈ [0, T]`, `F(t, ·)` is upper
semicontinuous from `H` into `H_w`. -/
def HypH1 (T : ℝ) (F : ℝ → H → Set H) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, IsUpperSemicontWeak (F t)

@[simp]
theorem hypH1_iff {T : ℝ} {F : ℝ → H → Set H} :
    HypH1 T F ↔ ∀ t ∈ Set.Icc (0 : ℝ) T, IsUpperSemicontWeak (F t) := Iff.rfl

/-- Standing nonempty-closed-convex-valued hypothesis on `F : [0, T] × H ⇉ H` (Section 3, p. 8). -/
def IsValidPerturbation (T : ℝ) (F : ℝ → H → Set H) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : H,
    (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x)

@[simp]
theorem isValidPerturbation_iff {T : ℝ} {F : ℝ → H → Set H} :
    IsValidPerturbation T F ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : H,
        (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x) := Iff.rfl

/-- Solution of the perturbed Moreau sweeping process (eq. (2)):
`ẋ(t) ∈ -N(C(t); x(t)) + F(t, x(t))` a.e. `t ∈ [0, T]`, `x(0) = x₀`, `x(t) ∈ C(t)` for all
`t ∈ [0, T]`, with `x` absolutely continuous on `[0, T]` (`ODE.IsAbsolutelyContinuousOn`). -/
def IsPerturbedSweepingSol (T : ℝ) (C : ℝ → Set H) (F : ℝ → H → Set H) (x₀ : H)
    (x : ℝ → H) : Prop :=
  ODE.IsAbsolutelyContinuousOn x 0 T ∧ x 0 = x₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ C t) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv x t ∈ -(VariationalAnalysis.clarkeNormalCone (C t) (x t)) + F t (x t)

@[simp]
theorem isPerturbedSweepingSol_iff {T : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H} {x₀ : H}
    {x : ℝ → H} :
    IsPerturbedSweepingSol T C F x₀ x ↔
      ODE.IsAbsolutelyContinuousOn x 0 T ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ C t) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
          deriv x t ∈ -(VariationalAnalysis.clarkeNormalCone (C t) (x t)) + F t (x t) := Iff.rfl

end VariationalDefs

section SharedVariationalBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- The distance function `y ↦ infDist y S` is 1-Lipschitz everywhere, hence locally 1-Lipschitz at
every point. -/
theorem isLocallyLipschitzWithAt_infDist (S : Set H) (x : H) :
    VariationalAnalysis.IsLocallyLipschitzWithAt 1 (fun y : H ↦ Metric.infDist y S) x := by
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine ⟨by norm_num, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
  rw [one_mul, ← dist_eq_norm, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [Metric.infDist_le_infDist_add_dist (s := S) (x := y) (y := z)]
  · linarith [Metric.infDist_le_infDist_add_dist (s := S) (x := z) (y := y), dist_comm z y]

/-- For every `x ∈ S`, the Clarke subdifferential of `d_S` is contained in the Clarke normal cone
`N(S; x)` intersected with the closed unit ball `closedBall 0 1`. -/
theorem clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball {S : Set H} {x : H}
    (hx : x ∈ S) :
    VariationalAnalysis.clarkeGradSubdiff (fun y : H ↦ Metric.infDist y S) x ⊆
      VariationalAnalysis.clarkeNormalCone S x ∩ Metric.closedBall 0 1 := by
  intro v hv
  have hlip := isLocallyLipschitzWithAt_infDist S x
  refine ⟨?_, ?_⟩
  · rw [VariationalAnalysis.mem_clarkeNormalCone_iff]
    refine ⟨hx, ?_⟩
    rw [Metric.mem_polarCone_iff]
    intro h hh
    have hle_dir : (⟪v, h⟫_ℝ : EReal) ≤
        VariationalAnalysis.clarkeDirDeriv (fun y ↦ Metric.infDist y S) x h :=
      (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hv) h
    have hdir_nonpos :
        VariationalAnalysis.clarkeDirDeriv (fun y ↦ Metric.infDist y S) x h ≤ 0 := by
      rw [← hlip.coe_toReal_clarkeDirDeriv h, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add, ← EReal.coe_le_coe_iff, hlip.coe_toReal_clarkeDirDeriv h]
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      rw [VariationalAnalysis.mem_clarkeTangentCone_iff] at hh
      have htan := hh.2 (ε / 2) (half_pos hε)
      rw [Filter.eventually_prod_iff] at htan
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := htan
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
      obtain ⟨δ₁, hδ₁, hPδ⟩ := hP
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hQ
      obtain ⟨δ₂, hδ₂, hQδ⟩ := hQ
      let δ : ℝ := min (δ₁ / 3) (min δ₂ (ε / 2))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min hδ₂ (half_pos hε))
      have hev_le : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
          (((Metric.infDist (p.1 + p.2 • h) S - Metric.infDist p.1 S) / p.2 : ℝ) : EReal) ≤
            (ε : EReal) := by
        rw [Filter.eventually_prod_iff]
        refine ⟨fun y ↦ dist y x < δ, Metric.ball_mem_nhds x hδ_pos,
          fun t ↦ 0 < t ∧ t < min δ (min 1 (δ₁ / 3)), ?_, ?_⟩
        · have hmem : Set.Ioo (0 : ℝ) (min δ (min 1 (δ₁ / 3))) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (lt_min hδ_pos (lt_min zero_lt_one (by linarith)))
          exact Filter.mem_of_superset hmem fun t ht ↦ ht
        · intro y hy t ht
          have ht_pos : 0 < t := ht.1
          have ht_lt_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have ht_lt_δ₂ : t < δ₂ := lt_of_lt_of_le ht_lt_δ
            ((min_le_right _ _).trans (min_le_left _ _))
          have ht_lt_half : t < ε / 2 := lt_of_lt_of_le ht_lt_δ
            ((min_le_right _ _).trans (min_le_right _ _))
          have ht_lt_one : t < 1 := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))
          have ht_lt_d1 : t < δ₁ / 3 :=
            lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))
          have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
          obtain ⟨s, hsS, hys⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).mp
            (show Metric.infDist y S < Metric.infDist y S + t ^ 2 by linarith)
          have hd_le : Metric.infDist y S ≤ dist y x := Metric.infDist_le_dist_of_mem hx
          have hy1 : dist y x < δ₁ / 3 := lt_of_lt_of_le hy (min_le_left _ _)
          have hsx : dist s x < δ₁ := by
            calc dist s x ≤ dist s y + dist y x := dist_triangle s y x
              _ = dist y s + dist y x := by rw [dist_comm]
              _ < (Metric.infDist y S + t ^ 2) + dist y x := by linarith
              _ ≤ dist y x + t * t + dist y x := by nlinarith
              _ < 2 * (δ₁ / 3) + 1 * (δ₁ / 3) := by nlinarith
              _ = δ₁ := by ring
          have hPs : P s := hPδ hsx hsS
          have hQt : Q t := hQδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_δ₂)
            ht_pos
          obtain ⟨w, hwh, hswS⟩ := hPQ hPs hQt
          have hdist_le : Metric.infDist (y + t • h) S ≤ dist (y + t • h) (s + t • w) :=
            Metric.infDist_le_dist_of_mem hswS
          have hdist_eq : dist (y + t • h) (s + t • w) ≤ dist y s + t * ‖h - w‖ := by
            rw [dist_eq_norm, dist_eq_norm]
            calc ‖(y + t • h) - (s + t • w)‖
                = ‖(y - s) + t • (h - w)‖ := by congr 1; module
              _ ≤ ‖y - s‖ + ‖t • (h - w)‖ := norm_add_le _ _
              _ = ‖y - s‖ + t * ‖h - w‖ := by
                  rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hwh' : ‖h - w‖ < ε / 2 := by rwa [norm_sub_rev]
          rw [EReal.coe_le_coe_iff, div_le_iff₀ ht_pos]
          nlinarith
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev_le
    have hle0 : (⟪v, h⟫_ℝ : EReal) ≤ 0 := hle_dir.trans hdir_nonpos
    exact EReal.coe_le_coe_iff.mp hle0
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hlip.norm_le_of_mem_clarkeGradSubdiff hv

/-- For every `x ∈ S`, the truncated Fréchet normal cone `N^F(S; x) ∩ closedBall 0 1` is contained
in the Clarke subdifferential `∂ d_S(x)` of the distance function `d_S`. -/
theorem innerFrechetNormalCone_inter_ball_subset_clarkeGradSubdiff_infDist {S : Set H} {x : H}
    (hx : x ∈ S) :
    VariationalAnalysis.innerFrechetNormalCone S x ∩ Metric.closedBall 0 1 ⊆
      VariationalAnalysis.clarkeGradSubdiff (fun y : H ↦ Metric.infDist y S) x := by
  intro v ⟨hvF, hvB⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hvB
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  apply VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hvF
  let ε₁ : ℝ := min (ε / 4) 1
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := hvF.2 ε₁ hε₁_pos
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / 4, by linarith, fun y hy ↦ ?_⟩
  rw [Metric.infDist_zero_of_mem hx, zero_add]
  have hyx_norm : ‖y - x‖ < δ / 4 := by rwa [dist_eq_norm] at hy
  by_cases hyx : y = x
  · subst hyx; simp [Metric.infDist_zero_of_mem hx]
  · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    obtain ⟨z, hzS, hyz⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).mp
      (show Metric.infDist y S < Metric.infDist y S + ε₁ * ‖y - x‖ by nlinarith)
    rw [dist_eq_norm] at hyz
    have hd_le : Metric.infDist y S ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
    have hzx : ‖z - x‖ < δ := by
      calc ‖z - x‖ = ‖(y - x) - (y - z)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖y - z‖ := norm_sub_le _ _
        _ < ‖y - x‖ + (Metric.infDist y S + ε₁ * ‖y - x‖) := by linarith
        _ ≤ ‖y - x‖ + (‖y - x‖ + 1 * ‖y - x‖) := by
            have hε₁_le : ε₁ ≤ 1 := min_le_right _ _
            nlinarith
        _ = 3 * ‖y - x‖ := by ring
        _ < δ := by linarith
    have hvz : ⟪v, z - x⟫_ℝ ≤ ε₁ * ‖z - x‖ := hδ z hzS hzx
    have hvyz : ⟪v, y - z⟫_ℝ ≤ ‖y - z‖ := by
      calc ⟪v, y - z⟫_ℝ ≤ ‖v‖ * ‖y - z‖ := real_inner_le_norm v (y - z)
        _ ≤ 1 * ‖y - z‖ := by gcongr
        _ = ‖y - z‖ := one_mul _
    have hsplit : innerSL ℝ v (y - x) = ⟪v, y - z⟫_ℝ + ⟪v, z - x⟫_ℝ := by
      simp only [innerSL_apply_apply]
      rw [← inner_add_right]
      congr 1; abel
    have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
    have hε₁_le4 : ε₁ ≤ ε / 4 := min_le_left _ _
    have hzx_le : ‖z - x‖ ≤ 3 * ‖y - x‖ := by
      calc ‖z - x‖ = ‖(y - x) - (y - z)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖y - z‖ := norm_sub_le _ _
        _ ≤ ‖y - x‖ + (Metric.infDist y S + ε₁ * ‖y - x‖) := by linarith
        _ ≤ 3 * ‖y - x‖ := by nlinarith
    nlinarith

end SharedVariationalBridges

section GridDefs

/-- Uniform time step `μ_n := T / (n + 1)` indexing `n + 1 ∈ ℕ*` (Section 3, p. 7). -/
noncomputable def stepSize (T : ℝ) (n : ℕ) : ℝ :=
  T / ((n + 1 : ℕ) : ℝ)

theorem stepSize_def (T : ℝ) (n : ℕ) : stepSize T n = T / ((n + 1 : ℕ) : ℝ) := by
  rw [stepSize]

theorem stepSize_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < stepSize T n := by
  rw [stepSize_def]; positivity

theorem stepSize_le_T {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : stepSize T n ≤ T := by
  rw [stepSize_def]
  exact div_le_self hT (by exact_mod_cast Nat.succ_pos n)

/-- Uniform grid point `t_k^n := k * μ_n` for `k ∈ {0, ..., n + 1}`. -/
noncomputable def gridPoint (T : ℝ) (n k : ℕ) : ℝ :=
  (k : ℝ) * stepSize T n

theorem gridPoint_def (T : ℝ) (n k : ℕ) : gridPoint T n k = (k : ℝ) * stepSize T n := by
  rw [gridPoint]

@[simp]
theorem gridPoint_zero (T : ℝ) (n : ℕ) : gridPoint T n 0 = 0 := by
  simp [gridPoint_def]

@[simp]
theorem gridPoint_succ_self (T : ℝ) (n : ℕ) : gridPoint T n (n + 1) = T := by
  rw [gridPoint_def, stepSize_def]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

theorem gridPoint_succ (T : ℝ) (n k : ℕ) :
    gridPoint T n (k + 1) = gridPoint T n k + stepSize T n := by
  simp [gridPoint_def, add_mul]

theorem gridPoint_mem_Icc {T : ℝ} (hT : 0 < T) (n k : ℕ) (hk : k ≤ n + 1) :
    gridPoint T n k ∈ Set.Icc (0 : ℝ) T := by
  have hμ : 0 ≤ stepSize T n := (stepSize_pos hT n).le
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hμ, ?_⟩
  calc gridPoint T n k = (k : ℝ) * stepSize T n := gridPoint_def T n k
    _ ≤ ((n + 1 : ℕ) : ℝ) * stepSize T n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hμ
    _ = T := gridPoint_succ_self T n

/-- Index `k ∈ {0, ..., n}` of the subinterval `[t_k^n, t_{k+1}^n)` containing `t ∈ [0, T)` (and
`n` when `t = T`). -/
noncomputable def stepIndex (T : ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  if t < T then min n (Nat.floor (t / stepSize T n)) else n

theorem stepIndex_def (T : ℝ) (n : ℕ) (t : ℝ) :
    stepIndex T n t = if t < T then min n (Nat.floor (t / stepSize T n)) else n := by
  rw [stepIndex]

theorem stepIndex_le (T : ℝ) (n : ℕ) (t : ℝ) : stepIndex T n t ≤ n := by
  rw [stepIndex_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem stepIndex_lt_succ (T : ℝ) (n : ℕ) (t : ℝ) : stepIndex T n t < n + 1 :=
  Nat.lt_succ_of_le (stepIndex_le T n t)

theorem stepIndex_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) (n k : ℕ) (hk : k < n + 1) {t : ℝ}
    (ht : t ∈ Set.Ico (gridPoint T n k) (gridPoint T n (k + 1))) :
    stepIndex T n t = k := by
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  have htT : t < T := by
    calc t < gridPoint T n (k + 1) := ht.2
      _ ≤ gridPoint T n (n + 1) := by
          rw [gridPoint_def, gridPoint_def]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hμ.le
      _ = T := gridPoint_succ_self T n
  rw [stepIndex_def]
  simp only [htT, ↓reduceIte]
  have hfloor : Nat.floor (t / stepSize T n) = k := by
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg k) hμ.le) ht.1) hμ.le)]
    refine ⟨(le_div_iff₀ hμ).mpr ht.1, (div_lt_iff₀ hμ).mpr ?_⟩
    simpa [gridPoint_def] using ht.2
  rw [hfloor]
  exact min_eq_right (Nat.le_of_lt_succ hk)

theorem stepIndex_T {T : ℝ} (n : ℕ) : stepIndex T n T = n := by
  simp [stepIndex_def]

/-- Left-endpoint step function `δ_n(t)` (Section 3, p. 8): `t_k^n` on `[t_k^n, t_{k+1}^n)` and
`t_n^n` at `t = T`. -/
noncomputable def deltaStep (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  gridPoint T n (stepIndex T n t)

theorem deltaStep_def (T : ℝ) (n : ℕ) (t : ℝ) :
    deltaStep T n t = gridPoint T n (stepIndex T n t) := by
  rw [deltaStep]

/-- Right-endpoint step function `θ_n(t)` (Section 3, p. 8): `t_{k+1}^n` on `[t_k^n, t_{k+1}^n)` and
`T` at `t = T`. -/
noncomputable def thetaStep (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  gridPoint T n (stepIndex T n t + 1)

theorem thetaStep_def (T : ℝ) (n : ℕ) (t : ℝ) :
    thetaStep T n t = gridPoint T n (stepIndex T n t + 1) := by
  rw [thetaStep]

theorem thetaStep_sub_deltaStep (T : ℝ) (n : ℕ) (t : ℝ) :
    thetaStep T n t - deltaStep T n t = stepSize T n := by
  rw [thetaStep_def, deltaStep_def, gridPoint_succ]; ring

theorem deltaStep_le_and_le_thetaStep {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    deltaStep T n t ≤ t ∧ t ≤ thetaStep T n t := by
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  by_cases htT : t < T
  · have hdiv_nn : 0 ≤ t / stepSize T n := div_nonneg ht.1 hμ.le
    have hdiv_lt : t / stepSize T n < ((n + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hμ, ← gridPoint_def, gridPoint_succ_self]; exact htT
    have hfl_le : Nat.floor (t / stepSize T n) ≤ n := by
      have hlt : Nat.floor (t / stepSize T n) < n + 1 :=
        (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      exact Nat.le_of_lt_succ hlt
    have hidx : stepIndex T n t = Nat.floor (t / stepSize T n) := by
      rw [stepIndex_def]
      simp only [htT, ↓reduceIte, min_eq_right hfl_le]
    rw [deltaStep_def, thetaStep_def, hidx, gridPoint_def, gridPoint_def]
    refine ⟨(le_div_iff₀ hμ).mp (Nat.floor_le hdiv_nn), ?_⟩
    have hlt := (div_lt_iff₀ hμ).mp (Nat.lt_floor_add_one (t / stepSize T n))
    push_cast
    exact hlt.le
  · have hteq : t = T := le_antisymm ht.2 (not_lt.mp htT)
    rw [hteq, deltaStep_def, thetaStep_def, stepIndex_T, gridPoint_succ_self, gridPoint_def]
    refine ⟨?_, le_rfl⟩
    calc (n : ℝ) * stepSize T n ≤ ((n + 1 : ℕ) : ℝ) * stepSize T n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hμ.le
      _ = T := gridPoint_succ_self T n

theorem deltaStep_mem_Icc {T : ℝ} (hT : 0 < T) (n : ℕ) (t : ℝ) :
    deltaStep T n t ∈ Set.Icc (0 : ℝ) T :=
  gridPoint_mem_Icc hT n _ (Nat.le_succ_of_le (stepIndex_le T n t))

theorem thetaStep_mem_Icc {T : ℝ} (hT : 0 < T) (n : ℕ) (t : ℝ) :
    thetaStep T n t ∈ Set.Icc (0 : ℝ) T :=
  gridPoint_mem_Icc hT n _ (Nat.succ_le_succ (stepIndex_le T n t))

theorem abs_thetaStep_sub_le {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |thetaStep T n t - t| ≤ stepSize T n := by
  have ⟨h1, h2⟩ := deltaStep_le_and_le_thetaStep hT n ht
  have hdiff := thetaStep_sub_deltaStep T n t
  rw [abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

theorem abs_deltaStep_sub_le {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |deltaStep T n t - t| ≤ stepSize T n := by
  have ⟨h1, h2⟩ := deltaStep_le_and_le_thetaStep hT n ht
  have hdiff := thetaStep_sub_deltaStep T n t
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- Standard admissible tolerance sequence condition: `ε_n > 0` for all `n` and
`ε_n / μ_n² → 0` as `n → ∞` (Section 3, p. 7). -/
def IsAdmissibleTolerance (T : ℝ) (ε : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < ε n) ∧
    Filter.Tendsto (fun n : ℕ ↦ ε n / stepSize T n ^ 2) atTop (𝓝 0)

@[simp]
theorem isAdmissibleTolerance_iff {T : ℝ} {ε : ℕ → ℝ} :
    IsAdmissibleTolerance T ε ↔
      (∀ n : ℕ, 0 < ε n) ∧
        Filter.Tendsto (fun n : ℕ ↦ ε n / stepSize T n ^ 2) atTop (𝓝 0) := Iff.rfl

end GridDefs

section AlgorithmDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Predicate expressing that `nodes : ℕ → ℕ → H` satisfies the catching-up recursion with
approximate projections (eq. (4) / `\eqref{Prox-algorithm}`): `x_0^n = x₀` and for every
`k ∈ {0, ..., n}`,
`x_{k+1}^n ∈ proj_{C(t_{k+1}^n)}^{ε_n}(x_k^n + ∫_{t_k^n}^{t_{k+1}^n} f(s, x_k^n) ds)`. -/
def IsCatchingUpNodes (T : ℝ) (C : ℝ → Set H) (f : ℝ → H → H) (ε : ℕ → ℝ) (x₀ : H)
    (nodes : ℕ → ℕ → H) : Prop :=
  ∀ n : ℕ, nodes n 0 = x₀ ∧
    ∀ k : ℕ, k < n + 1 →
      nodes n (k + 1) ∈
        approxProjSet (C (gridPoint T n (k + 1))) (ε n)
          (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))

@[simp]
theorem isCatchingUpNodes_iff {T : ℝ} {C : ℝ → Set H} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H} :
    IsCatchingUpNodes T C f ε x₀ nodes ↔
      ∀ n : ℕ, nodes n 0 = x₀ ∧
        ∀ k : ℕ, k < n + 1 →
          nodes n (k + 1) ∈
            approxProjSet (C (gridPoint T n (k + 1))) (ε n)
              (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) :=
  Iff.rfl

/-- The continuous piecewise approximation curve `x_n : [0, T] → H` defined from the catching-up
nodes `nodes` (eq. (3) / `\eqref{Prox-algorithm-xn}`): on `[t_k^n, t_{k+1}^n]`,
`x_n(t) = x_k^n + ((t - t_k^n) / μ_n) (x_{k+1}^n - x_k^n - ∫_{t_k^n}^{t_{k+1}^n} f(s, x_k^n) ds)`
`+ ∫_{t_k^n}^t f(s, x_k^n) ds`. -/
noncomputable def catchingUpCurve (T : ℝ) (f : ℝ → H → H) (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) :
    H :=
  let k := stepIndex T n t
  let tk := gridPoint T n k
  let tk1 := gridPoint T n (k + 1)
  nodes n k +
    ((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
    ∫ s in tk..t, f s (nodes n k)

theorem catchingUpCurve_def (T : ℝ) (f : ℝ → H → H) (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) :
    catchingUpCurve T f nodes n t =
      let k := stepIndex T n t
      let tk := gridPoint T n k
      let tk1 := gridPoint T n (k + 1)
      nodes n k +
        ((t - tk) / stepSize T n) •
          (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
        ∫ s in tk..t, f s (nodes n k) := by
  rw [catchingUpCurve]

/-- Evaluation of `catchingUpCurve` at any grid point `t_k^n` (`k ≤ n + 1`) equals `nodes n k`. -/
theorem catchingUpCurve_gridPoint {T : ℝ} (hT : 0 < T) (f : ℝ → H → H) (nodes : ℕ → ℕ → H)
    (n k : ℕ) (hk : k ≤ n + 1) :
    catchingUpCurve T f nodes n (gridPoint T n k) = nodes n k := by
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  by_cases hlt : k < n + 1
  · have hmem : gridPoint T n k ∈ Set.Ico (gridPoint T n k) (gridPoint T n (k + 1)) :=
      ⟨le_rfl, by rw [gridPoint_succ]; linarith⟩
    have hidx : stepIndex T n (gridPoint T n k) = k := stepIndex_eq_of_mem_Ico hT n k hlt hmem
    rw [catchingUpCurve_def]
    simp only [hidx, sub_self, zero_div, zero_smul, add_zero, intervalIntegral.integral_same]
  · have hkeq : k = n + 1 := Nat.le_antisymm hk (not_lt.mp hlt)
    subst hkeq
    rw [gridPoint_succ_self, catchingUpCurve_def]
    dsimp only
    rw [stepIndex_T, gridPoint_succ_self]
    have hsub : T - gridPoint T n n = stepSize T n := by
      have h := gridPoint_succ T n n
      rw [gridPoint_succ_self] at h
      linarith
    rw [hsub, div_self hμ.ne', one_smul]
    abel

end AlgorithmDefs

end

end Papers.arxiv_2308_08093
