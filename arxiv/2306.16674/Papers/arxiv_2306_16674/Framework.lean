module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Yeh, Jing Yu, Yuanyuan Shi,
   Adam Wierman, "Online learning for robust voltage control under uncertain grid topology",
   arXiv:2306.16674 (v4), https://arxiv.org/abs/2306.16674, DOI:
   https://doi.org/10.1109/TSG.2024.3383804. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# General Consistent Model Chasing and Robust Control Framework

Formalizes the general online model-chasing and robust-control framework of Section IV
(Definition 2 `\label{def:consistent}`, $\gamma$-competitiveness, the robust trajectory set
$S^\Pi[\rho; \theta]$ from the unnumbered display (`04_proofs_unknowneta.tex:30--43`), and
Theorem 2 `\label{thm:ho}`, adapting Ho--Le--Doyle--Yue 2021 Theorem 2.5) of Christopher Yeh,
Jing Yu, Yuanyuan Shi, and Adam Wierman, *Online learning for robust voltage control under
uncertain grid topology* (`arXiv:2306.16674v4`).

All results are proved under standard Lean axioms on canonical Mathlib metric-space and
infinite-sum carriers (`PseudoMetricSpace`, `Metric.diam`, `Metric.infDist`, `IsCompact`,
`Summable`, `tsum`) with time-indexed goal functions `G : ℕ → S → U → ℝ`.

## Main declarations

- **Consistent parameters**:
  `Papers.arxiv_2306_16674.IsGeneralParamConsistent`,
  `Papers.arxiv_2306_16674.generalConsistentSet`,
  `Papers.arxiv_2306_16674.IsInfiniteConsistent`,
  `Papers.arxiv_2306_16674.infiniteConsistentSet`.
- **$\gamma$-competitiveness**:
  `Papers.arxiv_2306_16674.IsGammaCompetitiveOn`,
  `Papers.arxiv_2306_16674.IsGammaCompetitive`,
  `Papers.arxiv_2306_16674.summable_dist_of_isGammaCompetitive`,
  `Papers.arxiv_2306_16674.IsGammaCompetitiveInfDist`,
  `Papers.arxiv_2306_16674.isGammaCompetitive_of_infDist`.
- **Robust trajectory sets and robustness predicates** (`04_proofs_unknowneta.tex:30--43`,
  unnumbered display):
  `Papers.arxiv_2306_16674.InRobustTrajectories`,
  `Papers.arxiv_2306_16674.robustTrajectorySet`,
  `Papers.arxiv_2306_16674.IsFixedParamUniformlyRhoRobust`,
  `Papers.arxiv_2306_16674.IsUniformlyRhoRobust`,
  `Papers.arxiv_2306_16674.IsConsistentUniformlyRhoRobust`,
  `Papers.arxiv_2306_16674.IsPointwiseRobust`.
- **Finite-mistake guarantees**:
  `Papers.arxiv_2306_16674.thm_ho_part_i`,
  `Papers.arxiv_2306_16674.thm_ho_consistent_sharp`,
  `Papers.arxiv_2306_16674.thm_ho_consistent`,
  `Papers.arxiv_2306_16674.thm_ho_consistent_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_consistent_two_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_consistent_strict_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_sharp`,
  `Papers.arxiv_2306_16674.thm_ho`,
  `Papers.arxiv_2306_16674.thm_ho_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_two_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_strict_tsum`,
  `Papers.arxiv_2306_16674.lazySwitch`,
  `Papers.arxiv_2306_16674.thm_ho_fixed_sharp`,
  `Papers.arxiv_2306_16674.thm_ho_fixed`,
  `Papers.arxiv_2306_16674.thm_ho_fixed_tsum`,
  `Papers.arxiv_2306_16674.thm_ho_fixed_strict_tsum`.
- **Intended witness and boundary counterexample**:
  `Papers.arxiv_2306_16674.thm_ho_intended_witness`,
  `Papers.arxiv_2306_16674.not_thm_ho_strict_of_diam_zero_counterexample`.

## Formalization notes

- Theorem 2 (`\label{thm:ho}`, `04_proofs_unknowneta.tex:46--53`) states the strict inequality
  $\sum_{t=0}^\infty \mathcal{G}_t(x_t, u_t) < \max\{1, M_\rho^\Pi\}
  (\frac{2\gamma}{\rho}\mathrm{diam}(\mathsf{K}) + 1)$ without excluding
  $\mathrm{diam}(\mathsf{K}) = 0$. When $\mathsf{K}$ is a singleton
  ($\mathrm{diam}(\mathsf{K}) = 0$) and $M \ge 1$ with an initial violation, both sides equal
  $\max\{1, M\}$ (`not_thm_ho_strict_of_diam_zero_counterexample`). The nonstrict `≤` bounds
  (`thm_ho_*_two_tsum`, `thm_ho_fixed_tsum`) hold unconditionally for all compact $\mathsf{K}$,
  while the strict `<` bounds (`thm_ho_strict_tsum`, `thm_ho_consistent_strict_tsum`,
  `thm_ho_fixed_strict_tsum`) require `0 < Metric.diam Kset` (and `0 < γ`).
-/

public section

namespace Papers.arxiv_2306_16674

open Filter Topology

/-! ### 1. Consistent Parameters and Consistent Sets -/

section ConsistentParameters

variable {S U K : Type*} [Add S]
variable (T : K → Set ((S → U → S) × (ℕ → S))) (Kset : Set K) (x : ℕ → S) (u : ℕ → U)

/-- A parameter `θ ∈ Kset` is consistent with the observed trajectory `(x, u)` up to time `t`
if there exists a dynamics-disturbance pair `(f, w) ∈ T θ` reproducing `x (τ + 1) = f (x τ) (u τ)
+ w τ` for every `τ < t`. -/
def IsGeneralParamConsistent (θ : K) (t : ℕ) : Prop :=
  θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ < t, x (τ + 1) = f (x τ) (u τ) + w τ

theorem isGeneralParamConsistent_def (θ : K) (t : ℕ) :
    IsGeneralParamConsistent T Kset x u θ t =
      (θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ < t, x (τ + 1) = f (x τ) (u τ) + w τ) := by rfl

@[simp]
theorem isGeneralParamConsistent_iff (θ : K) (t : ℕ) :
    IsGeneralParamConsistent T Kset x u θ t ↔
      θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ < t, x (τ + 1) = f (x τ) (u τ) + w τ := by rfl

/-- The consistent parameter set at time `t`, consisting of all `θ ∈ Kset` consistent with the
trajectory prefix `(x, u)` on `[0, t)`. -/
def generalConsistentSet (t : ℕ) : Set K :=
  {θ | IsGeneralParamConsistent T Kset x u θ t}

theorem generalConsistentSet_def (t : ℕ) :
    generalConsistentSet T Kset x u t = {θ | IsGeneralParamConsistent T Kset x u θ t} := by rfl

@[simp]
theorem mem_generalConsistentSet (t : ℕ) (θ : K) :
    θ ∈ generalConsistentSet T Kset x u t ↔ IsGeneralParamConsistent T Kset x u θ t := by rfl

/-- Every consistent parameter set is a subset of the parameter domain `Kset`. -/
theorem generalConsistentSet_subset_Kset (t : ℕ) : generalConsistentSet T Kset x u t ⊆ Kset :=
  fun _ h ↦ h.1

/-- Consistent parameter sets form a decreasing chain in time. -/
theorem generalConsistentSet_antitone : Antitone (generalConsistentSet T Kset x u) :=
  fun _ _ hle _ ⟨hK, f, w, hfw, hdyn⟩ ↦ ⟨hK, f, w, hfw, fun τ hτ ↦ hdyn τ (lt_of_lt_of_le hτ hle)⟩

/-- A parameter `θ ∈ Kset` is consistent with the entire infinite trajectory `(x, u)` if there
exists `(f, w) ∈ T θ` satisfying `x (τ + 1) = f (x τ) (u τ) + w τ` for every `τ : ℕ`. -/
def IsInfiniteConsistent (θ : K) : Prop :=
  θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ : ℕ, x (τ + 1) = f (x τ) (u τ) + w τ

theorem isInfiniteConsistent_def (θ : K) :
    IsInfiniteConsistent T Kset x u θ =
      (θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ : ℕ, x (τ + 1) = f (x τ) (u τ) + w τ) := by rfl

@[simp]
theorem isInfiniteConsistent_iff (θ : K) :
    IsInfiniteConsistent T Kset x u θ ↔
      θ ∈ Kset ∧ ∃ f w, (f, w) ∈ T θ ∧ ∀ τ : ℕ, x (τ + 1) = f (x τ) (u τ) + w τ := by rfl

/-- The infinite-horizon consistent parameter set consisting of all parameters in `Kset`
consistent with the full trajectory `(x, u)`. -/
def infiniteConsistentSet : Set K :=
  {θ | IsInfiniteConsistent T Kset x u θ}

theorem infiniteConsistentSet_def :
    infiniteConsistentSet T Kset x u = {θ | IsInfiniteConsistent T Kset x u θ} := by rfl

@[simp]
theorem mem_infiniteConsistentSet (θ : K) :
    θ ∈ infiniteConsistentSet T Kset x u ↔ IsInfiniteConsistent T Kset x u θ := by rfl

/-- The infinite-horizon consistent set is contained in `Kset`. -/
theorem infiniteConsistentSet_subset_Kset : infiniteConsistentSet T Kset x u ⊆ Kset :=
  fun _ h ↦ h.1

/-- The infinite-horizon consistent set is contained in every finite-horizon consistent set. -/
theorem infiniteConsistentSet_subset_generalConsistentSet (t : ℕ) :
    infiniteConsistentSet T Kset x u ⊆ generalConsistentSet T Kset x u t :=
  fun _ ⟨hK, f, w, hfw, hdyn⟩ ↦ ⟨hK, f, w, hfw, fun τ _ ↦ hdyn τ⟩

/-- If every finite-horizon consistent set is closed and `θ t` is consistent at each time `t`,
then any limit point of `θ` belongs to every finite-horizon consistent set. -/
theorem mem_generalConsistentSet_of_tendsto [TopologicalSpace K]
    {T : K → Set ((S → U → S) × (ℕ → S))} {Kset : Set K}
    {x : ℕ → S} {u : ℕ → U} {θ : ℕ → K} {θ_inf : K}
    (hclosed : ∀ t, IsClosed (generalConsistentSet T Kset x u t))
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (htend : Tendsto θ atTop (𝓝 θ_inf)) (t : ℕ) :
    θ_inf ∈ generalConsistentSet T Kset x u t := by
  refine (hclosed t).mem_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop t] with n hn
  exact generalConsistentSet_antitone T Kset x u hn (hcons n)

end ConsistentParameters

/-! ### 2. $\gamma$-Competitiveness -/

section GammaCompetitive

variable {K : Type*} [PseudoMetricSpace K]

/-- A parameter sequence `θ` is `γ`-competitive on horizon `T` with scale `D` if its cumulative
movement over the first `T` steps is at most `γ * D`. -/
def IsGammaCompetitiveOn (θ : ℕ → K) (γ D : ℝ) (T : ℕ) : Prop :=
  ∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤ γ * D

theorem isGammaCompetitiveOn_def (θ : ℕ → K) (γ D : ℝ) (T : ℕ) :
    IsGammaCompetitiveOn θ γ D T =
      (∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤ γ * D) := by rfl

@[simp]
theorem isGammaCompetitiveOn_iff (θ : ℕ → K) (γ D : ℝ) (T : ℕ) :
    IsGammaCompetitiveOn θ γ D T ↔
      ∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤ γ * D := by rfl

/-- A parameter sequence `θ` is `γ`-competitive relative to `Metric.diam Kset` if every
finite prefix has cumulative movement at most `γ * Metric.diam Kset`. -/
def IsGammaCompetitive (Kset : Set K) (θ : ℕ → K) (γ : ℝ) : Prop :=
  ∀ T : ℕ, IsGammaCompetitiveOn θ γ (Metric.diam Kset) T

theorem isGammaCompetitive_def (Kset : Set K) (θ : ℕ → K) (γ : ℝ) :
    IsGammaCompetitive Kset θ γ =
      (∀ T : ℕ, IsGammaCompetitiveOn θ γ (Metric.diam Kset) T) := by rfl

@[simp]
theorem isGammaCompetitive_iff (Kset : Set K) (θ : ℕ → K) (γ : ℝ) :
    IsGammaCompetitive Kset θ γ ↔
      ∀ T : ℕ, IsGammaCompetitiveOn θ γ (Metric.diam Kset) T := by rfl

/-- A `γ`-competitive sequence has summable step lengths whose infinite sum is bounded by
`γ * Metric.diam Kset`. -/
theorem summable_dist_of_isGammaCompetitive {Kset : Set K} {θ : ℕ → K} {γ : ℝ}
    (hcomp : IsGammaCompetitive Kset θ γ) :
    Summable (fun t ↦ dist (θ (t + 1)) (θ t)) ∧
      ∑' t, dist (θ (t + 1)) (θ t) ≤ γ * Metric.diam Kset :=
  ⟨summable_of_sum_range_le (fun _ ↦ dist_nonneg) hcomp,
   Real.tsum_le_of_sum_range_le (fun _ ↦ dist_nonneg) hcomp⟩

/-- Point-to-set competitive-ratio condition bounding cumulative parameter movement by
`γ * sup_{θ₀ ∈ Kset} dist(θ₀, PInf)`. -/
def IsGammaCompetitiveInfDist (Kset PInf : Set K) (θ : ℕ → K) (γ : ℝ) : Prop :=
  ∀ T : ℕ, ∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤
    γ * sSup ((fun θ₀ ↦ Metric.infDist θ₀ PInf) '' Kset)

theorem isGammaCompetitiveInfDist_def (Kset PInf : Set K) (θ : ℕ → K) (γ : ℝ) :
    IsGammaCompetitiveInfDist Kset PInf θ γ =
      (∀ T : ℕ, ∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤
        γ * sSup ((fun θ₀ ↦ Metric.infDist θ₀ PInf) '' Kset)) := by rfl

@[simp]
theorem isGammaCompetitiveInfDist_iff (Kset PInf : Set K) (θ : ℕ → K) (γ : ℝ) :
    IsGammaCompetitiveInfDist Kset PInf θ γ ↔
      ∀ T : ℕ, ∑ t ∈ Finset.range T, dist (θ (t + 1)) (θ t) ≤
        γ * sSup ((fun θ₀ ↦ Metric.infDist θ₀ PInf) '' Kset) := by rfl

/-- For a bounded parameter domain `Kset` containing a nonempty consistent limit set `PInf`,
`γ`-competitiveness with respect to `sup_{θ₀ ∈ Kset} infDist θ₀ PInf` implies
`γ`-competitiveness with respect to `Metric.diam Kset`. -/
theorem isGammaCompetitive_of_infDist {Kset PInf : Set K} {θ : ℕ → K} {γ : ℝ}
    (hγ : 0 ≤ γ) (hPne : PInf.Nonempty) (hPsub : PInf ⊆ Kset)
    (hbdd : Bornology.IsBounded Kset) (hcomp : IsGammaCompetitiveInfDist Kset PInf θ γ) :
    IsGammaCompetitive Kset θ γ := by
  obtain ⟨p, hp⟩ := hPne
  have hKne : ((fun θ₀ ↦ Metric.infDist θ₀ PInf) '' Kset).Nonempty :=
    ⟨Metric.infDist p PInf, p, hPsub hp, rfl⟩
  have hsup : sSup ((fun θ₀ ↦ Metric.infDist θ₀ PInf) '' Kset) ≤ Metric.diam Kset := by
    refine csSup_le hKne ?_
    rintro _ ⟨θ₀, hθ₀, rfl⟩
    exact le_trans (Metric.infDist_le_dist_of_mem hp)
      (Metric.dist_le_diam_of_mem hbdd hθ₀ (hPsub hp))
  exact fun T ↦ le_trans (hcomp T) (mul_le_mul_of_nonneg_left hsup hγ)

end GammaCompetitive

/-!
### 3. Robust Trajectory Set $S^\Pi[\rho; \theta]$ and Robustness Predicates

Defined in the unnumbered display (`04_proofs_unknowneta.tex:30--43`).
-/

section RobustnessPredicates

variable {S U K : Type*} [Add S] [PseudoMetricSpace K]
variable (T : K → Set ((S → U → S) × (ℕ → S))) (Kset : Set K)
variable (Pi : K → S → U) (G : ℕ → S → U → ℝ)

/-- Membership of a tail trajectory `(x, u)` starting at time `a` in the robust trajectory set
around `θ` at radius `ρ`: there exist `(f, w) ∈ T θ` and a single fixed parameter estimate `θhat`
with `dist θhat θ ≤ ρ` generating `u (a + i) = Pi θhat (x (a + i))` and
`x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)` for all `i : ℕ`. -/
def InRobustTrajectories (ρ : ℝ) (θ : K) (a : ℕ) (x : ℕ → S) (u : ℕ → U) : Prop :=
  ∃ f w, (f, w) ∈ T θ ∧ ∃ θhat : K, dist θhat θ ≤ ρ ∧
    (∀ i : ℕ, u (a + i) = Pi θhat (x (a + i))) ∧
    (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i))

theorem inRobustTrajectories_def (ρ : ℝ) (θ : K) (a : ℕ) (x : ℕ → S) (u : ℕ → U) :
    InRobustTrajectories T Pi ρ θ a x u =
      (∃ f w, (f, w) ∈ T θ ∧ ∃ θhat : K, dist θhat θ ≤ ρ ∧
        (∀ i : ℕ, u (a + i) = Pi θhat (x (a + i))) ∧
        (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i))) := by rfl

@[simp]
theorem inRobustTrajectories_iff (ρ : ℝ) (θ : K) (a : ℕ) (x : ℕ → S) (u : ℕ → U) :
    InRobustTrajectories T Pi ρ θ a x u ↔
      ∃ f w, (f, w) ∈ T θ ∧ ∃ θhat : K, dist θhat θ ≤ ρ ∧
        (∀ i : ℕ, u (a + i) = Pi θhat (x (a + i))) ∧
        (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) := by rfl

/-- The set of all trajectories starting at time `a` belonging to the robust trajectory family
around `θ` at radius `ρ`. -/
def robustTrajectorySet (ρ : ℝ) (θ : K) (a : ℕ) : Set ((ℕ → S) × (ℕ → U)) :=
  {p | InRobustTrajectories T Pi ρ θ a p.1 p.2}

theorem robustTrajectorySet_def (ρ : ℝ) (θ : K) (a : ℕ) :
    robustTrajectorySet T Pi ρ θ a = {p | InRobustTrajectories T Pi ρ θ a p.1 p.2} := by rfl

@[simp]
theorem mem_robustTrajectorySet (ρ : ℝ) (θ : K) (a : ℕ) (p : (ℕ → S) × (ℕ → U)) :
    p ∈ robustTrajectorySet T Pi ρ θ a ↔ InRobustTrajectories T Pi ρ θ a p.1 p.2 := by rfl

/-- Fixed-parameter uniform `ρ`-robustness: for every `θ ∈ Kset`, `(f, w) ∈ T θ`, fixed estimate
`θhat` with `dist θhat θ ≤ ρ`, and finite window `[a, a + H)` generated by `Pi θhat` and
`(f, w)`, the cumulative goal cost over `[a, a + H)` is at most `M`. -/
def IsFixedParamUniformlyRhoRobust (ρ M : ℝ) : Prop :=
  ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : K, dist θhat θ ≤ ρ →
    ∀ a H : ℕ, ∀ x : ℕ → S, ∀ u : ℕ → U,
      (∀ i < H, u (a + i) = Pi θhat (x (a + i))) →
      (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
      ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M

theorem isFixedParamUniformlyRhoRobust_def (ρ M : ℝ) :
    IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M =
      (∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : K, dist θhat θ ≤ ρ →
        ∀ a H : ℕ, ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, u (a + i) = Pi θhat (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M) := by rfl

@[simp]
theorem isFixedParamUniformlyRhoRobust_iff (ρ M : ℝ) :
    IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M ↔
      ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : K, dist θhat θ ≤ ρ →
        ∀ a H : ℕ, ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, u (a + i) = Pi θhat (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M := by rfl

/-- Time-varying uniform `ρ`-robustness: for every `θ ∈ Kset`, `(f, w) ∈ T θ`, and finite window
`[a, a + H)` generated by time-varying parameter estimates `θhat` staying within distance `ρ` of
`θ`, the cumulative goal cost over `[a, a + H)` is at most `M`. -/
def IsUniformlyRhoRobust (ρ M : ℝ) : Prop :=
  ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
    (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
    ∀ x : ℕ → S, ∀ u : ℕ → U,
      (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
      (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
      ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M

theorem isUniformlyRhoRobust_def (ρ M : ℝ) :
    IsUniformlyRhoRobust T Kset Pi G ρ M =
      (∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
        (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
        ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M) := by rfl

@[simp]
theorem isUniformlyRhoRobust_iff (ρ M : ℝ) :
    IsUniformlyRhoRobust T Kset Pi G ρ M ↔
      ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
        (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
        ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M := by rfl

/-- Consistent-parameter time-varying uniform `ρ`-robustness: for every `θ ∈ Kset`, `(f, w) ∈ T θ`,
and finite window `[a, a + H)` generated by consistent time-varying parameter estimates
`θhat (a + i) ∈ generalConsistentSet T Kset x u (a + i)` staying within distance `ρ` of `θ`, the
cumulative goal cost over `[a, a + H)` is at most `M`. -/
def IsConsistentUniformlyRhoRobust (ρ M : ℝ) : Prop :=
  ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
    (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
    ∀ x : ℕ → S, ∀ u : ℕ → U,
      (∀ i < H, θhat (a + i) ∈ generalConsistentSet T Kset x u (a + i)) →
      (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
      (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
      ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M

theorem isConsistentUniformlyRhoRobust_def (ρ M : ℝ) :
    IsConsistentUniformlyRhoRobust T Kset Pi G ρ M =
      (∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
        (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
        ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, θhat (a + i) ∈ generalConsistentSet T Kset x u (a + i)) →
          (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M) := by rfl

@[simp]
theorem isConsistentUniformlyRhoRobust_iff (ρ M : ℝ) :
    IsConsistentUniformlyRhoRobust T Kset Pi G ρ M ↔
      ∀ θ ∈ Kset, ∀ f w, (f, w) ∈ T θ → ∀ θhat : ℕ → K, ∀ a H : ℕ,
        (∀ i < H, dist (θhat (a + i)) θ ≤ ρ) →
        ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i < H, θhat (a + i) ∈ generalConsistentSet T Kset x u (a + i)) →
          (∀ i < H, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i < H, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M := by rfl

/-- Pointwise robustness of a control oracle: for every `θ ∈ Kset`, there exists a positive
radius `ρ > 0` such that every infinite tail trajectory generated by `(f, w) ∈ T θ` and
time-varying parameter estimates staying within distance `ρ` of `θ` has summable goal cost. -/
def IsPointwiseRobust : Prop :=
  ∀ θ ∈ Kset, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ f w, (f, w) ∈ T θ → ∀ a : ℕ, ∀ θhat : ℕ → K, ∀ x : ℕ → S, ∀ u : ℕ → U,
      (∀ i : ℕ, dist (θhat (a + i)) θ ≤ ρ) →
      (∀ i : ℕ, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
      (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
      Summable (fun i : ℕ ↦ G (a + i) (x (a + i)) (u (a + i)))

theorem isPointwiseRobust_def :
    IsPointwiseRobust T Kset Pi G =
      (∀ θ ∈ Kset, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ f w, (f, w) ∈ T θ → ∀ a : ℕ, ∀ θhat : ℕ → K, ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i : ℕ, dist (θhat (a + i)) θ ≤ ρ) →
          (∀ i : ℕ, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          Summable (fun i : ℕ ↦ G (a + i) (x (a + i)) (u (a + i)))) := by rfl

@[simp]
theorem isPointwiseRobust_iff :
    IsPointwiseRobust T Kset Pi G ↔
      ∀ θ ∈ Kset, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ f w, (f, w) ∈ T θ → ∀ a : ℕ, ∀ θhat : ℕ → K, ∀ x : ℕ → S, ∀ u : ℕ → U,
          (∀ i : ℕ, dist (θhat (a + i)) θ ≤ ρ) →
          (∀ i : ℕ, u (a + i) = Pi (θhat (a + i)) (x (a + i))) →
          (∀ i : ℕ, x (a + i + 1) = f (x (a + i)) (u (a + i)) + w (a + i)) →
          Summable (fun i : ℕ ↦ G (a + i) (x (a + i)) (u (a + i))) := by rfl

variable {T Kset Pi G}

/-- Time-varying uniform `ρ`-robustness implies consistent-parameter uniform `ρ`-robustness. -/
theorem IsUniformlyRhoRobust.toConsistent {ρ M : ℝ}
    (h : IsUniformlyRhoRobust T Kset Pi G ρ M) :
    IsConsistentUniformlyRhoRobust T Kset Pi G ρ M :=
  fun θ hθ f w hfw θhat a H hdist x u _ hu hx ↦
    h θ hθ f w hfw θhat a H hdist x u hu hx

/-- Under fixed-parameter uniform `ρ`-robustness and nonnegative goal functions, every infinite
trajectory in the robust trajectory set has summable cost bounded by `M`. -/
theorem summable_and_tsum_le_of_inRobustTrajectories {ρ M : ℝ} {θ : K} {a : ℕ}
    {x : ℕ → S} {u : ℕ → U}
    (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hθ : θ ∈ Kset) (hG : ∀ t s v, 0 ≤ G t s v)
    (htraj : InRobustTrajectories T Pi ρ θ a x u) :
    Summable (fun i ↦ G (a + i) (x (a + i)) (u (a + i))) ∧
      ∑' i, G (a + i) (x (a + i)) (u (a + i)) ≤ M := by
  obtain ⟨f, w, hfw, θhat, hdist, hu, hx⟩ := htraj
  have hbd : ∀ H : ℕ, ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) ≤ M := fun H ↦
    hrob θ hθ f w hfw θhat hdist a H x u (fun i _ ↦ hu i) (fun i _ ↦ hx i)
  exact ⟨summable_of_sum_range_le (fun _ ↦ hG _ _ _) hbd,
    Real.tsum_le_of_sum_range_le (fun _ ↦ hG _ _ _) hbd⟩

/-- Conversely, a uniform infinite-horizon cost bound `M` over all robust trajectories implies
fixed-parameter uniform `ρ`-robustness on all finite windows when `G` is nonnegative. -/
theorem isFixedParamUniformlyRhoRobust_of_inRobustTrajectories {ρ M : ℝ}
    (hG : ∀ t s v, 0 ≤ G t s v)
    (hinf : ∀ θ ∈ Kset, ∀ a : ℕ, ∀ x : ℕ → S, ∀ u : ℕ → U,
      InRobustTrajectories T Pi ρ θ a x u →
        Summable (fun i ↦ G (a + i) (x (a + i)) (u (a + i))) ∧
          ∑' i, G (a + i) (x (a + i)) (u (a + i)) ≤ M) :
    IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M := by
  intro θ hθ f w hfw θhat hdist a H x u hu hx
  let xTail : ℕ → S := Nat.rec (x a) (fun i s ↦ f s (Pi θhat s) + w (a + i))
  let x' : ℕ → S := fun t ↦ if a ≤ t then xTail (t - a) else x t
  let u' : ℕ → U := fun t ↦ Pi θhat (x' t)
  have hx'_add : ∀ i : ℕ, x' (a + i) = xTail i := fun i ↦ by simp [x']
  have htraj : InRobustTrajectories T Pi ρ θ a x' u' := by
    refine ⟨f, w, hfw, θhat, hdist, fun i ↦ rfl, fun i ↦ ?_⟩
    rw [show a + i + 1 = a + (i + 1) by omega, hx'_add, hx'_add]
    dsimp only [u']
    rw [hx'_add]
  have hmatch : ∀ i ≤ H, xTail i = x (a + i) := by
    intro i hi
    induction i with
    | zero => simp [xTail]
    | succ i ih =>
      have hi' : i < H := Nat.lt_of_succ_le hi
      have hprev : xTail i = x (a + i) := ih (Nat.le_of_lt hi')
      change f (xTail i) (Pi θhat (xTail i)) + w (a + i) = x (a + (i + 1))
      rw [hprev, ← hu i hi', show a + (i + 1) = a + i + 1 by omega, ← hx i hi']
  obtain ⟨hsumm, htsum⟩ := hinf θ hθ a x' u' htraj
  have hsum_eq :
      ∑ i ∈ Finset.range H, G (a + i) (x (a + i)) (u (a + i)) =
        ∑ i ∈ Finset.range H, G (a + i) (x' (a + i)) (u' (a + i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < H := Finset.mem_range.mp hi
    have hxi : x' (a + i) = x (a + i) := by rw [hx'_add, hmatch i (Nat.le_of_lt hi')]
    have hui : u' (a + i) = u (a + i) := by simp [u', hxi, hu i hi']
    rw [hxi, hui]
  rw [hsum_eq]
  exact le_trans (hsumm.sum_le_tsum (Finset.range H) (fun i _ ↦ hG _ _ _)) htsum

/-- Time-varying uniform `ρ`-robustness implies fixed-parameter uniform `ρ`-robustness. -/
theorem IsUniformlyRhoRobust.toFixedParam {ρ M : ℝ}
    (h : IsUniformlyRhoRobust T Kset Pi G ρ M) :
    IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M :=
  fun θ hθ f w hfw θhat hdist a H x u hu hx ↦
    h θ hθ f w hfw (fun _ ↦ θhat) a H (fun _ _ ↦ hdist) x u hu hx

/-- Uniform `ρ`-robustness at positive radius `ρ` implies pointwise robustness for nonnegative
goal functions. -/
theorem IsUniformlyRhoRobust.toPointwiseRobust {ρ M : ℝ}
    (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M) (hρ : 0 < ρ) (hG : ∀ t s v, 0 ≤ G t s v) :
    IsPointwiseRobust T Kset Pi G := by
  intro θ hθ
  refine ⟨ρ, hρ, fun f w hfw a θhat x u hdist hu hx ↦ ?_⟩
  exact summable_of_sum_range_le (c := M) (fun _ ↦ hG _ _ _) fun H ↦
    hrob θ hθ f w hfw θhat a H (fun i _ ↦ hdist i) x u (fun i _ ↦ hu i) (fun i _ ↦ hx i)

end RobustnessPredicates

/-! ### 4. Finite-Mistake Guarantees (`\label{thm:ho}`, Parts (i) and (ii)) -/

section FiniteMistakeGuarantees

variable {S U K : Type*} [Add S] [PseudoMetricSpace K]
variable {T : K → Set ((S → U → S) × (ℕ → S))} {Kset : Set K}
variable {Pi : K → S → U} {G : ℕ → S → U → ℝ}
variable {x : ℕ → S} {u : ℕ → U} {θ : ℕ → K} {ρ γ M : ℝ}

/-- Triangle-inequality lower bound relating endpoint distance to path length along `[a, b)`. -/
private lemma dist_le_sum_Ico_dist (θ : ℕ → K) {a b : ℕ} (hab : a ≤ b) :
    dist (θ a) (θ b) ≤ ∑ t ∈ Finset.Ico a b, dist (θ (t + 1)) (θ t) := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle]
      calc dist (θ a) (θ (b + 1))
          ≤ dist (θ a) (θ b) + dist (θ b) (θ (b + 1)) := dist_triangle _ _ _
        _ = dist (θ a) (θ b) + dist (θ (b + 1)) (θ b) := by rw [dist_comm (θ b)]
        _ ≤ (∑ t ∈ Finset.Ico a b, dist (θ (t + 1)) (θ t)) + dist (θ (b + 1)) (θ b) := by
            gcongr; exact ih hle

/-- Helper converting a nonstrict `max 1 M * (γ * D / ρ + 1)` bound into the strict bound
`max 1 M * (2 * γ * D / ρ + 1)` when `ρ, γ, D > 0`. -/
private lemma max_one_mul_lt_two {D : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hD : 0 < D) :
    max 1 M * (γ * D / ρ + 1) < max 1 M * (2 * γ * D / ρ + 1) := by
  have hmax : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hq : 0 < γ * D / ρ := div_pos (mul_pos hγ hD) hρ
  have hlt : γ * D / ρ + 1 < 2 * γ * D / ρ + 1 := by
    have : 2 * γ * D / ρ = 2 * (γ * D / ρ) := by ring
    linarith
  exact mul_lt_mul_of_pos_left hlt hmax

omit [PseudoMetricSpace K] in
/-- Consistent sets depend only on the trajectory values `x τ` for `τ ≤ t`. -/
private lemma generalConsistentSet_congr_le {x' : ℕ → S} {t : ℕ}
    (hx : ∀ τ ≤ t, x' τ = x τ) :
    generalConsistentSet T Kset x' u t = generalConsistentSet T Kset x u t := by
  ext θ'
  simp only [mem_generalConsistentSet, isGeneralParamConsistent_iff]
  refine and_congr_right fun _ ↦ exists₂_congr fun f w ↦ and_congr_right fun _ ↦
    forall₂_congr fun τ hτ ↦ ?_
  rw [hx (τ + 1) (by omega), hx τ (by omega)]

/-- Finite-mistake guarantee for pointwise robust control oracles on compact parameter domains:
when the parameter sequence has summable step lengths and its limit in `Kset` is infinitely
consistent with the trajectory, the total goal cost over the infinite horizon is summable. -/
theorem thm_ho_part_i
    (hK : IsCompact Kset) (hθK : ∀ t, θ t ∈ Kset)
    (hsumm : Summable (fun t ↦ dist (θ (t + 1)) (θ t)))
    (hlim : ∀ θ_inf, Tendsto θ atTop (𝓝 θ_inf) → θ_inf ∈ infiniteConsistentSet T Kset x u)
    (hrob : IsPointwiseRobust T Kset Pi G) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) := by
  have hsumm' : Summable (fun t ↦ dist (θ t) (θ (t + 1))) := by
    simpa only [dist_comm] using hsumm
  obtain ⟨θ_inf, hθ_infK, htend⟩ :=
    cauchySeq_tendsto_of_isComplete hK.isComplete hθK (cauchySeq_of_summable_dist hsumm')
  obtain ⟨_, f, w, hfw, hdyn⟩ := hlim θ_inf htend
  obtain ⟨ρ, hρ, hrob_θ⟩ := hrob θ_inf hθ_infK
  obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp htend ρ hρ
  have htail : Summable (fun i ↦ G (a + i) (x (a + i)) (u (a + i))) :=
    hrob_θ f w hfw a θ x u (fun i ↦ le_of_lt (ha (a + i) (Nat.le_add_right a i)))
      (fun i ↦ hu (a + i)) (fun i ↦ hdyn (a + i))
  exact (summable_nat_add_iff a).mp (by simpa only [add_comm] using htail)

/-- Single-epoch cost bound via an auxiliary one-step continuation `x'` from a consistent
endpoint `e = b - 1`, avoiding any per-epoch boundary loss. -/
private lemma epoch_sum_le_of_consistentUniformlyRhoRobust
    (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hu : ∀ t, u t = Pi (θ t) (x t)) {a b : ℕ} (hab : a < b)
    (hdist : ∀ t, a ≤ t → t < b → dist (θ t) (θ (b - 1)) ≤ ρ) :
    ∑ t ∈ Finset.Ico a b, G t (x t) (u t) ≤ M := by
  set e := b - 1
  obtain ⟨hθe, f, w, hfw, hdyn⟩ := hcons e
  let x' : ℕ → S := fun t ↦ if t ≤ e then x t else f (x e) (u e) + w e
  have hx'_le : ∀ τ ≤ e, x' τ = x τ := fun τ hτ ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hτ).elim
  have hx'_eq : ∀ i < b - a, x' (a + i) = x (a + i) := fun i hi ↦
    hx'_le (a + i) (by omega)
  have hsum : ∑ i ∈ Finset.range (b - a), G (a + i) (x' (a + i)) (u (a + i)) ≤ M := by
    refine hrob (θ e) hθe f w hfw θ a (b - a)
      (fun i hi ↦ hdist (a + i) (Nat.le_add_right a i) (by omega)) x' u
      (fun i hi ↦ ?_) (fun i hi ↦ by rw [hx'_eq i hi, hu]) (fun i hi ↦ ?_)
    · rw [generalConsistentSet_congr_le fun τ hτ ↦ hx'_le τ (by omega)]
      exact hcons (a + i)
    · rw [hx'_eq i hi]
      dsimp only [x']
      split_ifs with h
      · exact hdyn (a + i) (by omega)
      · have heq : a + i = e := by omega
        rw [heq]
  rw [Finset.sum_Ico_eq_sum_range]
  have hcongr :
      ∑ i ∈ Finset.range (b - a), G (a + i) (x (a + i)) (u (a + i)) =
        ∑ i ∈ Finset.range (b - a), G (a + i) (x' (a + i)) (u (a + i)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hx'_eq i (Finset.mem_range.mp hi)]
  exact hcongr ▸ hsum

/-- Partitioning `[a, b)` greedily at the earliest diameter-exceeding time yields `k` epochs
charging `k * ρ` against path length and `(k + 1) * M` against total goal cost. -/
private lemma epoch_partition_eager
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    ∀ n a b : ℕ, b - a = n → a ≤ b →
      ∃ k : ℕ, (k : ℝ) * ρ ≤ ∑ t ∈ Finset.Ico a b, dist (θ (t + 1)) (θ t) ∧
        ∑ t ∈ Finset.Ico a b, G t (x t) (u t) ≤ ((k : ℝ) + 1) * M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hlen hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨0, by simp, by simpa using hM⟩
    · by_cases hsplit : ∃ s, a ≤ s ∧ s < b ∧ ∃ t, a ≤ t ∧ t < s ∧ ρ < dist (θ t) (θ s)
      · let s := Nat.find hsplit
        obtain ⟨has, hsb, t₀, hat₀, ht₀s, hdist₀⟩ := Nat.find_spec hsplit
        have has_lt : a < s := lt_of_le_of_lt hat₀ ht₀s
        have hmin : ∀ s', a ≤ s' → s' < s → ∀ t, a ≤ t → t < s' → dist (θ t) (θ s') ≤ ρ := by
          intro s' has' hs's t hat hts'
          by_contra hgt; push Not at hgt
          exact Nat.find_min hsplit hs's ⟨has', lt_trans hs's hsb, t, hat, hts', hgt⟩
        have hcost_left : ∑ t ∈ Finset.Ico a s, G t (x t) (u t) ≤ M := by
          refine epoch_sum_le_of_consistentUniformlyRhoRobust hrob hcons hu has_lt
            fun t hat hts ↦ ?_
          rcases lt_or_eq_of_le (show t ≤ s - 1 by omega) with htlt | rfl
          · exact hmin (s - 1) (by omega) (by omega) t hat htlt
          · simp [le_of_lt hρ]
        have hpath_left : ρ ≤ ∑ t ∈ Finset.Ico a s, dist (θ (t + 1)) (θ t) := by
          have hsub : Finset.Ico t₀ s ⊆ Finset.Ico a s :=
            Finset.Ico_subset_Ico hat₀ (le_refl s)
          calc ρ ≤ dist (θ t₀) (θ s) := le_of_lt hdist₀
            _ ≤ ∑ t ∈ Finset.Ico t₀ s, dist (θ (t + 1)) (θ t) :=
                dist_le_sum_Ico_dist θ (le_of_lt ht₀s)
            _ ≤ ∑ t ∈ Finset.Ico a s, dist (θ (t + 1)) (θ t) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ dist_nonneg
        obtain ⟨k', hpath_right, hcost_right⟩ := ih (b - s) (by omega) s b rfl (le_of_lt hsb)
        refine ⟨k' + 1, ?_, ?_⟩
        · rw [← Finset.sum_Ico_consecutive _ (le_of_lt has_lt) (le_of_lt hsb)]; push_cast; linarith
        · rw [← Finset.sum_Ico_consecutive _ (le_of_lt has_lt) (le_of_lt hsb)]; push_cast; linarith
      · refine ⟨0, ?_, ?_⟩
        · simp only [Nat.cast_zero, zero_mul]
          exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        · simp only [Nat.cast_zero, zero_add, one_mul]
          refine epoch_sum_le_of_consistentUniformlyRhoRobust hrob hcons hu hlt fun t hat htb ↦ ?_
          rcases lt_or_eq_of_le (show t ≤ b - 1 by omega) with htlt | rfl
          · by_contra hgt; push Not at hgt
            exact hsplit ⟨b - 1, by omega, by omega, t, hat, htlt, hgt⟩
          · simp [le_of_lt hρ]

/-- Sharp finite-horizon mistake bound for consistent-parameter uniformly `ρ`-robust control
with a `γ`-competitive consistent model chaser: the cumulative goal cost over `[0, horizon)` is
at most `M * (γ * Metric.diam Kset / ρ + 1)`. -/
theorem thm_ho_consistent_sharp
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ M * (γ * Metric.diam Kset / ρ + 1) := by
  obtain ⟨k, hpath, hcost⟩ :=
    epoch_partition_eager hρ hM hrob hcons hu horizon 0 horizon (Nat.sub_zero _) (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range] at hpath hcost
  have hk : (k : ℝ) ≤ γ * Metric.diam Kset / ρ :=
    (le_div_iff₀ hρ).mpr (le_trans hpath (hcomp horizon))
  calc ∑ t ∈ Finset.range horizon, G t (x t) (u t)
      ≤ ((k : ℝ) + 1) * M := hcost
    _ ≤ (γ * Metric.diam Kset / ρ + 1) * M := by gcongr
    _ = M * (γ * Metric.diam Kset / ρ + 1) := mul_comm _ _

/-- Finite-horizon mistake bound for consistent-parameter uniformly `ρ`-robust control using the
`max 1 M` prefactor. -/
theorem thm_ho_consistent
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) := by
  have hfac : 0 ≤ γ * Metric.diam Kset / ρ + 1 := by
    linarith [div_nonneg (mul_nonneg hγ (Metric.diam_nonneg (s := Kset))) (le_of_lt hρ)]
  exact le_trans (thm_ho_consistent_sharp hρ hM hrob hcons hcomp hu horizon)
    (mul_le_mul_of_nonneg_right (le_max_right 1 M) hfac)

/-- Infinite-horizon nonstrict mistake bound for consistent-parameter uniformly `ρ`-robust control
with a `γ`-competitive consistent model chaser. -/
theorem thm_ho_consistent_tsum
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hG : ∀ t s v, 0 ≤ G t s v)
    (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) :=
  ⟨summable_of_sum_range_le (fun t ↦ hG t (x t) (u t))
     (thm_ho_consistent hρ hγ hM hrob hcons hcomp hu),
   Real.tsum_le_of_sum_range_le (fun t ↦ hG t (x t) (u t))
     (thm_ho_consistent hρ hγ hM hrob hcons hcomp hu)⟩

/-- Infinite-horizon nonstrict mistake bound for consistent-parameter uniformly `ρ`-robust control
with the factor `2 * γ * Metric.diam Kset / ρ + 1`. -/
theorem thm_ho_consistent_two_tsum
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hG : ∀ t s v, 0 ≤ G t s v)
    (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) ≤ max 1 M * (2 * γ * Metric.diam Kset / ρ + 1) := by
  obtain ⟨hsumm, htsum⟩ := thm_ho_consistent_tsum hρ hγ hM hG hrob hcons hcomp hu
  refine ⟨hsumm, le_trans htsum ?_⟩
  have hmax_nn : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left 1 M)
  have hq : 0 ≤ γ * Metric.diam Kset / ρ :=
    div_nonneg (mul_nonneg hγ (Metric.diam_nonneg (s := Kset))) (le_of_lt hρ)
  have hle : γ * Metric.diam Kset / ρ + 1 ≤ 2 * γ * Metric.diam Kset / ρ + 1 := by
    have : 2 * γ * Metric.diam Kset / ρ = 2 * (γ * Metric.diam Kset / ρ) := by ring
    linarith
  exact mul_le_mul_of_nonneg_left hle hmax_nn

/-- Exact strict infinite-horizon mistake bound for consistent-parameter uniformly `ρ`-robust
control with a `γ`-competitive consistent model chaser on a positive-diameter parameter space. -/
theorem thm_ho_consistent_strict_tsum
    (hρ : 0 < ρ) (hγ : 0 < γ) (hdiam : 0 < Metric.diam Kset) (hM : 0 ≤ M)
    (hG : ∀ t s v, 0 ≤ G t s v) (hrob : IsConsistentUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) < max 1 M * (2 * γ * Metric.diam Kset / ρ + 1) := by
  obtain ⟨hsumm, htsum⟩ := thm_ho_consistent_tsum hρ (le_of_lt hγ) hM hG hrob hcons hcomp hu
  exact ⟨hsumm, lt_of_le_of_lt htsum (max_one_mul_lt_two hρ hγ hdiam)⟩

/-- Sharp finite-horizon mistake bound for uniformly `ρ`-robust control with a `γ`-competitive
consistent model chaser: the cumulative goal cost over `[0, horizon)` is at most
`M * (γ * Metric.diam Kset / ρ + 1)`. -/
theorem thm_ho_sharp
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ M * (γ * Metric.diam Kset / ρ + 1) :=
  thm_ho_consistent_sharp hρ hM hrob.toConsistent hcons hcomp hu horizon

/-- Finite-horizon mistake bound using the `max 1 M` prefactor. -/
theorem thm_ho
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) :=
  thm_ho_consistent hρ hγ hM hrob.toConsistent hcons hcomp hu horizon

/-- Infinite-horizon nonstrict mistake bound for uniformly `ρ`-robust control with a
`γ`-competitive consistent model chaser. -/
theorem thm_ho_tsum
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hG : ∀ t s v, 0 ≤ G t s v)
    (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) :=
  thm_ho_consistent_tsum hρ hγ hM hG hrob.toConsistent hcons hcomp hu

/-- Infinite-horizon nonstrict mistake bound with the factor `2 * γ * Metric.diam Kset / ρ + 1`. -/
theorem thm_ho_two_tsum
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hG : ∀ t s v, 0 ≤ G t s v)
    (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) ≤ max 1 M * (2 * γ * Metric.diam Kset / ρ + 1) :=
  thm_ho_consistent_two_tsum hρ hγ hM hG hrob.toConsistent hcons hcomp hu

/-- Exact strict infinite-horizon mistake bound for uniformly `ρ`-robust control with a
`γ`-competitive consistent model chaser on a positive-diameter parameter space. -/
theorem thm_ho_strict_tsum
    (hρ : 0 < ρ) (hγ : 0 < γ) (hdiam : 0 < Metric.diam Kset) (hM : 0 ≤ M)
    (hG : ∀ t s v, 0 ≤ G t s v) (hrob : IsUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (θ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) < max 1 M * (2 * γ * Metric.diam Kset / ρ + 1) :=
  thm_ho_consistent_strict_tsum hρ hγ hdiam hM hG hrob.toConsistent hcons hcomp hu

/-! ### 5. Fixed-Parameter Lazy-Switching Counterpart -/

/-- Lazy-switching active parameter schedule derived from a model-chasing sequence `θ`:
the active estimate starts at `θ 0` and stays constant as long as the new estimate remains within
distance `ρ`, updating to `θ (t + 1)` only when `dist (θ (t + 1)) (lazySwitch θ ρ t) > ρ`. -/
noncomputable def lazySwitch (θ : ℕ → K) (ρ : ℝ) : ℕ → K
  | 0 => θ 0
  | t + 1 =>
    let prev := lazySwitch θ ρ t
    @ite K (dist (θ (t + 1)) prev ≤ ρ) (Classical.propDecidable _) prev (θ (t + 1))

@[simp]
theorem lazySwitch_zero (θ : ℕ → K) (ρ : ℝ) : lazySwitch θ ρ 0 = θ 0 := by rfl

theorem lazySwitch_succ (θ : ℕ → K) (ρ : ℝ) (t : ℕ) :
    lazySwitch θ ρ (t + 1) =
      @ite K (dist (θ (t + 1)) (lazySwitch θ ρ t) ≤ ρ) (Classical.propDecidable _)
        (lazySwitch θ ρ t) (θ (t + 1)) := by rfl

/-- At every time step, the lazy-switching active parameter stays within distance `ρ` of `θ t`. -/
theorem dist_theta_lazySwitch_le (θ : ℕ → K) (hρ : 0 ≤ ρ) (t : ℕ) :
    dist (θ t) (lazySwitch θ ρ t) ≤ ρ := by
  classical
  cases t with
  | zero => simp [hρ]
  | succ t =>
    rw [lazySwitch_succ]
    split_ifs with h
    · exact h
    · simp [hρ]

/-- Single-epoch cost bound for fixed-parameter uniform `ρ`-robustness using an auxiliary
one-step continuation `x'` from `e = b - 1`. -/
private lemma epoch_sum_le_of_fixedParam
    (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    {a b : ℕ} (hab : a < b) {θhat : K} (hdist : dist θhat (θ (b - 1)) ≤ ρ)
    (hu : ∀ t, a ≤ t → t < b → u t = Pi θhat (x t)) :
    ∑ t ∈ Finset.Ico a b, G t (x t) (u t) ≤ M := by
  set e := b - 1
  obtain ⟨hθe, f, w, hfw, hdyn⟩ := hcons e
  let x' : ℕ → S := fun t ↦ if t ≤ e then x t else f (x e) (u e) + w e
  have hx'_eq : ∀ i < b - a, x' (a + i) = x (a + i) := fun i hi ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim
  have hsum : ∑ i ∈ Finset.range (b - a), G (a + i) (x' (a + i)) (u (a + i)) ≤ M := by
    refine hrob (θ e) hθe f w hfw θhat hdist a (b - a) x' u
      (fun i hi ↦ by rw [hx'_eq i hi, hu (a + i) (Nat.le_add_right a i) (by omega)])
      (fun i hi ↦ ?_)
    rw [hx'_eq i hi]
    dsimp only [x']
    split_ifs with h
    · exact hdyn (a + i) (by omega)
    · have heq : a + i = e := by omega
      rw [heq]
  rw [Finset.sum_Ico_eq_sum_range]
  have hcongr :
      ∑ i ∈ Finset.range (b - a), G (a + i) (x (a + i)) (u (a + i)) =
        ∑ i ∈ Finset.range (b - a), G (a + i) (x' (a + i)) (u (a + i)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hx'_eq i (Finset.mem_range.mp hi)]
  exact hcongr ▸ hsum

/-- On any interval `[a, c)` where `θ` stays within distance `ρ` of `θ a` and `lazySwitch θ ρ a =
θ a`, the lazy schedule remains constantly equal to `θ a`. -/
private lemma lazySwitch_eq_const_on (θ : ℕ → K) {a c : ℕ}
    (hstart : lazySwitch θ ρ a = θ a) (hstay : ∀ t, a ≤ t → t < c → dist (θ t) (θ a) ≤ ρ) :
    ∀ t, a ≤ t → t < c → lazySwitch θ ρ t = θ a := by
  classical
  intro t hat htc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hat
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
    have hprev : lazySwitch θ ρ (a + k) = θ a := ih (by omega) (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega, lazySwitch_succ, hprev]
    have hle : dist (θ (a + k + 1)) (θ a) ≤ ρ := hstay (a + k + 1) (by omega) (by omega)
    exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ (hnot hle).elim

/-- Epoch partition for the lazy-switching schedule under fixed-parameter uniform
`ρ`-robustness: every epoch uses a single fixed parameter estimate `θ a` and every switch costs
more than `ρ` in cumulative path length. -/
private lemma epoch_partition_lazy
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hu : ∀ t, u t = Pi (lazySwitch θ ρ t) (x t)) :
    ∀ n a b : ℕ, b - a = n → a ≤ b → lazySwitch θ ρ a = θ a →
      ∃ k : ℕ, (k : ℝ) * ρ ≤ ∑ t ∈ Finset.Ico a b, dist (θ (t + 1)) (θ t) ∧
        ∑ t ∈ Finset.Ico a b, G t (x t) (u t) ≤ ((k : ℝ) + 1) * M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hlen hab hstart
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨0, by simp, by simpa using hM⟩
    · by_cases hsplit : ∃ s, a < s ∧ s < b ∧ ρ < dist (θ s) (θ a)
      · let s := Nat.find hsplit
        obtain ⟨has, hsb, hdist_s⟩ := Nat.find_spec hsplit
        have hstay : ∀ t, a ≤ t → t < s → dist (θ t) (θ a) ≤ ρ := by
          intro t hat hts
          rcases eq_or_lt_of_le hat with rfl | hat_lt
          · simp [le_of_lt hρ]
          · by_contra hgt; push Not at hgt
            exact Nat.find_min hsplit hts ⟨hat_lt, lt_trans hts hsb, hgt⟩
        have hconst : ∀ t, a ≤ t → t < s → lazySwitch θ ρ t = θ a :=
          lazySwitch_eq_const_on θ hstart hstay
        have hstart_s : lazySwitch θ ρ s = θ s := by
          have hs_eq : s = (s - 1) + 1 := by omega
          have hprev : lazySwitch θ ρ (s - 1) = θ a := hconst (s - 1) (by omega) (by omega)
          conv_lhs => rw [hs_eq]
          rw [lazySwitch_succ, hprev, ← hs_eq]
          exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
            fun hle ↦ (not_le_of_gt hdist_s hle).elim
        have hcost_left : ∑ t ∈ Finset.Ico a s, G t (x t) (u t) ≤ M := by
          refine epoch_sum_le_of_fixedParam hrob hcons has ?_
            (fun t hat hts ↦ by rw [hu t, hconst t hat hts])
          rw [dist_comm]; exact hstay (s - 1) (by omega) (by omega)
        have hpath_left : ρ ≤ ∑ t ∈ Finset.Ico a s, dist (θ (t + 1)) (θ t) := by
          calc ρ ≤ dist (θ s) (θ a) := le_of_lt hdist_s
            _ = dist (θ a) (θ s) := dist_comm _ _
            _ ≤ ∑ t ∈ Finset.Ico a s, dist (θ (t + 1)) (θ t) :=
                dist_le_sum_Ico_dist θ (le_of_lt has)
        obtain ⟨k', hpath_right, hcost_right⟩ :=
          ih (b - s) (by omega) s b rfl (le_of_lt hsb) hstart_s
        refine ⟨k' + 1, ?_, ?_⟩
        · rw [← Finset.sum_Ico_consecutive _ (le_of_lt has) (le_of_lt hsb)]; push_cast; linarith
        · rw [← Finset.sum_Ico_consecutive _ (le_of_lt has) (le_of_lt hsb)]; push_cast; linarith
      · have hstay : ∀ t, a ≤ t → t < b → dist (θ t) (θ a) ≤ ρ := by
          intro t hat htb
          rcases eq_or_lt_of_le hat with rfl | hat_lt
          · simp [le_of_lt hρ]
          · by_contra hgt; push Not at hgt
            exact hsplit ⟨t, hat_lt, htb, hgt⟩
        have hconst : ∀ t, a ≤ t → t < b → lazySwitch θ ρ t = θ a :=
          lazySwitch_eq_const_on θ hstart hstay
        refine ⟨0, ?_, ?_⟩
        · simp only [Nat.cast_zero, zero_mul]
          exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        · simp only [Nat.cast_zero, zero_add, one_mul]
          refine epoch_sum_le_of_fixedParam hrob hcons hlt ?_
            (fun t hat htb ↦ by rw [hu t, hconst t hat htb])
          rw [dist_comm]; exact hstay (b - 1) (by omega) (by omega)

/-- Sharp finite-horizon mistake bound for lazy-switching control under fixed-parameter uniform
`ρ`-robustness. -/
theorem thm_ho_fixed_sharp
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ)
    (hu : ∀ t, u t = Pi (lazySwitch θ ρ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ M * (γ * Metric.diam Kset / ρ + 1) := by
  obtain ⟨k, hpath, hcost⟩ := epoch_partition_lazy hρ hM hrob hcons hu horizon 0 horizon
    (Nat.sub_zero _) (Nat.zero_le _) (lazySwitch_zero θ ρ)
  rw [Nat.Ico_zero_eq_range] at hpath hcost
  have hk : (k : ℝ) ≤ γ * Metric.diam Kset / ρ :=
    (le_div_iff₀ hρ).mpr (le_trans hpath (hcomp horizon))
  calc ∑ t ∈ Finset.range horizon, G t (x t) (u t)
      ≤ ((k : ℝ) + 1) * M := hcost
    _ ≤ (γ * Metric.diam Kset / ρ + 1) * M := by gcongr
    _ = M * (γ * Metric.diam Kset / ρ + 1) := mul_comm _ _

/-- Finite-horizon mistake bound for lazy-switching control under fixed-parameter uniform
`ρ`-robustness using the `max 1 M` prefactor. -/
theorem thm_ho_fixed
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ)
    (hu : ∀ t, u t = Pi (lazySwitch θ ρ t) (x t)) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) := by
  have hfac : 0 ≤ γ * Metric.diam Kset / ρ + 1 := by
    linarith [div_nonneg (mul_nonneg hγ (Metric.diam_nonneg (s := Kset))) (le_of_lt hρ)]
  exact le_trans (thm_ho_fixed_sharp hρ hM hrob hcons hcomp hu horizon)
    (mul_le_mul_of_nonneg_right (le_max_right 1 M) hfac)

/-- Infinite-horizon nonstrict mistake bound for lazy-switching control under fixed-parameter
uniform `ρ`-robustness. -/
theorem thm_ho_fixed_tsum
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hG : ∀ t s v, 0 ≤ G t s v)
    (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (lazySwitch θ ρ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) ≤ max 1 M * (γ * Metric.diam Kset / ρ + 1) :=
  ⟨summable_of_sum_range_le (fun t ↦ hG t (x t) (u t))
     (thm_ho_fixed hρ hγ hM hrob hcons hcomp hu),
   Real.tsum_le_of_sum_range_le (fun t ↦ hG t (x t) (u t))
     (thm_ho_fixed hρ hγ hM hrob hcons hcomp hu)⟩

/-- Exact strict infinite-horizon mistake bound for lazy-switching control under fixed-parameter
uniform `ρ`-robustness on a positive-diameter parameter space. -/
theorem thm_ho_fixed_strict_tsum
    (hρ : 0 < ρ) (hγ : 0 < γ) (hdiam : 0 < Metric.diam Kset) (hM : 0 ≤ M)
    (hG : ∀ t s v, 0 ≤ G t s v) (hrob : IsFixedParamUniformlyRhoRobust T Kset Pi G ρ M)
    (hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t)
    (hcomp : IsGammaCompetitive Kset θ γ) (hu : ∀ t, u t = Pi (lazySwitch θ ρ t) (x t)) :
    Summable (fun t ↦ G t (x t) (u t)) ∧
      ∑' t, G t (x t) (u t) < max 1 M * (2 * γ * Metric.diam Kset / ρ + 1) := by
  obtain ⟨hsumm, htsum⟩ := thm_ho_fixed_tsum hρ (le_of_lt hγ) hM hG hrob hcons hcomp hu
  exact ⟨hsumm, lt_of_le_of_lt htsum (max_one_mul_lt_two hρ hγ hdiam)⟩

end FiniteMistakeGuarantees

/-! ### 6. Intended-Domain Joint Witness and $\mathrm{diam}(\mathsf{K}) = 0$ Counterexample -/

section FrameworkWitnessAndCounterexample

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2**:
on `S = U = K = Fin 2 → ℝ` with compact box `Kset = [-1, 1]^2` (`Metric.diam Kset = 2 > 0`),
`ρ = 1 / 2`, `M = 1`, `γ = 1`, linear shift dynamics `T θ = {(fun _ u ↦ θ + u, fun _ ↦ 0)}`,
negating policy `Pi θhat _ = -θhat`, and goal `G _ s _ = if ‖s‖ ≤ 1 then 0 else 1`, the
trajectory starting at `x 0 = (2, 2)` and switching from `θ 0 = (1, 1)` to `θ (t + 1) = (0, 0)`
satisfies every hypothesis of `thm_ho_*`, incurs a genuine initial violation `G 0 (x 0) (u 0) = 1`,
and obeys all finite- and infinite-horizon mistake guarantees. -/
theorem thm_ho_intended_witness :
    let Kset : Set (Fin 2 → ℝ) := Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)
    let T : (Fin 2 → ℝ) → Set (((Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) × (ℕ → Fin 2 → ℝ)) :=
      fun θ ↦ {(fun _ u ↦ θ + u, fun _ ↦ 0)}
    let Pi : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θhat _ ↦ -θhat
    let G : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ s _ ↦ if ‖s‖ ≤ 1 then (0 : ℝ) else 1
    let x : ℕ → Fin 2 → ℝ :=
      fun t ↦ if t = 0 then (fun _ ↦ (2 : ℝ)) else if t = 1 then (fun _ ↦ (-1 : ℝ)) else 0
    let θ : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then (fun _ ↦ (1 : ℝ)) else 0
    let u : ℕ → Fin 2 → ℝ := fun t ↦ Pi (θ t) (x t)
    IsCompact Kset ∧
      0 < Metric.diam Kset ∧
      (∀ t s v, 0 ≤ G t s v) ∧
      (∀ t, θ t ∈ Kset) ∧
      (∀ t, θ t ∈ generalConsistentSet T Kset x u t) ∧
      (∀ θ_inf, Tendsto θ atTop (𝓝 θ_inf) → θ_inf ∈ infiniteConsistentSet T Kset x u) ∧
      IsUniformlyRhoRobust T Kset Pi G (1 / 2) 1 ∧
      IsConsistentUniformlyRhoRobust T Kset Pi G (1 / 2) 1 ∧
      IsFixedParamUniformlyRhoRobust T Kset Pi G (1 / 2) 1 ∧
      IsPointwiseRobust T Kset Pi G ∧
      IsGammaCompetitive Kset θ 1 ∧
      (∀ t, u t = Pi (θ t) (x t)) ∧
      G 0 (x 0) (u 0) = 1 := by
  intro Kset T Pi G x θ u
  have hK_eq : Kset = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 := by
    ext p
    simp [Kset, Set.mem_Icc]
  have hK_compact : IsCompact Kset := by
    rw [hK_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdiam_le : Metric.diam Kset ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun p hp q hq ↦ ?_
    rw [dist_pi_le_iff (by norm_num)]
    intro i
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hp.1 i, hq.2 i], by linarith [hp.2 i, hq.1 i]⟩
  have ha_mem : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈ Kset :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
  have hb_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Kset :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩
  have hdist_ab : dist (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
    rw [dist_eq_norm]
    have hsub : (fun _ : Fin 2 ↦ (-1 : ℝ)) - (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ (-2 : ℝ) := by
      ext i; simp; norm_num
    rw [hsub, pi_norm_const]
    norm_num
  have hdiam : Metric.diam Kset = 2 := by
    refine le_antisymm hdiam_le ?_
    calc (2 : ℝ) = dist (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := hdist_ab.symm
      _ ≤ Metric.diam Kset := Metric.dist_le_diam_of_mem hK_compact.isBounded ha_mem hb_mem
  have hdiam_pos : 0 < Metric.diam Kset := by linarith
  have hG_nonneg : ∀ t s v, 0 ≤ G t s v := fun _ s _ ↦ by
    dsimp only [G]
    split_ifs <;> norm_num
  have hθK : ∀ t, θ t ∈ Kset := by
    intro t
    cases t with
    | zero => exact ⟨fun _ ↦ by simp [θ], fun _ ↦ by simp [θ]⟩
    | succ _ => exact ⟨fun _ ↦ by simp [θ], fun _ ↦ by simp [θ]⟩
  have hdyn0 : ∀ τ : ℕ, x (τ + 1) = (fun _ v ↦ (0 : Fin 2 → ℝ) + v) (x τ) (u τ) + 0 := by
    intro τ
    cases τ with
    | zero =>
      ext i
      simp [x, u, Pi, θ]
    | succ m =>
      ext i
      simp [x, u, Pi, θ]
  have hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t := by
    intro t
    cases t with
    | zero =>
      refine ⟨hθK 0, fun _ v ↦ θ 0 + v, fun _ ↦ 0, Set.mem_singleton _, fun τ hτ ↦ ?_⟩
      exact absurd hτ (Nat.not_lt_zero τ)
    | succ k =>
      refine ⟨hθK (k + 1), fun _ v ↦ (0 : Fin 2 → ℝ) + v, fun _ ↦ 0, ?_, fun τ _ ↦ hdyn0 τ⟩
      simp [T, θ]
  have hinf : ∀ θ_inf, Tendsto θ atTop (𝓝 θ_inf) → θ_inf ∈ infiniteConsistentSet T Kset x u := by
    intro θ_inf htend
    have hev : ∀ᶠ t in atTop, θ t = 0 :=
      eventually_atTop.mpr ⟨1, fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)⟩
    have hθ_tend : Tendsto θ atTop (𝓝 (0 : Fin 2 → ℝ)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    obtain rfl : θ_inf = 0 := tendsto_nhds_unique htend hθ_tend
    exact ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ v ↦ (0 : Fin 2 → ℝ) + v, fun _ ↦ 0, Set.mem_singleton _, hdyn0⟩
  have hrob : IsUniformlyRhoRobust T Kset Pi G (1 / 2) 1 := by
    intro θ' _ f w hfw θhat a H hdist x' u' hu' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hfw)
    cases H with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      have h0 : G (a + 0) (x' (a + 0)) (u' (a + 0)) ≤ 1 := by
        dsimp only [G]
        split_ifs <;> norm_num
      have hrest :
          ∑ i ∈ Finset.range k, G (a + (i + 1)) (x' (a + (i + 1))) (u' (a + (i + 1))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hstep := hx' i (Nat.lt_succ_of_lt hi_lt)
        have hctrl := hu' i (Nat.lt_succ_of_lt hi_lt)
        have hx_eq : x' (a + (i + 1)) = θ' - θhat (a + i) := by
          rw [show a + (i + 1) = a + i + 1 by omega, hstep, hctrl]
          ext j
          simp [Pi]
          ring
        have hnorm : ‖x' (a + (i + 1))‖ ≤ 1 := by
          rw [hx_eq, ← dist_eq_norm, dist_comm]
          exact le_trans (hdist i (Nat.lt_succ_of_lt hi_lt)) (by norm_num)
        simp [G, hnorm]
      linarith
  have hcomp : IsGammaCompetitive Kset θ 1 := by
    intro horizon
    rw [isGammaCompetitiveOn_iff, hdiam, one_mul]
    cases horizon with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      have h0 : dist (θ (0 + 1)) (θ 0) = 1 := by
        rw [dist_eq_norm]
        have hsub : θ 1 - θ 0 = fun _ ↦ (-1 : ℝ) := by
          ext i; simp [θ]
        rw [zero_add, hsub, pi_norm_const]
        norm_num
      have hrest : ∑ t ∈ Finset.range k, dist (θ (t + 1 + 1)) (θ (t + 1)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [θ]
      linarith
  have hG0 : G 0 (x 0) (u 0) = 1 := by
    have hx0 : ‖x 0‖ = 2 := by
      have h0 : x 0 = fun _ : Fin 2 ↦ (2 : ℝ) := by ext i; simp [x]
      rw [h0, pi_norm_const]
      norm_num
    dsimp only [G]
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
  exact ⟨hK_compact, hdiam_pos, hG_nonneg, hθK, hcons, hinf, hrob, hrob.toConsistent,
    hrob.toFixedParam, hrob.toPointwiseRobust (by norm_num) hG_nonneg, hcomp, fun _ ↦ rfl, hG0⟩

/-- **Case-1 boundary counterexample for Theorem 2**:
on `04_proofs_unknowneta.tex:46--53`, when the compact parameter space is a singleton
`Kset = {(0 : Fin 2 → ℝ)}` (`Metric.diam Kset = 0`), all hypotheses of Theorem 2 hold with
`ρ = 1`, `γ = 1`, `M = 1`, yet an initial violation `G 0 (x 0) (u 0) = 1` gives
`∑' t, G t (x t) (u t) = 1 = max 1 1 * (2 * 1 * 0 / 1 + 1)`, refuting the unguarded strict
inequality `<` when `Metric.diam Kset = 0`. -/
theorem not_thm_ho_strict_of_diam_zero_counterexample :
    let Kset : Set (Fin 2 → ℝ) := {(0 : Fin 2 → ℝ)}
    let T : (Fin 2 → ℝ) → Set (((Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) × (ℕ → Fin 2 → ℝ)) :=
      fun _ ↦ {(fun _ _ ↦ 0, fun _ ↦ 0)}
    let Pi : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 0
    let G : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ s _ ↦ if ‖s‖ ≤ 1 then (0 : ℝ) else 1
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then (fun _ ↦ (2 : ℝ)) else 0
    let u : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let θ : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    IsCompact Kset ∧
      Metric.diam Kset = 0 ∧
      (∀ t s v, 0 ≤ G t s v) ∧
      IsUniformlyRhoRobust T Kset Pi G 1 1 ∧
      IsFixedParamUniformlyRhoRobust T Kset Pi G 1 1 ∧
      (∀ t, θ t ∈ generalConsistentSet T Kset x u t) ∧
      IsGammaCompetitive Kset θ 1 ∧
      (∀ t, u t = Pi (θ t) (x t)) ∧
      Summable (fun t ↦ G t (x t) (u t)) ∧
      ¬ ((∑' t, G t (x t) (u t)) < max 1 1 * (2 * 1 * Metric.diam Kset / 1 + 1)) := by
  intro Kset T Pi G x u θ
  have hK_compact : IsCompact Kset := isCompact_singleton
  have hdiam : Metric.diam Kset = 0 := Metric.diam_singleton
  have hG_nonneg : ∀ t s v, 0 ≤ G t s v := fun _ s _ ↦ by
    dsimp only [G]
    split_ifs <;> norm_num
  have hrob : IsUniformlyRhoRobust T Kset Pi G 1 1 := by
    intro θ' _ f w hfw θhat a H _ x' u' _ hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hfw)
    cases H with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      have h0 : G (a + 0) (x' (a + 0)) (u' (a + 0)) ≤ 1 := by
        dsimp only [G]
        split_ifs <;> norm_num
      have hrest :
          ∑ i ∈ Finset.range k, G (a + (i + 1)) (x' (a + (i + 1))) (u' (a + (i + 1))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hstep := hx' i (Nat.lt_succ_of_lt hi_lt)
        have hx_eq : x' (a + (i + 1)) = 0 := by
          rw [show a + (i + 1) = a + i + 1 by omega, hstep, add_zero]
        simp [G, hx_eq]
      linarith
  have hcons : ∀ t, θ t ∈ generalConsistentSet T Kset x u t := by
    intro t
    refine ⟨Set.mem_singleton _, fun _ _ ↦ 0, fun _ ↦ 0, Set.mem_singleton _, fun τ _ ↦ ?_⟩
    simp [x]
  have hcomp : IsGammaCompetitive Kset θ 1 := by
    intro horizon
    rw [isGammaCompetitiveOn_iff, hdiam, mul_zero]
    simp [θ]
  have hG_eq : (fun t ↦ G t (x t) (u t)) = fun t ↦ if t = 0 then (1 : ℝ) else 0 := by
    ext t
    cases t with
    | zero =>
      have hx0 : ‖x 0‖ = 2 := by
        have h0 : x 0 = fun _ : Fin 2 ↦ (2 : ℝ) := by ext i; simp [x]
        rw [h0, pi_norm_const]
        norm_num
      dsimp only [G]
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
      simp
    | succ k =>
      simp [G, x]
  have hsum : HasSum (fun t ↦ G t (x t) (u t)) 1 := by
    rw [hG_eq]
    simpa only [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have hnot : ¬ ((∑' t, G t (x t) (u t)) < max 1 1 * (2 * 1 * Metric.diam Kset / 1 + 1)) := by
    rw [hsum.tsum_eq, hdiam]
    norm_num
  exact ⟨hK_compact, hdiam, hG_nonneg, hrob, hrob.toFixedParam, hcons, hcomp, fun _ ↦ rfl,
    hsum.summable, hnot⟩

end FrameworkWitnessAndCounterexample

end Papers.arxiv_2306_16674
