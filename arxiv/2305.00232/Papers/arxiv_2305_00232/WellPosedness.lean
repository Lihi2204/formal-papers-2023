module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Scale
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Well-Posedness, Stability, and Monotonicity of Oversmoothing Variational Regularization

This file formalizes the weak and weak\* convergence infrastructure, the oversmoothing Tikhonov
functional, existence and stability of regularized solutions, and monotonicity and large-parameter
asymptotics of regularized solutions in Banach spaces with a separable predual.

## Main declarations

- **Weak\* and weak sequential convergence**:
  - `Papers.arxiv_2305_00232.WeakStarTendsto`,
    `Papers.arxiv_2305_00232.weakStarTendsto_def`,
    `Papers.arxiv_2305_00232.weakStarTendsto_iff`,
    `Papers.arxiv_2305_00232.weakStarTendsto_of_tendsto`,
    `Papers.arxiv_2305_00232.weakStarTendsto_sub`,
    `Papers.arxiv_2305_00232.weakStarTendsto_add`,
    `Papers.arxiv_2305_00232.weakStarTendsto_const`.
  - `Papers.arxiv_2305_00232.WeakTendsto`,
    `Papers.arxiv_2305_00232.weakTendsto_def`,
    `Papers.arxiv_2305_00232.weakTendsto_iff`,
    `Papers.arxiv_2305_00232.weakTendsto_of_tendsto`,
    `Papers.arxiv_2305_00232.weakTendsto_sub`.
  - `Papers.arxiv_2305_00232.IsSeqWeakStarClosed`,
    `Papers.arxiv_2305_00232.isSeqWeakStarClosed_iff`,
    `Papers.arxiv_2305_00232.IsWeakStarToWeakSeqContOn`,
    `Papers.arxiv_2305_00232.isWeakStarToWeakSeqContOn_iff`,
    `Papers.arxiv_2305_00232.HasPreadjoint`,
    `Papers.arxiv_2305_00232.hasPreadjoint_iff`,
    `Papers.arxiv_2305_00232.weakStarTendsto_map_of_hasPreadjoint`.
  - `Papers.arxiv_2305_00232.norm_le_of_weakStarTendsto`,
    `Papers.arxiv_2305_00232.norm_le_of_weakTendsto`,
    `Papers.arxiv_2305_00232.norm_bdd_of_weakStarTendsto`,
    `Papers.arxiv_2305_00232.exists_subseq_weakStarTendsto_of_bdd`,
    `Papers.arxiv_2305_00232.tendsto_of_isCompactOperator_of_weakStarTendsto`.
- **Oversmoothing penalty and Tikhonov functional** (using
  `ContinuousLinearMap.posTypeScaleNorm G 1` from
  `PaperLib.Analysis.PositiveTypeOperator.Scale`):
  - `Papers.arxiv_2305_00232.oversmoothingPenalty`,
    `Papers.arxiv_2305_00232.oversmoothingPenalty_def`,
    `Papers.arxiv_2305_00232.tikhonovFunctional`,
    `Papers.arxiv_2305_00232.tikhonovFunctional_def`,
    `Papers.arxiv_2305_00232.IsTikhonovMinimizer`,
    `Papers.arxiv_2305_00232.isTikhonovMinimizer_iff`.
- **Well-posedness, stability, monotonicity, and large-parameter limits**:
  - `Papers.arxiv_2305_00232.sublevel_seqCompact_and_lsc`,
    `Papers.arxiv_2305_00232.exists_tikhonovMinimizer`,
    `Papers.arxiv_2305_00232.stability_tikhonovMinimizer`.
  - `Papers.arxiv_2305_00232.tikhonovMinimizer_penalty_antitone`,
    `Papers.arxiv_2305_00232.tikhonovMinimizer_misfit_monotone`,
    `Papers.arxiv_2305_00232.tendsto_tikhonovMinimizer_ubar_atTop`,
    `Papers.arxiv_2305_00232.tendsto_tikhonovMinimizer_misfit_atTop`.
  - `Papers.arxiv_2305_00232.eq_of_lower_bound_of_mem_range`,
    `Papers.arxiv_2305_00232.not_exists_sol_of_lower_bound_of_not_mem_range`.

## Source correspondence

Formalizes material from `arXiv:2305.00232v1`:
- Section 2.3, Assumption 1 (`HKP_arxiv.tex:254-306`) and Remark 2 (`HKP_arxiv.tex:316-321`).
- Section 2.4, Propositions 3 and 4 on existence (well-posedness) and stability of regularized
  solutions (`HKP_arxiv.tex:327-336`).
- Section 4, Proposition 7 (`HKP_arxiv.tex:465-477`, monotonicity and $\alpha \to \infty$ limits).
- Section 5 (`HKP_arxiv.tex:572-732`, citing `[Gatica18, Lemma 2.5]`): norm convergence of compact
  operators with pre-adjoints on weak\*-convergent sequences.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2305_00232

section WeakStarAndWeak

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Sequential weak\* convergence in `X` induced by a linear isometric identification
`eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z` with the strong dual of a normed space `Z`. -/
def WeakStarTendsto (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (u : ℕ → X) (u₀ : X) : Prop :=
  Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (eZ (u n))) Filter.atTop
    (𝓝 (StrongDual.toWeakDual (eZ u₀)))

/-- Definitional unfolding of `WeakStarTendsto`. -/
theorem weakStarTendsto_def {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X} :
    WeakStarTendsto eZ u u₀ ↔
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (eZ (u n))) Filter.atTop
        (𝓝 (StrongDual.toWeakDual (eZ u₀))) :=
  Iff.rfl

/-- Sequential weak\* convergence is equivalent to pointwise convergence against every `z : Z`. -/
theorem weakStarTendsto_iff {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X} :
    WeakStarTendsto eZ u u₀ ↔
      ∀ z : Z, Filter.Tendsto (fun n ↦ eZ (u n) z) Filter.atTop (𝓝 (eZ u₀ z)) := by
  rw [weakStarTendsto_def, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

/-- Norm convergence in `X` implies sequential weak\* convergence. -/
theorem weakStarTendsto_of_tendsto {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 u₀)) : WeakStarTendsto eZ u u₀ := by
  have h1 : Filter.Tendsto (fun n ↦ eZ (u n)) Filter.atTop (𝓝 (eZ u₀)) :=
    eZ.continuous.continuousAt.tendsto.comp hu
  exact NormedSpace.Dual.toWeakDual_continuous.continuousAt.tendsto.comp h1

/-- Constant sequences converge weakly\* to their constant value. -/
theorem weakStarTendsto_const (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (u₀ : X) :
    WeakStarTendsto eZ (fun _ ↦ u₀) u₀ :=
  weakStarTendsto_of_tendsto tendsto_const_nhds

/-- Sequential weak\* convergence is preserved by addition. -/
theorem weakStarTendsto_add {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u v : ℕ → X} {u₀ v₀ : X}
    (hu : WeakStarTendsto eZ u u₀) (hv : WeakStarTendsto eZ v v₀) :
    WeakStarTendsto eZ (fun n ↦ u n + v n) (u₀ + v₀) := by
  rw [weakStarTendsto_iff] at hu hv ⊢
  intro z
  simpa only [map_add, add_apply] using (hu z).add (hv z)

/-- Sequential weak\* convergence is preserved by subtraction. -/
theorem weakStarTendsto_sub {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u v : ℕ → X} {u₀ v₀ : X}
    (hu : WeakStarTendsto eZ u u₀) (hv : WeakStarTendsto eZ v v₀) :
    WeakStarTendsto eZ (fun n ↦ u n - v n) (u₀ - v₀) := by
  rw [weakStarTendsto_iff] at hu hv ⊢
  intro z
  simpa only [map_sub, sub_apply] using (hu z).sub (hv z)

/-- Sequential weak\* limits are unique. -/
theorem WeakStarTendsto.unique {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₁ u₂ : X}
    (h1 : WeakStarTendsto eZ u u₁) (h2 : WeakStarTendsto eZ u u₂) : u₁ = u₂ := by
  have h := tendsto_nhds_unique h1 h2
  exact eZ.injective (StrongDual.toWeakDual.injective h)

/-- Sequential weak\* convergence passes to subsequences. -/
theorem WeakStarTendsto.comp {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X}
    (hu : WeakStarTendsto eZ u u₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakStarTendsto eZ (u ∘ φ) u₀ := by
  rw [weakStarTendsto_iff] at hu ⊢
  exact fun z ↦ (hu z).comp hφ.tendsto_atTop

/-- Sequential weak convergence in a real normed space `Y`. -/
def WeakTendsto (y : ℕ → Y) (y₀ : Y) : Prop :=
  Filter.Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) Filter.atTop (𝓝 (toWeakSpace ℝ Y y₀))

/-- Definitional unfolding of `WeakTendsto`. -/
theorem weakTendsto_def {y : ℕ → Y} {y₀ : Y} :
    WeakTendsto y y₀ ↔
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) Filter.atTop (𝓝 (toWeakSpace ℝ Y y₀)) :=
  Iff.rfl

/-- Sequential weak convergence is equivalent to convergence under every bounded linear
functional in `StrongDual ℝ Y`. -/
theorem weakTendsto_iff {y : ℕ → Y} {y₀ : Y} :
    WeakTendsto y y₀ ↔
      ∀ φ : StrongDual ℝ Y, Filter.Tendsto (fun n ↦ φ (y n)) Filter.atTop (𝓝 (φ y₀)) := by
  have hinj : Function.Injective ((topDualPairing ℝ Y).flip) := by
    intro a b hab
    by_contra hne
    obtain ⟨g, -, hga⟩ := exists_dual_vector ℝ (a - b) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : g (a - b) = 0 := by
      have hgab : ((topDualPairing ℝ Y).flip a) g = ((topDualPairing ℝ Y).flip b) g :=
        congrArg (fun f ↦ f g) hab
      simpa [map_sub, sub_eq_zero] using hgab
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    change g (a - b) = ‖a - b‖ at hga
    linarith
  exact WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ Y).flip) hinj

/-- Norm convergence in `Y` implies sequential weak convergence. -/
theorem weakTendsto_of_tendsto {y : ℕ → Y} {y₀ : Y}
    (hy : Filter.Tendsto y Filter.atTop (𝓝 y₀)) : WeakTendsto y y₀ :=
  (toWeakSpaceCLM ℝ Y).continuous.continuousAt.tendsto.comp hy

/-- Sequential weak convergence is preserved by subtraction. -/
theorem weakTendsto_sub {y z : ℕ → Y} {y₀ z₀ : Y}
    (hy : WeakTendsto y y₀) (hz : WeakTendsto z z₀) :
    WeakTendsto (fun n ↦ y n - z n) (y₀ - z₀) := by
  rw [weakTendsto_iff] at hy hz ⊢
  intro φ
  simpa only [map_sub] using (hy φ).sub (hz φ)

/-- A subset `s ⊆ X` is sequentially weak\* closed with respect to `eZ`. -/
def IsSeqWeakStarClosed (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (s : Set X) : Prop :=
  ∀ (u : ℕ → X) (u₀ : X), (∀ n, u n ∈ s) → WeakStarTendsto eZ u u₀ → u₀ ∈ s

/-- Definitional characterization of `IsSeqWeakStarClosed`. -/
@[simp, grind =]
theorem isSeqWeakStarClosed_iff {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {s : Set X} :
    IsSeqWeakStarClosed eZ s ↔
      ∀ (u : ℕ → X) (u₀ : X), (∀ n, u n ∈ s) → WeakStarTendsto eZ u u₀ → u₀ ∈ s :=
  Iff.rfl

/-- A map `F : X → Y` is weak\*-to-weak sequentially continuous on `s ⊆ X`. -/
def IsWeakStarToWeakSeqContOn (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (F : X → Y) (s : Set X) : Prop :=
  ∀ (u : ℕ → X) (u₀ : X), (∀ n, u n ∈ s) → u₀ ∈ s → WeakStarTendsto eZ u u₀ →
    WeakTendsto (fun n ↦ F (u n)) (F u₀)

/-- Definitional characterization of `IsWeakStarToWeakSeqContOn`. -/
@[simp, grind =]
theorem isWeakStarToWeakSeqContOn_iff {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {F : X → Y} {s : Set X} :
    IsWeakStarToWeakSeqContOn eZ F s ↔
      ∀ (u : ℕ → X) (u₀ : X), (∀ n, u n ∈ s) → u₀ ∈ s → WeakStarTendsto eZ u u₀ →
        WeakTendsto (fun n ↦ F (u n)) (F u₀) :=
  Iff.rfl

/-- A bounded linear operator `G : X →L[ℝ] X` possesses a pre-adjoint `Gtilde : Z →L[ℝ] Z`
with respect to the predual identification `eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z`. -/
def HasPreadjoint (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) (G : X →L[ℝ] X) : Prop :=
  ∃ Gtilde : Z →L[ℝ] Z, ∀ (u : X) (z : Z), eZ (G u) z = eZ u (Gtilde z)

/-- Definitional characterization of `HasPreadjoint`. -/
@[simp, grind =]
theorem hasPreadjoint_iff {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {G : X →L[ℝ] X} :
    HasPreadjoint eZ G ↔
      ∃ Gtilde : Z →L[ℝ] Z, ∀ (u : X) (z : Z), eZ (G u) z = eZ u (Gtilde z) :=
  Iff.rfl

/-- A bounded linear operator admitting a pre-adjoint is weak\*-to-weak\* sequentially
continuous. -/
theorem weakStarTendsto_map_of_hasPreadjoint {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {G : X →L[ℝ] X}
    (hG : HasPreadjoint eZ G) {u : ℕ → X} {u₀ : X} (hu : WeakStarTendsto eZ u u₀) :
    WeakStarTendsto eZ (fun n ↦ G (u n)) (G u₀) := by
  obtain ⟨Gtilde, hGt⟩ := hG
  rw [weakStarTendsto_iff] at hu ⊢
  intro z
  simpa only [hGt] using hu (Gtilde z)

/-- Weak\* sequential lower semicontinuity of the norm on `X`: if `u n ⇀* u₀` and `‖u n‖ ≤ M`
eventually, then `‖u₀‖ ≤ M`. -/
theorem norm_le_of_weakStarTendsto {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X}
    {M : ℝ} (hM : 0 ≤ M) (hu : WeakStarTendsto eZ u u₀)
    (hbdd : ∀ᶠ n in Filter.atTop, ‖u n‖ ≤ M) : ‖u₀‖ ≤ M := by
  rw [← eZ.norm_map u₀]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z ↦ ?_
  have hlim : Filter.Tendsto (fun n ↦ ‖eZ (u n) z‖) Filter.atTop (𝓝 ‖eZ u₀ z‖) :=
    ((weakStarTendsto_iff.mp hu) z).norm
  have hle : ∀ᶠ n in Filter.atTop, ‖eZ (u n) z‖ ≤ M * ‖z‖ := by
    filter_upwards [hbdd] with n hn
    calc ‖eZ (u n) z‖ ≤ ‖eZ (u n)‖ * ‖z‖ := (eZ (u n)).le_opNorm z
      _ = ‖u n‖ * ‖z‖ := by rw [eZ.norm_map]
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg z)
  exact le_of_tendsto hlim hle

/-- Weak\* sequential lower semicontinuity of the norm in `liminf` form. -/
theorem norm_le_liminf_of_weakStarTendsto {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z} {u : ℕ → X} {u₀ : X}
    (hu : WeakStarTendsto eZ u u₀)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ ‖u n‖)) :
    ‖u₀‖ ≤ Filter.liminf (fun n ↦ ‖u n‖) Filter.atTop := by
  set L := Filter.liminf (fun n ↦ ‖u n‖) Filter.atTop
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ‖u n‖) :=
    hbdd.isCoboundedUnder_ge
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hεpos, hε⟩ : ∃ ε > 0, L + ε < ‖u₀‖ :=
    ⟨(‖u₀‖ - L) / 2, by linarith, by linarith⟩
  have hfreq : ∃ᶠ n in Filter.atTop, ‖u n‖ < L + ε :=
    Filter.frequently_lt_of_liminf_lt hcobdd (by linarith)
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hM : 0 ≤ L + ε := by
    have h0 : 0 ≤ ‖u (φ 0)‖ := norm_nonneg _
    linarith [hφ_lt 0]
  have hle : ‖u₀‖ ≤ L + ε := norm_le_of_weakStarTendsto hM (hu.comp hφ_mono)
    (Filter.Eventually.of_forall fun k ↦ (hφ_lt k).le)
  linarith

/-- Weak sequential lower semicontinuity of the norm on `Y`: if `y n ⇀ y₀` and `‖y n‖ ≤ M`
eventually, then `‖y₀‖ ≤ M`. -/
theorem norm_le_of_weakTendsto {y : ℕ → Y} {y₀ : Y} {M : ℝ} (hM : 0 ≤ M)
    (hy : WeakTendsto y y₀) (hbdd : ∀ᶠ n in Filter.atTop, ‖y n‖ ≤ M) : ‖y₀‖ ≤ M := by
  by_cases hy0 : y₀ = 0
  · simpa [hy0] using hM
  · obtain ⟨g, hg_norm, hgy⟩ := exists_dual_vector ℝ y₀ (norm_ne_zero_iff.mpr hy0)
    have hlim : Filter.Tendsto (fun n ↦ g (y n)) Filter.atTop (𝓝 ‖y₀‖) := by
      simpa [hgy] using (weakTendsto_iff.mp hy) g
    have hle : ∀ᶠ n in Filter.atTop, g (y n) ≤ M := by
      filter_upwards [hbdd] with n hn
      calc g (y n) ≤ |g (y n)| := le_abs_self _
        _ = ‖g (y n)‖ := rfl
        _ ≤ ‖g‖ * ‖y n‖ := g.le_opNorm (y n)
        _ = ‖y n‖ := by rw [hg_norm, one_mul]
        _ ≤ M := hn
    exact le_of_tendsto hlim hle

/-- Weak sequential lower semicontinuity of the norm in `liminf` form. -/
theorem norm_le_liminf_of_weakTendsto {y : ℕ → Y} {y₀ : Y}
    (hy : WeakTendsto y y₀)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ ‖y n‖)) :
    ‖y₀‖ ≤ Filter.liminf (fun n ↦ ‖y n‖) Filter.atTop := by
  set L := Filter.liminf (fun n ↦ ‖y n‖) Filter.atTop
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ‖y n‖) :=
    hbdd.isCoboundedUnder_ge
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hεpos, hε⟩ : ∃ ε > 0, L + ε < ‖y₀‖ :=
    ⟨(‖y₀‖ - L) / 2, by linarith, by linarith⟩
  have hfreq : ∃ᶠ n in Filter.atTop, ‖y n‖ < L + ε :=
    Filter.frequently_lt_of_liminf_lt hcobdd (by linarith)
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hM : 0 ≤ L + ε := by
    have h0 : 0 ≤ ‖y (φ 0)‖ := norm_nonneg _
    linarith [hφ_lt 0]
  have hy_sub : WeakTendsto (y ∘ φ) y₀ := by
    rw [weakTendsto_iff] at hy ⊢
    exact fun ψ ↦ (hy ψ).comp hφ_mono.tendsto_atTop
  have hle : ‖y₀‖ ≤ L + ε := norm_le_of_weakTendsto hM hy_sub
    (Filter.Eventually.of_forall fun k ↦ (hφ_lt k).le)
  linarith

/-- Sequential Banach-Alaoglu theorem via a separable predual `Z`: every norm-bounded sequence
in `X` admits a weakly\* convergent subsequence. -/
theorem exists_subseq_weakStarTendsto_of_bdd [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {u : ℕ → X} (hbdd : ∃ M, ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ ∧ WeakStarTendsto eZ (u ∘ φ) u₀ := by
  obtain ⟨M, hM⟩ := hbdd
  have hcompact :
      IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) M) :=
    WeakDual.isSeqCompact_closedBall ℝ Z 0 M
  have hmem : ∀ n, StrongDual.toWeakDual (eZ (u n)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) M := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual, eZ.norm_map]
    exact hM n
  obtain ⟨w₀, -, φ, hφ_mono, hφ_tendsto⟩ := hcompact hmem
  refine ⟨φ, eZ.symm (WeakDual.toStrongDual w₀), hφ_mono, ?_⟩
  rw [weakStarTendsto_def]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    WeakDual.toWeakDual_toStrongDual]
  exact hφ_tendsto

/-- Uniform boundedness for weakly\* convergent sequences: if `Z` is complete and `u n ⇀* u₀`
with respect to `eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z`, then `{u n}` is norm-bounded in `X`. -/
theorem norm_bdd_of_weakStarTendsto [CompleteSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {u : ℕ → X} {u₀ : X}
    (hu : WeakStarTendsto eZ u u₀) : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  have hpt : ∀ z : Z, ∃ C : ℝ, ∀ n, ‖eZ (u n) z‖ ≤ C := by
    intro z
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto _ ((weakStarTendsto_iff.mp hu) z)).subset_closedBall 0
    refine ⟨C, fun n ↦ ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self n)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n ↦ (eZ (u n) : Z →L[ℝ] ℝ)) hpt
  refine ⟨M, fun n ↦ ?_⟩
  rw [← eZ.norm_map (u n)]
  exact hM n

/-- If `Z` is complete, `eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z`, and `G : X →L[ℝ] X` is a compact
operator admitting a pre-adjoint with respect to `eZ`, then `G` maps every weakly\* convergent
sequence in `X` to a norm-convergent sequence in `X`. -/
theorem tendsto_of_isCompactOperator_of_weakStarTendsto [CompleteSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {G : X →L[ℝ] X}
    (hG_cpt : IsCompactOperator (G : X → X)) (hG_pre : HasPreadjoint eZ G)
    {u : ℕ → X} {u₀ : X} (hu : WeakStarTendsto eZ u u₀) :
    Filter.Tendsto (fun n ↦ G (u n)) Filter.atTop (𝓝 (G u₀)) := by
  obtain ⟨M, hM⟩ := norm_bdd_of_weakStarTendsto eZ hu
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, ms, hms_mono, hy⟩ :=
    IsCompactOperator.exists_subseq_tendsto (K := (G : X →ₗ[ℝ] X)) hG_cpt (fun n ↦ hM (ns n))
  have hw_ns_ms : WeakStarTendsto eZ (fun k ↦ u (ns (ms k))) u₀ := by
    rw [weakStarTendsto_def] at hu ⊢
    exact hu.comp (hns.comp hms_mono.tendsto_atTop)
  have hGw_star : WeakStarTendsto eZ (fun k ↦ G (u (ns (ms k)))) (G u₀) :=
    weakStarTendsto_map_of_hasPreadjoint hG_pre hw_ns_ms
  have hy_star : WeakStarTendsto eZ (fun k ↦ G (u (ns (ms k)))) y :=
    weakStarTendsto_of_tendsto hy
  have hy_eq : y = G u₀ := hy_star.unique hGw_star
  exact ⟨ms, hy_eq ▸ hy⟩

end WeakStarAndWeak

section OversmoothingPenalty

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y]

/-- The oversmoothing penalty functional `Ω(u) = ‖u - ū‖₁^r` for `u - ū ∈ range G` and `⊤`
otherwise, valued in `ENNReal`. -/
noncomputable def oversmoothingPenalty (G : X →L[ℝ] X) (r : ℝ) (ubar u : X) : ENNReal :=
  @ite _ (u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) (Classical.propDecidable _)
    (ENNReal.ofReal (G.posTypeScaleNorm 1 (u - ubar) ^ r)) ⊤

/-- Definitional unfolding of `oversmoothingPenalty`. -/
theorem oversmoothingPenalty_def (G : X →L[ℝ] X) (r : ℝ) (ubar u : X) :
    oversmoothingPenalty G r ubar u =
      @ite _ (u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) (Classical.propDecidable _)
        (ENNReal.ofReal (G.posTypeScaleNorm 1 (u - ubar) ^ r)) ⊤ := by
  rw [oversmoothingPenalty]

/-- Evaluation of `oversmoothingPenalty` when `u - ubar ∈ range G`. -/
theorem oversmoothingPenalty_of_mem {G : X →L[ℝ] X} {r : ℝ} {ubar u : X}
    (hu : u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    oversmoothingPenalty G r ubar u = ENNReal.ofReal (G.posTypeScaleNorm 1 (u - ubar) ^ r) := by
  rw [oversmoothingPenalty_def, ite_eq_left hu]

/-- Evaluation of `oversmoothingPenalty` when `u - ubar ∉ range G`. -/
theorem oversmoothingPenalty_of_not_mem {G : X →L[ℝ] X} {r : ℝ} {ubar u : X}
    (hu : u - ubar ∉ LinearMap.range (G : X →ₗ[ℝ] X)) :
    oversmoothingPenalty G r ubar u = ⊤ := by
  rw [oversmoothingPenalty_def, ite_eq_right hu]

/-- The oversmoothing penalty vanishes at the initial guess `ubar` when `G` is injective and
`0 < r`. -/
@[simp]
theorem oversmoothingPenalty_self {G : X →L[ℝ] X} (hG : Function.Injective G) {r : ℝ}
    (hr : 0 < r) (ubar : X) :
    oversmoothingPenalty G r ubar ubar = 0 := by
  have hmem : ubar - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
    rw [sub_self]
    exact Submodule.zero_mem _
  rw [oversmoothingPenalty_of_mem hmem, sub_self, G.posTypeScaleNorm_one_zero hG,
    Real.zero_rpow hr.ne', ENNReal.ofReal_zero]

/-- The Tikhonov functional `T_α^δ(u) = ‖F u - f^δ‖^r + α * Ω(u)` valued in `ENNReal`. -/
noncomputable def tikhonovFunctional (G : X →L[ℝ] X) (F : X → Y) (r α : ℝ)
    (ubar : X) (fδ : Y) (u : X) : ENNReal :=
  ENNReal.ofReal (‖F u - fδ‖ ^ r) + ENNReal.ofReal α * oversmoothingPenalty G r ubar u

/-- Definitional unfolding of `tikhonovFunctional`. -/
theorem tikhonovFunctional_def (G : X →L[ℝ] X) (F : X → Y) (r α : ℝ)
    (ubar : X) (fδ : Y) (u : X) :
    tikhonovFunctional G F r α ubar fδ u =
      ENNReal.ofReal (‖F u - fδ‖ ^ r) + ENNReal.ofReal α * oversmoothingPenalty G r ubar u := by
  rw [tikhonovFunctional]

/-- Evaluation of `tikhonovFunctional` when `u - ubar ∈ range G` and `0 ≤ α`. -/
theorem tikhonovFunctional_of_mem {G : X →L[ℝ] X} {F : X → Y} {r α : ℝ} {ubar : X} {fδ : Y}
    {u : X} (hα : 0 ≤ α) (hu : u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    tikhonovFunctional G F r α ubar fδ u =
      ENNReal.ofReal (‖F u - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (u - ubar) ^ r) := by
  rw [tikhonovFunctional_def, oversmoothingPenalty_of_mem hu,
    ← ENNReal.ofReal_mul hα,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg hα (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _))]

/-- Evaluation of `tikhonovFunctional` at `ubar` when `G` is injective and `0 < r`. -/
theorem tikhonovFunctional_self {G : X →L[ℝ] X} (hG : Function.Injective G) {F : X → Y}
    {r α : ℝ} (hr : 0 < r) (ubar : X) (fδ : Y) :
    tikhonovFunctional G F r α ubar fδ ubar = ENNReal.ofReal (‖F ubar - fδ‖ ^ r) := by
  rw [tikhonovFunctional_def, oversmoothingPenalty_self hG hr, mul_zero, add_zero]

/-- Predicate asserting that `u ∈ DF` minimizes `tikhonovFunctional G F r α ubar fδ` over `DF`. -/
def IsTikhonovMinimizer (G : X →L[ℝ] X) (F : X → Y) (DF : Set X) (r α : ℝ)
    (ubar : X) (fδ : Y) (u : X) : Prop :=
  u ∈ DF ∧ ∀ v ∈ DF, tikhonovFunctional G F r α ubar fδ u ≤ tikhonovFunctional G F r α ubar fδ v

/-- Definitional characterization of `IsTikhonovMinimizer`. -/
@[simp, grind =]
theorem isTikhonovMinimizer_iff {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r α : ℝ}
    {ubar : X} {fδ : Y} {u : X} :
    IsTikhonovMinimizer G F DF r α ubar fδ u ↔
      u ∈ DF ∧
        ∀ v ∈ DF, tikhonovFunctional G F r α ubar fδ u ≤ tikhonovFunctional G F r α ubar fδ v :=
  Iff.rfl

/-- Any Tikhonov minimizer has `u - ubar ∈ range G` (and `u ∈ range G` if `ubar ∈ range G`)
whenever `0 < α`, `0 < r`, `G` is injective, and `ubar ∈ DF`. -/
theorem IsTikhonovMinimizer.sub_mem_range {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r α : ℝ}
    {ubar : X} {fδ : Y} {u : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα : 0 < α) (hubar_DF : ubar ∈ DF)
    (hu : IsTikhonovMinimizer G F DF r α ubar fδ u) :
    u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  by_contra hnot
  have hle := hu.2 ubar hubar_DF
  rw [tikhonovFunctional_def, oversmoothingPenalty_of_not_mem hnot,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top,
    tikhonovFunctional_self hG hr] at hle
  exact (ENNReal.ofReal_lt_top).not_ge hle

/-- Any Tikhonov minimizer belongs to `range G` whenever `ubar ∈ DF ∩ range G`. -/
theorem IsTikhonovMinimizer.mem_range {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r α : ℝ}
    {ubar : X} {fδ : Y} {u : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα : 0 < α) (hubar_DF : ubar ∈ DF)
    (hubar_range : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X))
    (hu : IsTikhonovMinimizer G F DF r α ubar fδ u) :
    u ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  have hsub := hu.sub_mem_range hG hr hα hubar_DF
  have heq : u = (u - ubar) + ubar := by abel
  rw [heq]
  exact Submodule.add_mem _ hsub hubar_range

/-- Real-valued optimality inequality for a Tikhonov minimizer against any competitor
`v ∈ DF` with `v - ubar ∈ range G`. -/
theorem IsTikhonovMinimizer.real_le {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r α : ℝ}
    {ubar : X} {fδ : Y} {u : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα : 0 < α) (hubar_DF : ubar ∈ DF)
    (hu : IsTikhonovMinimizer G F DF r α ubar fδ u)
    {v : X} (hv_DF : v ∈ DF) (hv_sub : v - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    ‖F u - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (u - ubar) ^ r ≤
      ‖F v - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (v - ubar) ^ r := by
  have hu_sub := hu.sub_mem_range hG hr hα hubar_DF
  have hle := hu.2 v hv_DF
  rw [tikhonovFunctional_of_mem hα.le hu_sub, tikhonovFunctional_of_mem hα.le hv_sub] at hle
  have hnn : 0 ≤ ‖F v - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (v - ubar) ^ r :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg hα.le (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _))
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle

/-- Real-valued optimality inequality against any competitor `v ∈ DF ∩ range G` when
`ubar ∈ range G`. -/
theorem IsTikhonovMinimizer.real_le_of_mem_range {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {r α : ℝ} {ubar : X} {fδ : Y} {u : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα : 0 < α) (hubar_DF : ubar ∈ DF)
    (hubar_range : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X))
    (hu : IsTikhonovMinimizer G F DF r α ubar fδ u)
    {v : X} (hv_DF : v ∈ DF) (hv_range : v ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    ‖F u - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (u - ubar) ^ r ≤
      ‖F v - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (v - ubar) ^ r :=
  hu.real_le hG hr hα hubar_DF hv_DF (Submodule.sub_mem _ hv_range hubar_range)

/-- Real-valued upper bound obtained by testing a Tikhonov minimizer against `ubar`. -/
theorem IsTikhonovMinimizer.real_le_self {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r α : ℝ}
    {ubar : X} {fδ : Y} {u : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα : 0 < α) (hubar_DF : ubar ∈ DF)
    (hu : IsTikhonovMinimizer G F DF r α ubar fδ u) :
    ‖F u - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (u - ubar) ^ r ≤ ‖F ubar - fδ‖ ^ r := by
  have hsub : ubar - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
    rw [sub_self]
    exact Submodule.zero_mem _
  have h := hu.real_le hG hr hα hubar_DF hubar_DF hsub
  simpa only [sub_self, G.posTypeScaleNorm_one_zero hG, Real.zero_rpow hr.ne',
    mul_zero, add_zero] using h

end OversmoothingPenalty

section WellPosednessAndStability

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma rpow_le_rpow_iff_of_pos {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    a ^ r ≤ b ^ r ↔ a ≤ b :=
  Real.rpow_le_rpow_iff ha hb hr

private lemma posTypeScaleNorm_one_le_of_penalty_le {G : X →L[ℝ] X} {r c : ℝ} {ubar u : X}
    (hr : 0 < r) (hc : 0 ≤ c) (hle : oversmoothingPenalty G r ubar u ≤ ENNReal.ofReal c) :
    u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) ∧ G.posTypeScaleNorm 1 (u - ubar) ≤ c ^ r⁻¹ := by
  have hmem : u - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
    by_contra hnot
    rw [oversmoothingPenalty_of_not_mem hnot] at hle
    exact (ENNReal.ofReal_lt_top).not_ge hle
  refine ⟨hmem, ?_⟩
  rw [oversmoothingPenalty_of_mem hmem, ENNReal.ofReal_le_ofReal_iff hc] at hle
  have hnn : 0 ≤ G.posTypeScaleNorm 1 (u - ubar) := G.posTypeScaleNorm_nonneg 1 _
  have hrpow : G.posTypeScaleNorm 1 (u - ubar) =
      (G.posTypeScaleNorm 1 (u - ubar) ^ r) ^ r⁻¹ := by
    rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hr.ne', Real.rpow_one]
  rw [hrpow]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hnn r) hle (inv_nonneg.mpr hr.le)

/-- Stabilizing property and sequential weak\* lower semicontinuity of the oversmoothing penalty:
under a separable predual `Z`, injective `G`, `HasPreadjoint eZ G`, and `0 < r`:
1. Every sublevel set `{u | oversmoothingPenalty G r ubar u ≤ ENNReal.ofReal c}` (`c ≥ 0`) is
   sequentially weak\* compact.
2. `oversmoothingPenalty G r ubar` is sequentially weak\* lower semicontinuous: if `u n ⇀* u₀`
   and `oversmoothingPenalty G r ubar (u n) ≤ c` eventually, then
   `oversmoothingPenalty G r ubar u₀ ≤ c`. -/
theorem sublevel_seqCompact_and_lsc [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {G : X →L[ℝ] X}
    (hG : Function.Injective G) (hG_pre : HasPreadjoint eZ G) {r : ℝ} (hr : 0 < r) (ubar : X) :
    (∀ c : ℝ, 0 ≤ c → ∀ u : ℕ → X,
      (∀ n, oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal c) →
      ∃ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ ∧ WeakStarTendsto eZ (u ∘ φ) u₀ ∧
        oversmoothingPenalty G r ubar u₀ ≤ ENNReal.ofReal c) ∧
    (∀ (u : ℕ → X) (u₀ : X) (c : ENNReal), WeakStarTendsto eZ u u₀ →
      (∀ᶠ n in Filter.atTop, oversmoothingPenalty G r ubar (u n) ≤ c) →
      oversmoothingPenalty G r ubar u₀ ≤ c) := by
  have hlsc : ∀ (u : ℕ → X) (u₀ : X) (c : ENNReal), WeakStarTendsto eZ u u₀ →
      (∀ᶠ n in Filter.atTop, oversmoothingPenalty G r ubar (u n) ≤ c) →
      oversmoothingPenalty G r ubar u₀ ≤ c := by
    intro u u₀ c hu hle
    by_cases hc : c = ⊤
    · simp [hc]
    · set cr := c.toReal
      have hcr_nn : 0 ≤ cr := ENNReal.toReal_nonneg
      have hc_eq : c = ENNReal.ofReal cr := (ENNReal.ofReal_toReal hc).symm
      rw [hc_eq] at hle ⊢
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
      have hmemN : ∀ k, u (k + N) - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) :=
        fun k ↦ (posTypeScaleNorm_one_le_of_penalty_le hr hcr_nn
          (hN (k + N) (Nat.le_add_left N k))).1
      have hscaleN : ∀ k, G.posTypeScaleNorm 1 (u (k + N) - ubar) ≤ cr ^ r⁻¹ :=
        fun k ↦ (posTypeScaleNorm_one_le_of_penalty_le hr hcr_nn
          (hN (k + N) (Nat.le_add_left N k))).2
      let w : ℕ → X := fun k ↦ Classical.choose (hmemN k)
      have hw_eq : ∀ k, G (w k) = u (k + N) - ubar := fun k ↦ Classical.choose_spec (hmemN k)
      have hw_bdd : ∀ k, ‖w k‖ ≤ cr ^ r⁻¹ := by
        intro k
        have := hscaleN k
        rwa [← hw_eq k, G.posTypeScaleNorm_one_apply hG] at this
      obtain ⟨φ, w₀, hφ_mono, hw_lim⟩ := exists_subseq_weakStarTendsto_of_bdd eZ ⟨cr ^ r⁻¹, hw_bdd⟩
      have hGw_lim : WeakStarTendsto eZ (fun k ↦ G (w (φ k))) (G w₀) :=
        weakStarTendsto_map_of_hasPreadjoint hG_pre hw_lim
      have hshift_mono : StrictMono (fun k ↦ φ k + N) :=
        fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) N
      have hu_sub : WeakStarTendsto eZ (fun k ↦ u (φ k + N) - ubar) (u₀ - ubar) :=
        weakStarTendsto_sub (hu.comp hshift_mono) (weakStarTendsto_const eZ ubar)
      have hGw_eq : (fun k ↦ G (w (φ k))) = (fun k ↦ u (φ k + N) - ubar) :=
        funext fun k ↦ hw_eq (φ k)
      rw [hGw_eq] at hGw_lim
      have hu0_eq : u₀ - ubar = G w₀ := hu_sub.unique hGw_lim
      have hu0_mem : u₀ - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := ⟨w₀, hu0_eq.symm⟩
      have hw0_norm : ‖w₀‖ ≤ cr ^ r⁻¹ :=
        norm_le_of_weakStarTendsto (Real.rpow_nonneg hcr_nn _) hw_lim
          (Filter.Eventually.of_forall fun k ↦ hw_bdd (φ k))
      rw [oversmoothingPenalty_of_mem hu0_mem, hu0_eq, G.posTypeScaleNorm_one_apply hG]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖w₀‖ ^ r ≤ (cr ^ r⁻¹) ^ r :=
            Real.rpow_le_rpow (norm_nonneg w₀) hw0_norm hr.le
        _ = cr := by
            rw [← Real.rpow_mul hcr_nn, inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine ⟨?_, hlsc⟩
  intro c hc u hu
  have hmem : ∀ n, u n - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) :=
    fun n ↦ (posTypeScaleNorm_one_le_of_penalty_le hr hc (hu n)).1
  have hscale : ∀ n, G.posTypeScaleNorm 1 (u n - ubar) ≤ c ^ r⁻¹ :=
    fun n ↦ (posTypeScaleNorm_one_le_of_penalty_le hr hc (hu n)).2
  have hbdd : ∃ M, ∀ n, ‖u n‖ ≤ M := by
    refine ⟨‖G‖ * c ^ r⁻¹ + ‖ubar‖, fun n ↦ ?_⟩
    calc ‖u n‖ = ‖(u n - ubar) + ubar‖ := by abel_nf
      _ ≤ ‖u n - ubar‖ + ‖ubar‖ := norm_add_le _ _
      _ ≤ ‖G‖ * G.posTypeScaleNorm 1 (u n - ubar) + ‖ubar‖ := by
            gcongr
            exact G.norm_le_opNorm_mul_posTypeScaleNorm_one (hmem n)
      _ ≤ ‖G‖ * c ^ r⁻¹ + ‖ubar‖ := by
            gcongr
            exact hscale n
  obtain ⟨φ, u₀, hφ_mono, hφ_lim⟩ := exists_subseq_weakStarTendsto_of_bdd eZ hbdd
  refine ⟨φ, u₀, hφ_mono, hφ_lim, ?_⟩
  exact hlsc (u ∘ φ) u₀ (ENNReal.ofReal c) hφ_lim
    (Filter.Eventually.of_forall fun k ↦ hu (φ k))

private lemma tikhonovFunctional_lsc [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    (hG : Function.Injective G) (hG_pre : HasPreadjoint eZ G)
    (hDF_closed : IsSeqWeakStarClosed eZ DF) (hF_cont : IsWeakStarToWeakSeqContOn eZ F DF)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (ubar : X) {f : ℕ → Y} {fδ : Y}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 fδ)) {u : ℕ → X} {u₀ : X}
    (hu_DF : ∀ n, u n ∈ DF) (hu_lim : WeakStarTendsto eZ u u₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n, tikhonovFunctional G F r α ubar (f n) (u n) ≤ ENNReal.ofReal M) :
    u₀ ∈ DF ∧ tikhonovFunctional G F r α ubar fδ u₀ ≤ ENNReal.ofReal M := by
  have hu0_DF : u₀ ∈ DF := hDF_closed u u₀ hu_DF hu_lim
  refine ⟨hu0_DF, ?_⟩
  have hlsc := (sublevel_seqCompact_and_lsc eZ hG hG_pre hr ubar).2
  have hpen_le : ∀ n, oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal (M / α) := by
    intro n
    have h1 : ENNReal.ofReal α * oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal M :=
      le_trans le_add_self (hbound n)
    have hα_ne : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
    calc oversmoothingPenalty G r ubar (u n)
        = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * oversmoothingPenalty G r ubar (u n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hα_ne hα_top, one_mul]
      _ ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (M / α) := by
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hα.le),
              ENNReal.ofReal_inv_of_pos hα]
  have hmem : ∀ n, u n - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) :=
    fun n ↦ (posTypeScaleNorm_one_le_of_penalty_le hr (div_nonneg hM hα.le) (hpen_le n)).1
  have hu0_pen_le : oversmoothingPenalty G r ubar u₀ ≤ ENNReal.ofReal (M / α) :=
    hlsc u u₀ (ENNReal.ofReal (M / α)) hu_lim (Filter.Eventually.of_forall hpen_le)
  have hu0_mem : u₀ - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) :=
    (posTypeScaleNorm_one_le_of_penalty_le hr (div_nonneg hM hα.le) hu0_pen_le).1
  -- Extract a subsequence along which the real-valued terms converge.
  have hreal_bound : ∀ n,
      ‖F (u n) - f n‖ ^ r + α * G.posTypeScaleNorm 1 (u n - ubar) ^ r ≤ M := by
    intro n
    have hb := hbound n
    rw [tikhonovFunctional_of_mem hα.le (hmem n), ENNReal.ofReal_le_ofReal_iff hM] at hb
    exact hb
  -- Both terms are bounded, so extract a subsequence where both converge.
  have ha_bdd : ∀ n, ‖F (u n) - f n‖ ^ r ∈ Set.Icc (0 : ℝ) M := by
    intro n
    refine ⟨Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
    have h2 : 0 ≤ α * G.posTypeScaleNorm 1 (u n - ubar) ^ r :=
      mul_nonneg hα.le (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _)
    linarith [hreal_bound n]
  have hb_bdd : ∀ n, α * G.posTypeScaleNorm 1 (u n - ubar) ^ r ∈ Set.Icc (0 : ℝ) M := by
    intro n
    refine ⟨mul_nonneg hα.le (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _), ?_⟩
    have h1 : 0 ≤ ‖F (u n) - f n‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    linarith [hreal_bound n]
  obtain ⟨A, hA_mem, φ₁, hφ₁_mono, hA_lim⟩ := isCompact_Icc.isSeqCompact ha_bdd
  obtain ⟨B, hB_mem, φ₂, hφ₂_mono, hB_lim⟩ :=
    isCompact_Icc.isSeqCompact (fun k ↦ hb_bdd (φ₁ k))
  let φ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hA_lim' : Filter.Tendsto (fun k ↦ ‖F (u (φ k)) - f (φ k)‖ ^ r) Filter.atTop (𝓝 A) :=
    hA_lim.comp hφ₂_mono.tendsto_atTop
  have hB_lim' : Filter.Tendsto (fun k ↦ α * G.posTypeScaleNorm 1 (u (φ k) - ubar) ^ r)
      Filter.atTop (𝓝 B) := hB_lim
  have hAB_le : A + B ≤ M :=
    le_of_tendsto (hA_lim'.add hB_lim') (Filter.Eventually.of_forall fun k ↦ hreal_bound (φ k))
  -- Show ‖F u₀ - fδ‖ ^ r ≤ A.
  have hF_weak : WeakTendsto (fun k ↦ F (u (φ k)) - f (φ k)) (F u₀ - fδ) :=
    weakTendsto_sub (hF_cont (u ∘ φ) u₀ (fun k ↦ hu_DF (φ k)) hu0_DF (hu_lim.comp hφ_mono))
      (weakTendsto_of_tendsto (hf.comp hφ_mono.tendsto_atTop))
  have hA_ge : ‖F u₀ - fδ‖ ^ r ≤ A := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hεpos, hε⟩ : ∃ ε > 0, A + ε < ‖F u₀ - fδ‖ ^ r :=
      ⟨(‖F u₀ - fδ‖ ^ r - A) / 2, by linarith, by linarith⟩
    have hev : ∀ᶠ k in Filter.atTop, ‖F (u (φ k)) - f (φ k)‖ ^ r ≤ A + ε :=
      (hA_lim'.eventually (gt_mem_nhds (by linarith : A < A + ε))).mono fun k hk ↦ hk.le
    have hAε_nn : 0 ≤ A + ε := by linarith [hA_mem.1]
    have hnorm_ev : ∀ᶠ k in Filter.atTop, ‖F (u (φ k)) - f (φ k)‖ ≤ (A + ε) ^ r⁻¹ := by
      filter_upwards [hev] with k hk
      have heq : ‖F (u (φ k)) - f (φ k)‖ = (‖F (u (φ k)) - f (φ k)‖ ^ r) ^ r⁻¹ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk (inv_nonneg.mpr hr.le)
    have hnorm_u0 : ‖F u₀ - fδ‖ ≤ (A + ε) ^ r⁻¹ :=
      norm_le_of_weakTendsto (Real.rpow_nonneg hAε_nn _) hF_weak hnorm_ev
    have hrpow_u0 : ‖F u₀ - fδ‖ ^ r ≤ A + ε := by
      calc ‖F u₀ - fδ‖ ^ r ≤ ((A + ε) ^ r⁻¹) ^ r :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_u0 hr.le
        _ = A + ε := by
            rw [← Real.rpow_mul hAε_nn, inv_mul_cancel₀ hr.ne', Real.rpow_one]
    linarith
  -- Show α * G.posTypeScaleNorm 1 (u₀ - ubar) ^ r ≤ B.
  have hB_ge : α * G.posTypeScaleNorm 1 (u₀ - ubar) ^ r ≤ B := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hεpos, hε⟩ : ∃ ε > 0, B + ε < α * G.posTypeScaleNorm 1 (u₀ - ubar) ^ r :=
      ⟨(α * G.posTypeScaleNorm 1 (u₀ - ubar) ^ r - B) / 2, by linarith, by linarith⟩
    have hev : ∀ᶠ k in Filter.atTop,
        α * G.posTypeScaleNorm 1 (u (φ k) - ubar) ^ r ≤ B + ε :=
      (hB_lim'.eventually (gt_mem_nhds (by linarith : B < B + ε))).mono fun k hk ↦ hk.le
    have hBε_nn : 0 ≤ B + ε := by linarith [hB_mem.1]
    have hpen_ev : ∀ᶠ k in Filter.atTop,
        oversmoothingPenalty G r ubar (u (φ k)) ≤ ENNReal.ofReal ((B + ε) / α) := by
      filter_upwards [hev] with k hk
      rw [oversmoothingPenalty_of_mem (hmem (φ k))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hα]
      linarith
    have hpen_u0 := hlsc (u ∘ φ) u₀ (ENNReal.ofReal ((B + ε) / α)) (hu_lim.comp hφ_mono) hpen_ev
    rw [oversmoothingPenalty_of_mem hu0_mem,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg hBε_nn hα.le), le_div_iff₀ hα] at hpen_u0
    linarith
  rw [tikhonovFunctional_of_mem hα.le hu0_mem]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Well-posedness (existence of regularized solutions)**: under a separable predual `Z`,
injective `G` admitting a pre-adjoint, sequentially weak\* closed domain `DF`, weak\*-to-weak
sequentially continuous operator `F` on `DF`, `ubar ∈ DF ∩ range G`, `0 < r`, and `0 < α`,
for any data `fδ : Y` there exists `u ∈ DF ∩ range G` minimizing the Tikhonov functional over
`DF`. -/
theorem exists_tikhonovMinimizer [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    (hG : Function.Injective G) (hG_pre : HasPreadjoint eZ G)
    (hDF_closed : IsSeqWeakStarClosed eZ DF) (hF_cont : IsWeakStarToWeakSeqContOn eZ F DF)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) {ubar : X}
    (hubar_DF : ubar ∈ DF) (hubar_range : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) (fδ : Y) :
    ∃ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) ∧
      IsTikhonovMinimizer G F DF r α ubar fδ u := by
  let T : X → ENNReal := tikhonovFunctional G F r α ubar fδ
  let m : ENNReal := ⨅ v ∈ DF, T v
  have hm_le_ubar : m ≤ T ubar := biInf_le T hubar_DF
  have hm_lt_top : m < ⊤ := by
    refine lt_of_le_of_lt hm_le_ubar ?_
    change tikhonovFunctional G F r α ubar fδ ubar < ⊤
    rw [tikhonovFunctional_self hG hr]
    exact ENNReal.ofReal_lt_top
  set mr : ℝ := m.toReal
  have hmr_nn : 0 ≤ mr := ENNReal.toReal_nonneg
  have hm_eq : m = ENNReal.ofReal mr := (ENNReal.ofReal_toReal hm_lt_top.ne).symm
  -- Build a minimizing sequence `u : ℕ → X` in `DF`.
  have hex : ∀ n : ℕ, ∃ v ∈ DF, T v ≤ ENNReal.ofReal (mr + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : m < ENNReal.ofReal (mr + 1 / ((n : ℝ) + 1)) := by
      rw [hm_eq]
      exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
    have hex' : ∃ v ∈ DF, T v < ENNReal.ofReal (mr + 1 / ((n : ℝ) + 1)) := by
      by_contra hall
      push Not at hall
      have hge : ENNReal.ofReal (mr + 1 / ((n : ℝ) + 1)) ≤ m := le_iInf₂ hall
      exact hlt.not_ge hge
    obtain ⟨v, hv_DF, hv_lt⟩ := hex'
    exact ⟨v, hv_DF, hv_lt.le⟩
  choose u hu_DF hu_bound using hex
  -- Uniform penalty bound implies a weakly* convergent subsequence.
  have hpen_bdd : ∀ n, oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal ((mr + 1) / α) := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hT_le : T (u n) ≤ ENNReal.ofReal (mr + 1) :=
      le_trans (hu_bound n) (ENNReal.ofReal_le_ofReal (by linarith))
    have hmul : ENNReal.ofReal α * oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal (mr + 1) :=
      le_trans le_add_self hT_le
    have hα_ne : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    calc oversmoothingPenalty G r ubar (u n)
        = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * oversmoothingPenalty G r ubar (u n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hα_ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (mr + 1) := by gcongr
      _ = ENNReal.ofReal ((mr + 1) / α) := by
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hα.le),
              ENNReal.ofReal_inv_of_pos hα]
  obtain ⟨φ, u₀, hφ_mono, hu_lim, -⟩ :=
    (sublevel_seqCompact_and_lsc eZ hG hG_pre hr ubar).1 ((mr + 1) / α)
      (div_nonneg (by linarith) hα.le) u hpen_bdd
  have hu0_DF : u₀ ∈ DF := hDF_closed (u ∘ φ) u₀ (fun k ↦ hu_DF (φ k)) hu_lim
  have hu0_le : ∀ ε : ℝ, 0 < ε → T u₀ ≤ ENNReal.ofReal (mr + ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hshift_mono : StrictMono (fun k ↦ φ (k + N)) :=
      fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab N)
    have hsub_lim : WeakStarTendsto eZ (fun k ↦ u (φ (k + N))) u₀ :=
      hu_lim.comp (fun a b hab ↦ Nat.add_lt_add_right hab N)
    have hsub_bound : ∀ k, T (u (φ (k + N))) ≤ ENNReal.ofReal (mr + ε) := by
      intro k
      refine le_trans (hu_bound (φ (k + N))) (ENNReal.ofReal_le_ofReal ?_)
      have hge : (N : ℝ) + 1 ≤ (φ (k + N) : ℝ) + 1 := by
        have h1 : k + N ≤ φ (k + N) := hφ_mono.id_le (k + N)
        have h2 : N ≤ φ (k + N) := le_trans (Nat.le_add_left N k) h1
        exact_mod_cast Nat.add_le_add_right h2 1
      have hdiv : 1 / ((φ (k + N) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hge
      linarith
    exact (tikhonovFunctional_lsc eZ hG hG_pre hDF_closed hF_cont hr hα ubar
      tendsto_const_nhds (fun k ↦ hu_DF (φ (k + N))) hsub_lim (by linarith) hsub_bound).2
  have hu0_le_m : T u₀ ≤ m := by
    rw [hm_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεr_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    calc T u₀ ≤ ENNReal.ofReal (mr + (ε : ℝ)) := hu0_le (ε : ℝ) hεr_pos
      _ = ENNReal.ofReal mr + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add hmr_nn hεr_pos.le
      _ = ENNReal.ofReal mr + (ε : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal]
  have hmin : IsTikhonovMinimizer G F DF r α ubar fδ u₀ :=
    ⟨hu0_DF, fun v hv ↦ le_trans hu0_le_m (biInf_le T hv)⟩
  exact ⟨u₀, hu0_DF, hmin.mem_range hG hr hα hubar_DF hubar_range, hmin⟩

/-- **Stability of regularized solutions**: if `f n → fδ` in norm and `u n` minimizes the
Tikhonov functional for data `f n` at fixed `α > 0`, then:
1. `{u n}` admits a weakly\* convergent subsequence whose limit minimizes the Tikhonov
   functional for `fδ`, and
2. every weak\* cluster point of `{u n}` (limit of a weakly\* convergent subsequence) is a
   minimizer of the Tikhonov functional for `fδ`. -/
theorem stability_tikhonovMinimizer [TopologicalSpace.SeparableSpace Z]
    (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z) {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    (hG : Function.Injective G) (hG_pre : HasPreadjoint eZ G)
    (hDF_closed : IsSeqWeakStarClosed eZ DF) (hF_cont : IsWeakStarToWeakSeqContOn eZ F DF)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) {ubar : X}
    (hubar_DF : ubar ∈ DF) {f : ℕ → Y} {fδ : Y}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 fδ)) {u : ℕ → X}
    (hu : ∀ n, IsTikhonovMinimizer G F DF r α ubar (f n) (u n)) :
    (∃ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ ∧ WeakStarTendsto eZ (u ∘ φ) u₀ ∧
      IsTikhonovMinimizer G F DF r α ubar fδ u₀) ∧
    (∀ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ → WeakStarTendsto eZ (u ∘ φ) u₀ →
      IsTikhonovMinimizer G F DF r α ubar fδ u₀) := by
  -- Helper: any weak* limit of a subsequence is a minimizer for `fδ`.
  have hlimit_min : ∀ (φ : ℕ → ℕ) (u₀ : X), StrictMono φ → WeakStarTendsto eZ (u ∘ φ) u₀ →
      IsTikhonovMinimizer G F DF r α ubar fδ u₀ := by
    intro φ u₀ hφ_mono hφ_lim
    have hu0_DF : u₀ ∈ DF := hDF_closed (u ∘ φ) u₀ (fun k ↦ (hu (φ k)).1) hφ_lim
    refine ⟨hu0_DF, fun v hv_DF ↦ ?_⟩
    by_cases hv_mem : v - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)
    · set Mv : ℝ := ‖F v - fδ‖ ^ r + α * G.posTypeScaleNorm 1 (v - ubar) ^ r
      have hMv_nn : 0 ≤ Mv :=
        add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg hα.le (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _))
      have hTv_lim : Filter.Tendsto
          (fun k ↦ ‖F v - f (φ k)‖ ^ r + α * G.posTypeScaleNorm 1 (v - ubar) ^ r)
          Filter.atTop (𝓝 Mv) := by
        have h1 : Filter.Tendsto (fun k ↦ ‖F v - f (φ k)‖) Filter.atTop (𝓝 ‖F v - fδ‖) :=
          ((tendsto_const_nhds.sub (hf.comp hφ_mono.tendsto_atTop)).norm)
        have h2 : Filter.Tendsto (fun k ↦ ‖F v - f (φ k)‖ ^ r) Filter.atTop
            (𝓝 (‖F v - fδ‖ ^ r)) :=
          (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp h1
        exact h2.add tendsto_const_nhds
      have hu0_le_eps : ∀ ε : ℝ, 0 < ε →
          tikhonovFunctional G F r α ubar fδ u₀ ≤ ENNReal.ofReal (Mv + ε) := by
        intro ε hε
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (hTv_lim.eventually (gt_mem_nhds (by linarith : Mv < Mv + ε)))
        have hshift_mono : StrictMono (fun k ↦ φ (k + N)) :=
          fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab N)
        have hsub_lim : WeakStarTendsto eZ (fun k ↦ u (φ (k + N))) u₀ :=
          hφ_lim.comp (fun a b hab ↦ Nat.add_lt_add_right hab N)
        have hsub_bound : ∀ k,
            tikhonovFunctional G F r α ubar (f (φ (k + N))) (u (φ (k + N))) ≤
              ENNReal.ofReal (Mv + ε) := by
          intro k
          calc tikhonovFunctional G F r α ubar (f (φ (k + N))) (u (φ (k + N)))
              ≤ tikhonovFunctional G F r α ubar (f (φ (k + N))) v := (hu (φ (k + N))).2 v hv_DF
            _ = ENNReal.ofReal (‖F v - f (φ (k + N))‖ ^ r +
                  α * G.posTypeScaleNorm 1 (v - ubar) ^ r) :=
                tikhonovFunctional_of_mem hα.le hv_mem
            _ ≤ ENNReal.ofReal (Mv + ε) :=
                ENNReal.ofReal_le_ofReal (hN (k + N) (Nat.le_add_left N k)).le
        exact (tikhonovFunctional_lsc eZ hG hG_pre hDF_closed hF_cont hr hα ubar
          (hf.comp hshift_mono.tendsto_atTop) (fun k ↦ (hu (φ (k + N))).1) hsub_lim
          (by linarith) hsub_bound).2
      rw [tikhonovFunctional_of_mem hα.le hv_mem]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεr_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      calc tikhonovFunctional G F r α ubar fδ u₀
          ≤ ENNReal.ofReal (Mv + (ε : ℝ)) := hu0_le_eps (ε : ℝ) hεr_pos
        _ = ENNReal.ofReal Mv + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add hMv_nn hεr_pos.le
        _ = ENNReal.ofReal Mv + (ε : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal]
    · have hv_top : tikhonovFunctional G F r α ubar fδ v = ⊤ := by
        rw [tikhonovFunctional_def, oversmoothingPenalty_of_not_mem hv_mem,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', add_top]
      rw [hv_top]
      exact le_top
  refine ⟨?_, hlimit_min⟩
  -- Show uniform boundedness of `oversmoothingPenalty G r ubar (u n)`.
  have hnorm_lim : Filter.Tendsto (fun n ↦ ‖F ubar - f n‖ ^ r) Filter.atTop
      (𝓝 (‖F ubar - fδ‖ ^ r)) := by
    have h1 : Filter.Tendsto (fun n ↦ ‖F ubar - f n‖) Filter.atTop (𝓝 ‖F ubar - fδ‖) :=
      (tendsto_const_nhds.sub hf).norm
    exact (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp h1
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hnorm_lim).subset_closedBall 0
  have hC_nn : 0 ≤ C := by
    have h0 := hC (Set.mem_range_self 0)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h0
    exact le_trans (abs_nonneg _) h0
  have hpen_bdd : ∀ n, oversmoothingPenalty G r ubar (u n) ≤ ENNReal.ofReal (C / α) := by
    intro n
    have hle := (hu n).real_le_self hG hr hα hubar_DF
    have hsub := (hu n).sub_mem_range hG hr hα hubar_DF
    have hfn_le : ‖F ubar - f n‖ ^ r ≤ C := by
      have hn := hC (Set.mem_range_self n)
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hn
      exact le_trans (le_abs_self _) hn
    rw [oversmoothingPenalty_of_mem hsub]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hα]
    have h1 : 0 ≤ ‖F (u n) - f n‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  obtain ⟨φ, u₀, hφ_mono, hφ_lim, -⟩ :=
    (sublevel_seqCompact_and_lsc eZ hG hG_pre hr ubar).1 (C / α)
      (div_nonneg hC_nn hα.le) u hpen_bdd
  exact ⟨φ, u₀, hφ_mono, hφ_lim, hlimit_min φ u₀ hφ_mono hφ_lim⟩

end WellPosednessAndStability

section MonotonicityAndLargeAlpha

section

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y]

/-- Monotonicity of the penalty term: for `0 < α₁ < α₂`, any minimizer `u₂` at `α₂` has
scale-one penalty no larger than any minimizer `u₁` at `α₁`. -/
theorem tikhonovMinimizer_penalty_antitone {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {r α₁ α₂ : ℝ} {ubar : X} {fδ : Y} {u₁ u₂ : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (hubar_DF : ubar ∈ DF)
    (hu₁ : IsTikhonovMinimizer G F DF r α₁ ubar fδ u₁)
    (hu₂ : IsTikhonovMinimizer G F DF r α₂ ubar fδ u₂) :
    G.posTypeScaleNorm 1 (u₂ - ubar) ≤ G.posTypeScaleNorm 1 (u₁ - ubar) := by
  have hα₂ : 0 < α₂ := lt_trans hα₁ hα
  have hu₁_sub := hu₁.sub_mem_range hG hr hα₁ hubar_DF
  have hu₂_sub := hu₂.sub_mem_range hG hr hα₂ hubar_DF
  have h1 := hu₁.real_le hG hr hα₁ hubar_DF hu₂.1 hu₂_sub
  have h2 := hu₂.real_le hG hr hα₂ hubar_DF hu₁.1 hu₁_sub
  have hdiff : (α₂ - α₁) * G.posTypeScaleNorm 1 (u₂ - ubar) ^ r ≤
      (α₂ - α₁) * G.posTypeScaleNorm 1 (u₁ - ubar) ^ r := by linarith
  have hrpow : G.posTypeScaleNorm 1 (u₂ - ubar) ^ r ≤ G.posTypeScaleNorm 1 (u₁ - ubar) ^ r :=
    le_of_mul_le_mul_left hdiff (sub_pos.mpr hα)
  exact (Real.rpow_le_rpow_iff (G.posTypeScaleNorm_nonneg 1 _)
    (G.posTypeScaleNorm_nonneg 1 _) hr).mp hrpow

/-- Monotonicity of the misfit term: for `0 < α₁ < α₂`, any minimizer `u₁` at `α₁` has
misfit norm no larger than any minimizer `u₂` at `α₂`. -/
theorem tikhonovMinimizer_misfit_monotone {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {r α₁ α₂ : ℝ} {ubar : X} {fδ : Y} {u₁ u₂ : X}
    (hG : Function.Injective G) (hr : 0 < r) (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (hubar_DF : ubar ∈ DF)
    (hu₁ : IsTikhonovMinimizer G F DF r α₁ ubar fδ u₁)
    (hu₂ : IsTikhonovMinimizer G F DF r α₂ ubar fδ u₂) :
    ‖F u₁ - fδ‖ ≤ ‖F u₂ - fδ‖ := by
  have hα₂ : 0 < α₂ := lt_trans hα₁ hα
  have hu₂_sub := hu₂.sub_mem_range hG hr hα₂ hubar_DF
  have h1 := hu₁.real_le hG hr hα₁ hubar_DF hu₂.1 hu₂_sub
  have hpen := tikhonovMinimizer_penalty_antitone hG hr hα₁ hα hubar_DF hu₁ hu₂
  have hpen_r : G.posTypeScaleNorm 1 (u₂ - ubar) ^ r ≤ G.posTypeScaleNorm 1 (u₁ - ubar) ^ r :=
    Real.rpow_le_rpow (G.posTypeScaleNorm_nonneg 1 _) hpen hr.le
  have hrpow : ‖F u₁ - fδ‖ ^ r ≤ ‖F u₂ - fδ‖ ^ r := by
    have : α₁ * G.posTypeScaleNorm 1 (u₂ - ubar) ^ r ≤
        α₁ * G.posTypeScaleNorm 1 (u₁ - ubar) ^ r :=
      mul_le_mul_of_nonneg_left hpen_r hα₁.le
    linarith
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr).mp hrpow

/-- Large-parameter convergence in the scale-one norm: as `α → ∞`, any family `u α` of
Tikhonov minimizers satisfies `G.posTypeScaleNorm 1 (u α - ubar) → 0`. -/
theorem tendsto_tikhonovMinimizer_posTypeScaleNorm_one_atTop {G : X →L[ℝ] X} {F : X → Y}
    {DF : Set X} {r : ℝ} {ubar : X} {fδ : Y} {u : ℝ → X}
    (hG : Function.Injective G) (hr : 0 < r) (hubar_DF : ubar ∈ DF)
    (hu : ∀ α > 0, IsTikhonovMinimizer G F DF r α ubar fδ (u α)) :
    Filter.Tendsto (fun α ↦ G.posTypeScaleNorm 1 (u α - ubar)) Filter.atTop (𝓝 0) := by
  have hbound : ∀ᶠ α in Filter.atTop,
      G.posTypeScaleNorm 1 (u α - ubar) ≤ (‖F ubar - fδ‖ ^ r / α) ^ r⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    have hle := (hu α hα).real_le_self hG hr hα hubar_DF
    have h1 : 0 ≤ ‖F (u α) - fδ‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    have hpen : G.posTypeScaleNorm 1 (u α - ubar) ^ r ≤ ‖F ubar - fδ‖ ^ r / α := by
      rw [le_div_iff₀ hα]
      linarith
    have heq : G.posTypeScaleNorm 1 (u α - ubar) =
        (G.posTypeScaleNorm 1 (u α - ubar) ^ r) ^ r⁻¹ := by
      rw [← Real.rpow_mul (G.posTypeScaleNorm_nonneg 1 _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _) hpen
      (inv_nonneg.mpr hr.le)
  have hlim : Filter.Tendsto (fun α : ℝ ↦ (‖F ubar - fδ‖ ^ r / α) ^ r⁻¹) Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun α : ℝ ↦ ‖F ubar - fδ‖ ^ r / α) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ r⁻¹) (𝓝 0) (𝓝 ((0 : ℝ) ^ r⁻¹)) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hr.le)).continuousAt.tendsto
    rw [Real.zero_rpow (inv_ne_zero hr.ne')] at hrpow
    exact hrpow.comp hdiv
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ G.posTypeScaleNorm_nonneg 1 _)
    hbound hlim

/-- Large-parameter convergence in the base norm: as `α → ∞`, any family `u α` of Tikhonov
minimizers satisfies `‖u α - ubar‖ → 0`. -/
theorem tendsto_tikhonovMinimizer_ubar_atTop {G : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {r : ℝ} {ubar : X} {fδ : Y} {u : ℝ → X}
    (hG : Function.Injective G) (hr : 0 < r) (hubar_DF : ubar ∈ DF)
    (hu : ∀ α > 0, IsTikhonovMinimizer G F DF r α ubar fδ (u α)) :
    Filter.Tendsto (fun α ↦ ‖u α - ubar‖) Filter.atTop (𝓝 0) := by
  have hscale := tendsto_tikhonovMinimizer_posTypeScaleNorm_one_atTop hG hr hubar_DF hu
  have hbound : ∀ᶠ α in Filter.atTop,
      ‖u α - ubar‖ ≤ ‖G‖ * G.posTypeScaleNorm 1 (u α - ubar) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact G.norm_le_opNorm_mul_posTypeScaleNorm_one ((hu α hα).sub_mem_range hG hr hα hubar_DF)
  have hlim : Filter.Tendsto (fun α ↦ ‖G‖ * G.posTypeScaleNorm 1 (u α - ubar))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul ‖G‖
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

end

section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Large-parameter limit of the misfit: under weak\*-to-weak sequential continuity of `F` on
`DF`, as `α → ∞` any family `u α` of Tikhonov minimizers satisfies
`‖F (u α) - fδ‖ → ‖F ubar - fδ‖`. -/
theorem tendsto_tikhonovMinimizer_misfit_atTop (eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z)
    {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X} {fδ : Y} {u : ℝ → X}
    (hG : Function.Injective G) (hF_cont : IsWeakStarToWeakSeqContOn eZ F DF)
    (hr : 0 < r) (hubar_DF : ubar ∈ DF)
    (hu : ∀ α > 0, IsTikhonovMinimizer G F DF r α ubar fδ (u α)) :
    Filter.Tendsto (fun α ↦ ‖F (u α) - fδ‖) Filter.atTop (𝓝 ‖F ubar - fδ‖) := by
  have hu_norm : Filter.Tendsto (fun α ↦ ‖u α - ubar‖) Filter.atTop (𝓝 0) :=
    tendsto_tikhonovMinimizer_ubar_atTop hG hr hubar_DF hu
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 ubar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hu_norm
  have hle : ∀ᶠ α in Filter.atTop, ‖F (u α) - fδ‖ ≤ ‖F ubar - fδ‖ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    have hreal := (hu α hα).real_le_self hG hr hα hubar_DF
    have hpen_nn : 0 ≤ α * G.posTypeScaleNorm 1 (u α - ubar) ^ r :=
      mul_nonneg hα.le (Real.rpow_nonneg (G.posTypeScaleNorm_nonneg 1 _) _)
    have hrpow : ‖F (u α) - fδ‖ ^ r ≤ ‖F ubar - fδ‖ ^ r := by linarith
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr).mp hrpow
  -- Use sequential characterization of convergence along `atTop : Filter ℝ`.
  rw [Filter.tendsto_iff_seq_tendsto]
  intro α hα_top
  have hF_seq_le : ∀ᶠ n in Filter.atTop, ‖F (u (α n)) - fδ‖ ≤ ‖F ubar - fδ‖ :=
    hα_top.eventually hle
  -- Prove `‖F (u (α n)) - fδ‖ → ‖F ubar - fδ‖` by checking `liminf ≥` and `limsup ≤`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ n in Filter.atTop, ε ≤ |‖F (u (α n)) - fδ‖ - ‖F ubar - fδ‖| := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hne⟩ := hnot N
    refine ⟨n, hnN, ?_⟩
    rw [Real.dist_eq] at hne
    exact hne
  have hev_both : ∀ᶠ n in Filter.atTop,
      0 < α n ∧ ‖F (u (α n)) - fδ‖ ≤ ‖F ubar - fδ‖ :=
    (hα_top.eventually (Filter.eventually_gt_atTop 0)).and hF_seq_le
  have hfreq_lt : ∃ᶠ n in Filter.atTop,
      0 < α n ∧ ‖F (u (α n)) - fδ‖ ≤ ‖F ubar - fδ‖ - ε := by
    refine (hfreq.and_eventually hev_both).mono fun n ⟨habs, hpos, hle_n⟩ ↦ ⟨hpos, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hle_n)] at habs
    linarith
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_lt
  have hsub_u : Filter.Tendsto (fun k ↦ u (α (φ k))) Filter.atTop (𝓝 ubar) :=
    hu_lim.comp (hα_top.comp hφ_mono.tendsto_atTop)
  have hsub_wstar : WeakStarTendsto eZ (fun k ↦ u (α (φ k))) ubar :=
    weakStarTendsto_of_tendsto hsub_u
  have hsub_DF : ∀ k, u (α (φ k)) ∈ DF := fun k ↦ (hu (α (φ k)) (hφ_prop k).1).1
  have hsub_weak : WeakTendsto (fun k ↦ F (u (α (φ k))) - fδ) (F ubar - fδ) :=
    weakTendsto_sub (hF_cont _ ubar hsub_DF hubar_DF hsub_wstar)
      (weakTendsto_of_tendsto tendsto_const_nhds)
  have hM_nn : 0 ≤ ‖F ubar - fδ‖ - ε :=
    le_trans (norm_nonneg _) (hφ_prop 0).2
  have hcontr : ‖F ubar - fδ‖ ≤ ‖F ubar - fδ‖ - ε :=
    norm_le_of_weakTendsto hM_nn hsub_weak (Filter.Eventually.of_forall fun k ↦ (hφ_prop k).2)
  linarith

end

end MonotonicityAndLargeAlpha

section UniquenessRemark

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y]

/-- **Uniqueness in `DF ∩ range G` under a local lower-bound condition**: if `Ga : X →L[ℝ] X`
is injective and `c_a * ‖Ga (u - u†)‖ ≤ ‖F u - f†‖` holds for every `u ∈ DF ∩ range G` with
`‖F u - f†‖ ≤ c₁` (`c_a, c₁ > 0`), then any solution `u ∈ DF ∩ range G` to `F u = f†` must
equal `u†`. -/
theorem eq_of_lower_bound_of_mem_range {G Ga : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {u_dag : X} {f_dag : Y} {c_a c₁ : ℝ}
    (hGa : Function.Injective Ga) (hca : 0 < c_a) (hc₁ : 0 < c₁)
    (hlower : ∀ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) →
      ‖F u - f_dag‖ ≤ c₁ → c_a * ‖Ga (u - u_dag)‖ ≤ ‖F u - f_dag‖)
    {u : X} (hu_DF : u ∈ DF) (hu_range : u ∈ LinearMap.range (G : X →ₗ[ℝ] X))
    (hFu : F u = f_dag) : u = u_dag := by
  have h0 : ‖F u - f_dag‖ = 0 := by rw [hFu, sub_self, norm_zero]
  have hle : c_a * ‖Ga (u - u_dag)‖ ≤ 0 := by
    have := hlower u hu_DF hu_range (by linarith)
    linarith
  have hnorm0 : ‖Ga (u - u_dag)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hca) (norm_nonneg _)
  have hGa0 : Ga (u - u_dag) = Ga 0 := by
    rw [map_zero]
    exact norm_eq_zero.mp hnorm0
  exact sub_eq_zero.mp (hGa hGa0)

/-- **Non-existence of solutions in `DF ∩ range G` when `u† ∉ range G`**: under the same local
lower-bound condition with injective `Ga`, if `u† ∉ range G`, then there is no
`u ∈ DF ∩ range G` satisfying `F u = f†`. -/
theorem not_exists_sol_of_lower_bound_of_not_mem_range {G Ga : X →L[ℝ] X} {F : X → Y} {DF : Set X}
    {u_dag : X} {f_dag : Y} {c_a c₁ : ℝ}
    (hGa : Function.Injective Ga) (hca : 0 < c_a) (hc₁ : 0 < c₁)
    (hlower : ∀ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) →
      ‖F u - f_dag‖ ≤ c₁ → c_a * ‖Ga (u - u_dag)‖ ≤ ‖F u - f_dag‖)
    (hu_dag_not : u_dag ∉ LinearMap.range (G : X →ₗ[ℝ] X)) :
    ¬ ∃ u ∈ DF, u ∈ LinearMap.range (G : X →ₗ[ℝ] X) ∧ F u = f_dag := by
  rintro ⟨u, hu_DF, hu_range, hFu⟩
  have heq : u = u_dag :=
    eq_of_lower_bound_of_mem_range hGa hca hc₁ hlower hu_DF hu_range hFu
  exact hu_dag_not (heq ▸ hu_range)

end UniquenessRemark

end Papers.arxiv_2305_00232
