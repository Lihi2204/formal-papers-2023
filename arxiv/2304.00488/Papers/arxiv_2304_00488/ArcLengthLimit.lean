module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v2),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.ArcLength

import PaperLib.Topology.UniformSpace.EquicontinuousClosure
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Diagonal Arzelà–Ascoli Extraction and Weak Derivative Convergence of Rescaled Mirror Flow

This module formalizes the subsequence-extraction and weak-derivative-convergence core of
Proposition 2 (`prop:rescaled_limit`, `Appendix/appendix.tex` §E) from Scott Pesme and Nicolas
Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v2`) under
standard Lean axioms:

1. **Diagonal Arzelà–Ascoli extraction (`RescaledSubseqLimit`, `exists_rescaledSubseqLimit`)**:
   from any sequence `α : ℕ → ℝ` with `α m → 0⁺`, there exist a strictly increasing subsequence
   `φ : ℕ → ℕ` and globally `1`-Lipschitz trajectories `(tHat, betaHat)` such that
   `(slowTime X y (α (φ k)), slowBeta X y (α (φ k))) → (tHat, betaHat)` uniformly on `[0, T]`
   for every `T ≥ 0`.
2. **Lipschitz regularity, monotonicity, and pointwise speed bounds
   (`RescaledSubseqLimit.sub_add_norm_sub_le`, `RescaledSubseqLimit.monotone_tHat`,
   `RescaledSubseqLimit.lipschitzWith_tHat`, `RescaledSubseqLimit.lipschitzWith_betaHat`,
   `deriv_tHat_add_norm_deriv_betaHat_le_one`)**: global `1`-Lipschitz continuity and
   `0 ≤ deriv tHat τ` with `deriv tHat τ + ‖deriv betaHat τ‖ ≤ 1` everywhere.
3. **Weak derivative convergence (`tendsto_integral_deriv_slowTime_mul`,
   `tendsto_integral_deriv_slowBeta_inner`)**: `(deriv (slowTime α_k), deriv (slowBeta α_k))`
   converges weak-`*` in `L^∞([0, T])` (and hence weakly in `L¹([0, T])`, against all integrable
   test functions on `[0, T]`) to `(deriv tHat, deriv betaHat)`.

## Main declarations

* `Papers.arxiv_2304_00488.RescaledSubseqLimit`
* `Papers.arxiv_2304_00488.exists_rescaledSubseqLimit`
* `Papers.arxiv_2304_00488.deriv_tHat_add_norm_deriv_betaHat_le_one`
* `Papers.arxiv_2304_00488.tendsto_integral_deriv_slowTime_mul`
* `Papers.arxiv_2304_00488.tendsto_integral_deriv_slowBeta_inner`

## Source correspondence

- `Appendix/appendix.tex` §E, Proposition 2 (`prop:rescaled_limit`, lines 526–567).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### 1. Subsequential Limit Specification and Diagonal Arzelà–Ascoli Extraction -/

/-- Extracted subsequence limit `(tHat, betaHat)` of the arc-length rescaled trajectories
`(slowTime X y (α m), slowBeta X y (α m))` along a strictly increasing index map `φ : ℕ → ℕ`
for a sequence `α : ℕ → ℝ` converging to `0` from the right. -/
structure RescaledSubseqLimit {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (φ : ℕ → ℕ)
    (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Initialization scale `α m → 0⁺` as `m → ∞`. -/
  tendsto_alpha : Tendsto α atTop (𝓝[>] 0)
  /-- Subsequence index map `φ` is strictly increasing. -/
  strictMono_phi : StrictMono φ
  /-- Vanishing of `tHat` on `(-∞, 0]`. -/
  tHat_nonpos : ∀ τ : ℝ, τ ≤ 0 → tHat τ = 0
  /-- Vanishing of `betaHat` on `(-∞, 0]`. -/
  betaHat_nonpos : ∀ τ : ℝ, τ ≤ 0 → betaHat τ = 0
  /-- Uniform convergence of `slowTime X y (α (φ k))` to `tHat` on `[0, T]` for every `T ≥ 0`. -/
  tendstoUniformlyOn_tHat :
    ∀ T ≥ (0 : ℝ),
      TendstoUniformlyOn (fun k τ ↦ slowTime X y (α (φ k)) τ) tHat atTop (Set.Icc 0 T)
  /-- Uniform convergence of `slowBeta X y (α (φ k))` to `betaHat` on `[0, T]` for every `T ≥ 0`. -/
  tendstoUniformlyOn_betaHat :
    ∀ T ≥ (0 : ℝ),
      TendstoUniformlyOn (fun k τ ↦ slowBeta X y (α (φ k)) τ) betaHat atTop (Set.Icc 0 T)

/-- Along any `RescaledSubseqLimit`, `α (φ k) → 0⁺` as `k → ∞`. -/
theorem RescaledSubseqLimit.tendsto_alpha_subseq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    Tendsto (fun k ↦ α (φ k)) atTop (𝓝[>] 0) :=
  hlim.tendsto_alpha.comp hlim.strictMono_phi.tendsto_atTop

/-- Along any `RescaledSubseqLimit`, `α (φ k) ∈ (0, 1)` eventually. -/
theorem RescaledSubseqLimit.eventually_alpha_mem_Ioo_one {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    ∀ᶠ k in atTop, α (φ k) ∈ Set.Ioo 0 1 :=
  hlim.tendsto_alpha_subseq.eventually (Ioo_mem_nhdsGT zero_lt_one)

/-- Initial value `tHat 0 = 0` for any `RescaledSubseqLimit`. -/
theorem RescaledSubseqLimit.tHat_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) : tHat 0 = 0 :=
  hlim.tHat_nonpos 0 le_rfl

/-- Initial value `betaHat 0 = 0` for any `RescaledSubseqLimit`. -/
theorem RescaledSubseqLimit.betaHat_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) : betaHat 0 = 0 :=
  hlim.betaHat_nonpos 0 le_rfl

/-- Pointwise convergence of `slowTime X y (α (φ k)) τ → tHat τ` for every `τ : ℝ`. -/
theorem RescaledSubseqLimit.tendsto_tHat_at {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (τ : ℝ) :
    Tendsto (fun k ↦ slowTime X y (α (φ k)) τ) atTop (𝓝 (tHat τ)) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [hlim.tHat_nonpos τ hτ]
    exact tendsto_const_nhds.congr fun k ↦ (slowTime_eq_zero_of_nonpos X y (α (φ k)) hτ).symm
  · exact (hlim.tendstoUniformlyOn_tHat τ hτ.le).tendsto_at ⟨hτ.le, le_rfl⟩

/-- Pointwise convergence of `slowBeta X y (α (φ k)) τ → betaHat τ` for every `τ : ℝ`. -/
theorem RescaledSubseqLimit.tendsto_betaHat_at {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (τ : ℝ) :
    Tendsto (fun k ↦ slowBeta X y (α (φ k)) τ) atTop (𝓝 (betaHat τ)) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [hlim.betaHat_nonpos τ hτ]
    exact tendsto_const_nhds.congr fun k ↦ (slowBeta_eq_zero_of_nonpos X y (α (φ k)) hτ).symm
  · exact (hlim.tendstoUniformlyOn_betaHat τ hτ.le).tendsto_at ⟨hτ.le, le_rfl⟩

private lemma arzela_step {d : ℕ} {F : ℕ → ℝ → ℝ × EuclideanSpace ℝ (Fin d)}
    (hlip : ∀ m, LipschitzWith 1 (fun τ ↦ (F m τ).1) ∧ LipschitzWith 1 (fun τ ↦ (F m τ).2))
    (hzero : ∀ m, F m 0 = (0, 0)) (N : ℕ) (ψ : ℕ → ℕ) :
    ∃ (g : Set.Icc (0 : ℝ) (N + 1) →ᵇ ℝ × EuclideanSpace ℝ (Fin d)) (ξ : ℕ → ℕ),
      StrictMono ξ ∧
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) (N + 1)) ↦ F (ψ (ξ k)) x) g atTop := by
  let K : Set ℝ := Set.Icc (0 : ℝ) (N + 1)
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc (-(N + 1 : ℝ)) (N + 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 1)
  have hK : IsCompact K := isCompact_Icc
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall 0 (N + 1))
  have hF_lip : ∀ k, LipschitzWith 1 (F (ψ k)) := fun k ↦ by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le
      (by simpa using (lipschitzWith_iff_dist_le_mul.1 (hlip (ψ k)).1) x y)
      (by simpa using (lipschitzWith_iff_dist_le_mul.1 (hlip (ψ k)).2) x y)
  have heq_glob : Equicontinuous (fun k ↦ F (ψ k)) := by
    intro x U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy k
    apply hεU
    have hd := (lipschitzWith_iff_dist_le_mul.1 (hF_lip k)) x y
    rw [NNReal.coe_one, one_mul] at hd
    exact hd.trans_lt (by simpa [dist_comm] using hy)
  have heq : EquicontinuousOn (fun k ↦ F (ψ k)) K := heq_glob.equicontinuousOn K
  have hmem : ∀ k, ∀ x ∈ K, F (ψ k) x ∈ Q := fun k x hx ↦ by
    have hd1 := (lipschitzWith_iff_dist_le_mul.1 (hlip (ψ k)).1) x 0
    have hd2 := (lipschitzWith_iff_dist_le_mul.1 (hlip (ψ k)).2) x 0
    have h0_1 : (F (ψ k) 0).1 = 0 := congrArg Prod.fst (hzero (ψ k))
    have h0_2 : (F (ψ k) 0).2 = 0 := congrArg Prod.snd (hzero (ψ k))
    rw [h0_1, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg hx.1] at hd1
    rw [h0_2, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
      abs_of_nonneg hx.1] at hd2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [(abs_le.1 (hd1.trans hx.2)).1]
    · exact (le_abs_self _).trans (hd1.trans hx.2)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hd2.trans hx.2
  exact EquicontinuousOn.exists_subseq_tendstoUniformly heq hK hQ hmem

private structure DiagChain (d : ℕ) (F : ℕ → ℝ → ℝ × EuclideanSpace ℝ (Fin d)) (N : ℕ) where
  ψ : ℕ → ℕ
  g : Set.Icc (0 : ℝ) (N + 1) →ᵇ ℝ × EuclideanSpace ℝ (Fin d)
  hmono : StrictMono ψ
  hunif : TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) (N + 1)) ↦ F (ψ k) x) g atTop

private noncomputable def buildDiagChain {d : ℕ} {F : ℕ → ℝ → ℝ × EuclideanSpace ℝ (Fin d)}
    (hlip : ∀ m, LipschitzWith 1 (fun τ ↦ (F m τ).1) ∧ LipschitzWith 1 (fun τ ↦ (F m τ).2))
    (hzero : ∀ m, F m 0 = (0, 0)) :
    ∀ N : ℕ, DiagChain d F N
  | 0 =>
    let hex := arzela_step hlip hzero 0 id
    let g₀ := Classical.choose hex
    let hrest := Classical.choose_spec hex
    let ξ₀ := Classical.choose hrest
    let hspec := Classical.choose_spec hrest
    ⟨ξ₀, g₀, hspec.1, hspec.2⟩
  | N + 1 =>
    let prev := buildDiagChain hlip hzero N
    let hex := arzela_step hlip hzero (N + 1) prev.ψ
    let g' := Classical.choose hex
    let hrest := Classical.choose_spec hex
    let ξ' := Classical.choose hrest
    let hspec := Classical.choose_spec hrest
    ⟨prev.ψ ∘ ξ', g', prev.hmono.comp hspec.1, hspec.2⟩

/-- Diagonal Arzelà–Ascoli extraction: for any sequence `α : ℕ → ℝ` converging to `0` from the
right, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and limit trajectories
`(tHat, betaHat)` satisfying `RescaledSubseqLimit X y α φ tHat betaHat`. -/
theorem exists_rescaledSubseqLimit {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)),
      RescaledSubseqLimit X y α φ tHat betaHat := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hα.eventually (Ioo_mem_nhdsGT zero_lt_one))
  let α' : ℕ → ℝ := fun m ↦ α (m + m₀)
  have hα'_ioo : ∀ m : ℕ, α' m ∈ Set.Ioo 0 1 := fun m ↦ hm₀ (m + m₀) (Nat.le_add_left m₀ m)
  let F : ℕ → ℝ → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun m τ ↦ (slowTime X y (α' m) τ, slowBeta X y (α' m) τ)
  have hlip : ∀ m, LipschitzWith 1 (fun τ ↦ (F m τ).1) ∧ LipschitzWith 1 (fun τ ↦ (F m τ).2) :=
    fun m ↦ ⟨lipschitzWith_slowTime X y (hα'_ioo m), lipschitzWith_slowBeta X y (hα'_ioo m)⟩
  have hzero : ∀ m, F m 0 = (0, 0) := fun m ↦ by simp [F]
  let C := buildDiagChain hlip hzero
  have hstep_sub : ∀ N m r : ℕ, ∃ s ≥ r, (C (N + m)).ψ r = (C N).ψ s := by
    intro N m
    induction m with
    | zero => intro r; exact ⟨r, le_rfl, rfl⟩
    | succ m ih =>
      intro r
      let hex := arzela_step hlip hzero (N + m + 1) (C (N + m)).ψ
      let ξ' := Classical.choose (Classical.choose_spec hex)
      have hξ_mono : StrictMono ξ' := (Classical.choose_spec (Classical.choose_spec hex)).1
      have hdef : (C (N + (m + 1))).ψ r = (C (N + m)).ψ (ξ' r) := rfl
      obtain ⟨s, hs_ge, hs_eq⟩ := ih (ξ' r)
      exact ⟨s, (hξ_mono.id_le r).trans hs_ge, hdef.trans hs_eq⟩
  let φ₀ : ℕ → ℕ := fun k ↦ (C k).ψ k
  have hφ₀_mono : StrictMono φ₀ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let hex := arzela_step hlip hzero (k + 1) (C k).ψ
    let ξ' := Classical.choose (Classical.choose_spec hex)
    have hξ_mono : StrictMono ξ' := (Classical.choose_spec (Classical.choose_spec hex)).1
    change (C k).ψ k < (C k).ψ (ξ' (k + 1))
    exact (C k).hmono ((Nat.lt_succ_self k).trans_le (hξ_mono.id_le (k + 1)))
  have hdiag_unif : ∀ N : ℕ,
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) (N + 1)) ↦ F (φ₀ k) x) (C N).g atTop := by
    intro N
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 (C N).hunif) ε hε)
    refine eventually_atTop.2 ⟨max N K₀, fun k hk ↦ ?_⟩
    intro x
    have hkN : N ≤ k := (le_max_left N K₀).trans hk
    have hkK : K₀ ≤ k := (le_max_right N K₀).trans hk
    have hk_eq : k = N + (k - N) := by omega
    obtain ⟨s, hs_ge, hs_eq⟩ := hstep_sub N (k - N) (N + (k - N))
    have hφ_eq : φ₀ k = (C N).ψ s := by
      change (C k).ψ k = (C N).ψ s
      rwa [hk_eq]
    rw [hφ_eq]
    exact hK₀ s (hkK.trans (hk_eq ▸ hs_ge)) x
  let limPair : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun τ ↦
    if h : 0 ≤ τ then
      (C (Nat.floor τ)).g ⟨τ, ⟨h, by exact_mod_cast (Nat.lt_floor_add_one τ).le⟩⟩
    else (0, 0)
  have hlim_agree : ∀ (N : ℕ) (x : Set.Icc (0 : ℝ) (N + 1)),
      limPair x.1 = (C N).g x := by
    intro N x
    have hx_nn : 0 ≤ x.1 := x.2.1
    let M := Nat.floor x.1
    let xM : Set.Icc (0 : ℝ) (M + 1) :=
      ⟨x.1, ⟨hx_nn, by dsimp [M]; exact_mod_cast (Nat.lt_floor_add_one x.1).le⟩⟩
    have ht1 : Tendsto (fun k ↦ F (φ₀ k) x.1) atTop (𝓝 ((C M).g xM)) :=
      (hdiag_unif M).tendsto_at xM
    have ht2 : Tendsto (fun k ↦ F (φ₀ k) x.1) atTop (𝓝 ((C N).g x)) :=
      (hdiag_unif N).tendsto_at x
    have heq := tendsto_nhds_unique ht1 ht2
    simpa only [limPair, hx_nn, ↓reduceDIte] using heq
  let φ : ℕ → ℕ := fun k ↦ φ₀ k + m₀
  let tHat : ℝ → ℝ := fun τ ↦ (limPair τ).1
  let betaHat : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ (limPair τ).2
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) m₀
  let x₀ : Set.Icc (0 : ℝ) ((0 : ℕ) + 1) := ⟨0, ⟨le_rfl, by positivity⟩⟩
  have hg0 : (C 0).g x₀ = (0, 0) := by
    have ht0 := (hdiag_unif 0).tendsto_at x₀
    have hconst : Tendsto (fun k ↦ F (φ₀ k) x₀) atTop (𝓝 (0, 0)) := by
      change Tendsto (fun k ↦ F (φ₀ k) 0) atTop (𝓝 (0, 0))
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht0 hconst
  have ht_np : ∀ τ : ℝ, τ ≤ 0 → tHat τ = 0 := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ with hlt | rfl
    · simp [tHat, limPair, not_le.2 hlt]
    · exact congrArg Prod.fst ((hlim_agree 0 x₀).trans hg0)
  have hb_np : ∀ τ : ℝ, τ ≤ 0 → betaHat τ = 0 := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ with hlt | rfl
    · simp [betaHat, limPair, not_le.2 hlt]
    · exact congrArg Prod.snd ((hlim_agree 0 x₀).trans hg0)
  have hunif_pair : ∀ T ≥ (0 : ℝ),
      TendstoUniformlyOn (fun k τ ↦ F (φ₀ k) τ) limPair atTop (Set.Icc 0 T) := by
    intro T hT
    let N := Nat.floor T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.1 (hdiag_unif N)) ε hε] with k hk τ hτ
    have hτN : τ ∈ Set.Icc (0 : ℝ) (N + 1) :=
      ⟨hτ.1, hτ.2.trans (by dsimp [N]; exact_mod_cast (Nat.lt_floor_add_one T).le)⟩
    have hag := hlim_agree N ⟨τ, hτN⟩
    rw [hag]
    exact hk ⟨τ, hτN⟩
  refine ⟨φ, tHat, betaHat, ⟨hα, hφ_mono, ht_np, hb_np, fun T hT ↦ ?_, fun T hT ↦ ?_⟩⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hunif_pair T hT)) ε hε] with k hk τ hτ
    exact (le_max_left _ _).trans_lt (hk τ hτ)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hunif_pair T hT)) ε hε] with k hk τ hτ
    exact (le_max_right _ _).trans_lt (hk τ hτ)

/-! ### 2. Lipschitz Regularity, Monotonicity, and Pointwise Speed Bounds of `(tHat, betaHat)` -/

/-- Joint increment bound `(tHat τ₂ - tHat τ₁) + ‖betaHat τ₂ - betaHat τ₁‖ ≤ τ₂ - τ₁` and
monotonicity `tHat τ₁ ≤ tHat τ₂` for `0 ≤ τ₁ ≤ τ₂`. -/
theorem RescaledSubseqLimit.sub_add_norm_sub_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    tHat τ₁ ≤ tHat τ₂ ∧
      (tHat τ₂ - tHat τ₁) + ‖betaHat τ₂ - betaHat τ₁‖ ≤ τ₂ - τ₁ := by
  have ht1 := hlim.tendsto_tHat_at τ₁
  have ht2 := hlim.tendsto_tHat_at τ₂
  have hb1 := hlim.tendsto_betaHat_at τ₁
  have hb2 := hlim.tendsto_betaHat_at τ₂
  have hmono : tHat τ₁ ≤ tHat τ₂ := by
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
    exact (strictMonoOn_slowTime X y hk).monotoneOn hτ₁ (hτ₁.trans hle) hle
  have hsum : (tHat τ₂ - tHat τ₁) + ‖betaHat τ₂ - betaHat τ₁‖ ≤ τ₂ - τ₁ := by
    refine le_of_tendsto ((ht2.sub ht1).add (hb2.sub hb1).norm) ?_
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
    exact slowTime_sub_add_norm_slowBeta_sub_le X y hk hτ₁ hle
  exact ⟨hmono, hsum⟩

/-- Monotonicity of `tHat` on all of `ℝ`. -/
theorem RescaledSubseqLimit.monotone_tHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) : Monotone tHat := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [hlim.tHat_nonpos a ha]
    rcases le_or_gt b 0 with hb | hb
    · rw [hlim.tHat_nonpos b hb]
    · have h0 := (hlim.sub_add_norm_sub_le le_rfl hb.le).1
      rwa [hlim.tHat_zero] at h0
  · exact (hlim.sub_add_norm_sub_le ha.le hab).1

/-- Global `1`-Lipschitz regularity of `tHat` on `ℝ`. -/
theorem RescaledSubseqLimit.lipschitzWith_tHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) : LipschitzWith 1 tHat := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [NNReal.coe_one, one_mul]
  refine le_of_tendsto ((hlim.tendsto_tHat_at a).dist (hlim.tendsto_tHat_at b)) ?_
  filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
  simpa using (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_slowTime X y hk)) a b

/-- Global `1`-Lipschitz regularity of `betaHat` on `ℝ`. -/
theorem RescaledSubseqLimit.lipschitzWith_betaHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) : LipschitzWith 1 betaHat := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [NNReal.coe_one, one_mul]
  refine le_of_tendsto ((hlim.tendsto_betaHat_at a).dist (hlim.tendsto_betaHat_at b)) ?_
  filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
  simpa using (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_slowBeta X y hk)) a b

/-- Pointwise speed bounds `0 ≤ deriv tHat τ` and `deriv tHat τ + ‖deriv betaHat τ‖ ≤ 1` for
every `τ : ℝ`. -/
theorem deriv_tHat_add_norm_deriv_betaHat_le_one {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (τ : ℝ) :
    0 ≤ deriv tHat τ ∧ deriv tHat τ + ‖deriv betaHat τ‖ ≤ 1 := by
  have hdt_nn : 0 ≤ deriv tHat τ := hlim.monotone_tHat.deriv_nonneg
  have hdt_le : deriv tHat τ ≤ 1 :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      norm_deriv_le_of_lipschitz (x₀ := τ) hlim.lipschitzWith_tHat)
  have hdb_le : ‖deriv betaHat τ‖ ≤ 1 :=
    norm_deriv_le_of_lipschitz (x₀ := τ) hlim.lipschitzWith_betaHat
  refine ⟨hdt_nn, ?_⟩
  rcases lt_or_ge τ 0 with hτ_neg | hτ_nn
  · have ht_ev : tHat =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hτ_neg] with s hs
      exact hlim.tHat_nonpos s hs.le
    have hb_ev : betaHat =ᶠ[𝓝 τ] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      filter_upwards [Iio_mem_nhds hτ_neg] with s hs
      exact hlim.betaHat_nonpos s hs.le
    rw [((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ht_ev).deriv,
      ((hasDerivAt_const τ (0 : EuclideanSpace ℝ (Fin d))).congr_of_eventuallyEq hb_ev).deriv,
      norm_zero, add_zero]
    exact zero_le_one
  · by_cases hdt : DifferentiableAt ℝ tHat τ
    · by_cases hdb : DifferentiableAt ℝ betaHat τ
      · have hsl_t := hdt.hasDerivAt.tendsto_slope_zero_right
        have hsl_b := hdb.hasDerivAt.tendsto_slope_zero_right
        have hlim_sum : Tendsto
            (fun h : ℝ ↦ h⁻¹ * (tHat (τ + h) - tHat τ) + ‖h⁻¹ • (betaHat (τ + h) - betaHat τ)‖)
            (𝓝[>] 0) (𝓝 (deriv tHat τ + ‖deriv betaHat τ‖)) := by
          simpa only [smul_eq_mul] using hsl_t.add hsl_b.norm
        refine le_of_tendsto hlim_sum ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_pos : 0 < h := hh
        have hinc := (hlim.sub_add_norm_sub_le hτ_nn (by linarith : τ ≤ τ + h)).2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh_pos.le), ← mul_add]
        calc h⁻¹ * ((tHat (τ + h) - tHat τ) + ‖betaHat (τ + h) - betaHat τ‖)
            ≤ h⁻¹ * ((τ + h) - τ) := mul_le_mul_of_nonneg_left hinc (inv_nonneg.2 hh_pos.le)
          _ = 1 := by rw [add_sub_cancel_left, inv_mul_cancel₀ hh_pos.ne']
      · rw [deriv_zero_of_not_differentiableAt hdb, norm_zero, add_zero]
        exact hdt_le
    · rw [deriv_zero_of_not_differentiableAt hdt, zero_add]
      exact hdb_le

/-! ### 3. Weak Derivative Convergence in `L¹([0, T])` and `L^∞([0, T])` -/

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert hi]; exact hfi.add his
    · simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hfi his, hsum]

private lemma abs_integral_deriv_mul_sub_sum_le {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M)
    {g ψ : ℝ → ℝ} (hg : LipschitzWith 1 g) (hψ : ContinuousOn ψ (Set.Icc 0 T)) {δ : ℝ}
    (hosc : ∀ j < M, ∀ s ∈ Set.Icc ((j : ℝ) / M * T) (((j + 1 : ℕ) : ℝ) / M * T),
      |ψ s - ψ ((j : ℝ) / M * T)| ≤ δ) :
    |(∫ s in (0 : ℝ)..T, deriv g s * ψ s) -
        ∑ j ∈ Finset.range M,
          (g (((j + 1 : ℕ) : ℝ) / M * T) - g ((j : ℝ) / M * T)) * ψ ((j : ℝ) / M * T)| ≤
      T * δ := by
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / M * T
  have ha0 : a 0 = 0 := by simp [a]
  have haM : a M = T := by
    dsimp [a]; field_simp [(Nat.cast_pos.2 hM).ne']
  have ha_le : ∀ j, a j ≤ a (j + 1) := fun j ↦ by
    dsimp [a]; push_cast
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) hT.le
  have ha_mem : ∀ j ≤ M, a j ∈ Set.Icc 0 T := fun j hj ↦ by
    refine ⟨by dsimp [a]; positivity, ?_⟩
    calc a j = (j : ℝ) / M * T := rfl
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right
          ((div_le_one (Nat.cast_pos.2 hM)).2 (by exact_mod_cast hj)) hT.le
      _ = T := one_mul T
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    (hg.lipschitzOnWith (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
  have hdg_int : IntervalIntegrable (deriv g) volume 0 T :=
    hg_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hprod_int : IntervalIntegrable (fun s ↦ deriv g s * ψ s) volume 0 T := by
    have hswap : (fun s ↦ deriv g s * ψ s) = fun s ↦ ψ s * deriv g s :=
      funext fun s ↦ mul_comm _ _
    rw [hswap]
    exact hdg_int.continuousOn_mul (by rwa [Set.uIcc_of_le hT.le])
  have hsub_int : ∀ k < M, IntervalIntegrable (fun s ↦ deriv g s * ψ s) volume (a k) (a (k + 1)) :=
    fun k hk ↦ hprod_int.mono_set (by
      rw [Set.uIcc_of_le (ha_le k), Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2)
  have hsum_split : ∫ s in (0 : ℝ)..T, deriv g s * ψ s =
      ∑ j ∈ Finset.range M, ∫ s in (a j)..(a (j + 1)), deriv g s * ψ s := by
    rw [← ha0, ← haM, ← intervalIntegral.sum_integral_adjacent_intervals hsub_int]
  rw [hsum_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range M,
      |(∫ s in (a j)..(a (j + 1)), deriv g s * ψ s) -
          (g (a (j + 1)) - g (a j)) * ψ (a j)| ≤ (a (j + 1) - a j) * δ := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.1 hj
    have hg_ac_j : AbsolutelyContinuousOnInterval g (a j) (a (j + 1)) :=
      (hg.lipschitzOnWith (s := Set.uIcc (a j) (a (j + 1)))).absolutelyContinuousOnInterval
    have hftc_j : ∫ s in (a j)..(a (j + 1)), deriv g s = g (a (j + 1)) - g (a j) :=
      hg_ac_j.integral_deriv_eq_sub_of_finiteDimensional
    have hdg_j : IntervalIntegrable (deriv g) volume (a j) (a (j + 1)) :=
      hg_ac_j.intervalIntegrable_deriv_of_finiteDimensional
    have hconst_j : (g (a (j + 1)) - g (a j)) * ψ (a j) =
        ∫ s in (a j)..(a (j + 1)), deriv g s * ψ (a j) := by
      rw [intervalIntegral.integral_mul_const, hftc_j]
    rw [hconst_j, ← intervalIntegral.integral_sub (hsub_int j hj_lt) (hdg_j.mul_const (ψ (a j)))]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ)
      (a := a j) (b := a (j + 1))
      (f := fun s ↦ deriv g s * ψ s - deriv g s * ψ (a j)) fun s hs ↦ by
        rw [Set.uIoc_of_le (ha_le j)] at hs
        have hs_icc : s ∈ Set.Icc (a j) (a (j + 1)) := Set.Ioc_subset_Icc_self hs
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hd_le : |deriv g s| ≤ 1 := by
          simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := s) hg
        calc |deriv g s| * |ψ s - ψ (a j)|
            ≤ 1 * δ := mul_le_mul hd_le (hosc j hj_lt s hs_icc) (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (ha_le j)), mul_comm δ] using hnorm_le
  calc |∑ j ∈ Finset.range M,
          ((∫ s in (a j)..(a (j + 1)), deriv g s * ψ s) - (g (a (j + 1)) - g (a j)) * ψ (a j))|
      ≤ ∑ j ∈ Finset.range M,
          |(∫ s in (a j)..(a (j + 1)), deriv g s * ψ s) - (g (a (j + 1)) - g (a j)) * ψ (a j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range M, (a (j + 1) - a j) * δ := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range M, (a (j + 1) - a j)) * δ := (Finset.sum_mul _ _ _).symm
    _ = (a M - a 0) * δ := by rw [Finset.sum_range_sub (fun j ↦ a j) M]
    _ = T * δ := by rw [haM, ha0, sub_zero]

private lemma tendsto_integral_deriv_mul_of_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hlip_seq : ∀ᶠ k in atTop, LipschitzWith 1 (fseq k))
    (hlip_f : LipschitzWith 1 f)
    (hunif : TendstoUniformlyOn fseq f atTop (Set.Icc 0 T))
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, deriv (fseq k) s * ψ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, deriv f s * ψ s)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (4 * (T + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have huc : UniformContinuousOn ψ (Set.Icc 0 T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hψ
    obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.1 huc η hη_pos
    let M : ℕ := Nat.ceil (T / r) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hmesh_lt : T / M < r := by
      have h1 : T / r < M := by
        dsimp [M]; push_cast
        exact (Nat.le_ceil (T / r)).trans_lt (lt_add_one _)
      have h1' : T < M * r := (div_lt_iff₀ hr_pos).1 h1
      exact (div_lt_iff₀ (Nat.cast_pos.2 hM_pos)).2 (by linarith)
    have hosc : ∀ j < M, ∀ s ∈ Set.Icc ((j : ℝ) / M * T) (((j + 1 : ℕ) : ℝ) / M * T),
        |ψ s - ψ ((j : ℝ) / M * T)| ≤ η := by
      intro j hj s hs
      have ha_mem : (j : ℝ) / M * T ∈ Set.Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        calc (j : ℝ) / M * T ≤ 1 * T :=
              mul_le_mul_of_nonneg_right
                ((div_le_one (Nat.cast_pos.2 hM_pos)).2 (by exact_mod_cast hj.le)) hT_pos.le
          _ = T := one_mul T
      have hb_le : ((j + 1 : ℕ) : ℝ) / M * T ≤ T := by
        calc ((j + 1 : ℕ) : ℝ) / M * T ≤ 1 * T :=
              mul_le_mul_of_nonneg_right
                ((div_le_one (Nat.cast_pos.2 hM_pos)).2 (by exact_mod_cast hj)) hT_pos.le
          _ = T := one_mul T
      have hs_mem : s ∈ Set.Icc 0 T := ⟨ha_mem.1.trans hs.1, hs.2.trans hb_le⟩
      have hdist_lt : dist s ((j : ℝ) / M * T) < r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
        have hlen : ((j + 1 : ℕ) : ℝ) / M * T - (j : ℝ) / M * T = T / M := by
          push_cast; field_simp [(Nat.cast_pos.2 hM_pos).ne']; ring
        linarith [hs.2]
      exact (hr s hs_mem _ ha_mem hdist_lt).le
    let S_fn : (ℝ → ℝ) → ℝ := fun g ↦
      ∑ j ∈ Finset.range M,
        (g (((j + 1 : ℕ) : ℝ) / M * T) - g ((j : ℝ) / M * T)) * ψ ((j : ℝ) / M * T)
    have hS_lim : Tendsto (fun k ↦ S_fn (fseq k)) atTop (𝓝 (S_fn f)) := by
      refine tendsto_sum_finset (Finset.range M) fun j hj ↦ ?_
      have hj_lt : j < M := Finset.mem_range.1 hj
      have ha_mem : (j : ℝ) / M * T ∈ Set.Icc 0 T :=
        ⟨by positivity, (mul_le_mul_of_nonneg_right
          ((div_le_one (Nat.cast_pos.2 hM_pos)).2 (by exact_mod_cast hj_lt.le)) hT_pos.le).trans_eq
          (one_mul T)⟩
      have hb_mem : ((j + 1 : ℕ) : ℝ) / M * T ∈ Set.Icc 0 T :=
        ⟨by positivity, (mul_le_mul_of_nonneg_right
          ((div_le_one (Nat.cast_pos.2 hM_pos)).2 (by exact_mod_cast hj_lt)) hT_pos.le).trans_eq
          (one_mul T)⟩
      exact ((hunif.tendsto_at hb_mem).sub (hunif.tendsto_at ha_mem)).mul_const _
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlip_seq
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hS_lim (ε / 2) (half_pos hε)
    have hTη : T * η < ε / 4 := by
      dsimp [η]
      have h1 : T < T + 1 := lt_add_one T
      have hpos : 0 < 4 * (T + 1) := by positivity
      calc T * (ε / (4 * (T + 1))) = ε * T / (4 * (T + 1)) := by ring
        _ < ε * (T + 1) / (4 * (T + 1)) := by gcongr
        _ = ε / 4 := by field_simp [(by positivity : (T + 1) ≠ 0)]
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have herr_k := abs_integral_deriv_mul_sub_sum_le hT_pos hM_pos
      (hK₁ k ((le_max_left K₁ K₂).trans hk)) hψ hosc
    have herr_f := abs_integral_deriv_mul_sub_sum_le hT_pos hM_pos hlip_f hψ hosc
    have hmid := hK₂ k ((le_max_right K₁ K₂).trans hk)
    rw [Real.dist_eq] at hmid ⊢
    linarith [abs_sub_le (∫ s in (0 : ℝ)..T, deriv (fseq k) s * ψ s) (S_fn (fseq k))
        (∫ s in (0 : ℝ)..T, deriv f s * ψ s),
      abs_sub_le (S_fn (fseq k)) (S_fn f) (∫ s in (0 : ℝ)..T, deriv f s * ψ s),
      abs_sub_comm (∫ s in (0 : ℝ)..T, deriv f s * ψ s) (S_fn f)]

private lemma tendsto_integral_deriv_mul_of_integrableOn {T : ℝ} (hT : 0 ≤ T)
    {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hlip_seq : ∀ᶠ k in atTop, LipschitzWith 1 (fseq k))
    (hlip_f : LipschitzWith 1 f)
    (hunif : TendstoUniformlyOn fseq f atTop (Set.Icc 0 T))
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Icc 0 T)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, deriv (fseq k) s * ψ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, deriv f s * ψ s)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let ψ_ext : ℝ → ℝ := (Set.Icc 0 T).indicator ψ
    have hψ_ext_int : Integrable ψ_ext volume :=
      (integrable_indicator_iff measurableSet_Icc).2 hψ
    have hψ_lp : MemLp ψ_ext 1 volume := memLp_one_iff_integrable.2 hψ_ext_int
    obtain ⟨g, hg_err, hg_lp⟩ := hψ_lp.exists_boundedContinuous_eLpNorm_sub_le
      (by simp : (1 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 4)).ne'
    have hdiff_int : Integrable (ψ_ext - (g : ℝ → ℝ)) volume :=
      hψ_ext_int.sub (memLp_one_iff_integrable.1 hg_lp)
    have hg_int_err : ∫ s in Set.Ioc 0 T, |ψ s - g s| ≤ ε / 4 := by
      have hglobal : ∫ s : ℝ, ‖(ψ_ext - (g : ℝ → ℝ)) s‖ ≤ ε / 4 := by
        have h1 := MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hdiff_int
        rw [← eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans_le hg_err)
      have hle_ind : ∫ s in Set.Ioc 0 T, |ψ s - g s| ≤ ∫ s : ℝ, ‖(ψ_ext - (g : ℝ → ℝ)) s‖ := by
        have hcongr : ∫ s in Set.Ioc 0 T, |ψ s - g s| =
            ∫ s in Set.Ioc 0 T, ‖(ψ_ext - (g : ℝ → ℝ)) s‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_icc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hs
          simp [ψ_ext, hs_icc, Real.norm_eq_abs]
        rw [hcongr]
        exact setIntegral_le_integral hdiff_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      exact hle_ind.trans hglobal
    have herr_lip : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
        |(∫ s in (0 : ℝ)..T, deriv h s * ψ s) - (∫ s in (0 : ℝ)..T, deriv h s * g s)| ≤
          ε / 4 := by
      intro h hh
      have hh_ac : AbsolutelyContinuousOnInterval h 0 T :=
        (hh.lipschitzOnWith (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
      have hdh_int : IntervalIntegrable (deriv h) volume 0 T :=
        hh_ac.intervalIntegrable_deriv_of_finiteDimensional
      have hi_g : IntervalIntegrable (fun s ↦ deriv h s * g s) volume 0 T := by
        have hswap : (fun s ↦ deriv h s * g s) = fun s ↦ g s * deriv h s :=
          funext fun s ↦ mul_comm _ _
        rw [hswap]
        exact hdh_int.continuousOn_mul g.continuous.continuousOn
      have hi_psi : IntervalIntegrable (fun s ↦ deriv h s * ψ s) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le]
        have hψ_ioc : IntegrableOn ψ (Set.Ioc 0 T) := hψ.mono_set Set.Ioc_subset_Icc_self
        refine hψ_ioc.norm.mono'
          (hh_ac.integrableOn_deriv_Ioc.aestronglyMeasurable.mul hψ_ioc.aestronglyMeasurable) ?_
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hd1 : |deriv h s| ≤ 1 := by
          simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := s) hh
        exact (mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)).trans_eq (one_mul _)
      rw [← intervalIntegral.integral_sub hi_psi hi_g,
        intervalIntegral.integral_of_le hT_pos.le]
      have hsub_icc : IntegrableOn (fun s ↦ |ψ s - g s|) (Set.Icc 0 T) := by
        rw [IntegrableOn]
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (hψ.sub g.continuous.continuousOn.integrableOn_Icc).norm
      have hsub_int : IntegrableOn (fun s ↦ |ψ s - g s|) (Set.Ioc 0 T) :=
        hsub_icc.mono_set Set.Ioc_subset_Icc_self
      have hmono_int : |∫ s in Set.Ioc 0 T, (deriv h s * ψ s - deriv h s * g s)| ≤
          ∫ s in Set.Ioc 0 T, |ψ s - g s| := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono_ae ((hi_psi.sub hi_g).1.norm) hsub_int ?_)
        refine Eventually.of_forall fun s ↦ ?_
        dsimp only
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hd1 : |deriv h s| ≤ 1 := by
          simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := s) hh
        exact (mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)).trans_eq (one_mul _)
      exact hmono_int.trans hg_int_err
    have hcont_lim := tendsto_integral_deriv_mul_of_continuousOn hT hlip_seq hlip_f hunif
      g.continuous.continuousOn
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlip_seq
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hcont_lim (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have he1 := herr_lip (fseq k) (hK₁ k ((le_max_left K₁ K₂).trans hk))
    have he2 := herr_lip f hlip_f
    have hm := hK₂ k ((le_max_right K₁ K₂).trans hk)
    rw [Real.dist_eq] at hm ⊢
    linarith [abs_sub_le (∫ s in (0 : ℝ)..T, deriv (fseq k) s * ψ s)
        (∫ s in (0 : ℝ)..T, deriv (fseq k) s * g s)
        (∫ s in (0 : ℝ)..T, deriv f s * ψ s),
      abs_sub_le (∫ s in (0 : ℝ)..T, deriv (fseq k) s * g s)
        (∫ s in (0 : ℝ)..T, deriv f s * g s)
        (∫ s in (0 : ℝ)..T, deriv f s * ψ s),
      abs_sub_comm (∫ s in (0 : ℝ)..T, deriv f s * ψ s)
        (∫ s in (0 : ℝ)..T, deriv f s * g s)]

/-- Weak-`*` `L^∞([0, T])` (and hence weak `L¹([0, T])`) convergence of `deriv (slowTime α_k)` to
`deriv tHat` against any integrable scalar test function `ψ` on `[0, T]`. -/
theorem tendsto_integral_deriv_slowTime_mul {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {T : ℝ} (hT : 0 ≤ T)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Icc 0 T)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, deriv (slowTime X y (α (φ k))) s * ψ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, deriv tHat s * ψ s)) :=
  tendsto_integral_deriv_mul_of_integrableOn hT
    (hlim.eventually_alpha_mem_Ioo_one.mono fun _ hk ↦ lipschitzWith_slowTime X y hk)
    hlim.lipschitzWith_tHat (hlim.tendstoUniformlyOn_tHat T hT) hψ

/-- Weak-`*` `L^∞([0, T])` (and hence weak `L¹([0, T])`) convergence of `deriv (slowBeta α_k)` to
`deriv betaHat` against any integrable vector test function `Ψ` on `[0, T]`. -/
theorem tendsto_integral_deriv_slowBeta_inner {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin d)} (hΨ : IntegrableOn Ψ (Set.Icc 0 T)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, ⟪deriv (slowBeta X y (α (φ k))) s, Ψ s⟫_ℝ) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, ⟪deriv betaHat s, Ψ s⟫_ℝ)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · have hcoord_lip : ∀ (g : ℝ → EuclideanSpace ℝ (Fin d)), LipschitzWith 1 g →
        ∀ j : Fin d, LipschitzWith 1 (fun u ↦ g u j) := fun g hg j ↦ by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← PiLp.sub_apply, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (g a - g b) j).trans
        (by simpa [dist_eq_norm] using (lipschitzWith_iff_dist_le_mul.1 hg) a b)
    have hcoord_deriv : ∀ (g : ℝ → EuclideanSpace ℝ (Fin d)), LipschitzWith 1 g →
        ∀ i : Fin d, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
          (deriv g s) i = deriv (fun u ↦ g u i) s := by
      intro g hg i
      have hae_all : ∀ᵐ s : ℝ, ∀ j : Fin d,
          s ∈ Set.uIcc 0 T → DifferentiableAt ℝ (fun u ↦ g u j) s :=
        ae_all_iff.2 fun j ↦
          ((hcoord_lip g hg j).lipschitzOnWith
            (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval.ae_differentiableAt
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae_all] with s hs hs_ioc
      have hmem : s ∈ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le hT_pos.le]; exact Set.Ioc_subset_Icc_self hs_ioc
      have hd_g : HasDerivAt g (WithLp.toLp 2 fun j ↦ deriv (fun u ↦ g u j) s) s :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_pi.2 fun j ↦ (hs j hmem).hasDerivAt)
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hd_g.deriv
    have hsplit_int : ∀ (g : ℝ → EuclideanSpace ℝ (Fin d)), LipschitzWith 1 g →
        (∫ s in (0 : ℝ)..T, ⟪deriv g s, Ψ s⟫_ℝ) =
          ∑ i : Fin d, ∫ s in (0 : ℝ)..T, deriv (fun u ↦ g u i) s * Ψ s i := by
      intro g hg
      have hterm_int : ∀ i : Fin d,
          IntervalIntegrable (fun s ↦ (deriv g s) i * Ψ s i) volume 0 T := fun i ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le]
        let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
        have hΨi_icc : IntegrableOn (fun s ↦ Ψ s i) (Set.Icc 0 T) := proj.integrable_comp hΨ
        have hΨi : IntegrableOn (fun s ↦ Ψ s i) (Set.Ioc 0 T) :=
          hΨi_icc.mono_set Set.Ioc_subset_Icc_self
        have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
          (hg.lipschitzOnWith (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
        have hdgi_m : AEStronglyMeasurable (fun s ↦ (deriv g s) i)
            (volume.restrict (Set.Ioc 0 T)) :=
          proj.continuous.comp_aestronglyMeasurable
            hg_ac.integrableOn_deriv_Ioc.aestronglyMeasurable
        refine hΨi.norm.mono' (hdgi_m.mul hΨi.aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hd1 : |(deriv g s) i| ≤ 1 := by
          have hle_n : |(deriv g s) i| ≤ ‖deriv g s‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv g s) i
          exact hle_n.trans (norm_deriv_le_of_lipschitz (x₀ := s) hg)
        exact (mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)).trans_eq (one_mul _)
      have hinner_eq : (fun s ↦ ⟪deriv g s, Ψ s⟫_ℝ) =
          fun s ↦ ∑ i : Fin d, (deriv g s) i * Ψ s i := by
        ext s; rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [hinner_eq, (intervalIntegral_sum_finset Finset.univ fun i _ ↦ hterm_int i).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      refine integral_congr_ae ?_
      filter_upwards [hcoord_deriv g hg i] with s hs
      rw [hs]
    have hsum_lim : Tendsto
        (fun k ↦ ∑ i : Fin d,
          ∫ s in (0 : ℝ)..T, deriv (fun u ↦ slowBeta X y (α (φ k)) u i) s * Ψ s i)
        atTop
        (𝓝 (∑ i : Fin d, ∫ s in (0 : ℝ)..T, deriv (fun u ↦ betaHat u i) s * Ψ s i)) := by
      refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
      let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      have hΨi : IntegrableOn (fun s ↦ Ψ s i) (Set.Icc 0 T) := proj.integrable_comp hΨ
      have hunif_i : TendstoUniformlyOn (fun k u ↦ slowBeta X y (α (φ k)) u i)
          (fun u ↦ betaHat u i) atTop (Set.Icc 0 T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformlyOn_iff.1
          (hlim.tendstoUniformlyOn_betaHat T hT)) ε hε] with k hk u hu
        rw [Real.dist_eq, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans_lt (by simpa [dist_eq_norm] using hk u hu)
      exact tendsto_integral_deriv_mul_of_integrableOn hT
        (hlim.eventually_alpha_mem_Ioo_one.mono fun _ hk ↦
          hcoord_lip _ (lipschitzWith_slowBeta X y hk) i)
        (hcoord_lip _ hlim.lipschitzWith_betaHat i) hunif_i hΨi
    rw [← hsplit_int betaHat hlim.lipschitzWith_betaHat] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
    exact (hsplit_int (slowBeta X y (α (φ k))) (lipschitzWith_slowBeta X y hk)).symm

end Papers.arxiv_2304_00488
