module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Papers.arxiv_2306_15126.PlanarBridgeInvariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Planar Multi-Equilibria Flows (Example 1 and Remark 2) and Global Koopman Eigenfunctions

Constructs the induced `C^∞` planar dynamical systems `planarMultiEquilibriaFlow` (`l ≥ 2`
isolated equilibria) and `planarTwoEquilibriaFlow` (Example 1, `\label{first_example}`), proves
their exact equilibrium sets and isolation, and constructs the 3-dimensional space of globally
defined `C^∞` Koopman eigenfunctions (`bridge.tex` lines 319–322).

## Main declarations

- `Papers.«arxiv-2306.15126».planarMultiEquilibriaFlow`
- `Papers.«arxiv-2306.15126».isSmoothFlow_planarMultiEquilibriaFlow`
- `Papers.«arxiv-2306.15126».isLinearizingEmbeddingIn_planarMultiEquilibriaFlow`
- `Papers.«arxiv-2306.15126».isLinearizingEmbedding_planarMultiEquilibriaFlow`
- `Papers.«arxiv-2306.15126».planarMultiEquilibriaFlow_fixed_iff`
- `Papers.«arxiv-2306.15126».isolated_fixed_planarMultiEquilibriaFlow`
- `Papers.«arxiv-2306.15126».planarTwoEquilibriaFlow`
- `Papers.«arxiv-2306.15126».planarTwoEquilibriaFlow_fixed_iff`
- `Papers.«arxiv-2306.15126».koopmanEigenfunctions_planarTwoEquilibriaFlow`
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Planar multi-equilibria flows and Example 1 (`\label{first_example}`) -/

section PlanarMultiEquilibria

/-- The smooth planar dynamical system on `Fin 2 → ℝ` with `l ≥ 2` isolated equilibria induced by
`bridgeEmbed l` inside `(ℝ^3, linearFlow saddleCenterGen3)` (Example 1 for `l = 2` and Remark 2
for general `l ≥ 2`). -/
noncomputable def planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) : _root_.Flow ℝ (Fin 2 → ℝ) :=
  pullbackLinearFlow (isClosedEmbedding_bridgeEmbed hl).isEmbedding saddleCenterGen3
    (range_bridgeEmbed_invariant hl)

theorem bridgeEmbed_equivariant_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) (t : ℝ)
    (u : Fin 2 → ℝ) :
    linearFlow saddleCenterGen3 t (bridgeEmbed l u) =
      bridgeEmbed l (planarMultiEquilibriaFlow hl t u) :=
  pullbackLinearFlow_equivariant (isClosedEmbedding_bridgeEmbed hl).isEmbedding saddleCenterGen3
    (range_bridgeEmbed_invariant hl) t u

/-- `planarMultiEquilibriaFlow hl` is a `C^∞` flow on `Fin 2 → ℝ`. -/
theorem isSmoothFlow_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) :
    IsSmoothFlow 𝓘(ℝ, Fin 2 → ℝ) (planarMultiEquilibriaFlow hl) :=
  isSmoothFlow_pullback_of_embedding (isSmoothEmbedding_bridgeEmbed hl) saddleCenterGen3
    (range_bridgeEmbed_invariant hl)

/-- `bridgeEmbed l` is a linearizing embedding of `planarMultiEquilibriaFlow hl` into
`(Fin 3 → ℝ, linearFlow saddleCenterGen3)`. -/
theorem isLinearizingEmbeddingIn_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) :
    IsLinearizingEmbeddingIn 𝓘(ℝ, Fin 2 → ℝ) (planarMultiEquilibriaFlow hl)
      saddleCenterGen3 (bridgeEmbed l) :=
  ⟨isSmoothEmbedding_bridgeEmbed hl, bridgeEmbed_equivariant_planarMultiEquilibriaFlow hl⟩

theorem isLinearizingEmbedding_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) :
    IsLinearizingEmbedding 𝓘(ℝ, Fin 2 → ℝ) (planarMultiEquilibriaFlow hl) (bridgeEmbed l) :=
  ⟨saddleCenterGen3, isLinearizingEmbeddingIn_planarMultiEquilibriaFlow hl⟩

/-- Exact characterization of equilibria of `planarMultiEquilibriaFlow hl`: `u` is a fixed point
if and only if `u = bridgeEquilibriumParam j = (2j - 1, 0)` for some `j < l`. -/
theorem planarMultiEquilibriaFlow_fixed_iff {l : ℕ} (hl : 2 ≤ l) (u : Fin 2 → ℝ) :
    (∀ t : ℝ, planarMultiEquilibriaFlow hl t u = u) ↔
      ∃ j < l, u = bridgeEquilibriumParam j := by
  constructor
  · intro hfix
    have hfix3 : ∀ t : ℝ, linearFlow saddleCenterGen3 t (bridgeEmbed l u) = bridgeEmbed l u := by
      intro t
      rw [bridgeEmbed_equivariant_planarMultiEquilibriaFlow hl t u, hfix t]
    rw [saddleCenter_fixed_iff] at hfix3
    obtain ⟨hx0, hy0⟩ := hfix3
    have hu1 : u 1 = 0 := hy0
    have hsqrt_ne : Real.sqrt (u 1 ^ 2 + 1 / 2) ≠ 0 := by positivity
    have hwave0 : bridgeWave l (u 0) = 0 := by
      rw [bridgeEmbed_apply_zero] at hx0
      exact (mul_eq_zero.mp hx0).resolve_right hsqrt_ne
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
    have hu0_lo : -1 ≤ u 0 := by
      by_contra hlt
      push Not at hlt
      have := bridgeWave_pos_of_lt_neg_one hl hlt
      linarith
    have hu0_hi : u 0 ≤ 2 * (l : ℝ) - 3 := by
      by_contra hgt
      push Not at hgt
      have hpos := bridgeWave_right_pos_of_gt hl hgt
      have hprod_zero : ((-1 : ℝ) ^ l) * bridgeWave l (u 0) = 0 := by rw [hwave0, mul_zero]
      linarith
    rw [bridgeWave_eq_neg_cos hl hu0_lo hu0_hi, neg_eq_zero, Real.cos_eq_zero_iff] at hwave0
    obtain ⟨k, hk⟩ := hwave0
    have hpi_ne : (Real.pi / 2) ≠ 0 := by positivity
    have hu0_eq : u 0 = 2 * (k : ℝ) + 1 := by
      have hmul : (Real.pi / 2) * u 0 = (Real.pi / 2) * (2 * (k : ℝ) + 1) := by linarith
      exact mul_left_cancel₀ hpi_ne hmul
    have hk_ge : (-1 : ℤ) ≤ k := by
      by_contra hlt
      have hk_le : k ≤ -2 := by omega
      have hk_r : (k : ℝ) ≤ -2 := by exact_mod_cast hk_le
      have h2k : 2 * (k : ℝ) + 1 ≤ -3 := by linarith
      linarith
    lift k + 1 to ℕ using (by omega : 0 ≤ k + 1) with j hj_eq
    have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by
      have h1 : (j : ℝ) = ((k + 1 : ℤ) : ℝ) := by exact_mod_cast hj_eq
      rw [h1]
      push_cast
      ring
    have hj_lt : j < l := by
      have h1 : 2 * (k : ℝ) + 1 ≤ 2 * (l : ℝ) - 3 := hu0_eq ▸ hu0_hi
      have h2 : (j : ℝ) < (l : ℝ) := by linarith
      exact Nat.cast_lt.mp h2
    refine ⟨j, hj_lt, ?_⟩
    ext i
    fin_cases i
    · change u 0 = bridgeEquilibriumParam j 0
      rw [bridgeEquilibriumParam_def]
      simp only [Matrix.cons_val_zero]
      linarith
    · rw [bridgeEquilibriumParam_def]
      simp [hu1]
  · rintro ⟨j, hj, rfl⟩ t
    apply bridgeEmbed_injective hl
    rw [← bridgeEmbed_equivariant_planarMultiEquilibriaFlow hl t,
      bridgeEmbed_bridgeEquilibriumParam hl hj]
    exact (saddleCenter_fixed_iff _).mpr ⟨rfl, rfl⟩ t

/-- Every equilibrium of `planarMultiEquilibriaFlow hl` is isolated (with separating radius `2`). -/
theorem isolated_fixed_planarMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) {u₀ : Fin 2 → ℝ}
    (hfix : ∀ t : ℝ, planarMultiEquilibriaFlow hl t u₀ = u₀) :
    ∃ U ∈ 𝓝 u₀, ∀ u ∈ U, (∀ t : ℝ, planarMultiEquilibriaFlow hl t u = u) → u = u₀ := by
  obtain ⟨j₀, hj₀, rfl⟩ := (planarMultiEquilibriaFlow_fixed_iff hl u₀).mp hfix
  refine ⟨Metric.ball (bridgeEquilibriumParam j₀) 2, Metric.ball_mem_nhds _ zero_lt_two,
    fun u hu hfix_u ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (planarMultiEquilibriaFlow_fixed_iff hl u).mp hfix_u
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_two] at hu
  have h0 := hu 0
  simp only [bridgeEquilibriumParam_def, Matrix.cons_val_zero, Real.dist_eq] at h0
  have hj_eq : j = j₀ := by
    rw [abs_lt] at h0
    have hlt1 : (j₀ : ℝ) < (j : ℝ) + 1 := by linarith
    have hlt2 : (j : ℝ) < (j₀ : ℝ) + 1 := by linarith
    have hn1 : j₀ < j + 1 := by exact_mod_cast hlt1
    have hn2 : j < j₀ + 1 := by exact_mod_cast hlt2
    omega
  rw [hj_eq]

/-- **Example 1 (`\label{first_example}`)**: the planar dynamical system `planarTwoEquilibriaFlow`
(`l = 2`) with two isolated equilibria `(-1, 0)` and `(1, 0)` and linearizing embedding
`bridgeEmbed 2 : (Fin 2 → ℝ) → (Fin 3 → ℝ)`. -/
noncomputable def planarTwoEquilibriaFlow : _root_.Flow ℝ (Fin 2 → ℝ) :=
  planarMultiEquilibriaFlow (by decide : 2 ≤ 2)

theorem planarTwoEquilibriaFlow_fixed_iff (u : Fin 2 → ℝ) :
    (∀ t : ℝ, planarTwoEquilibriaFlow t u = u) ↔
      u = bridgeEquilibriumParam 0 ∨ u = bridgeEquilibriumParam 1 := by
  change (∀ t : ℝ, planarMultiEquilibriaFlow (by decide : 2 ≤ 2) t u = u) ↔ _
  rw [planarMultiEquilibriaFlow_fixed_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- **Global smooth Koopman eigenfunctions (`bridge.tex`, lines 319–322)**: for Example 1
(`planarTwoEquilibriaFlow`), the pullbacks of `x + y`, `x - y`, and `z` through `bridgeEmbed 2`
are globally defined `C^∞` Koopman eigenfunctions with eigenvalues `1`, `-1`, and `0`, spanning a
finite-dimensional Koopman-invariant subspace of `C^∞(ℝ^2, ℝ)`. -/
theorem koopmanEigenfunctions_planarTwoEquilibriaFlow :
    let ψ : Fin 3 → (Fin 2 → ℝ) → ℝ := fun i u ↦
      match i with
      | 0 => bridgeEmbed 2 u 0 + bridgeEmbed 2 u 1
      | 1 => bridgeEmbed 2 u 0 - bridgeEmbed 2 u 1
      | 2 => bridgeEmbed 2 u 2
    let lam : Fin 3 → ℝ := ![1, -1, 0]
    (∀ i : Fin 3, ContDiff ℝ ∞ (ψ i)) ∧
    (∀ i : Fin 3, IsKoopmanEigenfunction planarTwoEquilibriaFlow (lam i) (ψ i)) ∧
    Module.Finite ℝ (Submodule.span ℝ (Set.range ψ)) ∧
    IsKoopmanInvariantSubspace planarTwoEquilibriaFlow (Submodule.span ℝ (Set.range ψ)) ∧
    Submodule.span ℝ (Set.range ψ) = linearizingPullbackSubspace (bridgeEmbed 2) := by
  intro ψ lam
  have hcd0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ bridgeEmbed 2 u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.comp
      (contDiff_bridgeEmbed 2)
  have hcd1 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ bridgeEmbed 2 u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.comp
      (contDiff_bridgeEmbed 2)
  have hcd2 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ bridgeEmbed 2 u 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.comp
      (contDiff_bridgeEmbed 2)
  have hsmooth : ∀ i : Fin 3, ContDiff ℝ ∞ (ψ i) := fun i ↦ by
    fin_cases i
    · exact hcd0.add hcd1
    · exact hcd0.sub hcd1
    · exact hcd2
  have heig : ∀ i : Fin 3, IsKoopmanEigenfunction planarTwoEquilibriaFlow (lam i) (ψ i) := by
    intro i t u
    have hflow := bridgeEmbed_equivariant_planarMultiEquilibriaFlow (by decide : 2 ≤ 2) t u
    rw [linearFlow_saddleCenterGen3] at hflow
    have h0 : bridgeEmbed 2 (planarTwoEquilibriaFlow t u) 0 =
        Real.cosh t * bridgeEmbed 2 u 0 + Real.sinh t * bridgeEmbed 2 u 1 :=
      (congr_fun hflow 0).symm
    have h1 : bridgeEmbed 2 (planarTwoEquilibriaFlow t u) 1 =
        Real.sinh t * bridgeEmbed 2 u 0 + Real.cosh t * bridgeEmbed 2 u 1 :=
      (congr_fun hflow 1).symm
    have h2 : bridgeEmbed 2 (planarTwoEquilibriaFlow t u) 2 = bridgeEmbed 2 u 2 :=
      (congr_fun hflow 2).symm
    fin_cases i
    · dsimp only [ψ, lam]
      change _ = Real.exp ((1 : ℝ) * t) * (bridgeEmbed 2 u 0 + bridgeEmbed 2 u 1)
      rw [h0, h1, one_mul, ← Real.sinh_add_cosh]
      ring
    · dsimp only [ψ, lam]
      change _ = Real.exp ((-1 : ℝ) * t) * (bridgeEmbed 2 u 0 - bridgeEmbed 2 u 1)
      rw [h0, h1, neg_one_mul, ← Real.cosh_sub_sinh]
      ring
    · dsimp only [ψ, lam]
      change _ = Real.exp ((0 : ℝ) * t) * bridgeEmbed 2 u 2
      rw [h2, zero_mul, Real.exp_zero, one_mul]
  obtain ⟨hfin, hinv⟩ := span_koopmanEigenfunction_invariant planarTwoEquilibriaFlow lam ψ heig
  refine ⟨hsmooth, heig, hfin, hinv, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro g ⟨i, rfl⟩
    change ψ i ∈ linearizingPullbackSubspace (bridgeEmbed 2)
    rw [mem_linearizingPullbackSubspace_iff]
    fin_cases i
    · refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1), fun u ↦ rfl⟩
    · refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) -
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1), fun u ↦ rfl⟩
    · refine ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2, fun u ↦ rfl⟩
  · intro g hg
    rw [mem_linearizingPullbackSubspace_iff] at hg
    obtain ⟨α, hα⟩ := hg
    let c0 : ℝ := (α (Pi.single 0 1) + α (Pi.single 1 1)) / 2
    let c1 : ℝ := (α (Pi.single 0 1) - α (Pi.single 1 1)) / 2
    let c2 : ℝ := α (Pi.single 2 1)
    have hdecomp : g = c0 • ψ 0 + c1 • ψ 1 + c2 • ψ 2 := by
      ext u
      rw [← hα u]
      have hv : bridgeEmbed 2 u =
          bridgeEmbed 2 u 0 • Pi.single 0 1 + bridgeEmbed 2 u 1 • Pi.single 1 1 +
            bridgeEmbed 2 u 2 • Pi.single 2 1 := by
        ext j; fin_cases j <;> simp
      conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
      dsimp only [c0, c1, c2, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ c0 (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c1 (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ c2 (Submodule.subset_span ⟨2, rfl⟩))

end PlanarMultiEquilibria

end Papers.arxiv_2306_15126
