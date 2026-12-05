module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Hadamard Well-Posedness, Errors, and Linear Intrinsic Condition Numbers

Formalization of the general Hadamard well-posedness, error, and intrinsic condition number
bridges from Section 2.2 of Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via
Low-Precision Right-Preconditioned GMRES with Forward and Backward Stabilization*
(`arXiv:2303.04251v1`), built on `Papers.«arxiv-2303.04251».Defs` under standard Lean axioms:

1. **Hadamard well-posedness and backward error**: equivalence between bijection well-posedness
   (`IsHadamardWellPosedBijOn`) and inverse-problem well-posedness (`IsHadamardWellPosedProblem`)
   via `Function.invFunOn`, and reduction of `relativeBackwardError` at $\tilde{f} = f$.
2. **Intrinsic condition numbers and well-conditioning**: uniqueness of `HasIntrinsicCondNumber`,
   evaluation of `intrinsicCondNumber`, upper bounds and well-conditioning from local Lipschitz
   continuity, and exact formula `‖f'‖ * ‖x‖ / ‖f x‖` under `HasFDerivAt`.
3. **Linear-system intrinsic conditioning**: linear residual conjugation identity (`fbsmr.tex`
   L552), closed-form intrinsic condition numbers for `M.toEuclideanLin`,
   `linearIntrinsicCondRhs`, and `linearIntrinsicCondMatVec`, and extraction of upper bounds from
   `IsIntrinsicallyWellConditionedWith`.

## Main declarations

- `Papers.«arxiv-2303.04251».IsHadamardWellPosedBijOn.to_problem`,
  `Papers.«arxiv-2303.04251».IsHadamardWellPosedProblem.to_bijOn_invFunOn`,
  `Papers.«arxiv-2303.04251».relativeBackwardError_self`
- `Papers.«arxiv-2303.04251».hasIntrinsicCondNumber_unique`,
  `Papers.«arxiv-2303.04251».intrinsicCondNumber_eq_of_has`,
  `Papers.«arxiv-2303.04251».perturbationAmpSup_le_of_lipschitz`,
  `Papers.«arxiv-2303.04251».isIntrinsicallyWellConditioned_of_lipschitz`,
  `Papers.«arxiv-2303.04251».hasIntrinsicCondNumber_of_hasFDerivAt`,
  `Papers.«arxiv-2303.04251».isIntrinsicallyWellConditioned_of_hasFDerivAt`
- `Papers.«arxiv-2303.04251».linear_residual_conj_eq`,
  `Papers.«arxiv-2303.04251».hasIntrinsicCondNumber_linear`,
  `Papers.«arxiv-2303.04251».intrinsicCondNumber_linear`,
  `Papers.«arxiv-2303.04251».linearIntrinsicCondRhs_eq`,
  `Papers.«arxiv-2303.04251».linearIntrinsicCondMatVec_eq`,
  `Papers.«arxiv-2303.04251».le_of_isIntrinsicallyWellConditionedWith_inv`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{def:Hadamard-well-posedness}` (lines 490–494):
    `IsHadamardWellPosedBijOn.to_problem`, `IsHadamardWellPosedProblem.to_bijOn_invFunOn`.
  - `\label{def:forward-backward-error}` (lines 501–519): `relativeBackwardError_self`.
  - `\label{def:condition-number}` (lines 520–539): `hasIntrinsicCondNumber_unique`,
    `intrinsicCondNumber_eq_of_has`, `perturbationAmpSup_le_of_lipschitz`,
    `isIntrinsicallyWellConditioned_of_lipschitz`, `hasIntrinsicCondNumber_of_hasFDerivAt`,
    `isIntrinsicallyWellConditioned_of_hasFDerivAt`.
  - Linear backward error and `\label{eq:cond-number}` (lines 547–562):
    `linear_residual_conj_eq`, `hasIntrinsicCondNumber_linear`, `intrinsicCondNumber_linear`,
    `linearIntrinsicCondRhs_eq`, `linearIntrinsicCondMatVec_eq`,
    `le_of_isIntrinsicallyWellConditionedWith_inv`.
-/

public section

namespace Papers.arxiv_2303_04251

open Filter Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### Section 2.2 Bridges: Hadamard Well-Posedness, Errors, and Linear ICN -/

section WellPosednessAndICN

/-- Hadamard well-posedness of a direct map `f` as a bijection `S → T` yields Hadamard
well-posedness of the inverse problem `Function.invFunOn f S x = b` from `T` to `S`. -/
theorem IsHadamardWellPosedBijOn.to_problem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} {S : Set X} {T : Set Y}
    (hf : IsHadamardWellPosedBijOn f S T) :
    IsHadamardWellPosedProblem (Function.invFunOn f S) T S := by
  rw [isHadamardWellPosedBijOn_iff] at hf
  rw [isHadamardWellPosedProblem_iff]
  rcases hf with ⟨hbij, hcont⟩
  refine ⟨fun b hb ↦ ⟨f b, ⟨hbij.mapsTo hb, hbij.injOn.leftInvOn_invFunOn hb⟩, ?_⟩, ?_⟩
  · rintro y ⟨hyT, hyinv⟩
    rw [← hbij.surjOn.rightInvOn_invFunOn hyT, hyinv]
  · intro sol hsol
    refine hcont.congr fun b hb ↦ ?_
    obtain ⟨hmemT, hinv⟩ := hsol b hb
    calc sol b = f (Function.invFunOn f S (sol b)) :=
          (hbij.surjOn.rightInvOn_invFunOn hmemT).symm
      _ = f b := congrArg f hinv

/-- Conversely, Hadamard well-posedness of the inverse problem `G x = b` (`T → S`) with
`Set.MapsTo G T S` makes `Function.invFunOn G T` a Hadamard well-posed bijection `S → T`. -/
theorem IsHadamardWellPosedProblem.to_bijOn_invFunOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] {G : Y → X} {T : Set Y} {S : Set X}
    (hG : IsHadamardWellPosedProblem G T S) (hmaps : Set.MapsTo G T S) :
    IsHadamardWellPosedBijOn (Function.invFunOn G T) S T := by
  rw [isHadamardWellPosedProblem_iff] at hG
  rw [isHadamardWellPosedBijOn_iff]
  rcases hG with ⟨huniq, hcont⟩
  let sol : X → Y := Function.invFunOn G T
  have hsol : ∀ b ∈ S, sol b ∈ T ∧ G (sol b) = b := by
    intro b hb
    obtain ⟨x, hx, -⟩ := huniq b hb
    exact ⟨Function.invFunOn_mem ⟨x, hx⟩, Function.invFunOn_eq ⟨x, hx⟩⟩
  refine ⟨⟨fun b hb ↦ (hsol b hb).1, ?_, ?_⟩, hcont sol hsol⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    calc b₁ = G (sol b₁) := (hsol b₁ hb₁).2.symm
      _ = G (sol b₂) := congrArg G heq
      _ = b₂ := (hsol b₂ hb₂).2
  · intro x hxT
    have hxS : G x ∈ S := hmaps hxT
    refine ⟨G x, hxS, ?_⟩
    obtain ⟨y, hy, hyu⟩ := huniq (G x) hxS
    have h1 : sol (G x) = y := hyu (sol (G x)) (hsol (G x) hxS)
    have h2 : x = y := hyu x ⟨hxT, rfl⟩
    exact h1.trans h2.symm

/-- When $\tilde{f} = f$, `relativeBackwardError` on an injective domain `S` containing `x` and
`xTilde` reduces to the standard relative error `‖xTilde - x‖ / ‖x‖`. -/
theorem relativeBackwardError_self {E F : Type*} [SeminormedAddCommGroup E] [Nonempty E]
    {f : E → F} {S : Set E} (hinj : Set.InjOn f S) {x xTilde : E} (hx : x ∈ S)
    (hxTilde : xTilde ∈ S) :
    relativeBackwardError f S x f xTilde = ‖xTilde - x‖ / ‖x‖ := by
  rw [relativeBackwardError_apply, hinj.leftInvOn_invFunOn hxTilde,
    hinj.leftInvOn_invFunOn hx]

/-- Uniqueness of the limit value witnessing `HasIntrinsicCondNumber`. -/
theorem hasIntrinsicCondNumber_unique {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} {κ₁ κ₂ : ℝ}
    (h₁ : HasIntrinsicCondNumber f x κ₁) (h₂ : HasIntrinsicCondNumber f x κ₂) : κ₁ = κ₂ :=
  tendsto_nhds_unique ((hasIntrinsicCondNumber_iff.mp h₁).2)
    ((hasIntrinsicCondNumber_iff.mp h₂).2)

/-- When `HasIntrinsicCondNumber f x κ` holds, `intrinsicCondNumber f x` equals `κ`. -/
theorem intrinsicCondNumber_eq_of_has {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} {κ : ℝ}
    (h : HasIntrinsicCondNumber f x κ) : intrinsicCondNumber f x = κ := by
  rw [intrinsicCondNumber_def]
  exact ((hasIntrinsicCondNumber_iff.mp h).2).limUnder_eq

private lemma perturbationRatio_nonneg {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x δx : E) :
    0 ≤ perturbationRatio f x δx := by
  rw [perturbationRatio_apply]
  positivity

/-- Local Lipschitz bound at `x` (`x ≠ 0`, `f x ≠ 0`) implies
`BddAbove (perturbationAmpSet f x ε)` and `perturbationAmpSup f x ε ≤ L * ‖x‖ / ‖f x‖` eventually
as `ε → 0⁺`. -/
theorem perturbationAmpSup_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {x : E} {L : ℝ} (hL : 0 ≤ L) (hx : x ≠ 0)
    (hfx : f x ≠ 0) (hlip : ∃ s ∈ 𝓝 x, ∀ y ∈ s, ‖f y - f x‖ ≤ L * ‖y - x‖) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (perturbationAmpSet f x ε)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), perturbationAmpSup f x ε ≤ L * ‖x‖ / ‖f x‖) := by
  rcases hlip with ⟨s, hs, hbound⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 r :=
    eventually_nhdsWithin_iff.mpr <|
      Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun ε hε hpos ↦
        ⟨hpos, by simpa [Real.dist_eq, abs_of_pos hpos] using hε⟩⟩
  have hmem_bdd : ∀ ε ∈ Set.Ioo (0 : ℝ) r,
      (∀ t ∈ perturbationAmpSet f x ε, t ≤ L * ‖x‖ / ‖f x‖) := by
    intro ε ⟨hε_pos, hε_lt⟩ t ht
    rw [mem_perturbationAmpSet_iff] at ht
    rcases ht with ⟨δx, hδx, rfl⟩
    have hx_mem : x + δx ∈ s :=
      hr_sub (by simpa [Metric.mem_ball, dist_eq_norm, hδx] using hε_lt)
    have h1 : ‖f (x + δx) - f x‖ ≤ L * ε := by
      simpa [add_sub_cancel_left, hδx] using hbound (x + δx) hx_mem
    rw [perturbationRatio_apply, hδx]
    calc (‖f (x + δx) - f x‖ / ‖f x‖) / (ε / ‖x‖)
        ≤ ((L * ε) / ‖f x‖) / (ε / ‖x‖) := by gcongr
      _ = L * ‖x‖ / ‖f x‖ := by
          have hε_ne : ε ≠ 0 := hε_pos.ne'
          field_simp
  refine ⟨hev.mono fun ε hε ↦ ⟨L * ‖x‖ / ‖f x‖, hmem_bdd ε hε⟩, hev.mono fun ε hε ↦ ?_⟩
  rw [perturbationAmpSup_apply]
  by_cases hne : (perturbationAmpSet f x ε).Nonempty
  · exact csSup_le hne (hmem_bdd ε hε)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

/-- Local Lipschitz continuity on `𝓝 x` together with convergence of `perturbationAmpSup f x` as
`ε → 0⁺` implies `IsIntrinsicallyWellConditioned f x`. -/
theorem isIntrinsicallyWellConditioned_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {x : E} {L : ℝ} (hL : 0 ≤ L) (hx : x ≠ 0)
    (hfx : f x ≠ 0) (hlip : ∃ s ∈ 𝓝 x, ∀ y ∈ s, ‖f y - f x‖ ≤ L * ‖y - x‖)
    (hlim : ∃ κ : ℝ, Tendsto (perturbationAmpSup f x) (𝓝[>] (0 : ℝ)) (𝓝 κ)) :
    IsIntrinsicallyWellConditioned f x := by
  obtain ⟨hbdd, hle⟩ := perturbationAmpSup_le_of_lipschitz hL hx hfx hlip
  obtain ⟨κ, hκ⟩ := hlim
  have hκ_le : κ ≤ L * ‖x‖ / ‖f x‖ := le_of_tendsto hκ hle
  rw [isIntrinsicallyWellConditioned_iff]
  refine ⟨max 1 (L * ‖x‖ / ‖f x‖), ?_⟩
  rw [isIntrinsicallyWellConditionedWith_iff]
  exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), κ,
    hasIntrinsicCondNumber_iff.mpr ⟨hbdd, hκ⟩, hκ_le.trans (le_max_right _ _)⟩

/-- A Fréchet differentiable map `f` at `x ≠ 0` with `f x ≠ 0` admits the exact intrinsic
condition number `‖f'‖ * ‖x‖ / ‖f x‖` unconditionally (without assuming limit existence). -/
theorem hasIntrinsicCondNumber_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (hx : x ≠ 0) (hfx : f x ≠ 0) :
    HasIntrinsicCondNumber f x (‖f'‖ * ‖x‖ / ‖f x‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  have hratio_eq : ∀ {ε : ℝ} {δx : E}, 0 < ε → ‖δx‖ = ε →
      perturbationRatio f x δx = (‖f (x + δx) - f x‖ / ε) * (‖x‖ / ‖f x‖) := by
    intro ε δx hε hδx
    rw [perturbationRatio_apply, hδx]
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have hamp_ne : ∀ {ε : ℝ}, 0 < ε → (perturbationAmpSet f x ε).Nonempty := by
    intro ε hε
    let δx := (ε / ‖x‖) • x
    have hδx : ‖δx‖ = ε := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']
    exact ⟨perturbationRatio f x δx, mem_perturbationAmpSet_iff.mpr ⟨δx, hδx, rfl⟩⟩
  have hball : ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ δx : E, ‖δx‖ < r →
      ‖f (x + δx) - f x - f' δx‖ ≤ η * ‖δx‖ := by
    intro η hη
    have hle := Asymptotics.isLittleO_iff.mp hf.isLittleO hη
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hle
    refine ⟨r, hr_pos, fun δx hδx ↦ ?_⟩
    have hmem : x + δx ∈ Metric.ball x r := by
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hδx
    simpa [add_sub_cancel_left] using hr hmem
  have hbdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (perturbationAmpSet f x ε) := by
    obtain ⟨r, hr_pos, hr⟩ := hball 1 zero_lt_one
    refine eventually_nhdsWithin_iff.mpr <|
      Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun ε hε hpos ↦ ?_⟩
    have hε_lt : ε < r := by simpa [Real.dist_eq, abs_of_pos hpos] using hε
    refine ⟨(‖f'‖ + 1) * (‖x‖ / ‖f x‖), ?_⟩
    intro t ht
    rw [mem_perturbationAmpSet_iff] at ht
    rcases ht with ⟨δx, hδx, rfl⟩
    have h1 := hr δx (hδx ▸ hε_lt)
    have htri : ‖f (x + δx) - f x‖ ≤ (‖f'‖ + 1) * ε := by
      have hsub := norm_sub_le (f (x + δx) - f x - f' δx) (-f' δx)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hsub
      have hf' := f'.le_opNorm δx
      rw [hδx] at h1 hf'
      linarith
    rw [hratio_eq hpos hδx]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr (by linarith)) (by positivity)
  refine hasIntrinsicCondNumber_iff.mpr ⟨hbdd, Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro η hη
  let c := ‖x‖ / ‖f x‖
  have hc_pos : 0 < c := div_pos hx_pos hfx_pos
  let η₁ := η / (3 * c)
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨r, hr_pos, hr⟩ := hball η₁ hη₁
  refine ⟨r, hr_pos, fun ε hε_pos hε_dist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_lt : ε < r := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos hε0] using hε_dist
  have hM : ∀ t ∈ perturbationAmpSet f x ε, t ≤ (‖f'‖ + η₁) * c := by
    intro t ht
    rw [mem_perturbationAmpSet_iff] at ht
    rcases ht with ⟨δy, hδy, rfl⟩
    have h1y := hr δy (hδy ▸ hε_lt)
    have htri : ‖f (x + δy) - f x‖ ≤ (‖f'‖ + η₁) * ε := by
      have hsub := norm_sub_le (f (x + δy) - f x - f' δy) (-f' δy)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hsub
      have hf' := f'.le_opNorm δy
      rw [hδy] at h1y hf'
      linarith
    rw [hratio_eq hε0 hδy]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0).mpr (by linarith)) hc_pos.le
  have hbdd_ε : BddAbove (perturbationAmpSet f x ε) := ⟨_, hM⟩
  have hsup_ub : perturbationAmpSup f x ε ≤ (‖f'‖ + η₁) * c := by
    rw [perturbationAmpSup_apply]
    exact csSup_le (hamp_ne hε0) hM
  have hsup_lb : (‖f'‖ - 2 * η₁) * c ≤ perturbationAmpSup f x ε := by
    by_cases hzero : ‖f'‖ ≤ η₁
    · have h0 : (‖f'‖ - 2 * η₁) * c ≤ 0 := by nlinarith
      refine h0.trans ?_
      rw [perturbationAmpSup_apply]
      obtain ⟨y, hy⟩ := hamp_ne hε0
      rw [mem_perturbationAmpSet_iff] at hy
      rcases hy with ⟨δx, hδx, rfl⟩
      exact (perturbationRatio_nonneg f x δx).trans
        (le_csSup hbdd_ε (mem_perturbationAmpSet_iff.mpr ⟨δx, hδx, rfl⟩))
    · have hlt : ‖f'‖ - η₁ < ‖f'‖ := by linarith
      have hnonneg : 0 ≤ ‖f'‖ - η₁ := by linarith
      have hex : ∃ w : E, (‖f'‖ - η₁) * ‖w‖ < ‖f' w‖ := by
        by_contra hno
        push Not at hno
        exact absurd (f'.opNorm_le_bound hnonneg hno) (not_le.mpr hlt)
      obtain ⟨w, hw⟩ := hex
      have hw_ne : w ≠ 0 := by
        intro hw0
        simp [hw0] at hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let δx := (ε / ‖w‖) • w
      have hδx : ‖δx‖ = ε := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
      have hf'_δx : (‖f'‖ - η₁) * ε < ‖f' δx‖ := by
        dsimp [δx]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_lt_mul_of_pos_left hw (by positivity : 0 < ε / ‖w‖)
        calc (‖f'‖ - η₁) * ε = (ε / ‖w‖) * ((‖f'‖ - η₁) * ‖w‖) := by field_simp
          _ < (ε / ‖w‖) * ‖f' w‖ := this
      have h1 := hr δx (hδx ▸ hε_lt)
      rw [hδx] at h1
      have hrev : ‖f' δx‖ - ‖f (x + δx) - f x‖ ≤ ‖f (x + δx) - f x - f' δx‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (f' δx) (f (x + δx) - f x)
      have hlow : (‖f'‖ - 2 * η₁) * ε ≤ ‖f (x + δx) - f x‖ := by linarith
      have hrat : (‖f'‖ - 2 * η₁) * c ≤ perturbationRatio f x δx := by
        rw [hratio_eq hε0 hδx]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hε0).mpr hlow) hc_pos.le
      rw [perturbationAmpSup_apply]
      exact hrat.trans (le_csSup hbdd_ε (mem_perturbationAmpSet_iff.mpr ⟨δx, hδx, rfl⟩))
  rw [Real.dist_eq, abs_lt]
  have htarget : ‖f'‖ * ‖x‖ / ‖f x‖ = ‖f'‖ * c := by dsimp [c]; ring
  have hη₁_c : η₁ * c = η / 3 := by dsimp [η₁]; field_simp
  have h2η₁ : 2 * η₁ * c = 2 * η / 3 := by dsimp [η₁]; field_simp
  rw [htarget]
  have hub' : perturbationAmpSup f x ε ≤ ‖f'‖ * c + η / 3 := by
    linarith [add_mul ‖f'‖ η₁ c]
  have hlb' : ‖f'‖ * c - 2 * η / 3 ≤ perturbationAmpSup f x ε := by
    rw [sub_mul, h2η₁] at hsup_lb
    exact hsup_lb
  constructor <;> linarith

/-- Every Fréchet differentiable map `f` at `x ≠ 0` with `f x ≠ 0` is intrinsically
well-conditioned at `x`. -/
theorem isIntrinsicallyWellConditioned_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (hx : x ≠ 0) (hfx : f x ≠ 0) :
    IsIntrinsicallyWellConditioned f x := by
  let κ := ‖f'‖ * ‖x‖ / ‖f x‖
  rw [isIntrinsicallyWellConditioned_iff]
  refine ⟨max 1 κ, ?_⟩
  rw [isIntrinsicallyWellConditionedWith_iff]
  exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), κ,
    hasIntrinsicCondNumber_of_hasFDerivAt hf hx hfx, le_max_right _ _⟩

private lemma matrix_mul_inv_rev_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] {X Y : Matrix n n 𝕜} (hX : IsUnit X) (hY : IsUnit Y) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hYd : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  refine Matrix.inv_eq_right_inv ?_
  calc (X * Y) * (Y⁻¹ * X⁻¹) = X * (Y * Y⁻¹) * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X * 1 * X⁻¹ := by rw [Matrix.mul_nonsing_inv Y hYd]
    _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv X hXd]

private lemma matrix_smul_inv_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) {c : 𝕜} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A hAd]

private lemma toEuclideanLin_inv_mul_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private lemma toEuclideanLin_mul_inv_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le_l2OpNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m 𝕜).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

/-- Linear residual conjugation identity (`fbsmr.tex` L552): for nonsingular `A` and `A + δA`,
`A (A + δA)⁻¹ (b + δb) - b = (1 + δA A⁻¹)⁻¹ (b + δb) - b` and their relative norms agree. -/
theorem linear_residual_conj_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A δA : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hAδ : IsUnit (A + δA)) (b δb : EuclideanSpace 𝕜 (Fin n)) :
    A * (A + δA)⁻¹ = (1 + δA * A⁻¹)⁻¹ ∧
      A.toEuclideanLin ((A + δA)⁻¹.toEuclideanLin (b + δb)) - b =
        (1 + δA * A⁻¹)⁻¹.toEuclideanLin (b + δb) - b ∧
      ‖A.toEuclideanLin ((A + δA)⁻¹.toEuclideanLin (b + δb)) - b‖ / ‖b‖ =
        ‖(1 + δA * A⁻¹)⁻¹.toEuclideanLin (b + δb) - b‖ / ‖b‖ := by
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAinv : IsUnit A⁻¹ := (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]
    exact hAd.ringInverse)
  have hunit_I : IsUnit (1 + δA * A⁻¹) := by
    have heq : 1 + δA * A⁻¹ = (A + δA) * A⁻¹ := by
      rw [Matrix.add_mul, Matrix.mul_nonsing_inv A hAd]
    rw [heq]
    exact hAδ.mul hAinv
  have hfact : A + δA = (1 + δA * A⁻¹) * A := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAd,
      Matrix.mul_one]
  have hmat : A * (A + δA)⁻¹ = (1 + δA * A⁻¹)⁻¹ := by
    rw [hfact, matrix_mul_inv_rev_of_isUnit hunit_I hA, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hAd, Matrix.one_mul]
  have hvec : A.toEuclideanLin ((A + δA)⁻¹.toEuclideanLin (b + δb)) - b =
      (1 + δA * A⁻¹)⁻¹.toEuclideanLin (b + δb) - b := by
    have hmul : A.toEuclideanLin ((A + δA)⁻¹.toEuclideanLin (b + δb)) =
        (A * (A + δA)⁻¹).toEuclideanLin (b + δb) := by
      apply WithLp.ofLp_injective 2
      change A *ᵥ ((A + δA)⁻¹ *ᵥ (b + δb).ofLp) = (A * (A + δA)⁻¹) *ᵥ (b + δb).ofLp
      rw [Matrix.mulVec_mulVec]
    rw [hmul, hmat]
  exact ⟨hmat, hvec, by rw [hvec]⟩

/-- Exact intrinsic condition number of matrix-vector multiplication `y ↦ M y` at `y ≠ 0` with
`M y ≠ 0`: `HasIntrinsicCondNumber M.toEuclideanLin y (‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖)`. -/
theorem hasIntrinsicCondNumber_linear {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ≠ 0)
    (hMy : M.toEuclideanLin y ≠ 0) :
    HasIntrinsicCondNumber M.toEuclideanLin y (‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖) := by
  have : NeZero n := ⟨by
    rintro rfl
    exact hy (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hMy_pos : 0 < ‖M.toEuclideanLin y‖ := norm_pos_iff.mpr hMy
  obtain ⟨v, hv1, -, hMv⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self M
  have hratio_eq : ∀ {ε : ℝ} {δy : EuclideanSpace 𝕜 (Fin n)}, 0 < ε → ‖δy‖ = ε →
      perturbationRatio M.toEuclideanLin y δy =
        (‖M.toEuclideanLin δy‖ / ε) * (‖y‖ / ‖M.toEuclideanLin y‖) := by
    intro ε δy hε hδy
    rw [perturbationRatio_apply, map_add, add_sub_cancel_left, hδy]
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have hsup_eq : ∀ ε : ℝ, 0 < ε →
      BddAbove (perturbationAmpSet M.toEuclideanLin y ε) ∧
        perturbationAmpSup M.toEuclideanLin y ε = ‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖ := by
    intro ε hε
    have hub : ∀ t ∈ perturbationAmpSet M.toEuclideanLin y ε,
        t ≤ ‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖ := by
      intro t ht
      rw [mem_perturbationAmpSet_iff] at ht
      rcases ht with ⟨δy, hδy, rfl⟩
      rw [hratio_eq hε hδy]
      have hle : ‖M.toEuclideanLin δy‖ / ε ≤ ‖M‖ :=
        (div_le_iff₀ hε).mpr (by simpa [hδy] using norm_toEuclideanLin_le_l2OpNorm M δy)
      calc (‖M.toEuclideanLin δy‖ / ε) * (‖y‖ / ‖M.toEuclideanLin y‖)
          ≤ ‖M‖ * (‖y‖ / ‖M.toEuclideanLin y‖) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖ := by ring
    have hbdd : BddAbove (perturbationAmpSet M.toEuclideanLin y ε) := ⟨_, hub⟩
    let δy₀ : EuclideanSpace 𝕜 (Fin n) := (ε : 𝕜) • v
    have hδy₀ : ‖δy₀‖ = ε := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hε, hv1, mul_one]
    have hattain : perturbationRatio M.toEuclideanLin y δy₀ =
        ‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖ := by
      rw [hratio_eq hε hδy₀]
      have hnorm_Mδ : ‖M.toEuclideanLin δy₀‖ = ε * ‖M‖ := by
        dsimp [δy₀]
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hε, hMv]
      rw [hnorm_Mδ, mul_div_cancel_left₀ _ hε.ne']
      ring
    refine ⟨hbdd, le_antisymm ?_ ?_⟩
    · rw [perturbationAmpSup_apply]
      exact csSup_le ⟨_, mem_perturbationAmpSet_iff.mpr ⟨δy₀, hδy₀, rfl⟩⟩ hub
    · rw [perturbationAmpSup_apply, ← hattain]
      exact le_csSup hbdd (mem_perturbationAmpSet_iff.mpr ⟨δy₀, hδy₀, rfl⟩)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  refine hasIntrinsicCondNumber_iff.mpr ⟨hev.mono fun ε hε ↦ (hsup_eq ε hε).1, ?_⟩
  exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ (hsup_eq ε hε).2.symm)

/-- Closed form of `intrinsicCondNumber M.toEuclideanLin y` for `y ≠ 0` and
`M.toEuclideanLin y ≠ 0`. -/
theorem intrinsicCondNumber_linear {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ≠ 0)
    (hMy : M.toEuclideanLin y ≠ 0) :
    intrinsicCondNumber M.toEuclideanLin y = ‖M‖ * ‖y‖ / ‖M.toEuclideanLin y‖ :=
  intrinsicCondNumber_eq_of_has (hasIntrinsicCondNumber_linear M hy hMy)

/-- Closed form of `linearIntrinsicCondRhs A b` for nonsingular `A` and `b ≠ 0`. -/
theorem linearIntrinsicCondRhs_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) :
    linearIntrinsicCondRhs A b = ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖ := by
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  rw [linearIntrinsicCondRhs_def]
  exact intrinsicCondNumber_linear A⁻¹ hb hAb

/-- Closed form of `linearIntrinsicCondMatVec A x` for nonsingular `A` and `x ≠ 0`. -/
theorem linearIntrinsicCondMatVec_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ≠ 0) :
    linearIntrinsicCondMatVec A x = ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ := by
  have hAx : A.toEuclideanLin x ≠ 0 := by
    intro h0
    apply hx
    rw [← toEuclideanLin_inv_mul_self hA x, h0, map_zero]
  rw [linearIntrinsicCondMatVec_def]
  exact intrinsicCondNumber_linear A hx hAx

/-- Quantitative upper bound `linearIntrinsicCondRhs A b ≤ K` extracted from
`IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b K` when `A` is nonsingular and
`b ≠ 0`. -/
theorem le_of_isIntrinsicallyWellConditionedWith_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {K : ℝ}
    (hK : IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b K) :
    0 < K ∧ linearIntrinsicCondRhs A b ≤ K := by
  rw [isIntrinsicallyWellConditionedWith_iff] at hK
  rcases hK with ⟨hK_pos, κ, hκ, hκ_le⟩
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  have hκ_eq : κ = ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖ :=
    hasIntrinsicCondNumber_unique hκ (hasIntrinsicCondNumber_linear A⁻¹ hb hAb)
  rw [linearIntrinsicCondRhs_eq hA hb, ← hκ_eq]
  exact ⟨hK_pos, hκ_le⟩

end WellPosednessAndICN

end Papers.arxiv_2303_04251
