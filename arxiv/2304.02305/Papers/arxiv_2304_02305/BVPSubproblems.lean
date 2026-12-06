module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02305.Defs
public import Papers.arxiv_2304_02305.SingularThreshold

import Papers.arxiv_2304_02305.SingularODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Four-Subinterval Reduction and Solvability of the Singular First-Order BVP

This file decomposes the singular first-order BVP on `[0, 1]` into four subproblems on `[0, α]`,
`[α, γ]`, `[γ, β]`, and `[β, 1]`, bounds the subinterval threshold speeds `c*_{0,α}`, `c*_{α,γ}`,
`c*_{γ,β}`, `c*_{β,1}`, proves solvability and the continuum of solutions on `(c₁, c₀)`, and
derives the global difference-quotient comparison bounds.

## Main declarations

- `hSub1`, `DSub1`, `gSub1`, `QSub1`, `hSub2`, `DSub2`, `gSub2`, `QSub2`, `hSub3`, `DSub3`, `gSub3`,
  `QSub3`, `hSub4`, `QSub4`: transformed subproblem coefficients using `derivWithin f (Icc 0 1)`.
- `cStar0Alpha`, `cStarAlphaGamma`, `cStarGammaBeta`, `cStarBetaOne`, `speedC0`, `speedC1`,
  `lowerBound0Gamma`, `upperBoundGamma1`: thresholds, combined speeds, and global bounds.
- `bddAbove_sub1`..`bddAbove_sub4`, `cStar0Alpha_bounds`, `cStarAlphaGamma_bounds`,
  `cStarGammaBeta_bounds`, `cStarBetaOne_bounds`: finiteness and two-sided threshold bounds.
- `isSingularBVP_speed_mem_Icc`, `not_exists_isSingularBVP_of_gt`,
  `exists_isSingularBVP_continuum_of_mem_Ioo`, `exists_isSingularBVP_of_mem_Ioo`: BVP solvability
  and continuum of solutions on `(c₁, c₀)`.
- `lowerBound0Gamma_le_speedC0`, `speedC1_le_upperBoundGamma1`,
  `speedC1_lt_speedC0_of_upperBound_lt_lowerBound`, `max_sSup_le_speedC1`, `speedC0_le_min_sInf`:
  global threshold comparison bounds.

## Source correspondence

Formalizes Section 3 of `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305v1`):
- Thresholds Eq. (3.1) and subproblems Eqs. (3.16), (3.20), (3.23), (3.25), estimates
  Eqs. (3.19), (3.22), (3.24), (3.26): `cStar0Alpha_bounds`..`cStarBetaOne_bounds`.
- Proposition 3.1: `isSingularBVP_speed_mem_Icc`,
  `not_exists_isSingularBVP_of_gt`, `exists_isSingularBVP_continuum_of_mem_Ioo`,
  `exists_isSingularBVP_of_mem_Ioo`.
- Global estimates Eq. (3.28) and Lemma 3.2: `lowerBound0Gamma`,
  `upperBoundGamma1`, `lowerBound0Gamma_le_speedC0`, `speedC1_le_upperBoundGamma1`,
  `speedC1_lt_speedC0_of_upperBound_lt_lowerBound`, `max_sSup_le_speedC1`, `speedC0_le_min_sInf`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set Topology

namespace Papers.arxiv_2304_02305

/-! ## Section 1: Four Subproblem Coefficient Transforms -/

/-- Convection derivative coefficient for the `[0, α]` subproblem under `φ ↦ α - φ`. -/
@[nolint defsWithUnderscore]
def hSub1 (α : ℝ) (f : ℝ → ℝ) (φ : ℝ) : ℝ := -derivWithin f (Icc 0 1) (α - φ)
/-- Definitional unfolding of `hSub1`. -/
lemma hSub1_def (α : ℝ) (f : ℝ → ℝ) (φ : ℝ) :
    hSub1 α f φ = -derivWithin f (Icc 0 1) (α - φ) := by rfl

/-- Diffusivity coefficient for the `[0, α]` subproblem under `φ ↦ α - φ`. -/
@[nolint defsWithUnderscore]
def DSub1 (α : ℝ) (D : ℝ → ℝ) (φ : ℝ) : ℝ := D (α - φ)
/-- Definitional unfolding of `DSub1`. -/
lemma DSub1_def (α : ℝ) (D : ℝ → ℝ) (φ : ℝ) : DSub1 α D φ = D (α - φ) := by rfl

/-- Reaction coefficient for the `[0, α]` subproblem under `φ ↦ α - φ`. -/
@[nolint defsWithUnderscore]
def gSub1 (α : ℝ) (g : ℝ → ℝ) (φ : ℝ) : ℝ := -g (α - φ)
/-- Definitional unfolding of `gSub1`. -/
lemma gSub1_def (α : ℝ) (g : ℝ → ℝ) (φ : ℝ) : gSub1 α g φ = -g (α - φ) := by rfl

/-- Product coefficient `D₁ * g₁` for the `[0, α]` subproblem. -/
@[nolint defsWithUnderscore]
def QSub1 (α : ℝ) (D g : ℝ → ℝ) (φ : ℝ) : ℝ := DSub1 α D φ * gSub1 α g φ
/-- Definitional unfolding of `QSub1`. -/
lemma QSub1_def (α : ℝ) (D g : ℝ → ℝ) (φ : ℝ) : QSub1 α D g φ = DSub1 α D φ * gSub1 α g φ := by rfl

/-- Convection derivative coefficient for the `[α, γ]` subproblem. -/
@[nolint defsWithUnderscore]
def hSub2 (f : ℝ → ℝ) (φ : ℝ) : ℝ := -derivWithin f (Icc 0 1) φ
/-- Definitional unfolding of `hSub2`. -/
lemma hSub2_def (f : ℝ → ℝ) (φ : ℝ) : hSub2 f φ = -derivWithin f (Icc 0 1) φ := by rfl

/-- Diffusivity coefficient for the `[α, γ]` subproblem. -/
@[nolint defsWithUnderscore]
def DSub2 (D : ℝ → ℝ) (φ : ℝ) : ℝ := -D φ
/-- Definitional unfolding of `DSub2`. -/
lemma DSub2_def (D : ℝ → ℝ) (φ : ℝ) : DSub2 D φ = -D φ := by rfl

/-- Reaction coefficient for the `[α, γ]` subproblem. -/
@[nolint defsWithUnderscore]
def gSub2 (g : ℝ → ℝ) (φ : ℝ) : ℝ := -g φ
/-- Definitional unfolding of `gSub2`. -/
lemma gSub2_def (g : ℝ → ℝ) (φ : ℝ) : gSub2 g φ = -g φ := by rfl

/-- Product coefficient `D₂ * g₂` for the `[α, γ]` subproblem. -/
@[nolint defsWithUnderscore]
def QSub2 (D g : ℝ → ℝ) (φ : ℝ) : ℝ := DSub2 D φ * gSub2 g φ
/-- Definitional unfolding of `QSub2`. -/
lemma QSub2_def (D g : ℝ → ℝ) (φ : ℝ) : QSub2 D g φ = DSub2 D φ * gSub2 g φ := by rfl

/-- Convection derivative coefficient for the `[γ, β]` subproblem under `φ ↦ γ + β - φ`. -/
@[nolint defsWithUnderscore]
def hSub3 (γ β : ℝ) (f : ℝ → ℝ) (φ : ℝ) : ℝ := derivWithin f (Icc 0 1) (γ + β - φ)
/-- Definitional unfolding of `hSub3`. -/
lemma hSub3_def (γ β : ℝ) (f : ℝ → ℝ) (φ : ℝ) :
    hSub3 γ β f φ = derivWithin f (Icc 0 1) (γ + β - φ) := by rfl

/-- Diffusivity coefficient for the `[γ, β]` subproblem under `φ ↦ γ + β - φ`. -/
@[nolint defsWithUnderscore]
def DSub3 (γ β : ℝ) (D : ℝ → ℝ) (φ : ℝ) : ℝ := -D (γ + β - φ)
/-- Definitional unfolding of `DSub3`. -/
lemma DSub3_def (γ β : ℝ) (D : ℝ → ℝ) (φ : ℝ) : DSub3 γ β D φ = -D (γ + β - φ) := by rfl

/-- Reaction coefficient for the `[γ, β]` subproblem under `φ ↦ γ + β - φ`. -/
@[nolint defsWithUnderscore]
def gSub3 (γ β : ℝ) (g : ℝ → ℝ) (φ : ℝ) : ℝ := g (γ + β - φ)
/-- Definitional unfolding of `gSub3`. -/
lemma gSub3_def (γ β : ℝ) (g : ℝ → ℝ) (φ : ℝ) : gSub3 γ β g φ = g (γ + β - φ) := by rfl

/-- Product coefficient `D₃ * g₃` for the `[γ, β]` subproblem. -/
@[nolint defsWithUnderscore]
def QSub3 (γ β : ℝ) (D g : ℝ → ℝ) (φ : ℝ) : ℝ := DSub3 γ β D φ * gSub3 γ β g φ
/-- Definitional unfolding of `QSub3`. -/
lemma QSub3_def (γ β : ℝ) (D g : ℝ → ℝ) (φ : ℝ) :
    QSub3 γ β D g φ = DSub3 γ β D φ * gSub3 γ β g φ := by rfl

/-- Convection derivative coefficient for the `[β, 1]` subproblem. -/
@[nolint defsWithUnderscore]
def hSub4 (f : ℝ → ℝ) (φ : ℝ) : ℝ := derivWithin f (Icc 0 1) φ
/-- Definitional unfolding of `hSub4`. -/
lemma hSub4_def (f : ℝ → ℝ) (φ : ℝ) : hSub4 f φ = derivWithin f (Icc 0 1) φ := by rfl

/-- Product coefficient `D * g` for the `[β, 1]` subproblem. -/
@[nolint defsWithUnderscore]
def QSub4 (D g : ℝ → ℝ) (φ : ℝ) : ℝ := D φ * g φ
/-- Definitional unfolding of `QSub4`. -/
lemma QSub4_def (D g : ℝ → ℝ) (φ : ℝ) : QSub4 D g φ = D φ * g φ := by rfl

/-! ## Section 2: Thresholds and Combined Bounds -/

/-- Upper threshold speed `c*_{0,α} = -c̃*_{0,α}` for the `[0, α]` subproblem. -/
@[nolint defsWithUnderscore]
def cStar0Alpha (α : ℝ) (f D g : ℝ → ℝ) : ℝ := -singularThreshold 0 α (hSub1 α f) (QSub1 α D g)
/-- Definitional unfolding of `cStar0Alpha`. -/
lemma cStar0Alpha_def (α : ℝ) (f D g : ℝ → ℝ) :
    cStar0Alpha α f D g = -singularThreshold 0 α (hSub1 α f) (QSub1 α D g) := by rfl

/-- Upper threshold speed `c*_{α,γ} = -c̃*_{α,γ}` for the `[α, γ]` subproblem. -/
@[nolint defsWithUnderscore]
def cStarAlphaGamma (α γ : ℝ) (f D g : ℝ → ℝ) : ℝ := -singularThreshold α γ (hSub2 f) (QSub2 D g)
/-- Definitional unfolding of `cStarAlphaGamma`. -/
lemma cStarAlphaGamma_def (α γ : ℝ) (f D g : ℝ → ℝ) :
    cStarAlphaGamma α γ f D g = -singularThreshold α γ (hSub2 f) (QSub2 D g) := by rfl

/-- Lower threshold speed `c*_{γ,β}` for the `[γ, β]` subproblem. -/
@[nolint defsWithUnderscore]
def cStarGammaBeta (γ β : ℝ) (f D g : ℝ → ℝ) : ℝ :=
  singularThreshold γ β (hSub3 γ β f) (QSub3 γ β D g)
/-- Definitional unfolding of `cStarGammaBeta`. -/
lemma cStarGammaBeta_def (γ β : ℝ) (f D g : ℝ → ℝ) :
    cStarGammaBeta γ β f D g = singularThreshold γ β (hSub3 γ β f) (QSub3 γ β D g) := by rfl

/-- Lower threshold speed `c*_{β,1}` for the `[β, 1]` subproblem. -/
@[nolint defsWithUnderscore]
def cStarBetaOne (β : ℝ) (f D g : ℝ → ℝ) : ℝ := singularThreshold β 1 (hSub4 f) (QSub4 D g)
/-- Definitional unfolding of `cStarBetaOne`. -/
lemma cStarBetaOne_def (β : ℝ) (f D g : ℝ → ℝ) :
    cStarBetaOne β f D g = singularThreshold β 1 (hSub4 f) (QSub4 D g) := by rfl

/-- Combined upper speed threshold `c₀ = min {c*_{0,α}, c*_{α,γ}}`. -/
@[nolint defsWithUnderscore]
def speedC0 (α γ : ℝ) (f D g : ℝ → ℝ) : ℝ := min (cStar0Alpha α f D g) (cStarAlphaGamma α γ f D g)
/-- Definitional unfolding of `speedC0`. -/
lemma speedC0_def (α γ : ℝ) (f D g : ℝ → ℝ) :
    speedC0 α γ f D g = min (cStar0Alpha α f D g) (cStarAlphaGamma α γ f D g) := by rfl

/-- Combined lower speed threshold `c₁ = max {c*_{γ,β}, c*_{β,1}}`. -/
@[nolint defsWithUnderscore]
def speedC1 (γ β : ℝ) (f D g : ℝ → ℝ) : ℝ := max (cStarGammaBeta γ β f D g) (cStarBetaOne β f D g)
/-- Definitional unfolding of `speedC1`. -/
lemma speedC1_def (γ β : ℝ) (f D g : ℝ → ℝ) :
    speedC1 γ β f D g = max (cStarGammaBeta γ β f D g) (cStarBetaOne β f D g) := by rfl

/-- Global lower bound `s_{0,γ} = inf_{[0, γ]} δ(f, α) - 2 sup_{[0, γ]} √(Δ(D g, α))` on `c₀`. -/
@[nolint defsWithUnderscore]
def lowerBound0Gamma (α γ : ℝ) (f D g : ℝ → ℝ) : ℝ :=
  sInf (diffQuot f α '' Icc 0 γ) -
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Icc 0 γ)
/-- Definitional unfolding of `lowerBound0Gamma`. -/
lemma lowerBound0Gamma_def (α γ : ℝ) (f D g : ℝ → ℝ) :
    lowerBound0Gamma α γ f D g =
      sInf (diffQuot f α '' Icc 0 γ) -
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Icc 0 γ) := by
  rfl

/-- Global upper bound `Σ_{γ,1} = sup_{[γ, 1]} δ(f, β) + 2 sup_{[γ, 1]} √(Δ(D g, β))` on `c₁`. -/
@[nolint defsWithUnderscore]
def upperBoundGamma1 (γ β : ℝ) (f D g : ℝ → ℝ) : ℝ :=
  sSup (diffQuot f β '' Icc γ 1) +
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Icc γ 1)
/-- Definitional unfolding of `upperBoundGamma1`. -/
lemma upperBoundGamma1_def (γ β : ℝ) (f D g : ℝ → ℝ) :
    upperBoundGamma1 γ β f D g =
      sSup (diffQuot f β '' Icc γ 1) +
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Icc γ 1) := by
  rfl

/-! ## Private Analytical Helpers -/

private lemma derivWithin_f_continuousOn {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  (isForwardBackwardBistable_iff.mp hfb).2.2.2.2.1.continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl

private lemma derivWithin_f_eq_deriv {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) u = deriv f u :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)

private lemma hasDerivAt_mul_D_g {α γ β p : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) (hp : p ∈ Ioo (0 : ℝ) 1) (hDp : D p = 0) :
    HasDerivAt (fun u ↦ D u * g u) (deriv D p * g p) p := by
  have hmul := (hfb.hasDerivAt_D hp).mul (hfb.hasDerivAt_g hp)
  rwa [hDp, zero_mul, add_zero] at hmul

private lemma integral_derivWithin_f_eq {α γ β a b : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in a..b, derivWithin f (Icc 0 1) t = f b - f a := by
  have hle : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y →
      ∫ t in x..y, derivWithin f (Icc 0 1) t = f y - f x := fun hx hy hxy ↦
    integral_eq_sub_of_hasDerivAt_of_le hxy (hfb.continuousOn_f.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
        rw [derivWithin_f_eq_deriv ht']; exact hfb.hasDerivAt_f ht')
      (((derivWithin_f_continuousOn hfb).mono (uIcc_subset_Icc hx hy)).intervalIntegrable)
  rcases le_total a b with hab | hba
  · exact hle ha hb hab
  · rw [integral_symm, hle hb ha hba, neg_sub]

private lemma intervalIntegral_congr_ne {a b c : ℝ} {F G : ℝ → ℝ}
    (h : ∀ x ∈ uIoc a b, x ≠ c → F x = G x) :
    ∫ x in a..b, F x = ∫ x in a..b, G x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ x ∂volume, x ≠ c := by rw [ae_iff]; simp
  filter_upwards [hae] with x hne hx; exact h x hx hne

private lemma image_comp_sub_Ioc {a b : ℝ} {F : ℝ → ℝ} :
    (fun φ ↦ F (a + b - φ)) '' Ioc a b = F '' Ico a b := by
  ext y; constructor
  · rintro ⟨φ, hφ, rfl⟩; exact ⟨a + b - φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨a + b - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring_nf⟩

private lemma sSup_neg_image {S : Set ℝ} {F : ℝ → ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow (F '' S)) :
    sSup ((fun x ↦ -F x) '' S) = -sInf (F '' S) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_neg : BddAbove ((fun x ↦ -F x) '' S) :=
    ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩)
  · rw [neg_le]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [neg_le]; exact le_csSup hbdd_neg ⟨x, hx, rfl⟩

private lemma continuousOn_Icc_union {a b c : ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn F (Icc a b)) (h2 : ContinuousOn F (Icc b c)) :
    ContinuousOn F (Icc a c) := by
  have hnot : ∀ {S T : Set ℝ} {x : ℝ}, IsClosed T → x ∈ S → x ∉ T →
      ContinuousWithinAt F S x → ContinuousWithinAt F (S ∪ T) x := fun {S T} {x} hT _ hxT hF ↦ by
    have heq : 𝓝[S ∪ T] x = 𝓝[S] x := nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
      Filter.eventually_of_mem (hT.isOpen_compl.mem_nhds hxT) fun y hy ↦
        ⟨fun h ↦ h.resolve_right hy, Or.inl⟩
    rwa [ContinuousWithinAt, heq]
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  rintro x (hx1 | hx2)
  · by_cases hxb : x ∈ Icc b c
    · exact (h1 x hx1).union (h2 x hxb)
    · exact hnot isClosed_Icc hx1 hxb (h1 x hx1)
  · by_cases hxb : x ∈ Icc a b
    · exact (h1 x hxb).union (h2 x hx2)
    · rw [union_comm]; exact hnot isClosed_Icc hx2 hxb (h2 x hx2)

private lemma intervalIntegrable_congr_Icc {a b : ℝ} {F G : ℝ → ℝ}
    (hab : a ≤ b) (hF : IntervalIntegrable F volume a b) (hEq : EqOn F G (Icc a b)) :
    IntervalIntegrable G volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hF ⊢
  exact hF.congr_fun (fun x hx ↦ hEq (Ioc_subset_Icc_self hx)) measurableSet_Ioc

private lemma sub1_hyps {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    0 < α ∧ ContinuousOn (hSub1 α f) (Icc 0 α) ∧ ContinuousOn (QSub1 α D g) (Icc 0 α) ∧
      (∀ φ ∈ Ioo 0 α, 0 < QSub1 α D g φ) ∧ QSub1 α D g 0 = 0 ∧ QSub1 α D g α = 0 ∧
      HasDerivWithinAt (QSub1 α D g) (deriv D α * g α) (Icc 0 α) 0 := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hα1 : α < 1 := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  have hmap : MapsTo (fun φ ↦ α - φ) (Icc 0 α) (Icc 0 1) := fun φ hφ ↦
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hsub_c : ContinuousOn (fun φ ↦ α - φ) (Icc 0 α) :=
    (continuous_const.sub continuous_id).continuousOn
  have hh_eq : hSub1 α f = fun φ ↦ -derivWithin f (Icc 0 1) (α - φ) := funext (hSub1_def α f)
  have hQ_eq : QSub1 α D g = fun φ ↦ -(D (α - φ) * g (α - φ)) := funext fun φ ↦ by
    rw [QSub1_def, DSub1_def, gSub1_def, mul_neg]
  have hQd : HasDerivWithinAt (QSub1 α D g) (deriv D α * g α) (Icc 0 α) 0 := by
    have hDg : HasDerivAt (fun u ↦ D u * g u) (deriv D α * g α) (α - 0) := by
      rw [sub_zero]; exact hasDerivAt_mul_D_g hfb ⟨h0α, hα1⟩ hfb.D_alpha_eq_zero
    have hcomp := (hDg.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub α)).neg
    rw [show -(deriv D α * g α * -1) = deriv D α * g α by ring] at hcomp
    exact hQ_eq ▸ hcomp.hasDerivWithinAt
  refine ⟨h0α, hh_eq ▸ ((derivWithin_f_continuousOn hfb).comp hsub_c hmap).neg,
    hQ_eq ▸ ((hfb.continuousOn_D.comp hsub_c hmap).mul (hfb.continuousOn_g.comp hsub_c hmap)).neg,
    fun φ hφ ↦ ?_, ?_, ?_, hQd⟩
  · rw [hQ_eq]; exact neg_pos.mpr
      (hfb.mul_D_g_neg_on_Ioo_zero_alpha ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
  · rw [hQ_eq]; dsimp only; rw [sub_zero, hfb.D_alpha_eq_zero, zero_mul, neg_zero]
  · rw [hQ_eq]; dsimp only; rw [sub_self, h.2.2.2.2.2.2.2.2.2.2.2.2.1, mul_zero, neg_zero]

private lemma sub2_hyps {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    α < γ ∧ ContinuousOn (hSub2 f) (Icc α γ) ∧ ContinuousOn (QSub2 D g) (Icc α γ) ∧
      (∀ φ ∈ Ioo α γ, 0 < QSub2 D g φ) ∧ QSub2 D g α = 0 ∧ QSub2 D g γ = 0 ∧
      HasDerivWithinAt (QSub2 D g) (deriv D α * g α) (Icc α γ) α := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hsub : Icc α γ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h.1.le (h.2.2.1.trans h.2.2.2.1).le
  have hh_eq : hSub2 f = fun φ ↦ -derivWithin f (Icc 0 1) φ := funext (hSub2_def f)
  have hQ_eq : QSub2 D g = fun φ ↦ D φ * g φ := funext fun φ ↦ by
    rw [QSub2_def, DSub2_def, gSub2_def, neg_mul_neg]
  refine ⟨h.2.1, hh_eq ▸ ((derivWithin_f_continuousOn hfb).mono hsub).neg,
    hQ_eq ▸ (hfb.continuousOn_D.mono hsub).mul (hfb.continuousOn_g.mono hsub),
    fun φ hφ ↦ hQ_eq ▸ hfb.mul_D_g_pos_on_Ioo_alpha_gamma hφ,
    by rw [hQ_eq]; dsimp only; rw [hfb.D_alpha_eq_zero, zero_mul],
    by rw [hQ_eq]; dsimp only; rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mul_zero],
    hQ_eq ▸ (hasDerivAt_mul_D_g hfb ⟨h.1, h.2.1.trans (h.2.2.1.trans h.2.2.2.1)⟩
      hfb.D_alpha_eq_zero).hasDerivWithinAt⟩

private lemma sub3_hyps {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    γ < β ∧ ContinuousOn (hSub3 γ β f) (Icc γ β) ∧ ContinuousOn (QSub3 γ β D g) (Icc γ β) ∧
      (∀ φ ∈ Ioo γ β, 0 < QSub3 γ β D g φ) ∧ QSub3 γ β D g γ = 0 ∧ QSub3 γ β D g β = 0 ∧
      HasDerivWithinAt (QSub3 γ β D g) (deriv D β * g β) (Icc γ β) γ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0γ : 0 < γ := h.1.trans h.2.1; have hγβ : γ < β := h.2.2.1; have hβ1 : β < 1 := h.2.2.2.1
  have hmap : MapsTo (fun φ ↦ γ + β - φ) (Icc γ β) (Icc 0 1) := fun φ hφ ↦
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hsub_c : ContinuousOn (fun φ ↦ γ + β - φ) (Icc γ β) :=
    (continuous_const.sub continuous_id).continuousOn
  have hh_eq : hSub3 γ β f = fun φ ↦ derivWithin f (Icc 0 1) (γ + β - φ) := funext (hSub3_def γ β f)
  have hQ_eq : QSub3 γ β D g = fun φ ↦ -(D (γ + β - φ) * g (γ + β - φ)) := funext fun φ ↦ by
    rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]
  have hQd : HasDerivWithinAt (QSub3 γ β D g) (deriv D β * g β) (Icc γ β) γ := by
    have hDg : HasDerivAt (fun u ↦ D u * g u) (deriv D β * g β) (γ + β - γ) := by
      rw [show γ + β - γ = β by ring]
      exact hasDerivAt_mul_D_g hfb ⟨h0γ.trans hγβ, hβ1⟩ hfb.D_beta_eq_zero
    have hcomp := (hDg.comp γ (by simpa using (hasDerivAt_id γ).const_sub (γ + β))).neg
    rw [show -(deriv D β * g β * -1) = deriv D β * g β by ring] at hcomp
    exact hQ_eq ▸ hcomp.hasDerivWithinAt
  refine ⟨hγβ, hh_eq ▸ (derivWithin_f_continuousOn hfb).comp hsub_c hmap,
    hQ_eq ▸ ((hfb.continuousOn_D.comp hsub_c hmap).mul (hfb.continuousOn_g.comp hsub_c hmap)).neg,
    fun φ hφ ↦ ?_, ?_, ?_, hQd⟩
  · rw [hQ_eq]; exact neg_pos.mpr
      (hfb.mul_D_g_neg_on_Ioo_gamma_beta ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
  · rw [hQ_eq]; dsimp only; rw [show γ + β - γ = β by ring, hfb.D_beta_eq_zero, zero_mul, neg_zero]
  · rw [hQ_eq]; dsimp only
    rw [show γ + β - β = γ by ring, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mul_zero, neg_zero]

private lemma sub4_hyps {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    β < 1 ∧ ContinuousOn (hSub4 f) (Icc β 1) ∧ ContinuousOn (QSub4 D g) (Icc β 1) ∧
      (∀ φ ∈ Ioo β 1, 0 < QSub4 D g φ) ∧ QSub4 D g β = 0 ∧ QSub4 D g 1 = 0 ∧
      HasDerivWithinAt (QSub4 D g) (deriv D β * g β) (Icc β 1) β := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0β : 0 < β := h.1.trans (h.2.1.trans h.2.2.1)
  have hsub : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0β.le le_rfl
  have hh_eq : hSub4 f = derivWithin f (Icc 0 1) := funext (hSub4_def f)
  have hQ_eq : QSub4 D g = fun φ ↦ D φ * g φ := funext (QSub4_def D g)
  refine ⟨h.2.2.2.1, hh_eq ▸ (derivWithin_f_continuousOn hfb).mono hsub,
    hQ_eq ▸ (hfb.continuousOn_D.mono hsub).mul (hfb.continuousOn_g.mono hsub),
    fun φ hφ ↦ hQ_eq ▸ hfb.mul_D_g_pos_on_Ioo_beta_one hφ,
    by rw [hQ_eq]; dsimp only; rw [hfb.D_beta_eq_zero, zero_mul],
    by rw [hQ_eq]; dsimp only; rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2, mul_zero],
    hQ_eq ▸ (hasDerivAt_mul_D_g hfb ⟨h0β, h.2.2.2.1⟩ hfb.D_beta_eq_zero).hasDerivWithinAt⟩

/-! ## Section 3: Threshold Finiteness and Subinterval Estimates -/

/-- The threshold speed set for the `[0, α]` subproblem is bounded above. -/
theorem bddAbove_sub1 {α γ β : ℝ} {f D g : ℝ → ℝ} (hfb : IsForwardBackwardBistable α γ β f D g) :
    BddAbove (singularThresholdSet 0 α (hSub1 α f) (QSub1 α D g)) :=
  let ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub1_hyps hfb
  bddAbove_singularThresholdSet_of_hasDerivWithinAt hσ hh hQ hQpos hQ1 hQ2 hQd

/-- The threshold speed set for the `[α, γ]` subproblem is bounded above. -/
theorem bddAbove_sub2 {α γ β : ℝ} {f D g : ℝ → ℝ} (hfb : IsForwardBackwardBistable α γ β f D g) :
    BddAbove (singularThresholdSet α γ (hSub2 f) (QSub2 D g)) :=
  let ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub2_hyps hfb
  bddAbove_singularThresholdSet_of_hasDerivWithinAt hσ hh hQ hQpos hQ1 hQ2 hQd

/-- The threshold speed set for the `[γ, β]` subproblem is bounded above. -/
theorem bddAbove_sub3 {α γ β : ℝ} {f D g : ℝ → ℝ} (hfb : IsForwardBackwardBistable α γ β f D g) :
    BddAbove (singularThresholdSet γ β (hSub3 γ β f) (QSub3 γ β D g)) :=
  let ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub3_hyps hfb
  bddAbove_singularThresholdSet_of_hasDerivWithinAt hσ hh hQ hQpos hQ1 hQ2 hQd

/-- The threshold speed set for the `[β, 1]` subproblem is bounded above. -/
theorem bddAbove_sub4 {α γ β : ℝ} {f D g : ℝ → ℝ} (hfb : IsForwardBackwardBistable α γ β f D g) :
    BddAbove (singularThresholdSet β 1 (hSub4 f) (QSub4 D g)) :=
  let ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub4_hyps hfb
  bddAbove_singularThresholdSet_of_hasDerivWithinAt hσ hh hQ hQpos hQ1 hQ2 hQd

private lemma integral_h_reflected {α γ β a b φ : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hφ : φ ∈ Ioc a b) :
    (∫ t in a..φ, derivWithin f (Icc 0 1) (a + b - t)) / (φ - a) =
      diffQuot f b (a + b - φ) := by
  rw [intervalIntegral.integral_comp_sub_left (derivWithin f (Icc 0 1)) (a + b),
    show a + b - a = b by ring,
    integral_derivWithin_f_eq hfb ⟨by linarith [hφ.2, ha.1], by linarith [hφ.1, hb.2]⟩ hb,
    diffQuot_of_ne f (by linarith [hφ.1])]
  have h1 : φ - a ≠ 0 := by linarith [hφ.1]
  have h2 : a + b - φ - b ≠ 0 := by linarith [hφ.1]
  field_simp [h1, h2]; ring

private lemma integral_Q_reflected {a b φ : ℝ} {D g : ℝ → ℝ}
    (hDb : D b = 0) (hφ : φ ∈ Ioc a b) :
    (∫ ψ in a..φ, -(D (a + b - ψ) * g (a + b - ψ)) / (ψ - a)) / (φ - a) =
      intMeanDiffQuot (fun u ↦ D u * g u) b (a + b - φ) := by
  have hrew : (fun ψ ↦ -(D (a + b - ψ) * g (a + b - ψ)) / (ψ - a)) =
      fun ψ ↦ (fun u ↦ -(D u * g u) / (b - u)) (a + b - ψ) := funext fun ψ ↦ by
    dsimp only; rw [show b - (a + b - ψ) = ψ - a by ring]
  rw [hrew, intervalIntegral.integral_comp_sub_left (fun u ↦ -(D u * g u) / (b - u)) (a + b),
    show a + b - a = b by ring]
  have hcongr : ∫ u in (a + b - φ)..b, -(D u * g u) / (b - u) =
      ∫ u in (a + b - φ)..b, diffQuot (fun u ↦ D u * g u) b u :=
    intervalIntegral_congr_ne (c := b) fun u _ hu ↦ by
      rw [diffQuot_of_ne _ hu, hDb, zero_mul, sub_zero]
      have h1 : b - u ≠ 0 := sub_ne_zero.mpr hu.symm
      have h2 : u - b ≠ 0 := sub_ne_zero.mpr hu
      field_simp [h1, h2]; ring
  rw [hcongr, intervalIntegral.integral_symm, intMeanDiffQuot_of_ne _ (by linarith [hφ.1])]
  have h1 : φ - a ≠ 0 := by linarith [hφ.1]
  have h2 : a + b - φ - b ≠ 0 := by linarith [hφ.1]
  field_simp [h1, h2]; ring

private lemma integral_Q_direct {a b φ : ℝ} {D g : ℝ → ℝ}
    (hDa : D a = 0) (hφ : φ ∈ Ioc a b) :
    (∫ ψ in a..φ, D ψ * g ψ / (ψ - a)) / (φ - a) =
      intMeanDiffQuot (fun u ↦ D u * g u) a φ := by
  have hcongr : ∫ ψ in a..φ, D ψ * g ψ / (ψ - a) =
      ∫ ψ in a..φ, diffQuot (fun u ↦ D u * g u) a ψ :=
    intervalIntegral_congr_ne (c := a) fun ψ _ hψ ↦ by
      rw [diffQuot_of_ne _ hψ, hDa, zero_mul, sub_zero]
  rw [hcongr, intMeanDiffQuot_of_ne _ hφ.1.ne']

/-- Two-sided difference-quotient bounds on `c*_{0,α}`. -/
theorem cStar0Alpha_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    sInf (diffQuot f α '' Ico 0 α) -
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Ico 0 α) ≤
      cStar0Alpha α f D g ∧
    cStar0Alpha α f D g ≤
      min (sInf (diffQuot f α '' Ico 0 α)) (deriv f α - 2 * Real.sqrt (deriv D α * g α)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hα1 : α < 1 := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  obtain ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub1_hyps hfb
  have hbdd := bddAbove_sub1 hfb
  have hInt_h : ∀ φ ∈ Ioc 0 α,
      (∫ t in (0 : ℝ)..φ, hSub1 α f t) / (φ - 0) = -diffQuot f α (α - φ) := fun φ hφ ↦ by
    rw [show hSub1 α f = fun t ↦ -derivWithin f (Icc 0 1) (0 + α - t) from
        funext fun t ↦ by rw [hSub1_def, zero_add],
      intervalIntegral.integral_neg, neg_div]
    simpa [zero_add] using congrArg Neg.neg
      (integral_h_reflected hfb ⟨le_rfl, zero_le_one⟩ ⟨h0α.le, hα1.le⟩ hφ)
  have hInt_Q : ∀ φ ∈ Ioc 0 α,
      (∫ ψ in (0 : ℝ)..φ, QSub1 α D g ψ / (ψ - 0)) / (φ - 0) =
        intMeanDiffQuot (fun u ↦ D u * g u) α (α - φ) := fun φ hφ ↦ by
    rw [show (fun ψ ↦ QSub1 α D g ψ / (ψ - 0)) =
      fun ψ ↦ -(D (0 + α - ψ) * g (0 + α - ψ)) / (ψ - 0) from
      funext fun ψ ↦ by rw [QSub1_def, DSub1_def, gSub1_def, zero_add, mul_neg]]
    simpa [zero_add] using integral_Q_reflected hfb.D_alpha_eq_zero hφ
  have hbdd_dq : BddBelow (diffQuot f α '' Ico 0 α) :=
    ((isCompact_Icc.image_of_continuousOn
      (continuousOn_diffQuot h.2.2.2.2.1 ⟨h0α, hα1⟩)).bddBelow).mono
      (image_mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hα1.le)))
  have hne : (Ico (0 : ℝ) α).Nonempty := ⟨0, left_mem_Ico.mpr h0α⟩
  constructor
  · have hup := singularThreshold_le_sup_add_two_sqrt hσ hh hQ hQpos hQ1 hQ2 hQd
    have himg_h : (fun φ ↦ (∫ t in (0 : ℝ)..φ, hSub1 α f t) / (φ - 0)) '' Ioc 0 α =
        (fun s ↦ -diffQuot f α s) '' Ico 0 α := by
      rw [← image_comp_sub_Ioc (a := 0) (b := α) (F := fun s ↦ -diffQuot f α s)]
      exact image_congr fun φ hφ ↦ by simpa [zero_add] using hInt_h φ hφ
    have himg_Q :
        (fun φ ↦ Real.sqrt ((∫ ψ in (0 : ℝ)..φ, QSub1 α D g ψ / (ψ - 0)) / (φ - 0))) '' Ioc 0 α =
          (fun s ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α s)) '' Ico 0 α := by
      rw [← image_comp_sub_Ioc (a := 0) (b := α)
        (F := fun s ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α s))]
      exact image_congr fun φ hφ ↦ by simpa [zero_add] using congrArg Real.sqrt (hInt_Q φ hφ)
    rw [himg_h, himg_Q, sSup_neg_image hne hbdd_dq] at hup; rw [cStar0Alpha_def]; linarith
  · refine le_min (le_csInf (hne.image _) ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hφ : α - s ∈ Ioc 0 α := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hlo := diffQuot_integral_le_singularThreshold hσ hh hQ hQpos hQ2 hbdd (α - s) hφ
      rw [hInt_h (α - s) hφ, sub_sub_cancel] at hlo; rw [cStar0Alpha_def]; linarith
    · have hlo := (add_two_sqrt_le_singularThreshold hσ hh hQ hQpos hQ1 hQ2 hQd hbdd).2
      rw [hSub1_def, sub_zero, derivWithin_f_eq_deriv ⟨h0α, hα1⟩] at hlo
      rw [cStar0Alpha_def]; linarith

/-- Two-sided difference-quotient bounds on `c*_{α,γ}`. -/
theorem cStarAlphaGamma_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    sInf (diffQuot f α '' Ioc α γ) -
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) α φ)) '' Ioc α γ) ≤
      cStarAlphaGamma α γ f D g ∧
    cStarAlphaGamma α γ f D g ≤
      min (sInf (diffQuot f α '' Ioc α γ)) (deriv f α - 2 * Real.sqrt (deriv D α * g α)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hγ1 : γ < 1 := h.2.2.1.trans h.2.2.2.1; have hα1 : α < 1 := hαγ.trans hγ1
  obtain ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub2_hyps hfb
  have hbdd := bddAbove_sub2 hfb
  have hInt_h : ∀ φ ∈ Ioc α γ, (∫ t in α..φ, hSub2 f t) / (φ - α) = -diffQuot f α φ := fun φ hφ ↦ by
    rw [show hSub2 f = fun t ↦ -derivWithin f (Icc 0 1) t from funext (hSub2_def f),
      intervalIntegral.integral_neg,
      integral_derivWithin_f_eq hfb ⟨h0α.le, hα1.le⟩ ⟨(h0α.trans hφ.1).le, hφ.2.trans hγ1.le⟩,
      diffQuot_of_ne f hφ.1.ne', neg_div]
  have hInt_Q : ∀ φ ∈ Ioc α γ,
      (∫ ψ in α..φ, QSub2 D g ψ / (ψ - α)) / (φ - α) =
        intMeanDiffQuot (fun u ↦ D u * g u) α φ := fun φ hφ ↦ by
    rw [show (fun ψ ↦ QSub2 D g ψ / (ψ - α)) = fun ψ ↦ D ψ * g ψ / (ψ - α) from
      funext fun ψ ↦ by rw [QSub2_def, DSub2_def, gSub2_def, neg_mul_neg]]
    exact integral_Q_direct hfb.D_alpha_eq_zero hφ
  have hbdd_dq : BddBelow (diffQuot f α '' Ioc α γ) :=
    ((isCompact_Icc.image_of_continuousOn
      (continuousOn_diffQuot h.2.2.2.2.1 ⟨h0α, hα1⟩)).bddBelow).mono
      (image_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc h0α.le hγ1.le)))
  have hne : (Ioc α γ).Nonempty := ⟨γ, right_mem_Ioc.mpr hαγ⟩
  constructor
  · have hup := singularThreshold_le_sup_add_two_sqrt hσ hh hQ hQpos hQ1 hQ2 hQd
    rw [image_congr hInt_h, image_congr fun φ hφ ↦ congrArg Real.sqrt (hInt_Q φ hφ),
      sSup_neg_image hne hbdd_dq] at hup; rw [cStarAlphaGamma_def]; linarith
  · refine le_min (le_csInf (hne.image _) ?_) ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      have hlo := diffQuot_integral_le_singularThreshold hσ hh hQ hQpos hQ2 hbdd φ hφ
      rw [hInt_h φ hφ] at hlo; rw [cStarAlphaGamma_def]; linarith
    · have hlo := (add_two_sqrt_le_singularThreshold hσ hh hQ hQpos hQ1 hQ2 hQd hbdd).2
      rw [hSub2_def, derivWithin_f_eq_deriv ⟨h0α, hα1⟩] at hlo; rw [cStarAlphaGamma_def]; linarith

/-- Two-sided difference-quotient bounds on `c*_{γ,β}`. -/
theorem cStarGammaBeta_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    max (sSup (diffQuot f β '' Ico γ β)) (deriv f β + 2 * Real.sqrt (deriv D β * g β)) ≤
      cStarGammaBeta γ β f D g ∧
    cStarGammaBeta γ β f D g ≤
      sSup (diffQuot f β '' Ico γ β) +
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Ico γ β) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0γ : 0 < γ := h.1.trans h.2.1; have hγβ : γ < β := h.2.2.1
  have hβ1 : β < 1 := h.2.2.2.1; have h0β : 0 < β := h0γ.trans hγβ
  obtain ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub3_hyps hfb
  have hbdd := bddAbove_sub3 hfb
  have hInt_h : ∀ φ ∈ Ioc γ β,
      (∫ t in γ..φ, hSub3 γ β f t) / (φ - γ) = diffQuot f β (γ + β - φ) := fun φ hφ ↦ by
    rw [show hSub3 γ β f = fun t ↦ derivWithin f (Icc 0 1) (γ + β - t) from
      funext (hSub3_def γ β f)]
    exact integral_h_reflected hfb ⟨h0γ.le, (hγβ.trans hβ1).le⟩ ⟨h0β.le, hβ1.le⟩ hφ
  have hInt_Q : ∀ φ ∈ Ioc γ β,
      (∫ ψ in γ..φ, QSub3 γ β D g ψ / (ψ - γ)) / (φ - γ) =
        intMeanDiffQuot (fun u ↦ D u * g u) β (γ + β - φ) := fun φ hφ ↦ by
    rw [show (fun ψ ↦ QSub3 γ β D g ψ / (ψ - γ)) =
      fun ψ ↦ -(D (γ + β - ψ) * g (γ + β - ψ)) / (ψ - γ) from
      funext fun ψ ↦ by rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]]
    exact integral_Q_reflected hfb.D_beta_eq_zero hφ
  have hne : (Ico γ β).Nonempty := ⟨γ, left_mem_Ico.mpr hγβ⟩
  constructor
  · refine max_le (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hφ : γ + β - s ∈ Ioc γ β := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hlo := diffQuot_integral_le_singularThreshold hσ hh hQ hQpos hQ2 hbdd (γ + β - s) hφ
      rw [hInt_h (γ + β - s) hφ, show γ + β - (γ + β - s) = s by ring] at hlo
      rwa [cStarGammaBeta_def]
    · have hlo := (add_two_sqrt_le_singularThreshold hσ hh hQ hQpos hQ1 hQ2 hQd hbdd).2
      rw [hSub3_def, show γ + β - γ = β by ring, derivWithin_f_eq_deriv ⟨h0β, hβ1⟩] at hlo
      rwa [cStarGammaBeta_def]
  · have hup := singularThreshold_le_sup_add_two_sqrt hσ hh hQ hQpos hQ1 hQ2 hQd
    rw [image_congr hInt_h, image_congr fun φ hφ ↦ congrArg Real.sqrt (hInt_Q φ hφ),
      image_comp_sub_Ioc (a := γ) (b := β) (F := diffQuot f β),
      image_comp_sub_Ioc (a := γ) (b := β)
        (F := fun s ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β s))] at hup
    rwa [cStarGammaBeta_def]

/-- Two-sided difference-quotient bounds on `c*_{β,1}`. -/
theorem cStarBetaOne_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    max (sSup (diffQuot f β '' Ioc β 1)) (deriv f β + 2 * Real.sqrt (deriv D β * g β)) ≤
      cStarBetaOne β f D g ∧
    cStarBetaOne β f D g ≤
      sSup (diffQuot f β '' Ioc β 1) +
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) β φ)) '' Ioc β 1) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0β : 0 < β := h.1.trans (h.2.1.trans h.2.2.1); have hβ1 : β < 1 := h.2.2.2.1
  obtain ⟨hσ, hh, hQ, hQpos, hQ1, hQ2, hQd⟩ := sub4_hyps hfb
  have hbdd := bddAbove_sub4 hfb
  have hInt_h : ∀ φ ∈ Ioc β 1, (∫ t in β..φ, hSub4 f t) / (φ - β) = diffQuot f β φ := fun φ hφ ↦ by
    rw [show hSub4 f = derivWithin f (Icc 0 1) from funext (hSub4_def f),
      integral_derivWithin_f_eq hfb ⟨h0β.le, hβ1.le⟩ ⟨(h0β.trans hφ.1).le, hφ.2⟩,
      diffQuot_of_ne f hφ.1.ne']
  have hInt_Q : ∀ φ ∈ Ioc β 1,
      (∫ ψ in β..φ, QSub4 D g ψ / (ψ - β)) / (φ - β) =
        intMeanDiffQuot (fun u ↦ D u * g u) β φ := fun φ hφ ↦ by
    rw [show (fun ψ ↦ QSub4 D g ψ / (ψ - β)) = fun ψ ↦ D ψ * g ψ / (ψ - β) from
      funext fun ψ ↦ by rw [QSub4_def]]
    exact integral_Q_direct hfb.D_beta_eq_zero hφ
  have hne : (Ioc β 1).Nonempty := ⟨1, right_mem_Ioc.mpr hβ1⟩
  constructor
  · refine max_le (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      have hlo := diffQuot_integral_le_singularThreshold hσ hh hQ hQpos hQ2 hbdd φ hφ
      rw [hInt_h φ hφ] at hlo; rwa [cStarBetaOne_def]
    · have hlo := (add_two_sqrt_le_singularThreshold hσ hh hQ hQpos hQ1 hQ2 hQd hbdd).2
      rw [hSub4_def, derivWithin_f_eq_deriv ⟨h0β, hβ1⟩] at hlo; rwa [cStarBetaOne_def]
  · have hup := singularThreshold_le_sup_add_two_sqrt hσ hh hQ hQpos hQ1 hQ2 hQd
    rw [image_congr hInt_h, image_congr fun φ hφ ↦ congrArg Real.sqrt (hInt_Q φ hφ)] at hup
    rwa [cStarBetaOne_def]

/-! ## Section 4: Solvability of the Singular First-Order BVP -/

private lemma singularThreshold_le_of_left_zero {σ₁ σ₂ c : ℝ} {h Q w : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q))
    (hw : IsSingularSubSol σ₁ σ₂ h Q c w) (hw1 : w σ₁ = 0) :
    singularThreshold σ₁ σ₂ h Q ≤ c := by
  have hζ := isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2
  have hle := hw.le_of_le_right hQ_pos hζ le_rfl
    (by rw [singularSubSol_right hσ hh hQ hQ_pos hQ2]
        exact hw.nonpos_on_Icc hσ σ₂ (right_mem_Icc.mpr hσ.le))
    σ₁ (left_mem_Icc.mpr hσ.le)
  rw [hw1] at hle
  exact (singularSubSol_left_eq_zero_iff hσ hh hQ hQ_pos hQ2 hbdd).mp
    (le_antisymm (hζ.nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le)) hle)

/-- Any speed `c` admitting a solution `z` to the singular first-order BVP lies in `[c₁, c₀]`. -/
theorem isSingularBVP_speed_mem_Icc {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z) :
    c ∈ Icc (speedC1 γ β f D g) (speedC0 α γ f D g) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hγβ : γ < β := h.2.2.1; have hβ1 : β < 1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  obtain ⟨hz_cont, _, hzα, hzβ, _, hz_neg1, hz_pos2, hz_neg3, _⟩ := isSingularBVP_iff.mp hz
  have hle1 : c ≤ cStar0Alpha α f D g := by
    obtain ⟨hσ, hh, hQ, hQpos, _, hQ2, _⟩ := sub1_hyps hfb
    have hw : IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) (fun φ ↦ z (α - φ)) := by
      rw [IsSingularSubSol_iff]
      refine ⟨hz_cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun φ hφ ↦ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩), fun φ hφ ↦ ?_⟩
      have hu : α - φ ∈ Ioo 0 α := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      refine ⟨hz_neg1 (α - φ) hu, ?_⟩
      have hd := (hz.hasDerivAt_of_mem hfb (Or.inl (Or.inl hu))).comp φ
        (by simpa using (hasDerivAt_id φ).const_sub α)
      have hval : (deriv f (α - φ) - c - D (α - φ) * g (α - φ) / z (α - φ)) * (-1) =
          hSub1 α f φ - (-c) - QSub1 α D g φ / z (α - φ) := by
        rw [hSub1_def, QSub1_def, DSub1_def, gSub1_def,
          derivWithin_f_eq_deriv ⟨hu.1, hu.2.trans (hαβ.trans hβ1)⟩]; ring
      rwa [hval] at hd
    have hthr := singularThreshold_le_of_left_zero hσ hh hQ hQpos hQ2 (bddAbove_sub1 hfb) hw
      (by simpa using hzα)
    rw [cStar0Alpha_def]; linarith
  have hle2 : c ≤ cStarAlphaGamma α γ f D g := by
    obtain ⟨hσ, hh, hQ, hQpos, _, hQ2, _⟩ := sub2_hyps hfb
    have hw : IsSingularSubSol α γ (hSub2 f) (QSub2 D g) (-c) (fun φ ↦ -z φ) := by
      rw [IsSingularSubSol_iff]
      refine ⟨(hz_cont.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).neg, fun φ hφ ↦ ?_⟩
      have hu : φ ∈ Ioo α β := ⟨hφ.1, hφ.2.trans hγβ⟩
      refine ⟨neg_lt_zero.mpr (hz_pos2 φ hu), ?_⟩
      have hd := (hz.hasDerivAt_of_mem hfb (Or.inl (Or.inr hu))).neg
      have hval : -(deriv f φ - c - D φ * g φ / z φ) =
          hSub2 f φ - (-c) - QSub2 D g φ / (-z φ) := by
        rw [hSub2_def, QSub2_def, DSub2_def, gSub2_def, neg_mul_neg,
          derivWithin_f_eq_deriv ⟨h0α.trans hφ.1, hφ.2.trans (hγβ.trans hβ1)⟩, div_neg]; ring
      rwa [hval] at hd
    have hthr := singularThreshold_le_of_left_zero hσ hh hQ hQpos hQ2 (bddAbove_sub2 hfb) hw
      (by simp [hzα])
    rw [cStarAlphaGamma_def]; linarith
  have hge3 : cStarGammaBeta γ β f D g ≤ c := by
    obtain ⟨hσ, hh, hQ, hQpos, _, hQ2, _⟩ := sub3_hyps hfb
    have hw : IsSingularSubSol γ β (hSub3 γ β f) (QSub3 γ β D g) c
        (fun φ ↦ -z (γ + β - φ)) := by
      rw [IsSingularSubSol_iff]
      refine ⟨(hz_cont.comp (continuous_const.sub continuous_id).continuousOn (fun φ hφ ↦ by
        dsimp only [Pi.sub_apply, id_eq]
        exact ⟨by linarith [hφ.2, h0α, hαγ], by linarith [hφ.1, hβ1]⟩)).neg, fun φ hφ ↦ ?_⟩
      have hu : γ + β - φ ∈ Ioo α β := ⟨by linarith [hφ.2, hαγ], by linarith [hφ.1]⟩
      refine ⟨neg_lt_zero.mpr (hz_pos2 (γ + β - φ) hu), ?_⟩
      have hd := ((hz.hasDerivAt_of_mem hfb (Or.inl (Or.inr hu))).comp φ
        (by simpa using (hasDerivAt_id φ).const_sub (γ + β))).neg
      have hval : -((deriv f (γ + β - φ) - c -
            D (γ + β - φ) * g (γ + β - φ) / z (γ + β - φ)) * (-1)) =
          hSub3 γ β f φ - c - QSub3 γ β D g φ / (-z (γ + β - φ)) := by
        rw [hSub3_def, QSub3_def, DSub3_def, gSub3_def, neg_mul,
          derivWithin_f_eq_deriv ⟨h0α.trans hu.1, hu.2.trans hβ1⟩, div_neg, neg_div]; ring
      rwa [hval] at hd
    exact cStarGammaBeta_def γ β f D g ▸ singularThreshold_le_of_left_zero hσ hh hQ hQpos hQ2
      (bddAbove_sub3 hfb) hw (by rw [show γ + β - γ = β by ring, hzβ, neg_zero])
  have hge4 : cStarBetaOne β f D g ≤ c := by
    obtain ⟨hσ, hh, hQ, hQpos, _, hQ2, _⟩ := sub4_hyps hfb
    have hw : IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c z := by
      rw [IsSingularSubSol_iff]
      refine ⟨hz_cont.mono (Icc_subset_Icc (h0α.trans hαβ).le le_rfl), fun φ hφ ↦
        ⟨hz_neg3 φ hφ, ?_⟩⟩
      have hd := hz.hasDerivAt_of_mem hfb (Or.inr hφ)
      have hval : deriv f φ - c - D φ * g φ / z φ = hSub4 f φ - c - QSub4 D g φ / z φ := by
        rw [hSub4_def, QSub4_def, derivWithin_f_eq_deriv ⟨(h0α.trans hαβ).trans hφ.1, hφ.2⟩]
      rwa [hval] at hd
    exact cStarBetaOne_def β f D g ▸
      singularThreshold_le_of_left_zero hσ hh hQ hQpos hQ2 (bddAbove_sub4 hfb) hw hzβ
  rw [speedC1_def, speedC0_def]; exact ⟨max_le hge3 hge4, le_min hle1 hle2⟩

/-- If `c₀ < c₁`, then the singular first-order BVP admits no solution for any wave speed. -/
theorem not_exists_isSingularBVP_of_gt {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hgt : speedC0 α γ f D g < speedC1 γ β f D g) :
    ¬ ∃ c z, IsSingularBVP α β f D g c z := fun ⟨_, _, hz⟩ ↦
  not_lt.mpr (isSingularBVP_speed_mem_Icc hfb hz).1
    ((isSingularBVP_speed_mem_Icc hfb hz).2.trans_lt hgt)

private lemma integral_quot_comp_sub {F w : ℝ → ℝ} {c b φ : ℝ} :
    ∫ t in (c - φ)..b, F t / w t = ∫ σ in (c - b)..φ, F (c - σ) / w (c - σ) := by
  have hrew : (fun t ↦ F t / w t) = fun t ↦ (fun σ ↦ F (c - σ) / w (c - σ)) (c - t) :=
    funext fun t ↦ by dsimp only; rw [sub_sub_cancel]
  rw [hrew, intervalIntegral.integral_comp_sub_left (fun σ ↦ F (c - σ) / w (c - σ)) c,
    sub_sub_cancel]

private lemma pasted_seg1_int {α γ β c : ℝ} {f D g w₁ z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hw₁ : IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) w₁)
    (hz_eq : EqOn z (fun u ↦ w₁ (α - u)) (Icc 0 α)) :
    IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 α ∧
      ∀ φ ∈ Icc 0 α,
        z φ - z 0 = (f φ - f 0) - c * (φ - 0) - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hα1 : α < 1 := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  obtain ⟨hσ1, hh1, hQ1, hQpos1, _, _, _⟩ := sub1_hyps hfb
  have hQ_eq : ∀ σ ∈ Icc 0 α, -(QSub1 α D g (α - σ) / w₁ (α - σ)) = D σ * g σ / z σ := by
    intro σ hσ; rw [hz_eq hσ]; dsimp only
    rw [QSub1_def, DSub1_def, gSub1_def, sub_sub_cancel, mul_neg, neg_div, neg_neg]
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · have hraw := ((hw₁.intervalIntegrable_div hσ1 hh1 hQ1 hQpos1).comp_sub_left α).symm
    rw [sub_self, sub_zero] at hraw; exact intervalIntegrable_congr_Icc h0α.le hraw.neg hQ_eq
  · have hid := hw₁.integral_eq (a := α - φ) (b := α) hσ1 hh1 hQ1 hQpos1
      ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ (right_mem_Icc.mpr h0α.le)
    have h1 : ∫ t in (α - φ)..α, hSub1 α f t = -(f φ - f 0) := by
      rw [show hSub1 α f = fun t ↦ -derivWithin f (Icc 0 1) (α - t) from funext (hSub1_def α f),
        intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (derivWithin f (Icc 0 1)) α, sub_self,
        sub_sub_cancel,
        integral_derivWithin_f_eq hfb ⟨le_rfl, zero_le_one⟩ ⟨hφ.1, hφ.2.trans hα1.le⟩]
    have h2 : ∫ t in (α - φ)..α, QSub1 α D g t / w₁ t = -∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ := by
      rw [integral_quot_comp_sub, sub_self, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun σ hσ ↦ neg_eq_iff_eq_neg.mp
        (hQ_eq σ ⟨(uIcc_of_le hφ.1 ▸ hσ).1, (uIcc_of_le hφ.1 ▸ hσ).2.trans hφ.2⟩)
    have hz0 : w₁ α = z 0 := by rw [hz_eq (left_mem_Icc.mpr h0α.le)]; dsimp only; rw [sub_zero]
    have hwφ : w₁ (α - φ) = z φ := (hz_eq hφ).symm
    rw [h1, h2, hz0, hwφ] at hid; linarith

private lemma pasted_seg2_int {α γ β c : ℝ} {f D g w₂ z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hw₂ : IsSingularSubSol α γ (hSub2 f) (QSub2 D g) (-c) w₂)
    (hz_eq : EqOn z (fun u ↦ -w₂ u) (Icc α γ)) :
    IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume α γ ∧
      ∀ φ ∈ Icc α γ,
        z φ - z α = (f φ - f α) - c * (φ - α) - ∫ σ in α..φ, D σ * g σ / z σ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hγ1 : γ < 1 := h.2.2.1.trans h.2.2.2.1; have hα1 : α < 1 := hαγ.trans hγ1
  obtain ⟨hσ2, hh2, hQ2, hQpos2, _, _, _⟩ := sub2_hyps hfb
  have hQ_eq : ∀ σ ∈ Icc α γ, -(QSub2 D g σ / w₂ σ) = D σ * g σ / z σ := by
    intro σ hσ; rw [hz_eq hσ]; dsimp only
    rw [QSub2_def, DSub2_def, gSub2_def, neg_mul_neg, div_neg]
  refine ⟨intervalIntegrable_congr_Icc hαγ.le
    (hw₂.intervalIntegrable_div hσ2 hh2 hQ2 hQpos2).neg hQ_eq, fun φ hφ ↦ ?_⟩
  have hid := hw₂.integral_eq (a := α) (b := φ) hσ2 hh2 hQ2 hQpos2 (left_mem_Icc.mpr hαγ.le) hφ
  have h1 : ∫ t in α..φ, hSub2 f t = -(f φ - f α) := by
    rw [show hSub2 f = fun t ↦ -derivWithin f (Icc 0 1) t from funext (hSub2_def f),
      intervalIntegral.integral_neg,
      integral_derivWithin_f_eq hfb ⟨h0α.le, hα1.le⟩ ⟨h0α.le.trans hφ.1, hφ.2.trans hγ1.le⟩]
  have h2 : ∫ t in α..φ, QSub2 D g t / w₂ t = -∫ σ in α..φ, D σ * g σ / z σ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun σ hσ ↦ neg_eq_iff_eq_neg.mp
      (hQ_eq σ ⟨(uIcc_of_le hφ.1 ▸ hσ).1, (uIcc_of_le hφ.1 ▸ hσ).2.trans hφ.2⟩)
  have hwα : w₂ α = -z α := by rw [hz_eq (left_mem_Icc.mpr hαγ.le)]; dsimp only; rw [neg_neg]
  have hwφ : w₂ φ = -z φ := by rw [hz_eq hφ]; dsimp only; rw [neg_neg]
  rw [h1, h2, hwα, hwφ] at hid; linarith

private lemma pasted_seg3_int {α γ β c : ℝ} {f D g w₃ z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hw₃ : IsSingularSubSol γ β (hSub3 γ β f) (QSub3 γ β D g) c w₃)
    (hz_eq : EqOn z (fun u ↦ -w₃ (γ + β - u)) (Icc γ β)) :
    IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume γ β ∧
      ∀ φ ∈ Icc γ β,
        z φ - z γ = (f φ - f γ) - c * (φ - γ) - ∫ σ in γ..φ, D σ * g σ / z σ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0γ : 0 < γ := h.1.trans h.2.1; have hγβ : γ < β := h.2.2.1
  have hβ1 : β < 1 := h.2.2.2.1; have hγ1 : γ < 1 := hγβ.trans hβ1
  obtain ⟨hσ3, hh3, hQ3, hQpos3, _, _, _⟩ := sub3_hyps hfb
  have hQ_eq : ∀ σ ∈ Icc γ β, QSub3 γ β D g (γ + β - σ) / w₃ (γ + β - σ) = D σ * g σ / z σ := by
    intro σ hσ; rw [hz_eq hσ]; dsimp only
    rw [QSub3_def, DSub3_def, gSub3_def, show γ + β - (γ + β - σ) = σ by ring,
      neg_mul, neg_div, div_neg]
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · have hraw := ((hw₃.intervalIntegrable_div hσ3 hh3 hQ3 hQpos3).comp_sub_left (γ + β)).symm
    rw [show γ + β - β = γ by ring, show γ + β - γ = β by ring] at hraw
    exact intervalIntegrable_congr_Icc hγβ.le hraw hQ_eq
  · have hid := hw₃.integral_eq (a := γ + β - φ) (b := β) hσ3 hh3 hQ3 hQpos3
      ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ (right_mem_Icc.mpr hγβ.le)
    have h1 : ∫ t in (γ + β - φ)..β, hSub3 γ β f t = f φ - f γ := by
      rw [show hSub3 γ β f = fun t ↦ derivWithin f (Icc 0 1) (γ + β - t) from
          funext (hSub3_def γ β f),
        intervalIntegral.integral_comp_sub_left (derivWithin f (Icc 0 1)) (γ + β),
        show γ + β - β = γ by ring, show γ + β - (γ + β - φ) = φ by ring,
        integral_derivWithin_f_eq hfb ⟨h0γ.le, hγ1.le⟩ ⟨h0γ.le.trans hφ.1, hφ.2.trans hβ1.le⟩]
    have h2 : ∫ t in (γ + β - φ)..β, QSub3 γ β D g t / w₃ t = ∫ σ in γ..φ, D σ * g σ / z σ := by
      rw [integral_quot_comp_sub, show γ + β - β = γ by ring]
      exact intervalIntegral.integral_congr fun σ hσ ↦
        hQ_eq σ ⟨(uIcc_of_le hφ.1 ▸ hσ).1, (uIcc_of_le hφ.1 ▸ hσ).2.trans hφ.2⟩
    have hwβ : w₃ β = -z γ := by
      rw [hz_eq (left_mem_Icc.mpr hγβ.le)]; dsimp only; rw [show γ + β - γ = β by ring, neg_neg]
    have hwφ : w₃ (γ + β - φ) = -z φ := by rw [hz_eq hφ]; dsimp only; rw [neg_neg]
    rw [h1, h2, hwβ, hwφ] at hid; linarith

private lemma pasted_seg4_int {α γ β c : ℝ} {f D g w₄ z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hw₄ : IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c w₄)
    (hz_eq : EqOn z w₄ (Icc β 1)) :
    IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume β 1 ∧
      ∀ φ ∈ Icc β 1,
        z φ - z β = (f φ - f β) - c * (φ - β) - ∫ σ in β..φ, D σ * g σ / z σ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0β : 0 < β := h.1.trans (h.2.1.trans h.2.2.1); have hβ1 : β < 1 := h.2.2.2.1
  obtain ⟨hσ4, hh4, hQ4, hQpos4, _, _, _⟩ := sub4_hyps hfb
  refine ⟨intervalIntegrable_congr_Icc hβ1.le (hw₄.intervalIntegrable_div hσ4 hh4 hQ4 hQpos4)
    (fun σ hσ ↦ by rw [hz_eq hσ, QSub4_def]), fun φ hφ ↦ ?_⟩
  have hid := hw₄.integral_eq (a := β) (b := φ) hσ4 hh4 hQ4 hQpos4 (left_mem_Icc.mpr hβ1.le) hφ
  have h1 : ∫ t in β..φ, hSub4 f t = f φ - f β := by
    rw [show hSub4 f = derivWithin f (Icc 0 1) from funext (hSub4_def f),
      integral_derivWithin_f_eq hfb ⟨h0β.le, hβ1.le⟩ ⟨h0β.le.trans hφ.1, hφ.2⟩]
  have h2 : ∫ t in β..φ, QSub4 D g t / w₄ t = ∫ σ in β..φ, D σ * g σ / z σ :=
    intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [hz_eq ⟨(uIcc_of_le hφ.1 ▸ hσ).1, (uIcc_of_le hφ.1 ▸ hσ).2.trans hφ.2⟩, QSub4_def]
  rw [h1, h2, ← hz_eq hφ, ← hz_eq (left_mem_Icc.mpr hβ1.le)] at hid; exact hid

private lemma paste_four_intEq {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγβ : γ < β) (hβ1 : β < 1) (hz0 : z 0 = 0)
    (h1 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 α ∧
      ∀ φ ∈ Icc 0 α, z φ - z 0 = (f φ - f 0) - c * (φ - 0) - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ)
    (h2 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume α γ ∧
      ∀ φ ∈ Icc α γ, z φ - z α = (f φ - f α) - c * (φ - α) - ∫ σ in α..φ, D σ * g σ / z σ)
    (h3 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume γ β ∧
      ∀ φ ∈ Icc γ β, z φ - z γ = (f φ - f γ) - c * (φ - γ) - ∫ σ in γ..φ, D σ * g σ / z σ)
    (h4 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume β 1 ∧
      ∀ φ ∈ Icc β 1, z φ - z β = (f φ - f β) - c * (φ - β) - ∫ σ in β..φ, D σ * g σ / z σ) :
    ∀ φ ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 φ ∧
      z φ = (f φ - f 0) - c * φ - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ := by
  have hint01 := ((h1.1.trans h2.1).trans h3.1).trans h4.1
  have hint_sub : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume a b := fun ha hb ↦
    hint01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)
  have hαI : α ∈ Icc (0 : ℝ) 1 := ⟨h0α.le, (hαγ.trans (hγβ.trans hβ1)).le⟩
  have hγI : γ ∈ Icc (0 : ℝ) 1 := ⟨(h0α.trans hαγ).le, (hγβ.trans hβ1).le⟩
  have hβI : β ∈ Icc (0 : ℝ) 1 := ⟨(h0α.trans (hαγ.trans hγβ)).le, hβ1.le⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hstep : ∀ {a φ : ℝ}, a ∈ Icc (0 : ℝ) 1 → φ ∈ Icc (0 : ℝ) 1 →
      z a = (f a - f 0) - c * a - ∫ σ in (0 : ℝ)..a, D σ * g σ / z σ →
      z φ - z a = (f φ - f a) - c * (φ - a) - ∫ σ in a..φ, D σ * g σ / z σ →
      z φ = (f φ - f 0) - c * φ - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ := fun ha hφ hza hseg ↦ by
    have had := intervalIntegral.integral_add_adjacent_intervals (hint_sub h0I ha) (hint_sub ha hφ)
    linarith
  have hzα := hstep h0I hαI (by simp [hz0]) (h1.2 α (right_mem_Icc.mpr h0α.le))
  have hzγ := hstep hαI hγI hzα (h2.2 γ (right_mem_Icc.mpr hαγ.le))
  have hzβ := hstep hγI hβI hzγ (h3.2 β (right_mem_Icc.mpr hγβ.le))
  intro φ hφ; refine ⟨hint_sub h0I hφ, ?_⟩
  rcases le_or_gt φ α with ha | ha; · exact hstep h0I hφ (by simp [hz0]) (h1.2 φ ⟨hφ.1, ha⟩)
  rcases le_or_gt φ γ with hg | hg; · exact hstep hαI hφ hzα (h2.2 φ ⟨ha.le, hg⟩)
  rcases le_or_gt φ β with hb | hb; · exact hstep hγI hφ hzγ (h3.2 φ ⟨hg.le, hb⟩)
  exact hstep hβI hφ hzβ (h4.2 φ ⟨hb.le, hφ.2⟩)

/-- For every speed `c ∈ (c₁, c₀)`, there exists `M > 0` such that for each `y ∈ (0, M]`, the
singular first-order BVP admits a solution `z` satisfying `z(γ) = y`. -/
theorem exists_isSingularBVP_continuum_of_mem_Ioo {α γ β c : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hc : c ∈ Ioo (speedC1 γ β f D g) (speedC0 α γ f D g)) :
    ∃ M > 0, ∀ y ∈ Ioc 0 M, ∃ z, IsSingularBVP α β f D g c z ∧ z γ = y := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hγβ : γ < β := h.2.2.1; have hβ1 : β < 1 := h.2.2.2.1
  obtain ⟨hσ1, hh1, hQ1, hQpos1, _, hQ1_r, _⟩ := sub1_hyps hfb
  obtain ⟨hσ2, hh2, hQ2, hQpos2, _, hQ2_r, _⟩ := sub2_hyps hfb
  obtain ⟨hσ3, hh3, hQ3, hQpos3, _, hQ3_r, _⟩ := sub3_hyps hfb
  obtain ⟨hσ4, hh4, hQ4, hQpos4, _, hQ4_r, _⟩ := sub4_hyps hfb
  have hc0 := lt_min_iff.mp (speedC0_def α γ f D g ▸ hc.2)
  have hc1_all := max_lt_iff.mp (speedC1_def γ β f D g ▸ hc.1)
  have hc1 : singularThreshold 0 α (hSub1 α f) (QSub1 α D g) < -c := by
    have := cStar0Alpha_def α f D g ▸ hc0.1; linarith
  have hc2 : singularThreshold α γ (hSub2 f) (QSub2 D g) < -c := by
    have := cStarAlphaGamma_def α γ f D g ▸ hc0.2; linarith
  have hc3 : singularThreshold γ β (hSub3 γ β f) (QSub3 γ β D g) < c :=
    cStarGammaBeta_def γ β f D g ▸ hc1_all.1
  have hc4 : singularThreshold β 1 (hSub4 f) (QSub4 D g) < c :=
    cStarBetaOne_def β f D g ▸ hc1_all.2
  obtain ⟨w₁, hw₁, hw₁0, hw₁α⟩ :=
    (exists_singularSubSol_eq_zero_iff hσ1 hh1 hQ1 hQpos1 hQ1_r (bddAbove_sub1 hfb)).mpr hc1.le
  obtain ⟨βL, hβL_neg, hβL_iff⟩ :=
    exists_beta_singularSubSol_iff hσ2 hh2 hQ2 hQpos2 hQ2_r (bddAbove_sub2 hfb) hc2
  obtain ⟨βR, hβR_neg, hβR_iff⟩ :=
    exists_beta_singularSubSol_iff hσ3 hh3 hQ3 hQpos3 hQ3_r (bddAbove_sub3 hfb) hc3
  obtain ⟨w₄, hw₄, hw₄β, hw₄1⟩ :=
    (exists_singularSubSol_eq_zero_iff hσ4 hh4 hQ4 hQpos4 hQ4_r (bddAbove_sub4 hfb)).mpr hc4.le
  refine ⟨-(max βL βR), neg_pos.mpr (max_lt hβL_neg hβR_neg), fun y hy ↦ ?_⟩
  obtain ⟨w₂, hw₂, hw₂α, hw₂γ⟩ :=
    (hβL_iff (-y) (neg_lt_zero.mpr hy.1)).mpr (by linarith [le_max_left βL βR, hy.2])
  obtain ⟨w₃, hw₃, hw₃γ, hw₃β⟩ :=
    (hβR_iff (-y) (neg_lt_zero.mpr hy.1)).mpr (by linarith [le_max_right βL βR, hy.2])
  let z : ℝ → ℝ := fun u ↦ if u ≤ α then w₁ (α - u)
    else if u ≤ γ then -w₂ u else if u ≤ β then -w₃ (γ + β - u) else w₄ u
  have hz_eq1 : EqOn z (fun u ↦ w₁ (α - u)) (Icc 0 α) := fun u hu ↦ by simp [z, hu.2]
  have hz_eq2 : EqOn z (fun u ↦ -w₂ u) (Icc α γ) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp [z, hw₁0, hw₂α]
    · simp [z, hlt.not_ge, hu.2]
  have hz_eq3 : EqOn z (fun u ↦ -w₃ (γ + β - u)) (Icc γ β) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp [z, hαγ.not_ge, hw₂γ, hw₃β]
    · simp [z, (hαγ.trans hlt).not_ge, hlt.not_ge, hu.2]
  have hz_eq4 : EqOn z w₄ (Icc β 1) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp [z, (hαγ.trans hγβ).not_ge, hγβ.not_ge, hw₃γ, hw₄β]
    · simp [z, ((hαγ.trans hγβ).trans hlt).not_ge, (hγβ.trans hlt).not_ge, hlt.not_ge]
  have hz0 : z 0 = 0 := by rw [hz_eq1 (left_mem_Icc.mpr h0α.le)]; dsimp only; rw [sub_zero, hw₁α]
  have hzα : z α = 0 := by rw [hz_eq1 (right_mem_Icc.mpr h0α.le)]; dsimp only; rw [sub_self, hw₁0]
  have hzγ : z γ = y := by rw [hz_eq2 (right_mem_Icc.mpr hαγ.le)]; dsimp only; rw [hw₂γ, neg_neg]
  have hzβ : z β = 0 := by rw [hz_eq4 (left_mem_Icc.mpr hβ1.le), hw₄β]
  have hz1 : z 1 = 0 := by rw [hz_eq4 (right_mem_Icc.mpr hβ1.le), hw₄1]
  have hsub_c : ∀ c₀ : ℝ, Continuous (fun u : ℝ ↦ c₀ - u) := fun _ ↦
    continuous_const.sub continuous_id
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    continuousOn_Icc_union (h0α.trans (hαγ.trans hγβ)).le hβ1.le
      (continuousOn_Icc_union (h0α.trans hαγ).le hγβ.le
        (continuousOn_Icc_union h0α.le hαγ.le
          ((hw₁.continuousOn.comp (hsub_c α).continuousOn
            (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)).congr hz_eq1)
          (hw₂.continuousOn.neg.congr hz_eq2))
        ((hw₃.continuousOn.comp (hsub_c (γ + β)).continuousOn
          (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)).neg.congr hz_eq3))
      (hw₄.continuousOn.congr hz_eq4)
  refine ⟨z, isSingularBVP_iff.mpr ⟨hz_cont, hz0, hzα, hzβ, hz1, ?_, ?_, ?_, ?_⟩, hzγ⟩
  · intro φ hφ; rw [hz_eq1 (Ioo_subset_Icc_self hφ)]
    exact (hw₁.mem_spec (α - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩).1
  · intro φ hφ
    rcases lt_trichotomy φ γ with hlt | rfl | hgt
    · rw [hz_eq2 ⟨hφ.1.le, hlt.le⟩]; exact neg_pos.mpr (hw₂.mem_spec φ ⟨hφ.1, hlt⟩).1
    · rw [hzγ]; exact hy.1
    · rw [hz_eq3 ⟨hgt.le, hφ.2.le⟩]
      exact neg_pos.mpr (hw₃.mem_spec (γ + β - φ) ⟨by linarith [hφ.2], by linarith [hgt]⟩).1
  · intro φ hφ; rw [hz_eq4 (Ioo_subset_Icc_self hφ)]; exact (hw₄.mem_spec φ hφ).1
  · exact paste_four_intEq h0α hαγ hγβ hβ1 hz0
      (pasted_seg1_int hfb hw₁ hz_eq1) (pasted_seg2_int hfb hw₂ hz_eq2)
      (pasted_seg3_int hfb hw₃ hz_eq3) (pasted_seg4_int hfb hw₄ hz_eq4)

/-- For every speed `c ∈ (c₁, c₀)`, the singular first-order BVP admits a solution `z`. -/
theorem exists_isSingularBVP_of_mem_Ioo {α γ β c : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hc : c ∈ Ioo (speedC1 γ β f D g) (speedC0 α γ f D g)) :
    ∃ z, IsSingularBVP α β f D g c z :=
  let ⟨M, hM, hcont⟩ := exists_isSingularBVP_continuum_of_mem_Ioo hfb hc
  ⟨(hcont M ⟨hM, le_rfl⟩).choose, (hcont M ⟨hM, le_rfl⟩).choose_spec.1⟩

/-! ## Section 5: Global Threshold Bounds -/

private lemma bddBelow_diffQuot_0γ {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) : BddBelow (diffQuot f α '' Icc 0 γ) :=
  let h := isForwardBackwardBistable_iff.mp hfb
  (isCompact_Icc.image_of_continuousOn (continuousOn_diffQuot
    (h.2.2.2.2.1.mono (Icc_subset_Icc_right (h.2.2.1.trans h.2.2.2.1).le)) ⟨h.1, h.2.1⟩)).bddBelow

private lemma bddAbove_diffQuot_γ1 {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) : BddAbove (diffQuot f β '' Icc γ 1) :=
  let h := isForwardBackwardBistable_iff.mp hfb
  (isCompact_Icc.image_of_continuousOn (continuousOn_diffQuot
    (h.2.2.2.2.1.mono (Icc_subset_Icc_left (h.1.trans h.2.1).le)) ⟨h.2.2.1, h.2.2.2.1⟩)).bddAbove

private lemma bddAbove_sqrt_intMean {a b φ₀ : ℝ} {D g : ℝ → ℝ}
    (hD : ContDiffOn ℝ 1 D (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) :
    BddAbove ((fun φ ↦ Real.sqrt (intMeanDiffQuot (fun u ↦ D u * g u) φ₀ φ)) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_intMeanDiffQuot (hD.mul hg) hφ₀))).bddAbove

/-- The global difference-quotient lower bound `s_{0,γ}` is at most `c₀`. -/
theorem lowerBound0Gamma_le_speedC0 {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    lowerBound0Gamma α γ f D g ≤ speedC0 α γ f D g := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hsub0γ : Icc 0 γ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (h.2.2.1.trans h.2.2.2.1).le
  have hbdd_inf := bddBelow_diffQuot_0γ hfb
  have hbdd_sup := bddAbove_sqrt_intMean (h.2.2.2.2.2.1.mono hsub0γ)
    (h.2.2.2.2.2.2.2.2.2.1.mono hsub0γ) ⟨h0α, hαγ⟩
  rw [lowerBound0Gamma_def, speedC0_def]
  refine le_min ?_ ?_
  · have hsub := Ico_subset_Icc_self.trans (Icc_subset_Icc (le_rfl : (0 : ℝ) ≤ 0) hαγ.le)
    have hne : (Ico (0 : ℝ) α).Nonempty := ⟨0, left_mem_Ico.mpr h0α⟩
    linarith [csInf_le_csInf hbdd_inf (hne.image _) (image_mono hsub),
      csSup_le_csSup hbdd_sup (hne.image _) (image_mono hsub), (cStar0Alpha_bounds hfb).1]
  · have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc h0α.le (le_rfl : γ ≤ γ))
    have hne : (Ioc α γ).Nonempty := ⟨γ, right_mem_Ioc.mpr hαγ⟩
    linarith [csInf_le_csInf hbdd_inf (hne.image _) (image_mono hsub),
      csSup_le_csSup hbdd_sup (hne.image _) (image_mono hsub), (cStarAlphaGamma_bounds hfb).1]

/-- The lower threshold `c₁` is at most the global difference-quotient upper bound `Σ_{γ,1}`. -/
theorem speedC1_le_upperBoundGamma1 {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    speedC1 γ β f D g ≤ upperBoundGamma1 γ β f D g := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hγβ : γ < β := h.2.2.1; have hβ1 : β < 1 := h.2.2.2.1
  have hsubγ1 : Icc γ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (h.1.trans h.2.1).le
  have hbdd_f := bddAbove_diffQuot_γ1 hfb
  have hbdd_Q := bddAbove_sqrt_intMean (h.2.2.2.2.2.1.mono hsubγ1)
    (h.2.2.2.2.2.2.2.2.2.1.mono hsubγ1) ⟨hγβ, hβ1⟩
  rw [speedC1_def, upperBoundGamma1_def]
  refine max_le ?_ ?_
  · have hsub := Ico_subset_Icc_self.trans (Icc_subset_Icc (le_rfl : γ ≤ γ) hβ1.le)
    have hne : (Ico γ β).Nonempty := ⟨γ, left_mem_Ico.mpr hγβ⟩
    linarith [csSup_le_csSup hbdd_f (hne.image _) (image_mono hsub),
      csSup_le_csSup hbdd_Q (hne.image _) (image_mono hsub), (cStarGammaBeta_bounds hfb).2]
  · have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc hγβ.le (le_rfl : (1 : ℝ) ≤ 1))
    have hne : (Ioc β 1).Nonempty := ⟨1, right_mem_Ioc.mpr hβ1⟩
    linarith [csSup_le_csSup hbdd_f (hne.image _) (image_mono hsub),
      csSup_le_csSup hbdd_Q (hne.image _) (image_mono hsub), (cStarBetaOne_bounds hfb).2]

/-- Sufficient difference-quotient condition for the threshold gap `c₁ < c₀`: if
`Σ_{γ,1} < s_{0,γ}`, then `c₁ < c₀`. -/
theorem speedC1_lt_speedC0_of_upperBound_lt_lowerBound {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hlt : upperBoundGamma1 γ β f D g < lowerBound0Gamma α γ f D g) :
    speedC1 γ β f D g < speedC0 α γ f D g :=
  (speedC1_le_upperBoundGamma1 hfb).trans_lt (hlt.trans_le (lowerBound0Gamma_le_speedC0 hfb))

/-- Global lower bound on `c₁` combining `sup_{[γ, 1]} δ(f, β)` and the local threshold at `β`. -/
theorem max_sSup_le_speedC1 {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    max (sSup (diffQuot f β '' Icc γ 1)) (deriv f β + 2 * Real.sqrt (deriv D β * g β)) ≤
      speedC1 γ β f D g := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hγβ : γ < β := h.2.2.1; have hβ1 : β < 1 := h.2.2.2.1
  have hbdd_f := bddAbove_diffQuot_γ1 hfb
  have hb3 := (cStarGammaBeta_bounds hfb).1; have hb4 := (cStarBetaOne_bounds hfb).1
  rw [speedC1_def]
  have hloc : deriv f β + 2 * Real.sqrt (deriv D β * g β) ≤
      max (cStarGammaBeta γ β f D g) (cStarBetaOne β f D g) :=
    (le_max_right _ _).trans (hb3.trans (le_max_left _ _))
  refine max_le (csSup_le ⟨diffQuot f β β, β, ⟨hγβ.le, hβ1.le⟩, rfl⟩ ?_) hloc
  rintro _ ⟨φ, hφ, rfl⟩
  rcases lt_trichotomy φ β with hlt | rfl | hgt
  · exact (le_csSup (hbdd_f.mono (image_mono (Ico_subset_Icc_self.trans
      (Icc_subset_Icc (le_rfl : γ ≤ γ) hβ1.le)))) ⟨φ, ⟨hφ.1, hlt⟩, rfl⟩).trans
      ((le_max_left _ _).trans (hb3.trans (le_max_left _ _)))
  · rw [diffQuot_self]; linarith [Real.sqrt_nonneg (deriv D φ * g φ), hloc]
  · exact (le_csSup (hbdd_f.mono (image_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc hγβ.le (le_rfl : (1 : ℝ) ≤ 1))))) ⟨φ, ⟨hgt, hφ.2⟩, rfl⟩).trans
      ((le_max_left _ _).trans (hb4.trans (le_max_right _ _)))

/-- Global upper bound on `c₀` combining `inf_{[0, γ]} δ(f, α)` and the local threshold at `α`. -/
theorem speedC0_le_min_sInf {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    speedC0 α γ f D g ≤
      min (sInf (diffQuot f α '' Icc 0 γ)) (deriv f α - 2 * Real.sqrt (deriv D α * g α)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α : 0 < α := h.1; have hαγ : α < γ := h.2.1
  have hbdd_f := bddBelow_diffQuot_0γ hfb
  have hb1 := (cStar0Alpha_bounds hfb).2; have hb2 := (cStarAlphaGamma_bounds hfb).2
  rw [speedC0_def]
  have hloc : min (cStar0Alpha α f D g) (cStarAlphaGamma α γ f D g) ≤
      deriv f α - 2 * Real.sqrt (deriv D α * g α) :=
    (min_le_left _ _).trans (hb1.trans (min_le_right _ _))
  refine le_min (le_csInf ⟨diffQuot f α α, α, ⟨h0α.le, hαγ.le⟩, rfl⟩ ?_) hloc
  rintro _ ⟨φ, hφ, rfl⟩
  rcases lt_trichotomy φ α with hlt | rfl | hgt
  · exact ((min_le_left _ _).trans (hb1.trans (min_le_left _ _))).trans
      (csInf_le (hbdd_f.mono (image_mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc (le_rfl : (0 : ℝ) ≤ 0) hαγ.le)))) ⟨φ, ⟨hφ.1, hlt⟩, rfl⟩)
  · rw [diffQuot_self]; linarith [Real.sqrt_nonneg (deriv D φ * g φ), hloc]
  · exact ((min_le_right _ _).trans (hb2.trans (min_le_left _ _))).trans
      (csInf_le (hbdd_f.mono (image_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc h0α.le (le_rfl : γ ≤ γ))))) ⟨φ, ⟨hgt, hφ.2⟩, rfl⟩)

end Papers.arxiv_2304_02305

end
