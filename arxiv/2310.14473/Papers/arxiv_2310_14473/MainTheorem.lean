module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.ConvexOrder.Irreducible
public import Papers.arxiv_2310_14473.Defs

import PaperLib.Analysis.Convex.ConvexSubdifferential1D
import PaperLib.Probability.ConvexOrder.IrreducibleCompactness
import Mathlib.Analysis.Convex.Integral
import Papers.arxiv_2310_14473.DualAttainment
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Purity and Uniqueness of Optimal American Option Exercise Decisions

Purity (`\mu_1 \perp \mu - \mu_1`) and conditional uniqueness of optimal exercise schemes for
two-period American options under martingale optimal transport model uncertainty when
`P_c = \overline{P}_c`, `\nu \ll \mathrm{Leb}`, `y \mapsto c_2(x, y)` is strictly convex, and
`c_1(x) \neq c_2(x, x)` `\mu`-a.e., together with the Jensen non-exercise optimality remark when
`c_1(x) \le c_2(x, x)` (Section 1, Theorem 1.1, and Section 3 of Tongseok Lim,
*Optimal exercise decision of American options under model uncertainty*, `arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.americanOptimizer_mutuallySingular_of_isIrreducibleConvexOrder`:
  purity `\mu_1 \perp \mu - \mu_1` of every American primal optimizer `(\pi, \mu_1)` in the
  irreducible case `ProbabilityTheory.IsIrreducibleConvexOrder μ ν`.
* `Papers.arxiv_2310_14473.americanOptimizer_mutuallySingular`: Theorem 1.1,
  purity `\mu_1 \perp \mu - \mu_1` for general `ProbabilityTheory.ConvexOrder μ ν` via
  Beiglböck–Nutz–Touzi potential-component decomposition.
* `Papers.arxiv_2310_14473.americanOptimizer_unique_of_coupling`: Theorem 1.1,
  uniqueness of the optimal exercise measure `\mu_1` given an optimal martingale coupling `\pi`.
* `Papers.arxiv_2310_14473.americanPrimalPayoff_le_zero_of_le_convex`,
  `Papers.arxiv_2310_14473.isAmericanPrimalOptimizer_zero_of_le_convex`: Section 1 Jensen
  remark showing that continuation (`\mu_1 = 0`) dominates any exercise scheme when `c_2(x, \cdot)`
  is convex and `c_1(x) \le c_2(x, x)` `\mu`-a.e.

## Source correspondence

* Section 1 (`arXiv:2310.14473v2`, Theorem 1.1 `\label{main}` and Jensen remark at line 541) and
  Section 3 (`\label{proofs}`, Proof of Theorem 1.1, `\eqref{dualineq}`–`\eqref{c1c2equal}`):
  `Papers.arxiv_2310_14473.americanOptimizer_mutuallySingular_of_isIrreducibleConvexOrder`,
  `Papers.arxiv_2310_14473.americanOptimizer_mutuallySingular`,
  `Papers.arxiv_2310_14473.americanOptimizer_unique_of_coupling`,
  `Papers.arxiv_2310_14473.americanPrimalPayoff_le_zero_of_le_convex`,
  `Papers.arxiv_2310_14473.isAmericanPrimalOptimizer_zero_of_le_convex`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

/-! ### Convex envelope of the dual potential and local first-order optimality -/

private noncomputable def dualEnvelopeUpper (S : Set ℝ) (f h₀ h₁ c₁ : ℝ → ℝ)
    (c₂ : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  max (sSup {r : ℝ | ∃ x ∈ S, r = f x + h₀ x * (y - x) + c₁ x})
    (sSup {r : ℝ | ∃ x ∈ S, r = f x + h₁ x * (y - x) + c₂ (x, y)})

private lemma dualEnvelopeUpper_le_toReal {S : Set ℝ} (hS : S.Nonempty)
    {f h₀ h₁ c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {ψ : ℝ → EReal} {y : ℝ}
    (hψ_bot : ψ y ≠ ⊥) (hψ_top : ψ y ≠ ⊤)
    (hineq₀ : ∀ x ∈ S, f x + h₀ x * (y - x) + c₁ x ≤ (ψ y).toReal)
    (hineq₁ : ∀ x ∈ S, f x + h₁ x * (y - x) + c₂ (x, y) ≤ (ψ y).toReal) :
    dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y ≤ (ψ y).toReal := by
  obtain ⟨x₀, hx₀⟩ := hS
  have _ := hψ_bot; have _ := hψ_top
  refine max_le (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_) (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact hineq₀ x hx
  · rintro _ ⟨x, hx, rfl⟩; exact hineq₁ x hx

private lemma convexOn_dualEnvelopeUpper {μ ν : Measure ℝ} (h_irr : IsIrreducibleConvexOrder μ ν)
    {S : Set ℝ} (hS : S.Nonempty) {f h₀ h₁ c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ}
    (hc₂_conv : ∀ x ∈ S, ConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    {ψ : ℝ → EReal} {A_ψ : Set ℝ} (hA_ψ_null : ν A_ψᶜ = 0)
    (hψ_fin : ∀ y ∈ A_ψ, ψ y ≠ ⊥ ∧ ψ y ≠ ⊤)
    (hineq₀ : ∀ x ∈ S, ∀ y ∈ A_ψ, f x + h₀ x * (y - x) + c₁ x ≤ (ψ y).toReal)
    (hineq₁ : ∀ x ∈ S, ∀ y ∈ A_ψ, f x + h₁ x * (y - x) + c₂ (x, y) ≤ (ψ y).toReal) :
    ConvexOn ℝ (potentialStrictSet μ ν) (dualEnvelopeUpper S f h₀ h₁ c₁ c₂) ∧
      (∀ x ∈ S, ∀ y ∈ potentialStrictSet μ ν,
        f x + h₀ x * (y - x) + c₁ x ≤ dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y) ∧
      (∀ x ∈ S, ∀ y ∈ potentialStrictSet μ ν,
        f x + h₁ x * (y - x) + c₂ (x, y) ≤ dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y) := by
  let I := potentialStrictSet μ ν
  have hI_conv : Convex ℝ I := h_irr.ordConnected.convex
  have _ := hψ_fin
  have hbdd : ∀ y ∈ I, ∃ M : ℝ, ∀ x ∈ S,
      f x + h₀ x * (y - x) + c₁ x ≤ M ∧ f x + h₁ x * (y - x) + c₂ (x, y) ≤ M := by
    intro y₀ hy₀
    have hlt_pos : 0 < ν (Set.Iio y₀ ∩ A_ψ) := by
      have hsub : Set.Iio y₀ ⊆ (Set.Iio y₀ ∩ A_ψ) ∪ A_ψᶜ := fun t ht ↦ by
        by_cases htA : t ∈ A_ψ
        · exact Or.inl ⟨ht, htA⟩
        · exact Or.inr htA
      have hle : ν (Set.Iio y₀) ≤ ν (Set.Iio y₀ ∩ A_ψ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hA_ψ_null, add_zero]))
      exact (h_irr.measure_Iio_pos_of_mem hy₀).trans_le hle
    have hgt_pos : 0 < ν (Set.Ioi y₀ ∩ A_ψ) := by
      have hsub : Set.Ioi y₀ ⊆ (Set.Ioi y₀ ∩ A_ψ) ∪ A_ψᶜ := fun t ht ↦ by
        by_cases htA : t ∈ A_ψ
        · exact Or.inl ⟨ht, htA⟩
        · exact Or.inr htA
      have hle : ν (Set.Ioi y₀) ≤ ν (Set.Ioi y₀ ∩ A_ψ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hA_ψ_null, add_zero]))
      exact (h_irr.measure_Ioi_pos_of_mem hy₀).trans_le hle
    obtain ⟨y₁, hy₁_lt, hy₁A⟩ := nonempty_of_measure_ne_zero hlt_pos.ne'
    obtain ⟨y₂, hy₂_gt, hy₂A⟩ := nonempty_of_measure_ne_zero hgt_pos.ne'
    have hy₁₂ : 0 < y₂ - y₁ := by linarith [show y₁ < y₀ from hy₁_lt, show y₀ < y₂ from hy₂_gt]
    let t : ℝ := (y₀ - y₁) / (y₂ - y₁)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [show y₁ < y₀ from hy₁_lt]) hy₁₂.le
    have ht1 : t ≤ 1 := (div_le_one hy₁₂).mpr (by linarith [show y₀ < y₂ from hy₂_gt])
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) • y₁ + t • y₂ = y₀ := by
      dsimp only [t, smul_eq_mul]; field_simp [hy₁₂.ne']; ring
    refine ⟨max (ψ y₁).toReal (ψ y₂).toReal, fun x hx ↦ ?_⟩
    have haff : ConvexOn ℝ Set.univ (fun y : ℝ ↦ f x + h₀ x * (y - x) + c₁ x) := by
      refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      calc f x + h₀ x * (a * u + b * v - x) + c₁ x
          = a * (f x + h₀ x * (u - x) + c₁ x) + b * (f x + h₀ x * (v - x) + c₁ x) +
              (1 - (a + b)) * (f x - h₀ x * x + c₁ x) := by ring
        _ = a * (f x + h₀ x * (u - x) + c₁ x) + b * (f x + h₀ x * (v - x) + c₁ x) := by
            rw [hab]; ring
        _ ≤ a * (f x + h₀ x * (u - x) + c₁ x) + b * (f x + h₀ x * (v - x) + c₁ x) := le_rfl
    have hconv1 : ConvexOn ℝ Set.univ (fun y : ℝ ↦ f x + h₁ x * (y - x) + c₂ (x, y)) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have hc2 := (hc₂_conv x hx).2 (mem_univ u) (mem_univ v) ha hb hab
      simp only [smul_eq_mul] at hc2 ⊢
      calc f x + h₁ x * (a * u + b * v - x) + c₂ (x, a * u + b * v)
          ≤ f x + h₁ x * (a * u + b * v - x) + (a * c₂ (x, u) + b * c₂ (x, v)) := by linarith
        _ = a * (f x + h₁ x * (u - x) + c₂ (x, u)) + b * (f x + h₁ x * (v - x) + c₂ (x, v)) +
              (1 - (a + b)) * (f x - h₁ x * x) := by ring
        _ = a * (f x + h₁ x * (u - x) + c₂ (x, u)) + b * (f x + h₁ x * (v - x) + c₂ (x, v)) := by
            rw [hab]; ring
    have h0_le : f x + h₀ x * (y₀ - x) + c₁ x ≤ max (ψ y₁).toReal (ψ y₂).toReal := by
      have h := haff.2 (mem_univ y₁) (mem_univ y₂) h1t ht0 (sub_add_cancel 1 t)
      rw [hcomb] at h; simp only [smul_eq_mul] at h
      calc f x + h₀ x * (y₀ - x) + c₁ x
          ≤ (1 - t) * (f x + h₀ x * (y₁ - x) + c₁ x) + t * (f x + h₀ x * (y₂ - x) + c₁ x) := h
        _ ≤ (1 - t) * max (ψ y₁).toReal (ψ y₂).toReal +
              t * max (ψ y₁).toReal (ψ y₂).toReal := by
            gcongr
            · exact (hineq₀ x hx y₁ hy₁A).trans (le_max_left _ _)
            · exact (hineq₀ x hx y₂ hy₂A).trans (le_max_right _ _)
        _ = max (ψ y₁).toReal (ψ y₂).toReal := by ring
    have h1_le : f x + h₁ x * (y₀ - x) + c₂ (x, y₀) ≤ max (ψ y₁).toReal (ψ y₂).toReal := by
      have h := hconv1.2 (mem_univ y₁) (mem_univ y₂) h1t ht0 (sub_add_cancel 1 t)
      rw [hcomb] at h; simp only [smul_eq_mul] at h
      calc f x + h₁ x * (y₀ - x) + c₂ (x, y₀)
          ≤ (1 - t) * (f x + h₁ x * (y₁ - x) + c₂ (x, y₁)) +
              t * (f x + h₁ x * (y₂ - x) + c₂ (x, y₂)) := h
        _ ≤ (1 - t) * max (ψ y₁).toReal (ψ y₂).toReal +
              t * max (ψ y₁).toReal (ψ y₂).toReal := by
            gcongr
            · exact (hineq₁ x hx y₁ hy₁A).trans (le_max_left _ _)
            · exact (hineq₁ x hx y₂ hy₂A).trans (le_max_right _ _)
        _ = max (ψ y₁).toReal (ψ y₂).toReal := by ring
    exact ⟨h0_le, h1_le⟩
  have hle0 : ∀ x ∈ S, ∀ y ∈ I,
      f x + h₀ x * (y - x) + c₁ x ≤ dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y := by
    intro x hx y hy
    obtain ⟨M, hM⟩ := hbdd y hy
    have htop : BddAbove {r : ℝ | ∃ x' ∈ S, r = f x' + h₀ x' * (y - x') + c₁ x'} := by
      refine ⟨M, ?_⟩; rintro _ ⟨x', hx', rfl⟩; exact (hM x' hx').1
    exact (le_csSup htop ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hle1 : ∀ x ∈ S, ∀ y ∈ I,
      f x + h₁ x * (y - x) + c₂ (x, y) ≤ dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y := by
    intro x hx y hy
    obtain ⟨M, hM⟩ := hbdd y hy
    have htop : BddAbove {r : ℝ | ∃ x' ∈ S, r = f x' + h₁ x' * (y - x') + c₂ (x', y)} := by
      refine ⟨M, ?_⟩; rintro _ ⟨x', hx', rfl⟩; exact (hM x' hx').2
    exact (le_csSup htop ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨⟨hI_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩, hle0, hle1⟩
  have hy_mem : a • y₁ + b • y₂ ∈ I := hI_conv hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul] at hy_mem ⊢
  refine max_le (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_) (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    calc f x + h₀ x * (a * y₁ + b * y₂ - x) + c₁ x
        = a * (f x + h₀ x * (y₁ - x) + c₁ x) + b * (f x + h₀ x * (y₂ - x) + c₁ x) +
            (1 - (a + b)) * (f x - h₀ x * x + c₁ x) := by ring
      _ = a * (f x + h₀ x * (y₁ - x) + c₁ x) + b * (f x + h₀ x * (y₂ - x) + c₁ x) := by
          rw [hab]; ring
      _ ≤ a * dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y₁ +
            b * dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y₂ := by
          gcongr
          · exact hle0 x hx y₁ hy₁
          · exact hle0 x hx y₂ hy₂
  · rintro _ ⟨x, hx, rfl⟩
    have hc2 := (hc₂_conv x hx).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hc2
    calc f x + h₁ x * (a * y₁ + b * y₂ - x) + c₂ (x, a * y₁ + b * y₂)
        ≤ f x + h₁ x * (a * y₁ + b * y₂ - x) + (a * c₂ (x, y₁) + b * c₂ (x, y₂)) := by linarith
      _ = a * (f x + h₁ x * (y₁ - x) + c₂ (x, y₁)) + b * (f x + h₁ x * (y₂ - x) + c₂ (x, y₂)) +
            (1 - (a + b)) * (f x - h₁ x * x) := by ring
      _ = a * (f x + h₁ x * (y₁ - x) + c₂ (x, y₁)) + b * (f x + h₁ x * (y₂ - x) + c₂ (x, y₂)) := by
          rw [hab]; ring
      _ ≤ a * dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y₁ +
            b * dualEnvelopeUpper S f h₀ h₁ c₁ c₂ y₂ := by
          gcongr
          · exact hle1 x hx y₁ hy₁
          · exact hle1 x hx y₂ hy₂

private lemma ae_mem_potentialStrictSet_and_differentiableAt_of_ac {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) (hν_ac : ν ≪ (volume : Measure ℝ))
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (potentialStrictSet μ ν) g) :
    ∀ᵐ y ∂ν, y ∈ potentialStrictSet μ ν ∧ DifferentiableAt ℝ g y := by
  let I := potentialStrictSet μ ν
  have hI_open : IsOpen I := h_irr.isOpen
  have hI_ord : Set.OrdConnected I := h_irr.ordConnected
  have hI_ne : I.Nonempty := h_irr.nonempty_potentialStrictSet
  let a : ℝ := (sInf ((fun z : ℝ ↦ (z : EReal)) '' I)).toReal
  let b : ℝ := (sSup ((fun z : ℝ ↦ (z : EReal)) '' I)).toReal
  have hdiff_sub : closure I \ I ⊆ ({a, b} : Set ℝ) := by
    rintro y ⟨hy_cl, hy_not⟩
    have hbounds := sInf_le_and_le_sSup_of_mem_closure hI_ne hy_cl
    have hnot_both : ¬ (sInf ((fun z : ℝ ↦ (z : EReal)) '' I) < (y : EReal) ∧
        (y : EReal) < sSup ((fun z : ℝ ↦ (z : EReal)) '' I)) := by
      rwa [← mem_iff_sInf_lt_lt_sSup hI_open hI_ord y]
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases eq_or_lt_of_le hbounds.1 with h1 | h1
    · left; dsimp only [a]; rw [h1]; exact (EReal.toReal_coe y).symm
    · right
      have h2 : (y : EReal) = sSup ((fun z : ℝ ↦ (z : EReal)) '' I) :=
        le_antisymm hbounds.2 (not_lt.mp fun hlt ↦ hnot_both ⟨h1, hlt⟩)
      dsimp only [b]; rw [← h2]; exact (EReal.toReal_coe y).symm
  have hdiff_null : ν (closure I \ I) = 0 :=
    hν_ac (measure_mono_null hdiff_sub ((Set.toFinite ({a, b} : Set ℝ)).measure_zero volume))
  have hI_compl_null : ν Iᶜ = 0 := by
    have hsub : Iᶜ ⊆ (closure I \ I) ∪ (closure I)ᶜ := fun y hy ↦ by
      by_cases hy_cl : y ∈ closure I
      · exact Or.inl ⟨hy_cl, hy⟩
      · exact Or.inr hy_cl
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [hdiff_null, h_irr.measure_closure_compl_eq_zero, add_zero])))
  have hν_I : ∀ᵐ y ∂ν, y ∈ I := ae_iff.mpr hI_compl_null
  have hν_diff : ∀ᵐ y ∂ν, y ∈ I → DifferentiableAt ℝ g y :=
    hν_ac (hg.ae_differentiableAt_of_mem (μ := volume))
  filter_upwards [hν_I, hν_diff] with y hyI hyd
  exact ⟨hyI, hyd hyI⟩

private lemma deriv_eq_of_le_on_open_of_eq {I : Set ℝ} (hI : IsOpen I) {g ψ : ℝ → ℝ} {y₀ : ℝ}
    (hy₀ : y₀ ∈ I) (hle : ∀ y ∈ I, g y ≤ ψ y) (heq : g y₀ = ψ y₀)
    (hg : DifferentiableAt ℝ g y₀) (hψ : DifferentiableAt ℝ ψ y₀) :
    deriv g y₀ = deriv ψ y₀ := by
  have hmin : IsLocalMin (fun y : ℝ ↦ ψ y - g y) y₀ := by
    filter_upwards [hI.mem_nhds hy₀] with y hy
    rw [heq, sub_self]; exact sub_nonneg.mpr (hle y hy)
  have h0 : deriv (ψ - g) y₀ = 0 := hmin.deriv_eq_zero
  rw [deriv_sub hψ hg, sub_eq_zero] at h0
  exact h0.symm

private lemma differentiableAt_and_deriv_eq_of_convexOn_le_on_open_of_eq {I : Set ℝ} (hI : IsOpen I)
    {c η : ℝ → ℝ} {y₀ : ℝ} (hy₀ : y₀ ∈ I) (hc : ConvexOn ℝ Set.univ c)
    (hle : ∀ y ∈ I, c y ≤ η y) (heq : c y₀ = η y₀) (hη : DifferentiableAt ℝ η y₀) :
    DifferentiableAt ℝ c y₀ ∧ deriv c y₀ = deriv η y₀ := by
  have hy₀_univ : y₀ ∈ interior (Set.univ : Set ℝ) := by simp
  have hR : HasDerivWithinAt c (derivWithin c (Set.Ioi y₀) y₀) (Set.Ioi y₀) y₀ :=
    hc.hasDerivWithinAt_rightDeriv_of_mem_interior hy₀_univ
  have hL : HasDerivWithinAt c (derivWithin c (Set.Iio y₀) y₀) (Set.Iio y₀) y₀ :=
    hc.hasDerivWithinAt_leftDeriv_of_mem_interior hy₀_univ
  have hLR : derivWithin c (Set.Iio y₀) y₀ ≤ derivWithin c (Set.Ioi y₀) y₀ :=
    hc.leftDeriv_le_rightDeriv_of_mem_interior hy₀_univ
  have hR_le : derivWithin c (Set.Ioi y₀) y₀ ≤ deriv η y₀ := by
    have hlim : Filter.Tendsto (slope η y₀) (nhdsWithin y₀ (Set.Ioi y₀)) (nhds (deriv η y₀)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
        hη.hasDerivAt.hasDerivWithinAt
    have hstep : Filter.Tendsto (fun n : ℕ ↦ y₀ + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhdsWithin y₀ (Set.Ioi y₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := y₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_Ioi, lt_add_iff_pos_right, one_div, inv_pos]; positivity
    have hev_I : ∀ᶠ n : ℕ in Filter.atTop, y₀ + 1 / ((n : ℝ) + 1) ∈ I :=
      (tendsto_nhdsWithin_iff.mp hstep).1.eventually (hI.mem_nhds hy₀)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.comp hstep)
      (hev_I.mono fun n hnI ↦ ?_)
    have hy : y₀ < y₀ + 1 / ((n : ℝ) + 1) := by
      simp only [lt_add_iff_pos_right, one_div, inv_pos]; positivity
    have h1 := hc.rightDeriv_le_slope_of_mem_interior hy₀_univ (Set.mem_univ _) hy
    have h2 : slope c y₀ (y₀ + 1 / ((n : ℝ) + 1)) ≤ slope η y₀ (y₀ + 1 / ((n : ℝ) + 1)) := by
      rw [slope_def_field, slope_def_field, heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hle _ hnI) (η y₀)) (sub_nonneg.mpr hy.le)
    exact h1.trans h2
  have hle_L : deriv η y₀ ≤ derivWithin c (Set.Iio y₀) y₀ := by
    have hlim : Filter.Tendsto (slope η y₀) (nhdsWithin y₀ (Set.Iio y₀)) (nhds (deriv η y₀)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp
        hη.hasDerivAt.hasDerivWithinAt
    have hstep : Filter.Tendsto (fun n : ℕ ↦ y₀ - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhdsWithin y₀ (Set.Iio y₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := y₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_Iio, sub_lt_self_iff, one_div, inv_pos]; positivity
    have hev_I : ∀ᶠ n : ℕ in Filter.atTop, y₀ - 1 / ((n : ℝ) + 1) ∈ I :=
      (tendsto_nhdsWithin_iff.mp hstep).1.eventually (hI.mem_nhds hy₀)
    refine le_of_tendsto_of_tendsto (hlim.comp hstep) tendsto_const_nhds
      (hev_I.mono fun n hnI ↦ ?_)
    have hy : y₀ - 1 / ((n : ℝ) + 1) < y₀ := by
      simp only [sub_lt_self_iff, one_div, inv_pos]; positivity
    have h1 := hc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) hy₀_univ hy
    rw [slope_comm c] at h1
    have h2 : slope η y₀ (y₀ - 1 / ((n : ℝ) + 1)) ≤ slope c y₀ (y₀ - 1 / ((n : ℝ) + 1)) := by
      rw [slope_comm η, slope_comm c, slope_def_field, slope_def_field, heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hle _ hnI) (η y₀)) (sub_nonneg.mpr hy.le)
    exact h2.trans h1
  have hR_eq : derivWithin c (Set.Ioi y₀) y₀ = deriv η y₀ := le_antisymm hR_le (hle_L.trans hLR)
  have hL_eq : derivWithin c (Set.Iio y₀) y₀ = deriv η y₀ := le_antisymm (hLR.trans hR_le) hle_L
  rw [hR_eq] at hR; rw [hL_eq] at hL
  have hL_sl := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp hL
  have hR_sl := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hR
  have hcompl : ({y₀}ᶜ : Set ℝ) = Set.Iio y₀ ∪ Set.Ioi y₀ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi]; exact ne_iff_lt_or_gt
  have hsl : Filter.Tendsto (slope c y₀) (nhdsWithin y₀ {y₀}ᶜ) (nhds (deriv η y₀)) := by
    rw [hcompl, nhdsWithin_union]; exact hL_sl.sup hR_sl
  have hhas : HasDerivAt c (deriv η y₀) y₀ := hasDerivAt_iff_tendsto_slope.mpr hsl
  exact ⟨hhas.differentiableAt, hhas.deriv⟩

private lemma compProd_mono_left {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : α ≤ β) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    α ⊗ₘ κ ≤ β ⊗ₘ κ := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
  exact lintegral_mono' h le_rfl

private lemma restrict_compProd_fst_set {α : Measure ℝ} [IsFiniteMeasure α]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {S : Set ℝ} (hS : MeasurableSet S) :
    (α ⊗ₘ κ).restrict (S ×ˢ Set.univ) = (α.restrict S) ⊗ₘ κ := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.compProd_apply hE,
    Measure.compProd_apply (hE.inter (hS.prod MeasurableSet.univ)),
    ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    congr 1; ext y; simp [hx]
  · simp [hx]

private lemma smul_compProd_left {c : ℝ≥0∞} (hc : c ≠ ⊤) {α : Measure ℝ} [IsFiniteMeasure α]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    c • (α ⊗ₘ κ) = (c • α) ⊗ₘ κ := by
  have : IsFiniteMeasure (c • α) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top α univ)⟩
  ext E hE
  rw [smul_apply, Measure.compProd_apply hE, Measure.compProd_apply hE,
    lintegral_smul_measure, smul_eq_mul]

private lemma integral_smul_real (c : ℝ≥0∞) (m : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂(c • m) = c.toReal * ∫ p, g p ∂m :=
  integral_smul_measure g c

private lemma dirac_of_ae_eq {m : Measure ℝ} [IsProbabilityMeasure m] {y₀ : ℝ}
    (hae : ∀ᵐ y ∂m, y = y₀) : m = Measure.dirac y₀ := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hy₀s : y₀ ∈ s
  · rw [Set.indicator_of_mem hy₀s, Pi.one_apply]
    have hnot : ∀ᵐ y ∂m, ¬ y ∈ sᶜ := hae.mono fun y hy hnot ↦ hnot (hy ▸ hy₀s)
    have hcompl : m sᶜ = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnot
    have hsum := measure_add_measure_compl (μ := m) hs
    rw [hcompl, add_zero, measure_univ] at hsum; exact hsum
  · rw [Set.indicator_of_notMem hy₀s]
    have hnot : ∀ᵐ y ∂m, ¬ y ∈ s := hae.mono fun y hy hys ↦ hy₀s (hy ▸ hys)
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnot

/-! ### Theorem 1.1 (Irreducible case) -/

/-- **Theorem 1.1 (`\label{main}`, irreducible case)**: under `[A]`, `IsIrreducibleConvexOrder μ ν`,
`\nu \ll \mathrm{Leb}`, strict convexity of `y \mapsto c_2(x, y)` and `c_1(x) \neq c_2(x, x)` for
`\mu`-a.e. `x`, and `P_c = \overline{P}_c`, every American primal optimizer `(\pi, \mu_1)`
satisfies `\mu_1 \perp \mu - \mu_1`. -/
theorem americanOptimizer_mutuallySingular_of_isIrreducibleConvexOrder
    {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (h_irr : IsIrreducibleConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    (hν_ac : ν ≪ (volume : Measure ℝ))
    (hc₂_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    (hc_ne : ∀ᵐ x ∂μ, c₁ x ≠ c₂ (x, x))
    (heq_val : americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν)
    {π : Measure (ℝ × ℝ)} {μ₁ : Measure ℝ}
    (hopt : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁) :
    μ₁.MutuallySingular (μ - μ₁) := by
  rw [mutuallySingular_sub_iff_inf_eq_zero]
  set ρ : Measure ℝ := μ₁ ⊓ (μ - μ₁)
  by_cases hρ0 : ρ = 0
  · exact hρ0
  · exfalso
    rcases isAmericanPrimalOptimizer_iff.mp hopt with ⟨hπ_mart, hμ₁, hopt_val⟩
    have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
    have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
    have : IsFiniteMeasure π := hπ_mart.isFiniteMeasure
    have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
    have : IsFiniteMeasure (μ - μ₁) := isFiniteMeasure_of_le μ Measure.sub_le
    have hρ_le_μ₁ : ρ ≤ μ₁ := inf_le_left
    have hρ_le_μ₂ : ρ ≤ μ - μ₁ := inf_le_right
    have hρ_le_μ : ρ ≤ μ := hρ_le_μ₁.trans hμ₁
    have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hρ_le_μ
    obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ := hdom
    have hdom_vec : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ ∧
        Integrable w' ν ∧ ∀ x y : ℝ, ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| ≤ v' x + w' y :=
      ⟨v, w, hv_c, hw_c, hv_i, hw_i, fun x y ↦
        (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)⟩
    obtain ⟨φ, ψ, θ, hdual⟩ :=
      exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder (americanCostVec c₁ c₂)
        (forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩) h_irr hdom_vec
    rcases isExtendedRelaxedDualOptimizer_iff.mp hdual with
      ⟨_, hφ_bot, hφ_top, hψ_m, hψ_bot, hψ_top, _, hpw_ineq, hopt_eq⟩
    have hγ_opt : IsRelaxedPrimalOptimizer (americanCostVec c₁ c₂) μ ν (sharedKernelPair π μ μ₁) :=
      hopt.isRelaxedPrimalOptimizer heq_val
    let f : ℝ → ℝ := fun x ↦ -(φ x).toReal
    let h₀ : ℝ → ℝ := fun x ↦ -θ 0 x
    let h₁ : ℝ → ℝ := fun x ↦ -θ 1 x
    let S_μ : Set ℝ := {x : ℝ | φ x ≠ ⊤ ∧
      StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)) ∧ c₁ x ≠ c₂ (x, x)}
    have hS_μ_null : μ S_μᶜ = 0 := by
      have hcompl : S_μᶜ = {x : ℝ | ¬ (φ x ≠ ⊤ ∧
          StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)) ∧ c₁ x ≠ c₂ (x, x))} := rfl
      rw [hcompl, ← ae_iff]
      filter_upwards [hφ_top, hc₂_strict, hc_ne] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hS_μ_ne : S_μ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.compl_empty, measure_univ] at hS_μ_null
      exact one_ne_zero hS_μ_null
    let A_ψ : Set ℝ := {y : ℝ | ψ y ≠ ⊤}
    have hA_ψ_null : ν A_ψᶜ = 0 := ae_iff.mp hψ_top
    have hineq_real : ∀ x ∈ S_μ, ∀ y ∈ A_ψ,
        f x + h₀ x * (y - x) + c₁ x ≤ (ψ y).toReal ∧
        f x + h₁ x * (y - x) + c₂ (x, y) ≤ (ψ y).toReal := by
      intro x hx y hy
      have hφ_coe : ((φ x).toReal : EReal) = φ x := EReal.coe_toReal hx.1 (hφ_bot x)
      have hψ_coe : ((ψ y).toReal : EReal) = ψ y := EReal.coe_toReal hy (hψ_bot y)
      refine ⟨?_, ?_⟩
      · have h0 := hpw_ineq 0 x y
        rw [americanCostVec_zero, ← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h0
        dsimp only [f, h₀]; linarith
      · have h1 := hpw_ineq 1 x y
        rw [americanCostVec_one, ← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        dsimp only [f, h₁]; linarith
    let ψ_til : ℝ → ℝ := dualEnvelopeUpper S_μ f h₀ h₁ c₁ c₂
    obtain ⟨hψ_til_conv, hψ_til_ge₀, hψ_til_ge₁⟩ := convexOn_dualEnvelopeUpper h_irr hS_μ_ne
      (fun x hx ↦ hx.2.1.convexOn) hA_ψ_null (fun y hy ↦ ⟨hψ_bot y, hy⟩)
      (fun x hx y hy ↦ (hineq_real x hx y hy).1) (fun x hx y hy ↦ (hineq_real x hx y hy).2)
    have hψ_til_le_ψ : ∀ y ∈ A_ψ, ψ_til y ≤ (ψ y).toReal := fun y hy ↦
      dualEnvelopeUpper_le_toReal hS_μ_ne (hψ_bot y) hy
        (fun x hx ↦ (hineq_real x hx y hy).1) (fun x hx ↦ (hineq_real x hx y hy).2)
    have hν_good := ae_mem_potentialStrictSet_and_differentiableAt_of_ac h_irr hν_ac hψ_til_conv
    let κ : Kernel ℝ ℝ := π.condKernel
    let γ_ρ : Measure (ℝ × ℝ) := ρ ⊗ₘ κ
    have hγ_ρ_le₀ : γ_ρ ≤ sharedKernelPair π μ μ₁ 0 := by
      rw [sharedKernelPair_zero]; exact compProd_mono_left hρ_le_μ₁ κ
    have hγ_ρ_le₁ : γ_ρ ≤ sharedKernelPair π μ μ₁ 1 := by
      rw [sharedKernelPair_one]; exact compProd_mono_left hρ_le_μ₂ κ
    have hγ_ρ_le_π : γ_ρ ≤ π := by
      rw [← hπ_mart.isCoupling.compProd_condKernel]; exact compProd_mono_left hρ_le_μ κ
    have hγ_ρ_snd_le_ν : γ_ρ.snd ≤ ν := by
      rw [← hπ_mart.snd_eq]; exact Measure.map_mono hγ_ρ_le_π measurable_snd
    have hp_Aψ : ∀ᵐ p ∂γ_ρ, p.2 ∈ A_ψ := by
      have hA_ψ_compl : A_ψᶜ = ψ ⁻¹' {⊤} := by ext y; simp [A_ψ]
      rw [ae_iff]; have hpre : {p : ℝ × ℝ | ¬ p.2 ∈ A_ψ} = Prod.snd ⁻¹' A_ψᶜ := rfl
      rw [hpre, hA_ψ_compl, ← Measure.snd_apply (hψ_m (measurableSet_singleton ⊤)), ← hA_ψ_compl]
      exact nonpos_iff_eq_zero.mp ((hγ_ρ_snd_le_ν _).trans_eq hA_ψ_null)
    have hp_νgood : ∀ᵐ p ∂γ_ρ, p.2 ∈ potentialStrictSet μ ν ∧ DifferentiableAt ℝ ψ_til p.2 := by
      obtain ⟨B, hEB, hB_meas, hB_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hν_good)
      have hsub : {p : ℝ × ℝ | ¬ (p.2 ∈ potentialStrictSet μ ν ∧ DifferentiableAt ℝ ψ_til p.2)} ⊆
          Prod.snd ⁻¹' B := fun _ hp ↦ hEB hp
      rw [ae_iff]
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
      rw [← Measure.snd_apply hB_meas]
      exact (hγ_ρ_snd_le_ν B).trans_eq hB_null
    have hp_eq₀ : ∀ᵐ p ∂γ_ρ,
        ((c₁ p.1 : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ 0 p.1 * (p.2 - p.1) : ℝ) : EReal) := by
      have h0 := hopt_eq (sharedKernelPair π μ μ₁) hγ_opt 0
      rw [americanCostVec_zero] at h0
      exact ae_mono hγ_ρ_le₀ h0
    have hp_eq₁ : ∀ᵐ p ∂γ_ρ,
        ((c₂ p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ 1 p.1 * (p.2 - p.1) : ℝ) : EReal) := by
      have h1 := hopt_eq (sharedKernelPair π μ μ₁) hγ_opt 1
      rw [americanCostVec_one] at h1
      exact ae_mono hγ_ρ_le₁ h1
    have hx_Sμ : ∀ᵐ x ∂ρ, x ∈ S_μ := ae_mono hρ_le_μ (ae_iff.mpr hS_μ_null)
    have hx_bary : ∀ᵐ x ∂ρ, ∫ y, y ∂(κ x) = x :=
      ae_mono hρ_le_μ hπ_mart.ae_integral_condKernel_eq
    have hy_all : ∀ᵐ x ∂ρ, ∀ᵐ y ∂(κ x),
        y ∈ A_ψ ∧ y ∈ potentialStrictSet μ ν ∧ DifferentiableAt ℝ ψ_til y ∧
        ((c₁ x : ℝ) : EReal) = φ x + ψ y + ((θ 0 x * (y - x) : ℝ) : EReal) ∧
        ((c₂ (x, y) : ℝ) : EReal) = φ x + ψ y + ((θ 1 x * (y - x) : ℝ) : EReal) := by
      have hall : ∀ᵐ p ∂γ_ρ,
          p.2 ∈ A_ψ ∧ p.2 ∈ potentialStrictSet μ ν ∧ DifferentiableAt ℝ ψ_til p.2 ∧
          ((c₁ p.1 : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ 0 p.1 * (p.2 - p.1) : ℝ) : EReal) ∧
          ((c₂ p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ 1 p.1 * (p.2 - p.1) : ℝ) : EReal) := by
        filter_upwards [hp_Aψ, hp_νgood, hp_eq₀, hp_eq₁] with p h1 ⟨h2, h3⟩ h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      exact Measure.ae_ae_of_ae_compProd hall
    have hx_contra : ∀ᵐ x ∂ρ, False := by
      filter_upwards [hx_Sμ, hx_bary, hy_all] with x hxS hbary hy_ae
      let T_x : Set ℝ := {y : ℝ | DifferentiableAt ℝ (fun t : ℝ ↦ c₂ (x, t)) y ∧
        deriv (fun t : ℝ ↦ c₂ (x, t)) y = h₀ x - h₁ x}
      have hT_sub : T_x.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
        Convex.eq_of_strictConvexOn_deriv_eq hxS.2.1 hy₁.1 hy₂.1 (hy₁.2.trans hy₂.2.symm)
      have hy_T : ∀ᵐ y ∂(κ x), y ∈ T_x := by
        filter_upwards [hy_ae] with y ⟨hyA, hyI, hy_diff, heq0, heq1⟩
        have hφ_coe : ((φ x).toReal : EReal) = φ x := EReal.coe_toReal hxS.1 (hφ_bot x)
        have hψ_coe : ((ψ y).toReal : EReal) = ψ y := EReal.coe_toReal hyA (hψ_bot y)
        rw [← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_eq_coe_iff] at heq0 heq1
        have hval0 : f x + h₀ x * (y - x) + c₁ x = (ψ y).toReal := by dsimp only [f, h₀]; linarith
        have hval1 : f x + h₁ x * (y - x) + c₂ (x, y) = (ψ y).toReal := by
          dsimp only [f, h₁]; linarith
        have hψ_til_eq : ψ_til y = (ψ y).toReal :=
          le_antisymm (hψ_til_le_ψ y hyA) (hval0 ▸ hψ_til_ge₀ x hxS y hyI)
        have haff_diff : DifferentiableAt ℝ (fun t : ℝ ↦ f x + h₀ x * (t - x) + c₁ x) y := by
          fun_prop
        have hder0 : h₀ x = deriv ψ_til y := by
          have hd := deriv_eq_of_le_on_open_of_eq h_irr.isOpen hyI
            (fun t ht ↦ hψ_til_ge₀ x hxS t ht) (hval0.trans hψ_til_eq.symm) haff_diff hy_diff
          have haff_der : deriv (fun t : ℝ ↦ f x + h₀ x * (t - x) + c₁ x) y = h₀ x := by
            have hhas : HasDerivAt (fun t : ℝ ↦ f x + h₀ x * (t - x) + c₁ x) (h₀ x) y := by
              simpa using (((hasDerivAt_id y).sub_const x).const_mul (h₀ x)).const_add
                (f x) |>.add_const (c₁ x)
            exact hhas.deriv
          rw [haff_der] at hd; exact hd
        let η : ℝ → ℝ := fun t ↦ ψ_til t - f x - h₁ x * (t - x)
        have hη_diff : DifferentiableAt ℝ η y := by
          dsimp only [η]
          exact (hy_diff.sub_const _).sub ((differentiableAt_id.sub_const x).const_mul _)
        have hη_der : deriv η y = deriv ψ_til y - h₁ x := by
          have hhas_sub : HasDerivAt (fun t : ℝ ↦ f x + h₁ x * (t - x)) (h₁ x) y := by
            simpa using (((hasDerivAt_id y).sub_const x).const_mul (h₁ x)).const_add (f x)
          have hcongr : η = ψ_til - fun t ↦ f x + h₁ x * (t - x) := by
            ext t; dsimp only [η, Pi.sub_apply]; ring
          rw [hcongr, deriv_sub hy_diff hhas_sub.differentiableAt, hhas_sub.deriv]
        have hder1 := differentiableAt_and_deriv_eq_of_convexOn_le_on_open_of_eq h_irr.isOpen hyI
          hxS.2.1.convexOn (fun t ht ↦ by dsimp only [η]; linarith [hψ_til_ge₁ x hxS t ht])
          (by dsimp only [η]; linarith [hval1, hψ_til_eq]) hη_diff
        have h_eq : deriv η y = h₀ x - h₁ x := by rw [hη_der, hder0]
        exact ⟨hder1.1, hder1.2.trans h_eq⟩
      obtain ⟨y₀, hy₀_mem⟩ := (hy_T.and hy_ae).exists
      have hdirac : κ x = Measure.dirac y₀ :=
        dirac_of_ae_eq (hy_T.mono fun y hy ↦ hT_sub hy hy₀_mem.1)
      have hy₀_eq_x : y₀ = x := by
        have hb := hbary
        rw [hdirac, integral_dirac] at hb
        exact hb
      subst hy₀_eq_x
      obtain ⟨-, -, -, heq0, heq1⟩ := hy₀_mem.2
      have hφ_coe : ((φ y₀).toReal : EReal) = φ y₀ := EReal.coe_toReal hxS.1 (hφ_bot y₀)
      have hψ_coe : ((ψ y₀).toReal : EReal) = ψ y₀ := EReal.coe_toReal hy₀_mem.2.1 (hψ_bot y₀)
      rw [← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq0 heq1
      simp only [sub_self, mul_zero, add_zero] at heq0 heq1
      exact hxS.2.2 (by linarith)
    have hρ_univ : ρ Set.univ = 0 := by
      simpa only [not_false_eq_true, ofPred_true] using ae_iff.mp hx_contra
    exact hρ0 (Measure.measure_univ_eq_zero.mp hρ_univ)

/-! ### Component-wise reduction and Theorem 1.1 (General case) -/

/-- **Theorem 1.1 (`\label{main}`, purity)**: under `[A]`, `ConvexOrder μ ν`,
`\nu \ll \mathrm{Leb}`, strict convexity of `y \mapsto c_2(x, y)` and `c_1(x) \neq c_2(x, x)`
for `\mu`-a.e. `x`, and `P_c = \overline{P}_c`, every American primal optimizer `(\pi, \mu_1)`
satisfies `\mu_1 \perp \mu - \mu_1`. -/
theorem americanOptimizer_mutuallySingular
    {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    (hν_ac : ν ≪ (volume : Measure ℝ))
    (hc₂_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    (hc_ne : ∀ᵐ x ∂μ, c₁ x ≠ c₂ (x, x))
    (heq_val : americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν)
    {π : Measure (ℝ × ℝ)} {μ₁ : Measure ℝ}
    (hopt : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁) :
    μ₁.MutuallySingular (μ - μ₁) := by
  rw [mutuallySingular_sub_iff_inf_eq_zero]
  set ρ : Measure ℝ := μ₁ ⊓ (μ - μ₁)
  rcases isAmericanPrimalOptimizer_iff.mp hopt with ⟨hπ_mart, hμ₁, hopt_val⟩
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have : IsFiniteMeasure π := hπ_mart.isFiniteMeasure
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have : IsFiniteMeasure (μ - μ₁) := isFiniteMeasure_of_le μ Measure.sub_le
  have hρ_le_μ₁ : ρ ≤ μ₁ := inf_le_left
  have hρ_le_μ₂ : ρ ≤ μ - μ₁ := inf_le_right
  have hρ_le_μ : ρ ≤ μ := hρ_le_μ₁.trans hμ₁
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hρ_le_μ
  obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ := hdom
  have hc_vec_cont : ∀ l : Fin 2, Continuous (americanCostVec c₁ c₂ l) :=
    forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩
  have hdom_vec : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ ∧
      Integrable w' ν ∧ ∀ x y : ℝ, ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| ≤ v' x + w' y :=
    ⟨v, w, hv_c, hw_c, hv_i, hw_i, fun x y ↦
      (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)⟩
  let κ : Kernel ℝ ℝ := π.condKernel
  have hcomp_π : μ ⊗ₘ κ = π := hπ_mart.isCoupling.compProd_condKernel
  have hc₁_int_μ : Integrable c₁ μ := by
    refine (hv_i.add (integrable_const (w 0))).mono' hc₁.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have h := hdom_le x 0
    linarith [abs_nonneg (c₂ (x, 0))]
  have hc₂_int_π : Integrable c₂ π := by
    have h := ((isRelaxedMartingalePlan_sharedKernelPair hπ_mart hμ₁).integrable_of_dom
      hc_vec_cont hv_i hw_i
      (fun x y ↦ (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)) 1).2
    rw [americanCostVec_one, Fin.sum_univ_two,
      sharedKernelPair_zero_add_one_eq hπ_mart hμ₁] at h
    exact h
  have hc₂_int_comp : Integrable c₂ (μ ⊗ₘ κ) := hcomp_π ▸ hc₂_int_π
  have hcomp_payoff : ∀ {α : Measure ℝ}, α ≤ μ →
      americanPrimalPayoff c₁ c₂ π μ α =
        (∫ x, c₁ x ∂α) + ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - α) := by
    intro α hα
    have : IsFiniteMeasure α := isFiniteMeasure_of_le μ hα
    have : IsFiniteMeasure (μ - α) := isFiniteMeasure_of_le μ Measure.sub_le
    rw [americanPrimalPayoff_apply, integral_fst_sharedKernelPair_zero hπ_mart hα c₁,
      sharedKernelPair_one, Measure.integral_compProd (hc₂_int_comp.mono_measure
        (compProd_mono_left Measure.sub_le κ))]
  have hcomp_null : ∀ n : ℕ, ρ (potentialComponent μ ν n) = 0 := by
    intro n
    cases n with
    | zero =>
      rw [potentialComponent_zero]
      let I₀ := potentialZeroSet μ ν
      have hI₀_meas : MeasurableSet I₀ :=
        (isClosed_potentialZeroSet hμν.hasFiniteFirstMoment_left.integrable_id
          hμν.hasFiniteFirstMoment_right.integrable_id).measurableSet
      have hp_zero : ∀ᵐ p ∂(μ ⊗ₘ κ), p.1 ∈ I₀ → p.1 = p.2 :=
        hcomp_π ▸ hπ_mart.ae_fst_eq_snd_of_mem_potentialZeroSet
      have hx_dirac : ∀ᵐ x ∂μ, x ∈ I₀ → ∫ y, c₂ (x, y) ∂(κ x) = c₂ (x, x) := by
        filter_upwards [Measure.ae_ae_of_ae_compProd hp_zero] with x hx hxI₀
        rw [dirac_of_ae_eq (hx.mono fun y hy ↦ (hy hxI₀).symm), integral_dirac]
      let B_pos : Set ℝ := I₀ ∩ {x : ℝ | c₂ (x, x) < c₁ x}
      let B_neg : Set ℝ := I₀ ∩ {x : ℝ | c₁ x < c₂ (x, x)}
      have hB_pos_m : MeasurableSet B_pos :=
        hI₀_meas.inter (measurableSet_lt (hc₂.comp (continuous_id.prodMk continuous_id)).measurable
          hc₁.measurable)
      have hB_neg_m : MeasurableSet B_neg :=
        hI₀_meas.inter (measurableSet_lt hc₁.measurable
          (hc₂.comp (continuous_id.prodMk continuous_id)).measurable)
      have hρ_pos : ρ B_pos = 0 := by
        let δ : Measure ℝ := ρ.restrict B_pos
        have hδ_le_ρ : δ ≤ ρ := Measure.restrict_le_self
        have hδ_le_μ₂ : δ ≤ μ - μ₁ := hδ_le_ρ.trans hρ_le_μ₂
        have hδ_le_μ : δ ≤ μ := hδ_le_ρ.trans hρ_le_μ
        have : IsFiniteMeasure δ := isFiniteMeasure_of_le μ hδ_le_μ
        let μ₁' : Measure ℝ := μ₁ + δ
        have hμ₁'_le : μ₁' ≤ μ := by
          calc μ₁ + δ ≤ μ₁ + (μ - μ₁) := add_le_add_right hδ_le_μ₂ μ₁
            _ = μ := by rw [add_comm, Measure.sub_add_cancel_of_le hμ₁]
        have : IsFiniteMeasure μ₁' := isFiniteMeasure_of_le μ hμ₁'_le
        have : IsFiniteMeasure ((μ - μ₁) - δ) :=
          isFiniteMeasure_of_le μ (Measure.sub_le.trans Measure.sub_le)
        have hμ_sub_μ₁' : μ - μ₁' = (μ - μ₁) - δ := by
          ext s hs
          rw [Measure.sub_apply hs hμ₁'_le, Measure.sub_apply hs hδ_le_μ₂,
            Measure.sub_apply hs hμ₁, add_apply, tsub_tsub]
        have hpay_le : americanPrimalPayoff c₁ c₂ π μ μ₁' ≤ americanPrimalPayoff c₁ c₂ π μ μ₁ :=
          (le_americanPrimalValue hc₁ hc₂ ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ hπ_mart
            hμ₁'_le).trans_eq hopt_val.symm
        rw [hcomp_payoff hμ₁'_le, hcomp_payoff hμ₁] at hpay_le
        have hint_g : Integrable (fun x : ℝ ↦ ∫ y, c₂ (x, y) ∂(κ x)) μ :=
          hc₂_int_comp.integral_compProd
        have hadd1 : ∫ x, c₁ x ∂μ₁' = (∫ x, c₁ x ∂μ₁) + ∫ x, c₁ x ∂δ :=
          integral_add_measure (hc₁_int_μ.mono_measure hμ₁) (hc₁_int_μ.mono_measure hδ_le_μ)
        have hadd2 : ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - μ₁) =
            (∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - μ₁')) +
              ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂δ := by
          rw [hμ_sub_μ₁', ← integral_add_measure
            (hint_g.mono_measure (Measure.sub_le.trans Measure.sub_le))
            (hint_g.mono_measure hδ_le_μ), Measure.sub_add_cancel_of_le hδ_le_μ₂]
        have hdiff_le : ∫ x, (c₁ x - ∫ y, c₂ (x, y) ∂(κ x)) ∂δ ≤ 0 := by
          rw [integral_sub (hc₁_int_μ.mono_measure hδ_le_μ) (hint_g.mono_measure hδ_le_μ)]
          linarith
        have hae_pos : ∀ᵐ x ∂δ, 0 ≤ c₁ x - ∫ y, c₂ (x, y) ∂(κ x) := by
          have hae_dir : ∀ᵐ x ∂δ, x ∈ I₀ → ∫ y, c₂ (x, y) ∂(κ x) = c₂ (x, x) :=
            ae_mono hδ_le_μ hx_dirac
          filter_upwards [ae_restrict_mem hB_pos_m, hae_dir] with x hxB hdir
          rw [hdir hxB.1]; exact sub_nonneg.mpr (le_of_lt hxB.2)
        have hae_zero : (fun x : ℝ ↦ c₁ x - ∫ y, c₂ (x, y) ∂(κ x)) =ᵐ[δ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hae_pos
            ((hc₁_int_μ.sub hint_g).mono_measure hδ_le_μ)).mp
            (le_antisymm hdiff_le (integral_nonneg_of_ae hae_pos))
        have hae_dir : ∀ᵐ x ∂δ, x ∈ I₀ → ∫ y, c₂ (x, y) ∂(κ x) = c₂ (x, x) :=
          ae_mono hδ_le_μ hx_dirac
        have hfalse : ∀ᵐ x ∂δ, False := by
          filter_upwards [ae_restrict_mem hB_pos_m, hae_dir, hae_zero] with x hxB hdir h0
          dsimp only [Pi.zero_apply] at h0
          rw [hdir hxB.1] at h0
          linarith [show c₂ (x, x) < c₁ x from hxB.2]
        have hδ_univ : δ Set.univ = 0 := by
          simpa only [not_false_eq_true, ofPred_true] using ae_iff.mp hfalse
        have hδ0 : δ = 0 := Measure.measure_univ_eq_zero.mp hδ_univ
        have hval := congrArg (fun m : Measure ℝ ↦ m Set.univ) hδ0
        simpa only [δ, Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using hval
      have hρ_neg : ρ B_neg = 0 := by
        let δ : Measure ℝ := ρ.restrict B_neg
        have hδ_le_ρ : δ ≤ ρ := Measure.restrict_le_self
        have hδ_le_μ₁ : δ ≤ μ₁ := hδ_le_ρ.trans hρ_le_μ₁
        have hδ_le_μ : δ ≤ μ := hδ_le_ρ.trans hρ_le_μ
        have : IsFiniteMeasure δ := isFiniteMeasure_of_le μ hδ_le_μ
        let μ₁' : Measure ℝ := μ₁ - δ
        have hμ₁'_le : μ₁' ≤ μ := Measure.sub_le.trans hμ₁
        have : IsFiniteMeasure μ₁' := isFiniteMeasure_of_le μ hμ₁'_le
        have hμ_sub_μ₁' : μ - μ₁' = (μ - μ₁) + δ := by
          ext s hs
          rw [Measure.sub_apply hs hμ₁'_le, add_apply, Measure.sub_apply hs hμ₁,
            Measure.sub_apply hs hδ_le_μ₁, ← ENNReal.add_right_inj (measure_ne_top μ₁ s)]
          have h1 : δ s ≤ μ₁ s := hδ_le_μ₁ s
          have h2 : μ₁ s ≤ μ s := hμ₁ s
          have h3 : μ₁ s - δ s ≤ μ s := tsub_le_self.trans h2
          calc
            μ₁ s + (μ s - (μ₁ s - δ s))
              = ((μ₁ s - δ s) + δ s) + (μ s - (μ₁ s - δ s)) := by
                  rw [tsub_add_cancel_of_le h1]
            _ = (μ s - (μ₁ s - δ s)) + (μ₁ s - δ s) + δ s := by ac_rfl
            _ = μ s + δ s := by rw [tsub_add_cancel_of_le h3]
            _ = μ₁ s + (μ s - μ₁ s) + δ s := by
                  rw [add_comm (μ₁ s), tsub_add_cancel_of_le h2]
            _ = μ₁ s + ((μ s - μ₁ s) + δ s) := add_assoc _ _ _
        have hpay_le : americanPrimalPayoff c₁ c₂ π μ μ₁' ≤ americanPrimalPayoff c₁ c₂ π μ μ₁ :=
          (le_americanPrimalValue hc₁ hc₂ ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ hπ_mart
            hμ₁'_le).trans_eq hopt_val.symm
        rw [hcomp_payoff hμ₁'_le, hcomp_payoff hμ₁] at hpay_le
        have hint_g : Integrable (fun x : ℝ ↦ ∫ y, c₂ (x, y) ∂(κ x)) μ :=
          hc₂_int_comp.integral_compProd
        have hadd1 : ∫ x, c₁ x ∂μ₁ = (∫ x, c₁ x ∂μ₁') + ∫ x, c₁ x ∂δ := by
          have hμ₁_split : μ₁' + δ = μ₁ := Measure.sub_add_cancel_of_le hδ_le_μ₁
          conv_lhs => rw [← hμ₁_split]
          exact integral_add_measure (hc₁_int_μ.mono_measure hμ₁'_le)
            (hc₁_int_μ.mono_measure hδ_le_μ)
        have hadd2 : ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - μ₁') =
            (∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - μ₁)) +
              ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂δ := by
          rw [hμ_sub_μ₁', integral_add_measure
            (hint_g.mono_measure Measure.sub_le) (hint_g.mono_measure hδ_le_μ)]
        have hdiff_le : ∫ x, ((∫ y, c₂ (x, y) ∂(κ x)) - c₁ x) ∂δ ≤ 0 := by
          rw [integral_sub (hint_g.mono_measure hδ_le_μ) (hc₁_int_μ.mono_measure hδ_le_μ)]
          linarith
        have hae_pos : ∀ᵐ x ∂δ, 0 ≤ (∫ y, c₂ (x, y) ∂(κ x)) - c₁ x := by
          have hae_dir : ∀ᵐ x ∂δ, x ∈ I₀ → ∫ y, c₂ (x, y) ∂(κ x) = c₂ (x, x) :=
            ae_mono hδ_le_μ hx_dirac
          filter_upwards [ae_restrict_mem hB_neg_m, hae_dir] with x hxB hdir
          rw [hdir hxB.1]; exact sub_nonneg.mpr (le_of_lt hxB.2)
        have hae_zero : (fun x : ℝ ↦ (∫ y, c₂ (x, y) ∂(κ x)) - c₁ x) =ᵐ[δ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hae_pos
            ((hint_g.sub hc₁_int_μ).mono_measure hδ_le_μ)).mp
            (le_antisymm hdiff_le (integral_nonneg_of_ae hae_pos))
        have hae_dir : ∀ᵐ x ∂δ, x ∈ I₀ → ∫ y, c₂ (x, y) ∂(κ x) = c₂ (x, x) :=
          ae_mono hδ_le_μ hx_dirac
        have hfalse : ∀ᵐ x ∂δ, False := by
          filter_upwards [ae_restrict_mem hB_neg_m, hae_dir, hae_zero] with x hxB hdir h0
          dsimp only [Pi.zero_apply] at h0
          rw [hdir hxB.1] at h0
          linarith [show c₁ x < c₂ (x, x) from hxB.2]
        have hδ_univ : δ Set.univ = 0 := by
          simpa only [not_false_eq_true, ofPred_true] using ae_iff.mp hfalse
        have hδ0 : δ = 0 := Measure.measure_univ_eq_zero.mp hδ_univ
        have hval := congrArg (fun m : Measure ℝ ↦ m Set.univ) hδ0
        simpa only [δ, Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using hval
      have hsub_I₀ : I₀ ⊆ B_pos ∪ B_neg ∪ {x : ℝ | c₁ x = c₂ (x, x)} := by
        intro x hx
        rcases lt_trichotomy (c₂ (x, x)) (c₁ x) with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · exact Or.inr h2.symm
        · exact Or.inl (Or.inr ⟨hx, h3⟩)
      have hμ_eq_null : μ {x : ℝ | c₁ x = c₂ (x, x)} = 0 := by
        simpa only [not_not] using ae_iff.mp hc_ne
      have hnull_eq : ρ {x : ℝ | c₁ x = c₂ (x, x)} = 0 :=
        nonpos_iff_eq_zero.mp ((hρ_le_μ {x : ℝ | c₁ x = c₂ (x, x)}).trans_eq hμ_eq_null)
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub_I₀).trans ?_)
      exact (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans (by
        rw [hρ_pos, hρ_neg, hnull_eq]; simp))
    | succ k =>
      rw [potentialComponent_succ]
      let I_k := openIntervalComponent (potentialStrictSet μ ν) k
      have hI_k_meas : MeasurableSet I_k :=
        (isOpen_openIntervalComponent hμν.isOpen_potentialStrictSet k).measurableSet
      by_cases hμk : μ I_k = 0
      · exact nonpos_iff_eq_zero.mp ((hρ_le_μ I_k).trans_eq hμk)
      · let m : ℝ≥0∞ := μ I_k
        have hm_top : m ≠ ⊤ := measure_ne_top μ I_k
        have hminv_ne0 : m⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hm_top
        have hminv_top : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμk
        have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hμk hm_top
        let μ_k : Measure ℝ := m⁻¹ • μ.restrict I_k
        let π_k : Measure (ℝ × ℝ) := m⁻¹ • π.restrict (I_k ×ˢ Set.univ)
        let ν_k : Measure ℝ := π_k.snd
        let μ₁_k : Measure ℝ := m⁻¹ • μ₁.restrict I_k
        have hπ_rest : IsMartingaleCouplingMeasure (π.restrict (I_k ×ˢ Set.univ))
            (μ.restrict I_k) (π.restrict (I_k ×ˢ Set.univ)).snd :=
          hπ_mart.isMartingaleCouplingMeasure_restrict_component k
        have hν_k_eq : ν_k = m⁻¹ • (π.restrict (I_k ×ˢ Set.univ)).snd := by
          dsimp only [ν_k, π_k, Measure.snd]
          exact Measure.map_smul m⁻¹ measurable_snd.aemeasurable
        have hπ_k : IsMartingaleCouplingMeasure π_k μ_k ν_k := by
          rw [hν_k_eq]; exact isMartingaleCouplingMeasure_smul hπ_rest hminv_top
        have h_irr_k : IsIrreducibleConvexOrder μ_k ν_k := by
          rw [hν_k_eq]; exact hπ_mart.isIrreducibleConvexOrder_normalized_component hμk
        have : IsProbabilityMeasure μ_k := h_irr_k.isProbabilityMeasure_left
        have : IsProbabilityMeasure ν_k := h_irr_k.isProbabilityMeasure_right
        have : IsFiniteMeasure π_k := hπ_k.isFiniteMeasure
        have hμ_k_le : μ_k ≤ m⁻¹ • μ := smul_mono_right m⁻¹ Measure.restrict_le_self
        have hν_k_le : ν_k ≤ m⁻¹ • ν := by
          rw [hν_k_eq, ← hπ_mart.snd_eq]
          exact smul_mono_right m⁻¹ (Measure.map_mono Measure.restrict_le_self measurable_snd)
        have hν_k_ac : ν_k ≪ (volume : Measure ℝ) := by
          refine (Measure.absolutelyContinuous_of_le hν_k_le).trans (Measure.AbsolutelyContinuous.mk
            fun s hs hvol ↦ ?_)
          simp only [smul_apply, smul_eq_mul, hν_ac hvol, mul_zero]
        have : IsFiniteMeasure (μ.restrict I_k) := isFiniteMeasure_of_le μ Measure.restrict_le_self
        have : IsFiniteMeasure (μ₁.restrict I_k) :=
          isFiniteMeasure_of_le μ (Measure.restrict_le_self.trans hμ₁)
        have : IsFiniteMeasure ((μ - μ₁).restrict I_k) :=
          isFiniteMeasure_of_le μ (Measure.restrict_le_self.trans Measure.sub_le)
        have hμ₁_k_add : (m⁻¹ • (μ - μ₁).restrict I_k) + μ₁_k = μ_k := by
          dsimp only [μ₁_k, μ_k]
          rw [← smul_add, ← Measure.restrict_add, Measure.sub_add_cancel_of_le hμ₁]
        have hμ₁_k_le : μ₁_k ≤ μ_k := by
          rw [← hμ₁_k_add]; exact Measure.le_iff.mpr fun s _ ↦ le_add_self
        have : IsFiniteMeasure μ₁_k := isFiniteMeasure_of_le μ_k hμ₁_k_le
        have hμ_k_sub : μ_k - μ₁_k = m⁻¹ • (μ - μ₁).restrict I_k := by
          ext s hs
          rw [Measure.sub_apply hs hμ₁_k_le, ← hμ₁_k_add, add_apply,
            ENNReal.add_sub_cancel_right (measure_ne_top μ₁_k s)]
        have hκ_eq_k : κ =ᵐ[μ_k] π_k.condKernel := by
          rw [hπ_k.isCoupling.ae_eq_condKernel_iff_compProd_eq]
          dsimp only [μ_k, π_k]
          rw [← smul_compProd_left hminv_top κ, ← restrict_compProd_fst_set κ hI_k_meas, hcomp_π]
        have hsk_k0 : sharedKernelPair π_k μ_k μ₁_k 0 = m⁻¹ • (μ₁.restrict I_k) ⊗ₘ κ := by
          rw [sharedKernelPair_zero, ← Measure.compProd_congr (ae_mono hμ₁_k_le hκ_eq_k),
            smul_compProd_left hminv_top]
        have hsk_k1 : sharedKernelPair π_k μ_k μ₁_k 1 =
            m⁻¹ • ((μ - μ₁).restrict I_k) ⊗ₘ κ := by
          rw [sharedKernelPair_one, hμ_k_sub,
            ← Measure.compProd_congr (ae_mono (hμ_k_sub ▸ Measure.sub_le) hκ_eq_k),
            smul_compProd_left hminv_top]
        let γ := sharedKernelPair π μ μ₁
        have hγ_opt : IsRelaxedPrimalOptimizer (americanCostVec c₁ c₂) μ ν γ :=
          hopt.isRelaxedPrimalOptimizer heq_val
        have hγ0_rest : (γ 0).restrict (I_k ×ˢ Set.univ) = (μ₁.restrict I_k) ⊗ₘ κ := by
          dsimp only [γ]; rw [sharedKernelPair_zero]; exact restrict_compProd_fst_set κ hI_k_meas
        have hγ1_rest : (γ 1).restrict (I_k ×ˢ Set.univ) = ((μ - μ₁).restrict I_k) ⊗ₘ κ := by
          dsimp only [γ]; rw [sharedKernelPair_one]; exact restrict_compProd_fst_set κ hI_k_meas
        have hγ0_rest_c : (γ 0).restrict (I_kᶜ ×ˢ Set.univ) = (μ₁.restrict I_kᶜ) ⊗ₘ κ := by
          dsimp only [γ]; rw [sharedKernelPair_zero]
          exact restrict_compProd_fst_set κ hI_k_meas.compl
        have hγ1_rest_c : (γ 1).restrict (I_kᶜ ×ˢ Set.univ) = ((μ - μ₁).restrict I_kᶜ) ⊗ₘ κ := by
          dsimp only [γ]; rw [sharedKernelPair_one]
          exact restrict_compProd_fst_set κ hI_k_meas.compl
        have hrel_bound : ∀ γ'_k : Fin 2 → Measure (ℝ × ℝ), IsRelaxedMartingalePlan μ_k ν_k γ'_k →
            relaxedPrimalPayoff (americanCostVec c₁ c₂) γ'_k ≤
              americanPrimalPayoff c₁ c₂ π_k μ_k μ₁_k := by
          intro γ'_k hγ'_k
          let γ_glue : Fin 2 → Measure (ℝ × ℝ) :=
            fun l ↦ m • γ'_k l + (γ l).restrict (I_kᶜ ×ˢ Set.univ)
          have hglue_plan : IsRelaxedMartingalePlan μ ν γ_glue := by
            refine isRelaxedMartingalePlan_iff.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
            · rw [Fin.sum_univ_two]
              dsimp only [γ_glue]
              have hmart_k : IsMartingaleCouplingMeasure (m • (γ'_k 0 + γ'_k 1))
                  (μ.restrict I_k) (π.restrict (I_k ×ˢ Set.univ)).snd := by
                have hsum'_k : ∑ l : Fin 2, γ'_k l = γ'_k 0 + γ'_k 1 := Fin.sum_univ_two _
                have hs0 : IsMartingaleCouplingMeasure (γ'_k 0 + γ'_k 1) μ_k ν_k := by
                  rw [← hsum'_k]; exact hγ'_k.sum_isMartingaleCouplingMeasure
                have hs := isMartingaleCouplingMeasure_smul hs0 hm_top
                dsimp only [μ_k] at hs
                rw [hν_k_eq, smul_smul, smul_smul, ENNReal.mul_inv_cancel hμk hm_top,
                  one_smul, one_smul] at hs
                exact hs
              have hsum_c : (γ 0).restrict (I_kᶜ ×ˢ Set.univ) + (γ 1).restrict (I_kᶜ ×ˢ Set.univ) =
                  π.restrict (I_kᶜ ×ˢ Set.univ) := by
                rw [← Measure.restrict_add, sharedKernelPair_zero_add_one_eq hπ_mart hμ₁]
              have hmart_c : IsMartingaleCouplingMeasure (π.restrict (I_kᶜ ×ˢ Set.univ))
                  (μ.restrict I_kᶜ) (π.restrict (I_kᶜ ×ˢ Set.univ)).snd := by
                have hfst_eq_c : (π.restrict (I_kᶜ ×ˢ Set.univ)).fst = μ.restrict I_kᶜ := by
                  ext s hs
                  rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs),
                    Measure.restrict_apply hs, ← hπ_mart.fst_eq,
                    Measure.fst_apply (hs.inter hI_k_meas.compl)]
                  refine congrArg π ?_
                  ext ⟨x, y⟩; simp [and_comm]
                have hcoupl_c : TauCeti.IsCoupling (π.restrict (I_kᶜ ×ˢ Set.univ))
                    (μ.restrict I_kᶜ) (π.restrict (I_kᶜ ×ˢ Set.univ)).snd :=
                  ⟨hfst_eq_c, rfl⟩
                have hfst_c : Integrable (Prod.fst : ℝ × ℝ → ℝ) (π.restrict (I_kᶜ ×ˢ Set.univ)) :=
                  hπ_mart.integrable_fst.mono_measure Measure.restrict_le_self
                have hsnd_c : Integrable (Prod.snd : ℝ × ℝ → ℝ) (π.restrict (I_kᶜ ×ˢ Set.univ)) :=
                  hπ_mart.integrable_snd.mono_measure Measure.restrict_le_self
                refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
                  ⟨hcoupl_c, inferInstance, ?_,
                    (integrable_map_measure aestronglyMeasurable_id
                      measurable_snd.aemeasurable).mpr hsnd_c, fun s hs ↦ ?_⟩
                · rw [← hfst_eq_c]
                  exact (integrable_map_measure aestronglyMeasurable_id
                    measurable_fst.aemeasurable).mpr hfst_c
                · rw [← hfst_eq_c]
                  dsimp only [Measure.fst]
                  have hsm : (∫ x in s, x ∂Measure.map Prod.fst (π.restrict (I_kᶜ ×ˢ Set.univ))) =
                      ∫ p in Prod.fst ⁻¹' s, p.1 ∂π.restrict (I_kᶜ ×ˢ Set.univ) :=
                    setIntegral_map hs continuous_id'.aestronglyMeasurable
                      measurable_fst.aemeasurable
                  rw [hsm, show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨x, y⟩; simp,
                    Measure.restrict_restrict (hs.prod MeasurableSet.univ),
                    show (s ×ˢ Set.univ) ∩ (I_kᶜ ×ˢ Set.univ) = (s ∩ I_kᶜ) ×ˢ Set.univ by
                      ext ⟨x, y⟩; simp, Set.prod_univ]
                  exact (hπ_mart.isMartingaleCoupling.setIntegral_eq
                    (hs.inter hI_k_meas.compl)).symm
              have htot := isMartingaleCouplingMeasure_add hmart_k hmart_c
              have hμ_tot : μ.restrict I_k + μ.restrict I_kᶜ = μ :=
                Measure.restrict_add_restrict_compl hI_k_meas
              have hν_tot : (π.restrict (I_k ×ˢ Set.univ)).snd +
                  (π.restrict (I_kᶜ ×ˢ Set.univ)).snd = ν := by
                have hcompl_prod : (I_kᶜ ×ˢ (Set.univ : Set ℝ)) =
                    (I_k ×ˢ (Set.univ : Set ℝ))ᶜ := by
                  ext ⟨x, y⟩; simp
                rw [← Measure.snd_add, hcompl_prod,
                  Measure.restrict_add_restrict_compl (hI_k_meas.prod MeasurableSet.univ),
                  hπ_mart.snd_eq]
              rw [hμ_tot, hν_tot] at htot
              have hπ_tot : m • (γ'_k 0 + γ'_k 1) + π.restrict (I_kᶜ ×ˢ Set.univ) =
                  γ_glue 0 + γ_glue 1 := by
                dsimp only [γ_glue]; rw [← hsum_c, smul_add, add_add_add_comm]
              rwa [hπ_tot] at htot
            · dsimp only [γ_glue]; rw [hγ0_rest_c]
              exact ((hγ'_k.isFiniteMartingaleTransport 0).smul hm_top).add
                (isFiniteMartingaleTransport_compProd_condKernel hπ_mart
                  (Measure.restrict_le_self.trans hμ₁))
            · dsimp only [γ_glue]; rw [hγ1_rest_c]
              exact ((hγ'_k.isFiniteMartingaleTransport 1).smul hm_top).add
                (isFiniteMartingaleTransport_compProd_condKernel hπ_mart
                  (Measure.restrict_le_self.trans Measure.sub_le))
          have hopt_le := (isRelaxedPrimalOptimizer_iff_forall_le hc_vec_cont hdom_vec).mp hγ_opt
            |>.2 γ_glue hglue_plan
          have hdom_k : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ_k ∧
              Integrable w' ν_k ∧
              ∀ x y : ℝ, ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| ≤ v' x + w' y :=
            ⟨v, w, hv_c, hw_c, (hv_i.smul_measure hminv_top).mono_measure hμ_k_le,
              (hw_i.smul_measure hminv_top).mono_measure hν_k_le, fun x y ↦
              (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)⟩
          have hγ'_int : ∀ l : Fin 2, Integrable (americanCostVec c₁ c₂ l) (γ'_k l) :=
            hγ'_k.integrable_of_exists_dom hc_vec_cont hdom_k
          have hγ_int : ∀ l : Fin 2, Integrable (americanCostVec c₁ c₂ l) (γ l) :=
            (isRelaxedPrimalOptimizer_iff.mp hγ_opt).1.integrable_of_exists_dom hc_vec_cont hdom_vec
          rw [relaxedPrimalPayoff_apply, relaxedPrimalPayoff_apply, Fin.sum_univ_two,
            Fin.sum_univ_two] at hopt_le
          have hglue_eval : ∀ l : Fin 2,
              ∫ p, americanCostVec c₁ c₂ l p ∂(γ_glue l) =
                m.toReal * ∫ p, americanCostVec c₁ c₂ l p ∂(γ'_k l) +
                  ∫ p in I_kᶜ ×ˢ Set.univ, americanCostVec c₁ c₂ l p ∂(γ l) := fun l ↦ by
            dsimp only [γ_glue]
            rw [integral_add_measure ((hγ'_int l).smul_measure hm_top)
              (hγ_int l).integrableOn, integral_smul_real]
          have hγ_split : ∀ l : Fin 2,
              ∫ p, americanCostVec c₁ c₂ l p ∂(γ l) =
                (∫ p in I_k ×ˢ Set.univ, americanCostVec c₁ c₂ l p ∂(γ l)) +
                  ∫ p in I_kᶜ ×ˢ Set.univ, americanCostVec c₁ c₂ l p ∂(γ l) := fun l ↦ by
            have hdisj : Disjoint (I_k ×ˢ (Set.univ : Set ℝ)) (I_kᶜ ×ˢ (Set.univ : Set ℝ)) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
            rw [← setIntegral_union hdisj (hI_k_meas.compl.prod MeasurableSet.univ)
              (hγ_int l).integrableOn (hγ_int l).integrableOn,
              ← Set.union_prod, Set.union_compl_self, Set.univ_prod_univ, setIntegral_univ]
          rw [hglue_eval 0, hglue_eval 1, hγ_split 0, hγ_split 1] at hopt_le
          have hsum_I_k : m.toReal * relaxedPrimalPayoff (americanCostVec c₁ c₂) γ'_k ≤
              (∫ p in I_k ×ˢ Set.univ, americanCostVec c₁ c₂ 0 p ∂(γ 0)) +
                ∫ p in I_k ×ˢ Set.univ, americanCostVec c₁ c₂ 1 p ∂(γ 1) := by
            rw [relaxedPrimalPayoff_apply, Fin.sum_univ_two]; linarith
          have hpay_k : americanPrimalPayoff c₁ c₂ π_k μ_k μ₁_k =
              (m.toReal)⁻¹ * ((∫ p in I_k ×ˢ Set.univ, americanCostVec c₁ c₂ 0 p ∂(γ 0)) +
                ∫ p in I_k ×ˢ Set.univ, americanCostVec c₁ c₂ 1 p ∂(γ 1)) := by
            rw [americanPrimalPayoff_apply, hsk_k0, hsk_k1, ← hγ0_rest, ← hγ1_rest,
              integral_smul_real, integral_smul_real, ENNReal.toReal_inv, mul_add,
              americanCostVec_zero, americanCostVec_one]
          rw [hpay_k]
          exact (le_inv_mul_iff₀ hm_real_pos).mpr (by linarith)
        have hdom_k : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ_k ∧
            Integrable w' ν_k ∧
            ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v' x + w' y :=
          ⟨v, w, hv_c, hw_c, (hv_i.smul_measure hminv_top).mono_measure hμ_k_le,
            (hw_i.smul_measure hminv_top).mono_measure hν_k_le, hdom_le⟩
        have hrel_val_le : relaxedPrimalValue (americanCostVec c₁ c₂) μ_k ν_k ≤
            americanPrimalPayoff c₁ c₂ π_k μ_k μ₁_k :=
          relaxedPrimalValue_le h_irr_k.convexOrder hrel_bound
        have hpay_le_val : americanPrimalPayoff c₁ c₂ π_k μ_k μ₁_k ≤
            americanPrimalValue c₁ c₂ μ_k ν_k :=
          le_americanPrimalValue hc₁ hc₂ hdom_k hπ_k hμ₁_k_le
        have hval_le_rel : americanPrimalValue c₁ c₂ μ_k ν_k ≤
            relaxedPrimalValue (americanCostVec c₁ c₂) μ_k ν_k :=
          americanPrimalValue_le_relaxedPrimalValue hc₁ hc₂ h_irr_k.convexOrder hdom_k
        have hopt_k : IsAmericanPrimalOptimizer c₁ c₂ μ_k ν_k π_k μ₁_k :=
          isAmericanPrimalOptimizer_iff.mpr
            ⟨hπ_k, hμ₁_k_le, le_antisymm hpay_le_val (hval_le_rel.trans hrel_val_le)⟩
        have heq_val_k : americanPrimalValue c₁ c₂ μ_k ν_k =
            relaxedPrimalValue (americanCostVec c₁ c₂) μ_k ν_k :=
          le_antisymm hval_le_rel (hrel_val_le.trans hpay_le_val)
        have hμ_k_ac : μ_k ≪ μ := by
          refine (Measure.absolutelyContinuous_of_le hμ_k_le).trans
            (Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_)
          simp only [smul_apply, smul_eq_mul, hμs, mul_zero]
        have hsing_k := americanOptimizer_mutuallySingular_of_isIrreducibleConvexOrder hc₁ hc₂
          h_irr_k hdom_k hν_k_ac (hμ_k_ac.ae_le hc₂_strict) (hμ_k_ac.ae_le hc_ne)
          heq_val_k hopt_k
        rw [mutuallySingular_sub_iff_inf_eq_zero, hμ_k_sub] at hsing_k
        have hρ_k_le : m⁻¹ • ρ.restrict I_k ≤ μ₁_k ⊓ (μ_k - μ₁_k) := by
          rw [hμ_k_sub]
          exact le_inf (smul_mono_right m⁻¹ (Measure.restrict_mono Set.Subset.rfl hρ_le_μ₁))
            (smul_mono_right m⁻¹ (Measure.restrict_mono Set.Subset.rfl hρ_le_μ₂))
        have hρ_k_zero : m⁻¹ • ρ.restrict I_k = 0 := by
          rw [← hμ_k_sub] at hsing_k
          exact le_bot_iff.mp (hρ_k_le.trans_eq hsing_k)
        have hval := congrArg (fun q : Measure ℝ ↦ q Set.univ) hρ_k_zero
        simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, FunLike.coe_zero,
          Pi.zero_apply, mul_eq_zero, hminv_ne0, false_or] at hval
        exact hval
  have hρ0 : ρ = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← iUnion_potentialComponent_eq hμν]
    exact measure_iUnion_null hcomp_null
  exact hρ0

/-! ### Uniqueness of optimal exercise given an optimal coupling (Theorem 1.1) -/

/-- **Theorem 1.1 (`\label{main}`, conditional uniqueness)**: under the hypotheses of
`americanOptimizer_mutuallySingular`, if both `(\pi, \mu_1)` and `(\pi, \mu_1')` are American
primal optimizers with the same martingale coupling `\pi`, then `\mu_1 = \mu_1'`. -/
theorem americanOptimizer_unique_of_coupling
    {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    (hν_ac : ν ≪ (volume : Measure ℝ))
    (hc₂_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    (hc_ne : ∀ᵐ x ∂μ, c₁ x ≠ c₂ (x, x))
    (heq_val : americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν)
    {π : Measure (ℝ × ℝ)} {μ₁ μ₁' : Measure ℝ}
    (hopt : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁)
    (hopt' : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁') :
    μ₁ = μ₁' := by
  rcases isAmericanPrimalOptimizer_iff.mp hopt with ⟨hπ_mart, hμ₁, hopt_val⟩
  rcases isAmericanPrimalOptimizer_iff.mp hopt' with ⟨-, hμ₁', hopt'_val⟩
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsFiniteMeasure π := hπ_mart.isFiniteMeasure
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have : IsFiniteMeasure μ₁' := isFiniteMeasure_of_le μ hμ₁'
  have : IsFiniteMeasure (μ - μ₁) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (μ - μ₁') := isFiniteMeasure_of_le μ Measure.sub_le
  let half : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hhalf_ne0 : half ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hhalf_top : half ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hhalf_add : half + half = 1 := by
    dsimp only [half]; rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  have hhalf_real : half.toReal = 1 / 2 := by
    dsimp only [half]; rw [ENNReal.toReal_inv]; norm_num
  let μ_mid : Measure ℝ := half • (μ₁ + μ₁')
  have hμ_mid_le : μ_mid ≤ μ := by
    calc half • (μ₁ + μ₁') ≤ half • (μ + μ) := smul_mono_right half (add_le_add hμ₁ hμ₁')
      _ = half • μ + half • μ := smul_add half μ μ
      _ = (half + half) • μ := (add_smul half half μ).symm
      _ = μ := by rw [hhalf_add, one_smul]
  have : IsFiniteMeasure μ_mid := isFiniteMeasure_of_le μ hμ_mid_le
  have hfin_sub_sum : IsFiniteMeasure ((μ - μ₁) + (μ - μ₁')) := inferInstance
  have : IsFiniteMeasure (half • ((μ - μ₁) + (μ - μ₁'))) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hhalf_top.lt_top hfin_sub_sum.measure_univ_lt_top⟩
  have hμ_sub_mid : μ - μ_mid = half • ((μ - μ₁) + (μ - μ₁')) := by
    have hrearr : (μ₁ + μ₁') + ((μ - μ₁) + (μ - μ₁')) =
        (μ₁ + (μ - μ₁)) + (μ₁' + (μ - μ₁')) := by ac_rfl
    have hsum : μ_mid + half • ((μ - μ₁) + (μ - μ₁')) = μ := by
      calc half • (μ₁ + μ₁') + half • ((μ - μ₁) + (μ - μ₁'))
          = half • ((μ₁ + μ₁') + ((μ - μ₁) + (μ - μ₁'))) := (smul_add _ _ _).symm
        _ = half • ((μ₁ + (μ - μ₁)) + (μ₁' + (μ - μ₁'))) := by rw [hrearr]
        _ = half • (μ + μ) := by
            rw [add_comm μ₁, Measure.sub_add_cancel_of_le hμ₁,
              add_comm μ₁', Measure.sub_add_cancel_of_le hμ₁']
        _ = half • μ + half • μ := smul_add half μ μ
        _ = (half + half) • μ := (add_smul half half μ).symm
        _ = μ := by rw [hhalf_add, one_smul]
    conv_lhs => rw [← hsum]
    rw [add_comm μ_mid, Measure.add_sub_cancel]
  have hsk_mid0 : sharedKernelPair π μ μ_mid 0 =
      half • sharedKernelPair π μ μ₁ 0 + half • sharedKernelPair π μ μ₁' 0 := by
    rw [sharedKernelPair_zero, sharedKernelPair_zero, sharedKernelPair_zero]
    dsimp only [μ_mid]
    rw [smul_add, Measure.compProd_add_left, smul_compProd_left hhalf_top,
      smul_compProd_left hhalf_top]
  have hsk_mid1 : sharedKernelPair π μ μ_mid 1 =
      half • sharedKernelPair π μ μ₁ 1 + half • sharedKernelPair π μ μ₁' 1 := by
    rw [sharedKernelPair_one, sharedKernelPair_one, sharedKernelPair_one, hμ_sub_mid, smul_add,
      Measure.compProd_add_left, smul_compProd_left hhalf_top, smul_compProd_left hhalf_top]
  obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ := hdom
  have hc_vec_cont : ∀ l : Fin 2, Continuous (americanCostVec c₁ c₂ l) :=
    forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩
  have hdom_vec : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ ∧
      Integrable w' ν ∧ ∀ x y : ℝ, ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| ≤ v' x + w' y :=
    ⟨v, w, hv_c, hw_c, hv_i, hw_i, fun x y ↦
      (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)⟩
  have hint_sk : ∀ α : Measure ℝ, α ≤ μ →
      Integrable (fun p : ℝ × ℝ ↦ c₁ p.1) (sharedKernelPair π μ α 0) ∧
      Integrable c₂ (sharedKernelPair π μ α 1) := by
    intro α hα
    have h0 := (isRelaxedMartingalePlan_sharedKernelPair hπ_mart hα).integrable_of_exists_dom
      hc_vec_cont hdom_vec 0
    have h1 := (isRelaxedMartingalePlan_sharedKernelPair hπ_mart hα).integrable_of_exists_dom
      hc_vec_cont hdom_vec 1
    rw [americanCostVec_zero] at h0
    rw [americanCostVec_one] at h1
    exact ⟨h0, h1⟩
  have hpay_mid : americanPrimalPayoff c₁ c₂ π μ μ_mid = americanPrimalValue c₁ c₂ μ ν := by
    rw [americanPrimalPayoff_apply] at hopt_val hopt'_val
    rw [americanPrimalPayoff_apply, hsk_mid0, hsk_mid1,
      integral_add_measure ((hint_sk μ₁ hμ₁).1.smul_measure hhalf_top)
        ((hint_sk μ₁' hμ₁').1.smul_measure hhalf_top),
      integral_add_measure ((hint_sk μ₁ hμ₁).2.smul_measure hhalf_top)
        ((hint_sk μ₁' hμ₁').2.smul_measure hhalf_top),
      integral_smul_real, integral_smul_real,
      integral_smul_real, integral_smul_real, hhalf_real]
    linarith
  have hopt_mid : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ_mid :=
    isAmericanPrimalOptimizer_iff.mpr ⟨hπ_mart, hμ_mid_le, hpay_mid⟩
  have hsing_mid := americanOptimizer_mutuallySingular hc₁ hc₂ hμν
    ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ hν_ac hc₂_strict hc_ne heq_val hopt_mid
  rw [mutuallySingular_sub_iff_inf_eq_zero, hμ_sub_mid] at hsing_mid
  have hle_12 : half • (μ₁ ⊓ (μ - μ₁')) ≤ μ_mid ⊓ half • ((μ - μ₁) + (μ - μ₁')) := by
    refine le_inf ?_ ?_
    · dsimp only [μ_mid]
      exact smul_mono_right half (inf_le_left.trans (Measure.le_iff.mpr fun s _ ↦ le_self_add))
    · exact smul_mono_right half (inf_le_right.trans (Measure.le_iff.mpr fun s _ ↦ le_add_self))
  have hle_21 : half • (μ₁' ⊓ (μ - μ₁)) ≤ μ_mid ⊓ half • ((μ - μ₁) + (μ - μ₁')) := by
    refine le_inf ?_ ?_
    · dsimp only [μ_mid]
      exact smul_mono_right half (inf_le_left.trans (Measure.le_iff.mpr fun s _ ↦ le_add_self))
    · exact smul_mono_right half (inf_le_right.trans (Measure.le_iff.mpr fun s _ ↦ le_self_add))
  have hinf_12 : μ₁ ⊓ (μ - μ₁') = 0 := by
    have h0 : half • (μ₁ ⊓ (μ - μ₁')) = 0 := le_bot_iff.mp (hle_12.trans_eq hsing_mid)
    ext s hs
    have hv := congrArg (fun m : Measure ℝ ↦ m s) h0
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero,
      hhalf_ne0, false_or] at hv
    exact hv
  have hinf_21 : μ₁' ⊓ (μ - μ₁) = 0 := by
    have h0 : half • (μ₁' ⊓ (μ - μ₁)) = 0 := le_bot_iff.mp (hle_21.trans_eq hsing_mid)
    ext s hs
    have hv := congrArg (fun m : Measure ℝ ↦ m s) h0
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero,
      hhalf_ne0, false_or] at hv
    exact hv
  have hle_impl : ∀ {α β : Measure ℝ}, [IsFiniteMeasure α] → [IsFiniteMeasure β] →
      α ≤ μ → β ≤ μ → α ⊓ (μ - β) = 0 → α ≤ β := by
    intro α β _ _ hα hβ hinf
    obtain ⟨E, hE, hEα, hEβ⟩ := Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr hinf)
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    have hA_split : α A = α (A ∩ Eᶜ) := by
      have hu := measure_inter_add_sdiff (μ := α) A hE
      rw [show A \ E = A ∩ Eᶜ from rfl] at hu
      have h0 : α (A ∩ E) = 0 := measure_mono_null Set.inter_subset_right hEα
      rw [h0, zero_add] at hu
      exact hu.symm
    have hβ_split : (μ - β) (A ∩ Eᶜ) = 0 := measure_mono_null Set.inter_subset_right hEβ
    have hμ_eq := congrArg (fun m : Measure ℝ ↦ m (A ∩ Eᶜ))
      (add_comm β (μ - β) ▸ Measure.sub_add_cancel_of_le hβ)
    simp only [add_apply, hβ_split, add_zero] at hμ_eq
    calc α A = α (A ∩ Eᶜ) := hA_split
      _ ≤ μ (A ∩ Eᶜ) := hα _
      _ = β (A ∩ Eᶜ) := hμ_eq.symm
      _ ≤ β A := measure_mono Set.inter_subset_left
  exact le_antisymm (hle_impl hμ₁ hμ₁' hinf_12) (hle_impl hμ₁' hμ₁ hinf_21)

/-! ### Section 1 Jensen remark: continuation dominates early exercise when `c_1(x) ≤ c_2(x, x)` -/

/-- **Section 1 Jensen remark (`arXiv:2310.14473v2`, line 541)**: if `y \mapsto c_2(x, y)` is convex
and `c_1(x) \le c_2(x, x)` for `\mu`-a.e. `x`, then for any `\pi \in \mathcal{M}(\mu, \nu)` and
`\mu_1 \le \mu`, pure continuation (`\mu_1 = 0`) achieves at least the payoff of `(\pi, \mu_1)`. -/
theorem americanPrimalPayoff_le_zero_of_le_convex
    {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    {π : Measure (ℝ × ℝ)} {μ₁ : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ)
    (hc₂_conv : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    (hc_le : ∀ᵐ x ∂μ, c₁ x ≤ c₂ (x, x)) :
    americanPrimalPayoff c₁ c₂ π μ μ₁ ≤ americanPrimalPayoff c₁ c₂ π μ 0 := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have : IsFiniteMeasure (μ - μ₁) := isFiniteMeasure_of_le μ Measure.sub_le
  obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hdom_le⟩ := hdom
  have hc_vec_cont : ∀ l : Fin 2, Continuous (americanCostVec c₁ c₂ l) :=
    forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩
  have hc₁_int_μ : Integrable c₁ μ := by
    refine (hv_i.add (integrable_const (w 0))).mono' hc₁.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have h := hdom_le x 0
    linarith [abs_nonneg (c₂ (x, 0))]
  have hc₂_int_π : Integrable c₂ π := by
    have h := ((isRelaxedMartingalePlan_sharedKernelPair hπ hμ₁).integrable_of_dom hc_vec_cont
      hv_i hw_i (fun x y ↦ (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hdom_le x y)) 1).2
    rw [americanCostVec_one, Fin.sum_univ_two, sharedKernelPair_zero_add_one_eq hπ hμ₁] at h
    exact h
  let κ : Kernel ℝ ℝ := π.condKernel
  have hcomp_π : μ ⊗ₘ κ = π := hπ.isCoupling.compProd_condKernel
  have hc₂_int_comp : Integrable c₂ (μ ⊗ₘ κ) := hcomp_π ▸ hc₂_int_π
  have hc₂_int_x : ∀ᵐ x ∂μ, Integrable (fun y : ℝ ↦ c₂ (x, y)) (κ x) :=
    (integrable_compProd_iff hc₂.aestronglyMeasurable).mp hc₂_int_comp |>.1
  have hid_int_comp : Integrable (Prod.snd : ℝ × ℝ → ℝ) (μ ⊗ₘ κ) :=
    hcomp_π ▸ hπ.integrable_snd
  have hid_int_x : ∀ᵐ x ∂μ, Integrable (id : ℝ → ℝ) (κ x) :=
    (integrable_compProd_iff measurable_snd.aestronglyMeasurable).mp hid_int_comp |>.1
  have hint_g : Integrable (fun x : ℝ ↦ ∫ y, c₂ (x, y) ∂(κ x)) μ :=
    hc₂_int_comp.integral_compProd
  rw [americanPrimalPayoff_apply, integral_fst_sharedKernelPair_zero hπ hμ₁ c₁,
    sharedKernelPair_one, Measure.integral_compProd (hc₂_int_comp.mono_measure
      (compProd_mono_left Measure.sub_le κ)),
    americanPrimalPayoff_apply, integral_fst_sharedKernelPair_zero hπ (fun _ ↦ zero_le) c₁,
    integral_zero_measure, zero_add, sharedKernelPair_one, Measure.sub_zero,
    Measure.integral_compProd hc₂_int_comp]
  have hμ_split : ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂μ =
      (∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂μ₁) +
        ∫ x, (∫ y, c₂ (x, y) ∂(κ x)) ∂(μ - μ₁) := by
    rw [← integral_add_measure (hint_g.mono_measure hμ₁) (hint_g.mono_measure Measure.sub_le),
      add_comm, Measure.sub_add_cancel_of_le hμ₁]
  rw [hμ_split]
  have hjensen_ae : ∀ᵐ x ∂μ₁, c₁ x ≤ ∫ y, c₂ (x, y) ∂(κ x) := by
    refine ae_mono hμ₁ ?_
    filter_upwards [hc₂_conv, hc_le, hπ.ae_integral_condKernel_eq, hc₂_int_x, hid_int_x] with
      x hconv hle hbary hc2i hidi
    have hc2_cont : Continuous (fun y : ℝ ↦ c₂ (x, y)) :=
      hc₂.comp (continuous_const.prodMk continuous_id)
    have hj := hconv.map_integral_le hc2_cont.continuousOn isClosed_univ
      (ae_of_all (κ x) fun _ ↦ mem_univ _) hidi hc2i
    dsimp only [id_eq] at hj
    rw [hbary] at hj
    exact hle.trans hj
  linarith [integral_mono_ae (hc₁_int_μ.mono_measure hμ₁) (hint_g.mono_measure hμ₁) hjensen_ae]

/-- **Section 1 Jensen remark (optimality of continuation)**: if `y \mapsto c_2(x, y)` is convex
and `c_1(x) \le c_2(x, x)` for `\mu`-a.e. `x`, and `\pi \in \mathcal{M}(\mu, \nu)` maximizes
`americanSubproblemValue c₁ c₂ μ ν 0`, then `(\pi, 0)` is an American primal optimizer. -/
theorem isAmericanPrimalOptimizer_zero_of_le_convex
    {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    (hc₂_conv : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)))
    (hc_le : ∀ᵐ x ∂μ, c₁ x ≤ c₂ (x, x))
    {π : Measure (ℝ × ℝ)} (hπ : IsMartingaleCouplingMeasure π μ ν)
    (hπ_max : americanSubproblemValue c₁ c₂ μ ν 0 ≤ americanPrimalPayoff c₁ c₂ π μ 0) :
    IsAmericanPrimalOptimizer c₁ c₂ μ ν π 0 := by
  refine (isAmericanPrimalOptimizer_iff_forall_le hc₁ hc₂ hdom).mpr ⟨hπ, fun _ ↦ zero_le, ?_⟩
  intro π' μ₁' hπ' hμ₁'
  have h1 := americanPrimalPayoff_le_zero_of_le_convex hc₁ hc₂ hdom hπ' hμ₁' hc₂_conv hc_le
  have h2 : americanPrimalPayoff c₁ c₂ π' μ 0 ≤ americanSubproblemValue c₁ c₂ μ ν 0 := by
    rw [americanSubproblemValue_def]
    exact le_csSup (bddAbove_americanSubproblemValue_set (μ₁ := 0) hc₁ hc₂ hdom (fun _ ↦ zero_le))
      ⟨π', hπ', rfl⟩
  exact h1.trans (h2.trans hπ_max)

end Papers.arxiv_2310_14473
