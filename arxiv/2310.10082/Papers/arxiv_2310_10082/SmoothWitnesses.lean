module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_10082.SmoothCorollaries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smooth AC-FGM Trajectory Existence, Composite Witness, and Errata Counterexamples

Causal trajectory existence for both fixed-`τ` and adaptive-`τ` smooth AC-FGM schedules on a
Hilbert space, a non-degenerate composite smooth intended-domain non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`, and compiled counterexamples for two statement discrepancies
in Section 2 of `arXiv:2310.10082` (source `arxiv_20240816.tex`).

## Main declarations

- **Causal trajectory existence**: `exists_isACFGMSeq_fixed_smooth`,
  `exists_isACFGMSeq_adaptive_smooth`.
- **Non-vacuity composite witness**: `smooth_composite_acfgm_witness`.
- **Compiled source-errata counterexamples**: `cor2_last_iterate_counterexample_at_one`,
  `cor1_linesearch_hatL_counterexample_small_gamma`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- Algorithm 1 + Corollary 1/2 well-posedness: `exists_isACFGMSeq_fixed_smooth`,
  `exists_isACFGMSeq_adaptive_smooth`, `smooth_composite_acfgm_witness`.
- Corollary 2 (`\label{main_corollary_2}`, `\eqref{coro_2_eq0}` at `k = 1`, `α ∈ [0, 1)`):
  `cor2_last_iterate_counterexample_at_one`.
- First-step line-search remark (`lines 821-828`, `1 < γ < 8 (1 - β) / 5`):
  `cor1_linesearch_hatL_counterexample_small_gamma`.

## Formalization Notes

See `README.md#formalization-notes` for full details on both compiled counterexamples.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Causal trajectory existence and concrete composite intended-domain witness -/

section SmoothExistenceAndWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def smoothFixedRec (X : Set H) (f h : H → ℝ) (g : H → H) (βStar η₁ : ℝ) (z₀ : H) :
    ℕ → H × H × H × ℝ × ℝ
  | 0 => (z₀, z₀, z₀, 0, 0)
  | 1 =>
    let z₁ := acfgmProxStep X h (g z₀) η₁ z₀
    (z₁, z₀, z₁, η₁, 0)
  | 2 =>
    let p := smoothFixedRec X f h g βStar η₁ z₀ 1
    let L₁ := ‖g p.1 - g z₀‖ / ‖p.1 - z₀‖
    let η₂ := minDiv ((1 - βStar) * η₁) 1 (4 * L₁)
    let z₂ := acfgmProxStep X h (g p.1) η₂ p.2.1
    ((1 + (1 : ℝ))⁻¹ • (z₂ + (1 : ℝ) • p.1), (1 - βStar) • p.2.1 + βStar • z₂, z₂, η₂, 1)
  | 3 =>
    let p := smoothFixedRec X f h g βStar η₁ z₀ 2
    let q := smoothFixedRec X f h g βStar η₁ z₀ 1
    let r := f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ
    let L₂ := if r = 0 then 0 else ‖g p.1 - g q.1‖ ^ 2 / (2 * r)
    let η₃ := minDiv p.2.2.2.1 1 (4 * L₂)
    let z₃ := acfgmProxStep X h (g p.1) η₃ p.2.1
    ((1 + ((3 : ℝ) / 2))⁻¹ • (z₃ + ((3 : ℝ) / 2) • p.1),
      (1 - βStar) • p.2.1 + βStar • z₃, z₃, η₃, (3 : ℝ) / 2)
  | n + 4 =>
    let p := smoothFixedRec X f h g βStar η₁ z₀ (n + 3)
    let q := smoothFixedRec X f h g βStar η₁ z₀ (n + 2)
    let r := f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ
    let Lp := if r = 0 then 0 else ‖g p.1 - g q.1‖ ^ 2 / (2 * r)
    let ηNew := minDiv ((((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) * p.2.2.2.1)
      ((n + 3 : ℕ) : ℝ) (8 * Lp)
    let τNew := ((n + 4 : ℕ) : ℝ) / 2
    let zNew := acfgmProxStep X h (g p.1) ηNew p.2.1
    ((1 + τNew)⁻¹ • (zNew + τNew • p.1), (1 - βStar) • p.2.1 + βStar • zNew, zNew, ηNew, τNew)

/-- Causal trajectory existence for smooth AC-FGM under the fixed-`τ` stepsize schedule on a
Hilbert space: for any closed convex `X`, convex `h` lower semicontinuous on `X`, convex
`L`-smooth `f`, `z₀ ∈ X`, `βStar < 1`, and `0 < η₁`, there exists a coupled trajectory
`(β, η, τ, x, y, z)` satisfying `IsACFGMSeq` together with the exact fixed-`τ` stepsize recurrences
driven by `smoothLocalLip f g x`. -/
theorem exists_isACFGMSeq_fixed_smooth [CompleteSpace H] {X : Set H} {f h : H → ℝ} {g : H → H}
    {L βStar η₁ : ℝ} {z₀ : H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hz₀ : z₀ ∈ X) (hβ_lt : βStar < 1) (hη₁ : 0 < η₁) :
    ∃ (β η τ : ℕ → ℝ) (x y z : ℕ → H),
      z 0 = z₀ ∧ β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = βStar) ∧
      η 1 = η₁ ∧ τ 1 = 0 ∧ (∀ t, 2 ≤ t → τ t = (t : ℝ) / 2) ∧
      η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1) ∧
      η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2) ∧
      (∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
        ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) ∧
      IsACFGMSeq X h g β η τ x y z := by
  let β : ℕ → ℝ := fun t ↦ if t ≤ 1 then 0 else βStar
  let S := smoothFixedRec X f h g βStar η₁ z₀
  let x : ℕ → H := fun t ↦ (S t).1
  let y : ℕ → H := fun t ↦ (S t).2.1
  let z : ℕ → H := fun t ↦ (S t).2.2.1
  let η : ℕ → ℝ := fun t ↦ (S t).2.2.2.1
  let τ : ℕ → ℝ := fun t ↦ (S t).2.2.2.2
  have hg : IsSubgradOn f g Set.univ := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ smoothLocalLip f g x t := fun t _ ↦
    smoothLocalLip_nonneg hg (Set.mem_univ _) (Set.mem_univ _)
  have hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1) := by
    rw [smoothLocalLip_one]; rfl
  have hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2) := by
    rw [smoothLocalLip_of_two_le f g x le_rfl]; rfl
  have hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1)) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 4 - 1 = n + 3 by omega, smoothLocalLip_of_two_le f g x (by omega),
      show n + 3 - 1 = n + 2 by omega]; rfl
  have hη_eq : ∀ t, 1 ≤ t → η t = acfgmFixedEta βStar η₁ (smoothLocalLip f g x) t :=
    eq_acfgmFixedEta_of_rec rfl hη2 hη3 hη4
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦ by
    rw [hη_eq t ht]; exact acfgmFixedEta_pos hη₁ hβ_lt hL_nn t ht
  refine ⟨β, η, τ, x, y, z, rfl, by simp [β], fun t ht ↦ by simp [β, show ¬ t ≤ 1 by omega],
    rfl, rfl, fun t ht ↦ by
      match t with
      | 0 | 1 => omega
      | 2 => change (1 : ℝ) = (2 : ℝ) / 2; norm_num
      | 3 => change (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) / 2; norm_num
      | _ + 4 => rfl,
    hη2, hη3, hη4, ?_⟩
  refine ⟨hz₀, rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hz_eq : z t = acfgmProxStep X h (g (x (t - 1))) (η t) (y (t - 1)) := by
      match t with | 0 => omega | 1 | 2 | 3 | _ + 4 => rfl
    rw [hz_eq]
    exact ⟨acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη_pos t ht).le,
      isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη_pos t ht).le⟩
  · match t with
    | 0 => omega
    | 1 => simp [y, S, smoothFixedRec, β]
    | 2 => simp [y, z, S, smoothFixedRec, β]
    | 3 => simp [y, z, S, smoothFixedRec, β]
    | n + 4 =>
      have hne : ¬ n + 4 ≤ 1 := by omega
      simp [y, z, S, smoothFixedRec, β, hne]
  · match t with
    | 0 => omega
    | 1 => simp [x, z, τ, S, smoothFixedRec]
    | 2 | 3 | _ + 4 => rfl

private def smoothAdaptiveRec (X : Set H) (f h : H → ℝ) (g : H → H) (α βStar η₁ : ℝ) (z₀ : H) :
    ℕ → H × H × H × ℝ × ℝ
  | 0 => (z₀, z₀, z₀, 0, 0)
  | 1 =>
    let z₁ := acfgmProxStep X h (g z₀) η₁ z₀
    (z₁, z₀, z₁, η₁, 0)
  | 2 =>
    let p := smoothAdaptiveRec X f h g α βStar η₁ z₀ 1
    let L₁ := ‖g p.1 - g z₀‖ / ‖p.1 - z₀‖
    let η₂ := minDiv ((1 - βStar) * η₁) 1 (4 * L₁)
    let z₂ := acfgmProxStep X h (g p.1) η₂ p.2.1
    ((1 + (1 : ℝ))⁻¹ • (z₂ + (1 : ℝ) • p.1), (1 - βStar) • p.2.1 + βStar • z₂, z₂, η₂, 1)
  | n + 3 =>
    let p := smoothAdaptiveRec X f h g α βStar η₁ z₀ (n + 2)
    let q := smoothAdaptiveRec X f h g α βStar η₁ z₀ (n + 1)
    let r := f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ
    let Lp := if r = 0 then 0 else ‖g p.1 - g q.1‖ ^ 2 / (2 * r)
    let ηNew := minDiv (min ((4 / 3 : ℝ) * p.2.2.2.1)
      (((q.2.2.2.2 + 1) / p.2.2.2.2) * p.2.2.2.1)) p.2.2.2.2 (4 * Lp)
    let τNew := p.2.2.2.2 + α / 2 + 2 * (1 - α) * ηNew * Lp / p.2.2.2.2
    let zNew := acfgmProxStep X h (g p.1) ηNew p.2.1
    ((1 + τNew)⁻¹ • (zNew + τNew • p.1), (1 - βStar) • p.2.1 + βStar • zNew, zNew, ηNew, τNew)

/-- Causal trajectory existence for smooth AC-FGM under the adaptive-`τ` stepsize schedule on a
Hilbert space: for any closed convex `X`, convex `h` lower semicontinuous on `X`, convex
`L`-smooth `f`, `z₀ ∈ X`, `α ∈ [0, 1]`, `βStar < 1`, and `0 < η₁`, there exists a coupled
trajectory `(β, η, τ, x, y, z)` satisfying `IsACFGMSeq` together with the exact adaptive-`τ`
stepsize recurrences driven by `smoothLocalLip f g x`. -/
theorem exists_isACFGMSeq_adaptive_smooth [CompleteSpace H] {X : Set H} {f h : H → ℝ} {g : H → H}
    {L α βStar η₁ : ℝ} {z₀ : H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hz₀ : z₀ ∈ X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_lt : βStar < 1) (hη₁ : 0 < η₁) :
    ∃ (β η τ : ℕ → ℝ) (x y z : ℕ → H),
      z 0 = z₀ ∧ β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = βStar) ∧
      η 1 = η₁ ∧ τ 1 = 0 ∧ τ 2 = 1 ∧
      η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1) ∧
      (∀ t, 3 ≤ t → η t = minDiv
        (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
        (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1))) ∧
      (∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
        2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) ∧
      IsACFGMSeq X h g β η τ x y z := by
  let β : ℕ → ℝ := fun t ↦ if t ≤ 1 then 0 else βStar
  let S := smoothAdaptiveRec X f h g α βStar η₁ z₀
  let x : ℕ → H := fun t ↦ (S t).1
  let y : ℕ → H := fun t ↦ (S t).2.1
  let z : ℕ → H := fun t ↦ (S t).2.2.1
  let η : ℕ → ℝ := fun t ↦ (S t).2.2.2.1
  let τ : ℕ → ℝ := fun t ↦ (S t).2.2.2.2
  have hg : IsSubgradOn f g Set.univ := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ smoothLocalLip f g x t := fun t _ ↦
    smoothLocalLip_nonneg hg (Set.mem_univ _) (Set.mem_univ _)
  have hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1) := by
    rw [smoothLocalLip_one]; rfl
  have hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      smoothLocalLip_of_two_le f g x (by omega), show n + 2 - 1 = n + 1 by omega]; rfl
  have hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 3 - 1 = n + 2 by omega, smoothLocalLip_of_two_le f g x (by omega),
      show n + 2 - 1 = n + 1 by omega]; rfl
  have hpair := eq_acfgmAdaptive_of_rec (α := α) (β := βStar) (η₁ := η₁)
    (L := smoothLocalLip f g x) rfl rfl hη2 rfl hη3 hτ3
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦ by
    rw [(hpair t ht).1]; exact acfgmAdaptiveEta_pos hα0 hα1 hη₁ hβ_lt hL_nn ht
  refine ⟨β, η, τ, x, y, z, rfl, by simp [β], fun t ht ↦ by simp [β, show ¬ t ≤ 1 by omega],
    rfl, rfl, rfl, hη2, hη3, hτ3, ?_⟩
  refine ⟨hz₀, rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hz_eq : z t = acfgmProxStep X h (g (x (t - 1))) (η t) (y (t - 1)) := by
      match t with | 0 => omega | 1 | 2 | _ + 3 => rfl
    rw [hz_eq]
    exact ⟨acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη_pos t ht).le,
      isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη_pos t ht).le⟩
  · match t with
    | 0 => omega
    | 1 => simp [y, S, smoothAdaptiveRec, β]
    | 2 => simp [y, z, S, smoothAdaptiveRec, β]
    | n + 3 =>
      have hne : ¬ n + 3 ≤ 1 := by omega
      simp [y, z, S, smoothAdaptiveRec, β, hne]
  · match t with
    | 0 => omega
    | 1 => simp [x, z, τ, S, smoothAdaptiveRec]
    | 2 | _ + 3 => rfl

/-- Non-vacuity witness on a genuine non-degenerate composite smooth convex problem in
`EuclideanSpace ℝ (Fin 2)`: closed convex ball `X = Metric.closedBall 0 2`, nonsmooth regularizer
`h(x) = ‖x‖`, smooth convex quadratic `f(x) = ‖x‖^2 / 2`, nontrivial initialization `z₀ ≠ x* = 0`,
and a genuine AC-FGM trajectory jointly satisfying all hypotheses of
`acfgm_smooth_cor1_last_iterate_le`. -/
theorem smooth_composite_acfgm_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let X : Set H := Metric.closedBall 0 2
    let f : H → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
    let g : H → H := id
    let h : H → ℝ := fun u ↦ ‖u‖
    let z₀ : H := EuclideanSpace.single 0 (1 : ℝ)
    ∃ (β η τ : ℕ → ℝ) (x y z : ℕ → H),
      z 0 = z₀ ∧ z₀ ≠ 0 ∧ z₀ ∈ X ∧ (0 : H) ∈ X ∧
      Convex ℝ X ∧ ConvexOn ℝ X h ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn (acfgmCompositeObj f h) X 0 ∧
      IsACFGMSeq X h g β η τ x y z ∧
      ∀ k, 1 ≤ k →
        acfgmCompositeObj f h (x k) - acfgmCompositeObj f h 0 ≤
          (12 * runningMaxLip (1 / 6) (1 / 4) (smoothLocalLip f g x) k /
            ((k : ℝ) * ((k : ℝ) + 1))) *
          ((1 / (1 / 6 : ℝ)) * ‖z 0 - 0‖ ^ 2 +
            η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  intro H X f g h z₀
  have hX_closed : IsClosed X := Metric.isClosed_closedBall
  have hX_conv : Convex ℝ X := convex_closedBall 0 2
  have hh_conv : ConvexOn ℝ X h := convexOn_norm hX_conv
  have hh_lsc : LowerSemicontinuousOn h X := continuous_norm.continuousOn.lowerSemicontinuousOn
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul]
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
        calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hquad : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
        nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
      linarith⟩
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    simpa [f, g, div_eq_mul_inv, mul_comm] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := H))
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [z₀]
  have hz₀_mem : z₀ ∈ X := by
    simp only [X, Metric.mem_closedBall, dist_zero_right, hz₀_norm]; norm_num
  have h0_mem : (0 : H) ∈ X := Metric.mem_closedBall_self (by norm_num)
  have hmin : IsMinOn (acfgmCompositeObj f h) X 0 := fun u _ ↦ by
    simp only [Set.mem_ofPred_eq, acfgmCompositeObj_apply, f, h, norm_zero, zero_pow two_ne_zero,
      zero_div, add_zero]
    positivity
  have hβ_le : (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
    have : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
    linarith
  obtain ⟨β, η, τ, x, y, z, hz0, hβ1, hβ_eq, hη1, hτ1, hτ_ge, hη2, hη3, hη4, hseq⟩ :=
    exists_isACFGMSeq_fixed_smooth hX_closed hX_conv hh_conv hh_lsc hf_conv hsmooth hz₀_mem
      (by norm_num : (1 / 6 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨β, η, τ, x, y, z, hz0, fun h0 ↦ by simp [h0] at hz₀_norm, hz₀_mem, h0_mem,
    hX_conv, hh_conv, hf_conv, hsmooth, hmin, hseq, fun k hk ↦ ?_⟩
  have hrate := acfgm_smooth_cor1_last_iterate_le h0_mem hmin hk hseq hX_conv hh_conv hf_conv
    hsmooth (by norm_num) hβ_le hβ1 (fun t ht _ ↦ hβ_eq t ht) (by rw [hη1]; norm_num)
    hτ1 hτ_ge hη2 hη3 hη4
  simpa only [hη1] using hrate

end SmoothExistenceAndWitness

/-! ### Compiled source-errata counterexamples -/

section Counterexamples

private def cor2CexF (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ 2 / 2 else if -1 ≤ x then 9 * x ^ 2 / 2 else -9 * x - 9 / 2

private def cor2CexG (x : ℝ) : ℝ :=
  if 0 ≤ x then x else if -1 ≤ x then 9 * x else -9

private lemma cor2CexF_hasDerivAt (x : ℝ) : HasDerivAt cor2CexF (cor2CexG x) x := by
  have hlim9 : Filter.Tendsto (fun t : ℝ ↦ 9 * ‖t‖) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 9 * ‖t‖) := continuous_const.mul continuous_norm
    simpa using (hcont.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  by_cases hx0 : 0 < x
  · have hev : cor2CexF =ᶠ[nhds x] fun t ↦ t ^ 2 / 2 := by
      filter_upwards [lt_mem_nhds hx0] with t ht; simp [cor2CexF, ht.le]
    simpa [cor2CexG, hx0.le] using ((hasDerivAt_pow 2 x).div_const 2).congr_of_eventuallyEq hev
  · by_cases hxeq0 : x = 0
    · subst hxeq0; simp only [cor2CexG, le_refl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))) fun t ⟨ht0, htb⟩ ↦ ?_)
        hlim9
      have ht : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      have htm1 : -1 ≤ t := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using htb)).1]
      simp only [zero_add, cor2CexF, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs, htm1]
      split_ifs
      · rw [show t⁻¹ * (t ^ 2 / 2) = t / 2 by field_simp [ht], abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg t]
      · rw [show t⁻¹ * (9 * t ^ 2 / 2) = 9 * t / 2 by field_simp [ht], abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        linarith [abs_nonneg t]
    · by_cases hxm1 : -1 < x
      · have hxlt0 : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hxeq0
        have hev : cor2CexF =ᶠ[nhds x] fun t ↦ 9 * t ^ 2 / 2 := by
          filter_upwards [Filter.inter_mem (gt_mem_nhds hxlt0) (lt_mem_nhds hxm1)] with t ⟨ht0, ht1⟩
          simp [cor2CexF, not_le.mpr ht0, ht1.le]
        have hd : HasDerivAt (fun t : ℝ ↦ 9 * t ^ 2 / 2) (9 * x) x := by
          convert ((hasDerivAt_pow 2 x).const_mul 9).div_const 2 using 1; ring
        simpa [cor2CexG, not_le.mpr hxlt0, hxm1.le] using hd.congr_of_eventuallyEq hev
      · by_cases hxeqm1 : x = -1
        · subst hxeqm1
          simp only [cor2CexG, show ¬ (0 : ℝ) ≤ -1 by norm_num, le_refl, ↓reduceIte]
          rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
          refine squeeze_zero_norm' (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)))
            fun t ⟨ht0, htb⟩ ↦ ?_) hlim9
          have ht : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
          have hlt0 : ¬ 0 ≤ -1 + t := by
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using htb)).2]
          simp only [cor2CexF, hlt0, show ¬ (0 : ℝ) ≤ -1 by norm_num, le_refl, ↓reduceIte,
            smul_eq_mul, Real.norm_eq_abs]
          split_ifs
          · rw [show t⁻¹ * (9 * (-1 + t) ^ 2 / 2 - 9 * (-1) ^ 2 / 2) - 9 * -1 = 9 * t / 2 by
              field_simp [ht]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith [abs_nonneg t]
          · rw [show t⁻¹ * (-9 * (-1 + t) - 9 / 2 - 9 * (-1) ^ 2 / 2) - 9 * -1 = 0 by
              field_simp [ht]; ring, abs_zero]; positivity
        · have hxltm1 : x < -1 := lt_of_le_of_ne (not_lt.mp hxm1) hxeqm1
          have hev : cor2CexF =ᶠ[nhds x] fun t ↦ -9 * t - 9 / 2 := by
            filter_upwards [gt_mem_nhds hxltm1] with t ht
            simp [cor2CexF, show ¬ 0 ≤ t by linarith, not_le.mpr ht]
          simpa [cor2CexG, show ¬ 0 ≤ x by linarith, not_le.mpr hxltm1] using
            (((hasDerivAt_id x).const_mul (-9)).sub_const (9 / 2)).congr_of_eventuallyEq hev

private lemma cor2Cex_hasLipschitzGrad : TauCeti.HasLipschitzGrad 9 cor2CexF cor2CexG := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · convert (cor2CexF_hasDerivAt x).hasFDerivAt using 1; ext; simp [innerSL_apply_apply]
  · simp only [Real.norm_eq_abs, cor2CexG]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma cor2Cex_isSubgradOn : IsSubgradOn cor2CexF cor2CexG Set.univ := by
  rw [isSubgradOn_iff]; intro x _ y _
  simp only [cor2CexF, cor2CexG, RCLike.inner_apply, conj_trivial]
  split_ifs <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + 1), sq_nonneg (y + 1),
    sq_nonneg x, sq_nonneg y]

private def cor2CexBeta (t : ℕ) : ℝ := if t ≤ 1 then 0 else 1 / 6

private def cor2CexRec : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 1, 1, 0, 0)
  | 1 =>
    let z1 : ℝ := 1 - 10 * cor2CexG 1
    (z1, (1 - cor2CexBeta 1) * 1 + cor2CexBeta 1 * z1, z1, 10, 0)
  | 2 =>
    let p := cor2CexRec 1
    let L1 : ℝ := ‖cor2CexG p.1 - cor2CexG 1‖ / ‖p.1 - 1‖
    let η2 : ℝ := minDiv ((1 - 1 / 6 : ℝ) * 10) 1 (4 * L1)
    let z2 : ℝ := p.2.1 - η2 * cor2CexG p.1
    ((1 + 1)⁻¹ * (z2 + 1 * p.1), (1 - cor2CexBeta 2) * p.2.1 + cor2CexBeta 2 * z2, z2, η2, 1)
  | n + 3 =>
    let p := cor2CexRec (n + 2)
    let q := cor2CexRec (n + 1)
    let r : ℝ := cor2CexF q.1 - cor2CexF p.1 - ⟪cor2CexG p.1, q.1 - p.1⟫_ℝ
    let Lp : ℝ := if r = 0 then 0 else ‖cor2CexG p.1 - cor2CexG q.1‖ ^ 2 / (2 * r)
    let ηNew : ℝ := minDiv (min ((4 / 3 : ℝ) * p.2.2.2.1)
      (((q.2.2.2.2 + 1) / p.2.2.2.2) * p.2.2.2.1)) p.2.2.2.2 (4 * Lp)
    let τNew : ℝ := p.2.2.2.2 + 0 / 2 + 2 * (1 - 0) * ηNew * Lp / p.2.2.2.2
    let zNew : ℝ := p.2.1 - ηNew * cor2CexG p.1
    ((1 + τNew)⁻¹ * (zNew + τNew * p.1),
      (1 - cor2CexBeta (n + 3)) * p.2.1 + cor2CexBeta (n + 3) * zNew, zNew, ηNew, τNew)

/-- Concrete `C^{1,1}_9` convex counterexample on `ℝ` showing that the adaptive-`τ` last-iterate
bound with denominator `(α k + 4 - 2 α)(α k + 3 - 2 α)` fails at `k = 1` for `α = 0`
(`66 < 153 / 2`): every standing and local hypothesis holds (`βStar = 1 / 6 ≤ 1 - √6 / 3`,
`x 1 ≠ x 0`, exact adaptive stepsize trajectory), yet the `k = 1` formula strictly underestimates
`f(x₁) - f(x*)`. -/
theorem cor2_last_iterate_counterexample_at_one :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ) (β η τ : ℕ → ℝ) (x y z : ℕ → ℝ),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 9 f g ∧ IsSubgradOn f g Set.univ ∧
        IsMinOn (acfgmCompositeObj f (fun _ ↦ 0)) Set.univ 0 ∧
        (0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3) ∧
        β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = 1 / 6) ∧
        η 1 = 10 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧
        (∀ t, 1 ≤ t → η t = acfgmAdaptiveEta 0 (1 / 6) 10 (smoothLocalLip f g x) t ∧
          τ t = acfgmAdaptiveTau 0 (1 / 6) 10 (smoothLocalLip f g x) t) ∧
        IsACFGMSeq Set.univ (fun _ ↦ 0) g β η τ x y z ∧ x 1 ≠ x 0 ∧
        (12 * runningMaxLip (1 / 6) 10 (smoothLocalLip f g x) 1 /
            ((0 * (1 : ℝ) + 4 - 2 * 0) * (0 * (1 : ℝ) + 3 - 2 * 0))) *
          ((1 / (1 / 6 : ℝ)) * ‖z 0 - 0‖ ^ 2 +
            η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) <
          acfgmCompositeObj f (fun _ ↦ 0) (x 1) - acfgmCompositeObj f (fun _ ↦ 0) 0 := by
  let β : ℕ → ℝ := cor2CexBeta
  let x : ℕ → ℝ := fun t ↦ (cor2CexRec t).1
  let y : ℕ → ℝ := fun t ↦ (cor2CexRec t).2.1
  let z : ℕ → ℝ := fun t ↦ (cor2CexRec t).2.2.1
  let η : ℕ → ℝ := fun t ↦ (cor2CexRec t).2.2.2.1
  let τ : ℕ → ℝ := fun t ↦ (cor2CexRec t).2.2.2.2
  have hβ_le : (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
    have : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
    linarith
  have hmin : IsMinOn (acfgmCompositeObj cor2CexF (fun _ ↦ 0)) Set.univ 0 := fun u _ ↦ by
    simp only [Set.mem_ofPred_eq, acfgmCompositeObj_apply, add_zero, cor2CexF, le_refl, ↓reduceIte,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    split_ifs <;> nlinarith
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -9 := by
    change 1 - 10 * cor2CexG 1 = -9
    simp only [cor2CexG, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]; norm_num
  have hL1 : smoothLocalLip cor2CexF cor2CexG x 1 = 1 := by
    rw [smoothLocalLip_one, hx1, hx0]
    simp only [cor2CexG, show (0 : ℝ) ≤ 1 by norm_num, show ¬ (0 : ℝ) ≤ -9 by norm_num,
      show ¬ (-1 : ℝ) ≤ -9 by norm_num, ↓reduceIte, Real.norm_eq_abs]; norm_num
  have hη2_rec :
      η 2 = minDiv ((1 - 1 / 6 : ℝ) * η 1) 1 (4 * smoothLocalLip cor2CexF cor2CexG x 1) := by
    rw [show η 1 = 10 from rfl, smoothLocalLip_one, hx0]; rfl
  have hadapt := eq_acfgmAdaptive_of_rec (α := 0) (β := 1 / 6) (η₁ := 10)
    (L := smoothLocalLip cor2CexF cor2CexG x) (η := η) (τ := τ) rfl rfl hη2_rec rfl
    (fun t ht ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
        smoothLocalLip_of_two_le cor2CexF cor2CexG x (by omega), show n + 2 - 1 = n + 1 by omega]
      rfl)
    (fun t ht ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [show n + 3 - 1 = n + 2 by omega,
        smoothLocalLip_of_two_le cor2CexF cor2CexG x (by omega), show n + 2 - 1 = n + 1 by omega]
      rfl)
  have hseq : IsACFGMSeq Set.univ (fun _ ↦ 0) cor2CexG β η τ x y z := by
    rw [isACFGMSeq_iff]
    refine ⟨Set.mem_univ _, rfl, rfl, fun t ht ↦ ⟨Set.mem_univ _, ?_⟩,
      fun t ht ↦ by match t with | 0 => omega | 1 | 2 | _ + 3 => rfl,
      fun t ht ↦ by
        match t with
        | 0 => omega
        | 1 => change z 1 = (1 + 0)⁻¹ • (z 1 + 0 • (1 : ℝ)); simp
        | 2 | _ + 3 => rfl⟩
    have hz_eq : z t = y (t - 1) - η t • cor2CexG (x (t - 1)) := by
      match t with | 0 => omega | 1 | 2 | _ + 3 => rfl
    rw [hz_eq, ← acfgmProxStep_univ_zero]
    exact isMinOn_acfgmProxStep_of_exists ⟨y (t - 1) - η t • cor2CexG (x (t - 1)), Set.mem_univ _,
      fun u _ ↦ by
        simp only [Set.mem_ofPred_eq, acfgmProxObj_apply, add_zero, smul_eq_mul,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y (t - 1) - η t * cor2CexG (x (t - 1)) - u)]⟩
  refine ⟨cor2CexF, cor2CexG, β, η, τ, x, y, z, cor2Cex_isSubgradOn.convexOn convex_univ,
    cor2Cex_hasLipschitzGrad, cor2Cex_isSubgradOn, hmin, ⟨by norm_num, hβ_le⟩,
    by simp [β, cor2CexBeta], fun t ht ↦ by simp [β, cor2CexBeta, show ¬ t ≤ 1 by omega],
    rfl, rfl, rfl, hadapt, hseq, by rw [hx1, hx0]; norm_num, ?_⟩
  rw [show runningMaxLip (1 / 6) 10 (smoothLocalLip cor2CexF cor2CexG x) 1 = 1 by
      rw [runningMaxLip_succ, runningMaxLip_zero, hL1]; norm_num,
    show z 0 = 1 from rfl, show z 1 = -9 from hx1,
    show η 2 = 1 / 4 by rw [hη2_rec, show η 1 = 10 from rfl, hL1, minDiv_of_ne_zero (by norm_num)]
                        norm_num,
    hL1, show η 1 = 10 from rfl, hx1]
  simp only [acfgmCompositeObj_apply, add_zero, cor2CexF, le_refl, show ¬ (0 : ℝ) ≤ -9 by norm_num,
    show ¬ (-1 : ℝ) ≤ -9 by norm_num, ↓reduceIte, Real.norm_eq_abs]; norm_num

private def cor1CexF (x : ℝ) : ℝ :=
  if -1 ≤ x then x ^ 2 / 2 else x ^ 2 / 2 + 4 * (x + 1) ^ 2

private def cor1CexG (x : ℝ) : ℝ :=
  if -1 ≤ x then x else 9 * x + 8

private lemma cor1CexF_hasDerivAt (x : ℝ) : HasDerivAt cor1CexF (cor1CexG x) x := by
  have hlim9 : Filter.Tendsto (fun t : ℝ ↦ 9 * ‖t‖) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 9 * ‖t‖) := continuous_const.mul continuous_norm
    simpa using (hcont.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  by_cases hxm1 : -1 < x
  · have hev : cor1CexF =ᶠ[nhds x] fun t ↦ t ^ 2 / 2 := by
      filter_upwards [lt_mem_nhds hxm1] with t ht; simp [cor1CexF, ht.le]
    simpa [cor1CexG, hxm1.le] using ((hasDerivAt_pow 2 x).div_const 2).congr_of_eventuallyEq hev
  · by_cases hxeqm1 : x = -1
    · subst hxeqm1
      simp only [cor1CexG, le_refl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht0 ↦ ?_) hlim9
      have ht : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      simp only [cor1CexF, le_refl, ↓reduceIte, smul_eq_mul, Real.norm_eq_abs]
      split_ifs
      · rw [show t⁻¹ * ((-1 + t) ^ 2 / 2 - (-1) ^ 2 / 2) - -1 = t / 2 by field_simp [ht]; ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg t]
      · rw [show t⁻¹ * ((-1 + t) ^ 2 / 2 + 4 * (-1 + t + 1) ^ 2 - (-1) ^ 2 / 2) - -1 = 9 * t / 2 by
          field_simp [ht]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith [abs_nonneg t]
    · have hxltm1 : x < -1 := lt_of_le_of_ne (not_lt.mp hxm1) hxeqm1
      have hev : cor1CexF =ᶠ[nhds x] fun t ↦ 9 * t ^ 2 / 2 + (8 * t + 4) := by
        filter_upwards [gt_mem_nhds hxltm1] with t ht
        simp only [cor1CexF, not_le.mpr ht, ↓reduceIte]; ring
      have hd1 : HasDerivAt (fun t : ℝ ↦ 9 * t ^ 2 / 2) (9 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 9).div_const 2 using 1; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ 8 * t + 4) 8 x := by
        simpa using ((hasDerivAt_id x).const_mul 8).add_const 4
      simpa [cor1CexG, not_le.mpr hxltm1] using (hd1.add hd2).congr_of_eventuallyEq hev

private lemma cor1Cex_hasLipschitzGrad : TauCeti.HasLipschitzGrad 9 cor1CexF cor1CexG := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · convert (cor1CexF_hasDerivAt x).hasFDerivAt using 1; ext; simp [innerSL_apply_apply]
  · simp only [Real.norm_eq_abs, cor1CexG]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma cor1Cex_isSubgradOn : IsSubgradOn cor1CexF cor1CexG Set.univ := by
  rw [isSubgradOn_iff]; intro x _ y _
  simp only [cor1CexF, cor1CexG, RCLike.inner_apply, conj_trivial]
  split_ifs <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + 1), sq_nonneg (y + 1)]

/-- Concrete `C^{1,1}_9` convex counterexample on `ℝ` (`L = 9`, initial perturbation `z_{-1} = 10`,
`z₀ = -10`, `L₀ = ‖g(10) - g(-10)‖ / ‖10 - (-10)‖ = 23 / 5 ≤ 9`, `βStar = 1 / 10`, `γ = 11 / 10`)
showing that when `1 < γ < 8 (1 - βStar) / 5`, the first-step backtracking line search on
`z₁⁽ʲ⁾ = acfgmProxStep Set.univ (fun _ ↦ 0) (g z₀) η₁⁽ʲ⁾ z₀` and
`L₁⁽ʲ⁾ = ‖g(z₁⁽ʲ⁾) - g(z₀)‖ / ‖z₁⁽ʲ⁾ - z₀‖` terminates at index `i = 4 ≥ 1` with
`5 * η₁⁽⁴⁾ * L₁⁽⁴⁾ ≤ 2`, yet along the fixed-`τ` AC-FGM trajectory starting at `z 0 = -10` with
`η 1 = η₁⁽⁴⁾`,
`5 * γ * 9 / (8 * (1 - βStar)) < runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1`
(`55 / 8 < 9`). -/
theorem cor1_linesearch_hatL_counterexample_small_gamma :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ) (β η τ : ℕ → ℝ) (x y z : ℕ → ℝ),
      let L : ℝ := 9
      let zPrev : ℝ := 10
      let z₀ : ℝ := -10
      let L₀ : ℝ := ‖g zPrev - g z₀‖ / ‖zPrev - z₀‖
      let βStar : ℝ := 1 / 10
      let γ : ℝ := 11 / 10
      let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
      let z1i : ℕ → ℝ := fun j ↦ acfgmProxStep Set.univ (fun _ ↦ 0) (g z₀) (ηi j) z₀
      let L1i : ℕ → ℝ := fun j ↦ ‖g (z1i j) - g z₀‖ / ‖z1i j - z₀‖
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g ∧
        IsMinOn (acfgmCompositeObj f (fun _ ↦ 0)) Set.univ 0 ∧
        L₀ = 23 / 5 ∧ 0 < L₀ ∧ L₀ ≤ L ∧
        1 < γ ∧ γ < 8 * (1 - βStar) / 5 ∧ 0 < βStar ∧ βStar ≤ 1 - Real.sqrt 6 / 3 ∧
        5 * ηi 4 * L1i 4 ≤ 2 ∧ (∀ j < 4, ¬ 5 * ηi j * L1i j ≤ 2) ∧
        z 0 = z₀ ∧ β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = βStar) ∧
        η 1 = ηi 4 ∧ τ 1 = 0 ∧ (∀ t, 2 ≤ t → τ t = (t : ℝ) / 2) ∧
        (∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (ηi 4) (smoothLocalLip f g x) t) ∧
        IsACFGMSeq Set.univ (fun _ ↦ 0) g β η τ x y z ∧
        5 * γ * L / (8 * (1 - βStar)) < runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1 := by
  let L₀ : ℝ := ‖cor1CexG 10 - cor1CexG (-10)‖ / ‖(10 : ℝ) - (-10)‖
  let βStar : ℝ := 1 / 10
  let γ : ℝ := 11 / 10
  let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
  let z1i : ℕ → ℝ := fun j ↦ acfgmProxStep Set.univ (fun _ ↦ 0) (cor1CexG (-10)) (ηi j) (-10)
  let L1i : ℕ → ℝ := fun j ↦ ‖cor1CexG (z1i j) - cor1CexG (-10)‖ / ‖z1i j - (-10)‖
  have hconv : ConvexOn ℝ Set.univ cor1CexF := cor1Cex_isSubgradOn.convexOn convex_univ
  have hmin : IsMinOn (acfgmCompositeObj cor1CexF (fun _ ↦ 0)) Set.univ 0 := fun u _ ↦ by
    simp only [Set.mem_ofPred_eq, acfgmCompositeObj_apply, add_zero, cor1CexF,
      show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, zero_pow two_ne_zero, zero_div]
    split_ifs <;> positivity
  have hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3 := by
    have : Real.sqrt 6 < 27 / 10 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 27 / 10)]; norm_num
    dsimp only [βStar]; linarith
  have hg_pos : cor1CexG 10 = 10 := by
    simp only [cor1CexG, show (-1 : ℝ) ≤ 10 by norm_num, ↓reduceIte]
  have hg_neg : cor1CexG (-10) = -82 := by
    simp only [cor1CexG, show ¬ (-1 : ℝ) ≤ -10 by norm_num, ↓reduceIte]; norm_num
  have hL₀ : L₀ = 23 / 5 := by
    dsimp only [L₀]; rw [hg_pos, hg_neg]; simp only [Real.norm_eq_abs]; norm_num
  have hL₀_pos : 0 < L₀ := by rw [hL₀]; norm_num
  have hL₀_le : L₀ ≤ 9 := by rw [hL₀]; norm_num
  have hηi_eq (j : ℕ) : ηi j = 25 / (414 * γ ^ j) := by
    dsimp only [ηi, βStar]; rw [hL₀]; field_simp; ring
  have hηi_pos (j : ℕ) : 0 < ηi j := by rw [hηi_eq]; dsimp only [γ]; positivity
  have hηi_le (j : ℕ) : ηi j ≤ 25 / 414 := by
    rw [hηi_eq, div_le_div_iff₀ (by dsimp only [γ]; positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ γ ^ j := one_le_pow₀ (by dsimp only [γ]; norm_num)
    linarith
  have hz1i_eq (j : ℕ) : z1i j = -10 + 82 * ηi j := by
    dsimp only [z1i]; rw [acfgmProxStep_univ_zero, hg_neg, smul_eq_mul]; ring
  have hL1i (j : ℕ) : L1i j = 9 := by
    have hz_lt : z1i j < -1 := by linarith [hz1i_eq j, hηi_le j]
    have hsub_pos : 0 < z1i j - (-10) := by linarith [hz1i_eq j, hηi_pos j]
    have hgz : cor1CexG (z1i j) = 9 * z1i j + 8 := by simp [cor1CexG, not_le.mpr hz_lt]
    dsimp only [L1i]
    rw [hgz, hg_neg, show 9 * z1i j + 8 - -82 = 9 * (z1i j - (-10)) by ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), mul_div_cancel_right₀ 9
      (norm_ne_zero_iff.mpr hsub_pos.ne')]
  have hterm4 : 5 * ηi 4 * L1i 4 ≤ 2 := by
    rw [hL1i 4, hηi_eq 4]; dsimp only [γ]; norm_num
  have hnot_lt4 (j : ℕ) (hj : j < 4) : ¬ 5 * ηi j * L1i j ≤ 2 := by
    rw [hL1i j, hηi_eq j]; dsimp only [γ]
    match j with
    | 0 | 1 | 2 | 3 => norm_num
    | _ + 4 => omega
  obtain ⟨β, η, τ, x, y, z, hz0, hβ1, hβ_eq, hη1, hτ1, hτ_ge, hη2, hη3, hη4, hseq⟩ :=
    exists_isACFGMSeq_fixed_smooth isClosed_univ convex_univ (convexOn_const 0 convex_univ)
      continuousOn_const.lowerSemicontinuousOn hconv cor1Cex_hasLipschitzGrad (Set.mem_univ (-10))
      (by norm_num : βStar < 1) (hηi_pos 4)
  have hη_fixed :
      ∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (ηi 4) (smoothLocalLip cor1CexF cor1CexG x) t :=
    eq_acfgmFixedEta_of_rec hη1 hη2 hη3 hη4
  have ⟨_, hy0_eq, hx0_eq, hz_step, _, hx_step⟩ := hseq
  have hx0 : x 0 = -10 := hx0_eq.trans hz0
  have hy0 : y 0 = -10 := hy0_eq.trans hz0
  have hz1 : z 1 = z1i 4 := by
    have hmin1 := (hz_step 1 le_rfl).2
    rw [Nat.sub_self, hx0, hy0, hη1] at hmin1
    exact (acfgmProxStep_eq_of_isMinOn (convexOn_const 0 convex_univ) (hηi_pos 4).le
      (Set.mem_univ _) hmin1).symm
  have hx1 : x 1 = z1i 4 := by
    have hx1_eq := hx_step 1 le_rfl
    rw [hτ1, zero_smul, add_zero, add_zero, inv_one, one_smul, hz1] at hx1_eq
    exact hx1_eq
  have hL1_seq : smoothLocalLip cor1CexF cor1CexG x 1 = 9 := by
    rw [smoothLocalLip_one, hx1, hx0]; exact hL1i 4
  refine ⟨cor1CexF, cor1CexG, β, η, τ, x, y, z, hconv, cor1Cex_hasLipschitzGrad, hmin,
    hL₀, hL₀_pos, hL₀_le, by norm_num, by norm_num, by norm_num, hβ_le, hterm4, hnot_lt4,
    hz0, hβ1, hβ_eq, hη1, hτ1, hτ_ge, hη_fixed, hseq, ?_⟩
  rw [runningMaxLip_succ, hL1_seq]
  exact lt_of_lt_of_le (by norm_num : (5 : ℝ) * (11 / 10) * 9 / (8 * (1 - 1 / 10)) < 9)
    (le_max_right _ _)

end Counterexamples

end Papers.arxiv_2310_10082

end
