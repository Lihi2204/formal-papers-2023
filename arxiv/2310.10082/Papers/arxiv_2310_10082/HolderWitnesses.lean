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
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2310_10082.HolderConvergence

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Hölder AC-FGM Trajectory Existence, First-Step Line Search, and Composite Witnesses

Causal trajectory existence for both fixed-`τ` and adaptive-`τ` AC-FGM schedules driven by the
perturbed local smoothness estimator `holderLocalLip` on a Hilbert space, termination and inverse
stepsize bounds for the first-step Hölder line-search procedure, and genuine nonsmooth (`ν = 0`)
and weakly smooth (`ν = 1 / 2`) composite intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`
under standard Lean axioms.

## Main declarations

- **Causal Hölder trajectory existence**: `exists_isACFGMSeq_fixed_holder`,
  `exists_isACFGMSeq_adaptive_holder`.
- **First-step Hölder line search**: `acfgm_holder_init_linesearch_exists`,
  `acfgm_holder_init_linesearch_of_perturbation`.
- **Composite intended-domain witnesses**: `holder_nonsmooth_composite_acfgm_witness`,
  `holder_weakly_smooth_composite_acfgm_witness`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- Algorithm 1 + Corollary 3 (`\label{corollary_uniform_optimal}`, `\eqref{define_tilde_L}`) causal
  well-posedness and intended-domain non-vacuity: `exists_isACFGMSeq_fixed_holder`,
  `exists_isACFGMSeq_adaptive_holder`, `holder_nonsmooth_composite_acfgm_witness`,
  `holder_weakly_smooth_composite_acfgm_witness`.
- Initial perturbation `\eqref{def_tilde_L_0}` and first-step line-search remark (`lines 1353-1358`,
  referencing `lines 791-803`): `acfgm_holder_init_linesearch_exists`,
  `acfgm_holder_init_linesearch_of_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Causal Hölder AC-FGM trajectory existence -/

section HolderTrajectoryExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def holderFixedRec (X : Set H) (f h : H → ℝ) (g : H → H) (βStar η₁ ε : ℝ) (z₀ : H) :
    ℕ → H × H × H × ℝ × ℝ
  | 0 => (z₀, z₀, z₀, 0, 0)
  | 1 => let z₁ := acfgmProxStep X h (g z₀) η₁ z₀; (z₁, z₀, z₁, η₁, 0)
  | 2 =>
    let p := holderFixedRec X f h g βStar η₁ ε z₀ 1
    let η₂ := minDiv ((1 - βStar) * η₁) 1 (4 * holderLocalLipInit ε z₀ p.1 g)
    let z₂ := acfgmProxStep X h (g p.1) η₂ p.2.1
    ((1 + (1 : ℝ))⁻¹ • (z₂ + (1 : ℝ) • p.1), (1 - βStar) • p.2.1 + βStar • z₂, z₂, η₂, 1)
  | 3 =>
    let p := holderFixedRec X f h g βStar η₁ ε z₀ 2
    let q := holderFixedRec X f h g βStar η₁ ε z₀ 1
    let L₂ := ‖g p.1 - g q.1‖ ^ 2 / (2 * (f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ) + ε / p.2.2.2.2)
    let η₃ := minDiv p.2.2.2.1 1 (4 * L₂)
    let z₃ := acfgmProxStep X h (g p.1) η₃ p.2.1
    ((1 + ((3 : ℝ) / 2))⁻¹ • (z₃ + ((3 : ℝ) / 2) • p.1),
      (1 - βStar) • p.2.1 + βStar • z₃, z₃, η₃, (3 : ℝ) / 2)
  | n + 4 =>
    let p := holderFixedRec X f h g βStar η₁ ε z₀ (n + 3)
    let q := holderFixedRec X f h g βStar η₁ ε z₀ (n + 2)
    let Lp := ‖g p.1 - g q.1‖ ^ 2 / (2 * (f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ) + ε / p.2.2.2.2)
    let ηNew := minDiv ((((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) * p.2.2.2.1)
      ((n + 3 : ℕ) : ℝ) (8 * Lp)
    let τNew := ((n + 4 : ℕ) : ℝ) / 2
    let zNew := acfgmProxStep X h (g p.1) ηNew p.2.1
    ((1 + τNew)⁻¹ • (zNew + τNew • p.1), (1 - βStar) • p.2.1 + βStar • zNew, zNew, ηNew, τNew)

private lemma mem_convex_step {X : Set H} {z xprev : H} {τ : ℝ} (hX : Convex ℝ X)
    (hz : z ∈ X) (hx : xprev ∈ X) (hτ : 0 ≤ τ) : (1 + τ)⁻¹ • (z + τ • xprev) ∈ X := by
  have hden : 0 < 1 + τ := by linarith
  rw [smul_add, smul_smul]
  exact hX hz hx (inv_nonneg.mpr hden.le) (mul_nonneg (inv_nonneg.mpr hden.le) hτ)
    (by field_simp [hden.ne'])

/-- Causal trajectory existence for Hölder AC-FGM under the fixed-`τ` stepsize schedule on a
Hilbert space: for any closed convex `X`, convex `h` lower semicontinuous on `X`, subgradient
oracle `g` of `f` on `X`, `z₀ ∈ X`, `βStar ∈ (0, 1)`, `0 < η₁`, and `0 < ε`, there exists a
coupled feasible trajectory `(β, η, τ, x, y, z)` starting at `z 0 = z₀` satisfying `IsACFGMSeq`
together with the fixed-`τ` stepsize recurrences driven by `holderLocalLip f g τ ε x`. -/
theorem exists_isACFGMSeq_fixed_holder [CompleteSpace H] {X : Set H} {f h : H → ℝ} {g : H → H}
    {βStar η₁ ε : ℝ} {z₀ : H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hg : IsSubgradOn f g X)
    (hz₀ : z₀ ∈ X) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hη₁ : 0 < η₁) (hε : 0 < ε) :
    ∃ (β η τ : ℕ → ℝ) (x y z : ℕ → H),
      z 0 = z₀ ∧ β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = βStar) ∧
      η 1 = η₁ ∧ τ 1 = 0 ∧ (∀ t, 2 ≤ t → τ t = (t : ℝ) / 2) ∧
      (∀ t, 1 ≤ t → η t = acfgmFixedEta βStar η₁ (holderLocalLip f g τ ε x) t ∧
        τ t = acfgmFixedTau t) ∧
      η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * holderLocalLip f g τ ε x 1) ∧
      η 3 = minDiv (η 2) 1 (4 * holderLocalLip f g τ ε x 2) ∧
      (∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
        ((t - 1 : ℕ) : ℝ) (8 * holderLocalLip f g τ ε x (t - 1))) ∧
      (∀ t, x t ∈ X ∧ y t ∈ X ∧ z t ∈ X) ∧
      IsACFGMSeq X h g β η τ x y z := by
  let β : ℕ → ℝ := fun t ↦ if t ≤ 1 then 0 else βStar
  let S := holderFixedRec X f h g βStar η₁ ε z₀
  let x : ℕ → H := fun t ↦ (S t).1; let y : ℕ → H := fun t ↦ (S t).2.1
  let z : ℕ → H := fun t ↦ (S t).2.2.1
  let η : ℕ → ℝ := fun t ↦ (S t).2.2.2.1; let τ : ℕ → ℝ := fun t ↦ (S t).2.2.2.2
  have h1β : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2 := fun t ht ↦ by
    match t with
    | 0 | 1 => omega
    | 2 => change (1 : ℝ) = (2 : ℝ) / 2; norm_num
    | 3 => change (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) / 2; norm_num
    | _ + 4 => rfl
  have hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmFixedTau t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp [τ, S, holderFixedRec]
    · rw [hτ_ge t ht2, acfgmFixedTau_of_two_le ht2]
  have hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * holderLocalLip f g τ ε x 1) := by
    rw [holderLocalLip_one]; rfl
  have hη3 : η 3 = minDiv (η 2) 1 (4 * holderLocalLip f g τ ε x 2) := by
    rw [holderLocalLip_of_two_le f g τ ε x le_rfl]; rfl
  have hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * holderLocalLip f g τ ε x (t - 1)) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 4 - 1 = n + 3 by omega, holderLocalLip_of_two_le f g τ ε x (by omega),
      show n + 3 - 1 = n + 2 by omega]; rfl
  have hη_eq := eq_acfgmFixedEta_of_rec (β := βStar) rfl hη2 hη3 hη4
  have hprox {s : ℝ} (hs : 0 ≤ s) {g' y' : H} : acfgmProxStep X h g' s y' ∈ X :=
    acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc hs
  have hstep : ∀ t, x t ∈ X ∧ z t ∈ X ∧ (1 ≤ t → 0 < η t ∧ 0 ≤ holderLocalLip f g τ ε x t) := by
    intro t; induction t using Nat.strongRecOn with | ind t ih =>
    match t with
    | 0 => exact ⟨hz₀, hz₀, fun h ↦ by omega⟩
    | 1 =>
      exact ⟨hprox hη₁.le, hprox hη₁.le, fun _ ↦ ⟨hη₁, by
        rw [holderLocalLip_one]; exact holderLocalLipInit_nonneg ε (x 0) (x 1) g⟩⟩
    | 2 =>
      have hp := ih 1 (by omega)
      have hη_pos : 0 < η 2 := by
        rw [hη2]; exact minDiv_pos (mul_pos h1β hη₁) zero_lt_one (by linarith [(hp.2.2 le_rfl).2])
      have hx2 : x 2 ∈ X := mem_convex_step hX_conv (hprox hη_pos.le) hp.1 zero_le_one
      exact ⟨hx2, hprox hη_pos.le, fun _ ↦ ⟨hη_pos,
        holderLocalLip_nonneg (by omega) hε hg hp.1 hx2 (fun _ ↦ by rw [hτ_ge 2 le_rfl]; norm_num)⟩⟩
    | 3 =>
      have hp := ih 2 (by omega); have hp' := hp.2.2 (by omega)
      have hη_pos : 0 < η 3 := by rw [hη3]; exact minDiv_pos hp'.1 zero_lt_one (by linarith [hp'.2])
      have hx3 : x 3 ∈ X := mem_convex_step hX_conv (hprox hη_pos.le) hp.1 (by norm_num)
      exact ⟨hx3, hprox hη_pos.le, fun _ ↦ ⟨hη_pos, holderLocalLip_nonneg (by omega) hε hg hp.1 hx3
        (fun _ ↦ by rw [hτ_ge 3 (by omega)]; positivity)⟩⟩
    | n + 4 =>
      have hp := ih (n + 3) (by omega); have hp' := hp.2.2 (by omega)
      have hη_pos : 0 < η (n + 4) := by
        rw [hη4 (n + 4) (by omega), show n + 4 - 1 = n + 3 by omega]
        have : 0 < (((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) * η (n + 3) := by
          have := hp'.1; positivity
        exact minDiv_pos this (by positivity) (by linarith [hp'.2])
      have hxN : x (n + 4) ∈ X :=
        mem_convex_step hX_conv (hprox hη_pos.le) hp.1 (by positivity : 0 ≤ ((n + 4 : ℕ) : ℝ) / 2)
      exact ⟨hxN, hprox hη_pos.le, fun _ ↦ ⟨hη_pos, holderLocalLip_nonneg (by omega) hε hg hp.1 hxN
        (fun _ ↦ by rw [hτ_ge (n + 4) (by omega)]; positivity)⟩⟩
  have hseq : IsACFGMSeq X h g β η τ x y z := by
    refine ⟨hz₀, rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hz_eq : z t = acfgmProxStep X h (g (x (t - 1))) (η t) (y (t - 1)) := by
        match t with | 0 => omega | 1 | 2 | 3 | _ + 4 => rfl
      rw [hz_eq]; have hη_pos := ((hstep t).2.2 ht).1
      exact ⟨hprox hη_pos.le,
        isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc hη_pos.le⟩
    · match t with
      | 0 => omega
      | 1 | 2 | 3 => simp [y, z, S, holderFixedRec, β]
      | n + 4 => simp [y, z, S, holderFixedRec, β, show ¬ n + 4 ≤ 1 by omega]
    · match t with | 0 => omega | 1 => simp [x, z, τ, S, holderFixedRec] | 2 | 3 | _ + 4 => rfl
  have hy_mem : ∀ t, y t ∈ X := hseq.y_mem hX_conv fun t _ ↦ by
    by_cases ht1 : t ≤ 1 <;> simp [β, ht1, hβ_pos.le, hβ_lt.le]
  exact ⟨β, η, τ, x, y, z, rfl, by simp [β], fun t ht ↦ by simp [β, show ¬ t ≤ 1 by omega],
    rfl, rfl, hτ_ge, fun t ht ↦ ⟨hη_eq t ht, hτ_eq t ht⟩, hη2, hη3, hη4,
    fun t ↦ ⟨(hstep t).1, hy_mem t, (hstep t).2.1⟩, hseq⟩

private def holderAdaptiveRec (X : Set H) (f h : H → ℝ) (g : H → H) (α βStar η₁ ε : ℝ) (z₀ : H) :
    ℕ → H × H × H × ℝ × ℝ
  | 0 => (z₀, z₀, z₀, 0, 0)
  | 1 => let z₁ := acfgmProxStep X h (g z₀) η₁ z₀; (z₁, z₀, z₁, η₁, 0)
  | 2 =>
    let p := holderAdaptiveRec X f h g α βStar η₁ ε z₀ 1
    let η₂ := minDiv ((1 - βStar) * η₁) 1 (4 * holderLocalLipInit ε z₀ p.1 g)
    let z₂ := acfgmProxStep X h (g p.1) η₂ p.2.1
    ((1 + (1 : ℝ))⁻¹ • (z₂ + (1 : ℝ) • p.1), (1 - βStar) • p.2.1 + βStar • z₂, z₂, η₂, 1)
  | n + 3 =>
    let p := holderAdaptiveRec X f h g α βStar η₁ ε z₀ (n + 2)
    let q := holderAdaptiveRec X f h g α βStar η₁ ε z₀ (n + 1)
    let Lp := ‖g p.1 - g q.1‖ ^ 2 / (2 * (f q.1 - f p.1 - ⟪g p.1, q.1 - p.1⟫_ℝ) + ε / p.2.2.2.2)
    let ηNew := minDiv (min ((4 / 3 : ℝ) * p.2.2.2.1)
      (((q.2.2.2.2 + 1) / p.2.2.2.2) * p.2.2.2.1)) p.2.2.2.2 (4 * Lp)
    let τNew := p.2.2.2.2 + α / 2 + 2 * (1 - α) * ηNew * Lp / p.2.2.2.2
    let zNew := acfgmProxStep X h (g p.1) ηNew p.2.1
    ((1 + τNew)⁻¹ • (zNew + τNew • p.1), (1 - βStar) • p.2.1 + βStar • zNew, zNew, ηNew, τNew)

/-- Causal trajectory existence for Hölder AC-FGM under the adaptive-`τ` stepsize schedule on a
Hilbert space: for any closed convex `X`, convex `h` lower semicontinuous on `X`, subgradient
oracle `g` of `f` on `X`, `z₀ ∈ X`, `α ∈ [0, 1]`, `βStar ∈ (0, 1)`, `0 < η₁`, and `0 < ε`,
there exists a coupled feasible trajectory `(β, η, τ, x, y, z)` starting at `z 0 = z₀` satisfying
`IsACFGMSeq` together with the adaptive-`τ` stepsize recurrences driven by
`holderLocalLip f g τ ε x`. -/
theorem exists_isACFGMSeq_adaptive_holder [CompleteSpace H] {X : Set H} {f h : H → ℝ} {g : H → H}
    {α βStar η₁ ε : ℝ} {z₀ : H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hg : IsSubgradOn f g X)
    (hz₀ : z₀ ∈ X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hη₁ : 0 < η₁) (hε : 0 < ε) :
    ∃ (β η τ : ℕ → ℝ) (x y z : ℕ → H),
      z 0 = z₀ ∧ β 1 = 0 ∧ (∀ t, 2 ≤ t → β t = βStar) ∧
      η 1 = η₁ ∧ τ 1 = 0 ∧ τ 2 = 1 ∧
      (∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar η₁ (holderLocalLip f g τ ε x) t ∧
        τ t = acfgmAdaptiveTau α βStar η₁ (holderLocalLip f g τ ε x) t) ∧
      η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * holderLocalLip f g τ ε x 1) ∧
      (∀ t, 3 ≤ t → η t = minDiv
        (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
        (τ (t - 1)) (4 * holderLocalLip f g τ ε x (t - 1))) ∧
      (∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
        2 * (1 - α) * η t * holderLocalLip f g τ ε x (t - 1) / τ (t - 1)) ∧
      (∀ t, x t ∈ X ∧ y t ∈ X ∧ z t ∈ X) ∧
      IsACFGMSeq X h g β η τ x y z := by
  let β : ℕ → ℝ := fun t ↦ if t ≤ 1 then 0 else βStar
  let S := holderAdaptiveRec X f h g α βStar η₁ ε z₀
  let x : ℕ → H := fun t ↦ (S t).1; let y : ℕ → H := fun t ↦ (S t).2.1
  let z : ℕ → H := fun t ↦ (S t).2.2.1
  let η : ℕ → ℝ := fun t ↦ (S t).2.2.2.1; let τ : ℕ → ℝ := fun t ↦ (S t).2.2.2.2
  have h1β : 0 < 1 - βStar := sub_pos.mpr hβ_lt; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * holderLocalLip f g τ ε x 1) := by
    rw [holderLocalLip_one]; rfl
  have hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * holderLocalLip f g τ ε x (t - 1)) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      holderLocalLip_of_two_le f g τ ε x (by omega), show n + 2 - 1 = n + 1 by omega]; rfl
  have hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * holderLocalLip f g τ ε x (t - 1) / τ (t - 1) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show n + 3 - 1 = n + 2 by omega, holderLocalLip_of_two_le f g τ ε x (by omega),
      show n + 2 - 1 = n + 1 by omega]; rfl
  have hpair := eq_acfgmAdaptive_of_rec (α := α) (β := βStar) (η₁ := η₁)
    (L := holderLocalLip f g τ ε x) rfl rfl hη2 rfl hη3 hτ3
  have hprox {s : ℝ} (hs : 0 ≤ s) {g' y' : H} : acfgmProxStep X h g' s y' ∈ X :=
    acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc hs
  have hstep : ∀ t, x t ∈ X ∧ z t ∈ X ∧ 0 ≤ τ t ∧
      (1 ≤ t → 0 < η t ∧ 0 ≤ holderLocalLip f g τ ε x t ∧ (2 ≤ t → 1 ≤ τ t)) := by
    intro t; induction t using Nat.strongRecOn with | ind t ih =>
    match t with
    | 0 => exact ⟨hz₀, hz₀, le_rfl, fun h ↦ by omega⟩
    | 1 =>
      exact ⟨hprox hη₁.le, hprox hη₁.le, le_rfl, fun _ ↦ ⟨hη₁,
        by rw [holderLocalLip_one]; exact holderLocalLipInit_nonneg ε (x 0) (x 1) g,
        fun h ↦ by omega⟩⟩
    | 2 =>
      have hp := ih 1 (by omega)
      have hη_pos : 0 < η 2 := by
        rw [hη2]
        exact minDiv_pos (mul_pos h1β hη₁) zero_lt_one (by linarith [(hp.2.2.2 le_rfl).2.1])
      have hx2 : x 2 ∈ X := mem_convex_step hX_conv (hprox hη_pos.le) hp.1 zero_le_one
      exact ⟨hx2, hprox hη_pos.le, zero_le_one, fun _ ↦ ⟨hη_pos,
        holderLocalLip_nonneg (by omega) hε hg hp.1 hx2 (fun _ ↦ zero_lt_one), fun _ ↦ le_rfl⟩⟩
    | n + 3 =>
      have hp := ih (n + 2) (by omega); have hq := ih (n + 1) (by omega)
      have hp' := hp.2.2.2 (by omega)
      have hτp_pos : 0 < τ (n + 2) := by linarith [hp'.2.2 (by omega)]
      have hη_pos : 0 < η (n + 3) := by
        rw [hη3 (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega,
          show n + 3 - 2 = n + 1 by omega]
        exact minDiv_pos (lt_min (by linarith [hp'.1])
          (mul_pos (div_pos (by linarith [hq.2.2.1]) hτp_pos) hp'.1))
          hτp_pos (by linarith [hp'.2.1])
      have hτ_ge : 1 ≤ τ (n + 3) := by
        rw [hτ3 (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega]
        have := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1α) hη_pos.le) hp'.2.1)
          hτp_pos.le
        linarith [hp'.2.2 (by omega)]
      have hxN : x (n + 3) ∈ X := by
        change (1 + τ (n + 3))⁻¹ • (z (n + 3) + τ (n + 3) • x (n + 2)) ∈ X
        exact mem_convex_step hX_conv (hprox hη_pos.le) hp.1 (zero_le_one.trans hτ_ge)
      exact ⟨hxN, hprox hη_pos.le, zero_le_one.trans hτ_ge, fun _ ↦ ⟨hη_pos,
        holderLocalLip_nonneg (by omega) hε hg hp.1 hxN (fun _ ↦ zero_lt_one.trans_le hτ_ge),
        fun _ ↦ hτ_ge⟩⟩
  have hseq : IsACFGMSeq X h g β η τ x y z := by
    refine ⟨hz₀, rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hz_eq : z t = acfgmProxStep X h (g (x (t - 1))) (η t) (y (t - 1)) := by
        match t with | 0 => omega | 1 | 2 | _ + 3 => rfl
      rw [hz_eq]; have hη_pos := ((hstep t).2.2.2 ht).1
      exact ⟨hprox hη_pos.le,
        isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc hη_pos.le⟩
    · match t with
      | 0 => omega
      | 1 | 2 => simp [y, z, S, holderAdaptiveRec, β]
      | n + 3 => simp [y, z, S, holderAdaptiveRec, β, show ¬ n + 3 ≤ 1 by omega]
    · match t with | 0 => omega | 1 => simp [x, z, τ, S, holderAdaptiveRec] | 2 | _ + 3 => rfl
  have hy_mem : ∀ t, y t ∈ X := hseq.y_mem hX_conv fun t _ ↦ by
    by_cases ht1 : t ≤ 1 <;> simp [β, ht1, hβ_pos.le, hβ_lt.le]
  exact ⟨β, η, τ, x, y, z, rfl, by simp [β], fun t ht ↦ by simp [β, show ¬ t ≤ 1 by omega],
    rfl, rfl, rfl, hpair, hη2, hη3, hτ3,
    fun t ↦ ⟨(hstep t).1, hy_mem t, (hstep t).2.1⟩, hseq⟩

end HolderTrajectoryExistence

/-! ### First-step Hölder line search -/

section HolderInitLineSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma holderLocalLipInit_le_eight_rpow {ν Lν ε : ℝ} {f : H → ℝ} {g : H → H}
    (hHold : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (x₀ x₁ : H) :
    holderLocalLipInit ε x₀ x₁ g ≤
      8 ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  have hexp : 0 ≤ (1 - ν) / (1 + ν) :=
    div_nonneg (sub_nonneg.mpr hHold.nu_le_one) (by linarith [hHold.nu_nonneg])
  have hscale := (hHold.holderLocalLipInit_le hε x₀ x₁).trans
    (holderQuadraticScale_le_rpow_mul hHold.nu_nonneg hHold.nu_le_one hHold.nonneg (by linarith))
  have hsplit : (1 / (ε / 4)) ^ ((1 - ν) / (1 + ν)) =
      (4 : ℝ) ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) := by
    rw [show 1 / (ε / 4) = 4 * (1 / ε) by field_simp [hε.ne'],
      Real.mul_rpow (by norm_num) (div_pos one_pos hε).le]
  have h48 : (4 : ℝ) ^ ((1 - ν) / (1 + ν)) ≤ (8 : ℝ) ^ ((1 - ν) / (1 + ν)) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hexp
  have hnn : 0 ≤ (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
    mul_nonneg (Real.rpow_nonneg (div_pos one_pos hε).le _) (Real.rpow_nonneg hHold.nonneg _)
  calc
    holderLocalLipInit ε x₀ x₁ g
      ≤ (4 : ℝ) ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
          simpa only [hsplit, mul_assoc] using hscale
    _ ≤ (8 : ℝ) ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h48 hnn

omit [InnerProductSpace ℝ H] in
private lemma holderLocalLipInit_pos_of_grad_ne {ε : ℝ} (hε : 0 < ε) {x₀ x₁ : H} {g : H → H}
    (hg : g x₁ ≠ g x₀) : 0 < holderLocalLipInit ε x₀ x₁ g := by
  have hdx : 0 < ‖x₁ - x₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hg (congrArg g heq)))
  have hdg : 0 < ‖g x₁ - g x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg))
  have hlt : ε / 4 < Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) :=
    calc ε / 4 = Real.sqrt ((ε / 4) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hdx hdg])
  rw [holderLocalLipInit_def]; exact div_pos (sub_pos.mpr hlt) hdx

/-- Termination and simultaneous stepsize bounds for the first-step Hölder line search: starting
from `0 < L₀` bounded above by
`8 ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))` and geometric
ratio `1 < γ`, there exists a smallest index `i : ℕ` at which the candidate proximal point `z1i i`
satisfies `5 * ηi i * L1i i ≤ 2`, and the accepted stepsize `ηi i` simultaneously satisfies the
inverse-stepsize bound required for uniformly optimal convergence. -/
theorem acfgm_holder_init_linesearch_exists [CompleteSpace H] {X : Set H} {f h : H → ℝ}
    {g : H → H} {ν Lν ε L₀ γ βStar : ℝ} {z₀ : H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hz₀ : z₀ ∈ X)
    (hHold : HasSubgradHolder ν Lν f g) (hLν : 0 < Lν) (hε : 0 < ε) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 8 ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hγ : 1 < γ) (hβ_lt : βStar < 1) :
    let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
    let z1i : ℕ → H := fun j ↦ acfgmProxStep X h (g z₀) (ηi j) z₀
    let L1i : ℕ → ℝ := fun j ↦ holderLocalLipInit ε z₀ (z1i j) g
    ∃ i : ℕ,
      (z1i i ∈ X ∧ IsMinOn (acfgmProxObj h (g z₀) (ηi i) z₀) X (z1i i)) ∧
      5 * ηi i * L1i i ≤ 2 ∧
      (∀ j < i, ¬ 5 * ηi j * L1i j ≤ 2) ∧
      (ηi i)⁻¹ ≤ (max (4 * (1 - βStar)) (5 * γ / 2) * 8 ^ ((1 - ν) / (1 + ν))) *
        (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  classical
  intro ηi z1i L1i
  have h1β : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  set M : ℝ := 8 ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))
  have hM_pos : 0 < M := mul_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (div_pos one_pos hε) _))
    (Real.rpow_pos_of_pos hLν _)
  have hηi_pos : ∀ j : ℕ, 0 < ηi j := fun j ↦ by dsimp only [ηi]; positivity
  have hL1i_le : ∀ j : ℕ, L1i j ≤ M := fun j ↦
    holderLocalLipInit_le_eight_rpow hHold hε z₀ (z1i j)
  have hex : ∃ j : ℕ, 5 * ηi j * L1i j ≤ 2 := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((5 * M) / (8 * (1 - βStar) * L₀)) hγ
    have hηN := hηi_pos N; have hden : 0 < 4 * (1 - βStar) * L₀ * γ ^ N := by positivity
    refine ⟨N, (mul_le_mul_of_nonneg_left (hL1i_le N) (by positivity)).trans ?_⟩
    dsimp only [ηi]
    rw [show 5 * (1 / (4 * (1 - βStar) * L₀ * γ ^ N)) * M =
        (5 * M) / (4 * (1 - βStar) * L₀ * γ ^ N) by ring, div_le_iff₀ hden]
    linarith [(div_lt_iff₀ (by positivity : 0 < 8 * (1 - βStar) * L₀)).mp hN]
  let i : ℕ := Nat.find hex
  have hi_spec : 5 * ηi i * L1i i ≤ 2 := Nat.find_spec hex
  have hi_min : ∀ j < i, ¬ 5 * ηi j * L1i j ≤ 2 := fun j hj ↦ Nat.find_min hex hj
  refine ⟨i, ⟨acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hηi_pos i).le,
    isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hηi_pos i).le⟩,
    hi_spec, hi_min, ?_⟩
  have hinv_le : (ηi i)⁻¹ ≤ max (4 * (1 - βStar)) (5 * γ / 2) * M := by
    rcases eq_or_ne i 0 with hi0 | hi_ne
    · rw [hi0, show (ηi 0)⁻¹ = 4 * (1 - βStar) * L₀ by
        dsimp only [ηi]; rw [pow_zero, mul_one, one_div, inv_inv]]
      exact (mul_le_mul_of_nonneg_left hL₀_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_pos.le)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
      rw [hm] at hi_min ⊢
      have hgt : 2 < 5 * ηi m * L1i m := not_le.mp (hi_min m (Nat.lt_succ_self m))
      have hηm : 0 < ηi m := hηi_pos m
      have hprev : (ηi m)⁻¹ ≤ (5 / 2 : ℝ) * M := by
        have := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hηm)
        have hcancel : 5 * ηi m * L1i m * (ηi m)⁻¹ = 5 * L1i m := by field_simp [hηm.ne']
        linarith [hL1i_le m]
      rw [show (ηi (m + 1))⁻¹ = γ * (ηi m)⁻¹ by
        dsimp only [ηi]; rw [one_div, one_div, inv_inv, inv_inv, pow_succ]; ring]
      exact ((mul_le_mul_of_nonneg_left hprev hγ_pos.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_pos.le)
  exact hinv_le.trans_eq (by dsimp only [M]; ring)

/-- Specialization of `acfgm_holder_init_linesearch_exists` to the initial perturbation estimate
`L₀ := holderLocalLipInit ε z₀ zNeg1 g` for any point `zNeg1 : H` with `g zNeg1 ≠ g z₀`. -/
theorem acfgm_holder_init_linesearch_of_perturbation [CompleteSpace H] {X : Set H} {f h : H → ℝ}
    {g : H → H} {ν Lν ε γ βStar : ℝ} {z₀ zNeg1 : H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hz₀ : z₀ ∈ X)
    (hHold : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (hg_ne : g zNeg1 ≠ g z₀)
    (hγ : 1 < γ) (hβ_lt : βStar < 1) :
    let L₀ : ℝ := holderLocalLipInit ε z₀ zNeg1 g
    let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
    let z1i : ℕ → H := fun j ↦ acfgmProxStep X h (g z₀) (ηi j) z₀
    let L1i : ℕ → ℝ := fun j ↦ holderLocalLipInit ε z₀ (z1i j) g
    ∃ i : ℕ,
      (z1i i ∈ X ∧ IsMinOn (acfgmProxObj h (g z₀) (ηi i) z₀) X (z1i i)) ∧
      5 * ηi i * L1i i ≤ 2 ∧
      (∀ j < i, ¬ 5 * ηi j * L1i j ≤ 2) ∧
      (ηi i)⁻¹ ≤ (max (4 * (1 - βStar)) (5 * γ / 2) * 8 ^ ((1 - ν) / (1 + ν))) *
        (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  have hLν_pos : 0 < Lν := hHold.nonneg.lt_of_ne' fun h0 ↦ by
    have hb := hHold.norm_grad_sub_le zNeg1 z₀
    rw [h0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hb; exact hg_ne hb
  exact acfgm_holder_init_linesearch_exists hX_closed hX_conv hh_conv hh_lsc hz₀ hHold hLν_pos hε
    (holderLocalLipInit_pos_of_grad_ne hε hg_ne)
    (holderLocalLipInit_le_eight_rpow hHold hε z₀ zNeg1) hγ hβ_lt

end HolderInitLineSearch

/-! ### Concrete nonsmooth and weakly smooth composite witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section HolderCompositeWitnesses

private lemma norm_toLp_one_zero :
    ‖(WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma one_tenth_le_beta_threshold : (1 / 10 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
  have : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
  linarith

private lemma proxStep_ne_unit_of_small {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ z₁ : H} {η₁ : ℝ} (he₀ : ‖e₀‖ = 1) (hη0 : 0 < η₁)
    (hη1 : η₁ < 1 / 2)
    (hmin : IsMinOn (acfgmProxObj (fun u ↦ ‖u‖) e₀ η₁ e₀) (Metric.closedBall 0 2) z₁) :
    z₁ ≠ e₀ := by
  intro heq; rw [heq] at hmin
  set w : H := (1 - 2 * η₁) • e₀
  have hw_norm : ‖w‖ = 1 - 2 * η₁ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
  have hle : acfgmProxObj (fun u ↦ ‖u‖) e₀ η₁ e₀ e₀ ≤ acfgmProxObj (fun u ↦ ‖u‖) e₀ η₁ e₀ w :=
    hmin (by rw [Metric.mem_closedBall, dist_zero_right, hw_norm]; linarith)
  have he2 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hew : ⟪e₀, w⟫_ℝ = 1 - 2 * η₁ := by dsimp only [w]; rw [real_inner_smul_right, he2, mul_one]
  have hdiff : ‖e₀ - w‖ = 2 * η₁ := by
    rw [show e₀ - w = (2 * η₁) • e₀ by dsimp only [w]; rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  simp only [acfgmProxObj_apply, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
    he2, he₀, hew, hw_norm, hdiff] at hle
  nlinarith

private lemma composite_ball_cor3_joint {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ν Lν η₁ C₀ : ℝ}
    (hHold : HasSubgradHolder ν Lν f g) (hf0 : f 0 = 0) (hf_nn : ∀ u, 0 ≤ f u)
    (hge₀ : g (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1, 0])
    (hη0 : 0 < η₁) (hη_half : η₁ < 1 / 2)
    (hinv : η₁⁻¹ ≤ C₀ * (1 / (1 / 10 : ℝ)) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hlip : ∀ (τ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      5 * η₁ * holderLocalLip f g τ (1 / 10) x 1 ≤ 2) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let X : Set E2 := Metric.closedBall 0 2
    let h : E2 → ℝ := fun u ↦ ‖u‖
    let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    ∃ (βF ηF τF : ℕ → ℝ) (xF yF zF : ℕ → E2) (βA ηA τA : ℕ → ℝ) (xA yA zA : ℕ → E2),
      e₀ ≠ 0 ∧ e₀ ∈ X ∧ (0 : E2) ∈ X ∧ Convex ℝ X ∧ ConvexOn ℝ X h ∧
      IsMinOn (acfgmCompositeObj f h) X 0 ∧
      zF 0 = e₀ ∧ zF 1 ≠ e₀ ∧ IsACFGMSeq X h g βF ηF τF xF yF zF ∧
      zA 0 = e₀ ∧ zA 1 ≠ e₀ ∧ IsACFGMSeq X h g βA ηA τA xA yA zA ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηF τF xF k) - acfgmCompositeObj f h 0 ≤
          (12 * max (C₀ / (4 * (1 - 1 / 10))) 4 / (1 / 10)) *
            (Lν ^ 2 / ((1 / 10 : ℝ) ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) *
            ‖zF 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηA τA xA k) - acfgmCompositeObj f h 0 ≤
          (12 * max (C₀ / (4 * (1 - 1 / 10))) 4 / ((1 / 2) * (1 / 10))) *
            (Lν ^ 2 / ((1 / 10 : ℝ) ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) *
            ‖zA 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) := by
  intro E2 X h e₀
  have hX_closed : IsClosed X := Metric.isClosed_closedBall
  have hX_conv : Convex ℝ X := convex_closedBall 0 2
  have hh_conv : ConvexOn ℝ X h := convexOn_norm hX_conv
  have hh_lsc : LowerSemicontinuousOn h X := continuous_norm.continuousOn.lowerSemicontinuousOn
  have he₀_norm : ‖e₀‖ = 1 := norm_toLp_one_zero
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have he₀_mem : e₀ ∈ X := by
    simp only [X, Metric.mem_closedBall, dist_zero_right, he₀_norm]; norm_num
  have h0_mem : (0 : E2) ∈ X := Metric.mem_closedBall_self (by norm_num)
  have hg_sub : IsSubgradOn f g X := isSubgradOn_iff.mpr fun u _ v _ ↦ hHold.subgrad_le u v
  have hmin : IsMinOn (acfgmCompositeObj f h) X 0 := fun u _ ↦ by
    simp only [Set.mem_ofPred_eq, acfgmCompositeObj_apply, hf0, h, norm_zero, add_zero]
    linarith [hf_nn u, norm_nonneg u]
  obtain ⟨βF, ηF, τF, xF, yF, zF, hzF0, hβF1, hβF_eq, hηF1, _, _, hpairF, _, _, _, _, hseqF⟩ :=
    exists_isACFGMSeq_fixed_holder hX_closed hX_conv hh_conv hh_lsc hg_sub he₀_mem
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hη0
      (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨βA, ηA, τA, xA, yA, zA, hzA0, hβA1, hβA_eq, hηA1, _, _, hpairA, _, _, _, _, hseqA⟩ :=
    exists_isACFGMSeq_adaptive_holder hX_closed hX_conv hh_conv hh_lsc hg_sub he₀_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hη0
      (by norm_num : (0 : ℝ) < 1 / 10)
  have hzF1_ne : zF 1 ≠ e₀ := by
    have hm := hseqF.z_isMinOn (t := 1) le_rfl
    rw [show (1 : ℕ) - 1 = 0 by omega, hseqF.x_zero, hseqF.y_zero, hzF0, hge₀, hηF1] at hm
    exact proxStep_ne_unit_of_small he₀_norm hη0 hη_half hm
  have hzA1_ne : zA 1 ≠ e₀ := by
    have hm := hseqA.z_isMinOn (t := 1) le_rfl
    rw [show (1 : ℕ) - 1 = 0 by omega, hseqA.x_zero, hseqA.y_zero, hzA0, hge₀, hηA1] at hm
    exact proxStep_ne_unit_of_small he₀_norm hη0 hη_half hm
  refine ⟨βF, ηF, τF, xF, yF, zF, βA, ηA, τA, xA, yA, zA, he₀_ne, he₀_mem, h0_mem,
    hX_conv, hh_conv, hmin, hzF0, hzF1_ne, hseqF, hzA0, hzA1_ne, hseqA,
    fun k hk ↦ acfgm_holder_cor3_fixed_le h0_mem hk (by norm_num) hseqF hX_conv hh_conv hHold
      (by norm_num) one_tenth_le_beta_threshold hβF1 (fun t ht _ ↦ hβF_eq t ht)
      (fun t ht ↦ (hpairF t ht).2) (fun t ht ↦ by rw [hηF1]; exact (hpairF t ht).1)
      (by rwa [hηF1]) (by rwa [hηF1]) (by rw [hηF1]; exact hlip τF xF),
    fun k hk ↦ acfgm_holder_cor3_adaptive_le h0_mem hk (by norm_num) hseqA hX_conv hh_conv hHold
      (by norm_num) (by norm_num) (by norm_num) one_tenth_le_beta_threshold hβA1
      (fun t ht _ ↦ hβA_eq t ht) (fun t ht ↦ by rw [hηA1]; exact (hpairA t ht).2)
      (fun t ht ↦ by rw [hηA1]; exact (hpairA t ht).1)
      (by rwa [hηA1]) (by rwa [hηA1]) (by rw [hηA1]; exact hlip τA xA)⟩

private lemma hasSubgradHolder_zero_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DecidableEq H] :
    HasSubgradHolder 0 2 (fun u : H ↦ ‖u‖) (fun u : H ↦ if u = 0 then 0 else ‖u‖⁻¹ • u) := by
  rw [show (2 : ℝ) = 2 * 1 by norm_num]
  refine hasSubgradHolder_zero_of_lipschitz zero_le_one (fun x ↦ ?_)
    (fun x y ↦ by simpa only [one_mul] using abs_norm_sub_norm_le x y)
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ ‖z‖)]
  intro y; rw [innerₗ_apply_apply, real_inner_comm]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]; have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (inv_nonneg.mpr hnx.le)
    have h1 : ‖x‖⁻¹ * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) = ‖x‖⁻¹ * ⟪x, y⟫_ℝ - ‖x‖ := by field_simp [hnx.ne']
    linarith [inv_mul_cancel_left₀ hnx.ne' ‖y‖]

private lemma not_differentiableAt_norm_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    ¬ DifferentiableAt ℝ (fun u : H ↦ ‖u‖) 0 := by
  intro hd
  have hf : HasFDerivAt (fun u : H ↦ ‖u‖) (fderiv ℝ (fun u : H ↦ ‖u‖) 0) 0 := hd.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hf
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf (by norm_num : (0 : ℝ) < 1 / 2))
  set r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hpos := hball (r • e₀) (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
    exact half_lt_self hδ)
  have hneg := hball (-(r • e₀)) (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, he₀,
      mul_one]; exact half_lt_self hδ)
  simp only [zero_add, norm_zero, sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, he₀,
    mul_one, map_neg, map_smul, smul_eq_mul, Real.norm_eq_abs] at hpos hneg
  linarith [(abs_le.mp hpos).2, (abs_le.mp hneg).2]

private lemma hasSubgradHolder_half_rectified_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    HasSubgradHolder (1 / 2) 1 (fun u : H ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, u⟫_ℝ) ^ (3 / 2 : ℝ))
      (fun u : H ↦ ((max 0 ⟪e₀, u⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) := by
  let f : H → ℝ := fun u ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, u⟫_ℝ) ^ (3 / 2 : ℝ)
  let g : H → H := fun u ↦ ((max 0 ⟪e₀, u⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀
  have hgrad0 := Optimization.hasHolderGradOn_max_inner_rpow (ν := 1 / 2) (M := 1)
    (by norm_num) (by norm_num) zero_le_one he₀
  rw [show (fun x : H ↦ ((1 : ℝ) / (1 + 1 / 2)) * (max 0 ⟪e₀, x⟫_ℝ) ^ (1 + (1 / 2 : ℝ))) = f by
      ext u; dsimp only [f]; norm_num,
    show (fun x : H ↦ ((1 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) = g by ext u; simp [g]]
    at hgrad0
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [f, smul_eq_mul]
    have hs_le : max 0 ⟪e₀, a • x + b • y⟫_ℝ ≤ a * max 0 ⟪e₀, x⟫_ℝ + b * max 0 ⟪e₀, y⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    have hmono := Real.rpow_le_rpow (le_max_left _ _) hs_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hrpow : (a * max 0 ⟪e₀, x⟫_ℝ + b * max 0 ⟪e₀, y⟫_ℝ) ^ (3 / 2 : ℝ) ≤
        a * (max 0 ⟪e₀, x⟫_ℝ) ^ (3 / 2 : ℝ) + b * (max 0 ⟪e₀, y⟫_ℝ) ^ (3 / 2 : ℝ) := by
      simpa only [smul_eq_mul] using (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2
        (le_max_left 0 ⟪e₀, x⟫_ℝ) (le_max_left 0 ⟪e₀, y⟫_ℝ) ha hb hab
    linarith [hmono.trans hrpow]
  refine ⟨by norm_num, by norm_num, zero_le_one, fun x ↦ ?_,
    fun x y ↦ hgrad0.norm_sub_le (Set.mem_univ y) (Set.mem_univ x)⟩
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) f]
  intro y; rw [innerₗ_apply_apply, real_inner_comm]
  exact hf_conv.add_inner_le_of_hasFDerivAt (g := g) (hgrad0.hasFDerivAt (Set.mem_univ x)) y

private lemma not_hasLipschitzGrad_half_rectified_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ : H} (he₀ : ‖e₀‖ = 1) (L : ℝ) :
    ¬ TauCeti.HasLipschitzGrad L (fun u : H ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, u⟫_ℝ) ^ (3 / 2 : ℝ))
      (fun u : H ↦ ((max 0 ⟪e₀, u⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀) := by
  intro hs
  set M : ℝ := max L 1 + 1
  have hM_pos : 0 < M := by have := le_max_right L 1; dsimp only [M]; linarith
  set t : ℝ := M⁻¹ ^ 2; have ht_pos : 0 < t := sq_pos_of_pos (inv_pos.mpr hM_pos)
  have hlip := hs.lipschitz (t • e₀) 0
  have he2 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hg0 : ((max 0 ⟪e₀, (0 : H)⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀ = 0 := by
    rw [inner_zero_right, max_self, Real.zero_rpow (by norm_num), zero_smul]
  have hgt : ((max 0 ⟪e₀, t • e₀⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀ = M⁻¹ • e₀ := by
    rw [real_inner_smul_right, he2, mul_one, max_eq_right ht_pos.le]; dsimp only [t]
    rw [← Real.rpow_two M⁻¹, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  rw [hg0, hgt, sub_zero, sub_zero, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), Real.norm_of_nonneg ht_pos.le,
    he₀, mul_one, mul_one] at hlip
  have hLM : L < M := lt_of_le_of_lt (le_max_left L 1) (by dsimp only [M]; linarith)
  have hMt : M * t = M⁻¹ := by dsimp only [t]; field_simp [hM_pos.ne']
  linarith [mul_lt_mul_of_pos_right hLM ht_pos]

/-- Non-vacuity witness on a genuine nonsmooth (`ν = 0`) composite convex optimization problem in
`EuclideanSpace ℝ (Fin 2)`: closed convex ball `X = Metric.closedBall 0 2`, nonsmooth objective
`f(u) = ‖u‖` (nondifferentiable at the minimizer `xStar = 0`) with subgradient selection
`g(u) = if u = 0 then 0 else ‖u‖⁻¹ • u` satisfying `HasSubgradHolder 0 2 f g`, nonsmooth
regularizer `h(u) = ‖u‖`, nontrivial initial point `z₀ = WithLp.toLp 2 ![1, 0] ≠ 0`, accuracy
`ε = 1 / 10`, momentum `βStar = 1 / 10`, and adaptivity `α = 1 / 2`, jointly instantiating both
fixed-`τ` and adaptive-`τ` uniformly optimal convergence bounds. -/
theorem holder_nonsmooth_composite_acfgm_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let X : Set E2 := Metric.closedBall 0 2
    let f : E2 → ℝ := fun u ↦ ‖u‖
    let g : E2 → E2 := fun u ↦ if u = 0 then 0 else ‖u‖⁻¹ • u
    let h : E2 → ℝ := fun u ↦ ‖u‖
    let z₀ : E2 := WithLp.toLp 2 ![1, 0]
    ∃ (βF ηF τF : ℕ → ℝ) (xF yF zF : ℕ → E2) (βA ηA τA : ℕ → ℝ) (xA yA zA : ℕ → E2),
      z₀ ≠ 0 ∧ z₀ ∈ X ∧ (0 : E2) ∈ X ∧
      Convex ℝ X ∧ ConvexOn ℝ X h ∧ ¬ DifferentiableAt ℝ f 0 ∧
      HasSubgradHolder 0 2 f g ∧ IsMinOn (acfgmCompositeObj f h) X 0 ∧
      zF 0 = z₀ ∧ zF 1 ≠ z₀ ∧ IsACFGMSeq X h g βF ηF τF xF yF zF ∧
      zA 0 = z₀ ∧ zA 1 ≠ z₀ ∧ IsACFGMSeq X h g βA ηA τA xA yA zA ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηF τF xF k) - acfgmCompositeObj f h 0 ≤
          (12 * max ((10 : ℝ) / (4 * (1 - 1 / 10))) 4 / (1 / 10)) *
            ((2 : ℝ) ^ 2 / ((1 / 10 : ℝ) ^ (1 - (0 : ℝ)) * (k : ℝ) ^ (1 + 3 * (0 : ℝ)))) ^
              (1 / (1 + (0 : ℝ))) *
            ‖zF 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηA τA xA k) - acfgmCompositeObj f h 0 ≤
          (12 * max ((10 : ℝ) / (4 * (1 - 1 / 10))) 4 / ((1 / 2) * (1 / 10))) *
            ((2 : ℝ) ^ 2 / ((1 / 10 : ℝ) ^ (1 - (0 : ℝ)) * (k : ℝ) ^ (1 + 3 * (0 : ℝ)))) ^
              (1 / (1 + (0 : ℝ))) *
            ‖zA 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) := by
  intro E2 X f g h z₀
  have hz₀_norm : ‖z₀‖ = 1 := norm_toLp_one_zero
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_norm
  have hHold : HasSubgradHolder 0 2 f g := by dsimp only [f, g]; exact hasSubgradHolder_zero_norm
  have hlip : ∀ (τ : ℕ → ℝ) (x : ℕ → E2),
      5 * (1 / 400 : ℝ) * holderLocalLip f g τ (1 / 10) x 1 ≤ 2 := fun τ x ↦ by
    have hb := (hHold.holderLocalLip_le_rpow_one (by norm_num : (0 : ℝ) < 1 / 10) τ x).trans_eq
      (by norm_num : 4 * (1 / (1 / 10 : ℝ)) ^ ((1 - (0 : ℝ)) / (1 + (0 : ℝ))) *
        (2 : ℝ) ^ (2 / (1 + (0 : ℝ))) = 160)
    linarith
  obtain ⟨βF, ηF, τF, xF, yF, zF, βA, ηA, τA, xA, yA, zA, hne, hmem, h0m, hXc, hhc, hmin,
      hzF0, hzF1, hseqF, hzA0, hzA1, hseqA, hrF, hrA⟩ :=
    composite_ball_cor3_joint (C₀ := 10) hHold norm_zero norm_nonneg
      (by simp [g, z₀, hz₀_ne, hz₀_norm])
      (by norm_num : (0 : ℝ) < 1 / 400) (by norm_num) (by norm_num) hlip
  exact ⟨βF, ηF, τF, xF, yF, zF, βA, ηA, τA, xA, yA, zA, hne, hmem, h0m, hXc, hhc,
    not_differentiableAt_norm_zero hz₀_norm, hHold, hmin, hzF0, hzF1, hseqF,
    hzA0, hzA1, hseqA, hrF, hrA⟩

/-- Non-vacuity witness on a genuine weakly smooth (`ν = 1 / 2 ∈ (0, 1)`) composite convex
optimization problem in `EuclideanSpace ℝ (Fin 2)`: closed convex ball `X = Metric.closedBall 0 2`,
unit vector `e₀ = WithLp.toLp 2 ![1, 0]`, rectified fractional-power objective
`f(u) = (2 / 3) * (max 0 ⟪e₀, u⟫_ℝ) ^ (3 / 2)` with gradient
`g(u) = ((max 0 ⟪e₀, u⟫_ℝ) ^ (1 / 2)) • e₀` satisfying `HasSubgradHolder (1 / 2) 1 f g` while
failing `HasLipschitzGrad L f g` for every `L : ℝ`, nonsmooth regularizer `h(u) = ‖u‖`, nontrivial
initial point `z₀ = e₀ ≠ 0`, accuracy `ε = 1 / 10`, momentum `βStar = 1 / 10`, and adaptivity
`α = 1 / 2`, jointly instantiating both fixed-`τ` and adaptive-`τ` uniformly optimal convergence
bounds. -/
theorem holder_weakly_smooth_composite_acfgm_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let X : Set E2 := Metric.closedBall 0 2
    let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    let f : E2 → ℝ := fun u ↦ (2 / 3 : ℝ) * (max 0 ⟪e₀, u⟫_ℝ) ^ (3 / 2 : ℝ)
    let g : E2 → E2 := fun u ↦ ((max 0 ⟪e₀, u⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀
    let h : E2 → ℝ := fun u ↦ ‖u‖
    ∃ (βF ηF τF : ℕ → ℝ) (xF yF zF : ℕ → E2) (βA ηA τA : ℕ → ℝ) (xA yA zA : ℕ → E2),
      e₀ ≠ 0 ∧ e₀ ∈ X ∧ (0 : E2) ∈ X ∧
      Convex ℝ X ∧ ConvexOn ℝ X h ∧
      HasSubgradHolder (1 / 2) 1 f g ∧ (∀ L : ℝ, ¬ TauCeti.HasLipschitzGrad L f g) ∧
      IsMinOn (acfgmCompositeObj f h) X 0 ∧
      zF 0 = e₀ ∧ zF 1 ≠ e₀ ∧ IsACFGMSeq X h g βF ηF τF xF yF zF ∧
      zA 0 = e₀ ∧ zA 1 ≠ e₀ ∧ IsACFGMSeq X h g βA ηA τA xA yA zA ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηF τF xF k) - acfgmCompositeObj f h 0 ≤
          (12 * max ((100 : ℝ) / (4 * (1 - 1 / 10))) 4 / (1 / 10)) *
            ((1 : ℝ) ^ 2 /
              ((1 / 10 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (k : ℝ) ^ (1 + 3 * (1 / 2 : ℝ)))) ^
              (1 / (1 + (1 / 2 : ℝ))) *
            ‖zF 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) ∧
      (∀ k, 1 ≤ k →
        acfgmCompositeObj f h (acfgmAvgIterate ηA τA xA k) - acfgmCompositeObj f h 0 ≤
          (12 * max ((100 : ℝ) / (4 * (1 - 1 / 10))) 4 / ((1 / 2) * (1 / 10))) *
            ((1 : ℝ) ^ 2 /
              ((1 / 10 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (k : ℝ) ^ (1 + 3 * (1 / 2 : ℝ)))) ^
              (1 / (1 + (1 / 2 : ℝ))) *
            ‖zA 0 - 0‖ ^ 2 + (1 / 10 : ℝ) / 2) := by
  intro E2 X e₀ f g h
  have he₀_norm : ‖e₀‖ = 1 := norm_toLp_one_zero
  have hHold : HasSubgradHolder (1 / 2) 1 f g := hasSubgradHolder_half_rectified_inner he₀_norm
  have hf0 : f 0 = 0 := by
    simp [f, inner_zero_right, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left _ _) _)
  have hge₀ : g e₀ = e₀ := by
    dsimp only [g]
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow, max_eq_right zero_le_one, Real.one_rpow,
      one_smul]
  have h10_lb : (1 : ℝ) ≤ (10 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have h10_ub : (10 : ℝ) ^ (1 / 3 : ℝ) ≤ 10 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 10)
  have hinv : ((1 / 100 : ℝ))⁻¹ ≤
      (100 : ℝ) * (1 / (1 / 10 : ℝ)) ^ ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) *
        (1 : ℝ) ^ (2 / (1 + (1 / 2 : ℝ))) := by
    rw [show 1 / (1 / 10 : ℝ) = 10 by norm_num,
      show (1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ)) = 1 / 3 by norm_num, Real.one_rpow, mul_one]
    linarith
  have hlip : ∀ (τ : ℕ → ℝ) (x : ℕ → E2),
      5 * (1 / 100 : ℝ) * holderLocalLip f g τ (1 / 10) x 1 ≤ 2 := fun τ x ↦ by
    have hb := hHold.holderLocalLip_le_rpow_one (by norm_num : (0 : ℝ) < 1 / 10) τ x
    rw [show 1 / (1 / 10 : ℝ) = 10 by norm_num,
      show (1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ)) = 1 / 3 by norm_num,
      Real.one_rpow, mul_one] at hb
    linarith
  obtain ⟨βF, ηF, τF, xF, yF, zF, βA, ηA, τA, xA, yA, zA, hne, hmem, h0m, hXc, hhc, hmin,
      hzF0, hzF1, hseqF, hzA0, hzA1, hseqA, hrF, hrA⟩ :=
    composite_ball_cor3_joint hHold hf0 hf_nn hge₀ (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
      hinv hlip
  exact ⟨βF, ηF, τF, xF, yF, zF, βA, ηA, τA, xA, yA, zA, hne, hmem, h0m, hXc, hhc,
    hHold, not_hasLipschitzGrad_half_rectified_inner he₀_norm, hmin,
    hzF0, hzF1, hseqF, hzA0, hzA1, hseqA, hrF, hrA⟩

end HolderCompositeWitnesses

end Papers.arxiv_2310_10082

end

end
