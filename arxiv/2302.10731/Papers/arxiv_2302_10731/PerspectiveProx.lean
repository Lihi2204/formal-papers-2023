module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Convex.Subdifferential
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Analysis.Convex.PerspectiveRecession

/-!
# Proximal Mapping of the Closure of a Perspective Function

This module formalizes Section 8 ("A proximal mapping of a closure of a perspective function") of
Bauschke, Lal, and Wang, *Real roots of real cubics and optimization* (`arXiv:2302.10731v1`,
`230220.tex`).

On the Hilbert product `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, the closure of the perspective
of `y ↦ ‖y‖ ^ 2 / 2` is
`h(y, η) = ‖y‖ ^ 2 / (2 * η)` for `0 < η`, `0` at `(0, 0)`, and `⊤` elsewhere.
We identify `h` with the Legendre–Fenchel conjugate of the indicator of the parabola epigraph
`{(w, τ) | ‖w‖ ^ 2 / 2 ≤ -τ}` (and with the Fenchel biconjugate of the extended-real perspective
`TauCeti.erealPerspective`), deducing properness, convexity of the real epigraph, and lower
semicontinuity. We then establish the complete closed-form formula for
`TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η))` for every
`γ > 0`, handling `‖y‖ ^ 2 + 2 * γ * η ≤ 0`, `y = 0`, the real Cardano branch `0 ≤ Δ`, and the
trigonometric `casus irreducibilis` branch `Δ < 0`, together with concrete non-vacuity witnesses
for every branch.

## Main declarations

* `Papers.arxiv_2302_10731.perspectiveClosureFun`: the closed perspective functional `h` on
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, with `perspectiveClosureFun_def` and `@[simp]` APIs.
* `Papers.arxiv_2302_10731.parabolaEpigraphSet`,
  `Papers.arxiv_2302_10731.fenchelConjugate_erealIndicator_parabolaEpigraphSet`,
  `Papers.arxiv_2302_10731.perspectiveClosureFun_eq_biconjugate_erealPerspective`: conjugate and
  biconjugate identifications of `perspectiveClosureFun`.
* `Papers.arxiv_2302_10731.isProper_perspectiveClosureFun`,
  `Papers.arxiv_2302_10731.convex_epigraph_perspectiveClosureFun`,
  `Papers.arxiv_2302_10731.lowerSemicontinuous_perspectiveClosureFun`: properness, epigraph
  convexity, and lower semicontinuity.
* `Papers.arxiv_2302_10731.perspectiveCubicParam`,
  `Papers.arxiv_2302_10731.perspectiveCubicRadicand`,
  `Papers.arxiv_2302_10731.perspectiveProxLambda`,
  `Papers.arxiv_2302_10731.perspectiveProx`: cubic parameters, root `λ`, and closed-form
  proximal formula.
* `Papers.arxiv_2302_10731.perspectiveProxLambda_pos`,
  `Papers.arxiv_2302_10731.perspectiveProxLambda_of_zero_of_pos`,
  `Papers.arxiv_2302_10731.depressedCubic_perspectiveProxLambda`,
  `Papers.arxiv_2302_10731.existsUnique_pos_depressedCubic`,
  `Papers.arxiv_2302_10731.perspectiveProxLambda_iff_pos_depressedCubic`: positivity, zero-vector
  specialization, cubic equation, and uniqueness of the positive root `λ` when `y ≠ 0`.
* `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_of_le_zero`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_of_pos_of_zero`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_of_pos_of_nonneg`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_of_pos_of_neg`: exact proximal
  mapping evaluation across all branches.
* `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_witness_le_zero`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_witness_zero_pos`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_witness_nonneg_radicand`,
  `Papers.arxiv_2302_10731.proximalMap_perspectiveClosureFun_witness_neg_radicand`: concrete
  non-vacuity witnesses across all regimes.

## Source correspondence

Read against `230220.tex` (`arXiv:2302.10731v1`, Feb 20, 2023):
* Section `\label{sec:perspective}` (lines 2344–2420): unlabeled Example (lines 2349–2381) and
  equation `\label{e:230106}` (lines 2372–2380).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2302_10731

/-! ### Closure of the quadratic perspective function and conjugate regularity -/

section PerspectiveClosure

/-- The closure of the perspective of `y ↦ ‖y‖ ^ 2 / 2` on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, taking value `‖y‖ ^ 2 / (2 * η)` for `0 < η`, `0` at
`(0, 0)`, and `⊤` elsewhere. -/
noncomputable def perspectiveClosureFun (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EReal :=
  if 0 < (WithLp.ofLp p).2 then
    ((‖(WithLp.ofLp p).1‖ ^ 2 / (2 * (WithLp.ofLp p).2) : ℝ) : EReal)
  else if (WithLp.ofLp p).1 = 0 ∧ (WithLp.ofLp p).2 = 0 then (0 : EReal) else ⊤

/-- Definitional expansion of `perspectiveClosureFun`. -/
theorem perspectiveClosureFun_def (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    perspectiveClosureFun n p =
      if 0 < (WithLp.ofLp p).2 then
        ((‖(WithLp.ofLp p).1‖ ^ 2 / (2 * (WithLp.ofLp p).2) : ℝ) : EReal)
      else if (WithLp.ofLp p).1 = 0 ∧ (WithLp.ofLp p).2 = 0 then (0 : EReal) else ⊤ := rfl

/-- Evaluation of `perspectiveClosureFun` on the open upper half-space `0 < η`. -/
@[simp, grind =]
theorem perspectiveClosureFun_of_pos {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hη : 0 < η) :
    perspectiveClosureFun n (WithLp.toLp 2 (y, η)) = ((‖y‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
  rw [perspectiveClosureFun_def, WithLp.ofLp_toLp, ite_eq_left hη]

/-- At the origin `0`, `perspectiveClosureFun` vanishes. -/
@[simp, grind =]
theorem perspectiveClosureFun_zero (n : ℕ) :
    perspectiveClosureFun n 0 = 0 := by
  rw [perspectiveClosureFun_def]
  simp

/-- At `WithLp.toLp 2 (0, 0)`, `perspectiveClosureFun` vanishes. -/
@[simp, grind =]
theorem perspectiveClosureFun_toLp_zero (n : ℕ) :
    perspectiveClosureFun n (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))) = 0 := by
  rw [perspectiveClosureFun_def]
  simp

/-- Outside `0 < η` and away from `(0, 0)`, `perspectiveClosureFun` evaluates to `⊤`. -/
@[simp, grind =]
theorem perspectiveClosureFun_of_nonpos_of_ne {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hη : η ≤ 0) (hne : y ≠ 0 ∨ η ≠ 0) :
    perspectiveClosureFun n (WithLp.toLp 2 (y, η)) = ⊤ := by
  rw [perspectiveClosureFun_def, WithLp.ofLp_toLp, ite_eq_right (not_lt.2 hη)]
  exact ite_eq_right (not_and_or.2 hne)

/-- `perspectiveClosureFun` never takes the value `⊥`. -/
theorem perspectiveClosureFun_ne_bot (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    perspectiveClosureFun n p ≠ ⊥ := by
  rw [perspectiveClosureFun_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact EReal.zero_ne_bot
  · exact top_ne_bot

/-- `perspectiveClosureFun` is everywhere nonnegative on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
theorem perspectiveClosureFun_nonneg (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    0 ≤ perspectiveClosureFun n p := by
  rw [perspectiveClosureFun_def]
  split_ifs with hη
  · exact EReal.coe_nonneg.2 (by positivity)
  · exact le_rfl
  · exact le_top

/-- `perspectiveClosureFun` lies pointwise below the extended-real perspective of
`y ↦ ‖y‖ ^ 2 / 2`. -/
theorem perspectiveClosureFun_le_erealPerspective (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    perspectiveClosureFun n (WithLp.toLp 2 p) ≤
      TauCeti.erealPerspective (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
        p := by
  rcases p with ⟨y, η⟩
  by_cases hη : 0 < η
  · rw [perspectiveClosureFun_of_pos hη, TauCeti.erealPerspective_of_pos _ hη, ← EReal.coe_mul,
      EReal.coe_le_coe_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hη).le, mul_pow]
    apply le_of_eq
    field_simp [hη.ne']
  · rw [TauCeti.erealPerspective_of_nonpos _ (not_lt.1 hη)]
    exact le_top

/-- On the open upper half-space `0 < p.2`, `perspectiveClosureFun` agrees with `erealPerspective`
of `y ↦ ‖y‖ ^ 2 / 2`. -/
theorem perspectiveClosureFun_of_pos_eq_erealPerspective {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : 0 < p.2) :
    perspectiveClosureFun n (WithLp.toLp 2 p) =
      TauCeti.erealPerspective (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
        p := by
  rcases p with ⟨y, η⟩
  change 0 < η at hp
  rw [perspectiveClosureFun_of_pos hp, TauCeti.erealPerspective_of_pos _ hp, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hp).le, mul_pow]
  field_simp [hp.ne']

/-- The closed convex parabola-epigraph region `{(w, τ) | ‖w‖ ^ 2 / 2 ≤ -τ}` in
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
def parabolaEpigraphSet (n : ℕ) : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
  {q | ‖(WithLp.ofLp q).1‖ ^ 2 / 2 ≤ -(WithLp.ofLp q).2}

/-- Definitional characterization of `parabolaEpigraphSet`. -/
theorem parabolaEpigraphSet_def (n : ℕ) :
    parabolaEpigraphSet n = {q | ‖(WithLp.ofLp q).1‖ ^ 2 / 2 ≤ -(WithLp.ofLp q).2} := rfl

/-- Membership characterization for `parabolaEpigraphSet`. -/
@[simp, grind =]
theorem mem_parabolaEpigraphSet_iff {n : ℕ} {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} :
    q ∈ parabolaEpigraphSet n ↔ ‖(WithLp.ofLp q).1‖ ^ 2 / 2 ≤ -(WithLp.ofLp q).2 := Iff.rfl

private lemma withLp_inner_eq {n : ℕ}
    (q p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ⟪q, p⟫ = ⟪(WithLp.ofLp q).1, (WithLp.ofLp p).1⟫ + (WithLp.ofLp q).2 * (WithLp.ofLp p).2 := by
  rw [WithLp.prod_inner_apply, Real.inner_apply]

private lemma innerₗ_withLp_eq_prodPairing (n : ℕ)
    (q p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) q p =
      TauCeti.prodPairing (innerₗ (EuclideanSpace ℝ (Fin n))) (WithLp.ofLp q) (WithLp.ofLp p) := by
  rw [innerₗ_apply_apply, withLp_inner_eq, TauCeti.prodPairing_apply, innerₗ_apply_apply]

/-- The Legendre–Fenchel conjugate of `y ↦ ‖y‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin n)` is
`w ↦ ‖w‖ ^ 2 / 2`. -/
theorem fenchelConjugate_half_norm_sq (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) w =
      ((‖w‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖y - w‖ ^ 2 / 2 := by positivity
    rw [norm_sub_sq_real] at hsq
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) w w
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub] at hsub
    have hhalf : ‖w‖ ^ 2 - ‖w‖ ^ 2 / 2 = ‖w‖ ^ 2 / 2 := by ring
    rwa [hhalf] at hsub

/-- Maréchal's perspective conjugate applied to `y ↦ ‖y‖ ^ 2 / 2` identifies the Fenchel
conjugate of `erealPerspective` with the indicator of `parabolaEpigraphSet n`. -/
theorem fenchelConjugate_erealPerspective_half_norm_sq (n : ℕ)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
        (fun p ↦ TauCeti.erealPerspective
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (WithLp.ofLp p)) q =
      TauCeti.erealIndicator (parabolaEpigraphSet n) q := by
  let H := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EReal :=
    TauCeti.erealPerspective (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
  have hprod : TauCeti.fenchelConjugate (innerₗ H) (fun p : H ↦ g (WithLp.ofLp p)) q =
      TauCeti.fenchelConjugate (TauCeti.prodPairing (innerₗ (EuclideanSpace ℝ (Fin n)))) g
        (WithLp.ofLp q) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun p ↦ ?_)
      (TauCeti.fenchelConjugate_le _ fun r ↦ ?_)
    · rw [innerₗ_withLp_eq_prodPairing]
      exact TauCeti.sub_le_fenchelConjugate _ g (WithLp.ofLp p) (WithLp.ofLp q)
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun p : H ↦ g (WithLp.ofLp p))
        (WithLp.toLp 2 r) q
      rw [innerₗ_withLp_eq_prodPairing, WithLp.ofLp_toLp] at hsub
      exact hsub
  have hg : TauCeti.fenchelConjugate (TauCeti.prodPairing (innerₗ (EuclideanSpace ℝ (Fin n)))) g
      (WithLp.ofLp q) =
      TauCeti.erealIndicator
        {r : EuclideanSpace ℝ (Fin n) × ℝ |
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) r.1 ≤ (-r.2 : ℝ)} (WithLp.ofLp q) :=
    TauCeti.fenchelConjugate_erealPerspective (innerₗ (EuclideanSpace ℝ (Fin n)))
      TauCeti.isProper_half_norm_sq (WithLp.ofLp q)
  rw [hprod, hg]
  by_cases hq : q ∈ parabolaEpigraphSet n
  · have hmem : (WithLp.ofLp q) ∈ {r : EuclideanSpace ℝ (Fin n) × ℝ |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) r.1 ≤ (-r.2 : ℝ)} := by
      rw [Set.mem_ofPred_eq, fenchelConjugate_half_norm_sq, EReal.coe_le_coe_iff]
      exact mem_parabolaEpigraphSet_iff.1 hq
    rw [TauCeti.erealIndicator_of_mem hmem, TauCeti.erealIndicator_of_mem hq]
  · have hnot : (WithLp.ofLp q) ∉ {r : EuclideanSpace ℝ (Fin n) × ℝ |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) r.1 ≤ (-r.2 : ℝ)} := by
      rw [Set.mem_ofPred_eq, fenchelConjugate_half_norm_sq, EReal.coe_le_coe_iff]
      exact hq
    rw [TauCeti.erealIndicator_of_notMem hnot, TauCeti.erealIndicator_of_notMem hq]

/-- `perspectiveClosureFun n` coincides everywhere with the Legendre–Fenchel conjugate of the
indicator of `parabolaEpigraphSet n`. -/
theorem fenchelConjugate_erealIndicator_parabolaEpigraphSet (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
        (TauCeti.erealIndicator (parabolaEpigraphSet n)) p =
      perspectiveClosureFun n p := by
  classical
  let H := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let y := (WithLp.ofLp p).1
  let η := (WithLp.ofLp p).2
  have hterm_mem {q : H} (hq : q ∈ parabolaEpigraphSet n) :
      ((innerₗ H q p : ℝ) : EReal) - TauCeti.erealIndicator (parabolaEpigraphSet n) q =
        ((⟪(WithLp.ofLp q).1, y⟫ + (WithLp.ofLp q).2 * η : ℝ) : EReal) := by
    rw [TauCeti.erealIndicator_of_mem hq, sub_zero, innerₗ_apply_apply, withLp_inner_eq]
  have hterm_notMem {q : H} (hq : q ∉ parabolaEpigraphSet n) :
      ((innerₗ H q p : ℝ) : EReal) - TauCeti.erealIndicator (parabolaEpigraphSet n) q = ⊥ := by
    rw [TauCeti.erealIndicator_of_notMem hq, EReal.sub_top]
  by_cases hη : 0 < η
  · have hp_eq : perspectiveClosureFun n p = ((‖y‖ ^ 2 / (2 * η) : ℝ) : EReal) := by
      rw [perspectiveClosureFun_def, ite_eq_left hη]
    rw [hp_eq]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun q ↦ ?_) ?_
    · by_cases hq : q ∈ parabolaEpigraphSet n
      · rw [hterm_mem hq, EReal.coe_le_coe_iff]
        have hq' : ‖(WithLp.ofLp q).1‖ ^ 2 / 2 ≤ -(WithLp.ofLp q).2 :=
          mem_parabolaEpigraphSet_iff.1 hq
        have hτ : (WithLp.ofLp q).2 * η ≤ -(‖(WithLp.ofLp q).1‖ ^ 2 / 2) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη.le
        have hsq : 0 ≤ (η / 2) * ‖(WithLp.ofLp q).1 - η⁻¹ • y‖ ^ 2 := by positivity
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
          (inv_pos.2 hη).le, mul_pow] at hsq
        have hcalc : (η / 2) * (‖(WithLp.ofLp q).1‖ ^ 2 - 2 * (η⁻¹ * ⟪(WithLp.ofLp q).1, y⟫) +
            (η⁻¹) ^ 2 * ‖y‖ ^ 2) =
            ‖y‖ ^ 2 / (2 * η) - (⟪(WithLp.ofLp q).1, y⟫ - (‖(WithLp.ofLp q).1‖ ^ 2 / 2) * η) := by
          field_simp [hη.ne']
          ring
        linarith
      · rw [hterm_notMem hq]
        exact bot_le
    · let w₀ := η⁻¹ • y
      let q₀ : H := WithLp.toLp 2 (w₀, -(‖w₀‖ ^ 2 / 2))
      have hq₀ : q₀ ∈ parabolaEpigraphSet n := by
        rw [mem_parabolaEpigraphSet_iff, WithLp.ofLp_toLp]
        simp
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
        (TauCeti.erealIndicator (parabolaEpigraphSet n)) q₀ p
      rw [hterm_mem hq₀] at hsub
      refine le_trans (le_of_eq ?_) hsub
      rw [EReal.coe_eq_coe_iff, WithLp.ofLp_toLp]
      simp only [w₀, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 hη).le, mul_pow]
      field_simp [hη.ne']
      ring
  · by_cases hzero : y = 0 ∧ η = 0
    · have hp_eq : perspectiveClosureFun n p = 0 := by
        rw [perspectiveClosureFun_def, ite_eq_right hη, ite_eq_left hzero]
      have hy0 : y = 0 := hzero.1
      have hη0 : η = 0 := hzero.2
      rw [hp_eq]
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun q ↦ ?_) ?_
      · by_cases hq : q ∈ parabolaEpigraphSet n
        · rw [hterm_mem hq, hy0, hη0, inner_zero_right, mul_zero, add_zero, EReal.coe_zero]
        · rw [hterm_notMem hq]
          exact bot_le
      · have h0_mem : (0 : H) ∈ parabolaEpigraphSet n := by
          rw [mem_parabolaEpigraphSet_iff]
          simp
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
          (TauCeti.erealIndicator (parabolaEpigraphSet n)) 0 p
        rw [hterm_mem h0_mem] at hsub
        have h0 :
            ((⟪(WithLp.ofLp (0 : H)).1, y⟫ + (WithLp.ofLp (0 : H)).2 * η : ℝ) : EReal) = 0 := by
          simp [hy0, hη0]
        rwa [h0] at hsub
    · have hp_eq : perspectiveClosureFun n p = ⊤ := by
        rw [perspectiveClosureFun_def, ite_eq_right hη, ite_eq_right hzero]
      rw [hp_eq]
      refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
      rcases lt_or_eq_of_le (not_lt.1 hη) with hη_neg | hη_zero
      · let t : ℝ := max 0 ((r + 1) / (-η))
        have ht_nonneg : 0 ≤ t := le_max_left _ _
        let q : H := WithLp.toLp 2 (0, -t)
        have hq : q ∈ parabolaEpigraphSet n := by
          rw [mem_parabolaEpigraphSet_iff, WithLp.ofLp_toLp]
          simpa using ht_nonneg
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
          (TauCeti.erealIndicator (parabolaEpigraphSet n)) q p
        rw [hterm_mem hq, WithLp.ofLp_toLp] at hsub
        refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
        have hneg : 0 < -η := by linarith
        have hmul : r + 1 ≤ t * -η := by
          have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 ((r + 1) / (-η))) hneg.le
          rw [div_mul_cancel₀ _ hneg.ne'] at h1
          exact h1
        simp only [inner_zero_left, zero_add, neg_mul]
        linarith
      · have hy_ne : y ≠ 0 := fun hy ↦ hzero ⟨hy, hη_zero⟩
        have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy_ne)
        let t : ℝ := (r + 1) / ‖y‖ ^ 2
        let q : H := WithLp.toLp 2 (t • y, -(‖t • y‖ ^ 2 / 2))
        have hq : q ∈ parabolaEpigraphSet n := by
          rw [mem_parabolaEpigraphSet_iff, WithLp.ofLp_toLp]
          simp
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
          (TauCeti.erealIndicator (parabolaEpigraphSet n)) q p
        rw [hterm_mem hq, WithLp.ofLp_toLp] at hsub
        refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
        simp only [hη_zero, mul_zero, add_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
          t, div_mul_cancel₀ _ hy_sq.ne']
        linarith

/-- `perspectiveClosureFun n` is the Fenchel biconjugate (closed convex hull) of the perspective of
`y ↦ ‖y‖ ^ 2 / 2`. -/
theorem perspectiveClosureFun_eq_biconjugate_erealPerspective (n : ℕ) :
    perspectiveClosureFun n =
      TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
        (TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
          (fun p ↦ TauCeti.erealPerspective
            (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
            (WithLp.ofLp p))) := by
  ext p
  rw [show TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
      (fun p ↦ TauCeti.erealPerspective
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (WithLp.ofLp p)) =
      TauCeti.erealIndicator (parabolaEpigraphSet n) from
      funext (fenchelConjugate_erealPerspective_half_norm_sq n)]
  exact (fenchelConjugate_erealIndicator_parabolaEpigraphSet n p).symm

/-- `perspectiveClosureFun n` is proper on `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
theorem isProper_perspectiveClosureFun (n : ℕ) :
    TauCeti.IsProper (perspectiveClosureFun n) :=
  TauCeti.isProper_iff.2 ⟨perspectiveClosureFun_ne_bot n, 0, by simp⟩

/-- The real epigraph of `perspectiveClosureFun n` is convex. -/
theorem convex_epigraph_perspectiveClosureFun (n : ℕ) :
    Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ |
      perspectiveClosureFun n q.1 ≤ (q.2 : EReal)} := by
  have hfun : perspectiveClosureFun n =
      TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
        (TauCeti.erealIndicator (parabolaEpigraphSet n)) :=
    (funext (fenchelConjugate_erealIndicator_parabolaEpigraphSet n)).symm
  rw [hfun]
  exact TauCeti.convex_epigraph_fenchelConjugate _ _

/-- `perspectiveClosureFun n` is lower semicontinuous on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
theorem lowerSemicontinuous_perspectiveClosureFun (n : ℕ) :
    LowerSemicontinuous (perspectiveClosureFun n) := by
  have hfun : perspectiveClosureFun n =
      TauCeti.fenchelConjugate (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
        (TauCeti.erealIndicator (parabolaEpigraphSet n)) :=
    (funext (fenchelConjugate_erealIndicator_parabolaEpigraphSet n)).symm
  rw [hfun]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

end PerspectiveClosure

/-! ### Cubic parameters and closed-form proximal mapping formula -/

section ProximalFormula

/-- The depressed-cubic linear coefficient `p = 2 * (η + γ) / γ` in the perspective proximal
mapping formula. -/
noncomputable def perspectiveCubicParam (γ η : ℝ) : ℝ :=
  2 * (η + γ) / γ

/-- Definitional expansion of `perspectiveCubicParam`. -/
theorem perspectiveCubicParam_def (γ η : ℝ) :
    perspectiveCubicParam γ η = 2 * (η + γ) / γ := rfl

/-- The Cardano radicand `Δ = (p / 3) ^ 3 + (‖y‖ / γ) ^ 2` for the depressed cubic in the
perspective proximal mapping formula. -/
noncomputable def perspectiveCubicRadicand {n : ℕ} (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) : ℝ :=
  (perspectiveCubicParam γ η / 3) ^ 3 + (‖y‖ / γ) ^ 2

/-- Definitional expansion of `perspectiveCubicRadicand`. -/
theorem perspectiveCubicRadicand_def {n : ℕ} (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    perspectiveCubicRadicand γ y η = (perspectiveCubicParam γ η / 3) ^ 3 + (‖y‖ / γ) ^ 2 := rfl

/-- Identification of `perspectiveCubicRadicand γ y η` with `Real.depressedCubicRadicand` for
`p = 2 * (η + γ) / γ` and `q = -2 * ‖y‖ / γ`. -/
theorem perspectiveCubicRadicand_eq_depressedCubicRadicand {n : ℕ} (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    perspectiveCubicRadicand γ y η =
      Real.depressedCubicRadicand (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ) := by
  rw [perspectiveCubicRadicand_def, Real.depressedCubicRadicand_def]
  ring

/-- The auxiliary cubic root `λ` in the closed-form proximal mapping of `perspectiveClosureFun`,
given by Cardano's formula when `0 ≤ Δ` and the trigonometric Viète formula when `Δ < 0`. -/
noncomputable def perspectiveProxLambda {n : ℕ} (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) : ℝ :=
  let p := perspectiveCubicParam γ η
  let Δ := perspectiveCubicRadicand γ y η
  if 0 ≤ Δ then
    Real.signedCbrt (‖y‖ / γ + √Δ) + Real.signedCbrt (‖y‖ / γ - √Δ)
  else
    2 * (-p / 3) ^ ((1 : ℝ) / 2) *
      Real.cos (((1 : ℝ) / 3) * Real.arccos ((‖y‖ / γ) / ((-p / 3) ^ ((3 : ℝ) / 2))))

/-- Definitional expansion of `perspectiveProxLambda`. -/
theorem perspectiveProxLambda_def {n : ℕ} (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    perspectiveProxLambda γ y η =
      if 0 ≤ perspectiveCubicRadicand γ y η then
        Real.signedCbrt (‖y‖ / γ + √(perspectiveCubicRadicand γ y η)) +
          Real.signedCbrt (‖y‖ / γ - √(perspectiveCubicRadicand γ y η))
      else
        2 * (-perspectiveCubicParam γ η / 3) ^ ((1 : ℝ) / 2) *
          Real.cos (((1 : ℝ) / 3) *
            Real.arccos ((‖y‖ / γ) / ((-perspectiveCubicParam γ η / 3) ^ ((3 : ℝ) / 2)))) := rfl

/-- Evaluation of `perspectiveProxLambda` in the non-negative radicand regime `0 ≤ Δ`. -/
@[simp, grind =]
theorem perspectiveProxLambda_of_nonneg {n : ℕ} {γ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hΔ : 0 ≤ perspectiveCubicRadicand γ y η) :
    perspectiveProxLambda γ y η =
      Real.signedCbrt (‖y‖ / γ + √(perspectiveCubicRadicand γ y η)) +
        Real.signedCbrt (‖y‖ / γ - √(perspectiveCubicRadicand γ y η)) := by
  rw [perspectiveProxLambda_def, ite_eq_left hΔ]

/-- Evaluation of `perspectiveProxLambda` in the negative radicand regime `Δ < 0`. -/
@[simp, grind =]
theorem perspectiveProxLambda_of_neg {n : ℕ} {γ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hΔ : perspectiveCubicRadicand γ y η < 0) :
    perspectiveProxLambda γ y η =
      2 * (-perspectiveCubicParam γ η / 3) ^ ((1 : ℝ) / 2) *
        Real.cos (((1 : ℝ) / 3) *
          Real.arccos ((‖y‖ / γ) / ((-perspectiveCubicParam γ η / 3) ^ ((3 : ℝ) / 2)))) := by
  rw [perspectiveProxLambda_def, ite_eq_right (not_le.2 hΔ)]

/-- In the non-negative radicand regime `0 ≤ Δ`, `perspectiveProxLambda` equals
`Real.cardanoRoot (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ)`. -/
theorem perspectiveProxLambda_eq_cardanoRoot_of_nonneg {n : ℕ} {γ : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hΔ : 0 ≤ perspectiveCubicRadicand γ y η) :
    perspectiveProxLambda γ y η =
      Real.cardanoRoot (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ) := by
  rw [perspectiveProxLambda_of_nonneg hΔ, Real.cardanoRoot_def,
    ← perspectiveCubicRadicand_eq_depressedCubicRadicand]
  have hq : -(-2 * ‖y‖ / γ) / 2 = ‖y‖ / γ := by ring
  rw [hq]

/-- When `y = 0` and `0 < η` (with `0 < γ`), `perspectiveProxLambda γ 0 η = 0`. -/
@[simp, grind =]
theorem perspectiveProxLambda_zero_left {n : ℕ} {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    perspectiveProxLambda γ (0 : EuclideanSpace ℝ (Fin n)) η = 0 := by
  have hp : 0 < perspectiveCubicParam γ η := by
    rw [perspectiveCubicParam_def]
    positivity
  have hΔ : 0 ≤ perspectiveCubicRadicand γ (0 : EuclideanSpace ℝ (Fin n)) η := by
    rw [perspectiveCubicRadicand_def, norm_zero, zero_div]
    positivity
  rw [perspectiveProxLambda_eq_cardanoRoot_of_nonneg hΔ, norm_zero, mul_zero, zero_div,
    Real.cardanoRoot_eq_zero_of_q_eq_zero hp.le]

/-- When `0 < γ`, `y = 0`, and `0 < ‖y‖ ^ 2 + 2 * γ * η`, we have `0 < η`, positive cubic
parameter `p > 0`, positive radicand `Δ > 0`, and `perspectiveProxLambda γ y η = 0`. -/
theorem perspectiveProxLambda_of_zero_of_pos {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y = 0) {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η) :
    0 < η ∧ 0 < perspectiveCubicParam γ η ∧ 0 < perspectiveCubicRadicand γ y η ∧
      perspectiveProxLambda γ y η = 0 := by
  subst hy
  have hη : 0 < η := by
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hpos
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * γ)).1 hpos
  have hp : 0 < perspectiveCubicParam γ η := by
    rw [perspectiveCubicParam_def]
    positivity
  have hΔ : 0 < perspectiveCubicRadicand γ (0 : EuclideanSpace ℝ (Fin n)) η := by
    rw [perspectiveCubicRadicand_def, norm_zero, zero_div, zero_pow two_ne_zero, add_zero]
    positivity
  exact ⟨hη, hp, hΔ, perspectiveProxLambda_zero_left hγ hη⟩

private lemma perspectiveProxLambda_neg_aux {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) {η : ℝ}
    (hΔ : perspectiveCubicRadicand γ y η < 0) :
    let p := perspectiveCubicParam γ η
    let a := (-p / 3) ^ ((1 : ℝ) / 2)
    let c := (‖y‖ / γ) / ((-p / 3) ^ ((3 : ℝ) / 2))
    0 < a ∧ a ^ 2 = -p / 3 ∧ (-p / 3) ^ ((3 : ℝ) / 2) = a ^ 3 ∧ 0 < c ∧ c < 1 := by
  have hr : 0 < ‖y‖ / γ := div_pos (norm_pos_iff.2 hy) hγ
  have hΔ' := hΔ
  rw [perspectiveCubicRadicand_def] at hΔ'
  set p := perspectiveCubicParam γ η
  have hp3_neg : p / 3 < 0 := by
    by_contra hp3_nonneg
    push Not at hp3_nonneg
    have h1 : 0 ≤ (p / 3) ^ 3 := pow_nonneg hp3_nonneg 3
    have h2 : 0 ≤ (‖y‖ / γ) ^ 2 := sq_nonneg _
    linarith
  have hp_pos : 0 < -p / 3 := by linarith
  set a : ℝ := (-p / 3) ^ ((1 : ℝ) / 2)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hp_pos _
  have ha3_eq : (-p / 3) ^ ((3 : ℝ) / 2) = a ^ 3 := by
    simp only [a]
    rw [← Real.rpow_natCast ((-p / 3) ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have ha2_eq : a ^ 2 = -p / 3 := by
    simp only [a]
    rw [← Real.rpow_natCast ((-p / 3) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hsq_lt : (‖y‖ / γ) ^ 2 < (a ^ 3) ^ 2 := by
    have ha6 : (a ^ 3) ^ 2 = -(p / 3) ^ 3 := by
      calc
        (a ^ 3) ^ 2 = (a ^ 2) ^ 3 := by ring
        _ = (-p / 3) ^ 3 := by rw [ha2_eq]
        _ = -(p / 3) ^ 3 := by ring
    linarith
  have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
  have hr_lt : ‖y‖ / γ < a ^ 3 := by nlinarith
  refine ⟨ha_pos, ha2_eq, ha3_eq, ?_, ?_⟩
  · rw [ha3_eq]
    exact div_pos hr ha3_pos
  · rw [ha3_eq]
    exact (div_lt_one ha3_pos).2 hr_lt

/-- For `0 < γ` and `y ≠ 0`, `perspectiveProxLambda γ y η` is strictly positive. -/
theorem perspectiveProxLambda_pos {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (η : ℝ) :
    0 < perspectiveProxLambda γ y η := by
  have hr : 0 < ‖y‖ / γ := div_pos (norm_pos_iff.2 hy) hγ
  by_cases hΔ : 0 ≤ perspectiveCubicRadicand γ y η
  · rw [perspectiveProxLambda_of_nonneg hΔ]
    have hlt : √(perspectiveCubicRadicand γ y η) - ‖y‖ / γ <
        ‖y‖ / γ + √(perspectiveCubicRadicand γ y η) := by linarith
    have hcbrt := Real.strictMono_signedCbrt hlt
    have hneg : √(perspectiveCubicRadicand γ y η) - ‖y‖ / γ =
        -(‖y‖ / γ - √(perspectiveCubicRadicand γ y η)) := by ring
    rw [hneg, Real.signedCbrt_neg] at hcbrt
    linarith
  · push Not at hΔ
    rw [perspectiveProxLambda_of_neg hΔ]
    obtain ⟨ha_pos, -, -, hc_pos, hc_lt_one⟩ := perspectiveProxLambda_neg_aux hγ hy hΔ
    set p := perspectiveCubicParam γ η
    set c : ℝ := (‖y‖ / γ) / (-p / 3) ^ ((3 : ℝ) / 2)
    have hθ_pos : 0 < Real.arccos c := Real.arccos_pos.2 hc_lt_one
    have hθ_lt : Real.arccos c < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hc_pos
    have hcos_pos : 0 < Real.cos (((1 : ℝ) / 3) * Real.arccos c) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    positivity

/-- For `0 < γ` and `y ≠ 0`, `perspectiveProxLambda γ y η` satisfies the depressed cubic equation
`λ ^ 3 + (2 * (η + γ) / γ) * λ - 2 * ‖y‖ / γ = 0`. -/
theorem depressedCubic_perspectiveProxLambda {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (η : ℝ) :
    Real.depressedCubic (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ)
      (perspectiveProxLambda γ y η) = 0 := by
  by_cases hΔ : 0 ≤ perspectiveCubicRadicand γ y η
  · rw [perspectiveProxLambda_eq_cardanoRoot_of_nonneg hΔ]
    have hdisc :
        Real.depressedCubicDiscriminant (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ) ≤ 0 := by
      rw [← Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos,
        ← perspectiveCubicRadicand_eq_depressedCubicRadicand]
      exact hΔ
    exact Real.depressedCubic_cardanoRoot hdisc
  · push Not at hΔ
    rw [perspectiveProxLambda_of_neg hΔ, Real.depressedCubic_def]
    obtain ⟨ha_pos, ha2_eq, ha3_eq, hc_pos, hc_lt_one⟩ :=
      perspectiveProxLambda_neg_aux hγ hy hΔ
    set p := perspectiveCubicParam γ η
    set a : ℝ := (-p / 3) ^ ((1 : ℝ) / 2)
    set c : ℝ := (‖y‖ / γ) / (-p / 3) ^ ((3 : ℝ) / 2)
    have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
    set θ : ℝ := Real.arccos c
    have hcos_arccos : Real.cos θ = c := Real.cos_arccos (by linarith) hc_lt_one.le
    have htriple : 4 * Real.cos (((1 : ℝ) / 3) * θ) ^ 3 - 3 * Real.cos (((1 : ℝ) / 3) * θ) =
        c := by
      have h3 : 3 * (((1 : ℝ) / 3) * θ) = θ := by ring
      rw [← Real.cos_three_mul, h3, hcos_arccos]
    have hp_eq : p = -3 * a ^ 2 := by linarith [ha2_eq]
    have hc_eq : a ^ 3 * c = ‖y‖ / γ := by
      simp only [c]
      rw [ha3_eq, mul_div_cancel₀ _ ha3_pos.ne']
    set u : ℝ := Real.cos (((1 : ℝ) / 3) * θ)
    change (2 * a * u) ^ 3 + p * (2 * a * u) + -2 * ‖y‖ / γ = 0
    calc
      (2 * a * u) ^ 3 + p * (2 * a * u) + -2 * ‖y‖ / γ
          = (2 * a * u) ^ 3 + (-3 * a ^ 2) * (2 * a * u) + -2 * ‖y‖ / γ := by rw [hp_eq]
      _ = 2 * a ^ 3 * (4 * u ^ 3 - 3 * u) - 2 * (‖y‖ / γ) := by ring
      _ = 2 * (a ^ 3 * c) - 2 * (‖y‖ / γ) := by rw [htriple]; ring
      _ = 0 := by rw [hc_eq, sub_self]

/-- Uniqueness of the positive root of `x ^ 3 + p * x - 2 * r = 0` for `0 < r` and arbitrary
`p : ℝ`. -/
theorem existsUnique_pos_depressedCubic (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃! x : ℝ, 0 < x ∧ Real.depressedCubic p (-2 * r) x = 0 := by
  have hpos : ∃ x : ℝ, 0 < x ∧ Real.depressedCubic p (-2 * r) x = 0 := by
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have hnorm : ‖y₀‖ = 0 := by rw [h, norm_zero]
      rw [PiLp.norm_single, Real.norm_of_nonneg hr.le] at hnorm
      exact hr.ne' hnorm
    let γ : ℝ := 1
    let η : ℝ := p / 2 - 1
    have hp_eq : perspectiveCubicParam γ η = p := by
      rw [perspectiveCubicParam_def]
      simp only [γ, η]
      ring
    have hr_eq : ‖y₀‖ = r := by
      simp only [y₀, PiLp.norm_single, Real.norm_of_nonneg hr.le]
    refine ⟨perspectiveProxLambda γ y₀ η, perspectiveProxLambda_pos zero_lt_one hy₀ η, ?_⟩
    simpa only [hp_eq, hr_eq, γ, div_one] using
      depressedCubic_perspectiveProxLambda zero_lt_one hy₀ η
  obtain ⟨x₀, hx₀_pos, hx₀_root⟩ := hpos
  refine ⟨x₀, ⟨hx₀_pos, hx₀_root⟩, fun x ⟨hx_pos, hx_root⟩ ↦ ?_⟩
  by_contra hne
  rw [Real.depressedCubic_def] at hx_root hx₀_root
  have hdiff : (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 + p) = 0 := by
    calc
      (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 + p)
          = (x ^ 3 + p * x + -2 * r) - (x₀ ^ 3 + p * x₀ + -2 * r) := by ring
      _ = 0 := by rw [hx_root, hx₀_root, sub_self]
  have hp_neg : p = -(x ^ 2 + x * x₀ + x₀ ^ 2) := by
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.2 hne)
    linarith
  have hneg : x * x₀ * (x + x₀) = -2 * r := by
    have h1 := hx_root
    rw [hp_neg] at h1
    linarith
  have hprod_pos : 0 < x * x₀ * (x + x₀) :=
    mul_pos (mul_pos hx_pos hx₀_pos) (add_pos hx_pos hx₀_pos)
  linarith

/-- Any positive root of the depressed cubic `x ^ 3 + (2 * (η + γ) / γ) * x - 2 * ‖y‖ / γ = 0`
coincides with `perspectiveProxLambda γ y η` when `0 < γ` and `y ≠ 0`. -/
theorem perspectiveProxLambda_eq_of_pos_of_depressedCubic {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (η x : ℝ) (hx : 0 < x)
    (hroot : Real.depressedCubic (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ) x = 0) :
    perspectiveProxLambda γ y η = x := by
  have hr : 0 < ‖y‖ / γ := div_pos (norm_pos_iff.2 hy) hγ
  have huniq := existsUnique_pos_depressedCubic (perspectiveCubicParam γ η) hr
  have hq : -2 * (‖y‖ / γ) = -2 * ‖y‖ / γ := by ring
  rw [hq] at huniq
  have h1 := huniq.unique ⟨perspectiveProxLambda_pos hγ hy η,
    depressedCubic_perspectiveProxLambda hγ hy η⟩ ⟨hx, hroot⟩
  exact h1

/-- Equivalence characterization: for `0 < γ` and `y ≠ 0`, `x` is a positive root of
`x ^ 3 + (2 * (η + γ) / γ) * x - 2 * ‖y‖ / γ = 0` if and only if
`x = perspectiveProxLambda γ y η`. -/
theorem perspectiveProxLambda_iff_pos_depressedCubic {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (η x : ℝ) :
    (0 < x ∧ Real.depressedCubic (perspectiveCubicParam γ η) (-2 * ‖y‖ / γ) x = 0) ↔
      x = perspectiveProxLambda γ y η :=
  ⟨fun ⟨hx, hroot⟩ ↦ (perspectiveProxLambda_eq_of_pos_of_depressedCubic hγ hy η x hx hroot).symm,
    fun h ↦ h ▸ ⟨perspectiveProxLambda_pos hγ hy η,
      depressedCubic_perspectiveProxLambda hγ hy η⟩⟩

/-- Closed-form proximal mapping expression for `perspectiveClosureFun` when `0 < γ`. -/
noncomputable def perspectiveProx {n : ℕ} (γ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let y := (WithLp.ofLp p).1
  let η := (WithLp.ofLp p).2
  if ‖y‖ ^ 2 + 2 * γ * η ≤ 0 then 0
  else
    let lam := perspectiveProxLambda γ y η
    WithLp.toLp 2 ((1 - γ * lam / ‖y‖) • y, η + γ * lam ^ 2 / 2)

/-- Definitional expansion of `perspectiveProx`. -/
theorem perspectiveProx_def {n : ℕ} (γ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    perspectiveProx γ p =
      if ‖(WithLp.ofLp p).1‖ ^ 2 + 2 * γ * (WithLp.ofLp p).2 ≤ 0 then 0
      else
        let lam := perspectiveProxLambda γ (WithLp.ofLp p).1 (WithLp.ofLp p).2
        WithLp.toLp 2
          ((1 - γ * lam / ‖(WithLp.ofLp p).1‖) • (WithLp.ofLp p).1,
            (WithLp.ofLp p).2 + γ * lam ^ 2 / 2) := rfl

/-- Evaluation of `perspectiveProx` when `‖y‖ ^ 2 + 2 * γ * η ≤ 0`. -/
@[simp, grind =]
theorem perspectiveProx_of_le_zero {n : ℕ} {γ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hle : ‖y‖ ^ 2 + 2 * γ * η ≤ 0) :
    perspectiveProx γ (WithLp.toLp 2 (y, η)) = 0 := by
  rw [perspectiveProx_def, WithLp.ofLp_toLp, ite_eq_left hle]

/-- Evaluation of `perspectiveProx` when `0 < ‖y‖ ^ 2 + 2 * γ * η`. -/
@[simp, grind =]
theorem perspectiveProx_of_pos {n : ℕ} {γ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η) :
    perspectiveProx γ (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2
        ((1 - γ * perspectiveProxLambda γ y η / ‖y‖) • y,
          η + γ * perspectiveProxLambda γ y η ^ 2 / 2) := by
  rw [perspectiveProx_def, WithLp.ofLp_toLp, ite_eq_right (not_le.2 hpos)]

end ProximalFormula

/-! ### Exact evaluation of `TauCeti.proximalMap (perspectiveClosureFun n)` -/

section ProximalEvaluation

private lemma sub_smul_norm_sq_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w u : E) {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    ‖w - (σ / τ) • u‖ ^ 2 / (2 * σ) =
      ‖w‖ ^ 2 / (2 * σ) - (‖u‖ ^ 2 / (2 * τ) + ⟪w - u, τ⁻¹ • u⟫ +
        (σ - τ) * -(‖u‖ ^ 2 / (2 * τ ^ 2))) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_left]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hσ, hτ]
  ring

private lemma mem_subdifferential_perspectiveClosureFun_iff_le {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (hτ : 0 < τ)
    (g : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    g ∈ TauCeti.subdifferential (innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
      (perspectiveClosureFun n) (WithLp.toLp 2 (u, τ)) ↔
      ∀ (w : EuclideanSpace ℝ (Fin n)) (σ : ℝ), 0 < σ →
        ‖u‖ ^ 2 / (2 * τ) + ⟪w - u, (WithLp.ofLp g).1⟫ + (σ - τ) * (WithLp.ofLp g).2 ≤
          ‖w‖ ^ 2 / (2 * σ) := by
  rw [TauCeti.mem_subdifferential_iff]
  have hbot : perspectiveClosureFun n (WithLp.toLp 2 (u, τ)) ≠ ⊥ :=
    perspectiveClosureFun_ne_bot n _
  have htop : perspectiveClosureFun n (WithLp.toLp 2 (u, τ)) ≠ ⊤ := by
    rw [perspectiveClosureFun_of_pos hτ]
    exact EReal.coe_ne_top _
  simp only [hbot, ne_eq, not_false_eq_true, htop, true_and]
  have hinner_sub (w : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
      innerₗ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
          (WithLp.toLp 2 (w, σ) - WithLp.toLp 2 (u, τ)) g =
        ⟪w - u, (WithLp.ofLp g).1⟫ + (σ - τ) * (WithLp.ofLp g).2 := by
    rw [show WithLp.toLp 2 (w, σ) - WithLp.toLp 2 (u, τ) = WithLp.toLp 2 (w - u, σ - τ) from rfl,
      innerₗ_apply_apply, withLp_inner_eq, WithLp.ofLp_toLp]
  constructor
  · intro h w σ hσ
    have hq := h (WithLp.toLp 2 (w, σ))
    rw [perspectiveClosureFun_of_pos hτ, perspectiveClosureFun_of_pos hσ, hinner_sub,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    linarith
  · intro h q
    set w := (WithLp.ofLp q).1
    set σ := (WithLp.ofLp q).2
    have hq_eq : q = WithLp.toLp 2 (w, σ) := rfl
    by_cases hσ : 0 < σ
    · rw [hq_eq, perspectiveClosureFun_of_pos hτ, perspectiveClosureFun_of_pos hσ, hinner_sub,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [h w σ hσ]
    · have hσ_nonpos : σ ≤ 0 := not_lt.1 hσ
      by_cases hzero : w = 0 ∧ σ = 0
      · have hw0 : w = 0 := hzero.1
        have hσ0 : σ = 0 := hzero.2
        rw [hq_eq, hw0, hσ0, perspectiveClosureFun_toLp_zero, perspectiveClosureFun_of_pos hτ,
          hinner_sub, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hlim : ∀ ε : ℝ, 0 < ε →
            ‖u‖ ^ 2 / (2 * τ) + (⟪0 - u, (WithLp.ofLp g).1⟫ + (0 - τ) * (WithLp.ofLp g).2) ≤
              0 + ε * |(WithLp.ofLp g).2| := by
          intro ε hε
          have hε0 := h 0 ε hε
          rw [norm_zero, zero_pow two_ne_zero, zero_div] at hε0
          have hε_abs : -(ε * (WithLp.ofLp g).2) ≤ ε * |(WithLp.ofLp g).2| := by
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε.le
          rw [show (ε - τ) * (WithLp.ofLp g).2 =
              ε * (WithLp.ofLp g).2 + (0 - τ) * (WithLp.ofLp g).2 by ring] at hε0
          linarith
        by_contra hgt
        push Not at hgt
        set δ := ‖u‖ ^ 2 / (2 * τ) +
          (⟪0 - u, (WithLp.ofLp g).1⟫ + (0 - τ) * (WithLp.ofLp g).2)
        have hδ : 0 < δ := hgt
        have hbad := hlim (δ / (2 * (|(WithLp.ofLp g).2| + 1))) (by positivity)
        have hbound : (δ / (2 * (|(WithLp.ofLp g).2| + 1))) * |(WithLp.ofLp g).2| ≤ δ / 2 := by
          have h1 : |(WithLp.ofLp g).2| ≤ |(WithLp.ofLp g).2| + 1 := by linarith
          calc
            (δ / (2 * (|(WithLp.ofLp g).2| + 1))) * |(WithLp.ofLp g).2|
                ≤ (δ / (2 * (|(WithLp.ofLp g).2| + 1))) * (|(WithLp.ofLp g).2| + 1) := by
                  gcongr
            _ = δ / 2 := by
                  field_simp
        linarith
      · rw [hq_eq, perspectiveClosureFun_of_nonpos_of_ne hσ_nonpos (not_and_or.1 hzero)]
        exact le_top

/-- **Regime `‖y‖ ^ 2 + 2 * γ * η ≤ 0`:** when `0 < γ` and `‖y‖ ^ 2 + 2 * γ * η ≤ 0`, the
proximal point of `(y, η)` under `perspectiveClosureFun n` is the origin `0`. -/
theorem proximalMap_perspectiveClosureFun_of_le_zero {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hle : ‖y‖ ^ 2 + 2 * γ * η ≤ 0) :
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) = 0 := by
  let γ_nn : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγ_nn : 0 < γ_nn := NNReal.coe_pos.1 hγ
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_perspectiveClosureFun n)
    (convex_epigraph_perspectiveClosureFun n) (lowerSemicontinuous_perspectiveClosureFun n) hγ_nn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_perspectiveClosureFun n)
    (convex_epigraph_perspectiveClosureFun n) hγ_nn, TauCeti.mem_subdifferential_iff]
  refine ⟨perspectiveClosureFun_ne_bot n 0, by simp, fun q ↦ ?_⟩
  rw [perspectiveClosureFun_zero, zero_add]
  set w := (WithLp.ofLp q).1
  set σ := (WithLp.ofLp q).2
  have hq_eq : q = WithLp.toLp 2 (w, σ) := rfl
  have hsmul :
      (γ_nn : ℝ)⁻¹ • (WithLp.toLp 2 (y, η) - (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) =
        WithLp.toLp 2 (γ⁻¹ • y, γ⁻¹ * η) := by
    have hγ' : (γ_nn : ℝ) = γ := rfl
    rw [sub_zero, hγ']
    rfl
  by_cases hσ : 0 < σ
  · rw [hq_eq, perspectiveClosureFun_of_pos hσ, sub_zero, hsmul, innerₗ_apply_apply,
      withLp_inner_eq, WithLp.ofLp_toLp, WithLp.ofLp_toLp, real_inner_smul_right,
      EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖w - (σ / γ) • y‖ ^ 2 / (2 * σ) := by positivity
    have hquad : σ * ‖y‖ ^ 2 / (2 * γ ^ 2) ≤ -(σ * (γ⁻¹ * η)) := by
      have hmul := mul_le_mul_of_nonneg_left hle
        (div_nonneg hσ.le (mul_pos (by positivity : (0 : ℝ) < 2) (sq_pos_of_pos hγ)).le)
      have h1 : σ / (2 * γ ^ 2) * (‖y‖ ^ 2 + 2 * γ * η) =
          σ * ‖y‖ ^ 2 / (2 * γ ^ 2) + σ * (γ⁻¹ * η) := by
        field_simp [hγ.ne']
      linarith
    have hid : ‖w - (σ / γ) • y‖ ^ 2 / (2 * σ) ≤
        ‖w‖ ^ 2 / (2 * σ) - (γ⁻¹ * ⟪w, y⟫ + σ * (γ⁻¹ * η)) := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hσ.le hγ.le), mul_pow]
      have hcalc : (‖w‖ ^ 2 - 2 * ((σ / γ) * ⟪w, y⟫) + (σ / γ) ^ 2 * ‖y‖ ^ 2) / (2 * σ) =
          ‖w‖ ^ 2 / (2 * σ) - γ⁻¹ * ⟪w, y⟫ + σ * ‖y‖ ^ 2 / (2 * γ ^ 2) := by
        field_simp [hσ.ne', hγ.ne']
      linarith
    linarith
  · have hσ_nonpos : σ ≤ 0 := not_lt.1 hσ
    by_cases hzero : w = 0 ∧ σ = 0
    · rw [hq_eq, hzero.1, hzero.2, perspectiveClosureFun_toLp_zero, sub_zero, hsmul,
        innerₗ_apply_apply, withLp_inner_eq, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      simp
    · rw [hq_eq, perspectiveClosureFun_of_nonpos_of_ne hσ_nonpos (not_and_or.1 hzero)]
      exact le_top

/-- **Zero-vector positive-halfspace regime (`0 < ‖y‖ ^ 2 + 2 * γ * η` and `y = 0`):** when
`0 < γ`, `0 < ‖y‖ ^ 2 + 2 * γ * η`, and `y = 0`, necessarily `0 < η` and the proximal point of
`(0, η)` is `(0, η)` itself. -/
theorem proximalMap_perspectiveClosureFun_of_pos_of_zero {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η) (hy : y = 0) :
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2 (0, η) := by
  subst hy
  have hη : 0 < η := by
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hpos
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * γ)).1 hpos
  let γ_nn : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγ_nn : 0 < γ_nn := NNReal.coe_pos.1 hγ
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_perspectiveClosureFun n)
    (convex_epigraph_perspectiveClosureFun n) (lowerSemicontinuous_perspectiveClosureFun n) hγ_nn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_perspectiveClosureFun n)
    (convex_epigraph_perspectiveClosureFun n) hγ_nn, sub_self, smul_zero,
    TauCeti.zero_mem_subdifferential_iff_forall_le _ (isProper_perspectiveClosureFun n)]
  intro q
  rw [perspectiveClosureFun_of_pos hη, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
  exact perspectiveClosureFun_nonneg n q

private lemma add_half_gamma_lambda_sq_pos {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η) :
    0 < η + γ * perspectiveProxLambda γ y η ^ 2 / 2 := by
  set lam := perspectiveProxLambda γ y η
  have hlam_pos : 0 < lam := perspectiveProxLambda_pos hγ hy η
  have hroot := depressedCubic_perspectiveProxLambda hγ hy η
  rw [Real.depressedCubic_def, perspectiveCubicParam_def] at hroot
  have hident : ‖y‖ - γ * lam = lam * (η + γ * lam ^ 2 / 2) := by
    have hmul := congr_arg (fun t ↦ (γ / 2) * t) hroot
    simp only [mul_zero] at hmul
    have hcalc : (γ / 2) * (lam ^ 3 + 2 * (η + γ) / γ * lam + -2 * ‖y‖ / γ) =
        lam * (η + γ * lam ^ 2 / 2) - (‖y‖ - γ * lam) := by
      field_simp [hγ.ne']
      ring
    linarith
  by_contra hle
  push Not at hle
  have hmul_nonpos : lam * (η + γ * lam ^ 2 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hle
  have hy_le : ‖y‖ ≤ γ * lam := by linarith
  have hsq_le : ‖y‖ ^ 2 ≤ (γ * lam) ^ 2 := by nlinarith [norm_nonneg y]
  have hlam2_le : γ * lam ^ 2 ≤ -2 * η := by linarith
  have h2_le : (γ * lam) ^ 2 ≤ -2 * γ * η := by
    have hmul := mul_le_mul_of_nonneg_left hlam2_le hγ.le
    linarith
  linarith

/-- **Active regime (`0 < ‖y‖ ^ 2 + 2 * γ * η`):** for `0 < γ` and `0 < ‖y‖ ^ 2 + 2 * γ * η`,
the proximal mapping of `(y, η)` under `perspectiveClosureFun n` is
`((1 - γ * λ / ‖y‖) • y, η + γ * λ ^ 2 / 2)`. -/
theorem proximalMap_perspectiveClosureFun_of_pos {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η) :
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2
        ((1 - γ * perspectiveProxLambda γ y η / ‖y‖) • y,
          η + γ * perspectiveProxLambda γ y η ^ 2 / 2) := by
  by_cases hy : y = 0
  · have hη : 0 < η := by
      rw [hy, norm_zero, zero_pow two_ne_zero, zero_add] at hpos
      exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * γ)).1 hpos
    rw [proximalMap_perspectiveClosureFun_of_pos_of_zero hγ hpos hy, hy, smul_zero,
      perspectiveProxLambda_zero_left hγ hη]
    simp
  · let γ_nn : ℝ≥0 := ⟨γ, hγ.le⟩
    have hγ_nn : 0 < γ_nn := NNReal.coe_pos.1 hγ
    set lam := perspectiveProxLambda γ y η
    have hlam_pos : 0 < lam := perspectiveProxLambda_pos hγ hy η
    set τ : ℝ := η + γ * lam ^ 2 / 2
    have hτ : 0 < τ := add_half_gamma_lambda_sq_pos hγ hy hpos
    set u : EuclideanSpace ℝ (Fin n) := (1 - γ * lam / ‖y‖) • y
    have hroot := depressedCubic_perspectiveProxLambda hγ hy η
    rw [Real.depressedCubic_def, perspectiveCubicParam_def] at hroot
    have hident : ‖y‖ - γ * lam = lam * τ := by
      have hmul := congr_arg (fun t ↦ (γ / 2) * t) hroot
      simp only [mul_zero] at hmul
      have hcalc : (γ / 2) * (lam ^ 3 + 2 * (η + γ) / γ * lam + -2 * ‖y‖ / γ) =
          lam * τ - (‖y‖ - γ * lam) := by
        simp only [τ]
        field_simp [hγ.ne']
        ring
      linarith
    have hy_norm_ne : ‖y‖ ≠ 0 := (norm_pos_iff.2 hy).ne'
    have hu_eq : u = (lam * τ / ‖y‖) • y := by
      simp only [u]
      congr 1
      field_simp [hy_norm_ne]
      linarith
    have hu_norm : ‖u‖ = lam * τ := by
      rw [hu_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hy_norm_ne]
    have hgrad_fst : γ⁻¹ • (y - u) = τ⁻¹ • u := by
      have hyu : y - u = (γ * lam / ‖y‖) • y := by
        simp only [u]
        calc
          y - (1 - γ * lam / ‖y‖) • y = (1 : ℝ) • y - (1 - γ * lam / ‖y‖) • y := by rw [one_smul]
          _ = (γ * lam / ‖y‖) • y := by rw [← sub_smul]; ring_nf
      rw [hyu, hu_eq, smul_smul, smul_smul]
      congr 1
      field_simp [hγ.ne', hτ.ne', hy_norm_ne]
    have hgrad_snd : γ⁻¹ * (η - τ) = -(‖u‖ ^ 2 / (2 * τ ^ 2)) := by
      have hητ : η - τ = -(γ * lam ^ 2 / 2) := by
        simp only [τ]
        ring
      rw [hητ, hu_norm]
      field_simp [hγ.ne', hτ.ne']
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_perspectiveClosureFun n)
      (convex_epigraph_perspectiveClosureFun n) (lowerSemicontinuous_perspectiveClosureFun n) hγ_nn,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_perspectiveClosureFun n)
      (convex_epigraph_perspectiveClosureFun n) hγ_nn,
      mem_subdifferential_perspectiveClosureFun_iff_le u τ hτ]
    intro w σ hσ
    have hsmul :
        (γ_nn : ℝ)⁻¹ • (WithLp.toLp 2 (y, η) - WithLp.toLp 2 (u, τ)) =
          WithLp.toLp 2 (τ⁻¹ • u, -(‖u‖ ^ 2 / (2 * τ ^ 2))) := by
      have hγ' : (γ_nn : ℝ) = γ := rfl
      rw [hγ', ← hgrad_fst, ← hgrad_snd]
      rfl
    rw [hsmul, WithLp.ofLp_toLp]
    have hsq : 0 ≤ ‖w - (σ / τ) • u‖ ^ 2 / (2 * σ) := by positivity
    have hid := sub_smul_norm_sq_div w u hσ.ne' hτ.ne'
    linarith

/-- **Complete closed-form proximal mapping of `perspectiveClosureFun`:** for any dimension
`n : ℕ`, `0 < γ`, and `(y, η) : EuclideanSpace ℝ (Fin n) × ℝ`, `TauCeti.proximalMap` at `(y, η)`
equals `perspectiveProx γ (WithLp.toLp 2 (y, η))`. -/
theorem proximalMap_perspectiveClosureFun {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) =
      perspectiveProx γ (WithLp.toLp 2 (y, η)) := by
  by_cases hle : ‖y‖ ^ 2 + 2 * γ * η ≤ 0
  · rw [perspectiveProx_of_le_zero hle, proximalMap_perspectiveClosureFun_of_le_zero hγ hle]
  · have hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η := lt_of_not_ge hle
    rw [perspectiveProx_of_pos hpos, proximalMap_perspectiveClosureFun_of_pos hγ hpos]

/-- Explicit Cardano branch (`0 < ‖y‖ ^ 2 + 2 * γ * η` and `0 ≤ Δ`) of the proximal mapping of
`perspectiveClosureFun`. -/
theorem proximalMap_perspectiveClosureFun_of_pos_of_nonneg {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η)
    (hΔ : 0 ≤ (2 * (η + γ) / γ / 3) ^ 3 + (‖y‖ / γ) ^ 2) :
    let Δ := (2 * (η + γ) / γ / 3) ^ 3 + (‖y‖ / γ) ^ 2
    let lam := Real.signedCbrt (‖y‖ / γ + √Δ) + Real.signedCbrt (‖y‖ / γ - √Δ)
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2 ((1 - γ * lam / ‖y‖) • y, η + γ * lam ^ 2 / 2) := by
  have hΔ' : 0 ≤ perspectiveCubicRadicand γ y η := by
    rw [perspectiveCubicRadicand_def, perspectiveCubicParam_def]
    exact hΔ
  rw [proximalMap_perspectiveClosureFun_of_pos hγ hpos,
    perspectiveProxLambda_of_nonneg hΔ', perspectiveCubicRadicand_def, perspectiveCubicParam_def]

/-- Explicit trigonometric branch (`0 < ‖y‖ ^ 2 + 2 * γ * η` and `Δ < 0`) of the proximal mapping
of `perspectiveClosureFun`. -/
theorem proximalMap_perspectiveClosureFun_of_pos_of_neg {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hpos : 0 < ‖y‖ ^ 2 + 2 * γ * η)
    (hΔ : (2 * (η + γ) / γ / 3) ^ 3 + (‖y‖ / γ) ^ 2 < 0) :
    let p := 2 * (η + γ) / γ
    let lam := 2 * (-p / 3) ^ ((1 : ℝ) / 2) *
      Real.cos (((1 : ℝ) / 3) * Real.arccos ((‖y‖ / γ) / ((-p / 3) ^ ((3 : ℝ) / 2))))
    TauCeti.proximalMap (perspectiveClosureFun n) ⟨γ, hγ.le⟩ (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2 ((1 - γ * lam / ‖y‖) • y, η + γ * lam ^ 2 / 2) := by
  have hΔ' : perspectiveCubicRadicand γ y η < 0 := by
    rw [perspectiveCubicRadicand_def, perspectiveCubicParam_def]
    exact hΔ
  rw [proximalMap_perspectiveClosureFun_of_pos hγ hpos,
    perspectiveProxLambda_of_neg hΔ', perspectiveCubicParam_def]

end ProximalEvaluation

/-! ### Concrete non-vacuity witnesses across all branches -/

section Witnesses

/-- Concrete non-vacuity witness for the regime `‖y‖ ^ 2 + 2 * γ * η ≤ 0` in every positive
dimension `n + 1`: taking `γ = 1`, `y = e₀`, `η = -1` gives `‖y‖ ^ 2 + 2 * γ * η = -1 ≤ 0` and
proximal point `0`. -/
theorem proximalMap_perspectiveClosureFun_witness_le_zero (n : ℕ) :
    let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
    ‖y‖ ^ 2 + 2 * (1 : ℝ) * (-1) ≤ 0 ∧
      TauCeti.proximalMap (perspectiveClosureFun (n + 1)) 1 (WithLp.toLp 2 (y, (-1 : ℝ))) = 0 := by
  let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hy_norm : ‖y‖ = 1 := by
    simp [y, PiLp.norm_single]
  have hle : ‖y‖ ^ 2 + 2 * (1 : ℝ) * (-1) ≤ 0 := by
    rw [hy_norm]
    norm_num
  refine ⟨hle, ?_⟩
  exact proximalMap_perspectiveClosureFun_of_le_zero (n := n + 1) zero_lt_one hle

/-- Concrete non-vacuity witness for the zero-vector active regime
(`0 < ‖y‖ ^ 2 + 2 * γ * η` with `y = 0`) in every dimension `n : ℕ`: taking `γ = 1`, `y = 0`,
`η = 1` gives `0 < ‖y‖ ^ 2 + 2 * γ * η` and fixed proximal point `(0, 1)`. -/
theorem proximalMap_perspectiveClosureFun_witness_zero_pos (n : ℕ) :
    0 < ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 + 2 * (1 : ℝ) * 1 ∧
      TauCeti.proximalMap (perspectiveClosureFun n) 1
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) =
        WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
  have hpos : 0 < ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 + 2 * (1 : ℝ) * 1 := by simp
  refine ⟨hpos, ?_⟩
  exact proximalMap_perspectiveClosureFun_of_pos_of_zero (n := n) zero_lt_one hpos rfl

/-- Concrete non-vacuity witness for the Cardano branch (`0 < ‖y‖ ^ 2 + 2 * γ * η` and `0 ≤ Δ`)
in every positive dimension `n + 1`: taking `γ = 2`, `y = 4 • e₀`, `η = 1` yields
`‖y‖ ^ 2 + 2 * γ * η = 20 > 0`, `p = 3`, `Δ = 5 ≥ 0`, `λ = 1`, and `prox = (2 • e₀, 2)`. -/
theorem proximalMap_perspectiveClosureFun_witness_nonneg_radicand (n : ℕ) :
    let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 4
    0 < ‖y‖ ^ 2 + 2 * (2 : ℝ) * 1 ∧
      0 ≤ perspectiveCubicRadicand 2 y 1 ∧
      perspectiveProxLambda 2 y 1 = 1 ∧
      TauCeti.proximalMap (perspectiveClosureFun (n + 1)) (2 : ℝ≥0) (WithLp.toLp 2 (y, (1 : ℝ))) =
        WithLp.toLp 2 (EuclideanSpace.single 0 2, (2 : ℝ)) := by
  let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 4
  have hy_ne : y ≠ 0 := by
    intro h
    have hnorm : ‖y‖ = 0 := by rw [h, norm_zero]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)] at hnorm
    norm_num at hnorm
  have hy_norm : ‖y‖ = 4 := by
    simp [y, PiLp.norm_single]
  have hpos : 0 < ‖y‖ ^ 2 + 2 * (2 : ℝ) * 1 := by
    rw [hy_norm]
    norm_num
  have hΔ : 0 ≤ perspectiveCubicRadicand 2 y 1 := by
    rw [perspectiveCubicRadicand_def, perspectiveCubicParam_def, hy_norm]
    norm_num
  have hroot : Real.depressedCubic (perspectiveCubicParam 2 1) (-2 * ‖y‖ / 2) 1 = 0 := by
    rw [Real.depressedCubic_def, perspectiveCubicParam_def, hy_norm]
    norm_num
  have hlam : perspectiveProxLambda 2 y 1 = 1 :=
    perspectiveProxLambda_eq_of_pos_of_depressedCubic (by norm_num) hy_ne 1 1 zero_lt_one hroot
  refine ⟨hpos, hΔ, hlam, ?_⟩
  have hprox := proximalMap_perspectiveClosureFun_of_pos (n := n + 1) (γ := 2) (by norm_num) hpos
  rw [hlam, hy_norm] at hprox
  have hsmul : (1 - (2 : ℝ) * 1 / 4) • y = EuclideanSpace.single 0 2 := by
    ext j
    simp only [y, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> norm_num
  have hη : (1 : ℝ) + 2 * 1 ^ 2 / 2 = 2 := by norm_num
  rw [hsmul, hη] at hprox
  exact hprox

/-- Concrete non-vacuity witness for the trigonometric branch (`0 < ‖y‖ ^ 2 + 2 * γ * η` and
`Δ < 0`) in every positive dimension `n + 1`: taking `γ = 2`, `y = 54 • e₀`, `η = -77` yields
`‖y‖ ^ 2 + 2 * γ * η = 2608 > 0`, `p = -75`, `Δ = -14896 < 0`, `λ = 9`, and
`prox = (36 • e₀, 4)`. -/
theorem proximalMap_perspectiveClosureFun_witness_neg_radicand (n : ℕ) :
    let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 54
    0 < ‖y‖ ^ 2 + 2 * (2 : ℝ) * (-77) ∧
      perspectiveCubicRadicand 2 y (-77) < 0 ∧
      perspectiveProxLambda 2 y (-77) = 9 ∧
      TauCeti.proximalMap (perspectiveClosureFun (n + 1)) (2 : ℝ≥0)
        (WithLp.toLp 2 (y, (-77 : ℝ))) =
        WithLp.toLp 2 (EuclideanSpace.single 0 36, (4 : ℝ)) := by
  let y : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 54
  have hy_ne : y ≠ 0 := by
    intro h
    have hnorm : ‖y‖ = 0 := by rw [h, norm_zero]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)] at hnorm
    norm_num at hnorm
  have hy_norm : ‖y‖ = 54 := by
    simp [y, PiLp.norm_single]
  have hpos : 0 < ‖y‖ ^ 2 + 2 * (2 : ℝ) * (-77) := by
    rw [hy_norm]
    norm_num
  have hΔ : perspectiveCubicRadicand 2 y (-77) < 0 := by
    rw [perspectiveCubicRadicand_def, perspectiveCubicParam_def, hy_norm]
    norm_num
  have hroot : Real.depressedCubic (perspectiveCubicParam 2 (-77)) (-2 * ‖y‖ / 2) 9 = 0 := by
    rw [Real.depressedCubic_def, perspectiveCubicParam_def, hy_norm]
    norm_num
  have hlam : perspectiveProxLambda 2 y (-77) = 9 :=
    perspectiveProxLambda_eq_of_pos_of_depressedCubic (by norm_num) hy_ne (-77) 9 (by norm_num)
      hroot
  refine ⟨hpos, hΔ, hlam, ?_⟩
  have hprox := proximalMap_perspectiveClosureFun_of_pos (n := n + 1) (γ := 2) (by norm_num) hpos
  rw [hlam, hy_norm] at hprox
  have hsmul : (1 - (2 : ℝ) * 9 / 54) • y = EuclideanSpace.single 0 36 := by
    ext j
    simp only [y, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> norm_num
  have hη : (-77 : ℝ) + 2 * 9 ^ 2 / 2 = 4 := by norm_num
  rw [hsmul, hη] at hprox
  exact hprox

end Witnesses

end Papers.arxiv_2302_10731

end
