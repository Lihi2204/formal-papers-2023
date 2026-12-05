module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Mehmet
   Güner, "Hyperbolic Spinor Representations of Non-Null Framed Curves", arXiv:2311.17418 (v1),
   https://arxiv.org/abs/2311.17418. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spacelike and Timelike Framed Curves in Minkowski 3-Space

Formalization of Subsections 2.2 and 2.3 of Zehra İşbilir, Bahar Doğan Yazıcı, and Mehmet Güner,
*Hyperbolic Spinor Representations of Non-Null Framed Curves* (`arXiv:2311.17418v1`), under standard
Lean axioms on `Fin 3 → ℝ` equipped with the Minkowski metric
`PseudoEuclidean.signedInner (PseudoEuclidean.singleTimelikeSign 0)` of signature `(-, +, +)` and
Lorentzian cross product `-PseudoEuclidean.signedCross3 (PseudoEuclidean.singleTimelikeSign 0)`.

## Main declarations

- **Spacelike framed curves**: `IsSpacelikeFramedCurveOn`, `spacelikeMu`, `spacelikeDelta`,
  `spacelikeAlpha`, `HasSpacelikeFrenetOn`, curvature extraction
  (`l₁_eq_neg_spacelikeDelta_mul_inner`, `l₁_eq_of_spacelikeDelta_eq_neg_one`,
  `l₂_eq_spacelikeFrenet_inner`, `l₃_eq_spacelikeFrenet_inner`),
  `hasSpacelikeFrenetOn_of_isSpacelikeFramedCurveOn`, and
  `spacelike_printed_l1_sign_counterexample`.
- **Timelike framed curves**: `IsTimelikeFramedCurveOn`, `IsTimelikeFramedTypeCurveOn`,
  `timelikeMu`, `timelikeAlpha`, `HasTimelikeFrenetOn`, curvature extraction
  (`timelikeFrenet_l₁_eq`, `timelikeFrenet_l₂_eq`, `timelikeFrenet_l₃_eq`), and
  `hasTimelikeFrenetOn_of_isTimelikeFramedCurveOn`.
- **Classical differential invariants**: `lorentzCurvature`, `lorentzTorsion`.
- **Minkowski cross-product helpers**: `lorentzCross_smul_left`, `lorentzCross_smul_right`,
  `lorentzCross_add_left`, `lorentzCross_add_right`, `lorentzCross_sub_left`,
  `lorentzCross_sub_right`.

## Source correspondence

- `sn-article.tex` (`arXiv:2311.17418v1`):
  - Section 2.2 (lines 303–341): Definition 1, `IsSpacelikeFramedCurveOn`, `spacelikeMu`,
    `spacelikeDelta`, `spacelikeAlpha`, `HasSpacelikeFrenetOn`, Eqs. (10)–(11).
  - Section 2.3 (lines 344–381): Definition 2, `IsTimelikeFramedCurveOn`,
    `IsTimelikeFramedTypeCurveOn`, `timelikeMu`, `timelikeAlpha`, `HasTimelikeFrenetOn`,
    Eqs. (12)–(13).

## Mathematical notes

1. Section 2.2, Eq. (11) (line 336): `l₁(s) = ⟨ν₁'(s), ν₂(s)⟩` omits the causal sign `-δ(s)`,
   which holds when `δ(s) = -1` (`ν₂` spacelike) but flips sign when `δ(s) = +1` (`ν₂` timelike),
   demonstrated by `spacelike_printed_l1_sign_counterexample`.
-/

@[expose] public section

open PseudoEuclidean

namespace Papers.arxiv_2311_17418

/-! ### Shared Minkowski 3-Space Helpers -/

section Helpers

lemma lorentz_prod_sign :
    singleTimelikeSign (0 : Fin 3) 0 * singleTimelikeSign (0 : Fin 3) 1 *
      singleTimelikeSign (0 : Fin 3) 2 = -1 := by
  have h := prod_singleTimelikeSign (0 : Fin 3)
  rwa [Fin.prod_univ_three] at h

lemma lorentzInner_lorentzCross_self (u v : Fin 3 → ℝ) :
    signedInner (singleTimelikeSign 0)
        (-signedCross3 (singleTimelikeSign 0) u v)
        (-signedCross3 (singleTimelikeSign 0) u v) =
      signedInner (singleTimelikeSign 0) u v ^ 2 -
        signedInner (singleTimelikeSign 0) u u * signedInner (singleTimelikeSign 0) v v := by
  rw [signedInner_neg_left, signedInner_neg_right, neg_neg,
    signedInner_signedCross3_self (isCausalSignVec_singleTimelikeSign 0), lorentz_prod_sign]
  ring

lemma lorentzCross_lorentzCross_left (u v w : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) (-signedCross3 (singleTimelikeSign 0) u v) w =
      signedInner (singleTimelikeSign 0) v w • u -
        signedInner (singleTimelikeSign 0) u w • v := by
  rw [signedCross3_neg_left, neg_neg,
    signedCross3_signedCross3_left (isCausalSignVec_singleTimelikeSign 0), lorentz_prod_sign]
  module

lemma lorentzInner_lorentzCross_eq_det (u v w : Fin 3 → ℝ) :
    signedInner (singleTimelikeSign 0) (-signedCross3 (singleTimelikeSign 0) u v) w =
      Matrix.det ![u, v, w] := by
  rw [signedInner_neg_left, ← signedMixed3_def,
    signedMixed3_eq_neg_det (isCausalSignVec_singleTimelikeSign 0), neg_neg]

lemma lorentzCross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) (c • u) v =
      c • (-signedCross3 (singleTimelikeSign 0) u v) := by
  rw [signedCross3_smul_left, smul_neg]

lemma lorentzCross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) u (c • v) =
      c • (-signedCross3 (singleTimelikeSign 0) u v) := by
  rw [signedCross3_smul_right, smul_neg]

lemma lorentzCross_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) (u₁ + u₂) v =
      -signedCross3 (singleTimelikeSign 0) u₁ v + -signedCross3 (singleTimelikeSign 0) u₂ v := by
  rw [signedCross3_add_left, neg_add]

lemma lorentzCross_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) u (v₁ + v₂) =
      -signedCross3 (singleTimelikeSign 0) u v₁ + -signedCross3 (singleTimelikeSign 0) u v₂ := by
  rw [signedCross3_add_right, neg_add]

lemma lorentzCross_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) (u₁ - u₂) v =
      -signedCross3 (singleTimelikeSign 0) u₁ v - -signedCross3 (singleTimelikeSign 0) u₂ v := by
  rw [sub_eq_add_neg, lorentzCross_add_left, signedCross3_neg_left, neg_neg]; abel

lemma lorentzCross_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) u (v₁ - v₂) =
      -signedCross3 (singleTimelikeSign 0) u v₁ - -signedCross3 (singleTimelikeSign 0) u v₂ := by
  rw [sub_eq_add_neg, lorentzCross_add_right, signedCross3_neg_right, neg_neg]; abel

lemma lorentzCross_rot2 (a b c d : ℝ) (u v : Fin 3 → ℝ) :
    -signedCross3 (singleTimelikeSign 0) (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) • (-signedCross3 (singleTimelikeSign 0) u v) := by
  simp only [lorentzCross_add_left, lorentzCross_add_right, lorentzCross_smul_left,
    lorentzCross_smul_right, signedCross3_self, neg_zero, smul_zero, zero_add, add_zero]
  rw [signedCross3_antisymm _ v u, neg_neg]
  module

lemma signedInner_linComb2 (u v : Fin 3 → ℝ)
    (huv : signedInner (singleTimelikeSign 0) u v = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    signedInner (singleTimelikeSign 0) (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) =
      a₁ * a₂ * signedInner (singleTimelikeSign 0) u u +
        b₁ * b₂ * signedInner (singleTimelikeSign 0) v v := by
  rw [signedInner_add_left, signedInner_add_right, signedInner_add_right, signedInner_smul_left,
    signedInner_smul_left, signedInner_smul_right, signedInner_smul_right,
    signedInner_smul_left, signedInner_smul_left, signedInner_smul_right, signedInner_smul_right,
    signedInner_comm (singleTimelikeSign 0) v u, huv]
  ring

lemma signedNorm_eq_one_of_abs_inner_eq_one {x : Fin 3 → ℝ}
    (hx : |signedInner (singleTimelikeSign 0) x x| = 1) :
    signedNorm (singleTimelikeSign 0) x = 1 := by
  have hsq : signedNorm (singleTimelikeSign 0) x ^ 2 = 1 :=
    (sq_signedNorm (singleTimelikeSign 0) x).trans hx
  nlinarith [signedNorm_nonneg (singleTimelikeSign 0) x]

lemma hasDerivAt_smul_vec {c : ℝ → ℝ} {v : ℝ → Fin 3 → ℝ} {c' s : ℝ} {v' : Fin 3 → ℝ}
    (hc : HasDerivAt c c' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r ↦ c r • v r) (c' • v s + c s • v') s :=
  hasDerivAt_pi.mpr fun i ↦ (hc.mul (hasDerivAt_pi.mp hv i)).congr_deriv (by simp)

lemma hasDerivAt_lorentzCross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r ↦ -signedCross3 (singleTimelikeSign 0) (u r) (v r))
      (-signedCross3 (singleTimelikeSign 0) u' (v s) +
        -signedCross3 (singleTimelikeSign 0) (u s) v') s := by
  have hu_c := hasDerivAt_pi.mp hu
  have hv_c := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Pi.neg_apply, Pi.add_apply, signedCross3_apply_zero,
      singleTimelikeSign_self]
    refine (((((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))).const_mul
      (-1 : ℝ)).neg).neg.congr_deriv ?_
    change -(-( (-1 : ℝ) * (u' 1 * v s 2 + u s 1 * v' 2 - (u' 2 * v s 1 + u s 2 * v' 1)))) = _
    ring
  · simp only [Fin.mk_one, Pi.neg_apply, Pi.add_apply, signedCross3_apply_one,
      singleTimelikeSign_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    refine ((((hu_c 0).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 0))).const_mul
      (1 : ℝ)).neg.congr_deriv ?_
    change -( (1 : ℝ) * (u' 0 * v s 2 + u s 0 * v' 2 - (u' 2 * v s 0 + u s 2 * v' 0))) = _
    ring
  · simp only [Fin.reduceFinMk, Pi.neg_apply, Pi.add_apply, signedCross3_apply_two,
      singleTimelikeSign_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    refine (((((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))).const_mul
      (1 : ℝ)).neg).neg.congr_deriv ?_
    change -(-( (1 : ℝ) * (u' 0 * v s 1 + u s 0 * v' 1 - (u' 1 * v s 0 + u s 1 * v' 0)))) = _
    ring

lemma signedInner_deriv_eq_zero_of_const_on {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {u v : ℝ → Fin 3 → ℝ} {s : ℝ} (hs : s ∈ I) (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) {c : ℝ}
    (hc : ∀ r ∈ I, signedInner (singleTimelikeSign 0) (u r) (v r) = c) :
    signedInner (singleTimelikeSign 0) (deriv u s) (v s) +
      signedInner (singleTimelikeSign 0) (u s) (deriv v s) = 0 := by
  have h1 := hasDerivAt_signedInner (singleTimelikeSign 0) hu.hasDerivAt hv.hasDerivAt
  have h2 : HasDerivWithinAt (fun r ↦ signedInner (singleTimelikeSign 0) (u r) (v r)) 0 I s :=
    (hasDerivWithinAt_const s I c).congr (fun r hr ↦ hc r hr) (hc s hs)
  exact (hI s hs).eq_deriv I h1.hasDerivWithinAt h2

lemma eventuallyEq_sign_of_continuousAt {I : Set ℝ} {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ I)
    (hf : ContinuousAt f s) (hsign : ∀ r ∈ I, f r = 1 ∨ f r = -1) :
    ∀ᶠ r in nhdsWithin s I, f r = f s := by
  have hmem : {r | f r ∈ Metric.ball (f s) (1 / 2)} ∈ nhds s :=
    hf.preimage_mem_nhds (Metric.ball_mem_nhds (f s) (by norm_num))
  filter_upwards [inter_mem_nhdsWithin I hmem] with r ⟨hrI, hrdist⟩
  rw [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hrdist
  rcases hsign r hrI with hr | hr <;> rcases hsign s hs with hs1 | hs1
  · rw [hr, hs1]
  · exfalso; rw [hr, hs1] at hrdist; norm_num at hrdist
  · exfalso; rw [hr, hs1] at hrdist; norm_num at hrdist
  · rw [hr, hs1]

lemma signedInner_deriv_self_eq_zero_of_sign {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {u : ℝ → Fin 3 → ℝ} {s : ℝ} (hs : s ∈ I) (hu : DifferentiableAt ℝ u s)
    (hsign : ∀ r ∈ I, signedInner (singleTimelikeSign 0) (u r) (u r) = 1 ∨
      signedInner (singleTimelikeSign 0) (u r) (u r) = -1) :
    signedInner (singleTimelikeSign 0) (deriv u s) (u s) = 0 := by
  have h1 := hasDerivAt_signedInner (singleTimelikeSign 0) hu.hasDerivAt hu.hasDerivAt
  have hev := eventuallyEq_sign_of_continuousAt hs h1.continuousAt hsign
  have h2 : HasDerivWithinAt (fun r ↦ signedInner (singleTimelikeSign 0) (u r) (u r)) 0 I s :=
    (hasDerivWithinAt_const s I _).congr_of_eventuallyEq hev rfl
  have hsum := (hI s hs).eq_deriv I h1.hasDerivWithinAt h2
  rw [signedInner_comm (singleTimelikeSign 0) (u s) (deriv u s)] at hsum
  linarith

lemma lorentzInner_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    signedInner (singleTimelikeSign 0) ![a₀, a₁, a₂] ![b₀, b₁, b₂] =
      -a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [signedInner_apply, Fin.sum_univ_three]
  simp [singleTimelikeSign_apply]

lemma lorentzCross_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    -signedCross3 (singleTimelikeSign 0) ![a₀, a₁, a₂] ![b₀, b₁, b₂] =
      ![-(a₁ * b₂ - a₂ * b₁), -(a₀ * b₂ - a₂ * b₀), a₀ * b₁ - a₁ * b₀] := by
  ext i; fin_cases i <;> simp [singleTimelikeSign_apply]

lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ s : ℝ}
    (h0 : HasDerivAt f₀ d₀ s) (h1 : HasDerivAt f₁ d₁ s) (h2 : HasDerivAt f₂ d₂ s) :
    HasDerivAt (fun r ↦ ![f₀ r, f₁ r, f₂ r]) ![d₀, d₁, d₂] s :=
  hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption

lemma framed_deriv_deriv_eq {I : Set ℝ} {γ μ ν₁ : ℝ → Fin 3 → ℝ} {α c p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : ∀ r ∈ I, deriv γ r = α r • μ r)
    (hμ : HasDerivAt μ ((c s * p s) • ν₁ s) s) (hα : DifferentiableAt ℝ α s) :
    deriv (deriv γ) s = deriv α s • μ s + (c s * α s * p s) • ν₁ s := by
  have hev : deriv γ =ᶠ[nhds s] fun r ↦ α r • μ r := Filter.eventually_of_mem hI hγ
  refine ((hasDerivAt_smul_vec hα.hasDerivAt hμ).congr_of_eventuallyEq hev).congr_deriv ?_ |>.deriv
  module

lemma framed_deriv_deriv_deriv_eq {I : Set ℝ} {γ μ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {α c p q : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : ∀ r ∈ I, deriv γ r = α r • μ r)
    (hμ : ∀ r ∈ I, HasDerivAt μ ((c r * p r) • ν₁ r) r)
    (hν₁ : HasDerivAt ν₁ (p s • μ s + q s • ν₂ s) s) (hc : ∀ᶠ r in nhds s, c r = c s)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ α r) (hα' : DifferentiableAt ℝ (deriv α) s)
    (hp : DifferentiableAt ℝ p s) :
    deriv (deriv (deriv γ)) s =
      (deriv (deriv α) s + c s * α s * p s ^ 2) • μ s +
        (c s * (2 * deriv α s * p s + α s * deriv p s)) • ν₁ s +
        (c s * α s * p s * q s) • ν₂ s := by
  have hs := mem_of_mem_nhds hI
  have hI_ev : ∀ᶠ r in nhds s, I ∈ nhds r := eventually_nhds_iff.mpr
    ⟨interior I, fun _ hx ↦ mem_interior_iff_mem_nhds.mp hx, isOpen_interior,
      mem_interior_iff_mem_nhds.mpr hI⟩
  have h2_ev : deriv (deriv γ) =ᶠ[nhds s] fun r ↦
      deriv α r • μ r + (c s * α r * p r) • ν₁ r := by
    filter_upwards [hI_ev, hI, hc] with r hrI hr hcr
    rw [framed_deriv_deriv_eq hrI hγ (hμ r hr) (hα_all r hr), hcr]
  have hscal : HasDerivAt (fun r ↦ c s * α r * p r)
      (c s * (deriv α s * p s + α s * deriv p s)) s := by
    refine (((hα_all s hs).hasDerivAt.const_mul (c s)).mul hp.hasDerivAt).congr_deriv ?_
    ring
  have h3 := ((hasDerivAt_smul_vec hα'.hasDerivAt (hμ s hs)).add
    (hasDerivAt_smul_vec hscal hν₁)).congr_of_eventuallyEq h2_ev
  rw [h3.deriv]
  module

end Helpers

/-! ### 1. Spacelike Framed Curves -/

section SpacelikeFramed

/-- A curve `γ : ℝ → Fin 3 → ℝ` equipped with moving frame legs `ν₁, ν₂ : ℝ → Fin 3 → ℝ` on
`I ⊆ ℝ` is a spacelike framed curve if `γ, ν₁, ν₂` are differentiable at every `s ∈ I`,
`(ν₁ s, ν₂ s)` is a Lorentz-orthogonal unit pair of opposite causal signs (`+1` and `-1`),
and `γ'(s)` is orthogonal to both `ν₁ s` and `ν₂ s`. -/
def IsSpacelikeFramedCurveOn (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ I,
    DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
    ((signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
        signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = -1) ∨
      (signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = -1 ∧
        signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1)) ∧
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0

lemma isSpacelikeFramedCurveOn_def (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) :
    IsSpacelikeFramedCurveOn I γ ν₁ ν₂ =
      (∀ s ∈ I, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
        ((signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
            signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = -1) ∨
          (signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = -1 ∧
            signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1)) ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0) := rfl

@[simp, grind =]
lemma isSpacelikeFramedCurveOn_iff (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) :
    IsSpacelikeFramedCurveOn I γ ν₁ ν₂ ↔
      ∀ s ∈ I, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
        ((signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
            signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = -1) ∨
          (signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = -1 ∧
            signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1)) ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0 := Iff.rfl

/-- Generalized tangent vector `μ(s) = ν₁(s) ×ₗ ν₂(s)` of a spacelike framed curve. -/
def spacelikeMu (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s)

lemma spacelikeMu_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeMu ν₁ ν₂ s = -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s) := rfl

@[simp, grind =]
lemma spacelikeMu_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeMu ν₁ ν₂ s = -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s) := rfl

/-- Causal sign function `δ(s) = ⟨ν₁(s), ν₁(s)⟩` of a spacelike framed curve. -/
def spacelikeDelta (ν₁ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s)

lemma spacelikeDelta_def (ν₁ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeDelta ν₁ s = signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) := rfl

@[simp, grind =]
lemma spacelikeDelta_apply (ν₁ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeDelta ν₁ s = signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) := rfl

/-- Speed-like framed curvature function `α(s) = ⟨γ'(s), μ(s)⟩` of a spacelike framed curve. -/
noncomputable def spacelikeAlpha (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  signedInner (singleTimelikeSign 0) (deriv γ s) (spacelikeMu ν₁ ν₂ s)

lemma spacelikeAlpha_def (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeAlpha γ ν₁ ν₂ s =
      signedInner (singleTimelikeSign 0) (deriv γ s) (spacelikeMu ν₁ ν₂ s) := rfl

@[simp, grind =]
lemma spacelikeAlpha_apply (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    spacelikeAlpha γ ν₁ ν₂ s =
      signedInner (singleTimelikeSign 0) (deriv γ s) (spacelikeMu ν₁ ν₂ s) := rfl

/-- Orthogonality `⟨spacelikeMu ν₁ ν₂ s, ν₁ s⟩ = 0` at every `s`. -/
theorem signedInner_spacelikeMu_nu1 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (ν₁ s) = 0 := by
  rw [spacelikeMu_apply, signedInner_neg_left,
    signedInner_signedCross3_left (isCausalSignVec_singleTimelikeSign 0), neg_zero]

/-- Orthogonality `⟨spacelikeMu ν₁ ν₂ s, ν₂ s⟩ = 0` at every `s`. -/
theorem signedInner_spacelikeMu_nu2 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (ν₂ s) = 0 := by
  rw [spacelikeMu_apply, signedInner_neg_left,
    signedInner_signedCross3_right (isCausalSignVec_singleTimelikeSign 0), neg_zero]

namespace IsSpacelikeFramedCurveOn

variable {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {s : ℝ}

/-- Differentiability of the base curve `γ` at `s ∈ I`. -/
theorem differentiableAt_curve (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ γ s := (h s hs).1

/-- Differentiability of the first normal leg `ν₁` at `s ∈ I`. -/
theorem differentiableAt_nu1 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ ν₁ s := (h s hs).2.1

/-- Differentiability of the second normal leg `ν₂` at `s ∈ I`. -/
theorem differentiableAt_nu2 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ ν₂ s := (h s hs).2.2.1

/-- Orthogonality `⟨ν₁ s, ν₂ s⟩ = 0` at `s ∈ I`. -/
theorem signedInner_nu1_nu2 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 := (h s hs).2.2.2.2.1

/-- Orthogonality `⟨γ'(s), ν₁(s)⟩ = 0` at `s ∈ I`. -/
theorem signedInner_deriv_nu1 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 := (h s hs).2.2.2.2.2.1

/-- Orthogonality `⟨γ'(s), ν₂(s)⟩ = 0` at `s ∈ I`. -/
theorem signedInner_deriv_nu2 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0 := (h s hs).2.2.2.2.2.2

/-- Causal sign dichotomy `spacelikeDelta ν₁ s = 1 ∨ spacelikeDelta ν₁ s = -1` at `s ∈ I`. -/
theorem spacelikeDelta_eq_one_or_neg_one (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    spacelikeDelta ν₁ s = 1 ∨ spacelikeDelta ν₁ s = -1 :=
  (h s hs).2.2.2.1.elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1)

/-- Unit-sign identity `spacelikeDelta ν₁ s ^ 2 = 1` at `s ∈ I`. -/
theorem spacelikeDelta_sq (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    spacelikeDelta ν₁ s ^ 2 = 1 := by
  rcases h.spacelikeDelta_eq_one_or_neg_one hs with h1 | h1 <;> rw [h1] <;> norm_num

/-- Nonvanishing of `spacelikeDelta ν₁ s` at `s ∈ I`. -/
theorem spacelikeDelta_ne_zero (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    spacelikeDelta ν₁ s ≠ 0 := fun hz ↦ by
  have hsq := h.spacelikeDelta_sq hs; rw [hz] at hsq; norm_num at hsq

/-- Opposite-sign self-pairing `⟨ν₂ s, ν₂ s⟩ = -spacelikeDelta ν₁ s` at `s ∈ I`. -/
theorem signedInner_nu2_self (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = -spacelikeDelta ν₁ s := by
  rw [spacelikeDelta_apply]
  rcases (h s hs).2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; norm_num

/-- `spacelikeMu ν₁ ν₂ s` is a unit spacelike vector (`⟨μ s, μ s⟩ = 1`) at `s ∈ I`. -/
theorem signedInner_mu_self (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (spacelikeMu ν₁ ν₂ s) = 1 := by
  rw [spacelikeMu_apply, lorentzInner_lorentzCross_self, h.signedInner_nu1_nu2 hs,
    h.signedInner_nu2_self hs, ← spacelikeDelta_apply]
  linear_combination h.spacelikeDelta_sq hs

/-- Lorentz norm `‖μ(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_mu (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one (by rw [h.signedInner_mu_self hs, abs_one])

/-- Lorentz norm `‖ν₁(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_nu1 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (ν₁ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one <| by
    rw [← spacelikeDelta_apply]
    rcases h.spacelikeDelta_eq_one_or_neg_one hs with h1 | h1 <;> rw [h1] <;> norm_num

/-- Lorentz norm `‖ν₂(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_nu2 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (ν₂ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one <| by
    rw [h.signedInner_nu2_self hs, abs_neg]
    rcases h.spacelikeDelta_eq_one_or_neg_one hs with h1 | h1 <;> rw [h1] <;> norm_num

/-- The moving frame `![μ s, ν₁ s, ν₂ s]` is pseudo-orthonormal with causal signs
`![1, spacelikeDelta ν₁ s, -spacelikeDelta ν₁ s]`. -/
theorem isPseudoOrthonormalFrame (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    IsPseudoOrthonormalFrame (singleTimelikeSign 0)
      ![1, spacelikeDelta ν₁ s, -spacelikeDelta ν₁ s] ![spacelikeMu ν₁ ν₂ s, ν₁ s, ν₂ s] := by
  refine ⟨fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i
    · norm_num
    · exact h.spacelikeDelta_sq hs
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, neg_sq]
      exact h.spacelikeDelta_sq hs
  · fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.reduceFinMk, ite_true, ite_false,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · exact h.signedInner_mu_self hs
    · exact signedInner_spacelikeMu_nu1 ν₁ ν₂ s
    · exact signedInner_spacelikeMu_nu2 ν₁ ν₂ s
    · rw [signedInner_comm]; exact signedInner_spacelikeMu_nu1 ν₁ ν₂ s
    · rfl
    · exact h.signedInner_nu1_nu2 hs
    · rw [signedInner_comm]; exact signedInner_spacelikeMu_nu2 ν₁ ν₂ s
    · rw [signedInner_comm]; exact h.signedInner_nu1_nu2 hs
    · exact h.signedInner_nu2_self hs

/-- Unique coordinate expansion of any vector `v : Fin 3 → ℝ` in `![μ s, ν₁ s, ν₂ s]`. -/
theorem vec_expansion (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) (v : Fin 3 → ℝ) :
    v = signedInner (singleTimelikeSign 0) v (spacelikeMu ν₁ ν₂ s) • spacelikeMu ν₁ ν₂ s +
      (spacelikeDelta ν₁ s * signedInner (singleTimelikeSign 0) v (ν₁ s)) • ν₁ s +
      (-spacelikeDelta ν₁ s * signedInner (singleTimelikeSign 0) v (ν₂ s)) • ν₂ s := by
  have hexp := eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0)
    (h.isPseudoOrthonormalFrame hs) v
  rw [Fin.sum_univ_three] at hexp
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dualOneForm_apply, one_mul] at hexp
  exact hexp

/-- Cross product identity `μ(s) ×ₗ ν₁(s) = -δ(s) • ν₂(s)`. -/
theorem cross_mu_nu1 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    -signedCross3 (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (ν₁ s) =
      -(spacelikeDelta ν₁ s) • ν₂ s := by
  rw [spacelikeMu_apply, lorentzCross_lorentzCross_left, signedInner_comm,
    h.signedInner_nu1_nu2 hs, zero_smul, zero_sub, ← spacelikeDelta_apply, neg_smul]

/-- Cross product identity `μ(s) ×ₗ ν₂(s) = -δ(s) • ν₁(s)`. -/
theorem cross_mu_nu2 (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    -signedCross3 (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (ν₂ s) =
      -(spacelikeDelta ν₁ s) • ν₁ s := by
  rw [spacelikeMu_apply, lorentzCross_lorentzCross_left, h.signedInner_nu2_self hs,
    h.signedInner_nu1_nu2 hs, zero_smul, sub_zero]

/-- Determinant of the spacelike moving frame `![μ s, ν₁ s, ν₂ s]` equals `+1`. -/
theorem det_triad (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    Matrix.det ![spacelikeMu ν₁ ν₂ s, ν₁ s, ν₂ s] = 1 := by
  rw [← lorentzInner_lorentzCross_eq_det, h.cross_mu_nu1 hs, signedInner_smul_left,
    h.signedInner_nu2_self hs]
  linear_combination h.spacelikeDelta_sq hs

/-- Velocity formula `γ'(s) = α(s) • μ(s)` at every `s ∈ I`. -/
theorem deriv_curve_eq (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    deriv γ s = spacelikeAlpha γ ν₁ ν₂ s • spacelikeMu ν₁ ν₂ s := by
  have hexp := h.vec_expansion hs (deriv γ s)
  simpa only [h.signedInner_deriv_nu1 hs, h.signedInner_deriv_nu2 hs, mul_zero, zero_smul,
    add_zero, ← spacelikeAlpha_apply] using hexp

/-- `HasDerivAt γ (α(s) • μ(s)) s` at every `s ∈ I`. -/
theorem hasDerivAt_curve (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    HasDerivAt γ (spacelikeAlpha γ ν₁ ν₂ s • spacelikeMu ν₁ ν₂ s) s := by
  rw [← h.deriv_curve_eq hs]
  exact (h.differentiableAt_curve hs).hasDerivAt

/-- Singular-point characterization: `γ'(s) = 0 ↔ α(s) = 0` at every `s ∈ I`. -/
theorem deriv_eq_zero_iff (h : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    deriv γ s = 0 ↔ spacelikeAlpha γ ν₁ ν₂ s = 0 := by
  rw [h.deriv_curve_eq hs, smul_eq_zero]
  refine ⟨fun hsm ↦ hsm.elim id fun hmu ↦ ?_, Or.inl⟩
  have h1 := h.signedInner_mu_self hs
  rw [hmu, signedInner_zero_left] at h1
  norm_num at h1

end IsSpacelikeFramedCurveOn

/-- Frenet-type derivative equations for a spacelike moving frame `(ν₁, ν₂)` on `I ⊆ ℝ` with
curvature functions `(l₁, l₂, l₃)` and causal sign `δ(s) = ⟨ν₁(s), ν₁(s)⟩`. -/
def HasSpacelikeFrenetOn (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) : Prop :=
  ∀ s ∈ I,
    HasDerivAt (spacelikeMu ν₁ ν₂)
      (-(spacelikeDelta ν₁ s * l₂ s) • ν₁ s + (spacelikeDelta ν₁ s * l₃ s) • ν₂ s) s ∧
    HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
    HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s

lemma hasSpacelikeFrenetOn_def (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) :
    HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ =
      (∀ s ∈ I,
        HasDerivAt (spacelikeMu ν₁ ν₂)
          (-(spacelikeDelta ν₁ s * l₂ s) • ν₁ s + (spacelikeDelta ν₁ s * l₃ s) • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s) := rfl

@[simp, grind =]
lemma hasSpacelikeFrenetOn_iff (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) :
    HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ ↔
      ∀ s ∈ I,
        HasDerivAt (spacelikeMu ν₁ ν₂)
          (-(spacelikeDelta ν₁ s * l₂ s) • ν₁ s + (spacelikeDelta ν₁ s * l₃ s) • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s := Iff.rfl

/-- General curvature extraction `l₁(s) = -δ(s) ⟨ν₁'(s), ν₂(s)⟩` for a spacelike framed curve
satisfying the Frenet-type equations. -/
theorem l₁_eq_neg_spacelikeDelta_mul_inner {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hs : s ∈ I) :
    l₁ s = -spacelikeDelta ν₁ s * signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s) := by
  rw [(hf s hs).2.1.deriv, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    signedInner_spacelikeMu_nu2, hγ.signedInner_nu2_self hs]
  linear_combination -l₁ s * hγ.spacelikeDelta_sq hs

/-- When `δ(s) = -1` (`ν₁` timelike, `ν₂` spacelike), `l₁(s)` reduces to `⟨ν₁'(s), ν₂(s)⟩`. -/
theorem l₁_eq_of_spacelikeDelta_eq_neg_one {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hs : s ∈ I)
    (hδ : spacelikeDelta ν₁ s = -1) :
    l₁ s = signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s) := by
  rw [l₁_eq_neg_spacelikeDelta_mul_inner hγ hf hs, hδ]; ring

/-- Curvature extraction `l₂(s) = ⟨ν₁'(s), μ(s)⟩` for a spacelike framed curve. -/
theorem l₂_eq_spacelikeFrenet_inner {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hs : s ∈ I) :
    l₂ s = signedInner (singleTimelikeSign 0) (deriv ν₁ s) (spacelikeMu ν₁ ν₂ s) := by
  rw [(hf s hs).2.1.deriv, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    hγ.signedInner_mu_self hs, signedInner_comm, signedInner_spacelikeMu_nu2]
  ring

/-- Curvature extraction `l₃(s) = ⟨ν₂'(s), μ(s)⟩` for a spacelike framed curve. -/
theorem l₃_eq_spacelikeFrenet_inner {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hs : s ∈ I) :
    l₃ s = signedInner (singleTimelikeSign 0) (deriv ν₂ s) (spacelikeMu ν₁ ν₂ s) := by
  rw [(hf s hs).2.2.deriv, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    hγ.signedInner_mu_self hs, signedInner_comm, signedInner_spacelikeMu_nu1]
  ring

/-- Every spacelike framed curve on a set `I` with unique derivatives satisfies the Frenet-type
equations with canonical curvatures `(l₁, l₂, l₃)` where `l₁ s = -δ s * ⟨ν₁' s, ν₂ s⟩`. -/
theorem hasSpacelikeFrenetOn_of_isSpacelikeFramedCurveOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) :
    HasSpacelikeFrenetOn I ν₁ ν₂
      (fun s ↦ -spacelikeDelta ν₁ s * signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s))
      (fun s ↦ signedInner (singleTimelikeSign 0) (deriv ν₁ s) (spacelikeMu ν₁ ν₂ s))
      (fun s ↦ signedInner (singleTimelikeSign 0) (deriv ν₂ s) (spacelikeMu ν₁ ν₂ s)) := by
  intro s hs
  have hd1 := hγ.differentiableAt_nu1 hs
  have hd2 := hγ.differentiableAt_nu2 hs
  have hmu_d := hasDerivAt_lorentzCross hd1.hasDerivAt hd2.hasDerivAt
  have h11 : signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₁ s) = 0 :=
    signedInner_deriv_self_eq_zero_of_sign hI hs hd1 fun r hr ↦
      hγ.spacelikeDelta_eq_one_or_neg_one hr
  have h22 : signedInner (singleTimelikeSign 0) (deriv ν₂ s) (ν₂ s) = 0 :=
    signedInner_deriv_self_eq_zero_of_sign hI hs hd2 fun r hr ↦ by
      rw [hγ.signedInner_nu2_self hr]
      exact (hγ.spacelikeDelta_eq_one_or_neg_one hr).elim (fun h1 ↦ Or.inr (by rw [h1]))
        (fun h1 ↦ Or.inl (by rw [h1, neg_neg]))
  have h12 := signedInner_deriv_eq_zero_of_const_on hI hs hd1 hd2
    (fun r hr ↦ hγ.signedInner_nu1_nu2 hr)
  have hmumu : signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s)
      (spacelikeMu ν₁ ν₂ s) = 0 := by
    have hm2 := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt
      hmu_d.differentiableAt (fun r hr ↦ hγ.signedInner_mu_self hr)
    change signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) (spacelikeMu ν₁ ν₂ s) +
      signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s)
        (deriv (spacelikeMu ν₁ ν₂) s) = 0 at hm2
    rw [signedInner_comm (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s)] at hm2
    linarith
  have hmu1 := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt hd1
    (fun r _ ↦ signedInner_spacelikeMu_nu1 ν₁ ν₂ r)
  have hmu2 := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt hd2
    (fun r _ ↦ signedInner_spacelikeMu_nu2 ν₁ ν₂ r)
  change HasDerivAt (spacelikeMu ν₁ ν₂) _ s at hmu_d
  refine ⟨hmu_d.differentiableAt.hasDerivAt.congr_deriv ?_, hd1.hasDerivAt.congr_deriv ?_,
    hd2.hasDerivAt.congr_deriv ?_⟩
  · have hexp := hγ.vec_expansion hs (deriv (spacelikeMu ν₁ ν₂) s)
    have hmu1' : signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) (ν₁ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (spacelikeMu ν₁ ν₂ s) := by
      change signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) (ν₁ s) +
        signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (deriv ν₁ s) = 0 at hmu1
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₁ s)]; linarith
    have hmu2' : signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) (ν₂ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₂ s) (spacelikeMu ν₁ ν₂ s) := by
      change signedInner (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) (ν₂ s) +
        signedInner (singleTimelikeSign 0) (spacelikeMu ν₁ ν₂ s) (deriv ν₂ s) = 0 at hmu2
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₂ s)]; linarith
    rw [hmumu, hmu1', hmu2', zero_smul, zero_add] at hexp
    rw [hexp]; dsimp only; module
  · have hexp := hγ.vec_expansion hs (deriv ν₁ s)
    rw [h11, mul_zero, zero_smul, add_zero] at hexp
    rw [hexp]
  · have hexp := hγ.vec_expansion hs (deriv ν₂ s)
    have h21 : signedInner (singleTimelikeSign 0) (deriv ν₂ s) (ν₁ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s) := by
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₂ s)]; linarith
    rw [h22, h21, mul_zero, zero_smul, add_zero] at hexp
    rw [hexp]; dsimp only; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Existence of Frenet-type curvatures `(l₁, l₂, l₃)` for every spacelike framed curve on `I`
with `UniqueDiffOn ℝ I`. -/
theorem exists_hasSpacelikeFrenetOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) :
    ∃ l₁ l₂ l₃ : ℝ → ℝ, HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ :=
  ⟨_, _, _, hasSpacelikeFrenetOn_of_isSpacelikeFramedCurveOn hI hγ⟩

/-- Counterexample showing that when `δ(s) = +1` (`ν₁` spacelike, `ν₂` timelike), the relation
`l₁(s) = ⟨ν₁'(s), ν₂(s)⟩` fails with the opposite sign `-1 ≠ 1`. -/
theorem spacelike_printed_l1_sign_counterexample :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧
      HasSpacelikeFrenetOn Set.univ ν₁ ν₂ l₁ l₂ l₃ ∧
      spacelikeDelta ν₁ 0 = 1 ∧
      l₁ 0 ≠ signedInner (singleTimelikeSign 0) (deriv ν₁ 0) (ν₂ 0) := by
  let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, 0, s]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.sinh s, Real.cosh s, 0]
  let ν₂ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.cosh s, Real.sinh s, 0]
  have hdγ : ∀ s, HasDerivAt γ ![0, 0, 1] s := fun s ↦
    hasDerivAt_vec3 (hasDerivAt_const s 0) (hasDerivAt_const s 0) (hasDerivAt_id s)
  have hd1 : ∀ s, HasDerivAt ν₁ (ν₂ s) s := fun s ↦
    hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s) (hasDerivAt_const s 0)
  have hd2 : ∀ s, HasDerivAt ν₂ (ν₁ s) s := fun s ↦
    hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s) (hasDerivAt_const s 0)
  have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![0, 0, -1] := fun s ↦ by
    rw [spacelikeMu_apply, lorentzCross_vec3]; ext i; fin_cases i
    · simp
    · simp
    · change Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s = -1
      linear_combination -Real.cosh_sq_sub_sinh_sq s
  have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    refine ⟨(hdγ s).differentiableAt, (hd1 s).differentiableAt, (hd2 s).differentiableAt,
      Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [lorentzInner_vec3]; linear_combination Real.cosh_sq_sub_sinh_sq s
    · rw [lorentzInner_vec3]; linear_combination -Real.cosh_sq_sub_sinh_sq s
    · rw [lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
  refine ⟨γ, ν₁, ν₂, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, hframed, fun s _ ↦ ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [show spacelikeMu ν₁ ν₂ = fun _ ↦ ![0, 0, (-1 : ℝ)] from funext hmu]
      simpa using hasDerivAt_const s (![0, 0, (-1 : ℝ)])
    · simpa using hd1 s
    · simpa using hd2 s
  · rw [spacelikeDelta_apply, lorentzInner_vec3]; norm_num
  · rw [(hd1 0).deriv, lorentzInner_vec3]; norm_num

end SpacelikeFramed

/-! ### 2. Timelike Framed Curves -/

section TimelikeFramed

/-- A curve `γ : ℝ → Fin 3 → ℝ` equipped with moving frame legs `ν₁, ν₂ : ℝ → Fin 3 → ℝ` on
`I ⊆ ℝ` is a timelike framed curve if `γ, ν₁, ν₂` are differentiable at every `s ∈ I`,
`(ν₁ s, ν₂ s)` is a Lorentz-orthonormal spacelike pair, and `γ'(s)` is orthogonal to both
`ν₁ s` and `ν₂ s`. -/
def IsTimelikeFramedCurveOn (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ I,
    DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
    signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1 ∧
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0

lemma isTimelikeFramedCurveOn_def (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) :
    IsTimelikeFramedCurveOn I γ ν₁ ν₂ =
      (∀ s ∈ I, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
        signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1 ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0) := rfl

@[simp, grind =]
lemma isTimelikeFramedCurveOn_iff (I : Set ℝ) (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) :
    IsTimelikeFramedCurveOn I γ ν₁ ν₂ ↔
      ∀ s ∈ I, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ ν₁ s ∧ DifferentiableAt ℝ ν₂ s ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 ∧
        signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1 ∧
        signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 ∧
        signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0 := Iff.rfl

/-- A curve `γ : ℝ → Fin 3 → ℝ` is a timelike framed type curve on `I` if there exist moving
frame legs `ν₁, ν₂` making `(γ, ν₁, ν₂)` a timelike framed curve on `I`. -/
def IsTimelikeFramedTypeCurveOn (I : Set ℝ) (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ ν₁ ν₂, IsTimelikeFramedCurveOn I γ ν₁ ν₂

lemma isTimelikeFramedTypeCurveOn_def (I : Set ℝ) (γ : ℝ → Fin 3 → ℝ) :
    IsTimelikeFramedTypeCurveOn I γ = (∃ ν₁ ν₂, IsTimelikeFramedCurveOn I γ ν₁ ν₂) := rfl

@[simp, grind =]
lemma isTimelikeFramedTypeCurveOn_iff (I : Set ℝ) (γ : ℝ → Fin 3 → ℝ) :
    IsTimelikeFramedTypeCurveOn I γ ↔ ∃ ν₁ ν₂, IsTimelikeFramedCurveOn I γ ν₁ ν₂ := Iff.rfl

/-- Generalized tangent vector `μ(s) = ν₁(s) ×ₗ ν₂(s)` of a timelike framed curve. -/
def timelikeMu (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s)

lemma timelikeMu_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    timelikeMu ν₁ ν₂ s = -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s) := rfl

@[simp, grind =]
lemma timelikeMu_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    timelikeMu ν₁ ν₂ s = -signedCross3 (singleTimelikeSign 0) (ν₁ s) (ν₂ s) := rfl

/-- Speed-like framed curvature function `α(s) = -⟨γ'(s), μ(s)⟩` of a timelike framed curve. -/
noncomputable def timelikeAlpha (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  -signedInner (singleTimelikeSign 0) (deriv γ s) (timelikeMu ν₁ ν₂ s)

lemma timelikeAlpha_def (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    timelikeAlpha γ ν₁ ν₂ s =
      -signedInner (singleTimelikeSign 0) (deriv γ s) (timelikeMu ν₁ ν₂ s) := rfl

@[simp, grind =]
lemma timelikeAlpha_apply (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    timelikeAlpha γ ν₁ ν₂ s =
      -signedInner (singleTimelikeSign 0) (deriv γ s) (timelikeMu ν₁ ν₂ s) := rfl

/-- Orthogonality `⟨timelikeMu ν₁ ν₂ s, ν₁ s⟩ = 0` at every `s`. -/
theorem signedInner_timelikeMu_nu1 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₁ s) = 0 := by
  rw [timelikeMu_apply, signedInner_neg_left,
    signedInner_signedCross3_left (isCausalSignVec_singleTimelikeSign 0), neg_zero]

/-- Orthogonality `⟨timelikeMu ν₁ ν₂ s, ν₂ s⟩ = 0` at every `s`. -/
theorem signedInner_timelikeMu_nu2 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₂ s) = 0 := by
  rw [timelikeMu_apply, signedInner_neg_left,
    signedInner_signedCross3_right (isCausalSignVec_singleTimelikeSign 0), neg_zero]

namespace IsTimelikeFramedCurveOn

variable {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {s : ℝ}

/-- Differentiability of the base curve `γ` at `s ∈ I`. -/
theorem differentiableAt_curve (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ γ s := (h s hs).1

/-- Differentiability of the first normal leg `ν₁` at `s ∈ I`. -/
theorem differentiableAt_nu1 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ ν₁ s := (h s hs).2.1

/-- Differentiability of the second normal leg `ν₂` at `s ∈ I`. -/
theorem differentiableAt_nu2 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    DifferentiableAt ℝ ν₂ s := (h s hs).2.2.1

/-- Unit spacelike pairing `⟨ν₁ s, ν₁ s⟩ = 1` at `s ∈ I`. -/
theorem signedInner_nu1_self (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₁ s) = 1 := (h s hs).2.2.2.1

/-- Unit spacelike pairing `⟨ν₂ s, ν₂ s⟩ = 1` at `s ∈ I`. -/
theorem signedInner_nu2_self (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (ν₂ s) (ν₂ s) = 1 := (h s hs).2.2.2.2.1

/-- Orthogonality `⟨ν₁ s, ν₂ s⟩ = 0` at `s ∈ I`. -/
theorem signedInner_nu1_nu2 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (ν₁ s) (ν₂ s) = 0 := (h s hs).2.2.2.2.2.1

/-- Orthogonality `⟨γ'(s), ν₁(s)⟩ = 0` at `s ∈ I`. -/
theorem signedInner_deriv_nu1 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₁ s) = 0 := (h s hs).2.2.2.2.2.2.1

/-- Orthogonality `⟨γ'(s), ν₂(s)⟩ = 0` at `s ∈ I`. -/
theorem signedInner_deriv_nu2 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (deriv γ s) (ν₂ s) = 0 := (h s hs).2.2.2.2.2.2.2

/-- `timelikeMu ν₁ ν₂ s` is a unit timelike vector (`⟨μ s, μ s⟩ = -1`) at `s ∈ I`. -/
theorem signedInner_mu_self (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (timelikeMu ν₁ ν₂ s) = -1 := by
  rw [timelikeMu_apply, lorentzInner_lorentzCross_self, h.signedInner_nu1_nu2 hs,
    h.signedInner_nu1_self hs, h.signedInner_nu2_self hs]
  norm_num

/-- Lorentz norm `‖μ(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_mu (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one (by rw [h.signedInner_mu_self hs]; norm_num)

/-- Lorentz norm `‖ν₁(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_nu1 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (ν₁ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one (by rw [h.signedInner_nu1_self hs, abs_one])

/-- Lorentz norm `‖ν₂(s)‖ = 1` at `s ∈ I`. -/
theorem signedNorm_nu2 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (ν₂ s) = 1 :=
  signedNorm_eq_one_of_abs_inner_eq_one (by rw [h.signedInner_nu2_self hs, abs_one])

/-- The moving frame `![μ s, ν₁ s, ν₂ s]` is pseudo-orthonormal with causal signs `![-1, 1, 1]`. -/
theorem isPseudoOrthonormalFrame (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    IsPseudoOrthonormalFrame (singleTimelikeSign 0) ![-1, 1, 1]
      ![timelikeMu ν₁ ν₂ s, ν₁ s, ν₂ s] := by
  refine ⟨fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.reduceFinMk, ite_true, ite_false,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · exact h.signedInner_mu_self hs
    · exact signedInner_timelikeMu_nu1 ν₁ ν₂ s
    · exact signedInner_timelikeMu_nu2 ν₁ ν₂ s
    · rw [signedInner_comm]; exact signedInner_timelikeMu_nu1 ν₁ ν₂ s
    · exact h.signedInner_nu1_self hs
    · exact h.signedInner_nu1_nu2 hs
    · rw [signedInner_comm]; exact signedInner_timelikeMu_nu2 ν₁ ν₂ s
    · rw [signedInner_comm]; exact h.signedInner_nu1_nu2 hs
    · exact h.signedInner_nu2_self hs

/-- Unique coordinate expansion of any vector `v : Fin 3 → ℝ` in `![μ s, ν₁ s, ν₂ s]`. -/
theorem vec_expansion (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) (v : Fin 3 → ℝ) :
    v = (-signedInner (singleTimelikeSign 0) v (timelikeMu ν₁ ν₂ s)) • timelikeMu ν₁ ν₂ s +
      signedInner (singleTimelikeSign 0) v (ν₁ s) • ν₁ s +
      signedInner (singleTimelikeSign 0) v (ν₂ s) • ν₂ s := by
  have hexp := eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0)
    (h.isPseudoOrthonormalFrame hs) v
  rw [Fin.sum_univ_three] at hexp
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dualOneForm_apply, one_mul, neg_one_mul] at hexp
  exact hexp

/-- Cross product identity `μ(s) ×ₗ ν₁(s) = -ν₂(s)`. -/
theorem cross_mu_nu1 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    -signedCross3 (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₁ s) = -ν₂ s := by
  rw [timelikeMu_apply, lorentzCross_lorentzCross_left, signedInner_comm,
    h.signedInner_nu1_nu2 hs, h.signedInner_nu1_self hs, zero_smul, one_smul, zero_sub]

/-- Cross product identity `μ(s) ×ₗ ν₂(s) = ν₁(s)`. -/
theorem cross_mu_nu2 (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    -signedCross3 (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (ν₂ s) = ν₁ s := by
  rw [timelikeMu_apply, lorentzCross_lorentzCross_left, h.signedInner_nu2_self hs,
    h.signedInner_nu1_nu2 hs, one_smul, zero_smul, sub_zero]

/-- Determinant of the timelike moving frame `![μ s, ν₁ s, ν₂ s]` equals `-1`. -/
theorem det_triad (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    Matrix.det ![timelikeMu ν₁ ν₂ s, ν₁ s, ν₂ s] = -1 := by
  rw [← lorentzInner_lorentzCross_eq_det, h.cross_mu_nu1 hs, signedInner_neg_left,
    h.signedInner_nu2_self hs]

/-- Velocity formula `γ'(s) = α(s) • μ(s)` at every `s ∈ I`. -/
theorem deriv_curve_eq (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    deriv γ s = timelikeAlpha γ ν₁ ν₂ s • timelikeMu ν₁ ν₂ s := by
  have hexp := h.vec_expansion hs (deriv γ s)
  simpa only [h.signedInner_deriv_nu1 hs, h.signedInner_deriv_nu2 hs, zero_smul, add_zero,
    ← timelikeAlpha_apply] using hexp

/-- `HasDerivAt γ (α(s) • μ(s)) s` at every `s ∈ I`. -/
theorem hasDerivAt_curve (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    HasDerivAt γ (timelikeAlpha γ ν₁ ν₂ s • timelikeMu ν₁ ν₂ s) s := by
  rw [← h.deriv_curve_eq hs]
  exact (h.differentiableAt_curve hs).hasDerivAt

/-- Singular-point characterization: `γ'(s) = 0 ↔ α(s) = 0` at every `s ∈ I`. -/
theorem deriv_eq_zero_iff (h : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    deriv γ s = 0 ↔ timelikeAlpha γ ν₁ ν₂ s = 0 := by
  rw [h.deriv_curve_eq hs, smul_eq_zero]
  refine ⟨fun hsm ↦ hsm.elim id fun hmu ↦ ?_, Or.inl⟩
  have h1 := h.signedInner_mu_self hs
  rw [hmu, signedInner_zero_left] at h1
  norm_num at h1

end IsTimelikeFramedCurveOn

/-- Frenet-type derivative equations for a timelike moving frame `(ν₁, ν₂)` on `I ⊆ ℝ` with
curvature functions `(l₁, l₂, l₃)`. -/
def HasTimelikeFrenetOn (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) : Prop :=
  ∀ s ∈ I,
    HasDerivAt (timelikeMu ν₁ ν₂) (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
    HasDerivAt ν₁ (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
    HasDerivAt ν₂ (l₃ s • timelikeMu ν₁ ν₂ s - l₁ s • ν₁ s) s

lemma hasTimelikeFrenetOn_def (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) :
    HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ =
      (∀ s ∈ I,
        HasDerivAt (timelikeMu ν₁ ν₂) (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (l₃ s • timelikeMu ν₁ ν₂ s - l₁ s • ν₁ s) s) := rfl

@[simp, grind =]
lemma hasTimelikeFrenetOn_iff (I : Set ℝ) (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (l₁ l₂ l₃ : ℝ → ℝ) :
    HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ ↔
      ∀ s ∈ I,
        HasDerivAt (timelikeMu ν₁ ν₂) (l₂ s • ν₁ s + l₃ s • ν₂ s) s ∧
        HasDerivAt ν₁ (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s ∧
        HasDerivAt ν₂ (l₃ s • timelikeMu ν₁ ν₂ s - l₁ s • ν₁ s) s := Iff.rfl

/-- Curvature extraction `l₁(s) = ⟨ν₁'(s), ν₂(s)⟩` for a timelike framed curve. -/
theorem timelikeFrenet_l₁_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hs : s ∈ I) :
    l₁ s = signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s) := by
  rw [(hf s hs).2.1.deriv, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    signedInner_timelikeMu_nu2, hγ.signedInner_nu2_self hs]
  ring

/-- Curvature extraction `l₂(s) = -⟨ν₁'(s), μ(s)⟩` for a timelike framed curve. -/
theorem timelikeFrenet_l₂_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hs : s ∈ I) :
    l₂ s = -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (timelikeMu ν₁ ν₂ s) := by
  rw [(hf s hs).2.1.deriv, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    hγ.signedInner_mu_self hs, signedInner_comm, signedInner_timelikeMu_nu2]
  ring

/-- Curvature extraction `l₃(s) = -⟨ν₂'(s), μ(s)⟩` for a timelike framed curve. -/
theorem timelikeFrenet_l₃_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ : ℝ → ℝ} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hs : s ∈ I) :
    l₃ s = -signedInner (singleTimelikeSign 0) (deriv ν₂ s) (timelikeMu ν₁ ν₂ s) := by
  rw [(hf s hs).2.2.deriv, signedInner_sub_left, signedInner_smul_left, signedInner_smul_left,
    hγ.signedInner_mu_self hs, signedInner_comm, signedInner_timelikeMu_nu1]
  ring

/-- Every timelike framed curve on a set `I` with unique derivatives satisfies the Frenet-type
equations with canonical curvatures `(l₁, l₂, l₃)`. -/
theorem hasTimelikeFrenetOn_of_isTimelikeFramedCurveOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) :
    HasTimelikeFrenetOn I ν₁ ν₂
      (fun s ↦ signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s))
      (fun s ↦ -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (timelikeMu ν₁ ν₂ s))
      (fun s ↦ -signedInner (singleTimelikeSign 0) (deriv ν₂ s) (timelikeMu ν₁ ν₂ s)) := by
  intro s hs
  have hd1 := hγ.differentiableAt_nu1 hs
  have hd2 := hγ.differentiableAt_nu2 hs
  have hmu_d := hasDerivAt_lorentzCross hd1.hasDerivAt hd2.hasDerivAt
  have h11 : signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₁ s) = 0 := by
    have h := signedInner_deriv_eq_zero_of_const_on hI hs hd1 hd1
      (fun r hr ↦ hγ.signedInner_nu1_self hr)
    rw [signedInner_comm (singleTimelikeSign 0) (ν₁ s)] at h
    linarith
  have h22 : signedInner (singleTimelikeSign 0) (deriv ν₂ s) (ν₂ s) = 0 := by
    have h := signedInner_deriv_eq_zero_of_const_on hI hs hd2 hd2
      (fun r hr ↦ hγ.signedInner_nu2_self hr)
    rw [signedInner_comm (singleTimelikeSign 0) (ν₂ s)] at h
    linarith
  have h12 := signedInner_deriv_eq_zero_of_const_on hI hs hd1 hd2
    (fun r hr ↦ hγ.signedInner_nu1_nu2 hr)
  have hmumu : signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s)
      (timelikeMu ν₁ ν₂ s) = 0 := by
    have h := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt
      hmu_d.differentiableAt (fun r hr ↦ hγ.signedInner_mu_self hr)
    change signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) (timelikeMu ν₁ ν₂ s) +
      signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s)
        (deriv (timelikeMu ν₁ ν₂) s) = 0 at h
    rw [signedInner_comm (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s)] at h
    linarith
  have hmu1 := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt hd1
    (fun r _ ↦ signedInner_timelikeMu_nu1 ν₁ ν₂ r)
  have hmu2 := signedInner_deriv_eq_zero_of_const_on hI hs hmu_d.differentiableAt hd2
    (fun r _ ↦ signedInner_timelikeMu_nu2 ν₁ ν₂ r)
  change HasDerivAt (timelikeMu ν₁ ν₂) _ s at hmu_d
  refine ⟨hmu_d.differentiableAt.hasDerivAt.congr_deriv ?_, hd1.hasDerivAt.congr_deriv ?_,
    hd2.hasDerivAt.congr_deriv ?_⟩
  · have hexp := hγ.vec_expansion hs (deriv (timelikeMu ν₁ ν₂) s)
    have hmu1' : signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) (ν₁ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (timelikeMu ν₁ ν₂ s) := by
      change signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) (ν₁ s) +
        signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (deriv ν₁ s) = 0 at hmu1
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₁ s)]; linarith
    have hmu2' : signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) (ν₂ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₂ s) (timelikeMu ν₁ ν₂ s) := by
      change signedInner (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) (ν₂ s) +
        signedInner (singleTimelikeSign 0) (timelikeMu ν₁ ν₂ s) (deriv ν₂ s) = 0 at hmu2
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₂ s)]; linarith
    rw [hmumu, hmu1', hmu2'] at hexp; rw [hexp]; dsimp only; module
  · have hexp := hγ.vec_expansion hs (deriv ν₁ s)
    rw [h11] at hexp; rw [hexp]; dsimp only; module
  · have hexp := hγ.vec_expansion hs (deriv ν₂ s)
    have h21 : signedInner (singleTimelikeSign 0) (deriv ν₂ s) (ν₁ s) =
        -signedInner (singleTimelikeSign 0) (deriv ν₁ s) (ν₂ s) := by
      rw [signedInner_comm (singleTimelikeSign 0) (deriv ν₂ s)]; linarith
    rw [h22, h21] at hexp; rw [hexp]; dsimp only; module

/-- Existence of Frenet-type curvatures `(l₁, l₂, l₃)` for every timelike framed curve on `I`
with `UniqueDiffOn ℝ I`. -/
theorem exists_hasTimelikeFrenetOn {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) :
    ∃ l₁ l₂ l₃ : ℝ → ℝ, HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃ :=
  ⟨_, _, _, hasTimelikeFrenetOn_of_isTimelikeFramedCurveOn hI hγ⟩

/-- Classical Lorentzian first curvature `κ(s) = ‖γ'(s) ×ₗ γ''(s)‖ / ‖γ'(s)‖³` of a curve
`γ : ℝ → Fin 3 → ℝ`. -/
noncomputable def lorentzCurvature (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  signedNorm (singleTimelikeSign 0)
      (-signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s)) /
    signedNorm (singleTimelikeSign 0) (deriv γ s) ^ 3

lemma lorentzCurvature_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    lorentzCurvature γ s =
      signedNorm (singleTimelikeSign 0)
          (-signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s)) /
        signedNorm (singleTimelikeSign 0) (deriv γ s) ^ 3 := rfl

/-- Classical Lorentzian torsion `τ(s) = det(γ'(s), γ''(s), γ'''(s)) / ‖γ'(s) ×ₗ γ''(s)‖²` of a
curve `γ : ℝ → Fin 3 → ℝ`. -/
noncomputable def lorentzTorsion (γ : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  Matrix.det ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s] /
    signedNorm (singleTimelikeSign 0)
      (-signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s)) ^ 2

lemma lorentzTorsion_def (γ : ℝ → Fin 3 → ℝ) (s : ℝ) :
    lorentzTorsion γ s =
      Matrix.det ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s] /
        signedNorm (singleTimelikeSign 0)
          (-signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s)) ^ 2 := rfl

end TimelikeFramed

end Papers.arxiv_2311_17418
