module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14021.ProximalMapping

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Kurdyka-Łojasiewicz Inequality, Slope Characterizations, and Local Sharpness

Formalizes Definition 8, Proposition 3, the
quadratic KL example (`13_arxiv.tex:834`), and Appendix A — Lemma 6
and Theorem 3 — of Bednarczuk, Bruccola, Scrivanti, and Tran,
*Forward-Backward algorithms for weakly convex problems* (`arXiv:2303.14021v1`,
`13_arxiv.tex`), strictly inside
`namespace Papers.arxiv_2303_14021` under standard Lean axioms.

## Main declarations

* `IsDesingularisation`, `isDesingularisation_const_mul`, `liftDesingularisation`,
  `liftDesingularisationOn`, `subdiffNormInf`, `subdiffNormInf_liftDesingularisation_ge_of_nonneg`,
  `subdiffNormInf_eq_descendingSlope`, `HasProxKLAt`: desingularisation class `\mathcal{K}(0, r₀)`,
  global and `[0, r₀)`-restricted extended-real compositions, minimal proximal subgradient norm
  and descending-slope equality on Hilbert spaces, and Definition 8.
* `thm_sh_versus_kl`: Lemma 6 (`\label{thm:sh_versus_kl}`, Appendix A) equating the infimum of
  `(ρ / 2)`-proximal subgradient norms on `[0 < h < r₀]` with the Azé–Corvellec sublevel-quotient
  infimum.
* `thm_stud_ward_half`, `thm_stud_ward`: Theorem 3 (`\label{thm:stud_ward}`, Appendix A) deriving
  local sharpness around `xStar` from uniform proximal subgradient lower bounds on Hilbert spaces.
* `hasProxKLAt_of_local_sharpness`, `cor_sh_versus_kl_i_imp_ii`, `cor_sh_versus_kl_i_imp_ii_global`,
  `cor_sh_versus_kl_ii_imp_i_scaled`, `cor_sh_versus_kl_ii_imp_i_scaled_on`,
  `cor_sh_versus_kl_ii_imp_i_of_one_le`, `exists_hasProxKLAt_and_local_sharpness`,
  `not_cor_sh_versus_kl_ii_imp_i_unscaled`, `hasProxKLAt_sq`: Proposition 3 equivalence between
  local sharpness and linear-desingularisation proximal KL, joint non-vacuity witness on `ℝ` via
  `h(x) = |x|`, dyadic-arch counterexample to
  unscaled `(ii) ⇒ (i)` when `0 < μ < 1`, and the non-sharp KL example `h(x) = x ^ 2`
  (`13_arxiv.tex:834`).

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `13_arxiv.tex:788`, Definition 8 (`\label{def:KL:2}`, `13_arxiv.tex:790–798`):
  `IsDesingularisation`, `isDesingularisation_const_mul`, `liftDesingularisation`,
  `liftDesingularisationOn`, `subdiffNormInf`, `subdiffNormInf_liftDesingularisation_ge_of_nonneg`,
  `subdiffNormInf_eq_descendingSlope`, `HasProxKLAt`.
* Proposition 3 (`\label{cor:sh_versus_kl}`, `13_arxiv.tex:806–825, 2216–2260`):
  `hasProxKLAt_of_local_sharpness`, `cor_sh_versus_kl_i_imp_ii`, `cor_sh_versus_kl_i_imp_ii_global`,
  `cor_sh_versus_kl_ii_imp_i_scaled`, `cor_sh_versus_kl_ii_imp_i_scaled_on`,
  `cor_sh_versus_kl_ii_imp_i_of_one_le`, `exists_hasProxKLAt_and_local_sharpness`,
  `not_cor_sh_versus_kl_ii_imp_i_unscaled`.
* `13_arxiv.tex:834` (KL without sharpness for `h(x) = x ^ 2`): `hasProxKLAt_sq`.
* Lemma 6 (`\label{thm:sh_versus_kl}`, `13_arxiv.tex:2192–2199`): `thm_sh_versus_kl`.
* Theorem 3 (`\label{thm:stud_ward}`, `13_arxiv.tex:2201–2212`): `thm_stud_ward_half`,
  `thm_stud_ward`.

## Formalization notes

* Definition 8 (`\label{def:KL:2}`, `13_arxiv.tex:788–798`, `arXiv:2303.14021v1`): because
  `IsDesingularisation r₀ φ` constrains `φ` only on `[0, r₀)`, `HasProxKLAt` and
  `cor_sh_versus_kl_i_imp_ii` use `liftDesingularisationOn r₀ φ h` (setting `φ ∘ h` to `⊤`
  whenever `h ∉ [0, r₀)`) so values of `φ` outside `[0, r₀)` cannot shrink `∂_{ρ/2}(φ ∘ h)(x)`.
* Proposition 3 (`\label{cor:sh_versus_kl}`, `13_arxiv.tex:817–825`, `arXiv:2303.14021v1`): for
  `φ(t) = (1 / μ) * t` (`μ > 0`), scaling `h ∈ Γ_ρ(X)` produces `(1 / μ) * h ∈ Γ_{ρ / μ}(X)`, so
  `∂_{ρ / (2 * μ)}((1 / μ) * h)(x) = (1 / μ) • ∂_{ρ / 2} h(x)` rather than `∂_{ρ / 2}((1 / μ) * h)`.
  Consequently `(ii) ⇒ (i)` holds for all `μ > 0` with scaled modulus `ρ / (2 * μ)`
  (`cor_sh_versus_kl_ii_imp_i_scaled`, `cor_sh_versus_kl_ii_imp_i_scaled_on`) and with unscaled
  modulus `ρ / 2` when `1 ≤ μ` or `ρ = 0` (`cor_sh_versus_kl_ii_imp_i_of_one_le`), whereas for
  `0 < μ < 1` (`μ = 1 / 2`, `ρ = 2`) there exists a continuous nonnegative `h ∈ Γ_2(ℝ)` satisfying
  unscaled `(ii)` around `0` while failing local sharpness
  (`not_cor_sh_versus_kl_ii_imp_i_unscaled`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-- Desingularisation predicate on `[0, r₀)`: `0 < r₀`, `φ` is continuous on `[0, r₀)` with
`φ 0 = 0`, and `φ` is differentiable on `(0, r₀)` with continuous strictly positive derivative
`deriv φ`. -/
def IsDesingularisation (r₀ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < r₀ ∧ ContinuousOn φ (Ico 0 r₀) ∧ φ 0 = 0 ∧ DifferentiableOn ℝ φ (Ioo 0 r₀) ∧
    ContinuousOn (deriv φ) (Ioo 0 r₀) ∧ ∀ r ∈ Ioo 0 r₀, 0 < deriv φ r

/-- Definitional unfolding of `IsDesingularisation`. -/
theorem isDesingularisation_def (r₀ : ℝ) (φ : ℝ → ℝ) :
    IsDesingularisation r₀ φ = (0 < r₀ ∧ ContinuousOn φ (Ico 0 r₀) ∧ φ 0 = 0 ∧
      DifferentiableOn ℝ φ (Ioo 0 r₀) ∧ ContinuousOn (deriv φ) (Ioo 0 r₀) ∧
      ∀ r ∈ Ioo 0 r₀, 0 < deriv φ r) := rfl

/-- Equivalence characterization of `IsDesingularisation`. -/
@[simp, grind =]
theorem isDesingularisation_iff {r₀ : ℝ} {φ : ℝ → ℝ} :
    IsDesingularisation r₀ φ ↔ 0 < r₀ ∧ ContinuousOn φ (Ico 0 r₀) ∧ φ 0 = 0 ∧
      DifferentiableOn ℝ φ (Ioo 0 r₀) ∧ ContinuousOn (deriv φ) (Ioo 0 r₀) ∧
      ∀ r ∈ Ioo 0 r₀, 0 < deriv φ r := Iff.rfl

/-- Every positive linear scaling `t ↦ c * t` (`c > 0`, `r₀ > 0`) satisfies
`IsDesingularisation r₀`. -/
theorem isDesingularisation_const_mul {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) :
    IsDesingularisation r₀ (fun t : ℝ ↦ c * t) := by
  have hd : deriv (fun t : ℝ ↦ c * t) = fun _ ↦ c :=
    funext fun t ↦ (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).deriv
  exact ⟨hr₀, (continuous_const.mul continuous_id).continuousOn, mul_zero c,
    fun t _ ↦ (((hasDerivAt_id t).const_mul c).differentiableAt).differentiableWithinAt,
    hd ▸ continuousOn_const, fun _ _ ↦ by rw [hd]; exact hc⟩

/-- Extended-real post-composition sending `⊥ ↦ ⊥`, `(r : ℝ) ↦ (φ r : EReal)`, and `⊤ ↦ ⊤`. -/
def liftDesingularisation {X : Type*} (φ : ℝ → ℝ) (h : X → EReal) (x : X) : EReal :=
  (h x).rec ⊥ (fun r ↦ (φ r : EReal)) ⊤

/-- Definitional unfolding of `liftDesingularisation`. -/
theorem liftDesingularisation_def {X : Type*} (φ : ℝ → ℝ) (h : X → EReal) (x : X) :
    liftDesingularisation φ h x = (h x).rec ⊥ (fun r ↦ (φ r : EReal)) ⊤ := rfl

/-- On a real-valued function `f : X → ℝ`, `liftDesingularisation φ` evaluates to
`(φ (f x) : EReal)`. -/
theorem liftDesingularisation_coe {X : Type*} (φ : ℝ → ℝ) (f : X → ℝ) (x : X) :
    liftDesingularisation φ (fun z ↦ (f z : EReal)) x = (φ (f x) : EReal) := rfl

/-- At finite values of `h` (`h x ≠ ⊥` and `h x ≠ ⊤`), `liftDesingularisation φ h x` equals
`(φ (h x).toReal : EReal)`. -/
theorem liftDesingularisation_of_ne {X : Type*} (φ : ℝ → ℝ) {h : X → EReal} {x : X}
    (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) :
    liftDesingularisation φ h x = (φ (h x).toReal : EReal) := by
  rw [liftDesingularisation_def, ← EReal.coe_toReal htop hbot]; rfl

/-- Extended-real post-composition on `[0, r₀)`, sending `⊥ ↦ ⊥`, `(r : ℝ) ↦ (φ r : EReal)`
when `0 ≤ r < r₀`, `(r : ℝ) ↦ ⊤` otherwise, and `⊤ ↦ ⊤`. -/
def liftDesingularisationOn {X : Type*} (r₀ : ℝ) (φ : ℝ → ℝ) (h : X → EReal) (x : X) : EReal :=
  (h x).rec ⊥ (fun r ↦ if 0 ≤ r ∧ r < r₀ then (φ r : EReal) else ⊤) ⊤

/-- Definitional unfolding of `liftDesingularisationOn`. -/
theorem liftDesingularisationOn_def {X : Type*} (r₀ : ℝ) (φ : ℝ → ℝ) (h : X → EReal) (x : X) :
    liftDesingularisationOn r₀ φ h x =
      (h x).rec ⊥ (fun r ↦ if 0 ≤ r ∧ r < r₀ then (φ r : EReal) else ⊤) ⊤ := rfl

/-- On a real-valued function `f : X → ℝ`, `liftDesingularisationOn r₀ φ` evaluates to
`if 0 ≤ f x ∧ f x < r₀ then (φ (f x) : EReal) else ⊤`. -/
theorem liftDesingularisationOn_coe {X : Type*} (r₀ : ℝ) (φ : ℝ → ℝ) (f : X → ℝ) (x : X) :
    liftDesingularisationOn r₀ φ (fun z ↦ (f z : EReal)) x =
      if 0 ≤ f x ∧ f x < r₀ then (φ (f x) : EReal) else ⊤ := rfl

/-- At finite values of `h` with `0 ≤ (h x).toReal < r₀`, `liftDesingularisationOn r₀ φ h x`
equals `(φ (h x).toReal : EReal)`. -/
theorem liftDesingularisationOn_of_ne_mem {X : Type*} (r₀ : ℝ) (φ : ℝ → ℝ) {h : X → EReal}
    {x : X} (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) (h0 : 0 ≤ (h x).toReal)
    (hr₀ : (h x).toReal < r₀) :
    liftDesingularisationOn r₀ φ h x = (φ (h x).toReal : EReal) := by
  rw [liftDesingularisationOn_def, ← EReal.coe_toReal htop hbot]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨h0, hr₀⟩)

/-- Pointwise comparison: `liftDesingularisation φ h y ≤ liftDesingularisationOn r₀ φ h y`. -/
theorem liftDesingularisation_le_liftDesingularisationOn {X : Type*} (r₀ : ℝ) (φ : ℝ → ℝ)
    (h : X → EReal) (y : X) :
    liftDesingularisation φ h y ≤ liftDesingularisationOn r₀ φ h y := by
  rcases eq_or_ne (h y) ⊥ with hbot | hbot
  · simp [liftDesingularisation_def, liftDesingularisationOn_def, hbot]
  · rcases eq_or_ne (h y) ⊤ with htop | htop
    · simp [liftDesingularisation_def, liftDesingularisationOn_def, htop]
    · rw [liftDesingularisation_of_ne _ hbot htop, liftDesingularisationOn_def,
        ← EReal.coe_toReal htop hbot]
      change (φ (h y).toReal : EReal) ≤
        if 0 ≤ (h y).toReal ∧ (h y).toReal < r₀ then (φ (h y).toReal : EReal) else ⊤
      split_ifs <;> simp

private lemma lowerSemicontinuous_trunc_ereal {X : Type*} [TopologicalSpace X] {h : X → EReal}
    (hlsc : LowerSemicontinuous h) {r M : ℝ} (hrM : r < M) :
    LowerSemicontinuous (fun z : X ↦ (max (r : EReal) (min (h z) (M : EReal))).toReal) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c
  have hfin (z : X) : max (r : EReal) (min (h z) (M : EReal)) ≠ ⊥ ∧
      max (r : EReal) (min (h z) (M : EReal)) ≠ ⊤ :=
    ⟨ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe r) (le_max_left _ _)),
      ne_top_of_le_ne_top (EReal.coe_ne_top M)
        (max_le (EReal.coe_le_coe_iff.2 hrM.le) (min_le_right _ _))⟩
  by_cases hcr : c < r
  · convert isOpen_univ (X := X); ext z; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
    have hle : (r : EReal) ≤ max (r : EReal) (min (h z) (M : EReal)) := le_max_left _ _
    rw [← EReal.coe_toReal (hfin z).2 (hfin z).1, EReal.coe_le_coe_iff] at hle; linarith
  · by_cases hcM : c < M
    · convert hlsc.isOpen_preimage (c : EReal); ext z; simp only [mem_preimage, mem_Ioi]
      rw [← EReal.coe_lt_coe_iff (x := c), EReal.coe_toReal (hfin z).2 (hfin z).1,
        lt_max_iff, lt_min_iff, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ (h.resolve_left hcr).1, fun h ↦ Or.inr ⟨h, hcM⟩⟩
    · convert isOpen_empty (X := X); ext z
      simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
      have hle : max (r : EReal) (min (h z) (M : EReal)) ≤ (M : EReal) :=
        max_le (EReal.coe_le_coe_iff.2 hrM.le) (min_le_right _ _)
      rw [← EReal.coe_toReal (hfin z).2 (hfin z).1, EReal.coe_le_coe_iff] at hle; linarith

private lemma linear_quad_infDist_le {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hne : S.Nonempty) {a c lhs : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {x : X}
    (hb : ∀ s ∈ S, lhs ≤ a * dist x s + c * dist x s ^ 2) :
    lhs ≤ a * Metric.infDist x S + c * Metric.infDist x S ^ 2 := by
  let d := Metric.infDist x S; have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  by_contra hlt; push Not at hlt
  let gap := lhs - (a * d + c * d ^ 2); have hgap : 0 < gap := sub_pos.2 hlt
  let M := a + c * (2 * d + 1) + 1; have hM_pos : 0 < M := by dsimp only [M]; positivity
  let η := min 1 (gap / (2 * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity); have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨s, hsS, hds⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right d hη_pos)
  have hsq : dist x s ^ 2 ≤ (d + η) ^ 2 := by nlinarith [dist_nonneg (x := x) (y := s)]
  have h3 : c * (d + η) ^ 2 ≤ c * d ^ 2 + c * (2 * d + 1) * η := by
    rw [show c * (d + η) ^ 2 = c * d ^ 2 + c * (2 * d + η) * η by ring]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * d + η ≤ 2 * d + 1) hc]
  have hstep : a * dist x s + c * dist x s ^ 2 ≤ a * d + c * d ^ 2 + M * η := by
    dsimp only [M]; nlinarith [mul_le_mul_of_nonneg_left hds.le ha,
      mul_le_mul_of_nonneg_left hsq hc]
  have hle_η : η ≤ gap / (2 * M) := min_le_right _ _
  have hrem : M * η ≤ gap / 2 := by linarith [(le_div_iff₀ (by positivity : 0 < 2 * M)).1 hle_η]
  dsimp only [gap] at hrem; linarith [hb s hsS]

section InnerProduct
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Extended-nonnegative infimum `⨅ z ∈ proxEpsSubdiff C 0 H x, ENNReal.ofReal ‖z‖` of exact
`C`-proximal subgradient norms at `x` (evaluating to `⊤` when `proxEpsSubdiff C 0 H x = ∅`). -/
def subdiffNormInf (C : ℝ) (H : X → EReal) (x : X) : ℝ≥0∞ :=
  ⨅ z ∈ proxEpsSubdiff C 0 H x, ENNReal.ofReal ‖z‖

/-- Definitional unfolding of `subdiffNormInf`. -/
theorem subdiffNormInf_def (C : ℝ) (H : X → EReal) (x : X) :
    subdiffNormInf C H x = ⨅ z ∈ proxEpsSubdiff C 0 H x, ENNReal.ofReal ‖z‖ := rfl

/-- Lower-bound characterization `ENNReal.ofReal μ ≤ subdiffNormInf C H x` by pointwise norms on
`proxEpsSubdiff C 0 H x`. -/
theorem ofReal_le_subdiffNormInf_iff {C μ : ℝ} {H : X → EReal} {x : X} :
    ENNReal.ofReal μ ≤ subdiffNormInf C H x ↔ ∀ z ∈ proxEpsSubdiff C 0 H x, μ ≤ ‖z‖ := by
  rw [subdiffNormInf_def, le_iInf₂_iff]
  exact forall₂_congr fun z _ ↦ ENNReal.ofReal_le_ofReal_iff (norm_nonneg z)

/-- Unit lower-bound characterization
`1 ≤ subdiffNormInf C H x ↔ ∀ z ∈ proxEpsSubdiff C 0 H x, 1 ≤ ‖z‖`. -/
theorem one_le_subdiffNormInf_iff {C : ℝ} {H : X → EReal} {x : X} :
    1 ≤ subdiffNormInf C H x ↔ ∀ z ∈ proxEpsSubdiff C 0 H x, 1 ≤ ‖z‖ := by
  simpa using ofReal_le_subdiffNormInf_iff (C := C) (μ := 1) (H := H) (x := x)

/-- On a complete real inner product space `X`, for `h ∈ Γ_ρ(X)` and `x` with `h x ≠ ⊤`,
`subdiffNormInf (ρ / 2) h x` coincides with `TauCeti.descendingSlope h x`. -/
theorem subdiffNormInf_eq_descendingSlope [CompleteSpace X] {ρ : ℝ} {h : X → EReal} {x : X}
    (hh : IsGammaRho ρ h) (hx : h x ≠ ⊤) :
    subdiffNormInf (ρ / 2) h x = TauCeti.descendingSlope h x := by
  have hset : proxEpsSubdiff (ρ / 2) 0 h x = TauCeti.strongSubdifferential (-ρ) h x := by
    rw [VariationalAnalysis.proxEpsSubdiff_zero_eq_strongSubdifferential]; congr 1; ring
  rw [subdiffNormInf_def, hset]
  by_cases hne : (TauCeti.strongSubdifferential (-ρ) h x).Nonempty
  · rw [TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hh.isProper
      hh.lowerSemicontinuous hh.geodesicallyConvex hne]
    exact le_antisymm
      (iInf₂_le (TauCeti.minimalSubgradient (-ρ) h x) (TauCeti.minimalSubgradient_mem hne))
      (le_iInf₂ fun _ hv ↦ ENNReal.ofReal_le_ofReal (TauCeti.norm_minimalSubgradient_le hv))
  · have hsl_top : TauCeti.descendingSlope h x = ⊤ := by
      by_contra hsl_ne
      exact hne ((TauCeti.descendingSlope_ne_top_iff_strongSubdifferential_nonempty hh.isProper
        hh.lowerSemicontinuous hh.geodesicallyConvex hx).1 hsl_ne)
    simp [not_nonempty_iff_eq_empty.1 hne, hsl_top]

/-- For `h x` finite in `[0, r₀)` (`0 ≤ h x` and `h x < (r₀ : EReal)`), the `[0, r₀)`-restricted
composition `liftDesingularisationOn r₀ φ h` has a larger proximal subdifferential at `x` than
`liftDesingularisation φ h`, giving `subdiffNormInf C (liftDesingularisationOn r₀ φ h) x ≤
subdiffNormInf C (liftDesingularisation φ h) x`. -/
theorem subdiffNormInf_liftDesingularisation_ge_of_nonneg {C r₀ : ℝ} {φ : ℝ → ℝ}
    {h : X → EReal} {x : X} (hx0 : 0 ≤ h x) (hxr : h x < (r₀ : EReal)) :
    subdiffNormInf C (liftDesingularisationOn r₀ φ h) x ≤
      subdiffNormInf C (liftDesingularisation φ h) x := by
  rw [subdiffNormInf_def, subdiffNormInf_def]
  refine le_iInf₂ fun z hz ↦ iInf₂_le z ?_
  have hx_bot : h x ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hx0)
  have hx_top : h x ≠ ⊤ := ne_top_of_lt hxr
  have hcoe : ((h x).toReal : EReal) = h x := EReal.coe_toReal hx_top hx_bot
  have hx0_r : 0 ≤ (h x).toReal := EReal.toReal_nonneg hx0
  have hxr_r : (h x).toReal < r₀ := by rwa [← hcoe, EReal.coe_lt_coe_iff] at hxr
  have hmem := mem_proxEpsSubdiff_iff.1 hz
  refine mem_proxEpsSubdiff_iff.2 ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [liftDesingularisationOn_of_ne_mem _ _ hx_bot hx_top hx0_r hxr_r]; exact EReal.coe_ne_bot _
  · rw [liftDesingularisationOn_of_ne_mem _ _ hx_bot hx_top hx0_r hxr_r]; exact EReal.coe_ne_top _
  · rw [liftDesingularisationOn_of_ne_mem _ _ hx_bot hx_top hx0_r hxr_r,
      ← liftDesingularisation_of_ne _ hx_bot hx_top]
    exact (hmem.2.2 y).trans (liftDesingularisation_le_liftDesingularisationOn r₀ φ h y)

/-- Proximal Kurdyka-Łojasiewicz property of `h : X → EReal` with weak-convexity parameter `ρ` on
`[0, r₀)` and closed-ball radius `δ₀` around `xStar`: `0 < δ₀`, `0 < r₀`, `h xStar = 0`, and there
exist `r ∈ (0, r₀)` and `φ` satisfying `IsDesingularisation r₀ φ` such that
`1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn r₀ φ h) x` for all
`x ∈ closedBall xStar δ₀` with `0 < h x ≤ r`. -/
def HasProxKLAt (ρ δ₀ r₀ : ℝ) (h : X → EReal) (xStar : X) : Prop :=
  0 < δ₀ ∧ 0 < r₀ ∧ h xStar = 0 ∧ ∃ r ∈ Ioo 0 r₀, ∃ φ : ℝ → ℝ, IsDesingularisation r₀ φ ∧
    ∀ x ∈ Metric.closedBall xStar δ₀, 0 < h x → h x ≤ (r : EReal) →
      1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn r₀ φ h) x

/-- Definitional unfolding of `HasProxKLAt`. -/
theorem hasProxKLAt_def (ρ δ₀ r₀ : ℝ) (h : X → EReal) (xStar : X) :
    HasProxKLAt ρ δ₀ r₀ h xStar = (0 < δ₀ ∧ 0 < r₀ ∧ h xStar = 0 ∧ ∃ r ∈ Ioo 0 r₀, ∃ φ : ℝ → ℝ,
      IsDesingularisation r₀ φ ∧ ∀ x ∈ Metric.closedBall xStar δ₀, 0 < h x → h x ≤ (r : EReal) →
        1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn r₀ φ h) x) := rfl

/-- Equivalence characterization of `HasProxKLAt`. -/
@[simp, grind =]
theorem hasProxKLAt_iff {ρ δ₀ r₀ : ℝ} {h : X → EReal} {xStar : X} :
    HasProxKLAt ρ δ₀ r₀ h xStar ↔ 0 < δ₀ ∧ 0 < r₀ ∧ h xStar = 0 ∧ ∃ r ∈ Ioo 0 r₀, ∃ φ : ℝ → ℝ,
      IsDesingularisation r₀ φ ∧ ∀ x ∈ Metric.closedBall xStar δ₀, 0 < h x → h x ≤ (r : EReal) →
        1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn r₀ φ h) x := Iff.rfl

private lemma thm_sh_versus_kl_ge {ρ r₀ : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hnn : ∀ x : X, 0 ≤ h x) {xStar : X} (hxStar_le0 : h xStar ≤ 0) :
    (⨅ (r : ℝ) (_ : 0 ≤ r ∧ r < r₀) (x : X) (_ : (r : EReal) < h x ∧ h x < (r₀ : EReal)),
        ENNReal.ofReal (((h x).toReal - r) / Metric.infDist x {y : X | h y ≤ (r : EReal)})) ≤
      ⨅ (x : X) (_ : 0 < h x ∧ h x < (r₀ : EReal)), subdiffNormInf (ρ / 2) h x := by
  refine le_iInf₂ fun x ⟨hx_pos, hx_lt⟩ ↦ ?_; rw [subdiffNormInf_def]
  refine le_iInf₂ fun z hz ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hcoe : ((h x).toReal : EReal) = h x :=
    EReal.coe_toReal (ne_top_of_lt hx_lt) (hh.isProper.ne_bot x)
  have hx_pos_r : 0 < (h x).toReal := by
    have h0 : ((0 : ℝ) : EReal) < h x := by simpa using hx_pos
    rwa [← hcoe, EReal.coe_lt_coe_iff] at h0
  have hx_lt_r : (h x).toReal < r₀ := by rwa [← hcoe, EReal.coe_lt_coe_iff] at hx_lt
  by_cases hloc : ∃ δ > 0, ∀ y ∈ Metric.ball x δ, h x ≤ h y
  · obtain ⟨δ, hδ_pos, hball⟩ := hloc
    let η := min ((h x).toReal / 2) ((ε : ℝ) * δ); let r := max 0 ((h x).toReal - η)
    have hr_nn : 0 ≤ r := le_max_left _ _; have hx_gt_r : (r : EReal) < h x := by
      rw [← hcoe, EReal.coe_lt_coe_iff]
      exact max_lt hx_pos_r (sub_lt_self _ (lt_min (half_pos hx_pos_r) (mul_pos hε_pos hδ_pos)))
    have hr_lt_hx : r < (h x).toReal := by rwa [← hcoe, EReal.coe_lt_coe_iff] at hx_gt_r
    let Sub : Set X := {y : X | h y ≤ (r : EReal)}
    have hd_ge : δ ≤ Metric.infDist x Sub :=
      (Metric.le_infDist ⟨xStar, hxStar_le0.trans (EReal.coe_nonneg.2 hr_nn)⟩).2 fun y hy ↦ by
        by_contra hlt_δ; push Not at hlt_δ
        exact not_le_of_gt hx_gt_r ((hball y (by rwa [Metric.mem_ball, dist_comm])).trans hy)
    have hdiff_le : (h x).toReal - r ≤ (ε : ℝ) * δ := by
      linarith [le_max_right (0 : ℝ) ((h x).toReal - η), min_le_right ((h x).toReal / 2) (ε * δ)]
    have hq_le : ((h x).toReal - r) / Metric.infDist x Sub ≤ ‖z‖ + ε := by
      have hdiv := (div_le_div_of_nonneg_right hdiff_le (lt_of_lt_of_le hδ_pos hd_ge).le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ_pos hd_ge)
      rw [mul_div_cancel_right₀ _ hδ_pos.ne'] at hdiv; linarith [norm_nonneg z]
    exact (iInf₂_le_of_le r ⟨hr_nn, hr_lt_hx.trans hx_lt_r⟩
      (iInf₂_le x ⟨hx_gt_r, hx_lt⟩)).trans ((ENNReal.ofReal_le_ofReal hq_le).trans_eq
        (by rw [ENNReal.ofReal_add (norm_nonneg z) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]))
  · push Not at hloc; have hρ_nn : 0 ≤ ρ := hh.nonneg
    let θ := min 1 ((ε : ℝ) / (2 * (‖z‖ + 1)))
    have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    let δ := (ε : ℝ) / (4 * (ρ + 1) * (1 + θ))
    obtain ⟨y, hy_ball, hy_lt_hx⟩ := hloc δ (by positivity)
    let r := (h y).toReal; have hr_nn : 0 ≤ r := EReal.toReal_nonneg (hnn y)
    have hr_eq : (r : EReal) = h y :=
      EReal.coe_toReal (ne_top_of_lt (hy_lt_hx.trans hx_lt)) (hh.isProper.ne_bot y)
    have hx_gt_r : (r : EReal) < h x := hr_eq.symm ▸ hy_lt_hx
    have hr_lt_r₀ : r < r₀ := by
      have := hy_lt_hx.trans hx_lt; rwa [← hr_eq, EReal.coe_lt_coe_iff] at this
    let Sub : Set X := {w : X | h w ≤ (r : EReal)}; have hy_mem : y ∈ Sub := by simp [Sub, hr_eq]
    let d := Metric.infDist x Sub
    have hd_pos : 0 < d := ((hh.lowerSemicontinuous.isClosed_preimage (r : EReal)
      ).notMem_iff_infDist_pos ⟨y, hy_mem⟩).1 (not_le_of_gt hx_gt_r)
    have hd_lt_δ : d < δ := (Metric.infDist_le_dist_of_mem (x := x) hy_mem).trans_lt
      (by rwa [Metric.mem_ball, dist_comm] at hy_ball)
    obtain ⟨w, hw_mem, hdw⟩ :=
      (Metric.infDist_lt_iff ⟨y, hy_mem⟩).1 (by nlinarith : d < d * (1 + θ))
    have hw_dist_le : ‖w - x‖ ≤ 2 * δ := by rw [← dist_eq_norm, dist_comm]; nlinarith
    have hw_eq : ((h w).toReal : EReal) = h w :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top r) hw_mem) (hh.isProper.ne_bot w)
    have hw_le_r : (h w).toReal ≤ r := by
      have hle : h w ≤ (r : EReal) := hw_mem; rwa [← hw_eq, EReal.coe_le_coe_iff] at hle
    have hsub := (mem_proxEpsSubdiff_iff.1 hz).2.2 w
    rw [sub_zero, ← hcoe, ← hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hcs : -⟪z, w - x⟫ ≤ ‖z‖ * ‖w - x‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm (-z) (w - x)).trans_eq (by rw [norm_neg])
    have hnum : (h x).toReal - r ≤ (‖z‖ + ρ / 2 * (2 * δ)) * (d * (1 + θ)) := by
      have h1 : (h x).toReal - r ≤ (‖z‖ + ρ / 2 * ‖w - x‖) * ‖w - x‖ := by linarith [sq ‖w - x‖]
      have h3 : ‖w - x‖ ≤ d * (1 + θ) := by rw [← dist_eq_norm, dist_comm]; exact hdw.le
      exact h1.trans (mul_le_mul (by nlinarith) h3 (norm_nonneg _) (by positivity))
    have hq_le : ((h x).toReal - r) / d ≤ ‖z‖ + ε := by
      have hdiv : ((h x).toReal - r) / d ≤ (‖z‖ + ρ / 2 * (2 * δ)) * (1 + θ) :=
        (div_le_iff₀ hd_pos).2 (by linarith)
      have hle : θ ≤ (ε : ℝ) / (2 * (‖z‖ + 1)) := min_le_right _ _
      have hθz : ‖z‖ * θ ≤ (ε : ℝ) / 2 := by
        have hm := (le_div_iff₀ (by positivity : 0 < 2 * (‖z‖ + 1))).1 hle
        nlinarith [norm_nonneg z, hθ_pos.le]
      have hδρ : (ρ / 2 * (2 * δ)) * (1 + θ) ≤ (ε : ℝ) / 4 := by
        have : 1 + θ ≠ 0 := by positivity
        have : ρ + 1 ≠ 0 := by positivity
        rw [show (ρ / 2 * (2 * δ)) * (1 + θ) = ρ * ((ε : ℝ) / (4 * (ρ + 1))) by
          dsimp only [δ]; field_simp]
        exact (mul_le_mul_of_nonneg_right (by linarith : ρ ≤ ρ + 1) (by positivity)).trans_eq
          (by field_simp)
      linarith
    exact (iInf₂_le_of_le r ⟨hr_nn, hr_lt_r₀⟩ (iInf₂_le x ⟨hx_gt_r, hx_lt⟩)).trans
      ((ENNReal.ofReal_le_ofReal hq_le).trans_eq
        (by rw [ENNReal.ofReal_add (norm_nonneg z) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]))

private lemma thm_sh_versus_kl_le [CompleteSpace X] {ρ r₀ : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) {xStar : X} (hxStar_le0 : h xStar ≤ 0) (hr₀ : 0 < r₀) :
    (⨅ (x : X) (_ : 0 < h x ∧ h x < (r₀ : EReal)), subdiffNormInf (ρ / 2) h x) ≤
      ⨅ (r : ℝ) (_ : 0 ≤ r ∧ r < r₀) (x : X) (_ : (r : EReal) < h x ∧ h x < (r₀ : EReal)),
        ENNReal.ofReal (((h x).toReal - r) / Metric.infDist x {y : X | h y ≤ (r : EReal)}) := by
  refine le_iInf₂ fun r ⟨hr_nn, hr_lt⟩ ↦ le_iInf₂ fun x₀ ⟨hx₀_gt, hx₀_lt⟩ ↦ ?_
  let d := Metric.infDist x₀ {y : X | h y ≤ (r : EReal)}
  have hd_pos : 0 < d := ((hh.lowerSemicontinuous.isClosed_preimage (r : EReal)
    ).notMem_iff_infDist_pos ⟨xStar, hxStar_le0.trans (EReal.coe_nonneg.2 hr_nn)⟩).1
      (not_le_of_gt hx₀_gt)
  have hcoe₀ : ((h x₀).toReal : EReal) = h x₀ :=
    EReal.coe_toReal (ne_top_of_lt hx₀_lt) (hh.isProper.ne_bot x₀)
  have hx₀_gt_r : r < (h x₀).toReal := by rwa [← hcoe₀, EReal.coe_lt_coe_iff] at hx₀_gt
  have hx₀_lt_r : (h x₀).toReal < r₀ := by rwa [← hcoe₀, EReal.coe_lt_coe_iff] at hx₀_lt
  let q := ((h x₀).toReal - r) / d; have hq_pos : 0 < q := div_pos (sub_pos.2 hx₀_gt_r) hd_pos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  let γ := q + (ε : ℝ) / 2; have hγ_pos : 0 < γ := by positivity
  let M := 2 * r₀; have hrM : r < M := hr_lt.trans (lt_two_mul_self hr₀)
  set ψ : X → ℝ := fun z ↦ (max (r : EReal) (min (h z) (M : EReal))).toReal
  have hψ_val {z : X} (hz1 : (r : EReal) ≤ h z) (hz2 : h z ≤ (M : EReal)) :
      ψ z = (h z).toReal := by simp only [ψ, min_eq_left hz2, max_eq_right hz1]
  have hψ_ge_r (z : X) : r ≤ ψ z := by
    have h1 : (r : EReal) ≤ max (r : EReal) (min (h z) (M : EReal)) := le_max_left _ _
    have h2 : max (r : EReal) (min (h z) (M : EReal)) ≤ (M : EReal) :=
      max_le (EReal.coe_le_coe_iff.2 hrM.le) (min_le_right _ _)
    rwa [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) h2)
      (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe r) h1)), EReal.coe_le_coe_iff] at h1
  have hψ_lsc : LowerSemicontinuous ψ := lowerSemicontinuous_trunc_ereal hh.lowerSemicontinuous hrM
  obtain ⟨y, hle, hstrict⟩ :=
    hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist ⟨r, forall_mem_range.2 hψ_ge_r⟩ hγ_pos x₀
  rw [hψ_val hx₀_gt.le (hx₀_lt.le.trans (EReal.coe_le_coe_iff.2 (lt_two_mul_self hr₀).le))] at hle
  have hdist_lt_d : dist x₀ y < d := by
    have hqd : (h x₀).toReal - r = q * d := (div_mul_cancel₀ _ hd_pos.ne').symm
    have h1 : γ * dist y x₀ ≤ (h x₀).toReal - r := by linarith [hψ_ge_r y]
    have h2 : q * d < γ * d := mul_lt_mul_of_pos_right (by dsimp only [γ]; linarith) hd_pos
    rw [dist_comm]; exact lt_of_mul_lt_mul_left (by linarith) hγ_pos.le
  have hy_gt_r : (r : EReal) < h y := by
    by_contra hle_r; push Not at hle_r
    exact not_le_of_gt hdist_lt_d (Metric.infDist_le_dist_of_mem hle_r)
  have hy_lt_M : h y < (M : EReal) := by
    by_contra hge_M; push Not at hge_M
    have hψM : ψ y = M := by
      simp only [ψ, min_eq_right hge_M, max_eq_right (EReal.coe_le_coe_iff.2 hrM.le),
        EReal.toReal_coe]
    dsimp only [M] at hψM; linarith [mul_nonneg hγ_pos.le (dist_nonneg (x := y) (y := x₀))]
  have hy_top : h y ≠ ⊤ := ne_top_of_lt hy_lt_M
  have hψ_y : ψ y = (h y).toReal := hψ_val hy_gt_r.le hy_lt_M.le
  have hy_lt_r₀ : h y < (r₀ : EReal) := by
    rw [← EReal.coe_toReal hy_top (hh.isProper.ne_bot y), EReal.coe_lt_coe_iff]
    linarith [mul_nonneg hγ_pos.le (dist_nonneg (x := y) (y := x₀))]
  have hsl : TauCeti.descendingSlope h y ≤ ENNReal.ofReal γ := by
    refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards [nhdsWithin_le_nhds ((hh.lowerSemicontinuous.isOpen_preimage (r : EReal)
      ).mem_nhds hy_gt_r), self_mem_nhdsWithin] with z hz_gt hz_ne
    rcases le_or_gt (h y) (h z) with hyz | hzy
    · simp [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 hyz)]
    · have hz_top : h z ≠ ⊤ := ne_top_of_lt (hzy.trans hy_lt_M); have hst := hstrict z hz_ne
      rw [hψ_y, hψ_val hz_gt.le (hzy.trans hy_lt_M).le, dist_comm z y] at hst
      rw [← EReal.coe_toReal hy_top (hh.isProper.ne_bot y),
        ← EReal.coe_toReal hz_top (hh.isProper.ne_bot z), ← EReal.coe_sub, EReal.real_coe_toENNReal,
        edist_dist, ← ENNReal.ofReal_mul hγ_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ((iInf₂_le y ⟨lt_of_le_of_lt (EReal.coe_nonneg.2 hr_nn) hy_gt_r, hy_lt_r₀⟩).trans
    ((subdiffNormInf_eq_descendingSlope hh hy_top).trans_le hsl)).trans
    ((ENNReal.ofReal_le_ofReal (by dsimp only [γ]; linarith : γ ≤ q + ε)).trans_eq
      (by rw [ENNReal.ofReal_add hq_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]))

/-- On a complete real inner product space `X`, for a nonnegative functional `h ∈ Γ_ρ(X)` with
nonempty solution set `solutionSet h = {x | h x ≤ 0}` and `r₀ > 0`, the infimum of
`subdiffNormInf (ρ / 2) h x` over `0 < h x < r₀` equals the infimum of
`((h x).toReal - r) / dist(x, {y | h y ≤ r})` over `0 ≤ r < r₀` and `r < h x < r₀`. -/
theorem thm_sh_versus_kl [CompleteSpace X] {ρ r₀ : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hnn : ∀ x : X, 0 ≤ h x)
    (hS_ne : (solutionSet h).Nonempty) (hS_eq : solutionSet h = {x : X | h x ≤ 0}) (hr₀ : 0 < r₀) :
    (⨅ (x : X) (_ : 0 < h x ∧ h x < (r₀ : EReal)), subdiffNormInf (ρ / 2) h x) =
      ⨅ (r : ℝ) (_ : 0 ≤ r ∧ r < r₀) (x : X) (_ : (r : EReal) < h x ∧ h x < (r₀ : EReal)),
        ENNReal.ofReal (((h x).toReal - r) / Metric.infDist x {y : X | h y ≤ (r : EReal)}) := by
  obtain ⟨xStar, hxStar_mem⟩ := hS_ne
  have hxStar_le0 : h xStar ≤ 0 := by rw [hS_eq] at hxStar_mem; exact hxStar_mem
  exact le_antisymm (thm_sh_versus_kl_le hh hxStar_le0 hr₀) (thm_sh_versus_kl_ge hh hnn hxStar_le0)

/-- On a complete real inner product space `X`, let `h : X → ℝ` be continuous, `ρ`-weakly convex on
`univ`, and nonnegative, with `xStar ∈ solutionSet h`, `δ₀ > 0`, `r₀ > 0`, and `μ > 0`. If
`μ ≤ ‖z‖` for every `x ∈ closedBall xStar δ₀` with `0 < h x ≤ r₀` and every
`z ∈ proxEpsSubdiff (ρ / 2) 0 h x`, then there exists `η > 0` such that
`μ * dist(x, solutionSet h) ≤ h x - h xStar` whenever `x ∈ ball xStar η` and `0 < h x < r₀`. -/
theorem thm_stud_ward_half [CompleteSpace X] {ρ δ₀ r₀ μ : ℝ} {h : X → ℝ} {xStar : X}
    (hcont : Continuous h) (hwc : PaperLib.Optimization.IsWeaklyConvexOn ρ h univ)
    (hnn : ∀ x : X, 0 ≤ h x)
    (hxStar : xStar ∈ solutionSet (fun x ↦ (h x : EReal)))
    (hδ₀ : 0 < δ₀) (hr₀ : 0 < r₀) (hμ : 0 < μ)
    (hkl : ∀ x ∈ Metric.closedBall xStar δ₀, 0 < h x → h x ≤ r₀ →
      ∀ z ∈ proxEpsSubdiff (ρ / 2) 0 (fun y ↦ (h y : EReal)) x, μ ≤ ‖z‖) :
    ∃ η > 0, ∀ x ∈ Metric.ball xStar η, 0 < h x → h x < r₀ →
      μ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) ≤ h x - h xStar := by
  let hE : X → EReal := fun y ↦ (h y : EReal)
  have hmin_all : ∀ y : X, h xStar ≤ h y := fun y ↦
    EReal.coe_le_coe_iff.1 ((mem_solutionSet_iff.1 hxStar) y)
  rcases (hnn xStar).eq_or_lt with hx0_eq | hx0_pos
  · have hx0 : h xStar = 0 := hx0_eq.symm
    have hS_eq : solutionSet hE = {y : X | h y ≤ 0} := by
      ext y; rw [mem_solutionSet_iff]; simp only [hE, EReal.coe_le_coe_iff, mem_ofPred_eq]
      exact ⟨fun hy ↦ (hy xStar).trans_eq hx0, fun hy z ↦ hy.trans (hnn z)⟩
    have hgamma : IsGammaRho ρ hE := ⟨TauCeti.isProper_coe h,
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
      VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn hwc⟩
    obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hcont) xStar
      (show h xStar < min r₀ (μ * (δ₀ / 2)) by rw [hx0]; exact lt_min hr₀ (by positivity))
    refine ⟨min η₀ (δ₀ / 2), lt_min hη₀_pos (half_pos hδ₀), fun x hx_ball hx_pos hx_lt ↦ ?_⟩
    rw [hx0, sub_zero]; set d := Metric.infDist x (solutionSet hE)
    have hd_pos : 0 < d := ((isClosed_solutionSet_of_lowerSemicontinuous hgamma.lowerSemicontinuous
      ).notMem_iff_infDist_pos ⟨xStar, hxStar⟩).1 (by rw [hS_eq]; exact not_le_of_gt hx_pos)
    by_contra hlt_sh; push Not at hlt_sh
    have hx_lt_μδ : h x < μ * (δ₀ / 2) :=
      (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx_ball)).trans_le (min_le_right _ _)
    let q := max (h x / d) (h x / (δ₀ / 2)); let μ' := (q + μ) / 2
    have hq_pos : 0 < q := lt_of_lt_of_le (div_pos hx_pos hd_pos) (le_max_left _ _)
    have hq_lt_μ : q < μ :=
      max_lt ((div_lt_iff₀ hd_pos).2 hlt_sh) ((div_lt_iff₀ (half_pos hδ₀)).2 hx_lt_μδ)
    have hμ'_pos : 0 < μ' := by dsimp only [μ']; linarith
    have hq_lt_μ' : q < μ' := by dsimp only [μ']; linarith
    obtain ⟨y, hle, hstrict⟩ := hcont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨0, forall_mem_range.2 hnn⟩ hμ'_pos x
    have hdist_yx : μ' * dist y x ≤ h x := by linarith [hnn y]
    have hdist_lt_d : dist x y < d := by
      rw [dist_comm]; have h1 : q * d < μ' * d := mul_lt_mul_of_pos_right hq_lt_μ' hd_pos
      have h2 : h x ≤ q * d := (div_le_iff₀ hd_pos).1 (le_max_left _ _)
      exact lt_of_mul_lt_mul_left (by linarith) hμ'_pos.le
    have hy_pos : 0 < h y := by
      by_contra hy_le0; push Not at hy_le0
      exact not_le_of_gt hdist_lt_d (Metric.infDist_le_dist_of_mem (by rw [hS_eq]; exact hy_le0))
    have hy_le_r₀ : h y ≤ r₀ := by linarith [mul_nonneg hμ'_pos.le (dist_nonneg (x := y) (y := x))]
    have hy_cball : y ∈ Metric.closedBall xStar δ₀ := by
      rw [Metric.mem_closedBall]
      have h1 : q * (δ₀ / 2) < μ' * (δ₀ / 2) := mul_lt_mul_of_pos_right hq_lt_μ' (half_pos hδ₀)
      have h2 : h x ≤ q * (δ₀ / 2) := (div_le_iff₀ (half_pos hδ₀)).1 (le_max_right _ _)
      have hdy : dist y x < δ₀ / 2 := lt_of_mul_lt_mul_left (by linarith) hμ'_pos.le
      linarith [dist_triangle y x xStar, (Metric.mem_ball.1 hx_ball).trans_le (min_le_right _ _)]
    have hsl : TauCeti.descendingSlope hE y ≤ ENNReal.ofReal μ' :=
      TauCeti.descendingSlope_le_of_eventually_le <| by
        filter_upwards [self_mem_nhdsWithin] with z hz_ne
        have hst := hstrict z hz_ne; rw [dist_comm z y] at hst
        simp only [hE, ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
          ← ENNReal.ofReal_mul hμ'_pos.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hne_sub : (TauCeti.strongSubdifferential (-ρ) hE y).Nonempty :=
      (TauCeti.descendingSlope_ne_top_iff_strongSubdifferential_nonempty hgamma.isProper
        hgamma.lowerSemicontinuous hgamma.geodesicallyConvex (EReal.coe_ne_top _)).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsl)
    have hz_mem : TauCeti.minimalSubgradient (-ρ) hE y ∈ proxEpsSubdiff (ρ / 2) 0 hE y := by
      rw [VariationalAnalysis.proxEpsSubdiff_zero_eq_strongSubdifferential,
        show -2 * (ρ / 2) = -ρ by ring]; exact TauCeti.minimalSubgradient_mem hne_sub
    rw [TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hgamma.isProper
      hgamma.lowerSemicontinuous hgamma.geodesicallyConvex hne_sub] at hsl
    have hμ'_lt_μ : μ' < μ := by dsimp only [μ']; linarith
    linarith [(ENNReal.ofReal_le_ofReal_iff hμ'_pos.le).1 hsl,
      hkl y hy_cball hy_pos hy_le_r₀ _ hz_mem]
  · rcases le_or_gt (h xStar) r₀ with hx0_le | hx0_gt
    · exfalso
      have h0_mem : (0 : X) ∈ proxEpsSubdiff (ρ / 2) 0 hE xStar := (mem_proxEpsSubdiff_coe_iff _).2
        fun y ↦ by
          have : 0 ≤ ρ / 2 * ‖y - xStar‖ ^ 2 := by have := hwc.nonneg; positivity
          linarith [hmin_all y, show ⟪(0 : X), y - xStar⟫ = 0 from inner_zero_left _]
      have hge := hkl xStar (Metric.mem_closedBall_self hδ₀.le) hx0_pos hx0_le 0 h0_mem
      rw [norm_zero] at hge; linarith
    · exact ⟨δ₀, hδ₀, fun x _ _ hx_lt ↦
        False.elim (not_lt_of_ge (hx0_gt.le.trans (hmin_all x)) hx_lt)⟩

/-- On a complete real inner product space `X`, let `h : X → ℝ` be continuous, `ρ`-weakly convex on
`univ`, and nonnegative, with `xStar ∈ solutionSet h`, `δ₀ > 0`, `r₀ > 0`, and `μ > 0`. If
`μ ≤ ‖z‖` for every `x ∈ closedBall xStar δ₀` with `0 < h x ≤ r₀` and every
`z ∈ proxEpsSubdiff ρ 0 h x`, then there exists `η > 0` such that
`μ * dist(x, solutionSet h) ≤ h x - h xStar` whenever `x ∈ ball xStar η` and `0 < h x < r₀`. -/
theorem thm_stud_ward [CompleteSpace X] {ρ δ₀ r₀ μ : ℝ} {h : X → ℝ} {xStar : X}
    (hcont : Continuous h) (hwc : PaperLib.Optimization.IsWeaklyConvexOn ρ h univ)
    (hnn : ∀ x : X, 0 ≤ h x)
    (hxStar : xStar ∈ solutionSet (fun x ↦ (h x : EReal)))
    (hδ₀ : 0 < δ₀) (hr₀ : 0 < r₀) (hμ : 0 < μ)
    (hkl : ∀ x ∈ Metric.closedBall xStar δ₀, 0 < h x → h x ≤ r₀ →
      ∀ z ∈ proxEpsSubdiff ρ 0 (fun y ↦ (h y : EReal)) x, μ ≤ ‖z‖) :
    ∃ η > 0, ∀ x ∈ Metric.ball xStar η, 0 < h x → h x < r₀ →
      μ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) ≤ h x - h xStar := by
  have := hwc.nonneg; exact thm_stud_ward_half hcont hwc hnn hxStar hδ₀ hr₀ hμ fun x h1 h2 h3 z hz ↦
    hkl x h1 h2 h3 z (VariationalAnalysis.proxEpsSubdiff_mono_const (by linarith) hz)

/-- For a nonnegative functional `h ∈ Γ_ρ(X)` on a real inner product space `X` with
`xStar ∈ solutionSet h = {x | h x ≤ 0}`, if `(⨅ z, h z) + μ * dist(x, solutionSet h) ≤ h x`
(`μ > 0`) holds on `ball xStar δ₁ ∩ {x | 0 < h x < r₁}` (`r₁, δ₁ > 0`), then
`HasProxKLAt ρ (min (δ₁ / 2) (μ / (ρ + 1))) r₁ h xStar` holds. -/
theorem hasProxKLAt_of_local_sharpness {ρ r₁ δ₁ μ : ℝ} {h : X → EReal} {xStar : X}
    (hh : IsGammaRho ρ h) (hnn : ∀ x : X, 0 ≤ h x)
    (hS_eq : solutionSet h = {x : X | h x ≤ 0}) (hxStar : xStar ∈ solutionSet h)
    (hr₁ : 0 < r₁) (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hi : ∀ x ∈ Metric.ball xStar δ₁, 0 < h x → h x < (r₁ : EReal) →
      (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x) :
    HasProxKLAt ρ (min (δ₁ / 2) (μ / (ρ + 1))) r₁ h xStar := by
  have hxStar_zero : h xStar = 0 := le_antisymm (by rw [hS_eq] at hxStar; exact hxStar) (hnn xStar)
  have hρ_nn : 0 ≤ ρ := hh.nonneg; let μ₀ := min (μ / 2) 1
  have hμ₀_pos : 0 < μ₀ := lt_min (half_pos hμ) zero_lt_one
  have hμ₀_le1 : μ₀ ≤ 1 := min_le_right _ _; have hμ₀_le_half : μ₀ ≤ μ / 2 := min_le_left _ _
  rw [hasProxKLAt_iff]; refine ⟨lt_min (half_pos hδ₁) (by positivity), hr₁, hxStar_zero, r₁ / 2,
    ⟨half_pos hr₁, half_lt_self hr₁⟩, fun t ↦ (1 / μ₀) * t,
    isDesingularisation_const_mul hr₁ (one_div_pos.2 hμ₀_pos), fun x hx_cball hx_pos hx_le_r₂ ↦ ?_⟩
  rw [one_le_subdiffNormInf_iff]; intro z hz
  have hx_lt_r₁ : h x < (r₁ : EReal) :=
    hx_le_r₂.trans_lt (EReal.coe_lt_coe_iff.2 (half_lt_self hr₁))
  have hx_bot : h x ≠ ⊥ := hh.isProper.ne_bot x; have hx_top : h x ≠ ⊤ := ne_top_of_lt hx_lt_r₁
  have hx_nn : 0 ≤ (h x).toReal := EReal.toReal_nonneg hx_pos.le
  have hx_lt_r₁_r : (h x).toReal < r₁ := by
    rwa [← EReal.coe_toReal hx_top hx_bot, EReal.coe_lt_coe_iff] at hx_lt_r₁
  have hx_ball : x ∈ Metric.ball xStar δ₁ := Metric.mem_ball.2
    ((Metric.mem_closedBall.1 hx_cball).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
  have hiInf_zero : (⨅ w, h w) = ((0 : ℝ) : EReal) := by
    rw [← apply_eq_iInf_of_mem_solutionSet hxStar, hxStar_zero]; rfl
  let d := Metric.infDist x (solutionSet h); have hsh := hi x hx_ball hx_pos hx_lt_r₁
  rw [hiInf_zero, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, zero_add,
    EReal.coe_le_coe_iff] at hsh
  have hd_pos : 0 < d := ((isClosed_solutionSet_of_lowerSemicontinuous hh.lowerSemicontinuous
    ).notMem_iff_infDist_pos ⟨xStar, hxStar⟩).1
      (fun hxS ↦ not_le_of_gt hx_pos (by rw [hS_eq] at hxS; exact hxS))
  have hquad_d : μ * d ≤ μ₀ * ‖z‖ * d + ρ / 2 * d ^ 2 := by
    refine linear_quad_infDist_le ⟨xStar, hxStar⟩ (by positivity) (by positivity) fun s hs ↦ ?_
    have hs_zero : h s = ((0 : ℝ) : EReal) := le_antisymm (by rw [hS_eq] at hs; exact hs) (hnn s)
    have hs_bot : h s ≠ ⊥ := by simp [hs_zero]
    have hs_top : h s ≠ ⊤ := by simp [hs_zero]
    have hs_nn : 0 ≤ (h s).toReal := by simp [hs_zero]
    have hs_lt : (h s).toReal < r₁ := by simp [hs_zero, hr₁]
    have hstep := (mem_proxEpsSubdiff_iff.1 hz).2.2 s
    rw [liftDesingularisationOn_of_ne_mem _ _ hx_bot hx_top hx_nn hx_lt_r₁_r,
      liftDesingularisationOn_of_ne_mem _ _ hs_bot hs_top hs_nn hs_lt,
      hs_zero, EReal.toReal_coe, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, mul_zero] at hstep
    have hcs : -⟪z, s - x⟫ ≤ ‖z‖ * dist x s := by
      rw [← inner_neg_left, dist_comm, dist_eq_norm]
      exact (real_inner_le_norm (-z) (s - x)).trans_eq (by rw [norm_neg])
    have hmul := mul_le_mul_of_nonneg_left hstep hμ₀_pos.le
    have h1 : μ₀ * (1 / μ₀ * (h x).toReal) = (h x).toReal := by
      have : μ₀ ≠ 0 := hμ₀_pos.ne'; field_simp
    rw [show ‖s - x‖ ^ 2 = dist x s ^ 2 by rw [← dist_eq_norm, dist_comm]] at hmul
    nlinarith [sq_nonneg (dist x s), mul_le_mul_of_nonneg_left hcs hμ₀_pos.le,
      show μ₀ * (ρ / 2) ≤ ρ / 2 by nlinarith]
  have hdiv : μ ≤ μ₀ * ‖z‖ + ρ / 2 * d := le_of_mul_le_mul_right (by nlinarith) hd_pos
  have hd_μ : d ≤ μ / (ρ + 1) := ((Metric.infDist_le_dist_of_mem hxStar).trans
    (Metric.mem_closedBall.1 hx_cball)).trans (min_le_right _ _)
  have hρd : ρ / 2 * d ≤ μ / 2 := by
    have : ρ + 1 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hd_μ (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : ρ / 2 ≤ (ρ + 1) / 2) (by positivity)).trans_eq
        (by field_simp))
  exact le_of_mul_le_mul_left (by rw [mul_one]; linarith) hμ₀_pos

/-- Local sharpness around `xStar ∈ solutionSet h = {x | h x ≤ 0}` implies the
`[0, rBar)`-restricted proximal Kurdyka-Łojasiewicz condition for any nonnegative `h ∈ Γ_ρ(X)`:
if `(⨅ z, h z) + μ * dist(x, solutionSet h) ≤ h x` (`μ > 0`) holds on
`ball xStar δ₁ ∩ {x | 0 < h x < r₁}` (`r₁, δ₁ > 0`), then there exist `rBar > 0`,
`r₂ ∈ (0, rBar)`, `δ₂ > 0`, and `φ` satisfying `IsDesingularisation rBar φ` such that
`1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn rBar φ h) x` on
`closedBall xStar δ₂ ∩ {x | 0 < h x ≤ r₂}`. -/
theorem cor_sh_versus_kl_i_imp_ii {ρ r₁ δ₁ μ : ℝ} {h : X → EReal} {xStar : X}
    (hh : IsGammaRho ρ h) (hnn : ∀ x : X, 0 ≤ h x)
    (hS_eq : solutionSet h = {x : X | h x ≤ 0}) (hxStar : xStar ∈ solutionSet h)
    (hr₁ : 0 < r₁) (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hi : ∀ x ∈ Metric.ball xStar δ₁, 0 < h x → h x < (r₁ : EReal) →
      (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x) :
    ∃ rBar : ℝ, 0 < rBar ∧ ∃ r₂ ∈ Ioo 0 rBar, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ φ : ℝ → ℝ,
      IsDesingularisation rBar φ ∧ ∀ x ∈ Metric.closedBall xStar δ₂, 0 < h x → h x ≤ (r₂ : EReal) →
        1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisationOn rBar φ h) x := by
  obtain ⟨hδ₂, hrBar, -, r₂, hr₂, φ, hφ, hkl⟩ := hasProxKLAt_iff.1
    (hasProxKLAt_of_local_sharpness hh hnn hS_eq hxStar hr₁ hδ₁ hμ hi)
  exact ⟨r₁, hrBar, r₂, hr₂, _, hδ₂, φ, hφ, hkl⟩

/-- Global-composition companion to `cor_sh_versus_kl_i_imp_ii`: local sharpness around
`xStar ∈ solutionSet h = {x | h x ≤ 0}` also yields
`1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisation φ h) x` on
`closedBall xStar δ₂ ∩ {x | 0 < h x ≤ r₂}` via `subdiffNormInf_liftDesingularisation_ge_of_nonneg`.
-/
theorem cor_sh_versus_kl_i_imp_ii_global {ρ r₁ δ₁ μ : ℝ} {h : X → EReal} {xStar : X}
    (hh : IsGammaRho ρ h) (hnn : ∀ x : X, 0 ≤ h x)
    (hS_eq : solutionSet h = {x : X | h x ≤ 0}) (hxStar : xStar ∈ solutionSet h)
    (hr₁ : 0 < r₁) (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hi : ∀ x ∈ Metric.ball xStar δ₁, 0 < h x → h x < (r₁ : EReal) →
      (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x) :
    ∃ rBar : ℝ, 0 < rBar ∧ ∃ r₂ ∈ Ioo 0 rBar, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ φ : ℝ → ℝ,
      IsDesingularisation rBar φ ∧ ∀ x ∈ Metric.closedBall xStar δ₂, 0 < h x → h x ≤ (r₂ : EReal) →
        1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisation φ h) x := by
  obtain ⟨rBar, hrBar, r₂, hr₂, δ₂, hδ₂, φ, hφ, hkl⟩ :=
    cor_sh_versus_kl_i_imp_ii hh hnn hS_eq hxStar hr₁ hδ₁ hμ hi
  exact ⟨rBar, hrBar, r₂, hr₂, δ₂, hδ₂, φ, hφ, fun x hx hx_pos hx_le ↦
    (hkl x hx hx_pos hx_le).trans (subdiffNormInf_liftDesingularisation_ge_of_nonneg
      (hnn x) (hx_le.trans_lt (EReal.coe_lt_coe_iff.2 hr₂.2)))⟩

/-- Converse from linear-desingularisation proximal Kurdyka-Łojasiewicz to local sharpness on a
complete real inner product space `X` with scaled proximal modulus `ρ / (2 * μ)`: for continuous
nonnegative `ρ`-weakly convex `h : X → ℝ` with `xStar ∈ solutionSet h`, `r₂ ∈ (0, rBar)`,
`δ₂ > 0`, and `μ > 0`, if
`1 ≤ subdiffNormInf (ρ / (2 * μ)) (liftDesingularisation (fun t ↦ (1 / μ) * t) h) x` on
`closedBall xStar δ₂ ∩ {x | 0 < h x ≤ r₂}`, then
`(⨅ z, (h z : EReal)) + μ * dist(x, solutionSet h) ≤ h x` holds on
`ball xStar δ₁ ∩ {x | 0 < h x < r₁}` for some `r₁, δ₁ > 0`. -/
theorem cor_sh_versus_kl_ii_imp_i_scaled [CompleteSpace X] {ρ rBar r₂ δ₂ μ : ℝ} {h : X → ℝ}
    {xStar : X} (hcont : Continuous h) (hwc : PaperLib.Optimization.IsWeaklyConvexOn ρ h univ)
    (hnn : ∀ x : X, 0 ≤ h x) (hxStar : xStar ∈ solutionSet (fun y ↦ (h y : EReal)))
    (hr₂ : r₂ ∈ Ioo 0 rBar) (hδ₂ : 0 < δ₂) (hμ : 0 < μ)
    (hii : ∀ x ∈ Metric.closedBall xStar δ₂, 0 < (h x : EReal) → (h x : EReal) ≤ (r₂ : EReal) →
      1 ≤ subdiffNormInf (ρ / (2 * μ))
        (liftDesingularisation (fun t ↦ (1 / μ) * t) (fun y ↦ (h y : EReal))) x) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ Metric.ball xStar δ₁, 0 < (h x : EReal) → (h x : EReal) < (r₁ : EReal) →
        (⨅ z, (h z : EReal)) +
          ((μ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) : ℝ) : EReal) ≤
            (h x : EReal) := by
  let hE : X → EReal := fun y ↦ (h y : EReal)
  have hkl : ∀ x ∈ Metric.closedBall xStar δ₂, 0 < h x → h x ≤ r₂ →
      ∀ w ∈ proxEpsSubdiff (ρ / 2) 0 hE x, μ ≤ ‖w‖ := by
    intro x hx_cball hx_pos hx_le w hw
    have hstep := (one_le_subdiffNormInf_iff.1
      (hii x hx_cball (EReal.coe_pos.2 hx_pos) (EReal.coe_le_coe_iff.2 hx_le))) ((1 / μ) • w)
    have hmem : (1 / μ) • w ∈ proxEpsSubdiff (ρ / (2 * μ)) 0
        (liftDesingularisation (fun t ↦ (1 / μ) * t) hE) x := by
      change (1 / μ) • w ∈ proxEpsSubdiff (ρ / (2 * μ)) 0 (fun y ↦ (((1 / μ) * h y : ℝ) : EReal)) x
      rw [mem_proxEpsSubdiff_coe_iff]; rw [mem_proxEpsSubdiff_coe_iff] at hw; intro y
      have hmul := mul_le_mul_of_nonneg_left (hw y) (one_div_pos.2 hμ).le; rw [real_inner_smul_left]
      linarith [show 1 / μ * (ρ / 2 * ‖y - x‖ ^ 2) = ρ / (2 * μ) * ‖y - x‖ ^ 2 by ring]
    have hnorm := hstep hmem; rw [norm_smul, Real.norm_of_nonneg (one_div_pos.2 hμ).le] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm hμ.le
    have hcanc : μ * (1 / μ * ‖w‖) = ‖w‖ := by have : μ ≠ 0 := hμ.ne'; field_simp
    linarith
  obtain ⟨η, hη_pos, hsh⟩ := thm_stud_ward_half hcont hwc hnn hxStar hδ₂ hr₂.1 hμ hkl
  refine ⟨r₂, hr₂.1, η, hη_pos, fun x hx_ball hx_pos hx_lt ↦ ?_⟩
  rw [← apply_eq_iInf_of_mem_solutionSet hxStar, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hsh x hx_ball (EReal.coe_pos.1 hx_pos) (EReal.coe_lt_coe_iff.1 hx_lt)]

/-- Domain-restricted converse from linear-desingularisation proximal Kurdyka-Łojasiewicz on
`[0, rBar)` to local sharpness on a complete real inner product space `X` with scaled proximal
modulus `ρ / (2 * μ)`. -/
theorem cor_sh_versus_kl_ii_imp_i_scaled_on [CompleteSpace X] {ρ rBar r₂ δ₂ μ : ℝ} {h : X → ℝ}
    {xStar : X} (hcont : Continuous h) (hwc : PaperLib.Optimization.IsWeaklyConvexOn ρ h univ)
    (hnn : ∀ x : X, 0 ≤ h x) (hxStar : xStar ∈ solutionSet (fun y ↦ (h y : EReal)))
    (hr₂ : r₂ ∈ Ioo 0 rBar) (hδ₂ : 0 < δ₂) (hμ : 0 < μ)
    (hii : ∀ x ∈ Metric.closedBall xStar δ₂, 0 < (h x : EReal) → (h x : EReal) ≤ (r₂ : EReal) →
      1 ≤ subdiffNormInf (ρ / (2 * μ))
        (liftDesingularisationOn rBar (fun t ↦ (1 / μ) * t) (fun y ↦ (h y : EReal))) x) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ Metric.ball xStar δ₁, 0 < (h x : EReal) → (h x : EReal) < (r₁ : EReal) →
        (⨅ z, (h z : EReal)) +
          ((μ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) : ℝ) : EReal) ≤
            (h x : EReal) := by
  refine cor_sh_versus_kl_ii_imp_i_scaled hcont hwc hnn hxStar hr₂ hδ₂ hμ
    fun x hx_cball hx_pos hx_le ↦ ?_
  exact (hii x hx_cball hx_pos hx_le).trans (subdiffNormInf_liftDesingularisation_ge_of_nonneg
    (EReal.coe_nonneg.2 (hnn x)) (hx_le.trans_lt (EReal.coe_lt_coe_iff.2 hr₂.2)))

/-- Converse from linear-desingularisation proximal Kurdyka-Łojasiewicz with unscaled modulus
`ρ / 2` to local sharpness on a complete real inner product space `X` when `1 ≤ μ` or `ρ = 0`: for
continuous nonnegative `ρ`-weakly convex `h : X → ℝ` with `xStar ∈ solutionSet h`,
`r₂ ∈ (0, rBar)`, `δ₂ > 0`, and `μ > 0`, if
`1 ≤ subdiffNormInf (ρ / 2) (liftDesingularisation (fun t ↦ (1 / μ) * t) h) x` on
`closedBall xStar δ₂ ∩ {x | 0 < h x ≤ r₂}`, then
`(⨅ z, (h z : EReal)) + μ * dist(x, solutionSet h) ≤ h x` holds on
`ball xStar δ₁ ∩ {x | 0 < h x < r₁}` for some `r₁, δ₁ > 0`. -/
theorem cor_sh_versus_kl_ii_imp_i_of_one_le [CompleteSpace X] {ρ rBar r₂ δ₂ μ : ℝ} {h : X → ℝ}
    {xStar : X} (hcont : Continuous h) (hwc : PaperLib.Optimization.IsWeaklyConvexOn ρ h univ)
    (hnn : ∀ x : X, 0 ≤ h x) (hxStar : xStar ∈ solutionSet (fun y ↦ (h y : EReal)))
    (hr₂ : r₂ ∈ Ioo 0 rBar) (hδ₂ : 0 < δ₂) (hμ : 0 < μ) (hmod : 1 ≤ μ ∨ ρ = 0)
    (hii : ∀ x ∈ Metric.closedBall xStar δ₂, 0 < (h x : EReal) → (h x : EReal) ≤ (r₂ : EReal) →
      1 ≤ subdiffNormInf (ρ / 2)
        (liftDesingularisation (fun t ↦ (1 / μ) * t) (fun y ↦ (h y : EReal))) x) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ Metric.ball xStar δ₁, 0 < (h x : EReal) → (h x : EReal) < (r₁ : EReal) →
        (⨅ z, (h z : EReal)) +
          ((μ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) : ℝ) : EReal) ≤
            (h x : EReal) := by
  have hle_mod : ρ / (2 * μ) ≤ ρ / 2 := by
    rcases hmod with hμ1 | rfl
    · have := hwc.nonneg; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · simp
  refine cor_sh_versus_kl_ii_imp_i_scaled hcont hwc hnn hxStar hr₂ hδ₂ hμ fun x h1 h2 h3 ↦ ?_
  rw [one_le_subdiffNormInf_iff]; exact fun z hz ↦ (one_le_subdiffNormInf_iff.1 (hii x h1 h2 h3)) z
    (VariationalAnalysis.proxEpsSubdiff_mono_const hle_mod hz)

end InnerProduct

private abbrev dyadicA (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
private def dyadicArch (x : ℝ) : ℝ := ∑' k : ℕ, max 0 ((x - dyadicA k) * (2 * dyadicA k - x))
private lemma dyadicA_pos (k : ℕ) : 0 < dyadicA k := by positivity
private lemma two_mul_dyadicA (k : ℕ) : 2 * dyadicA k = (1 / 2 : ℝ) ^ k := by
  simp only [dyadicA, pow_succ]; ring

private lemma dyadic_term_nonpos_of_ne {j k : ℕ} (hjk : j ≠ k) {x : ℝ}
    (hx : x ∈ Icc (dyadicA k) (2 * dyadicA k)) : (x - dyadicA j) * (2 * dyadicA j - x) ≤ 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : x ≤ dyadicA j := hx.2.trans
      ((two_mul_dyadicA k).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle)
      (sub_nonneg.2 (by linarith [dyadicA_pos j]))
  · have hge : 2 * dyadicA j ≤ x := ((two_mul_dyadicA j).trans_le
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt)).trans hx.1
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by linarith [dyadicA_pos j]))
      (sub_nonpos.2 hge)

private lemma dyadic_term_le_quarter_pow (k : ℕ) (x : ℝ) :
    ‖max (0 : ℝ) ((x - dyadicA k) * (2 * dyadicA k - x))‖ ≤ (1 / 4 : ℝ) ^ k := by
  rw [Real.norm_of_nonneg (le_max_left _ _)]; refine max_le (by positivity) ?_
  have hle : dyadicA k / 2 ≤ (1 / 2 : ℝ) ^ k := by rw [← two_mul_dyadicA]; linarith [dyadicA_pos k]
  exact ((by nlinarith [sq_nonneg (x - 3 / 2 * dyadicA k)] :
    (x - dyadicA k) * (2 * dyadicA k - x) ≤ (dyadicA k / 2) ^ 2).trans
    (pow_le_pow_left₀ (by positivity) hle 2)).trans_eq (by rw [sq, ← mul_pow]; norm_num)

private lemma continuous_dyadicArch : Continuous dyadicArch :=
  continuous_tsum (fun _ ↦ continuous_const.max
    ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) dyadic_term_le_quarter_pow
private lemma dyadicArch_nonneg (x : ℝ) : 0 ≤ dyadicArch x := tsum_nonneg fun _ ↦ le_max_left _ _
private lemma dyadicArch_eq_on_Icc {k : ℕ} {x : ℝ} (hx : x ∈ Icc (dyadicA k) (2 * dyadicA k)) :
    dyadicArch x = (x - dyadicA k) * (2 * dyadicA k - x) := by
  simp only [dyadicArch]
  rw [tsum_eq_single k (fun j hjk ↦ max_eq_left (dyadic_term_nonpos_of_ne hjk hx))]
  exact max_eq_right (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2))
private lemma exists_mem_Ioo_of_dyadicArch_pos {x : ℝ} (hx : 0 < dyadicArch x) :
    ∃ k : ℕ, x ∈ Ioo (dyadicA k) (2 * dyadicA k) := by
  by_contra hall
  have hzero (k : ℕ) : max (0 : ℝ) ((x - dyadicA k) * (2 * dyadicA k - x)) = 0 := max_eq_left (by
    by_contra hpos; push Not at hpos; rcases mul_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hall ⟨k, sub_pos.1 h1, sub_pos.1 h2⟩
    · linarith [sub_neg.1 h1, sub_neg.1 h2, dyadicA_pos k])
  have heq0 : dyadicArch x = 0 := by simp only [dyadicArch]; convert tsum_zero with k; exact hzero k
  linarith

private lemma isWeaklyConvexOn_dyadicArch :
    PaperLib.Optimization.IsWeaklyConvexOn 2 dyadicArch univ := by
  rw [PaperLib.Optimization.isWeaklyConvexOn_iff]; refine ⟨by norm_num, ?_⟩
  let g : ℕ → ℝ → ℝ := fun k x ↦ max (x ^ 2) (3 * dyadicA k * x - 2 * dyadicA k ^ 2)
  have hg_id (k : ℕ) (x : ℝ) :
      3 * dyadicA k * x - 2 * dyadicA k ^ 2 - x ^ 2 = (x - dyadicA k) * (2 * dyadicA k - x) := by
    ring
  have hbdd (x : ℝ) : BddAbove (range fun k : ℕ ↦ g k x) :=
    ⟨max (x ^ 2) (3 * |x|), forall_mem_range.2 fun k ↦ max_le_max le_rfl (by
      nlinarith [pow_le_one₀ (n := k + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
        le_abs_self x, abs_nonneg x, sq_nonneg (dyadicA k), (dyadicA_pos k).le])⟩
  have hsup_eq (x : ℝ) : dyadicArch x + x ^ 2 = ⨆ k : ℕ, g k x := by
    by_cases hpos : 0 < dyadicArch x
    · obtain ⟨k, hk⟩ := exists_mem_Ioo_of_dyadicArch_pos hpos
      have hk_val := dyadicArch_eq_on_Icc ⟨hk.1.le, hk.2.le⟩
      have hgk : g k x = dyadicArch x + x ^ 2 := by
        simp only [g, hk_val]
        rw [max_eq_right (by linarith [hg_id k x, mul_pos (sub_pos.2 hk.1) (sub_pos.2 hk.2)])]
        linarith [hg_id k x]
      refine le_antisymm (hgk ▸ le_ciSup (hbdd x) k) (ciSup_le fun j ↦ ?_)
      by_cases hjk : j = k
      · rw [hjk, hgk]
      · rw [show g j x = x ^ 2 from max_eq_left
          (by linarith [hg_id j x, dyadic_term_nonpos_of_ne hjk ⟨hk.1.le, hk.2.le⟩])]
        linarith [dyadicArch_nonneg x]
    · have h0 : dyadicArch x = 0 := le_antisymm (not_lt.1 hpos) (dyadicArch_nonneg x)
      have hall_le (k : ℕ) : g k x = x ^ 2 := max_eq_left (by
        by_contra hgt; push Not at hgt
        rcases mul_pos_iff.1 (by linarith [hg_id k x] :
          0 < (x - dyadicA k) * (2 * dyadicA k - x)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith [dyadicArch_eq_on_Icc ⟨(sub_pos.1 h1).le, (sub_pos.1 h2).le⟩]
        · linarith [sub_neg.1 h1, sub_neg.1 h2, dyadicA_pos k])
      simp [h0, hall_le]
  have hsq_conv : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    by simp only [smul_eq_mul]; obtain rfl : b = 1 - a := by linarith
       nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hg_conv (k : ℕ) : ConvexOn ℝ univ (g k) := hsq_conv.sup ⟨convex_univ,
    fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      linarith [show 2 * dyadicA k ^ 2 = (a + b) * (2 * dyadicA k ^ 2) by rw [hab, one_mul]]⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ) / 2 * (a * x + b * y) ^ 2 = (a * x + b * y) ^ 2 by ring,
    show (2 : ℝ) / 2 * x ^ 2 = x ^ 2 by ring, show (2 : ℝ) / 2 * y ^ 2 = y ^ 2 by ring,
    hsup_eq, hsup_eq, hsup_eq]
  refine ciSup_le fun k ↦ ?_; have hstep := (hg_conv k).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hstep
  exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) k) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y) k) hb))

/-- When `0 < μ < 1` (`μ = 1 / 2`, `ρ = 2`), the unscaled `(ρ / 2)`-proximal Kurdyka-Łojasiewicz
condition for `(1 / μ) * h` does not imply local sharpness: there exists a continuous nonnegative
`h : ℝ → ℝ` in `Γ_2(ℝ)` with `0 ∈ solutionSet h = {x | h x ≤ 0}` satisfying
`1 ≤ subdiffNormInf (2 / 2) (liftDesingularisation (fun t ↦ (1 / (1 / 2)) * t) h) x` on
`closedBall 0 (1 / 2) ∩ {x | 0 < h x ≤ 1 / 2}`, yet failing the local sharpness lower bound around
`0` for all `r₁, δ₁, μ₁ > 0`. -/
theorem not_cor_sh_versus_kl_ii_imp_i_unscaled :
    ∃ h : ℝ → ℝ, Continuous h ∧ IsGammaRho 2 (fun x ↦ (h x : EReal)) ∧
      (∀ x : ℝ, 0 ≤ (h x : EReal)) ∧ (0 : ℝ) ∈ solutionSet (fun x ↦ (h x : EReal)) ∧
      solutionSet (fun x ↦ (h x : EReal)) = {x : ℝ | (h x : EReal) ≤ 0} ∧
      IsDesingularisation 1 (fun t ↦ (1 / (1 / 2 : ℝ)) * t) ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ) (1 / 2),
        0 < (h x : EReal) → (h x : EReal) ≤ ((1 / 2 : ℝ) : EReal) →
          1 ≤ subdiffNormInf (2 / 2)
            (liftDesingularisation (fun t ↦ (1 / (1 / 2 : ℝ)) * t) (fun y ↦ (h y : EReal))) x) ∧
      ¬ ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ μ₁ : ℝ, 0 < μ₁ ∧
        ∀ x ∈ Metric.ball (0 : ℝ) δ₁, 0 < (h x : EReal) → (h x : EReal) < (r₁ : EReal) →
          (⨅ z : ℝ, (h z : EReal)) +
            ((μ₁ * Metric.infDist x (solutionSet (fun y ↦ (h y : EReal))) : ℝ) : EReal) ≤
              (h x : EReal) := by
  let hE : ℝ → EReal := fun x ↦ (dyadicArch x : EReal)
  have h0_val : dyadicArch 0 = 0 := by
    simp only [dyadicArch]; convert tsum_zero with k
    exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith [dyadicA_pos k])
      (by linarith [dyadicA_pos k]))
  have h0_mem : (0 : ℝ) ∈ solutionSet hE := mem_solutionSet_iff.2 fun y ↦ by
    simp only [hE, EReal.coe_le_coe_iff, h0_val]; exact dyadicArch_nonneg y
  have hS_eq : solutionSet hE = {x : ℝ | hE x ≤ 0} := by
    ext x; rw [mem_solutionSet_iff]
    simp only [hE, EReal.coe_le_coe_iff, mem_ofPred_eq, EReal.coe_nonpos]
    exact ⟨fun hx ↦ (hx 0).trans_eq h0_val, fun hx y ↦ hx.trans (dyadicArch_nonneg y)⟩
  refine ⟨dyadicArch, continuous_dyadicArch, ⟨TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp continuous_dyadicArch).lowerSemicontinuous,
    VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn isWeaklyConvexOn_dyadicArch⟩,
    fun x ↦ EReal.coe_nonneg.2 (dyadicArch_nonneg x), h0_mem, hS_eq,
    isDesingularisation_const_mul zero_lt_one (by norm_num), ?_, ?_⟩
  · intro x _ hx_pos _; rw [one_le_subdiffNormInf_iff]; intro z hz; exfalso
    obtain ⟨k, hk⟩ := exists_mem_Ioo_of_dyadicArch_pos (EReal.coe_pos.1 hx_pos)
    let t := min (x - dyadicA k) (2 * dyadicA k - x) / 2
    have ht_pos : 0 < t := half_pos (lt_min (sub_pos.2 hk.1) (sub_pos.2 hk.2))
    have ht_l : t ≤ (x - dyadicA k) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have ht_r : t ≤ (2 * dyadicA k - x) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have heq_fn : liftDesingularisation (fun s : ℝ ↦ (1 / (1 / 2 : ℝ)) * s) hE =
        fun y : ℝ ↦ ((2 * dyadicArch y : ℝ) : EReal) := by
      ext y; simp [hE, liftDesingularisation_coe]
    rw [heq_fn, show (2 : ℝ) / 2 = 1 by norm_num, mem_proxEpsSubdiff_coe_iff] at hz
    have hp := hz (x + t); have hm := hz (x - t)
    simp only [dyadicArch_eq_on_Icc ⟨hk.1.le, hk.2.le⟩,
      dyadicArch_eq_on_Icc (x := x + t) ⟨by linarith, by linarith⟩,
      dyadicArch_eq_on_Icc (x := x - t) ⟨by linarith, by linarith⟩, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs, one_mul, sub_zero, add_sub_cancel_left,
      sub_sub_cancel_left] at hp hm; nlinarith [sq_pos_of_pos ht_pos]
  · rintro ⟨r₁, hr₁, δ₁, hδ₁, μ₁, hμ₁, hi⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hδ₁ (lt_min hr₁ hμ₁))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hk_δ : 2 * dyadicA k < δ₁ := (two_mul_dyadicA k).trans_lt (hk.trans_le (min_le_left _ _))
    have hk_r : (1 / 2 : ℝ) ^ k < r₁ := hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hk_μ : (1 / 2 : ℝ) ^ k < μ₁ := hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let p := dyadicA k / 2; let m := 3 / 2 * dyadicA k; have hp_pos : 0 < p := by positivity
    have hp_lt : p < (1 / 2 : ℝ) ^ k := by
      have := two_mul_dyadicA k; dsimp only [p]; linarith [dyadicA_pos k]
    have hm_val : dyadicArch m = p ^ 2 := by
      rw [dyadicArch_eq_on_Icc (k := k) ⟨by dsimp only [m]; linarith [dyadicA_pos k],
        by dsimp only [m]; linarith [dyadicA_pos k]⟩]; dsimp only [m, p]; ring
    have hm_ball : m ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (by dsimp only [m]; linarith [dyadicA_pos k])]
      exact (by dsimp only [m]; linarith [dyadicA_pos k] : m < 2 * dyadicA k).trans hk_δ
    have hm_lt_r₁ : hE m < (r₁ : EReal) := by
      rw [EReal.coe_lt_coe_iff, hm_val]
      have : p ≤ 1 := by
        have : dyadicA k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); dsimp only [p]; linarith
      exact (by nlinarith : p ^ 2 ≤ p).trans_lt (hp_lt.trans hk_r)
    have hd_ge : p ≤ Metric.infDist m (solutionSet hE) :=
      (Metric.le_infDist ⟨0, h0_mem⟩).2 fun s hs ↦ by
        rw [Real.dist_eq]; by_contra hlt_p; push Not at hlt_p; have habs := abs_lt.1 hlt_p
        rw [hS_eq] at hs; refine not_le_of_gt (EReal.coe_pos.2 ?_) hs
        rw [dyadicArch_eq_on_Icc (k := k) ⟨by dsimp only [m, p] at habs; linarith,
          by dsimp only [m, p] at habs; linarith⟩]
        exact mul_pos (sub_pos.2 (by dsimp only [m, p] at habs; linarith))
          (sub_pos.2 (by dsimp only [m, p] at habs; linarith))
    have hstep := hi m hm_ball (EReal.coe_pos.2 (hm_val ▸ sq_pos_of_pos hp_pos)) hm_lt_r₁
    rw [← apply_eq_iInf_of_mem_solutionSet h0_mem,
      show hE 0 = ((0 : ℝ) : EReal) by simp [hE, h0_val], ← EReal.coe_add, zero_add,
      EReal.coe_le_coe_iff, hm_val] at hstep
    have hμp : μ₁ * p ≤ p * p := by
      simpa only [sq] using (mul_le_mul_of_nonneg_left hd_ge hμ₁.le).trans hstep
    linarith [le_of_mul_le_mul_right hμp hp_pos]

/-- Joint intended-domain non-vacuity witness for Definition 8 and
Proposition 3 on `ℝ` via `h(x) = |x|` (`ρ = 2`, `xStar = 0`, `μ = 1`):
establishes continuity, `IsGammaRho 2`, nonnegativity, `solutionSet = {x | h x ≤ 0}`,
`0 ∈ solutionSet`, `IsLocallySharp 1 1`, `HasProxKLAt 2 (min (1 / 2) (1 / (2 + 1))) 1`, and the
unscaled `(ii)` bound `1 ≤ subdiffNormInf (2 / 2) (liftDesingularisation (fun t ↦ (1 / 1) * t) h) x`
on `closedBall 0 (1 / 3) ∩ {x | 0 < h x ≤ 1 / 2}`. -/
theorem exists_hasProxKLAt_and_local_sharpness :
    Continuous (fun x : ℝ ↦ |x|) ∧
      IsGammaRho 2 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      (∀ x : ℝ, (0 : EReal) ≤ ((|x| : ℝ) : EReal)) ∧
      solutionSet (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) = {x : ℝ | ((|x| : ℝ) : EReal) ≤ 0} ∧
      (0 : ℝ) ∈ solutionSet (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      IsLocallySharp 1 1 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      HasProxKLAt 2 (min (1 / 2) (1 / (2 + 1))) 1 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ) (1 / 3),
        0 < ((|x| : ℝ) : EReal) → ((|x| : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) →
          1 ≤ subdiffNormInf (2 / 2)
            (liftDesingularisation (fun t ↦ (1 / 1 : ℝ) * t) (fun y : ℝ ↦ ((|y| : ℝ) : EReal)))
            x) := by
  let hE : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hwc0 : PaperLib.Optimization.IsWeaklyConvexOn 0 (fun x : ℝ ↦ |x|) univ := by
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hgamma2 : IsGammaRho 2 hE :=
    (isGammaRho_iff.2 ⟨TauCeti.isProper_coe abs,
      (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous,
      VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn hwc0⟩).mono (by norm_num)
  have hnn : ∀ x : ℝ, (0 : EReal) ≤ hE x := fun x ↦ EReal.coe_nonneg.2 (abs_nonneg x)
  have h0_mem : (0 : ℝ) ∈ solutionSet hE := mem_solutionSet_iff.2 fun y ↦ by
    simp [hE, abs_nonneg y]
  have hS_eq : solutionSet hE = {x : ℝ | hE x ≤ 0} := by
    ext x; rw [mem_solutionSet_iff]
    simp only [hE, EReal.coe_le_coe_iff, mem_ofPred_eq, EReal.coe_nonpos]
    exact ⟨fun hx ↦ by simpa using hx 0, fun hx y ↦ hx.trans (abs_nonneg y)⟩
  have hS_zero : solutionSet hE = {0} := by
    ext x; rw [hS_eq]; simp [hE]
  have hiInf_zero : (⨅ z : ℝ, hE z) = ((0 : ℝ) : EReal) := by
    rw [← apply_eq_iInf_of_mem_solutionSet h0_mem]; simp [hE]
  have hsharp : IsLocallySharp 1 1 hE := by
    rw [isLocallySharp_iff]
    refine ⟨zero_lt_one, zero_lt_one, ⟨0, h0_mem⟩, fun x _ ↦ ?_⟩
    rw [hiInf_zero, hS_zero, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul,
      ← EReal.coe_add, zero_add]
  have hkl_at : HasProxKLAt 2 (min (1 / 2) (1 / (2 + 1))) 1 hE 0 := by
    refine hasProxKLAt_of_local_sharpness hgamma2 hnn hS_eq h0_mem zero_lt_one zero_lt_one
      zero_lt_one fun x _ _ _ ↦ ?_
    rw [hiInf_zero, hS_zero, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul,
      ← EReal.coe_add, zero_add]
  refine ⟨continuous_abs, hgamma2, hnn, hS_eq, h0_mem, hsharp, hkl_at, ?_⟩
  intro x _ hx_pos _
  rw [one_le_subdiffNormInf_iff]
  intro z hz
  have heq_fn : liftDesingularisation (fun t ↦ (1 / 1 : ℝ) * t) hE = hE := by
    ext y; simp [hE, liftDesingularisation_coe]
  rw [heq_fn, show (2 : ℝ) / 2 = 1 by norm_num, mem_proxEpsSubdiff_coe_iff] at hz
  have hx_ne : x ≠ 0 := by
    intro hx0
    subst hx0
    simp at hx_pos
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos_r
  · have ht_pos : 0 < (-x) / 2 := half_pos (neg_pos.2 hx_neg)
    have hz_eq : z = -1 := by
      have hz_le : z ≤ -1 := by
        by_contra hgt; push Not at hgt
        let s := min ((-x) / 2) ((z + 1) / 2)
        have hs_pos : 0 < s := lt_min ht_pos (by linarith)
        have hs_lt : s < -x := (min_le_left _ _).trans_lt (half_lt_self (neg_pos.2 hx_neg))
        have hps := hz (x + s)
        rw [abs_of_neg hx_neg, abs_of_neg (by linarith),
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul, sub_zero,
          add_sub_cancel_left] at hps
        have hs_le : s ≤ (z + 1) / 2 := min_le_right _ _
        nlinarith
      have hz_ge : -1 ≤ z := by
        by_contra hlt; push Not at hlt
        let s := min ((-x) / 2) (-(z + 1) / 2)
        have hs_pos : 0 < s := lt_min ht_pos (by linarith)
        have hms := hz (x - s)
        rw [abs_of_neg hx_neg, abs_of_neg (by linarith),
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul, sub_zero,
          sub_sub_cancel_left] at hms
        have hs_le : s ≤ -(z + 1) / 2 := min_le_right _ _
        nlinarith
      linarith
    rw [hz_eq, norm_neg, norm_one]
  · have ht_pos : 0 < x / 2 := half_pos hx_pos_r
    have hz_eq : z = 1 := by
      have hz_le : z ≤ 1 := by
        by_contra hgt; push Not at hgt
        let s := min (x / 2) ((z - 1) / 2)
        have hs_pos : 0 < s := lt_min ht_pos (by linarith)
        have hps := hz (x + s)
        rw [abs_of_pos hx_pos_r, abs_of_pos (by linarith),
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul, sub_zero,
          add_sub_cancel_left] at hps
        have hs_le : s ≤ (z - 1) / 2 := min_le_right _ _
        nlinarith
      have hz_ge : 1 ≤ z := by
        by_contra hlt; push Not at hlt
        let s := min (x / 2) ((1 - z) / 2)
        have hs_pos : 0 < s := lt_min ht_pos (by linarith)
        have hs_lt : s < x := (min_le_left _ _).trans_lt (half_lt_self hx_pos_r)
        have hms := hz (x - s)
        rw [abs_of_pos hx_pos_r, abs_of_pos (by linarith),
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul, sub_zero,
          sub_sub_cancel_left] at hms
        have hs_le : s ≤ (1 - z) / 2 := min_le_right _ _
        nlinarith
      linarith
    rw [hz_eq, norm_one]

/-- The quadratic function `h(x) = x ^ 2` on `ℝ` satisfies the proximal Kurdyka-Łojasiewicz
inequality `HasProxKLAt ρ 1 1 (fun x ↦ ((x ^ 2 : ℝ) : EReal)) 0` for every `ρ ≥ 0` with
desingularisation `φ(t) = 2 * √t` and `r = 1 / 2` (`13_arxiv.tex:834`, contrasting with
`not_isLocallySharp_sq`). -/
theorem hasProxKLAt_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasProxKLAt ρ 1 1 (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 := by
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (1 / Real.sqrt t) t := by
    intro t ht
    have hsq := (Real.hasDerivAt_sqrt ht.1.ne').const_mul 2
    refine hsq.congr_deriv ?_
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
    field_simp
  have hφ : IsDesingularisation 1 φ := by
    refine isDesingularisation_iff.2 ⟨zero_lt_one,
      (continuous_const.mul Real.continuous_sqrt).continuousOn,
      by simp [φ],
      fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt,
      ?_, fun t ht ↦ ?_⟩
    · have hcont : ContinuousOn (fun t : ℝ ↦ 1 / Real.sqrt t) (Ioo 0 1) :=
        continuousOn_const.div Real.continuous_sqrt.continuousOn
          fun t ht ↦ (Real.sqrt_pos.2 ht.1).ne'
      exact hcont.congr fun t ht ↦ (hderiv t ht).deriv
    · rw [(hderiv t ht).deriv]
      exact one_div_pos.2 (Real.sqrt_pos.2 ht.1)
  rw [hasProxKLAt_iff]
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, φ, hφ, ?_⟩
  intro x _ hx_pos hx_le
  rw [one_le_subdiffNormInf_iff]
  intro z hz
  have hx_sq_pos : 0 < x ^ 2 := by simpa using EReal.coe_pos.1 hx_pos
  have hx_sq_le : x ^ 2 ≤ 1 / 2 := by simpa using EReal.coe_le_coe_iff.1 hx_le
  have hx_sq_lt1 : x ^ 2 < 1 := by linarith
  have hx_ne : x ≠ 0 := sq_pos_iff.1 hx_sq_pos
  have habs_pos : 0 < |x| := abs_pos.2 hx_ne
  have habs_lt1 : |x| < 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hmem := mem_proxEpsSubdiff_iff.1 hz
  have hval_x : liftDesingularisationOn 1 φ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) x =
      ((2 * |x| : ℝ) : EReal) := by
    rw [liftDesingularisationOn_coe, ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ⟨sq_nonneg x, hx_sq_lt1⟩)]
    simp [φ, Real.sqrt_sq_eq_abs]
  have heval : ∀ y : ℝ, y ^ 2 < 1 →
      2 * |x| + z * (y - x) - (ρ / 2) * (y - x) ^ 2 ≤ 2 * |y| := by
    intro y hy_lt1
    have hstep := hmem.2.2 y
    have hval_y : liftDesingularisationOn 1 φ (fun u : ℝ ↦ ((u ^ 2 : ℝ) : EReal)) y =
        ((2 * |y| : ℝ) : EReal) := by
      rw [liftDesingularisationOn_coe, ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot ⟨sq_nonneg y, hy_lt1⟩)]
      simp [φ, Real.sqrt_sq_eq_abs]
    rw [hval_x, hval_y, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sub_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    linarith
  let δ := min (|x| / 2) ((1 - |x|) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos habs_pos) (half_pos (sub_pos.2 habs_lt1))
  have hδ_le1 : δ ≤ |x| / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - |x|) / 2 := min_le_right _ _
  have hbound : ∀ s : ℝ, 0 < s → s ≤ δ →
      2 * |x + s| - 2 * |x| ≥ z * s - (ρ / 2) * s ^ 2 ∧
      2 * |x - s| - 2 * |x| ≥ -z * s - (ρ / 2) * s ^ 2 := by
    intro s hs_pos hs_le
    have hs_le_half : s ≤ (1 - |x|) / 2 := hs_le.trans hδ_le2
    have hxp_lt1 : (x + s) ^ 2 < 1 := by
      have habs_p : |x + s| < 1 := by
        calc |x + s| ≤ |x| + |s| := abs_add_le x s
          _ = |x| + s := by rw [abs_of_pos hs_pos]
          _ ≤ |x| + (1 - |x|) / 2 := by linarith
          _ < 1 := by linarith
      nlinarith [sq_abs (x + s), abs_nonneg (x + s)]
    have hxm_lt1 : (x - s) ^ 2 < 1 := by
      have habs_m : |x - s| < 1 := by
        calc |x - s| ≤ |x| + |s| := abs_sub x s
          _ = |x| + s := by rw [abs_of_pos hs_pos]
          _ ≤ |x| + (1 - |x|) / 2 := by linarith
          _ < 1 := by linarith
      nlinarith [sq_abs (x - s), abs_nonneg (x - s)]
    have hp := heval (x + s) hxp_lt1
    have hm := heval (x - s) hxm_lt1
    rw [add_sub_cancel_left] at hp
    rw [sub_sub_cancel_left] at hm
    exact ⟨by linarith, by linarith⟩
  have hnorm_ge : 2 ≤ ‖z‖ := by
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos_r
    · have hz_le : z ≤ -2 := by
        by_contra hgt; push Not at hgt
        let s := min δ ((z + 2) / (ρ + 1))
        have hs_pos : 0 < s := lt_min hδ_pos (div_pos (by linarith) (by positivity))
        have hstep := (hbound s hs_pos (min_le_left _ _)).1
        have hs_lt_x : s < -x := by
          have hs_le_abs : s ≤ |x| / 2 := (min_le_left _ _).trans hδ_le1
          rw [abs_of_neg hx_neg] at hs_le_abs
          linarith
        rw [abs_of_neg hx_neg, abs_of_neg (by linarith)] at hstep
        have hs_le_z : s ≤ (z + 2) / (ρ + 1) := min_le_right _ _
        have hmul : (ρ + 1) * s ≤ z + 2 := by
          linarith [(le_div_iff₀ (by positivity : 0 < ρ + 1)).1 hs_le_z]
        nlinarith [sq_pos_of_pos hs_pos]
      rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    · have hz_ge : 2 ≤ z := by
        by_contra hlt; push Not at hlt
        let s := min δ ((2 - z) / (ρ + 1))
        have hs_pos : 0 < s := lt_min hδ_pos (div_pos (by linarith) (by positivity))
        have hstep := (hbound s hs_pos (min_le_left _ _)).2
        have hs_lt_x : s < x := by
          have hs_le_abs : s ≤ |x| / 2 := (min_le_left _ _).trans hδ_le1
          rw [abs_of_pos hx_pos_r] at hs_le_abs
          linarith
        rw [abs_of_pos hx_pos_r, abs_of_pos (by linarith)] at hstep
        have hs_le_z : s ≤ (2 - z) / (ρ + 1) := min_le_right _ _
        have hmul : (ρ + 1) * s ≤ 2 - z := by
          linarith [(le_div_iff₀ (by positivity : 0 < ρ + 1)).1 hs_le_z]
        nlinarith [sq_pos_of_pos hs_pos]
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  linarith

end Papers.arxiv_2303_14021
end
