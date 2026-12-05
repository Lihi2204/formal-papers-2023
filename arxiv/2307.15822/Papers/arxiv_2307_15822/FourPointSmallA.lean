module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.A2Framework
public import Papers.arxiv_2307_15822.SmallABounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Four-Point Magic Interpolant Construction and Small/Intermediate-`a` Optimality

Formalizes Section 4.1 through Section 4.1.1 (`0 < a ≤ 21`) of Hardin and Tenpas, *Universally
Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean
axioms:

* Piecewise four-point coefficient `b1FourPoint` (`\eqref{coeffchoice4pt}`), strict positivity
  `b1FourPoint_pos` for all `0 < a`, and the magic interpolant `g4Magic` (`\eqref{ga4}`).
* Lemma `third_order_partial` establishing strict positivity of both
  third-order mixed partial derivative orders `∂₁ ∂₂² tildeFA2 a` and `∂₂² ∂₁ tildeFA2 a` on
  `[-1, 1] × [1 / 2, 1]` and `tildeDeltaA2` for all `0 < a`.
* Lemma `vertbdry` proving `h̃(-1, t₂) ≤ tildeFA2 a (-1, t₂)` on `[1 / 2, 1]`
  with equality if and only if `t₂ = 1` for any quadratic interpolant matching at `(-1, 1)` with
  strict slack at `(-1, 1 / 2)` and nonpositive slope difference at `(-1, 1)`.
* Lemma `inequalitystring` for `0 < a ≤ 21`, uniqueness-sharp magic
  interpolant inequality `g4Magic_le_tildeFA2_of_le_twentyOne` on `tildeDeltaA2`, and `F_{a, A₂}`
  optimality `isOptimalConfig_omega4Star_of_le_twentyOne` (and general coset optimality
  `isOptimalConfig_fourPoint_of_le_twentyOne`) for `0 < a ≤ 21`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 4 (`\eqref{ga4}`, `\eqref{coeffchoice4pt}`, lines 1175–1189): `b1FourPoint`, `g4Magic`.
* Section 4.1 (Lemma `\label{3rdorderpartial}`, lines 1213–1220): `third_order_partial`,
  `third_order_partial_tildeDeltaA2`.
* Section 4.1 (Lemma `\label{vertbdry}`, lines 1222–1233): `vertbdry`.
* Section 4.1.1 (Lemma `\label{inequalitystring}` and small/intermediate-`a` optimality, lines
  1237–1276): `inequalitystring`, `g4Magic_le_tildeFA2_of_le_twentyOne`,
  `isOptimalConfig_fourPoint_of_le_twentyOne`, `isOptimalConfig_omega4Star_of_le_twentyOne`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`), line 1248 of Lemma
`\label{inequalitystring}` prints `\partial^2(\tilde{F} - \tilde{g}) / (\partial t_1 \partial t_2)
(-1, 1 / 2)` on the right-hand side where `\partial^2 \tilde{F} / (\partial t_1 \partial t_2)
(-1, 1 / 2)` is proved in Appendix C.2 / D.2 and applied in line 1275;
`inequalitystring_printed_rhs_counterexample` refutes the printed right-hand side directly on
`tildeFA2 10` and `g4Magic 10`.
-/

public section

namespace Papers.arxiv_2307_15822

open Set
open scoped Pointwise

/-! ### 1. Piecewise Four-Point Coefficient `b1FourPoint` and Magic Interpolant `g4Magic` -/

/-- Piecewise linear coefficient `b₁` of the four-point magic interpolant:
`2 ∂₁ F̃_{a, A₂}(-1, 1 / 2)` for `a ≤ 21` and `∂₂ F̃_{a, A₂}(-1, 1)` for `21 < a`. -/
noncomputable def b1FourPoint (a : ℝ) : ℝ :=
  if a ≤ 21 then 2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1)
  else deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1

/-- Definitional unfolding of `b1FourPoint`. -/
theorem b1FourPoint_def (a : ℝ) :
    b1FourPoint a =
      if a ≤ 21 then 2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1)
      else deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 := by
  rw [b1FourPoint]

/-- Formula for `b1FourPoint a` in the small/intermediate regime `a ≤ 21`. -/
theorem b1FourPoint_of_le_twentyOne {a : ℝ} (ha : a ≤ 21) :
    b1FourPoint a = 2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) := by
  rw [b1FourPoint_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha h

/-- Formula for `b1FourPoint a` in the large-parameter regime `21 < a`. -/
theorem b1FourPoint_of_gt_twentyOne {a : ℝ} (ha : 21 < a) :
    b1FourPoint a = deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 := by
  rw [b1FourPoint_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ha)

/-- Strict positivity of `b1FourPoint a` for all `0 < a`. -/
theorem b1FourPoint_pos {a : ℝ} (ha : 0 < a) : 0 < b1FourPoint a := by
  by_cases h21 : a ≤ 21
  · rw [b1FourPoint_of_le_twentyOne h21]
    exact mul_pos zero_lt_two (deriv_tildeFA2_fst_neg_one_half_pos ha)
  · rw [b1FourPoint_of_gt_twentyOne (lt_of_not_ge h21)]
    have hp := pospartials ha (t₁ := -1) (t₂ := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    refine lt_of_le_of_ne hp.2.1 fun h0 ↦ ?_
    have heq := hp.2.2.mp h0.symm
    norm_num at heq

/-- Piecewise four-point magic interpolant `g̃_a(t₁, t₂) = F̃_a(-1, 1) + b₁ t₂ (t₁ + t₂)`. -/
noncomputable def g4Magic (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (p.1 + p.2)

/-- Definitional unfolding of `g4Magic`. -/
theorem g4Magic_def (a : ℝ) (p : ℝ × ℝ) :
    g4Magic a p = tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (p.1 + p.2) := by
  rw [g4Magic]

/-- Exact interpolation value of `g4Magic a` at the node `(-1, 1)`. -/
@[simp] theorem g4Magic_neg_one_one (a : ℝ) : g4Magic a (-1, 1) = tildeFA2 a (-1, 1) := by
  rw [g4Magic_def]; ring

/-! ### 2. Lemma `third_order_partial` -/

private lemma contDiff_tildeFA2 {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (tildeFA2 a) := by
  have heq : tildeFA2 a = fun p : ℝ × ℝ ↦
      f1Large a p.1 * f2Large a p.2 + f1Large a (-p.1) * f2Large a (-p.2) :=
    funext fun p ↦ (tildeFA2_eq_potA2Large ha p).trans (potA2Large_def a p)
  rw [heq]
  exact (((contDiff_f1Large ha).comp contDiff_fst).mul
      ((contDiff_f2Large ha).comp contDiff_snd)).add
    (((contDiff_f1Large ha).comp contDiff_fst.neg).mul
      ((contDiff_f2Large ha).comp contDiff_snd.neg))

private lemma differentiable_iteratedDeriv_f1Large {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n (f1Large a)) := by
  rw [iteratedDeriv_eq_iterate]
  exact (((contDiff_f1Large ha).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv
    n).differentiable (by simp)

private lemma differentiable_iteratedDeriv_f2Large {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n (f2Large a)) := by
  rw [f2Large_eq_f1Large_fun]
  exact differentiable_iteratedDeriv_f1Large (by positivity) n

private lemma iteratedDeriv_f2Large_pos_Icc {a : ℝ} (ha : 0 < a) (n : ℕ) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f2Large a) t₂ := by
  rw [f2Large_eq_f1Large_fun]
  exact iteratedDeriv_f1Large_pos (by positivity) n ht₂

private lemma neg_mem_Icc_symm {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    -t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma pi_sq_gt_96_div_10 : (96 / 10 : ℝ) < Real.pi ^ 2 := by
  have hpi := Real.pi_gt_d2
  nlinarith [Real.pi_pos]

private lemma third_deriv_tildeFA2_eq_large {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (s₁, s₂)) t₂) t₁ =
      deriv (f1Large a) t₁ * iteratedDeriv 2 (f2Large a) t₂ -
        deriv (f1Large a) (-t₁) * iteratedDeriv 2 (f2Large a) (-t₂) ∧
    iteratedDeriv 2 (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁) t₂ =
      deriv (f1Large a) t₁ * iteratedDeriv 2 (f2Large a) t₂ -
        deriv (f1Large a) (-t₁) * iteratedDeriv 2 (f2Large a) (-t₂) := by
  refine ⟨?_, ?_⟩
  · have h := iteratedDeriv_tildeFA2_eq ha 1 2 t₁ t₂
    rw [iteratedDeriv_one, iteratedDeriv_one] at h
    norm_num at h
    linarith
  · have heq : (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁) =
        fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) t₁ :=
      funext fun s₂ ↦ by rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, s₂)]
    rw [heq, iteratedDeriv_two_snd_deriv_fst_potA2Large ha t₁ t₂]

private lemma third_order_partial_corner {a : ℝ} (ha : 0 < a) :
    0 < deriv (f1Large a) (-1) * iteratedDeriv 2 (f2Large a) (1 / 2) -
      deriv (f1Large a) (- -1) * iteratedDeriv 2 (f2Large a) (-(1 / 2 : ℝ)) := by
  by_cases ha96 : 96 / 10 ≤ a
  · rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    exact third_order_partial_large_a ha96
  · have ha_pi : a ≤ Real.pi ^ 2 := by linarith [pi_sq_gt_96_div_10]
    rw [← (third_deriv_tildeFA2_eq_large ha (-1) (1 / 2)).1]
    have hfun : ∀ s₁, iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (s₁, s₂)) (1 / 2) =
        (Real.pi / (Real.sqrt 3 * a)) *
          iteratedDeriv 2 (fun s₂ ↦ potA2Small a (s₁, s₂)) (1 / 2) := fun s₁ ↦ by
      rw [funext fun s₂ ↦ tildeFA2_eq_potA2Small a (s₁, s₂), iteratedDeriv_const_mul_field]
    rw [funext hfun, deriv_const_mul_field]
    exact mul_pos (by positivity) (third_order_partial_small_a ha ha_pi).1

/-- **Lemma `third_order_partial`**: for every `0 < a` and `(t₁, t₂) ∈ [-1, 1] × [1 / 2, 1]`,
both third-order mixed partial derivatives `∂₁ ∂₂² tildeFA2 a` and `∂₂² ∂₁ tildeFA2 a` are
strictly positive. -/
theorem third_order_partial {a : ℝ} (ha : 0 < a) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 < deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (s₁, s₂)) t₂) t₁ ∧
      0 < iteratedDeriv 2 (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁) t₂ := by
  let H : ℝ → ℝ → ℝ := fun s₁ s₂ ↦
    deriv (fun u₁ ↦ iteratedDeriv 2 (fun u₂ ↦ tildeFA2 a (u₁, u₂)) s₂) s₁
  have hH_eq : ∀ s₁ s₂, H s₁ s₂ =
      deriv (f1Large a) s₁ * iteratedDeriv 2 (f2Large a) s₂ -
        deriv (f1Large a) (-s₁) * iteratedDeriv 2 (f2Large a) (-s₂) :=
    fun s₁ s₂ ↦ (third_deriv_tildeFA2_eq_large ha s₁ s₂).1
  have hmono2 : MonotoneOn (H (-1)) (Set.Icc (1 / 2) 1) := by
    have hderiv2 : ∀ s₂, HasDerivAt (H (-1))
        (deriv (f1Large a) (-1) * iteratedDeriv 3 (f2Large a) s₂ +
          deriv (f1Large a) 1 * iteratedDeriv 3 (f2Large a) (-s₂)) s₂ := fun s₂ ↦ by
      have hfun : H (-1) = fun u₂ ↦
          deriv (f1Large a) (-1) * iteratedDeriv 2 (f2Large a) u₂ -
            deriv (f1Large a) 1 * iteratedDeriv 2 (f2Large a) (-u₂) :=
        funext fun u₂ ↦ by rw [hH_eq (-1) u₂, neg_neg]
      rw [hfun]
      have hd1 := ((differentiable_iteratedDeriv_f2Large ha 2 s₂).hasDerivAt).const_mul
        (deriv (f1Large a) (-1))
      have hd2 := (((differentiable_iteratedDeriv_f2Large ha 2 (-s₂)).hasDerivAt).comp s₂
        (hasDerivAt_neg s₂)).const_mul (deriv (f1Large a) 1)
      rw [← iteratedDeriv_succ] at hd1 hd2
      exact (hd1.sub hd2).congr_deriv (by ring)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 / 2) 1)
      (fun s₂ _ ↦ (hderiv2 s₂).continuousAt.continuousWithinAt)
      (fun s₂ _ ↦ (hderiv2 s₂).hasDerivWithinAt) fun s₂ hs₂ ↦ by
        have hs₂' : s₂ ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [(interior_subset hs₂).1], (interior_subset hs₂).2⟩
        exact (add_pos
          (mul_pos (deriv_f1Large_pos ha ⟨le_rfl, by norm_num⟩)
            (iteratedDeriv_f2Large_pos_Icc ha 3 hs₂'))
          (mul_pos (deriv_f1Large_pos ha ⟨by norm_num, le_rfl⟩)
            (iteratedDeriv_f2Large_pos_Icc ha 3 (neg_mem_Icc_symm hs₂')))).le
  have hmono1 : MonotoneOn (fun s₁ ↦ H s₁ t₂) (Set.Icc (-1) 1) := by
    have hderiv1 : ∀ s₁, HasDerivAt (fun u₁ ↦ H u₁ t₂)
        (iteratedDeriv 2 (fun u₁ ↦ iteratedDeriv 2 (fun u₂ ↦ tildeFA2 a (u₁, u₂)) t₂) s₁)
        s₁ := fun s₁ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u₁ ↦ H u₁ t₂) := by
        rw [funext fun u₁ ↦ hH_eq u₁ t₂]
        have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (f1Large a)) :=
          ((contDiff_f1Large ha).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1
        exact (hd.mul contDiff_const).sub ((hd.comp contDiff_neg).mul contDiff_const)
      exact (hcd.differentiable (by simp) s₁).hasDerivAt
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1)
      (fun s₁ _ ↦ (hderiv1 s₁).continuousAt.continuousWithinAt)
      (fun s₁ _ ↦ (hderiv1 s₁).hasDerivWithinAt) fun s₁ hs₁ ↦
        (evenpartials ha (by decide : Even (2 + 2)) (interior_subset hs₁)
          ⟨by linarith [ht₂.1], ht₂.2⟩).le
  have hpos : 0 < H t₁ t₂ := by
    have hc : 0 < H (-1) (1 / 2) := by
      rw [hH_eq (-1) (1 / 2)]
      exact third_order_partial_corner ha
    exact lt_of_lt_of_le hc (le_trans (hmono2 ⟨le_rfl, by norm_num⟩ ht₂ ht₂.1)
      (hmono1 ⟨le_rfl, by norm_num⟩ ht₁ ht₁.1))
  refine ⟨hpos, ?_⟩
  rw [(third_deriv_tildeFA2_eq_large ha t₁ t₂).2, ← hH_eq t₁ t₂]
  exact hpos

/-- Specialization of `third_order_partial` to points `p ∈ tildeDeltaA2`. -/
theorem third_order_partial_tildeDeltaA2 {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ tildeDeltaA2) :
    0 < deriv (fun s₁ ↦ iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (s₁, s₂)) p.2) p.1 ∧
      0 < iteratedDeriv 2 (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) p.1) p.2 := by
  rw [mem_tildeDeltaA2_iff] at hp
  exact third_order_partial ha hp.1 hp.2.1

/-! ### 3. Lemma `vertbdry` -/

private lemma hasDerivAt_quad_vert (y₀ c₁ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ y₀ + c₁ * u * (-1 + u)) (c₁ * (2 * s - 1)) s := by
  have h : HasDerivAt (fun u : ℝ ↦ y₀ + c₁ * (-u + u ^ 2)) (c₁ * (-1 + 2 * s)) s := by
    have h1 := ((hasDerivAt_id s).neg.add (hasDerivAt_pow 2 s)).const_mul c₁
    exact ((hasDerivAt_const s y₀).add h1).congr_deriv (by ring)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv
    (by ring)

private lemma iteratedDeriv_four_quad_vert (y₀ c₁ s : ℝ) :
    iteratedDeriv 4 (fun u : ℝ ↦ y₀ + c₁ * u * (-1 + u)) s = 0 := by
  have hd1 : deriv (fun u : ℝ ↦ y₀ + c₁ * u * (-1 + u)) = fun u ↦ c₁ * (2 * u - 1) :=
    funext fun u ↦ (hasDerivAt_quad_vert y₀ c₁ u).deriv
  have hd2 : deriv (fun u : ℝ ↦ c₁ * (2 * u - 1)) = fun _ ↦ 2 * c₁ :=
    funext fun u ↦ by
      have h := (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul c₁
      exact (h.congr_deriv (by ring)).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hd1,
    show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd2,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', deriv_const', iteratedDeriv_one,
    deriv_const]

private lemma not_neg_pos_neg_of_strictMonoOn_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hmono : StrictMonoOn (deriv g) (Set.Icc (1 / 2) 1)) {η₁ η₂ η₃ : ℝ}
    (h01 : 1 / 2 < η₁) (h12 : η₁ < η₂) (h23 : η₂ < η₃) (h31 : η₃ < 1)
    (hg1 : g η₁ < 0) (hg2 : 0 < g η₂) (hg3 : g η₃ < 0) : False := by
  obtain ⟨ω₁, hω₁, hs₁⟩ := exists_hasDerivAt_eq_slope g (deriv g) h12
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivAt)
  obtain ⟨ω₂, hω₂, hs₂⟩ := exists_hasDerivAt_eq_slope g (deriv g) h23
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivAt)
  have hd1_pos : 0 < deriv g ω₁ := by
    rw [hs₁]; exact div_pos (by linarith) (by linarith)
  have hd2_neg : deriv g ω₂ < 0 := by
    rw [hs₂]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hlt := hmono ⟨by linarith [hω₁.1], by linarith [hω₁.2]⟩
    ⟨by linarith [hω₂.1], by linarith [hω₂.2]⟩ (lt_trans hω₁.2 hω₂.1)
  linarith

private lemma not_neg_then_pos_deriv_vert {δ : ℝ → ℝ} (hδ : ContDiff ℝ ⊤ δ)
    (hd_half : deriv δ (1 / 2) = 0) (hd_one : deriv δ 1 ≤ 0)
    (h4 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < iteratedDeriv 4 δ x) {ξ₁ ξ₂ : ℝ}
    (h01 : 1 / 2 < ξ₁) (h12 : ξ₁ < ξ₂) (h21 : ξ₂ < 1)
    (hd1 : deriv δ ξ₁ < 0) (hd2 : 0 < deriv δ ξ₂) : False := by
  have hd_diff : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n δ) := fun n ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact ((hδ.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv n).differentiable
      (by simp)
  have hd1_diff : Differentiable ℝ (deriv δ) :=
    ((hδ.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
  have hd2_diff : Differentiable ℝ (iteratedDeriv 2 δ) := hd_diff 2
  have hd3_diff : Differentiable ℝ (iteratedDeriv 3 δ) := hd_diff 3
  have hd2_eq : deriv (deriv δ) = iteratedDeriv 2 δ := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd3_eq : deriv (iteratedDeriv 2 δ) = iteratedDeriv 3 δ := by
    ext x; rw [iteratedDeriv_succ (n := 2)]
  have hd4_eq : deriv (iteratedDeriv 3 δ) = iteratedDeriv 4 δ := by
    ext x; rw [iteratedDeriv_succ (n := 3)]
  have hmono_d3 : StrictMonoOn (deriv (iteratedDeriv 2 δ)) (Set.Icc (1 / 2) 1) := by
    rw [hd3_eq]
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hd3_diff.continuous.continuousOn fun x hx ↦ by
      rw [hd4_eq]; exact h4 x (interior_subset hx)
  obtain ⟨η₁, hη₁, hs₁⟩ := exists_hasDerivAt_eq_slope (deriv δ) (deriv (deriv δ)) h01
    (fun t _ ↦ (hd1_diff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd1_diff t).hasDerivAt)
  obtain ⟨η₂, hη₂, hs₂⟩ := exists_hasDerivAt_eq_slope (deriv δ) (deriv (deriv δ)) h12
    (fun t _ ↦ (hd1_diff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd1_diff t).hasDerivAt)
  obtain ⟨η₃, hη₃, hs₃⟩ := exists_hasDerivAt_eq_slope (deriv δ) (deriv (deriv δ)) h21
    (fun t _ ↦ (hd1_diff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd1_diff t).hasDerivAt)
  rw [hd2_eq] at hs₁ hs₂ hs₃
  have hg1 : iteratedDeriv 2 δ η₁ < 0 := by
    rw [hs₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg2 : 0 < iteratedDeriv 2 δ η₂ := by
    rw [hs₂]; exact div_pos (by linarith) (by linarith)
  have hg3 : iteratedDeriv 2 δ η₃ < 0 := by
    rw [hs₃]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact not_neg_pos_neg_of_strictMonoOn_deriv hd2_diff hmono_d3 hη₁.1 (lt_trans hη₁.2 hη₂.1)
    (lt_trans hη₂.2 hη₃.1) hη₃.2 hg1 hg2 hg3

/-- **Lemma `vertbdry`**: let `h̃(t₁, t₂) = tildeFA2 a (-1, 1) + c₁ t₂ (t₁ + t₂)` satisfy
`h̃(-1, 1 / 2) < tildeFA2 a (-1, 1 / 2)` and `∂₂(tildeFA2 a - h̃)(-1, 1) ≤ 0`. Then for every
`t₂ ∈ [1 / 2, 1]`, `h̃(-1, t₂) ≤ tildeFA2 a (-1, t₂)` with equality if and only if `t₂ = 1`. -/
theorem vertbdry {a c₁ : ℝ} (ha : 0 < a) {h_tilde : ℝ × ℝ → ℝ}
    (hh : ∀ p, h_tilde p = tildeFA2 a (-1, 1) + c₁ * p.2 * (p.1 + p.2))
    (hhalf : h_tilde (-1, 1 / 2) < tildeFA2 a (-1, 1 / 2))
    (hderiv1 : deriv (fun s₂ ↦ tildeFA2 a (-1, s₂) - h_tilde (-1, s₂)) 1 ≤ 0)
    {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    h_tilde (-1, t₂) ≤ tildeFA2 a (-1, t₂) ∧
      (h_tilde (-1, t₂) = tildeFA2 a (-1, t₂) ↔ t₂ = 1) := by
  let φ : ℝ → ℝ := fun s₂ ↦ tildeFA2 a (-1, s₂)
  let q : ℝ → ℝ := fun s₂ ↦ tildeFA2 a (-1, 1) + c₁ * s₂ * (-1 + s₂)
  let δ : ℝ → ℝ := fun s₂ ↦ φ s₂ - q s₂
  have hδ_eq : δ = fun s₂ ↦ tildeFA2 a (-1, s₂) - h_tilde (-1, s₂) :=
    funext fun s₂ ↦ by dsimp only [δ, φ, q]; rw [hh (-1, s₂)]
  have hφ_cd : ContDiff ℝ ⊤ φ := (contDiff_tildeFA2 ha).comp (contDiff_const.prodMk contDiff_id)
  have hq_cd : ContDiff ℝ ⊤ q := by dsimp only [q]; fun_prop
  have hδ_cd : ContDiff ℝ ⊤ δ := hφ_cd.sub hq_cd
  have hδ_diff : Differentiable ℝ δ := hδ_cd.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hδ_half_pos : 0 < δ (1 / 2) := by
    rw [hδ_eq]; linarith
  have hδ_one : δ 1 = 0 := by dsimp only [δ, φ, q]; ring
  have hd_half : deriv δ (1 / 2) = 0 := by
    have hdq := hasDerivAt_quad_vert (tildeFA2 a (-1, 1)) c₁ (1 / 2)
    have hd : HasDerivAt δ (deriv φ (1 / 2) - c₁ * (2 * (1 / 2) - 1)) (1 / 2) :=
      (hφ_diff (1 / 2)).hasDerivAt.sub hdq
    rw [hd.deriv, show φ = fun s₂ ↦ tildeFA2 a (-1, s₂) from rfl,
      deriv_tildeFA2_snd_neg_one_half ha]
    ring
  have hd_one : deriv δ 1 ≤ 0 := by rwa [hδ_eq]
  have h4_pos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < iteratedDeriv 4 δ x := fun x hx ↦ by
    have h1 : ContDiffAt ℝ 4 φ x := hφ_cd.contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ 4 q x := hq_cd.contDiffAt.of_le (by simp)
    have hit := iteratedDeriv_fun_sub h1 h2
    change iteratedDeriv 4 δ x = _ at hit
    rw [hit, iteratedDeriv_four_quad_vert, sub_zero]
    have hev := evenpartials ha (l₁ := 0) (l₂ := 4) (by decide) ⟨le_rfl, by norm_num⟩
      ⟨by linarith [hx.1], hx.2⟩
    simpa only [iteratedDeriv_zero] using hev
  have hδ_nonneg : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ δ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_lo
    · exact hδ_half_pos.le
    rcases eq_or_lt_of_le hs.2 with rfl | hs_hi
    · rw [hδ_one]
    by_contra hneg
    push Not at hneg
    obtain ⟨ξ₁, hξ₁, hm1⟩ := exists_hasDerivAt_eq_slope δ (deriv δ) hs_lo
      (fun t _ ↦ (hδ_diff t).continuousAt.continuousWithinAt) (fun t _ ↦ (hδ_diff t).hasDerivAt)
    obtain ⟨ξ₂, hξ₂, hm2⟩ := exists_hasDerivAt_eq_slope δ (deriv δ) hs_hi
      (fun t _ ↦ (hδ_diff t).continuousAt.continuousWithinAt) (fun t _ ↦ (hδ_diff t).hasDerivAt)
    have hd1 : deriv δ ξ₁ < 0 := by
      rw [hm1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hd2 : 0 < deriv δ ξ₂ := by rw [hm2]; exact div_pos (by linarith) (by linarith)
    exact not_neg_then_pos_deriv_vert hδ_cd hd_half hd_one h4_pos hξ₁.1 (lt_trans hξ₁.2 hξ₂.1)
      hξ₂.2 hd1 hd2
  have hle_out : h_tilde (-1, t₂) ≤ tildeFA2 a (-1, t₂) := by
    have h := hδ_nonneg t₂ ht₂
    rw [hδ_eq] at h; linarith
  refine ⟨hle_out, ⟨fun heq_t₂ ↦ ?_, fun ht₂_eq ↦ by rw [ht₂_eq, hh (-1, 1)]; ring⟩⟩
  have hδ_zero : δ t₂ = 0 := by rw [hδ_eq]; dsimp only; linarith
  rcases eq_or_lt_of_le ht₂.2 with h1 | ht₂_lt
  · exact h1
  exfalso
  have ht₂_gt : 1 / 2 < t₂ := lt_of_le_of_ne ht₂.1 fun h ↦ by linarith [h ▸ hδ_zero, hδ_half_pos]
  obtain ⟨ξ₁, hξ₁, hm1⟩ := exists_hasDerivAt_eq_slope δ (deriv δ) ht₂_gt
    (fun t _ ↦ (hδ_diff t).continuousAt.continuousWithinAt) (fun t _ ↦ (hδ_diff t).hasDerivAt)
  have hd1 : deriv δ ξ₁ < 0 := by
    rw [hm1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hd_nonpos_right : ∀ x ∈ Set.Ioo t₂ 1, deriv δ x ≤ 0 := fun x hx ↦ by
    by_contra hpos
    push Not at hpos
    exact not_neg_then_pos_deriv_vert hδ_cd hd_half hd_one h4_pos hξ₁.1 (lt_trans hξ₁.2 hx.1)
      hx.2 hd1 hpos
  have hant : AntitoneOn δ (Set.Icc t₂ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₂ 1) hδ_diff.continuous.continuousOn
      (fun x _ ↦ (hδ_diff x).differentiableWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact hd_nonpos_right x hx
  have hzero_Ioo : ∀ s ∈ Set.Ioo t₂ 1, δ s = 0 := fun s hs ↦ by
    have h1 : 0 ≤ δ s := hδ_nonneg s ⟨le_trans ht₂.1 hs.1.le, hs.2.le⟩
    have h2 : δ s ≤ δ t₂ := hant ⟨le_rfl, ht₂_lt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
    linarith
  set m : ℝ := (t₂ + 1) / 2
  have hm_mem : m ∈ Set.Ioo t₂ 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev : δ =ᶠ[nhds m] (fun _ : ℝ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_mem) hzero_Ioo
  have hit0 : iteratedDeriv 4 δ m = 0 := by
    rw [hev.iteratedDeriv_eq]; simp
  linarith [h4_pos m ⟨le_trans ht₂.1 hm_mem.1.le, hm_mem.2.le⟩]

/-! ### 4. Lemma `inequalitystring` and Four-Point Optimality for `0 < a ≤ 21` -/

/-- **Lemma `inequalitystring`**: for `0 < a ≤ 21`,
`∂₂ tildeFA2 a (-1, 1) < 2 ∂₁ tildeFA2 a (-1, 1 / 2)`,
`4 (tildeFA2 a (-1, 1) - tildeFA2 a (-1, 1 / 2)) < 2 ∂₁ tildeFA2 a (-1, 1 / 2)`, and
`2 ∂₁ tildeFA2 a (-1, 1 / 2) < ∂₂ ∂₁ tildeFA2 a (-1, 1 / 2)`. -/
theorem inequalitystring {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 21) :
    deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 <
        2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) ∧
      4 * (tildeFA2 a (-1, 1) - tildeFA2 a (-1, 1 / 2)) <
        2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) ∧
      2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) <
        deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) (-1)) (1 / 2) := by
  by_cases ha96 : 96 / 10 ≤ a
  · have heq : tildeFA2 a = potA2Large a := funext (tildeFA2_eq_potA2Large ha0)
    simp_rw [heq]
    exact inequality_string_interm_a ha96 ha
  · have ha_pi : a ≤ Real.pi ^ 2 := by linarith [pi_sq_gt_96_div_10]
    obtain ⟨hs1, hs2, hs3⟩ := inequality_string_small_a ha0 ha_pi
    set c : ℝ := Real.pi / (Real.sqrt 3 * a)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hd_snd : deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 =
        c * deriv (fun s₂ ↦ potA2Small a (-1, s₂)) 1 := by
      rw [funext fun s₂ ↦ tildeFA2_eq_potA2Small a (-1, s₂), deriv_const_mul_field]
    have hd_fst : ∀ s₂, deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) (-1) =
        c * deriv (fun s₁ ↦ potA2Small a (s₁, s₂)) (-1) := fun s₂ ↦ by
      rw [funext fun s₁ ↦ tildeFA2_eq_potA2Small a (s₁, s₂), deriv_const_mul_field]
    have hd_mix : deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) (-1)) (1 / 2) =
        c * deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Small a (s₁, s₂)) (-1)) (1 / 2) := by
      rw [funext hd_fst, deriv_const_mul_field]
    rw [hd_snd, hd_fst (1 / 2), hd_mix, tildeFA2_eq_potA2Small a (-1, 1),
      tildeFA2_eq_potA2Small a (-1, 1 / 2)]
    refine ⟨?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left hs1 hc_pos; linarith
    · have := mul_lt_mul_of_pos_left hs2 hc_pos; linarith
    · have := mul_lt_mul_of_pos_left hs3 hc_pos; linarith

/-- **Errata Counterexample to the Printed Right-Hand Side of `inequalitystring`**:
at `a = 10 ∈ (0, 21]`, subtracting `∂₂ ∂₁ g4Magic 10 (-1, 1 / 2) = b1FourPoint 10` reverses the
third inequality of `inequalitystring`. -/
theorem inequalitystring_printed_rhs_counterexample :
    (0 : ℝ) < 10 ∧ (10 : ℝ) ≤ 21 ∧
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 10 (s₁, s₂) - g4Magic 10 (s₁, s₂)) (-1)) (1 / 2) <
        2 * deriv (fun s₁ ↦ tildeFA2 10 (s₁, 1 / 2)) (-1) := by
  have ha0 : (0 : ℝ) < 10 := by norm_num
  have ha21 : (10 : ℝ) ≤ 21 := by norm_num
  refine ⟨ha0, ha21, ?_⟩
  obtain ⟨-, -, hcex⟩ := inequalitystring_mixed_partial_counterexample
  have hb1 : b1FourPoint 10 = 2 * deriv (fun s₁ ↦ potA2Large 10 (s₁, 1 / 2)) (-1) := by
    rw [b1FourPoint_of_le_twentyOne ha21, funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, 1 / 2)]
  have hd_inner : ∀ s₂,
      deriv (fun s₁ ↦ tildeFA2 10 (s₁, s₂) - g4Magic 10 (s₁, s₂)) (-1) =
        deriv (fun s₁ ↦ potA2Large 10 (s₁, s₂)) (-1) - b1FourPoint 10 * s₂ := fun s₂ ↦ by
    have hcd_F : ContDiff ℝ ⊤ (fun s₁ ↦ tildeFA2 10 (s₁, s₂)) :=
      (contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)
    have hdiff_F : DifferentiableAt ℝ (fun s₁ ↦ tildeFA2 10 (s₁, s₂)) (-1) :=
      hcd_F.differentiable (by simp) (-1)
    have hdg : HasDerivAt (fun s₁ : ℝ ↦ tildeFA2 10 (-1, 1) + b1FourPoint 10 * s₂ * (s₁ + s₂))
        (b1FourPoint 10 * s₂) (-1) := by
      have h1 := ((hasDerivAt_id (-1 : ℝ)).add (hasDerivAt_const (-1 : ℝ) s₂)).const_mul
        (b1FourPoint 10 * s₂)
      exact ((hasDerivAt_const (-1 : ℝ) (tildeFA2 10 (-1, 1))).add h1).congr_deriv (by ring)
    have hsub : HasDerivAt
        (fun s₁ ↦ tildeFA2 10 (s₁, s₂) - (tildeFA2 10 (-1, 1) + b1FourPoint 10 * s₂ * (s₁ + s₂)))
        (deriv (fun s₁ ↦ tildeFA2 10 (s₁, s₂)) (-1) - b1FourPoint 10 * s₂) (-1) :=
      hdiff_F.hasDerivAt.sub hdg
    rw [funext fun s₁ ↦ show tildeFA2 10 (s₁, s₂) - g4Magic 10 (s₁, s₂) =
      tildeFA2 10 (s₁, s₂) - (tildeFA2 10 (-1, 1) + b1FourPoint 10 * s₂ * (s₁ + s₂)) by
        rw [g4Magic_def],
      hsub.deriv, funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, s₂)]
  have hdiff_mix : DifferentiableAt ℝ (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large 10 (s₁, s₂)) (-1))
      (1 / 2) := by
    rw [funext fun s₂ ↦ deriv_potA2Large_fst ha0 (-1) s₂]
    exact (((contDiff_f2Large ha0).differentiable (by simp) (1 / 2)).const_mul _).sub
      ((((contDiff_f2Large ha0).differentiable (by simp) (-(1 / 2 : ℝ))).comp (1 / 2)
        differentiable_neg.differentiableAt).const_mul _)
  have hsub_mix : HasDerivAt
      (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large 10 (s₁, s₂)) (-1) - b1FourPoint 10 * s₂)
      (deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large 10 (s₁, s₂)) (-1)) (1 / 2) - b1FourPoint 10)
      (1 / 2) :=
    hdiff_mix.hasDerivAt.sub
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (b1FourPoint 10)).congr_deriv (by ring))
  rw [funext hd_inner, hsub_mix.deriv,
    funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, 1 / 2), hb1]
  linarith

/-- **Small/Intermediate-`a` Magic Interpolant Inequality** (`0 < a ≤ 21`):
on `tildeDeltaA2`, `g4Magic a p ≤ tildeFA2 a p` with equality if and only if `p = (-1, 1)`. -/
theorem g4Magic_le_tildeFA2_of_le_twentyOne {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 21) {p : ℝ × ℝ}
    (hp : p ∈ tildeDeltaA2) :
    g4Magic a p ≤ tildeFA2 a p ∧ (g4Magic a p = tildeFA2 a p ↔ p = (-1, 1)) := by
  obtain ⟨hp1, hp2, _⟩ := (mem_tildeDeltaA2_iff p).mp hp
  obtain ⟨hi1, hi2, hi3⟩ := inequalitystring ha0 ha
  have hb1 : b1FourPoint a = 2 * deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) :=
    b1FourPoint_of_le_twentyOne ha
  have hhalf_lt : g4Magic a (-1, 1 / 2) < tildeFA2 a (-1, 1 / 2) := by
    rw [g4Magic_def, hb1]; dsimp only; linarith
  have hderiv1_le : deriv (fun s₂ ↦ tildeFA2 a (-1, s₂) - g4Magic a (-1, s₂)) 1 ≤ 0 := by
    have hφ_cd : ContDiff ℝ ⊤ (fun s₂ ↦ tildeFA2 a (-1, s₂)) :=
      (contDiff_tildeFA2 ha0).comp (contDiff_const.prodMk contDiff_id)
    have hφ_diff : DifferentiableAt ℝ (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 :=
      hφ_cd.differentiable (by simp) 1
    have hq_hd := hasDerivAt_quad_vert (tildeFA2 a (-1, 1)) (b1FourPoint a) 1
    have hsub1 : HasDerivAt
        (fun s₂ ↦ tildeFA2 a (-1, s₂) - (tildeFA2 a (-1, 1) + b1FourPoint a * s₂ * (-1 + s₂)))
        (deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 - b1FourPoint a * (2 * 1 - 1)) 1 :=
      hφ_diff.hasDerivAt.sub hq_hd
    have hfun : (fun s₂ ↦ tildeFA2 a (-1, s₂) - g4Magic a (-1, s₂)) =
        fun s₂ ↦ tildeFA2 a (-1, s₂) - (tildeFA2 a (-1, 1) + b1FourPoint a * s₂ * (-1 + s₂)) :=
      funext fun s₂ ↦ by rw [g4Magic_def]
    rw [hfun, hsub1.deriv, hb1]
    linarith
  obtain ⟨hv_le, hv_eq⟩ := vertbdry ha0 (g4Magic_def a) hhalf_lt hderiv1_le hp2
  let ψ : ℝ → ℝ := fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) (-1) - b1FourPoint a * s₂
  have hψ_half : ψ (1 / 2) = 0 := by dsimp only [ψ]; rw [hb1]; ring
  have hψ_cd : ContDiff ℝ ⊤ ψ := by
    have heq : ψ = fun s₂ ↦
        deriv (f1Large a) (-1) * f2Large a s₂ - deriv (f1Large a) 1 * f2Large a (-s₂) -
          b1FourPoint a * s₂ :=
      funext fun s₂ ↦ by
        dsimp only [ψ]
        rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, s₂), deriv_potA2Large_fst ha0, neg_neg]
    rw [heq]
    exact ((contDiff_const.mul (contDiff_f2Large ha0)).sub
      (contDiff_const.mul ((contDiff_f2Large ha0).comp contDiff_neg))).sub
        (contDiff_const.mul contDiff_id)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hdψ_eq : ∀ s₂, deriv ψ s₂ =
      deriv (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1)) s₂ - b1FourPoint a := fun s₂ ↦ by
    have hd_mix : DifferentiableAt ℝ (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1)) s₂ := by
      rw [funext fun u₂ ↦ show deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1) =
        deriv (f1Large a) (-1) * f2Large a u₂ - deriv (f1Large a) 1 * f2Large a (-u₂) by
          rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, u₂), deriv_potA2Large_fst ha0,
            neg_neg]]
      exact (((contDiff_f2Large ha0).differentiable (by simp) s₂).const_mul _).sub
        ((((contDiff_f2Large ha0).differentiable (by simp) (-(s₂ : ℝ))).comp s₂
          differentiable_neg.differentiableAt).const_mul _)
    have hsub : HasDerivAt ψ
        (deriv (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1)) s₂ - b1FourPoint a) s₂ :=
      hd_mix.hasDerivAt.sub
        (((hasDerivAt_id s₂).const_mul (b1FourPoint a)).congr_deriv (by ring))
    exact hsub.deriv
  have hdψ_diff : Differentiable ℝ (deriv ψ) :=
    ((hψ_cd.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
  have hdψ_mono : StrictMonoOn (deriv ψ) (Set.Icc (1 / 2) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hdψ_diff.continuous.continuousOn fun s₂ hs₂ ↦ by
      have h1 : ContDiffAt ℝ 2 (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1)) s₂ := by
        have hcd : ContDiff ℝ ⊤ (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1)) := by
          rw [funext fun u₂ ↦ show deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) (-1) =
            deriv (f1Large a) (-1) * f2Large a u₂ - deriv (f1Large a) 1 * f2Large a (-u₂) by
              rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, u₂), deriv_potA2Large_fst ha0,
                neg_neg]]
          exact (contDiff_const.mul (contDiff_f2Large ha0)).sub
            (contDiff_const.mul ((contDiff_f2Large ha0).comp contDiff_neg))
        exact hcd.contDiffAt.of_le (by simp)
      have h2 : ContDiffAt ℝ 2 (fun u₂ : ℝ ↦ b1FourPoint a * u₂) s₂ := by fun_prop
      have hit : deriv (deriv ψ) s₂ = iteratedDeriv 2 ψ s₂ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hit]
      have hsub := iteratedDeriv_fun_sub h1 h2
      change iteratedDeriv 2 ψ s₂ = _ at hsub
      have hlin0 : iteratedDeriv 2 (fun u₂ : ℝ ↦ b1FourPoint a * u₂) s₂ = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun u₂ : ℝ ↦ b1FourPoint a * u₂) = fun _ ↦ b1FourPoint a :=
          funext fun u ↦ (((hasDerivAt_id u).const_mul (b1FourPoint a)).congr_deriv (by ring)).deriv
        rw [hd1, deriv_const]
      rw [hsub, hlin0, sub_zero]
      exact (third_order_partial ha0 ⟨le_rfl, by norm_num⟩ (interior_subset hs₂)).2
  have hdψ_half_pos : 0 < deriv ψ (1 / 2) := by
    rw [hdψ_eq (1 / 2), hb1]; linarith
  have hψ_mono : StrictMonoOn ψ (Set.Icc (1 / 2) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hψ_diff.continuous.continuousOn fun s₂ hs₂ ↦ by
      rw [interior_Icc] at hs₂
      exact lt_of_lt_of_le hdψ_half_pos
        (hdψ_mono ⟨le_rfl, by norm_num⟩ ⟨hs₂.1.le, hs₂.2.le⟩ hs₂.1).le
  have hψ_nonneg : 0 ≤ ψ p.2 := by
    rw [← hψ_half]
    exact hψ_mono.monotoneOn ⟨le_rfl, by norm_num⟩ hp2 hp2.1
  let Φ : ℝ → ℝ := fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Magic a (s₁, p.2)
  have hΦ_cd : ContDiff ℝ ⊤ Φ := by
    have h1 : ContDiff ℝ ⊤ (fun s₁ ↦ tildeFA2 a (s₁, p.2)) :=
      (contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)
    have h2 : ContDiff ℝ ⊤ (fun s₁ ↦ g4Magic a (s₁, p.2)) := by
      rw [funext fun s₁ ↦ g4Magic_def a (s₁, p.2)]; fun_prop
    exact h1.sub h2
  have hΦ_diff : Differentiable ℝ Φ := hΦ_cd.differentiable (by simp)
  have hdΦ_eq : ∀ s₁, deriv Φ s₁ =
      deriv (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ - b1FourPoint a * p.2 := fun s₁ ↦ by
    have hdF : DifferentiableAt ℝ (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ :=
      ((contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) s₁
    have hdg : HasDerivAt (fun u₁ : ℝ ↦ tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (u₁ + p.2))
        (b1FourPoint a * p.2) s₁ := by
      have h1 := ((hasDerivAt_id s₁).add (hasDerivAt_const s₁ p.2)).const_mul (b1FourPoint a * p.2)
      exact ((hasDerivAt_const s₁ (tildeFA2 a (-1, 1))).add h1).congr_deriv (by ring)
    have hsub : HasDerivAt
        (fun u₁ ↦ tildeFA2 a (u₁, p.2) - (tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (u₁ + p.2)))
        (deriv (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ - b1FourPoint a * p.2) s₁ :=
      hdF.hasDerivAt.sub hdg
    have hfun : Φ = fun u₁ ↦ tildeFA2 a (u₁, p.2) -
        (tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (u₁ + p.2)) :=
      funext fun u₁ ↦ by dsimp only [Φ]; rw [g4Magic_def]
    rw [hfun, hsub.deriv]
  have hdΦ_diff : Differentiable ℝ (deriv Φ) :=
    ((hΦ_cd.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
  have hdΦ_mono : StrictMonoOn (deriv Φ) (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hdΦ_diff.continuous.continuousOn fun s₁ hs₁ ↦ by
      have h1 : ContDiffAt ℝ 2 (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ :=
        (((contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)).contDiffAt).of_le
          (by simp)
      have h2 : ContDiffAt ℝ 2 (fun u₁ : ℝ ↦ g4Magic a (u₁, p.2)) s₁ := by
        rw [funext fun u₁ ↦ g4Magic_def a (u₁, p.2)]; fun_prop
      have hit : deriv (deriv Φ) s₁ = iteratedDeriv 2 Φ s₁ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hit]
      have hsub := iteratedDeriv_fun_sub h1 h2
      change iteratedDeriv 2 Φ s₁ = _ at hsub
      have hlin0 : iteratedDeriv 2 (fun u₁ : ℝ ↦ g4Magic a (u₁, p.2)) s₁ = 0 := by
        rw [funext fun u₁ ↦ g4Magic_def a (u₁, p.2), iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun u₁ : ℝ ↦ tildeFA2 a (-1, 1) + b1FourPoint a * p.2 * (u₁ + p.2)) =
            fun _ ↦ b1FourPoint a * p.2 :=
          funext fun u ↦ by
            have h := ((hasDerivAt_id u).add (hasDerivAt_const u p.2)).const_mul
              (b1FourPoint a * p.2)
            exact (((hasDerivAt_const u (tildeFA2 a (-1, 1))).add h).congr_deriv (by ring)).deriv
        rw [hd1, deriv_const]
      rw [hsub, hlin0, sub_zero]
      have hev := evenpartials ha0 (l₁ := 2) (l₂ := 0) (by decide) (interior_subset hs₁)
        ⟨by linarith [hp2.1], hp2.2⟩
      simpa only [iteratedDeriv_zero] using hev
  have hΦ_mono : StrictMonoOn Φ (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hΦ_diff.continuous.continuousOn fun s₁ hs₁ ↦ by
      rw [interior_Icc] at hs₁
      have hd_neg1 : deriv Φ (-1) = ψ p.2 := hdΦ_eq (-1)
      have hlt := hdΦ_mono ⟨le_rfl, by norm_num⟩ ⟨hs₁.1.le, hs₁.2.le⟩ hs₁.1
      linarith
  have hΦ_neg1_nn : 0 ≤ Φ (-1) := by dsimp only [Φ]; linarith [hv_le]
  have hΦ_le : Φ (-1) ≤ Φ p.1 := hΦ_mono.monotoneOn ⟨le_rfl, by norm_num⟩ hp1 hp1.1
  have hmain_le : g4Magic a p ≤ tildeFA2 a p := by
    have : 0 ≤ Φ p.1 := le_trans hΦ_neg1_nn hΦ_le
    dsimp only [Φ] at this; rw [Prod.mk.eta] at this; linarith
  refine ⟨hmain_le, ⟨fun heq_p ↦ ?_, fun hp_eq ↦ by rw [hp_eq, g4Magic_neg_one_one]⟩⟩
  have hΦ_p_zero : Φ p.1 = 0 := by dsimp only [Φ]; rw [Prod.mk.eta]; linarith
  have hp1_eq : p.1 = -1 := by
    by_contra hne
    have hlt := hΦ_mono ⟨le_rfl, by norm_num⟩ hp1 (lt_of_le_of_ne hp1.1 (Ne.symm hne))
    linarith
  have hΦ_neg1_zero : Φ (-1) = 0 := by rw [← hp1_eq]; exact hΦ_p_zero
  have hp2_eq : p.2 = 1 := hv_eq.mp (by dsimp only [Φ] at hΦ_neg1_zero; linarith)
  exact Prod.ext hp1_eq hp2_eq

/-- Four-point Gaussian periodic energy optimality for every coset configuration `ω` of
`((1 / 2) A₂) ⧸ A₂` in the small/intermediate regime `0 < a ≤ 21`. -/
theorem isOptimalConfig_fourPoint_of_le_twentyOne {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 21)
    {ω : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hω : IsCosetReps hexLatticeA2 ((2 : ℝ)⁻¹ • hexLatticeA2) ω) :
    IsOptimalConfig (gaussianPeriodicPotential a hexLatticeA2) ω :=
  isOptimalConfig_fourPoint_of_interpolant ha0 (b1FourPoint_pos ha0).le
    (fun p hp ↦ by
      have h := (g4Magic_le_tildeFA2_of_le_twentyOne ha0 ha hp).1
      rwa [g4Magic_def] at h)
    hω

/-- Four-point Gaussian periodic energy optimality of `omega4Star` for `0 < a ≤ 21`. -/
theorem isOptimalConfig_omega4Star_of_le_twentyOne {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 21) :
    IsOptimalConfig (gaussianPeriodicPotential a hexLatticeA2) omega4Star :=
  isOptimalConfig_fourPoint_of_le_twentyOne ha0 ha isCosetReps_omega4Star

end Papers.arxiv_2307_15822
