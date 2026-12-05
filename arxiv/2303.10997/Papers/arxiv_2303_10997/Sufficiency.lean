/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10997.MeansRegularity
public import Papers.arxiv_2303_10997.SecondOrderODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sufficiency Theorem for Arithmetic-Mean Invariance of Generalized Bajraktarević Means

Formalization of the sufficient condition (`sufficiency_theorem`, Theorem 4 ) for
two $2$-variable generalized Bajraktarević means $A_{f,p}$ and $A_{g,q}$ on a nonempty open real
interval $I$ to satisfy the arithmetic-mean invariance equation
$$A_{f,p}(x, y) + A_{g,q}(x, y) = x + y \qquad (x, y \in I)$$
when $f = u / v$, $g = w / z$, and $p_0 q_0 = p_1 q_1 = v z$ on $I$ for linearly independent
solution pairs $(u, v)$ and $(w, z)$ of $F'' = \gamma F$ on $I$ with $v > 0$ and $z > 0$ (without
extra regularity assumptions on $p, q, f, g$), for `arXiv:2303.10997v1` using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_10997.sufficiency_theorem`: sufficient condition for $f, g$ to be
  continuous and strictly monotone on $I$ and for $(f, p), (g, q)$ to satisfy
  `IsArithmeticInvariantOn f g p q I (I ×ˢ I)`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 4: `Papers.arxiv_2303_10997.sufficiency_theorem`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter Set Topology

public section

private lemma continuousOn_and_strictMonoOn_or_strictAntiOn_of_sol_div
    {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ} {u v f : ℝ → ℝ}
    (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hv_pos : ∀ x ∈ I, 0 < v x)
    (hli : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v])
    (hf_eq : ∀ x ∈ I, f x = u x / v x) :
    ContinuousOn f I ∧ (StrictMonoOn f I ∨ StrictAntiOn f I) := by
  have hq : DiffOrderOn 2 (fun x ↦ u x / v x) I :=
    hu.diffOrderOn.div hI hv.diffOrderOn fun x hx ↦ (hv_pos x hx).ne'
  have hf_cont : ContinuousOn f I :=
    hq.continuousOn.congr fun x hx ↦ hf_eq x hx
  have hf_diff : DifferentiableOn ℝ f I :=
    (hq.differentiableOn one_le_two).congr fun x hx ↦ hf_eq x hx
  have hf_deriv : ∀ x ∈ I, deriv f x ≠ 0 := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] fun t ↦ u t / v t :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) hf_eq
    have hd : HasDerivAt (fun t ↦ u t / v t)
        ((deriv u x * v x - u x * deriv v x) / v x ^ 2) x :=
      (hu.diffOrderOn.hasDerivAt hI one_le_two hx).fun_div
        (hv.diffOrderOn.hasDerivAt hI one_le_two hx) (hv_pos x hx).ne'
    rw [hev.deriv_eq, hd.deriv]
    exact div_ne_zero (wronskian_ne_zero_of_linearIndependent' hI hu hv hli hx)
      (pow_ne_zero 2 (hv_pos x hx).ne')
  exact ⟨hf_cont, PaperLib.Real.IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf_diff hf_deriv⟩

private lemma exists_ne_zero_sub_div_eq_mul_genSin
    {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ} {u v : ℝ → ℝ}
    (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hv_pos : ∀ x ∈ I, 0 < v x)
    (hli : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v])
    {a : ℝ} (ha : a ∈ I) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ t ∈ I,
      u t / v t - u a / v a = (α / v a) * (genSin γ (t - a) / v t) := by
  let φ : ℝ → ℝ := fun t ↦ v a * u t - u a * v t
  have hφ_sol : IsSecondOrderConstSolOn I γ φ := (hu.smul (v a)).sub hI (hv.smul (u a))
  have hφa : φ a = 0 := by simp [φ]; ring
  have hφ_has : HasDerivAt φ (v a * deriv u a - u a * deriv v a) a :=
    ((hu.diffOrderOn.hasDerivAt hI one_le_two ha).const_mul (v a)).fun_sub
      ((hv.diffOrderOn.hasDerivAt hI one_le_two ha).const_mul (u a))
  have hα : deriv φ a ≠ 0 := by
    rw [hφ_has.deriv]
    have hW := wronskian_ne_zero_of_linearIndependent' hI hu hv hli ha
    convert hW using 1
    ring
  refine ⟨deriv φ a, hα, fun t ht ↦ ?_⟩
  have hshift := hφ_sol.eq_shift_comb hI ha ht
  rw [hφa, zero_mul, zero_add] at hshift
  have hva : v a ≠ 0 := (hv_pos a ha).ne'
  have hvt : v t ≠ 0 := (hv_pos t ht).ne'
  dsimp only [φ] at hshift
  field_simp
  linarith [hshift]

private lemma add_sub_bajraktarevicMean2_mem
    {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    x + y - bajraktarevicMean2 I f p (x, y) ∈ I := by
  by_cases hxy : x = y
  · subst hxy
    rw [bajraktarevicMean2_self (PaperLib.Real.injOn_of_strictMono_or_strictAnti hfm) hp hx]
    simpa using hx
  · have hm := strictBetween_bajraktarevicMean2 hI hfc hfm hp hx hy hxy
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hm
      exact isOpenInterval_Icc_subset hI hx hy ⟨by linarith [hm.2], by linarith [hm.1]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hm
      exact isOpenInterval_Icc_subset hI hy hx ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- Sufficient condition (Theorem 4, ) for two $2$-variable generalized
Bajraktarević means `A_{f,p}` and `A_{g,q}` on a nonempty open real interval `I` to satisfy the
arithmetic-mean invariance equation `A_{f,p}(x, y) + A_{g,q}(x, y) = x + y` for all `x, y ∈ I`:
if `u, v, w, z` solve `F'' = γ * F` on `I` with `v > 0`, `z > 0`, `{u, v}` and `{w, z}` linearly
independent on `I`, `p, q` positive weight functions on `I`, `f = u / v`, `g = w / z`, and
`p 0 * q 0 = p 1 * q 1 = v * z` on `I`, then `f` and `g` are continuous and strictly monotone on
`I`, and `IsArithmeticInvariantOn f g p q I (I ×ˢ I)`. -/
theorem sufficiency_theorem {I : Set ℝ} (hI : Real.IsOpenInterval I) (γ : ℝ)
    {u v w z f g : ℝ → ℝ} {p q : Fin 2 → ℝ → ℝ}
    (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hw : IsSecondOrderConstSolOn I γ w) (hz : IsSecondOrderConstSolOn I γ z)
    (hv_pos : ∀ x ∈ I, 0 < v x) (hz_pos : ∀ x ∈ I, 0 < z x)
    (huv_li : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v])
    (hwz_li : LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z])
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hq : ∀ k, ∀ x ∈ I, 0 < q k x)
    (hf_eq : ∀ x ∈ I, f x = u x / v x) (hg_eq : ∀ x ∈ I, g x = w x / z x)
    (hpq₀ : ∀ x ∈ I, p 0 x * q 0 x = v x * z x)
    (hpq₁ : ∀ x ∈ I, p 1 x * q 1 x = v x * z x) :
    (ContinuousOn f I ∧ (StrictMonoOn f I ∨ StrictAntiOn f I)) ∧
      (ContinuousOn g I ∧ (StrictMonoOn g I ∨ StrictAntiOn g I)) ∧
      IsArithmeticInvariantOn f g p q I (I ×ˢ I) := by
  obtain ⟨hf_cont, hf_mono⟩ :=
    continuousOn_and_strictMonoOn_or_strictAntiOn_of_sol_div hI hu hv hv_pos huv_li hf_eq
  obtain ⟨hg_cont, hg_mono⟩ :=
    continuousOn_and_strictMonoOn_or_strictAntiOn_of_sol_div hI hw hz hz_pos hwz_li hg_eq
  refine ⟨⟨hf_cont, hf_mono⟩, ⟨hg_cont, hg_mono⟩,
    (isArithmeticInvariantOn_iff f g p q I (I ×ˢ I)).mpr fun x y hxy ↦ ?_⟩
  rcases hxy with ⟨hx, hy⟩
  set m := bajraktarevicMean2 I f p (x, y)
  set n := x + y - m
  have hmI : m ∈ I := bajraktarevicMean2_mem hI hf_cont hp hx hy
  have hnI : n ∈ I := add_sub_bajraktarevicMean2_mem hI hf_cont hf_mono hp hx hy
  obtain ⟨α, hα, hα_eq⟩ := exists_ne_zero_sub_div_eq_mul_genSin hI hu hv hv_pos huv_li hmI
  obtain ⟨β, hβ, hβ_eq⟩ := exists_ne_zero_sub_div_eq_mul_genSin hI hw hz hz_pos hwz_li hnI
  have hm_avg : p 0 x * (f x - f m) + p 1 y * (f y - f m) = 0 := by
    have havg := apply_bajraktarevicMean2 hI hf_cont hp hx hy
    have hmul := (div_eq_iff (add_pos (hp 0 x hx) (hp 1 y hy)).ne').mp havg.symm
    linarith
  have hfxm : f x - f m = (α / v m) * (genSin γ (x - m) / v x) := by
    rw [hf_eq x hx, hf_eq m hmI]
    exact hα_eq x hx
  have hfym : f y - f m = (α / v m) * (genSin γ (y - m) / v y) := by
    rw [hf_eq y hy, hf_eq m hmI]
    exact hα_eq y hy
  have hsin_f : p 0 x / v x * genSin γ (x - m) + p 1 y / v y * genSin γ (y - m) = 0 := by
    rw [hfxm, hfym] at hm_avg
    have hfac : (α / v m) *
        (p 0 x / v x * genSin γ (x - m) + p 1 y / v y * genSin γ (y - m)) = 0 := by
      rw [← hm_avg]
      ring
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hα (hv_pos m hmI).ne')
  have hxn : genSin γ (x - n) = -genSin γ (y - m) := by
    rw [show x - n = -(y - m) by dsimp only [n]; ring, genSin_neg_arg]
  have hyn : genSin γ (y - n) = -genSin γ (x - m) := by
    rw [show y - n = -(x - m) by dsimp only [n]; ring, genSin_neg_arg]
  have hsin_g : q 0 x / z x * genSin γ (x - n) + q 1 y / z y * genSin γ (y - n) = 0 := by
    rw [hxn, hyn]
    have hp0 : p 0 x / v x = z x / q 0 x := by
      rw [div_eq_div_iff (hv_pos x hx).ne' (hq 0 x hx).ne']
      linarith [hpq₀ x hx]
    have hp1 : p 1 y / v y = z y / q 1 y := by
      rw [div_eq_div_iff (hv_pos y hy).ne' (hq 1 y hy).ne']
      linarith [hpq₁ y hy]
    rw [hp0, hp1] at hsin_f
    have hzx : z x ≠ 0 := (hz_pos x hx).ne'
    have hzy : z y ≠ 0 := (hz_pos y hy).ne'
    have hq0 : q 0 x ≠ 0 := (hq 0 x hx).ne'
    have hq1 : q 1 y ≠ 0 := (hq 1 y hy).ne'
    have hcomb : q 0 x / z x * (-genSin γ (y - m)) + q 1 y / z y * (-genSin γ (x - m)) =
        -((q 0 x * q 1 y) / (z x * z y)) *
          (z x / q 0 x * genSin γ (x - m) + z y / q 1 y * genSin γ (y - m)) := by
      field_simp
      ring
    rw [hcomb, hsin_f, mul_zero]
  have hgxn : g x - g n = (β / z n) * (genSin γ (x - n) / z x) := by
    rw [hg_eq x hx, hg_eq n hnI]
    exact hβ_eq x hx
  have hgyn : g y - g n = (β / z n) * (genSin γ (y - n) / z y) := by
    rw [hg_eq y hy, hg_eq n hnI]
    exact hβ_eq y hy
  have hn_avg : (q 0 x * g x + q 1 y * g y) / (q 0 x + q 1 y) = g n := by
    have hlin : q 0 x * (g x - g n) + q 1 y * (g y - g n) = 0 := by
      rw [hgxn, hgyn]
      have hfac : q 0 x * ((β / z n) * (genSin γ (x - n) / z x)) +
          q 1 y * ((β / z n) * (genSin γ (y - n) / z y)) =
          (β / z n) * (q 0 x / z x * genSin γ (x - n) + q 1 y / z y * genSin γ (y - n)) := by
        ring
      rw [hfac, hsin_g, mul_zero]
    rw [div_eq_iff (add_pos (hq 0 x hx) (hq 1 y hy)).ne']
    linarith
  have hg_eq_n : bajraktarevicMean2 I g q (x, y) = n :=
    (bajraktarevicMean2_eq_iff hI hg_cont
      (PaperLib.Real.injOn_of_strictMono_or_strictAnti hg_mono) hq hx hy hnI).mpr hn_avg
  change m + bajraktarevicMean2 I g q (x, y) = x + y
  rw [hg_eq_n]
  dsimp only [n]
  ring

end

end Papers.arxiv_2303_10997
