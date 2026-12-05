module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Papers.arxiv_2305_06871.Generators
public import Papers.arxiv_2305_06871.DeterminingEqs
public import Papers.arxiv_2305_06871.SymmetryAdmissibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lie Point Symmetry Classification: Generic, Cubic, Power, and Exponential Hamiltonians

Proves the necessity direction of the Lie point symmetry classification for generic Hamiltonians,
the cubic Hamiltonian `H(z) = z³ / 3`, power Hamiltonians `H(z) = z^p / p + h₂ z²`, and
exponential Hamiltonians `H(z) = exp(k z) / k + h₂ z²`, together with the arbitrary-Hamiltonian
dichotomy (`theorem_symmetries_dichotomy`) and shared box/ODE integration helpers reused by
`SymmetrySpecialCases`.

## Main declarations

- `classify_symmetries_generic_H`: exact necessity for generic Hamiltonians (`{X₁, X₂, X₃}` or
  `{X₁, X₂, X₃, X_f}`).
- `theorem_symmetries_dichotomy`: for arbitrary `C^4` `H`, either `H` matches one of the seven
  classified ODE families on a nonempty open convex subinterval or every symmetry lies in
  `IsBasicOrLogSymmetry`.
- `classify_symmetries_cubic_H`: exact necessity for `H(z) = z³ / 3` (Remark 4.2).
- `classify_symmetries_power_H`: exact necessity for `H(z) = z^p / p + h₂ z²` (Theorem 4.1(a)).
- `classify_symmetries_exp_H`: exact necessity for `H(z) = exp(k z) / k + h₂ z²` (Theorem 4.1(b)).

## Source correspondence

Corresponds to Section 4, Theorem 4.1(a)–(b) (`\label{theorem-symmetries}`, equations
`\label{basis}`–`\label{special_3}`), Table 1, and Remark 4.2 of Roman Kozlov, *Conservation laws
of mean field games equations* (`arXiv:2305.06871v1`, `main.tex`).
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Shared Box, Slice, and ODE Integration Helpers -/

/-- Product of four open real sets is open. -/
lemma box_open {It Ix Iu If : Set ℝ} (ht : IsOpen It) (hx : IsOpen Ix)
    (hu : IsOpen Iu) (hf : IsOpen If) : IsOpen (It ×ˢ Ix ×ˢ Iu ×ˢ If) :=
  ht.prod (hx.prod (hu.prod hf))

/-- Every nonempty open subset of `ℝ` contains two distinct points. -/
lemma exists_two_open {I : Set ℝ} (hOpen : IsOpen I) (hNE : I.Nonempty) :
    ∃ z₁ ∈ I, ∃ z₂ ∈ I, z₁ ≠ z₂ := by
  rcases hNE with ⟨z₁, hz₁⟩; rcases Metric.isOpen_iff.mp hOpen z₁ hz₁ with ⟨r, hr, hball⟩
  refine ⟨z₁, hz₁, z₁ + r / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith

/-- Every nonempty open subset of `ℝ` contains a nonzero point. -/
lemma exists_ne_zero_open {I : Set ℝ} (hOpen : IsOpen I) (hNE : I.Nonempty) :
    ∃ z ∈ I, z ≠ 0 := by
  rcases exists_two_open hOpen hNE with ⟨z₁, hz₁, z₂, hz₂, hne⟩
  by_cases h1 : z₁ = 0
  · exact ⟨z₂, hz₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨z₁, hz₁, h1⟩

/-- An affine function vanishing on a nonempty open set has zero coefficients. -/
lemma affine_eq_zero {I : Set ℝ} (a b : ℝ) (hOpen : IsOpen I) (hNE : I.Nonempty)
    (h : ∀ z ∈ I, a * z + b = 0) : a = 0 ∧ b = 0 := by
  rcases exists_two_open hOpen hNE with ⟨z₁, hz₁, z₂, hz₂, hne⟩
  have h1 := h z₁ hz₁; have h2 := h z₂ hz₂
  have ha : a = 0 := (mul_eq_zero.mp (by linarith : a * (z₁ - z₂) = 0)).resolve_right
    (sub_ne_zero.mpr hne)
  exact ⟨ha, by rw [ha, zero_mul, zero_add] at h1; exact h1⟩

/-- Pointwise derivative from `ContDiffOn` on an open set. -/
lemma contDiffOn_hasDerivAt {g : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {n : WithTop ℕ∞}
    (hI : IsOpen I) (hg : ContDiffOn ℝ n g I) (hn : n ≠ 0) (hz : z ∈ I) :
    HasDerivAt g (deriv g z) z :=
  ((hg.differentiableOn hn).differentiableAt (hI.mem_nhds hz)).hasDerivAt

/-- A `C^1` function with constant derivative on a convex open set is affine. -/
lemma exists_affine_of_deriv_const {g : ℝ → ℝ} {I : Set ℝ} {a : ℝ} (hI : IsOpen I)
    (hIC : Convex ℝ I) (hg : ContDiffOn ℝ 1 g I) (hd : ∀ t ∈ I, deriv g t = a) :
    ∃ c : ℝ, ∀ t ∈ I, g t = a * t + c := by
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ g t - a * t) I :=
    (hg.differentiableOn (by norm_num)).sub
      ((differentiable_const a).mul differentiable_id).differentiableOn
  have h0 : I.EqOn (deriv (fun t : ℝ ↦ g t - a * t)) 0 := fun t ht ↦
    ((contDiffOn_hasDerivAt hI hg (by norm_num) ht).sub ((hasDerivAt_id t).const_mul a)).deriv.trans
      (by change deriv g t - a * 1 = 0; rw [hd t ht]; ring)
  rcases hI.exists_is_const_of_deriv_eq_zero hIC.isPreconnected hdiff h0 with ⟨c, hc⟩
  exact ⟨c, fun t ht ↦ by linarith [hc t ht]⟩

/-- A quadratic function vanishing on a nonempty open set has zero coefficients. -/
lemma quad_eq_zero {I : Set ℝ} (a b c : ℝ) (hOpen : IsOpen I) (hNE : I.Nonempty)
    (h : ∀ z ∈ I, a * z ^ 2 + b * z + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd : ∀ z ∈ I, (2 * a) * z + b = 0 := fun z hz ↦ by
    have h0 : deriv (fun y : ℝ ↦ a * y ^ 2 + b * y + c) z = 0 := by
      rw [deriv_eq_on hOpen hz h, deriv_const]
    have h1 := ((((hasDerivAt_pow 2 z).const_mul a).add
      ((hasDerivAt_id z).const_mul b)).add_const c).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1; linarith [h1.symm.trans h0]
  rcases affine_eq_zero (2 * a) b hOpen hNE hd with ⟨ha2, hb⟩
  have ha : a = 0 := by linarith
  rcases hNE with ⟨z₀, hz₀⟩
  exact ⟨ha, hb, by have := h z₀ hz₀; rw [ha, hb] at this; linarith⟩

/-- A function depending only on `t` on a product box has zero `x`-partial. -/
lemma pX_zero_of_t_only {g : ℝ × ℝ × ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (hx : IsOpen Ix) (h : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g p = φ p.1) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX g p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
  rw [pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ h (t, x', u, m) ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩]
  dsimp only; exact deriv_const x _

/-- A function depending only on `t` on a product box has zero `u`-partial. -/
lemma pU_zero_of_t_only {g : ℝ × ℝ × ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (hu : IsOpen Iu) (h : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g p = φ p.1) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
  rw [pU_apply, deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ h (t, x, u', m) ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩]
  dsimp only; exact deriv_const u _

/-- Zero `t`-partial implies constancy along `t`-slices on a convex box. -/
lemma slice_t_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (ht : IsOpen It)
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (htC : Convex ℝ It)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If)) (h0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT g p = 0)
    {t₁ t₂ x u m : ℝ} (ht₁ : t₁ ∈ It) (ht₂ : t₂ ∈ It) (hx' : x ∈ Ix) (hu' : u ∈ Iu)
    (hm' : m ∈ If) : g (t₁, x, u, m) = g (t₂, x, u, m) :=
  ht.is_const_of_deriv_eq_zero htC.isPreconnected (fun t' ht' ↦ (diffAt_t4 (p := (t', x, u, m))
    ((hg.contDiffAt ((box_open ht hx hu hf).mem_nhds ⟨ht', hx', hu', hm'⟩)).differentiableAt
      (by simp))).differentiableWithinAt)
    (fun t' ht' ↦ (pT_apply g t' x u m).symm.trans (h0 (t', x, u, m) ⟨ht', hx', hu', hm'⟩)) ht₁ ht₂

/-- Zero `x`-partial implies constancy along `x`-slices on a convex box. -/
lemma slice_x_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (ht : IsOpen It)
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If)) (h0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX g p = 0)
    {t x₁ x₂ u m : ℝ} (ht' : t ∈ It) (hx₁ : x₁ ∈ Ix) (hx₂ : x₂ ∈ Ix) (hu' : u ∈ Iu)
    (hm' : m ∈ If) : g (t, x₁, u, m) = g (t, x₂, u, m) :=
  hx.is_const_of_deriv_eq_zero hxC.isPreconnected (fun x' hx' ↦ (diffAt_x4 (p := (t, x', u, m))
    ((hg.contDiffAt ((box_open ht hx hu hf).mem_nhds ⟨ht', hx', hu', hm'⟩)).differentiableAt
      (by simp))).differentiableWithinAt)
    (fun x' hx' ↦ (pX_apply g t x' u m).symm.trans (h0 (t, x', u, m) ⟨ht', hx', hu', hm'⟩)) hx₁ hx₂

/-- Zero `u`-partial implies constancy along `u`-slices on a convex box. -/
lemma slice_u_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (ht : IsOpen It)
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (huC : Convex ℝ Iu)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If)) (h0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = 0)
    {t x u₁ u₂ m : ℝ} (ht' : t ∈ It) (hx' : x ∈ Ix) (hu₁ : u₁ ∈ Iu) (hu₂ : u₂ ∈ Iu)
    (hm' : m ∈ If) : g (t, x, u₁, m) = g (t, x, u₂, m) :=
  hu.is_const_of_deriv_eq_zero huC.isPreconnected (fun u' hu' ↦ (diffAt_u4 (p := (t, x, u', m))
    ((hg.contDiffAt ((box_open ht hx hu hf).mem_nhds ⟨ht', hx', hu', hm'⟩)).differentiableAt
      (by simp))).differentiableWithinAt)
    (fun u' hu' ↦ (pU_apply g t x u' m).symm.trans (h0 (t, x, u', m) ⟨ht', hx', hu', hm'⟩)) hu₁ hu₂

/-- Zero `m`-partial implies constancy along `m`-slices on a convex box. -/
lemma slice_m_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (ht : IsOpen It)
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hfC : Convex ℝ If)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If)) (h0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g p = 0)
    {t x u m₁ m₂ : ℝ} (ht' : t ∈ It) (hx' : x ∈ Ix) (hu' : u ∈ Iu) (hm₁ : m₁ ∈ If)
    (hm₂ : m₂ ∈ If) : g (t, x, u, m₁) = g (t, x, u, m₂) :=
  hf.is_const_of_deriv_eq_zero hfC.isPreconnected (fun m' hm' ↦ (diffAt_m4 (p := (t, x, u, m'))
    ((hg.contDiffAt ((box_open ht hx hu hf).mem_nhds ⟨ht', hx', hu', hm'⟩)).differentiableAt
      (by simp))).differentiableWithinAt)
    (fun m' hm' ↦ (pM_apply g t x u m').symm.trans (h0 (t, x, u, m') ⟨ht', hx', hu', hm'⟩)) hm₁ hm₂

/-- A `C^1` function on a convex product box with all four partial derivatives zero is constant. -/
lemma const_on_box {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hT : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT g p = 0) (hX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX g p = 0)
    (hU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = 0) (hM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g p = 0) :
    ∃ c : ℝ, ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g p = c := by
  rcases htNE with ⟨t₀, ht₀⟩; rcases hxNE with ⟨x₀, hx₀⟩
  rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
  exact ⟨g (t₀, x₀, u₀, m₀), fun ⟨_, _, _, _⟩ hp ↦
    (slice_m_const ht hx hu hf hfC hg hM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀).trans
      ((slice_u_const ht hx hu hf huC hg hU hp.1 hp.2.1 hp.2.2.1 hu₀ hm₀).trans
        ((slice_x_const ht hx hu hf hxC hg hX hp.1 hp.2.1 hx₀ hu₀ hm₀).trans
          (slice_t_const ht hx hu hf htC hg hT hp.1 ht₀ hx₀ hu₀ hm₀)))⟩

/-- If `H'''(z) ≠ 0` somewhere in `I_H`, then `detG0 X = 0` on the box. -/
lemma detG0_zero_of_third_ne_zero {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty)
    (huNE : Iu.Nonempty) (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty)
    (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H) (hH3 : ∃ z ∈ I_H, deriv (deriv (deriv H)) z ≠ 0)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG0 X p = 0 := by
  have hI := detEq_I ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym
  have hH2 :=
    (hH.deriv_of_isOpen (m := 3) hIH (by norm_num)).deriv_of_isOpen (m := 2) hIH (by norm_num)
  rcases hH3 with ⟨z, hz, hz3⟩; intro p hp
  have hd := (((contDiffOn_hasDerivAt hIH hH2 (by norm_num) hz).const_mul (detG0 X p)).const_add
    (2 * ε * pU (detG0 X) p)).deriv
  have h0 : deriv (fun y : ℝ ↦ 2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) y) z = 0 := by
    rw [deriv_eq_on hIH hz fun y hy ↦ hI p hp y hy, deriv_const]
  exact (mul_eq_zero.mp (hd.symm.trans h0)).resolve_right hz3

/-- Solves `b m f'(m) = c` on a convex open set with nonconstant `f`. -/
lemma solve_f_log {f : ℝ → ℝ} {If : Set ℝ} {b c : ℝ} (hIf : IsOpen If)
    (hIfC : Convex ℝ If) (hfC : ContDiffOn ℝ 2 f If) (hf' : ∃ m ∈ If, deriv f m ≠ 0)
    (hb : b ≠ 0) (hEq : ∀ m ∈ If, b * m * deriv f m = c) :
    ∃ α c₀ : ℝ, α ≠ 0 ∧ c = b * α ∧ ∀ m ∈ If, f m = α * Real.log m + c₀ := by
  have h0_nmem : (0 : ℝ) ∉ If := fun h0 ↦ by
    have hc0 : c = 0 := by linarith [hEq 0 h0]
    rcases hf' with ⟨m, hm, hm'⟩; refine hm' ?_
    by_cases hm0 : m = 0
    · subst hm0
      have hcont := ((hfC.deriv_of_isOpen (m := 1) hIf (by norm_num)).continuousOn).continuousAt
        (hIf.mem_nhds h0)
      have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, deriv f y = 0 :=
        Filter.eventually_of_mem (inter_mem_nhdsWithin _ (hIf.mem_nhds h0)) fun y ⟨hy0, hyI⟩ ↦
          (mul_eq_zero.mp (by rw [hc0] at hEq; exact hEq y hyI)).resolve_left (mul_ne_zero hb hy0)
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ hy ↦ hy.symm))
    · exact (mul_eq_zero.mp (by rw [hc0] at hEq; exact hEq m hm)).resolve_left (mul_ne_zero hb hm0)
  set α := c / b
  have hdiff : DifferentiableOn ℝ (fun m : ℝ ↦ f m - α * Real.log m) If := fun m hm ↦
    (hfC.differentiableOn (by norm_num) m hm).sub
      (((Real.hasDerivAt_log (fun h ↦ h0_nmem (h ▸ hm))).const_mul α).differentiableAt
        |>.differentiableWithinAt)
  have hd0 : If.EqOn (deriv (fun m : ℝ ↦ f m - α * Real.log m)) 0 := fun m hm ↦ by
    have hm0 : m ≠ 0 := fun h ↦ h0_nmem (h ▸ hm); have hE := hEq m hm
    exact ((contDiffOn_hasDerivAt hIf hfC (by norm_num) hm).sub
      ((Real.hasDerivAt_log hm0).const_mul α)).deriv.trans
      (by change deriv f m - α * m⁻¹ = 0; dsimp only [α]; field_simp; linarith)
  rcases hIf.exists_is_const_of_deriv_eq_zero hIfC.isPreconnected hdiff hd0 with ⟨c₀, hc₀⟩
  have hf_eq : ∀ m ∈ If, f m = α * Real.log m + c₀ := fun m hm ↦ by linarith [hc₀ m hm]
  have hα : α ≠ 0 := fun hα0 ↦ by
    rcases hf' with ⟨m, hm, hm'⟩
    exact hm' ((deriv_eq_on hIf hm fun y hy ↦ by rw [hf_eq y hy, hα0, zero_mul, zero_add]).trans
      (deriv_const m c₀))
  exact ⟨α, c₀, hα, by dsimp only [α]; field_simp, hf_eq⟩

/-- Solves `a f(m) + b m f'(m) = c` on a positive convex open set with nonconstant `f`. -/
lemma solve_f_ode {f : ℝ → ℝ} {If : Set ℝ} {a b c : ℝ} (hIf : IsOpen If)
    (hIfC : Convex ℝ If) (hIfPos : If ⊆ Set.Ioi 0) (hfC : ContDiffOn ℝ 2 f If)
    (hf' : ∃ m ∈ If, deriv f m ≠ 0) (hEq : ∀ m ∈ If, a * f m + b * m * deriv f m = c) :
    (b = 0 ∧ a = 0 ∧ c = 0) ∨
    (a = 0 ∧ b ≠ 0 ∧ ∃ α c₀ : ℝ, α ≠ 0 ∧ c = b * α ∧ ∀ m ∈ If, f m = α * Real.log m + c₀) ∨
    (a ≠ 0 ∧ b ≠ 0 ∧ ∃ α c₀ : ℝ, α ≠ 0 ∧ c = a * c₀ ∧
      ∀ m ∈ If, f m = α * m ^ (-(a / b)) + c₀) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      by_contra ha0; rcases hf' with ⟨m, hm, hm'⟩
      exact hm' ((deriv_eq_on hIf hm fun y hy ↦ eq_div_of_mul_eq ha0 (by
        have := hEq y hy; simp only [zero_mul, add_zero] at this; linarith)).trans
        (deriv_const m (c / a)))
    rcases hf' with ⟨m, hm, _⟩
    exact Or.inl ⟨rfl, ha, by have := hEq m hm; rw [ha] at this; linarith⟩
  · by_cases ha : a = 0
    · subst ha
      rcases solve_f_log hIf hIfC hfC hf' hb (c := c) (fun m hm ↦ by linarith [hEq m hm]) with
        ⟨α, c₀, hα, hc, hfeq⟩
      exact Or.inr (Or.inl ⟨rfl, hb, α, c₀, hα, hc, hfeq⟩)
    · set γ := -(a / b); set c₀ := c / a
      have hdiff : DifferentiableOn ℝ (fun m : ℝ ↦ (f m - c₀) * m ^ (-γ)) If := fun m hm ↦
        ((hfC.differentiableOn (by norm_num) m hm).sub (differentiableWithinAt_const c₀)).mul
          ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (ne_of_gt (hIfPos hm)))).differentiableAt
            |>.differentiableWithinAt)
      have hd0 : If.EqOn (deriv (fun m : ℝ ↦ (f m - c₀) * m ^ (-γ))) 0 := fun m hm ↦ by
        have hm0 := ne_of_gt (hIfPos hm)
        have hγb : -γ * b = a := by dsimp only [γ]; field_simp
        have hc0a : c₀ * a = c := by dsimp only [c₀]; field_simp
        have h0 : deriv f m * m + (f m - c₀) * (-γ) = 0 := (mul_eq_zero.mp (by
          linear_combination hEq m hm + (f m - c₀) * hγb - hc0a :
            b * (deriv f m * m + (f m - c₀) * (-γ)) = 0)).resolve_left hb
        exact (((contDiffOn_hasDerivAt hIf hfC (by norm_num) hm).sub_const c₀).mul
          (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hm0))).deriv.trans (by
          change deriv f m * m ^ (-γ) + (f m - c₀) * (-γ * m ^ (-γ - 1)) = 0
          rw [← rpow_sub_one_mul (r := -γ) (hIfPos hm)]; linear_combination m ^ (-γ - 1) * h0)
      rcases hIf.exists_is_const_of_deriv_eq_zero hIfC.isPreconnected hdiff hd0 with ⟨α, hαeq⟩
      have hf_eq : ∀ m ∈ If, f m = α * m ^ γ + c₀ := fun m hm ↦ by
        have hmul : (f m - c₀) * m ^ (-γ) * m ^ γ = f m - c₀ := by
          rw [mul_assoc, ← Real.rpow_add (hIfPos hm), neg_add_cancel, Real.rpow_zero, mul_one]
        linarith [congrArg (· * m ^ γ) (hαeq m hm)]
      have hα : α ≠ 0 := fun hα0 ↦ by
        rcases hf' with ⟨m, hm, hm'⟩
        exact hm' ((deriv_eq_on hIf hm fun y hy ↦ by rw [hf_eq y hy, hα0, zero_mul, zero_add]).trans
          (deriv_const m c₀))
      exact Or.inr (Or.inr ⟨ha, hb, α, c₀, hα, by dsimp only [c₀]; field_simp, hf_eq⟩)

/-- If `detG0 = 0`, `pX/pU (detG1) = 0`, and second partials of `ηu` vanish, `detG1` is constant. -/
lemma const_G1_of_partials {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X)
    (hG0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG0 X p = 0)
    (hXG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) p = 0)
    (hUG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) p = 0)
    (hXXu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (pX X.ηu) p = 0)
    (hXUu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (pU X.ηu) p = 0)
    (hUUu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (pU X.ηu) p = 0) :
    ∃ d₀ : ℝ, ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG1 X p = d₀ ∧ X.ηm p = d₀ * p.2.2.2 := by
  rcases detEq_detG_props ht hx hu hf hfC hfNE hIH hIHNE hε hSym with ⟨hG1C, _, hGProps⟩
  have hIV := detEq_IV ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym
  have hηm_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ηm p = detG1 X p * p.2.2.2 := fun p hp ↦ by
    rw [(hGProps p hp).2.2, hG0 p hp, add_zero]
  have hXηm : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ηm p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    rw [pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ hηm_eq (t, x', u, m) ⟨hp.1, hx', hp.2.2.1,
      hp.2.2.2⟩, deriv_mul_const_field, ← pX_apply, hXG1 (t, x, u, m) hp, zero_mul]
  have hUηm : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηm p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    rw [pU_apply, deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ hηm_eq (t, x, u', m) ⟨hp.1, hp.2.1, hu',
      hp.2.2.2⟩, deriv_mul_const_field, ← pU_apply, hUG1 (t, x, u, m) hp, zero_mul]
  have hTG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT (detG1 X) p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    rcases exists_ne_zero_open hf hfNE with ⟨m₁, hm₁, hm₁0⟩; rcases hIHNE with ⟨ux₀, hux₀⟩
    have hp₁ : (t, x, u, m₁) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hp.2.1, hp.2.2.1, hm₁⟩
    have h4 := hIV (t, x, u, m₁) hp₁ ux₀ hux₀
    have hTηm : pT X.ηm (t, x, u, m₁) = pT (detG1 X) (t, x, u, m₁) * m₁ := by
      rw [pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ hηm_eq (t', x, u, m₁)
        ⟨ht', hp.2.1, hp.2.2.1, hm₁⟩, deriv_mul_const_field, ← pT_apply]
    have hXXm := pX_zero_of_t_only (φ := fun _ ↦ 0) hx hXηm _ hp₁
    have hXUm := pX_zero_of_t_only (φ := fun _ ↦ 0) hx hUηm _ hp₁
    have hUUm := pU_zero_of_t_only (φ := fun _ ↦ 0) hu hUηm _ hp₁
    rw [hTηm, hXηm _ hp₁, hUηm _ hp₁, hXXm, hXUm, hUUm, hXXu _ hp₁, hXUu _ hp₁, hUUu _ hp₁] at h4
    have hT1 : pT (detG1 X) (t, x, u, m₁) = 0 :=
      (mul_eq_zero.mp (by linarith : pT (detG1 X) (t, x, u, m₁) * m₁ = 0)).resolve_right hm₁0
    rw [pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ slice_m_const ht hx hu hf hfC
      (hG1C.of_le (by norm_num)) (fun q hq ↦ (hGProps q hq).1) ht' hp.2.1 hp.2.2.1 hp.2.2.2 hm₁,
      ← pT_apply]; exact hT1
  rcases const_on_box ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE (hG1C.of_le (by norm_num))
    hTG1 hXG1 hUG1 (fun q hq ↦ (hGProps q hq).1) with ⟨d₀, hd₀⟩
  exact ⟨d₀, fun p hp ↦ ⟨hd₀ p hp, by rw [hηm_eq p hp, hd₀ p hp]⟩⟩

/-- Integrates `(1/2) A''(t) x + β'(t) = 0` on a convex box. -/
lemma integrate_AB_of_pT_xiX_zero {A β : ℝ → ℝ} {It Ix : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (htC : Convex ℝ It) (hxNE : Ix.Nonempty)
    (hAC : ContDiffOn ℝ 3 A It) (hβC : ContDiffOn ℝ 2 β It)
    (hZero : ∀ t ∈ It, ∀ x ∈ Ix, (1 / 2) * deriv (deriv A) t * x + deriv β t = 0) :
    ∃ a₁ c₁ c₂ : ℝ, ∀ t ∈ It, A t = a₁ * t + c₁ ∧ deriv A t = a₁ ∧ β t = c₂ := by
  have h2 : ∀ t ∈ It, deriv (deriv A) t = 0 ∧ deriv β t = 0 := fun t ht' ↦ by
    rcases affine_eq_zero ((1 / 2) * deriv (deriv A) t) (deriv β t) hx hxNE (hZero t ht') with
      ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
      ((hAC.deriv_of_isOpen (m := 2) ht (by norm_num)).differentiableOn (by norm_num))
      (fun t ht' ↦ (h2 t ht').1) with ⟨a₁, ha₁⟩
  rcases exists_affine_of_deriv_const ht htC (hAC.of_le (by norm_num)) ha₁ with ⟨c₁, hc₁⟩
  rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
      (hβC.differentiableOn (by norm_num)) (fun t ht' ↦ (h2 t ht').2) with ⟨c₂, hc₂⟩
  exact ⟨a₁, c₁, c₂, fun t ht' ↦ ⟨hc₁ t ht', ha₁ t ht', hc₂ t ht'⟩⟩

/-- Integrates a function with constant `x`/`u`-partials and zero `m`-partial. -/
lemma integrate_etaU_const_partials {It Ix Iu If : Set ℝ} {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    {cx cu : ℝ} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hg : ContDiffOn ℝ 3 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX g p = cx)
    (hU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = cu)
    (hM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g p = 0) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ It ∧ ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      g p = cx * p.2.1 + cu * p.2.2.1 + φ p.1 ∧ pT g p = deriv φ p.1 := by
  rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
  set h : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ g q - cx * q.2.1 - cu * q.2.2.1
  have hhC : ContDiffOn ℝ 1 h (It ×ˢ Ix ×ˢ Iu ×ˢ If) :=
    ((hg.of_le (by norm_num)).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).contDiffOn)
      |>.sub (contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hD : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, DifferentiableAt ℝ g p := fun p hp ↦
    (hg.contDiffAt ((box_open ht hx hu hf).mem_nhds hp)).differentiableAt (by simp)
  have hhX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX h p = 0 := fun ⟨_, x, u, _⟩ hp ↦ by
    rw [pX_apply]; exact ((((diffAt_x4 (hD _ hp)).hasDerivAt.sub
      ((hasDerivAt_id x).const_mul cx)).sub_const (cu * u))).deriv.trans
      (by rw [← pX_apply, hX _ hp]; ring)
  have hhU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU h p = 0 := fun ⟨_, x, u, _⟩ hp ↦ by
    rw [pU_apply]; exact ((((diffAt_u4 (hD _ hp)).hasDerivAt.sub_const (cx * x)).sub
      ((hasDerivAt_id u).const_mul cu))).deriv.trans (by rw [← pU_apply, hU _ hp]; ring)
  have hhM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM h p = 0 := fun ⟨_, x, u, _⟩ hp ↦ by
    rw [pM_apply]; exact ((((diffAt_m4 (hD _ hp)).hasDerivAt.sub_const (cx * x)).sub_const
      (cu * u))).deriv.trans (by rw [← pM_apply, hM _ hp])
  set φ : ℝ → ℝ := fun t ↦ h (t, x₀, u₀, m₀)
  have hφC : ContDiffOn ℝ 1 φ It := hhC.comp (contDiff_id.prodMk (contDiff_const.prodMk
    (contDiff_const.prodMk contDiff_const))).contDiffOn fun t ht' ↦ ⟨ht', hx₀, hu₀, hm₀⟩
  have hEq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g p = cx * p.2.1 + cu * p.2.2.1 + φ p.1 :=
    fun ⟨_, _, _, _⟩ hp ↦ by
      have hc := (slice_m_const ht hx hu hf hfC hhC hhM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀).trans
        ((slice_u_const ht hx hu hf huC hhC hhU hp.1 hp.2.1 hp.2.2.1 hu₀ hm₀).trans
          (slice_x_const ht hx hu hf hxC hhC hhX hp.1 hp.2.1 hx₀ hu₀ hm₀))
      dsimp only [φ, h] at hc ⊢; linarith
  refine ⟨φ, hφC, fun ⟨t, x, u, m⟩ hp ↦ ⟨hEq _ hp, ?_⟩⟩
  rw [pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ hEq (t', x, u, m)
    ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩]
  dsimp only; rw [deriv_const_add]

/-- Solves the separated coupling ODE `-φ'(t) - (sf c₄) f(m) - d₀ m f'(m) = 0`. -/
lemma solve_power_ode_III {f φ : ℝ → ℝ} {It If : Set ℝ} {sf c₄ d₀ : ℝ}
    (ht : IsOpen It) (hf : IsOpen If) (htC : Convex ℝ It) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hfNE : If.Nonempty) (hIfPos : If ⊆ Set.Ioi 0)
    (hφC : ContDiffOn ℝ 1 φ It) (hf2 : ContDiffOn ℝ 2 f If) (hf' : ∃ m ∈ If, deriv f m ≠ 0)
    (hsf : sf ≠ 0)
    (hIII : ∀ t ∈ It, ∀ m ∈ If, -deriv φ t - (sf * c₄) * f m - d₀ * m * deriv f m = 0) :
    (c₄ = 0 ∧ d₀ = 0 ∧ ∃ c₃ : ℝ, ∀ t ∈ It, φ t = c₃) ∨
    (c₄ = 0 ∧ ∃ α c₀ c₃ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
      ∀ t ∈ It, φ t = (-d₀) * α * t + c₃) ∨
    (∃ α γ c₀ c₃ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ d₀ = -(sf / γ) * c₄ ∧
      (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧ ∀ t ∈ It, φ t = -(sf * c₄ * c₀) * t + c₃) := by
  rcases htNE with ⟨t₀, ht₀⟩; rcases hfNE with ⟨m₀, hm₀⟩; set k₀ := -deriv φ t₀
  rcases exists_affine_of_deriv_const ht htC hφC (a := -k₀)
    (fun t ht' ↦ by linarith [hIII t ht' m₀ hm₀, hIII t₀ ht₀ m₀ hm₀]) with ⟨c₃, hφ_eq⟩
  rcases solve_f_ode hf hfC hIfPos hf2 hf' (a := sf * c₄) (b := d₀) (c := k₀)
      (fun m hm ↦ by linarith [hIII t₀ ht₀ m hm]) with
    ⟨hd0, hsc0, hk0⟩ | ⟨hsc0, _, α, c₀, hα, hk0, hfeq⟩ | ⟨hsc0, hd0, α, c₀, hα, hk0, hfeq⟩
  · exact Or.inl ⟨(mul_eq_zero.mp hsc0).resolve_left hsf, hd0, c₃,
      fun t ht' ↦ by rw [hφ_eq t ht', hk0]; ring⟩
  · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp hsc0).resolve_left hsf, α, c₀, c₃, hα, hfeq,
      fun t ht' ↦ by rw [hφ_eq t ht', hk0]; ring⟩)
  · set γ := -(sf * c₄ / d₀)
    have hc4 : c₄ ≠ 0 := right_ne_zero_of_mul hsc0
    exact Or.inr (Or.inr ⟨α, γ, c₀, c₃, hα, neg_ne_zero.mpr (div_ne_zero hsc0 hd0),
      by dsimp only [γ]; field_simp, hfeq, fun t ht' ↦ by rw [hφ_eq t ht', hk0]⟩)

/-- Assembles the basic/log/power symmetry branch from separated generator coefficients. -/
lemma classify_power_branch {f φ : ℝ → ℝ} {It Ix Iu If : Set ℝ}
    {X : PointGenerator} {G : ℝ → PointGenerator} {sf c₁ c₂ c₄ d₀ a₁ b₁ cx cu : ℝ}
    (ht : IsOpen It) (hf : IsOpen If) (htC : Convex ℝ It) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hfNE : If.Nonempty) (hIfPos : If ⊆ Set.Ioi 0)
    (hφC : ContDiffOn ℝ 1 φ It) (hf2 : ContDiffOn ℝ 2 f If) (hf' : ∃ m ∈ If, deriv f m ≠ 0)
    (hsf : sf ≠ 0)
    (hX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      X.ξt p = a₁ * c₄ * p.1 + c₁ ∧ X.ξx p = (a₁ / 2) * c₄ * p.2.1 + b₁ * c₄ * p.1 + c₂ ∧
      X.ηu p = cx * c₄ * p.2.1 + cu * c₄ * p.2.2.1 + φ p.1 ∧ X.ηm p = d₀ * p.2.2.2)
    (hG : ∀ γ p, (G γ).ξt p = a₁ * p.1 ∧ (G γ).ξx p = (a₁ / 2) * p.2.1 + b₁ * p.1 ∧
      (G γ).ηu p = cx * p.2.1 + cu * p.2.2.1 ∧ (G γ).ηm p = -(sf / γ) * p.2.2.2)
    (hIII : ∀ t ∈ It, ∀ m ∈ If, -deriv φ t - (sf * c₄) * f m - d₀ * m * deriv f m = 0) :
    IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X ∨
    (∃ α γ c₀ c₁' c₂' c₃ c₄' : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
      EqOnGen (It ×ˢ Ix ×ˢ Iu ×ˢ If) X (c₁' • genX1 + c₂' • genX2 + c₃ • genX3 +
        c₄' • (G γ + (-sf * c₀) • genShiftT))) := by
  rcases solve_power_ode_III ht hf htC hfC htNE hfNE hIfPos hφC hf2 hf' hsf hIII with
    ⟨hc4, hd0, c₃, hφ⟩ | ⟨hc4, α, c₀, c₃, hα, hfeq, hφ⟩ | ⟨α, γ, c₀, c₃, hα, hγ, hd, hfeq, hφ⟩
  · refine Or.inl (isBasicOrLogSymmetry_iff.mpr
      (Or.inl ⟨c₁, c₂, c₃, eqOnGen_iff.mpr fun p hp ↦ ?_⟩))
    rcases hX p hp with ⟨h1, h2, h3, h4⟩
    simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
      genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm]
    rw [h1, h2, h3, h4, hc4, hd0, hφ p.1 hp.1]; exact ⟨by ring, by ring, by ring, by ring⟩
  · refine Or.inl (isBasicOrLogSymmetry_iff.mpr (Or.inr ⟨α, c₀, c₁, c₂, c₃, -d₀, hα, hfeq,
      eqOnGen_iff.mpr fun p hp ↦ ?_⟩))
    rcases hX p hp with ⟨h1, h2, h3, h4⟩
    simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
      genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
      genXf_ξt, genXf_ξx, genXf_ηu, genXf_ηm]
    rw [h1, h2, h3, h4, hc4, hφ p.1 hp.1]; exact ⟨by ring, by ring, by ring, by ring⟩
  · refine Or.inr ⟨α, γ, c₀, c₁, c₂, c₃, c₄, hα, hγ, hfeq, eqOnGen_iff.mpr fun p hp ↦ ?_⟩
    rcases hX p hp with ⟨h1, h2, h3, h4⟩; rcases hG γ p with ⟨g1, g2, g3, g4⟩
    simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
      genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
      genShiftT_ξt, genShiftT_ξx, genShiftT_ηu, genShiftT_ηm]
    rw [h1, h2, h3, h4, g1, g2, g3, g4, hd, hφ p.1 hp.1]; exact ⟨by ring, by ring, by ring, by ring⟩

private lemma classify_basic_log_ode {f φ : ℝ → ℝ} {It Ix Iu If : Set ℝ} {X : PointGenerator}
    {c₁ c₂ d₀ : ℝ} (ht : IsOpen It) (hf : IsOpen If) (htC : Convex ℝ It) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hfNE : If.Nonempty) (hφC : ContDiffOn ℝ 1 φ It)
    (hf2 : ContDiffOn ℝ 2 f If) (hf' : ∃ m ∈ If, deriv f m ≠ 0)
    (hX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ξt p = c₁ ∧ X.ξx p = c₂ ∧
      X.ηu p = φ p.1 ∧ X.ηm p = d₀ * p.2.2.2)
    (hIII : ∀ t ∈ It, ∀ m ∈ If, -deriv φ t - d₀ * m * deriv f m = 0) :
    IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X := by
  rcases htNE with ⟨t₀, ht₀⟩; rcases hfNE with ⟨m₀, hm₀⟩; set k₀ := -deriv φ t₀
  rcases exists_affine_of_deriv_const ht htC hφC (a := -k₀)
    (fun t ht' ↦ by linarith [hIII t ht' m₀ hm₀, hIII t₀ ht₀ m₀ hm₀]) with ⟨c₃, hφ_eq⟩
  by_cases hd : d₀ = 0
  · have hk0 : k₀ = 0 := by have := hIII t₀ ht₀ m₀ hm₀; rw [hd] at this; dsimp only [k₀]; linarith
    refine isBasicOrLogSymmetry_iff.mpr (Or.inl ⟨c₁, c₂, c₃, eqOnGen_iff.mpr fun p hp ↦ ?_⟩)
    rcases hX p hp with ⟨h1, h2, h3, h4⟩
    simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
      genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm]
    rw [h1, h2, h3, h4, hφ_eq p.1 hp.1, hk0, hd]; exact ⟨by ring, by ring, by ring, by ring⟩
  · rcases solve_f_log hf hfC hf2 hf' hd (c := k₀) (fun m hm ↦ by linarith [hIII t₀ ht₀ m hm]) with
      ⟨α, c₀, hα, hk0, hfeq⟩
    refine isBasicOrLogSymmetry_iff.mpr (Or.inr ⟨α, c₀, c₁, c₂, c₃, -d₀, hα, hfeq,
      eqOnGen_iff.mpr fun p hp ↦ ?_⟩)
    rcases hX p hp with ⟨h1, h2, h3, h4⟩
    simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
      genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
      genXf_ξt, genXf_ξx, genXf_ηu, genXf_ηm]
    rw [h1, h2, h3, h4, hφ_eq p.1 hp.1, hk0]; exact ⟨by ring, by ring, by ring, by ring⟩

/-- If `pT ξt = pU ηu = pX ηu = detG0 = 0`, every symmetry lies in `IsBasicOrLogSymmetry`. -/
lemma classify_of_reduced_zero {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H)
    (hf2 : ContDiffOn ℝ 2 f If) (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X)
    (hZero : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pT X.ξt p = 0 ∧ pU X.ηu p = 0 ∧ pX X.ηu p = 0 ∧ detG0 X p = 0) :
    IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X := by
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hH hSym with
    ⟨A, β, _, _, _, hAC, hβC, _, _, _, hForm, hEqs⟩
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym
  rcases detEq_detG_props ht hx hu hf hfC hfNE hIH hIHNE hε hSym with ⟨_, _, hGProps⟩
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηuC, _⟩
  rcases isGenuinelyCoupled_iff.mp hCoupled with ⟨⟨z₂, hz₂, hH2ne⟩, hf'⟩
  have hUG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) p = 0 := fun p hp ↦ by
    have h := hIID p hp z₂ hz₂; rcases hZero p hp with ⟨h1, h2, h3, _⟩; rw [h1, h2, h3] at h
    exact (mul_eq_zero.mp (by linarith : 2 * ε * pU (detG1 X) p = 0)).resolve_left (by positivity)
  have hXG1_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, 2 * ε * pX (detG1 X) p = -pT X.ξx p := fun p hp ↦ by
    have h := (hEqs p hp z₂ hz₂).2.1; rcases hZero p hp with ⟨h1, h2, h3, _⟩
    rw [h1, h2, h3, hUG1 p hp] at h; linarith
  have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun p hp ↦ (hZero p hp).2.2.1)
  have hXUu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun p hp ↦ (hZero p hp).2.1)
  have hUUu := pU_zero_of_t_only (φ := fun _ ↦ 0) hu (fun p hp ↦ (hZero p hp).2.1)
  have hA'0 : ∀ t ∈ It, deriv A t = 0 := fun t ht' ↦ by
    rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
    have hp : (t, x₀, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm₀⟩
    rw [← (hForm _ hp).2.2.1, (hZero _ hp).1]
  have hA''0 : ∀ t ∈ It, deriv (deriv A) t = 0 := fun t ht' ↦ by
    rw [deriv_eq_on ht ht' hA'0, deriv_const]
  have hXG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hXc : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) q = -deriv β q.1 / (2 * ε) := fun q hq ↦ by
      have h1 := hXG1_eq q hq; rw [(hForm q hq).2.2.2.1, hA''0 q.1 hq.1] at h1
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    rcases exists_ne_zero_open hf hfNE with ⟨m₁, hm₁, hm₁0⟩
    have hp₁ : (t, x, u, m₁) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hp.2.1, hp.2.2.1, hm₁⟩
    have hηm_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ηm q = detG1 X q * q.2.2.2 := fun q hq ↦ by
      rw [(hGProps q hq).2.2, (hZero q hq).2.2.2, add_zero]
    have hUηm : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηm q = 0 := fun ⟨t', x', u', m'⟩ hq ↦ by
      rw [pU_apply, deriv_eq_on hu hq.2.2.1 fun u'' hu'' ↦ hηm_eq (t', x', u'', m')
        ⟨hq.1, hq.2.1, hu'', hq.2.2.2⟩, deriv_mul_const_field, ← pU_apply, hUG1 _ hq, zero_mul]
    have hXηm : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ηm q = pX (detG1 X) q * q.2.2.2 :=
      fun ⟨t', x', u', m'⟩ hq ↦ by
        rw [pX_apply, deriv_eq_on hx hq.2.1 fun x'' hx'' ↦ hηm_eq (t', x'', u', m')
          ⟨hq.1, hx'', hq.2.2.1, hq.2.2.2⟩, deriv_mul_const_field, ← pX_apply]
    have hXXm : pX (pX X.ηm) (t, x, u, m₁) = 0 := by
      rw [pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ by
        have hq : (t, x', u, m₁) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hx', hp.2.2.1, hm₁⟩
        rw [hXηm _ hq, hXc _ hq]]; dsimp only; exact deriv_const x _
    have hXUm := pX_zero_of_t_only (φ := fun _ ↦ 0) hx hUηm _ hp₁
    have hUUm := pU_zero_of_t_only (φ := fun _ ↦ 0) hu hUηm _ hp₁
    have hIVz : ∀ z ∈ I_H, pT X.ηm (t, x, u, m₁) - pX X.ηm (t, x, u, m₁) * deriv H z = 0 :=
      fun z hz ↦ by
        have h4 := (hEqs _ hp₁ z hz).2.2.2.1
        rw [hUηm _ hp₁, hXXm, hXUm, hUUm, hXXu _ hp₁, hXUu _ hp₁, hUUu _ hp₁] at h4; linarith
    have hdz := (((contDiffOn_hasDerivAt hIH (hH.deriv_of_isOpen (m := 3) hIH (by norm_num))
      (by norm_num) hz₂).const_mul (pX X.ηm (t, x, u, m₁))).const_sub (pT X.ηm (t, x, u, m₁))).deriv
    have hd0 : deriv (fun z ↦ pT X.ηm (t, x, u, m₁) - pX X.ηm (t, x, u, m₁) * deriv H z) z₂ = 0 :=
      by rw [deriv_eq_on hIH hz₂ hIVz, deriv_const]
    have hXm0 : pX X.ηm (t, x, u, m₁) = 0 := by
      have hmul : -pX X.ηm (t, x, u, m₁) * deriv (deriv H) z₂ = 0 := by
        linarith [hdz.symm.trans hd0]
      linarith [(mul_eq_zero.mp hmul).resolve_right hH2ne]
    rw [hXηm _ hp₁, hXc _ hp₁] at hXm0
    have := (mul_eq_zero.mp hXm0).resolve_right hm₁0; rw [hXc _ hp, this]
  have hpT_xiX0 : ∀ t ∈ It, ∀ x ∈ Ix, (1 / 2) * deriv (deriv A) t * x + deriv β t = 0 :=
    fun t ht' x hx' ↦ by
      rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
      have hp : (t, x, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm₀⟩
      have h1 := hXG1_eq _ hp; rw [hXG1 _ hp, (hForm _ hp).2.2.2.1] at h1; linarith
  rcases integrate_AB_of_pT_xiX_zero ht hx htC hxNE hAC hβC hpT_xiX0 with ⟨a₁, c₁, c₂, hAB⟩
  have ha₁0 : a₁ = 0 := by rcases htNE with ⟨t₀, ht₀⟩; rw [← (hAB t₀ ht₀).2.1, hA'0 t₀ ht₀]
  rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIHNE hε hSym
    (fun p hp ↦ (hZero p hp).2.2.2) hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
  rcases integrate_etaU_const_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hηuC
    (fun p hp ↦ (hZero p hp).2.2.1) (fun p hp ↦ (hZero p hp).2.1) (fun p hp ↦ (hInd p hp).2) with
    ⟨φ, hφC, hφEq⟩
  exact classify_basic_log_ode ht hf htC hfC htNE hfNE hφC hf2 hf'
    (fun p hp ↦ ⟨by rw [(hForm p hp).1, (hAB p.1 hp.1).1, ha₁0]; ring,
      by rw [(hForm p hp).2.1, (hAB p.1 hp.1).2.1, ha₁0, (hAB p.1 hp.1).2.2]; ring,
      by rw [(hφEq p hp).1]; ring, (hd₀ p hp).2⟩)
    (fun t ht' m hm ↦ by
      rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩
      have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
      have h3 := (hEqs _ hp z₂ hz₂).2.2.1; rcases hZero _ hp with ⟨h1, h2, h3', _⟩
      rw [h1, h2, h3', (hForm _ hp).2.2.2.1, hpT_xiX0 t ht' x₀ hx₀, hXXu _ hp, hXUu _ hp, hUUu _ hp,
        (hφEq _ hp).2, (hd₀ _ hp).2] at h3; linarith)

/-! ### Generic, Dichotomy, Cubic, Power, and Exponential Classification Theorems -/

/-- Exact necessity for a generic Hamiltonian (Theorem 4.1, `\ref{basis}`–`\ref{basis_plus}`):
every Lie point symmetry agrees on `Ω` with a linear combination of `{X₁, X₂, X₃}` (or
`{X₁, X₂, X₃, X_f}` when `f(m) = α ln m + c₀`). -/
theorem classify_symmetries_generic_H {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHConv : Convex ℝ I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If) (hGen : IsGenericHamiltonian H I_H)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X := by
  have hGen' := isGenericHamiltonian_iff.mp hGen
  have hH3 : ∃ z ∈ I_H, deriv (deriv (deriv H)) z ≠ 0 := by
    by_contra h; push Not at h
    exact hGen' I_H Set.Subset.rfl hIH hIHConv hIHNE (classify_hamiltonian_ode (a := 0) (b := 0)
      (c := 1) hIH hIHConv hH (Or.inr (Or.inr one_ne_zero)) (fun h0 ↦ (h0 rfl).elim) fun z hz ↦ by
        rw [zero_mul, zero_add, zero_mul, zero_add, one_mul, h z hz])
  have hG0 := detG0_zero_of_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hH
    hH3 hSym
  have hODE := detEq_classifying_ode ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hH hSym
  refine classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIHNE hε hH
    hf2 hCoupled hSym fun p hp ↦ ?_
  set a := pU X.ηu p - 1 / 2 * pT X.ξt p; set b := pX X.ηu p
  set c := 2 * pU X.ηu p - 1 / 2 * pT X.ξt p
  have habc : ¬ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) := fun hne ↦ by
    by_cases ha : a = 0
    · exact hGen' I_H Set.Subset.rfl hIH hIHConv hIHNE (classify_hamiltonian_ode hIH hIHConv hH hne
        (fun h ↦ (h ha).elim) (hODE p hp))
    · by_cases hs : -(b / a) ∈ I_H
      · rcases Metric.isOpen_iff.mp hIH (-(b / a)) hs with ⟨r, hr, hball⟩
        refine hGen' (I_H ∩ Set.Ioi (-(b / a))) Set.inter_subset_left (hIH.inter isOpen_Ioi)
          (hIHConv.inter (convex_Ioi _)) ⟨-(b / a) + r / 2, hball ?_, Set.mem_Ioi.mpr (by linarith)⟩
          (classify_hamiltonian_ode_subinterval hIH hIHConv hH ha (hODE p hp)).1
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      · exact hGen' I_H Set.Subset.rfl hIH hIHConv hIHNE
          (classify_hamiltonian_ode hIH hIHConv hH hne (fun _ ↦ hs) (hODE p hp))
  push Not at habc; dsimp only [a, b, c] at habc
  exact ⟨by linarith [habc.1, habc.2.2], by linarith [habc.1, habc.2.2], habc.2.1, hG0 p hp⟩

private lemma reduced_setup_third_ne_zero {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty)
    (huNE : Iu.Nonempty) (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIH' : I_H.Nonempty)
    (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H)
    (hH3 : ∃ z ∈ I_H, deriv (deriv (deriv H)) z ≠ 0)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∃ A β : ℝ → ℝ, ContDiffOn ℝ 3 A It ∧ ContDiffOn ℝ 2 β It ∧
      ContDiffOn ℝ 3 X.ηu (It ×ˢ Ix ×ˢ Iu ×ˢ If) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG0 X p = 0) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM X.ξx p = 0 ∧ pM X.ηu p = 0) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
        X.ξt p = A p.1 ∧ X.ξx p = 1 / 2 * deriv A p.1 * p.2.1 + β p.1 ∧
        pT X.ξt p = deriv A p.1 ∧
        pT X.ξx p = 1 / 2 * deriv (deriv A) p.1 * p.2.1 + deriv β p.1) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
        2 * ε * pU (detG1 X) p + deriv (deriv H) ux * pU X.ηu p +
          deriv (deriv (deriv H)) ux *
            (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
        (2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux = 0) ∧
        (-pT X.ξx p - 2 * ε * (pX (detG1 X) p + pU (detG1 X) p * ux) -
            1 / 2 * pT X.ξt p * deriv H ux -
            deriv (deriv H) ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0) ∧
        (-pT X.ηu p + pT X.ξx p * ux -
            ε * (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) +
            (pT X.ξt p - pU X.ηu p) * (H ux - f p.2.2.2) +
            deriv H ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) -
            deriv f p.2.2.2 * X.ηm p = 0) ∧
        (pT X.ηm p -
            ε * (pX (pX X.ηm) p + 2 * pX (pU X.ηm) p * ux + pU (pU X.ηm) p * ux ^ 2) +
            pU X.ηm p * (H ux - f p.2.2.2) - (pX X.ηm p + pU X.ηm p * ux) * deriv H ux -
            p.2.2.2 * deriv (deriv H) ux *
              (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) = 0) ∧
        (((pU X.ηu p - 1 / 2 * pT X.ξt p) * ux + pX X.ηu p) *
            deriv (deriv (deriv (deriv H))) ux +
          (2 * pU X.ηu p - 1 / 2 * pT X.ξt p) * deriv (deriv (deriv H)) ux = 0)) := by
  have hG0 := detG0_zero_of_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    hH3 hSym
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH hSym with
    ⟨A, β, _, _, _, hAC, hβC, _, _, _, hForm, hEqs⟩
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIH' hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηuC, _⟩
  exact ⟨A, β, hAC, hβC, hηuC, hG0, hInd,
    fun p hp ↦ ⟨(hForm p hp).1, (hForm p hp).2.1, (hForm p hp).2.2.1, (hForm p hp).2.2.2.1⟩,
    hIID, hEqs⟩

/-- Exact necessity for the cubic Hamiltonian `H(z) = z³ / 3` on an arbitrary open convex interval
`I_H` (Remark 4.2, Theorem 4.1(a) at `p = 3`). -/
theorem classify_symmetries_cubic_H {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIfPos : If ⊆ Set.Ioi 0) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If) (hH_eq : ∀ z ∈ I_H, H z = z ^ 3 / 3)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    IsPowerHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f 3 X := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  rcases reduced_setup_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    ⟨z₀, hz₀, by rw [(derivs_cubic_H hIH hH_eq hz₀).2.2.1]; norm_num⟩ hSym with
    ⟨A, β, hAC, hβC, hηuC, hG0, hInd, hForm, hIID, hEqs⟩
  have hU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηu p = 1 / 4 * deriv A p.1 := fun p hp ↦ by
    have hO := (hEqs p hp z₀ hz₀).2.2.2.2; rcases derivs_cubic_H hIH hH_eq hz₀ with ⟨_, _, d3, d4⟩
    rw [d3, d4, (hForm p hp).2.2.1] at hO; linarith
  have hXUu := pX_zero_of_t_only (φ := fun t ↦ 1 / 4 * deriv A t) hx hU
  have hUUu := pU_zero_of_t_only (φ := fun t ↦ 1 / 4 * deriv A t) hu hU
  have hQ : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ηu p = 0 ∧ pT X.ξx p = 0 ∧
      -pT X.ηu p - ε * pX (pX X.ηu) p - (3 / 4 * deriv A p.1) * f p.2.2.2 -
        deriv f p.2.2.2 * X.ηm p = 0 := fun p hp ↦ by
    refine quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ ?_
    have h3 := (hEqs p hp z hz).2.2.1; rcases derivs_cubic_H hIH hH_eq hz with ⟨d1, _, _, _⟩
    rw [hH_eq z hz, d1, hU p hp, (hForm p hp).2.2.1, hXUu p hp, hUUu p hp] at h3; linarith
  have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun p hp ↦ (hQ p hp).1)
  have hUG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) p = 0 := fun p hp ↦ by
    have h := hIID p hp z₀ hz₀; rcases derivs_cubic_H hIH hH_eq hz₀ with ⟨_, d2, d3, _⟩
    rw [d2, d3, hU p hp, (hForm p hp).2.2.1, (hQ p hp).1] at h
    exact (mul_eq_zero.mp (by linarith : 2 * ε * pU (detG1 X) p = 0)).resolve_left (by positivity)
  have hXG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) p = 0 := fun p hp ↦ by
    have h := (hEqs p hp z₀ hz₀).2.1; rcases derivs_cubic_H hIH hH_eq hz₀ with ⟨d1, d2, _, _⟩
    rw [d1, d2, hU p hp, (hForm p hp).2.2.1, (hQ p hp).1, (hQ p hp).2.1, hUG1 p hp] at h
    exact (mul_eq_zero.mp (by linarith : 2 * ε * pX (detG1 X) p = 0)).resolve_left (by positivity)
  rcases integrate_AB_of_pT_xiX_zero ht hx htC hxNE hAC hβC (fun t ht' x hx' ↦ by
    rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
    have hp : (t, x, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm₀⟩
    rw [← (hForm _ hp).2.2.2, (hQ _ hp).2.1]) with ⟨a₁, c₁, c₂, hAB⟩
  rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIH' hε hSym
    hG0 hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
  rcases integrate_etaU_const_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hηuC (cx := 0)
    (cu := a₁ / 4) (fun p hp ↦ (hQ p hp).1) (fun p hp ↦ by rw [hU p hp, (hAB p.1 hp.1).2.1]; ring)
    (fun p hp ↦ (hInd p hp).2) with ⟨φ, hφC, hφEq⟩
  exact isPowerHBasis_iff.mpr (classify_power_branch (G := genXa4 3) (sf := 3) (c₁ := c₁)
    (c₂ := c₂) (c₄ := a₁ / 4)
    (d₀ := d₀) (a₁ := 4) (b₁ := 0) (cx := 0) (cu := 1) ht hf htC hfC htNE hfNE hIfPos hφC hf2
    (isGenuinelyCoupled_iff.mp hCoupled).2 (by norm_num)
    (fun p hp ↦ ⟨by rw [(hForm p hp).1, (hAB p.1 hp.1).1]; ring,
      by rw [(hForm p hp).2.1, (hAB p.1 hp.1).2.1, (hAB p.1 hp.1).2.2]; ring,
      by rw [(hφEq p hp).1]; ring, (hd₀ p hp).2⟩)
    (fun γ q ↦ ⟨by simp only [genXa4_ξt]; ring, by simp only [genXa4_ξx]; ring,
      by simp only [genXa4_ηu]; ring, by simp only [genXa4_ηm]⟩)
    (fun t ht' m hm ↦ by
      rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩
      have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
      have h := (hQ _ hp).2.2
      rw [(hφEq _ hp).2, hXXu _ hp, (hAB t ht').2.1, (hd₀ _ hp).2] at h; linarith))

/-- Exact necessity for a power Hamiltonian `H(z) = z^p / p + h₂ z²` (`p ≠ 0, 1, 2`, `z > 0`,
with `h₂ = 0 ∨ p ≠ 3` since `z³/3 + h₂ z²` is a translate of `z³/3`): if `h₂ ≠ 0`, only
basic/log symmetries exist; if `h₂ = 0`, Theorem 4.1(a) holds verbatim. -/
theorem classify_symmetries_power_H {ε p h₂ : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hIHPos : I_H ⊆ Set.Ioi 0)
    (hIfPos : If ⊆ Set.Ioi 0) (hε : 0 < ε) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2)
    (hCubic : h₂ = 0 ∨ p ≠ 3) (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hH_eq : ∀ z ∈ I_H, H z = z ^ p / p + h₂ * z ^ 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (h₂ ≠ 0 → IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (h₂ = 0 → IsPowerHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f p X) := by
  by_cases hp3 : p = 3
  · subst hp3; have hh2 : h₂ = 0 := hCubic.resolve_right (by norm_num)
    refine ⟨fun h ↦ (h hh2).elim, fun _ ↦ classify_symmetries_cubic_H ht hx hu hf htC hxC huC hfC
      htNE hxNE huNE hfNE hIfPos hIH hIHNE hε hH hf2 hCoupled (fun z hz ↦ by
        rw [hH_eq z hz, hh2, zero_mul, add_zero, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]) hSym⟩
  · rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
    have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1; have hp2' : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    have hp3' : p - 3 ≠ 0 := sub_ne_zero.mpr hp3
    rcases reduced_setup_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
      ⟨z₀, hz₀, by
        rw [(derivs_power_H hp0 hIH hIHPos hH_eq hz₀).2.2.1]
        exact mul_ne_zero (mul_ne_zero hp1' hp2') (ne_of_gt (Real.rpow_pos_of_pos (hIHPos hz₀) _))⟩
      hSym with ⟨A, β, hAC, hβC, hηuC, hG0, hInd, hForm, hIID, hEqs⟩
    have hUB : ∀ p' ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
        pU X.ηu p' = (p - 2) / (2 * (p - 1)) * deriv A p'.1 ∧ pX X.ηu p' = 0 := fun p' hp' ↦ by
      rcases affine_eq_zero ((p - 1) * pU X.ηu p' - (p - 2) / 2 * deriv A p'.1)
          ((p - 3) * pX X.ηu p') hIH hIH' (fun z hz ↦ by
        have hO := (hEqs p' hp' z hz).2.2.2.2
        rcases derivs_power_H hp0 hIH hIHPos hH_eq hz with ⟨_, _, d3, d4⟩
        have hzp := rpow_sub_one_mul (r := p - 3) (hIHPos hz)
        rw [show p - 3 - 1 = p - 4 by ring] at hzp
        rw [d3, d4, (hForm p' hp').2.2.1] at hO
        have hfac : ((p - 1) * (p - 2) * z ^ (p - 4)) *
            (((p - 1) * pU X.ηu p' - (p - 2) / 2 * deriv A p'.1) * z +
              (p - 3) * pX X.ηu p') = 0 := by
          linear_combination hO +
            ((p - 1) * (p - 2) * (2 * pU X.ηu p' - 1 / 2 * deriv A p'.1)) * hzp
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hp1' hp2')
          (ne_of_gt (Real.rpow_pos_of_pos (hIHPos hz) _)))) with ⟨h1, h2⟩
      exact ⟨by field_simp; linarith, (mul_eq_zero.mp h2).resolve_left hp3'⟩
    have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun q hq ↦ (hUB q hq).2)
    have hXUu := pX_zero_of_t_only (φ := fun t ↦ (p - 2) / (2 * (p - 1)) * deriv A t) hx
      (fun q hq ↦ (hUB q hq).1)
    have hUUu := pU_zero_of_t_only (φ := fun t ↦ (p - 2) / (2 * (p - 1)) * deriv A t) hu
      (fun q hq ↦ (hUB q hq).1)
    have hUG1_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, 2 * ε * pU (detG1 X) q + 2 * h₂ * pU X.ηu q = 0 :=
      fun q hq ↦ by
        have h := hIID q hq z₀ hz₀
        rcases derivs_power_H hp0 hIH hIHPos hH_eq hz₀ with ⟨_, d2, d3, _⟩
        have hzp := rpow_sub_one_mul (r := p - 2) (hIHPos hz₀)
        rw [show p - 2 - 1 = p - 3 by ring] at hzp
        have hrel : (p - 1) * pU X.ηu q = (p - 2) / 2 * deriv A q.1 := by
          rw [(hUB q hq).1]; field_simp
        rw [d2, d3, (hForm q hq).2.2.1, (hUB q hq).2] at h
        linear_combination h - ((p - 1) * (p - 2) * (pU X.ηu q - 1 / 2 * deriv A q.1)) * hzp -
          ((p - 1) * z₀ ^ (p - 2)) * hrel
    have hQ : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, h₂ * pU X.ηu q = 0 ∧ pT X.ξx q = 0 ∧
        -pT X.ηu q - (p / (2 * (p - 1)) * deriv A q.1) * f q.2.2.2 -
          deriv f q.2.2.2 * X.ηm q = 0 := fun q hq ↦ by
      refine quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ ?_
      have h3 := (hEqs q hq z hz).2.2.1
      rcases derivs_power_H hp0 hIH hIHPos hH_eq hz with ⟨d1, _, _, _⟩
      have hzp := rpow_sub_one_mul (r := p) (hIHPos hz)
      have hpc : p * (z ^ p / p) = z ^ p := mul_div_cancel₀ _ hp0
      have hrel : (p - 1) * pU X.ηu q = (p - 2) / 2 * deriv A q.1 := by
        rw [(hUB q hq).1]; field_simp
      rw [hH_eq z hz, d1, (hForm q hq).2.2.1, (hUB q hq).2, hXXu q hq, hXUu q hq, hUUu q hq] at h3
      have hdiff : deriv A q.1 - pU X.ηu q = p / (2 * (p - 1)) * deriv A q.1 := by
        rw [(hUB q hq).1]; field_simp; ring
      have hpow_c : (deriv A q.1 - pU X.ηu q) * (z ^ p / p) +
          z ^ (p - 1) * ((pU X.ηu q - 1 / 2 * deriv A q.1) * z) = 0 := by
        rw [hdiff, show p / (2 * (p - 1)) * deriv A q.1 * (z ^ p / p) =
          deriv A q.1 / (2 * (p - 1)) * z ^ p by field_simp]
        rw [show pU X.ηu q - 1 / 2 * deriv A q.1 = -(deriv A q.1 / (2 * (p - 1))) by
          rw [(hUB q hq).1]; field_simp; ring]
        rw [show z ^ (p - 1) * (-(deriv A q.1 / (2 * (p - 1))) * z) =
          -(deriv A q.1 / (2 * (p - 1))) * (z ^ (p - 1) * z) by ring, hzp]; ring
      linear_combination h3 - hpow_c + f q.2.2.2 * hdiff
    refine ⟨fun hh2 ↦ classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
        hIH' hε hH hf2 hCoupled hSym fun q hq ↦ ?_, fun hh2 ↦ ?_⟩
    · have hU0 : pU X.ηu q = 0 := (mul_eq_zero.mp (hQ q hq).1).resolve_left hh2
      have hA'0 : deriv A q.1 = 0 := by
        have := (hUB q hq).1; rw [hU0] at this
        exact (mul_eq_zero.mp this.symm).resolve_left
          (div_ne_zero hp2' (mul_ne_zero two_ne_zero hp1'))
      exact ⟨by rw [(hForm q hq).2.2.1, hA'0], hU0, (hUB q hq).2, hG0 q hq⟩
    · have hUG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) q = 0 := fun q hq ↦ by
        have h := hUG1_eq q hq; rw [hh2] at h
        exact (mul_eq_zero.mp (by linarith : 2 * ε * pU (detG1 X) q = 0)).resolve_left
          (by positivity)
      have hXG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) q = 0 := fun q hq ↦ by
        have h := (hEqs q hq z₀ hz₀).2.1
        rcases derivs_power_H hp0 hIH hIHPos hH_eq hz₀ with ⟨d1, d2, _, _⟩
        have hzp := rpow_sub_one_mul (r := p - 1) (hIHPos hz₀)
        rw [show p - 1 - 1 = p - 2 by ring] at hzp
        rw [d1, d2, hh2, (hForm q hq).2.2.1, (hUB q hq).2, (hQ q hq).2.1, hUG1 q hq] at h
        have hrel : pU X.ηu q - 1 / 2 * deriv A q.1 = -(deriv A q.1 / (2 * (p - 1))) := by
          rw [(hUB q hq).1]; field_simp; ring
        have hcancel : 1 / 2 * deriv A q.1 * z₀ ^ (p - 1) +
            (p - 1) * z₀ ^ (p - 2) * ((pU X.ηu q - 1 / 2 * deriv A q.1) * z₀) = 0 := by
          rw [hrel, show (p - 1) * z₀ ^ (p - 2) * (-(deriv A q.1 / (2 * (p - 1))) * z₀) =
            -(1 / 2 * deriv A q.1) * (z₀ ^ (p - 2) * z₀) by field_simp, hzp]; ring
        exact (mul_eq_zero.mp (by linear_combination -h - hcancel :
          2 * ε * pX (detG1 X) q = 0)).resolve_left (by positivity)
      rcases integrate_AB_of_pT_xiX_zero ht hx htC hxNE hAC hβC (fun t ht' x hx' ↦ by
        rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
        have hp : (t, x, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm₀⟩
        rw [← (hForm _ hp).2.2.2, (hQ _ hp).2.1]) with ⟨a₁, c₁, c₂, hAB⟩
      rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIH' hε hSym
        hG0 hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
      rcases integrate_etaU_const_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hηuC (cx := 0)
        (cu := (p - 2) / (2 * (p - 1)) * a₁) (fun q hq ↦ (hUB q hq).2)
        (fun q hq ↦ by rw [(hUB q hq).1, (hAB q.1 hq.1).2.1]) (fun q hq ↦ (hInd q hq).2) with
        ⟨φ, hφC, hφEq⟩
      exact isPowerHBasis_iff.mpr (classify_power_branch (G := genXa4 p) (sf := p) (c₁ := c₁)
        (c₂ := c₂)
        (c₄ := a₁ / (2 * (p - 1))) (d₀ := d₀) (a₁ := 2 * (p - 1)) (b₁ := 0) (cx := 0) (cu := p - 2)
        ht hf htC hfC htNE hfNE hIfPos hφC hf2 (isGenuinelyCoupled_iff.mp hCoupled).2 hp0
        (fun q hq ↦ ⟨by rw [(hForm q hq).1, (hAB q.1 hq.1).1]; field_simp,
          by rw [(hForm q hq).2.1, (hAB q.1 hq.1).2.1, (hAB q.1 hq.1).2.2]; field_simp; ring,
          by rw [(hφEq q hq).1]; field_simp; ring, (hd₀ q hq).2⟩)
        (fun γ q ↦ ⟨by simp only [genXa4_ξt], by simp only [genXa4_ξx]; ring,
          by simp only [genXa4_ηu]; ring, by simp only [genXa4_ηm]⟩)
        (fun t ht' m hm ↦ by
          rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩
          have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
          have h := (hQ _ hp).2.2; rw [(hφEq _ hp).2, (hAB t ht').2.1, (hd₀ _ hp).2] at h
          have hcoef : p * (a₁ / (2 * (p - 1))) = p / (2 * (p - 1)) * a₁ := by ring
          rw [hcoef]; dsimp only at h; linarith))

/-- Exact necessity for an exponential Hamiltonian `H(z) = exp(k z) / k + h₂ z²` (`k ≠ 0`):
if `h₂ ≠ 0`, only basic/log symmetries exist; if `h₂ = 0`, Theorem 4.1(b) holds verbatim. -/
theorem classify_symmetries_exp_H {ε k h₂ : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hIfPos : If ⊆ Set.Ioi 0) (hε : 0 < ε) (hk : k ≠ 0)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hH_eq : ∀ z ∈ I_H, H z = Real.exp (k * z) / k + h₂ * z ^ 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (h₂ ≠ 0 → IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (h₂ = 0 → IsExpHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f k X) := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  rcases reduced_setup_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    ⟨z₀, hz₀, by rw [(derivs_exp_H hk hIH hH_eq hz₀).2.2.1]
                 exact mul_ne_zero (pow_ne_zero 2 hk) (ne_of_gt (Real.exp_pos _))⟩ hSym with
    ⟨A, β, hAC, hβC, hηuC, hG0, hInd, hForm, hIID, hEqs⟩
  have hUB : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pU X.ηu q = 1 / 2 * deriv A q.1 ∧ pX X.ηu q = -(1 / (2 * k)) * deriv A q.1 := fun q hq ↦ by
    rcases affine_eq_zero (k * (pU X.ηu q - 1 / 2 * deriv A q.1))
        (k * pX X.ηu q + 2 * pU X.ηu q - 1 / 2 * deriv A q.1) hIH hIH' (fun z hz ↦ by
      have hO := (hEqs q hq z hz).2.2.2.2; rcases derivs_exp_H hk hIH hH_eq hz with ⟨_, _, d3, d4⟩
      rw [d3, d4, (hForm q hq).2.2.1] at hO
      exact (mul_eq_zero.mp (by linear_combination hO : (k ^ 2 * Real.exp (k * z)) *
        (k * (pU X.ηu q - 1 / 2 * deriv A q.1) * z +
          (k * pX X.ηu q + 2 * pU X.ηu q - 1 / 2 * deriv A q.1)) = 0)).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hk) (ne_of_gt (Real.exp_pos _)))) with ⟨h1, h2⟩
    have hU : pU X.ηu q = 1 / 2 * deriv A q.1 := by linarith [(mul_eq_zero.mp h1).resolve_left hk]
    rw [hU] at h2; exact ⟨hU, by field_simp; linarith⟩
  have hXXu := pX_zero_of_t_only (φ := fun t ↦ -(1 / (2 * k)) * deriv A t) hx
    (fun q hq ↦ (hUB q hq).2)
  have hXUu := pX_zero_of_t_only (φ := fun t ↦ 1 / 2 * deriv A t) hx (fun q hq ↦ (hUB q hq).1)
  have hUUu := pU_zero_of_t_only (φ := fun t ↦ 1 / 2 * deriv A t) hu (fun q hq ↦ (hUB q hq).1)
  have hQ : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, (h₂ / 2 * deriv A q.1) = 0 ∧
      pT X.ξx q - h₂ / k * deriv A q.1 = 0 ∧
      -pT X.ηu q - (1 / 2 * deriv A q.1) * f q.2.2.2 - deriv f q.2.2.2 * X.ηm q = 0 := fun q hq ↦ by
    refine quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ ?_
    have h3 := (hEqs q hq z hz).2.2.1; rcases derivs_exp_H hk hIH hH_eq hz with ⟨d1, _, _, _⟩
    rw [hH_eq z hz, d1, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2, hXXu q hq, hXUu q hq,
      hUUu q hq] at h3
    have hcancel : (deriv A q.1 - 1 / 2 * deriv A q.1) * (Real.exp (k * z) / k) +
        Real.exp (k * z) * (-(1 / (2 * k)) * deriv A q.1) = 0 := by field_simp; ring
    have hlin : (2 * h₂ * z) * (-(1 / (2 * k)) * deriv A q.1) = -(h₂ / k * deriv A q.1) * z := by
      field_simp
    linear_combination h3 - hcancel - hlin
  refine ⟨fun hh2 ↦ classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
      hIH' hε hH hf2 hCoupled hSym fun q hq ↦ ?_, fun hh2 ↦ ?_⟩
  · have hA'0 : deriv A q.1 = 0 := by
      have := (hQ q hq).1; exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hh2 two_ne_zero)
    exact ⟨by rw [(hForm q hq).2.2.1, hA'0], by rw [(hUB q hq).1, hA'0]; ring,
      by rw [(hUB q hq).2, hA'0]; ring, hG0 q hq⟩
  · have hUG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) q = 0 := fun q hq ↦ by
      have h := hIID q hq z₀ hz₀; rcases derivs_exp_H hk hIH hH_eq hz₀ with ⟨_, d2, d3, _⟩
      rw [d2, d3, hh2, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2] at h
      have hcancel : k * Real.exp (k * z₀) * (1 / 2 * deriv A q.1) +
          k ^ 2 * Real.exp (k * z₀) * (-(1 / (2 * k)) * deriv A q.1) = 0 := by field_simp; ring
      exact (mul_eq_zero.mp (by linear_combination h - hcancel :
        2 * ε * pU (detG1 X) q = 0)).resolve_left (by positivity)
    have hpT0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT X.ξx q = 0 := fun q hq ↦ by
      have := (hQ q hq).2.1; rw [hh2, zero_div, zero_mul, sub_zero] at this; exact this
    have hXG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) q = 0 := fun q hq ↦ by
      have h := (hEqs q hq z₀ hz₀).2.1; rcases derivs_exp_H hk hIH hH_eq hz₀ with ⟨d1, d2, _, _⟩
      rw [d1, d2, hh2, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2, hpT0 q hq, hUG1 q hq] at h
      have hcancel : 1 / 2 * deriv A q.1 * Real.exp (k * z₀) +
          k * Real.exp (k * z₀) * (-(1 / (2 * k)) * deriv A q.1) = 0 := by field_simp; ring
      exact (mul_eq_zero.mp (by linear_combination -h - hcancel :
        2 * ε * pX (detG1 X) q = 0)).resolve_left (by positivity)
    rcases integrate_AB_of_pT_xiX_zero ht hx htC hxNE hAC hβC (fun t ht' x hx' ↦ by
      rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
      have hp : (t, x, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm₀⟩
      rw [← (hForm _ hp).2.2.2, hpT0 _ hp]) with ⟨a₁, c₁, c₂, hAB⟩
    rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIH' hε hSym
      hG0 hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
    rcases integrate_etaU_const_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hηuC
      (cx := -(1 / (2 * k)) * a₁) (cu := 1 / 2 * a₁)
      (fun q hq ↦ by rw [(hUB q hq).2, (hAB q.1 hq.1).2.1])
      (fun q hq ↦ by rw [(hUB q hq).1, (hAB q.1 hq.1).2.1]) (fun q hq ↦ (hInd q hq).2) with
      ⟨φ, hφC, hφEq⟩
    rcases classify_power_branch (G := genXb4 k) (sf := 1) (c₁ := c₁) (c₂ := c₂) (c₄ := a₁ / 2)
      (d₀ := d₀) (a₁ := 2) (b₁ := 0) (cx := -(1 / k)) (cu := 1) ht hf htC hfC htNE hfNE hIfPos
      hφC hf2 (isGenuinelyCoupled_iff.mp hCoupled).2 one_ne_zero
      (fun q hq ↦ ⟨by rw [(hForm q hq).1, (hAB q.1 hq.1).1]; ring,
        by rw [(hForm q hq).2.1, (hAB q.1 hq.1).2.1, (hAB q.1 hq.1).2.2]; ring,
        by rw [(hφEq q hq).1]; field_simp, (hd₀ q hq).2⟩)
      (fun γ q ↦ ⟨by simp only [genXb4_ξt], by simp only [genXb4_ξx]; ring,
        by simp only [genXb4_ηu]; ring, by simp only [genXb4_ηm]⟩)
      (fun t ht' m hm ↦ by
        rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩
        have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
        have h := (hQ _ hp).2.2; rw [(hφEq _ hp).2, (hAB t ht').2.1, (hd₀ _ hp).2] at h
        linarith) with
      hB | ⟨α, γ, c₀, c₁', c₂', c₃, c₄', hα, hγ, hfeq, hEq⟩
    · exact isExpHBasis_iff.mpr (Or.inl hB)
    · exact isExpHBasis_iff.mpr (Or.inr ⟨α, γ, c₀, c₁', c₂', c₃, c₄', hα, hγ, hfeq, by
        simpa only [neg_one_mul] using hEq⟩)


/-- Arbitrary-Hamiltonian classification dichotomy: for any `C^4` Hamiltonian `H` on a nonempty
open convex interval `I_H` and `C^2` coupling `f` satisfying `IsGenuinelyCoupled`, either `H`
belongs to one of the seven classified ODE families on some nonempty open convex subinterval
`J ⊆ I_H`, or every admitted Lie point symmetry lies in `IsBasicOrLogSymmetry`. -/
theorem theorem_symmetries_dichotomy {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHConv : Convex ℝ I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If) :
    (∃ J ⊆ I_H, IsOpen J ∧ Convex ℝ J ∧ J.Nonempty ∧ IsClassifiedHamiltonian H J) ∨
    (∀ X : PointGenerator, IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) := by
  by_cases hGen : IsGenericHamiltonian H I_H
  · exact Or.inr fun X hSym ↦ classify_symmetries_generic_H ht hx hu hf htC hxC huC hfC
      htNE hxNE huNE hfNE hIH hIHConv hIHNE hε hH hf2 hCoupled hGen hSym
  · left
    simp only [isGenericHamiltonian_iff, not_forall, not_not] at hGen
    rcases hGen with ⟨J, hJI, hJOpen, hJConv, hJNE, hClass⟩
    exact ⟨J, hJI, hJOpen, hJConv, hJNE, hClass⟩

end

end Papers.arxiv_2305_06871
