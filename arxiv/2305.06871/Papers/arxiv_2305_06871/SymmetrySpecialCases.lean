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
public import Papers.arxiv_2305_06871.SymmetryClassification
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
# Lie Point Symmetry Classification: Quadratic and Logarithmic Hamiltonians & Master Theorem

Completes the exact necessity classification of Lie point symmetries for the 1D state-independent
second-order Mean Field Games (MFG) system on the remaining canonical Hamiltonians—quadratic
`H(z) = z² / 2` (Theorem 4.1(c) and Table 1, including the Cole–Hopf elimination under genuine
coupling and the power-coupling `f(m) = α m^γ` subcase), logarithmic `H(z) = ln z + h₂ z²`,
entropic `H(z) = z ln z + h₂ z²`, and superquadratic-logarithmic `H(z) = z² ln z + h₂ z²`—and
assembles the master classification theorem (`theorem_symmetries_complete`).

## Main declarations

- `classify_symmetries_quadratic_H`: exact necessity for `H(z) = z² / 2` covering all four
  Table 1 subcases (Galilean boost `X^c`, logarithmic coupling `X_f`, power coupling `X_4^a|_{p=2}`,
  and quadratic coupling `{X_4^c, X_5^c}`).
- `classify_symmetries_log_H`: exact necessity for `H(z) = ln z + h₂ z²` (repaired 4- or 5-dim
  algebra with `X_{ln}` when `h₂ = 0`).
- `classify_symmetries_zlog_H`: exact necessity for `H(z) = z ln z + h₂ z²` (repaired `X_{z ln z}`
  branch for power coupling when `h₂ = 0`).
- `classify_symmetries_z2log_H`: exact necessity for `H(z) = z² ln z + h₂ z²` (no extra
  symmetries beyond the basic/log algebra).
- `theorem_symmetries_complete`: master theorem uniting exact necessity across all canonical
  reduced Hamiltonians.

## Source correspondence

Corresponds to Section 4, Theorem 4.1(c) (`\label{theorem-symmetries}`, equations
`\label{special_5a}`–`\label{special_5b}`), Table 1, and Appendix B of Roman Kozlov, *Conservation
laws of mean field games equations* (`arXiv:2305.06871v1`,
`main.tex`),
together with the repaired logarithmic Hamiltonian branches and quadratic-Hamiltonian
power-coupling branch documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Cole–Hopf Elimination Helpers for the Quadratic Hamiltonian -/

private lemma pU_comm_scale {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} {c : ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hg : ContDiffOn ℝ 3 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hScale : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = c * g p) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pU (pU g) p = c * pU g p ∧
      pU (pT g) p = c * pT g p ∧
      pU (pX g) p = c * pX g p ∧
      pU (pX (pX g)) p = c * pX (pX g) p := by
  have hΩ := box_open ht hx hu hf
  have hX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (pX g) p = c * pX g p := fun ⟨t, x, u, m⟩ hp ↦ by
    rw [← pX_pU_comm ((hg.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp)),
      pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ hScale (t, x', u, m)
        ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩, deriv_const_mul_field, ← pX_apply]
  refine fun ⟨t, x, u, m⟩ hp ↦ ⟨?_, ?_, hX _ hp, ?_⟩
  · rw [pU_apply, deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ hScale (t, x, u', m)
      ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩, deriv_const_mul_field, ← pU_apply]
  · rw [← pT_pU_comm ((hg.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp)),
      pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ hScale (t', x, u, m)
        ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩, deriv_const_mul_field, ← pT_apply]
  · rw [← pX_pU_comm (contDiffAt_pX (m := 2) (hg.contDiffAt (hΩ.mem_nhds hp))),
      pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ hX (t, x', u, m)
        ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩, deriv_const_mul_field, ← pX_apply]

private lemma indep_m_derivs {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hfC : Convex ℝ If)
    (hg : ContDiffOn ℝ 3 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g p = 0) :
    ∀ {t x u m₁ m₂ : ℝ}, t ∈ It → x ∈ Ix → u ∈ Iu → m₁ ∈ If → m₂ ∈ If →
      pT g (t, x, u, m₁) = pT g (t, x, u, m₂) ∧
      pU g (t, x, u, m₁) = pU g (t, x, u, m₂) ∧
      pX (pX g) (t, x, u, m₁) = pX (pX g) (t, x, u, m₂) := by
  have hEq : ∀ {t x u m₁ m₂}, t ∈ It → x ∈ Ix → u ∈ Iu → m₁ ∈ If → m₂ ∈ If →
      g (t, x, u, m₁) = g (t, x, u, m₂) :=
    fun ht' hx' hu' hm1 hm2 ↦ slice_m_const ht hx hu hf hfC (hg.of_le (by norm_num)) hM
      ht' hx' hu' hm1 hm2
  have hX : ∀ {t x u m₁ m₂}, t ∈ It → x ∈ Ix → u ∈ Iu → m₁ ∈ If → m₂ ∈ If →
      pX g (t, x, u, m₁) = pX g (t, x, u, m₂) := fun ht' hx' hu' hm1 hm2 ↦ by
    rw [pX_apply, pX_apply]; exact deriv_eq_on hx hx' fun x' hx'' ↦ hEq ht' hx'' hu' hm1 hm2
  intro t x u m₁ m₂ ht' hx' hu' hm1 hm2
  refine ⟨?_, ?_, ?_⟩
  · rw [pT_apply, pT_apply]; exact deriv_eq_on ht ht' fun t' ht'' ↦ hEq ht'' hx' hu' hm1 hm2
  · rw [pU_apply, pU_apply]; exact deriv_eq_on hu hu' fun u' hu'' ↦ hEq ht' hx' hu'' hm1 hm2
  · rw [pX_apply, pX_apply]; exact deriv_eq_on hx hx' fun x' hx'' ↦ hX ht' hx'' hu' hm1 hm2

private lemma exists_quad_of_deriv_affine {g : ℝ → ℝ} {I : Set ℝ} {a b : ℝ} (hI : IsOpen I)
    (hIC : Convex ℝ I) (hg : ContDiffOn ℝ 1 g I) (hd : ∀ t ∈ I, deriv g t = 2 * a * t + b) :
    ∃ c : ℝ, ∀ t ∈ I, g t = a * t ^ 2 + b * t + c := by
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ g t - a * t ^ 2 - b * t) I :=
    ((hg.differentiableOn (by norm_num)).sub
      (((differentiable_pow 2).const_mul a).differentiableOn)).sub
      (((differentiable_id).const_mul b).differentiableOn)
  have h0 : I.EqOn (deriv (fun t : ℝ ↦ g t - a * t ^ 2 - b * t)) 0 := fun t ht ↦
    ((((contDiffOn_hasDerivAt hI hg (by norm_num) ht).sub
      ((hasDerivAt_pow 2 t).const_mul a)).sub ((hasDerivAt_id t).const_mul b))).deriv.trans
      (by change deriv g t - a * (↑(2 : ℕ) * t ^ (2 - 1)) - b * 1 = 0
          rw [hd t ht]; norm_num; ring)
  rcases hI.exists_is_const_of_deriv_eq_zero hIC.isPreconnected hdiff h0 with ⟨c, hc⟩
  exact ⟨c, fun t ht ↦ by linarith [hc t ht]⟩

/-! ### Quadratic Hamiltonian Classification (Theorem 4.1(c) and Table 1) -/

/-- Exact necessity for the quadratic Hamiltonian `H(z) = z² / 2` (Theorem 4.1(c) and Table 1):
under genuine coupling (`f' ≠ 0`), the Cole–Hopf modes vanish (`∂_u η_u = 0`, `G₀ = 0`), leaving
the exact four Table 1 subcases (Galilean boost `X^c`, logarithmic coupling `X_f`, power coupling
`X_4^a|_{p=2}` for `γ ≠ 2`, and quadratic coupling `{X_4^c, X_5^c}`). -/
theorem classify_symmetries_quadratic_H {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIfPos : If ⊆ Set.Ioi 0) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If) (hH_eq : ∀ z ∈ I_H, H z = z ^ 2 / 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    IsQuadraticHBasis ε (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  have hΩ := box_open ht hx hu hf; have hε0 : ε ≠ 0 := ne_of_gt hε
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH hSym with
    ⟨A, β, _, _, _, hAC, hβC, _, _, _, hForm, hEqs⟩
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hSym
  rcases detEq_detG_props ht hx hu hf hfC hfNE hIH hIH' hε hSym with ⟨hG1C, hG0C, hGProps⟩
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIH' hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηuC, _⟩
  rcases (isGenuinelyCoupled_iff.mp hCoupled).2 with ⟨mStar, hmStar, hmStar'⟩
  -- Step 1: Collect polynomial coefficients in `z` from (I), (II'), (III), (IV)
  have hI_scale : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG0 X) p = -(1 / (2 * ε)) * detG0 X p :=
    fun p hp ↦ by
      have h := (hEqs p hp z₀ hz₀).1; rw [(derivs_quad_H hIH hH_eq hz₀).2.1] at h
      field_simp; linarith
  have hII'_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηu p = -(2 * ε) * pU (detG1 X) p :=
    fun p hp ↦ by
      have h := hIID p hp z₀ hz₀; rcases derivs_quad_H hIH hH_eq hz₀ with ⟨_, d2, d3⟩
      rw [d2, d3] at h; linarith
  have hIII_all : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      (-ε * pU (pU X.ηu) p + 1 / 2 * pU X.ηu p) = 0 ∧
      (pT X.ξx p - 2 * ε * pX (pU X.ηu) p + pX X.ηu p) = 0 ∧
      (-pT X.ηu p - ε * pX (pX X.ηu) p - (pT X.ξt p - pU X.ηu p) * f p.2.2.2 -
        deriv f p.2.2.2 * X.ηm p) = 0 := fun p hp ↦
    quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ by
      have h := (hEqs p hp z hz).2.2.1; rw [hH_eq z hz, (derivs_quad_H hIH hH_eq hz).1] at h
      linarith
  have hIV0 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pT X.ηm p - ε * pX (pX X.ηm) p - pU X.ηm p * f p.2.2.2 - p.2.2.2 * pX (pX X.ηu) p = 0 :=
    fun p hp ↦ (quad_eq_zero (-ε * pU (pU X.ηm) p - 1 / 2 * pU X.ηm p - p.2.2.2 * pU (pU X.ηu) p)
      (-2 * ε * pX (pU X.ηm) p - pX X.ηm p - 2 * p.2.2.2 * pX (pU X.ηu) p)
      (pT X.ηm p - ε * pX (pX X.ηm) p - pU X.ηm p * f p.2.2.2 - p.2.2.2 * pX (pX X.ηu) p)
      hIH hIH' fun z hz ↦ by
        have h := (hEqs p hp z hz).2.2.2.1
        rcases derivs_quad_H hIH hH_eq hz with ⟨d1, d2, _⟩
        rw [hH_eq z hz, d1, d2] at h; linarith).2.2
  -- Step 2: Eliminate Cole–Hopf modes `pU (detG1 X)` and `detG0 X` using `f' ≠ 0`
  set P : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ pT (detG1 X) p - ε * pX (pX (detG1 X)) p - pX (pX X.ηu) p
  set Q : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ pT (detG0 X) p - ε * pX (pX (detG0 X)) p
  set R : ℝ × ℝ × ℝ × ℝ → ℝ := pU (detG1 X)
  set S : ℝ × ℝ × ℝ × ℝ → ℝ := pU (detG0 X)
  have hF : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      P p * p.2.2.2 + Q p - R p * p.2.2.2 * f p.2.2.2 - S p * f p.2.2.2 = 0 :=
    fun ⟨t, x, u, m⟩ hp ↦ by
      have hDG1 := (hG1C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      have hDG0 := (hG0C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      have hTηm : pT X.ηm (t, x, u, m) =
          pT (detG1 X) (t, x, u, m) * m + pT (detG0 X) (t, x, u, m) := by
        rw [pT_apply, pT_apply, pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦
          (hGProps (t', x, u, m) ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩).2.2]
        exact (((diffAt_t4 hDG1).hasDerivAt.mul_const m).add (diffAt_t4 hDG0).hasDerivAt).deriv
      have hUηm : pU X.ηm (t, x, u, m) =
          pU (detG1 X) (t, x, u, m) * m + pU (detG0 X) (t, x, u, m) := by
        rw [pU_apply, pU_apply, pU_apply, deriv_eq_on hu hp.2.2.1 fun u' hu' ↦
          (hGProps (t, x, u', m) ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩).2.2]
        exact (((diffAt_u4 hDG1).hasDerivAt.mul_const m).add (diffAt_u4 hDG0).hasDerivAt).deriv
      have hXηm : ∀ x' ∈ Ix, pX X.ηm (t, x', u, m) =
          pX (detG1 X) (t, x', u, m) * m + pX (detG0 X) (t, x', u, m) := fun x' hx' ↦ by
        have hp' : (t, x', u, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩
        have hDG1' := (hG1C.contDiffAt (hΩ.mem_nhds hp')).differentiableAt (by simp)
        have hDG0' := (hG0C.contDiffAt (hΩ.mem_nhds hp')).differentiableAt (by simp)
        rw [pX_apply, pX_apply, pX_apply, deriv_eq_on hx hx' fun x'' hx'' ↦
          (hGProps (t, x'', u, m) ⟨hp.1, hx'', hp.2.2.1, hp.2.2.2⟩).2.2]
        exact (((diffAt_x4 hDG1').hasDerivAt.mul_const m).add (diffAt_x4 hDG0').hasDerivAt).deriv
      have hXXηm : pX (pX X.ηm) (t, x, u, m) =
          pX (pX (detG1 X)) (t, x, u, m) * m + pX (pX (detG0 X)) (t, x, u, m) := by
        have hDX1 := (contDiffAt_pX (m := 2) (hG1C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt
          (by simp)
        have hDX0 := (contDiffAt_pX (m := 2) (hG0C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt
          (by simp)
        rw [pX_apply, pX_apply, pX_apply, deriv_eq_on hx hp.2.1 hXηm]
        exact (((diffAt_x4 hDX1).hasDerivAt.mul_const m).add (diffAt_x4 hDX0).hasDerivAt).deriv
      have h4 := hIV0 (t, x, u, m) hp
      rw [hTηm, hXXηm, hUηm] at h4; dsimp only [P, Q, R, S]; linarith
  have hG0_sc := pU_comm_scale ht hx hu hf hG0C hI_scale
  have hpU_Q : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU Q p = -(1 / (2 * ε)) * Q p :=
    fun ⟨t, x, u, m⟩ hp ↦ by
      have hD1 := diffAt_u4 ((contDiffAt_pT (m := 2)
        (hG0C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))
      have hD2 := diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
        (hG0C.contDiffAt (hΩ.mem_nhds hp)))).differentiableAt (by simp))
      rw [pU_apply]; dsimp only [Q]
      exact (hD1.hasDerivAt.sub (hD2.hasDerivAt.const_mul ε)).deriv.trans
        (by rw [← pU_apply, ← pU_apply, (hG0_sc _ hp).2.1, (hG0_sc _ hp).2.2.2]; ring)
  have hpU_R : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU R p = 1 / (2 * ε) * R p := fun ⟨t, x, u, m⟩ hp ↦ by
    have hUU : pU (pU X.ηu) (t, x, u, m) = -(2 * ε) * pU R (t, x, u, m) := by
      rw [pU_apply, deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ hII'_eq (t, x, u', m)
        ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩, deriv_const_mul_field, ← pU_apply]
    have h2 := (hIII_all (t, x, u, m) hp).1
    rw [hUU, hII'_eq (t, x, u, m) hp] at h2; dsimp only [R] at h2 ⊢
    have hmul : ε * (2 * ε * pU (pU (detG1 X)) (t, x, u, m) - pU (detG1 X) (t, x, u, m)) = 0 := by
      linarith
    have hlin := (mul_eq_zero.mp hmul).resolve_left hε0
    field_simp; linarith
  have hpU_F : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pU P p * p.2.2.2 + pU Q p - pU R p * p.2.2.2 * f p.2.2.2 - pU S p * f p.2.2.2 = 0 :=
    fun ⟨t, x, u, m⟩ hp ↦ by
      have hDP : DifferentiableAt ℝ (fun u' ↦ P (t, x, u', m)) u :=
        ((diffAt_u4 ((contDiffAt_pT (m := 2)
            (hG1C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))).sub
          ((diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
            (hG1C.contDiffAt (hΩ.mem_nhds hp)))).differentiableAt (by simp))).const_mul ε)).sub
          (diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
            (hηuC.contDiffAt (hΩ.mem_nhds hp)))).differentiableAt (by simp)))
      have hDQ : DifferentiableAt ℝ (fun u' ↦ Q (t, x, u', m)) u :=
        (diffAt_u4 ((contDiffAt_pT (m := 2)
            (hG0C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))).sub
          ((diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
            (hG0C.contDiffAt (hΩ.mem_nhds hp)))).differentiableAt (by simp))).const_mul ε)
      have hDR : DifferentiableAt ℝ (fun u' ↦ R (t, x, u', m)) u :=
        diffAt_u4 ((contDiffAt_pU (m := 2)
          (hG1C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))
      have hDS : DifferentiableAt ℝ (fun u' ↦ S (t, x, u', m)) u :=
        diffAt_u4 ((contDiffAt_pU (m := 2)
          (hG0C.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))
      have hd := ((((hDP.hasDerivAt.mul_const m).add hDQ.hasDerivAt).sub
        ((hDR.hasDerivAt.mul_const m).mul_const (f m))).sub (hDS.hasDerivAt.mul_const (f m))).deriv
      have h0 : deriv (fun u' ↦ P (t, x, u', m) * m + Q (t, x, u', m) -
          R (t, x, u', m) * m * f m - S (t, x, u', m) * f m) u = 0 := by
        rw [deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ hF (t, x, u', m) ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩,
          deriv_const]
      rw [← pU_apply, ← pU_apply, ← pU_apply, ← pU_apply] at hd; linarith [hd.symm.trans h0]
  have hP_m : ∀ {t x u m₁ m₂}, t ∈ It → x ∈ Ix → u ∈ Iu → m₁ ∈ If → m₂ ∈ If →
      P (t, x, u, m₁) = P (t, x, u, m₂) := fun ht' hx' hu' hm1 hm2 ↦ by
    have h1 := indep_m_derivs ht hx hu hf hfC hG1C (fun q hq ↦ (hGProps q hq).1) ht' hx' hu' hm1 hm2
    have h2 := indep_m_derivs ht hx hu hf hfC hηuC (fun q hq ↦ (hInd q hq).2) ht' hx' hu' hm1 hm2
    dsimp only [P]; rw [h1.1, h1.2.2, h2.2.2]
  have hR_zero : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, R p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hAll : ∀ y ∈ If, (P (t, x, u, m) + 2 * ε * pU P (t, x, u, m)) -
        2 * R (t, x, u, m) * f y = 0 := fun y hy ↦ by
      have hp' : (t, x, u, y) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hp.2.1, hp.2.2.1, hy⟩
      have h1 := hF _ hp'; have h2 := hpU_F _ hp'
      rw [hpU_Q _ hp', hpU_R _ hp', (hG0_sc _ hp').1] at h2
      have hComb : y * (P (t, x, u, y) + 2 * ε * pU P (t, x, u, y) -
          2 * R (t, x, u, y) * f y) = 0 := by
        have hQ2 : 2 * ε * (-(1 / (2 * ε)) * Q (t, x, u, y)) = -Q (t, x, u, y) := by field_simp
        have hR2 : 2 * ε * (1 / (2 * ε) * R (t, x, u, y)) = R (t, x, u, y) := by field_simp
        have hS2 : 2 * ε * (-(1 / (2 * ε)) * S (t, x, u, y)) = -S (t, x, u, y) := by field_simp
        linear_combination h1 + 2 * ε * h2 - hQ2 + y * f y * hR2 + f y * hS2
      have hEq0 := (mul_eq_zero.mp hComb).resolve_left (ne_of_gt (hIfPos hy))
      have hpP : pU P (t, x, u, y) = pU P (t, x, u, m) := by
        rw [pU_apply, pU_apply]
        exact deriv_eq_on hu hp.2.2.1 fun u' hu' ↦ hP_m hp.1 hp.2.1 hu' hy hp.2.2.2
      have hReq : R (t, x, u, y) = R (t, x, u, m) :=
        (indep_m_derivs ht hx hu hf hfC hG1C (fun q hq ↦ (hGProps q hq).1)
          hp.1 hp.2.1 hp.2.2.1 hy hp.2.2.2).2.1
      rw [hP_m hp.1 hp.2.1 hp.2.2.1 hy hp.2.2.2, hpP, hReq] at hEq0; exact hEq0
    have hd := (((contDiffOn_hasDerivAt hf hf2 (by norm_num) hmStar).const_mul
      (2 * R (t, x, u, m))).const_sub (P (t, x, u, m) + 2 * ε * pU P (t, x, u, m))).deriv
    have h0 : deriv (fun y ↦ (P (t, x, u, m) + 2 * ε * pU P (t, x, u, m)) -
        2 * R (t, x, u, m) * f y) mStar = 0 := by rw [deriv_eq_on hf hmStar hAll, deriv_const]
    have hmul : -2 * R (t, x, u, m) * deriv f mStar = 0 := by linarith [hd.symm.trans h0]
    linarith [(mul_eq_zero.mp hmul).resolve_right hmStar']
  have hUηu_zero : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηu p = 0 := fun p hp ↦ by
    rw [hII'_eq p hp, hR_zero p hp, mul_zero]
  have hG0_zero : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG0 X p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hG1_sc := pU_comm_scale ht hx hu hf hG1C (c := 0) (fun q hq ↦ by
      rw [zero_mul]; exact hR_zero q hq)
    have hηu_sc := pU_comm_scale ht hx hu hf hηuC (c := 0) (fun q hq ↦ by
      rw [zero_mul]; exact hUηu_zero q hq)
    have hpU_P : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU P q = 0 := fun q hq ↦ by
      have hD1 := diffAt_u4 ((contDiffAt_pT (m := 2)
        (hG1C.contDiffAt (hΩ.mem_nhds hq))).differentiableAt (by simp))
      have hD2 := diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
        (hG1C.contDiffAt (hΩ.mem_nhds hq)))).differentiableAt (by simp))
      have hD3 := diffAt_u4 ((contDiffAt_pX (m := 1) (contDiffAt_pX (m := 2)
        (hηuC.contDiffAt (hΩ.mem_nhds hq)))).differentiableAt (by simp))
      rw [pU_apply]; dsimp only [P]
      exact ((hD1.hasDerivAt.sub (hD2.hasDerivAt.const_mul ε)).sub hD3.hasDerivAt).deriv.trans
        (by
          rw [← pU_apply, ← pU_apply, ← pU_apply,
            (hG1_sc q hq).2.1, (hG1_sc q hq).2.2.2, (hηu_sc q hq).2.2.2]; ring)
    have hAll : ∀ y ∈ If, -Q (t, x, u, m) + S (t, x, u, m) * f y = 0 := fun y hy ↦ by
      have hp' : (t, x, u, y) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨hp.1, hp.2.1, hp.2.2.1, hy⟩
      have h2 := hpU_F _ hp'
      rw [hpU_P _ hp', hpU_Q _ hp', hpU_R _ hp', hR_zero _ hp', (hG0_sc _ hp').1] at h2
      have hQ0 := indep_m_derivs ht hx hu hf hfC hG0C (fun q hq ↦ (hGProps q hq).2.1)
        hp.1 hp.2.1 hp.2.2.1 hy hp.2.2.2
      have hQeq : Q (t, x, u, y) = Q (t, x, u, m) := by dsimp only [Q]; rw [hQ0.1, hQ0.2.2]
      rw [hQeq, hQ0.2.1] at h2
      have hmul : 2 * ε * (-(1 / (2 * ε)) * Q (t, x, u, m) -
          -(1 / (2 * ε)) * S (t, x, u, m) * f y) = -Q (t, x, u, m) + S (t, x, u, m) * f y := by
        field_simp; ring
      linear_combination -hmul + 2 * ε * h2
    have hd := (((contDiffOn_hasDerivAt hf hf2 (by norm_num) hmStar).const_mul
      (S (t, x, u, m))).const_add (-Q (t, x, u, m))).deriv
    have h0 : deriv (fun y ↦ -Q (t, x, u, m) + S (t, x, u, m) * f y) mStar = 0 := by
      rw [deriv_eq_on hf hmStar hAll, deriv_const]
    have hS0 : S (t, x, u, m) = 0 := (mul_eq_zero.mp (hd.symm.trans h0)).resolve_right hmStar'
    have hI := hI_scale (t, x, u, m) hp
    change S (t, x, u, m) = -(1 / (2 * ε)) * detG0 X (t, x, u, m) at hI
    rw [hS0] at hI; field_simp at hI; linarith
  -- Step 3: Integrate `G₁` and `ηu`
  have hXUu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (pU X.ηu) p = 0 :=
    pX_zero_of_t_only (φ := fun _ ↦ 0) hx hUηu_zero
  have hXηu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pX X.ηu p = -(1 / 2) * deriv (deriv A) p.1 * p.2.1 - deriv β p.1 := fun p hp ↦ by
    have h := (hIII_all p hp).2.1; rw [hXUu p hp, (hForm p hp).2.2.2.1] at h; linarith
  have hXXηu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (pX X.ηu) p = -(1 / 2) * deriv (deriv A) p.1 :=
    fun ⟨t, x, u, m⟩ hp ↦ by
      rw [pX_apply, deriv_eq_on hx hp.2.1 fun x' hx' ↦ hXηu (t, x', u, m)
        ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩]
      exact (((hasDerivAt_id x).const_mul (-(1 / 2) * deriv (deriv A) t)).sub_const
        (deriv β t)).deriv.trans (by ring)
  have hXG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) p = 0 := fun p hp ↦ by
    have h := (hEqs p hp z₀ hz₀).2.1; rcases derivs_quad_H hIH hH_eq hz₀ with ⟨d1, d2, _⟩
    rw [d1, d2, hUηu_zero p hp, hR_zero p hp, hXηu p hp, (hForm p hp).2.2.2.1] at h
    exact (mul_eq_zero.mp (by linarith : 2 * ε * pX (detG1 X) p = 0)).resolve_left (by positivity)
  have hTG1 : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT (detG1 X) p = -(1 / 2) * deriv (deriv A) p.1 :=
    fun p hp ↦ by
      have h1 := hF p hp
      have hXXG1 : pX (pX (detG1 X)) p = 0 := pX_zero_of_t_only (φ := fun _ ↦ 0) hx hXG1 p hp
      have hQ0 : Q p = 0 := by
        have hTG0 : pT (detG0 X) p = 0 := by
          rw [pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ hG0_zero (t', p.2.1, p.2.2.1, p.2.2.2)
            ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩, deriv_const]
        have hXG0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG0 X) q = 0 := fun q hq ↦ by
          rw [pX_apply, deriv_eq_on hx hq.2.1 fun x' hx' ↦ hG0_zero (q.1, x', q.2.2.1, q.2.2.2)
            ⟨hq.1, hx', hq.2.2.1, hq.2.2.2⟩, deriv_const]
        dsimp only [Q]; rw [hTG0, pX_zero_of_t_only (φ := fun _ ↦ 0) hx hXG0 p hp]; ring
      have hS0 : S p = 0 := by rw [hI_scale p hp, hG0_zero p hp, mul_zero]
      rw [hQ0, hR_zero p hp, hS0] at h1
      have hP0 : P p = 0 := (mul_eq_zero.mp (by linarith : P p * p.2.2.2 = 0)).resolve_right
        (ne_of_gt (hIfPos hp.2.2.2))
      dsimp only [P] at hP0; rw [hXXG1, hXXηu p hp] at hP0; linarith
  have hA1C : ContDiffOn ℝ 2 (deriv A) It := hAC.deriv_of_isOpen (m := 2) ht (by norm_num)
  have hA2C : ContDiffOn ℝ 1 (deriv (deriv A)) It := hA1C.deriv_of_isOpen (m := 1) ht (by norm_num)
  have hβ1C : ContDiffOn ℝ 1 (deriv β) It := hβC.deriv_of_isOpen (m := 1) ht (by norm_num)
  set g1s : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ detG1 X q + (1 / 2) * deriv A q.1
  have hg1sC : ContDiffOn ℝ 1 g1s (It ×ˢ Ix ×ˢ Iu ×ˢ If) :=
    (hG1C.of_le (by norm_num)).add
      (contDiff_const.contDiffOn.mul ((hA1C.of_le (by norm_num)).comp
        (contDiff_fst.contDiffOn (s := It ×ˢ Ix ×ˢ Iu ×ˢ If)) fun q hq ↦ hq.1))
  rcases const_on_box ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hg1sC
      (fun ⟨t, x, u, m⟩ hp ↦ by
        have hD := (hG1C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
        rw [pT_apply]; dsimp only [g1s]
        exact ((diffAt_t4 hD).hasDerivAt.add
          ((contDiffOn_hasDerivAt ht hA1C (by norm_num) hp.1).const_mul (1 / 2))).deriv.trans
          (by rw [← pT_apply, hTG1 _ hp]; ring))
      (fun ⟨t, x, u, m⟩ hp ↦ by
        have hD := (hG1C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
        rw [pX_apply]; dsimp only [g1s]
        exact ((diffAt_x4 hD).hasDerivAt.add_const _).deriv.trans (by rw [← pX_apply, hXG1 _ hp]))
      (fun ⟨t, x, u, m⟩ hp ↦ by
        have hD := (hG1C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
        rw [pU_apply]; dsimp only [g1s]
        exact ((diffAt_u4 hD).hasDerivAt.add_const _).deriv.trans
          (by rw [← pU_apply]; exact hR_zero _ hp))
      (fun ⟨t, x, u, m⟩ hp ↦ by
        have hD := (hG1C.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
        rw [pM_apply]; dsimp only [g1s]
        exact ((diffAt_m4 hD).hasDerivAt.add_const _).deriv.trans
          (by rw [← pM_apply]; exact (hGProps _ hp).1)) with ⟨d₀, hd₀⟩
  have hηm_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ηm p = (-(1 / 2) * deriv A p.1 + d₀) * p.2.2.2 :=
    fun p hp ↦ by
      rw [(hGProps p hp).2.2, hG0_zero p hp, add_zero]
      have := hd₀ p hp; dsimp only [g1s] at this; linear_combination p.2.2.2 * this
  rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
  set huF : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun q ↦ X.ηu q + (1 / 4) * deriv (deriv A) q.1 * q.2.1 ^ 2 + deriv β q.1 * q.2.1
  have hhuC : ContDiffOn ℝ 1 huF (It ×ˢ Ix ×ˢ Iu ×ˢ If) :=
    ((hηuC.of_le (by norm_num)).add
      ((contDiff_const.contDiffOn.mul (hA2C.comp
        (contDiff_fst.contDiffOn (s := It ×ˢ Ix ×ˢ Iu ×ˢ If)) fun q hq ↦ hq.1)).mul
        ((contDiff_fst.comp contDiff_snd).pow 2).contDiffOn)).add
      ((hβ1C.comp (contDiff_fst.contDiffOn (s := It ×ˢ Ix ×ˢ Iu ×ˢ If)) fun q hq ↦ hq.1).mul
        (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hhuX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX huF p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hD := (hηuC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    rw [pX_apply]; dsimp only [huF]
    exact (((diffAt_x4 hD).hasDerivAt.add
      ((hasDerivAt_pow 2 x).const_mul ((1 / 4) * deriv (deriv A) t))).add
      ((hasDerivAt_id x).const_mul (deriv β t))).deriv.trans
      (by rw [← pX_apply, hXηu _ hp]; norm_num; ring)
  have hhuU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU huF p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hD := (hηuC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    rw [pU_apply]; dsimp only [huF]
    exact (((diffAt_u4 hD).hasDerivAt.add_const _).add_const _).deriv.trans
      (by rw [← pU_apply, hUηu_zero _ hp])
  have hhuM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM huF p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have hD := (hηuC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    rw [pM_apply]; dsimp only [huF]
    exact (((diffAt_m4 hD).hasDerivAt.add_const _).add_const _).deriv.trans
      (by rw [← pM_apply]; exact (hInd _ hp).2)
  set φ : ℝ → ℝ := fun t ↦ huF (t, x₀, u₀, m₀)
  have hφC : ContDiffOn ℝ 1 φ It := hhuC.comp (contDiff_id.prodMk (contDiff_const.prodMk
    (contDiff_const.prodMk contDiff_const))).contDiffOn fun t ht' ↦ ⟨ht', hx₀, hu₀, hm₀⟩
  have hηu_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      X.ηu p = -(1 / 4) * deriv (deriv A) p.1 * p.2.1 ^ 2 - deriv β p.1 * p.2.1 + φ p.1 :=
    fun p hp ↦ by
      have hc := (slice_m_const ht hx hu hf hfC hhuC hhuM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀).trans
        ((slice_u_const ht hx hu hf huC hhuC hhuU hp.1 hp.2.1 hp.2.2.1 hu₀ hm₀).trans
          (slice_x_const ht hx hu hf hxC hhuC hhuX hp.1 hp.2.1 hx₀ hu₀ hm₀))
      dsimp only [φ, huF] at hc ⊢; linarith
  have hpTηu : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pT X.ηu p = -(1 / 4) * deriv (deriv (deriv A)) p.1 * p.2.1 ^ 2 -
        deriv (deriv β) p.1 * p.2.1 + deriv φ p.1 := fun ⟨t, x, u, m⟩ hp ↦ by
    rw [pT_apply, deriv_eq_on ht hp.1 fun t' ht' ↦ hηu_eq (t', x, u, m)
      ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩]
    exact (((((contDiffOn_hasDerivAt ht hA2C (by norm_num) hp.1).const_mul (-(1 / 4))).mul_const
      (x ^ 2)).sub ((contDiffOn_hasDerivAt ht hβ1C (by norm_num) hp.1).mul_const x)).add
      (contDiffOn_hasDerivAt ht hφC (by norm_num) hp.1)).deriv
  -- Step 4: Separate `x` in (III) `z⁰` to determine `A(t)`, `β(t)`, and the coupling ODE
  have hSep : ∀ t ∈ It, ∀ m ∈ If,
      (1 / 4) * deriv (deriv (deriv A)) t = 0 ∧ deriv (deriv β) t = 0 ∧
      (-deriv φ t + (ε / 2) * deriv (deriv A) t - deriv A t * f m -
        (-(1 / 2) * deriv A t + d₀) * m * deriv f m) = 0 := fun t ht' m hm ↦
    quad_eq_zero _ _ _ hx ⟨x₀, hx₀⟩ fun x hx' ↦ by
      have hp : (t, x, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm⟩
      have h0 := (hIII_all _ hp).2.2
      rw [hpTηu _ hp, hXXηu _ hp, (hForm _ hp).2.2.1, hUηu_zero _ hp, hηm_eq _ hp] at h0
      linarith
  rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
      (hA2C.differentiableOn (by norm_num))
      (fun t ht' ↦ by change deriv (deriv (deriv A)) t = 0; linarith [(hSep t ht' m₀ hm₀).1]) with
    ⟨a₂', ha₂'⟩
  set a₂ := a₂' / 2
  have hA2_eq : ∀ t ∈ It, deriv (deriv A) t = 2 * a₂ := fun t ht' ↦ by
    rw [ha₂' t ht']; dsimp only [a₂]; ring
  rcases exists_affine_of_deriv_const ht htC (hA1C.of_le (by norm_num)) hA2_eq with ⟨a₁, hA1_eq⟩
  rcases exists_quad_of_deriv_affine ht htC (hAC.of_le (by norm_num)) hA1_eq with ⟨c₁, hA_eq⟩
  rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
      (hβ1C.differentiableOn (by norm_num))
      (fun t ht' ↦ (hSep t ht' m₀ hm₀).2.1) with ⟨cc, hβ1_eq⟩
  rcases exists_affine_of_deriv_const ht htC (hβC.of_le (by norm_num)) hβ1_eq with ⟨c₂, hβ_eq⟩
  have hODE : ∀ t ∈ It, ∀ m ∈ If,
      -deriv φ t + ε * a₂ - (2 * a₂ * t + a₁) * f m -
        (-a₂ * t - a₁ / 2 + d₀) * m * deriv f m = 0 := fun t ht' m hm ↦ by
    have h := (hSep t ht' m hm).2.2; rw [hA2_eq t ht', hA1_eq t ht'] at h; linarith
  -- Step 5: Split on `a₂ = 0` vs `a₂ ≠ 0`
  by_cases ha₂ : a₂ = 0
  · rcases solve_power_ode_III ht hf htC hfC htNE ⟨m₀, hm₀⟩ hIfPos hφC hf2
        ⟨mStar, hmStar, hmStar'⟩ (sf := 2) (c₄ := a₁ / 2) (d₀ := d₀ - a₁ / 2) two_ne_zero
        (fun t ht' m hm ↦ by have h := hODE t ht' m hm; rw [ha₂] at h; linarith) with
      ⟨hc4, hd1, c₃, hφ⟩ | ⟨hc4, α, c₀, c₃, hα, hfeq, hφ⟩ | ⟨α, γ, c₀, c₃, hα, hγ, hd1, hfeq, hφ⟩
    · refine isQuadraticHBasis_iff.mpr (Or.inl ⟨c₁, c₂, c₃, cc, eqOnGen_iff.mpr fun p hp ↦ ?_⟩)
      simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
        genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
        genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm]
      rw [(hForm p hp).1, (hForm p hp).2.1, hA_eq p.1 hp.1, hA1_eq p.1 hp.1, hβ_eq p.1 hp.1,
        hηu_eq p hp, hA2_eq p.1 hp.1, hβ1_eq p.1 hp.1, hφ p.1 hp.1, hηm_eq p hp, hA1_eq p.1 hp.1,
        ha₂, show a₁ = 0 by linarith, show d₀ = 0 by linarith]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · refine isQuadraticHBasis_iff.mpr (Or.inr (Or.inl ⟨α, c₀, c₁, c₂, c₃, cc, -(d₀ - a₁ / 2),
        hα, hfeq, eqOnGen_iff.mpr fun p hp ↦ ?_⟩))
      simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
        genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
        genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm, genXf_ξt, genXf_ξx, genXf_ηu, genXf_ηm]
      rw [(hForm p hp).1, (hForm p hp).2.1, hA_eq p.1 hp.1, hA1_eq p.1 hp.1, hβ_eq p.1 hp.1,
        hηu_eq p hp, hA2_eq p.1 hp.1, hβ1_eq p.1 hp.1, hφ p.1 hp.1, hηm_eq p hp, hA1_eq p.1 hp.1,
        ha₂, show a₁ = 0 by linarith]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · by_cases hγ2 : γ = 2
      · subst hγ2
        refine isQuadraticHBasis_iff.mpr (Or.inr (Or.inr (Or.inr ⟨α, c₀, c₁, c₂, c₃, cc, a₁ / 2, 0,
          hα, fun m hm ↦ by
            rw [hfeq m hm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          eqOnGen_iff.mpr fun p hp ↦ ?_⟩)))
        simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
          genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
          genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm, genXc4_ξt, genXc4_ξx, genXc4_ηu, genXc4_ηm,
          genXc5_ξt, genXc5_ξx, genXc5_ηu, genXc5_ηm, genShiftT_ξt, genShiftT_ξx, genShiftT_ηu,
          genShiftT_ηm, genShiftT2_ξt, genShiftT2_ξx, genShiftT2_ηu, genShiftT2_ηm]
        rw [(hForm p hp).1, (hForm p hp).2.1, hA_eq p.1 hp.1, hA1_eq p.1 hp.1, hβ_eq p.1 hp.1,
          hηu_eq p hp, hA2_eq p.1 hp.1, hβ1_eq p.1 hp.1, hφ p.1 hp.1, hηm_eq p hp, hA1_eq p.1 hp.1,
          ha₂, show d₀ = 0 by linarith]
        exact ⟨by ring, by ring, by ring, by ring⟩
      · refine isQuadraticHBasis_iff.mpr (Or.inr (Or.inr (Or.inl ⟨α, γ, c₀, c₁, c₂, c₃, cc,
          a₁ / 2, hα, hγ, hγ2, hfeq, eqOnGen_iff.mpr fun p hp ↦ ?_⟩)))
        simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
          genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
          genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm, genXa4_ξt, genXa4_ξx, genXa4_ηu, genXa4_ηm,
          genShiftT_ξt, genShiftT_ξx, genShiftT_ηu, genShiftT_ηm]
        rw [(hForm p hp).1, (hForm p hp).2.1, hA_eq p.1 hp.1, hA1_eq p.1 hp.1, hβ_eq p.1 hp.1,
          hηu_eq p hp, hA2_eq p.1 hp.1, hβ1_eq p.1 hp.1, hφ p.1 hp.1, hηm_eq p hp, hA1_eq p.1 hp.1,
          ha₂]
        exact ⟨by ring, by ring, by ring, by linear_combination p.2.2.2 * hd1⟩
  · rcases exists_two_open ht htNE with ⟨t₁, ht₁, t₂, ht₂, htne⟩
    set cConst := (deriv φ t₂ - deriv φ t₁) / (a₂ * (t₁ - t₂))
    have hDiff_f : ∀ m ∈ If, 2 * f m + (-1) * m * deriv f m = cConst := fun m hm ↦ by
      have hsub : (a₂ * (t₁ - t₂)) * (2 * f m - m * deriv f m) = deriv φ t₂ - deriv φ t₁ := by
        linear_combination -(hODE t₁ ht₁ m hm - hODE t₂ ht₂ m hm)
      have hne : a₂ * (t₁ - t₂) ≠ 0 := mul_ne_zero ha₂ (sub_ne_zero.mpr htne)
      have hdiv := eq_div_of_mul_eq hne (by linarith :
        (2 * f m + (-1) * m * deriv f m) * (a₂ * (t₁ - t₂)) = deriv φ t₂ - deriv φ t₁)
      exact hdiv
    rcases solve_f_ode hf hfC hIfPos hf2 ⟨mStar, hmStar, hmStar'⟩ hDiff_f with
      ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, α, c₀, hα, _, hfeq⟩
    · norm_num at h1
    · norm_num at h1
    · have hf_sq : ∀ m ∈ If, f m = α * m ^ 2 + c₀ := fun m hm ↦ by
        rw [hfeq m hm, show -(2 / (-1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hQuad_m : ∀ t ∈ It, (-2 * d₀ * α) = 0 ∧ (0 : ℝ) = 0 ∧
          (-deriv φ t + ε * a₂ - (2 * a₂ * t + a₁) * c₀) = 0 := fun t ht' ↦
        quad_eq_zero _ _ _ hf ⟨m₀, hm₀⟩ fun m hm ↦ by
          have h := hODE t ht' m hm
          have hdm : deriv f m = 2 * α * m := by
            rw [deriv_eq_on hf hm hf_sq]
            exact (((hasDerivAt_pow 2 m).const_mul α).add_const c₀).deriv.trans (by norm_num; ring)
          rw [hf_sq m hm, hdm] at h; linarith
      have hd₀0 : d₀ = 0 := by
        have h1 := (hQuad_m t₁ ht₁).1
        have h2 : d₀ * α = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hα
      rcases exists_quad_of_deriv_affine ht htC hφC (a := -a₂ * c₀) (b := ε * a₂ - a₁ * c₀)
          (fun t ht' ↦ by linarith [(hQuad_m t ht').2.2]) with ⟨c₃, hφ_eq⟩
      refine isQuadraticHBasis_iff.mpr (Or.inr (Or.inr (Or.inr ⟨α, c₀, c₁, c₂, c₃, cc, a₁ / 2, a₂,
        hα, hf_sq, eqOnGen_iff.mpr fun p hp ↦ ?_⟩)))
      simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
        genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
        genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm, genXc4_ξt, genXc4_ξx, genXc4_ηu, genXc4_ηm,
        genXc5_ξt, genXc5_ξx, genXc5_ηu, genXc5_ηm, genShiftT_ξt, genShiftT_ξx, genShiftT_ηu,
        genShiftT_ηm, genShiftT2_ξt, genShiftT2_ξx, genShiftT2_ηu, genShiftT2_ηm]
      rw [(hForm p hp).1, (hForm p hp).2.1, hA_eq p.1 hp.1, hA1_eq p.1 hp.1, hβ_eq p.1 hp.1,
        hηu_eq p hp, hA2_eq p.1 hp.1, hβ1_eq p.1 hp.1, hφ_eq p.1 hp.1, hηm_eq p hp,
        hA1_eq p.1 hp.1, hd₀0]
      exact ⟨by ring, by ring, by ring, by ring⟩

/-! ### Logarithmic, Entropic, and Superquadratic-Logarithmic Hamiltonians -/

/-- Exact necessity for a logarithmic Hamiltonian `H(z) = ln z + h₂ z²` (`z > 0`): if `h₂ ≠ 0`,
only basic/log symmetries exist; if `h₂ = 0`, the 4-dim `{X₁, X₂, X₃, X_{ln}}` (or 5-dim with
`X_f`) symmetry algebra is obtained. -/
theorem classify_symmetries_log_H {ε h₂ : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hIHPos : I_H ⊆ Set.Ioi 0)
    (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H)
    (hf2 : ContDiffOn ℝ 2 f If) (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hH_eq : ∀ z ∈ I_H, H z = Real.log z + h₂ * z ^ 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (h₂ ≠ 0 → IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (h₂ = 0 → IsLogHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  have hz₀pos : 0 < z₀ := hIHPos hz₀
  have hG0 := detG0_zero_of_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    ⟨z₀, hz₀, by rw [(derivs_log_H hIH hIHPos hH_eq hz₀).2.2.1]; positivity⟩ hSym
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH hSym with
    ⟨A, β, _, _, _, hAC, hβC, _, _, _, hForm, hEqs⟩
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIH' hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηuC, _⟩
  have hUB : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pU X.ηu q = deriv A q.1 ∧ pX X.ηu q = 0 := fun q hq ↦ by
    rcases affine_eq_zero (-2 * pU X.ηu q + 2 * deriv A q.1) (-6 * pX X.ηu q) hIH hIH'
        (fun z hz ↦ by
      have hO := (hEqs q hq z hz).2.2.2.2
      rcases derivs_log_H hIH hIHPos hH_eq hz with ⟨_, _, d3, d4⟩
      have hz0 : z ≠ 0 := ne_of_gt (hIHPos hz)
      rw [d3, d4, (hForm q hq).2.2.1] at hO
      field_simp at hO; linear_combination hO / 2) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun q hq ↦ (hUB q hq).2)
  have hXUu := pX_zero_of_t_only (φ := deriv A) hx (fun q hq ↦ (hUB q hq).1)
  have hUUu := pU_zero_of_t_only (φ := deriv A) hu (fun q hq ↦ (hUB q hq).1)
  have hUG1_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, 2 * ε * pU (detG1 X) q + 2 * h₂ * pU X.ηu q = 0 :=
    fun q hq ↦ by
      have h := hIID q hq z₀ hz₀; rcases derivs_log_H hIH hIHPos hH_eq hz₀ with ⟨_, d2, d3, _⟩
      have hz0 : z₀ ≠ 0 := ne_of_gt hz₀pos
      rw [d2, d3, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2] at h
      field_simp at h
      have hmul : z₀ ^ 3 * (2 * ε * pU (detG1 X) q + 2 * h₂ * pU X.ηu q) = 0 := by
        rw [(hUB q hq).1]; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hz0)
  have hQ : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, h₂ * deriv A q.1 = 0 ∧ pT X.ξx q = 0 ∧
      -pT X.ηu q + 1 / 2 * deriv A q.1 - deriv f q.2.2.2 * X.ηm q = 0 := fun q hq ↦ by
    refine quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ ?_
    have h3 := (hEqs q hq z hz).2.2.1; rcases derivs_log_H hIH hIHPos hH_eq hz with ⟨d1, _, _, _⟩
    have hz0 : z ≠ 0 := ne_of_gt (hIHPos hz)
    have hinv : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
    rw [hH_eq z hz, d1, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2, hXXu q hq, hXUu q hq,
      hUUu q hq] at h3
    linear_combination h3 - (1 / 2 * deriv A q.1) * hinv
  refine ⟨fun hh2 ↦ classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
      hIH' hε hH hf2 hCoupled hSym fun q hq ↦ ?_, fun hh2 ↦ ?_⟩
  · have hA'0 : deriv A q.1 = 0 := (mul_eq_zero.mp (hQ q hq).1).resolve_left hh2
    exact ⟨by rw [(hForm q hq).2.2.1, hA'0], by rw [(hUB q hq).1, hA'0], (hUB q hq).2, hG0 q hq⟩
  · have hUG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) q = 0 := fun q hq ↦ by
      have h := hUG1_eq q hq; rw [hh2] at h
      exact (mul_eq_zero.mp (by linarith : 2 * ε * pU (detG1 X) q = 0)).resolve_left
        (by positivity)
    have hXG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) q = 0 := fun q hq ↦ by
      have h := (hEqs q hq z₀ hz₀).2.1; rcases derivs_log_H hIH hIHPos hH_eq hz₀ with ⟨d1, d2, _, _⟩
      have hz0 : z₀ ≠ 0 := ne_of_gt hz₀pos
      rw [d1, d2, hh2, (hForm q hq).2.2.1, (hUB q hq).1, (hUB q hq).2, (hQ q hq).2.1,
        hUG1 q hq] at h
      field_simp at h
      have hmul : (2 * z₀ ^ 2) * (2 * ε * pX (detG1 X) q) = 0 := by linear_combination -h
      have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz0))
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    rcases integrate_AB_of_pT_xiX_zero ht hx htC hxNE hAC hβC (fun t ht' x hx' ↦ by
      rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
      have hp : (t, x, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx', hu₀, hm₀⟩
      rw [← (hForm _ hp).2.2.2.1, (hQ _ hp).2.1]) with ⟨a₁, c₁, c₂, hAB⟩
    rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIH' hε hSym
      hG0 hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
    rcases integrate_etaU_const_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hηuC (cx := 0)
      (cu := a₁) (fun q hq ↦ (hUB q hq).2) (fun q hq ↦ by rw [(hUB q hq).1, (hAB q.1 hq.1).2.1])
      (fun q hq ↦ (hInd q hq).2) with ⟨φ, hφC, hφEq⟩
    have hIII : ∀ t ∈ It, ∀ m ∈ If, -deriv φ t + a₁ / 2 - d₀ * m * deriv f m = 0 :=
      fun t ht' m hm ↦ by
        rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩
        have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
        have h := (hQ _ hp).2.2; rw [(hφEq _ hp).2, (hAB t ht').2.1, (hd₀ _ hp).2] at h
        dsimp only at h; linarith
    rcases htNE with ⟨t₀, ht₀⟩; rcases hfNE with ⟨m₀, hm₀⟩; set k₀ := -deriv φ t₀ + a₁ / 2
    rcases exists_affine_of_deriv_const ht htC hφC (a := a₁ / 2 - k₀)
      (fun t ht' ↦ by dsimp only [k₀]; linarith [hIII t ht' m₀ hm₀, hIII t₀ ht₀ m₀ hm₀]) with
      ⟨c₃, hφ_eq⟩
    by_cases hd : d₀ = 0
    · have hk0 : k₀ = 0 := by
        have := hIII t₀ ht₀ m₀ hm₀; rw [hd] at this; dsimp only [k₀]; linarith
      refine isLogHBasis_iff.mpr (Or.inl ⟨c₁, c₂, c₃, a₁ / 2, eqOnGen_iff.mpr fun q hq ↦ ?_⟩)
      rcases hForm q hq with ⟨h1, h2, _, _, _, _, _, _⟩; rcases hAB q.1 hq.1 with ⟨hAt, hA't, hβt⟩
      simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
        genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
        genXLog_ξt, genXLog_ξx, genXLog_ηu, genXLog_ηm]
      rw [h1, h2, hAt, hA't, hβt, (hφEq q hq).1, hφ_eq q.1 hq.1, hk0, (hd₀ q hq).2, hd]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rcases solve_f_log hf hfC hf2 (isGenuinelyCoupled_iff.mp hCoupled).2 hd (c := k₀)
        (fun m hm ↦ by dsimp only [k₀]; linarith [hIII t₀ ht₀ m hm]) with
        ⟨α, c₀, hα, hk0, hfeq⟩
      refine isLogHBasis_iff.mpr (Or.inr ⟨α, c₀, c₁, c₂, c₃, a₁ / 2, -d₀, hα, hfeq,
        eqOnGen_iff.mpr fun q hq ↦ ?_⟩)
      rcases hForm q hq with ⟨h1, h2, _, _, _, _, _, _⟩; rcases hAB q.1 hq.1 with ⟨hAt, hA't, hβt⟩
      simp only [add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm,
        genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm,
        genXLog_ξt, genXLog_ξx, genXLog_ηu, genXLog_ηm, genXf_ξt, genXf_ξx, genXf_ηu, genXf_ηm]
      rw [h1, h2, hAt, hA't, hβt, (hφEq q hq).1, hφ_eq q.1 hq.1, hk0, (hd₀ q hq).2]
      exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact necessity for an entropic Hamiltonian `H(z) = z ln z + h₂ z²` (`z > 0`): if `h₂ ≠ 0`,
only basic/log symmetries exist; if `h₂ = 0`, `X_{z ln z}` joins for `f(m) = α m^γ + c₀`. -/
theorem classify_symmetries_zlog_H {ε h₂ : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hIHPos : I_H ⊆ Set.Ioi 0)
    (hIfPos : If ⊆ Set.Ioi 0) (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H)
    (hf2 : ContDiffOn ℝ 2 f If) (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hH_eq : ∀ z ∈ I_H, H z = z * Real.log z + h₂ * z ^ 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (h₂ ≠ 0 → IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (h₂ = 0 → IsZLogHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  have hz₀pos : 0 < z₀ := hIHPos hz₀
  have hG0 := detG0_zero_of_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    ⟨z₀, hz₀, by
      rw [(derivs_zlog_H hIH hIHPos hH_eq hz₀).2.2.1]
      exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ne_of_gt hz₀pos)))⟩ hSym
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH hSym with
    ⟨A, β, _, _, _, hAC, hβC, _, _, _, hForm, hEqs⟩
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIH' hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηuC, _⟩
  have hUB : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pT X.ξt q = 0 ∧ pX X.ηu q = 0 := fun q hq ↦ by
    rcases affine_eq_zero (-(1 / 2) * deriv A q.1) (2 * pX X.ηu q) hIH hIH' (fun z hz ↦ by
      have hO := (hEqs q hq z hz).2.2.2.2
      rcases derivs_zlog_H hIH hIHPos hH_eq hz with ⟨_, _, d3, d4⟩
      have hz0 : z ≠ 0 := ne_of_gt (hIHPos hz)
      rw [d3, d4, (hForm q hq).2.2.1] at hO; field_simp at hO; linear_combination hO / 2) with
      ⟨h1, h2⟩
    exact ⟨by rw [(hForm q hq).2.2.1]; linarith, by linarith⟩
  have hA'0 : ∀ t ∈ It, deriv A t = 0 := fun t ht' ↦ by
    rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
    have hp : (t, x₀, u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm₀⟩
    rw [← (hForm _ hp).2.2.1, (hUB _ hp).1]
  have hA''0 : ∀ t ∈ It, deriv (deriv A) t = 0 := fun t ht' ↦ by
    rw [deriv_eq_on ht ht' hA'0, deriv_const]
  have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun q hq ↦ (hUB q hq).2)
  have hXUu : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (pU X.ηu) q = 0 := fun q hq ↦ by
    rw [pX_pU_comm ((hηuC.of_le (by norm_num)).contDiffAt ((box_open ht hx hu hf).mem_nhds hq))]
    exact pU_zero_of_t_only (φ := fun _ ↦ 0) hu (fun r hr ↦ (hUB r hr).2) q hq
  have hUG1_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, 2 * ε * pU (detG1 X) q + 2 * h₂ * pU X.ηu q = 0 :=
    fun q hq ↦ by
      have h := hIID q hq z₀ hz₀; rcases derivs_zlog_H hIH hIHPos hH_eq hz₀ with ⟨_, d2, d3, _⟩
      have hz0 : z₀ ≠ 0 := ne_of_gt hz₀pos
      rw [d2, d3, (hUB q hq).1, (hUB q hq).2] at h; field_simp at h
      have hmul : (2 * z₀ ^ 2) * (2 * ε * pU (detG1 X) q + 2 * h₂ * pU X.ηu q) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz0))
  have hQ : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      (h₂ * pU X.ηu q - ε * pU (pU X.ηu) q) = 0 ∧
      (pT X.ξx q + pU X.ηu q) = 0 ∧
      (-pT X.ηu q + pU X.ηu q * f q.2.2.2 - deriv f q.2.2.2 * X.ηm q) = 0 := fun q hq ↦
    quad_eq_zero _ _ _ hIH hIH' fun z hz ↦ by
      have h3 := (hEqs q hq z hz).2.2.1; rcases derivs_zlog_H hIH hIHPos hH_eq hz with ⟨d1, _, _, _⟩
      rw [hH_eq z hz, d1, (hUB q hq).1, (hUB q hq).2, hXXu q hq, hXUu q hq] at h3
      linear_combination h3
  have hTUpU : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηu q = -deriv β q.1 := fun q hq ↦ by
    have h := (hQ q hq).2.1; rw [(hForm q hq).2.2.2.1, hA''0 q.1 hq.1] at h; linarith
  have hUUu : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (pU X.ηu) q = 0 :=
    pU_zero_of_t_only (φ := fun t ↦ -deriv β t) hu hTUpU
  have hUβ_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, h₂ * pU X.ηu q = 0 := fun q hq ↦ by
    have h := (hQ q hq).1; rw [hUUu q hq] at h; linarith
  refine ⟨fun hh2 ↦ classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
      hIH' hε hH hf2 hCoupled hSym fun q hq ↦ ?_, fun hh2 ↦ ?_⟩
  · have hU0 : pU X.ηu q = 0 := (mul_eq_zero.mp (hUβ_eq q hq)).resolve_left hh2
    exact ⟨(hUB q hq).1, hU0, (hUB q hq).2, hG0 q hq⟩
  · have hUG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU (detG1 X) q = 0 := fun q hq ↦ by
      have h := hUG1_eq q hq; rw [hh2] at h
      exact (mul_eq_zero.mp (by linarith : 2 * ε * pU (detG1 X) q = 0)).resolve_left (by positivity)
    have hXG1 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX (detG1 X) q = 0 := fun q hq ↦ by
      have h := (hEqs q hq z₀ hz₀).2.1
      rcases derivs_zlog_H hIH hIHPos hH_eq hz₀ with ⟨d1, d2, _, _⟩
      have hz0 : z₀ ≠ 0 := ne_of_gt hz₀pos
      have hinv : z₀⁻¹ * z₀ = 1 := inv_mul_cancel₀ hz0
      have h2 : pT X.ξx q + pU X.ηu q = 0 := (hQ q hq).2.1
      rw [d1, d2, hh2, (hUB q hq).1, (hUB q hq).2, hUG1 q hq] at h
      have h0 : 2 * ε * pX (detG1 X) q = 0 := by linear_combination -h - h2 - pU X.ηu q * hinv
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
    rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
        (hAC.differentiableOn (by norm_num)) hA'0 with ⟨c₁, hc₁⟩
    rcases const_G1_of_partials ht hx hu hf htC hxC huC hfC htNE ⟨x₀, hx₀⟩ ⟨u₀, hu₀⟩ ⟨m₀, hm₀⟩
        hIH hIH' hε hSym hG0 hXG1 hUG1 hXXu hXUu hUUu with ⟨d₀, hd₀⟩
    have hD : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, DifferentiableAt ℝ X.ηu q := fun q hq ↦
      (hηuC.contDiffAt ((box_open ht hx hu hf).mem_nhds hq)).differentiableAt (by simp)
    set h : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ X.ηu q + deriv β q.1 * q.2.2.1
    have hβ1C : ContDiffOn ℝ 1 (deriv β) It := hβC.deriv_of_isOpen ht (by norm_num)
    have hhC : ContDiffOn ℝ 1 h (It ×ˢ Ix ×ˢ Iu ×ˢ If) :=
      (hηuC.of_le (by norm_num)).add
        ((hβ1C.comp (contDiff_fst.contDiffOn (s := It ×ˢ Ix ×ˢ Iu ×ˢ If)) (fun q hq ↦ hq.1)).mul
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn))
    have hhX : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX h q = 0 := fun ⟨t, x, u, m⟩ hq ↦ by
      rw [pX_apply]; dsimp only [h]
      exact ((diffAt_x4 (hD _ hq)).hasDerivAt.add_const (deriv β t * u)).deriv.trans
        (by rw [← pX_apply, (hUB _ hq).2])
    have hhU : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU h q = 0 := fun ⟨t, x, u, m⟩ hq ↦ by
      rw [pU_apply]; dsimp only [h]
      exact ((diffAt_u4 (hD _ hq)).hasDerivAt.add
        ((hasDerivAt_id u).const_mul (deriv β t))).deriv.trans
        (by rw [← pU_apply, hTUpU _ hq]; ring)
    have hhM : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM h q = 0 := fun ⟨t, x, u, m⟩ hq ↦ by
      rw [pM_apply]; dsimp only [h]
      exact ((diffAt_m4 (hD _ hq)).hasDerivAt.add_const (deriv β t * u)).deriv.trans
        (by rw [← pM_apply, (hInd _ hq).2])
    set φ : ℝ → ℝ := fun t ↦ h (t, x₀, u₀, m₀)
    have hφC : ContDiffOn ℝ 1 φ It := hhC.comp (contDiff_id.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn fun t ht' ↦ ⟨ht', hx₀, hu₀, hm₀⟩
    have hηu_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ηu q = -deriv β q.1 * q.2.2.1 + φ q.1 :=
      fun q hq ↦ by
        have hc := (slice_m_const ht hx hu hf hfC hhC hhM hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hm₀).trans
          ((slice_u_const ht hx hu hf huC hhC hhU hq.1 hq.2.1 hq.2.2.1 hu₀ hm₀).trans
            (slice_x_const ht hx hu hf hxC hhC hhX hq.1 hq.2.1 hx₀ hu₀ hm₀))
        dsimp only [φ, h] at hc ⊢; linarith
    have hpTηu : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
        pT X.ηu q = -deriv (deriv β) q.1 * q.2.2.1 + deriv φ q.1 := fun ⟨t, x, u, m⟩ hq ↦ by
      rw [pT_apply, deriv_eq_on ht hq.1 fun t' ht' ↦ hηu_eq (t', x, u, m)
        ⟨ht', hq.2.1, hq.2.2.1, hq.2.2.2⟩]
      exact ((((contDiffOn_hasDerivAt ht hβ1C (by norm_num) hq.1).neg.mul_const u)).add
        (contDiffOn_hasDerivAt ht hφC (by norm_num) hq.1)).deriv
    have hβ'' : ∀ t ∈ It, deriv (deriv β) t = 0 := fun t ht' ↦ by
      rcases exists_two_open hu ⟨u₀, hu₀⟩ with ⟨u₁, hu₁, u₂, hu₂, hne⟩
      have h1 := (hQ (t, x₀, u₁, m₀) ⟨ht', hx₀, hu₁, hm₀⟩).2.2
      have h2 := (hQ (t, x₀, u₂, m₀) ⟨ht', hx₀, hu₂, hm₀⟩).2.2
      rw [hpTηu _ ⟨ht', hx₀, hu₁, hm₀⟩, hTUpU _ ⟨ht', hx₀, hu₁, hm₀⟩,
        (hd₀ _ ⟨ht', hx₀, hu₁, hm₀⟩).2] at h1
      rw [hpTηu _ ⟨ht', hx₀, hu₂, hm₀⟩, hTUpU _ ⟨ht', hx₀, hu₂, hm₀⟩,
        (hd₀ _ ⟨ht', hx₀, hu₂, hm₀⟩).2] at h2
      exact (mul_eq_zero.mp (by linarith : deriv (deriv β) t * (u₁ - u₂) = 0)).resolve_right
        (sub_ne_zero.mpr hne)
    rcases ht.exists_is_const_of_deriv_eq_zero htC.isPreconnected
        (hβ1C.differentiableOn (by norm_num)) hβ'' with ⟨b₁, hb₁⟩
    rcases exists_affine_of_deriv_const ht htC (hβC.of_le (by norm_num)) hb₁ with ⟨c₂, hc₂⟩
    rcases classify_power_branch (G := genXZLog) (sf := -1) (c₁ := c₁) (c₂ := c₂) (c₄ := -b₁)
      (d₀ := d₀) (a₁ := 0) (b₁ := -1) (cx := 0) (cu := 1) ht hf htC hfC htNE ⟨m₀, hm₀⟩ hIfPos hφC
      hf2 (isGenuinelyCoupled_iff.mp hCoupled).2 (neg_ne_zero.mpr one_ne_zero)
      (fun q hq ↦ ⟨by rw [(hForm q hq).1, hc₁ q.1 hq.1]; ring,
        by rw [(hForm q hq).2.1, hA'0 q.1 hq.1, hc₂ q.1 hq.1]; ring,
        by rw [hηu_eq q hq, hb₁ q.1 hq.1]; ring, (hd₀ q hq).2⟩)
      (fun γ q ↦ ⟨by simp only [genXZLog_ξt]; ring, by simp only [genXZLog_ξx]; ring,
        by simp only [genXZLog_ηu]; ring, by simp only [genXZLog_ηm]; ring⟩)
      (fun t ht' m hm ↦ by
        have hp : (t, x₀, u₀, m) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := ⟨ht', hx₀, hu₀, hm⟩
        have h0 := (hQ _ hp).2.2
        rw [hpTηu _ hp, hβ'' t ht', hTUpU _ hp, hb₁ t ht', (hd₀ _ hp).2] at h0
        dsimp only at h0; linarith) with
      hB | ⟨α, γ, c₀, c₁', c₂', c₃, c₄', hα, hγ, hfeq, hEq⟩
    · exact isZLogHBasis_iff.mpr (Or.inl hB)
    · exact isZLogHBasis_iff.mpr (Or.inr ⟨α, γ, c₀, c₁', c₂', c₃, c₄', hα, hγ, hfeq, by
        simpa only [neg_neg, one_mul] using hEq⟩)

/-- Exact necessity for a superquadratic-logarithmic Hamiltonian `H(z) = z² ln z + h₂ z²`
(`z > 0`): no extra symmetries exist beyond the basic/log symmetry algebra. -/
theorem classify_symmetries_z2log_H {ε h₂ : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hIHPos : I_H ⊆ Set.Ioi 0) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hf2 : ContDiffOn ℝ 2 f If)
    (hCoupled : IsGenuinelyCoupled H f I_H If)
    (hH_eq : ∀ z ∈ I_H, H z = z ^ 2 * Real.log z + h₂ * z ^ 2)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X := by
  rcases hIHNE with ⟨z₀, hz₀⟩; have hIH' : I_H.Nonempty := ⟨z₀, hz₀⟩
  have hz₀pos : 0 < z₀ := hIHPos hz₀
  have hG0 := detG0_zero_of_third_ne_zero ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH
    ⟨z₀, hz₀, by rw [(derivs_z2log_H hIH hIHPos hH_eq hz₀).2.2.1]; positivity⟩ hSym
  rcases detEq_reduced_system ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIH' hε hH hSym with
    ⟨A, _, _, _, _, _, _, _, _, _, hForm, hEqs⟩
  have hUX : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ηu q = 0 ∧ pX X.ηu q = 0 := fun q hq ↦ by
    rcases affine_eq_zero (2 * pU X.ηu q) (-2 * pX X.ηu q) hIH hIH' (fun z hz ↦ by
      have hO := (hEqs q hq z hz).2.2.2.2
      rcases derivs_z2log_H hIH hIHPos hH_eq hz with ⟨_, _, d3, d4⟩
      have hz0 : z ≠ 0 := ne_of_gt (hIHPos hz)
      rw [d3, d4, (hForm q hq).2.2.1] at hO; field_simp at hO; linear_combination hO) with
      ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hXXu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun q hq ↦ (hUX q hq).2)
  have hXUu := pX_zero_of_t_only (φ := fun _ ↦ 0) hx (fun q hq ↦ (hUX q hq).1)
  have hUUu := pU_zero_of_t_only (φ := fun _ ↦ 0) hu (fun q hq ↦ (hUX q hq).1)
  have hT0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT X.ξt q = 0 := fun q hq ↦ by
    have hq0 := (quad_eq_zero (-(1 / 2) * deriv A q.1) (pT X.ξx q)
      (-pT X.ηu q - deriv A q.1 * f q.2.2.2 - deriv f q.2.2.2 * X.ηm q) hIH hIH' fun z hz ↦ by
        have h := (hEqs q hq z hz).2.2.1
        rcases derivs_z2log_H hIH hIHPos hH_eq hz with ⟨d1, _, _, _⟩
        rw [hH_eq z hz, d1, (hForm q hq).2.2.1, (hUX q hq).1, (hUX q hq).2, hXXu q hq,
          hXUu q hq, hUUu q hq] at h
        linear_combination h).1
    rw [(hForm q hq).2.2.1]; linarith
  exact classify_of_reduced_zero ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIH' hε
    hH hf2 hCoupled hSym fun q hq ↦ ⟨hT0 q hq, (hUX q hq).1, (hUX q hq).2, hG0 q hq⟩

/-! ### Master Symmetry Classification Theorem (Theorem 4.1, Table 1, Remark 4.2, and Repairs) -/

/-- Complete Lie point symmetry classification for the 1D state-independent second-order MFG system
across all canonical reduced Hamiltonians (Section 4, Theorem 4.1, Table 1, Remark 4.2, and the
repaired logarithmic and quadratic power-coupling branches):

1. Generic `H`: only `{X₁, X₂, X₃}` (or `{X₁, X₂, X₃, X_f}` for `f(m) = α ln m + c₀`).
2. Cubic `H(z) = z³ / 3`: basic/log or `X_4^a|_{p=3}` for `f(m) = α m^γ + c₀`.
3. Power `H(z) = z^p / p` (`p ≠ 0, 1, 2`, `z > 0`): basic/log or `X_4^a` for `f(m) = α m^γ + c₀`.
4. Exponential `H(z) = exp(k z) / k` (`k ≠ 0`): basic/log or `X_4^b` for `f(m) = α m^γ + c₀`.
5. Quadratic `H(z) = z² / 2`: all four Table 1 subcases (`X^c`, `X_f`, `X_4^a|_{p=2}`,
   `{X_4^c, X_5^c}`).
6. Logarithmic `H(z) = ln z` (`z > 0`): 4-dim `{X₁, X₂, X₃, X_{ln}}` (or 5-dim with `X_f`).
7. Entropic `H(z) = z ln z` (`z > 0`): basic/log or `X_{z ln z}` for `f(m) = α m^γ + c₀`.
8. Superquadratic-logarithmic `H(z) = z² ln z + h₂ z²` (`z > 0`): only basic/log symmetries. -/
theorem theorem_symmetries_complete {ε : ℝ} {It Ix Iu If I_H : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (htC : Convex ℝ It) (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (htNE : It.Nonempty) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIfPos : If ⊆ Set.Ioi 0) (hIH : IsOpen I_H) (hIHConv : Convex ℝ I_H) (hIHNE : I_H.Nonempty)
    (hε : 0 < ε) :
    (∀ H f X, ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If → IsGenuinelyCoupled H f I_H If →
      IsGenericHamiltonian H I_H → IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (∀ H f X, ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If → IsGenuinelyCoupled H f I_H If →
      (∀ z ∈ I_H, H z = z ^ 3 / 3) → IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsPowerHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f 3 X) ∧
    (∀ p H f X, I_H ⊆ Set.Ioi 0 → p ≠ 0 → p ≠ 1 → p ≠ 2 → ContDiffOn ℝ 4 H I_H →
      ContDiffOn ℝ 2 f If → IsGenuinelyCoupled H f I_H If → (∀ z ∈ I_H, H z = z ^ p / p) →
      IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsPowerHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f p X) ∧
    (∀ k H f X, k ≠ 0 → ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If →
      IsGenuinelyCoupled H f I_H If → (∀ z ∈ I_H, H z = Real.exp (k * z) / k) →
      IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsExpHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f k X) ∧
    (∀ H f X, ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If → IsGenuinelyCoupled H f I_H If →
      (∀ z ∈ I_H, H z = z ^ 2 / 2) → IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsQuadraticHBasis ε (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (∀ H f X, I_H ⊆ Set.Ioi 0 → ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If →
      IsGenuinelyCoupled H f I_H If → (∀ z ∈ I_H, H z = Real.log z) →
      IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsLogHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (∀ H f X, I_H ⊆ Set.Ioi 0 → ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If →
      IsGenuinelyCoupled H f I_H If → (∀ z ∈ I_H, H z = z * Real.log z) →
      IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsZLogHBasis (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) ∧
    (∀ h₂ H f X, I_H ⊆ Set.Ioi 0 → ContDiffOn ℝ 4 H I_H → ContDiffOn ℝ 2 f If →
      IsGenuinelyCoupled H f I_H If → (∀ z ∈ I_H, H z = z ^ 2 * Real.log z + h₂ * z ^ 2) →
      IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X →
      IsBasicOrLogSymmetry (It ×ˢ Ix ×ˢ Iu ×ˢ If) If f X) := by
  refine ⟨fun H f X hH hf2 hC hG hS ↦
      classify_symmetries_generic_H ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIHConv
        hIHNE hε hH hf2 hC hG hS,
    fun H f X hH hf2 hC hHeq hS ↦
      classify_symmetries_cubic_H ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIfPos hIH hIHNE
        hε hH hf2 hC hHeq hS,
    fun p H f X hPos hp0 hp1 hp2 hH hf2 hC hHeq hS ↦
      (classify_symmetries_power_H (h₂ := 0) ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
        hIHNE hPos hIfPos hε hp0 hp1 hp2 (Or.inl rfl) hH hf2 hC
        (fun z hz ↦ by rw [hHeq z hz]; ring) hS).2 rfl,
    fun k H f X hk hH hf2 hC hHeq hS ↦
      (classify_symmetries_exp_H (h₂ := 0) ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
        hIHNE hIfPos hε hk hH hf2 hC (fun z hz ↦ by rw [hHeq z hz]; ring) hS).2 rfl,
    fun H f X hH hf2 hC hHeq hS ↦
      classify_symmetries_quadratic_H ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIfPos hIH
        hIHNE hε hH hf2 hC hHeq hS,
    fun H f X hPos hH hf2 hC hHeq hS ↦
      (classify_symmetries_log_H (h₂ := 0) ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
        hIHNE hPos hε hH hf2 hC (fun z hz ↦ by rw [hHeq z hz]; ring) hS).2 rfl,
    fun H f X hPos hH hf2 hC hHeq hS ↦
      (classify_symmetries_zlog_H (h₂ := 0) ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH
        hIHNE hPos hIfPos hε hH hf2 hC (fun z hz ↦ by rw [hHeq z hz]; ring) hS).2 rfl,
    fun h₂ H f X hPos hH hf2 hC hHeq hS ↦
      classify_symmetries_z2log_H ht hx hu hf htC hxC huC hfC htNE hxNE huNE hfNE hIH hIHNE hPos
        hε hH hf2 hC hHeq hS⟩

end

end Papers.arxiv_2305_06871
