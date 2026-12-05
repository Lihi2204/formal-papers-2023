module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08028.SmoothIcc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2307_08028.Preliminaries

/-!
# Representations by pairs of integral and differential operators

This module formalizes the characterization of the polynomial covariance commutation relation
$A B = B F(A)$ on $C^\infty[\alpha, \beta]$ and on the zero-boundary subspace
$D_{[\alpha, \beta]}$, where $(Ax)(t) = \int_\alpha^\beta k(t, s) x(s)\,ds$ is a smooth-kernel
integral operator and $(Bx)(t) = b(t) x'(t)$ is a weighted differentiation operator.

## Main declarations

* `Papers.arxiv_2307_08028.mulRightKernel`: the smooth kernel $(t, s) \mapsto b(s) k(t, s)$
  on $[\alpha, \beta]^2$, with extension, product-rule, and separable-kernel API.
* `Papers.arxiv_2307_08028.integralKernelOp_mulDiffOp_extend` and
  `Papers.arxiv_2307_08028.mulDiffOp_aeval_integralKernelOp_extend`: explicit pointwise formulas
  for $(ABx)(t)$ (via integration by parts) and $(BF(A)x)(t)$.
* `Papers.arxiv_2307_08028.thm_int_diff_op_whole_eq` and
  `Papers.arxiv_2307_08028.thm_int_diff_op_whole`: characterization of $ABx = BF(A)x$ on all
  of $C^\infty[\alpha, \beta]$.
* `Papers.arxiv_2307_08028.thm_int_diff_op_zero_boundary_eq`,
  `Papers.arxiv_2307_08028.thm_int_diff_op_cond_zero_boundary_iff`, and
  `Papers.arxiv_2307_08028.thm_int_diff_op_zero_boundary`: simplified characterization on
  the zero-boundary subspace $D_{[\alpha, \beta]}$.
* `Papers.arxiv_2307_08028.thm_int_diff_op_pde_iff` and
  `Papers.arxiv_2307_08028.thm_int_diff_op_pde_kernel_iff`: when $F(0) = 0$, equivalence of
  $ABx = BF(A)x$ on $D_{[\alpha, \beta]}$ with the integro-differential kernel equation
  $-\partial_s [b(s) k(t, s)] = b(t) \partial_t F_n(k(t, s))$ on $[\alpha, \beta]^2$.

## Source correspondence

Formalizes `\label{thmIntDiffOp}` and conditions `\eqref{CondAdiffBInfOPInWholeSpace}`,
`\eqref{CondAdiffBIntOp}`, and `\eqref{SystemEqIntDiffOp1}` (`main.tex` lines 232--299) of
`arXiv:2307.08028v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ContDiff Interval

namespace Papers.arxiv_2307_08028

variable {α β : ℝ}

/-! ### Right-multiplied kernels and operator action formulas -/

/-- Smooth kernel `(t, s) ↦ b(s) * k(t, s)` on `[α, β] × [α, β]`. -/
@[expose] noncomputable def mulRightKernel (b : SmoothIcc α β) (k : SmoothIccSq α β) :
    SmoothIccSq α β :=
  SmoothIccSq.separable 1 b * k

theorem mulRightKernel_def (b : SmoothIcc α β) (k : SmoothIccSq α β) :
    mulRightKernel b k = SmoothIccSq.separable 1 b * k := rfl

@[simp, grind =]
theorem mulRightKernel_apply (b : SmoothIcc α β) (k : SmoothIccSq α β)
    (p : ↥(Set.Icc α β ×ˢ Set.Icc α β)) :
    mulRightKernel b k p = b ⟨p.1.2, p.2.2⟩ * k p := by
  simp [mulRightKernel]

@[simp, grind =]
theorem mulRightKernel_extend (b : SmoothIcc α β) (k : SmoothIccSq α β) (t s : ℝ) :
    (mulRightKernel b k).extend t s = b.extend s * k.extend t s := by
  by_cases ht : t ∈ Set.Icc α β
  · simp [mulRightKernel, SmoothIcc.extend_one_of_mem ht]
  · simp [mulRightKernel, ht]

theorem mulRightKernel_partialDerivSnd_extend (hab : α < β) (b : SmoothIcc α β)
    (k : SmoothIccSq α β) {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    ((mulRightKernel b k).partialDerivSnd hab).extend t s =
      derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s := by
  rw [SmoothIccSq.partialDerivSnd_extend hab _ ht hs]
  simp only [mulRightKernel_extend]

theorem mulRightKernel_partialDerivSnd (hab : α < β) (b : SmoothIcc α β)
    (k : SmoothIccSq α β) :
    (mulRightKernel b k).partialDerivSnd hab =
      mulRightKernel (b.deriv hab) k + mulRightKernel b (k.partialDerivSnd hab) := by
  simp [mulRightKernel]

@[simp]
theorem mulRightKernel_separable (b a c : SmoothIcc α β) :
    mulRightKernel b (SmoothIccSq.separable a c) = SmoothIccSq.separable a (b * c) := by
  refine SmoothIccSq.ext_extend fun t ht s hs ↦ ?_
  simp [mul_left_comm]

/-- Decomposition of `Polynomial.aeval (integralKernelOp hab k) F x` into its degree-zero scalar
part and the integral operator with kernel `polyKernelSum hab k F F.natDegree`. -/
theorem aeval_integralKernelOp_eq (hab : α < β) (k : SmoothIccSq α β) (F : Polynomial ℝ)
    (x : SmoothIcc α β) :
    Polynomial.aeval (integralKernelOp hab k) F x =
      F.coeff 0 • x + integralKernelOp hab (polyKernelSum hab k F F.natDegree) x := by
  refine SmoothIcc.ext_extend fun t _ ↦ ?_
  rw [aeval_integralKernelOp_extend, SmoothIcc.extend_add, Pi.add_apply, SmoothIcc.extend_smul,
    Pi.smul_apply, smul_eq_mul, integralKernelOp_apply_extend]

/-- Pointwise formula for `(B (F(A) x))(t)`, where `A = integralKernelOp hab k` and
`B = mulDiffOp hab b`. -/
theorem mulDiffOp_aeval_integralKernelOp_extend (hab : α < β) (k : SmoothIccSq α β)
    (b : SmoothIcc α β) (F : Polynomial ℝ) (x : SmoothIcc α β) (t : ℝ) :
    ((mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x).extend t =
      F.coeff 0 * b.extend t * (x.deriv hab).extend t +
        b.extend t *
          ∫ s in α..β,
            ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s * x.extend s := by
  rw [LinearMap.comp_apply, aeval_integralKernelOp_eq, map_add, map_smul, SmoothIcc.extend_add,
    Pi.add_apply, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul, mulDiffOp_apply_extend_eq,
    mulDiffOp_integralKernelOp_extend, mul_assoc]

/-- Pointwise integration-by-parts formula for `(A (B x))(t)` expressed in terms of
`(mulRightKernel b k).partialDerivSnd hab`. -/
theorem integralKernelOp_mulDiffOp_extend_kernel (hab : α < β) (k : SmoothIccSq α β)
    (b x : SmoothIcc α β) (t : ℝ) :
    ((integralKernelOp hab k ∘ₗ mulDiffOp hab b) x).extend t =
      k.extend t β * b.extend β * x.extend β - k.extend t α * b.extend α * x.extend α -
        ∫ s in α..β, ((mulRightKernel b k).partialDerivSnd hab).extend t s * x.extend s := by
  rw [LinearMap.comp_apply, integralKernelOp_apply_extend]
  by_cases ht : t ∈ Set.Icc α β
  · have hcongr :
        ∫ s in α..β, k.extend t s * (mulDiffOp hab b x).extend s =
          ∫ s in α..β, (b.extend s * k.extend t s) * (x.deriv hab).extend s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [mulDiffOp_apply_extend_eq]
      ring
    rw [hcongr]
    have hu : ∀ s ∈ [[α, β]],
        HasDerivWithinAt (fun u ↦ b.extend u * k.extend t u)
          (((mulRightKernel b k).partialDerivSnd hab).extend t s) [[α, β]] s := by
      intro s hs
      rw [Set.uIcc_of_le hab.le] at hs ⊢
      have hds := (mulRightKernel b k).hasDerivWithinAt_snd hab ht hs
      simpa only [mulRightKernel_extend] using hds
    have hv : ∀ s ∈ [[α, β]],
        HasDerivWithinAt x.extend ((x.deriv hab).extend s) [[α, β]] s := by
      intro s hs
      rw [Set.uIcc_of_le hab.le] at hs ⊢
      exact x.hasDerivWithinAt_extend hab hs
    have hu' : IntervalIntegrable
        (fun s ↦ ((mulRightKernel b k).partialDerivSnd hab).extend t s) volume α β :=
      (((mulRightKernel b k).partialDerivSnd hab).continuousOn_snd_slice ht
        ).intervalIntegrable_of_Icc hab.le
    have hv' : IntervalIntegrable (x.deriv hab).extend volume α β :=
      (x.deriv hab).intervalIntegrable_extend hab.le
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv']
    ring
  · simp [ht]

/-- Pointwise integration-by-parts formula for `(A (B x))(t)`, where `A = integralKernelOp hab k`
and `B = mulDiffOp hab b`. -/
theorem integralKernelOp_mulDiffOp_extend (hab : α < β) (k : SmoothIccSq α β)
    (b x : SmoothIcc α β) (t : ℝ) :
    ((integralKernelOp hab k ∘ₗ mulDiffOp hab b) x).extend t =
      k.extend t β * b.extend β * x.extend β - k.extend t α * b.extend α * x.extend α -
        ∫ s in α..β,
          derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s := by
  rw [integralKernelOp_mulDiffOp_extend_kernel]
  by_cases ht : t ∈ Set.Icc α β
  · congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    rw [mulRightKernel_partialDerivSnd_extend hab b k ht hs]
  · simp [ht]

/-! ### Characterization of `AB = BF(A)` on `SmoothIcc` and `zeroBoundarySubmodule` -/

/-- Pointwise equivalence for a fixed `x : SmoothIcc α β` between the commutation equality
`A (B x) = B (F(A) x)` and its integrated-by-parts form on `[α, β]`. -/
theorem thm_int_diff_op_whole_eq (hab : α < β) (k : SmoothIccSq α β) (b : SmoothIcc α β)
    (F : Polynomial ℝ) (x : SmoothIcc α β) :
    (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
        (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x ↔
      ∀ t ∈ Set.Icc α β,
        k.extend t β * b.extend β * x.extend β - k.extend t α * b.extend α * x.extend α -
            ∫ s in α..β,
              derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s := by
  constructor
  · intro h t _
    rw [← integralKernelOp_mulDiffOp_extend hab k b x t,
      ← mulDiffOp_aeval_integralKernelOp_extend hab k b F x t, h]
  · intro h
    refine SmoothIcc.ext_extend fun t ht ↦ ?_
    rw [integralKernelOp_mulDiffOp_extend hab k b x t,
      mulDiffOp_aeval_integralKernelOp_extend hab k b F x t]
    exact h t ht

/-- Characterization of the covariance commutation relation `A B = B F(A)` on the whole space
`SmoothIcc α β` for an integral operator `A` and weighted differentiation operator `B`. -/
theorem thm_int_diff_op_whole (hab : α < β) (k : SmoothIccSq α β) (b : SmoothIcc α β)
    (F : Polynomial ℝ) :
    (∀ x : SmoothIcc α β,
        (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x) ↔
      ∀ x : SmoothIcc α β, ∀ t ∈ Set.Icc α β,
        k.extend t β * b.extend β * x.extend β - k.extend t α * b.extend α * x.extend α -
            ∫ s in α..β,
              derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s :=
  forall_congr' (thm_int_diff_op_whole_eq hab k b F)

/-- Pointwise equivalence for `x ∈ zeroBoundarySubmodule α β` between `A (B x) = B (F(A) x)`
and the boundary-free integral identity on `[α, β]`. -/
theorem thm_int_diff_op_zero_boundary_eq (hab : α < β) (k : SmoothIccSq α β)
    (b : SmoothIcc α β) (F : Polynomial ℝ) {x : SmoothIcc α β}
    (hx : x ∈ zeroBoundarySubmodule α β) :
    (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
        (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x ↔
      ∀ t ∈ Set.Icc α β,
        -∫ s in α..β,
            derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s := by
  rw [mem_zeroBoundarySubmodule_iff] at hx
  simpa [hx.1, hx.2] using thm_int_diff_op_whole_eq hab k b F x

/-- Direct equivalence between the whole-space integrated-by-parts identity and the boundary-free
integral identity when `x ∈ zeroBoundarySubmodule α β`. -/
theorem thm_int_diff_op_cond_zero_boundary_iff (hab : α < β) (k : SmoothIccSq α β)
    (b : SmoothIcc α β) (F : Polynomial ℝ) {x : SmoothIcc α β}
    (hx : x ∈ zeroBoundarySubmodule α β) :
    (∀ t ∈ Set.Icc α β,
        k.extend t β * b.extend β * x.extend β - k.extend t α * b.extend α * x.extend α -
            ∫ s in α..β,
              derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s) ↔
      ∀ t ∈ Set.Icc α β,
        -∫ s in α..β,
            derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s := by
  rw [← thm_int_diff_op_whole_eq hab k b F x, thm_int_diff_op_zero_boundary_eq hab k b F hx]

/-- Characterization of `A (B x) = B (F(A) x)` for all zero-boundary smooth functions
`x ∈ zeroBoundarySubmodule α β`. -/
theorem thm_int_diff_op_zero_boundary (hab : α < β) (k : SmoothIccSq α β)
    (b : SmoothIcc α β) (F : Polynomial ℝ) :
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x) ↔
      ∀ x ∈ zeroBoundarySubmodule α β, ∀ t ∈ Set.Icc α β,
        -∫ s in α..β,
            derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s =
          F.coeff 0 * b.extend t * (x.deriv hab).extend t +
            b.extend t *
              ∫ s in α..β,
                ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s *
                  x.extend s :=
  forall₂_congr fun _ hx ↦ thm_int_diff_op_zero_boundary_eq hab k b F hx

/-- When `F.coeff 0 = 0`, the covariance commutation relation `A (B x) = B (F(A) x)` holds for all
`x ∈ zeroBoundarySubmodule α β` if and only if the kernel partial differential equation
`-((mulRightKernel b k).partialDerivSnd hab).extend t s = b.extend t * ...` holds on
`[α, β] × [α, β]`. -/
theorem thm_int_diff_op_pde_kernel_iff (hab : α < β) (k : SmoothIccSq α β)
    (b : SmoothIcc α β) (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0) :
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x) ↔
      ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β,
        -((mulRightKernel b k).partialDerivSnd hab).extend t s =
          b.extend t * ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s := by
  rw [thm_int_diff_op_zero_boundary]
  set Fn := polyKernelSum hab k F F.natDegree
  constructor
  · intro h t ht
    let φ : ℝ → ℝ := fun s ↦
      ((mulRightKernel b k).partialDerivSnd hab).extend t s +
        b.extend t * (Fn.partialDerivFst hab).extend t s
    have hφ : ContinuousOn φ (Set.Icc α β) :=
      (((mulRightKernel b k).partialDerivSnd hab).continuousOn_snd_slice ht).add
        (continuousOn_const.mul ((Fn.partialDerivFst hab).continuousOn_snd_slice ht))
    have hvanish : ∀ s ∈ Set.Icc α β, φ s = 0 := by
      refine eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero hab hφ
        fun x hx hxα hxβ ↦ ?_
      let xSmooth : SmoothIcc α β := SmoothIcc.ofContDiffOn hx
      have hx_mem : xSmooth ∈ zeroBoundarySubmodule α β := by
        rw [mem_zeroBoundarySubmodule_iff]
        exact ⟨by simpa [xSmooth, Set.left_mem_Icc.2 hab.le] using hxα,
          by simpa [xSmooth, Set.right_mem_Icc.2 hab.le] using hxβ⟩
      have hx_eq : ∀ s ∈ Set.Icc α β, xSmooth.extend s = x s := fun _ hs ↦
        SmoothIcc.ofContDiffOn_extend_of_mem hx hs
      have hcongr :
          ∫ s in α..β, φ s * x s =
            ∫ s in α..β,
              (((mulRightKernel b k).partialDerivSnd hab).extend t s * xSmooth.extend s +
                b.extend t * ((Fn.partialDerivFst hab).extend t s * xSmooth.extend s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hab.le] at hs
        rw [hx_eq s hs]
        dsimp only [φ]
        ring
      have hi1 : IntervalIntegrable
          (fun s ↦ ((mulRightKernel b k).partialDerivSnd hab).extend t s * xSmooth.extend s)
          volume α β :=
        ((((mulRightKernel b k).partialDerivSnd hab).continuousOn_snd_slice ht).mul
          xSmooth.continuousOn_extend).intervalIntegrable_of_Icc hab.le
      have hi2 : IntervalIntegrable
          (fun s ↦ b.extend t * ((Fn.partialDerivFst hab).extend t s * xSmooth.extend s))
          volume α β :=
        (continuousOn_const.mul
          (((Fn.partialDerivFst hab).continuousOn_snd_slice ht).mul
            xSmooth.continuousOn_extend)).intervalIntegrable_of_Icc hab.le
      have hrel := h xSmooth hx_mem t ht
      rw [hF₀, zero_mul, zero_mul, zero_add] at hrel
      have hderiv_eq :
          ∫ s in α..β, ((mulRightKernel b k).partialDerivSnd hab).extend t s * xSmooth.extend s =
            ∫ s in α..β,
              derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s *
                xSmooth.extend s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hab.le] at hs
        rw [mulRightKernel_partialDerivSnd_extend hab b k ht hs]
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        hderiv_eq]
      linarith
    intro s hs
    exact neg_eq_iff_add_eq_zero.mpr (hvanish s hs)
  · intro hpde x hx t ht
    rw [hF₀, zero_mul, zero_mul, zero_add, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hpt := hpde t ht s hs
    rw [mulRightKernel_partialDerivSnd_extend hab b k ht hs] at hpt
    calc
      -(derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s * x.extend s)
        = (-derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s) * x.extend s := by
          ring
      _ = (b.extend t * (Fn.partialDerivFst hab).extend t s) * x.extend s := by rw [hpt]
      _ = b.extend t * ((Fn.partialDerivFst hab).extend t s * x.extend s) := by ring

/-- When `F.coeff 0 = 0`, the covariance commutation relation `A (B x) = B (F(A) x)` holds for all
`x ∈ zeroBoundarySubmodule α β` if and only if
`-∂_s [b(s) k(t, s)] = b(t) ∂_t F_n(k(t, s))` for all `(t, s) ∈ [α, β]^2`. -/
theorem thm_int_diff_op_pde_iff (hab : α < β) (k : SmoothIccSq α β) (b : SmoothIcc α β)
    (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0) :
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x) ↔
      ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β,
        -derivWithin (fun u ↦ b.extend u * k.extend t u) (Set.Icc α β) s =
          b.extend t * ((polyKernelSum hab k F F.natDegree).partialDerivFst hab).extend t s := by
  rw [thm_int_diff_op_pde_kernel_iff hab k b F hF₀]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun s hs ↦ ?_
  rw [mulRightKernel_partialDerivSnd_extend hab b k ht hs]

end Papers.arxiv_2307_08028
