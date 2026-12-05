module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2308_07563.Primitives

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Negative-Moment Averaging Kernels $\mathbb{K}^{-p, q}$ and Polynomial Construction

This module formalizes the averaging kernel class $\mathbb{K}^{-p, q}([a, b])$ possessing $C^q_0$
endpoint regularity, bounded-variation $(q+1)$-st derivative, and $p$ vanishing negative moments,
proves scale-invariance under $K_\eta(x) = \eta^{-1} K(x / \eta)$, and proves existence and
uniqueness of polynomial kernels $K(x) = (x - 1)^{q+1}(x - 2)^{q+1} \sum_{j=0}^p a_j x^j \in
\mathbb{K}^{-p, q}([1, 2])$ for every pair of nonnegative integers $p, q \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2308_07563.IsAveragingKernelOn`: membership in $\mathbb{K}^{-p, q}([a, b])$.
* `Papers.arxiv_2308_07563.IsAveragingKernel`: membership in $\mathbb{K}^{-p, q}([1, 2])$.
* `Papers.arxiv_2308_07563.rescaledKernel`: rescaled kernel $K_\eta(x) = \eta^{-1} K(x / \eta)$.
* `Papers.arxiv_2308_07563.isAveragingKernel_iff_rescaledKernel`: scaling equivalence
  $K \in \mathbb{K}^{-p, q}([1, 2]) \iff K_\eta \in \mathbb{K}^{-p, q}([\eta, 2\eta])$.
* `Papers.arxiv_2308_07563.polynomialKernel`: polynomial kernel ansatz
  $(x - 1)^{q+1}(x - 2)^{q+1} \sum_{j=0}^p a_j x^j$.
* `Papers.arxiv_2308_07563.existsUnique_polynomial_averagingKernel`: existence and uniqueness of
  polynomial kernels in $\mathbb{K}^{-p, q}([1, 2])$.
* `Papers.arxiv_2308_07563.averagingKernel_nonempty`: non-vacuity of $\mathbb{K}^{-p, q}([1, 2])$
  for all $p, q \in \mathbb{N}$.

## Source correspondence

* `averaging_kernels.tex`, `\label{eq:vanishing_moment_cond}` and lines 91--105
  (`arXiv:2308.07563v1`): `IsAveragingKernelOn`, `IsAveragingKernel`, `rescaledKernel`,
  `isAveragingKernel_iff_rescaledKernel`.
* `averaging_kernels.tex`, `\label{eq:kernel_form}` (`arXiv:2308.07563v1`):
  `polynomialKernel`, `parabolicKernel`, `isAveragingKernel_parabolicKernel`,
  `existsUnique_polynomial_averagingKernel`, `averagingKernel_nonempty`.
-/

public section

namespace Papers.arxiv_2308_07563

open MeasureTheory Set Function Filter intervalIntegral
open scoped Topology

/-! ### Averaging kernel space $\mathbb{K}^{-p, q}([a, b])$ -/

/-- A function $K : \mathbb{R} \to \mathbb{R}$ belongs to the averaging kernel class
$\mathbb{K}^{-p, q}([a, b])$ on $[a, b]$ ($0 < a < b$) if $K \in C^q([a, b])$ with
$K^{(l)}(a) = K^{(l)}(b) = 0$ for all $0 \le l \le q$, its $q$-th derivative admits a weak
derivative $K_{q+1} \in BV([a, b])$ satisfying $K^{(q)}(x) = \int_a^x K_{q+1}(s)\,ds$ on $[a, b]$
(satisfied in particular whenever $K \in C^{q+1}([a, b])$ with $K^{(q+1)} \in BV([a, b])$),
and its negative moments satisfy $\int_a^b K(x)\,dx = 1$ and $\int_a^b K(x) x^{-r}\,dx = 0$
for $1 \le r \le p$. -/
def IsAveragingKernelOn (p q : ℕ) (a b : ℝ) (K : ℝ → ℝ) : Prop :=
  0 < a ∧ a < b ∧
    ContDiffOn ℝ q K (Icc a b) ∧
    (∀ l ≤ q, iteratedDerivWithin l K (Icc a b) a = 0 ∧
      iteratedDerivWithin l K (Icc a b) b = 0) ∧
    (∃ K' : ℝ → ℝ, BoundedVariationOn K' (Icc a b) ∧
      ∀ x ∈ Icc a b, iteratedDerivWithin q K (Icc a b) x = ∫ s in a..x, K' s) ∧
    (∫ x in a..b, K x = 1) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ p → ∫ x in a..b, K x * (x ^ r)⁻¹ = 0)

theorem isAveragingKernelOn_def (p q : ℕ) (a b : ℝ) (K : ℝ → ℝ) :
    IsAveragingKernelOn p q a b K ↔
      0 < a ∧ a < b ∧
        ContDiffOn ℝ q K (Icc a b) ∧
        (∀ l ≤ q, iteratedDerivWithin l K (Icc a b) a = 0 ∧
          iteratedDerivWithin l K (Icc a b) b = 0) ∧
        (∃ K' : ℝ → ℝ, BoundedVariationOn K' (Icc a b) ∧
          ∀ x ∈ Icc a b, iteratedDerivWithin q K (Icc a b) x = ∫ s in a..x, K' s) ∧
        (∫ x in a..b, K x = 1) ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ p → ∫ x in a..b, K x * (x ^ r)⁻¹ = 0) := by
  rfl

/-- Membership in the unit-dyadic averaging kernel space $\mathbb{K}^{-p, q}([1, 2])$
(`averaging_kernels.tex`). -/
def IsAveragingKernel (p q : ℕ) (K : ℝ → ℝ) : Prop :=
  IsAveragingKernelOn p q 1 2 K

theorem isAveragingKernel_def (p q : ℕ) (K : ℝ → ℝ) :
    IsAveragingKernel p q K ↔ IsAveragingKernelOn p q 1 2 K := by
  rfl

/-- Continuity of any averaging kernel $K \in \mathbb{K}^{-p, q}([1, 2])$ on $[1, 2]$. -/
theorem IsAveragingKernel.continuousOn {p q : ℕ} {K : ℝ → ℝ} (hK : IsAveragingKernel p q K) :
    ContinuousOn K (Icc 1 2) :=
  hK.2.2.1.continuousOn

/-- Unit-mass property $\int_1^2 K(x)\,dx = 1$ for $K \in \mathbb{K}^{-p, q}([1, 2])$. -/
theorem IsAveragingKernel.integral_eq_one {p q : ℕ} {K : ℝ → ℝ} (hK : IsAveragingKernel p q K) :
    ∫ x in (1 : ℝ)..2, K x = 1 :=
  hK.2.2.2.2.2.1

/-- Vanishing negative moments $\int_1^2 K(x) x^{-r}\,dx = 0$ for $1 \le r \le p$. -/
theorem IsAveragingKernel.integral_inv_pow_eq_zero {p q : ℕ} {K : ℝ → ℝ}
    (hK : IsAveragingKernel p q K) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    ∫ x in (1 : ℝ)..2, K x * (x ^ r)⁻¹ = 0 :=
  hK.2.2.2.2.2.2 r hr1 hrp

/-- Any $C^{q+1}$ kernel on $[a, b]$ with endpoint-vanishing derivatives up to order $q$,
$K^{(q+1)} \in BV([a, b])$, unit integral, and vanishing negative moments up to order $p$
belongs to $\mathbb{K}^{-p, q}([a, b])$. -/
theorem isAveragingKernelOn_of_contDiffOn {p q : ℕ} {a b : ℝ} {K : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b)
    (hK : ContDiffOn ℝ (q + 1 : ℕ) K (Icc a b))
    (hzero : ∀ l ≤ q, iteratedDerivWithin l K (Icc a b) a = 0 ∧
      iteratedDerivWithin l K (Icc a b) b = 0)
    (hbv : BoundedVariationOn (iteratedDerivWithin (q + 1) K (Icc a b)) (Icc a b))
    (hmass : ∫ x in a..b, K x = 1)
    (hmom : ∀ r : ℕ, 1 ≤ r → r ≤ p → ∫ x in a..b, K x * (x ^ r)⁻¹ = 0) :
    IsAveragingKernelOn p q a b K := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rcases (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp hK with ⟨hKq, hdiff1⟩
  refine ⟨ha, hab, hKq, hzero, ⟨iteratedDerivWithin (q + 1) K (Icc a b), hbv, ?_⟩, hmass, hmom⟩
  intro x hx
  have hax : a ≤ x := hx.1
  rcases hax.eq_or_lt with rfl | hlt
  · simp [(hzero q le_rfl).1]
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hcont_q : ContinuousOn (iteratedDerivWithin q K (Icc a b)) (Icc a x) :=
    hdiff1.continuousOn.mono hsub
  have hderiv : ∀ y ∈ Ioo a x,
      HasDerivAt (iteratedDerivWithin q K (Icc a b))
        (iteratedDerivWithin (q + 1) K (Icc a b) y) y := by
    intro y hy
    have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin q K (Icc a b)) (Icc a b) y :=
      (hdiff1 y ⟨hy.1.le, hy.2.le.trans hx.2⟩).differentiableWithinAt one_ne_zero
    rw [iteratedDerivWithin_succ]
    exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
  have hcont' : ContinuousOn (iteratedDerivWithin (q + 1) K (Icc a b)) (uIcc a x) := by
    rw [uIcc_of_le hax, iteratedDerivWithin_succ]
    exact (hdiff1.continuousOn_derivWithin hu le_rfl).mono hsub
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont_q hderiv
    hcont'.intervalIntegrable
  rw [hint, (hzero q le_rfl).1, sub_zero]

/-- Rescaled kernel $K_\eta(x) = \frac{1}{\eta} K(x / \eta)$ on $[\eta, 2\eta]$. -/
noncomputable def rescaledKernel (K : ℝ → ℝ) (η : ℝ) (x : ℝ) : ℝ :=
  (1 / η) * K (x / η)

@[simp]
theorem rescaledKernel_apply (K : ℝ → ℝ) (η x : ℝ) :
    rescaledKernel K η x = (1 / η) * K (x / η) := by rfl

/-- Iterated derivative scaling on $[a, b] \mapsto [\eta a, \eta b]$ for $\eta > 0$. -/
private theorem iteratedDerivWithin_rescaled {K : ℝ → ℝ} {a b η : ℝ} {q : ℕ}
    (hab : a < b) (hη : 0 < η) (hK : ContDiffOn ℝ q K (Icc a b))
    {l : ℕ} (hl : l ≤ q) {x : ℝ} (hx : x ∈ Icc (η * a) (η * b)) :
    iteratedDerivWithin l (rescaledKernel K η) (Icc (η * a) (η * b)) x =
      (1 / η) ^ (l + 1) * iteratedDerivWithin l K (Icc a b) (x / η) := by
  have hu_eta : UniqueDiffOn ℝ (Icc (η * a) (η * b)) :=
    uniqueDiffOn_Icc (mul_lt_mul_of_pos_left hab hη)
  have hmaps : MapsTo (fun y ↦ η⁻¹ * y) (Icc (η * a) (η * b)) (Icc a b) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · calc a = η⁻¹ * (η * a) := by field_simp [hη.ne']
        _ ≤ η⁻¹ * y := mul_le_mul_of_nonneg_left hy.1 (inv_nonneg.mpr hη.le)
    · calc η⁻¹ * y ≤ η⁻¹ * (η * b) := mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr hη.le)
        _ = b := by field_simp [hη.ne']
  induction l generalizing x with
  | zero =>
    simp [rescaledKernel_apply]
  | succ m ih =>
    have hm : m ≤ q := Nat.le_of_succ_le hl
    have hKm : ContDiffOn ℝ (m + 1 : ℕ) K (Icc a b) := hK.of_le (by exact_mod_cast hl)
    have heq : EqOn (iteratedDerivWithin m (rescaledKernel K η) (Icc (η * a) (η * b)))
        (fun y ↦ (1 / η) ^ (m + 1) * iteratedDerivWithin m K (Icc a b) (η⁻¹ * y))
        (Icc (η * a) (η * b)) := by
      intro y hy
      simpa [div_eq_inv_mul] using ih hm hy
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx)]
    have hdiff_m : DifferentiableWithinAt ℝ (iteratedDerivWithin m K (Icc a b)) (Icc a b)
        (η⁻¹ * x) :=
      hKm.differentiableOn_iteratedDerivWithin (by norm_cast; exact Nat.lt_succ_self m)
        (uniqueDiffOn_Icc hab) _ (hmaps hx)
    have hcomp : DifferentiableWithinAt ℝ
        (fun y ↦ iteratedDerivWithin m K (Icc a b) (η⁻¹ * y))
        (Icc (η * a) (η * b)) x :=
      hdiff_m.comp x (differentiableWithinAt_id.const_mul η⁻¹) hmaps
    rw [derivWithin_const_mul _ hcomp]
    have hd := derivWithin.scomp x hdiff_m (differentiableWithinAt_id.const_mul η⁻¹) hmaps
    dsimp only [Function.comp_def] at hd
    rw [hd, derivWithin_const_mul _ differentiableWithinAt_id,
      derivWithin_id' _ _ (hu_eta _ hx), mul_one, ← iteratedDerivWithin_succ]
    simp only [div_eq_inv_mul]
    ring

/-- Scale invariance of $\mathbb{K}^{-p, q}$: for $\eta > 0$,
$K \in \mathbb{K}^{-p, q}([1, 2]) \iff K_\eta \in \mathbb{K}^{-p, q}([\eta, 2\eta])$
(`averaging_kernels.tex`, lines 104--105). -/
theorem isAveragingKernel_iff_rescaledKernel {p q : ℕ} {K : ℝ → ℝ} {η : ℝ} (hη : 0 < η) :
    IsAveragingKernel p q K ↔
      IsAveragingKernelOn p q η (2 * η) (rescaledKernel K η) := by
  have forward : ∀ {a b : ℝ} {G : ℝ → ℝ} {s : ℝ}, 0 < s →
      IsAveragingKernelOn p q a b G →
      IsAveragingKernelOn p q (s * a) (s * b) (rescaledKernel G s) := by
    intro a b G s hs hG
    rcases hG with ⟨ha, hab, hGq, hzero, ⟨G', hG'bv, hG'int⟩, hmass, hmom⟩
    have hsa : 0 < s * a := mul_pos hs ha
    have hsab : s * a < s * b := mul_lt_mul_of_pos_left hab hs
    have hmaps : MapsTo (fun y ↦ y / s) (Icc (s * a) (s * b)) (Icc a b) := by
      intro y hy
      exact ⟨(le_div_iff₀ hs).mpr (by linarith [hy.1]),
        (div_le_iff₀ hs).mpr (by linarith [hy.2])⟩
    have hcont_res : ContDiffOn ℝ q (rescaledKernel G s) (Icc (s * a) (s * b)) := by
      have hdiv : ContDiffOn ℝ q (fun y ↦ y / s) (Icc (s * a) (s * b)) :=
        contDiffOn_id.div_const s
      exact (hGq.comp hdiv hmaps).const_smul (1 / s)
    refine ⟨hsa, hsab, hcont_res, ?_, ?_, ?_, ?_⟩
    · intro l hl
      have hxa : s * a ∈ Icc (s * a) (s * b) := left_mem_Icc.mpr hsab.le
      have hxb : s * b ∈ Icc (s * a) (s * b) := right_mem_Icc.mpr hsab.le
      rw [iteratedDerivWithin_rescaled hab hs hGq hl hxa,
        iteratedDerivWithin_rescaled hab hs hGq hl hxb]
      have hda : s * a / s = a := mul_div_cancel_left₀ a hs.ne'
      have hdb : s * b / s = b := mul_div_cancel_left₀ b hs.ne'
      rw [hda, hdb, (hzero l hl).1, (hzero l hl).2]
      simp
    · refine ⟨fun y ↦ (1 / s) ^ (q + 2) * G' (y / s), ?_, ?_⟩
      · have hmono : MonotoneOn (fun y ↦ y / s) (Icc (s * a) (s * b)) :=
          fun x _ y _ hxy ↦ div_le_div_of_nonneg_right hxy hs.le
        have hbv_comp : BoundedVariationOn (fun y ↦ G' (y / s)) (Icc (s * a) (s * b)) :=
          ne_top_of_le_ne_top hG'bv
            (eVariationOn.comp_le_of_monotoneOn G' (fun y ↦ y / s) hmono hmaps)
        have hbv_const : BoundedVariationOn (fun _ : ℝ ↦ (1 / s) ^ (q + 2))
            (Icc (s * a) (s * b)) := by
          simp [BoundedVariationOn, eVariationOn]
        exact hbv_const.mul hbv_comp
      · intro x hx
        rw [iteratedDerivWithin_rescaled hab hs hGq le_rfl hx, hG'int (x / s) (hmaps hx)]
        have hsub := intervalIntegral.integral_comp_div (a := s * a) (b := x) G' hs.ne'
        rw [mul_div_cancel_left₀ a hs.ne', smul_eq_mul] at hsub
        rw [intervalIntegral.integral_const_mul, hsub, pow_succ (1 / s) (q + 1)]
        have h1 : 1 / s * s = 1 := one_div_mul_cancel hs.ne'
        calc (1 / s) ^ (q + 1) * ∫ y in a..(x / s), G' y
            = (1 / s) ^ (q + 1) * ((1 / s * s) * ∫ y in a..(x / s), G' y) := by rw [h1, one_mul]
          _ = (1 / s) ^ (q + 1) * (1 / s) * (s * ∫ y in a..(x / s), G' y) := by ring
    · have hsub := intervalIntegral.integral_comp_div (a := s * a) (b := s * b) G hs.ne'
      rw [mul_div_cancel_left₀ a hs.ne', mul_div_cancel_left₀ b hs.ne', smul_eq_mul] at hsub
      simp only [rescaledKernel_apply]
      rw [intervalIntegral.integral_const_mul, hsub, hmass]
      field_simp [hs.ne']
    · intro r hr1 hrp
      have hrew : (∫ x in (s * a)..(s * b), rescaledKernel G s x * (x ^ r)⁻¹) =
          (1 / s) ^ (r + 1) * ∫ x in (s * a)..(s * b), G (x / s) * ((x / s) ^ r)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (μ := volume) (fun x _ ↦ ?_)
        rw [rescaledKernel_apply, div_pow x s r, inv_div, div_eq_mul_inv (s ^ r) (x ^ r),
          pow_succ (1 / s) r, one_div_pow]
        have hsr : (s ^ r)⁻¹ * s ^ r = 1 := inv_mul_cancel₀ (pow_ne_zero r hs.ne')
        calc 1 / s * G (x / s) * (x ^ r)⁻¹
            = 1 / s * ((s ^ r)⁻¹ * s ^ r) * G (x / s) * (x ^ r)⁻¹ := by rw [hsr, mul_one]
          _ = 1 / s ^ r * (1 / s) * (G (x / s) * (s ^ r * (x ^ r)⁻¹)) := by
              rw [one_div (s ^ r)]; ring
      rw [hrew]
      have hsub := intervalIntegral.integral_comp_div (a := s * a) (b := s * b)
        (fun u ↦ G u * (u ^ r)⁻¹) hs.ne'
      rw [mul_div_cancel_left₀ a hs.ne', mul_div_cancel_left₀ b hs.ne', smul_eq_mul] at hsub
      rw [hsub, hmom r hr1 hrp, mul_zero, mul_zero]
  constructor
  · intro hK
    have h1 := forward hη hK
    simpa [IsAveragingKernel, mul_one, mul_comm η 2] using h1
  · intro hKη
    have hKη' : IsAveragingKernelOn p q (η * 1) (η * 2) (rescaledKernel K η) := by
      simpa [mul_one, mul_comm 2 η] using hKη
    have hinv := forward (inv_pos.mpr hη) hKη'
    have h1 : η⁻¹ * (η * 1) = 1 := by field_simp [hη.ne']
    have h2 : η⁻¹ * (η * 2) = 2 := by field_simp [hη.ne']
    have hfun : rescaledKernel (rescaledKernel K η) η⁻¹ = K := by
      funext x
      simp only [rescaledKernel_apply]
      have hx : x / η⁻¹ / η = x := by field_simp [hη.ne']
      rw [hx]
      field_simp [hη.ne']
    rw [h1, h2, hfun] at hinv
    exact hinv

/-! ### Polynomial kernel construction -/

/-- Polynomial averaging kernel ansatz
$K(x) = (x - 1)^{q+1} (x - 2)^{q+1} \sum_{j=0}^p a_j x^j$
from `averaging_kernels.tex`, `\label{eq:kernel_form}`. -/
def polynomialKernel (p q : ℕ) (a : Fin (p + 1) → ℝ) (x : ℝ) : ℝ :=
  (x - 1) ^ (q + 1) * (x - 2) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)

@[simp]
theorem polynomialKernel_apply (p q : ℕ) (a : Fin (p + 1) → ℝ) (x : ℝ) :
    polynomialKernel p q a x =
      (x - 1) ^ (q + 1) * (x - 2) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ) := by rfl

/-- Explicit parabolic averaging kernel $K(x) = -6 (x - 1)(x - 2) \in \mathbb{K}^{0, 0}([1, 2])$. -/
def parabolicKernel (x : ℝ) : ℝ :=
  -6 * (x - 1) * (x - 2)

@[simp]
theorem parabolicKernel_apply (x : ℝ) :
    parabolicKernel x = -6 * (x - 1) * (x - 2) := by rfl

private theorem contDiff_polynomialKernel {n : ℕ} (p q : ℕ) (a : Fin (p + 1) → ℝ) :
    ContDiff ℝ n (polynomialKernel p q a) := by
  have h1 : ContDiff ℝ n (fun x : ℝ ↦ (x - 1) ^ (q + 1)) :=
    (contDiff_id.sub contDiff_const).pow (q + 1)
  have h2 : ContDiff ℝ n (fun x : ℝ ↦ (x - 2) ^ (q + 1)) :=
    (contDiff_id.sub contDiff_const).pow (q + 1)
  have h3 : ContDiff ℝ n (fun x : ℝ ↦ ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (j : ℕ))
  exact (h1.mul h2).mul h3

/-- Iterated derivative up to order $q$ of $(x - x_0)^{q+1} g(x)$ vanishes at $x_0$. -/
private theorem iteratedDeriv_factor_pow_eq_zero {q : ℕ} {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ q g) {l : ℕ} (hl : l ≤ q) :
    iteratedDeriv l (fun x ↦ (x - x₀) ^ (q + 1) * g x) x₀ = 0 := by
  have hf : ContDiff ℝ l (fun x ↦ (x - x₀) ^ (q + 1)) :=
    (contDiff_id.sub contDiff_const).pow (q + 1)
  have hgl : ContDiff ℝ l g := hg.of_le (by exact_mod_cast hl)
  have hmul := iteratedDeriv_fun_mul (x := x₀) (n := l) hf.contDiffAt hgl.contDiffAt
  rw [hmul]
  refine Finset.sum_eq_zero (fun i hi ↦ ?_)
  have hi_le : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hshift := congrFun (iteratedDeriv_comp_sub_const i (fun y : ℝ ↦ y ^ (q + 1)) x₀) x₀
  rw [hshift, sub_self, iteratedDeriv_pow]
  have hpos : q + 1 - i ≠ 0 := by omega
  rw [zero_pow hpos, mul_zero, mul_zero, zero_mul]

private theorem polynomialKernel_regularity (p q : ℕ) (a : Fin (p + 1) → ℝ) :
    ContDiffOn ℝ (q + 1 : ℕ) (polynomialKernel p q a) (Icc 1 2) ∧
      (∀ l ≤ q, iteratedDerivWithin l (polynomialKernel p q a) (Icc 1 2) 1 = 0 ∧
        iteratedDerivWithin l (polynomialKernel p q a) (Icc 1 2) 2 = 0) ∧
      BoundedVariationOn (iteratedDerivWithin (q + 1) (polynomialKernel p q a) (Icc 1 2))
        (Icc 1 2) := by
  have hcd_q1 : ContDiff ℝ (q + 1 : ℕ) (polynomialKernel p q a) :=
    contDiff_polynomialKernel p q a
  have hcd_q2 : ContDiff ℝ ((q + 1) + 1 : ℕ) (polynomialKernel p q a) :=
    contDiff_polynomialKernel p q a
  have hu : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc one_lt_two
  refine ⟨hcd_q1.contDiffOn, ?_, ?_⟩
  · intro l hl
    have hcd_l : ContDiff ℝ l (polynomialKernel p q a) :=
      hcd_q1.of_le (by exact_mod_cast Nat.le_succ_of_le hl)
    have h1_eq : iteratedDerivWithin l (polynomialKernel p q a) (Icc 1 2) 1 =
        iteratedDeriv l (polynomialKernel p q a) 1 :=
      iteratedDerivWithin_eq_iteratedDeriv hu hcd_l.contDiffAt (left_mem_Icc.mpr one_lt_two.le)
    have h2_eq : iteratedDerivWithin l (polynomialKernel p q a) (Icc 1 2) 2 =
        iteratedDeriv l (polynomialKernel p q a) 2 :=
      iteratedDerivWithin_eq_iteratedDeriv hu hcd_l.contDiffAt (right_mem_Icc.mpr one_lt_two.le)
    rw [h1_eq, h2_eq]
    have hg1 : ContDiff ℝ q (fun x : ℝ ↦
        (x - 2) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) :=
      ((contDiff_id.sub contDiff_const).pow (q + 1)).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (j : ℕ)))
    have hg2 : ContDiff ℝ q (fun x : ℝ ↦
        (x - 1) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) :=
      ((contDiff_id.sub contDiff_const).pow (q + 1)).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (j : ℕ)))
    have heq1 : polynomialKernel p q a = fun x ↦
        (x - 1) ^ (q + 1) * ((x - 2) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) := by
      ext x; simp [polynomialKernel_apply, mul_assoc]
    have heq2 : polynomialKernel p q a = fun x ↦
        (x - 2) ^ (q + 1) * ((x - 1) ^ (q + 1) * ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) := by
      ext x; simp [polynomialKernel_apply]; ring
    exact ⟨by rw [heq1]; exact iteratedDeriv_factor_pow_eq_zero hg1 hl,
      by rw [heq2]; exact iteratedDeriv_factor_pow_eq_zero hg2 hl⟩
  · rcases (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp hcd_q2.contDiffOn
      with ⟨_, hsm⟩
    have hsm' : ContDiffOn ℝ 1
        (iteratedDerivWithin (q + 1) (polynomialKernel p q a) (Icc 1 2)) (uIcc 1 2) := by
      rwa [uIcc_of_le one_lt_two.le]
    simpa [uIcc_of_le one_lt_two.le] using hsm'.absolutelyContinuousOnInterval.boundedVariationOn

/-- The explicit parabolic kernel $-6(x-1)(x-2)$ belongs to $\mathbb{K}^{0, 0}([1, 2])$. -/
theorem isAveragingKernel_parabolicKernel : IsAveragingKernel 0 0 parabolicKernel := by
  have heq : parabolicKernel = polynomialKernel 0 0 (fun _ ↦ -6) := by
    ext x; simp [parabolicKernel_apply, polynomialKernel_apply]; ring
  rw [heq]
  rcases polynomialKernel_regularity 0 0 (fun _ ↦ -6) with ⟨hcd, hzero, hbv⟩
  refine isAveragingKernelOn_of_contDiffOn zero_lt_one one_lt_two hcd hzero hbv ?_ ?_
  · rw [← heq]
    have hderiv : ∀ x ∈ uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3 + 9 * t ^ 2 - 12 * t) (parabolicKernel x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3) (-2 * ((3 : ℝ) * x ^ (3 - 1))) x :=
        (hasDerivAt_pow 3 x).const_mul (-2)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 9 * t ^ 2) (9 * ((2 : ℝ) * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul 9
      have hd3 : HasDerivAt (fun t : ℝ ↦ 12 * t) (12 * 1) x :=
        (hasDerivAt_id x).const_mul 12
      exact ((hd1.add hd2).sub hd3).congr_deriv (by simp [parabolicKernel_apply]; ring)
    have hint : IntervalIntegrable parabolicKernel volume 1 2 := by
      rw [heq]
      exact (contDiff_polynomialKernel (n := 0) 0 0 (fun _ ↦ -6)).continuous.intervalIntegrable 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · intro r hr1 hr0
    omega

/-- Existence and uniqueness of coefficients $a_0, \ldots, a_p \in \mathbb{R}$ such that the
polynomial kernel $K(x) = (x - 1)^{q+1}(x - 2)^{q+1} \sum_{j=0}^p a_j x^j$ belongs to
$\mathbb{K}^{-p, q}([1, 2])$ for every $p, q \in \mathbb{N}$
(`averaging_kernels.tex`). -/
theorem existsUnique_polynomial_averagingKernel (p q : ℕ) :
    ∃! a : Fin (p + 1) → ℝ, IsAveragingKernel p q (polynomialKernel p q a) := by
  let w : ℝ → ℝ := fun x ↦ (x - 1) ^ (q + 1) * (2 - x) ^ (q + 1) * (x ^ p)⁻¹
  have hw_cont : ContinuousOn w (Icc 1 2) := by
    refine (((continuousOn_id.sub continuousOn_const).pow (q + 1)).mul
      ((continuousOn_const.sub continuousOn_id).pow (q + 1))).mul ?_
    exact (continuousOn_id.pow p).inv₀ (fun x hx ↦ pow_ne_zero p (by simp; linarith [hx.1]))
  have hw_pos : ∀ x ∈ Ioo (1 : ℝ) 2, 0 < w x := by
    intro x hx
    have h1 : 0 < x - 1 := by linarith [hx.1]
    have h2 : 0 < 2 - x := by linarith [hx.2]
    have h3 : 0 < x := by linarith [hx.1]
    exact mul_pos (mul_pos (pow_pos h1 _) (pow_pos h2 _)) (inv_pos.mpr (pow_pos h3 p))
  have hpoly_int : ∀ (a : Fin (p + 1) → ℝ) (r : ℕ),
      ContinuousOn (fun x ↦ polynomialKernel p q a x * (x ^ r)⁻¹) (Icc 1 2) := by
    intro a r
    refine (contDiff_polynomialKernel (n := 0) p q a).continuous.continuousOn.mul ?_
    exact (continuousOn_id.pow r).inv₀ (fun x hx ↦ pow_ne_zero r (by simp; linarith [hx.1]))
  let L : (Fin (p + 1) → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) :=
    { toFun := fun a i ↦ ∫ x in (1 : ℝ)..2, polynomialKernel p q a x * (x ^ (i : ℕ))⁻¹
      map_add' := fun a b ↦ by
        ext i
        have hca : ContinuousOn
            (fun x ↦ polynomialKernel p q a x * (x ^ (i : ℕ))⁻¹) (uIcc 1 2) := by
          rw [uIcc_of_le one_lt_two.le]; exact hpoly_int a i
        have hcb : ContinuousOn
            (fun x ↦ polynomialKernel p q b x * (x ^ (i : ℕ))⁻¹) (uIcc 1 2) := by
          rw [uIcc_of_le one_lt_two.le]; exact hpoly_int b i
        have hsum : (fun x ↦ polynomialKernel p q (a + b) x * (x ^ (i : ℕ))⁻¹) =
            (fun x ↦ polynomialKernel p q a x * (x ^ (i : ℕ))⁻¹ +
              polynomialKernel p q b x * (x ^ (i : ℕ))⁻¹) := by
          ext x
          simp only [polynomialKernel_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        rw [hsum]
        exact intervalIntegral.integral_add (μ := volume) (a := (1 : ℝ)) (b := 2)
          hca.intervalIntegrable hcb.intervalIntegrable
      map_smul' := fun c a ↦ by
        ext i
        have hsm : (fun x ↦ polynomialKernel p q (c • a) x * (x ^ (i : ℕ))⁻¹) =
            fun x ↦ c * (polynomialKernel p q a x * (x ^ (i : ℕ))⁻¹) := by
          ext x
          simp only [polynomialKernel_apply, Pi.smul_apply, smul_eq_mul]
          have hcsum : (∑ x_1 : Fin (p + 1), c * a x_1 * x ^ (x_1 : ℕ)) =
              c * ∑ x_1 : Fin (p + 1), a x_1 * x ^ (x_1 : ℕ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
          rw [hcsum]; ring
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [hsm, intervalIntegral.integral_const_mul] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    let P : Polynomial ℝ := ∑ j : Fin (p + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
    have hP_eval : ∀ x : ℝ, P.eval x = ∑ j : Fin (p + 1), a j * x ^ (j : ℕ) := by
      intro x
      change Polynomial.eval₂AddMonoidHom (RingHom.id ℝ) x P = _
      simp only [P, map_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have hP_cont : Continuous (fun x ↦ P.eval x) := by
      simp_rw [hP_eval]
      fun_prop
    have hint_zero : ∫ x in (1 : ℝ)..2, w x * (P.eval x) ^ 2 = 0 := by
      have hid : ∀ x ∈ uIcc (1 : ℝ) 2,
          (-1 : ℝ) ^ (q + 1) * (w x * (P.eval x) ^ 2) =
            ∑ k : Fin (p + 1), a k *
              (polynomialKernel p q a x * (x ^ (p - (k : ℕ)))⁻¹) := by
        intro x hx
        rw [uIcc_of_le one_lt_two.le] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        have hsign : (x - 2) ^ (q + 1) = (-1 : ℝ) ^ (q + 1) * (2 - x) ^ (q + 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [hP_eval x]
        simp only [polynomialKernel_apply, w, hsign]
        have hsum_x : (x ^ p)⁻¹ * ∑ k : Fin (p + 1), a k * x ^ (k : ℕ) =
            ∑ k : Fin (p + 1), a k * (x ^ (p - (k : ℕ)))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          have hk : (k : ℕ) ≤ p := Nat.le_of_lt_succ k.isLt
          have hpow : x ^ p = x ^ (k : ℕ) * x ^ (p - (k : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le hk]
          rw [hpow, mul_inv]
          have hxk : x ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hx0
          field_simp [hxk]
        calc (-1 : ℝ) ^ (q + 1) *
              ((x - 1) ^ (q + 1) * (2 - x) ^ (q + 1) * (x ^ p)⁻¹ *
                (∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) ^ 2)
            = ((x - 1) ^ (q + 1) * ((-1 : ℝ) ^ (q + 1) * (2 - x) ^ (q + 1)) *
                ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) *
                ((x ^ p)⁻¹ * ∑ k : Fin (p + 1), a k * x ^ (k : ℕ)) := by ring
          _ = ((x - 1) ^ (q + 1) * ((-1 : ℝ) ^ (q + 1) * (2 - x) ^ (q + 1)) *
                ∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) *
                ∑ k : Fin (p + 1), a k * (x ^ (p - (k : ℕ)))⁻¹ := by rw [hsum_x]
          _ = ∑ k : Fin (p + 1), a k *
                ((x - 1) ^ (q + 1) * ((-1 : ℝ) ^ (q + 1) * (2 - x) ^ (q + 1)) *
                  (∑ j : Fin (p + 1), a j * x ^ (j : ℕ)) * (x ^ (p - (k : ℕ)))⁻¹) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      have hint_lhs := intervalIntegral.integral_congr (μ := volume) hid
      rw [intervalIntegral.integral_const_mul] at hint_lhs
      have hint_rhs : (∫ x in (1 : ℝ)..2, ∑ k : Fin (p + 1), a k *
          (polynomialKernel p q a x * (x ^ (p - (k : ℕ)))⁻¹)) = 0 := by
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero (fun k _ ↦ ?_)
          rw [intervalIntegral.integral_const_mul]
          let idx : Fin (p + 1) := ⟨p - (k : ℕ), by omega⟩
          have hLk : L a idx = 0 := by rw [ha]; rfl
          simpa [L, idx] using mul_eq_zero_of_right (a k) hLk
        · intro k _
          have hc : ContinuousOn (fun x ↦ a k * (polynomialKernel p q a x *
              (x ^ (p - (k : ℕ)))⁻¹)) (uIcc 1 2) := by
            rw [uIcc_of_le one_lt_two.le]
            exact continuousOn_const.mul (hpoly_int a (p - (k : ℕ)))
          exact hc.intervalIntegrable
      rw [hint_rhs] at hint_lhs
      have hne : (-1 : ℝ) ^ (q + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hint_lhs).resolve_left hne
    have hvanish : ∀ x ∈ Ioo (1 : ℝ) 2, P.eval x = 0 := by
      intro x₀ hx₀
      by_contra hne0
      let g_wp : ℝ → ℝ := fun x ↦ w x * (P.eval x) ^ 2
      have hpos₀ : 0 < g_wp x₀ := mul_pos (hw_pos x₀ hx₀) (sq_pos_of_ne_zero hne0)
      have hcont_wp : ContinuousOn g_wp (Icc 1 2) :=
        hw_cont.mul ((hP_cont.pow 2).continuousOn)
      have hcont_at : ContinuousAt g_wp x₀ :=
        hcont_wp.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
      have hev : ∀ᶠ x in 𝓝 x₀, g_wp x₀ / 2 < g_wp x :=
        hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos₀))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      let c := max 1 (x₀ - δ / 2)
      let d := min 2 (x₀ + δ / 2)
      have hcd_lt : c < d := by
        simp only [c, d]
        exact max_lt (lt_min one_lt_two (by linarith [hx₀.1]))
          (lt_min (by linarith [hx₀.2]) (by linarith))
      have h1c : 1 ≤ c := le_max_left _ _
      have hd2 : d ≤ 2 := min_le_left _ _
      have hint : ∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 2 →
          IntervalIntegrable g_wp volume s₁ s₂ := by
        intro s₁ s₂ hs1 hs12 hs2
        have hc : ContinuousOn g_wp (uIcc s₁ s₂) := by
          rw [uIcc_of_le hs12]
          exact hcont_wp.mono (Icc_subset_Icc hs1 hs2)
        exact hc.intervalIntegrable
      have hnonneg : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ g_wp x := by
        intro x hx
        have hw0 : 0 ≤ w x := mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hx.1]) _)
          (pow_nonneg (by linarith [hx.2]) _)) (inv_nonneg.mpr (pow_nonneg (by linarith [hx.1]) _))
        exact mul_nonneg hw0 (sq_nonneg _)
      have hint_1c : 0 ≤ ∫ x in (1 : ℝ)..c, g_wp x :=
        intervalIntegral.integral_nonneg h1c (fun x hx ↦
          hnonneg x ⟨hx.1, hx.2.trans (hcd_lt.le.trans hd2)⟩)
      have hint_d2 : 0 ≤ ∫ x in d..2, g_wp x :=
        intervalIntegral.integral_nonneg hd2 (fun x hx ↦
          hnonneg x ⟨(h1c.trans hcd_lt.le).trans hx.1, hx.2⟩)
      have hint_cd : (d - c) * (g_wp x₀ / 2) ≤ ∫ x in c..d, g_wp x := by
        have hconst : (d - c) * (g_wp x₀ / 2) = ∫ _ in c..d, (g_wp x₀ / 2) := by simp; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hcd_lt.le intervalIntegrable_const
          (hint c d h1c hcd_lt.le hd2) (fun x hx ↦ (hball ?_).le)
        rw [Real.dist_eq, abs_lt]
        constructor <;> simp only [c, d] at hx <;>
          linarith [hx.1, hx.2, le_max_right 1 (x₀ - δ / 2), min_le_right 2 (x₀ + δ / 2)]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint 1 c le_rfl h1c (hcd_lt.le.trans hd2)) (hint c d h1c hcd_lt.le hd2)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint 1 d le_rfl (h1c.trans hcd_lt.le) hd2)
        (hint d 2 (h1c.trans hcd_lt.le) hd2 le_rfl)
      have hpos_cd : 0 < (d - c) * (g_wp x₀ / 2) :=
        mul_pos (sub_pos.mpr hcd_lt) (half_pos hpos₀)
      change ∫ x in (1 : ℝ)..2, g_wp x = 0 at hint_zero
      linarith
    have hP0 : P = 0 := by
      by_contra hPne
      have hfin : {x : ℝ | Polynomial.IsRoot P x}.Finite := Polynomial.finite_setOfPred_isRoot hPne
      have hsub : Ioo (1 : ℝ) 2 ⊆ {x : ℝ | Polynomial.IsRoot P x} := fun x hx ↦ hvanish x hx
      exact Set.Ioo_infinite one_lt_two (hfin.subset hsub)
    ext j
    have hcoeff : (Polynomial.lcoeff ℝ (j : ℕ)) P = a j := by
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hcoeff, hP0, map_zero]
    rfl
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let target : Fin (p + 1) → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  obtain ⟨a, ha_eq⟩ := hL_bij.2 target
  refine ⟨a, ?_, ?_⟩
  · rcases polynomialKernel_regularity p q a with ⟨hcd, hzero, hbv⟩
    refine isAveragingKernelOn_of_contDiffOn zero_lt_one one_lt_two hcd hzero hbv ?_ ?_
    · have h0 : L a ⟨0, Nat.zero_lt_succ p⟩ = target ⟨0, Nat.zero_lt_succ p⟩ :=
        congrFun ha_eq ⟨0, Nat.zero_lt_succ p⟩
      simpa [L, target] using h0
    · intro r hr1 hrp
      have hr : L a ⟨r, Nat.lt_succ_of_le hrp⟩ = target ⟨r, Nat.lt_succ_of_le hrp⟩ :=
        congrFun ha_eq ⟨r, Nat.lt_succ_of_le hrp⟩
      have hr_ne : r ≠ 0 := by omega
      simpa [L, target, hr_ne] using hr
  · intro b hb
    apply hL_inj
    rw [ha_eq]
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_zero : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
      subst hi_zero
      simpa [L, target] using hb.integral_eq_one
    · have hmom := hb.integral_inv_pow_eq_zero hipos (Nat.le_of_lt_succ i.isLt)
      have hne : (i : ℕ) ≠ 0 := hipos.ne'
      change ∫ x in (1 : ℝ)..2, polynomialKernel p q b x * (x ^ (i : ℕ))⁻¹ =
        if (i : ℕ) = 0 then 1 else 0
      simp only [hne, ↓reduceIte]
      exact hmom

/-- Non-vacuity: the averaging kernel space $\mathbb{K}^{-p, q}([1, 2])$ is nonempty for every pair
of nonnegative integers $p, q \in \mathbb{N}$. -/
theorem averagingKernel_nonempty (p q : ℕ) : ∃ K : ℝ → ℝ, IsAveragingKernel p q K := by
  obtain ⟨a, ha, -⟩ := existsUnique_polynomial_averagingKernel p q
  exact ⟨polynomialKernel p q a, ha⟩

end Papers.arxiv_2308_07563
