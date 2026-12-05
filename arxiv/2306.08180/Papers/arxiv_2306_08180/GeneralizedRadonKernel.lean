module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.EvenCosine
public import Papers.arxiv_2306_08180.GeneralizedAbel
public import Papers.arxiv_2306_08180.RadonDefs

import PaperLib.Analysis.MvPolynomial.SphericalZonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generalized Radon Smooth Volterra Carrier and Kernel Regularity

This module sets up the Section 4.2 smooth Volterra kernel carrier `HasSmoothOnVolterra`
($C^\infty(T_0)$), closure laws (`.const`, `.fst`, `.snd`, `.add`, `.sub`, `.neg`, `.mul`,
`.pow`, `.div`, `.sqrt`, `.comp_cos`, `.comp_sinc`), the generalized Abel exponents
`generalizedRadonAlpha`, `generalizedRadonOrder`, `generalizedRadonBeta`, the smooth kernel
factors `generalizedRadonK1`, `generalizedRadonK3`, `generalizedRadonKernel`, and the diagonal
nonvanishing and zonal exponential integral identities used in `GeneralizedRadonReduction`.

## Main declarations

* `Papers.arxiv_2306_08180.HasSmoothOnVolterra`,
  `Papers.arxiv_2306_08180.volterraSndDeriv`,
  `Papers.arxiv_2306_08180.HasSmoothOnVolterra.hasSmoothVolterraDerivs`,
  `Papers.arxiv_2306_08180.hasDerivAt_snd_of_contDiffOn_open`.
* `Papers.arxiv_2306_08180.generalizedRadonAlpha`,
  `Papers.arxiv_2306_08180.generalizedRadonOrder`,
  `Papers.arxiv_2306_08180.generalizedRadonBeta`.
* `Papers.arxiv_2306_08180.generalizedRadonK1`,
  `Papers.arxiv_2306_08180.generalizedRadonK3`,
  `Papers.arxiv_2306_08180.generalizedRadonKernel`,
  `Papers.arxiv_2306_08180.hasSmoothVolterraDerivs_generalizedRadonKernel`,
  `Papers.arxiv_2306_08180.generalizedRadonKernel_diag_ne_zero`,
  `Papers.arxiv_2306_08180.weight_mul_rpow_eq_k3`,
  `Papers.arxiv_2306_08180.sphere_exp_integral_eq_k1`,
  `Papers.arxiv_2306_08180.two_exp_integral_eq_k1`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.2):
  `\label{gen_anti}`, `\label{gen_thm}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Open-neighborhood smoothness carrier (`HasSmoothOnVolterra`) -/

/-- A function `ν : ℝ × ℝ → ℝ` belongs to `C^∞(T_0)` (`HasSmoothOnVolterra a b ν`) when it
extends `C^∞`-smoothly to some open neighborhood `U` containing `volterraTriangle 0 a b`. -/
def HasSmoothOnVolterra (a b : ℝ) (ν : ℝ × ℝ → ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ volterraTriangle 0 a b ⊆ U ∧ ContDiffOn ℝ ⊤ ν U

/-- Definitional unfolding of `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra_def (a b : ℝ) (ν : ℝ × ℝ → ℝ) :
    HasSmoothOnVolterra a b ν ↔
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ volterraTriangle 0 a b ⊆ U ∧ ContDiffOn ℝ ⊤ ν U := by
  rfl

/-- Characterization equivalence for `HasSmoothOnVolterra`. -/
@[simp, grind =]
theorem HasSmoothOnVolterra_iff (a b : ℝ) (ν : ℝ × ℝ → ℝ) :
    HasSmoothOnVolterra a b ν ↔
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ volterraTriangle 0 a b ⊆ U ∧ ContDiffOn ℝ ⊤ ν U := by
  rfl

/-- Second-variable partial derivative `∂_ω ν (p, ω)` of `ν : ℝ × ℝ → ℝ`. -/
def volterraSndDeriv (ν : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ ν q (0, 1)

/-- Definitional unfolding of `volterraSndDeriv`. -/
theorem volterraSndDeriv_def (ν : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    volterraSndDeriv ν q = fderiv ℝ ν q (0, 1) := by rfl

/-- Evaluation formula for `volterraSndDeriv`. -/
@[simp, grind =]
theorem volterraSndDeriv_apply (ν : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    volterraSndDeriv ν q = fderiv ℝ ν q (0, 1) := by rfl

/-- Extracting `ContDiffOn ℝ ⊤ ν (volterraTriangle 0 a b)` from `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.contDiffOn_volterraTriangle {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) : ContDiffOn ℝ ⊤ ν (volterraTriangle 0 a b) :=
  let ⟨_, _, hTU, hC⟩ := hν
  hC.mono hTU

/-- Extracting continuity on `volterraTriangle 0 a b` from `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.continuousOn {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) : ContinuousOn ν (volterraTriangle 0 a b) :=
  hν.contDiffOn_volterraTriangle.continuousOn

private lemma hasSmoothVolterraDerivs_of_contDiffOn_open_zero {a b : ℝ} (m : ℕ)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hTU : volterraTriangle 0 a b ⊆ U)
    {K : ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ⊤ K U) : HasSmoothVolterraDerivs 0 a b m K := by
  let D : ℕ → ℝ × ℝ → ℝ := Nat.rec K (fun _ f q ↦ fderiv ℝ f q (1, 0))
  have hD_smooth : ∀ i : ℕ, ContDiffOn ℝ ⊤ (D i) U := by
    intro i
    induction i with
    | zero => exact hK
    | succ i ih =>
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (ih.fderiv_of_isOpen (m := (⊤ : WithTop ℕ∞)) hU_open le_top)
  refine HasSmoothVolterraDerivs.of_hasDerivWithinAt_seq (Or.inl rfl) D (fun _ ↦ rfl)
    (fun i _ ↦ (hD_smooth i).continuousOn.mono hTU) fun i _ p ω hpω ↦ ?_
  have hfdiff : DifferentiableAt ℝ (D i) (p, ω) :=
    ((hD_smooth i).differentiableOn (by simp)).differentiableAt
      (hU_open.mem_nhds (hTU (mem_volterraOffDiag.mp hpω).1))
  exact (((hfdiff.hasFDerivAt.comp p
    ((hasDerivAt_id p).hasFDerivAt.prodMk
      (hasDerivAt_const p ω).hasFDerivAt)).hasDerivAt).hasDerivWithinAt).congr_deriv
    (by simp; rfl)

/-- Every `HasSmoothOnVolterra a b ν` kernel satisfies `HasSmoothVolterraDerivs 0 a b m ν` for
all orders `m : ℕ`. -/
theorem HasSmoothOnVolterra.hasSmoothVolterraDerivs {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) (m : ℕ) : HasSmoothVolterraDerivs 0 a b m ν :=
  let ⟨_, hU, hTU, hC⟩ := hν
  hasSmoothVolterraDerivs_of_contDiffOn_open_zero m hU hTU hC

/-- Closure of `HasSmoothOnVolterra` under `volterraSndDeriv`. -/
theorem HasSmoothOnVolterra.volterraSndDeriv {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) : HasSmoothOnVolterra a b (volterraSndDeriv ν) :=
  let ⟨U, hU, hTU, hC⟩ := hν
  ⟨U, hU, hTU, (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
    (hC.fderiv_of_isOpen (m := (⊤ : WithTop ℕ∞)) hU le_top)⟩

/-- For any `(p, ω) ∈ U` where `U` is an open witness of `HasSmoothOnVolterra`, `u ↦ ν (p, u)`
has derivative `volterraSndDeriv ν (p, ω)` at `ω`. -/
theorem hasDerivAt_snd_of_contDiffOn_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ν : ℝ × ℝ → ℝ}
    (hC : ContDiffOn ℝ ⊤ ν U) {p ω : ℝ} (hpω : (p, ω) ∈ U) :
    HasDerivAt (fun u : ℝ ↦ ν (p, u)) (volterraSndDeriv ν (p, ω)) ω :=
  ((((hC.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hpω)).hasFDerivAt.comp ω
      ((hasDerivAt_const ω p).hasFDerivAt.prodMk
        (hasDerivAt_id ω).hasFDerivAt)).hasDerivAt).congr_deriv
    (by simp [volterraSndDeriv])

/-- Constant functions satisfy `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.const (a b c : ℝ) : HasSmoothOnVolterra a b (fun _ : ℝ × ℝ ↦ c) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

/-- First coordinate projection satisfies `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.fst (a b : ℝ) : HasSmoothOnVolterra a b (fun q : ℝ × ℝ ↦ q.1) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiff_fst.contDiffOn⟩

/-- Second coordinate projection satisfies `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.snd (a b : ℝ) : HasSmoothOnVolterra a b (fun q : ℝ × ℝ ↦ q.2) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiff_snd.contDiffOn⟩

/-- Addition closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.add {a b : ℝ} {ν₁ ν₂ : ℝ × ℝ → ℝ}
    (h₁ : HasSmoothOnVolterra a b ν₁) (h₂ : HasSmoothOnVolterra a b ν₂) :
    HasSmoothOnVolterra a b (fun q ↦ ν₁ q + ν₂ q) :=
  let ⟨U₁, hU₁, hT₁, hC₁⟩ := h₁; let ⟨U₂, hU₂, hT₂, hC₂⟩ := h₂
  ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hT₁ hT₂,
    (hC₁.mono inter_subset_left).add (hC₂.mono inter_subset_right)⟩

/-- Subtraction closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.sub {a b : ℝ} {ν₁ ν₂ : ℝ × ℝ → ℝ}
    (h₁ : HasSmoothOnVolterra a b ν₁) (h₂ : HasSmoothOnVolterra a b ν₂) :
    HasSmoothOnVolterra a b (fun q ↦ ν₁ q - ν₂ q) :=
  let ⟨U₁, hU₁, hT₁, hC₁⟩ := h₁; let ⟨U₂, hU₂, hT₂, hC₂⟩ := h₂
  ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hT₁ hT₂,
    (hC₁.mono inter_subset_left).sub (hC₂.mono inter_subset_right)⟩

/-- Negation closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.neg {a b : ℝ} {ν : ℝ × ℝ → ℝ} (h : HasSmoothOnVolterra a b ν) :
    HasSmoothOnVolterra a b (fun q ↦ -ν q) :=
  let ⟨U, hU, hT, hC⟩ := h; ⟨U, hU, hT, hC.neg⟩

/-- Multiplication closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.mul {a b : ℝ} {ν₁ ν₂ : ℝ × ℝ → ℝ}
    (h₁ : HasSmoothOnVolterra a b ν₁) (h₂ : HasSmoothOnVolterra a b ν₂) :
    HasSmoothOnVolterra a b (fun q ↦ ν₁ q * ν₂ q) :=
  let ⟨U₁, hU₁, hT₁, hC₁⟩ := h₁; let ⟨U₂, hU₂, hT₂, hC₂⟩ := h₂
  ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hT₁ hT₂,
    (hC₁.mono inter_subset_left).mul (hC₂.mono inter_subset_right)⟩

/-- Natural-power closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.pow {a b : ℝ} {ν : ℝ × ℝ → ℝ} (h : HasSmoothOnVolterra a b ν)
    (k : ℕ) : HasSmoothOnVolterra a b (fun q ↦ (ν q) ^ k) :=
  let ⟨U, hU, hT, hC⟩ := h; ⟨U, hU, hT, hC.pow k⟩

/-- Division closure for `HasSmoothOnVolterra` when the denominator is nonzero on `T_0`. -/
theorem HasSmoothOnVolterra.div {a b : ℝ} {ν₁ ν₂ : ℝ × ℝ → ℝ}
    (h₁ : HasSmoothOnVolterra a b ν₁) (h₂ : HasSmoothOnVolterra a b ν₂)
    (hne : ∀ q ∈ volterraTriangle 0 a b, ν₂ q ≠ 0) :
    HasSmoothOnVolterra a b (fun q ↦ ν₁ q / ν₂ q) := by
  obtain ⟨U₁, hU₁, hT₁, hC₁⟩ := h₁; obtain ⟨U₂, hU₂, hT₂, hC₂⟩ := h₂
  refine ⟨(U₁ ∩ U₂) ∩ ν₂ ⁻¹' {y : ℝ | y ≠ 0},
    (hC₂.mono inter_subset_right).continuousOn.isOpen_inter_preimage (hU₁.inter hU₂) isOpen_ne,
    fun q hq ↦ ⟨⟨hT₁ hq, hT₂ hq⟩, hne q hq⟩,
    (hC₁.mono (inter_subset_left.trans inter_subset_left)).div
      (hC₂.mono (inter_subset_left.trans inter_subset_right)) fun _ hq ↦ hq.2⟩

/-- Square-root closure for `HasSmoothOnVolterra` when the argument is strictly positive on
`T_0`. -/
theorem HasSmoothOnVolterra.sqrt {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (h : HasSmoothOnVolterra a b ν) (hpos : ∀ q ∈ volterraTriangle 0 a b, 0 < ν q) :
    HasSmoothOnVolterra a b (fun q ↦ Real.sqrt (ν q)) :=
  let ⟨U₀, hU₀, hT₀, hC₀⟩ := h
  ⟨U₀ ∩ ν ⁻¹' Ioi 0, hC₀.continuousOn.isOpen_inter_preimage hU₀ isOpen_Ioi,
    fun q hq ↦ ⟨hT₀ hq, hpos q hq⟩, (hC₀.mono inter_subset_left).sqrt fun _ hq ↦ hq.2.ne'⟩

/-- Cosine composition closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.comp_cos {a b : ℝ} {ν : ℝ × ℝ → ℝ} (h : HasSmoothOnVolterra a b ν) :
    HasSmoothOnVolterra a b (fun q ↦ Real.cos (ν q)) :=
  let ⟨U, hU, hT, hC⟩ := h; ⟨U, hU, hT, Real.contDiff_cos.comp_contDiffOn hC⟩

/-- Sinc composition closure for `HasSmoothOnVolterra`. -/
theorem HasSmoothOnVolterra.comp_sinc {a b : ℝ} {ν : ℝ × ℝ → ℝ} (h : HasSmoothOnVolterra a b ν) :
    HasSmoothOnVolterra a b (fun q ↦ Real.sinc (ν q)) :=
  let ⟨U, hU, hT, hC⟩ := h; ⟨U, hU, hT, contDiff_sinc.comp_contDiffOn hC⟩

/-! ### 2. Generalized Radon kernel, regularity, diagonal nonvanishing, and identities -/

/-- Generalized Abel exponent `α(n, q)` from `\label{gen_anti}`: `(n - 3)/2` when `q = 1` and
`(q / 2) * (n - 2)` when `q ≥ 2`. -/
def generalizedRadonAlpha (n q : ℕ) : ℝ :=
  if q = 1 then ((n : ℝ) - 3) / 2 else ((q : ℝ) / 2) * ((n : ℝ) - 2)

/-- Definitional unfolding of `generalizedRadonAlpha`. -/
theorem generalizedRadonAlpha_def (n q : ℕ) :
    generalizedRadonAlpha n q =
      if q = 1 then ((n : ℝ) - 3) / 2 else ((q : ℝ) / 2) * ((n : ℝ) - 2) := by rfl

/-- Strict lower bound `-1 < generalizedRadonAlpha n q` for `2 ≤ n` and `1 ≤ q`. -/
theorem generalizedRadonAlpha_gt_neg_one {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) :
    -1 < generalizedRadonAlpha n q := by
  dsimp only [generalizedRadonAlpha]; split_ifs with hq1
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) / 2) (by linarith : (0 : ℝ) ≤ n - 2)]

/-- Integer differentiation order `m(n, q)` satisfying `generalizedRadonAlpha n q = m - β` with
`0 ≤ β < 1`. -/
def generalizedRadonOrder (n q : ℕ) : ℕ :=
  if q = 1 then if Even n then (n - 2) / 2 else (n - 3) / 2
  else if Even (q * (n - 2)) then (q * (n - 2)) / 2 else (q * (n - 2) + 1) / 2

/-- Fractional Abel exponent `β(n, q) ∈ {0, 1/2}` satisfying `α = m - β`. -/
def generalizedRadonBeta (n q : ℕ) : ℝ :=
  if q = 1 then if Even n then 1 / 2 else 0
  else if Even (q * (n - 2)) then 0 else 1 / 2

/-- Nonnegativity of `generalizedRadonBeta n q`. -/
theorem generalizedRadonBeta_nonneg (n q : ℕ) : 0 ≤ generalizedRadonBeta n q := by
  dsimp only [generalizedRadonBeta]; split_ifs <;> norm_num

/-- Strict upper bound `generalizedRadonBeta n q < 1`. -/
theorem generalizedRadonBeta_lt_one (n q : ℕ) : generalizedRadonBeta n q < 1 := by
  dsimp only [generalizedRadonBeta]; split_ifs <;> norm_num

/-- Exact splitting
`generalizedRadonAlpha n q = generalizedRadonOrder n q - generalizedRadonBeta n q` for `2 ≤ n`. -/
theorem generalizedRadonAlpha_eq_order_sub_beta {n q : ℕ} (hn : 2 ≤ n) :
    generalizedRadonAlpha n q =
      (generalizedRadonOrder n q : ℝ) - generalizedRadonBeta n q := by
  dsimp only [generalizedRadonAlpha, generalizedRadonOrder, generalizedRadonBeta]
  by_cases hq : q = 1
  · simp only [hq, ↓reduceIte]; by_cases hne : Even n <;> simp only [hne, ↓reduceIte]
    · obtain ⟨k, hk⟩ := hne
      have hcast : (((n - 2) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [show (n - 2) / 2 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
      have hk' : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
      rw [hcast, hk']; ring
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
      have hcast : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [show (n - 3) / 2 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
      rw [hcast, show (n : ℝ) = 2 * k + 1 by exact_mod_cast hk]; ring
  · simp only [hq, ↓reduceIte]; by_cases hpe : Even (q * (n - 2)) <;> simp only [hpe, ↓reduceIte]
    · obtain ⟨k, hk⟩ := hpe
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
      have hk' : (q : ℝ) * ((n : ℝ) - 2) = 2 * (k : ℝ) := by
        rw [← hcast]; exact_mod_cast (by omega : q * (n - 2) = 2 * k)
      rw [show (q * (n - 2)) / 2 = k by omega]; linarith
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hpe
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
      have hk' : (q : ℝ) * ((n : ℝ) - 2) = 2 * (k : ℝ) + 1 := by
        rw [← hcast]; exact_mod_cast (by omega : q * (n - 2) = 2 * k + 1)
      rw [show (q * (n - 2) + 1) / 2 = k + 1 by omega]; push_cast; linarith

/-- First smooth Fourier-Radon kernel factor `K₁(p, ω)` rewritten via `evenCos` so that it is
`C^∞` on the open neighborhood `U` of `T_0` for all `q ≥ 1`. -/
def generalizedRadonK1 (n q : ℕ) (ν : ℝ × ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (x : ℝ × ℝ) : ℝ :=
  if n = 2 then 2 * evenCos (‖ξ‖ ^ 2 * (x.1 - x.2) ^ q * (ν x) ^ 2)
  else MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
    evenCos (‖ξ‖ ^ 2 * (x.1 - x.2) ^ q * (ν x) ^ 2 * (Real.cos φ) ^ 2) * (Real.sin φ) ^ (n - 3)

/-- Third smooth Volterra kernel factor `K₃(p, ω)` from `\label{gen_thm}`. -/
def generalizedRadonK3 (q : ℕ) (ν : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if q = 1 then
    Real.sqrt ((x.1 - x.2) + ((x.1 - x.2) * volterraSndDeriv ν x - (1 / 2 : ℝ) * ν x) ^ 2)
  else Real.sqrt (1 + (x.1 - x.2) ^ (q - 2) *
    ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x) ^ 2)

/-- Combined Volterra kernel `K(p, ω) = K₁(p, ω) * K₂(p, ω) * K₃(p, ω)` for Theorem 4.5. -/
def generalizedRadonKernel (n q : ℕ) (ν : ℝ × ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (x : ℝ × ℝ) : ℝ :=
  generalizedRadonK1 n q ν ξ x * (ν x) ^ (n - 2) * generalizedRadonK3 q ν x

/-- Definitional unfolding of `generalizedRadonKernel`. -/
theorem generalizedRadonKernel_def (n q : ℕ) (ν : ℝ × ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    generalizedRadonKernel n q ν ξ = fun x ↦
      generalizedRadonK1 n q ν ξ x * (ν x) ^ (n - 2) * generalizedRadonK3 q ν x := by rfl

/-- Evaluation formula for `generalizedRadonKernel`. -/
@[simp, grind =]
theorem generalizedRadonKernel_apply (n q : ℕ) (ν : ℝ × ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (x : ℝ × ℝ) :
    generalizedRadonKernel n q ν ξ x =
      generalizedRadonK1 n q ν ξ x * (ν x) ^ (n - 2) * generalizedRadonK3 q ν x := by rfl

private lemma hasSmoothOnVolterra_generalizedRadonK1 (n q : ℕ) {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    HasSmoothOnVolterra a b (generalizedRadonK1 n q ν ξ) := by
  obtain ⟨U, hU, hTU, hC⟩ := hν
  refine ⟨U, hU, hTU, ?_⟩
  have hF : ContDiffOn ℝ ⊤ (fun x : ℝ × ℝ ↦ ‖ξ‖ ^ 2 * (x.1 - x.2) ^ q * (ν x) ^ 2) U :=
    (contDiffOn_const.mul (((contDiff_fst.sub contDiff_snd).pow q).contDiffOn)).mul (hC.pow 2)
  by_cases hn2 : n = 2
  · have hfn : generalizedRadonK1 n q ν ξ =
        fun x ↦ 2 * evenCos (‖ξ‖ ^ 2 * (x.1 - x.2) ^ q * (ν x) ^ 2) := by
      ext x; simp [generalizedRadonK1, hn2]
    rw [hfn]
    exact contDiffOn_const.mul (contDiff_evenCos.comp_contDiffOn hF)
  · have hfn : generalizedRadonK1 n q ν ξ = fun x ↦ MvPolynomial.sphereSurfaceArea (n - 2) *
        ∫ φ in (0 : ℝ)..Real.pi,
          evenCos (‖ξ‖ ^ 2 * (x.1 - x.2) ^ q * (ν x) ^ 2 * (Real.cos φ) ^ 2) *
            (Real.sin φ) ^ (n - 3) := by
      ext x; simp [generalizedRadonK1, hn2]
    rw [hfn]
    exact contDiffOn_const.mul <| contDiffOn_integral_evenCos_mul_cos_sq Real.pi_pos.le
      (Real.continuous_sin.pow (n - 3)).continuousOn hF

private lemma hasSmoothOnVolterra_generalizedRadonK3 {a b : ℝ} {q : ℕ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0) :
    HasSmoothOnVolterra a b (generalizedRadonK3 q ν) := by
  by_cases hq1 : q = 1
  · have hfn : generalizedRadonK3 q ν = fun x ↦
        Real.sqrt ((x.1 - x.2) +
          ((x.1 - x.2) * volterraSndDeriv ν x - (1 / 2 : ℝ) * ν x) ^ 2) := by
      ext x; simp [generalizedRadonK3, hq1]
    rw [hfn]
    refine (((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b)).add <|
      ((((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b)).mul
        hν.volterraSndDeriv).sub ((HasSmoothOnVolterra.const a b (1 / 2)).mul hν)).pow 2).sqrt
      fun x hx ↦ ?_
    rw [mem_volterraTriangle_zero] at hx
    rcases eq_or_lt_of_le hx.2.2.2 with hωp | hωp
    · have hν0 := hdiag x.1 ⟨hx.1, hx.2.1⟩
      have hx_eq : x = (x.1, x.1) := Prod.ext rfl hωp
      rw [hx_eq]; simp only [sub_self, zero_mul, zero_sub, neg_sq, zero_add]
      positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hωp) (sq_nonneg _)
  · have hfn : generalizedRadonK3 q ν = fun x ↦
        Real.sqrt (1 + (x.1 - x.2) ^ (q - 2) *
          ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x) ^ 2) := by
      ext x; simp [generalizedRadonK3, hq1]
    rw [hfn]
    refine ((HasSmoothOnVolterra.const a b 1).add <|
      (((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b)).pow (q - 2)).mul <|
        ((((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b)).mul
          hν.volterraSndDeriv).sub
          ((HasSmoothOnVolterra.const a b ((q : ℝ) / 2)).mul hν)).pow 2).sqrt
      fun x hx ↦ ?_
    rw [mem_volterraTriangle_zero] at hx
    linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.2.2) (q - 2))
      (sq_nonneg ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x))]

/-- Smoothness of `generalizedRadonKernel n q ν ξ` on `volterraTriangle 0 a b` for all `m : ℕ`. -/
theorem hasSmoothVolterraDerivs_generalizedRadonKernel (n q : ℕ) {a b : ℝ} {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    HasSmoothVolterraDerivs 0 a b m (generalizedRadonKernel n q ν ξ) :=
  (((hasSmoothOnVolterra_generalizedRadonK1 n q hν ξ).mul (hν.pow (n - 2))).mul
    (hasSmoothOnVolterra_generalizedRadonK3 hν hdiag)).hasSmoothVolterraDerivs m

/-- Diagonal nonvanishing of `generalizedRadonKernel n q ν ξ` on `[a, b]` (`2 ≤ n`, `1 ≤ q`). -/
theorem generalizedRadonKernel_diag_ne_zero {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    {ν : ℝ × ℝ → ℝ} (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {p : ℝ} (hp : p ∈ Icc a b) :
    generalizedRadonKernel n q ν ξ (p, p) ≠ 0 := by
  have hνp : ν (p, p) ≠ 0 := hdiag p hp
  have hK1_ne : generalizedRadonK1 n q ν ξ (p, p) ≠ 0 := by
    have hq0 : (0 : ℝ) ^ q = 0 := zero_pow (by omega)
    by_cases hn2 : n = 2
    · simp [generalizedRadonK1, hn2, hq0]
    · simp only [generalizedRadonK1, hn2, ↓reduceIte, sub_self, hq0, mul_zero, zero_mul,
        evenCos_zero, one_mul]
      refine mul_ne_zero (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne' ?_
      refine (intervalIntegral.integral_pos Real.pi_pos
        (Real.continuous_sin.pow (n - 3)).continuousOn
        (fun φ hφ ↦ pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2⟩) _)
        ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          by simp [Real.sin_pi_div_two]⟩).ne'
  have hK3_ne : generalizedRadonK3 q ν (p, p) ≠ 0 := by
    by_cases hq1 : q = 1
    · simp only [generalizedRadonK3, hq1, ↓reduceIte, sub_self, zero_mul, zero_sub, neg_sq,
        zero_add]
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · simp only [generalizedRadonK3, hq1, ↓reduceIte, sub_self]
      have hnn : 0 ≤ (0 : ℝ) ^ (q - 2) * (0 * volterraSndDeriv ν (p, p) -
          ((q : ℝ) / 2) * ν (p, p)) ^ 2 := mul_nonneg (pow_nonneg le_rfl _) (sq_nonneg _)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [generalizedRadonKernel_apply]
  exact mul_ne_zero (mul_ne_zero hK1_ne (pow_ne_zero _ hνp)) hK3_ne

/-- Continuity of `generalizedRadonK3 q ν` on `volterraTriangle 0 a b`. -/
theorem generalizedRadonK3_continuousOn {a b : ℝ} (q : ℕ) {ν : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) :
    ContinuousOn (generalizedRadonK3 q ν) (volterraTriangle 0 a b) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 - x.2) (volterraTriangle 0 a b) :=
    (continuous_fst.sub continuous_snd).continuousOn
  by_cases hq1 : q = 1
  · have hfn : generalizedRadonK3 q ν = fun x ↦
        Real.sqrt ((x.1 - x.2) +
          ((x.1 - x.2) * volterraSndDeriv ν x - (1 / 2 : ℝ) * ν x) ^ 2) := by
      ext x; simp [generalizedRadonK3, hq1]
    rw [hfn]
    exact (h1.add (((h1.mul hν.volterraSndDeriv.continuousOn).sub
      (continuousOn_const.mul hν.continuousOn)).pow 2)).sqrt
  · have hfn : generalizedRadonK3 q ν = fun x ↦
        Real.sqrt (1 + (x.1 - x.2) ^ (q - 2) *
          ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x) ^ 2) := by
      ext x; simp [generalizedRadonK3, hq1]
    rw [hfn]
    exact (continuousOn_const.add ((h1.pow (q - 2)).mul (((h1.mul
      hν.volterraSndDeriv.continuousOn).sub (continuousOn_const.mul hν.continuousOn)).pow 2))).sqrt

/-- Derivative of `u ↦ (p - u)^(q / 2) * ν(p, u)` for `ω < p`. -/
theorem deriv_r_of_lt {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ν : ℝ × ℝ → ℝ}
    (hC : ContDiffOn ℝ ⊤ ν U) (q : ℕ) {p ω : ℝ} (hpω_mem : (p, ω) ∈ U) (hωp : ω < p) :
    HasDerivAt (fun u : ℝ ↦ (p - u) ^ ((q : ℝ) / 2) * ν (p, u))
      ((p - ω) ^ (((q : ℝ) / 2) - 1) *
        ((p - ω) * volterraSndDeriv ν (p, ω) - ((q : ℝ) / 2) * ν (p, ω))) ω := by
  have hpos : 0 < p - ω := sub_pos.mpr hωp
  have hlin : HasDerivAt (fun u : ℝ ↦ p - u) (-1) ω := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id ω).neg.const_add p
  convert (hlin.rpow_const (Or.inl hpos.ne')).mul (hasDerivAt_snd_of_contDiffOn_open hU hC hpω_mem)
    using 1
  have hsplit : (p - ω) ^ ((q : ℝ) / 2) = (p - ω) ^ (((q : ℝ) / 2) - 1) * (p - ω) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [hsplit]; ring

private lemma rpow_sq_eq_rpow_two_mul {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (t ^ s) ^ 2 = t ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring

/-- Surface-area Jacobian factorization `√(1 + (∂_ω r)^2) r^(n - 2) = (p - ω)^α ν^(n - 2) K₃`
for `ω < p`. -/
theorem weight_mul_rpow_eq_k3 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ν : ℝ × ℝ → ℝ}
    (hC : ContDiffOn ℝ ⊤ ν U) {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {p ω : ℝ}
    (hpω_mem : (p, ω) ∈ U) (hωp : ω < p) :
    Real.sqrt (1 + (deriv (fun u ↦ (p - u) ^ ((q : ℝ) / 2) * ν (p, u)) ω) ^ 2) *
        ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) ^ (n - 2) =
      (p - ω) ^ generalizedRadonAlpha n q *
        ((ν (p, ω)) ^ (n - 2) * generalizedRadonK3 q ν (p, ω)) := by
  have hpos : 0 < p - ω := sub_pos.mpr hωp
  rw [(deriv_r_of_lt hU hC q hpω_mem hωp).deriv, mul_pow, mul_pow,
    ← Real.rpow_natCast _ (n - 2), ← Real.rpow_mul hpos.le]
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
  by_cases hq1 : q = 1
  · subst hq1
    have hsqrt_inv : ((p - ω) ^ (((1 : ℕ) : ℝ) / 2 - 1)) ^ 2 = (p - ω)⁻¹ := by
      rw [rpow_sq_eq_rpow_two_mul hpos, Nat.cast_one,
        show 2 * ((1 : ℝ) / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]
    have hsqrt_rad :
        Real.sqrt (1 + ((p - ω) ^ (((1 : ℕ) : ℝ) / 2 - 1)) ^ 2 *
          ((p - ω) * volterraSndDeriv ν (p, ω) - ((1 : ℕ) : ℝ) / 2 * ν (p, ω)) ^ 2) =
        (p - ω) ^ (-(1 / 2 : ℝ)) * generalizedRadonK3 1 ν (p, ω) := by
      rw [hsqrt_inv, Nat.cast_one, generalizedRadonK3, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [show 1 + (p - ω)⁻¹ * ((p - ω) * volterraSndDeriv ν (p, ω) - (1 / 2 : ℝ) * ν (p, ω)) ^ 2
        = (p - ω)⁻¹ * ((p - ω) + ((p - ω) * volterraSndDeriv ν (p, ω) -
            (1 / 2 : ℝ) * ν (p, ω)) ^ 2) by field_simp [hpos.ne'],
        Real.sqrt_mul (inv_nonneg.mpr hpos.le)]
      congr 1; rw [Real.sqrt_eq_rpow, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    rw [hsqrt_rad, generalizedRadonAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hexp : (p - ω) ^ (-(1 / 2 : ℝ)) * (p - ω) ^ (((1 : ℕ) : ℝ) / 2 * ↑(n - 2)) =
        (p - ω) ^ (((n : ℝ) - 3) / 2) := by
      rw [← Real.rpow_add hpos]; congr 1; rw [hcast, Nat.cast_one]; ring
    calc _ = ((p - ω) ^ (-(1 / 2 : ℝ)) * (p - ω) ^ (((1 : ℕ) : ℝ) / 2 * ↑(n - 2))) *
          ((ν (p, ω)) ^ (n - 2) * generalizedRadonK3 1 ν (p, ω)) := by ring
      _ = _ := by rw [hexp]
  · have hpow_eq : ((p - ω) ^ (((q : ℝ) / 2) - 1)) ^ 2 = (p - ω) ^ (q - 2) := by
      rw [rpow_sq_eq_rpow_two_mul hpos, ← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ q)]
      congr 1; ring
    have hk3 : generalizedRadonK3 q ν (p, ω) =
        Real.sqrt (1 + (p - ω) ^ (q - 2) *
          ((p - ω) * volterraSndDeriv ν (p, ω) - ((q : ℝ) / 2) * ν (p, ω)) ^ 2) :=
      by rw [generalizedRadonK3, ite_eq_right_iff.mpr (fun h ↦ absurd h hq1)]
    rw [hpow_eq, ← hk3, generalizedRadonAlpha, ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), hcast]
    ring

private lemma rpow_half_mul_sq_eq_pow {t : ℝ} (ht : 0 ≤ t) (q : ℕ) (hq : 1 ≤ q) :
    (t ^ ((q : ℝ) / 2)) ^ 2 = t ^ q := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [Real.zero_rpow (by positivity), sq, mul_zero, zero_pow (by omega)]
  · rw [← Real.rpow_natCast _ q, rpow_sq_eq_rpow_two_mul hpos,
      show 2 * ((q : ℝ) / 2) = (q : ℝ) by ring, Real.rpow_natCast]

/-- Zonal sphere exponential integral evaluation for `generalizedRadonK1` (`3 ≤ n`). -/
theorem sphere_exp_integral_eq_k1 {n q : ℕ} (hn : 3 ≤ n) (hq : 1 ≤ q) (ν : ℝ × ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {p ω : ℝ} (hωp : ω ≤ p) :
    ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        Complex.exp ((((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) *
          ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℝ) * Complex.I) ∂(volume.toSphere) =
      (generalizedRadonK1 n q ν ξ (p, ω) : ℂ) := by
  let r₀ : ℝ := (p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)
  have hK1_eval : generalizedRadonK1 n q ν ξ (p, ω) =
      MvPolynomial.sphereSurfaceArea (n - 2) *
        ∫ φ in (0 : ℝ)..Real.pi, Real.cos (r₀ * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3) := by
    rw [generalizedRadonK1, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    refine congrArg _ (intervalIntegral.integral_congr fun φ _ ↦ ?_)
    have hsq : (r₀ * ‖ξ‖ * Real.cos φ) ^ 2 =
        ‖ξ‖ ^ 2 * (p - ω) ^ q * (ν (p, ω)) ^ 2 * (Real.cos φ) ^ 2 := by
      dsimp only [r₀]
      rw [mul_pow, mul_pow, mul_pow, rpow_half_mul_sq_eq_pow (sub_nonneg.mpr hωp) q hq]
      ring
    rw [← hsq, evenCos_sq]
  let u₀ : EuclideanSpace ℝ (Fin (n - 1)) :=
    if ξ = 0 then EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) else ‖ξ‖⁻¹ • ξ
  have hu₀_norm : ‖u₀‖ = 1 := by
    by_cases hξ : ξ = 0
    · simp only [u₀, hξ, ↓reduceIte, PiLp.norm_single, norm_one]
    · simp only [u₀, hξ, ↓reduceIte, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 :=
    ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  have hinner : ∀ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ =
        ‖ξ‖ * ⟪(u : EuclideanSpace ℝ (Fin (n - 1))),
          (Θ : EuclideanSpace ℝ (Fin (n - 1)))⟫_ℝ := fun Θ ↦ by
    by_cases hξ : ξ = 0
    · simp [hξ]
    · dsimp only [u, u₀]; simp only [hξ, ↓reduceIte, real_inner_smul_left]
      rw [real_inner_comm (Θ : EuclideanSpace ℝ (Fin (n - 1))) ξ]
      field_simp [norm_ne_zero_iff.mpr hξ]
  have hint_sph : Integrable
      (fun Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
        Complex.exp ((r₀ * ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℝ) * Complex.I))
      volume.toSphere :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun Θ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        Complex.exp ((r₀ * ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℝ) * Complex.I)
          ∂volume.toSphere).re = generalizedRadonK1 n q ν ξ (p, ω) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sph]
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
    rw [show (fun Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          Real.cos (r₀ * ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ)) =
        fun Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          Real.cos (r₀ * ‖ξ‖ *
            ⟪(u : EuclideanSpace ℝ (Fin (n - 1))), (Θ : EuclideanSpace ℝ (Fin (n - 1)))⟫_ℝ) by
        ext Θ; rw [hinner Θ]; ring_nf,
      MvPolynomial.integral_zonal_toSphere (n := n - 1) (by omega) u
        (g := fun t : ℝ ↦ Real.cos (r₀ * ‖ξ‖ * t))
        (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn u (by fun_prop)),
      show (n - 1) - 1 = n - 2 by omega, show (n - 1) - 2 = n - 3 by omega, hK1_eval]
  have him_sin : ∫ φ in (0 : ℝ)..Real.pi,
      Real.sin (r₀ * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3) = 0 := by
    have hsym := intervalIntegral.integral_comp_sub_left
      (fun φ ↦ Real.sin (r₀ * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3))
      Real.pi (a := 0) (b := Real.pi)
    simp only [sub_zero, sub_self, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, Real.sin_neg,
      neg_mul, intervalIntegral.integral_neg] at hsym
    linarith
  have him : (∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        Complex.exp ((r₀ * ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℝ) * Complex.I)
          ∂volume.toSphere).im = 0 := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_sph]
    simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
    rw [show (fun Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          Real.sin (r₀ * ⟪(Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ)) =
        fun Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          Real.sin (r₀ * ‖ξ‖ *
            ⟪(u : EuclideanSpace ℝ (Fin (n - 1))), (Θ : EuclideanSpace ℝ (Fin (n - 1)))⟫_ℝ) by
        ext Θ; rw [hinner Θ]; ring_nf,
      MvPolynomial.integral_zonal_toSphere (n := n - 1) (by omega) u
        (g := fun t : ℝ ↦ Real.sin (r₀ * ‖ξ‖ * t))
        (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn u (by fun_prop)),
      show (n - 1) - 1 = n - 2 by omega, show (n - 1) - 2 = n - 3 by omega, him_sin, mul_zero]
  exact Complex.ext hre (by simpa [r₀, mul_assoc] using him)

/-- Two-point exponential sum evaluation for `generalizedRadonK1` (`n = 2`). -/
theorem two_exp_integral_eq_k1 {q : ℕ} (hq : 1 ≤ q) (ν : ℝ × ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) {p ω : ℝ} (hωp : ω ≤ p) :
    ∑ Θ ∈ ({(-1 : ℝ), 1} : Finset ℝ),
        Complex.exp ((((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) *
          ⟪finOneEquivReal.symm Θ, ξ⟫_ℝ : ℝ) * Complex.I) =
      (generalizedRadonK1 2 q ν ξ (p, ω) : ℂ) := by
  let r₀ : ℝ := (p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)
  have hpair : finOneEquivReal.symm (-1 : ℝ) = -finOneEquivReal.symm (1 : ℝ) := by
    ext i; simp [finOneEquivReal_symm_def]
  have hinner1 : ⟪finOneEquivReal.symm (1 : ℝ), ξ⟫_ℝ = finOneEquivReal ξ := by
    have hξ_eq : ξ = (finOneEquivReal ξ) • finOneEquivReal.symm (1 : ℝ) := by
      ext i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [finOneEquivReal_symm_def, finOneEquivReal_apply]
    conv_lhs => rw [hξ_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      finOneEquivReal.symm.norm_map, norm_one]
    ring
  have hcos : Real.cos (r₀ * ⟪finOneEquivReal.symm (1 : ℝ), ξ⟫_ℝ) =
      evenCos (‖ξ‖ ^ 2 * (p - ω) ^ q * (ν (p, ω)) ^ 2) := by
    have hsq : (r₀ * ⟪finOneEquivReal.symm (1 : ℝ), ξ⟫_ℝ) ^ 2 =
        ‖ξ‖ ^ 2 * (p - ω) ^ q * (ν (p, ω)) ^ 2 := by
      rw [hinner1, show ‖ξ‖ = |finOneEquivReal ξ| from (finOneEquivReal.norm_map ξ).symm,
        mul_pow, sq_abs]
      dsimp only [r₀]; rw [mul_pow, rpow_half_mul_sq_eq_pow (sub_nonneg.mpr hωp) q hq]; ring
    rw [← hsq, evenCos_sq]
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton, hpair, inner_neg_left, mul_neg,
    generalizedRadonK1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  dsimp only; rw [← hcos, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg]
  dsimp only [r₀]; push_cast; rw [mul_comm (_ * _) _]; ring

end Papers.arxiv_2306_08180

end
end
