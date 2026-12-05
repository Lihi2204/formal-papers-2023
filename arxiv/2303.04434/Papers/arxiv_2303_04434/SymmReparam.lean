module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Elementary Reparameterization and Stationary Point Analysis

This module formalizes the bijective elementary symmetric polynomial reparameterization
`(e₁, e₂) = (u² + v², u²v²)` on the open triangle `0 < v < u < 1`, the reduced error polynomial
`h(e₁, e₂, α)` along the center-matching curve `β₀(α)`, and the proof that its unique stationary
point `(x, y)` satisfies `y > 1` on `[α_l, α_r]`, ruling out interior local extrema of `f`.

## Main declarations

* `Papers.«arxiv-2303.04434».symmElemMap`, `openTriangleDomain`, `symmImageDomain`, and
  `bijOn_symmElemMap`: bijective map `(u, v) ↦ (u² + v², u²v²)` from
  `{(u, v) | 0 < u < 1 ∧ 0 < v < u}` onto `{(e₁, e₂) | 0 < e₁ < 2 ∧ e₁ - 1 < e₂ < e₁²/4 ∧ 0 < e₂}`.
* `Papers.«arxiv-2303.04434».symmReducedError`, `symmReducedError_eq_simplifiedRadialError`,
  `symmCriticalX`, and `symmCriticalY`: reduced polynomial `h(e₁, e₂, α)` and its stationary point.
* `Papers.«arxiv-2303.04434».one_lt_symmCriticalY`, `one_lt_symmCriticalY_of_mem_Icc`, and
  `no_isLocalExtrOn_openTriangleDomain`: proof that `y > 1` on `[α_l, α_r]` and absence of
  interior local extrema on `openTriangleDomain`.

## Source correspondence

* Section 3 (proof of Theorem 3.9, `thm:extrema_of_f`, lines 578–636) of `arXiv:2303.04434v1`.
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Symmetric Elementary Reparameterization -/

/-- The elementary symmetric polynomial map `(u, v) ↦ (u² + v², u²v²)`. -/
def symmElemMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 * p.2 ^ 2)
lemma symmElemMap_def :
    symmElemMap = fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 * p.2 ^ 2) := by
  unfold symmElemMap; rfl
@[simp]
lemma symmElemMap_apply (p : ℝ × ℝ) :
    symmElemMap p = (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 * p.2 ^ 2) := by
  unfold symmElemMap; rfl

/-- The open triangular fundamental domain `T = {(u, v) ∈ ℝ² | 0 < u < 1 ∧ 0 < v < u}`. -/
def openTriangleDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1}
lemma openTriangleDomain_def :
    openTriangleDomain = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1} := by
  unfold openTriangleDomain; rfl
@[simp]
lemma mem_openTriangleDomain_iff (p : ℝ × ℝ) :
    p ∈ openTriangleDomain ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1 := by
  unfold openTriangleDomain; rfl

/-- The image domain `S = {(e₁, e₂) ∈ ℝ² | 0 < e₁ < 2 ∧ e₁ - 1 < e₂ < e₁² / 4 ∧ 0 < e₂}`. -/
def symmImageDomain : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 2 ∧ q.1 - 1 < q.2 ∧ q.2 < q.1 ^ 2 / 4 ∧ 0 < q.2}
lemma symmImageDomain_def :
    symmImageDomain =
      {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < 2 ∧ q.1 - 1 < q.2 ∧ q.2 < q.1 ^ 2 / 4 ∧ 0 < q.2} := by
  unfold symmImageDomain; rfl
@[simp]
lemma mem_symmImageDomain_iff (q : ℝ × ℝ) :
    q ∈ symmImageDomain ↔
      0 < q.1 ∧ q.1 < 2 ∧ q.1 - 1 < q.2 ∧ q.2 < q.1 ^ 2 / 4 ∧ 0 < q.2 := by
  unfold symmImageDomain; rfl

/-- The symmetric polynomial map `(u, v) ↦ (u² + v², u²v²)` is a bijection from
`openTriangleDomain` onto `symmImageDomain`. -/
theorem bijOn_symmElemMap :
    Set.BijOn symmElemMap openTriangleDomain symmImageDomain := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ ⟨hu0, hu1, hv0, hvu⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [symmElemMap]; positivity
    · dsimp [symmElemMap]; nlinarith
    · dsimp [symmElemMap]
      have h1 : 0 < (1 - u ^ 2) * (1 - v ^ 2) := by apply mul_pos <;> nlinarith
      linarith
    · dsimp [symmElemMap]
      have h1 : 0 < (u ^ 2 - v ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
      linarith
    · dsimp [symmElemMap]; positivity
  · rintro ⟨u₁, v₁⟩ ⟨hu₁0, _, hv₁0, hv₁u₁⟩ ⟨u₂, v₂⟩ ⟨hu₂0, _, hv₂0, hv₂u₂⟩ h_eq
    simp only [symmElemMap, Prod.mk.injEq] at h_eq
    rcases h_eq with ⟨hsum, hprod⟩
    have hdiff_sq : (u₁ ^ 2 - v₁ ^ 2) ^ 2 = (u₂ ^ 2 - v₂ ^ 2) ^ 2 := by
      calc (u₁ ^ 2 - v₁ ^ 2) ^ 2 = (u₁ ^ 2 + v₁ ^ 2) ^ 2 - 4 * (u₁ ^ 2 * v₁ ^ 2) := by ring
        _ = (u₂ ^ 2 + v₂ ^ 2) ^ 2 - 4 * (u₂ ^ 2 * v₂ ^ 2) := by rw [hsum, hprod]
        _ = (u₂ ^ 2 - v₂ ^ 2) ^ 2 := by ring
    have hd₁ : 0 < u₁ ^ 2 - v₁ ^ 2 := by nlinarith
    have hd₂ : 0 < u₂ ^ 2 - v₂ ^ 2 := by nlinarith
    have hdiff : u₁ ^ 2 - v₁ ^ 2 = u₂ ^ 2 - v₂ ^ 2 := by nlinarith
    have hu_sq : u₁ ^ 2 = u₂ ^ 2 := by linarith
    have hv_sq : v₁ ^ 2 = v₂ ^ 2 := by linarith
    exact Prod.ext (by nlinarith) (by nlinarith)
  · rintro ⟨e₁, e₂⟩ ⟨he₁0, he₁2, he₂_low, he₂_high, he₂0⟩
    have hΔ : 0 < e₁ ^ 2 - 4 * e₂ := by linarith
    set Δ := e₁ ^ 2 - 4 * e₂
    have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
    have hsΔ_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ)
    have hsΔ_lt_e₁ : Real.sqrt Δ < e₁ := by nlinarith
    have hsΔ_lt_sub : Real.sqrt Δ < 2 - e₁ := by nlinarith
    set x := (e₁ + Real.sqrt Δ) / 2; set y := (e₁ - Real.sqrt Δ) / 2
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hy_lt_x : y < x := by dsimp [x, y]; linarith
    have hx_lt_one : x < 1 := by dsimp [x]; linarith
    refine ⟨(Real.sqrt x, Real.sqrt y), ⟨Real.sqrt_pos.mpr hx_pos, ?_,
      Real.sqrt_pos.mpr hy_pos, Real.sqrt_lt_sqrt (le_of_lt hy_pos) hy_lt_x⟩, ?_⟩
    · rw [Real.sqrt_lt' zero_lt_one]; linarith
    · simp only [symmElemMap, Prod.mk.injEq]
      rw [Real.sq_sqrt (le_of_lt hx_pos), Real.sq_sqrt (le_of_lt hy_pos)]
      refine ⟨by dsimp [x, y]; ring, ?_⟩
      dsimp [x, y]
      calc ((e₁ + Real.sqrt Δ) / 2) * ((e₁ - Real.sqrt Δ) / 2)
          = (e₁ ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
        _ = (e₁ ^ 2 - Δ) / 4 := by rw [hsΔ_sq]
        _ = e₂ := by dsimp [Δ]; ring

/-! ### Reduced Symmetric Error Polynomial and Stationary Point -/

/-- The reduced symmetric error polynomial `h(e₁, e₂, α)` satisfying
`h(u² + v², u²v², α) = f(u, v, α, β₀(α))`. -/
noncomputable def symmReducedError (a α e₁ e₂ : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2 * a ^ 2); let β := equalCenterBeta a α
  a ^ 2 * ((1 + 2 * α) ^ 2 * e₁ + 4 * (1 - 4 * α ^ 2) * e₂
    + (1 - 2 * α) ^ 2 * e₁ * e₂) / 4
  + ((s * (1 + e₁ + e₂) + 4 * α * s * (1 - e₂) + β * (1 - e₁ + e₂)) / 4) ^ 2 - 1

lemma symmReducedError_apply (a α e₁ e₂ : ℝ) :
    symmReducedError a α e₁ e₂ =
      let s := Real.sqrt (1 - 2 * a ^ 2); let β := equalCenterBeta a α
      a ^ 2 * ((1 + 2 * α) ^ 2 * e₁ + 4 * (1 - 4 * α ^ 2) * e₂
        + (1 - 2 * α) ^ 2 * e₁ * e₂) / 4
      + ((s * (1 + e₁ + e₂) + 4 * α * s * (1 - e₂) + β * (1 - e₁ + e₂)) / 4) ^ 2 - 1 := by
  unfold symmReducedError; rfl

lemma symmReducedError_def (a α : ℝ) :
    symmReducedError a α = fun e₁ e₂ ↦
      let s := Real.sqrt (1 - 2 * a ^ 2); let β := equalCenterBeta a α
      a ^ 2 * ((1 + 2 * α) ^ 2 * e₁ + 4 * (1 - 4 * α ^ 2) * e₂
        + (1 - 2 * α) ^ 2 * e₁ * e₂) / 4
      + ((s * (1 + e₁ + e₂) + 4 * α * s * (1 - e₂) + β * (1 - e₁ + e₂)) / 4) ^ 2 - 1 := by
  funext e₁ e₂; exact symmReducedError_apply a α e₁ e₂

/-- Reparameterization identity `symmReducedError a α (u² + v²) (u²v²) =
simplifiedRadialError a α (equalCenterBeta a α) u v`. -/
lemma symmReducedError_eq_simplifiedRadialError (a α u v : ℝ) :
    symmReducedError a α (u ^ 2 + v ^ 2) (u ^ 2 * v ^ 2) =
      simplifiedRadialError a α (equalCenterBeta a α) u v := by
  unfold symmReducedError; rw [simplifiedRadialError_eq]; ring

/-- The first coordinate `x` of the unique stationary point of `symmReducedError a α` on `ℝ²`. -/
noncomputable def symmCriticalX (a α : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
  (4 * (1 + 2 * α) * (α * (1 - 2 * α) * (2 - 4 * α + a ^ 2 * (3 + 2 * α))
    + (1 + 7 * α + 8 * α ^ 2 - 20 * α ^ 3) * (s - r) ^ 2))
  / ((1 - 2 * α) ^ 2 * (6 * α + 1)
      * ((14 * α + 5) * a ^ 2 + 4 * (s * r - 1) * (2 * α + 1)))

lemma symmCriticalX_apply (a α : ℝ) :
    symmCriticalX a α =
      let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
      (4 * (1 + 2 * α) * (α * (1 - 2 * α) * (2 - 4 * α + a ^ 2 * (3 + 2 * α))
        + (1 + 7 * α + 8 * α ^ 2 - 20 * α ^ 3) * (s - r) ^ 2))
      / ((1 - 2 * α) ^ 2 * (6 * α + 1)
          * ((14 * α + 5) * a ^ 2 + 4 * (s * r - 1) * (2 * α + 1))) := by
  unfold symmCriticalX; rfl

lemma symmCriticalX_def (a : ℝ) :
    symmCriticalX a = fun α ↦
      let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
      (4 * (1 + 2 * α) * (α * (1 - 2 * α) * (2 - 4 * α + a ^ 2 * (3 + 2 * α))
        + (1 + 7 * α + 8 * α ^ 2 - 20 * α ^ 3) * (s - r) ^ 2))
      / ((1 - 2 * α) ^ 2 * (6 * α + 1)
          * ((14 * α + 5) * a ^ 2 + 4 * (s * r - 1) * (2 * α + 1))) := by
  funext α; exact symmCriticalX_apply a α

/-- The second coordinate `y` of the unique stationary point of `symmReducedError a α` on `ℝ²`. -/
noncomputable def symmCriticalY (a α : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
  ((1 + 2 * α) ^ 2 * (a ^ 2 * (1 - 4 * α ^ 2)
    + 2 * (5 + 2 * α - 8 * α ^ 2) * (s - r) ^ 2))
  / ((1 - 2 * α) ^ 2 * (1 + 6 * α)
      * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2))

lemma symmCriticalY_apply (a α : ℝ) :
    symmCriticalY a α =
      let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
      ((1 + 2 * α) ^ 2 * (a ^ 2 * (1 - 4 * α ^ 2)
        + 2 * (5 + 2 * α - 8 * α ^ 2) * (s - r) ^ 2))
      / ((1 - 2 * α) ^ 2 * (1 + 6 * α)
          * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)) := by
  unfold symmCriticalY; rfl

lemma symmCriticalY_def (a : ℝ) :
    symmCriticalY a = fun α ↦
      let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
      ((1 + 2 * α) ^ 2 * (a ^ 2 * (1 - 4 * α ^ 2)
        + 2 * (5 + 2 * α - 8 * α ^ 2) * (s - r) ^ 2))
      / ((1 - 2 * α) ^ 2 * (1 + 6 * α)
          * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)) := by
  funext α; exact symmCriticalY_apply a α

/-- Two-sided polynomial bounds for `√(1 - 2 a²) · √(1 - a²)` when `0 < a ≤ √2 / 2`. -/
lemma sqrt_prod_bounds {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    1 - 3 / 2 * a ^ 2 - a ^ 4 ≤
      Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) ∧
    Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) ≤
      1 - 3 / 2 * a ^ 2 := by
  set x := a ^ 2
  have hx0 : 0 < x := sq_pos_of_pos ha.pos; have hx1 : x ≤ 1 / 2 := ha.sq_le_half
  set s := Real.sqrt (1 - 2 * x); set r := Real.sqrt (1 - x)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _; have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 2 * x := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hsr_sq : (s * r) ^ 2 = (1 - 2 * x) * (1 - x) := by
    calc (s * r) ^ 2 = s ^ 2 * r ^ 2 := by ring
      _ = (1 - 2 * x) * (1 - x) := by rw [hs_sq, hr_sq]
  have hlow_nonneg : 0 ≤ 1 - 3 / 2 * x - x ^ 2 := by nlinarith
  have hhigh_nonneg : 0 ≤ 1 - 3 / 2 * x := by linarith
  constructor
  · have hdiff : (s * r) ^ 2 - (1 - 3 / 2 * x - x ^ 2) ^ 2 =
        x ^ 2 * ((1 - 2 * x) + (3 - 4 * x - 4 * x ^ 2) / 4) := by rw [hsr_sq]; ring
    have hnonneg : 0 ≤ (s * r) ^ 2 - (1 - 3 / 2 * x - x ^ 2) ^ 2 := by
      rw [hdiff]; have h1 : 0 ≤ 1 - 2 * x := by linarith
      have h2 : 0 ≤ 3 - 4 * x - 4 * x ^ 2 := by nlinarith
      positivity
    nlinarith [mul_nonneg hs0 hr0]
  · have hdiff : (1 - 3 / 2 * x) ^ 2 - (s * r) ^ 2 = x ^ 2 / 4 := by rw [hsr_sq]; ring
    have hnonneg : 0 ≤ (1 - 3 / 2 * x) ^ 2 - (s * r) ^ 2 := by rw [hdiff]; positivity
    nlinarith [mul_nonneg hs0 hr0]

private lemma symmCriticalY_den_neg {a α t : ℝ} (ha : IsAdmissibleSquareParam a)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hα : α = (1 - t) * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      + t * ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    let s := Real.sqrt (1 - 2 * a ^ 2)
    let r := Real.sqrt (1 - a ^ 2)
    (1 - 2 * α) ^ 2 * (1 + 6 * α)
      * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2) < 0 := by
  dsimp only
  set x := a ^ 2
  have hx0 : 0 < x := sq_pos_of_pos ha.pos; have hx1 : x ≤ 1 / 2 := ha.sq_le_half
  have hux : 0 < 1 - x := by linarith
  have hα_eq : α = (1 + (2 * t - 1) * x ^ 2 / 5) / (2 * (1 - x)) := by
    rw [hα]; have h1 : 1 - x ≠ 0 := ne_of_gt hux; field_simp; ring
  have h2am1 : 0 < 2 * α - 1 := by
    have hα_half : 1 / 2 < α := by rw [hα_eq, lt_div_iff₀ (by linarith)]; nlinarith [ht.1, ht.2]
    linarith
  have h1p6a : 0 < 1 + 6 * α := by linarith
  have h1m2a_sq : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_ne_zero (by linarith)
  set s := Real.sqrt (1 - 2 * x); set r := Real.sqrt (1 - x)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _; have hr0 : 0 < r := Real.sqrt_pos.mpr hux
  have hs_sq : s ^ 2 = 1 - 2 * x := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hsr_ub : s * r ≤ 1 - 3 / 2 * x := (sqrt_prod_bounds ha).2
  have hsum_pos : 0 < s + r := by linarith
  have hden_pos : 0 < 4 - 6 * x := by linarith
  have hsum_ub : (s + r) ^ 2 ≤ 4 - 6 * x := by
    have h1 : (s + r) ^ 2 = s ^ 2 + r ^ 2 + 2 * (s * r) := by ring
    rw [h1, hs_sq, hr_sq]; dsimp only [x] at *; linarith
  have hdiff_sr : x ^ 2 / (4 - 6 * x) ≤ (s - r) ^ 2 := by
    have h1 : (s - r) * (s + r) = -x := by
      calc (s - r) * (s + r) = s ^ 2 - r ^ 2 := by ring
        _ = (1 - 2 * x) - (1 - x) := by rw [hs_sq, hr_sq]
        _ = -x := by ring
    rw [eq_div_of_mul_eq (ne_of_gt hsum_pos) h1, div_pow]
    have hneg : (-x) ^ 2 = x ^ 2 := by ring
    rw [hneg]; exact div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos hsum_pos) hsum_ub
  have h1p2a : 0 < 1 + 2 * α := by linarith
  have hfac : x * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2 < 0 := by
    have hle : x * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2 ≤
        x * (2 * α - 1) - 2 * (1 + 2 * α) * (x ^ 2 / (4 - 6 * x)) := by nlinarith
    have hid : x * (2 * α - 1) - 2 * (1 + 2 * α) * (x ^ 2 / (4 - 6 * x)) =
        -x ^ 3 * (24 - 8 * t + (16 * t - 8) * x) / (5 * (1 - x) * (4 - 6 * x)) := by
      rw [hα_eq]
      have h1 : 1 - x ≠ 0 := ne_of_gt hux
      have h2 : 4 - 6 * x ≠ 0 := ne_of_gt hden_pos
      have h3 : 4 - x * 6 ≠ 0 := by linarith
      field_simp [h1, h2, h3]; ring
    have hnum_pos : 0 < x ^ 3 * (24 - 8 * t + (16 * t - 8) * x) := by
      have hlin : 0 < 24 - 8 * t + (16 * t - 8) * x := by nlinarith [ht.1, ht.2]
      positivity
    have hquot_neg :
        -x ^ 3 * (24 - 8 * t + (16 * t - 8) * x) / (5 * (1 - x) * (4 - 6 * x)) < 0 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hprod : 0 < (1 - 2 * α) ^ 2 * (1 + 6 * α) := mul_pos h1m2a_sq h1p6a
  nlinarith

private noncomputable def bRow0 (u2x t u1t : ℝ) : ℝ :=
  u2x ^ 8 * ((88 / 5) * u1t ^ 4 + (416 / 5) * t * u1t ^ 3 + 144 * t ^ 2 * u1t ^ 2
    + (544 / 5) * t ^ 3 * u1t + (152 / 5) * t ^ 4)
private noncomputable def bRow1 (x u2x t u1t : ℝ) : ℝ :=
  x * u2x ^ 7 * ((1184 / 5) * u1t ^ 4 + (5648 / 5) * t * u1t ^ 3 + 1968 * t ^ 2 * u1t ^ 2
    + (7472 / 5) * t ^ 3 * u1t + (2096 / 5) * t ^ 4)
private noncomputable def bRow2 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 2 * u2x ^ 6 * ((34078 / 25) * u1t ^ 4 + (32952 / 5) * t * u1t ^ 3
    + (290004 / 25) * t ^ 2 * u1t ^ 2 + (44408 / 5) * t ^ 3 * u1t + (62718 / 25) * t ^ 4)
private noncomputable def bRow3 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 3 * u2x ^ 5 * ((108794 / 25) * u1t ^ 4 + 21436 * t * u1t ^ 3
    + (957112 / 25) * t ^ 2 * u1t ^ 2 + 29668 * t ^ 3 * u1t + (211694 / 25) * t ^ 4)
private noncomputable def bRow4 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 4 * u2x ^ 4 * ((41616 / 5) * u1t ^ 4 + (1051396 / 25) * t * u1t ^ 3
    + (1915604 / 25) * t ^ 2 * u1t ^ 2 + (1509404 / 25) * t ^ 3 * u1t + (437116 / 25) * t ^ 4)
private noncomputable def bRow5 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 5 * u2x ^ 3 * ((1193084 / 125) * u1t ^ 4 + (6248772 / 125) * t * u1t ^ 3
    + (2340292 / 25) * t ^ 2 * u1t ^ 2 + (9431228 / 125) * t ^ 3 * u1t + (2785456 / 125) * t ^ 4)
private noncomputable def bRow6 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 6 * u2x ^ 2 * ((3808566 / 625) * u1t ^ 4 + (21112836 / 625) * t * u1t ^ 3
    + (41162096 / 625) * t ^ 2 * u1t ^ 2 + (34247036 / 625) * t ^ 3 * u1t
    + (10389466 / 625) * t ^ 4)
private noncomputable def bRow7 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 7 * u2x * ((1059658 / 625) * u1t ^ 4 + (6649808 / 625) * t * u1t ^ 3
    + (13959028 / 625) * t ^ 2 * u1t ^ 2 + (12229888 / 625) * t ^ 3 * u1t + (3861618 / 625) * t ^ 4)
private noncomputable def bRow8 (x t u1t : ℝ) : ℝ :=
  x ^ 8 * ((14804 / 625) * u1t ^ 4 + (400784 / 625) * t * u1t ^ 3
    + (1169624 / 625) * t ^ 2 * u1t ^ 2 + (1199184 / 625) * t ^ 3 * u1t + (415604 / 625) * t ^ 4)
private noncomputable def bernsteinPoly45 (x u2x t u1t : ℝ) : ℝ :=
  bRow0 u2x t u1t + bRow1 x u2x t u1t + bRow2 x u2x t u1t + bRow3 x u2x t u1t
    + bRow4 x u2x t u1t + bRow5 x u2x t u1t + bRow6 x u2x t u1t + bRow7 x u2x t u1t
    + bRow8 x t u1t

private lemma bernsteinPoly45_pos {x u2x t u1t : ℝ} (hx : 0 < x) (hu2x : 0 ≤ u2x)
    (ht : 0 ≤ t) (hu1t : 0 ≤ u1t) (htu : t + u1t = 1) :
    0 < bernsteinPoly45 x u2x t u1t := by
  have hr0 : 0 ≤ bRow0 u2x t u1t := by unfold bRow0; positivity
  have hr1 : 0 ≤ bRow1 x u2x t u1t := by unfold bRow1; positivity
  have hr2 : 0 ≤ bRow2 x u2x t u1t := by unfold bRow2; positivity
  have hr3 : 0 ≤ bRow3 x u2x t u1t := by unfold bRow3; positivity
  have hr4 : 0 ≤ bRow4 x u2x t u1t := by unfold bRow4; positivity
  have hr5 : 0 ≤ bRow5 x u2x t u1t := by unfold bRow5; positivity
  have hr6 : 0 ≤ bRow6 x u2x t u1t := by unfold bRow6; positivity
  have hr7 : 0 ≤ bRow7 x u2x t u1t := by unfold bRow7; positivity
  have hr8 : 0 < bRow8 x t u1t := by
    unfold bRow8
    have h1 : (14804 / 625) * x ^ 8 = (14804 / 625) * x ^ 8 * (t + u1t) ^ 4 := by rw [htu]; ring
    have h2 : 0 ≤ x ^ 8 * ((400784 / 625 - 4 * (14804 / 625)) * t * u1t ^ 3
      + (1169624 / 625 - 6 * (14804 / 625)) * t ^ 2 * u1t ^ 2
      + (1199184 / 625 - 4 * (14804 / 625)) * t ^ 3 * u1t
      + (415604 / 625 - 14804 / 625) * t ^ 4) := by positivity
    have h3 : (14804 / 625) * x ^ 8 * (t + u1t) ^ 4 =
        (14804 / 625) * x ^ 8 * (u1t ^ 4 + 4 * t * u1t ^ 3
          + 6 * t ^ 2 * u1t ^ 2 + 4 * t ^ 3 * u1t + t ^ 4) := by ring
    have hx8 : 0 < (14804 / 625) * x ^ 8 := by positivity
    linarith
  unfold bernsteinPoly45; linarith

private lemma bernsteinPoly45_eq {x α t : ℝ} (hux : 1 - x ≠ 0)
    (hα_eq : α = (1 + (2 * t - 1) * x ^ 2 / 5) / (2 * (1 - x))) :
    2 * (2 * α - 1) * (16 * α ^ 3 - 4 * α ^ 2 + 4 * α + 1) * x * (4 - 6 * x - 2 * x ^ 2)
      - 4 * (1 + 2 * α) * (4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3) * x ^ 2 =
    x ^ 3 * bernsteinPoly45 x (1 - 2 * x) t (1 - t) / (1 - x) ^ 4 := by
  rw [hα_eq]
  unfold bernsteinPoly45 bRow0 bRow1 bRow2 bRow3 bRow4 bRow5 bRow6 bRow7 bRow8
  field_simp; ring

private lemma symmCriticalY_den_sub_num_pos {a α t : ℝ} (ha : IsAdmissibleSquareParam a)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hα : α = (1 - t) * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      + t * ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    let s := Real.sqrt (1 - 2 * a ^ 2)
    let r := Real.sqrt (1 - a ^ 2)
    0 < (1 - 2 * α) ^ 2 * (1 + 6 * α)
          * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)
        - (1 + 2 * α) ^ 2 * (a ^ 2 * (1 - 4 * α ^ 2)
          + 2 * (5 + 2 * α - 8 * α ^ 2) * (s - r) ^ 2) := by
  dsimp only
  set x := a ^ 2
  have hx0 : 0 < x := sq_pos_of_pos ha.pos
  have hx1 : x ≤ 1 / 2 := ha.sq_le_half
  have hux : 0 < 1 - x := by linarith
  have hu2x : 0 ≤ 1 - 2 * x := by linarith
  have ht0 : 0 ≤ t := ht.1
  have hu1t : 0 ≤ 1 - t := by linarith [ht.2]
  have hα_eq : α = (1 + (2 * t - 1) * x ^ 2 / 5) / (2 * (1 - x)) := by
    rw [hα]; have h1 : 1 - x ≠ 0 := ne_of_gt hux; field_simp; ring
  have hα_low : 1 / 2 < α := by rw [hα_eq, lt_div_iff₀ (by linarith)]; nlinarith
  have hα_high : α < 6 / 5 := by rw [hα_eq, div_lt_iff₀ (by linarith)]; nlinarith
  set s := Real.sqrt (1 - 2 * x)
  set r := Real.sqrt (1 - x)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hux
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 2 * x := Real.sq_sqrt hu2x
  have hr_sq : r ^ 2 = 1 - x := Real.sq_sqrt (le_of_lt hux)
  have hsr_lb : 1 - 3 / 2 * x - x ^ 2 ≤ s * r := by
    have h := (sqrt_prod_bounds ha).1; have ha4 : a ^ 4 = x ^ 2 := by dsimp [x]; ring
    linarith
  have hsum_pos : 0 < s + r := by linarith
  have hsum_sq_lb : 4 - 6 * x - 2 * x ^ 2 ≤ (s + r) ^ 2 := by
    have h1 : (s + r) ^ 2 = s ^ 2 + r ^ 2 + 2 * (s * r) := by ring
    rw [h1, hs_sq, hr_sq]; linarith
  have hden_lb_pos : 0 < 4 - 6 * x - 2 * x ^ 2 := by nlinarith
  have hdiff_sr_eq : (s - r) ^ 2 = x ^ 2 / (s + r) ^ 2 := by
    have h1 : (s - r) * (s + r) = -x := by
      calc (s - r) * (s + r) = s ^ 2 - r ^ 2 := by ring
        _ = (1 - 2 * x) - (1 - x) := by rw [hs_sq, hr_sq]
        _ = -x := by ring
    rw [eq_div_of_mul_eq (ne_of_gt hsum_pos) h1, div_pow]; ring
  have hcubic_pos : 0 < 4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3 := by
    have h1 : 4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3 =
        (4 * α - 2) * (α - 1) ^ 2 + (5 - 2 * α ^ 2 - α) := by ring
    rw [h1]
    have ha1 : 0 < 4 * α - 2 := by linarith
    have ha2 : 0 < 5 - 2 * α ^ 2 - α := by nlinarith
    nlinarith [sq_nonneg (α - 1)]
  have h1p2a : 0 < 1 + 2 * α := by linarith
  have hdiff_sr_ub : (s - r) ^ 2 ≤ x ^ 2 / (4 - 6 * x - 2 * x ^ 2) := by
    rw [hdiff_sr_eq]; exact div_le_div_of_nonneg_left (sq_nonneg x) hden_lb_pos hsum_sq_lb
  have hstep1 :
      2 * (2 * α - 1) * (16 * α ^ 3 - 4 * α ^ 2 + 4 * α + 1) * x
        - 4 * (1 + 2 * α) * (4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3) * (s - r) ^ 2 ≤
      (1 - 2 * α) ^ 2 * (1 + 6 * α)
          * (x * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)
        - (1 + 2 * α) ^ 2 * (x * (1 - 4 * α ^ 2)
          + 2 * (5 + 2 * α - 8 * α ^ 2) * (s - r) ^ 2) := le_of_eq (by ring)
  have hstep2 :
      (2 * (2 * α - 1) * (16 * α ^ 3 - 4 * α ^ 2 + 4 * α + 1) * x * (4 - 6 * x - 2 * x ^ 2)
        - 4 * (1 + 2 * α) * (4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3) * x ^ 2) /
        (4 - 6 * x - 2 * x ^ 2) ≤
      2 * (2 * α - 1) * (16 * α ^ 3 - 4 * α ^ 2 + 4 * α + 1) * x
        - 4 * (1 + 2 * α) * (4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3) * (s - r) ^ 2 := by
    have hmul : 0 ≤ 4 * (1 + 2 * α) * (4 * α ^ 3 - 12 * α ^ 2 + 7 * α + 3) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hdiff_sr_ub hmul
    rw [mul_div_assoc', le_div_iff₀ hden_lb_pos] at h2; rw [div_le_iff₀ hden_lb_pos]; linarith
  have hB_pos : 0 < bernsteinPoly45 x (1 - 2 * x) t (1 - t) :=
    bernsteinPoly45_pos hx0 hu2x ht0 hu1t (by ring)
  rw [bernsteinPoly45_eq (ne_of_gt hux) hα_eq] at hstep2
  have hdiv_pos :
      0 < (x ^ 3 * bernsteinPoly45 x (1 - 2 * x) t (1 - t) / (1 - x) ^ 4) /
        (4 - 6 * x - 2 * x ^ 2) := by positivity
  linarith

/-- For every `α = (1 - t) α_l + t α_r` with `t ∈ [0, 1]`, the second coordinate `y` of the
unique stationary point of `symmReducedError a α` satisfies `y > 1`. -/
theorem one_lt_symmCriticalY {a α t : ℝ} (ha : IsAdmissibleSquareParam a)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hα : α = (1 - t) * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      + t * ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    1 < symmCriticalY a α := by
  unfold symmCriticalY; dsimp only
  have hyd_neg := symmCriticalY_den_neg ha ht hα
  have hdiff_pos := symmCriticalY_den_sub_num_pos ha ht hα
  rw [one_lt_div_of_neg hyd_neg]; linarith

/-- Equivalent interval form of `one_lt_symmCriticalY` for `α ∈ [α_l, α_r]`. -/
theorem one_lt_symmCriticalY_of_mem_Icc {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    1 < symmCriticalY a α := by
  set α_l := (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2))
  set α_r := (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))
  have ha4 : 0 < a ^ 4 := pow_pos ha.pos 4
  have hux : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have hspan : 0 < α_r - α_l := by
    dsimp [α_r, α_l]
    have hdiff : (1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)) -
        (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)) = a ^ 4 / (5 * (1 - a ^ 2)) := by
      have h1 : 1 - a ^ 2 ≠ 0 := ne_of_gt hux; field_simp; ring
    rw [hdiff]; positivity
  set t := (α - α_l) / (α_r - α_l)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hα.1) (le_of_lt hspan), ?_⟩
    rw [div_le_one hspan]; linarith [hα.2]
  have hα_param : α = (1 - t) * α_l + t * α_r := by
    dsimp [t]; have hne : α_r - α_l ≠ 0 := ne_of_gt hspan; field_simp; ring
  exact one_lt_symmCriticalY ha ht hα_param

/-! ### Stationary Point Uniqueness and Non-Extremality on `openTriangleDomain` -/

private noncomputable def symmReducedDeriv1 (a α e₁ e₂ : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2 * a ^ 2)
  let β := equalCenterBeta a α
  a ^ 2 * ((1 + 2 * α) ^ 2 + (1 - 2 * α) ^ 2 * e₂) / 4
    + (s - β) * (s * (1 + e₁ + e₂) + 4 * α * s * (1 - e₂) + β * (1 - e₁ + e₂)) / 8

private noncomputable def symmReducedDeriv2 (a α e₁ e₂ : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2 * a ^ 2)
  let β := equalCenterBeta a α
  a ^ 2 * (4 * (1 - 4 * α ^ 2) + (1 - 2 * α) ^ 2 * e₁) / 4
    + (s - 4 * α * s + β)
      * (s * (1 + e₁ + e₂) + 4 * α * s * (1 - e₂) + β * (1 - e₁ + e₂)) / 8

private lemma hasFDerivAt_symmReducedError (a α : ℝ) (e : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ symmReducedError a α q.1 q.2)
      (symmReducedDeriv1 a α e.1 e.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + symmReducedDeriv2 a α e.1 e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) e := by
  let s := Real.sqrt (1 - 2 * a ^ 2)
  let β := equalCenterBeta a α
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) e := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) e := hasFDerivAt_snd
  have hprod : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
      (e.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + e.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) e :=
    h1.mul h2
  let L : ℝ × ℝ → ℝ := fun q ↦
    s * (1 + q.1 + q.2) + 4 * α * s * (1 - q.2) + β * (1 - q.1 + q.2)
  let L' : ℝ × ℝ →L[ℝ] ℝ :=
    (s - β) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (s - 4 * α * s + β) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : HasFDerivAt L L' e := by
    have hL_eq : L = fun q : ℝ × ℝ ↦
        (s + 4 * α * s + β) + (s - β) * q.1 + (s - 4 * α * s + β) * q.2 := by
      ext q; dsimp [L]; ring
    rw [hL_eq]
    convert ((hasFDerivAt_const (s + 4 * α * s + β) e).add
      (h1.const_mul (s - β))).add (h2.const_mul (s - 4 * α * s + β)) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_; dsimp [L']; simp
  have hLsq : HasFDerivAt (fun q : ℝ × ℝ ↦ (L q / 4) ^ 2)
      ((2 * ((1 / 4 : ℝ) * L e)) • ((1 / 4 : ℝ) • L')) e := by
    have hL4 : (fun q : ℝ × ℝ ↦ (L q / 4) ^ 2) = fun q : ℝ × ℝ ↦ ((1 / 4 : ℝ) * L q) ^ 2 := by
      ext q; ring
    rw [hL4]; simpa using (hL.const_mul (1 / 4 : ℝ)).pow 2
  have hquad : HasFDerivAt
      (fun q : ℝ × ℝ ↦ a ^ 2 * ((1 + 2 * α) ^ 2 * q.1 + 4 * (1 - 4 * α ^ 2) * q.2
        + (1 - 2 * α) ^ 2 * (q.1 * q.2)) / 4)
      ((a ^ 2 / 4) • ((1 + 2 * α) ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (4 * (1 - 4 * α ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
        + (1 - 2 * α) ^ 2 • (e.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
          + e.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) e := by
    have heq : (fun q : ℝ × ℝ ↦ a ^ 2 * ((1 + 2 * α) ^ 2 * q.1 + 4 * (1 - 4 * α ^ 2) * q.2
        + (1 - 2 * α) ^ 2 * (q.1 * q.2)) / 4) =
        fun q : ℝ × ℝ ↦ (a ^ 2 / 4) * ((1 + 2 * α) ^ 2 * q.1 + 4 * (1 - 4 * α ^ 2) * q.2
          + (1 - 2 * α) ^ 2 * (q.1 * q.2)) := by
      ext q; ring
    rw [heq]
    exact (((h1.const_mul ((1 + 2 * α) ^ 2)).add
      (h2.const_mul (4 * (1 - 4 * α ^ 2)))).add
      (hprod.const_mul ((1 - 2 * α) ^ 2))).const_mul (a ^ 2 / 4)
  have hfun_eq : (fun q : ℝ × ℝ ↦ symmReducedError a α q.1 q.2) =
      fun q : ℝ × ℝ ↦ a ^ 2 * ((1 + 2 * α) ^ 2 * q.1 + 4 * (1 - 4 * α ^ 2) * q.2
        + (1 - 2 * α) ^ 2 * (q.1 * q.2)) / 4 + (L q / 4) ^ 2 - 1 := by
    ext q; unfold symmReducedError; dsimp only; ring
  rw [hfun_eq]
  convert (hquad.add hLsq).sub_const 1 using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [symmReducedDeriv1, symmReducedDeriv2, L, L', s, β]; ring

private lemma symmCritical_den_ne_zero {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    let s := Real.sqrt (1 - 2 * a ^ 2)
    let r := Real.sqrt (1 - a ^ 2)
    (1 - 2 * α) ^ 2 * (1 + 6 * α)
      * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2) ≠ 0 ∧
    1 - 2 * α ≠ 0 ∧
    a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2 ≠ 0 ∧
    1 + 6 * α ≠ 0 := by
  dsimp only
  have hy_gt : 1 < symmCriticalY a α := one_lt_symmCriticalY_of_mem_Icc ha hα
  have h1m2a_ne : 1 - 2 * α ≠ 0 := by
    intro h0; have hy0 : symmCriticalY a α = 0 := by unfold symmCriticalY; dsimp only; simp [h0]
    linarith
  have h1p6a_ne : 1 + 6 * α ≠ 0 := by
    intro h0; have hy0 : symmCriticalY a α = 0 := by unfold symmCriticalY; dsimp only; simp [h0]
    linarith
  have hden1_ne : (1 - 2 * α) ^ 2 * (1 + 6 * α)
      * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) *
        (Real.sqrt (1 - 2 * a ^ 2) - Real.sqrt (1 - a ^ 2)) ^ 2) ≠ 0 := by
    intro h0
    have hy0 : symmCriticalY a α = 0 := by unfold symmCriticalY; dsimp only; rw [h0, div_zero]
    linarith
  have hfac_ne : a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) *
      (Real.sqrt (1 - 2 * a ^ 2) - Real.sqrt (1 - a ^ 2)) ^ 2 ≠ 0 := by
    intro h0; apply hden1_ne; rw [h0, mul_zero]
  exact ⟨hden1_ne, h1m2a_ne, hfac_ne, h1p6a_ne⟩

private lemma symmReducedDeriv_eq_zero_iff {a α e₁ e₂ : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    (symmReducedDeriv1 a α e₁ e₂ = 0 ∧ symmReducedDeriv2 a α e₁ e₂ = 0) ↔
      (e₁ = symmCriticalX a α ∧ e₂ = symmCriticalY a α) := by
  obtain ⟨hden1, h1m2a, hfac, h1p6a⟩ := symmCritical_den_ne_zero ha hα
  have hs_sq : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  have hr_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt ha.one_sub_sq_nonneg
  have hd1_crit : symmReducedDeriv1 a α (symmCriticalX a α) (symmCriticalY a α) = 0 := by
    unfold symmReducedDeriv1 symmCriticalX symmCriticalY; dsimp only
    rw [equalCenterBeta_apply]
    generalize hs : Real.sqrt (1 - 2 * a ^ 2) = s at hs_sq hden1
    generalize hr : Real.sqrt (1 - a ^ 2) = r at hr_sq hden1
    have hs3 : s ^ 3 = (1 - 2 * a ^ 2) * s := by linear_combination s * hs_sq
    have hs4 : s ^ 4 = (1 - 2 * a ^ 2) ^ 2 := by
      linear_combination (s ^ 2 + (1 - 2 * a ^ 2)) * hs_sq
    have hr3 : r ^ 3 = (1 - a ^ 2) * r := by linear_combination r * hr_sq
    have hr4 : r ^ 4 = (1 - a ^ 2) ^ 2 := by
      linear_combination (r ^ 2 + (1 - a ^ 2)) * hr_sq
    have hD_eq : (1 - 2 * α) ^ 2 * (6 * α + 1) *
        ((14 * α + 5) * a ^ 2 + 4 * (s * r - 1) * (2 * α + 1)) =
        (1 - 2 * α) ^ 2 * (1 + 6 * α) *
        (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2) := by
      ring_nf; rw [hs_sq, hr_sq]; ring
    rw [hD_eq]
    set D := (1 - 2 * α) ^ 2 * (1 + 6 * α) *
      (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)
    field_simp [hden1, h1m2a]; dsimp [D]; ring_nf; rw [hs4, hr4, hs3, hr3, hs_sq, hr_sq]; ring
  have hd2_crit : symmReducedDeriv2 a α (symmCriticalX a α) (symmCriticalY a α) = 0 := by
    unfold symmReducedDeriv2 symmCriticalX symmCriticalY; dsimp only
    rw [equalCenterBeta_apply]
    generalize hs : Real.sqrt (1 - 2 * a ^ 2) = s at hs_sq hden1
    generalize hr : Real.sqrt (1 - a ^ 2) = r at hr_sq hden1
    have hs3 : s ^ 3 = (1 - 2 * a ^ 2) * s := by linear_combination s * hs_sq
    have hs4 : s ^ 4 = (1 - 2 * a ^ 2) ^ 2 := by
      linear_combination (s ^ 2 + (1 - 2 * a ^ 2)) * hs_sq
    have hr3 : r ^ 3 = (1 - a ^ 2) * r := by linear_combination r * hr_sq
    have hr4 : r ^ 4 = (1 - a ^ 2) ^ 2 := by
      linear_combination (r ^ 2 + (1 - a ^ 2)) * hr_sq
    have hD_eq : (1 - 2 * α) ^ 2 * (6 * α + 1) *
        ((14 * α + 5) * a ^ 2 + 4 * (s * r - 1) * (2 * α + 1)) =
        (1 - 2 * α) ^ 2 * (1 + 6 * α) *
        (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2) := by
      ring_nf; rw [hs_sq, hr_sq]; ring
    rw [hD_eq]
    set D := (1 - 2 * α) ^ 2 * (1 + 6 * α) *
      (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2)
    field_simp [hden1, h1m2a]; dsimp [D]; ring_nf; rw [hs4, hr4, hs3, hr3, hs_sq, hr_sq]; ring
  constructor
  · rintro ⟨hd1, hd2⟩
    set x₀ := symmCriticalX a α; set y₀ := symmCriticalY a α
    set δ₁ := e₁ - x₀; set δ₂ := e₂ - y₀
    let s := Real.sqrt (1 - 2 * a ^ 2); let r := Real.sqrt (1 - a ^ 2)
    let β := equalCenterBeta a α; let c₁ := s - β; let c₂ := s - 4 * α * s + β
    let k := a ^ 2 * (1 - 2 * α) ^ 2 / 4
    have heq1 : (c₁ ^ 2 / 8) * δ₁ + (k + c₁ * c₂ / 8) * δ₂ = 0 := by
      have hsub : symmReducedDeriv1 a α e₁ e₂ - symmReducedDeriv1 a α x₀ y₀ = 0 := by
        rw [hd1, hd1_crit, sub_self]
      have hid : symmReducedDeriv1 a α e₁ e₂ - symmReducedDeriv1 a α x₀ y₀ =
          (c₁ ^ 2 / 8) * δ₁ + (k + c₁ * c₂ / 8) * δ₂ := by
        unfold symmReducedDeriv1; dsimp [δ₁, δ₂, c₁, c₂, k, s, β]; ring
      linarith
    have heq2 : (k + c₁ * c₂ / 8) * δ₁ + (c₂ ^ 2 / 8) * δ₂ = 0 := by
      have hsub : symmReducedDeriv2 a α e₁ e₂ - symmReducedDeriv2 a α x₀ y₀ = 0 := by
        rw [hd2, hd2_crit, sub_self]
      have hid : symmReducedDeriv2 a α e₁ e₂ - symmReducedDeriv2 a α x₀ y₀ =
          (k + c₁ * c₂ / 8) * δ₁ + (c₂ ^ 2 / 8) * δ₂ := by
        unfold symmReducedDeriv2; dsimp [δ₁, δ₂, c₁, c₂, k, s, β]; ring
      linarith
    have hdet : k * (k + c₁ * c₂ / 4) ≠ 0 := by
      have hk_ne : k ≠ 0 := by dsimp [k]; have ha0 : a ≠ 0 := ne_of_gt ha.pos; positivity
      have hkc : k + c₁ * c₂ / 4 =
          (1 + 6 * α) * (a ^ 2 * (2 * α - 1) - 2 * (1 + 2 * α) * (s - r) ^ 2) / 4 := by
        change a ^ 2 * (1 - 2 * α) ^ 2 / 4 +
            (Real.sqrt (1 - 2 * a ^ 2) - equalCenterBeta a α) *
              (Real.sqrt (1 - 2 * a ^ 2) - 4 * α * Real.sqrt (1 - 2 * a ^ 2) +
                equalCenterBeta a α) / 4 =
          (1 + 6 * α) * (a ^ 2 * (2 * α - 1) -
            2 * (1 + 2 * α) * (Real.sqrt (1 - 2 * a ^ 2) - Real.sqrt (1 - a ^ 2)) ^ 2) / 4
        rw [equalCenterBeta_apply]
        generalize hs : Real.sqrt (1 - 2 * a ^ 2) = s' at hs_sq
        generalize hr : Real.sqrt (1 - a ^ 2) = r' at hr_sq
        ring_nf; rw [hs_sq, hr_sq]; ring
      rw [hkc]; exact mul_ne_zero hk_ne (div_ne_zero (mul_ne_zero h1p6a hfac) (by norm_num))
    have hδ₁_prod : -(k * (k + c₁ * c₂ / 4)) * δ₁ = 0 := by
      calc -(k * (k + c₁ * c₂ / 4)) * δ₁
          = (c₂ ^ 2 / 8) * ((c₁ ^ 2 / 8) * δ₁ + (k + c₁ * c₂ / 8) * δ₂)
            - (k + c₁ * c₂ / 8) * ((k + c₁ * c₂ / 8) * δ₁ + (c₂ ^ 2 / 8) * δ₂) := by ring
        _ = (c₂ ^ 2 / 8) * 0 - (k + c₁ * c₂ / 8) * 0 := by rw [heq1, heq2]
        _ = 0 := by ring
    have hδ₂_prod : -(k * (k + c₁ * c₂ / 4)) * δ₂ = 0 := by
      calc -(k * (k + c₁ * c₂ / 4)) * δ₂
          = (c₁ ^ 2 / 8) * ((k + c₁ * c₂ / 8) * δ₁ + (c₂ ^ 2 / 8) * δ₂)
            - (k + c₁ * c₂ / 8) * ((c₁ ^ 2 / 8) * δ₁ + (k + c₁ * c₂ / 8) * δ₂) := by ring
        _ = (c₁ ^ 2 / 8) * 0 - (k + c₁ * c₂ / 8) * 0 := by rw [heq2, heq1]
        _ = 0 := by ring
    have hδ₁ : δ₁ = 0 := (mul_eq_zero.mp hδ₁_prod).resolve_left (neg_ne_zero.mpr hdet)
    have hδ₂ : δ₂ = 0 := (mul_eq_zero.mp hδ₂_prod).resolve_left (neg_ne_zero.mpr hdet)
    exact ⟨sub_eq_zero.mp hδ₁, sub_eq_zero.mp hδ₂⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨hd1_crit, hd2_crit⟩

private lemma isOpen_openTriangleDomain : IsOpen openTriangleDomain :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_fst)))

/-- Along the center-matching curve `β = β₀(α)` for `α ∈ [α_l, α_r]`, `f(·, ·, α, β₀(α))` has no
local extremum on `openTriangleDomain`. -/
lemma no_isLocalExtrOn_openTriangleDomain {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    {p : ℝ × ℝ} (hp : p ∈ openTriangleDomain) :
    ¬ IsLocalExtrOn (fun q : ℝ × ℝ ↦ simplifiedRadialError a α (equalCenterBeta a α) q.1 q.2)
      openTriangleDomain p := by
  intro hextr
  have hextr' := hextr.isLocalExtr (isOpen_openTriangleDomain.mem_nhds hp)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (h1.pow 2).add (h2.pow 2) using 1; refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  have hprod : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 ^ 2)
      ((p.1 ^ 2) • ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        + (p.2 ^ 2) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    convert (h1.pow 2).mul (h2.pow 2) using 1; refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  have hcomp := (hasFDerivAt_symmReducedError a α (symmElemMap p)).comp p (hsum.prodMk hprod)
  have heq : (fun q : ℝ × ℝ ↦ simplifiedRadialError a α (equalCenterBeta a α) q.1 q.2) =
      (fun e : ℝ × ℝ ↦ symmReducedError a α e.1 e.2) ∘ symmElemMap := by
    ext q; exact (symmReducedError_eq_simplifiedRadialError a α q.1 q.2).symm
  rw [heq] at hextr'
  have hfderiv0 := hextr'.fderiv_eq_zero; rw [hcomp.fderiv] at hfderiv0
  set d₁ := symmReducedDeriv1 a α (symmElemMap p).1 (symmElemMap p).2
  set d₂ := symmReducedDeriv2 a α (symmElemMap p).1 (symmElemMap p).2
  have hv1 : 2 * p.1 * (d₁ + p.2 ^ 2 * d₂) = 0 := by
    have h := DFunLike.congr_fun hfderiv0 (1, 0); simp at h; linarith
  have hv2 : 2 * p.2 * (d₁ + p.1 ^ 2 * d₂) = 0 := by
    have h := DFunLike.congr_fun hfderiv0 (0, 1); simp at h; linarith
  rcases hp with ⟨hp1_pos, hp1_lt, hp2_pos, hp2_lt⟩
  have heq1 : d₁ + p.2 ^ 2 * d₂ = 0 := (mul_eq_zero.mp hv1).resolve_left (by positivity)
  have heq2 : d₁ + p.1 ^ 2 * d₂ = 0 := (mul_eq_zero.mp hv2).resolve_left (by positivity)
  have hd₂ : d₂ = 0 := by
    have hsub : (p.1 ^ 2 - p.2 ^ 2) * d₂ = 0 := by linear_combination heq2 - heq1
    exact (mul_eq_zero.mp hsub).resolve_left (by nlinarith)
  have hd₁ : d₁ = 0 := by rw [hd₂, mul_zero, add_zero] at heq1; exact heq1
  have hcrit := (symmReducedDeriv_eq_zero_iff ha hα).mp ⟨hd₁, hd₂⟩
  have hy_gt : 1 < symmCriticalY a α := one_lt_symmCriticalY_of_mem_Icc ha hα
  have hp1_sq : p.1 ^ 2 < 1 := by nlinarith
  have hp2_sq : p.2 ^ 2 < 1 := by nlinarith
  have hy_lt : (symmElemMap p).2 < 1 := by dsimp [symmElemMap]; nlinarith
  linarith [hcrit.2]

end Papers.arxiv_2303_04434
