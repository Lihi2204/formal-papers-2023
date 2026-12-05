module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07055.GaussianCDF
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Phase Stefan Problem, Ordered Domain, and Self-Similar Profile

This module formalizes the geometric domain, piecewise-Gaussian self-similar profile,
PDE/jump verification, and classical Stefan–Riemann problem predicate from Section 1 of Evgeny
Yu. Panov, *"On solutions of an ill-posed Stefan problem"*
(`arXiv:2308.07055`):

1. **Multi-phase Stefan parameters and domain**: `StefanParams n` (`1 ≤ n`, strictly increasing
   phase transition temperatures `u 0 < u 1 < ... < u (n + 1)`, diffusivities `a i > 0`,
   thermal conductivities `k i > 0`, latent heats `d j ∈ ℝ`), together with the open convex
   ordered domain `stefanDomain n = {ξ ∈ EuclideanSpace ℝ (Fin n) | ξ 0 < ... < ξ (n - 1)}`.
2. **Interval CDF widths and self-similar profile**: `extCDF`, `intervalLeftCDF`,
   `intervalRightCDF`, `cdfDiff`, `stefanProfile`, `stefanSelfSimilar`, continuity, strict
   monotonicity, asymptotic limits (`u_-`, `u_+`), interior heat PDE, and spatial
   one-sided jump derivatives.
3. **Classical multi-phase Stefan–Riemann problem**: `IsClassicalStefanSolution` combining the
   heat PDE, free-boundary Stefan condition, and Riemann initial
   data.

## Main declarations

* `Papers.arxiv_2308_07055.StefanParams`: multi-phase Stefan parameters for `n ≥ 1` transitions.
* `Papers.arxiv_2308_07055.stefanDomain`: ordered open convex domain
  `Ω ⊂ EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2308_07055.cdfDiff`:
  positive interval Gaussian mass `F(ξ_i / a_i) - F(ξ_{i-1} / a_i)`.
* `Papers.arxiv_2308_07055.stefanProfile`, `stefanSelfSimilar`:
  self-similar profile `v` and `u`.
* `Papers.arxiv_2308_07055.selfSimilar_heatPDE`, `selfSimilar_oneSided_derivs`: interior heat
  equation and interface spatial slopes.
* `Papers.arxiv_2308_07055.IsClassicalStefanSolution`: classical PDE, Stefan
  condition, and Riemann initial condition.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 1: `StefanParams`, `IsClassicalStefanSolution`.
* Section 1: `stefanProfile`, `stefanSelfSimilar`, `continuous_stefanProfile`,
  `stefanProfile_strictMono`, `tendsto_stefanProfile_atBot`, `tendsto_stefanProfile_atTop`,
  `selfSimilar_heatPDE`, `selfSimilar_oneSided_derivs`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter Set
open scoped Topology

/-! ### Multi-phase Stefan parameters and ordered domain -/

/-- Multi-phase Stefan parameters with `n` phase-transition temperatures (`1 ≤ n`):
* `u : Fin (n + 2) → ℝ` strictly increasing (`u 0 < u 1 < ... < u (n + 1)`),
* `a : Fin (n + 1) → ℝ` positive diffusivity constants (`a i > 0`),
* `k : Fin (n + 1) → ℝ` positive thermal conductivities (`k i > 0`),
* `d : Fin n → ℝ` arbitrary latent heats / Stefan numbers (`d j ∈ ℝ`, possibly negative). -/
@[ext]
structure StefanParams (n : ℕ) where
  /-- Number of phase transitions is at least `1`. -/
  hn : 1 ≤ n
  /-- Phase transition and boundary temperatures `u_0 < u_1 < ... < u_{n+1}`. -/
  u : Fin (n + 2) → ℝ
  /-- Strict monotonicity of phase temperatures. -/
  u_strictMono : StrictMono u
  /-- Phase thermal diffusivities `a_i > 0`. -/
  a : Fin (n + 1) → ℝ
  /-- Positivity of diffusivities `a_i`. -/
  a_pos : ∀ i, 0 < a i
  /-- Phase thermal conductivities `k_i > 0`. -/
  k : Fin (n + 1) → ℝ
  /-- Positivity of thermal conductivities `k_i`. -/
  k_pos : ∀ i, 0 < k i
  /-- Stefan numbers (latent specific heats) `d_j ∈ ℝ`, allowed to be negative. -/
  d : Fin n → ℝ

namespace StefanParams

variable {n : ℕ} (P : StefanParams n)

/-- Thermal ratio `κ_i = k_i / a_i^2`. -/
def kappa (i : Fin (n + 1)) : ℝ := P.k i / P.a i ^ 2

/-- Unfolding formula for `StefanParams.kappa`. -/
theorem kappa_def (i : Fin (n + 1)) : P.kappa i = P.k i / P.a i ^ 2 := rfl

/-- Positivity of `κ_i = k_i / a_i^2`. -/
theorem kappa_pos (i : Fin (n + 1)) : 0 < P.kappa i :=
  div_pos (P.k_pos i) (sq_pos_of_pos (P.a_pos i))

/-- Positivity of each temperature jump `u_{i+1} - u_i`. -/
theorem u_succ_sub_pos (i : Fin (n + 1)) : 0 < P.u i.succ - P.u i.castSucc :=
  sub_pos.mpr (P.u_strictMono (Fin.castSucc_lt_succ (i := i)))

/-- Positivity of `k_i * (u_{i+1} - u_i)`. -/
theorem k_mul_u_diff_pos (i : Fin (n + 1)) :
    0 < P.k i * (P.u i.succ - P.u i.castSucc) :=
  mul_pos (P.k_pos i) (P.u_succ_sub_pos i)

/-- Positivity of `κ_i * (u_{i+1} - u_i)`. -/
theorem kappa_mul_u_diff_pos (i : Fin (n + 1)) :
    0 < P.kappa i * (P.u i.succ - P.u i.castSucc) :=
  mul_pos (P.kappa_pos i) (P.u_succ_sub_pos i)

end StefanParams

/-- Extended boundary value on `Fin (n + 2)`: `0` at `j = 0` (`-∞`), `F(ξ_{j-1} / a)` for
`1 ≤ j ≤ n`, and `1` at `j = n + 1` (`+∞`). -/
def extCDF {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) : ℝ :=
  if _h0 : j.val = 0 then 0
  else if _h1 : j.val = n + 1 then 1
  else stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / a)

/-- Unfolding formula for `extCDF`. -/
theorem extCDF_def {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 2)) :
    extCDF a ξ j =
      if _h0 : j.val = 0 then 0
      else if _h1 : j.val = n + 1 then 1
      else stefanCDF (ξ.ofLp ⟨j.val - 1, by omega⟩ / a) := rfl

@[simp]
theorem extCDF_zero {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    extCDF a ξ 0 = 0 := by simp [extCDF]

@[simp]
theorem extCDF_last {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    extCDF a ξ (Fin.last (n + 1)) = 1 := by
  simp [extCDF, Fin.last]

/-- Interior evaluation formula `extCDF a ξ j.succ.castSucc = F(ξ_j / a)`. -/
theorem extCDF_succ_castSucc {n : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    extCDF a ξ j.succ.castSucc = stefanCDF (ξ.ofLp j / a) := by
  rw [extCDF, dite_eq_right (by simp), dite_eq_right (by simp; omega)]
  rfl

/-- Open convex ordered domain `Ω = {ξ ∈ EuclideanSpace ℝ (Fin n) | ξ_0 < ... < ξ_{n-1}}`. -/
def stefanDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ j : Fin (n - 1), ξ.ofLp ⟨j.val, by omega⟩ < ξ.ofLp ⟨j.val + 1, by omega⟩}

/-- Membership characterization for `stefanDomain n`. -/
theorem mem_stefanDomain_iff {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ stefanDomain n ↔
      ∀ j : Fin (n - 1), ξ.ofLp ⟨j.val, by omega⟩ < ξ.ofLp ⟨j.val + 1, by omega⟩ :=
  Iff.rfl

/-- Strict coordinate monotonicity `ξ_i < ξ_j` for `i < j` on `stefanDomain n`. -/
theorem stefanDomain_strictMono {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) : StrictMono ξ.ofLp := by
  have hstep : ∀ m : ℕ, ∀ i j : Fin n,
      i.val < j.val → j.val - i.val = m → ξ.ofLp i < ξ.ofLp j := by
    intro m
    induction m with
    | zero => intro i j hij hm; omega
    | succ m ih =>
      intro i j hij hm
      have hj_lt : j.val < n := j.isLt
      rcases eq_or_ne m 0 with rfl | hm0
      · have hj : j = ⟨i.val + 1, by omega⟩ := by ext; simp; omega
        rw [hj]
        exact hξ ⟨i.val, by omega⟩
      · have hk_lt : i.val + 1 < n := by omega
        let k : Fin n := ⟨i.val + 1, hk_lt⟩
        have hk_val : k.val = i.val + 1 := rfl
        have hik : ξ.ofLp i < ξ.ofLp k := by simpa [k] using hξ ⟨i.val, by omega⟩
        have hkj : ξ.ofLp k < ξ.ofLp j := ih k j (by omega) (by omega)
        exact hik.trans hkj
  intro i j hij
  exact hstep (j.val - i.val) i j (Fin.lt_def.mp hij) rfl

/-- Openness of `stefanDomain n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_stefanDomain (n : ℕ) : IsOpen (stefanDomain n) := by
  rw [show stefanDomain n = ⋂ j : Fin (n - 1),
      {ξ : EuclideanSpace ℝ (Fin n) |
        0 < ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩} by
    ext ξ; simp only [mem_stefanDomain_iff, mem_iInter, mem_ofPred_eq, sub_pos]]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ?_
  have p1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp ⟨j.val + 1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨j.val + 1, by omega⟩).continuous
  have p0 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp ⟨j.val, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨j.val, by omega⟩).continuous
  exact p1.sub p0

/-- Convexity of `stefanDomain n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_stefanDomain (n : ℕ) : Convex ℝ (stefanDomain n) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [hy j]
  · nlinarith [hx j, hy j, ha_pos, hb]

/-- Nonemptiness of `stefanDomain n`. -/
theorem stefanDomain_nonempty (n : ℕ) : (stefanDomain n).Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (i.val : ℝ)), fun j ↦ ?_⟩
  simp only [PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
  norm_cast
  exact Nat.lt_succ_self j.val

/-- Lower `F`-value for interval `i` at `ξ`: `F(ξ_{i-1} / a_i)` (with `0` for `i = 0`). -/
def intervalLeftCDF {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  extCDF (P.a i) ξ i.castSucc

/-- Unfolding formula for `intervalLeftCDF`. -/
theorem intervalLeftCDF_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    intervalLeftCDF P ξ i = extCDF (P.a i) ξ i.castSucc := rfl

@[simp]
theorem intervalLeftCDF_zero {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    intervalLeftCDF P ξ 0 = 0 := by
  rw [intervalLeftCDF_def, Fin.castSucc_zero, extCDF_zero]

/-- Interior evaluation `intervalLeftCDF P ξ i = F(ξ_{i-1} / a_i)` when `0 < i`. -/
theorem intervalLeftCDF_pos {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hi0 : 0 < i.val) :
    intervalLeftCDF P ξ i = stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) := by
  rw [intervalLeftCDF_def]
  have hcast : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin n).succ.castSucc := by ext; simp; omega
  rw [hcast, extCDF_succ_castSucc]

/-- Upper `F`-value for interval `i` at `ξ`: `F(ξ_i / a_i)` (with `1` for `i = Fin.last n`). -/
def intervalRightCDF {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  extCDF (P.a i) ξ i.succ

/-- Unfolding formula for `intervalRightCDF`. -/
theorem intervalRightCDF_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    intervalRightCDF P ξ i = extCDF (P.a i) ξ i.succ := rfl

@[simp]
theorem intervalRightCDF_last {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    intervalRightCDF P ξ (Fin.last n) = 1 := by
  rw [intervalRightCDF_def, Fin.succ_last, extCDF_last]

/-- Interior evaluation `intervalRightCDF P ξ i = F(ξ_i / a_i)` when `i < n`. -/
theorem intervalRightCDF_lt {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hin : i.val < n) :
    intervalRightCDF P ξ i = stefanCDF (ξ.ofLp ⟨i.val, hin⟩ / P.a i) := by
  rw [intervalRightCDF_def]
  have hsucc : i.succ = (⟨i.val, hin⟩ : Fin n).succ.castSucc := by ext; simp
  rw [hsucc, extCDF_succ_castSucc]

/-- Width `Δ_i(ξ) = F(ξ_i / a_i) - F(ξ_{i-1} / a_i)` on phase interval `i : Fin (n + 1)`
(with 0-based `ξ_j`, `ξ_{-1} = -∞`, and `ξ_n = +∞`). -/
def cdfDiff {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  intervalRightCDF P ξ i - intervalLeftCDF P ξ i

/-- Unfolding formula for `cdfDiff`. -/
theorem cdfDiff_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    cdfDiff P ξ i = intervalRightCDF P ξ i - intervalLeftCDF P ξ i := rfl

/-- Leftmost phase width `Δ_0(ξ) = F(ξ_0 / a_0)`. -/
theorem cdfDiff_zero {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    cdfDiff P ξ 0 = stefanCDF (ξ.ofLp ⟨0, P.hn⟩ / P.a 0) := by
  have hlt0 : (0 : Fin (n + 1)).val < n := by rw [Fin.val_zero]; exact P.hn
  rw [cdfDiff_def, intervalLeftCDF_zero, intervalRightCDF_lt P ξ (i := 0) hlt0, sub_zero]
  have hidx : (⟨(0 : Fin (n + 1)).val, hlt0⟩ : Fin n) = ⟨0, P.hn⟩ := by ext; simp
  rw [hidx]

/-- Rightmost phase width `Δ_n(ξ) = 1 - F(ξ_{n-1} / a_n)`. -/
theorem cdfDiff_last {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    cdfDiff P ξ (Fin.last n) =
      1 - stefanCDF (ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ / P.a (Fin.last n)) := by
  have hpos : 0 < (Fin.last n : Fin (n + 1)).val := by rw [Fin.val_last]; exact P.hn
  rw [cdfDiff_def, intervalRightCDF_last, intervalLeftCDF_pos P ξ hpos]
  have hidx : (⟨(Fin.last n : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
      ⟨n - 1, by have := P.hn; omega⟩ := by
    ext; simp [Fin.val_last]
  rw [hidx]

/-- Interior phase width `Δ_i(ξ) = F(ξ_i / a_i) - F(ξ_{i-1} / a_i)` for `0 < i < n`. -/
theorem cdfDiff_interior {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n) :
    cdfDiff P ξ i =
      stefanCDF (ξ.ofLp ⟨i.val, hin⟩ / P.a i) -
        stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) := by
  rw [cdfDiff_def, intervalRightCDF_lt P ξ hin, intervalLeftCDF_pos P ξ hi0]

/-- Strict positivity `0 < cdfDiff P ξ i` for every `ξ ∈ stefanDomain n` and phase `i`. -/
theorem cdfDiff_pos {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) : 0 < cdfDiff P ξ i := by
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0; rw [cdfDiff_zero]; exact stefanCDF_pos _
  · by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn
      subst hin; rw [cdfDiff_last]; exact sub_pos.mpr (stefanCDF_lt_one _)
    · have h0' : 0 < i.val := Nat.pos_of_ne_zero h0
      have hn' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
      rw [cdfDiff_interior P ξ h0' hn', sub_pos]
      exact stefanCDF_strictMono (div_lt_div_of_pos_right
        (stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (by omega))) (P.a_pos i))

/-- Strict upper bound `cdfDiff P ξ i < 1` for every `ξ` and phase `i`. -/
theorem cdfDiff_lt_one {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : cdfDiff P ξ i < 1 := by
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0; rw [cdfDiff_zero]; exact stefanCDF_lt_one _
  · by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn
      subst hin; rw [cdfDiff_last]
      linarith [stefanCDF_pos (ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ / P.a (Fin.last n))]
    · have h0' : 0 < i.val := Nat.pos_of_ne_zero h0
      have hn' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
      rw [cdfDiff_interior P ξ h0' hn']
      linarith [stefanCDF_lt_one (ξ.ofLp ⟨i.val, hn'⟩ / P.a i),
        stefanCDF_pos (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i)]

/-- Strict positivity `0 < -Real.log (cdfDiff P ξ i)` on `stefanDomain n`. -/
theorem neg_log_cdfDiff_pos {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) : 0 < -Real.log (cdfDiff P ξ i) :=
  neg_pos.mpr (Real.log_neg (cdfDiff_pos P hξ i) (cdfDiff_lt_one P ξ i))

/-! ### Self-similar profile and classical multi-phase Stefan problem -/

/-- Explicit self-similar profile `v(s)` from on `(-∞, +∞)`:
piecewise-Gaussian interpolation through `(ξ_j, u_{j+1})`. -/
def stefanProfile {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  if hbot : s < ξ.ofLp ⟨0, P.hn⟩ then
    P.u 0 + (P.u 1 - P.u 0) / cdfDiff P ξ 0 * stefanCDF (s / P.a 0)
  else if htop : ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ ≤ s then
    P.u (Fin.last n).castSucc +
      (P.u (Fin.last (n + 1)) - P.u (Fin.last n).castSucc) / cdfDiff P ξ (Fin.last n) *
        (stefanCDF (s / P.a (Fin.last n)) -
          stefanCDF (ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ / P.a (Fin.last n)))
  else
    let i : Fin (n + 1) :=
      ⟨Finset.card (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s), by
        have hlt : Finset.univ.filter (fun j : Fin n ↦ ξ.ofLp j ≤ s) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ htop ?_⟩
          have hmem : (⟨n - 1, by have := P.hn; omega⟩ : Fin n) ∈
              Finset.univ.filter (fun j : Fin n ↦ ξ.ofLp j ≤ s) := by
            rw [heq]; exact Finset.mem_univ _
          exact (Finset.mem_filter.mp hmem).2
        have hcard := Finset.card_lt_card hlt
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        omega⟩
    P.u i.castSucc +
      (P.u i.succ - P.u i.castSucc) / cdfDiff P ξ i *
        (stefanCDF (s / P.a i) -
          stefanCDF (ξ.ofLp ⟨i.val - 1, by
            have h0 : 0 < (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card :=
              Finset.card_pos.mpr
                ⟨⟨0, P.hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hbot⟩⟩
            have hi_lt : (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card ≤ n :=
              (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
            change 0 < (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card at h0
            omega⟩ / P.a i))

/-- Self-similar space-time function `u(t, x) = v(x / √t)` on `t > 0, x ∈ ℝ`. -/
def stefanSelfSimilar {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (t x : ℝ) : ℝ :=
  stefanProfile P ξ (x / Real.sqrt t)

/-- Unfolding formula for `stefanSelfSimilar`. -/
theorem stefanSelfSimilar_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (t x : ℝ) :
    stefanSelfSimilar P ξ t x = stefanProfile P ξ (x / Real.sqrt t) := rfl

/-- Auxiliary formula for the profile on phase interval `i` (`0 ≤ i ≤ n`). -/
def phaseProfileBranch {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) (s : ℝ) : ℝ :=
  P.u i.castSucc +
    (P.u i.succ - P.u i.castSucc) / cdfDiff P ξ i *
      (stefanCDF (s / P.a i) - intervalLeftCDF P ξ i)

/-- Unfolding formula for `phaseProfileBranch`. -/
theorem phaseProfileBranch_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) (s : ℝ) :
    phaseProfileBranch P ξ i s =
      P.u i.castSucc +
        (P.u i.succ - P.u i.castSucc) / cdfDiff P ξ i *
          (stefanCDF (s / P.a i) - intervalLeftCDF P ξ i) := rfl

/-- Branch identification `stefanProfile P ξ s = phaseProfileBranch P ξ 0 s` for `s < ξ_0`. -/
lemma stefanProfile_eq_branch_zero {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : s < ξ.ofLp ⟨0, P.hn⟩) :
    stefanProfile P ξ s = phaseProfileBranch P ξ 0 s := by
  rw [stefanProfile, dite_eq_left hs, phaseProfileBranch_def, intervalLeftCDF_zero, sub_zero]
  rfl

/-- Branch identification on the rightmost phase `ξ_{n-1} ≤ s` for `ξ ∈ stefanDomain n`. -/
lemma stefanProfile_eq_branch_last {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) {s : ℝ}
    (hs : ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ ≤ s) :
    stefanProfile P ξ s = phaseProfileBranch P ξ (Fin.last n) s := by
  have hn_pos : 0 < n := P.hn
  have hnot : ¬ s < ξ.ofLp ⟨0, hn_pos⟩ := by
    have hle : ξ.ofLp ⟨0, hn_pos⟩ ≤ ξ.ofLp ⟨n - 1, by omega⟩ :=
      (stefanDomain_strictMono hξ).monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hpos : 0 < (Fin.last n : Fin (n + 1)).val := by rw [Fin.val_last]; exact hn_pos
  rw [stefanProfile, dite_eq_right hnot, dite_eq_left hs, phaseProfileBranch_def,
    intervalLeftCDF_pos P ξ hpos]
  have hidx : (⟨(Fin.last n : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
      ⟨n - 1, by omega⟩ := by
    ext; simp [Fin.val_last]
  rw [hidx]
  rfl

private lemma card_fin_filter_lt_val {n : ℕ} {k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < k) =
      (Finset.range k).attach.map
        ⟨fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans_le hk⟩,
          fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      exact Finset.mem_map.mpr ⟨⟨j.val, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, rfl⟩
    · intro h
      obtain ⟨m, _, hm⟩ := Finset.mem_map.mp h
      rw [← hm]
      exact Finset.mem_range.mp m.2
  rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Branch identification on interior phase `i` (`0 < i < n`) for `ξ_{i-1} ≤ s < ξ_i`. -/
lemma stefanProfile_eq_branch_interior {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n) {s : ℝ}
    (hs1 : ξ.ofLp ⟨i.val - 1, by omega⟩ ≤ s) (hs2 : s < ξ.ofLp ⟨i.val, hin⟩) :
    stefanProfile P ξ s = phaseProfileBranch P ξ i s := by
  have hn_pos : 0 < n := P.hn
  have hmono := stefanDomain_strictMono hξ
  have hnot0 : ¬ s < ξ.ofLp ⟨0, hn_pos⟩ := by
    have hle : ξ.ofLp ⟨0, hn_pos⟩ ≤ ξ.ofLp ⟨i.val - 1, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hnotlast : ¬ ξ.ofLp ⟨n - 1, by omega⟩ ≤ s := by
    have hlt : ξ.ofLp ⟨i.val, hin⟩ ≤ ξ.ofLp ⟨n - 1, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  rw [stefanProfile, dite_eq_right hnot0, dite_eq_right hnotlast]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hge
      push Not at hge
      linarith [hmono.monotone (Fin.mk_le_mk.mpr hge : (⟨i.val, hin⟩ : Fin n) ≤ j)]
    · intro hj
      have hj' : j.val ≤ i.val - 1 := by omega
      exact (hmono.monotone (Fin.mk_le_mk.mpr hj')).trans hs1
  have hcard : (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card = i.val := by
    rw [hfilt]; exact card_fin_filter_lt_val hin.le
  have hieq : (⟨(Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card, by
      have : (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card < n := by
        rw [hcard]; exact hin
      omega⟩ : Fin (n + 1)) = i := by
    ext; exact hcard
  have hidx_fn :
      ∀ h_pf : (Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card - 1 < n,
      (⟨(Finset.univ.filter fun j : Fin n ↦ ξ.ofLp j ≤ s).card - 1, h_pf⟩ : Fin n) =
        ⟨i.val - 1, by omega⟩ := by
    intro _; ext; simp [hcard]
  dsimp only
  simp_rw [hieq, hidx_fn]
  rw [phaseProfileBranch_def, intervalLeftCDF_pos P ξ hi0]

/-- Unified open-interval branch identification for `stefanProfile P ξ` on phase `i`. -/
theorem stefanProfile_eq_branch {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) {s : ℝ}
    (hs1 : ∀ (h0 : 0 < i.val), ξ.ofLp ⟨i.val - 1, by omega⟩ < s)
    (hs2 : ∀ (hn : i.val < n), s < ξ.ofLp ⟨i.val, hn⟩) :
    stefanProfile P ξ s = phaseProfileBranch P ξ i s := by
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0; exact stefanProfile_eq_branch_zero P (hs2 P.hn)
  · by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn
      subst hin; exact stefanProfile_eq_branch_last P hξ (hs1 P.hn).le
    · have h0' : 0 < i.val := Nat.pos_of_ne_zero h0
      have hn' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
      exact stefanProfile_eq_branch_interior P hξ h0' hn' (hs1 h0').le (hs2 hn')

/-- Interface temperature value `stefanProfile P ξ (ξ_j) = u_{j+1}` on `stefanDomain n`. -/
lemma stefanProfile_at_interface {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    stefanProfile P ξ (ξ.ofLp j) = P.u j.succ.castSucc := by
  have hn_pos : 0 < n := P.hn
  have hj_lt : j.val < n := j.isLt
  by_cases hjn : j.val = n - 1
  · have hj : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
    have hpos : 0 < (Fin.last n : Fin (n + 1)).val := by rw [Fin.val_last]; exact hn_pos
    rw [hj, stefanProfile_eq_branch_last P hξ le_rfl, phaseProfileBranch_def,
      intervalLeftCDF_pos P ξ hpos,
      show (⟨(Fin.last n : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ from by ext; simp [Fin.val_last]]
    simp only [sub_self, mul_zero, add_zero]
    exact congrArg P.u (Fin.ext (by simp [Fin.val_last]; omega))
  · have hlt : j.val + 1 < n := by omega
    let i : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have hs2 : ξ.ofLp j < ξ.ofLp ⟨i.val, hlt⟩ :=
      stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (by simp [i]))
    rw [stefanProfile_eq_branch_interior P hξ (i := i) (by simp [i]) hlt
      (by simp [i]) hs2, phaseProfileBranch_def, intervalLeftCDF_pos P ξ (by simp [i])]
    have hj_eq : (⟨i.val - 1, by omega⟩ : Fin n) = j := by ext; simp [i]
    rw [hj_eq, sub_self, mul_zero, add_zero]
    exact congrArg P.u (Fin.ext (by simp [i]))

/-- Left endpoint value `phaseProfileBranch P ξ i (ξ_{i-1}) = u_i` when `0 < i`. -/
theorem phaseProfileBranch_at_left {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    {i : Fin (n + 1)} (hi0 : 0 < i.val) :
    phaseProfileBranch P ξ i (ξ.ofLp ⟨i.val - 1, by omega⟩) = P.u i.castSucc := by
  rw [phaseProfileBranch_def, intervalLeftCDF_pos P ξ hi0, sub_self, mul_zero, add_zero]

/-- Right endpoint value `phaseProfileBranch P ξ i (ξ_i) = u_{i+1}` when `i < n`. -/
theorem phaseProfileBranch_at_right {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) {i : Fin (n + 1)} (hin : i.val < n) :
    phaseProfileBranch P ξ i (ξ.ofLp ⟨i.val, hin⟩) = P.u i.succ := by
  rw [phaseProfileBranch_def, ← intervalRightCDF_lt P ξ hin, ← cdfDiff_def,
    div_mul_cancel₀ _ (cdfDiff_pos P hξ i).ne']
  ring

private lemma card_fin_filter_prefix {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ ⦃i j : Fin n⦄, i ≤ j → p j → p i) :
    ∀ j : Fin n, p j ↔ j.val < (Finset.univ.filter p).card := by
  intro j
  let S := Finset.univ.filter p
  by_contra hiff
  have heq : S = Finset.univ.filter fun k : Fin n ↦ k.val < S.card := by
    ext k
    have hk_lt : k.val < n := k.isLt
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      have hsub : (Finset.univ.filter fun m : Fin n ↦ m.val < k.val + 1) ⊆
          Finset.univ.filter p := fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hp (Fin.mk_le_mk.mpr (by omega)) hk
      have hc := Finset.card_le_card hsub
      rw [card_fin_filter_lt_val (by omega : k.val + 1 ≤ n)] at hc
      have hle : k.val + 1 ≤ S.card := hc
      omega
    · intro hk
      by_contra hnot
      have hsub : Finset.univ.filter p ⊆ Finset.univ.filter fun m : Fin n ↦ m.val < k.val :=
        fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        by_contra hge
        push Not at hge
        exact hnot (hp (Fin.mk_le_mk.mpr hge) hm)
      have hc := Finset.card_le_card hsub
      rw [card_fin_filter_lt_val hk_lt.le] at hc
      have hle : S.card ≤ k.val := hc
      exact (not_lt_of_ge hle) hk
  have hjmem := congrArg (j ∈ ·) heq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
  exact hiff (eq_iff_iff.mp hjmem)

/-- Global continuity of `stefanProfile P ξ` on `ℝ` for `ξ ∈ stefanDomain n`. -/
theorem continuous_stefanProfile {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) : Continuous (stefanProfile P ξ) := by
  have hn_pos : 0 < n := P.hn
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs0 : s < ξ.ofLp ⟨0, hn_pos⟩
  · have hev : stefanProfile P ξ =ᶠ[𝓝 s] phaseProfileBranch P ξ 0 := by
      filter_upwards [Iio_mem_nhds hs0] with t ht using stefanProfile_eq_branch_zero P ht
    refine ContinuousAt.congr ?_ hev.symm
    rw [funext (phaseProfileBranch_def P ξ 0)]; fun_prop
  · by_cases hslast : ξ.ofLp ⟨n - 1, by omega⟩ < s
    · have hev : stefanProfile P ξ =ᶠ[𝓝 s] phaseProfileBranch P ξ (Fin.last n) := by
        filter_upwards [Ioi_mem_nhds hslast] with t ht using stefanProfile_eq_branch_last P hξ ht.le
      refine ContinuousAt.congr ?_ hev.symm
      rw [funext (phaseProfileBranch_def P ξ (Fin.last n))]; fun_prop
    · push Not at hs0 hslast
      by_cases hmem : ∃ j : Fin n, ξ.ofLp j = s
      · obtain ⟨j, rfl⟩ := hmem
        have hj_lt_n : j.val < n := j.isLt
        have hright : ContinuousWithinAt (stefanProfile P ξ) (Set.Ici (ξ.ofLp j)) (ξ.ofLp j) := by
          have hev : stefanProfile P ξ =ᶠ[𝓝[≥] ξ.ofLp j] phaseProfileBranch P ξ j.succ := by
            by_cases hjn : j.val = n - 1
            · have hj_last : j.succ = Fin.last n := by
                ext; simp [Fin.val_succ, Fin.val_last, hjn]; omega
              rw [hj_last]
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hjeq : (⟨n - 1, by omega⟩ : Fin n) = j := by ext; simp [hjn]
              exact stefanProfile_eq_branch_last P hξ (hjeq.symm ▸ ht)
            · have hlt : j.val + 1 < n := by omega
              have hj_lt : ξ.ofLp j < ξ.ofLp ⟨j.val + 1, hlt⟩ :=
                stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (by omega))
              filter_upwards [Ico_mem_nhdsGE hj_lt] with t ht
              exact stefanProfile_eq_branch_interior P hξ (by simp)
                (by rw [Fin.val_succ]; exact hlt)
                (by simpa [Fin.val_succ] using ht.1) (by simpa [Fin.val_succ] using ht.2)
          refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev ?_
          · have hcont : Continuous (phaseProfileBranch P ξ j.succ) := by
              rw [funext (phaseProfileBranch_def P ξ j.succ)]; fun_prop
            exact hcont.continuousAt.continuousWithinAt
          · rw [stefanProfile_at_interface P hξ j]
            have hleft_b := phaseProfileBranch_at_left P ξ (i := j.succ) (by simp)
            have hjeq : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by
              ext; simp [Fin.val_succ]
            rw [hjeq] at hleft_b
            exact (hleft_b.trans (congrArg P.u (Fin.ext (by simp)))).symm
        have hleft : ContinuousWithinAt (stefanProfile P ξ) (Set.Iic (ξ.ofLp j)) (ξ.ofLp j) := by
          have hev : stefanProfile P ξ =ᶠ[𝓝[≤] ξ.ofLp j]
              phaseProfileBranch P ξ j.castSucc := by
            by_cases hj0 : j.val = 0
            · have hj_zero : j.castSucc = 0 := by ext; simp [hj0]
              have hjeq0 : (⟨0, hn_pos⟩ : Fin n) = j := by ext; simp [hj0]
              rw [hj_zero]
              filter_upwards [self_mem_nhdsWithin] with t ht
              rcases lt_or_eq_of_le ht with ht_lt | rfl
              · exact stefanProfile_eq_branch_zero P (hjeq0 ▸ ht_lt)
              · rw [stefanProfile_at_interface P hξ j]
                have h0lt : (0 : Fin (n + 1)).val < n := by rw [Fin.val_zero]; exact hn_pos
                have hrb := phaseProfileBranch_at_right P hξ (i := 0) h0lt
                have hjeq0' : (⟨(0 : Fin (n + 1)).val, h0lt⟩ : Fin n) = j := by ext; simp [hj0]
                rw [hjeq0'] at hrb
                exact (hrb.trans (congrArg P.u (Fin.ext (by simp [hj0])))).symm
            · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
              have hj_pred : ξ.ofLp ⟨j.val - 1, by omega⟩ < ξ.ofLp j :=
                stefanDomain_strictMono hξ (Fin.mk_lt_mk.mpr (by omega))
              filter_upwards [Ioc_mem_nhdsLE hj_pred] with t ht
              rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
              · exact stefanProfile_eq_branch_interior P hξ hj_pos (by exact hj_lt_n)
                  ht.1.le ht_lt
              · rw [stefanProfile_at_interface P hξ j]
                have hcast_lt : j.castSucc.val < n := by
                  rw [Fin.val_castSucc]; exact hj_lt_n
                have hrb := phaseProfileBranch_at_right P hξ (i := j.castSucc) hcast_lt
                have hjeq : (⟨j.castSucc.val, hcast_lt⟩ : Fin n) = j := by ext; simp
                rw [hjeq] at hrb
                exact (hrb.trans (congrArg P.u (Fin.ext (by simp)))).symm
          refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev ?_
          · have hcont : Continuous (phaseProfileBranch P ξ j.castSucc) := by
              rw [funext (phaseProfileBranch_def P ξ j.castSucc)]; fun_prop
            exact hcont.continuousAt.continuousWithinAt
          · rw [stefanProfile_at_interface P hξ j]
            have hcast_lt : j.castSucc.val < n := by
              rw [Fin.val_castSucc]; exact hj_lt_n
            have hrb := phaseProfileBranch_at_right P hξ (i := j.castSucc) hcast_lt
            have hjeq : (⟨j.castSucc.val, hcast_lt⟩ : Fin n) = j := by ext; simp
            rw [hjeq] at hrb
            exact (hrb.trans (congrArg P.u (Fin.ext (by simp)))).symm
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
      · push Not at hmem
        have hs0' : ξ.ofLp ⟨0, hn_pos⟩ < s := lt_of_le_of_ne hs0 (hmem ⟨0, hn_pos⟩)
        have hslast' : s < ξ.ofLp ⟨n - 1, by omega⟩ :=
          lt_of_le_of_ne hslast (Ne.symm (hmem ⟨n - 1, by omega⟩))
        let p : Fin n → Prop := fun j ↦ ξ.ofLp j < s
        have hmono := stefanDomain_strictMono hξ
        have hle_i := card_fin_filter_prefix p fun i j hij hj ↦ (hmono.monotone hij).trans_lt hj
        have hi0 : 0 < (Finset.univ.filter p).card := Finset.card_pos.mpr
          ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0'⟩⟩
        have hin : (Finset.univ.filter p).card < n := by
          by_contra hge
          have := (hle_i ⟨n - 1, by omega⟩).mpr (by simp; omega)
          exact hslast'.not_gt this
        let i : Fin (n + 1) := ⟨(Finset.univ.filter p).card, by omega⟩
        have hi_pos : 0 < i.val := hi0
        have hi_lt_n : i.val < n := hin
        have hs_left : ξ.ofLp ⟨i.val - 1, by omega⟩ < s :=
          (hle_i ⟨i.val - 1, by omega⟩).mpr (Nat.sub_lt hi_pos Nat.one_pos)
        have hs_right : s < ξ.ofLp ⟨i.val, hin⟩ := by
          have hnot : ¬ ξ.ofLp ⟨i.val, hin⟩ < s := fun h ↦ by
            have hlt : i.val < (Finset.univ.filter p).card := (hle_i ⟨i.val, hin⟩).mp h
            exact lt_irrefl i.val hlt
          exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hmem ⟨i.val, hin⟩))
        have hev : stefanProfile P ξ =ᶠ[𝓝 s] phaseProfileBranch P ξ i := by
          filter_upwards [Ioo_mem_nhds hs_left hs_right] with t ht
          exact stefanProfile_eq_branch_interior P hξ hi_pos hi_lt_n ht.1.le ht.2
        refine ContinuousAt.congr ?_ hev.symm
        rw [funext (phaseProfileBranch_def P ξ i)]; fun_prop

/-- Strict monotonicity of each branch `phaseProfileBranch P ξ i` on `ℝ`. -/
theorem strictMonoOn_phaseProfileBranch {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) :
    StrictMono (phaseProfileBranch P ξ i) := fun s t hst ↦ by
  rw [phaseProfileBranch_def, phaseProfileBranch_def]
  have hfac : 0 < (P.u i.succ - P.u i.castSucc) / cdfDiff P ξ i :=
    div_pos (P.u_succ_sub_pos i) (cdfDiff_pos P hξ i)
  have hcdf : stefanCDF (s / P.a i) < stefanCDF (t / P.a i) :=
    stefanCDF_strictMono (div_lt_div_of_pos_right hst (P.a_pos i))
  nlinarith

private lemma stefanProfile_strictMono_interval {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) {s t : ℝ}
    (hs1 : ∀ (h0 : 0 < i.val), ξ.ofLp ⟨i.val - 1, by omega⟩ ≤ s)
    (ht2 : ∀ (hn : i.val < n), t ≤ ξ.ofLp ⟨i.val, hn⟩) (hst : s < t) :
    stefanProfile P ξ s < stefanProfile P ξ t := by
  have hn_pos : 0 < n := P.hn
  by_cases h0 : 0 < i.val
  · have hs1' := hs1 h0
    by_cases hn : i.val < n
    · have ht2' := ht2 hn
      rcases eq_or_lt_of_le hs1' with rfl | hs_lt
      · rcases eq_or_lt_of_le ht2' with rfl | ht_lt
        · rw [stefanProfile_at_interface P hξ ⟨i.val - 1, by omega⟩,
            stefanProfile_at_interface P hξ ⟨i.val, hn⟩]
          exact P.u_strictMono (Fin.lt_def.mpr (by
            simp only [Fin.val_castSucc, Fin.val_succ]; omega))
        · have h1 : stefanProfile P ξ (ξ.ofLp ⟨i.val - 1, by omega⟩) =
              phaseProfileBranch P ξ i (ξ.ofLp ⟨i.val - 1, by omega⟩) := by
            rw [stefanProfile_at_interface P hξ ⟨i.val - 1, by omega⟩,
              phaseProfileBranch_at_left P ξ h0]
            congr 1; ext; simp; omega
          have h2 : stefanProfile P ξ t = phaseProfileBranch P ξ i t :=
            stefanProfile_eq_branch_interior P hξ h0 hn hst.le ht_lt
          rw [h1, h2]
          exact strictMonoOn_phaseProfileBranch P hξ i hst
      · rcases eq_or_lt_of_le ht2' with rfl | ht_lt
        · have h1 : stefanProfile P ξ s = phaseProfileBranch P ξ i s :=
            stefanProfile_eq_branch_interior P hξ h0 hn hs_lt.le hst
          have h2 : stefanProfile P ξ (ξ.ofLp ⟨i.val, hn⟩) =
              phaseProfileBranch P ξ i (ξ.ofLp ⟨i.val, hn⟩) := by
            rw [stefanProfile_at_interface P hξ ⟨i.val, hn⟩,
              phaseProfileBranch_at_right P hξ hn]
            rfl
          rw [h1, h2]
          exact strictMonoOn_phaseProfileBranch P hξ i hst
        · rw [stefanProfile_eq_branch_interior P hξ h0 hn hs_lt.le (hst.trans ht_lt),
            stefanProfile_eq_branch_interior P hξ h0 hn (hs_lt.trans hst).le ht_lt]
          exact strictMonoOn_phaseProfileBranch P hξ i hst
    · have hin : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst hin
      have hpos_last : 0 < (Fin.last n : Fin (n + 1)).val := by rw [Fin.val_last]; exact hn_pos
      have hs1'' : ξ.ofLp ⟨n - 1, by omega⟩ ≤ s := by
        have h1 := hs1 hpos_last
        have hidx : (⟨(Fin.last n : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
            ⟨n - 1, by omega⟩ := by ext; simp [Fin.val_last]
        rwa [hidx] at h1
      rw [stefanProfile_eq_branch_last P hξ hs1'',
        stefanProfile_eq_branch_last P hξ (hs1''.trans hst.le)]
      exact strictMonoOn_phaseProfileBranch P hξ (Fin.last n) hst
  · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hi0
    have h0lt : (0 : Fin (n + 1)).val < n := by rw [Fin.val_zero]; exact hn_pos
    have h0idx : (⟨(0 : Fin (n + 1)).val, h0lt⟩ : Fin n) = ⟨0, hn_pos⟩ := by ext; simp
    have ht2' : t ≤ ξ.ofLp ⟨0, hn_pos⟩ := by simpa [h0idx] using ht2 h0lt
    rcases eq_or_lt_of_le ht2' with rfl | ht_lt
    · rw [stefanProfile_eq_branch_zero P hst, stefanProfile_at_interface P hξ ⟨0, hn_pos⟩]
      have hrb := phaseProfileBranch_at_right P hξ (i := 0) h0lt
      rw [h0idx] at hrb
      have hu : P.u (⟨0, hn_pos⟩ : Fin n).succ.castSucc = P.u (0 : Fin (n + 1)).succ :=
        congrArg P.u (Fin.ext (by simp))
      rw [hu, ← hrb]
      exact strictMonoOn_phaseProfileBranch P hξ 0 hst
    · rw [stefanProfile_eq_branch_zero P (hst.trans ht_lt), stefanProfile_eq_branch_zero P ht_lt]
      exact strictMonoOn_phaseProfileBranch P hξ 0 hst

private lemma stefanProfile_lt_interface {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) :
    ∀ k : ℕ, ∀ hk : k < n, ∀ s : ℝ, s < ξ.ofLp ⟨k, hk⟩ →
      stefanProfile P ξ s < stefanProfile P ξ (ξ.ofLp ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk s hs
    exact stefanProfile_strictMono_interval P hξ 0
      (fun h ↦ by simp at h) (fun _ ↦ le_rfl) hs
  | succ m ih =>
    intro hk s hs
    have hm_lt : m < n := by omega
    have h_step : stefanProfile P ξ (ξ.ofLp ⟨m, hm_lt⟩) <
        stefanProfile P ξ (ξ.ofLp ⟨m + 1, hk⟩) := by
      rw [stefanProfile_at_interface P hξ ⟨m, hm_lt⟩,
        stefanProfile_at_interface P hξ ⟨m + 1, hk⟩]
      exact P.u_strictMono (Fin.mk_lt_mk.mpr (by simp))
    rcases lt_or_ge s (ξ.ofLp ⟨m, hm_lt⟩) with hlt | hge
    · exact (ih hm_lt s hlt).trans h_step
    · refine stefanProfile_strictMono_interval P hξ ⟨m + 1, by omega⟩ ?_ ?_ hs
      · intro _; simpa using hge
      · intro _; exact le_rfl

private lemma stefanProfile_interface_lt {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n)
    (k : ℕ) (hk : k < n) (t : ℝ) (ht : ξ.ofLp ⟨k, hk⟩ < t) :
    stefanProfile P ξ (ξ.ofLp ⟨k, hk⟩) < stefanProfile P ξ t := by
  have hm_ind : ∀ d m : ℕ, d = n - 1 - m → ∀ (hm' : m < n), ∀ z : ℝ, ξ.ofLp ⟨m, hm'⟩ < z →
      stefanProfile P ξ (ξ.ofLp ⟨m, hm'⟩) < stefanProfile P ξ z := by
    intro d
    induction d with
    | zero =>
      intro m hd hm' z hz
      have hlast : m = n - 1 := by omega
      subst hlast
      exact stefanProfile_strictMono_interval P hξ (Fin.last n)
        (fun _ ↦ le_rfl) (fun h ↦ by simp at h) hz
    | succ d' ih =>
      intro m hd hm' z hz
      have hm1 : m + 1 < n := by omega
      have h_step : stefanProfile P ξ (ξ.ofLp ⟨m, hm'⟩) <
          stefanProfile P ξ (ξ.ofLp ⟨m + 1, hm1⟩) := by
        rw [stefanProfile_at_interface P hξ ⟨m, hm'⟩,
          stefanProfile_at_interface P hξ ⟨m + 1, hm1⟩]
        exact P.u_strictMono (Fin.mk_lt_mk.mpr (by simp))
      rcases le_or_gt z (ξ.ofLp ⟨m + 1, hm1⟩) with hle | hgt
      · exact stefanProfile_strictMono_interval P hξ ⟨m + 1, by omega⟩
          (fun _ ↦ le_rfl) (fun _ ↦ hle) hz
      · exact h_step.trans (ih (m + 1) (by omega) hm1 z hgt)
  exact hm_ind (n - 1 - k) k rfl hk t ht

/-- Global strict monotonicity of `stefanProfile P ξ` on `ℝ` for `ξ ∈ stefanDomain n`. -/
theorem stefanProfile_strictMono {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) : StrictMono (stefanProfile P ξ) := by
  intro s t hst
  have hn_pos : 0 < n := P.hn
  have hmono_coord := stefanDomain_strictMono hξ
  by_cases hbetween : ∃ j : Fin n, s ≤ ξ.ofLp j ∧ ξ.ofLp j ≤ t
  · obtain ⟨j, hsj, hjt⟩ := hbetween
    rcases eq_or_lt_of_le hsj with rfl | hs_lt
    · exact stefanProfile_interface_lt P hξ j.val j.isLt t
        (lt_of_le_of_ne hjt fun heq ↦ by rw [← heq] at hst; exact lt_irrefl _ hst)
    · rcases eq_or_lt_of_le hjt with rfl | ht_gt
      · exact stefanProfile_lt_interface P hξ j.val j.isLt s hs_lt
      · exact (stefanProfile_lt_interface P hξ j.val j.isLt s hs_lt).trans
          (stefanProfile_interface_lt P hξ j.val j.isLt t ht_gt)
  · push Not at hbetween
    by_cases hs_top : ξ.ofLp ⟨n - 1, by omega⟩ < s
    · exact stefanProfile_strictMono_interval P hξ (Fin.last n)
        (fun _ ↦ hs_top.le) (fun h ↦ by simp at h) hst
    · have hs_le_last : s ≤ ξ.ofLp ⟨n - 1, by omega⟩ := not_lt.mp hs_top
      have hs_lt_last : s < ξ.ofLp ⟨n - 1, by omega⟩ := by
        rcases eq_or_lt_of_le hs_le_last with rfl | hlt
        · exfalso; exact (hbetween ⟨n - 1, by omega⟩ le_rfl).not_ge hst.le
        · exact hlt
      by_cases ht_bot : t < ξ.ofLp ⟨0, hn_pos⟩
      · exact stefanProfile_strictMono_interval P hξ 0
          (fun h ↦ by simp at h) (fun _ ↦ ht_bot.le) hst
      · have ht_ge0 : ξ.ofLp ⟨0, hn_pos⟩ ≤ t := not_lt.mp ht_bot
        have hs_ge0 : ξ.ofLp ⟨0, hn_pos⟩ ≤ s := by
          by_contra hs0
          exact (hbetween ⟨0, hn_pos⟩ (not_le.mp hs0).le).not_ge ht_ge0
        let p : Fin n → Prop := fun j ↦ ξ.ofLp j ≤ s
        have hS_iff := card_fin_filter_prefix p fun i j hij hj ↦ (hmono_coord.monotone hij).trans hj
        have hS_pos : 0 < (Finset.univ.filter p).card := Finset.card_pos.mpr
          ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ge0⟩⟩
        have hS_lt : (Finset.univ.filter p).card < n := by
          by_contra hge
          have := (hS_iff ⟨n - 1, by omega⟩).mpr (by simp; omega)
          exact hs_lt_last.not_ge this
        let j_hi : Fin n := ⟨(Finset.univ.filter p).card, hS_lt⟩
        have hs_lt_hi : s < ξ.ofLp j_hi := not_le.mp fun h ↦ by
          have := (hS_iff j_hi).mp h
          simp only [j_hi] at this
          omega
        have ht_le_hi : t ≤ ξ.ofLp j_hi := not_lt.mp fun h ↦
          (hbetween j_hi hs_lt_hi.le).not_gt h
        have hs_ge_lo : ξ.ofLp ⟨(Finset.univ.filter p).card - 1, by omega⟩ ≤ s :=
          (hS_iff ⟨(Finset.univ.filter p).card - 1, by omega⟩).mpr (by
            change (Finset.univ.filter p).card - 1 < (Finset.univ.filter p).card; omega)
        exact stefanProfile_strictMono_interval P hξ ⟨(Finset.univ.filter p).card, by omega⟩
          (fun _ ↦ by simpa using hs_ge_lo) (fun _ ↦ by simpa [j_hi] using ht_le_hi) hst

/-- Left asymptotic limit `stefanProfile P ξ s → u_-` as `s → -∞`. -/
theorem tendsto_stefanProfile_atBot {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (stefanProfile P ξ) atBot (𝓝 (P.u 0)) := by
  have hev : stefanProfile P ξ =ᶠ[atBot] phaseProfileBranch P ξ 0 := by
    filter_upwards [eventually_lt_atBot (ξ.ofLp ⟨0, P.hn⟩)] with s hs using
      stefanProfile_eq_branch_zero P hs
  refine Tendsto.congr' hev.symm ?_
  have hlim : Tendsto (phaseProfileBranch P ξ 0) atBot
      (𝓝 (P.u 0 + (P.u 1 - P.u 0) / cdfDiff P ξ 0 * (0 - 0))) := by
    rw [funext (phaseProfileBranch_def P ξ 0)]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    rw [intervalLeftCDF_zero]
    exact (tendsto_stefanCDF_atBot.comp (tendsto_id.atBot_div_const (P.a_pos 0))).sub
      tendsto_const_nhds
  simpa using hlim

/-- Right asymptotic limit `stefanProfile P ξ s → u_+` as `s → +∞`. -/
theorem tendsto_stefanProfile_atTop {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) :
    Tendsto (stefanProfile P ξ) atTop (𝓝 (P.u (Fin.last (n + 1)))) := by
  have hev : stefanProfile P ξ =ᶠ[atTop] phaseProfileBranch P ξ (Fin.last n) := by
    filter_upwards [eventually_ge_atTop (ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩)] with s hs using
      stefanProfile_eq_branch_last P hξ hs
  refine Tendsto.congr' hev.symm ?_
  have hdiff_ne : cdfDiff P ξ (Fin.last n) ≠ 0 := (cdfDiff_pos P hξ (Fin.last n)).ne'
  have h1_sub : 1 - intervalLeftCDF P ξ (Fin.last n) = cdfDiff P ξ (Fin.last n) := by
    rw [cdfDiff_def, intervalRightCDF_last]
  have hlim : Tendsto (phaseProfileBranch P ξ (Fin.last n)) atTop
      (𝓝 (P.u (Fin.last n).castSucc +
        (P.u (Fin.last (n + 1)) - P.u (Fin.last n).castSucc) / cdfDiff P ξ (Fin.last n) *
          (1 - intervalLeftCDF P ξ (Fin.last n)))) := by
    rw [funext (phaseProfileBranch_def P ξ (Fin.last n))]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_stefanCDF_atTop.comp (tendsto_id.atTop_div_const (P.a_pos (Fin.last n)))).sub
        tendsto_const_nhds))
  rw [h1_sub, div_mul_cancel₀ _ hdiff_ne] at hlim
  have heq : P.u (Fin.last n).castSucc + (P.u (Fin.last (n + 1)) - P.u (Fin.last n).castSucc) =
      P.u (Fin.last (n + 1)) := by ring
  rwa [heq] at hlim

/-- Right-hand spatial derivative of `v(s)` on phase `i` (`0 ≤ i ≤ n`):
`((u_{i+1} - u_i) / (a_i * Δ_i)) * F'(s / a_i)`. -/
def phaseBranchDeriv {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) (s : ℝ) : ℝ :=
  (P.u i.succ - P.u i.castSucc) / (P.a i * cdfDiff P ξ i) *
    deriv stefanCDF (s / P.a i)

/-- Unfolding formula for `phaseBranchDeriv`. -/
theorem phaseBranchDeriv_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) (s : ℝ) :
    phaseBranchDeriv P ξ i s =
      (P.u i.succ - P.u i.castSucc) / (P.a i * cdfDiff P ξ i) *
        deriv stefanCDF (s / P.a i) := rfl

/-- First derivative of `phaseProfileBranch P ξ i` equals `phaseBranchDeriv P ξ i`. -/
theorem hasDerivAt_phaseProfileBranch {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) (s : ℝ) :
    HasDerivAt (phaseProfileBranch P ξ i) (phaseBranchDeriv P ξ i s) s := by
  rw [funext (phaseProfileBranch_def P ξ i), phaseBranchDeriv_def]
  have hs : HasDerivAt (fun t : ℝ ↦ t / P.a i) (P.a i)⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (P.a i)⁻¹
  have hcdf : HasDerivAt (fun t : ℝ ↦ stefanCDF (t / P.a i) - intervalLeftCDF P ξ i)
      (deriv stefanCDF (s / P.a i) * (P.a i)⁻¹) s :=
    (((hasDerivAt_stefanCDF (s / P.a i)).congr_deriv
      (deriv_stefanCDF _).symm).comp s hs).sub_const _
  refine ((hcdf.const_mul _).const_add _).congr_deriv ?_
  field_simp [(P.a_pos i).ne']

/-- Second-derivative ODE satisfied by `phaseBranchDeriv`:
`v''(s) = -(s / (2 * a_i^2)) * v'(s)`. -/
theorem hasDerivAt_deriv_phaseProfileBranch {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) (s : ℝ) :
    HasDerivAt (phaseBranchDeriv P ξ i)
      (-(s / (2 * P.a i ^ 2)) * phaseBranchDeriv P ξ i s) s := by
  rw [funext (phaseBranchDeriv_def P ξ i)]
  have hs : HasDerivAt (fun t : ℝ ↦ t / P.a i) (P.a i)⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (P.a i)⁻¹
  have hcdf : HasDerivAt (deriv stefanCDF ∘ fun t : ℝ ↦ t / P.a i)
      ((-(s / P.a i / 2) * deriv stefanCDF (s / P.a i)) * (P.a i)⁻¹) s :=
    (hasDerivAt_deriv_stefanCDF (s / P.a i)).comp s hs
  refine (hcdf.const_mul _).congr_deriv ?_
  change (P.u i.succ - P.u i.castSucc) / (P.a i * cdfDiff P ξ i) *
      ((-(s / P.a i / 2) * deriv stefanCDF (s / P.a i)) * (P.a i)⁻¹) =
    -(s / (2 * P.a i ^ 2)) * phaseBranchDeriv P ξ i s
  rw [phaseBranchDeriv_def]
  have ha : P.a i ≠ 0 := (P.a_pos i).ne'
  field_simp [ha]

/-- Interior heat PDE and spatial differentiability for `stefanSelfSimilar P ξ`. -/
theorem selfSimilar_heatPDE {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) {t x : ℝ} (ht : 0 < t)
    (hx1 : ∀ (h0 : 0 < i.val), ξ.ofLp ⟨i.val - 1, by omega⟩ < x / Real.sqrt t)
    (hx2 : ∀ (hn : i.val < n), x / Real.sqrt t < ξ.ofLp ⟨i.val, hn⟩) :
    let u := stefanSelfSimilar P ξ
    DifferentiableAt ℝ (fun z ↦ u t z) x ∧ DifferentiableAt ℝ (deriv (fun z ↦ u t z)) x ∧
    HasDerivAt (fun τ ↦ u τ x) (P.a i ^ 2 * deriv (deriv (fun y ↦ u t y)) x) t ∧
      0 < deriv (fun y ↦ u t y) x := by
  intro u
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
  have hdiv_cont : ContinuousAt (fun τ : ℝ ↦ x / Real.sqrt τ) t :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt) hsqrt.ne'
  have h1_ev : ∀ᶠ τ in 𝓝 t, ∀ (h0 : 0 < i.val),
      ξ.ofLp ⟨i.val - 1, by omega⟩ < x / Real.sqrt τ := by
    by_cases h0 : 0 < i.val
    · filter_upwards [hdiv_cont.preimage_mem_nhds (Ioi_mem_nhds (hx1 h0))] with τ hτ _ using hτ
    · exact Eventually.of_forall fun _ h ↦ absurd h h0
  have h2_ev : ∀ᶠ τ in 𝓝 t, ∀ (hn : i.val < n),
      x / Real.sqrt τ < ξ.ofLp ⟨i.val, hn⟩ := by
    by_cases hn : i.val < n
    · filter_upwards [hdiv_cont.preimage_mem_nhds (Iio_mem_nhds (hx2 hn))] with τ hτ _ using hτ
    · exact Eventually.of_forall fun _ h ↦ absurd h hn
  have hev_t : (fun τ ↦ u τ x) =ᶠ[𝓝 t] (phaseProfileBranch P ξ i ∘ fun τ ↦ x / Real.sqrt τ) := by
    filter_upwards [ht_nhds, h1_ev, h2_ev] with τ _ hτ1 hτ2
    exact stefanProfile_eq_branch P hξ i hτ1 hτ2
  have hx_deriv : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun z ↦ u t z)
        (phaseBranchDeriv P ξ i (y / Real.sqrt t) * (Real.sqrt t)⁻¹) y := by
    have hsub : ∀ᶠ y in 𝓝 x, (fun z ↦ u t z) =ᶠ[𝓝 y]
        (phaseProfileBranch P ξ i ∘ fun z ↦ z / Real.sqrt t) := by
      let S1 : Set ℝ := if h0 : 0 < i.val then
          {y : ℝ | ξ.ofLp ⟨i.val - 1, by omega⟩ < y / Real.sqrt t} else Set.univ
      let S2 : Set ℝ := if hn : i.val < n then
          {y : ℝ | y / Real.sqrt t < ξ.ofLp ⟨i.val, hn⟩} else Set.univ
      have hopen1 : IsOpen S1 := by
        by_cases h0 : 0 < i.val
        · simp only [S1, dite_eq_left h0]
          exact isOpen_lt continuous_const (continuous_id.div_const _)
        · simp only [S1, dite_eq_right h0]; exact isOpen_univ
      have hopen2 : IsOpen S2 := by
        by_cases hn : i.val < n
        · simp only [S2, dite_eq_left hn]
          exact isOpen_lt (continuous_id.div_const _) continuous_const
        · simp only [S2, dite_eq_right hn]; exact isOpen_univ
      have hxS1 : x ∈ S1 := by by_cases h0 : 0 < i.val <;> simp [S1, h0, hx1]
      have hxS2 : x ∈ S2 := by by_cases hn : i.val < n <;> simp [S2, hn, hx2]
      filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hxS1, hxS2⟩] with y hy
      filter_upwards [(hopen1.inter hopen2).mem_nhds hy] with z hz
      exact stefanProfile_eq_branch P hξ i (fun h0 ↦ by simpa [S1, h0] using hz.1)
        (fun hn ↦ by simpa [S2, hn] using hz.2)
    filter_upwards [hsub] with y hy
    have hs : HasDerivAt (fun z : ℝ ↦ z / Real.sqrt t) (Real.sqrt t)⁻¹ y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const (Real.sqrt t)⁻¹
    exact ((hasDerivAt_phaseProfileBranch P ξ i (y / Real.sqrt t)).comp y hs).congr_of_eventuallyEq
      hy
  have hux_eq : deriv (fun y ↦ u t y) =ᶠ[𝓝 x]
      (fun y ↦ phaseBranchDeriv P ξ i (y / Real.sqrt t) * (Real.sqrt t)⁻¹) :=
    hx_deriv.mono fun _ h ↦ h.deriv
  have hs_xx : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (Real.sqrt t)⁻¹
  have hxx_deriv : HasDerivAt (deriv (fun y ↦ u t y))
      (-(x / Real.sqrt t / (2 * P.a i ^ 2)) *
        phaseBranchDeriv P ξ i (x / Real.sqrt t) * (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) x := by
    have hcomp :=
      ((hasDerivAt_deriv_phaseProfileBranch P ξ i (x / Real.sqrt t)).comp x hs_xx).mul_const
        (Real.sqrt t)⁻¹
    refine (hcomp.congr_of_eventuallyEq hux_eq).congr_deriv ?_; ring
  have ht_deriv_s : HasDerivAt (fun τ : ℝ ↦ x / Real.sqrt τ)
      (-(x / (2 * t * Real.sqrt t))) t := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
    refine ((hasDerivAt_const t x).div hsq hsqrt.ne').congr_deriv ?_
    have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht.ne', hsqrt.ne']; rw [ht_sq]; ring
  have ht_deriv : HasDerivAt (fun τ ↦ u τ x)
      (phaseBranchDeriv P ξ i (x / Real.sqrt t) * (-(x / (2 * t * Real.sqrt t)))) t :=
    ((hasDerivAt_phaseProfileBranch P ξ i (x / Real.sqrt t)).comp t
      ht_deriv_s).congr_of_eventuallyEq hev_t
  refine ⟨hx_deriv.self_of_nhds.differentiableAt, hxx_deriv.differentiableAt,
    ht_deriv.congr_deriv ?_, ?_⟩
  · rw [hxx_deriv.deriv]
    have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hsqrt_ne : Real.sqrt t ≠ 0 := hsqrt.ne'
    have ha_ne : P.a i ≠ 0 := (P.a_pos i).ne'
    field_simp [ht.ne', hsqrt_ne, ha_ne]; rw [ht_sq]; ring
  · rw [hx_deriv.self_of_nhds.deriv, phaseBranchDeriv_def]
    have hfac : 0 < (P.u i.succ - P.u i.castSucc) / (P.a i * cdfDiff P ξ i) :=
      div_pos (P.u_succ_sub_pos i) (mul_pos (P.a_pos i) (cdfDiff_pos P hξ i))
    exact mul_pos (mul_pos hfac (deriv_stefanCDF_pos _)) (inv_pos.mpr hsqrt)

/-- Right and left spatial derivatives of `stefanSelfSimilar P ξ t` at interface `x = ξ_j √t`. -/
theorem selfSimilar_oneSided_derivs {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (j : Fin n) {t : ℝ} (ht : 0 < t) :
    let u := stefanSelfSimilar P ξ
    let x := ξ.ofLp j * Real.sqrt t
    HasDerivWithinAt (fun y ↦ u t y)
        (phaseBranchDeriv P ξ j.succ (ξ.ofLp j) / Real.sqrt t) (Set.Ioi x) x ∧
      HasDerivWithinAt (fun y ↦ u t y)
        (phaseBranchDeriv P ξ j.castSucc (ξ.ofLp j) / Real.sqrt t) (Set.Iio x) x := by
  intro u x
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmono := stefanDomain_strictMono hξ
  have hj_lt_n : j.val < n := j.isLt
  constructor
  · have hev : (fun y ↦ u t y) =ᶠ[𝓝[>] x]
        (phaseProfileBranch P ξ j.succ ∘ fun y ↦ y / Real.sqrt t) := by
      by_cases hjn : j.val = n - 1
      · have hj_last : j.succ = Fin.last n := by
          ext; simp [Fin.val_succ, Fin.val_last, hjn]; omega
        rw [hj_last]
        filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        have hjeq : (⟨n - 1, by have := P.hn; omega⟩ : Fin n) = j := by ext; simp [hjn]
        exact stefanProfile_eq_branch_last P hξ (by rw [hjeq, le_div_iff₀ hsqrt]; exact hy.le)
      · have hlt : j.val + 1 < n := by omega
        have hx_lt : x < ξ.ofLp ⟨j.val + 1, hlt⟩ * Real.sqrt t :=
          mul_lt_mul_of_pos_right (hmono (Fin.mk_lt_mk.mpr (by omega))) hsqrt
        filter_upwards [Ioo_mem_nhdsGT hx_lt] with y hy
        exact stefanProfile_eq_branch_interior P hξ (by simp) (by rw [Fin.val_succ]; exact hlt)
          (by rw [show (⟨j.succ.val - 1, by omega⟩ : Fin n) = j from by ext; simp [Fin.val_succ],
            le_div_iff₀ hsqrt]; exact hy.1.le)
          (by rw [div_lt_iff₀ hsqrt]; simpa [Fin.val_succ] using hy.2)
    have hat : u t x = (phaseProfileBranch P ξ j.succ ∘ fun y ↦ y / Real.sqrt t) x := by
      dsimp only [u, stefanSelfSimilar, Function.comp_apply, x]
      rw [mul_div_cancel_right₀ _ hsqrt.ne', stefanProfile_at_interface P hξ j]
      have hlb := phaseProfileBranch_at_left P ξ (i := j.succ) (by simp)
      have hjeq : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by ext; simp [Fin.val_succ]
      rw [hjeq] at hlb
      exact (hlb.trans (congrArg P.u (Fin.ext (by simp)))).symm
    have hcomp : HasDerivAt (phaseProfileBranch P ξ j.succ ∘ fun y : ℝ ↦ y / Real.sqrt t)
        (phaseBranchDeriv P ξ j.succ (x / Real.sqrt t) / Real.sqrt t) x := by
      have hs : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (Real.sqrt t)⁻¹
      exact ((hasDerivAt_phaseProfileBranch P ξ j.succ (x / Real.sqrt t)).comp x hs).congr_deriv
        (div_eq_mul_inv _ _).symm
    rw [show x / Real.sqrt t = ξ.ofLp j from mul_div_cancel_right₀ _ hsqrt.ne'] at hcomp
    exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev hat
  · have hcast_lt : j.castSucc.val < n := by rw [Fin.val_castSucc]; exact hj_lt_n
    have hev : (fun y ↦ u t y) =ᶠ[𝓝[<] x]
        (phaseProfileBranch P ξ j.castSucc ∘ fun y ↦ y / Real.sqrt t) := by
      by_cases hj0 : j.val = 0
      · have hj_zero : j.castSucc = 0 := by ext; simp [hj0]
        have hjeq0 : (⟨0, P.hn⟩ : Fin n) = j := by ext; simp [hj0]
        rw [hj_zero]
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
        exact stefanProfile_eq_branch_zero P (by rw [hjeq0, div_lt_iff₀ hsqrt]; exact hy)
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hx_gt : ξ.ofLp ⟨j.val - 1, by omega⟩ * Real.sqrt t < x :=
          mul_lt_mul_of_pos_right (hmono (Fin.mk_lt_mk.mpr (by omega))) hsqrt
        filter_upwards [Ioo_mem_nhdsLT hx_gt] with y hy
        exact stefanProfile_eq_branch_interior P hξ hj_pos hcast_lt
          (by rw [le_div_iff₀ hsqrt]; simp only [Fin.val_castSucc]; exact hy.1.le)
          (by rw [div_lt_iff₀ hsqrt]; simp only [Fin.val_castSucc, Fin.eta]; exact hy.2)
    have hat : u t x = (phaseProfileBranch P ξ j.castSucc ∘ fun y ↦ y / Real.sqrt t) x := by
      dsimp only [u, stefanSelfSimilar, Function.comp_apply, x]
      rw [mul_div_cancel_right₀ _ hsqrt.ne', stefanProfile_at_interface P hξ j]
      have hrb := phaseProfileBranch_at_right P hξ (i := j.castSucc) hcast_lt
      have hjeq : (⟨j.castSucc.val, hcast_lt⟩ : Fin n) = j := by ext; simp
      rw [hjeq] at hrb
      exact (hrb.trans (congrArg P.u (Fin.ext (by simp)))).symm
    have hcomp : HasDerivAt (phaseProfileBranch P ξ j.castSucc ∘ fun y : ℝ ↦ y / Real.sqrt t)
        (phaseBranchDeriv P ξ j.castSucc (x / Real.sqrt t) / Real.sqrt t) x := by
      have hs : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt t) (Real.sqrt t)⁻¹ x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (Real.sqrt t)⁻¹
      exact ((hasDerivAt_phaseProfileBranch P ξ j.castSucc (x / Real.sqrt t)).comp x hs).congr_deriv
        (div_eq_mul_inv _ _).symm
    rw [show x / Real.sqrt t = ξ.ofLp j from mul_div_cancel_right₀ _ hsqrt.ne'] at hcomp
    exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev hat

/-! ### Classical solution predicate -/

/-- Classical multi-phase Stefan solution predicate for a
continuous space-time temperature `u : ℝ → ℝ → ℝ` (with `u t` increasing in `x` for each `t > 0`)
and free boundaries `x : Fin n → ℝ → ℝ`:
1. `u t` is continuous and strictly increasing on `ℝ` for every `t > 0`, with `x j t < x k t` for
   `j < k`, and `u t (x j t) = P.u j.succ.castSucc` (phase transition temperatures);
2. **Heat PDE**: on every phase region `{ (t, y) | t > 0 ∧ x_{i-1}(t) < y < x_i(t) }`,
   `u_t(t, y) = a_i^2 u_{yy}(t, y)` (with first and second spatial differentiability at `(t, y)`);
3. **Stefan condition**: for every `j : Fin n` and `t > 0`, `x j` is differentiable
   with derivative `x'_j(t)`, `u(t, ·)` has right and left spatial derivatives `ux_plus`, `ux_minus`
   at `x j t`, and `d_j * x'_j(t) + k_{j+1} * ux_plus - k_j * ux_minus = 0`;
4. **Riemann initial data**: as `(t, y) → (0+, x)` with `x < 0`, `u t y → u_-`, and
   as `(t, y) → (0+, x)` with `x > 0`, `u t y → u_+`. -/
def IsClassicalStefanSolution {n : ℕ} (P : StefanParams n) (u : ℝ → ℝ → ℝ)
    (x : Fin n → ℝ → ℝ) : Prop :=
  (∀ t > 0, Continuous (u t) ∧ StrictMono (u t) ∧ StrictMono (fun j ↦ x j t) ∧
    ∀ j : Fin n, u t (x j t) = P.u j.succ.castSucc) ∧
  (∀ i : Fin (n + 1), ∀ t > 0, ∀ y : ℝ,
    (∀ (h0 : 0 < i.val), x ⟨i.val - 1, by omega⟩ t < y) →
    (∀ (hn : i.val < n), y < x ⟨i.val, hn⟩ t) →
    DifferentiableAt ℝ (fun z ↦ u t z) y ∧
    DifferentiableAt ℝ (deriv (fun z ↦ u t z)) y ∧
    HasDerivAt (fun τ ↦ u τ y) (P.a i ^ 2 * deriv (deriv (fun z ↦ u t z)) y) t) ∧
  (∀ j : Fin n, ∀ t > 0, ∃ dx uxPlus uxMinus : ℝ,
    HasDerivAt (x j) dx t ∧
    HasDerivWithinAt (fun y ↦ u t y) uxPlus (Set.Ioi (x j t)) (x j t) ∧
    HasDerivWithinAt (fun y ↦ u t y) uxMinus (Set.Iio (x j t)) (x j t) ∧
    P.d j * dx + P.k j.succ * uxPlus - P.k j.castSucc * uxMinus = 0) ∧
  (∀ x₀ : ℝ, x₀ < 0 →
    Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (P.u 0))) ∧
  (∀ x₀ : ℝ, 0 < x₀ →
    Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (P.u (Fin.last (n + 1)))))

/-- Unfolding equivalence for `IsClassicalStefanSolution`. -/
@[simp, grind =]
theorem isClassicalStefanSolution_iff {n : ℕ} (P : StefanParams n) (u : ℝ → ℝ → ℝ)
    (x : Fin n → ℝ → ℝ) :
    IsClassicalStefanSolution P u x ↔
      (∀ t > 0, Continuous (u t) ∧ StrictMono (u t) ∧ StrictMono (fun j ↦ x j t) ∧
        ∀ j : Fin n, u t (x j t) = P.u j.succ.castSucc) ∧
      (∀ i : Fin (n + 1), ∀ t > 0, ∀ y : ℝ,
        (∀ (h0 : 0 < i.val), x ⟨i.val - 1, by omega⟩ t < y) →
        (∀ (hn : i.val < n), y < x ⟨i.val, hn⟩ t) →
        DifferentiableAt ℝ (fun z ↦ u t z) y ∧
        DifferentiableAt ℝ (deriv (fun z ↦ u t z)) y ∧
        HasDerivAt (fun τ ↦ u τ y) (P.a i ^ 2 * deriv (deriv (fun z ↦ u t z)) y) t) ∧
      (∀ j : Fin n, ∀ t > 0, ∃ dx uxPlus uxMinus : ℝ,
        HasDerivAt (x j) dx t ∧
        HasDerivWithinAt (fun y ↦ u t y) uxPlus (Set.Ioi (x j t)) (x j t) ∧
        HasDerivWithinAt (fun y ↦ u t y) uxMinus (Set.Iio (x j t)) (x j t) ∧
        P.d j * dx + P.k j.succ * uxPlus - P.k j.castSucc * uxMinus = 0) ∧
      (∀ x₀ : ℝ, x₀ < 0 →
        Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (P.u 0))) ∧
      (∀ x₀ : ℝ, 0 < x₀ →
        Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (P.u (Fin.last (n + 1))))) :=
  Iff.rfl

end Papers.arxiv_2308_07055

end
