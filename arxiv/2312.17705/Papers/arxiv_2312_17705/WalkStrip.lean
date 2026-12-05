module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Bridge Walks, Semi-Infinite Strip Domains, and Strip Conformal Maps

This module formalizes Section 4.1 of Starr and Wu (2023), covering:
* finite bridge walks `BridgeWalk` and their piecewise linear interpolations `BridgeWalk.interp`,
  along with concrete non-degenerate instances (`BridgeWalk.flat`, `BridgeWalk.tent`);
* the semi-infinite strip domain `stripDomain w`, its top arc `topArc w`, vertical boundary rays
  `leftWall` and `rightWall`, and the spherical Jordan-curve property of its boundary;
* the trigonometric folding reflection `foldStrip`, `stripReflect`, and periodic extension domain
  `reflectedStripDomain w`;
* existence, boundary endpoint orientation, and uniqueness of the canonical upper- and
  lower-half-plane conformal mappings `IsStripConformalMap` and `IsLowerStripConformalMap`,
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped NNReal OnePoint

/-! ## Section 1: Bridge Walks and Piecewise Linear Interpolation -/

/-- A discrete bridge walk of length `n ≥ 1` on `[0, 1]`, with strictly increasing partition
times `0 = t₀ < t₁ < ⋯ < tₙ = 1` and boundary values `W₀ = Wₙ = 0`. -/
structure BridgeWalk where
  /-- Number of subintervals (`n ≥ 1`). -/
  n : ℕ
  /-- Positivity of the step count. -/
  hn : 0 < n
  /-- Partition times `0 = t₀ < t₁ < ⋯ < tₙ = 1`. -/
  t : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the partition times. -/
  ht : StrictMono t
  /-- Initial time `t₀ = 0`. -/
  ht0 : t 0 = 0
  /-- Terminal time `tₙ = 1`. -/
  htn : t ⟨n, Nat.lt_succ_self n⟩ = 1
  /-- Walk heights at the partition times. -/
  W : Fin (n + 1) → ℝ
  /-- Initial bridge condition `W₀ = 0`. -/
  hW0 : W 0 = 0
  /-- Terminal bridge condition `Wₙ = 0`. -/
  hWn : W ⟨n, Nat.lt_succ_self n⟩ = 0

/-- The flat `n = 1` bridge walk with `t = ![0, 1]` and `W = ![0, 0]`. -/
def BridgeWalk.flat : BridgeWalk where
  n := 1; hn := one_pos; t := ![0, 1]
  ht := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  ht0 := rfl; htn := rfl; W := ![0, 0]; hW0 := rfl; hWn := rfl

/-- The `n = 2` tent bridge walk with `t = ![0, 1 / 2, 1]` and `W = ![0, 1, 0]`. -/
noncomputable def BridgeWalk.tent : BridgeWalk where
  n := 2; hn := two_pos; t := ![0, 1 / 2, 1]
  ht := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  ht0 := rfl; htn := rfl; W := ![0, 1, 0]; hW0 := rfl; hWn := rfl

/-- The piecewise linear interpolation of a bridge walk, extended by `0` outside `(0, 1]`. -/
noncomputable def BridgeWalk.interp (w : BridgeWalk) (s : ℝ) : ℝ :=
  ∑ k : Fin w.n,
    if w.t k.castSucc < s ∧ s ≤ w.t k.succ then
      (w.t k.succ - s) / (w.t k.succ - w.t k.castSucc) * w.W k.castSucc +
        (s - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc) * w.W k.succ
    else 0

/-- Unapplied definitional equation for `BridgeWalk.interp`. -/
theorem BridgeWalk.interp_def (w : BridgeWalk) :
    w.interp = fun s =>
      ∑ k : Fin w.n,
        if w.t k.castSucc < s ∧ s ≤ w.t k.succ then
          (w.t k.succ - s) / (w.t k.succ - w.t k.castSucc) * w.W k.castSucc +
            (s - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc) * w.W k.succ
        else 0 := by rfl

/-- Every partition time is nonnegative. -/
theorem BridgeWalk.t_nonneg (w : BridgeWalk) (k : Fin (w.n + 1)) : 0 ≤ w.t k := by
  simpa only [w.ht0] using w.ht.monotone (Fin.zero_le k)

/-- Every partition time is at most `1`. -/
theorem BridgeWalk.t_le_one (w : BridgeWalk) (k : Fin (w.n + 1)) : w.t k ≤ 1 :=
  (w.ht.monotone (Fin.le_last k)).trans_eq w.htn

/-- Consecutive partition times satisfy `t_k < t_{k+1}`. -/
theorem BridgeWalk.t_castSucc_lt_succ (w : BridgeWalk) (k : Fin w.n) :
    w.t k.castSucc < w.t k.succ :=
  w.ht Fin.castSucc_lt_succ

/-- Outside `(0, ∞)`, `w.interp` vanishes identically. -/
@[simp]
theorem BridgeWalk.interp_of_nonpos (w : BridgeWalk) {s : ℝ} (hs : s ≤ 0) :
    w.interp s = 0 := by
  rw [BridgeWalk.interp_def]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right_iff]
  intro h
  linarith [w.t_nonneg k.castSucc]

/-- Above `1`, `w.interp` vanishes identically. -/
@[simp]
theorem BridgeWalk.interp_of_one_lt (w : BridgeWalk) {s : ℝ} (hs : 1 < s) :
    w.interp s = 0 := by
  rw [BridgeWalk.interp_def]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right_iff]
  intro h
  linarith [w.t_le_one k.succ]

/-- At `s = 0`, `w.interp 0 = 0`. -/
theorem BridgeWalk.interp_zero (w : BridgeWalk) : w.interp 0 = 0 :=
  w.interp_of_nonpos le_rfl

/-- At each grid node `t_k`, `w.interp (w.t k) = w.W k`. -/
@[simp]
theorem BridgeWalk.interp_at_node (w : BridgeWalk) (k : Fin (w.n + 1)) :
    w.interp (w.t k) = w.W k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · rw [w.ht0, w.hW0, w.interp_zero]
  · rw [BridgeWalk.interp_def]
    dsimp only
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨w.t_castSucc_lt_succ j, le_rfl⟩ h)]
      have hne : w.t j.succ - w.t j.castSucc ≠ 0 :=
        sub_ne_zero.mpr (w.t_castSucc_lt_succ j).ne'
      simp [hne]
    · intro m _ hm
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hm with hm' | hm'
      · have hle : m.succ ≤ j.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hm'
        have hlt := (w.ht.monotone hle).trans_lt (w.t_castSucc_lt_succ j)
        exact absurd (h2.trans_lt hlt) (lt_irrefl _)
      · have hle : j.succ ≤ m.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hm'
        exact absurd (h1.trans_le (w.ht.monotone hle)) (lt_irrefl _)

/-- At `s = 1`, `w.interp 1 = 0`. -/
theorem BridgeWalk.interp_one (w : BridgeWalk) : w.interp 1 = 0 := by
  simpa only [w.htn, w.hWn] using w.interp_at_node ⟨w.n, Nat.lt_succ_self w.n⟩

/-- For `1 ≤ s`, `w.interp s = 0`. -/
@[simp]
theorem BridgeWalk.interp_of_one_le (w : BridgeWalk) {s : ℝ} (hs : 1 ≤ s) :
    w.interp s = 0 := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact w.interp_one
  · exact w.interp_of_one_lt hlt

/-- On each closed subinterval `[t_k, t_{k+1}]`, `w.interp` agrees with the affine interpolant. -/
theorem BridgeWalk.interp_eq_affine_on_Icc (w : BridgeWalk) (k : Fin w.n) {s : ℝ}
    (hs : s ∈ Icc (w.t k.castSucc) (w.t k.succ)) :
    w.interp s =
      (w.t k.succ - s) / (w.t k.succ - w.t k.castSucc) * w.W k.castSucc +
        (s - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc) * w.W k.succ := by
  have hne : w.t k.succ - w.t k.castSucc ≠ 0 := sub_ne_zero.mpr (w.t_castSucc_lt_succ k).ne'
  rcases hs.1.eq_or_lt with rfl | hlt
  · rw [w.interp_at_node]; simp [hne]
  · rw [BridgeWalk.interp_def]
    dsimp only
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hlt, hs.2⟩ h)]
    · intro m _ hm
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hm with hm' | hm'
      · have hle : m.succ ≤ k.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hm'
        exact absurd (hlt.trans_le (h2.trans (w.ht.monotone hle))) (lt_irrefl _)
      · have hle : k.succ ≤ m.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hm'
        exact absurd (h1.trans_le (hs.2.trans (w.ht.monotone hle))) (lt_irrefl _)

private theorem BridgeWalk.interp_sub_on_Icc (w : BridgeWalk) (k : Fin w.n) {x y : ℝ}
    (hx : x ∈ Icc (w.t k.castSucc) (w.t k.succ))
    (hy : y ∈ Icc (w.t k.castSucc) (w.t k.succ)) :
    w.interp y - w.interp x =
      (y - x) * ((w.W k.succ - w.W k.castSucc) / (w.t k.succ - w.t k.castSucc)) := by
  rw [w.interp_eq_affine_on_Icc k hx, w.interp_eq_affine_on_Icc k hy]
  have hne : w.t k.succ - w.t k.castSucc ≠ 0 := sub_ne_zero.mpr (w.t_castSucc_lt_succ k).ne'
  field_simp; ring

/-- The piecewise linear interpolation of any bridge walk is globally Lipschitz. -/
theorem BridgeWalk.exists_lipschitzWith_interp (w : BridgeWalk) :
    ∃ K : ℝ≥0, LipschitzWith K w.interp := by
  let slope : Fin w.n → ℝ := fun k =>
    |w.W k.succ - w.W k.castSucc| / (w.t k.succ - w.t k.castSucc)
  let M : ℝ := Finset.univ.sup' ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩ slope
  have hM_ge (k : Fin w.n) : slope k ≤ M := Finset.le_sup' slope (Finset.mem_univ k)
  have hM0 : 0 ≤ M := (div_nonneg (abs_nonneg _)
    (sub_pos.mpr (w.t_castSucc_lt_succ ⟨0, w.hn⟩)).le).trans (hM_ge ⟨0, w.hn⟩)
  have hIcc (k : Fin w.n) {x y : ℝ} (hxy : x ≤ y)
      (hx : x ∈ Icc (w.t k.castSucc) (w.t k.succ))
      (hy : y ∈ Icc (w.t k.castSucc) (w.t k.succ)) :
      |w.interp y - w.interp x| ≤ M * (y - x) := by
    rw [w.interp_sub_on_Icc k hx hy, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), abs_div,
      abs_of_pos (sub_pos.mpr (w.t_castSucc_lt_succ k)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_ge k) (sub_nonneg.mpr hxy)
  have hprefix : ∀ m : ℕ, (hm : m ≤ w.n) → ∀ x y : ℝ,
      x ≤ y → y ≤ w.t ⟨m, Nat.lt_succ_of_le hm⟩ → |w.interp y - w.interp x| ≤ M * (y - x) := by
    intro m
    induction m with
    | zero =>
      intro hm x y hxy hy
      have hy0 : y ≤ 0 := by simpa only [Fin.zero_eta, w.ht0] using hy
      rw [w.interp_of_nonpos (hxy.trans hy0), w.interp_of_nonpos hy0, sub_self, abs_zero]
      exact mul_nonneg hM0 (sub_nonneg.mpr hxy)
    | succ m ih =>
      intro hm x y hxy hy
      let k : Fin w.n := ⟨m, hm⟩
      have hsub := ih (Nat.le_of_lt hm)
      rcases le_or_gt y (w.t k.castSucc) with hyk | hyk
      · exact hsub x y hxy (by simpa [k] using hyk)
      · rcases le_or_gt (w.t k.castSucc) x with hkx | hkx
        · exact hIcc k hxy ⟨hkx, hxy.trans hy⟩ ⟨hyk.le, hy⟩
        · have h1 := hsub x (w.t k.castSucc) hkx.le (by simp [k])
          have h2 := hIcc k hyk.le ⟨le_rfl, (w.t_castSucc_lt_succ k).le⟩ ⟨hyk.le, hy⟩
          have htri : |w.interp y - w.interp x| ≤
              |w.interp y - w.interp (w.t k.castSucc)| +
                |w.interp (w.t k.castSucc) - w.interp x| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              (w.interp y - w.interp (w.t k.castSucc)) (w.interp (w.t k.castSucc) - w.interp x)
          linarith
  have hle (x y : ℝ) (hxy : x ≤ y) : |w.interp y - w.interp x| ≤ M * (y - x) := by
    rcases le_or_gt y 1 with hy1 | hy1
    · exact hprefix w.n le_rfl x y hxy (by simpa only [w.htn] using hy1)
    · rcases le_or_gt 1 x with hx1 | hx1
      · rw [w.interp_of_one_le hx1, w.interp_of_one_le hy1.le, sub_self, abs_zero]
        exact mul_nonneg hM0 (sub_nonneg.mpr hxy)
      · have h1 := hprefix w.n le_rfl x 1 hx1.le (by simp [w.htn])
        rw [w.interp_of_one_le hy1.le, ← w.interp_one]
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  refine ⟨(⟨M, hM0⟩ : ℝ≥0), lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (w.interp x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

/-- The piecewise linear interpolation of any bridge walk is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem BridgeWalk.continuous_interp (w : BridgeWalk) : Continuous w.interp :=
  w.exists_lipschitzWith_interp.choose_spec.continuous

@[simp]
theorem BridgeWalk.flat_interp (s : ℝ) : BridgeWalk.flat.interp s = 0 := by
  rw [BridgeWalk.interp_def]
  exact Finset.sum_eq_zero fun k _ => by fin_cases k; split_ifs <;> simp [BridgeWalk.flat]

theorem BridgeWalk.tent_interp_half : BridgeWalk.tent.interp (1 / 2) = 1 := by
  simpa [BridgeWalk.tent] using BridgeWalk.tent.interp_at_node 1

/-! ## Section 2: Strip Domain, Boundary Walls, Jordan Curve, and Reflection Folding -/

/-- The semi-infinite strip domain `𝒰 = {x + iy : 0 < x < 1, y < γ(x)}` below a bridge walk. -/
def stripDomain (w : BridgeWalk) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ z.im < w.interp z.re}

theorem stripDomain_def (w : BridgeWalk) :
    stripDomain w = {z | 0 < z.re ∧ z.re < 1 ∧ z.im < w.interp z.re} := by rfl

@[simp]
theorem mem_stripDomain_iff {w : BridgeWalk} {z : ℂ} :
    z ∈ stripDomain w ↔ 0 < z.re ∧ z.re < 1 ∧ z.im < w.interp z.re := Iff.rfl

/-- The top boundary arc `Γ = {x + iγ(x) : 0 ≤ x ≤ 1}` of the strip domain. -/
def topArc (w : BridgeWalk) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = w.interp z.re}

theorem topArc_def (w : BridgeWalk) :
    topArc w = {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = w.interp z.re} := by rfl

@[simp]
theorem mem_topArc_iff {w : BridgeWalk} {z : ℂ} :
    z ∈ topArc w ↔ 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = w.interp z.re := Iff.rfl

/-- The left vertical wall `{iy : y ≤ 0}` of the strip domain. -/
def leftWall : Set ℂ := {z | z.re = 0 ∧ z.im ≤ 0}

theorem leftWall_def : leftWall = {z | z.re = 0 ∧ z.im ≤ 0} := by rfl

@[simp]
theorem mem_leftWall_iff {z : ℂ} : z ∈ leftWall ↔ z.re = 0 ∧ z.im ≤ 0 := Iff.rfl

/-- The right vertical wall `{1 + iy : y ≤ 0}` of the strip domain. -/
def rightWall : Set ℂ := {z | z.re = 1 ∧ z.im ≤ 0}

theorem rightWall_def : rightWall = {z | z.re = 1 ∧ z.im ≤ 0} := by rfl

@[simp]
theorem mem_rightWall_iff {z : ℂ} : z ∈ rightWall ↔ z.re = 1 ∧ z.im ≤ 0 := Iff.rfl

/-- The open lower half-plane `{z : ℂ | z.im < 0}`. -/
def lowerHalfPlaneSet : Set ℂ := {z | z.im < 0}

theorem lowerHalfPlaneSet_def : lowerHalfPlaneSet = {z | z.im < 0} := by rfl

@[simp]
theorem mem_lowerHalfPlaneSet_iff {z : ℂ} : z ∈ lowerHalfPlaneSet ↔ z.im < 0 := Iff.rfl

/-- The strip domain `𝒰` is open in `ℂ`. -/
theorem isOpen_stripDomain (w : BridgeWalk) : IsOpen (stripDomain w) := by
  have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | z.im < w.interp z.re} :=
    isOpen_lt continuous_im (w.continuous_interp.comp continuous_re)
  simpa only [stripDomain_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- The strip domain `𝒰` is path-connected and hence connected. -/
theorem isConnected_stripDomain (w : BridgeWalk) : IsConnected (stripDomain w) := by
  have hne : ((1 / 2 : ℝ) + (w.interp (1 / 2) - 1 : ℝ) * Complex.I) ∈ stripDomain w := by
    rw [mem_stripDomain_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im, zero_add]
    norm_num
  refine ⟨⟨_, hne⟩, isPreconnected_of_forall_pair fun z₁ hz₁ z₂ hz₂ => ?_⟩
  obtain ⟨x₀, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) w.continuous_interp.continuousOn
  let y₀ : ℝ := min (min z₁.im z₂.im) (w.interp x₀) - 1
  have hy₀_lt {x : ℝ} (hx : x ∈ Icc 0 1) : y₀ < w.interp x := by
    have hle : y₀ ≤ w.interp x₀ - 1 := sub_le_sub_right (min_le_right _ _) 1
    have hmx : w.interp x₀ ≤ w.interp x := hmin hx
    linarith
  have hvert {x y₁ y₂ : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
      (hy₁ : y₁ < w.interp x) (hy₂ : y₂ < w.interp x) :
      segment ℝ ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((x : ℂ) + (y₂ : ℂ) * Complex.I) ⊆
        stripDomain w := by
    rintro u hu
    rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hre : (AffineMap.lineMap ((x : ℂ) + (y₁ : ℂ) * Complex.I)
        ((x : ℂ) + (y₂ : ℂ) * Complex.I) t).re = x := by
      simp [AffineMap.lineMap_apply_module]; ring
    have him : (AffineMap.lineMap ((x : ℂ) + (y₁ : ℂ) * Complex.I)
        ((x : ℂ) + (y₂ : ℂ) * Complex.I) t).im = (1 - t) * y₁ + t * y₂ := by
      simp [AffineMap.lineMap_apply_module]
    rw [mem_stripDomain_iff, hre, him]
    refine ⟨hx0, hx1, ?_⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa using hy₁
    · have h1 : (1 - t) * y₁ ≤ (1 - t) * w.interp x :=
        mul_le_mul_of_nonneg_left hy₁.le (sub_nonneg.mpr ht.2)
      have h2 : t * y₂ < t * w.interp x := mul_lt_mul_of_pos_left hy₂ ht0
      linarith [show (1 - t) * w.interp x + t * w.interp x = w.interp x by ring]
  have hy₁ : y₀ < w.interp z₁.re := hy₀_lt ⟨hz₁.1.le, hz₁.2.1.le⟩
  have hy₂ : y₀ < w.interp z₂.re := hy₀_lt ⟨hz₂.1.le, hz₂.2.1.le⟩
  have hseg1 : segment ℝ z₁ ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I) ⊆ stripDomain w := by
    simpa only [Complex.re_add_im] using hvert hz₁.1 hz₁.2.1 hz₁.2.2 hy₁
  have hseg2 : segment ℝ ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I)
      ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) ⊆ stripDomain w := by
    rintro u hu
    rw [segment_eq_image_lineMap] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hre : (AffineMap.lineMap ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I)
        ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) t).re = (1 - t) * z₁.re + t * z₂.re := by
      simp [AffineMap.lineMap_apply_module]
    have him : (AffineMap.lineMap ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I)
        ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) t).im = y₀ := by
      simp [AffineMap.lineMap_apply_module]; ring
    rw [mem_stripDomain_iff, hre, him]
    have hmem := convex_Ioo (0 : ℝ) 1 ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [smul_eq_mul, smul_eq_mul] at hmem
    exact ⟨hmem.1, hmem.2, hy₀_lt ⟨hmem.1.le, hmem.2.le⟩⟩
  have hseg3 : segment ℝ ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) z₂ ⊆ stripDomain w := by
    simpa only [Complex.re_add_im] using hvert hz₂.1 hz₂.2.1 hy₂ hz₂.2.2
  let S := segment ℝ z₁ ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I) ∪
    (segment ℝ ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I) ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) ∪
      segment ℝ ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I) z₂)
  refine ⟨S, union_subset hseg1 (union_subset hseg2 hseg3),
    mem_union_left _ (left_mem_segment ℝ _ _),
    mem_union_right _ (mem_union_right _ (right_mem_segment ℝ _ _)),
    (convex_segment _ _).isPreconnected.union ((z₁.re : ℂ) + (y₀ : ℂ) * Complex.I)
      (right_mem_segment ℝ _ _) (Or.inl (left_mem_segment ℝ _ _))
      ((convex_segment _ _).isPreconnected.union ((z₂.re : ℂ) + (y₀ : ℂ) * Complex.I)
        (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected)⟩

/-- The strip domain `𝒰` is unbounded in `ℂ`. -/
theorem not_isBounded_stripDomain (w : BridgeWalk) : ¬IsBounded (stripDomain w) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let y : ℝ := min (w.interp (1 / 2) - 1) (-(R + 1))
  have hz : ((1 / 2 : ℝ) + (y : ℂ) * Complex.I) ∈ stripDomain w := by
    rw [mem_stripDomain_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, add_im, mul_im, zero_add]
    norm_num
    linarith [min_le_left (w.interp (1 / 2) - 1) (-(R + 1))]
  have hnorm : ‖((1 / 2 : ℝ) + (y : ℂ) * Complex.I)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have him : |y| ≤ ‖((1 / 2 : ℝ) + (y : ℂ) * Complex.I)‖ := by
    simpa using Complex.abs_im_le_norm ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)
  have hyR : R + 1 ≤ -y := by linarith [min_le_right (w.interp (1 / 2) - 1) (-(R + 1))]
  linarith [le_abs_self (-y) |>.trans_eq (abs_neg y)]

/-- Closure of the strip domain `𝒰`. -/
theorem closure_stripDomain (w : BridgeWalk) :
    closure (stripDomain w) = {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im ≤ w.interp z.re} := by
  refine Subset.antisymm (closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_) ?_
  · have hcl : {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im ≤ w.interp z.re} =
        {z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | z.re ≤ 1} ∩ {z : ℂ | z.im ≤ w.interp z.re}) := by
      ext z; simp
    rw [hcl]
    exact (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter
        (isClosed_le continuous_im (w.continuous_interp.comp continuous_re)))
  · rintro z ⟨hz0, hz1, hzim⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp w.continuous_interp.continuousAt
      (r / 4) (by positivity)
    let η : ℝ := min (δ / 2) (min (r / 3) (1 / 4))
    have hη0 : 0 < η := lt_min (half_pos hδ0) (lt_min (by positivity) (by norm_num))
    let x : ℝ := if z.re ≤ 1 / 2 then z.re + η else z.re - η
    have hx_dist : |x - z.re| = η := by dsimp [x]; split_ifs <;> simp [abs_of_pos hη0]
    have hwx : w.interp z.re - r / 4 < w.interp x := by
      have hx_lt : dist x z.re < δ := by
        rw [Real.dist_eq, hx_dist]; exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
      have := hδ hx_lt
      rw [Real.dist_eq, abs_sub_lt_iff] at this; linarith [this.2]
    have hη14 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hηr : η ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hx0 : 0 < x := by dsimp [x]; split_ifs <;> linarith
    have hx1 : x < 1 := by dsimp [x]; split_ifs <;> linarith
    let y : ℝ := z.im - r / 3
    have hy : y < w.interp x := by change z.im - r / 3 < w.interp x; linarith
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [mem_stripDomain_iff, hx0, hx1, hy], ?_⟩
    have hsub : (x : ℂ) + (y : ℂ) * Complex.I - z =
        ((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [dist_comm, dist_eq_norm, hsub]
    have htri := norm_add_le ((x - z.re : ℝ) : ℂ) (((y - z.im : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hx_dist] at htri
    dsimp [y] at htri ⊢
    rw [sub_sub_cancel_left] at htri ⊢
    rw [abs_neg, abs_of_pos (by positivity)] at htri
    linarith

/-- The frontier of the strip domain `𝒰` is `leftWall ∪ topArc w ∪ rightWall`. -/
theorem frontier_stripDomain (w : BridgeWalk) :
    frontier (stripDomain w) = leftWall ∪ topArc w ∪ rightWall := by
  rw [(isOpen_stripDomain w).frontier_eq, closure_stripDomain w]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_stripDomain_iff, mem_union, mem_leftWall_iff,
    mem_topArc_iff, mem_rightWall_iff]
  constructor
  · rintro ⟨⟨hz0, hz1, hzim⟩, hnot⟩
    rcases hz0.eq_or_lt with hz0' | hz0'
    · left; left; exact ⟨hz0'.symm, by simpa [← hz0'] using hzim⟩
    · rcases hz1.eq_or_lt with hz1' | hz1'
      · right; exact ⟨hz1', by simpa [hz1'] using hzim⟩
      · left; right
        refine ⟨hz0, hz1, le_antisymm hzim ?_⟩
        by_contra hlt; exact hnot ⟨hz0', hz1', not_le.mp hlt⟩
  · rintro ((⟨h0, him⟩ | ⟨h0, h1, him⟩) | ⟨h1, him⟩)
    · exact ⟨⟨h0.ge, by linarith, by simpa [h0] using him⟩, fun h => by linarith [h.1]⟩
    · exact ⟨⟨h0, h1, him.le⟩, fun h => by linarith [h.2.2]⟩
    · exact ⟨⟨by linarith, h1.le, by simpa [h1] using him⟩, fun h => by linarith [h.2.1]⟩

private noncomputable def frontierParam (w : BridgeWalk) (x : ℝ) : ℂ :=
  ((min (max x 0) 1 : ℝ) : ℂ) +
    ((min x 0 + w.interp x + min (1 - x) 0 : ℝ) : ℂ) * Complex.I

private theorem frontierParam_re (w : BridgeWalk) (x : ℝ) :
    (frontierParam w x).re = min (max x 0) 1 := by
  simp [frontierParam]

private theorem frontierParam_of_nonpos (w : BridgeWalk) {x : ℝ} (hx : x ≤ 0) :
    frontierParam w x = (x : ℂ) * Complex.I := by
  have hmin : min (max x 0) 1 = 0 := by rw [max_eq_right hx]; norm_num
  have h1x : 0 ≤ 1 - x := by linarith
  simp [frontierParam, hmin, min_eq_left hx, w.interp_of_nonpos hx, min_eq_right h1x]

private theorem frontierParam_of_mem_Icc (w : BridgeWalk) {x : ℝ} (hx : x ∈ Icc 0 1) :
    frontierParam w x = (x : ℂ) + (w.interp x : ℂ) * Complex.I := by
  have hmin : min (max x 0) 1 = x := by rw [max_eq_left hx.1]; exact min_eq_left hx.2
  simp [frontierParam, hmin, min_eq_right hx.1, min_eq_right (sub_nonneg.mpr hx.2)]

private theorem frontierParam_of_one_le (w : BridgeWalk) {x : ℝ} (hx : 1 ≤ x) :
    frontierParam w x = 1 + ((1 - x : ℝ) : ℂ) * Complex.I := by
  have hmin : min (max x 0) 1 = 1 := by
    rw [max_eq_left (zero_le_one.trans hx)]; exact min_eq_right hx
  simp [frontierParam, hmin, min_eq_right (zero_le_one.trans hx), w.interp_of_one_le hx,
    min_eq_left (sub_nonpos.mpr hx)]

private theorem continuous_frontierParam (w : BridgeWalk) : Continuous (frontierParam w) := by
  unfold frontierParam; fun_prop

private theorem injective_frontierParam (w : BridgeWalk) : Injective (frontierParam w) := by
  intro x y hxy
  have hre : min (max x 0) 1 = min (max y 0) 1 := by
    simpa only [frontierParam_re] using congrArg Complex.re hxy
  have re_eq_zero {u : ℝ} (hu : min (max u 0) 1 = 0) : u ≤ 0 := by
    by_contra! h; linarith [lt_min (lt_max_of_lt_left h : 0 < max u 0) zero_lt_one]
  have re_eq_one {u : ℝ} (hu : min (max u 0) 1 = 1) : 1 ≤ u := by
    by_contra! h
    linarith [min_lt_iff.mpr (Or.inl (max_lt h zero_lt_one) : max u 0 < 1 ∨ (1 : ℝ) < 1)]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hxre : min (max x 0) 1 = 0 := by rw [max_eq_right hx0]; norm_num
    have hy0 : y ≤ 0 := re_eq_zero (hre.symm.trans hxre)
    rw [frontierParam_of_nonpos w hx0, frontierParam_of_nonpos w hy0] at hxy
    simpa using congrArg Complex.im hxy
  · rcases lt_or_ge x 1 with hx1 | hx1
    · have hxre : min (max x 0) 1 = x := by rw [max_eq_left hx0.le, min_eq_left hx1.le]
      have hy0 : 0 < y := by
        by_contra! h; linarith [show min (max y 0) 1 = 0 by rw [max_eq_right h]; norm_num]
      have hy1 : y < 1 := by
        by_contra! h
        have h1 : min (max y 0) 1 = 1 := by rw [max_eq_left (zero_le_one.trans h), min_eq_right h]
        linarith
      have hyre : min (max y 0) 1 = y := by rw [max_eq_left hy0.le, min_eq_left hy1.le]
      linarith
    · have hxre : min (max x 0) 1 = 1 := by
        rw [max_eq_left (zero_le_one.trans hx1), min_eq_right hx1]
      have hy1 : 1 ≤ y := re_eq_one (hre.symm.trans hxre)
      rw [frontierParam_of_one_le w hx1, frontierParam_of_one_le w hy1] at hxy
      have := congrArg Complex.im hxy
      simp only [add_im, one_im, mul_im, ofReal_re, Complex.I_im, ofReal_im, Complex.I_re,
        zero_add] at this
      linarith

private theorem range_frontierParam (w : BridgeWalk) :
    range (frontierParam w) = frontier (stripDomain w) := by
  rw [frontier_stripDomain]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rcases le_or_gt x 0 with hx0 | hx0
    · left; left; rw [frontierParam_of_nonpos w hx0]; simp [hx0]
    · rcases le_or_gt x 1 with hx1 | hx1
      · left; right; rw [frontierParam_of_mem_Icc w ⟨hx0.le, hx1⟩]; simp [hx0.le, hx1]
      · right; rw [frontierParam_of_one_le w hx1.le]; simp [sub_nonpos.mpr hx1.le]
  · rintro ((⟨h0, him⟩ | ⟨h0, h1, him⟩) | ⟨h1, him⟩)
    · exact ⟨z.im, by
        rw [frontierParam_of_nonpos w him]; exact Complex.ext (by simp [h0]) (by simp)⟩
    · exact ⟨z.re, by
        rw [frontierParam_of_mem_Icc w ⟨h0, h1⟩]; exact Complex.ext (by simp) (by simp [him])⟩
    · exact ⟨1 - z.im, by
        rw [frontierParam_of_one_le w (by linarith)]; exact Complex.ext (by simp [h1]) (by simp)⟩

private theorem isProperMap_frontierParam (w : BridgeWalk) :
    IsProperMap (frontierParam w) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨continuous_frontierParam w, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  have hbound : ∀ x : ℝ, |x| - 1 ≤ ‖frontierParam w x‖ := by
    intro x
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [frontierParam_of_nonpos w hx0]; simp
    · rcases le_or_gt x 1 with hx1 | hx1
      · exact (by rw [abs_of_pos hx0]; linarith : |x| - 1 ≤ 0).trans (norm_nonneg _)
      · rw [frontierParam_of_one_le w hx1.le]
        have him := Complex.abs_im_le_norm (1 + ((1 - x : ℝ) : ℂ) * Complex.I)
        simp only [add_im, one_im, mul_im, ofReal_re, Complex.I_im, ofReal_im, Complex.I_re,
          mul_one, mul_zero, add_zero, zero_add] at him
        rw [abs_of_neg (sub_neg.mpr hx1)] at him
        rw [abs_of_pos (zero_lt_one.trans hx1)]
        linarith
  have htend : Tendsto (fun x : ℝ => |x| - 1) (cobounded ℝ) atTop :=
    (tendsto_atTop_add_const_right _ (-1)
      (tendsto_norm_cobounded_atTop (E := ℝ))).congr fun x => by
      simp [Real.norm_eq_abs, sub_eq_add_neg]
  exact tendsto_atTop_mono hbound htend

private noncomputable def frontierHomeomorph (w : BridgeWalk) :
    ℝ ≃ₜ frontier (stripDomain w) :=
  let e : ℝ ≃ frontier (stripDomain w) :=
    Equiv.ofBijective (fun x => ⟨frontierParam w x, range_frontierParam w ▸ mem_range_self x⟩)
      ⟨fun _ _ h => injective_frontierParam w (congrArg Subtype.val h), fun z => by
        obtain ⟨x, hx⟩ := show z.1 ∈ range (frontierParam w) by
          rw [range_frontierParam]; exact z.2
        exact ⟨x, Subtype.ext hx⟩⟩
  have he_cont : Continuous e := (continuous_frontierParam w).subtype_mk _
  have he_closed : IsClosedMap e := fun F hF => by
    have himg : ((↑) : frontier (stripDomain w) → ℂ) ⁻¹' (frontierParam w '' F) = e '' F := by
      ext y; simp only [mem_preimage, mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ => ⟨x, hx, Subtype.ext hfx⟩,
        fun ⟨x, hx, hfx⟩ => ⟨x, hx, by rw [← hfx]; rfl⟩⟩
    rw [← himg]
    exact ((isProperMap_frontierParam w).isClosedMap F hF).preimage continuous_subtype_val
  { toEquiv := e
    continuous_toFun := he_cont
    continuous_invFun := continuous_iff_isClosed.mpr fun F hF => by
      change IsClosed (e.symm ⁻¹' F)
      rw [← e.image_eq_preimage_symm F]
      exact he_closed F hF }

/-- Adding `∞` to the frontier of `stripDomain w` produces a Jordan curve in `OnePoint ℂ`. -/
theorem isJordanCurve_insert_infty_frontier_stripDomain (w : BridgeWalk) :
    TauCeti.IsJordanCurve
      (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' frontier (stripDomain w))) := by
  simpa only [range_frontierParam w] using
    TauCeti.isJordanCurve_insert_infty_range_of_isProperMap
      (isProperMap_frontierParam w) (injective_frontierParam w)

/-- The trigonometric folding map `x ↦ arccos (cos (π * x)) / π` identifying `ℝ` with `[0, 1]`
by reflection across integer lattice points. -/
noncomputable def foldStrip (x : ℝ) : ℝ :=
  Real.arccos (Real.cos (Real.pi * x)) / Real.pi

theorem foldStrip_def (x : ℝ) :
    foldStrip x = Real.arccos (Real.cos (Real.pi * x)) / Real.pi := by rfl

/-- The folded coordinate always lies in `[0, 1]`. -/
theorem foldStrip_mem_Icc (x : ℝ) : foldStrip x ∈ Icc 0 1 := by
  rw [foldStrip_def]
  exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

/-- On `[0, 1]`, `foldStrip` is the identity. -/
theorem foldStrip_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) : foldStrip x = x := by
  rw [foldStrip_def, Real.arccos_cos (mul_nonneg Real.pi_pos.le hx.1)
    ((mul_le_iff_le_one_right Real.pi_pos).mpr hx.2)]
  exact mul_div_cancel_left₀ x Real.pi_ne_zero

/-- Even symmetry of `foldStrip`. -/
@[simp]
theorem foldStrip_neg (x : ℝ) : foldStrip (-x) = foldStrip x := by
  rw [foldStrip_def, foldStrip_def, mul_neg, Real.cos_neg]

/-- `2`-periodicity of `foldStrip`. -/
@[simp]
theorem foldStrip_add_two (x : ℝ) : foldStrip (x + 2) = foldStrip x := by
  rw [foldStrip_def, foldStrip_def, mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi]

/-- Reflection symmetry of `foldStrip` about `x = 1`. -/
@[simp]
theorem foldStrip_two_sub (x : ℝ) : foldStrip (2 - x) = foldStrip x := by
  have : 2 - x = -x + 2 := by ring
  rw [this, foldStrip_add_two, foldStrip_neg]

private theorem arccos_cos_sub_le (x : ℝ) (k : ℤ) :
    Real.arccos (Real.cos x) ≤ |x - k * (2 * Real.pi)| := by
  let u := x - k * (2 * Real.pi)
  have hcos : Real.cos x = Real.cos u := by
    have hx : x = u + k * (2 * Real.pi) := by ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rcases le_or_gt |u| Real.pi with hu | hu
  · rw [hcos, ← Real.cos_abs u, Real.arccos_cos (abs_nonneg u) hu]
  · exact (Real.arccos_le_pi _).trans hu.le

/-- `foldStrip` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_foldStrip : LipschitzWith 1 foldStrip := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hsaw (x y : ℝ) : Real.arccos (Real.cos x) - Real.arccos (Real.cos y) ≤ |x - y| := by
    let k : ℤ := ⌊y / (2 * Real.pi) + 1 / 2⌋
    have hk1 : (k : ℝ) ≤ y / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hk2 : y / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul : y - k * (2 * Real.pi) = (y / (2 * Real.pi) - k) * (2 * Real.pi) := by
      field_simp
    have hu_le : |y - k * (2 * Real.pi)| ≤ Real.pi := by
      rw [hmul, abs_le]
      have hlo : -1 / 2 ≤ y / (2 * Real.pi) - k := by linarith
      have hhi : y / (2 * Real.pi) - k ≤ 1 / 2 := by linarith
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hy_eq : Real.arccos (Real.cos y) = |y - k * (2 * Real.pi)| := by
      have hcos : Real.cos y = Real.cos (y - k * (2 * Real.pi)) := by
        rw [← Real.cos_add_int_mul_two_pi (y - k * (2 * Real.pi)) k]; ring_nf
      rw [hcos, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hu_le]
    have hx_le := arccos_cos_sub_le x k
    have htri : |x - k * (2 * Real.pi)| - |y - k * (2 * Real.pi)| ≤ |x - y| := by
      have : x - y = (x - k * (2 * Real.pi)) - (y - k * (2 * Real.pi)) := by ring
      rw [this]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, foldStrip_def, foldStrip_def,
    ← sub_div, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, abs_le]
  refine ⟨?_, ?_⟩
  · have := hsaw (Real.pi * y) (Real.pi * x)
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at this; linarith
  · have := hsaw (Real.pi * x) (Real.pi * y)
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at this; linarith

/-- Continuity of `foldStrip`. -/
@[continuity, fun_prop]
theorem continuous_foldStrip : Continuous foldStrip :=
  lipschitzWith_foldStrip.continuous

/-- The reflection folding map `z ↦ foldStrip z.re + i * z.im` constraining `ℂ` to the strip
`0 ≤ Re z ≤ 1`. -/
noncomputable def stripReflect (z : ℂ) : ℂ :=
  foldStrip z.re + z.im * Complex.I

theorem stripReflect_def (z : ℂ) :
    stripReflect z = foldStrip z.re + z.im * Complex.I := by rfl

@[simp]
theorem stripReflect_re (z : ℂ) : (stripReflect z).re = foldStrip z.re := by
  simp [stripReflect_def]

@[simp]
theorem stripReflect_im (z : ℂ) : (stripReflect z).im = z.im := by
  simp [stripReflect_def]

/-- Continuity of `stripReflect`. -/
@[continuity, fun_prop]
theorem continuous_stripReflect : Continuous stripReflect := by
  unfold stripReflect; fun_prop

/-- On the closed strip `0 ≤ z.re ≤ 1`, `stripReflect` is the identity. -/
theorem stripReflect_eq_self_of_mem_Icc {z : ℂ} (hz : z.re ∈ Icc 0 1) : stripReflect z = z := by
  apply Complex.ext <;> simp [foldStrip_eq_of_mem_Icc hz]

/-- The `2`-periodic reflected strip domain `{z : ℂ | z.im < w.interp (foldStrip z.re)}`. -/
def reflectedStripDomain (w : BridgeWalk) : Set ℂ :=
  {z | z.im < w.interp (foldStrip z.re)}

theorem reflectedStripDomain_def (w : BridgeWalk) :
    reflectedStripDomain w = {z | z.im < w.interp (foldStrip z.re)} := by rfl

@[simp]
theorem mem_reflectedStripDomain_iff {w : BridgeWalk} {z : ℂ} :
    z ∈ reflectedStripDomain w ↔ z.im < w.interp (foldStrip z.re) := Iff.rfl

/-- The reflected strip domain is open in `ℂ`. -/
theorem isOpen_reflectedStripDomain (w : BridgeWalk) : IsOpen (reflectedStripDomain w) :=
  isOpen_lt continuous_im (w.continuous_interp.comp (continuous_foldStrip.comp continuous_re))

/-- The frontier of the reflected strip domain is `{z | z.im = γ(foldStrip z.re)}`. -/
theorem frontier_reflectedStripDomain (w : BridgeWalk) :
    frontier (reflectedStripDomain w) = {z | z.im = w.interp (foldStrip z.re)} := by
  rw [(isOpen_reflectedStripDomain w).frontier_eq]
  have hcl : closure (reflectedStripDomain w) = {z | z.im ≤ w.interp (foldStrip z.re)} := by
    refine Subset.antisymm (closure_minimal (fun z hz => (mem_reflectedStripDomain_iff.mp hz).le)
      (isClosed_le continuous_im (w.continuous_interp.comp
        (continuous_foldStrip.comp continuous_re)))) ?_
    intro z hz
    have hz' : z.im ≤ w.interp (foldStrip z.re) := hz
    rw [Metric.mem_closure_iff]
    intro r hr
    refine ⟨(z.re : ℂ) + ((z.im - r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [mem_reflectedStripDomain_iff]
      simp only [add_re, ofReal_re, mul_re, Complex.I_re, ofReal_im, Complex.I_im,
        add_im, mul_im, zero_add]
      norm_num; linarith
    · have hsub : (z.re : ℂ) + ((z.im - r / 2 : ℝ) : ℂ) * Complex.I - z =
          ((-(r / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [dist_comm, dist_eq_norm, hsub, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
  rw [hcl]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_reflectedStripDomain_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

/-- A point folds onto `topArc w` iff `z.im = w.interp (foldStrip z.re)`. -/
theorem stripReflect_mem_topArc_iff (w : BridgeWalk) (z : ℂ) :
    stripReflect z ∈ topArc w ↔ z.im = w.interp (foldStrip z.re) := by
  simp [mem_topArc_iff, (foldStrip_mem_Icc z.re).1, (foldStrip_mem_Icc z.re).2]

/-- Away from the vertical fold lines (`0 < foldStrip z.re < 1`), `stripReflect z` lies in `𝒰` iff
`z` lies in the reflected strip domain. -/
theorem stripReflect_mem_stripDomain_iff (w : BridgeWalk) {z : ℂ}
    (h0 : 0 < foldStrip z.re) (h1 : foldStrip z.re < 1) :
    stripReflect z ∈ stripDomain w ↔ z ∈ reflectedStripDomain w := by
  simp [mem_stripDomain_iff, mem_reflectedStripDomain_iff, h0, h1]

/-! ## Section 3: Conformal Map `φ : ℍ⁺ → 𝒰` (Existence, Endpoints, Uniqueness) -/

/-- Canonical conformal map `φ : ℍ⁺ → 𝒰` sending `∞ ↦ ∞` and `[0, 1]` bijectively onto
`topArc w`. -/
def IsStripConformalMap (w : BridgeWalk) (φ : ℂ → ℂ) : Prop :=
  ContinuousOn φ {z : ℂ | 0 ≤ z.im} ∧
    DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet ∧
    BijOn φ UpperHalfPlane.upperHalfPlaneSet (stripDomain w) ∧
    BijOn φ {z : ℂ | 0 ≤ z.im} (closure (stripDomain w)) ∧
    BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) ∧
    BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) ∧
    Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ)

theorem isStripConformalMap_def (w : BridgeWalk) (φ : ℂ → ℂ) :
    IsStripConformalMap w φ ↔
      ContinuousOn φ {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn φ UpperHalfPlane.upperHalfPlaneSet (stripDomain w) ∧
      BijOn φ {z : ℂ | 0 ≤ z.im} (closure (stripDomain w)) ∧
      BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) ∧
      BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) ∧
      Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ) := Iff.rfl

theorem IsStripConformalMap.continuousOn {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : ContinuousOn φ {z : ℂ | 0 ≤ z.im} := h.1

theorem IsStripConformalMap.differentiableOn {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet := h.2.1

theorem IsStripConformalMap.bijOn_upperHalfPlaneSet {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : BijOn φ UpperHalfPlane.upperHalfPlaneSet (stripDomain w) :=
  h.2.2.1

theorem IsStripConformalMap.bijOn_im_nonneg {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : BijOn φ {z : ℂ | 0 ≤ z.im} (closure (stripDomain w)) :=
  h.2.2.2.1

theorem IsStripConformalMap.bijOn_im_eq_zero {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) :=
  h.2.2.2.2.1

theorem IsStripConformalMap.bijOn_topArc {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) : BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) :=
  h.2.2.2.2.2.1

theorem IsStripConformalMap.tendsto_cobounded {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsStripConformalMap w φ) :
    Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ) := h.2.2.2.2.2.2

/-- A proper continuous bijection between closed subsets of `ℂ` is a homeomorphism. -/
private noncomputable def homeomorphOfClosedProperBijOn {s t : Set ℂ} {f : ℂ → ℂ}
    (hs : IsClosed s) (hc : ContinuousOn f s) (hbij : BijOn f s t)
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 s) (cobounded ℂ)) : s ≃ₜ t :=
  let e : s ≃ t := hbij.equiv f
  have he_cont : Continuous e := hc.mapsToRestrict hbij.mapsTo
  have he_proper : IsProperMap e := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨he_cont, fun K hK => ?_⟩
    obtain ⟨R, hKR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall 0
    have hmem : (closedBall (0 : ℂ) R)ᶜ ∈ cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact
    have hev : ∀ᶠ z : ℂ in cobounded ℂ, z ∈ s → f z ∉ closedBall (0 : ℂ) R :=
      eventually_inf_principal.mp (hinf hmem)
    obtain ⟨B, -, hB⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp hev
    let P : Set ℂ := ((↑) : s → ℂ) '' (e ⁻¹' K)
    have hP_bdd : IsBounded P := isBounded_closedBall.subset fun _ ⟨x, hx, hy⟩ => by
      subst hy
      by_contra hnot
      exact hB hnot x.2 (hKR ⟨e x, hx, rfl⟩)
    have hP_closed : IsClosed P :=
      hs.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage he_cont)
    exact IsInducing.subtypeVal.isCompact_iff.mpr
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hP_closed, hP_bdd⟩)
  { toEquiv := e
    continuous_toFun := he_cont
    continuous_invFun := continuous_iff_isClosed.mpr fun F hF => by
      change IsClosed (e.symm ⁻¹' F)
      rw [← e.image_eq_preimage_symm F]
      exact he_proper.isClosedMap F hF }

private noncomputable def boundaryHomeomorph (w : BridgeWalk) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ {z : ℂ | 0 ≤ z.im})
    (hcl : BijOn φ {z : ℂ | 0 ≤ z.im} (closure (stripDomain w)))
    (hR : BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)))
    (hinf : Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ)) :
    ℝ ≃ₜ frontier (stripDomain w) :=
  let hs : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  let E : {z : ℂ | 0 ≤ z.im} ≃ₜ closure (stripDomain w) :=
    homeomorphOfClosedProperBijOn hs hc hcl hinf
  let gFun : ℝ → frontier (stripDomain w) := fun x => ⟨φ (x : ℂ), hR.mapsTo (by simp)⟩
  let gInv : frontier (stripDomain w) → ℝ :=
    fun y => (E.symm ⟨y.1, frontier_subset_closure y.2⟩).1.re
  have hg_left : LeftInverse gInv gFun := fun x => by
    have hx0 : (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
    have hE : E ⟨(x : ℂ), hx0⟩ = ⟨(gFun x).1, frontier_subset_closure (gFun x).2⟩ := rfl
    have hsymm := congrArg (fun z => (z.1).re) (E.symm_apply_apply ⟨(x : ℂ), hx0⟩)
    simp [gInv, ← hE] at hsymm ⊢
  have hg_right : RightInverse gInv gFun := fun y => by
    obtain ⟨z, hz, hzy⟩ := hR.surjOn y.2
    have hE : E ⟨z, by simp only [Set.mem_ofPred_eq]; exact hz.ge⟩ =
        ⟨y.1, frontier_subset_closure y.2⟩ := Subtype.ext hzy
    have hinv : E.symm ⟨y.1, frontier_subset_closure y.2⟩ =
        ⟨z, by simp only [Set.mem_ofPred_eq]; exact hz.ge⟩ := by
      rw [← hE, E.symm_apply_apply]
    have hzre : ((z.re : ℝ) : ℂ) = z :=
      Complex.ext (by simp) (by simp only [ofReal_im]; exact hz.symm)
    apply Subtype.ext
    change φ ((gInv y : ℝ) : ℂ) = y.1
    dsimp only [gInv]
    rw [hinv, hzre, hzy]
  { toFun := gFun
    invFun := gInv
    left_inv := hg_left
    right_inv := hg_right
    continuous_toFun := (hc.comp_continuous continuous_ofReal fun _ => by simp).subtype_mk _
    continuous_invFun := continuous_re.comp (continuous_subtype_val.comp
      (E.symm.continuous.comp (continuous_subtype_val.subtype_mk _))) }

private theorem frontierParam_image_Icc (w : BridgeWalk) :
    frontierParam w '' Icc 0 1 = topArc w := by
  ext z
  simp only [mem_image, mem_Icc, mem_topArc_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [frontierParam_of_mem_Icc w hx]; simp [hx.1, hx.2]
  · rintro ⟨h0, h1, him⟩
    refine ⟨z.re, ⟨h0, h1⟩, ?_⟩
    rw [frontierParam_of_mem_Icc w ⟨h0, h1⟩]
    exact Complex.ext (by simp) (by simp [him])

/-- Existence of the canonical conformal map `φ : ℍ⁺ → 𝒰` sending `∞ ↦ ∞` and `[0, 1]`
bijectively onto `topArc w`. -/
theorem exists_isStripConformalMap (w : BridgeWalk) : ∃ φ, IsStripConformalMap w φ := by
  obtain ⟨f, hfc, hfd, hfH, hfcl, hfR, hfinf⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_insert_infty
      (isOpen_stripDomain w) (isConnected_stripDomain w)
      (isJordanCurve_insert_infty_frontier_stripDomain w)
  let g := boundaryHomeomorph w hfc hfcl hfR hfinf
  let ψ : ℝ ≃ₜ ℝ := (frontierHomeomorph w).trans g.symm
  have hψ_f (x : ℝ) : f (ψ x : ℂ) = frontierParam w x := by
    have h1 : (g (ψ x)).1 = (frontierHomeomorph w x).1 := by dsimp [ψ]; simp
    exact h1
  let α : ℝ := min (ψ 0) (ψ 1)
  let β : ℝ := max (ψ 0) (ψ 1)
  have hαβ : α < β := by
    rcases lt_trichotomy (ψ 0) (ψ 1) with h | h | h
    · simpa [α, β, min_eq_left h.le, max_eq_right h.le] using h
    · exact absurd (ψ.injective h) zero_ne_one
    · simpa [α, β, min_eq_right h.le, max_eq_left h.le] using h
  have hψ_img : ψ '' Icc 0 1 = Icc α β := by
    rcases ψ.continuous.strictMono_of_inj ψ.injective with hmono | hanti
    · have hle : ψ 0 ≤ ψ 1 := (hmono zero_lt_one).le
      dsimp only [α, β]; rw [min_eq_left hle, max_eq_right hle]
      exact ψ.continuous.image_Icc_of_strictMono hmono
    · have hle : ψ 1 ≤ ψ 0 := (hanti zero_lt_one).le
      dsimp only [α, β]; rw [min_eq_right hle, max_eq_left hle]
      exact ψ.continuous.continuousOn.image_Icc_of_antitoneOn zero_le_one
        (hanti.antitone.antitoneOn _)
  have hf_top : BijOn (fun x : ℝ => f (x : ℂ)) (Icc α β) (topArc w) := by
    refine ⟨?_, fun x _ y _ hxy => ?_, fun z hz => ?_⟩
    · rintro y hy; rw [← hψ_img] at hy; obtain ⟨x, hx, rfl⟩ := hy
      dsimp only; rw [hψ_f, ← frontierParam_image_Icc w]; exact mem_image_of_mem _ hx
    · have hxy' : (x : ℂ) = (y : ℂ) := hfR.injOn (by simp) (by simp) hxy
      simpa using congrArg Complex.re hxy'
    · rw [← frontierParam_image_Icc w] at hz; obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨ψ x, hψ_img ▸ mem_image_of_mem ψ hx, hψ_f x⟩
  let c : ℝ := β - α
  have hc0 : 0 < c := sub_pos.mpr hαβ
  let T : ℂ → ℂ := fun z => (c : ℂ) * z + (α : ℂ)
  have hT_im (z : ℂ) : (T z).im = c * z.im := by simp [T]
  have hT_inj : Injective T := fun z₁ z₂ h =>
    mul_left_cancel₀ (ofReal_ne_zero.mpr hc0.ne') (add_right_cancel h)
  have hT_surj : Surjective T := fun w =>
    ⟨(w - α) / c, by simp [T, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hc0.ne')]⟩
  have hT_H : BijOn T upperHalfPlaneSet upperHalfPlaneSet :=
    ⟨fun z hz => by simpa [upperHalfPlaneSet, hT_im] using mul_pos hc0 hz, hT_inj.injOn,
      fun w hw => let ⟨z, hzw⟩ := hT_surj w
      have hw' : 0 < (T z).im := by rw [hzw]; exact hw
      ⟨z, (mul_pos_iff_of_pos_left hc0).mp (by simpa [upperHalfPlaneSet, hT_im] using hw'), hzw⟩⟩
  have hT_cl : BijOn T {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} :=
    ⟨fun z hz => by simpa [hT_im] using mul_nonneg hc0.le hz, hT_inj.injOn,
      fun w hw => let ⟨z, hzw⟩ := hT_surj w
      have hw' : 0 ≤ (T z).im := by rw [hzw]; exact hw
      ⟨z, (mul_nonneg_iff_of_pos_left hc0).mp (by simpa [hT_im] using hw'), hzw⟩⟩
  have hT_R : BijOn T {z : ℂ | z.im = 0} {z : ℂ | z.im = 0} :=
    ⟨fun z hz => by simpa [hT_im] using mul_eq_zero_of_right c hz, hT_inj.injOn,
      fun w hw => let ⟨z, hzw⟩ := hT_surj w
      have hw' : (T z).im = 0 := by rw [hzw]; exact hw
      ⟨z, (mul_eq_zero.mp (by simpa [hT_im] using hw')).resolve_left hc0.ne', hzw⟩⟩
  have hT_Icc : BijOn (fun x : ℝ => c * x + α) (Icc 0 1) (Icc α β) := by
    refine ⟨fun x hx => ⟨by nlinarith [hx.1], by dsimp [c]; nlinarith [hx.2]⟩,
      fun _ _ _ _ hxy => mul_left_cancel₀ hc0.ne' (add_right_cancel hxy), fun y hy => ?_⟩
    refine ⟨(y - α) / c, ⟨div_nonneg (sub_nonneg.mpr hy.1) hc0.le,
      (div_le_one hc0).mpr (by dsimp [c]; linarith [hy.2])⟩, ?_⟩
    dsimp only; rw [mul_div_cancel₀ _ hc0.ne', sub_add_cancel]
  have hT_inf : Tendsto T (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
    tendsto_inf.mpr ⟨((tendsto_add_const_cobounded (α : ℂ)).comp
        (tendsto_mul_left_cobounded (ofReal_ne_zero.mpr hc0.ne'))).mono_left inf_le_left,
      tendsto_principal.mpr (eventually_inf_principal.mpr
        (Eventually.of_forall fun z hz => hT_cl.mapsTo hz))⟩
  refine ⟨f ∘ T, ?_⟩
  rw [isStripConformalMap_def]
  refine ⟨hfc.comp (by fun_prop) hT_cl.mapsTo, hfd.comp (by fun_prop) hT_H.mapsTo,
    hfH.comp hT_H, hfcl.comp hT_cl, hfR.comp hT_R, ?_, hfinf.comp hT_inf⟩
  have hcomp : (fun x : ℝ => (f ∘ T) (x : ℂ)) =
      (fun x : ℝ => f (x : ℂ)) ∘ (fun x : ℝ => c * x + α) := by ext x; simp [T]
  rw [hcomp]
  exact hf_top.comp hT_Icc

/-- Boundary endpoint identification and half-ray images of `IsStripConformalMap`. -/
theorem IsStripConformalMap.boundary_endpoints {w : BridgeWalk} {φ : ℂ → ℂ}
    (hφ : IsStripConformalMap w φ) :
    φ 0 = 1 ∧ φ 1 = 0 ∧
      (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 = leftWall \ {0} ∧
      (fun x : ℝ => φ (x : ℂ)) '' Iio 0 = rightWall \ {1} := by
  let g := boundaryHomeomorph w hφ.continuousOn hφ.bijOn_im_nonneg hφ.bijOn_im_eq_zero
    hφ.tendsto_cobounded
  let ψ : ℝ ≃ₜ ℝ := g.trans (frontierHomeomorph w).symm
  have hφ_eq (x : ℝ) : φ (x : ℂ) = frontierParam w (ψ x) := by
    have h1 : (g x).1 = (frontierHomeomorph w (ψ x)).1 := by dsimp [ψ]; simp
    exact h1
  have hψ_Icc : ψ '' Icc 0 1 = Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : frontierParam w (ψ x) ∈ topArc w := hφ_eq x ▸ hφ.bijOn_topArc.mapsTo hx
      rw [← frontierParam_image_Icc w] at hmem
      obtain ⟨z, hz, hzx⟩ := hmem
      rwa [← injective_frontierParam w hzx]
    · intro hy
      obtain ⟨x, hx, hfx⟩ :=
        hφ.bijOn_topArc.surjOn (frontierParam_image_Icc w ▸ mem_image_of_mem _ hy)
      dsimp only at hfx
      exact ⟨x, hx, injective_frontierParam w (by rw [← hφ_eq x, hfx])⟩
  rcases ψ.continuous.strictMono_of_inj ψ.injective with hmono | hanti
  · exfalso
    have hIcc : Icc (ψ 0) (ψ 1) = Icc 0 1 :=
      (ψ.continuous.image_Icc_of_strictMono hmono).symm.trans hψ_Icc
    have hψ1 : ψ 1 = 1 := le_antisymm
      (hIcc ▸ ⟨(hmono zero_lt_one).le, le_rfl⟩ : ψ 1 ∈ Icc (0 : ℝ) 1).2
      (hIcc ▸ ⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (ψ 0) (ψ 1)).2
    have hwall (t : ℝ) (ht : 1 < t) : φ (t : ℂ) = 1 + ((1 - ψ t : ℝ) : ℂ) * Complex.I := by
      rw [hφ_eq t, frontierParam_of_one_le w (hψ1 ▸ (hmono ht).le)]
    let Ω : Set ℂ := {z : ℂ | 1 < z.re}
    have hΩopen : IsOpen Ω := isOpen_lt continuous_const continuous_re
    have hΩconv : Convex ℝ Ω := convex_halfSpace_re_gt 1
    have hline : ∀ z ∈ Ω, ((z - 0) / 1).im = 0 → ((φ z - 1) / Complex.I).im = 0 := by
      intro z hz hzim
      simp only [sub_zero, div_one] at hzim
      have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
      rw [← hzr, hwall z.re hz]; simp
    let F := TauCeti.lineSchwarzReflection 0 1 1 Complex.I φ
    have hFd : DifferentiableOn ℂ F Ω :=
      TauCeti.differentiableOn_lineSchwarzReflection_of_symmetric hΩopen
        (fun z hz => by simpa [Ω] using hz) (hφ.continuousOn.mono fun z hz => by simpa using hz.2)
        (hφ.differentiableOn.mono fun z hz => by simpa [upperHalfPlaneSet] using hz.2) hline
    have hF_agree {z : ℂ} (_ : z ∈ Ω) (hz : 0 ≤ z.im) : F z = φ z :=
      TauCeti.lineSchwarzReflection_of_coord_im_nonneg φ one_ne_zero Complex.I_ne_zero
        (by simpa using hz)
    have hex_deriv : ∃ x : ℝ, 1 < x ∧ deriv F (x : ℂ) ≠ 0 := by
      by_contra! hzero
      have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), deriv F z = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
        let δ := min (ε / 2) (1 / 2)
        have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
        refine ⟨((2 + δ : ℝ) : ℂ), hVU ⟨hball ?_, by simp [ne_of_gt hδ0]⟩,
          hzero (2 + δ) (by linarith)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [ofReal_add, ofReal_ofNat, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ0]
        dsimp only [δ]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hderiv0 : EqOn (deriv F) 0 Ω :=
        (hFd.deriv hΩopen).analyticOnNhd hΩopen |>.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hΩconv.isPreconnected (by simp [Ω]) hfreq
      have hF23 : F (2 : ℂ) = F (3 : ℂ) := hΩconv.is_const_of_fderivWithin_eq_zero hFd
        (fun z hz => by
          rw [(hFd.differentiableAt (hΩopen.mem_nhds hz)).fderivWithin (hΩopen.uniqueDiffOn z hz)]
          ext; simp [hderiv0 hz]) (by simp [Ω]) (by simp [Ω])
      rw [hF_agree (by simp [Ω]) (by simp), hF_agree (by simp [Ω]) (by simp)] at hF23
      have h23 : (2 : ℂ) = (3 : ℂ) := hφ.bijOn_im_eq_zero.injOn (by simp) (by simp) hF23
      norm_num at h23
    obtain ⟨x, hx1, hdx⟩ := hex_deriv
    have hxΩ : (x : ℂ) ∈ Ω := by simpa [Ω] using hx1
    have hFx_deriv : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
      (hFd.differentiableAt (hΩopen.mem_nhds hxΩ)).hasDerivAt
    have hF_real : HasDerivAt (fun t : ℝ => F (t : ℂ)) (deriv F (x : ℂ)) x := by
      simpa using hFx_deriv.comp_ofReal
    have hre_zero : (deriv F (x : ℂ)).re = 0 := by
      have hev : (fun t : ℝ => (F (t : ℂ)).re) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with t ht
        rw [hF_agree (by simpa [Ω] using ht) (by simp), hwall t ht]; simp
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF_real).unique
        ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev)
    have him_nonpos : (deriv F (x : ℂ)).im ≤ 0 := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hF_real)).mono_left
        (nhdsWithin_mono x (s := Ioi x) fun _ ht => ne_of_gt ht)
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => ?_)
      rw [slope_def_field, div_nonpos_iff]; right
      refine ⟨sub_nonpos.mpr ?_, (sub_pos.mpr ht).le⟩
      dsimp only [Function.comp_apply, Complex.imCLM_apply]
      rw [hF_agree (by simpa [Ω] using hx1.trans ht) (by simp), hwall t (hx1.trans ht),
        hF_agree hxΩ (by simp), hwall x hx1]
      simp only [add_im, one_im, mul_im, ofReal_re, Complex.I_im, mul_one,
        ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [(hmono ht).le]
    have him_neg : (deriv F (x : ℂ)).im < 0 :=
      lt_of_le_of_ne him_nonpos fun h0 => hdx (Complex.ext hre_zero h0)
    have hvert_F : HasDerivAt (fun s : ℝ => F ((x : ℂ) + (s : ℂ) * Complex.I))
        (deriv F (x : ℂ) * Complex.I) 0 := by
      have hFx0 : HasDerivAt F (deriv F (x : ℂ)) ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        simpa using hFx_deriv
      have hvert_path : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (x : ℂ))
      exact (HasDerivAt.scomp (0 : ℝ) hFx0 hvert_path).congr_deriv (by
        simp [smul_eq_mul, mul_comm])
    have hslope := (hasDerivAt_iff_tendsto_slope.mp
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hvert_F)).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ ht => ne_of_gt ht)
    have hre_pos : 0 < Complex.reCLM (deriv F (x : ℂ) * Complex.I) := by simp [him_neg]
    obtain ⟨s, hs0, hs_pos⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hre_pos)).and self_mem_nhdsWithin).exists
    rw [slope_def_field, sub_zero, div_pos_iff] at hs0
    have hre_gt : (F (x : ℂ)).re < (F ((x : ℂ) + (s : ℂ) * Complex.I)).re := by
      rcases hs0 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · simpa using sub_pos.mp hnum
      · exact absurd hs_pos hden.not_gt
    have hF_phi : F ((x : ℂ) + (s : ℂ) * Complex.I) = φ ((x : ℂ) + (s : ℂ) * Complex.I) :=
      hF_agree (by simpa [Ω] using hx1) (by simpa using hs_pos.le)
    have hFx_re : (F (x : ℂ)).re = 1 := by rw [hF_agree hxΩ (by simp), hwall x hx1]; simp
    have hstrip : φ ((x : ℂ) + (s : ℂ) * Complex.I) ∈ stripDomain w :=
      hφ.bijOn_upperHalfPlaneSet.mapsTo (by simpa [upperHalfPlaneSet] using hs_pos)
    rw [hF_phi, hFx_re] at hre_gt
    exact absurd hstrip.2.1 (not_lt.mpr hre_gt.le)
  · have hIcc : Icc (ψ 1) (ψ 0) = Icc 0 1 :=
      (ψ.continuous.continuousOn.image_Icc_of_antitoneOn zero_le_one
        (hanti.antitone.antitoneOn _)).symm.trans hψ_Icc
    have hψ10 : ψ 1 < ψ 0 := hanti zero_lt_one
    have hψ1 : ψ 1 = 0 :=
      (le_antisymm (hIcc ▸ ⟨le_rfl, hψ10.le⟩ : ψ 1 ∈ Icc (0 : ℝ) 1).1
        (hIcc ▸ ⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (ψ 1) (ψ 0)).1).symm
    have hψ0 : ψ 0 = 1 :=
      le_antisymm (hIcc ▸ ⟨hψ10.le, le_rfl⟩ : ψ 0 ∈ Icc (0 : ℝ) 1).2
        (hIcc ▸ ⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (ψ 1) (ψ 0)).2
    have hφ0 : φ 0 = 1 := by
      have := hφ_eq 0
      rw [ofReal_zero, hψ0, frontierParam_of_mem_Icc w ⟨zero_le_one, le_rfl⟩] at this
      simpa using this
    have hφ1 : φ 1 = 0 := by
      have := hφ_eq 1
      rw [ofReal_one, hψ1, frontierParam_of_mem_Icc w ⟨le_rfl, zero_le_one⟩] at this
      simpa using this
    have hψ_Ioi : ψ '' Ioi 1 = Iio 0 := by
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ => by subst hxy; simpa only [mem_Iio, hψ1] using hanti hx,
        fun hy => ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩⟩
      by_contra hle; simp only [mem_Ioi, not_lt] at hle
      have hle' := hanti.antitone hle; rw [ψ.apply_symm_apply, hψ1] at hle'
      linarith [mem_Iio.mp hy]
    have hψ_Iio : ψ '' Iio 0 = Ioi 1 := by
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ => by subst hxy; simpa only [mem_Ioi, hψ0] using hanti hx,
        fun hy => ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩⟩
      by_contra hle; simp only [mem_Iio, not_lt] at hle
      have hle' := hanti.antitone hle; rw [ψ.apply_symm_apply, hψ0] at hle'
      linarith [mem_Ioi.mp hy]
    have hleft : (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 = leftWall \ {0} := by
      have himg : (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 = frontierParam w '' (ψ '' Ioi 1) := by
        rw [image_image]; exact image_congr fun x _ => hφ_eq x
      rw [himg, hψ_Ioi]
      ext z; simp only [mem_image, mem_Iio, Set.mem_sdiff, mem_leftWall_iff, mem_singleton_iff]
      refine ⟨fun ⟨y, hy, hzy⟩ => ?_, fun ⟨⟨hzre, hzim⟩, hzne⟩ => ?_⟩
      · subst hzy; rw [frontierParam_of_nonpos w hy.le]
        refine ⟨by simp [hy.le], fun hz0 => hy.ne ?_⟩
        simpa using congrArg Complex.im hz0
      · refine ⟨z.im, lt_of_le_of_ne hzim fun h0 => hzne (Complex.ext hzre h0), ?_⟩
        rw [frontierParam_of_nonpos w hzim]; exact Complex.ext (by simp [hzre]) (by simp)
    have hright : (fun x : ℝ => φ (x : ℂ)) '' Iio 0 = rightWall \ {1} := by
      have himg : (fun x : ℝ => φ (x : ℂ)) '' Iio 0 = frontierParam w '' (ψ '' Iio 0) := by
        rw [image_image]; exact image_congr fun x _ => hφ_eq x
      rw [himg, hψ_Iio]
      ext z; simp only [mem_image, mem_Ioi, Set.mem_sdiff, mem_rightWall_iff, mem_singleton_iff]
      refine ⟨fun ⟨y, hy, hzy⟩ => ?_, fun ⟨⟨hzre, hzim⟩, hzne⟩ => ?_⟩
      · subst hzy; rw [frontierParam_of_one_le w hy.le]
        refine ⟨by simp [sub_nonpos.mpr hy.le], fun hz1 => ?_⟩
        have him := congrArg Complex.im hz1
        simp only [add_im, one_im, mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_add] at him
        linarith
      · refine ⟨1 - z.im, ?_, ?_⟩
        · by_contra! hle
          have h0 : z.im = 0 := le_antisymm hzim (by linarith)
          exact hzne (Complex.ext (by simpa using hzre) (by simpa using h0))
        · rw [frontierParam_of_one_le w (by linarith)]
          exact Complex.ext (by simp [hzre]) (by simp)
    exact ⟨hφ0, hφ1, hleft, hright⟩

/-- Uniqueness of `IsStripConformalMap` on the closed upper half-plane, via Schwarz reflection
and `Differentiable.exists_eq_mul_add_of_injective`. -/
theorem eqOn_of_isStripConformalMap {w : BridgeWalk} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsStripConformalMap w φ₁) (h₂ : IsStripConformalMap w φ₂) :
    EqOn φ₁ φ₂ {z : ℂ | 0 ≤ z.im} := by
  let hs : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  let E₂ : {z : ℂ | 0 ≤ z.im} ≃ₜ closure (stripDomain w) :=
    homeomorphOfClosedProperBijOn hs h₂.continuousOn h₂.bijOn_im_nonneg h₂.tendsto_cobounded
  let ψ : ℂ → ℂ := invFunOn φ₂ {z : ℂ | 0 ≤ z.im}
  have hψ_eq {u : ℂ} (hu : 0 ≤ u.im) : ψ (φ₂ u) = u :=
    h₂.bijOn_im_nonneg.injOn
      (invFunOn_mem (h₂.bijOn_im_nonneg.surjOn (h₂.bijOn_im_nonneg.mapsTo hu))) hu
      (invFunOn_eq (h₂.bijOn_im_nonneg.surjOn (h₂.bijOn_im_nonneg.mapsTo hu)))
  have hφ₂ψ {y : ℂ} (hy : y ∈ closure (stripDomain w)) : φ₂ (ψ y) = y :=
    invFunOn_eq (h₂.bijOn_im_nonneg.surjOn hy)
  have hψ_cont : ContinuousOn ψ (closure (stripDomain w)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (closure (stripDomain w)).domRestrict ψ = fun y => (E₂.symm y : ℂ) := by
      ext y
      exact h₂.bijOn_im_nonneg.injOn (invFunOn_mem (h₂.bijOn_im_nonneg.surjOn y.2))
        (E₂.symm y).2 ((hφ₂ψ y.2).trans (congrArg Subtype.val (E₂.apply_symm_apply y)).symm)
    rw [hfun]; exact continuous_subtype_val.comp E₂.symm.continuous
  have hψ_diff : DifferentiableOn ℂ ψ (stripDomain w) := by
    have hinv := h₂.differentiableOn.invFunOn isOpen_upperHalfPlaneSet
      h₂.bijOn_upperHalfPlaneSet.injOn
    rw [h₂.bijOn_upperHalfPlaneSet.image_eq] at hinv
    refine hinv.congr fun y hy => ?_
    have hy_ex := h₂.bijOn_upperHalfPlaneSet.surjOn hy
    have hy_im : 0 < (invFunOn φ₂ upperHalfPlaneSet y).im := by
      simpa [upperHalfPlaneSet] using invFunOn_mem hy_ex
    exact h₂.bijOn_im_nonneg.injOn
      (invFunOn_mem (h₂.bijOn_im_nonneg.surjOn (subset_closure hy))) hy_im.le
      ((hφ₂ψ (subset_closure hy)).trans (invFunOn_eq hy_ex).symm)
  let h : ℂ → ℂ := ψ ∘ φ₁
  have hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im} :=
    hψ_cont.comp h₁.continuousOn h₁.bijOn_im_nonneg.mapsTo
  have hh_diff : DifferentiableOn ℂ h upperHalfPlaneSet :=
    hψ_diff.comp h₁.differentiableOn h₁.bijOn_upperHalfPlaneSet.mapsTo
  have hh_bij_cl : BijOn h {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} := by
    refine ⟨fun z hz => invFunOn_mem (h₂.bijOn_im_nonneg.surjOn (h₁.bijOn_im_nonneg.mapsTo hz)),
      fun z₁ hz₁ z₂ hz₂ hz => h₁.bijOn_im_nonneg.injOn hz₁ hz₂ ?_, fun u hu => ?_⟩
    · exact (hφ₂ψ (h₁.bijOn_im_nonneg.mapsTo hz₁)).symm.trans
        ((congrArg φ₂ hz).trans (hφ₂ψ (h₁.bijOn_im_nonneg.mapsTo hz₂)))
    · obtain ⟨z, hz, hzw⟩ := h₁.bijOn_im_nonneg.surjOn (h₂.bijOn_im_nonneg.mapsTo hu)
      exact ⟨z, hz, by change ψ (φ₁ z) = u; rw [hzw, hψ_eq hu]⟩
  have hh_H : MapsTo h upperHalfPlaneSet upperHalfPlaneSet := fun z hz => by
    obtain ⟨u, hu, hu_eq⟩ :=
      h₂.bijOn_upperHalfPlaneSet.surjOn (h₁.bijOn_upperHalfPlaneSet.mapsTo hz)
    change ψ (φ₁ z) ∈ upperHalfPlaneSet; rwa [← hu_eq, hψ_eq (le_of_lt hu)]
  have hh_real : ∀ z : ℂ, z.im = 0 → (h z).im = 0 := fun z hz => by
    obtain ⟨u, hu, hu_eq⟩ := h₂.bijOn_im_eq_zero.surjOn (h₁.bijOn_im_eq_zero.mapsTo hz)
    have hu0 : u.im = 0 := hu
    change (ψ (φ₁ z)).im = 0; rw [← hu_eq, hψ_eq hu0.ge]; exact hu0
  let H := TauCeti.schwarzReflection h
  have hH_diff : Differentiable ℂ H := by
    rw [← differentiableOn_univ]
    exact TauCeti.differentiableOn_schwarzReflection_of_symmetric isOpen_univ (mapsTo_univ _ _)
      (by simpa only [univ_inter] using hh_cont) (by simpa only [univ_inter] using hh_diff)
      fun z _ => hh_real z
  have hH_inj : Injective H := by
    intro z₁ z₂ hz
    dsimp only [H] at hz
    rcases le_or_gt 0 z₁.im with h1 | h1 <;> rcases le_or_gt 0 z₂.im with h2 | h2
    · rw [TauCeti.schwarzReflection_of_im_nonneg h1,
        TauCeti.schwarzReflection_of_im_nonneg h2] at hz
      exact hh_bij_cl.injOn h1 h2 hz
    · rw [TauCeti.schwarzReflection_of_im_nonneg h1,
        TauCeti.schwarzReflection_of_im_neg h2] at hz
      have him1 : 0 ≤ (h z₁).im := hh_bij_cl.mapsTo h1
      have him2 : ((starRingEnd ℂ) (h ((starRingEnd ℂ) z₂))).im < 0 := by
        simpa using hh_H (by simpa [upperHalfPlaneSet] using h2)
      linarith [congrArg Complex.im hz]
    · rw [TauCeti.schwarzReflection_of_im_neg h1,
        TauCeti.schwarzReflection_of_im_nonneg h2] at hz
      have him1 : ((starRingEnd ℂ) (h ((starRingEnd ℂ) z₁))).im < 0 := by
        simpa using hh_H (by simpa [upperHalfPlaneSet] using h1)
      have him2 : 0 ≤ (h z₂).im := hh_bij_cl.mapsTo h2
      linarith [congrArg Complex.im hz]
    · rw [TauCeti.schwarzReflection_of_im_neg h1,
        TauCeti.schwarzReflection_of_im_neg h2] at hz
      exact (starRingEnd ℂ).injective (hh_bij_cl.injOn
        (by simpa using h1.le : 0 ≤ ((starRingEnd ℂ) z₁).im)
        (by simpa using h2.le : 0 ≤ ((starRingEnd ℂ) z₂).im) ((starRingEnd ℂ).injective hz))
  obtain ⟨a, b, _, hHab⟩ := hH_diff.exists_eq_mul_add_of_injective hH_inj
  have hb_im : b.im = 0 := by
    have hH0 := hHab 0; dsimp only [H] at hH0
    rw [TauCeti.schwarzReflection_of_im_nonneg (le_refl (0 : ℝ))] at hH0
    have him := congrArg Complex.im hH0
    simpa [hh_real 0 (by simp)] using him.symm
  have ha_im : a.im = 0 := by
    have h1 := hHab 1; dsimp only [H] at h1
    rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ (1 : ℂ).im)] at h1
    have him := congrArg Complex.im h1
    simp [hh_real 1 (by simp), hb_im] at him; exact him.symm
  have ha_pos : 0 < a.re := by
    have hI := hh_H (by simp [upperHalfPlaneSet] : Complex.I ∈ upperHalfPlaneSet)
    have hHI := hHab Complex.I; dsimp only [H] at hHI
    rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ Complex.I.im)] at hHI
    have him : (h Complex.I).im = a.re := by
      simpa [ha_im, hb_im] using congrArg Complex.im hHI
    rwa [← him]
  have hre_Icc : (fun x : ℝ => a.re * x + b.re) '' Icc 0 1 = Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, hu_eq⟩ := h₂.bijOn_topArc.surjOn (h₁.bijOn_topArc.mapsTo hx)
      have hhu : h (x : ℂ) = (u : ℂ) := by
        change ψ (φ₁ (x : ℂ)) = (u : ℂ); dsimp only at hu_eq; rw [← hu_eq, hψ_eq (by simp)]
      have hHx : H (x : ℂ) = a * (x : ℂ) + b := hHab (x : ℂ); dsimp only [H] at hHx
      rw [TauCeti.schwarzReflection_of_im_nonneg (by simp)] at hHx
      have hre := congrArg Complex.re (hhu.symm.trans hHx)
      simp only [ofReal_re, add_re, mul_re, ofReal_im, mul_zero, sub_zero] at hre
      dsimp only; rwa [← hre]
    · intro hy
      obtain ⟨u, hu, hu_eq⟩ := h₁.bijOn_topArc.surjOn (h₂.bijOn_topArc.mapsTo hy)
      refine ⟨u, hu, ?_⟩
      have hhu : h (u : ℂ) = (y : ℂ) := by
        change ψ (φ₁ (u : ℂ)) = (y : ℂ); dsimp only at hu_eq; rw [hu_eq, hψ_eq (by simp)]
      have hHu : TauCeti.schwarzReflection h (u : ℂ) = a * (u : ℂ) + b := hHab (u : ℂ)
      rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ ((u : ℝ) : ℂ).im)] at hHu
      simpa using (congrArg Complex.re (hhu.symm.trans hHu)).symm
  have himg_lin : (fun x : ℝ => a.re * x + b.re) '' Icc 0 1 =
      Icc (a.re * 0 + b.re) (a.re * 1 + b.re) :=
    (by fun_prop : Continuous fun x : ℝ => a.re * x + b.re).image_Icc_of_strictMono
      (fun _ _ h => by linarith [mul_lt_mul_of_pos_left h ha_pos])
  have hIcc_eq : Icc b.re (a.re + b.re) = Icc 0 1 := by
    simpa [mul_zero, zero_add, mul_one] using himg_lin.symm.trans hre_Icc
  have hb_re : b.re = 0 := le_antisymm
    (hIcc_eq ▸ ⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc b.re (a.re + b.re)).1
    (hIcc_eq ▸ ⟨le_rfl, by linarith⟩ : b.re ∈ Icc (0 : ℝ) 1).1
  have ha_re : a.re = 1 := by
    have h1 : (1 : ℝ) ∈ Icc b.re (a.re + b.re) := hIcc_eq ▸ ⟨zero_le_one, le_rfl⟩
    have h2 : a.re + b.re ∈ Icc (0 : ℝ) 1 := hIcc_eq ▸ ⟨by linarith, le_rfl⟩
    linarith [h1.2, h2.2]
  intro z hz
  have hHz_eq : TauCeti.schwarzReflection h z = a * z + b := hHab z
  have ha1 : a = 1 := Complex.ext ha_re ha_im
  have hb0 : b = 0 := Complex.ext hb_re hb_im
  rw [TauCeti.schwarzReflection_of_im_nonneg hz, ha1, hb0, one_mul, add_zero] at hHz_eq
  have h2 := hφ₂ψ (h₁.bijOn_im_nonneg.mapsTo hz)
  change φ₂ (h z) = φ₁ z at h2
  rw [hHz_eq] at h2; exact h2.symm

/-- Canonical lower-half-plane conformal map `φ⁻ : ℍ⁻ → 𝒰` sending `∞ ↦ ∞` and `[0, 1]`
bijectively onto `topArc w` (with `φ⁻ 0 = 0`, `φ⁻ 1 = 1`). -/
def IsLowerStripConformalMap (w : BridgeWalk) (φ : ℂ → ℂ) : Prop :=
  ContinuousOn φ {z : ℂ | z.im ≤ 0} ∧
    DifferentiableOn ℂ φ lowerHalfPlaneSet ∧
    BijOn φ lowerHalfPlaneSet (stripDomain w) ∧
    BijOn φ {z : ℂ | z.im ≤ 0} (closure (stripDomain w)) ∧
    BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) ∧
    BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) ∧
    Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ 0}) (cobounded ℂ)

theorem isLowerStripConformalMap_def (w : BridgeWalk) (φ : ℂ → ℂ) :
    IsLowerStripConformalMap w φ ↔
      ContinuousOn φ {z : ℂ | z.im ≤ 0} ∧
      DifferentiableOn ℂ φ lowerHalfPlaneSet ∧
      BijOn φ lowerHalfPlaneSet (stripDomain w) ∧
      BijOn φ {z : ℂ | z.im ≤ 0} (closure (stripDomain w)) ∧
      BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) ∧
      BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) ∧
      Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ 0}) (cobounded ℂ) := Iff.rfl

theorem IsLowerStripConformalMap.continuousOn {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : ContinuousOn φ {z : ℂ | z.im ≤ 0} := h.1

theorem IsLowerStripConformalMap.differentiableOn {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : DifferentiableOn ℂ φ lowerHalfPlaneSet := h.2.1

theorem IsLowerStripConformalMap.bijOn_lowerHalfPlaneSet {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : BijOn φ lowerHalfPlaneSet (stripDomain w) := h.2.2.1

theorem IsLowerStripConformalMap.bijOn_im_nonpos {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : BijOn φ {z : ℂ | z.im ≤ 0} (closure (stripDomain w)) :=
  h.2.2.2.1

theorem IsLowerStripConformalMap.bijOn_im_eq_zero {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : BijOn φ {z : ℂ | z.im = 0} (frontier (stripDomain w)) :=
  h.2.2.2.2.1

theorem IsLowerStripConformalMap.bijOn_topArc {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) : BijOn (fun x : ℝ => φ (x : ℂ)) (Icc 0 1) (topArc w) :=
  h.2.2.2.2.2.1

theorem IsLowerStripConformalMap.tendsto_cobounded {w : BridgeWalk} {φ : ℂ → ℂ}
    (h : IsLowerStripConformalMap w φ) :
    Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ 0}) (cobounded ℂ) := h.2.2.2.2.2.2

/-- `φ⁻` is a lower-half-plane strip conformal map iff `z ↦ φ⁻ (1 - z)` is an
upper-half-plane strip conformal map. -/
theorem isLowerStripConformalMap_iff_isStripConformalMap_one_sub
    (w : BridgeWalk) (φ : ℂ → ℂ) :
    IsLowerStripConformalMap w φ ↔ IsStripConformalMap w (fun z => φ (1 - z)) := by
  let S : ℂ → ℂ := fun z => 1 - z
  have hS_inj : Injective S := fun _ _ h => by simpa [S] using h
  have hS_im1 : BijOn S {z : ℂ | 0 ≤ z.im} {z : ℂ | z.im ≤ 0} :=
    ⟨fun _ hz => by simpa [S] using hz, hS_inj.injOn,
      fun z hz => ⟨1 - z, by simpa using hz, by simp [S]⟩⟩
  have hS_im2 : BijOn S {z : ℂ | z.im ≤ 0} {z : ℂ | 0 ≤ z.im} :=
    ⟨fun _ hz => by simpa [S] using hz, hS_inj.injOn,
      fun z hz => ⟨1 - z, by simpa using hz, by simp [S]⟩⟩
  have hS_H1 : BijOn S upperHalfPlaneSet lowerHalfPlaneSet :=
    ⟨fun _ hz => by simpa [S, upperHalfPlaneSet, lowerHalfPlaneSet] using hz,
      hS_inj.injOn, fun z hz => ⟨1 - z, by simpa [upperHalfPlaneSet, lowerHalfPlaneSet] using hz,
        by simp [S]⟩⟩
  have hS_H2 : BijOn S lowerHalfPlaneSet upperHalfPlaneSet :=
    ⟨fun _ hz => by simpa [S, upperHalfPlaneSet, lowerHalfPlaneSet] using hz,
      hS_inj.injOn, fun z hz => ⟨1 - z, by simpa [upperHalfPlaneSet, lowerHalfPlaneSet] using hz,
        by simp [S]⟩⟩
  have hS_R : BijOn S {z : ℂ | z.im = 0} {z : ℂ | z.im = 0} :=
    ⟨fun _ hz => by simpa [S] using hz, hS_inj.injOn,
      fun z hz => ⟨1 - z, by simpa using hz, by simp [S]⟩⟩
  have hS_Icc : BijOn (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) :=
    ⟨fun _ hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩, fun _ _ _ _ h => by linarith,
      fun x hx => ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩⟩
  have hS_cob : Tendsto S (cobounded ℂ) (cobounded ℂ) := by
    rw [show S = fun z => (-1 : ℂ) * z + 1 by ext z; simp [S]; ring]
    exact (tendsto_add_const_cobounded 1).comp (tendsto_mul_left_cobounded (by norm_num))
  have hS_inf₁ : Tendsto S (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ 0}) :=
    tendsto_inf.mpr ⟨hS_cob.mono_left inf_le_left, tendsto_principal.mpr
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hS_im1.mapsTo hz))⟩
  have hS_inf₂ : Tendsto S (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ 0})
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
    tendsto_inf.mpr ⟨hS_cob.mono_left inf_le_left, tendsto_principal.mpr
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hS_im2.mapsTo hz))⟩
  have hcomp_R : (fun x : ℝ => φ (1 - (x : ℂ))) =
      (fun x : ℝ => φ (x : ℂ)) ∘ (fun x : ℝ => 1 - x) := by ext x; simp
  have hcomp_L : (fun x : ℝ => φ (x : ℂ)) =
      (fun x : ℝ => φ (1 - (x : ℂ))) ∘ (fun x : ℝ => 1 - x) := by ext x; simp
  have hφ_eq : φ = (fun z => φ (1 - z)) ∘ S := by ext z; simp [S]
  rw [isLowerStripConformalMap_def, isStripConformalMap_def]
  refine ⟨fun ⟨hc, hd, hH, hcl, hR, hIcc, hinf⟩ =>
      ⟨hc.comp (by fun_prop) hS_im1.mapsTo, hd.comp (by fun_prop) hS_H1.mapsTo,
        hH.comp hS_H1, hcl.comp hS_im1, hR.comp hS_R,
        hcomp_R ▸ hIcc.comp hS_Icc, hinf.comp hS_inf₁⟩,
    fun ⟨hc, hd, hH, hcl, hR, hIcc, hinf⟩ => ?_⟩
  rw [hφ_eq]
  exact ⟨hc.comp (by fun_prop) hS_im2.mapsTo, hd.comp (by fun_prop) hS_H2.mapsTo,
    hH.comp hS_H2, hcl.comp hS_im2, hR.comp hS_R, by
      simpa only [← hφ_eq, hcomp_L] using hIcc.comp hS_Icc, hinf.comp hS_inf₂⟩

/-- Existence of the lower-half-plane strip conformal map `φ⁻ : ℍ⁻ → 𝒰`. -/
theorem exists_isLowerStripConformalMap (w : BridgeWalk) :
    ∃ φ, IsLowerStripConformalMap w φ := by
  obtain ⟨φ, hφ⟩ := exists_isStripConformalMap w
  exact ⟨fun z => φ (1 - z),
    (isLowerStripConformalMap_iff_isStripConformalMap_one_sub w _).mpr (by simpa using hφ)⟩

/-- Boundary endpoint identification (`φ⁻ 0 = 0`, `φ⁻ 1 = 1`) and half-ray images of
`IsLowerStripConformalMap`. -/
theorem IsLowerStripConformalMap.boundary_endpoints {w : BridgeWalk} {φ : ℂ → ℂ}
    (hφ : IsLowerStripConformalMap w φ) :
    φ 0 = 0 ∧ φ 1 = 1 ∧
      (fun x : ℝ => φ (x : ℂ)) '' Iio 0 = leftWall \ {0} ∧
      (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 = rightWall \ {1} := by
  have h := ((isLowerStripConformalMap_iff_isStripConformalMap_one_sub w φ).mp
    hφ).boundary_endpoints
  have hIio : (fun x : ℝ => φ (x : ℂ)) '' Iio 0 =
      (fun x : ℝ => φ (1 - (x : ℂ))) '' Ioi 1 := by
    ext z; simp only [mem_image, mem_Iio, mem_Ioi]
    exact ⟨fun ⟨x, hx, hx'⟩ => ⟨1 - x, by linarith, by simp [hx']⟩,
      fun ⟨x, hx, hx'⟩ => ⟨1 - x, by linarith, by simp [hx']⟩⟩
  have hIoi : (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 =
      (fun x : ℝ => φ (1 - (x : ℂ))) '' Iio 0 := by
    ext z; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨x, hx, hx'⟩ => ⟨1 - x, by linarith, by simp [hx']⟩,
      fun ⟨x, hx, hx'⟩ => ⟨1 - x, by linarith, by simp [hx']⟩⟩
  exact ⟨by simpa using h.2.1, by simpa using h.1, hIio ▸ h.2.2.1, hIoi ▸ h.2.2.2⟩

/-- Uniqueness of `IsLowerStripConformalMap` on the closed lower half-plane. -/
theorem eqOn_of_isLowerStripConformalMap {w : BridgeWalk} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsLowerStripConformalMap w φ₁) (h₂ : IsLowerStripConformalMap w φ₂) :
    EqOn φ₁ φ₂ {z : ℂ | z.im ≤ 0} := fun z hz => by
  have heq := eqOn_of_isStripConformalMap
    ((isLowerStripConformalMap_iff_isStripConformalMap_one_sub w φ₁).mp h₁)
    ((isLowerStripConformalMap_iff_isStripConformalMap_one_sub w φ₂).mp h₂)
  simpa using heq (by simpa using hz : 0 ≤ (1 - z).im)

end Papers.arxiv_2312_17705
