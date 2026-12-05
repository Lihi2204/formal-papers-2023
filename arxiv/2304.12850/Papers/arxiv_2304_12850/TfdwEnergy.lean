module

/- Copyright 2026 Google LLC (Apache-2.0).
   Licensed under the Apache License, Version 2.0 (see LICENSE).

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Liu, Jun Wang, Kun Wang, Wen Yang,
   "Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on
   lattice graph", arXiv:2304.12850, https://arxiv.org/abs/2304.12850, DOI:
   https://doi.org/10.1016/j.jde.2025.113360. The source paper is dedicated to the public
   domain under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). This Lean 4
   formalization is licensed under Apache-2.0; no endorsement by the original authors is
   implied. See Papers/arxiv-2304.12850/README.md.
-/

public import Papers.arxiv_2304_12850.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete Thomas-Fermi-Dirac-von Weizsäcker (TFDW) Energy Functional

Local TFDW potential $F(s) = s^{5/3} - s^{4/3}$, discrete Coulomb interaction $D(f, g)$, TFDW
energy $E(\varphi)$, mass-constrained infimum $I_m$, and minimizer predicate on $\mathbb{Z}^3$,
together with the exact global minimum of $F$ at $s = (4/5)^3$, $\ell^p$ summability for
$p \ge 2$, diamagnetic contraction $E(|\varphi|) \le E(\varphi)$, and coercive energy lower bound.

## Main declarations

- `Papers.«arxiv-2304.12850».tfdwPot`, `Papers.«arxiv-2304.12850».tfdwPot_min_le`,
  `Papers.«arxiv-2304.12850».tfdwPot_min_lt`,
  `Papers.«arxiv-2304.12850».neg_quarter_mul_le_tfdwPot`:
  local potential $F(s) = s^{5/3} - s^{4/3}$, its unique global minimum at $s = (4/5)^3$, and
  linear lower bound $-\frac{1}{4}s \le F(s)$ on $[0, \infty)$.
- `Papers.«arxiv-2304.12850».tfdwCoulomb`, `Papers.«arxiv-2304.12850».tfdwEnergy`,
  `Papers.«arxiv-2304.12850».tfdwInf`, `Papers.«arxiv-2304.12850».IsTfdwMinimizer`,
  `Papers.«arxiv-2304.12850».tfdwInf_eq_sInf_memLatticeH1`,
  `Papers.«arxiv-2304.12850».tfdwEnergy_abs_le`,
  `Papers.«arxiv-2304.12850».neg_quarter_mul_le_tfdwEnergy`:
  discrete Coulomb interaction, TFDW energy, mass-constrained infimum over $H^1(\mathbb{Z}^3)$ /
  $\ell^2(\mathbb{Z}^3)$, minimizer predicate, diamagnetic inequality, and coercive lower bound.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - `\label{a-1}`, `\label{a-5}`, `\label{a-6}`, Section 3 (lines 595–600):
    `Papers.«arxiv-2304.12850».tfdwPot`, `Papers.«arxiv-2304.12850».tfdwCoulomb`,
    `Papers.«arxiv-2304.12850».tfdwEnergy`, `Papers.«arxiv-2304.12850».tfdwInf`,
    `Papers.«arxiv-2304.12850».tfdwInf_eq_sInf_memLatticeH1`,
    `Papers.«arxiv-2304.12850».IsTfdwMinimizer`
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid SimpleGraph

section TfdwEnergyFunctional

/-- The local TFDW potential $F(s) = s^{5/3} - s^{4/3}$ on $\mathbb{R}$. -/
noncomputable def tfdwPot (s : ℝ) : ℝ :=
  s ^ (5 / 3 : ℝ) - s ^ (4 / 3 : ℝ)

lemma tfdwPot_def (s : ℝ) : tfdwPot s = s ^ (5 / 3 : ℝ) - s ^ (4 / 3 : ℝ) := rfl

@[simp, grind =]
lemma tfdwPot_zero : tfdwPot 0 = 0 := by
  rw [tfdwPot_def, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), sub_self]

@[simp, grind =]
lemma tfdwPot_one : tfdwPot 1 = 0 := by simp [tfdwPot_def]

private lemma rpow_natCast_div_three {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    s ^ ((k : ℝ) / 3) = (s ^ (1 / 3 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; congr 1; ring

private lemma rpow_one_third_cube {s : ℝ} (hs : 0 ≤ s) :
    (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
  have h := rpow_natCast_div_three hs 3
  norm_num at h
  exact h.symm

/-- Exact square-completion identity: $F(s) + \frac{1}{4} s = s (s^{1/3} - \frac{1}{2})^2$
for $s \ge 0$. -/
lemma tfdwPot_add_quarter_eq {s : ℝ} (hs : 0 ≤ s) :
    tfdwPot s + (1 / 4 : ℝ) * s = s * (s ^ (1 / 3 : ℝ) - 1 / 2) ^ 2 := by
  set t : ℝ := s ^ (1 / 3 : ℝ)
  have h5 : s ^ (5 / 3 : ℝ) = t ^ 5 := by simpa [t] using rpow_natCast_div_three hs 5
  have h4 : s ^ (4 / 3 : ℝ) = t ^ 4 := by simpa [t] using rpow_natCast_div_three hs 4
  have h3 : t ^ 3 = s := rpow_one_third_cube hs
  rw [tfdwPot_def, h5, h4, ← h3]; ring

/-- Global linear lower bound: $-\frac{1}{4} s \le F(s)$ for all $s \ge 0$. -/
lemma neg_quarter_mul_le_tfdwPot {s : ℝ} (hs : 0 ≤ s) : -(1 / 4 : ℝ) * s ≤ tfdwPot s := by
  have h := tfdwPot_add_quarter_eq hs
  have hnn : 0 ≤ s * (s ^ (1 / 3 : ℝ) - 1 / 2) ^ 2 := mul_nonneg hs (sq_nonneg _)
  linarith

/-- Nonpositivity of `tfdwPot` on $[0, 1]$: $F(s) \le 0$ for $0 \le s \le 1$. -/
lemma tfdwPot_nonpos_of_le_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : tfdwPot s ≤ 0 := by
  have h5 : s ^ (5 / 3 : ℝ) = (s ^ (1 / 3 : ℝ)) ^ 5 := by
    simpa using rpow_natCast_div_three hs 5
  have h4 : s ^ (4 / 3 : ℝ) = (s ^ (1 / 3 : ℝ)) ^ 4 := by
    simpa using rpow_natCast_div_three hs 4
  have ht1 : s ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hs hs1 (by norm_num)
  have htnn : 0 ≤ (s ^ (1 / 3 : ℝ)) ^ 4 := by positivity
  rw [tfdwPot_def, h5, h4]; nlinarith

/-- Value of `tfdwPot` at its unique minimizer $s = (4/5)^3$. -/
lemma tfdwPot_min_val : tfdwPot ((4 / 5 : ℝ) ^ 3) = -(256 / 3125 : ℝ) := by
  have h5 : ((4 / 5 : ℝ) ^ 3) ^ (5 / 3 : ℝ) = (4 / 5 : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast (4 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : ((4 / 5 : ℝ) ^ 3) ^ (4 / 3 : ℝ) = (4 / 5 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (4 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [tfdwPot_def, h5, h4]; norm_num

/-- Global minimum of `tfdwPot` on $[0, \infty)$: $F((4/5)^3) \le F(s)$. -/
theorem tfdwPot_min_le {s : ℝ} (hs : 0 ≤ s) : tfdwPot ((4 / 5 : ℝ) ^ 3) ≤ tfdwPot s := by
  set t : ℝ := s ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hs _
  have h5 : s ^ (5 / 3 : ℝ) = t ^ 5 := by simpa [t] using rpow_natCast_div_three hs 5
  have h4 : s ^ (4 / 3 : ℝ) = t ^ 4 := by simpa [t] using rpow_natCast_div_three hs 4
  have hfact : t ^ 5 - t ^ 4 + 256 / 3125 =
      (t - 4 / 5) ^ 2 * (t ^ 3 + (3 / 5) * t ^ 2 + (8 / 25) * t + 16 / 125) := by ring
  have hnn : 0 ≤ (t - 4 / 5) ^ 2 * (t ^ 3 + (3 / 5) * t ^ 2 + (8 / 25) * t + 16 / 125) := by
    positivity
  rw [tfdwPot_min_val, tfdwPot_def, h5, h4]; linarith

/-- Strict uniqueness of the global minimum of `tfdwPot` on $[0, \infty)$. -/
theorem tfdwPot_min_lt {s : ℝ} (hs : 0 ≤ s) (hne : s ≠ (4 / 5 : ℝ) ^ 3) :
    tfdwPot ((4 / 5 : ℝ) ^ 3) < tfdwPot s := by
  set t : ℝ := s ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hs _
  have htne : t ≠ 4 / 5 := fun h ↦ hne (by rw [← rpow_one_third_cube hs]; exact congrArg (· ^ 3) h)
  have h5 : s ^ (5 / 3 : ℝ) = t ^ 5 := by simpa [t] using rpow_natCast_div_three hs 5
  have h4 : s ^ (4 / 3 : ℝ) = t ^ 4 := by simpa [t] using rpow_natCast_div_three hs 4
  have hfact : t ^ 5 - t ^ 4 + 256 / 3125 =
      (t - 4 / 5) ^ 2 * (t ^ 3 + (3 / 5) * t ^ 2 + (8 / 25) * t + 16 / 125) := by ring
  have hpos : 0 < (t - 4 / 5) ^ 2 * (t ^ 3 + (3 / 5) * t ^ 2 + (8 / 25) * t + 16 / 125) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (by positivity)
  rw [tfdwPot_min_val, tfdwPot_def, h5, h4]; linarith

lemma tfdwPot_sq_eq (t : ℝ) : tfdwPot (t ^ 2) = |t| ^ (10 / 3 : ℝ) - |t| ^ (8 / 3 : ℝ) := by
  have hsq : t ^ 2 = |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
  rw [tfdwPot_def, hsq, ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul (abs_nonneg t)]
  norm_num

/-- Discrete $\ell^2 \hookrightarrow \ell^p$ summability for $p \ge 2$ on $\mathbb{Z}^3$. -/
theorem summable_abs_rpow_of_memLatticeL2 {φ : (Fin 3 → ℤ) → ℝ} {p : ℝ}
    (hφ : MemLatticeL2 φ) (hp : 2 ≤ p) :
    Summable (fun y : Fin 3 → ℤ ↦ |φ y| ^ p) := by
  set S : ℝ := latticeL2Sq φ
  refine Summable.of_nonneg_of_le (fun y ↦ Real.rpow_nonneg (abs_nonneg _) p) (fun y ↦ ?_)
    (hφ.mul_left (S ^ (p / 2 - 1)))
  have hpow : |φ y| ^ p = ((φ y) ^ 2) ^ (p / 2) := by
    rw [← sq_abs (φ y), ← Real.rpow_two |φ y|, ← Real.rpow_mul (abs_nonneg (φ y))]
    congr 1; ring
  have hsplit : ((φ y) ^ 2) ^ (p / 2) = (φ y) ^ 2 * ((φ y) ^ 2) ^ (p / 2 - 1) := by
    conv_lhs => rw [show p / 2 = 1 + (p / 2 - 1) by ring]
    rw [Real.rpow_add' (sq_nonneg (φ y)) (by linarith), Real.rpow_one]
  rw [hpow, hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sq_nonneg _) (sq_le_latticeL2Sq hφ y) (by linarith)) (sq_nonneg _)

lemma summable_abs_rpow_ten_thirds_of_memLatticeL2 {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    Summable (fun y : Fin 3 → ℤ ↦ |φ y| ^ (10 / 3 : ℝ)) :=
  summable_abs_rpow_of_memLatticeL2 hφ (by norm_num)

lemma summable_abs_rpow_eight_thirds_of_memLatticeL2 {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    Summable (fun y : Fin 3 → ℤ ↦ |φ y| ^ (8 / 3 : ℝ)) :=
  summable_abs_rpow_of_memLatticeL2 hφ (by norm_num)

/-- Summability of the local TFDW potential density $y \mapsto F(\varphi(y)^2)$ for
$\varphi \in \ell^2(\mathbb{Z}^3)$. -/
theorem summable_tfdwPot_sq_of_memLatticeL2 {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    Summable (fun y : Fin 3 → ℤ ↦ tfdwPot ((φ y) ^ 2)) := by
  simp_rw [tfdwPot_sq_eq]
  exact (summable_abs_rpow_ten_thirds_of_memLatticeL2 hφ).sub
    (summable_abs_rpow_eight_thirds_of_memLatticeL2 hφ)

lemma tsum_tfdwPot_sq_eq_sub {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    (∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2)) =
      (∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ)) - ∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) := by
  simp_rw [tfdwPot_sq_eq]
  exact Summable.tsum_sub (summable_abs_rpow_ten_thirds_of_memLatticeL2 hφ)
    (summable_abs_rpow_eight_thirds_of_memLatticeL2 hφ)

/-- The nonlocal discrete Coulomb interaction
$D(f, g) = \sum_{x \ne y \in \mathbb{Z}^3} \frac{f(x)^2 g(y)^2}{\|x - y\|_1}$. -/
noncomputable def tfdwCoulomb (f g : (Fin 3 → ℤ) → ℝ) : ℝ :=
  ∑' z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
    if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)

lemma tfdwCoulomb_def (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb f g =
      ∑' z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ) := rfl

private lemma summable_prod_sq_of_memLatticeL2 {f g : (Fin 3 → ℤ) → ℝ}
    (hf : MemLatticeL2 f) (hg : MemLatticeL2 g) :
    Summable (fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦ (f z.1) ^ 2 * (g z.2) ^ 2) := by
  have h0 : (0 : (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℝ) ≤ fun z ↦ (f z.1) ^ 2 * (g z.2) ^ 2 :=
    fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (summable_prod_of_nonneg h0).mpr ⟨fun x ↦ ?_, ?_⟩
  · dsimp only
    exact hg.mul_left ((f x) ^ 2)
  · dsimp only
    simp_rw [tsum_mul_left]
    exact hf.mul_right _

private lemma tfdwCoulomb_term_nonneg (f g : (Fin 3 → ℤ) → ℝ)
    (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    0 ≤ (if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) := by
  split_ifs <;> positivity

private lemma tfdwCoulomb_term_le_mul (f g : (Fin 3 → ℤ) → ℝ)
    (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    (if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) ≤
      (f z.1) ^ 2 * (g z.2) ^ 2 := by
  split_ifs with h
  · positivity
  · have h1 : (1 : ℝ) ≤ (intL1Dist z.1 z.2 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt intL1Dist_eq_zero_iff.mp h)
    exact div_le_self (by positivity) h1

/-- Summability of the discrete Coulomb summand on $\mathbb{Z}^3 \times \mathbb{Z}^3$ for
$f, g \in \ell^2(\mathbb{Z}^3)$. -/
theorem summable_tfdwCoulomb_of_memLatticeL2 {f g : (Fin 3 → ℤ) → ℝ}
    (hf : MemLatticeL2 f) (hg : MemLatticeL2 g) :
    Summable (fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) :=
  Summable.of_nonneg_of_le (tfdwCoulomb_term_nonneg f g) (tfdwCoulomb_term_le_mul f g)
    (summable_prod_sq_of_memLatticeL2 hf hg)

lemma tfdwCoulomb_nonneg (f g : (Fin 3 → ℤ) → ℝ) : 0 ≤ tfdwCoulomb f g :=
  tsum_nonneg (tfdwCoulomb_term_nonneg f g)

lemma tfdwCoulomb_comm (f g : (Fin 3 → ℤ) → ℝ) : tfdwCoulomb f g = tfdwCoulomb g f := by
  rw [tfdwCoulomb_def, tfdwCoulomb_def, ← (Equiv.prodComm (Fin 3 → ℤ) (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun z ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h : z.1 = z.2
  · simp [h]
  · simp only [h, Ne.symm h, ↓reduceIte, intL1Dist_comm z.2 z.1, mul_comm]

@[simp, grind =]
lemma tfdwCoulomb_zero_left (g : (Fin 3 → ℤ) → ℝ) : tfdwCoulomb 0 g = 0 := by
  simp [tfdwCoulomb_def]

@[simp, grind =]
lemma tfdwCoulomb_zero_right (f : (Fin 3 → ℤ) → ℝ) : tfdwCoulomb f 0 = 0 := by
  simp [tfdwCoulomb_def]

/-- Product bound: $D(f, g) \le \|f\|_{\ell^2}^2 \|g\|_{\ell^2}^2$. -/
lemma tfdwCoulomb_le_mul {f g : (Fin 3 → ℤ) → ℝ} (hf : MemLatticeL2 f) (hg : MemLatticeL2 g) :
    tfdwCoulomb f g ≤ latticeL2Sq f * latticeL2Sq g := by
  have hprod := summable_prod_sq_of_memLatticeL2 hf hg
  rw [latticeL2Sq_def, latticeL2Sq_def, hf.tsum_mul_tsum hg hprod]
  exact Summable.tsum_le_tsum (tfdwCoulomb_term_le_mul f g)
    (summable_tfdwCoulomb_of_memLatticeL2 hf hg) hprod

@[simp]
lemma tfdwCoulomb_abs_left (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb (fun x ↦ |f x|) g = tfdwCoulomb f g := by simp [tfdwCoulomb_def]

@[simp]
lemma tfdwCoulomb_abs_right (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb f (fun x ↦ |g x|) = tfdwCoulomb f g := by simp [tfdwCoulomb_def]

lemma tfdwCoulomb_abs (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb (fun x ↦ |f x|) (fun x ↦ |g x|) = tfdwCoulomb f g := by simp

@[simp]
lemma tfdwCoulomb_neg_left (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb (fun x ↦ -f x) g = tfdwCoulomb f g := by simp [tfdwCoulomb_def]

@[simp]
lemma tfdwCoulomb_neg_right (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb f (fun x ↦ -g x) = tfdwCoulomb f g := by simp [tfdwCoulomb_def]

@[simp]
lemma tfdwCoulomb_translate (f g : (Fin 3 → ℤ) → ℝ) (t : Fin 3 → ℤ) :
    tfdwCoulomb (fun x ↦ f (x + t)) (fun x ↦ g (x + t)) = tfdwCoulomb f g := by
  rw [tfdwCoulomb_def, tfdwCoulomb_def]
  have heq := ((Equiv.addRight t).prodCongr (Equiv.addRight t)).tsum_eq
    (fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      if z.1 = z.2 then 0 else (f z.1) ^ 2 * (g z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ))
  refine (tsum_congr fun z ↦ ?_).trans heq
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight,
    add_left_inj, intL1Dist_add_right]

lemma tfdwCoulomb_smul (a b : ℝ) (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb (fun x ↦ a * f x) (fun x ↦ b * g x) = a ^ 2 * b ^ 2 * tfdwCoulomb f g := by
  rw [tfdwCoulomb_def, tfdwCoulomb_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by split_ifs <;> ring

lemma tfdwCoulomb_mono_of_abs_le {f₁ f₂ g₁ g₂ : (Fin 3 → ℤ) → ℝ}
    (hf₂ : MemLatticeL2 f₂) (hg₂ : MemLatticeL2 g₂)
    (hf : ∀ x : Fin 3 → ℤ, |f₁ x| ≤ |f₂ x|) (hg : ∀ x : Fin 3 → ℤ, |g₁ x| ≤ |g₂ x|) :
    tfdwCoulomb f₁ g₁ ≤ tfdwCoulomb f₂ g₂ := by
  rw [tfdwCoulomb_def, tfdwCoulomb_def]
  refine Summable.tsum_le_tsum (fun z ↦ ?_)
    (summable_tfdwCoulomb_of_memLatticeL2 (memLatticeL2_of_abs_le hf₂ hf)
      (memLatticeL2_of_abs_le hg₂ hg))
    (summable_tfdwCoulomb_of_memLatticeL2 hf₂ hg₂)
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (sq_le_sq.mpr (hf z.1)) (sq_le_sq.mpr (hg z.2)) (sq_nonneg _) (sq_nonneg _))
      (Nat.cast_nonneg _)

lemma tfdwCoulomb_single (x₀ : Fin 3 → ℤ) (a : ℝ) :
    tfdwCoulomb (fun x ↦ if x = x₀ then a else 0) (fun x ↦ if x = x₀ then a else 0) = 0 := by
  rw [tfdwCoulomb_def]
  have hz : ∀ z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
      (if z.1 = z.2 then 0 else
        (if z.1 = x₀ then a else 0) ^ 2 * (if z.2 = x₀ then a else 0) ^ 2 /
          (intL1Dist z.1 z.2 : ℝ)) = 0 := fun z ↦ by
    by_cases h12 : z.1 = z.2
    · simp [h12]
    · by_cases h1 : z.1 = x₀
      · simp [h12, show z.2 ≠ x₀ from fun h ↦ h12 (h1.trans h.symm)]
      · simp [h12, h1]
  rw [tsum_congr hz, tsum_zero]

/-- The discrete TFDW energy functional on $\mathbb{Z}^3$:
$E(\varphi) = \mathcal{E}(\varphi) + \sum_{y \in \mathbb{Z}^3} F(\varphi(y)^2) +
D(\varphi, \varphi)$. -/
noncomputable def tfdwEnergy (φ : (Fin 3 → ℤ) → ℝ) : ℝ :=
  latticeDirichletEnergy φ + (∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2)) + tfdwCoulomb φ φ

lemma tfdwEnergy_def (φ : (Fin 3 → ℤ) → ℝ) :
    tfdwEnergy φ =
      latticeDirichletEnergy φ + (∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2)) + tfdwCoulomb φ φ :=
  rfl

@[simp, grind =]
lemma tfdwEnergy_zero : tfdwEnergy 0 = 0 := by simp [tfdwEnergy_def]

@[simp]
lemma tfdwEnergy_neg (φ : (Fin 3 → ℤ) → ℝ) : tfdwEnergy (fun x ↦ -φ x) = tfdwEnergy φ := by
  simp [tfdwEnergy_def]

@[simp]
lemma tfdwEnergy_translate (φ : (Fin 3 → ℤ) → ℝ) (t : Fin 3 → ℤ) :
    tfdwEnergy (fun x ↦ φ (x + t)) = tfdwEnergy φ := by
  have hpot : (∑' y : Fin 3 → ℤ, tfdwPot ((φ (y + t)) ^ 2)) =
      ∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2) :=
    (Equiv.addRight t).tsum_eq (fun y ↦ tfdwPot ((φ y) ^ 2))
  rw [tfdwEnergy_def, tfdwEnergy_def, latticeDirichletEnergy_translate, tfdwCoulomb_translate,
    hpot]

/-- Replacing $\varphi \in \ell^2(\mathbb{Z}^3)$ by $|\varphi|$ does not increase `tfdwEnergy`. -/
theorem tfdwEnergy_abs_le {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    tfdwEnergy (fun x ↦ |φ x|) ≤ tfdwEnergy φ := by
  rw [tfdwEnergy_def, tfdwEnergy_def, tfdwCoulomb_abs]
  simp only [sq_abs]
  linarith [latticeDirichletEnergy_abs_le hφ]

/-- Coercive lower bound: $-\frac{1}{4} \|\varphi\|_{\ell^2}^2 \le E(\varphi)$ for
$\varphi \in \ell^2(\mathbb{Z}^3)$. -/
theorem neg_quarter_mul_le_tfdwEnergy {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    -(1 / 4 : ℝ) * latticeL2Sq φ ≤ tfdwEnergy φ := by
  have hpot : -(1 / 4 : ℝ) * latticeL2Sq φ ≤ ∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2) := by
    rw [latticeL2Sq_def, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun y ↦ neg_quarter_mul_le_tfdwPot (sq_nonneg (φ y)))
      (hφ.mul_left _) (summable_tfdwPot_sq_of_memLatticeL2 hφ)
  rw [tfdwEnergy_def]
  linarith [latticeDirichletEnergy_nonneg φ, tfdwCoulomb_nonneg φ φ]

/-- The mass-constrained TFDW infimum energy
$I_m = \inf \{ E(\varphi) \mid \varphi \in \ell^2(\mathbb{Z}^3),\; \|\varphi\|_{\ell^2}^2 = m \}$.
-/
noncomputable def tfdwInf (m : ℝ) : ℝ :=
  sInf (tfdwEnergy '' {φ : (Fin 3 → ℤ) → ℝ | MemLatticeL2 φ ∧ latticeL2Sq φ = m})

lemma tfdwInf_def (m : ℝ) :
    tfdwInf m =
      sInf (tfdwEnergy '' {φ : (Fin 3 → ℤ) → ℝ | MemLatticeL2 φ ∧ latticeL2Sq φ = m}) := rfl

/-- The infimum `tfdwInf m` over `MemLatticeL2` coincides with the infimum over `MemLatticeH1`. -/
theorem tfdwInf_eq_sInf_memLatticeH1 (m : ℝ) :
    tfdwInf m =
      sInf (tfdwEnergy '' {φ : (Fin 3 → ℤ) → ℝ | MemLatticeH1 φ ∧ latticeL2Sq φ = m}) := by
  simp only [tfdwInf_def, memLatticeH1_iff_memLatticeL2]

/-- Predicate stating that $\varphi$ attains the mass-$m$ TFDW infimum `tfdwInf`. -/
def IsTfdwMinimizer (m : ℝ) (φ : (Fin 3 → ℤ) → ℝ) : Prop :=
  MemLatticeL2 φ ∧ latticeL2Sq φ = m ∧ tfdwEnergy φ = tfdwInf m

lemma isTfdwMinimizer_iff {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ} :
    IsTfdwMinimizer m φ ↔ MemLatticeL2 φ ∧ latticeL2Sq φ = m ∧ tfdwEnergy φ = tfdwInf m :=
  Iff.rfl

lemma tfdwEnergy_image_nonempty {m : ℝ} (hm : 0 ≤ m) :
    (tfdwEnergy '' {φ : (Fin 3 → ℤ) → ℝ | MemLatticeL2 φ ∧ latticeL2Sq φ = m}).Nonempty :=
  ⟨_, ⟨fun x ↦ if x = 0 then Real.sqrt m else 0,
    ⟨memLatticeL2_single 0 (Real.sqrt m), by rw [latticeL2Sq_single, Real.sq_sqrt hm]⟩, rfl⟩⟩

lemma tfdwEnergy_image_bddBelow (m : ℝ) :
    BddBelow (tfdwEnergy '' {φ : (Fin 3 → ℤ) → ℝ | MemLatticeL2 φ ∧ latticeL2Sq φ = m}) :=
  ⟨-(1 / 4 : ℝ) * m, by rintro _ ⟨φ, ⟨hφ, rfl⟩, rfl⟩; exact neg_quarter_mul_le_tfdwEnergy hφ⟩

lemma tfdwInf_le_of_mem {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : MemLatticeL2 φ) (hm : latticeL2Sq φ = m) :
    tfdwInf m ≤ tfdwEnergy φ :=
  csInf_le (tfdwEnergy_image_bddBelow m) ⟨φ, ⟨hφ, hm⟩, rfl⟩

lemma neg_quarter_mul_le_tfdwInf {m : ℝ} (hm : 0 ≤ m) : -(1 / 4 : ℝ) * m ≤ tfdwInf m :=
  le_csInf (tfdwEnergy_image_nonempty hm) <| by
    rintro _ ⟨φ, ⟨hφ, rfl⟩, rfl⟩; exact neg_quarter_mul_le_tfdwEnergy hφ

lemma exists_tfdwEnergy_lt_add {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ φ : (Fin 3 → ℤ) → ℝ, MemLatticeL2 φ ∧ latticeL2Sq φ = m ∧
      tfdwEnergy φ < tfdwInf m + ε := by
  obtain ⟨_, ⟨φ, ⟨hφ, hL2⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (tfdwEnergy_image_nonempty hm) (lt_add_of_pos_right (tfdwInf m) hε)
  exact ⟨φ, hφ, hL2, hlt⟩

@[simp, grind =]
lemma tfdwInf_zero : tfdwInf 0 = 0 :=
  le_antisymm
    ((tfdwInf_le_of_mem memLatticeL2_zero latticeL2Sq_zero).trans_eq tfdwEnergy_zero)
    (by simpa using neg_quarter_mul_le_tfdwInf (m := 0) le_rfl)

end TfdwEnergyFunctional

end Papers.arxiv_2304_12850
