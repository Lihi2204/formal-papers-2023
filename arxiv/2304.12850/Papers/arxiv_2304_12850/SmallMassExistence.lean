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

public import Papers.arxiv_2304_12850.TentProfile

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Strict Subadditivity of $I_m$ and Existence of Small-Mass TFDW Minimizers

Proof of the strict mass-scaling inequality $I_m < (m / m_1) I_{m_1}$ ($0 < m_1 < m \le m_*$),
strict subadditivity $I_m < I_{m_1} + I_{m - m_1}$ ($0 < m_1 < m \le m_*$), attainment of the
$\ell^\infty(\mathbb{Z}^3)$ supremum for nonzero $\ell^2(\mathbb{Z}^3)$ profiles, and
existence of a minimizer for the discrete Thomas-Fermi-Dirac-von Weizsäcker variational problem
$I_m$ for all sufficiently small masses $0 \le m < m_0$.

## Main declarations

- `Papers.«arxiv-2304.12850».tfdwInf_lt_mul_of_lt`: strict mass-scaling inequality
  $I_m < \frac{m}{m_1} I_{m_1}$ for $0 < m_1 < m \le m_*$.
- `Papers.«arxiv-2304.12850».tfdwInf_lt_add`: strict subadditivity
  $I_m < I_{m_1} + I_{m - m_1}$ for $0 < m \le m_*$ and $0 < m_1 < m$.
- `Papers.«arxiv-2304.12850».exists_abs_eq_sup_of_memLatticeL2`: attainment of the global
  $\ell^\infty(\mathbb{Z}^3)$ maximum by every nonzero function in $\ell^2(\mathbb{Z}^3)$.
- `Papers.«arxiv-2304.12850».exists_isTfdwMinimizer_of_small_mass`: existence of a minimizer for
  `tfdwInf m` for all $0 \le m < m_0$.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - `\label{q-2}`: `Papers.«arxiv-2304.12850».tfdwInf_lt_mul_of_lt`
  - `\label{lemma5.1}`, `\label{q-1}`: `Papers.«arxiv-2304.12850».tfdwInf_lt_add`
  - `\label{theorem1-3}`, `\label{a-5}`:
    `Papers.«arxiv-2304.12850».exists_abs_eq_sup_of_memLatticeL2`,
    `Papers.«arxiv-2304.12850».exists_isTfdwMinimizer_of_small_mass`

## Formalization notes

- In `\label{lemma5.1}` (lines 629–635), the source bounds the term
  $(\theta - \theta^{4/3}) \sum_{y \in \mathbb{Z}^3} \varphi(y)^{8/3}$ from above using
  $\|\varphi\|_{\ell^2}^{8/3} = m^{4/3}$ even though $\theta - \theta^{4/3} < 0$ for $\theta > 1$,
  which reverses the direction of the $\ell^p$ inequality, and treats the smallness threshold as
  fixed for a single $\theta$ rather than uniform in $\theta = m / m_1 > 1$. In
  `Papers.«arxiv-2304.12850».tfdwInf_lt_mul_of_lt`, we instead use $I_{m_1} \le -c_0 m_1^{5/3}$
  for near-minimizers $\varphi$ to obtain the lower bound
  $\sum_y |\varphi(y)|^{8/3} \ge \frac{1}{2} c_0 m_1^{5/3}$, combine this with the discrete
  Gagliardo–Nirenberg and Hardy–Littlewood–Sobolev bounds to bound $\mathcal{E}(\varphi)$,
  $\sum_y |\varphi(y)|^{10/3}$, and $D(\varphi, \varphi)$ in terms of $m_1$, and factor
  $\theta^{5/3} - \theta$ and $\theta^2 - \theta$ by $\theta^{4/3} - \theta$ to obtain a
  threshold $m_* > 0$ uniform across all $0 < m_1 < m \le m_*$.
- In `\label{theorem1-3}` Step 1 (lines 683–704), the source claims
  $E(\varphi_n) \ge C m - m^{4/3}$ from the $H^1$–$\ell^2$ norm equivalence `\eqref{H-2}`
  (which controls $\|u\|_{\ell^2}^2 + \mathcal{E}(u)$, not $\mathcal{E}(u)$ alone, as tent
  profiles satisfy $\mathcal{E}(\psi_n) \to 0$) and asserts $E'(\varphi_n)\varphi_n = 0$ for an
  arbitrary minimizing sequence without applying Ekeland's variational principle or accounting for
  the mass-constraint Lagrange multiplier. In
  `Papers.«arxiv-2304.12850».exists_isTfdwMinimizer_of_small_mass`, we deduce non-vanishing
  directly from $I_m \le -c_0 m^{5/3} < 0$, which gives
  $\frac{1}{2} c_0 m^{5/3} \le \sum_y |\varphi_n(y)|^{8/3} \le
  m \|\varphi_n\|_{\ell^\infty}^{2/3}$ for large $n$.
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid Filter MeasureTheory SimpleGraph Topology

section SmallMassSubadditivityAndExistence

private lemma latticeDirichletEnergy_eq_sum_latticeAxisDiffL2Sq
    {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    latticeDirichletEnergy u = ∑ i : Fin 3, latticeAxisDiffL2Sq u i := by
  rw [latticeDirichletEnergy_eq_sum_axis hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [latticeAxisDiffL2Sq_def]

private lemma neg_tfdwEnergy_le_tsum_abs_rpow_eight_thirds
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    -tfdwEnergy φ ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) := by
  rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub hφ]
  have hdir := latticeDirichletEnergy_nonneg φ
  have hcoul := tfdwCoulomb_nonneg φ φ
  have h10 : 0 ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  linarith

private lemma latticeDirichletEnergy_le_tsum_abs_rpow_eight_thirds
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) (hE : tfdwEnergy φ ≤ 0) :
    latticeDirichletEnergy φ ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) := by
  rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub hφ] at hE
  have hcoul := tfdwCoulomb_nonneg φ φ
  have h10 : 0 ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  linarith

private lemma tsum_abs_rpow_le_rpow_latticeL2Sq {p : ℝ} (hp : 2 ≤ p)
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    ∑' y : Fin 3 → ℤ, |φ y| ^ p ≤ (latticeL2Sq φ) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  have hle := rpow_tsum_abs_rpow_le_sq hp (memLatticeL2_iff.mp hφ)
  have hnn : 0 ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ p :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hp_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hp_pos.le
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    ← latticeL2Sq_def, ← Real.rpow_mul (latticeL2Sq_nonneg φ), one_div_mul_eq_div] at hp_rpow
  exact hp_rpow

private lemma tfdwCoulomb_le_of_hls {Ch : ℝ}
    (hHLS : ∀ f g : (Fin 3 → ℤ) → ℝ,
      Summable (fun x ↦ |f x| ^ (6 / 5 : ℝ)) → Summable (fun x ↦ |g x| ^ (6 / 5 : ℝ)) →
      |discreteL1RieszSum (N := 3) 2 f g| ≤
        Ch * (∑' x, |f x| ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) *
          (∑' x, |g x| ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)))
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    tfdwCoulomb φ φ ≤ Ch * (∑' x : Fin 3 → ℤ, |φ x| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  have h12 : Summable (fun x : Fin 3 → ℤ ↦ |φ x| ^ (12 / 5 : ℝ)) :=
    summable_abs_rpow_of_memLatticeL2 hφ (by norm_num)
  have heq_pt : ∀ x : Fin 3 → ℤ, |(φ x) ^ 2| ^ (6 / 5 : ℝ) = |φ x| ^ (12 / 5 : ℝ) := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg (φ x)), ← sq_abs (φ x),
      ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hf : Summable (fun x : Fin 3 → ℤ ↦ |(φ x) ^ 2| ^ (6 / 5 : ℝ)) :=
    h12.congr fun x ↦ (heq_pt x).symm
  have hbd := hHLS (fun x ↦ (φ x) ^ 2) (fun x ↦ (φ x) ^ 2) hf hf
  rw [← tfdwCoulomb_eq_discreteL1RieszSum, abs_of_nonneg (tfdwCoulomb_nonneg φ φ),
    tsum_congr heq_pt] at hbd
  set S : ℝ := ∑' x : Fin 3 → ℤ, |φ x| ^ (12 / 5 : ℝ)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hexp_mul : S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ)) = S ^ (5 / 3 : ℝ) := by
    rcases hS.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    · rw [← Real.rpow_add hpos]
      congr 1; norm_num
  calc
    tfdwCoulomb φ φ ≤ Ch * S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ)) := hbd
    _ = Ch * (S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ))) := by ring
    _ = Ch * S ^ (5 / 3 : ℝ) := by rw [hexp_mul]

private lemma tfdwEnergy_gns_bounds_of_nonpos {m₁ : ℝ} (hm₁ : 0 < m₁)
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) (hφm : latticeL2Sq φ = m₁)
    (hE : tfdwEnergy φ ≤ 0) :
    (∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ)) ≤ (256 / 81 : ℝ) * m₁ ^ (7 / 3 : ℝ) ∧
      (∑' y : Fin 3 → ℤ, |φ y| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
        (16 / 9 : ℝ) * m₁ ^ (7 / 3 : ℝ) := by
  set E : ℝ := latticeDirichletEnergy φ
  have hE_nn : 0 ≤ E := latticeDirichletEnergy_nonneg φ
  have h8_gn := tsum_abs_rpow_eight_thirds_le (memLatticeL2_iff.mp hφ)
  rw [← latticeDirichletEnergy_eq_sum_latticeAxisDiffL2Sq hφ, ← latticeL2Sq_def, hφm] at h8_gn
  have hE_le8 := latticeDirichletEnergy_le_tsum_abs_rpow_eight_thirds hφ hE
  have hE_self : E ≤ (4 / 3 : ℝ) * m₁ ^ (5 / 6 : ℝ) * E ^ (1 / 2 : ℝ) := hE_le8.trans h8_gn
  have hhalf_le : E ^ (1 / 2 : ℝ) ≤ (4 / 3 : ℝ) * m₁ ^ (5 / 6 : ℝ) := by
    rcases hE_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num)]
      positivity
    · have hhalf_pos : 0 < E ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hsq_E : E = E ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      refine le_of_mul_le_mul_right ?_ hhalf_pos
      linarith
  have hE_le : E ≤ (16 / 9 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hE_nn _) hhalf_le 2
    rw [← Real.rpow_natCast (E ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hE_nn] at hsq
    norm_num at hsq
    rw [mul_pow, ← Real.rpow_natCast (m₁ ^ (5 / 6 : ℝ)) 2, ← Real.rpow_mul hm₁.le] at hsq
    norm_num at hsq
    exact hsq
  have h10_gn := tsum_abs_rpow_ten_thirds_le (memLatticeL2_iff.mp hφ)
  rw [← latticeDirichletEnergy_eq_sum_latticeAxisDiffL2Sq hφ, ← latticeL2Sq_def, hφm] at h10_gn
  have h10_le : ∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ) ≤
      (256 / 81 : ℝ) * m₁ ^ (7 / 3 : ℝ) := by
    calc
      ∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ)
        ≤ (16 / 9 : ℝ) * m₁ ^ (2 / 3 : ℝ) * E := h10_gn
      _ ≤ (16 / 9 : ℝ) * m₁ ^ (2 / 3 : ℝ) * ((16 / 9 : ℝ) * m₁ ^ (5 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (256 / 81 : ℝ) * (m₁ ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ)) := by ring
      _ = (256 / 81 : ℝ) * m₁ ^ (7 / 3 : ℝ) := by rw [← Real.rpow_add hm₁]; norm_num
  have h12_gn := rpow_tsum_abs_rpow_twelve_fifths_le (memLatticeL2_iff.mp hφ)
  rw [← latticeDirichletEnergy_eq_sum_latticeAxisDiffL2Sq hφ, ← latticeL2Sq_def, hφm] at h12_gn
  have h12_le : (∑' y : Fin 3 → ℤ, |φ y| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
      (16 / 9 : ℝ) * m₁ ^ (7 / 3 : ℝ) := by
    calc
      (∑' y : Fin 3 → ℤ, |φ y| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ)
        ≤ (4 / 3 : ℝ) * m₁ ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := h12_gn
      _ ≤ (4 / 3 : ℝ) * m₁ ^ (3 / 2 : ℝ) * ((4 / 3 : ℝ) * m₁ ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      _ = (16 / 9 : ℝ) * (m₁ ^ (3 / 2 : ℝ) * m₁ ^ (5 / 6 : ℝ)) := by ring
      _ = (16 / 9 : ℝ) * m₁ ^ (7 / 3 : ℝ) := by rw [← Real.rpow_add hm₁]; norm_num
  exact ⟨h10_le, h12_le⟩

private lemma rpow_four_thirds_sub_pos {θ : ℝ} (hθ : 1 < θ) : 0 < θ ^ (4 / 3 : ℝ) - θ := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  set t : ℝ := θ ^ (1 / 3 : ℝ)
  have ht_gt : 1 < t := Real.one_lt_rpow hθ (by norm_num)
  have ht3 : t ^ 3 = θ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have ht4 : t ^ 4 = θ ^ (4 / 3 : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  rw [← ht4, ← ht3, show t ^ 4 - t ^ 3 = t ^ 3 * (t - 1) by ring]
  exact mul_pos (pow_pos (zero_lt_one.trans ht_gt) 3) (sub_pos.mpr ht_gt)

private lemma tfdwEnergy_sqrt_smul_sub_mul_le {Ch c₀ m m₁ : ℝ} (hCh : 0 ≤ Ch) (hc₀ : 0 < c₀)
    (hm₁ : 0 < m₁) (hm₁m : m₁ < m)
    (hm23_le : (512 / 81 + 16 * Ch / 3) * m ^ (2 / 3 : ℝ) ≤ c₀ / 4)
    {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) (hφm : latticeL2Sq φ = m₁)
    (hφ_neg : tfdwEnergy φ ≤ -(1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ))
    (hcoul_le : tfdwCoulomb φ φ ≤ (16 / 9 : ℝ) * Ch * m₁ ^ (7 / 3 : ℝ)) :
    tfdwEnergy (fun x ↦ Real.sqrt (m / m₁) * φ x) - (m / m₁) * tfdwEnergy φ ≤
      -(1 / 4 : ℝ) * ((m / m₁) ^ (4 / 3 : ℝ) - m / m₁) * c₀ * m₁ ^ (5 / 3 : ℝ) := by
  have hm_pos : 0 < m := hm₁.trans hm₁m
  let θ : ℝ := m / m₁
  have hθ_gt : 1 < θ := (one_lt_div hm₁).mpr hm₁m
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  let t : ℝ := θ ^ (1 / 3 : ℝ)
  have ht3 : t ^ 3 = θ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have ht4 : t ^ 4 = θ ^ (4 / 3 : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have ht5 : t ^ 5 = θ ^ (5 / 3 : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hθ43_sub_pos : 0 < θ ^ (4 / 3 : ℝ) - θ := rpow_four_thirds_sub_pos hθ_gt
  have hφ_nonpos : tfdwEnergy φ ≤ 0 :=
    hφ_neg.trans (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.rpow_nonneg hm₁.le _))
  have h8_ge : (1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ) ≤ ∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) :=
    (by linarith : (1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ) ≤ -tfdwEnergy φ).trans
      (neg_tfdwEnergy_le_tsum_abs_rpow_eight_thirds hφ)
  obtain ⟨h10_le, _⟩ := tfdwEnergy_gns_bounds_of_nonpos hm₁ hφ hφm hφ_nonpos
  have htm1 : t * m₁ ^ (1 / 3 : ℝ) = m ^ (1 / 3 : ℝ) := by
    dsimp [t, θ]
    rw [← Real.mul_rpow hθ_pos.le hm₁.le, div_mul_cancel₀ _ hm₁.ne']
  have htm23 : (t + 1) * m₁ ^ (2 / 3 : ℝ) ≤ 2 * m ^ (2 / 3 : ℝ) := by
    have hm13_le : m₁ ^ (1 / 3 : ℝ) ≤ m ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hm₁.le hm₁m.le (by norm_num)
    have hm23_le' : m₁ ^ (2 / 3 : ℝ) ≤ m ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hm₁.le hm₁m.le (by norm_num)
    have hprod1 : t * m₁ ^ (2 / 3 : ℝ) ≤ m ^ (2 / 3 : ℝ) := by
      have hm23_eq : m₁ ^ (2 / 3 : ℝ) = m₁ ^ (1 / 3 : ℝ) * m₁ ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hm₁]; norm_num
      have hm23_m : m ^ (2 / 3 : ℝ) = m ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [hm23_eq, ← mul_assoc, htm1, hm23_m]
      exact mul_le_mul_of_nonneg_left hm13_le (Real.rpow_nonneg hm_pos.le _)
    linarith
  have ht2m23 : (t ^ 2 + t + 1) * m₁ ^ (2 / 3 : ℝ) ≤ 3 * m ^ (2 / 3 : ℝ) := by
    have ht2_eq : t ^ 2 * m₁ ^ (2 / 3 : ℝ) = m ^ (2 / 3 : ℝ) := by
      have hm23_eq : m₁ ^ (2 / 3 : ℝ) = (m₁ ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm₁.le]; norm_num
      have hm23_m : m ^ (2 / 3 : ℝ) = (m ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      rw [hm23_eq, ← mul_pow, htm1, hm23_m]
    linarith
  have hm73 : m₁ ^ (7 / 3 : ℝ) = m₁ ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_add hm₁]; norm_num
  have h10_term : (θ ^ (5 / 3 : ℝ) - θ) * (∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ)) ≤
      (θ ^ (4 / 3 : ℝ) - θ) * (512 / 81 : ℝ) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
    have hfac : θ ^ (5 / 3 : ℝ) - θ = (θ ^ (4 / 3 : ℝ) - θ) * (t + 1) := by
      rw [← ht5, ← ht4, ← ht3]; ring
    have hcoeff_nn : 0 ≤ θ ^ (5 / 3 : ℝ) - θ := by
      rw [hfac]; exact mul_nonneg hθ43_sub_pos.le (by positivity)
    calc
      (θ ^ (5 / 3 : ℝ) - θ) * (∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ))
        ≤ (θ ^ (5 / 3 : ℝ) - θ) * ((256 / 81 : ℝ) * m₁ ^ (7 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h10_le hcoeff_nn
      _ = (θ ^ (4 / 3 : ℝ) - θ) * (256 / 81 : ℝ) *
            ((t + 1) * m₁ ^ (2 / 3 : ℝ)) * m₁ ^ (5 / 3 : ℝ) := by
          rw [hfac, hm73]; ring
      _ ≤ (θ ^ (4 / 3 : ℝ) - θ) * (256 / 81 : ℝ) * (2 * m ^ (2 / 3 : ℝ)) * m₁ ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htm23 (mul_nonneg hθ43_sub_pos.le (by norm_num)))
            (Real.rpow_nonneg hm₁.le _)
      _ = (θ ^ (4 / 3 : ℝ) - θ) * (512 / 81 : ℝ) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
          ring
  have hcoul_term : (θ ^ 2 - θ) * tfdwCoulomb φ φ ≤
      (θ ^ (4 / 3 : ℝ) - θ) * (16 * Ch / 3) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
    have hfac : θ ^ 2 - θ = (θ ^ (4 / 3 : ℝ) - θ) * (t ^ 2 + t + 1) := by
      have ht6 : t ^ 6 = θ ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, ht3]
      rw [← ht6, ← ht4, ← ht3]; ring
    have hcoeff_nn : 0 ≤ θ ^ 2 - θ := by
      rw [hfac]; exact mul_nonneg hθ43_sub_pos.le (by positivity)
    calc
      (θ ^ 2 - θ) * tfdwCoulomb φ φ
        ≤ (θ ^ 2 - θ) * ((16 / 9 : ℝ) * Ch * m₁ ^ (7 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcoul_le hcoeff_nn
      _ = (θ ^ (4 / 3 : ℝ) - θ) * ((16 / 9 : ℝ) * Ch) *
            ((t ^ 2 + t + 1) * m₁ ^ (2 / 3 : ℝ)) * m₁ ^ (5 / 3 : ℝ) := by
          rw [hfac, hm73]; ring
      _ ≤ (θ ^ (4 / 3 : ℝ) - θ) * ((16 / 9 : ℝ) * Ch) *
            (3 * m ^ (2 / 3 : ℝ)) * m₁ ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht2m23 (mul_nonneg hθ43_sub_pos.le (by positivity)))
            (Real.rpow_nonneg hm₁.le _)
      _ = (θ ^ (4 / 3 : ℝ) - θ) * (16 * Ch / 3) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
          ring
  have h8_term : -(θ ^ (4 / 3 : ℝ) - θ) * (∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ)) ≤
      -(θ ^ (4 / 3 : ℝ) - θ) * ((1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h8_ge hθ43_sub_pos.le
    linarith
  have hscale_diff : tfdwEnergy (fun x ↦ Real.sqrt θ * φ x) - θ * tfdwEnergy φ =
      (θ ^ (5 / 3 : ℝ) - θ) * (∑' y : Fin 3 → ℤ, |φ y| ^ (10 / 3 : ℝ)) +
        -(θ ^ (4 / 3 : ℝ) - θ) * (∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ)) +
        (θ ^ 2 - θ) * tfdwCoulomb φ φ := by
    rw [tfdwEnergy_sqrt_smul hθ_pos hφ, tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub hφ]
    ring
  have hsum := add_le_add (add_le_add h10_term h8_term) hcoul_term
  have hK_bd : (θ ^ (4 / 3 : ℝ) - θ) * ((512 / 81 + 16 * Ch / 3) * m ^ (2 / 3 : ℝ)) *
      m₁ ^ (5 / 3 : ℝ) ≤
      (θ ^ (4 / 3 : ℝ) - θ) * (c₀ / 4) * m₁ ^ (5 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm23_le hθ43_sub_pos.le)
      (Real.rpow_nonneg hm₁.le _)
  calc
    tfdwEnergy (fun x ↦ Real.sqrt θ * φ x) - θ * tfdwEnergy φ
      ≤ (θ ^ (4 / 3 : ℝ) - θ) * (512 / 81 : ℝ) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) +
          -(θ ^ (4 / 3 : ℝ) - θ) * ((1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ)) +
          (θ ^ (4 / 3 : ℝ) - θ) * (16 * Ch / 3) * m ^ (2 / 3 : ℝ) * m₁ ^ (5 / 3 : ℝ) := by
          rw [← hscale_diff] at hsum; exact hsum
    _ = (θ ^ (4 / 3 : ℝ) - θ) * ((512 / 81 + 16 * Ch / 3) * m ^ (2 / 3 : ℝ)) *
          m₁ ^ (5 / 3 : ℝ) - (1 / 2 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) := by
          ring
    _ ≤ (θ ^ (4 / 3 : ℝ) - θ) * (c₀ / 4) * m₁ ^ (5 / 3 : ℝ) -
          (1 / 2 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) := sub_le_sub_right hK_bd _
    _ = -(1 / 4 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) := by ring

/-- Strict mass-scaling inequality for `tfdwInf`: there exists $m_* > 0$ such that
$I_m < \frac{m}{m_1} I_{m_1}$ whenever $0 < m_1 < m \le m_*$. -/
theorem tfdwInf_lt_mul_of_lt :
    ∃ mStar > 0, ∀ {m m₁ : ℝ}, 0 < m₁ → m₁ < m → m ≤ mStar →
      tfdwInf m < (m / m₁) * tfdwInf m₁ := by
  obtain ⟨m_a, c₀, hm_a, hc₀, hneg⟩ := exists_tfdwInf_le_neg_mul_rpow
  obtain ⟨Ch, hCh, hHLS⟩ := discrete_hardy_littlewood_sobolev (N := 3) (α := 2)
    (r := 6 / 5) (s := 6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let K : ℝ := 512 / 81 + 16 * Ch / 3
  have hK : 0 < K := by positivity
  let mStar : ℝ := min m_a ((c₀ / (4 * K)) ^ (3 / 2 : ℝ))
  have hmStar : 0 < mStar := lt_min hm_a (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨mStar, hmStar, fun {m m₁} hm₁ hm₁m hm ↦ ?_⟩
  have hm_pos : 0 < m := hm₁.trans hm₁m
  have hinf_m₁ : tfdwInf m₁ ≤ -c₀ * m₁ ^ (5 / 3 : ℝ) :=
    hneg m₁ hm₁ (hm₁m.le.trans (hm.trans (min_le_left _ _)))
  have hm23_le : K * m ^ (2 / 3 : ℝ) ≤ c₀ / 4 := by
    have hm_bound : m ≤ (c₀ / (4 * K)) ^ (3 / 2 : ℝ) := hm.trans (min_le_right _ _)
    have hr := Real.rpow_le_rpow hm_pos.le hm_bound (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    calc
      K * m ^ (2 / 3 : ℝ) ≤ K * (c₀ / (4 * K)) := mul_le_mul_of_nonneg_left hr hK.le
      _ = c₀ / 4 := by field_simp [hK.ne']
  let θ : ℝ := m / m₁
  have hθ_gt : 1 < θ := (one_lt_div hm₁).mpr hm₁m
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  have hθ43_sub_pos : 0 < θ ^ (4 / 3 : ℝ) - θ := rpow_four_thirds_sub_pos hθ_gt
  let ε : ℝ := min ((1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ))
    ((1 / 4 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) / θ)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨φ, hφ, hφm, hφE⟩ := exists_tfdwEnergy_lt_add hm₁.le hε_pos
  have hε1 : ε ≤ (1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ) := min_le_left _ _
  have hε2 : θ * ε ≤ (1 / 4 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) := by
    have hle := min_le_right ((1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ))
      ((1 / 4 : ℝ) * (θ ^ (4 / 3 : ℝ) - θ) * c₀ * m₁ ^ (5 / 3 : ℝ) / θ)
    have hmul := mul_le_mul_of_nonneg_left hle hθ_pos.le
    rwa [mul_div_cancel₀ _ hθ_pos.ne'] at hmul
  have hφ_neg : tfdwEnergy φ ≤ -(1 / 2 : ℝ) * c₀ * m₁ ^ (5 / 3 : ℝ) := by linarith
  have hφ_nonpos : tfdwEnergy φ ≤ 0 :=
    hφ_neg.trans (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.rpow_nonneg hm₁.le _))
  obtain ⟨_, h12_le⟩ := tfdwEnergy_gns_bounds_of_nonpos hm₁ hφ hφm hφ_nonpos
  have hcoul_le : tfdwCoulomb φ φ ≤ (16 / 9 : ℝ) * Ch * m₁ ^ (7 / 3 : ℝ) := by
    have hraw := tfdwCoulomb_le_of_hls (fun f g hf hg ↦ (hHLS f g hf hg).2.2.2) hφ
    calc
      tfdwCoulomb φ φ ≤ Ch * (∑' y : Fin 3 → ℤ, |φ y| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) := hraw
      _ ≤ Ch * ((16 / 9 : ℝ) * m₁ ^ (7 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h12_le hCh.le
      _ = (16 / 9 : ℝ) * Ch * m₁ ^ (7 / 3 : ℝ) := by ring
  have hscale := tfdwEnergy_sqrt_smul_sub_mul_le hCh.le hc₀ hm₁ hm₁m hm23_le hφ hφm
    hφ_neg hcoul_le
  have hscaled_L2 : latticeL2Sq (fun x ↦ Real.sqrt θ * φ x) = m := by
    rw [latticeL2Sq_smul, Real.sq_sqrt hθ_pos.le, hφm]
    dsimp [θ]; exact div_mul_cancel₀ m hm₁.ne'
  have hinf_m : tfdwInf m ≤ tfdwEnergy (fun x ↦ Real.sqrt θ * φ x) :=
    tfdwInf_le_of_mem (memLatticeL2_smul (Real.sqrt θ) hφ) hscaled_L2
  have hθ_lt : θ * tfdwEnergy φ < θ * tfdwInf m₁ + θ * ε := by
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left hφE hθ_pos
  linarith [hinf_m, hscale, hθ_lt, hε2]

/-- Strict subadditivity of `tfdwInf`: there exists $m_* > 0$ such that
$I_m < I_{m_1} + I_{m - m_1}$ whenever $0 < m \le m_*$ and $0 < m_1 < m$. -/
theorem tfdwInf_lt_add :
    ∃ mStar > 0, ∀ {m m₁ : ℝ}, 0 < m → m ≤ mStar → 0 < m₁ → m₁ < m →
      tfdwInf m < tfdwInf m₁ + tfdwInf (m - m₁) := by
  obtain ⟨mStar, hmStar, hscale⟩ := tfdwInf_lt_mul_of_lt
  refine ⟨mStar, hmStar, fun {m m₁} hm_pos hm_le hm₁_pos hm₁_lt ↦ ?_⟩
  have hm₂_pos : 0 < m - m₁ := sub_pos.mpr hm₁_lt
  have hm₂_lt : m - m₁ < m := sub_lt_self m hm₁_pos
  have h1 : tfdwInf m < (m / m₁) * tfdwInf m₁ := hscale hm₁_pos hm₁_lt hm_le
  have h2 : tfdwInf m < (m / (m - m₁)) * tfdwInf (m - m₁) := hscale hm₂_pos hm₂_lt hm_le
  have h1' : (m₁ / m) * tfdwInf m < tfdwInf m₁ := by
    have hmul := mul_lt_mul_of_pos_left h1 (div_pos hm₁_pos hm_pos)
    rwa [← mul_assoc, div_mul_div_cancel₀ hm_pos.ne', div_self hm₁_pos.ne', one_mul] at hmul
  have h2' : ((m - m₁) / m) * tfdwInf m < tfdwInf (m - m₁) := by
    have hmul := mul_lt_mul_of_pos_left h2 (div_pos hm₂_pos hm_pos)
    rwa [← mul_assoc, div_mul_div_cancel₀ hm_pos.ne', div_self hm₂_pos.ne', one_mul] at hmul
  have hsum : tfdwInf m = (m₁ / m) * tfdwInf m + ((m - m₁) / m) * tfdwInf m := by
    field_simp [hm_pos.ne']; ring
  linarith

/-- Every nonzero $\ell^2(\mathbb{Z}^3)$ function attains its $\ell^\infty(\mathbb{Z}^3)$
supremum. -/
theorem exists_abs_eq_sup_of_memLatticeL2 {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : MemLatticeL2 φ) (hne : φ ≠ 0) :
    ∃ y₀ : Fin 3 → ℤ, ∀ y : Fin 3 → ℤ, |φ y| ≤ |φ y₀| := by
  have hx₀ : ∃ x₀ : Fin 3 → ℤ, φ x₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hne (funext hnot)
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hev : ∀ᶠ y : Fin 3 → ℤ in cofinite, (φ y) ^ 2 < (φ x₀) ^ 2 :=
    (memLatticeL2_iff.mp hφ).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (sq_pos_of_ne_zero hx₀))
  have hfin : {y : Fin 3 → ℤ | (φ x₀) ^ 2 ≤ (φ y) ^ 2}.Finite := by
    simpa only [eventually_cofinite, not_lt] using hev
  let S : Finset (Fin 3 → ℤ) := hfin.toFinset
  have hx₀S : x₀ ∈ S := hfin.mem_toFinset.mpr (le_rfl : (φ x₀) ^ 2 ≤ (φ x₀) ^ 2)
  obtain ⟨y₀, _, hy₀_max⟩ := S.exists_max_image (fun y ↦ |φ y|) ⟨x₀, hx₀S⟩
  refine ⟨y₀, fun y ↦ ?_⟩
  by_cases hyS : y ∈ S
  · exact hy₀_max y hyS
  · have hlt : (φ y) ^ 2 < (φ x₀) ^ 2 := by
      by_contra hge
      exact hyS (hfin.mem_toFinset.mpr (not_lt.mp hge))
    exact (sq_lt_sq.mp hlt).le.trans (hy₀_max x₀ hx₀S)

private lemma tsum_abs_rpow_eight_thirds_le_latticeL2Sq_mul_sup {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : MemLatticeL2 φ) {y₀ : Fin 3 → ℤ} (hy₀ : ∀ y : Fin 3 → ℤ, |φ y| ≤ |φ y₀|) :
    ∑' y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) ≤ latticeL2Sq φ * |φ y₀| ^ (2 / 3 : ℝ) := by
  have hpt : ∀ y : Fin 3 → ℤ, |φ y| ^ (8 / 3 : ℝ) ≤ (φ y) ^ 2 * |φ y₀| ^ (2 / 3 : ℝ) := fun y ↦ by
    by_cases hy : φ y = 0
    · simp [hy, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]
    · have hpos : 0 < |φ y| := abs_pos.mpr hy
      have h8 : |φ y| ^ (8 / 3 : ℝ) = (φ y) ^ 2 * |φ y| ^ (2 / 3 : ℝ) := by
        rw [← sq_abs (φ y), ← Real.rpow_two |φ y|, ← Real.rpow_add hpos]
        congr 1; norm_num
      rw [h8]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hy₀ y) (by norm_num)) (sq_nonneg _)
  have hle := (summable_abs_rpow_eight_thirds_of_memLatticeL2 hφ).tsum_le_tsum hpt
    ((memLatticeL2_iff.mp hφ).mul_right _)
  rwa [tsum_mul_right, ← latticeL2Sq_def] at hle

private lemma exists_subseq_tendsto_pointwise_of_bdd {R : ℝ}
    (u : ℕ → (Fin 3 → ℤ) → ℝ) (hu : ∀ n x, |u n x| ≤ R) :
    ∃ (φ : (Fin 3 → ℤ) → ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧ ∀ x : Fin 3 → ℤ, Tendsto (fun k ↦ u (σ k) x) atTop (𝓝 (φ x)) := by
  let v : ℕ → (Fin 3 → ℤ) → Set.Icc (-R) R := fun n x ↦ ⟨u n x, abs_le.mp (hu n x)⟩
  obtain ⟨a, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq v
  refine ⟨fun x ↦ (a x).1, σ, hσ, fun x ↦ ?_⟩
  exact (continuous_subtype_val.tendsto (a x)).comp ((tendsto_pi_nhds.mp hlim) x)

private lemma abs_add_sub_add_le (a b c d : ℝ) :
    |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b - c + d| ≤ |a + b - c| + |d| := abs_add_le (a + b - c) d
  have h2 : |a + b - c| ≤ |a + b| + |c| := abs_sub (a + b) c
  have h3 : |a + b| ≤ |a| + |b| := abs_add_le a b
  linarith

private lemma tendsto_tfdwEnergy_sqrt_smul_sub {B : ℝ}
    {w : ℕ → (Fin 3 → ℤ) → ℝ} {θ : ℕ → ℝ}
    (hw_L2 : ∀ k, MemLatticeL2 (w k)) (hw_bdd : ∀ k, latticeL2Sq (w k) ≤ B)
    (hθ_pos : ∀ᶠ k in atTop, 0 < θ k) (hθ_lim : Tendsto θ atTop (𝓝 1)) :
    Tendsto (fun k ↦ tfdwEnergy (fun x ↦ Real.sqrt (θ k) * w k x) - tfdwEnergy (w k))
      atTop (𝓝 0) := by
  have hB : 0 ≤ B := (latticeL2Sq_nonneg (w 0)).trans (hw_bdd 0)
  have hcont : ∀ q : ℝ, 0 ≤ q → Tendsto (fun k ↦ |(θ k) ^ q - 1|) atTop (𝓝 0) := fun q hq ↦ by
    have h1 := ((Real.continuous_rpow_const (q := q) hq).tendsto 1).comp hθ_lim
    rw [Real.one_rpow] at h1
    simpa using (h1.sub_const 1).abs
  have hθ1 : Tendsto (fun k ↦ |θ k - 1|) atTop (𝓝 0) := by
    simpa using (hθ_lim.sub_const 1).abs
  have hθ2 : Tendsto (fun k ↦ |(θ k) ^ 2 - 1|) atTop (𝓝 0) := by
    simpa using ((hθ_lim.pow 2).sub_const 1).abs
  have hmaj : Tendsto (fun k ↦
      |θ k - 1| * (12 * B) + |(θ k) ^ (5 / 3 : ℝ) - 1| * B ^ (5 / 3 : ℝ) +
        |(θ k) ^ (4 / 3 : ℝ) - 1| * B ^ (4 / 3 : ℝ) + |(θ k) ^ 2 - 1| * B ^ 2)
      atTop (𝓝 0) := by
    simpa using (((hθ1.mul_const (12 * B)).add
      ((hcont (5 / 3 : ℝ) (by norm_num)).mul_const (B ^ (5 / 3 : ℝ)))).add
      ((hcont (4 / 3 : ℝ) (by norm_num)).mul_const (B ^ (4 / 3 : ℝ)))).add
      (hθ2.mul_const (B ^ 2))
  have hle : ∀ k, 0 < θ k →
      |tfdwEnergy (fun x ↦ Real.sqrt (θ k) * w k x) - tfdwEnergy (w k)| ≤
        |θ k - 1| * (12 * B) + |(θ k) ^ (5 / 3 : ℝ) - 1| * B ^ (5 / 3 : ℝ) +
          |(θ k) ^ (4 / 3 : ℝ) - 1| * B ^ (4 / 3 : ℝ) + |(θ k) ^ 2 - 1| * B ^ 2 := by
    intro k hk
    have hdiff : tfdwEnergy (fun x ↦ Real.sqrt (θ k) * w k x) - tfdwEnergy (w k) =
        (θ k - 1) * latticeDirichletEnergy (w k) +
          ((θ k) ^ (5 / 3 : ℝ) - 1) * (∑' y : Fin 3 → ℤ, |w k y| ^ (10 / 3 : ℝ)) -
          ((θ k) ^ (4 / 3 : ℝ) - 1) * (∑' y : Fin 3 → ℤ, |w k y| ^ (8 / 3 : ℝ)) +
          ((θ k) ^ 2 - 1) * tfdwCoulomb (w k) (w k) := by
      rw [tfdwEnergy_sqrt_smul hk (hw_L2 k), tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub (hw_L2 k)]
      ring
    have hDir : latticeDirichletEnergy (w k) ≤ 12 * B :=
      (latticeDirichletEnergy_le_twelve_mul_latticeL2Sq (hw_L2 k)).trans
        (mul_le_mul_of_nonneg_left (hw_bdd k) (by norm_num))
    have h10 : ∑' y : Fin 3 → ℤ, |w k y| ^ (10 / 3 : ℝ) ≤ B ^ (5 / 3 : ℝ) :=
      (tsum_abs_rpow_le_rpow_latticeL2Sq (p := 10 / 3) (by norm_num) (hw_L2 k)).trans
        (by simpa [show (10 / 3 : ℝ) / 2 = 5 / 3 by norm_num] using
          Real.rpow_le_rpow (latticeL2Sq_nonneg _) (hw_bdd k) (by norm_num : (0 : ℝ) ≤ 5 / 3))
    have h8 : ∑' y : Fin 3 → ℤ, |w k y| ^ (8 / 3 : ℝ) ≤ B ^ (4 / 3 : ℝ) :=
      (tsum_abs_rpow_le_rpow_latticeL2Sq (p := 8 / 3) (by norm_num) (hw_L2 k)).trans
        (by simpa [show (8 / 3 : ℝ) / 2 = 4 / 3 by norm_num] using
          Real.rpow_le_rpow (latticeL2Sq_nonneg _) (hw_bdd k) (by norm_num : (0 : ℝ) ≤ 4 / 3))
    have hcoul : tfdwCoulomb (w k) (w k) ≤ B ^ 2 :=
      (tfdwCoulomb_le_mul (hw_L2 k) (hw_L2 k)).trans
        (by rw [sq]; exact mul_le_mul (hw_bdd k) (hw_bdd k) (latticeL2Sq_nonneg _) hB)
    have htri : |tfdwEnergy (fun x ↦ Real.sqrt (θ k) * w k x) - tfdwEnergy (w k)| ≤
        |θ k - 1| * latticeDirichletEnergy (w k) +
          |(θ k) ^ (5 / 3 : ℝ) - 1| * (∑' y : Fin 3 → ℤ, |w k y| ^ (10 / 3 : ℝ)) +
          |(θ k) ^ (4 / 3 : ℝ) - 1| * (∑' y : Fin 3 → ℤ, |w k y| ^ (8 / 3 : ℝ)) +
          |(θ k) ^ 2 - 1| * tfdwCoulomb (w k) (w k) := by
      rw [hdiff]
      refine (abs_add_sub_add_le _ _ _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (latticeDirichletEnergy_nonneg _),
        abs_mul, abs_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        abs_mul, abs_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        abs_mul, abs_of_nonneg (tfdwCoulomb_nonneg _ _)]
    refine htri.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left hDir (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left h10 (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left hcoul (abs_nonneg _)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hθ_pos, hmaj.eventually (gt_mem_nhds hδ)] with k hk hkm
  rw [Real.dist_eq, sub_zero]
  exact (hle k hk).trans_lt hkm

private lemma exists_nonvanishing_minimizing_seq_limit {m c₀ : ℝ}
    (hm_pos : 0 < m) (hc₀ : 0 < c₀) (hinf_neg : tfdwInf m ≤ -c₀ * m ^ (5 / 3 : ℝ)) :
    ∃ (u' : ℕ → (Fin 3 → ℤ) → ℝ) (φ : (Fin 3 → ℤ) → ℝ),
      (∀ k, MemLatticeL2 (u' k)) ∧ (∀ k, latticeL2Sq (u' k) = m) ∧
      Tendsto (fun k ↦ tfdwEnergy (u' k)) atTop (𝓝 (tfdwInf m)) ∧
      (∀ x : Fin 3 → ℤ, Tendsto (fun k ↦ u' k x) atTop (𝓝 (φ x))) ∧ φ ≠ 0 := by
  choose ψ hψ_L2 hψ_mass hψ_E using fun n : ℕ ↦
    exists_tfdwEnergy_lt_add hm_pos.le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have hψ_lim : Tendsto (fun n ↦ tfdwEnergy (ψ n)) atTop (𝓝 (tfdwInf m)) := by
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htop_lim :
        Tendsto (fun n : ℕ ↦ tfdwInf m + 1 / ((n : ℝ) + 1)) atTop (𝓝 (tfdwInf m)) := by
      simpa using (tendsto_const_nhds (x := tfdwInf m)).add hinv_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim
      (fun n ↦ tfdwInf_le_of_mem (hψ_L2 n) (hψ_mass n)) (fun n ↦ (hψ_E n).le)
  have hhalf_lt : tfdwInf m < -(1 / 2 : ℝ) * c₀ * m ^ (5 / 3 : ℝ) := by
    have hm53 : 0 < m ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hψ_lim.eventually (gt_mem_nhds hhalf_lt))
  have hψ_ne : ∀ n, ψ n ≠ 0 := fun n h0 ↦ by
    have hm0 := hψ_mass n
    rw [h0, latticeL2Sq_zero] at hm0
    linarith
  choose y hymax using fun n ↦ exists_abs_eq_sup_of_memLatticeL2 (hψ_L2 n) (hψ_ne n)
  let u : ℕ → (Fin 3 → ℤ) → ℝ := fun n x ↦ ψ (n + N₀) (x + y (n + N₀))
  have hu_L2 : ∀ n, MemLatticeL2 (u n) := fun n ↦
    (memLatticeL2_translate (y (n + N₀))).mpr (hψ_L2 (n + N₀))
  have hu_mass : ∀ n, latticeL2Sq (u n) = m := fun n ↦ by
    dsimp [u]; rw [latticeL2Sq_translate, hψ_mass]
  have hu_E : Tendsto (fun n ↦ tfdwEnergy (u n)) atTop (𝓝 (tfdwInf m)) :=
    (hψ_lim.comp (tendsto_add_atTop_nat N₀)).congr fun n ↦ by
      dsimp [u, Function.comp_def]; rw [tfdwEnergy_translate]
  have hu_bdd : ∀ n x, |u n x| ≤ Real.sqrt m := fun n x ↦ by
    have hsq : (u n x) ^ 2 ≤ m := (sq_le_latticeL2Sq (hu_L2 n) x).trans_eq (hu_mass n)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hu_peak : ∀ n, (1 / 2 : ℝ) * c₀ * m ^ (2 / 3 : ℝ) ≤ |u n 0| ^ (2 / 3 : ℝ) := fun n ↦ by
    have hE_neg := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have h8_ge : (1 / 2 : ℝ) * c₀ * m ^ (5 / 3 : ℝ) ≤
        ∑' z : Fin 3 → ℤ, |ψ (n + N₀) z| ^ (8 / 3 : ℝ) :=
      (by linarith : (1 / 2 : ℝ) * c₀ * m ^ (5 / 3 : ℝ) ≤ -tfdwEnergy (ψ (n + N₀))).trans
        (neg_tfdwEnergy_le_tsum_abs_rpow_eight_thirds (hψ_L2 (n + N₀)))
    have h8_le := tsum_abs_rpow_eight_thirds_le_latticeL2Sq_mul_sup (hψ_L2 (n + N₀))
      (hymax (n + N₀))
    rw [hψ_mass] at h8_le
    have hcomb : (1 / 2 : ℝ) * c₀ * m ^ (5 / 3 : ℝ) ≤
        m * |ψ (n + N₀) (y (n + N₀))| ^ (2 / 3 : ℝ) := h8_ge.trans h8_le
    have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
    rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
    have hm_split : m ^ (5 / 3 : ℝ) / m = m ^ (2 / 3 : ℝ) := by
      rw [show m ^ (5 / 3 : ℝ) = m * m ^ (2 / 3 : ℝ) by
        conv_lhs => rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num]
        rw [Real.rpow_add hm_pos, Real.rpow_one]]
      exact mul_div_cancel_left₀ _ hm_pos.ne'
    simpa [u, zero_add, mul_div_assoc, hm_split] using hdiv
  obtain ⟨φ, σ, hσ, hlim⟩ := exists_subseq_tendsto_pointwise_of_bdd u hu_bdd
  refine ⟨fun k ↦ u (σ k), φ, fun k ↦ hu_L2 (σ k), fun k ↦ hu_mass (σ k),
    hu_E.comp hσ.tendsto_atTop, hlim, ?_⟩
  have hφ0_pos : 0 < |φ 0| := by
    have hlim0 : Tendsto (fun k ↦ |u (σ k) 0| ^ (2 / 3 : ℝ)) atTop (𝓝 (|φ 0| ^ (2 / 3 : ℝ))) :=
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto |φ 0|).comp
        (hlim 0).abs
    have hge : (1 / 2 : ℝ) * c₀ * m ^ (2 / 3 : ℝ) ≤ |φ 0| ^ (2 / 3 : ℝ) :=
      ge_of_tendsto hlim0 (Eventually.of_forall fun k ↦ hu_peak (σ k))
    have hrpow_pos : 0 < |φ 0| ^ (2 / 3 : ℝ) := lt_of_lt_of_le (by positivity) hge
    by_contra hnot
    have h0 : |φ 0| = 0 := le_antisymm (not_lt.mp hnot) (abs_nonneg _)
    rw [h0, Real.zero_rpow (by norm_num)] at hrpow_pos
    exact lt_irrefl 0 hrpow_pos
  exact fun h0 ↦ by simp [h0] at hφ0_pos

/-- Existence of a minimizer for the discrete TFDW variational problem `tfdwInf m` at all
sufficiently small masses $0 \le m < m_0$. -/
theorem exists_isTfdwMinimizer_of_small_mass :
    ∃ m₀ > 0, ∀ m : ℝ, 0 ≤ m → m < m₀ → ∃ φ : (Fin 3 → ℤ) → ℝ, IsTfdwMinimizer m φ := by
  obtain ⟨m_a, c₀, hm_a, hc₀, hneg⟩ := exists_tfdwInf_le_neg_mul_rpow
  obtain ⟨mStar, hmStar, hsubadd⟩ := tfdwInf_lt_add
  refine ⟨min m_a mStar, lt_min hm_a hmStar, fun m hm_nn hm_lt ↦ ?_⟩
  rcases hm_nn.eq_or_lt with rfl | hm_pos
  · exact ⟨0, memLatticeL2_zero, latticeL2Sq_zero, by rw [tfdwEnergy_zero, tfdwInf_zero]⟩
  have hm_star : m ≤ mStar := hm_lt.le.trans (min_le_right _ _)
  obtain ⟨u', φ, hu'_L2, hu'_mass, hu'_E, hlim, hφ_ne⟩ :=
    exists_nonvanishing_minimizing_seq_limit hm_pos hc₀
      (hneg m hm_pos (hm_lt.le.trans (min_le_left _ _)))
  obtain ⟨hφ_L2, hE_split⟩ := tendsto_tfdwEnergy_sub hu'_L2 (fun k ↦ (hu'_mass k).le) hlim
  have hBL := discrete_brezis_lieb_subset (Ω := Set.univ) (q := 2) (M := m) (by norm_num)
    (fun k ↦ by
      simpa only [Function.comp_def, Real.rpow_two, sq_abs] using
        (memLatticeL2_iff.mp (hu'_L2 k)).comp_injective Subtype.val_injective)
    (fun k ↦ by
      have h : (∑' x : (Set.univ : Set (Fin 3 → ℤ)), |u' k x.1| ^ (2 : ℝ)) =
          latticeL2Sq (u' k) := by
        rw [latticeL2Sq_def, ← (Equiv.Set.univ (Fin 3 → ℤ)).tsum_eq]
        exact tsum_congr fun x ↦ by simp
      rw [h, hu'_mass k])
    (fun x _ ↦ hlim x)
  let w : ℕ → (Fin 3 → ℤ) → ℝ := fun k x ↦ u' k x - φ x
  have hw_L2 : ∀ k, MemLatticeL2 (w k) := fun k ↦ memLatticeL2_sub (hu'_L2 k) hφ_L2
  have hw_mass_lim : Tendsto (fun k ↦ latticeL2Sq (w k)) atTop (𝓝 (m - latticeL2Sq φ)) := by
    have hBL' : Tendsto (fun k ↦ latticeL2Sq (u' k) - latticeL2Sq (w k)) atTop
        (𝓝 (latticeL2Sq φ)) := by
      have h_univ : ∀ (f : (Fin 3 → ℤ) → ℝ),
          (∑' x : (Set.univ : Set (Fin 3 → ℤ)), |f x.1| ^ (2 : ℝ)) = latticeL2Sq f := fun f ↦ by
        rw [latticeL2Sq_def, ← (Equiv.Set.univ (Fin 3 → ℤ)).tsum_eq]
        exact tsum_congr fun x ↦ by simp
      refine (hBL.2.2.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq ?_
      · congr 1
        · exact h_univ (u' k)
        · exact h_univ (w k)
      · rw [h_univ φ]
    have hsub := (tendsto_const_nhds (x := m)).sub hBL'
    refine hsub.congr fun k ↦ ?_
    rw [hu'_mass k]; ring
  set m₁ : ℝ := latticeL2Sq φ
  have hm₁_pos : 0 < m₁ := by
    rcases (latticeL2Sq_nonneg φ).eq_or_lt with h0 | hpos
    · exact absurd ((latticeL2Sq_eq_zero_iff hφ_L2).mp h0.symm) hφ_ne
    · exact hpos
  have hm₁_le : m₁ ≤ m := by
    have hnn : 0 ≤ m - m₁ := ge_of_tendsto hw_mass_lim (Eventually.of_forall fun k ↦
      latticeL2Sq_nonneg (w k))
    linarith
  rcases hm₁_le.eq_or_lt with hm₁_eq | hm₁_lt
  · have hw_zero : Tendsto (fun k ↦ latticeL2Sq (w k)) atTop (𝓝 0) := by
      simpa [hm₁_eq] using hw_mass_lim
    have hE_lim := tendsto_tfdwEnergy_of_tendsto_latticeL2Sq hu'_L2 hφ_L2 hw_zero
    exact ⟨φ, hφ_L2, hm₁_eq, tendsto_nhds_unique hE_lim hu'_E⟩
  · exfalso
    set m₂ : ℝ := m - m₁
    have hm₂_pos : 0 < m₂ := sub_pos.mpr hm₁_lt
    have hw_E_lim : Tendsto (fun k ↦ tfdwEnergy (w k)) atTop (𝓝 (tfdwInf m - tfdwEnergy φ)) := by
      simpa [w] using hu'_E.sub hE_split
    have hw_pos : ∀ᶠ k in atTop, 0 < latticeL2Sq (w k) :=
      hw_mass_lim.eventually (lt_mem_nhds hm₂_pos)
    let θ : ℕ → ℝ := fun k ↦ m₂ / latticeL2Sq (w k)
    have hθ_pos : ∀ᶠ k in atTop, 0 < θ k := hw_pos.mono fun k hk ↦ div_pos hm₂_pos hk
    have hθ_lim : Tendsto θ atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := m₂)).div hw_mass_lim hm₂_pos.ne'
      rwa [div_self hm₂_pos.ne'] at hdiv
    have hw_bdd : ∀ k, latticeL2Sq (w k) ≤ 4 * m := fun k ↦ by
      have hpt : ∀ x : Fin 3 → ℤ, (w k x) ^ 2 ≤ 2 * (u' k x) ^ 2 + 2 * (φ x) ^ 2 := fun x ↦ by
        dsimp [w]; nlinarith [sq_nonneg (u' k x + φ x)]
      have hle := (memLatticeL2_iff.mp (hw_L2 k)).tsum_le_tsum hpt
        (((memLatticeL2_iff.mp (hu'_L2 k)).mul_left 2).add
          ((memLatticeL2_iff.mp hφ_L2).mul_left 2))
      rw [((memLatticeL2_iff.mp (hu'_L2 k)).mul_left 2).tsum_add
        ((memLatticeL2_iff.mp hφ_L2).mul_left 2), tsum_mul_left, tsum_mul_left,
        ← latticeL2Sq_def, ← latticeL2Sq_def, ← latticeL2Sq_def, hu'_mass k] at hle
      linarith
    have hscale_lim := tendsto_tfdwEnergy_sqrt_smul_sub hw_L2 hw_bdd hθ_pos hθ_lim
    have hz_lim : Tendsto (fun k ↦ tfdwEnergy (fun x ↦ Real.sqrt (θ k) * w k x))
        atTop (𝓝 (tfdwInf m - tfdwEnergy φ)) := by
      simpa using hw_E_lim.add hscale_lim
    have hinf_m₂ : tfdwInf m₂ ≤ tfdwInf m - tfdwEnergy φ := by
      refine ge_of_tendsto hz_lim ?_
      refine hw_pos.mono fun k hk ↦ tfdwInf_le_of_mem (memLatticeL2_smul _ (hw_L2 k)) ?_
      rw [latticeL2Sq_smul, Real.sq_sqrt (div_nonneg hm₂_pos.le hk.le)]
      exact div_mul_cancel₀ m₂ hk.ne'
    have hinf_m₁ : tfdwInf m₁ ≤ tfdwEnergy φ := tfdwInf_le_of_mem hφ_L2 rfl
    have hsub := hsubadd hm_pos hm_star hm₁_pos hm₁_lt
    linarith

end SmallMassSubadditivityAndExistence

end Papers.arxiv_2304_12850
