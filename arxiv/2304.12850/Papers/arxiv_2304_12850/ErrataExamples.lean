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

public import Papers.arxiv_2304_12850.LiquidDrop
public import Papers.arxiv_2304_12850.SmallMassExistence

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2304.12850`

Concrete counterexamples on the paper's genuine lattice, energy, and liquid-drop carriers
(`Fin 3 → ℤ`, `SimpleGraph.intLatticeGraph 3`, `tfdwEnergy`, `IsTfdwMinimizer`, and
`liquidDropEnergy`) documenting the six compiled statement discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2304.12850».erratum_grad_norm_factor`: Section 1 (`line 338`) gradient-length
  factor $\frac{1}{2}$ vs. $\frac{1}{\sqrt{2}}$ on $u = \delta_0$.
- `Papers.«arxiv-2304.12850».erratum_diam_ambient_unbounded`: Section 2 (`line 479`) ambient vs.
  subset supremum in $\mathrm{diam}(\Omega)$ on $\Omega = \{0\}$.
- `Papers.«arxiv-2304.12850».erratum_lemma5_1_sign_reversal`: Section 3 (`\label{lemma5.1}`,
  lines 629–635) inequality reversal under negative factor $(\theta - \theta^{4/3}) < 0$.
- `Papers.«arxiv-2304.12850».erratum_no_poincare_lattice` and
  `Papers.«arxiv-2304.12850».erratum_theorem1_3_lower_bound_false`: Section 3 (`\label{theorem1-3}`
  Step 1, lines 683–704) failure of an $\ell^2$-Dirichlet Poincaré bound on `tfdwTentProfile` and
  failure of $C m - m^{4/3} \le E(\varphi_n)$ on small-mass minimizing sequences.
- `Papers.«arxiv-2304.12850».erratum_lemma4_1_sign_needed`: Section 4 (`\label{lemma4.1}`,
  line 773) existence of a signed minimizer $-|\varphi|$ taking strictly negative values.
- `Papers.«arxiv-2304.12850».erratum_lemma3_2_shift_not_disjoint` and
  `Papers.«arxiv-2304.12850».erratum_lemma3_2_shift_energy_increases`: Section 5
  (`\label{lemma3-2}`(ii), line 1254) failure of disjointness and energy monotonicity for general
  shift vectors with $\|d\|_1 > 1$.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`), lines 338,
  479, 629–635, 683–704, 773, and 1254.
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid Filter SimpleGraph Topology

section ErrataCounterexamples

/-- Discrepancy 1 (Section 1, line 338): the square root of the carré du champ
$\Gamma(u)(x) = \frac{1}{2} \sum_{y \sim x} (u(y) - u(x))^2$ differs from
$\frac{1}{2} (\sum_{y \sim x} (u(y) - u(x))^2)^{1/2}$; tested on $u = \delta_0$ at $x = 0$. -/
theorem erratum_grad_norm_factor :
    let u : (Fin 3 → ℤ) → ℝ := fun x ↦ if x = 0 then 1 else 0
    Real.sqrt (latticeGradSq u 0) ≠
      (1 / 2 : ℝ) * Real.sqrt (∑ y ∈ intLatticeNeighbors 0, (u y - u 0) ^ 2) := by
  intro u
  have hzero_adj : ∀ y ∈ intLatticeNeighbors 0, y ≠ (0 : Fin 3 → ℤ) := fun y hy hEq ↦ by
    subst hEq
    exact (intLatticeGraph 3).loopless.irrefl 0 (mem_intLatticeNeighbors.mp hy)
  have hsum : ∑ y ∈ intLatticeNeighbors (0 : Fin 3 → ℤ), (u y - u 0) ^ 2 = 6 := by
    have hterm : ∀ y ∈ intLatticeNeighbors (0 : Fin 3 → ℤ), (u y - u 0) ^ 2 = 1 := fun y hy ↦ by
      simp [u, hzero_adj y hy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_intLatticeNeighbors]
    norm_num
  have hgrad : latticeGradSq u 0 = 3 := by
    rw [latticeGradSq_eq_sum]
    have hterm : ∀ y ∈ intLatticeNeighbors (0 : Fin 3 → ℤ),
        (1 / 2 : ℝ) * (u y - u 0) ^ 2 = 1 / 2 := fun y hy ↦ by
      simp [u, hzero_adj y hy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_intLatticeNeighbors]
    norm_num
  rw [hgrad, hsum]
  intro hEq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hEq
  rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Discrepancy 2 (Section 2, line 479): taking the supremum over $x, y \in \mathbb{Z}^3$ yields
arbitrarily large pairwise distances independent of $\Omega$, whereas `latticeDiam {0} = 0` and
$|\{0\} \cap B^1_2(0)| = 1 < 3$. -/
theorem erratum_diam_ambient_unbounded :
    (∀ N : ℕ, ∃ x y : Fin 3 → ℤ, N ≤ intL1Dist x y) ∧
      latticeDiam ({(0 : Fin 3 → ℤ)} : Finset (Fin 3 → ℤ)) = 0 ∧
      (({(0 : Fin 3 → ℤ)} : Finset (Fin 3 → ℤ)) ∩ intL1Ball 0 2).card < 2 + 1 := by
  refine ⟨fun N ↦ ⟨0, intAxisPoint 3 0 (N : ℤ), by simp⟩, latticeDiam_singleton 0, ?_⟩
  have hinter : ({(0 : Fin 3 → ℤ)} : Finset (Fin 3 → ℤ)) ∩ intL1Ball 0 2 = {0} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_intL1Ball]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [hinter, Finset.card_singleton]
  omega

/-- Discrepancy 3 (Section 3, `\label{lemma5.1}`, lines 629–635): for every $m > 0$ and
$\theta > 1$, the two-site profile $u = \sqrt{m/2}(\delta_0 + \delta_{e_1})$ satisfies
$\|u\|_{\ell^2}^2 = m$ and strictly reverses the inequality
$(\theta - \theta^{4/3}) \sum |u|^{8/3} \le (\theta - \theta^{4/3}) m^{4/3}$. -/
theorem erratum_lemma5_1_sign_reversal {m θ : ℝ} (hm : 0 < m) (hθ : 1 < θ) :
    let u : (Fin 3 → ℤ) → ℝ :=
      fun x ↦ if x = 0 ∨ x = intAxisPoint 3 0 1 then Real.sqrt (m / 2) else 0
    MemLatticeL2 u ∧ latticeL2Sq u = m ∧
      (θ - θ ^ (4 / 3 : ℝ)) * m ^ (4 / 3 : ℝ) <
        (θ - θ ^ (4 / 3 : ℝ)) * ∑' y : Fin 3 → ℤ, |u y| ^ (8 / 3 : ℝ) := by
  intro u
  let e : Fin 3 → ℤ := intAxisPoint 3 0 1
  have he0 : e ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [e] at h0
  let S : Finset (Fin 3 → ℤ) := {0, e}
  have hu_zero : ∀ y : Fin 3 → ℤ, y ∉ S → u y = 0 := fun y hy ↦ by
    dsimp [u, S] at hy ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    exact ite_eq_right hy
  have hu_L2 : MemLatticeL2 u :=
    memLatticeL2_of_finite_support (S.finite_toSet.subset fun y hy ↦ by
      by_contra hnot; exact hy (hu_zero y hnot))
  have hS_val : ∀ y ∈ S, u y = Real.sqrt (m / 2) := fun y hy ↦ by
    dsimp [u, S] at hy ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    exact ite_eq_left hy
  have hu_mass : latticeL2Sq u = m := by
    rw [latticeL2Sq_def, tsum_eq_sum (s := S) fun y hy ↦ by
      rw [hu_zero y hy, zero_pow two_ne_zero]]
    have hterm : ∀ y ∈ S, (u y) ^ 2 = m / 2 := fun y hy ↦ by
      rw [hS_val y hy, Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_pair he0.symm, nsmul_eq_mul]
    ring
  have hu_83 : ∑' y : Fin 3 → ℤ, |u y| ^ (8 / 3 : ℝ) =
      2 * (m / 2) ^ (4 / 3 : ℝ) := by
    rw [tsum_eq_sum (s := S) fun y hy ↦ by
      rw [hu_zero y hy, abs_zero, Real.zero_rpow (by norm_num)]]
    have hterm : ∀ y ∈ S, |u y| ^ (8 / 3 : ℝ) = (m / 2) ^ (4 / 3 : ℝ) := fun y hy ↦ by
      rw [hS_val y hy, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_pair he0.symm, nsmul_eq_mul]
    norm_num
  have h83_lt : 2 * (m / 2) ^ (4 / 3 : ℝ) < m ^ (4 / 3 : ℝ) := by
    have hcoeff : (2 : ℝ) * (2 : ℝ) ^ (-(4 / 3 : ℝ)) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc
        (2 : ℝ) * (2 : ℝ) ^ (-(4 / 3 : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + -(4 / 3 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by norm_num
    have h2 : 2 * (m / 2) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * m ^ (4 / 3 : ℝ) := by
      calc
        2 * (m / 2) ^ (4 / 3 : ℝ)
          = 2 * (m * (2 : ℝ)⁻¹) ^ (4 / 3 : ℝ) := by rw [div_eq_mul_inv]
        _ = 2 * (m ^ (4 / 3 : ℝ) * ((2 : ℝ)⁻¹) ^ (4 / 3 : ℝ)) := by
            rw [Real.mul_rpow hm.le (by positivity)]
        _ = (2 * (2 : ℝ) ^ (-(4 / 3 : ℝ))) * m ^ (4 / 3 : ℝ) := by
            rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring
        _ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * m ^ (4 / 3 : ℝ) := by rw [hcoeff]
    have hc : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [h2]
    exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hm _) hc
  have hneg : θ - θ ^ (4 / 3 : ℝ) < 0 := by
    have hgt := Real.rpow_lt_rpow_of_exponent_lt hθ (by norm_num : (1 : ℝ) < 4 / 3)
    rw [Real.rpow_one] at hgt
    linarith
  refine ⟨hu_L2, hu_mass, ?_⟩
  rw [hu_83]
  exact mul_lt_mul_of_neg_left h83_lt hneg

/-- Discrepancy 4a (Section 3, `\label{theorem1-3}` Step 1, line 685): there is no discrete
Poincaré inequality $\mathcal{E}(u) \ge C \|u\|_{\ell^2}^2$ on $\mathbb{Z}^3$; tent profiles
`tfdwTentProfile` have mass $m$ and arbitrarily small Dirichlet energy. -/
theorem erratum_no_poincare_lattice {C m : ℝ} (hC : 0 < C) (hm : 0 < m) :
    ∃ u : (Fin 3 → ℤ) → ℝ, MemLatticeL2 u ∧ latticeL2Sq u = m ∧
      latticeDirichletEnergy u < C * m := by
  obtain ⟨C₁, _, hdir⟩ := latticeDirichletEnergy_tfdwTentProfile_le
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (C₁ / C))
  let N : ℕ := max n 4
  have hN4 : 4 ≤ N := le_max_right n 4
  have hN_gt : Real.sqrt (C₁ / C) < (N : ℝ) :=
    hn.trans_le (by exact_mod_cast le_max_left n 4)
  have hN_sq : C₁ / C < (N : ℝ) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hN_gt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (by positivity) hC.le)] at h1
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hC1_lt : C₁ / (N : ℝ) ^ 2 < C := by
    rw [div_lt_iff₀ hN2_pos]
    rw [div_lt_iff₀ hC] at hN_sq
    linarith
  refine ⟨tfdwTentProfile m N, memLatticeL2_tfdwTentProfile m N,
    latticeL2Sq_tfdwTentProfile hm.le N, ?_⟩
  have hle := hdir m hm.le N hN4
  have hlt : C₁ * m / (N : ℝ) ^ 2 < C * m := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hC1_lt hm
  exact hle.trans_lt hlt

/-- Discrepancy 4b (Section 3, `\label{theorem1-3}` Step 1, lines 685 and 697): for every
$C > 0$, sufficiently small $m > 0$ satisfies $I_m < 0 < C m - m^{4/3}$, so no minimizing
sequence can satisfy $E(\varphi_n) \ge C m - m^{4/3}$ eventually. -/
theorem erratum_theorem1_3_lower_bound_false {C : ℝ} (hC : 0 < C) :
    ∃ m > 0, tfdwInf m < C * m - m ^ (4 / 3 : ℝ) ∧
      ∀ φ : ℕ → (Fin 3 → ℤ) → ℝ,
        Tendsto (fun n ↦ tfdwEnergy (φ n)) atTop (𝓝 (tfdwInf m)) →
        ∀ᶠ n in atTop, tfdwEnergy (φ n) < C * m - m ^ (4 / 3 : ℝ) := by
  obtain ⟨m_a, c₀, hm_a, hc₀, hneg⟩ := exists_tfdwInf_le_neg_mul_rpow
  let m : ℝ := min m_a ((C / 2) ^ 3)
  have hm_pos : 0 < m := lt_min hm_a (pow_pos (half_pos hC) 3)
  have hm13 : m ^ (1 / 3 : ℝ) ≤ C / 2 := by
    have h1 : m ≤ (C / 2) ^ 3 := min_le_right _ _
    have h2 := Real.rpow_le_rpow hm_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (C / 2) 3, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hm43 : m ^ (4 / 3 : ℝ) ≤ (C / 2) * m := by
    have heq : m ^ (4 / 3 : ℝ) = m ^ (1 / 3 : ℝ) * m := by
      conv_lhs => rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num]
      rw [Real.rpow_add hm_pos, Real.rpow_one]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hm13 hm_pos.le
  have hinf_neg : tfdwInf m < 0 := by
    have h1 := hneg m hm_pos (min_le_left _ _)
    have h53 : 0 < m ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    nlinarith
  have hrhs_pos : 0 < C * m - m ^ (4 / 3 : ℝ) := by nlinarith
  have hlt : tfdwInf m < C * m - m ^ (4 / 3 : ℝ) := hinf_neg.trans hrhs_pos
  exact ⟨m, hm_pos, hlt, fun _ hlim ↦ hlim.eventually (gt_mem_nhds hlt)⟩

/-- Discrepancy 5 (Section 4, `\label{lemma4.1}`, line 773): without assuming $\varphi \ge 0$, a
small-mass TFDW minimizer $\varphi$ induces a signed minimizer $\psi = -|\varphi|$ having a
strictly negative value outside $[0, (4/5)^{3/2}]$. -/
theorem erratum_lemma4_1_sign_needed :
    ∃ m > 0, ∃ ψ : (Fin 3 → ℤ) → ℝ, IsTfdwMinimizer m ψ ∧
      ∃ x₀ : Fin 3 → ℤ, ψ x₀ ∉ Set.Icc 0 ((4 / 5 : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨m₀, hm₀, hex⟩ := exists_isTfdwMinimizer_of_small_mass
  have hm : 0 < m₀ / 2 := half_pos hm₀
  obtain ⟨φ, hφ⟩ := hex (m₀ / 2) hm.le (half_lt_self hm₀)
  obtain ⟨hφ_L2, hφ_m, hφ_E⟩ := isTfdwMinimizer_iff.mp hφ
  let ψ : (Fin 3 → ℤ) → ℝ := fun x ↦ -|φ x|
  have hψ_L2 : MemLatticeL2 ψ := memLatticeL2_neg.mpr (memLatticeL2_abs.mpr hφ_L2)
  have hψ_m : latticeL2Sq ψ = m₀ / 2 := by
    dsimp [ψ]; rw [latticeL2Sq_neg, latticeL2Sq_abs, hφ_m]
  have hψ_E : tfdwEnergy ψ = tfdwInf (m₀ / 2) := by
    have h1 : tfdwEnergy ψ ≤ tfdwInf (m₀ / 2) := by
      dsimp [ψ]; rw [tfdwEnergy_neg, ← hφ_E]; exact tfdwEnergy_abs_le hφ_L2
    exact le_antisymm h1 (tfdwInf_le_of_mem hψ_L2 hψ_m)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hz := hψ_m
    rw [h0, latticeL2Sq_zero] at hz
    linarith
  have hex_ne : ∃ x₀ : Fin 3 → ℤ, ψ x₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hψ_ne (funext hnot)
  obtain ⟨x₀, hx₀⟩ := hex_ne
  have hlt0 : ψ x₀ < 0 := lt_of_le_of_ne (neg_nonpos.mpr (abs_nonneg _)) hx₀
  exact ⟨m₀ / 2, hm, ψ, isTfdwMinimizer_iff.mpr ⟨hψ_L2, hψ_m, hψ_E⟩, x₀,
    fun hmem ↦ not_lt_of_ge hmem.1 hlt0⟩

private lemma not_isLatticeConnected_zero_pair {p : Fin 3 → ℤ} (hp : 2 ≤ intL1Dist 0 p) :
    ¬ IsLatticeConnected ({0} ∪ {p} : Finset (Fin 3 → ℤ)) := by
  intro hc
  let Ω : Finset (Fin 3 → ℤ) := {0} ∪ {p}
  have h0mem : (0 : Fin 3 → ℤ) ∈ (Ω : Set (Fin 3 → ℤ)) := by simp [Ω]
  have hpmem : p ∈ (Ω : Set (Fin 3 → ℤ)) := by simp [Ω]
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, intL1Dist_self] at hp; omega
  obtain ⟨w⟩ := (isLatticeConnected_iff.mp hc) ⟨0, h0mem⟩ ⟨p, hpmem⟩
  have hwalk : ∀ {x y : (Ω : Set (Fin 3 → ℤ))},
      ((intLatticeGraph 3).induce (Ω : Set (Fin 3 → ℤ))).Walk x y →
      x.1 = 0 → y.1 = p → False := by
    intro x y w hx hy
    cases w with
    | nil => exact hp0 (hy.symm.trans hx)
    | @cons _ b _ hadj _ =>
      have hb_mem := b.2
      simp only [Ω, Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff] at hb_mem
      have hadj' : (intLatticeGraph 3).Adj 0 b.1 := hx ▸ hadj
      rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj'
      rcases hb_mem with hb0 | hbp
      · rw [hb0, intL1Dist_self] at hadj'; omega
      · rw [hbp] at hadj'; omega
  exact hwalk w rfl rfl

/-- Discrepancy 6a (Section 5, `\label{lemma3-2}`(ii), line 1254): shifting a disconnected
component by a vector $d$ satisfying $\|d\|_1 > 1$ alone need not preserve disjointness or total
cardinality. -/
theorem erratum_lemma3_2_shift_not_disjoint :
    let Ω₁ : Finset (Fin 3 → ℤ) := {0}
    let Ω₂ : Finset (Fin 3 → ℤ) := {intAxisPoint 3 0 2}
    let d : Fin 3 → ℤ := intAxisPoint 3 0 (-2)
    ¬ IsLatticeConnected (Ω₁ ∪ Ω₂) ∧ 1 < intL1Norm d ∧
      (Ω₁ ∪ Ω₂.map (intLatticeTranslateIso d).toEquiv.toEmbedding).card ≠ (Ω₁ ∪ Ω₂).card := by
  intro Ω₁ Ω₂ d
  let p : Fin 3 → ℤ := intAxisPoint 3 0 2
  have hp0 : p ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [p] at h0
  have hdist : intL1Dist 0 p = 2 := by simp [p]
  have hnc : ¬ IsLatticeConnected (Ω₁ ∪ Ω₂) :=
    not_isLatticeConnected_zero_pair (by omega : 2 ≤ intL1Dist 0 p)
  have hd_norm : 1 < intL1Norm d := by simp [d]
  have heq_shift : Ω₂.map (intLatticeTranslateIso d).toEquiv.toEmbedding = {0} := by
    ext x
    simp only [Ω₂, Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv, intLatticeTranslateIso_apply, exists_eq_left]
    have hsum : intAxisPoint 3 0 2 + d = 0 := by
      ext i; simp only [d, Pi.add_apply, Pi.zero_apply, intAxisPoint_apply]
      split_ifs <;> omega
    rw [hsum]; exact eq_comm
  have hcard1 : (Ω₁ ∪ Ω₂.map (intLatticeTranslateIso d).toEquiv.toEmbedding).card = 1 := by
    rw [heq_shift]; simp [Ω₁]
  have hcard2 : (Ω₁ ∪ Ω₂).card = 2 := by
    have hdisj : Disjoint Ω₁ Ω₂ := Finset.disjoint_singleton.mpr hp0.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_singleton]
  exact ⟨hnc, hd_norm, by rw [hcard1, hcard2]; norm_num⟩

/-- Discrepancy 6b (Section 5, `\label{lemma3-2}`(ii), line 1254): even when disjointness and
cardinality are preserved, shifting by a vector $d$ with $\|d\|_1 > 1$ can bring components closer
and strictly increase `liquidDropEnergy`. -/
theorem erratum_lemma3_2_shift_energy_increases :
    let Ω₁ : Finset (Fin 3 → ℤ) := {0}
    let Ω₂ : Finset (Fin 3 → ℤ) := {intAxisPoint 3 0 3}
    let d : Fin 3 → ℤ := intAxisPoint 3 0 (-2)
    let Ω' : Finset (Fin 3 → ℤ) :=
      Ω₁ ∪ Ω₂.map (intLatticeTranslateIso d).toEquiv.toEmbedding
    ¬ IsLatticeConnected (Ω₁ ∪ Ω₂) ∧ 1 < intL1Norm d ∧ Ω'.card = (Ω₁ ∪ Ω₂).card ∧
      liquidDropEnergy (Ω₁ ∪ Ω₂) < liquidDropEnergy Ω' := by
  intro Ω₁ Ω₂ d Ω'
  let p : Fin 3 → ℤ := intAxisPoint 3 0 3
  let q : Fin 3 → ℤ := intAxisPoint 3 0 1
  have hp0 : p ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [p] at h0
  have hq0 : q ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [q] at h0
  have hdistp : intL1Dist 0 p = 3 := by simp [p]
  have hdistq : intL1Dist 0 q = 1 := by simp [q]
  have hnc : ¬ IsLatticeConnected (Ω₁ ∪ Ω₂) :=
    not_isLatticeConnected_zero_pair (by omega : 2 ≤ intL1Dist 0 p)
  have heq_shift : Ω₂.map (intLatticeTranslateIso d).toEquiv.toEmbedding = {q} := by
    ext x
    simp only [Ω₂, Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv, intLatticeTranslateIso_apply, exists_eq_left]
    have hsum : intAxisPoint 3 0 3 + d = q := by
      ext i; simp only [d, q, Pi.add_apply, intAxisPoint_apply]
      split_ifs <;> omega
    rw [hsum]; exact eq_comm
  have hbdry_pair : ∀ {a b : Fin 3 → ℤ},
      (latticeVertexBoundary ({a, b} : Finset (Fin 3 → ℤ))).card =
        ({a, b} : Finset (Fin 3 → ℤ)).card := by
    intro a b
    have heq : latticeVertexBoundary ({a, b} : Finset (Fin 3 → ℤ)) = {a, b} := by
      ext y
      rw [mem_latticeVertexBoundary]
      refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
      have hnsub : ¬ intLatticeNeighbors y ⊆ {a, b} := fun h ↦ by
        have hle := Finset.card_le_card h
        rw [card_intLatticeNeighbors] at hle
        have h2 : ({a, b} : Finset (Fin 3 → ℤ)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨x, hxN, hxnot⟩ := Finset.not_subset.mp hnsub
      exact ⟨x, hxnot, (mem_intLatticeNeighbors.mp hxN).symm⟩
    rw [heq]
  have hcoul_pair : ∀ {a b : Fin 3 → ℤ}, a ≠ b →
      liquidDropCoulomb ({a, b} : Finset (Fin 3 → ℤ)) = 2 / (intL1Dist a b : ℝ) := by
    intro a b hab
    rw [liquidDropCoulomb_def, Finset.sum_pair hab, Finset.sum_pair hab,
      Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right hab, ite_eq_right hab.symm,
      ite_eq_left rfl, intL1Dist_comm b a]
    ring
  have heq1 : Ω₁ ∪ Ω₂ = ({0, p} : Finset (Fin 3 → ℤ)) := by ext x; simp [Ω₁, Ω₂, p]
  have heq2 : Ω' = ({0, q} : Finset (Fin 3 → ℤ)) := by
    dsimp [Ω']; rw [heq_shift]; ext x; simp [Ω₁, q]
  have hcard1 : (Ω₁ ∪ Ω₂).card = 2 := by rw [heq1, Finset.card_pair hp0.symm]
  have hcard2 : Ω'.card = 2 := by rw [heq2, Finset.card_pair hq0.symm]
  have hE1 : liquidDropEnergy (Ω₁ ∪ Ω₂) = 2 + 2 / 3 := by
    rw [heq1, liquidDropEnergy_def, hbdry_pair, Finset.card_pair hp0.symm, hcoul_pair hp0.symm,
      hdistp]
    norm_num
  have hE2 : liquidDropEnergy Ω' = 4 := by
    rw [heq2, liquidDropEnergy_def, hbdry_pair, Finset.card_pair hq0.symm, hcoul_pair hq0.symm,
      hdistq]
    norm_num
  refine ⟨hnc, by simp [d], hcard2.trans hcard1.symm, ?_⟩
  rw [hE1, hE2]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2304_12850
