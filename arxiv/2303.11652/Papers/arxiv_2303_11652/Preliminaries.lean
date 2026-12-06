module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652 (v1),
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Support

/-!
# $p$-Adic Field Preliminaries, Haar Measure, and Schwartz--Bruhat Space

This module formalizes the Section 2.1 $p$-adic field preliminaries, normalized Haar measure,
and Schwartz--Bruhat space properties of `arXiv:2303.11652v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11652.padicBall`, `Papers.arxiv_2303_11652.padicSphere`,
  `Papers.arxiv_2303_11652.centralBall`, `Papers.arxiv_2303_11652.centralSphere`,
  `Papers.arxiv_2303_11652.puncturedPadic`, `Papers.arxiv_2303_11652.PuncturedPadic`:
  $p$-adic balls and spheres of radius $p^k$, central specializations, and $\mathbb{Q}_p^*$.
* `Papers.arxiv_2303_11652.existsUnique_canonical_padic_series`: canonical $p$-adic series
  representation $x = p^\gamma \sum_{l=0}^\infty c_l p^l$ for $x \ne 0$.
* `Papers.arxiv_2303_11652.padicHaar`, `Papers.arxiv_2303_11652.puncturedHaar`: normalized
  additive Haar measure on $\mathbb{Q}_p$ ($|B^0| = 1$) and its restriction to $\mathbb{Q}_p^*$,
  with exact ball/sphere volumes and multiplicative scaling laws.
* `Papers.arxiv_2303_11652.localSchwartz_continuous`,
  `Papers.arxiv_2303_11652.exists_support_subset_centralBall_of_mem_localSchwartz`,
  `Papers.arxiv_2303_11652.exists_coset_const_of_mem_localSchwartz`,
  `Papers.arxiv_2303_11652.dense_localSchwartz_lp`: continuity, compact ball support, coset
  constancy, and $L^r(\mathbb{Q}_p)$-density ($1 \le r < \infty$) of $S(\mathbb{Q}_p)$.

## Source correspondence

* `main.tex` (Section 2.1, lines 156--220):
  - Ultrametric properties (a)--(b) and Eq. (2.1): `padic_norm_mul`,
    `padic_norm_add_le_max`, `padic_norm_add_eq_max_of_ne`,
    `existsUnique_canonical_padic_series`.
  - Balls, spheres, and properties (i)--(iii): `padicBall`, `padicSphere`, `centralBall`,
    `centralSphere`, `puncturedPadic`, `PuncturedPadic`, `hasBasis_nhds_zero_centralBall`,
    `centralBall_subset_succ`, `isOpen_padicBall`, `isClosed_padicBall`, `isCompact_padicBall`,
    `iUnion_centralBall`, `iInter_centralBall`, `iUnion_centralSphere`,
    `exists_centralBall_annulus_of_isCompact_subset_puncturedPadic`.
  - Haar measure and Schwartz space (Definition 2.1): `padicHaar`, `puncturedHaar`,
    `padicHaar_centralBall_zero`, `padicHaar_centralBall`, `padicHaar_centralSphere`,
    `padicHaar_smul`, `lintegral_mul_left_padicHaar`, `integral_mul_left_padicHaar`,
    `localSchwartz_continuous`, `exists_support_subset_centralBall_of_mem_localSchwartz`,
    `exists_coset_const_of_mem_localSchwartz`, `dense_localSchwartz_lp`.

## Formalization Notes

None for Section 2.1 (see `Papers/arxiv_2303_11652/MorreySpaces.lean` for Section 2.3).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

/-- Scoped Borel measurable space structure on $\mathbb{Q}_p$. -/
noncomputable scoped instance instMeasurableSpacePadic (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℚ_[p] := borel ℚ_[p]

scoped instance instBorelSpacePadic (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

/-! ### Section 2.1: $p$-Adic Balls, Spheres, Ultrametric Norm, and Canonical Series -/

section BallsAndSeries

variable (p : ℕ) [Fact p.Prime]

private lemma prime_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
private lemma one_lt_prime_real : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

/-- Closed $p$-adic ball $B^k(a) = \{x \in \mathbb{Q}_p : \|x - a\|_p \le p^k\}$ of radius $p^k$
centered at $a \in \mathbb{Q}_p$. -/
@[expose] def padicBall (k : ℤ) (a : ℚ_[p]) : Set ℚ_[p] :=
  {x : ℚ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ k}

theorem padicBall_def (k : ℤ) (a : ℚ_[p]) :
    padicBall p k a = {x : ℚ_[p] | ‖x - a‖ ≤ (p : ℝ) ^ k} := rfl

@[simp, grind =]
theorem mem_padicBall_iff {k : ℤ} {a x : ℚ_[p]} :
    x ∈ padicBall p k a ↔ ‖x - a‖ ≤ (p : ℝ) ^ k := Iff.rfl

/-- $p$-adic sphere $S^k(a) = \{x \in \mathbb{Q}_p : \|x - a\|_p = p^k\}$ of radius $p^k$ centered
at $a \in \mathbb{Q}_p$. -/
@[expose] def padicSphere (k : ℤ) (a : ℚ_[p]) : Set ℚ_[p] :=
  {x : ℚ_[p] | ‖x - a‖ = (p : ℝ) ^ k}

theorem padicSphere_def (k : ℤ) (a : ℚ_[p]) :
    padicSphere p k a = {x : ℚ_[p] | ‖x - a‖ = (p : ℝ) ^ k} := rfl

@[simp, grind =]
theorem mem_padicSphere_iff {k : ℤ} {a x : ℚ_[p]} :
    x ∈ padicSphere p k a ↔ ‖x - a‖ = (p : ℝ) ^ k := Iff.rfl

/-- Central $p$-adic ball $B^k = B^k(0) = \{x \in \mathbb{Q}_p : \|x\|_p \le p^k\}$. -/
@[expose] noncomputable def centralBall (k : ℤ) : Set ℚ_[p] := padicBall p k 0

theorem centralBall_def (k : ℤ) : centralBall p k = padicBall p k 0 := rfl

@[simp, grind =]
theorem mem_centralBall_iff {k : ℤ} {x : ℚ_[p]} :
    x ∈ centralBall p k ↔ ‖x‖ ≤ (p : ℝ) ^ k := by simp [centralBall]

/-- Central $p$-adic sphere $S^k = S^k(0) = \{x \in \mathbb{Q}_p : \|x\|_p = p^k\}$. -/
@[expose] noncomputable def centralSphere (k : ℤ) : Set ℚ_[p] := padicSphere p k 0

theorem centralSphere_def (k : ℤ) : centralSphere p k = padicSphere p k 0 := rfl

@[simp, grind =]
theorem mem_centralSphere_iff {k : ℤ} {x : ℚ_[p]} :
    x ∈ centralSphere p k ↔ ‖x‖ = (p : ℝ) ^ k := by simp [centralSphere]

/-- The punctured $p$-adic field $\mathbb{Q}_p^* = \mathbb{Q}_p \setminus \{0\}$ as a subset of
$\mathbb{Q}_p$. -/
@[expose] noncomputable def puncturedPadic : Set ℚ_[p] := ({0} : Set ℚ_[p])ᶜ

theorem puncturedPadic_def : puncturedPadic p = ({0} : Set ℚ_[p])ᶜ := rfl

@[simp, grind =]
theorem mem_puncturedPadic_iff {x : ℚ_[p]} : x ∈ puncturedPadic p ↔ x ≠ 0 := by
  simp [puncturedPadic]

/-- Carrier type $\mathbb{Q}_p^* = \{x \in \mathbb{Q}_p : x \ne 0\}$ of nonzero $p$-adic
numbers. -/
abbrev PuncturedPadic : Type := {x : ℚ_[p] // x ≠ 0}

theorem PuncturedPadic_def : PuncturedPadic p = {x : ℚ_[p] // x ≠ 0} := rfl

/-- Scoped subtype Borel measurable space structure on $\mathbb{Q}_p^*$. -/
noncomputable scoped instance instMeasurableSpacePuncturedPadic :
    MeasurableSpace (PuncturedPadic p) :=
  inferInstanceAs (MeasurableSpace {x : ℚ_[p] // x ≠ 0})

scoped instance instBorelSpacePuncturedPadic : BorelSpace (PuncturedPadic p) :=
  inferInstanceAs (BorelSpace {x : ℚ_[p] // x ≠ 0})

/-- Multiplicativity of the $p$-adic norm: $\|x y\|_p = \|x\|_p \|y\|_p$. -/
theorem padic_norm_mul (x y : ℚ_[p]) : ‖x * y‖ = ‖x‖ * ‖y‖ := norm_mul x y

/-- Ultrametric inequality on $\mathbb{Q}_p$: $\|x + y\|_p \le \max(\|x\|_p, \|y\|_p)$. -/
theorem padic_norm_add_le_max (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := Padic.nonarchimedean x y

/-- Ultrametric equality when norms differ: if $\|x\|_p \ne \|y\|_p$, then
$\|x + y\|_p = \max(\|x\|_p, \|y\|_p)$. -/
theorem padic_norm_add_eq_max_of_ne {x y : ℚ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ := Padic.add_eq_max_of_ne h

/-- Identification of `centralBall p k` with `TauCeti.valuationBall ℚ_[p] (-k)`. -/
theorem centralBall_eq_valuationBall (k : ℤ) :
    centralBall p k = TauCeti.valuationBall ℚ_[p] (-k) := by
  ext x
  rw [mem_centralBall_iff, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    Padic.natCard_residueField p, neg_neg]
  have hcast : (TauCeti.normalizedAbsoluteValue ℚ_[p] x ≤ (p : ℚ≥0) ^ k) ↔
      ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℝ≥0) ≤ (((p : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) := by
    exact_mod_cast Iff.rfl
  rw [hcast, Padic.normalizedAbsoluteValue_eq_nnnorm, ← NNReal.coe_le_coe, coe_nnNorm]
  push_cast; rfl

/-- Identification of `centralSphere p k` with `TauCeti.valuationSphere ℚ_[p] (-k)`. -/
theorem centralSphere_eq_valuationSphere (k : ℤ) :
    centralSphere p k = TauCeti.valuationSphere ℚ_[p] (-k) := by
  ext x
  rw [mem_centralSphere_iff, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq,
    Padic.natCard_residueField p, neg_neg]
  have hcast : (TauCeti.normalizedAbsoluteValue ℚ_[p] x = (p : ℚ≥0) ^ k) ↔
      ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℝ≥0) = (((p : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) := by
    exact_mod_cast Iff.rfl
  rw [hcast, Padic.normalizedAbsoluteValue_eq_nnnorm, ← NNReal.coe_inj, coe_nnNorm]
  push_cast; rfl

/-- Translation identity $B^k(a) = a + B^k$. -/
theorem padicBall_eq_vadd (k : ℤ) (a : ℚ_[p]) :
    padicBall p k a = a +ᵥ centralBall p k := by
  ext x; simp only [mem_padicBall_iff, mem_vadd_set, mem_centralBall_iff, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨x - a, hx, by abel⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ by simpa using hu⟩

/-- Translation identity $S^k(a) = a + S^k$. -/
theorem padicSphere_eq_vadd (k : ℤ) (a : ℚ_[p]) :
    padicSphere p k a = a +ᵥ centralSphere p k := by
  ext x; simp only [mem_padicSphere_iff, mem_vadd_set, mem_centralSphere_iff, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨x - a, hx, by abel⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ by simpa using hu⟩

/-- Zero belongs to every central ball $B^k$. -/
theorem zero_mem_centralBall (k : ℤ) : (0 : ℚ_[p]) ∈ centralBall p k := by
  rw [centralBall_eq_valuationBall]; exact TauCeti.zero_mem_valuationBall (-k)

/-- Closure of $B^k$ under negation. -/
theorem neg_mem_centralBall {k : ℤ} {x : ℚ_[p]} (hx : x ∈ centralBall p k) :
    -x ∈ centralBall p k := by
  rw [centralBall_eq_valuationBall] at hx ⊢; exact TauCeti.neg_mem_valuationBall hx

/-- Ultrametric additive closure of $B^k$: if $x, y \in B^k$, then $x + y \in B^k$. -/
theorem add_mem_centralBall {k : ℤ} {x y : ℚ_[p]}
    (hx : x ∈ centralBall p k) (hy : y ∈ centralBall p k) :
    x + y ∈ centralBall p k := by
  rw [centralBall_eq_valuationBall] at hx hy ⊢; exact TauCeti.add_mem_valuationBall hx hy

private lemma appr_eq_sum_digits (u : ℤ_[p]) (N : ℕ) :
    u.appr N = ∑ l ∈ Finset.range N, ((u.appr (l + 1) - u.appr l) / p ^ l) * p ^ l := by
  induction N with
  | zero => simp [PadicInt.appr]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih,
      Nat.div_mul_cancel (PadicInt.dvd_appr_sub_appr u N (N + 1) (Nat.le_succ N)),
      Nat.add_sub_of_le (PadicInt.appr_mono u (Nat.le_succ N))]

private lemma digit_appr_lt (u : ℤ_[p]) (l : ℕ) :
    (u.appr (l + 1) - u.appr l) / p ^ l < p := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos l), ← pow_succ']
  exact (Nat.sub_le _ _).trans_lt (PadicInt.appr_lt u (l + 1))

private lemma tendsto_appr_padicInt (u : ℤ_[p]) :
    Tendsto (fun N : ℕ ↦ ((u.appr N : ℕ) : ℚ_[p])) atTop (𝓝 (u : ℚ_[p])) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, show ((u.appr n : ℕ) : ℚ_[p]) - (u : ℚ_[p]) =
      -(((u - (u.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) by push_cast; ring,
    norm_neg, PadicInt.norm_coe]
  exact (((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n u)).trans
    (zpow_le_zpow_right₀ (one_lt_prime_real p).le (by omega))).trans_lt hN

/-- **Canonical $p$-adic series expansion:** every nonzero $x \in \mathbb{Q}_p$ admits a unique
exponent $\gamma \in \mathbb{Z}$ and digit sequence $c : \mathbb{N} \to \mathrm{Fin}\,p$ with
$c_0 \ne 0$ such that $p^\gamma \sum_{l=0}^{N-1} c_l p^l \to x$ in $\mathbb{Q}_p$ as
$N \to \infty$. -/
theorem existsUnique_canonical_padic_series {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃! pair : ℤ × (ℕ → Fin p),
      pair.2 0 ≠ 0 ∧
        Tendsto (fun N : ℕ ↦
          (p : ℚ_[p]) ^ pair.1 * ∑ l ∈ Finset.range N, ((pair.2 l : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ l)
          atTop (𝓝 x) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set γ₀ : ℤ := x.valuation
  have hpow0 : (p : ℚ_[p]) ^ γ₀ ≠ 0 := zpow_ne_zero γ₀ hp0
  set y : ℚ_[p] := x * ((p : ℚ_[p]) ^ γ₀)⁻¹
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_mul, norm_inv, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hx]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (prime_pos p).ne')
  let u : ℤ_[p] := ⟨y, hy_norm.le⟩
  have hu_mul : (p : ℚ_[p]) ^ γ₀ * (u : ℚ_[p]) = x := by
    change (p : ℚ_[p]) ^ γ₀ * (x * ((p : ℚ_[p]) ^ γ₀)⁻¹) = x
    rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ hpow0, one_mul]
  let c₀ : ℕ → Fin p := fun l ↦ ⟨(u.appr (l + 1) - u.appr l) / p ^ l, digit_appr_lt p u l⟩
  have hc₀_zero : c₀ 0 ≠ 0 := by
    intro h0
    have hval0 : u.appr 1 = 0 := by simpa [c₀, PadicInt.appr] using congrArg Fin.val h0
    have hmem : u - (u.appr 1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := PadicInt.appr_spec 1 u
    rw [hval0, Nat.cast_zero, sub_zero, pow_one, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd] at hmem
    exact hmem.ne hy_norm
  have hc₀_tendsto : Tendsto (fun N : ℕ ↦
      (p : ℚ_[p]) ^ γ₀ * ∑ l ∈ Finset.range N, ((c₀ l : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ l)
      atTop (𝓝 x) := by
    have hsum_eq (N : ℕ) :
        (∑ l ∈ Finset.range N, ((c₀ l : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ l) =
          ((u.appr N : ℕ) : ℚ_[p]) := by
      simpa [c₀] using (congrArg (Nat.cast (R := ℚ_[p])) (appr_eq_sum_digits p u N)).symm
    simp_rw [hsum_eq]; rw [← hu_mul]
    exact (tendsto_appr_padicInt p u).const_mul ((p : ℚ_[p]) ^ γ₀)
  refine ⟨(γ₀, c₀), ⟨hc₀_zero, hc₀_tendsto⟩, ?_⟩
  rintro ⟨γ, c⟩ ⟨hc0, htend⟩
  have hpowγ0 : (p : ℚ_[p]) ^ γ ≠ 0 := zpow_ne_zero γ hp0
  set S : ℕ → ℚ_[p] := fun N ↦ ∑ l ∈ Finset.range N, ((c l : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ l
  set w : ℚ_[p] := ((p : ℚ_[p]) ^ γ)⁻¹ * x
  have hw_tend : Tendsto S atTop (𝓝 w) := by
    have hmul := (continuous_const_mul (((p : ℚ_[p]) ^ γ)⁻¹)).continuousAt.tendsto.comp htend
    exact hmul.congr fun N ↦ by dsimp only [Function.comp_apply, S]; rw [← mul_assoc,
      inv_mul_cancel₀ hpowγ0, one_mul]
  have hc0_pos : 0 < (c 0 : ℕ) := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)
  have hc0_norm : ‖((c 0 : ℕ) : ℚ_[p])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := p)).mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
        (Nat.le_of_dvd hc0_pos hdvd).not_gt (c 0).2)
  have hnat_norm (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
    have h : ‖((n : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one (n : ℤ)
    simpa only [Int.cast_natCast] using h
  have hS_norm (N : ℕ) (hN : 1 ≤ N) : ‖S N‖ = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN
    induction m with
    | zero => simp [S, hc0_norm]
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
      dsimp only [S]; rw [Finset.sum_range_succ]
      set t := ((c (1 + m) : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (1 + m)
      have ht_lt : ‖t‖ < 1 := by
        dsimp only [t]; rw [norm_mul, norm_pow, Padic.norm_p]
        exact (mul_le_of_le_one_left (by positivity) (hnat_norm _)).trans_lt
          (pow_lt_one₀ (inv_nonneg.mpr (prime_pos p).le)
            (inv_lt_one_of_one_lt₀ (one_lt_prime_real p)) (by omega))
      rw [Padic.add_eq_max_of_ne (by rw [ih]; exact ht_lt.ne'), ih, max_eq_left ht_lt.le]
  have hw_norm : ‖w‖ = 1 := by
    have hnorm_tend : Tendsto (fun N : ℕ ↦ ‖S (N + 1)‖) atTop (𝓝 ‖w‖) :=
      (continuous_norm.tendsto w).comp (hw_tend.comp (tendsto_add_atTop_nat 1))
    simp_rw [hS_norm _ (Nat.le_add_left 1 _)] at hnorm_tend
    exact tendsto_nhds_unique hnorm_tend tendsto_const_nhds
  have hγ_eq : γ = γ₀ := by
    have hx_eq : x = (p : ℚ_[p]) ^ γ * w := by
      dsimp only [w]; rw [← mul_assoc, mul_inv_cancel₀ hpowγ0, one_mul]
    have hnx : ‖x‖ = (p : ℝ) ^ (-γ) := by
      rw [hx_eq, norm_mul, hw_norm, mul_one, Padic.norm_p_zpow]
    rw [Padic.norm_eq_zpow_neg_valuation hx] at hnx
    exact neg_injective ((zpow_right_inj₀ (prime_pos p) (one_lt_prime_real p).ne').mp hnx.symm)
  subst hγ_eq
  have hw_eq_u : w = (u : ℚ_[p]) := by dsimp only [w, u, y]; rw [mul_comm]
  let S_nat : ℕ → ℕ := fun N ↦ ∑ l ∈ Finset.range N, (c l : ℕ) * p ^ l
  have hS_nat_lt (N : ℕ) : S_nat N < p ^ N := by
    induction N with
    | zero => simp [S_nat]
    | succ N ih =>
      dsimp only [S_nat]; rw [Finset.sum_range_succ]
      calc S_nat N + (c N : ℕ) * p ^ N
        _ < p ^ N + (p - 1) * p ^ N :=
            Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (c N).2))
        _ = p ^ (N + 1) := by
            rw [Nat.sub_mul, one_mul, pow_succ',
              Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos)]
  have hS_eq_appr (N : ℕ) : S_nat N = u.appr N := by
    have htail_tend : Tendsto (fun M : ℕ ↦ S (M + N) - S N) atTop (𝓝 ((u : ℚ_[p]) - S N)) := by
      rw [← hw_eq_u]
      exact (hw_tend.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds
    have htail_le (M : ℕ) : ‖S (M + N) - S N‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        have hstep : S (M + 1 + N) - S N =
            (S (M + N) - S N) + ((c (M + N) : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (M + N) := by
          rw [show M + 1 + N = (M + N) + 1 by omega]
          dsimp only [S]; rw [Finset.sum_range_succ]; ring
        rw [hstep]
        refine (Padic.nonarchimedean _ _).trans (max_le ih ?_)
        rw [norm_mul, norm_pow, Padic.norm_p]
        have hpow_le : ((p : ℝ)⁻¹) ^ (M + N) ≤ (p : ℝ) ^ (-(N : ℤ)) := by
          rw [inv_eq_one_div, one_div, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
          exact zpow_le_zpow_right₀ (one_lt_prime_real p).le (by omega)
        exact (mul_le_of_le_one_left (by positivity) (hnat_norm _)).trans hpow_le
    have hlim_le : ‖(u : ℚ_[p]) - S N‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
      le_of_tendsto ((continuous_norm.tendsto _).comp htail_tend) (Eventually.of_forall htail_le)
    have hS_coe : S N = ((S_nat N : ℕ) : ℚ_[p]) := by simp [S, S_nat]
    rw [hS_coe] at hlim_le
    have hspan : u - (S_nat N : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ N} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp (by simpa [PadicInt.norm_def] using hlim_le)
    have hcongr : ((S_nat N : ℕ) : ZMod (p ^ N)) = (u.appr N : ZMod (p ^ N)) :=
      PadicInt.zmod_congr_of_sub_mem_span N u (S_nat N) (u.appr N) hspan (PadicInt.appr_spec N u)
    rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (hS_nat_lt N), Nat.mod_eq_of_lt (PadicInt.appr_lt u N)] at hcongr
  ext : 1
  · rfl
  · funext l; apply Fin.ext
    have hdiff : u.appr (l + 1) - u.appr l = (c l : ℕ) * p ^ l := by
      rw [← hS_eq_appr (l + 1), ← hS_eq_appr l]; dsimp only [S_nat]
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
    change (c l : ℕ) = (u.appr (l + 1) - u.appr l) / p ^ l
    rw [hdiff, Nat.mul_div_cancel _ (pow_pos (Fact.out : p.Prime).pos l)]

end BallsAndSeries

/-! ### Topological, Set-Theoretic, and Measure Properties of Balls and Spheres -/

section TopologyAndHaar

variable (p : ℕ) [Fact p.Prime]

/-- Monotonicity of central balls: $k \le m \implies B^k \subseteq B^m$. -/
theorem centralBall_mono {k m : ℤ} (hkm : k ≤ m) :
    centralBall p k ⊆ centralBall p m := fun _ hx ↦
  (mem_centralBall_iff p).mpr (((mem_centralBall_iff p).mp hx).trans
    (zpow_le_zpow_right₀ (one_lt_prime_real p).le hkm))

/-- Inclusion $B^k \subseteq B^{k+1}$ for all $k \in \mathbb{Z}$. -/
theorem centralBall_subset_succ (k : ℤ) : centralBall p k ⊆ centralBall p (k + 1) :=
  centralBall_mono p (by omega)

/-- Every central ball $B^k$ is open in $\mathbb{Q}_p$. -/
theorem isOpen_centralBall (k : ℤ) : IsOpen (centralBall p k) := by
  have heq : centralBall p k = Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]; exact IsUltrametricDist.isOpen_closedBall 0 (zpow_pos (prime_pos p) k).ne'

/-- Every central ball $B^k$ is closed in $\mathbb{Q}_p$. -/
theorem isClosed_centralBall (k : ℤ) : IsClosed (centralBall p k) := by
  have heq : centralBall p k = Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]; exact Metric.isClosed_closedBall

/-- Every central ball $B^k$ is compact in $\mathbb{Q}_p$. -/
theorem isCompact_centralBall (k : ℤ) : IsCompact (centralBall p k) := by
  have heq : centralBall p k = Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]; exact isCompact_closedBall 0 ((p : ℝ) ^ k)

/-- Every central ball $B^k$ is measurable in $\mathbb{Q}_p$. -/
theorem measurableSet_centralBall (k : ℤ) : MeasurableSet (centralBall p k) :=
  (isOpen_centralBall p k).measurableSet

/-- Every $p$-adic ball $B^k(a)$ is open in $\mathbb{Q}_p$. -/
theorem isOpen_padicBall (k : ℤ) (a : ℚ_[p]) : IsOpen (padicBall p k a) := by
  rw [padicBall_eq_vadd]; exact (isOpen_centralBall p k).vadd a

/-- Every $p$-adic ball $B^k(a)$ is closed in $\mathbb{Q}_p$. -/
theorem isClosed_padicBall (k : ℤ) (a : ℚ_[p]) : IsClosed (padicBall p k a) := by
  rw [padicBall_eq_vadd]; exact (isClosed_centralBall p k).vadd a

/-- Every $p$-adic ball $B^k(a)$ is compact in $\mathbb{Q}_p$. -/
theorem isCompact_padicBall (k : ℤ) (a : ℚ_[p]) : IsCompact (padicBall p k a) := by
  rw [padicBall_eq_vadd]; exact (isCompact_centralBall p k).vadd a

/-- Every $p$-adic ball $B^k(a)$ is measurable in $\mathbb{Q}_p$. -/
theorem measurableSet_padicBall (k : ℤ) (a : ℚ_[p]) : MeasurableSet (padicBall p k a) :=
  (isOpen_padicBall p k a).measurableSet

/-- Set-difference decomposition $S^k = B^k \setminus B^{k-1}$. -/
theorem centralSphere_eq_sdiff (k : ℤ) :
    centralSphere p k = centralBall p k \ centralBall p (k - 1) := by
  rw [centralSphere_eq_valuationSphere, TauCeti.valuationSphere_eq_sdiff,
    centralBall_eq_valuationBall, centralBall_eq_valuationBall]
  congr 2; omega

/-- Every central sphere $S^k$ is open in $\mathbb{Q}_p$. -/
theorem isOpen_centralSphere (k : ℤ) : IsOpen (centralSphere p k) := by
  rw [centralSphere_eq_sdiff]
  exact (isOpen_centralBall p k).sdiff (isClosed_centralBall p (k - 1))

/-- Every central sphere $S^k$ is closed in $\mathbb{Q}_p$. -/
theorem isClosed_centralSphere (k : ℤ) : IsClosed (centralSphere p k) := by
  rw [centralSphere_eq_sdiff]
  exact (isClosed_centralBall p k).sdiff (isOpen_centralBall p (k - 1))

/-- Every central sphere $S^k$ is compact in $\mathbb{Q}_p$. -/
theorem isCompact_centralSphere (k : ℤ) : IsCompact (centralSphere p k) := by
  rw [centralSphere_eq_sdiff]
  exact (isCompact_centralBall p k).diff (isOpen_centralBall p (k - 1))

/-- Every central sphere $S^k$ is measurable in $\mathbb{Q}_p$. -/
theorem measurableSet_centralSphere (k : ℤ) : MeasurableSet (centralSphere p k) :=
  (isOpen_centralSphere p k).measurableSet

/-- Every $p$-adic sphere $S^k(a)$ is open in $\mathbb{Q}_p$. -/
theorem isOpen_padicSphere (k : ℤ) (a : ℚ_[p]) : IsOpen (padicSphere p k a) := by
  rw [padicSphere_eq_vadd]; exact (isOpen_centralSphere p k).vadd a

/-- Every $p$-adic sphere $S^k(a)$ is closed in $\mathbb{Q}_p$. -/
theorem isClosed_padicSphere (k : ℤ) (a : ℚ_[p]) : IsClosed (padicSphere p k a) := by
  rw [padicSphere_eq_vadd]; exact (isClosed_centralSphere p k).vadd a

/-- Every $p$-adic sphere $S^k(a)$ is compact in $\mathbb{Q}_p$. -/
theorem isCompact_padicSphere (k : ℤ) (a : ℚ_[p]) : IsCompact (padicSphere p k a) := by
  rw [padicSphere_eq_vadd]; exact (isCompact_centralSphere p k).vadd a

/-- Every $p$-adic sphere $S^k(a)$ is measurable in $\mathbb{Q}_p$. -/
theorem measurableSet_padicSphere (k : ℤ) (a : ℚ_[p]) : MeasurableSet (padicSphere p k a) :=
  (isOpen_padicSphere p k a).measurableSet

/-- Neighborhood basis of $0 \in \mathbb{Q}_p$ given by central balls $\{B^k : k \in \mathbb{Z}\}$.
-/
theorem hasBasis_nhds_zero_centralBall :
    (𝓝 (0 : ℚ_[p])).HasBasis (fun _ : ℤ ↦ True) (centralBall p) := by
  rw [Filter.hasBasis_iff]
  intro U
  refine ⟨fun hU ↦ ?_, fun ⟨k, _, hk⟩ ↦
    Filter.mem_of_superset ((isOpen_centralBall p k).mem_nhds (zero_mem_centralBall p k)) hk⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨-(n : ℤ), trivial, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact ((mem_centralBall_iff p).mp hx).trans_lt hn

/-- Exhaustion $\bigcup_{k \in \mathbb{Z}} B^k = \mathbb{Q}_p$. -/
theorem iUnion_centralBall : (⋃ k : ℤ, centralBall p k) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_centralBall_iff, mem_univ, iff_true]
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨-x.valuation, (Padic.norm_eq_zpow_neg_valuation hx).le⟩

/-- Intersection $\bigcap_{k \in \mathbb{Z}} B^k = \{0\}$. -/
theorem iInter_centralBall : (⋂ k : ℤ, centralBall p k) = {0} := by
  ext x; simp only [mem_iInter, mem_centralBall_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun hx k ↦ by
    rw [hx, norm_zero]; exact zpow_nonneg (prime_pos p).le k⟩
  have h := hx (-x.valuation - 1)
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at h
  exact (zpow_lt_zpow_right₀ (one_lt_prime_real p) (by omega)).not_ge h

/-- Decomposition $\bigcup_{k \in \mathbb{Z}} S^k = \mathbb{Q}_p^*$. -/
theorem iUnion_centralSphere : (⋃ k : ℤ, centralSphere p k) = puncturedPadic p := by
  ext x; simp only [mem_iUnion, mem_centralSphere_iff, mem_puncturedPadic_iff]
  refine ⟨fun ⟨k, hk⟩ hx0 ↦ ?_, fun hx ↦ ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩⟩
  rw [hx0, norm_zero] at hk
  exact (zpow_pos (prime_pos p) k).ne hk

/-- Pairwise disjointness of the central spheres $\{S^k : k \in \mathbb{Z}\}$. -/
theorem pairwiseDisjoint_centralSphere :
    Pairwise (Function.onFun Disjoint (centralSphere p)) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij <|
    (zpow_right_inj₀ (prime_pos p) (one_lt_prime_real p).ne').mp
      (((mem_centralSphere_iff p).mp hxi).symm.trans ((mem_centralSphere_iff p).mp hxj))

/-- Every compact subset $K \subseteq \mathbb{Q}_p^*$ is contained in an annulus
$B^M \setminus B^m$ for some integers $m \le M$. -/
theorem exists_centralBall_annulus_of_isCompact_subset_puncturedPadic
    {K : Set ℚ_[p]} (hK : IsCompact K) (hK0 : K ⊆ puncturedPadic p) :
    ∃ m M : ℤ, m ≤ M ∧ K ⊆ centralBall p M \ centralBall p m := by
  have hcov : K ⊆ ⋃ k : ℤ, centralSphere p k := by rwa [iUnion_centralSphere]
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (centralSphere p) (isOpen_centralSphere p) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, le_rfl, fun x hx ↦ by exfalso; simpa using hs_cov hx⟩
  · refine ⟨s.min' hne - 1, s.max' hne, by have := s.min'_le _ (s.max'_mem hne); omega,
      fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨k, hks, hxk⟩
    have hnorm := (mem_centralSphere_iff p).mp hxk
    refine ⟨(mem_centralBall_iff p).mpr (hnorm ▸
      zpow_le_zpow_right₀ (one_lt_prime_real p).le (s.le_max' k hks)), fun hxm ↦ ?_⟩
    have hle := (mem_centralBall_iff p).mp hxm
    rw [hnorm] at hle
    exact (zpow_lt_zpow_right₀ (one_lt_prime_real p)
      (by have := s.min'_le k hks; omega)).not_ge hle

/-- Normalized additive Haar measure $dx$ on $\mathbb{Q}_p$ satisfying $|B^0| = 1$. -/
@[expose] noncomputable def padicHaar : Measure ℚ_[p] := TauCeti.localAddHaar ℚ_[p]

theorem padicHaar_def : padicHaar p = TauCeti.localAddHaar ℚ_[p] := rfl

instance instIsAddHaarMeasurePadicHaar : (padicHaar p).IsAddHaarMeasure := by
  rw [padicHaar_def]; infer_instance

instance instRegularPadicHaar : (padicHaar p).Regular := by
  rw [padicHaar_def]; infer_instance

instance instSigmaFinitePadicHaar : SigmaFinite (padicHaar p) := by
  rw [padicHaar_def]; infer_instance

/-- Open measurable embedding of $\mathbb{Q}_p^*$ into $\mathbb{Q}_p$. -/
theorem measurableEmbedding_puncturedPadicVal :
    MeasurableEmbedding (Subtype.val : PuncturedPadic p → ℚ_[p]) :=
  MeasurableEmbedding.subtype_coe (isClosed_singleton (x := (0 : ℚ_[p]))).isOpen_compl.measurableSet

/-- Singletons have measure zero under `padicHaar p`. -/
@[grind =]
theorem padicHaar_singleton (a : ℚ_[p]) : padicHaar p {a} = 0 := by
  rw [padicHaar_def]
  exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField _ a

/-- Almost every $x \in \mathbb{Q}_p$ with respect to `padicHaar p` is nonzero. -/
@[simp]
theorem padicHaar_compl_zero_ae : ({0}ᶜ : Set ℚ_[p]) ∈ ae (padicHaar p) := by
  rw [mem_ae_iff, compl_compl, padicHaar_singleton]

/-- Volume of the central ball $B^k$: $|B^k| = p^k$. -/
@[simp, grind =]
theorem padicHaar_centralBall (k : ℤ) : padicHaar p (centralBall p k) = (p : ℝ≥0∞) ^ k := by
  rw [padicHaar_def, centralBall_eq_valuationBall, TauCeti.localAddHaar_valuationBall,
    Padic.natCard_residueField p, neg_neg]

/-- Normalization $|B^0| = 1$. -/
@[grind =]
theorem padicHaar_centralBall_zero : padicHaar p (centralBall p 0) = 1 := by
  rw [padicHaar_centralBall, zpow_zero]

/-- Volume of any translated ball $B^k(a)$: $|B^k(a)| = p^k$. -/
@[simp, grind =]
theorem padicHaar_padicBall (k : ℤ) (a : ℚ_[p]) :
    padicHaar p (padicBall p k a) = (p : ℝ≥0∞) ^ k := by
  rw [padicBall_eq_vadd, measure_vadd, padicHaar_centralBall]

/-- Volume of the central sphere $S^k$: $|S^k| = p^k (1 - p^{-1})$. -/
@[simp, grind =]
theorem padicHaar_centralSphere (k : ℤ) :
    padicHaar p (centralSphere p k) = (p : ℝ≥0∞) ^ k * (1 - (p : ℝ≥0∞)⁻¹) := by
  rw [padicHaar_def, centralSphere_eq_valuationSphere, TauCeti.localAddHaar_valuationSphere,
    Padic.natCard_residueField p, neg_neg, mul_comm]

/-- Volume of any translated sphere $S^k(a)$: $|S^k(a)| = p^k (1 - p^{-1})$. -/
@[simp, grind =]
theorem padicHaar_padicSphere (k : ℤ) (a : ℚ_[p]) :
    padicHaar p (padicSphere p k a) = (p : ℝ≥0∞) ^ k * (1 - (p : ℝ≥0∞)⁻¹) := by
  rw [padicSphere_eq_vadd, measure_vadd, padicHaar_centralSphere]

/-- Restriction of `padicHaar p` to the punctured space $\mathbb{Q}_p^*$. -/
@[expose] noncomputable def puncturedHaar : Measure (PuncturedPadic p) :=
  (padicHaar p).comap (Subtype.val : PuncturedPadic p → ℚ_[p])

theorem puncturedHaar_def :
    puncturedHaar p = (padicHaar p).comap (Subtype.val : PuncturedPadic p → ℚ_[p]) := rfl

instance instSigmaFinitePuncturedHaar : SigmaFinite (puncturedHaar p) := by
  refine ⟨⟨{ set := fun n : ℕ ↦ (Subtype.val : PuncturedPadic p → ℚ_[p]) ⁻¹' centralBall p (n : ℤ)
             set_mem := fun _ ↦ trivial
             finite := fun n ↦ ?_
             spanning := ?_ }⟩⟩
  · change ((padicHaar p).comap (Subtype.val : PuncturedPadic p → ℚ_[p]))
        (Subtype.val ⁻¹' centralBall p (n : ℤ)) < ⊤
    rw [(measurableEmbedding_puncturedPadicVal p).comap_apply]
    refine (measure_mono (image_preimage_subset _ _)).trans_lt ?_
    rw [padicHaar_centralBall]
    exact (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (ENNReal.natCast_ne_top p) _).lt_top
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨(-(Subtype.val x).valuation).toNat, ?_⟩
    change Subtype.val x ∈ centralBall p ((-(Subtype.val x).valuation).toNat : ℤ)
    rw [mem_centralBall_iff]
    exact (Padic.norm_eq_zpow_neg_valuation x.2).trans_le
      (zpow_le_zpow_right₀ (one_lt_prime_real p).le (Int.self_le_toNat _))

/-- Multiplicative scaling of `padicHaar p`: $|c \cdot E| = \|c\|_p |E|$. -/
@[simp, grind =]
theorem padicHaar_smul (c : ℚ_[p]) (E : Set ℚ_[p]) :
    padicHaar p (c • E) = ENNReal.ofReal ‖c‖ * padicHaar p E := by
  rw [padicHaar_def, TauCeti.addHaar_smul_of_isNonarchimedeanLocalField]
  congr 1
  change (((TauCeti.normalizedAbsoluteValue ℚ_[p] c : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖c‖
  rw [Padic.normalizedAbsoluteValue_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg c)]
  rfl

/-- Pushforward of `padicHaar p` under left multiplication by $\tau \ne 0$:
$(x \mapsto \tau x)_* (dx) = \|\tau\|_p^{-1} \, dx$. -/
theorem map_mul_left_padicHaar {τ : ℚ_[p]} (hτ : τ ≠ 0) :
    (padicHaar p).map (τ * ·) = ENNReal.ofReal ‖τ‖⁻¹ • padicHaar p := by
  ext E hE
  rw [Measure.map_apply (continuous_const_mul τ).measurable hE, smul_apply, smul_eq_mul]
  have hpre : (τ * ·) ⁻¹' E = τ⁻¹ • E := by
    ext x; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    exact ⟨fun hx ↦ ⟨τ * x, hx, inv_mul_cancel_left₀ hτ x⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by rwa [mul_inv_cancel_left₀ hτ]⟩
  rw [hpre, padicHaar_smul, norm_inv]

/-- Change of variables for the Lebesgue integral under left multiplication by $\tau \ne 0$. -/
theorem lintegral_mul_left_padicHaar {τ : ℚ_[p]} (hτ : τ ≠ 0) (g : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ y, g y ∂(padicHaar p) = ENNReal.ofReal ‖τ‖ * ∫⁻ x, g (τ * x) ∂(padicHaar p) := by
  let e : ℚ_[p] ≃ₜ ℚ_[p] := Homeomorph.mulLeft₀ τ hτ
  have hmap : ∫⁻ x, g (τ * x) ∂(padicHaar p) = ∫⁻ y, g y ∂((padicHaar p).map (τ * ·)) :=
    (lintegral_map_equiv g e.toMeasurableEquiv).symm
  rw [hmap, map_mul_left_padicHaar p hτ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (norm_nonneg τ), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hτ),
    ENNReal.ofReal_one, one_mul]

/-- Change of variables for the Bochner integral under left multiplication by $\tau \ne 0$:
$\int_{\mathbb{Q}_p} g(y)\,dy = \|\tau\|_p \int_{\mathbb{Q}_p} g(\tau x)\,dx$. -/
theorem integral_mul_left_padicHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℚ_[p]} (hτ : τ ≠ 0) (g : ℚ_[p] → E) :
    ∫ y, g y ∂(padicHaar p) = ‖τ‖ • ∫ x, g (τ * x) ∂(padicHaar p) := by
  let e : ℚ_[p] ≃ₜ ℚ_[p] := Homeomorph.mulLeft₀ τ hτ
  have hmap : ∫ x, g (τ * x) ∂(padicHaar p) = ∫ y, g y ∂((padicHaar p).map (τ * ·)) :=
    (integral_map_equiv e.toMeasurableEquiv g).symm
  rw [hmap, map_mul_left_padicHaar p hτ, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg τ)), smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hτ), one_smul]

end TopologyAndHaar

/-! ### Schwartz Space $S(\mathbb{Q}_p)$ Properties -/

section SchwartzProperties

variable (p : ℕ) [Fact p.Prime]

private lemma exists_centralBall_superset_of_isCompact {K : Set ℚ_[p]} (hK : IsCompact K) :
    ∃ k : ℤ, K ⊆ centralBall p k := by
  have hcov : K ⊆ ⋃ k : ℤ, centralBall p k := by rw [iUnion_centralBall]; exact subset_univ K
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (centralBall p) (isOpen_centralBall p) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ by exfalso; simpa using hs_cov hx⟩
  · refine ⟨s.max' hne, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨k, hks, hxk⟩
    exact centralBall_mono p (s.le_max' k hks) hxk

/-- Property (1): every $\varphi \in S(\mathbb{Q}_p)$ is continuous. -/
theorem localSchwartz_continuous {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    Continuous φ :=
  (TauCeti.mem_localSchwartz_iff.mp hφ).1.continuous

/-- Property (2) (topological support): for every $\varphi \in S(\mathbb{Q}_p)$, there exists
$k \in \mathbb{Z}$ such that $\mathrm{tsupport}(\varphi) \subseteq B^k$. -/
theorem exists_tsupport_subset_centralBall_of_mem_localSchwartz
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    ∃ k : ℤ, tsupport φ ⊆ centralBall p k :=
  exists_centralBall_superset_of_isCompact p (TauCeti.mem_localSchwartz_iff.mp hφ).2.isCompact

/-- Property (2) (support): for every $\varphi \in S(\mathbb{Q}_p)$, there exists
$k \in \mathbb{Z}$ such that $\mathrm{supp}(\varphi) \subseteq B^k$. -/
theorem exists_support_subset_centralBall_of_mem_localSchwartz
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    ∃ k : ℤ, Function.support φ ⊆ centralBall p k := by
  obtain ⟨k, hk⟩ := exists_tsupport_subset_centralBall_of_mem_localSchwartz p hφ
  exact ⟨k, (subset_tsupport φ).trans hk⟩

/-- Property (3): for every $\varphi \in S(\mathbb{Q}_p)$, there exists $l \in \mathbb{Z}$ such
that $\varphi$ is constant on cosets of $B^l$, i.e., $\varphi(x + u) = \varphi(x)$ for all
$x \in \mathbb{Q}_p$ and $u \in B^l$. -/
theorem exists_coset_const_of_mem_localSchwartz
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    ∃ l : ℤ, ∀ x : ℚ_[p], ∀ u ∈ centralBall p l, φ (x + u) = φ x := by
  classical
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hlc, _⟩
  obtain ⟨K, hK_sub⟩ := exists_tsupport_subset_centralBall_of_mem_localSchwartz p hφ
  have hloc (x : ℚ_[p]) : ∃ m : ℤ, m ≤ K ∧ ∀ u ∈ centralBall p m, φ (x + u) = φ x := by
    have hnhds : {u : ℚ_[p] | φ (x + u) = φ x} ∈ 𝓝 (0 : ℚ_[p]) := by
      have hev : ∀ᶠ y in 𝓝 (x + (0 : ℚ_[p])), φ y = φ x := by
        rw [add_zero]; exact hlc.eventually_eq x
      exact ((continuous_const.add continuous_id).continuousAt (x := (0 : ℚ_[p]))).eventually hev
    obtain ⟨m₀, -, hm₀⟩ := (hasBasis_nhds_zero_centralBall p).mem_iff.mp hnhds
    exact ⟨min m₀ K, min_le_right m₀ K, fun u hu ↦ hm₀ (centralBall_mono p (min_le_left m₀ K) hu)⟩
  choose m hmK hm_eq using hloc
  obtain ⟨s, -, hs_cov⟩ := (isCompact_centralBall p K).elim_nhds_subcover
    (fun z ↦ padicBall p (m z) z) fun z _ ↦ (isOpen_padicBall p (m z) z).mem_nhds
      (by simp [padicBall, zpow_nonneg (prime_pos p).le])
  let l : ℤ := (insert (0 : ℚ_[p]) s).inf' (Finset.insert_nonempty 0 s) m
  have hlK : l ≤ K := (Finset.inf'_le m (Finset.mem_insert_self 0 s)).trans (hmK 0)
  refine ⟨l, fun x u hu ↦ ?_⟩
  have huK : u ∈ centralBall p K := centralBall_mono p hlK hu
  by_cases hxK : x ∈ centralBall p K
  · rcases mem_iUnion₂.mp (hs_cov hxK) with ⟨z, hzs, hxz⟩
    rw [padicBall_eq_vadd] at hxz; rcases hxz with ⟨v, hv, rfl⟩
    dsimp only; rw [vadd_eq_add]
    have hul : u ∈ centralBall p (m z) :=
      centralBall_mono p (Finset.inf'_le m (Finset.mem_insert_of_mem hzs)) hu
    rw [add_assoc, hm_eq z (v + u) (add_mem_centralBall p hv hul), hm_eq z v hv]
  · have hxuK : x + u ∉ centralBall p K := fun hxu ↦ hxK <| by
      simpa using add_mem_centralBall p hxu (neg_mem_centralBall p huK)
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxuK (hK_sub h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hK_sub h))]

private lemma exists_localSchwartz_sup_sub_le_on_centralBall
    {g : ℚ_[p] → ℂ} (hg_cont : Continuous g) {K : ℤ} (hK_sub : tsupport g ⊆ centralBall p K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ∈ TauCeti.localSchwartz ℚ_[p],
      Function.support φ ⊆ centralBall p K ∧
      ∀ x : ℚ_[p], ‖g x - φ x‖ ≤ (centralBall p K).indicator (fun _ ↦ δ) x := by
  classical
  have hloc (x : ℚ_[p]) : ∃ m : ℤ, m ≤ K ∧
      ∀ u ∈ centralBall p m, ‖g (x + u) - g x‖ < δ / 2 := by
    have hnhds : {u : ℚ_[p] | ‖g (x + u) - g x‖ < δ / 2} ∈ 𝓝 (0 : ℚ_[p]) := by
      have hev : ∀ᶠ y in 𝓝 (g (x + (0 : ℚ_[p]))), ‖y - g x‖ < δ / 2 := by
        rw [add_zero]
        filter_upwards [Metric.ball_mem_nhds (g x) (half_pos hδ)] with y hy
        rwa [Metric.mem_ball, dist_eq_norm] at hy
      exact ((hg_cont.comp (continuous_const.add continuous_id)).continuousAt
        (x := (0 : ℚ_[p]))).eventually hev
    obtain ⟨m₀, -, hm₀⟩ := (hasBasis_nhds_zero_centralBall p).mem_iff.mp hnhds
    exact ⟨min m₀ K, min_le_right m₀ K, fun u hu ↦ hm₀ (centralBall_mono p (min_le_left m₀ K) hu)⟩
  choose m hmK hm_lt using hloc
  obtain ⟨s₀, -, hs₀_cov⟩ := (isCompact_centralBall p K).elim_nhds_subcover
    (fun z ↦ padicBall p (m z) z) fun z _ ↦ (isOpen_padicBall p (m z) z).mem_nhds
      (by simp [padicBall, zpow_nonneg (prime_pos p).le])
  let l : ℤ := (insert (0 : ℚ_[p]) s₀).inf' (Finset.insert_nonempty 0 s₀) m
  have hlK : l ≤ K := (Finset.inf'_le m (Finset.mem_insert_self 0 s₀)).trans (hmK 0)
  have hunif (x : ℚ_[p]) (hxK : x ∈ centralBall p K) (u : ℚ_[p]) (hu : u ∈ centralBall p l) :
      ‖g (x + u) - g x‖ ≤ δ := by
    rcases mem_iUnion₂.mp (hs₀_cov hxK) with ⟨z, hzs, hxz⟩
    rw [padicBall_eq_vadd] at hxz; rcases hxz with ⟨v, hv, rfl⟩
    dsimp only; rw [vadd_eq_add, add_assoc]
    have hul : u ∈ centralBall p (m z) :=
      centralBall_mono p (Finset.inf'_le m (Finset.mem_insert_of_mem hzs)) hu
    calc ‖g (z + (v + u)) - g (z + v)‖
      _ = ‖(g (z + (v + u)) - g z) - (g (z + v) - g z)‖ := by ring_nf
      _ ≤ ‖g (z + (v + u)) - g z‖ + ‖g (z + v) - g z‖ := norm_sub_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add (hm_lt z (v + u) (add_mem_centralBall p hv hul)).le
          (hm_lt z v hv).le
      _ = δ := add_halves δ
  let Lsub := TauCeti.valuationBallAddSubgroup ℚ_[p] (-l)
  have hmem_Lsub {u : ℚ_[p]} : u ∈ Lsub ↔ u ∈ centralBall p l := by
    rw [TauCeti.mem_valuationBallAddSubgroup_iff, centralBall_eq_valuationBall]
  let q : ℚ_[p] → ℚ_[p] ⧸ Lsub := QuotientAddGroup.mk
  have hdisc : DiscreteTopology (ℚ_[p] ⧸ Lsub) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' centralBall p l = {(0 : ℚ_[p] ⧸ Lsub)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr (hmem_Lsub.mpr hx),
        fun hy ↦ hy ▸ ⟨0, zero_mem_centralBall p l, rfl⟩⟩
    rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ (isOpen_centralBall p l)
  have hfin_q : (q '' centralBall p K).Finite :=
    ((isCompact_centralBall p K).image continuous_quotient_mk').finite_of_discrete
  choose rep hrep_spec using (Quotient.exists_rep : ∀ c : ℚ_[p] ⧸ Lsub, ∃ a : ℚ_[p], q a = c)
  let s : Finset ℚ_[p] := hfin_q.toFinset.image rep
  have hs_in_K (a : ℚ_[p]) (ha : a ∈ s) : a ∈ centralBall p K := by
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    rcases hfin_q.mem_toFinset.mp hc with ⟨x, hxK, hqx⟩
    have hdiff : -(rep c) + x ∈ centralBall p l :=
      hmem_Lsub.mp (QuotientAddGroup.eq.mp ((hrep_spec c).trans hqx.symm))
    have hneg : -(-(rep c) + x) ∈ centralBall p K :=
      neg_mem_centralBall p (centralBall_mono p hlK hdiff)
    simpa using add_mem_centralBall p hxK hneg
  have hdisj (a b : ℚ_[p]) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
      Disjoint (padicBall p l a) (padicBall p l b) := by
    rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rw [padicBall_eq_vadd] at hxa hxb
    rcases hxa with ⟨ua, hua, rfl⟩; rcases hxb with ⟨ub, hub, heq⟩
    dsimp only at heq; rw [vadd_eq_add, vadd_eq_add] at heq
    have h1 : -rep ca + rep cb = ua - ub := by
      calc -rep ca + rep cb = (rep cb + ub) - rep ca - ub := by abel
        _ = (rep ca + ua) - rep ca - ub := by rw [heq]
        _ = ua - ub := by abel
    have hq_eq : q (rep ca) = q (rep cb) :=
      QuotientAddGroup.eq.mpr (h1 ▸ Lsub.sub_mem (hmem_Lsub.mpr hua) (hmem_Lsub.mpr hub))
    exact hab (congrArg rep ((hrep_spec ca).symm.trans (hq_eq.trans (hrep_spec cb))))
  have hcov (x : ℚ_[p]) (hxK : x ∈ centralBall p K) : ∃ a ∈ s, x ∈ padicBall p l a := by
    have hqx : q x ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨x, hxK, rfl⟩
    refine ⟨rep (q x), Finset.mem_image_of_mem rep hqx, ?_⟩
    rw [padicBall_eq_vadd, mem_vadd_set]
    refine ⟨-(rep (q x)) + x, hmem_Lsub.mp (QuotientAddGroup.eq.mp (hrep_spec (q x))), ?_⟩
    rw [vadd_eq_add]; abel
  let φ : ℚ_[p] → ℂ := ∑ a ∈ s, (padicBall p l a).indicator (fun _ ↦ g a)
  have hφ_mem : φ ∈ TauCeti.localSchwartz ℚ_[p] :=
    Submodule.sum_mem _ fun a _ ↦
      TauCeti.localSchwartz_indicator_isCompact_isOpen (isCompact_padicBall p l a)
        (isOpen_padicBall p l a) (g a)
  have hφ_supp : Function.support φ ⊆ centralBall p K := fun x hx ↦ by
    rw [Function.mem_support] at hx; by_contra hxK; refine hx ?_
    simp only [φ, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem (fun hxa ↦ hxK ?_) _
    rw [padicBall_eq_vadd] at hxa; rcases hxa with ⟨u, hu, rfl⟩
    exact add_mem_centralBall p (hs_in_K a ha) (centralBall_mono p hlK hu)
  refine ⟨φ, hφ_mem, hφ_supp, fun x ↦ ?_⟩
  by_cases hxK : x ∈ centralBall p K
  · rw [Set.indicator_of_mem hxK]
    rcases hcov x hxK with ⟨a, ha_s, hxa⟩
    have hφx : φ x = g a := by
      simp only [φ, Finset.sum_apply]; rw [Finset.sum_eq_single a]
      · exact Set.indicator_of_mem hxa _
      · intro b hb hba
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a b ha_s hb hba.symm) hxa) _
      · exact fun hnot ↦ (hnot ha_s).elim
    rw [hφx]; rw [padicBall_eq_vadd] at hxa; rcases hxa with ⟨u, hu, rfl⟩
    exact hunif a (hs_in_K a ha_s) u hu
  · rw [Set.indicator_of_notMem hxK,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hK_sub h)),
      Function.notMem_support.mp (fun h ↦ hxK (hφ_supp h)), sub_self, norm_zero]

/-- Property (4): the Schwartz space $S(\mathbb{Q}_p)$ is dense in $L^r(\mathbb{Q}_p)$ for every
$1 \le r < \infty$. -/
theorem dense_localSchwartz_lp {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] :
    Dense {g : Lp ℂ (ENNReal.ofReal r) (padicHaar p) |
      ∃ (φ : ℚ_[p] → ℂ) (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]),
        g = ((localSchwartz_continuous p hφ).memLp_of_hasCompactSupport
          (TauCeti.mem_localSchwartz_iff.mp hφ).2).toLp φ} := by
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mp Fact.out
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Metric.dense_iff]
  intro g ε hε
  let f₀ : ℚ_[p] → ℂ := (g : ℚ_[p] → ℂ)
  have hf₀_mem : MemLp f₀ (ENNReal.ofReal r) (padicHaar p) := Lp.memLp g
  have hε3_pos : 0 < ε / 3 := by linarith
  obtain ⟨g_c, hg_supp, hg_eLp, hg_cont, hg_mem⟩ :=
    hf₀_mem.exists_hasCompactSupport_eLpNorm_sub_le hr_top (ENNReal.ofReal_pos.mpr hε3_pos).ne'
  obtain ⟨M, hM_sub⟩ := exists_centralBall_superset_of_isCompact p hg_supp.isCompact
  set V : ℝ := ((padicHaar p) (centralBall p M)).toReal ^ (1 / r) + 1
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  set δ : ℝ := (ε / 3) / V
  have hδ_pos : 0 < δ := div_pos hε3_pos hV_pos
  obtain ⟨φ, hφ_mem, _, hφ_bound⟩ :=
    exists_localSchwartz_sup_sub_le_on_centralBall p hg_cont hM_sub hδ_pos
  have hφ_lp := (localSchwartz_continuous p hφ_mem).memLp_of_hasCompactSupport
    (p := ENNReal.ofReal r) (μ := padicHaar p) (TauCeti.mem_localSchwartz_iff.mp hφ_mem).2
  refine ⟨hφ_lp.toLp φ, ?_, ⟨φ, hφ_mem, rfl⟩⟩
  rw [Metric.mem_ball]
  have hd1 : dist (hg_mem.toLp g_c) g ≤ ε / 3 := by
    rw [← Lp.toLp_coeFn g hf₀_mem, dist_comm, dist_edist,
      Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_eLp).trans_eq
      (ENNReal.toReal_ofReal hε3_pos.le)
  have hd2 : dist (hφ_lp.toLp φ) (hg_mem.toLp g_c) ≤ ε / 3 := by
    rw [dist_comm, dist_edist, Lp.edist_toLp_toLp]
    have heLp_le : eLpNorm (g_c - φ) (ENNReal.ofReal r) (padicHaar p) ≤
        eLpNorm ((centralBall p M).indicator (fun _ : ℚ_[p] ↦ δ))
          (ENNReal.ofReal r) (padicHaar p) :=
      eLpNorm_mono_real (hg_mem.aestronglyMeasurable.sub hφ_lp.aestronglyMeasurable) fun x ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hδ_pos.le) x)]
          using hφ_bound x
    have hind_eq : eLpNorm ((centralBall p M).indicator (fun _ : ℚ_[p] ↦ δ))
        (ENNReal.ofReal r) (padicHaar p) =
        ENNReal.ofReal δ * (padicHaar p (centralBall p M)) ^ (1 / r) := by
      rw [eLpNorm_indicator_const (measurableSet_centralBall p M).nullMeasurableSet hr_ne0 hr_top,
        ENNReal.toReal_ofReal hr_pos.le, Real.eNorm_eq_ofReal hδ_pos.le]
    have hfin_M : padicHaar p (centralBall p M) ≠ ⊤ := by
      rw [padicHaar_centralBall]
      exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (ENNReal.natCast_ne_top p) M
    have hfin_rhs : ENNReal.ofReal δ * (padicHaar p (centralBall p M)) ^ (1 / r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_M)
    rw [hind_eq] at heLp_le
    calc (eLpNorm (g_c - φ) (ENNReal.ofReal r) (padicHaar p)).toReal
      _ ≤ (ENNReal.ofReal δ * (padicHaar p (centralBall p M)) ^ (1 / r)).toReal :=
          ENNReal.toReal_mono hfin_rhs heLp_le
      _ = δ * ((padicHaar p (centralBall p M)).toReal ^ (1 / r)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ENNReal.toReal_rpow]
      _ ≤ δ * V := mul_le_mul_of_nonneg_left (by dsimp only [V]; linarith) hδ_pos.le
      _ = ε / 3 := div_mul_cancel₀ (ε / 3) hV_pos.ne'
  exact (dist_triangle _ (hg_mem.toLp g_c) _).trans_lt ((add_le_add hd2 hd1).trans_lt (by linarith))

end SchwartzProperties

end Papers.arxiv_2303_11652
