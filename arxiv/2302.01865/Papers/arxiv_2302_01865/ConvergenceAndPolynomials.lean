module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Papers.arxiv_2302_01865.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Convergence, Rearrangements, and Bernoulli/Euler Dirichlet Identities

This module establishes the analytic convergence and polynomial Dirichlet-Hurwitz series identities
needed to evaluate $\mathcal{Z}_\pm(s, a, x)$ in Fox and Karamchedu (`arXiv:2302.01865`):

- Identity $\sum_{k \ge 1} \zeta(s, k) = \zeta(s - 1)$ for $\mathrm{Re}(s) > 2$ and Weierstrass
  M-test holomorphy of $\sum_{k \ge 1} \zeta(s, k)$ on $\Omega_\epsilon = \{s : \mathrm{Re}(s) >
  2 + \epsilon\}$;
- Absolute double-series convergence (`lem:absoluteconvergence`) and diagonal term rearrangement
  (`eq:shiftofphi`) for $\mathcal{Z}_\pm(s, a, x)$ when $a \in \mathbb{N}$, $x \ge 0$, and
  $\mathrm{Re}(s) > a + 2$;
- Iterated forward-difference recurrences for Bernoulli and Euler polynomials
  (`lem:BernoulliRecurrence`, `lem:EulerRecurrence`);
- Dirichlet-Hurwitz series evaluations for Bernoulli and Euler polynomials
  (`lem:DirichletSeriesBernoulli`, `lem:DirichletSeriesEuler`).

## Main declarations

- `summable_hurwitzZetaReal_nat_add`, `tsum_hurwitzZetaReal_nat_eq_riemannZeta_sub_one`,
  `differentiableOn_tsum_hurwitzZetaReal`: convergence, evaluation, and holomorphy of
  $\sum_{k \ge 1} \zeta(s, k)$.
- `summable_weightedHurwitz_double`, `weightedHurwitzAbs_le_riemannZeta`,
  `weightedHurwitzPlus_eq_tsum_triangular`, `weightedHurwitzMinus_eq_tsum_triangular`:
  Lemma 3 (`lem:absoluteconvergence`) and diagonal Fubini rearrangement (`eq:shiftofphi`).
- `bernoulliFun_add_one_eq`, `bernoulliFun_nat_add_add_one`,
  `aeval_bernoulli_nat_add_add_one`: Lemma 4 (`lem:BernoulliRecurrence`).
- `eulerFun_add_one_eq`, `neg_one_pow_mul_eulerFun_nat_add_add_one`,
  `neg_one_pow_mul_aeval_euler_nat_add_add_one`: Lemma 5 (`lem:EulerRecurrence`).
- `dirichlet_hurwitz_bernoulli`: Lemma 6 (`lem:DirichletSeriesBernoulli`).
- `dirichlet_hurwitz_euler`: Lemma 7 (`lem:DirichletSeriesEuler`, repaired to $L(1/2, s - \ell,
  x + 1)$).

## Source correspondence (`Hurwitz.tex`, `arXiv:2302.01865`)

- Section 1, `\label{eq:zetaidentity}` & `\label{eq:Mtest}` (lines 147–156):
  `tsum_hurwitzZetaReal_nat_eq_riemannZeta_sub_one`, `differentiableOn_tsum_hurwitzZetaReal`
- Section 2, Lemma 3 `\label{lem:absoluteconvergence}` & `\label{eq:shiftofphi}` (lines 250–280):
  `summable_weightedHurwitz_double`, `weightedHurwitzAbs_le_riemannZeta`,
  `weightedHurwitzPlus_eq_tsum_triangular`, `weightedHurwitzMinus_eq_tsum_triangular`
- Section 2, Lemma 4 `\label{lem:BernoulliRecurrence}` (lines 282–288):
  `bernoulliFun_add_one_eq`, `bernoulliFun_nat_add_add_one`, `aeval_bernoulli_nat_add_add_one`
- Section 2, Lemma 5 `\label{lem:EulerRecurrence}` (lines 290–296):
  `eulerFun_add_one_eq`, `neg_one_pow_mul_eulerFun_nat_add_add_one`,
  `neg_one_pow_mul_aeval_euler_nat_add_add_one`
- Section 2, Lemma 6 `\label{lem:DirichletSeriesBernoulli}` (lines 298–316):
  `dirichlet_hurwitz_bernoulli`
- Section 2, Lemma 7 `\label{lem:DirichletSeriesEuler}` (lines 318–338):
  `dirichlet_hurwitz_euler`

## Formalization notes

- In `Hurwitz.tex` (`arXiv:2302.01865`), Lemma 7 `\label{lem:DirichletSeriesEuler}` (lines 323,
  337) and Theorem 4 `\label{thm:alternatingcase}` (lines 195, 387) write
  $L(-1, s - \ell, x + 1)$ for $\sum_{k \ge 1} (-1)^{k+1} (k + x)^{-(s - \ell)}$; under Eq.
  `\label{eq:Lerch}` ($L(\lambda, s, x) = \sum_{n \ge 0} e^{2\pi i \lambda n}(n + x)^{-s}$),
  $(-1)^n = e^{2\pi i (1/2) n}$, so the first parameter is $\lambda = 1/2$ rather than $-1$.
-/

public section

open Complex Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section DoubleSeriesAndZetaIdentity

private def sigmaAntidiagonalEquiv : (Σ m : ℕ, ↥(Finset.antidiagonal m)) ≃ ℕ × ℕ where
  toFun p := p.2.1
  invFun q := ⟨q.1 + q.2, ⟨q, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := fun ⟨m, ⟨q, hq⟩⟩ ↦ by
    have hm : q.1 + q.2 = m := Finset.mem_antidiagonal.mp hq
    subst hm; rfl
  right_inv _ := rfl

private lemma tsum_prod_eq_tsum_range {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' m : ℕ, ∑ j ∈ Finset.range (m + 1), f (j, m - j) := by
  have hsig : Summable (fun p : (Σ m : ℕ, ↥(Finset.antidiagonal m)) ↦
      f (sigmaAntidiagonalEquiv p)) :=
    hf.comp_injective sigmaAntidiagonalEquiv.injective
  rw [← Equiv.tsum_eq sigmaAntidiagonalEquiv f,
    Summable.tsum_sigma' (fun m ↦ hsig.comp_injective sigma_mk_injective) hsig]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f (j, k)) m]
  simp only [sigmaAntidiagonalEquiv, Equiv.coe_fn_mk, Prod.mk.eta]
  exact Finset.sum_coe_sort (Finset.antidiagonal m) f

private lemma tsum_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k : ℕ, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k : ℕ, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_sum : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_sum : ∀ i ∈ s, Summable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Summable.tsum_add ha_sum (summable_sum hs_sum), ih hs_sum]

private lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ σ) := Real.summable_one_div_nat_rpow.mpr hσ
  refine ((summable_nat_add_iff 1).mpr h1).congr fun m ↦ ?_
  rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma summable_prod_rpow_neg {σ : ℝ} (hσ : 2 < σ) :
    Summable (fun p : ℕ × ℕ ↦ ((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hσ1 : 1 < σ - 1 := by linarith
  have hbase := summable_nat_add_one_rpow hσ1
  refine summable_of_sum_le (c := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)))
    (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun u ↦ ?_
  set R : ℕ := u.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
  let box : Finset (ℕ × ℕ) :=
    (Finset.range R).biUnion (fun m ↦ Finset.antidiagonal m)
  have husub : u ⊆ box := by
    intro p hp
    have hlt : p.1 + p.2 < R :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + q.2) hp)
    exact Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr hlt,
      Finset.mem_antidiagonal.mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range R : Set ℕ) Finset.antidiagonal := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))
  calc ∑ p ∈ u, ((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (-σ)
      ≤ ∑ p ∈ box, ((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg husub fun p _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ m ∈ Finset.range R, ∑ p ∈ Finset.antidiagonal m,
          ((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (-σ) := Finset.sum_biUnion hdisj
    _ = ∑ m ∈ Finset.range R, ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hconst : ∑ p ∈ Finset.antidiagonal m, ((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (-σ) =
            ∑ _ ∈ Finset.antidiagonal m, ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpm := Finset.mem_antidiagonal.mp hp
          congr 2; omega
        rw [hconst, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        conv_lhs => arg 1; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hpos]
        congr 1; ring
    _ ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(σ - 1)) :=
        hbase.sum_le_tsum (Finset.range R) fun m _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma norm_inv_add_cpow_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(1 : ℂ) / ((y : ℝ) : ℂ) ^ s‖ = y ^ (-s.re) := by
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy, one_div, Real.rpow_neg hy.le]

/-- Double summability of $(n + k + 1 + x)^{-s}$ over $(k, n) \in \mathbb{N} \times \mathbb{N}$
for $x \ge 0$ and $\mathrm{Re}(s) > 2$. -/
theorem summable_prod_inv_add_cpow {s : ℂ} (hs : 2 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun p : ℕ × ℕ ↦
      (1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s) := by
  refine Summable.of_norm_bounded (summable_prod_rpow_neg hs) fun p ↦ ?_
  have hpos : 0 < (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by positivity
  have hge : ((p.2 + p.1 + 1 : ℕ) : ℝ) ≤ (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by
    push_cast; linarith
  rw [norm_inv_add_cpow_eq hpos, Real.rpow_neg hpos.le,
    Real.rpow_neg (Nat.cast_nonneg _)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hge (by linarith))

/-- Summability of $\sum_{k \ge 1} \zeta(s, k + x)$ for $x \ge 0$ and $\mathrm{Re}(s) > 2$. -/
theorem summable_hurwitzZetaReal_nat_add {s : ℂ} (hs : 2 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
  have hprod := summable_prod_inv_add_cpow hs hx
  have hfib : HasSum (fun k : ℕ ↦
      ∑' n : ℕ, (1 : ℂ) / (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s)
      (∑' p : ℕ × ℕ, (1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s) :=
    hprod.hasSum.prod_fiberwise fun k ↦
      (hprod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).hasSum
  refine hfib.summable.congr fun k ↦ ?_
  have hkx : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
  rw [hurwitzZetaReal_eq_tsum (by linarith) hkx]
  refine tsum_congr fun n ↦ ?_
  congr 2; push_cast; ring

/-- Equation (`eq:zetaidentity`): $\sum_{k \ge 1} \zeta(s, k) = \zeta(s - 1)$ for all
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 2$. -/
theorem tsum_hurwitzZetaReal_nat_eq_riemannZeta_sub_one {s : ℂ} (hs : 2 < s.re) :
    (∑' k : ℕ, hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)) = riemannZeta (s - 1) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦
      (1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^ s) :=
    summable_prod_inv_add_cpow hs le_rfl
  have hLHS : (∑' k : ℕ, hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)) =
      ∑' p : ℕ × ℕ, (1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^ s := by
    rw [Summable.tsum_prod hprod]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [hurwitzZetaReal_eq_tsum (by linarith) hk]
    refine tsum_congr fun n ↦ ?_
    simp only [add_zero]
  rw [hLHS, tsum_prod_eq_tsum_range hprod]
  have hRHS : riemannZeta (s - 1) = ∑' m : ℕ, (1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ (s - 1) := by
    have hs1 : 1 < (s - 1).re := by simp; linarith
    rw [← hurwitzZetaReal_one (s - 1), hurwitzZetaReal_eq_tsum hs1 zero_lt_one]
    refine tsum_congr fun m ↦ ?_
    push_cast; rfl
  rw [hRHS]
  refine tsum_congr fun m ↦ ?_
  have hconst : ∑ j ∈ Finset.range (m + 1),
      (1 : ℂ) / ((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^ s =
      ∑ _ ∈ Finset.range (m + 1), (1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
      push_cast
      have hsub : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by exact_mod_cast Nat.sub_add_cancel hjm
      linear_combination hsub
    rw [hcast]
  rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [cpow_sub _ _ hm0, cpow_one]
  field_simp [hm0]

/-- Weierstrass M-test holomorphy (`eq:Mtest`): for every $\epsilon > 0$, the series
$s \mapsto \sum_{k \ge 1} \zeta(s, k)$ is complex differentiable on
$\Omega_\epsilon = \{s \in \mathbb{C} : \mathrm{Re}(s) > 2 + \epsilon\}$. -/
theorem differentiableOn_tsum_hurwitzZetaReal {ε : ℝ} (hε : 0 < ε) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, hurwitzZetaReal s ((k + 1 : ℕ) : ℝ))
      {s : ℂ | 2 + ε < s.re} := by
  let Ω : Set ℂ := {s : ℂ | 2 + ε < s.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  let u : ℕ → ℝ := fun k ↦ hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ)
  have hu : Summable u := by
    have hC := summable_hurwitzZetaReal_nat_add (s := ((2 + ε : ℝ) : ℂ)) (by simpa using hε) le_rfl
    have hC' : Summable (fun k : ℕ ↦ hurwitzZetaReal ((2 + ε : ℝ) : ℂ) ((k + 1 : ℕ) : ℝ)) := by
      simpa only [add_zero] using hC
    simp only [u, hurwitzZetaR_def]
    exact Complex.reCLM.summable hC'
  have hf_diff : ∀ k : ℕ,
      DifferentiableOn ℂ (fun s : ℂ ↦ hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)) Ω := by
    intro k
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have heq : (fun s : ℂ ↦ hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)) =
        fun s : ℂ ↦ lerchZeta 0 ((k + 1 : ℕ) : ℝ) s := by
      ext s; exact hurwitzZetaReal_def s _
    rw [heq]
    refine (differentiableOn_lerchZeta 0 hk).mono fun s (hs : 2 + ε < s.re) ↦ ?_
    refine ⟨by linarith, fun hs1 ↦ ?_⟩
    have : (1 : ℂ).re = s.re := congr_arg Complex.re hs1.symm
    simp at this; linarith
  have hbound : ∀ (k : ℕ) (s : ℂ), s ∈ Ω → ‖hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)‖ ≤ u k := by
    intro k s (hs : 2 + ε < s.re)
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    dsimp only [u]
    rw [hurwitzZetaReal_eq_tsum (by linarith) hk, hurwitzZetaR_eq_tsum (by linarith) hk]
    have hsum_norm :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n : ℝ) + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s‖) := by
      refine Summable.of_norm_bounded (summable_nat_add_one_rpow (by linarith : 1 < s.re))
        fun n ↦ ?_
      have hpos : 0 < (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
      have hge : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [norm_norm, norm_inv_add_cpow_eq hpos, Real.rpow_neg hpos.le,
        Real.rpow_neg (Nat.cast_nonneg _)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hge (by linarith))
    refine (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_le_tsum (fun n ↦ ?_) hsum_norm
        (hasSum_hurwitzZetaR (by linarith : 1 < 2 + ε) hk).summable)
    have hpos : 0 < (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    have hge1 : 1 ≤ (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [norm_inv_add_cpow_eq hpos, one_div, Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow_of_exponent_le hge1 hs.le)
  exact differentiableOn_tsum_of_summable_norm hu hf_diff hΩ hbound

end DoubleSeriesAndZetaIdentity

section AbsoluteConvergenceAndShift

/-- Lemma 3 (`lem:absoluteconvergence`): for $a \in \mathbb{N}$, $x \ge 0$, and $s \in \mathbb{C}$
with $\mathrm{Re}(s) > a + 2$, the double family $(k + x)^a / (n + k + x)^s$ is summable on
$\mathbb{N} \times \mathbb{N}$. -/
theorem summable_weightedHurwitz_double {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun p : ℕ × ℕ ↦
      (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
        (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s) := by
  have hbase := summable_prod_rpow_neg (σ := s.re - a) (by linarith)
  refine Summable.of_norm_bounded hbase fun p ↦ ?_
  have hkpos : 0 < ((p.1 + 1 : ℕ) : ℝ) + x := by positivity
  have hdenpos : 0 < (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by positivity
  have hle : ((p.1 + 1 : ℕ) : ℝ) + x ≤ (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by linarith
  have hge : ((p.2 + p.1 + 1 : ℕ) : ℝ) ≤ (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by
    push_cast; linarith
  have hnum_eq : (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) = ((((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) := by
    push_cast; rfl
  rw [norm_div, norm_pow, hnum_eq, Complex.norm_real, Real.norm_of_nonneg hkpos.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hdenpos, Real.rpow_neg (Nat.cast_nonneg _)]
  calc (((p.1 + 1 : ℕ) : ℝ) + x) ^ a / ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ s.re
      ≤ ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ a /
          ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ s.re :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hkpos.le hle a)
          (Real.rpow_pos_of_pos hdenpos _).le
    _ = ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ (-(s.re - a)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hdenpos]
        congr 1; ring
    _ ≤ (((p.2 + p.1 + 1 : ℕ) : ℝ) ^ (s.re - a))⁻¹ := by
        rw [Real.rpow_neg hdenpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hge (by linarith))

/-- Lemma 3 (`lem:absoluteconvergence`, explicit majorant bound): for $a \in \mathbb{N}$, $x \ge 0$,
and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$, $\mathrm{abs}(\mathcal{Z}_\pm(s, a, x)) \le
\zeta(\mathrm{Re}(s) - a - 1) < \infty$. -/
theorem weightedHurwitzAbs_le_riemannZeta {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzAbs s a x ≤ (riemannZeta ((s.re - a - 1 : ℝ) : ℂ)).re := by
  have hre_gt : 2 < (((s.re - a : ℝ) : ℂ)).re := by simp; linarith
  have hprod := (summable_weightedHurwitz_double hs hx).norm
  have hzeta := tsum_hurwitzZetaReal_nat_eq_riemannZeta_sub_one
    (s := ((s.re - a : ℝ) : ℂ)) hre_gt
  have hzeta_re := congr_arg Complex.re hzeta
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub] at hzeta_re
  have hsum_hz0 := summable_hurwitzZetaReal_nat_add (s := ((s.re - a : ℝ) : ℂ)) hre_gt le_rfl
  have hsum_hz : Summable (fun k : ℕ ↦ hurwitzZetaReal ((s.re - a : ℝ) : ℂ) ((k + 1 : ℕ) : ℝ)) := by
    simpa only [add_zero] using hsum_hz0
  have hprod_id := summable_prod_inv_add_cpow (s := ((s.re - a : ℝ) : ℂ)) hre_gt le_rfl
  have hid_eq : (∑' k : ℕ, hurwitzZetaReal ((s.re - a : ℝ) : ℂ) ((k + 1 : ℕ) : ℝ)).re =
      ∑' p : ℕ × ℕ, Complex.reCLM ((1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^
        ((s.re - a : ℝ) : ℂ)) := by
    have h1 : (∑' k : ℕ, hurwitzZetaReal ((s.re - a : ℝ) : ℂ) ((k + 1 : ℕ) : ℝ)) =
        ∑' p : ℕ × ℕ, (1 : ℂ) / (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^
          ((s.re - a : ℝ) : ℂ) := by
      rw [Summable.tsum_prod hprod_id]
      refine tsum_congr fun k ↦ ?_
      have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [hurwitzZetaReal_eq_tsum (by linarith) hk]
      refine tsum_congr fun n ↦ ?_; simp only [add_zero]
    rw [← Complex.reCLM_apply, h1, Complex.reCLM.map_tsum hprod_id]
  rw [weightedHurwitzAbs_def, ← Summable.tsum_prod hprod, ← hzeta_re, hid_eq]
  refine hprod.tsum_le_tsum (fun p ↦ ?_) (Complex.reCLM.summable hprod_id)
  have hkpos : 0 < ((p.1 + 1 : ℕ) : ℝ) + x := by positivity
  have hdenpos : 0 < (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by positivity
  have hle : ((p.1 + 1 : ℕ) : ℝ) + x ≤ (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by linarith
  have hge : (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 ≤ (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x := by
    linarith
  have hpos0 : 0 < (p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 := by positivity
  have hnum_eq : (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) = ((((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) := by
    push_cast; rfl
  rw [norm_div, norm_pow, hnum_eq, Complex.norm_real, Real.norm_of_nonneg hkpos.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hdenpos, Complex.reCLM_apply, one_div]
  have hre_rhs : (((((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0 : ℝ) : ℂ) ^
      ((s.re - a : ℝ) : ℂ))⁻¹).re = ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0) ^ (-(s.re - a)) := by
    rw [← Complex.ofReal_cpow hpos0.le, ← Complex.ofReal_inv, Complex.ofReal_re,
      Real.rpow_neg hpos0.le]
  rw [hre_rhs]
  calc (((p.1 + 1 : ℕ) : ℝ) + x) ^ a / ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ s.re
      ≤ ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ a /
          ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ s.re :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hkpos.le hle a)
          (Real.rpow_pos_of_pos hdenpos _).le
    _ = ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x) ^ (-(s.re - a)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hdenpos]; congr 1; ring
    _ ≤ ((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 0) ^ (-(s.re - a)) := by
        rw [Real.rpow_neg hdenpos.le, Real.rpow_neg hpos0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos0 _)
          (Real.rpow_le_rpow hpos0.le hge (by linarith))

/-- Lemma 3 (`lem:absoluteconvergence`, inner and outer summability): for $a \in \mathbb{N}$,
$x \ge 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$, every inner series and the
iterated outer series defining $\mathrm{abs}(\mathcal{Z}_\pm(s, a, x))$ are summable. -/
theorem summable_weightedHurwitzAbs {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    (∀ k : ℕ, Summable (fun n : ℕ ↦
      ‖(((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
        (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖)) ∧
    Summable (fun k : ℕ ↦ ∑' n : ℕ,
      ‖(((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
        (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    ‖(((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
      (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖
  have hprod : Summable F := (summable_weightedHurwitz_double hs hx).norm
  have hinner : ∀ k : ℕ, Summable (fun n : ℕ ↦ F (k, n)) := fun k ↦
    hprod.comp_injective (i := fun n : ℕ ↦ (k, n)) fun _ _ h ↦ (Prod.mk.inj h).2
  have houter : Summable (fun k : ℕ ↦ ∑' n : ℕ, F (k, n)) :=
    (hprod.hasSum.prod_fiberwise (g := fun k : ℕ ↦ ∑' n : ℕ, F (k, n))
      fun k ↦ (hinner k).hasSum).summable
  exact ⟨hinner, houter⟩

/-- Triangular Fubini rearrangement (`eq:shiftofphi`, non-alternating): for $a \in \mathbb{N}$,
$x \ge 0$, and $\mathrm{Re}(s) > a + 2$,
$\mathcal{Z}_+(s, a, x) = \sum_{m \ge 1} \frac{\sum_{j=1}^m (j + x)^a}{(m + x)^s}$. -/
theorem weightedHurwitzPlus_eq_tsum_triangular {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzPlus s a x =
      ∑' m : ℕ,
        (∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
          (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by
  have hprod := summable_weightedHurwitz_double hs hx
  have hLHS : weightedHurwitzPlus s a x =
      ∑' p : ℕ × ℕ,
        (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
          (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s := by
    rw [Summable.tsum_prod hprod, weightedHurwitzPlus_def]
    refine tsum_congr fun k ↦ ?_
    have hkpos : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
    rw [hurwitzZetaReal_eq_tsum (by linarith) hkpos, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [div_eq_mul_inv, one_mul, add_assoc]
  rw [hLHS, tsum_prod_eq_tsum_range hprod]
  refine tsum_congr fun m ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hden : (((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + x : ℝ) : ℂ)) =
      (((m + 1 : ℕ) : ℝ) + x : ℂ) := by
    push_cast
    have hsub : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by exact_mod_cast Nat.sub_add_cancel hjm
    linear_combination hsub
  rw [hden]

/-- Triangular Fubini rearrangement (`eq:shiftofphi`, alternating): for $a \in \mathbb{N}$,
$x \ge 0$, and $\mathrm{Re}(s) > a + 2$,
$\mathcal{Z}_-(s, a, x) = \sum_{m \ge 1} \frac{\sum_{j=1}^m (-1)^j (j + x)^a}{(m + x)^s}$. -/
theorem weightedHurwitzMinus_eq_tsum_triangular {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzMinus s a x =
      ∑' m : ℕ,
        (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
          (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by
  have hprod_base := summable_weightedHurwitz_double hs hx
  have hprod : Summable (fun p : ℕ × ℕ ↦
      (-1 : ℂ) ^ (p.1 + 1) * (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
        (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s) := by
    refine Summable.of_norm_bounded hprod_base.norm fun p ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
  have hLHS : weightedHurwitzMinus s a x =
      ∑' p : ℕ × ℕ,
        (-1 : ℂ) ^ (p.1 + 1) * (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
          (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s := by
    rw [Summable.tsum_prod hprod, weightedHurwitzMinus_def]
    refine tsum_congr fun k ↦ ?_
    have hkpos : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
    rw [hurwitzZetaReal_eq_tsum (by linarith) hkpos, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [div_eq_mul_inv, one_mul, add_assoc]
  rw [hLHS, tsum_prod_eq_tsum_range hprod]
  refine tsum_congr fun m ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hden : (((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + x : ℝ) : ℂ)) =
      (((m + 1 : ℕ) : ℝ) + x : ℂ) := by
    push_cast
    have hsub : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by exact_mod_cast Nat.sub_add_cancel hjm
    linear_combination hsub
  rw [hden]

end AbsoluteConvergenceAndShift

section PolynomialRecurrences

/-- Lemma 4 (`lem:BernoulliRecurrence`, unit step on $\mathbb{R}$):
$B_a(x + 1) = a x^{a - 1} + B_a(x)$. -/
theorem bernoulliFun_add_one_eq (a : ℕ) (x : ℝ) :
    bernoulliFun a (x + 1) = (a : ℝ) * x ^ (a - 1) + bernoulliFun a x := by
  rw [bernoulliFun_add_one, add_comm]

/-- Lemma 4 (`lem:BernoulliRecurrence`, iterated step on $\mathbb{R}$):
$B_a(k + x + 1) = B_a(x) + a \sum_{j=0}^k (j + x)^{a - 1}$. -/
theorem bernoulliFun_nat_add_add_one (a k : ℕ) (x : ℝ) :
    bernoulliFun a ((k : ℝ) + x + 1) =
      bernoulliFun a x + (a : ℝ) * ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + x) ^ (a - 1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [bernoulliFun_add_one]
  | succ k ih =>
    have hstep : (((k + 1 : ℕ) : ℝ) + x + 1) = ((k : ℝ) + x + 1) + 1 := by push_cast; ring
    have hrange : k + 1 + 1 = (k + 1) + 1 := rfl
    rw [hstep, bernoulliFun_add_one, ih, hrange,
      Finset.sum_range_succ (fun j : ℕ ↦ ((j : ℝ) + x) ^ (a - 1)) (k + 1), mul_add, ← add_assoc]
    congr 2; push_cast; ring

/-- Complex-evaluated version of Lemma 4 (`lem:BernoulliRecurrence`):
$B_a(k + x + 1) = B_a(x) + a \sum_{j=0}^k (j + x)^{a - 1}$ in $\mathbb{C}$. -/
theorem aeval_bernoulli_nat_add_add_one (a k : ℕ) (x : ℝ) :
    Polynomial.aeval (((k : ℝ) + x + 1 : ℝ) : ℂ) (Polynomial.bernoulli a) =
      Polynomial.aeval (x : ℂ) (Polynomial.bernoulli a) +
        (a : ℂ) * ∑ j ∈ Finset.range (k + 1), (((j : ℝ) + x : ℝ) : ℂ) ^ (a - 1) := by
  have hR := congr_arg (fun r : ℝ ↦ (r : ℂ)) (bernoulliFun_nat_add_add_one a k x)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    ofReal_bernoulliFun_eq_aeval, ofReal_bernoulliFun_eq_aeval] at hR
  push_cast at hR ⊢
  exact hR

/-- Lemma 5 (`lem:EulerRecurrence`, unit step on $\mathbb{R}$):
$E_a(x + 1) = 2 x^a - E_a(x)$. -/
theorem eulerFun_add_one_eq (a : ℕ) (x : ℝ) :
    eulerFun a (x + 1) = 2 * x ^ a - eulerFun a x :=
  eq_sub_of_add_eq (eulerFun_add_one_add a x)

/-- Lemma 5 (`lem:EulerRecurrence`, iterated alternating step on $\mathbb{R}$):
$(-1)^k E_a(k + x + 1) = E_a(x + 1) + 2 \sum_{j=1}^k (-1)^j (j + x)^a$. -/
theorem neg_one_pow_mul_eulerFun_nat_add_add_one (a k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * eulerFun a ((k : ℝ) + x + 1) =
      eulerFun a (x + 1) +
        2 * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x) ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (((k + 1 : ℕ) : ℝ) + x + 1) = ((k : ℝ) + x + 1) + 1 := by push_cast; ring
    rw [hstep, eulerFun_add_one_eq, Finset.sum_range_succ, mul_add]
    have hpow : (-1 : ℝ) ^ (k + 1) *
        (2 * ((k : ℝ) + x + 1) ^ a - eulerFun a ((k : ℝ) + x + 1)) =
        2 * ((-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + x) ^ a) +
          (-1 : ℝ) ^ k * eulerFun a ((k : ℝ) + x + 1) := by
      have harg : ((k : ℝ) + x + 1) = (((k + 1 : ℕ) : ℝ) + x) := by push_cast; ring
      rw [harg, pow_succ (-1 : ℝ) k]; ring
    rw [hpow, ih]; ring

/-- Complex-evaluated unit step for Euler polynomials: $E_a(z + 1) = 2 z^a - E_a(z)$. -/
theorem aeval_euler_add_one_eq (a : ℕ) (z : ℂ) :
    Polynomial.aeval (z + 1) (Polynomial.euler a) =
      2 * z ^ a - Polynomial.aeval z (Polynomial.euler a) :=
  eq_sub_of_add_eq (Polynomial.aeval_euler_add_one_add a z)

/-- Lemma 5 (`lem:EulerRecurrence`, iterated alternating step in $\mathbb{C}$):
$(-1)^k E_a(k + x + 1) = E_a(x + 1) + 2 \sum_{j=1}^k (-1)^j (j + x)^a$. -/
theorem neg_one_pow_mul_aeval_euler_nat_add_add_one (a k : ℕ) (x : ℝ) :
    (-1 : ℂ) ^ k * Polynomial.aeval (((k : ℝ) + x + 1 : ℝ) : ℂ) (Polynomial.euler a) =
      Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) +
        2 * ∑ j ∈ Finset.range k, (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((((k + 1 : ℕ) : ℝ) + x + 1 : ℝ) : ℂ) =
        (((k : ℝ) + x + 1 : ℝ) : ℂ) + 1 := by push_cast; ring
    rw [hstep, aeval_euler_add_one_eq, Finset.sum_range_succ, mul_add]
    have hpow : (-1 : ℂ) ^ (k + 1) *
        (2 * (((k : ℝ) + x + 1 : ℝ) : ℂ) ^ a -
          Polynomial.aeval (((k : ℝ) + x + 1 : ℝ) : ℂ) (Polynomial.euler a)) =
        2 * ((-1 : ℂ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a) +
          (-1 : ℂ) ^ k * Polynomial.aeval (((k : ℝ) + x + 1 : ℝ) : ℂ) (Polynomial.euler a) := by
      have harg : (((k : ℝ) + x + 1 : ℝ) : ℂ) = (((k + 1 : ℕ) : ℝ) + x : ℂ) := by push_cast; ring
      rw [harg, pow_succ (-1 : ℂ) k]; ring
    rw [hpow, ih]; ring

end PolynomialRecurrences

section DirichletHurwitzIdentities

/-- Expansion of $B_a(z)$ in terms of positive Bernoulli numbers $B'_j$ (with $B'_1 = +1/2$):
$B_a(z) = -a z^{a - 1} + \sum_{j=0}^a \binom{a}{j} B'_j z^{a - j}$. -/
theorem aeval_bernoulli_eq_neg_mul_add_sum_bernoulli' (a : ℕ) (z : ℂ) :
    Polynomial.aeval z (Polynomial.bernoulli a) =
      -(a : ℂ) * z ^ (a - 1) +
        ∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) * (bernoulli' j : ℂ) * z ^ (a - j) := by
  rw [Polynomial.bernoulli, map_sum]
  simp only [Polynomial.aeval_monomial, map_mul, map_natCast]
  cases a with
  | zero => simp
  | succ b =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      _root_.bernoulli_zero, bernoulli'_zero, Rat.cast_one, one_mul, Nat.succ_sub_succ_eq_sub]
    have htail :
        (∑ x ∈ Finset.range b,
          (algebraMap ℚ ℂ (_root_.bernoulli (x + 1 + 1)) *
            ((b + 1).choose (x + 1 + 1) : ℂ)) * z ^ (b - (x + 1))) =
        ∑ x ∈ Finset.range b,
          ((b + 1).choose (x + 1 + 1) : ℂ) * (bernoulli' (x + 1 + 1) : ℂ) *
            z ^ (b - (x + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      simp only [eq_ratCast]; ring
    have hb1 : algebraMap ℚ ℂ (_root_.bernoulli 1) = (-1 / 2 : ℂ) := by
      rw [_root_.bernoulli_one]; simp only [eq_ratCast]; push_cast; ring
    have hb1' : (bernoulli' 1 : ℂ) = (1 / 2 : ℂ) := by
      rw [bernoulli'_one]; push_cast; ring
    rw [htail, hb1, hb1', Nat.choose_one_right]
    simp only [eq_ratCast]
    push_cast
    ring

/-- Lemma 6 (`lem:DirichletSeriesBernoulli`): for $a \in \mathbb{N}$, $x \ge 0$, and
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 1$ (in particular $\mathrm{Re}(s) > a + 2$),
$\sum_{k \ge 1} \frac{B_a(k + x)}{(k + x)^s} = -a \zeta(s - a + 1, x + 1) +
\sum_{j=0}^a \binom{a}{j} B'_j \zeta(s - a + j, x + 1)$. -/
theorem dirichlet_hurwitz_bernoulli {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 1 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ,
      Polynomial.aeval (((k + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli a) /
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
      -(a : ℂ) * hurwitzZetaReal (s - a + 1) (x + 1) +
        ∑ j ∈ Finset.range (a + 1),
          (a.choose j : ℂ) * (bernoulli' j : ℂ) * hurwitzZetaReal (s - a + j) (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hterm_pow : ∀ (m : ℕ) (k : ℕ),
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ m / (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s =
        1 / (((k : ℝ) + (x + 1) : ℝ) : ℂ) ^ (s - (m : ℂ)) := by
    intro m k
    have harg : (((k + 1 : ℕ) : ℝ) + x : ℂ) = (((k : ℝ) + (x + 1) : ℝ) : ℂ) := by push_cast; ring
    have hkx : (((k : ℝ) + (x + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [harg, cpow_sub _ _ hkx, cpow_natCast]
    field_simp [hkx]
  have hsum_pow : ∀ (m : ℕ), m ≤ a →
      Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ m / (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    intro m hm
    simp_rw [hterm_pow m]
    have hre : 1 < (s - (m : ℂ)).re := by
      simp only [sub_re, natCast_re]
      have : (m : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hm
      linarith
    exact (hasSum_hurwitzZetaReal hre hx1).summable
  have htsum_pow : ∀ (m : ℕ), m ≤ a →
      (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ m / (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
        hurwitzZetaReal (s - (m : ℂ)) (x + 1) := by
    intro m hm
    simp_rw [hterm_pow m]
    have hre : 1 < (s - (m : ℂ)).re := by
      simp only [sub_re, natCast_re]
      have : (m : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hm
      linarith
    exact (hasSum_hurwitzZetaReal hre hx1).tsum_eq
  have hrewrite :
      (fun k : ℕ ↦
        Polynomial.aeval (((k + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli a) /
          (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
      fun k : ℕ ↦
        (-(a : ℂ)) * ((((k + 1 : ℕ) : ℝ) + x : ℂ) ^ (a - 1) /
          (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) +
        ∑ j ∈ Finset.range (a + 1),
          ((a.choose j : ℂ) * (bernoulli' j : ℂ)) *
            ((((k + 1 : ℕ) : ℝ) + x : ℂ) ^ (a - j) / (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    ext k
    rw [aeval_bernoulli_eq_neg_mul_add_sum_bernoulli', add_div, Finset.sum_div]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite, Summable.tsum_add ((hsum_pow (a - 1) (Nat.sub_le a 1)).mul_left _)
      (summable_sum fun j _ ↦
        (hsum_pow (a - j) (Nat.sub_le a j)).mul_left _),
    tsum_mul_left, tsum_finset_sum_complex _ _ fun j _ ↦
      (hsum_pow (a - j) (Nat.sub_le a j)).mul_left _]
  have hfirst :
      -(a : ℂ) * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ (a - 1) /
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s =
      -(a : ℂ) * hurwitzZetaReal (s - a + 1) (x + 1) := by
    cases a with
    | zero => simp
    | succ b =>
      rw [Nat.add_sub_cancel, htsum_pow b (Nat.le_succ b)]
      congr 2; push_cast; ring
  rw [hfirst]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [tsum_mul_left, htsum_pow (a - j) (Nat.sub_le a j)]
  have hexp2 : s - ((a - j : ℕ) : ℂ) = s - a + j := by
    rw [Nat.cast_sub hja]; ring
  rw [hexp2]

/-- Binomial expansion of $E_a(z + 1)$ in terms of classical Euler numbers $E_j$:
$E_a(z + 1) = \sum_{j=0}^a \sum_{\ell=0}^{a-j} \frac{E_j}{2^{a-\ell}} \binom{a}{j}
\binom{a - j}{\ell} z^\ell$. -/
theorem aeval_euler_add_one_eq_sum_eulerNumber (a : ℕ) (z : ℂ) :
    Polynomial.aeval (z + 1) (Polynomial.euler a) =
      ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a - j + 1),
        ((eulerNumber j : ℂ) / (2 : ℂ) ^ (a - l)) *
          (a.choose j : ℂ) * ((a - j).choose l : ℂ) * z ^ l := by
  have hsplit : z + 1 = algebraMap ℚ ℂ (1 / 2) + (z + algebraMap ℚ ℂ (1 / 2)) := by
    simp only [eq_ratCast]; push_cast; ring
  rw [hsplit, Polynomial.aeval_euler_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hej : Polynomial.aeval (algebraMap ℚ ℂ (1 / 2)) (Polynomial.euler j) =
      (eulerNumber j : ℂ) / (2 : ℂ) ^ j := by
    rw [eulerNumber_def, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    simp only [eq_ratCast]; push_cast
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    field_simp [h2]
  rw [hej, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hla : l ≤ a - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hhalf : (algebraMap ℚ ℂ (1 / 2)) ^ (a - j - l) = 1 / (2 : ℂ) ^ (a - j - l) := by
    simp only [eq_ratCast]; push_cast; rw [one_div_pow]
  rw [hhalf]
  have h2pow : (2 : ℂ) ^ j * (2 : ℂ) ^ (a - j - l) = (2 : ℂ) ^ (a - l) := by
    rw [← pow_add]; congr 1; omega
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2ajl : (2 : ℂ) ^ (a - j - l) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [← h2pow]
  field_simp [h2j, h2ajl]

/-- Lemma 7 (`lem:DirichletSeriesEuler`, repaired to $\lambda = 1/2$): for $a \in \mathbb{N}$,
$x \ge 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$,
$\sum_{k \ge 1} \frac{(-1)^{k+1} E_a(k + x + 1)}{(k + x)^s} =
\sum_{j=0}^a \sum_{\ell=0}^{a-j} \frac{E_j}{2^{a-\ell}} \binom{a}{j} \binom{a - j}{\ell}
L(1/2, s - \ell, x + 1)$. -/
theorem dirichlet_hurwitz_euler {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ,
      (-1 : ℂ) ^ (k + 2) *
        Polynomial.aeval (((k + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) /
          (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
      ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a - j + 1),
        ((eulerNumber j : ℂ) / (2 : ℂ) ^ (a - l)) *
          (a.choose j : ℂ) * ((a - j).choose l : ℂ) *
            lerchZetaPaper (1 / 2) (s - l) (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hterm_pow : ∀ (l k : ℕ),
      (-1 : ℂ) ^ (k + 2) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ l /
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s =
      Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) * (k : ℂ)) /
        (((k : ℝ) + (x + 1) : ℝ) : ℂ) ^ (s - (l : ℂ)) := by
    intro l k
    have hexp :
        Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) * (k : ℂ)) = (-1 : ℂ) ^ (k + 2) := by
      have harg_pi : 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) * (k : ℂ) =
          (k : ℂ) * ((π : ℂ) * I) := by push_cast; ring
      rw [harg_pi, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, neg_one_sq, mul_one]
    have harg : (((k + 1 : ℕ) : ℝ) + x : ℂ) = (((k : ℝ) + (x + 1) : ℝ) : ℂ) := by push_cast; ring
    have hkx : (((k : ℝ) + (x + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hexp, harg, cpow_sub _ _ hkx, cpow_natCast]
    field_simp [hkx]
  have hsum_pow : ∀ (l : ℕ), l ≤ a →
      Summable (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 2) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ l /
          (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    intro l hl
    simp_rw [hterm_pow l]
    have hre : 1 < (s - (l : ℂ)).re := by
      simp only [sub_re, natCast_re]
      have : (l : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hl
      linarith
    exact (hasSum_lerchZetaPaper (lam := 1 / 2) hre hx1).summable
  have htsum_pow : ∀ (l : ℕ), l ≤ a →
      (∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ l /
        (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
      lerchZetaPaper (1 / 2) (s - (l : ℂ)) (x + 1) := by
    intro l hl
    simp_rw [hterm_pow l]
    have hre : 1 < (s - (l : ℂ)).re := by
      simp only [sub_re, natCast_re]
      have : (l : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hl
      linarith
    exact (hasSum_lerchZetaPaper (lam := 1 / 2) hre hx1).tsum_eq
  have hrewrite :
      (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 2) *
          Polynomial.aeval (((k + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) /
            (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
      fun k : ℕ ↦
        ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a - j + 1),
          (((eulerNumber j : ℂ) / (2 : ℂ) ^ (a - l)) *
            (a.choose j : ℂ) * ((a - j).choose l : ℂ)) *
            ((-1 : ℂ) ^ (k + 2) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ l /
              (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    ext k
    rw [aeval_euler_add_one_eq_sum_eulerNumber, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrewrite, tsum_finset_sum_complex _ _ fun j hj ↦ summable_sum fun l hl ↦
    (hsum_pow l (by
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hla : l ≤ a - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      omega)).mul_left _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [tsum_finset_sum_complex _ _ fun l hl ↦
    (hsum_pow l (by
      have hla : l ≤ a - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      omega)).mul_left _]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hla : l ≤ a - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [tsum_mul_left, htsum_pow l (by omega)]

end DirichletHurwitzIdentities

end Papers.arxiv_2302_01865
