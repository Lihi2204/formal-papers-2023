module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v1), https://arxiv.org/abs/2310.01591v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWPowers
public import Papers.arxiv_2310_01591.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subcritical Erdős–Rényi Tree-Size Distribution, Generating Function, and Moments

This module establishes the foundational identities for the degree distribution, the
tree-component size distribution $P(S = s)$, its probability generating function $H(u)$,
its moments and variance, the size-biased pair distribution $\widehat{P}(S = s)$, expected tree
counts, and percolation duality in subcritical Erdős–Rényi networks from Barak Budnick,
Ofer Biham, and Eytan Katzav, *The distribution of shortest path lengths on trees of a given size
in subcritical Erdős–Rényi networks* (`arXiv:2310.01591v1`, Phys. Rev. E 108, 044310, 2023).

## Source correspondence

- `erPoissonDegreeProb_nonneg`, `erPoissonDegreeProb_zero_param`, `hasSum_erPoissonDegreeProb`,
  `tsum_erPoissonDegreeProb`, `hasSum_mul_erPoissonDegreeProb`,
  `tsum_mul_erPoissonDegreeProb`: Eq. (1).
- `percolationDuality_subcritical`: Section I percolation duality $c' = c(1 - g) < 1$ with
  $c' e^{-c'} = c e^{-c}$.
- `mul_exp_neg_lt_exp_neg_one`, `neg_lambertW_neg_mul_exp_neg`, `summable_erTreeSizeGenFun`,
  `hasSum_erTreeSizeGenFun`, `erTreeSizeGenFun_closedForm`: Appendix A Eqs. (A1)–(A11)
  (`\label{eq:Gsu}`–`\label{eq:Gsu7}`).
- `erTreeSizeProb_nonneg`, `erTreeSizeProb_zero_param`, `tsum_erTreeSizeProb`: Eq. (2).
- `hasDerivAt_erTreeSizeGenFun`, `hasDerivAt_erTreeSizeGenFun_deriv`,
  `tsum_mul_erTreeSizeProb`, `erExpectedTreeCount_mul_erMeanTreeSize`,
  `tsum_mul_sub_one_erTreeSizeProb`, `tsum_sq_erTreeSizeProb`, `tsum_var_erTreeSizeProb`:
  Eqs. (3)–(5) and Appendix A Eqs. (A12)–(A15).
- `tsum_choose_two_erTreeSizeProb`, `erPairTreeSizeProb_eq_choose_two_div`,
  `erPairTreeSizeProb_nonneg`, `tsum_erPairTreeSizeProb`: Eqs. (14)–(17) and Appendix A Eq. (A16).
- `erExpectedTreeCount_mul_erTreeSizeProb`: Eqs. (33)–(34).
-/

public section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Section I.1: Poisson Degree Distribution (Eq. 1) -/

/-- Nonnegativity of the Poisson asymptotic degree distribution $P(K = k)$ for $c \ge 0$. -/
theorem erPoissonDegreeProb_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ erPoissonDegreeProb c k := by
  rw [erPoissonDegreeProb_def]
  positivity

/-- At $c = 0$, the Poisson degree distribution degenerates to $\delta_{k, 0}$. -/
theorem erPoissonDegreeProb_zero_param (k : ℕ) :
    erPoissonDegreeProb 0 k = if k = 0 then 1 else 0 := by
  rw [erPoissonDegreeProb_def]
  cases k with
  | zero => simp
  | succ j => simp

/-- Summability with total mass $1$ for the Poisson degree distribution (Eq. 1). -/
theorem hasSum_erPoissonDegreeProb (c : ℝ) : HasSum (erPoissonDegreeProb c) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp c).mul_left (Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ] at h
  have h1 : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at h
  refine h.congr_fun fun k ↦ ?_
  rw [erPoissonDegreeProb_def]
  ring

/-- Summability of `erPoissonDegreeProb c`. -/
theorem summable_erPoissonDegreeProb (c : ℝ) : Summable (erPoissonDegreeProb c) :=
  (hasSum_erPoissonDegreeProb c).summable

/-- Normalization $\sum_{k=0}^{\infty} P(K = k) = 1$ (Eq. 1). -/
theorem tsum_erPoissonDegreeProb (c : ℝ) : ∑' k : ℕ, erPoissonDegreeProb c k = 1 :=
  (hasSum_erPoissonDegreeProb c).tsum_eq

/-- Mean degree identity $\sum_{k=0}^{\infty} k P(K = k) = c$ (Eq. 1). -/
theorem hasSum_mul_erPoissonDegreeProb (c : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * erPoissonDegreeProb c k) c := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_erPoissonDegreeProb c).mul_left c
  rw [mul_one] at h
  refine h.congr_fun fun j ↦ ?_
  rw [erPoissonDegreeProb_def, erPoissonDegreeProb_def, Nat.factorial_succ, Nat.cast_mul,
    pow_succ']
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

/-- Mean degree $\sum_{k=0}^{\infty} k P(K = k) = c$ (Eq. 1). -/
theorem tsum_mul_erPoissonDegreeProb (c : ℝ) :
    ∑' k : ℕ, (k : ℝ) * erPoissonDegreeProb c k = c :=
  (hasSum_mul_erPoissonDegreeProb c).tsum_eq

/-! ### Section I.2: Percolation Duality and Subcritical Parameter Bounds -/

/-- **Percolation duality** for Erdős–Rényi networks: if $c > 1$ and $g > 0$ satisfies the
giant-component self-consistency equation $1 - g = e^{-c g}$ (so $g < 1$ automatically), then
the dual mean degree $c' = c(1 - g)$ lies in $(0, 1)$ and satisfies $c' e^{-c'} = c e^{-c}$. -/
theorem percolationDuality_subcritical {c g : ℝ} (hc : 1 < c) (hg0 : 0 < g)
    (hgc : 1 - g = Real.exp (-c * g)) :
    0 < c * (1 - g) ∧ c * (1 - g) < 1 ∧
      (c * (1 - g)) * Real.exp (-(c * (1 - g))) = c * Real.exp (-c) := by
  set c' : ℝ := c * (1 - g)
  have hc0 : 0 < c := zero_lt_one.trans hc
  have h1g : 0 < 1 - g := hgc ▸ Real.exp_pos (-c * g)
  have hc'0 : 0 < c' := mul_pos hc0 h1g
  have hdual : c' * Real.exp (-c') = c * Real.exp (-c) := by
    have hexp : Real.exp (-c') = Real.exp (c * g) * Real.exp (-c) := by
      rw [← Real.exp_add]; congr 1; simp only [c']; ring
    have hprod : (1 - g) * Real.exp (c * g) = 1 := by
      rw [hgc, ← Real.exp_add, show -c * g + c * g = 0 by ring, Real.exp_zero]
    calc
      c' * Real.exp (-c') = c * ((1 - g) * Real.exp (c * g)) * Real.exp (-c) := by
        rw [hexp]; simp only [c']; ring
      _ = c * Real.exp (-c) := by rw [hprod]; ring
  have hc'1 : c' < 1 := by
    by_contra hge
    push Not at hge
    have hlog_eq : Real.log c' - c' = Real.log c - c := by
      have h1 := congrArg Real.log hdual
      rw [Real.log_mul hc'0.ne' (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul hc0.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
      linarith
    rcases eq_or_lt_of_le hge with h1 | hgt1
    · rw [← h1, Real.log_one] at hlog_eq
      linarith [Real.log_lt_sub_one_of_pos hc0 hc.ne']
    · have hc'ltc : c' < c := by
        simpa [c'] using mul_lt_mul_of_pos_left (show 1 - g < 1 by linarith) hc0
      have hratio_gt : 1 < c / c' := (one_lt_div hc'0).mpr hc'ltc
      have hlog_ratio := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hratio_gt) hratio_gt.ne'
      rw [Real.log_div hc0.ne' hc'0.ne'] at hlog_ratio
      have hdiv_le : c / c' - 1 ≤ c - c' := by
        rw [div_sub_one hc'0.ne', div_le_iff₀ hc'0]; nlinarith
      linarith
  exact ⟨hc'0, hc'1, hdual⟩

/-- Subcritical convergence radius bound $c e^{-c} < e^{-1}$ for $0 < c < 1$. -/
theorem mul_exp_neg_lt_exp_neg_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c * Real.exp (-c) < Real.exp (-1) := by
  have hexp : c < Real.exp (c - 1) := by
    calc
      c = Real.exp (Real.log c) := (Real.exp_log hc0).symm
      _ < Real.exp (c - 1) := Real.exp_lt_exp.mpr (Real.log_lt_sub_one_of_pos hc0 hc1.ne)
  calc
    c * Real.exp (-c) < Real.exp (c - 1) * Real.exp (-c) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos (-c))
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- Absolute convergence radius bound $|c e^{-c}| < e^{-1}$ for $0 < c < 1$. -/
theorem abs_mul_exp_neg_lt_exp_neg_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    |c * Real.exp (-c)| < Real.exp (-1) := by
  rw [abs_of_pos (mul_pos hc0 (Real.exp_pos (-c)))]
  exact mul_exp_neg_lt_exp_neg_one hc0 hc1

/-- Principal Lambert-$W$ inversion $-W_0(-c e^{-c}) = c$ for $0 \le c \le 1$. -/
theorem neg_lambertW_neg_mul_exp_neg {c : ℝ} (hc1 : c ≤ 1) :
    -Real.lambertW (-(c * Real.exp (-c))) = c := by
  have h := Real.lambertW_mul_exp_self (w := -c) (by linarith)
  rw [show -c * Real.exp (-c) = -(c * Real.exp (-c)) by ring] at h
  linarith

/-! ### Section I.3 & Appendix A: Generating Function $H(u)$ and Normalization of $P(S = s)$ -/

private lemma term_erTreeSizeGenFun_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (u : ℝ) (s : ℕ) :
    u ^ s * erTreeSizeProb c s =
      (2 / (c * (2 - c))) * Real.cayleyUnrootedTreeTerm s (u * c * Real.exp (-c)) := by
  have hcne : c ≠ 0 := hc0.ne'
  have h2c : 2 - c ≠ 0 := by linarith
  rcases s with _ | _ | k
  · simp [erTreeSizeProb_def, Real.cayleyUnrootedTreeTerm_def]
  · rw [erTreeSizeProb_def, Real.cayleyUnrootedTreeTerm_def]; simp [hcne]; field_simp [hcne, h2c]
  · set s : ℕ := k + 2
    rw [erTreeSizeProb_def, Real.cayleyUnrootedTreeTerm_def]
    simp only [show s ≠ 0 by omega, show s ≠ 1 by omega, ↓reduceIte, hcne]
    have hpow_c : c * c ^ (s - 1) = c ^ s := by
      rw [← pow_succ', show s - 1 + 1 = s by omega]
    have hexp_s : Real.exp (-c * (s : ℝ)) = (Real.exp (-c)) ^ s := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_s, mul_pow, mul_pow]
    field_simp [hcne, h2c, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))]
    calc
      u ^ s * c ^ (s - 1) * c = u ^ s * (c * c ^ (s - 1)) := by ring
      _ = u ^ s * c ^ s := by rw [hpow_c]

/-- Summability of the tree-size probability generating series $H(u) = \sum_{s=1}^{\infty} u^s
P(S = s)$ on $|u c e^{-c}| < e^{-1}$ (Appendix A Eq. A1). -/
theorem summable_erTreeSizeGenFun {c u : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hu : |u * c * Real.exp (-c)| < Real.exp (-1)) :
    Summable fun s : ℕ ↦ u ^ s * erTreeSizeProb c s := by
  have h := (Real.summable_cayleyUnrootedTreeTerm hu).mul_left (2 / (c * (2 - c)))
  exact h.congr fun s ↦ (term_erTreeSizeGenFun_eq hc0 hc1 u s).symm

/-- `HasSum` evaluation of $H(u)$ on $|u c e^{-c}| < e^{-1}$ (Appendix A Eqs. A1–A10,
`\label{eq:Gsu}`–`\label{eq:Gsu7}`). -/
theorem hasSum_erTreeSizeGenFun {c u : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hu : |u * c * Real.exp (-c)| < Real.exp (-1)) :
    HasSum (fun s : ℕ ↦ u ^ s * erTreeSizeProb c s)
      (-(1 / (c * (2 - c))) *
        ((Real.lambertW (-u * c * Real.exp (-c))) ^ 2 +
          2 * Real.lambertW (-u * c * Real.exp (-c)))) := by
  have h := (Real.hasSum_cayleyUnrootedTreeTerm hu).mul_left (2 / (c * (2 - c)))
  have harg : -(u * c * Real.exp (-c)) = -u * c * Real.exp (-c) := by ring
  rw [harg] at h
  have hval :
      (2 / (c * (2 - c))) *
          (-Real.lambertW (-u * c * Real.exp (-c)) -
            (1 / 2 : ℝ) * (-Real.lambertW (-u * c * Real.exp (-c))) ^ 2) =
        -(1 / (c * (2 - c))) *
          ((Real.lambertW (-u * c * Real.exp (-c))) ^ 2 +
            2 * Real.lambertW (-u * c * Real.exp (-c))) := by ring
  rw [hval] at h
  exact h.congr_fun fun s ↦ term_erTreeSizeGenFun_eq hc0 hc1 u s

/-- Closed-form Lambert-$W$ expression for the tree-size generating function $H(u)$ on
$|u c e^{-c}| < e^{-1}$ (Appendix A Eq. A11). -/
theorem erTreeSizeGenFun_closedForm {c u : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hu : |u * c * Real.exp (-c)| < Real.exp (-1)) :
    erTreeSizeGenFun c u =
      -(1 / (c * (2 - c))) *
        ((Real.lambertW (-u * c * Real.exp (-c))) ^ 2 +
          2 * Real.lambertW (-u * c * Real.exp (-c))) :=
  (hasSum_erTreeSizeGenFun hc0 hc1 hu).tsum_eq

/-- Nonnegativity of $P(S = s)$ for $0 \le c < 1$ (Eq. 2). -/
theorem erTreeSizeProb_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (s : ℕ) :
    0 ≤ erTreeSizeProb c s := by
  rw [erTreeSizeProb_def]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [hs0, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hs0, hc, ↓reduceIte]
      have h2c : 0 < 2 - c := by linarith
      positivity

/-- At $c = 0$, the tree-size distribution degenerates to $\delta_{s, 1}$ (Eq. 2). -/
theorem erTreeSizeProb_zero_param (s : ℕ) :
    erTreeSizeProb 0 s = if s = 1 then 1 else 0 := by
  rw [erTreeSizeProb_def]
  cases s with
  | zero => simp
  | succ j => simp

/-- Normalization $\sum_{s=0}^{\infty} P(S = s) = 1$ for $0 \le c < 1$ (Eq. 2). -/
theorem tsum_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, erTreeSizeProb c s = 1 := by
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · simp_rw [erTreeSizeProb_zero_param]
    exact tsum_ite_eq 1 (fun _ : ℕ ↦ (1 : ℝ))
  · have hu : |(1 : ℝ) * c * Real.exp (-c)| < Real.exp (-1) := by
      simpa using abs_mul_exp_neg_lt_exp_neg_one hcpos hc1
    have hH := erTreeSizeGenFun_closedForm hcpos hc1 hu
    rw [erTreeSizeGenFun_def] at hH
    simp only [one_pow, one_mul, neg_mul] at hH
    rw [hH]
    have hW : Real.lambertW (-(c * Real.exp (-c))) = -c := by
      linarith [neg_lambertW_neg_mul_exp_neg hc1.le]
    rw [hW]
    have hcne : c ≠ 0 := hcpos.ne'
    have h2c : 2 - c ≠ 0 := by linarith
    field_simp [hcne, h2c]
    ring

/-! ### Section I.4 & Appendix A: Derivatives of $H(u)$ and Moments of $P(S = s)$ -/

private noncomputable def closedGenFun (c u : ℝ) : ℝ :=
  -(1 / (c * (2 - c))) *
    ((Real.lambertW (-u * c * Real.exp (-c))) ^ 2 +
      2 * Real.lambertW (-u * c * Real.exp (-c)))

private noncomputable def closedGenFunDeriv (c u : ℝ) : ℝ :=
  (2 * Real.exp (-c) / (2 - c)) * Real.exp (-Real.lambertW (-u * c * Real.exp (-c)))

private lemma hasDerivAt_lambertW_neg_mul {u : ℝ} (c : ℝ)
    (hu : |u * c * Real.exp (-c)| < Real.exp (-1)) :
    HasDerivAt (fun t : ℝ ↦ Real.lambertW (-t * c * Real.exp (-c)))
      ((Real.exp (-Real.lambertW (-u * c * Real.exp (-c))) /
        (1 + Real.lambertW (-u * c * Real.exp (-c)))) * (-c * Real.exp (-c))) u := by
  have hx : -Real.exp (-1) < -u * c * Real.exp (-c) := by
    have habs : |-u * c * Real.exp (-c)| < Real.exp (-1) := by
      have heq : -u * c * Real.exp (-c) = -(u * c * Real.exp (-c)) := by ring
      rw [heq, abs_neg]
      exact hu
    exact (abs_lt.mp habs).1
  have hinner : HasDerivAt (fun t : ℝ ↦ -t * c * Real.exp (-c)) (-c * Real.exp (-c)) u := by
    convert ((hasDerivAt_id' u).neg.mul_const c).mul_const (Real.exp (-c)) using 1
    ring
  exact (Real.hasDerivAt_lambertW hx).comp u hinner

/-- First derivative of the closed-form generating function $H(u)$ on $|u c e^{-c}| < e^{-1}$
(Appendix A Eqs. A11–A12). -/
theorem hasDerivAt_erTreeSizeGenFun {c u : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hu : |u * c * Real.exp (-c)| < Real.exp (-1)) :
    HasDerivAt (erTreeSizeGenFun c)
      ((2 * Real.exp (-c) / (2 - c)) * Real.exp (-Real.lambertW (-u * c * Real.exp (-c)))) u := by
  have hW := hasDerivAt_lambertW_neg_mul c hu
  have hclosed : HasDerivAt (closedGenFun c) (closedGenFunDeriv c u) u := by
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ (Real.lambertW (-t * c * Real.exp (-c))) ^ 2 +
          2 * Real.lambertW (-t * c * Real.exp (-c)))
        ((2 * Real.lambertW (-u * c * Real.exp (-c)) + 2) *
          ((Real.exp (-Real.lambertW (-u * c * Real.exp (-c))) /
            (1 + Real.lambertW (-u * c * Real.exp (-c)))) * (-c * Real.exp (-c)))) u := by
      convert (hW.pow 2).add (hW.const_mul 2) using 1
      ring
    have hscale :
        HasDerivAt (closedGenFun c)
          (-(1 / (c * (2 - c))) *
            ((2 * Real.lambertW (-u * c * Real.exp (-c)) + 2) *
              ((Real.exp (-Real.lambertW (-u * c * Real.exp (-c))) /
                (1 + Real.lambertW (-u * c * Real.exp (-c)))) * (-c * Real.exp (-c))))) u :=
      hpoly.const_mul (-(1 / (c * (2 - c))))
    have hx : -Real.exp (-1) < -u * c * Real.exp (-c) := by
      have habs : |-u * c * Real.exp (-c)| < Real.exp (-1) := by
        have heq : -u * c * Real.exp (-c) = -(u * c * Real.exp (-c)) := by ring
        rw [heq, abs_neg]
        exact hu
      exact (abs_lt.mp habs).1
    have h1W : 1 + Real.lambertW (-u * c * Real.exp (-c)) ≠ 0 := by
      linarith [Real.lambertW_neg_one_lt hx]
    have hcne : c ≠ 0 := hc0.ne'
    have h2c : 2 - c ≠ 0 := by linarith
    convert hscale using 1
    dsimp only [closedGenFunDeriv]
    have hW_arg : Real.lambertW (-u * c * Real.exp (-c)) =
        Real.lambertW (-(c * Real.exp (-c) * u)) := by
      congr 1
      ring
    rw [hW_arg]
    have h1W' : 1 + Real.lambertW (-(c * Real.exp (-c) * u)) ≠ 0 := by
      rwa [← hW_arg]
    field_simp [h1W', hcne, h2c]
    ring
  refine hclosed.congr_of_eventuallyEq ?_
  have hcont : Continuous fun t : ℝ ↦ |t * c * Real.exp (-c)| := by fun_prop
  have hev : ∀ᶠ t in 𝓝 u, |t * c * Real.exp (-c)| < Real.exp (-1) :=
    hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)
  filter_upwards [hev] with t ht
  exact erTreeSizeGenFun_closedForm hc0 hc1 ht

/-- Second derivative of $H(u)$ at $u = 1$: $H''(1) = \frac{2c}{(1 - c)(2 - c)}$
(Appendix A Eq. A13). -/
theorem hasDerivAt_erTreeSizeGenFun_deriv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (fun u : ℝ ↦ (2 * Real.exp (-c) / (2 - c)) *
      Real.exp (-Real.lambertW (-u * c * Real.exp (-c))))
      (2 * c / ((1 - c) * (2 - c))) 1 := by
  have hu1 : |(1 : ℝ) * c * Real.exp (-c)| < Real.exp (-1) := by
    simpa using abs_mul_exp_neg_lt_exp_neg_one hc0 hc1
  have hW := hasDerivAt_lambertW_neg_mul c hu1
  have hexp := (hW.neg.exp).const_mul (2 * Real.exp (-c) / (2 - c))
  have hW1 : Real.lambertW (-(1 : ℝ) * c * Real.exp (-c)) = -c := by
    have harg : -(1 : ℝ) * c * Real.exp (-c) = -(c * Real.exp (-c)) := by ring
    rw [harg]
    linarith [neg_lambertW_neg_mul_exp_neg hc1.le]
  rw [hW1] at hexp
  have h1c : 1 - c ≠ 0 := by linarith
  have h2c : 2 - c ≠ 0 := by linarith
  have hexp_prod : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : -(-c) = c := neg_neg c
  rw [hneg] at hexp
  convert hexp using 1
  have hW1' : (-fun t : ℝ ↦ Real.lambertW (-t * c * Real.exp (-c))) 1 = c := by
    change -Real.lambertW (-(1 : ℝ) * c * Real.exp (-c)) = c
    rw [hW1, neg_neg]
  rw [hW1']
  field_simp [h1c, h2c]
  rw [← sub_eq_add_neg, mul_assoc (1 - c), mul_div_cancel_left₀ _ h1c]
  calc
    (1 : ℝ) = (Real.exp (-c) * Real.exp c) ^ 2 := by rw [hexp_prod, one_pow]
    _ = Real.exp (-c) ^ 2 * Real.exp c ^ 2 := by ring

private lemma summable_pow_mul_erTreeSizeProb_bound {c r : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hr1 : 1 < r) (hrx : r * (c * Real.exp (-c)) < Real.exp (-1)) :
    Summable fun s : ℕ ↦ (s : ℝ) ^ 2 * r ^ s * erTreeSizeProb c s := by
  set x₀ : ℝ := c * Real.exp (-c)
  have hx₀ : 0 < x₀ := mul_pos hc0 (Real.exp_pos (-c))
  set r₂ : ℝ := (r + Real.exp (-1) / x₀) / 2
  have hdiv_gt : r < Real.exp (-1) / x₀ := (lt_div_iff₀ hx₀).mpr hrx
  have hrr₂ : r < r₂ := by simp only [r₂]; linarith
  have hr₂_pos : 0 < r₂ := (zero_lt_one.trans hr1).trans hrr₂
  have hr₂x : r₂ * x₀ < Real.exp (-1) := by
    have hmul : r₂ * x₀ = (r * x₀ + Real.exp (-1)) / 2 := by
      simp only [r₂]
      field_simp [hx₀.ne']
    linarith
  have habs_r₂ : |r₂ * c * Real.exp (-c)| < Real.exp (-1) := by
    have heq : r₂ * c * Real.exp (-c) = r₂ * x₀ := by simp only [x₀]; ring
    rw [heq, abs_of_pos (mul_pos hr₂_pos hx₀)]
    exact hr₂x
  have hq_nonneg : 0 ≤ r / r₂ := div_nonneg (zero_lt_one.trans hr1).le hr₂_pos.le
  have hq_lt_one : r / r₂ < 1 := (div_lt_one hr₂_pos).mpr hrr₂
  have hgeom : Summable fun s : ℕ ↦ (s : ℝ) ^ 2 * (r / r₂) ^ s :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hq_nonneg])
  obtain ⟨C, hC⟩ := hgeom.tendsto_atTop_zero.bddAbove_range
  have hC0 : 0 ≤ C := by
    have h0 := hC ⟨0, rfl⟩
    simpa using h0
  have hdom : Summable fun s : ℕ ↦ C * (r₂ ^ s * erTreeSizeProb c s) :=
    (summable_erTreeSizeGenFun hc0 hc1 habs_r₂).mul_left C
  refine hdom.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_)
  · have hP := erTreeSizeProb_nonneg hc0.le hc1 s
    positivity
  · have hP := erTreeSizeProb_nonneg hc0.le hc1 s
    have hsq : (s : ℝ) ^ 2 * r ^ s ≤ C * r₂ ^ s := by
      have hterm : (s : ℝ) ^ 2 * (r / r₂) ^ s ≤ C := hC ⟨s, rfl⟩
      rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hr₂_pos s)] at hterm
      exact hterm
    calc
      (s : ℝ) ^ 2 * r ^ s * erTreeSizeProb c s
          ≤ (C * r₂ ^ s) * erTreeSizeProb c s := mul_le_mul_of_nonneg_right hsq hP
      _ = C * (r₂ ^ s * erTreeSizeProb c s) := by ring

private lemma termwise_first_and_second_moment {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∑' s : ℕ, (s : ℝ) * erTreeSizeProb c s = erMeanTreeSize c) ∧
      (∑' s : ℕ, (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s =
        2 * c / ((1 - c) * (2 - c))) := by
  set x₀ : ℝ := c * Real.exp (-c)
  have hx₀ : 0 < x₀ := mul_pos hc0 (Real.exp_pos (-c))
  have hx₀_lt : x₀ < Real.exp (-1) := mul_exp_neg_lt_exp_neg_one hc0 hc1
  set r : ℝ := (1 + Real.exp (-1) / x₀) / 2
  have hdiv_gt : 1 < Real.exp (-1) / x₀ := (one_lt_div hx₀).mpr hx₀_lt
  have hr1 : 1 < r := by simp only [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrx : r * x₀ < Real.exp (-1) := by
    have hmul : r * x₀ = (x₀ + Real.exp (-1)) / 2 := by
      simp only [r]
      field_simp [hx₀.ne']
    linarith
  have hbound2 : Summable fun s : ℕ ↦ (s : ℝ) ^ 2 * r ^ s * erTreeSizeProb c s :=
    summable_pow_mul_erTreeSizeProb_bound hc0 hc1 hr1 hrx
  have hbound1 : Summable fun s : ℕ ↦ (s : ℝ) * r ^ (s - 1) * erTreeSizeProb c s := by
    refine hbound2.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_)
    · have hP := erTreeSizeProb_nonneg hc0.le hc1 s
      positivity
    · have hP := erTreeSizeProb_nonneg hc0.le hc1 s
      refine mul_le_mul_of_nonneg_right ?_ hP
      rcases s with _ | k
      · simp
      · have hs1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hpow : r ^ (k + 1 - 1) ≤ r ^ (k + 1) :=
          pow_le_pow_right₀ hr1.le (Nat.sub_le (k + 1) 1)
        calc
          ((k + 1 : ℕ) : ℝ) * r ^ (k + 1 - 1)
              = (1 * ((k + 1 : ℕ) : ℝ)) * r ^ (k + 1 - 1) := by ring
          _ ≤ (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * r ^ (k + 1 - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg (k + 1)))
              (pow_nonneg hr0.le (k + 1 - 1))
          _ = ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1 - 1) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  let f : ℕ → ℝ → ℝ := fun s u ↦ u ^ s * erTreeSizeProb c s
  let f' : ℕ → ℝ → ℝ := fun s u ↦ (s : ℝ) * u ^ (s - 1) * erTreeSizeProb c s
  let f'' : ℕ → ℝ → ℝ := fun s u ↦
    (s : ℝ) * ((s : ℝ) - 1) * u ^ (s - 2) * erTreeSizeProb c s
  have hf_deriv : ∀ s : ℕ, ∀ u : ℝ, HasDerivAt (f s) (f' s u) u := by
    intro s u
    exact (hasDerivAt_pow s u).mul_const (erTreeSizeProb c s)
  have hf'_deriv : ∀ s : ℕ, ∀ u : ℝ, HasDerivAt (f' s) (f'' s u) u := by
    intro s u
    rcases s with _ | _ | k
    · simpa [f', f''] using hasDerivAt_const u (0 : ℝ)
    · simpa [f', f''] using hasDerivAt_const u (erTreeSizeProb c 1)
    · have hfun : f' (k + 2) =
          fun y : ℝ ↦ ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) * erTreeSizeProb c (k + 2) :=
        funext fun y ↦ by
          dsimp only [f']
          rw [show k + 2 - 1 = k + 1 by omega]
      rw [hfun]
      have hpow := (hasDerivAt_pow (k + 1) u).const_mul ((k + 2 : ℕ) : ℝ)
      have hmul := hpow.mul_const (erTreeSizeProb c (k + 2))
      convert hmul using 1
      dsimp only [f'']
      rw [show k + 2 - 2 = k by omega, show k + 1 - 1 = k by omega]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring
  have hf_sum0 : Summable fun s : ℕ ↦ f s 0 := by
    refine summable_of_ne_finset_zero (s := ∅) fun s _ ↦ ?_
    rcases s with _ | k
    · simp [f, erTreeSizeProb_def]
    · simp [f]
  have hf'_sum0 : Summable fun s : ℕ ↦ f' s 0 := by
    refine summable_of_ne_finset_zero (s := {1}) fun s hs ↦ ?_
    have hs1 : s ≠ 1 := by simpa using hs
    rcases s with _ | _ | k
    · simp [f']
    · exact absurd rfl hs1
    · simp [f']
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (-r) r := Set.mem_Ioo.mpr ⟨by linarith, hr1⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := Set.mem_Ioo.mpr ⟨by linarith, hr0⟩
  have hderiv1 : ∀ u ∈ Set.Ioo (-r) r,
      HasDerivAt (fun t : ℝ ↦ ∑' s : ℕ, f s t) (∑' s : ℕ, f' s u) u := by
    intro u hu
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) hbound1
      isOpen_Ioo isPreconnected_Ioo (fun s t _ ↦ hf_deriv s t) (fun s t ht ↦ ?_)
      h0_mem hf_sum0 hu
    have hP := erTreeSizeProb_nonneg hc0.le hc1 s
    have htabs : |t| ≤ r := (abs_lt.mpr ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s), abs_pow,
      abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htabs (s - 1))
        (Nat.cast_nonneg s)) hP
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ ∑' s : ℕ, f' s t) (∑' s : ℕ, f'' s 1) 1 := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) hbound2
      isOpen_Ioo isPreconnected_Ioo (fun s t _ ↦ hf'_deriv s t) (fun s t ht ↦ ?_)
      h0_mem hf'_sum0 h1_mem
    have hP := erTreeSizeProb_nonneg hc0.le hc1 s
    have htabs : |t| ≤ r := (abs_lt.mpr ht).le
    rcases s with _ | _ | k
    · simp [f'']
    · simp only [f'', Nat.zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, norm_zero, one_pow,
        pow_one, one_mul]
      exact mul_nonneg hr0.le hP
    · set s : ℕ := k + 2
      have hsub_nonneg : 0 ≤ (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s),
        abs_of_nonneg hsub_nonneg, abs_pow, abs_of_nonneg hP]
      have hsub_le : (s : ℝ) - 1 ≤ (s : ℝ) := by linarith
      have hpow_le : r ^ (s - 2) ≤ r ^ s := pow_le_pow_right₀ hr1.le (Nat.sub_le s 2)
      have hmul_le : (s : ℝ) * ((s : ℝ) - 1) * |t| ^ (s - 2) ≤ (s : ℝ) ^ 2 * r ^ s := by
        calc
          (s : ℝ) * ((s : ℝ) - 1) * |t| ^ (s - 2)
              ≤ (s : ℝ) * (s : ℝ) * r ^ (s - 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg s))
              (pow_le_pow_left₀ (abs_nonneg t) htabs (s - 2)) (by positivity) (by positivity)
          _ = (s : ℝ) ^ 2 * r ^ (s - 2) := by ring
          _ ≤ (s : ℝ) ^ 2 * r ^ s := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact mul_le_mul_of_nonneg_right hmul_le hP
  have hu1 : |(1 : ℝ) * c * Real.exp (-c)| < Real.exp (-1) := by
    simpa using abs_mul_exp_neg_lt_exp_neg_one hc0 hc1
  have hH1 := hasDerivAt_erTreeSizeGenFun hc0 hc1 hu1
  have hF1 := hderiv1 1 h1_mem
  have hmean : ∑' s : ℕ, (s : ℝ) * erTreeSizeProb c s = erMeanTreeSize c := by
    have heq : ∑' s : ℕ, f' s 1 =
        (2 * Real.exp (-c) / (2 - c)) *
          Real.exp (-Real.lambertW (-(1 : ℝ) * c * Real.exp (-c))) :=
      hF1.unique hH1
    have hW1 : Real.lambertW (-(1 : ℝ) * c * Real.exp (-c)) = -c := by
      have harg : -(1 : ℝ) * c * Real.exp (-c) = -(c * Real.exp (-c)) := by ring
      rw [harg]
      linarith [neg_lambertW_neg_mul_exp_neg hc1.le]
    rw [hW1] at heq
    have hexp_prod : Real.exp (-c) * Real.exp c = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2c : 2 - c ≠ 0 := by linarith
    simpa [f', erMeanTreeSize_def] using
      heq.trans (by
        simp only [neg_neg]
        field_simp [h2c]
        exact hexp_prod)
  have hclosed_eq :
      (fun t : ℝ ↦ ∑' s : ℕ, f' s t) =ᶠ[𝓝 (1 : ℝ)]
        (fun t : ℝ ↦ (2 * Real.exp (-c) / (2 - c)) *
          Real.exp (-Real.lambertW (-t * c * Real.exp (-c)))) := by
    have hev_ball : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioo (-r) r :=
      Ioo_mem_nhds (by linarith) hr1
    have hcont : Continuous fun t : ℝ ↦ |t * c * Real.exp (-c)| := by fun_prop
    have hev_rad : ∀ᶠ t in 𝓝 (1 : ℝ), |t * c * Real.exp (-c)| < Real.exp (-1) :=
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu1)
    filter_upwards [hev_ball, hev_rad] with t ht_ball ht_rad
    exact (hderiv1 t ht_ball).unique (hasDerivAt_erTreeSizeGenFun hc0 hc1 ht_rad)
  have hH2 := hasDerivAt_erTreeSizeGenFun_deriv hc0 hc1
  have hF2 := hderiv2.congr_of_eventuallyEq hclosed_eq.symm
  have hfact2 : ∑' s : ℕ, (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s =
      2 * c / ((1 - c) * (2 - c)) := by
    simpa [f''] using hF2.unique hH2
  exact ⟨hmean, hfact2⟩

/-- Mean tree size $\sum_{s=0}^{\infty} s P(S = s) = \langle S \rangle = \frac{2}{2 - c}$ for
$0 \le c < 1$ (Eq. 3 and Appendix A Eq. A12). -/
theorem tsum_mul_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, (s : ℝ) * erTreeSizeProb c s = erMeanTreeSize c := by
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · have hterm : ∀ s : ℕ, (s : ℝ) * erTreeSizeProb 0 s = if s = 1 then 1 else 0 := by
      intro s
      rw [erTreeSizeProb_zero_param]
      split_ifs with hs <;> simp [hs]
    simp_rw [hterm]
    rw [tsum_ite_eq 1 (fun _ : ℕ ↦ (1 : ℝ)), erMeanTreeSize_def]
    norm_num
  · exact (termwise_first_and_second_moment hcpos hc1).1

/-- Expected tree count identity $N_T \langle S \rangle = N$ for $c \ne 2$ (Eq. 4). -/
theorem erExpectedTreeCount_mul_erMeanTreeSize (N : ℝ) {c : ℝ} (hc2 : c ≠ 2) :
    erExpectedTreeCount N c * erMeanTreeSize c = N := by
  rw [erExpectedTreeCount_def, erMeanTreeSize_def]
  have h2c : 2 - c ≠ 0 := sub_ne_zero.mpr hc2.symm
  field_simp [h2c]

/-- Second factorial moment $\sum_{s=0}^{\infty} s(s - 1) P(S = s) = \frac{2c}{(1 - c)(2 - c)}$
for $0 \le c < 1$ (Appendix A Eq. A13). -/
theorem tsum_mul_sub_one_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s = 2 * c / ((1 - c) * (2 - c)) := by
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · have hterm : ∀ s : ℕ, (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb 0 s = 0 := by
      intro s
      rw [erTreeSizeProb_zero_param]
      split_ifs with hs <;> simp [hs]
    simp_rw [hterm, tsum_zero]
    norm_num
  · exact (termwise_first_and_second_moment hcpos hc1).2

private lemma summable_erTreeSizeMoments {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (erTreeSizeProb c) ∧
      Summable (fun s : ℕ ↦ (s : ℝ) * erTreeSizeProb c s) ∧
      Summable (fun s : ℕ ↦ (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s) ∧
      Summable (fun s : ℕ ↦ (s : ℝ) ^ 2 * erTreeSizeProb c s) := by
  have hsum0 : Summable (erTreeSizeProb c) := by
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · have h0 : erTreeSizeProb 0 = fun s : ℕ ↦ if s = 1 then 1 else 0 :=
        funext erTreeSizeProb_zero_param
      rw [h0]
      exact summable_of_ne_finset_zero (s := {1}) fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hs)
    · have hu1 : |(1 : ℝ) * c * Real.exp (-c)| < Real.exp (-1) := by
        simpa using abs_mul_exp_neg_lt_exp_neg_one hcpos hc1
      exact (summable_erTreeSizeGenFun hcpos hc1 hu1).congr fun s ↦ by simp
  have hsum1 : Summable (fun s : ℕ ↦ (s : ℝ) * erTreeSizeProb c s) := by
    by_contra hnot
    have h0 := tsum_eq_zero_of_not_summable hnot
    rw [tsum_mul_erTreeSizeProb hc0 hc1, erMeanTreeSize_def] at h0
    have h2c : (0 : ℝ) < 2 - c := by linarith
    linarith [div_pos (zero_lt_two : (0 : ℝ) < 2) h2c]
  have hsum_fact2 : Summable (fun s : ℕ ↦ (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s) := by
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · refine summable_of_ne_finset_zero (s := ∅) fun s _ ↦ ?_
      rw [erTreeSizeProb_zero_param]; split_ifs with hs <;> simp [hs]
    · by_contra hnot
      have h0 := tsum_eq_zero_of_not_summable hnot
      rw [tsum_mul_sub_one_erTreeSizeProb hc0 hc1] at h0
      have h1c : 0 < 1 - c := by linarith
      have h2c : 0 < 2 - c := by linarith
      linarith [show 0 < 2 * c / ((1 - c) * (2 - c)) by positivity]
  exact ⟨hsum0, hsum1, hsum_fact2, (hsum_fact2.add hsum1).congr fun _ ↦ by ring⟩

/-- Second moment $\sum_{s=0}^{\infty} s^2 P(S = s) = \frac{2}{(1 - c)(2 - c)}$ for $0 \le c < 1$
(Appendix A Eq. A14). -/
theorem tsum_sq_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, (s : ℝ) ^ 2 * erTreeSizeProb c s = 2 / ((1 - c) * (2 - c)) := by
  obtain ⟨_, hsum1, hsum_fact2, _⟩ := summable_erTreeSizeMoments hc0 hc1
  have hsplit : (fun s : ℕ ↦ (s : ℝ) ^ 2 * erTreeSizeProb c s) =
      (fun s : ℕ ↦ (s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s +
        (s : ℝ) * erTreeSizeProb c s) := funext fun _ ↦ by ring
  rw [hsplit, hsum_fact2.tsum_add hsum1, tsum_mul_sub_one_erTreeSizeProb hc0 hc1,
    tsum_mul_erTreeSizeProb hc0 hc1, erMeanTreeSize_def]
  have h1c : 1 - c ≠ 0 := by linarith
  have h2c : 2 - c ≠ 0 := by linarith
  field_simp [h1c, h2c]; ring

/-- Variance $\sum_{s=0}^{\infty} (s - \langle S \rangle)^2 P(S = s) = \mathrm{Var}(S) =
\frac{2c}{(1 - c)(2 - c)^2}$ for $0 \le c < 1$ (Eq. 5 and Appendix A Eq. A15). -/
theorem tsum_var_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, ((s : ℝ) - erMeanTreeSize c) ^ 2 * erTreeSizeProb c s = erTreeSizeVar c := by
  obtain ⟨hsum0, hsum1, _, hsum2⟩ := summable_erTreeSizeMoments hc0 hc1
  set μ : ℝ := erMeanTreeSize c
  have hsplit : (fun s : ℕ ↦ ((s : ℝ) - μ) ^ 2 * erTreeSizeProb c s) =
      (fun s : ℕ ↦ ((s : ℝ) ^ 2 * erTreeSizeProb c s -
          (2 * μ) * ((s : ℝ) * erTreeSizeProb c s)) + μ ^ 2 * erTreeSizeProb c s) :=
    funext fun _ ↦ by ring
  rw [hsplit, ((hsum2.sub (hsum1.mul_left (2 * μ))).tsum_add (hsum0.mul_left (μ ^ 2))),
    hsum2.tsum_sub (hsum1.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left,
    tsum_sq_erTreeSizeProb hc0 hc1, tsum_mul_erTreeSizeProb hc0 hc1, tsum_erTreeSizeProb hc0 hc1]
  simp only [μ, erMeanTreeSize_def, erTreeSizeVar_def]
  have h1c : 1 - c ≠ 0 := by linarith
  have h2c : 2 - c ≠ 0 := by linarith
  field_simp [h1c, h2c]; ring

/-! ### Section II: Size-Biased Pair Distribution and Expected Tree Counts (Eqs. 14–17, 33–34) -/

private lemma nat_choose_two_cast (s : ℕ) :
    (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div_charZero (even_iff_two_dvd.mp (Nat.even_mul_pred_self s))]
  cases s <;> simp

/-- Mean number of node pairs $\langle \binom{S}{2} \rangle = \sum_{s=0}^{\infty} \binom{s}{2}
P(S = s) = \frac{c}{(1 - c)(2 - c)}$ for $0 \le c < 1$ (Eqs. 15–16). -/
theorem tsum_choose_two_erTreeSizeProb {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' s : ℕ, (s.choose 2 : ℝ) * erTreeSizeProb c s = erExpectedTreePairs c := by
  have hterm : (fun s : ℕ ↦ (s.choose 2 : ℝ) * erTreeSizeProb c s) =
      (fun s : ℕ ↦ (1 / 2 : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) * erTreeSizeProb c s)) :=
    funext fun s ↦ by rw [nat_choose_two_cast]; ring
  rw [hterm, tsum_mul_left, tsum_mul_sub_one_erTreeSizeProb hc0 hc1, erExpectedTreePairs_def]; ring

/-- Size-biasing relation $\widehat{P}(S = s) = \frac{\binom{s}{2}}{\langle \binom{S}{2} \rangle}
P(S = s)$ for $0 < c < 1$ (Eqs. 14 and 17). -/
theorem erPairTreeSizeProb_eq_choose_two_div {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (s : ℕ) :
    erPairTreeSizeProb c s =
      ((s.choose 2 : ℝ) / erExpectedTreePairs c) * erTreeSizeProb c s := by
  rcases s with _ | _ | k
  · simp [erPairTreeSizeProb_def]
  · simp [erPairTreeSizeProb_def]
  · set s : ℕ := k + 2
    rw [erPairTreeSizeProb_def, erTreeSizeProb_def, erExpectedTreePairs_def]
    simp only [show 2 ≤ s by omega, show s ≠ 0 by omega, ↓reduceIte, hc0.ne']
    have hfac : (s.factorial : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * ((s - 2).factorial : ℝ) := by
      have hs_eq : s = (k + 1) + 1 := rfl
      rw [hs_eq, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      simp only [show k + 1 + 1 - 2 = k by omega]; push_cast; ring
    have hpow_c : c ^ (s - 1) = c * c ^ (s - 2) := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
    have h1c : 1 - c ≠ 0 := by linarith
    have h2c : 2 - c ≠ 0 := by linarith
    have hsne : (s : ℝ) ≠ 0 := by positivity
    have hs1ne : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
      linarith
    have hsfac_ne : ((s - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [nat_choose_two_cast, hfac, hpow_c]
    field_simp [hc0.ne', h1c, h2c, hsne, hs1ne, hsfac_ne]

/-- Nonnegativity of $\widehat{P}(S = s)$ for $0 \le c \le 1$. -/
theorem erPairTreeSizeProb_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    0 ≤ erPairTreeSizeProb c s := by
  rw [erPairTreeSizeProb_def]
  split_ifs with hs
  · have h1c : 0 ≤ 1 - c := by linarith
    positivity
  · exact le_rfl

/-- Normalization $\sum_{s=0}^{\infty} \widehat{P}(S = s) = 1$ for $0 < c < 1$ (Eqs. 14 and 17). -/
theorem tsum_erPairTreeSizeProb {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∑' s : ℕ, erPairTreeSizeProb c s = 1 := by
  have hterm : (fun s : ℕ ↦ erPairTreeSizeProb c s) =
      (fun s : ℕ ↦ (1 / erExpectedTreePairs c) * ((s.choose 2 : ℝ) * erTreeSizeProb c s)) :=
    funext fun s ↦ by rw [erPairTreeSizeProb_eq_choose_two_div hc0 hc1 s]; ring
  rw [hterm, tsum_mul_left, tsum_choose_two_erTreeSizeProb hc0.le hc1]
  have hpairs : erExpectedTreePairs c ≠ 0 := by
    rw [erExpectedTreePairs_def]
    have h1c : 0 < 1 - c := by linarith
    have h2c : 0 < 2 - c := by linarith
    positivity
  exact one_div_mul_cancel hpairs

/-- Expected number of tree components of size $s$: $N_T P(S = s) = N_T(s)$ for $0 < c < 1$
(Eqs. 33–34). -/
theorem erExpectedTreeCount_mul_erTreeSizeProb (N : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (s : ℕ) :
    erExpectedTreeCount N c * erTreeSizeProb c s = erExpectedTreeCountOfSize N c s := by
  rw [erExpectedTreeCount_def, erTreeSizeProb_def, erExpectedTreeCountOfSize_def]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · simp only [hs0, ↓reduceIte, hc0.ne']
    have h2c : 2 - c ≠ 0 := by linarith
    have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    field_simp [h2c, hfac]

end Papers.arxiv_2310_01591
