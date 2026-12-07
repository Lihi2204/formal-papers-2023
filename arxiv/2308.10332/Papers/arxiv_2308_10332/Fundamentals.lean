module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.GeneralizedEulerian
public import PaperLib.Combinatorics.Enumerative.GeneralizedStirling
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2308_10332.Algebra

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Generalized Stirling and Eulerian Numbers: Bases, Infinite Matrices, and Generating Functions

Foundational algebraic, infinite-matrix, finite-difference, and generating-function identities for
the unified Hsu–Shiue generalized Stirling numbers $S_{n,k}(\alpha, \beta; r)$, their scaled
counterparts $\hat S_{n,k}(\alpha, \beta; r) = \beta^k k!\, S_{n,k}(\alpha, \beta; r)$, and the
generalized Eulerian numbers $E_{n,k}(\alpha, \beta; r)$ over $\mathbb{C}$, from Robert S. Maier,
*Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers*
(`arXiv:2308.10332`), proved under standard Lean axioms:

* Linear-algebraic polynomial basis expansions and uniqueness in $\mathbb{C}[X]_{\le n}$ with
  respect to the binomial basis $\bigl[\binom{X}{k}\bigr]_{k=0}^n$, the shifted Worpitzky basis
  $\bigl[\binom{X + n - k}{n}\bigr]_{k=0}^n$, and strided falling factorial bases, together with
  continuity, homogeneity, integrality, and joint homogeneous polynomial representations.
* Row-finite and column-finite infinite matrix algebra on $\mathbb{N} \times \mathbb{N}$ over
  $\mathbb{C}$: transition multiplication and inversion of $\mathcal{S}(\alpha, \beta; r)$, the
  $\mathrm{LU}$ and $\mathrm{LDU}$ decompositions of the generalized Vandermonde matrix
  $\mathcal{V}(\alpha, \beta; r)$, classical combinatorial specializations, and the Spivey–Pan
  three-factor decomposition.
* Forward and truncated backward difference characterizations of $\hat S_{n,k}$ and $E_{n,k}$ and
  their mutual binomial-transform and row-reversal matrix duality.
* Parametric row polynomials, Möbius transformations, formal and complex-analytic bivariate
  exponential generating functions, formal partial differential equations, triangular GKP
  recurrences, reflection symmetry, parameter-$r$ difference equations, and Gregory–Newton series.

## Formalization Notes

In `arXiv:2308.10332v4` (`main.tex`, lines 1141–1147), the infinite-matrix $\mathrm{LDU}$
decomposition $\mathcal{V}(\alpha, \beta; r) = \mathcal{S}(\alpha, \beta; r) \mathcal{D}(\beta)
\mathcal{P}^t$ states that the $(k, k)$ diagonal entry of $\mathcal{D}(\beta)$ is $\beta^k / k!$.
Because $\hat S_{n,k} = \beta^k k!\, S_{n,k}$ (`main.tex`, line 714) and $\mathcal{V} =
\hat{\mathcal{S}} \mathcal{P}^t$, the $(k, k)$ entry of $\mathcal{D}(\beta)$ must be $\beta^k k!$
rather than $\beta^k / k!$: at $(\alpha, \beta; r) = (0, 1; 0)$ and $(n, x) = (2, 2)$, dividing by
$k!$ yields $5/2 \ne 4$ (`vandermonde_ldu_div_factorial_counterexample`), whereas multiplying by
$k!$ holds for all parameters (`vandermonde_ldu`).
-/

public section
namespace Papers.arxiv_2308_10332
open Combinatorics Finset Polynomial
open PowerSeries (bivarStirlingEGF bivarEulerianEGF stirlingVerticalEGF degExp binomialSeries
    invOfUnit invOneSubPow rescale subst HasSubst)
open scoped PowerSeries Topology fwdDiff

/-! ### 1. Polynomial bases, linear-algebraic characterizations, homogeneity, and continuity -/

section PolynomialBases
private lemma ringChoose_poly_eq_inv_factorial_mul_descPochhammer (k : ℕ) : Ring.choose (X :
    ℂ[X]) k = C ((k.factorial : ℂ)⁻¹) * descPochhammer ℂ k := by
  have hsmeval (j : ℕ) : (descPochhammer ℤ j).smeval (X : ℂ[X]) = descPochhammer ℂ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, smeval_mul, ih, smeval_sub,
        smeval_X, smeval_natCast]; simp
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsmul := Ring.descPochhammer_eq_factorial_smul_choose (X : ℂ[X]) k
  rw [hsmeval k, nsmul_eq_mul, ← C_eq_natCast] at hsmul
  calc Ring.choose (X : ℂ[X]) k
    _ = C ((k.factorial : ℂ)⁻¹) * (C (k.factorial : ℂ) * Ring.choose (X : ℂ[X]) k) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk0, map_one, one_mul]
    _ = C ((k.factorial : ℂ)⁻¹) * descPochhammer ℂ k := by rw [hsmul]
private lemma eval_ringChoose_poly (x : ℂ) (k : ℕ) : (Ring.choose (X : ℂ[X]) k).eval x =
    Ring.choose x k := by
  simpa using Ring.map_choose (evalRingHom x) (X : ℂ[X]) k
private lemma eval_ringChoose_poly_shift (x : ℂ) (n k : ℕ) : (Ring.choose ((X : ℂ[X]) + ((n - k
    : ℕ) : ℂ[X])) n).eval x = Ring.choose (x + ((n - k : ℕ) : ℂ)) n := by
  simpa using Ring.map_choose (evalRingHom x) ((X : ℂ[X]) + ((n - k : ℕ) : ℂ[X])) n
private lemma poly_eq_of_eval_eq {p q : ℂ[X]} (h : ∀ x : ℂ, p.eval x = q.eval x) : p = q :=
    Polynomial.funext h
theorem ringChoose_poly_natDegree (k : ℕ) : (Ring.choose (X : ℂ[X]) k).natDegree = k := by
  rw [ringChoose_poly_eq_inv_factorial_mul_descPochhammer, natDegree_C_mul (inv_ne_zero
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)), descPochhammer_natDegree]
theorem ringChoose_poly_mem_degreeLE {n k : ℕ} (hk : k ≤ n) : Ring.choose (X : ℂ[X]) k ∈
    degreeLE ℂ n :=
  mem_degreeLE.mpr <| le_trans degree_le_natDegree <|
    WithBot.coe_le_coe.mpr (by simpa [ringChoose_poly_natDegree] using hk)

/-- Vandermonde change-of-basis identity expressing $\binom{x + n - k}{n}$ in terms of
$\binom{x}{j}$ for $k \le j \le n$. -/
theorem ringChoose_shift_eq_sum_ringChoose {n k : ℕ} (hk : k ≤ n) (x : ℂ) : Ring.choose (x + ((n
    - k : ℕ) : ℂ)) n = ∑ j ∈ Icc k n, ((n - k).choose (n - j) : ℂ) * Ring.choose x j := by
  rw [add_comm x, Ring.add_choose_eq n (Commute.all _ _), ← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j m ↦ Ring.choose ((n - k : ℕ) : ℂ) m *
    Ring.choose x j), ← show Ico k (n + 1) = Icc k n from Ico_succ_right_eq_Icc k n]
  symm
  refine (sum_congr rfl fun j _ ↦ by rw [Ring.choose_natCast]).trans
    (sum_subset (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) fun j hj hnot ↦ ?_)
  have hjn := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjk : j < k := by simp only [mem_Ico] at hnot; omega
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- Polynomial Vandermonde identity in $\mathbb{C}[X]$. -/
theorem ringChoose_poly_shift_eq_sum {n k : ℕ} (hk : k ≤ n) : Ring.choose ((X : ℂ[X]) + ((n - k
    : ℕ) : ℂ[X])) n = ∑ j ∈ Icc k n, C ((n - k).choose (n - j) : ℂ) * Ring.choose (X : ℂ[X]) j
    := poly_eq_of_eval_eq fun x ↦ by
    rw [eval_ringChoose_poly_shift, eval_finsetSum, ringChoose_shift_eq_sum_ringChoose hk]
    exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_ringChoose_poly]
theorem ringChoose_poly_shift_mem_degreeLE {n k : ℕ} (hk : k ≤ n) : Ring.choose ((X : ℂ[X]) +
    ((n - k : ℕ) : ℂ[X])) n ∈ degreeLE ℂ n := by
  rw [ringChoose_poly_shift_eq_sum hk]
  exact Submodule.sum_mem _ fun j hj ↦ smul_eq_C_mul ((n - k).choose (n - j) : ℂ) ▸
    Submodule.smul_mem _ _ (ringChoose_poly_mem_degreeLE (mem_Icc.mp hj).2)

/-- Inverse binomial change-of-basis identity expressing $\binom{x}{k}$ in terms of $\binom{x +
n - j}{n}$ for $k \le j \le n$. -/
theorem ringChoose_eq_sum_ringChoose_shift {n k : ℕ} (hk : k ≤ n) (x : ℂ) : Ring.choose x k = ∑
    j ∈ Icc k n, (-1 : ℂ) ^ (j - k) * ((n - k).choose (n - j) : ℂ) * Ring.choose (x + ((n - j :
    ℕ) : ℂ)) n := by
  symm
  have hinner (j : ℕ) (hj : j ∈ Icc k n) : (-1 : ℂ) ^ (j - k) * ((n - k).choose (n - j) : ℂ) *
    Ring.choose (x + ((n - j : ℕ) : ℂ)) n = ∑ m ∈ Icc k n, if j ≤ m then (-1 : ℂ) ^ (j - k) *
    ((n - k).choose (n - j) : ℂ) * ((n - j).choose (n - m) : ℂ) * Ring.choose x m else 0 := by
    rw [ringChoose_shift_eq_sum_ringChoose (mem_Icc.mp hj).2, mul_sum]
    refine (sum_congr rfl fun m hm ↦ ?_).trans (sum_subset (Icc_subset_Icc_left (mem_Icc.mp
      hj).1) fun m hm hnot ↦ ?_)
    · have := (mem_Icc.mp hm).1; split_ifs <;> ring
    · simp only [mem_Icc] at hm hnot; split_ifs <;> [omega; rfl]
  rw [sum_congr rfl hinner, sum_comm]
  trans ∑ m ∈ Icc k n, if m = k then Ring.choose x m else 0
  · refine sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hkm, hmn⟩ := mem_Icc.mp hm
    have hsub : ∑ j ∈ Icc k n, (if j ≤ m then (-1 : ℂ) ^ (j - k) * ((n - k).choose (n - j) : ℂ)
      * ((n - j).choose (n - m) : ℂ) * Ring.choose x m else 0) = (∑ j ∈ Icc k m, (-1 : ℂ) ^ (j -
      k) * ((n - k).choose (n - j) : ℂ) * ((n - j).choose (n - m) : ℂ)) * Ring.choose x m := by
      rw [sum_mul, ← sum_subset (Icc_subset_Icc_right hmn) fun j _ hnot ↦
        ite_eq_right_iff.mpr fun (hle : j ≤ m) ↦ by simp only [mem_Icc] at *; omega]
      exact sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Icc.mp hj).2
        hnot
    rw [hsub, ← show Ico k (m + 1) = Icc k m from Ico_succ_right_eq_Icc k m,
      sum_Ico_eq_sum_range, show m + 1 - k = (m - k) + 1 by omega]
    have hch : ∑ t ∈ range ((m - k) + 1), (-1 : ℂ) ^ (k + t - k) * ((n - k).choose (n - (k + t))
      : ℂ) * ((n - (k + t)).choose (n - m) : ℂ) = ((n - k).choose (n - m) : ℂ) * ∑ t ∈ range ((m
      - k) + 1), (-1 : ℂ) ^ t * ((m - k).choose t : ℂ) := by
      rw [mul_sum]; refine sum_congr rfl fun t ht ↦ ?_
      have htm := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have h1 := Nat.choose_symm_of_eq_add (show n - k = (n - (k + t)) + t by omega)
      have h2 : (n - (k + t)).choose (n - m) = (n - k - t).choose (m - k - t) := by
        rw [show n - (k + t) = n - k - t by omega]
        exact Nat.choose_symm_of_eq_add (show n - k - t = (n - m) + (m - k - t) by omega)
      have hmul := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul (n := n - k) (k := m - k) (s :=
        t) htm)
      have h3 := Nat.choose_symm_of_eq_add (show n - k = (m - k) + (n - m) by omega)
      rw [h3] at hmul; rw [Nat.add_sub_cancel_left, h1, h2]
      push_cast at hmul ⊢; linear_combination (-1 : ℂ) ^ t * hmul.symm
    have halt := congrArg (Int.cast : ℤ → ℂ) (Int.alternating_sum_range_choose (n := m - k))
    push_cast at halt; rw [hch, halt]
    split_ifs with h1 h2 <;> [ (subst h2; simp); omega; omega; simp ]
  · rw [sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Icc.mpr ⟨le_rfl, hk⟩) hnot]

/-- Polynomial inverse binomial change-of-basis identity in $\mathbb{C}[X]$. -/
theorem ringChoose_poly_eq_sum_shift {n k : ℕ} (hk : k ≤ n) : Ring.choose (X : ℂ[X]) k = ∑ j ∈
    Icc k n, C ((-1 : ℂ) ^ (j - k) * ((n - k).choose (n - j) : ℂ)) * Ring.choose ((X : ℂ[X]) +
    ((n - j : ℕ) : ℂ[X])) n := poly_eq_of_eval_eq fun x ↦ by
    rw [eval_ringChoose_poly, eval_finsetSum, ringChoose_eq_sum_ringChoose_shift hk]
    exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_ringChoose_poly_shift]
private lemma eq_zero_of_sum_ringChoose_eq_zero (n : ℕ) (c : ℕ → ℂ) (h : ∀ x : ℂ, ∑ k ∈ range (n
    + 1), c k * Ring.choose x k = 0) : ∀ k ≤ n, c k = 0 := fun k hk ↦ by
  have hsum : ∑ x ∈ range (k + 1), (-1 : ℂ) ^ (k - x) * (k.choose x : ℂ) * ∑ j ∈ range (n + 1),
    c j * ((x : ℕ).choose j : ℂ) = 0 := sum_eq_zero fun x _ ↦ by
      have hx := h (x : ℂ); simp_rw [Ring.choose_natCast] at hx; rw [hx, mul_zero]
  refine Eq.trans ?_ hsum; symm; simp_rw [mul_sum]; rw [sum_comm]
  trans ∑ j ∈ range (n + 1), c j * (Δ_[1]^[k] (fun x : ℕ ↦ (x.choose j : ℂ)) 0)
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [fwdDiff_iter_eq_sum_shift, mul_sum]
    exact sum_congr rfl fun x _ ↦ by simp [zsmul_eq_mul]; ring
  · simp_rw [fwdDiff_iter_choose_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_of_le hk) hnot
private lemma span_ringChoose_eq_degreeLE (n : ℕ) : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin
    (n + 1) ↦ (⟨Ring.choose (X : ℂ[X]) i.val, ringChoose_poly_mem_degreeLE (Nat.le_of_lt_succ
    i.isLt)⟩ : degreeLE ℂ n)) := by
  have hmon (m : ℕ) (hmn : m ≤ n) : (X : ℂ[X]) ^ m ∈ Submodule.span ℂ (Set.range fun i : Fin (n
    + 1) ↦ Ring.choose (X : ℂ[X]) i.val) := by
    have hexp := degenerateDescPochhammer_eq_sum_generalizedStirling (R := ℂ) 0 1 0 m
    simp_rw [degenerateDescPochhammer_zero_left, degenerateDescPochhammer_one_left] at hexp
    rw [hexp]; refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hcomp : (descPochhammer ℂ k).comp (X - C 0) = C (k.factorial : ℂ) * Ring.choose (X :
      ℂ[X]) k := by
      rw [map_zero, sub_zero, comp_X, ringChoose_poly_eq_inv_factorial_mul_descPochhammer, ←
        mul_assoc, ← map_mul, mul_inv_cancel₀ hk0, map_one, one_mul]
    have := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hcomp, ← mul_assoc, ← map_mul, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
  intro p _; classical
  have hp_deg : (p : ℂ[X]) ∈ Submodule.span ℂ ↑((range (n + 1)).image fun m ↦ (X : ℂ[X]) ^ m) :=
    Polynomial.degreeLE_eq_span_X_pow (R := ℂ) (n := n) ▸ p.2
  have hle : Submodule.span ℂ ↑((range (n + 1)).image fun m ↦ (X : ℂ[X]) ^ m) ≤ (Submodule.span
    ℂ (Set.range fun i : Fin (n + 1) ↦ (⟨Ring.choose (X : ℂ[X]) i.val,
    ringChoose_poly_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : degreeLE ℂ n))).map (degreeLE ℂ
    n).subtype := by
    rw [Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨d, hd, rfl⟩; exact hmon d (Nat.lt_succ_iff.mp (mem_range.mp hd))
  rcases hle hp_deg with ⟨q, hq, hqp⟩; exact Subtype.ext hqp ▸ hq
private lemma linearIndependent_degreeLE_of_eval_zero (n : ℕ) (v : Fin (n + 1) → degreeLE ℂ n)
    (f : ℕ → ℂ → ℂ) (hf : ∀ i : Fin (n + 1), ∀ x : ℂ, (v i : ℂ[X]).eval x = f i.val x) (huniq :
    ∀ c : ℕ → ℂ, (∀ x : ℂ, ∑ k ∈ range (n + 1), c k * f k x = 0) → ∀ k ≤ n, c k = 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  let c : ℕ → ℂ := fun k ↦ if hk : k < n + 1 then g ⟨k, hk⟩ else 0
  have hc_fin (j : Fin (n + 1)) : c j.val = g j := by
    dsimp only [c]; split_ifs with h <;> [rfl; exact absurd j.isLt h]
  rw [← hc_fin i]; refine huniq c (fun x ↦ ?_) i.val (Nat.le_of_lt_succ i.isLt)
  have h0 := congrArg (fun q : degreeLE ℂ n ↦ (q : ℂ[X]).eval x) hg
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_C_mul, eval_finsetSum,
    eval_mul, eval_C, Submodule.coe_zero, eval_zero] at h0
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c k * f k x) (n + 1)]
  exact (sum_congr rfl fun j _ ↦ by rw [hc_fin j, hf j]).trans h0

/-- The binomial polynomial basis $\bigl[\binom{X}{k}\bigr]_{k=0}^n$ of `degreeLE ℂ n`. -/
noncomputable def binomialPolyBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (degreeLE ℂ n) :=
    Module.Basis.mk (v := fun i : Fin (n + 1) ↦ ⟨Ring.choose (X : ℂ[X]) i.val,
    ringChoose_poly_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩)
    (linearIndependent_degreeLE_of_eval_zero n _ (fun k x ↦ Ring.choose x k) (fun i x ↦
    eval_ringChoose_poly x i.val) (eq_zero_of_sum_ringChoose_eq_zero n))
    (span_ringChoose_eq_degreeLE n)
@[simp, grind =] theorem coe_binomialPolyBasis_apply (n : ℕ) (i : Fin (n + 1)) :
    ((binomialPolyBasis n i : degreeLE ℂ n) : ℂ[X]) = Ring.choose (X : ℂ[X]) i.val := by
  simp [binomialPolyBasis]

/-- The shifted Worpitzky binomial polynomial basis $\bigl[\binom{X + n - k}{n}\bigr]_{k=0}^n$
of `degreeLE ℂ n`. -/
noncomputable def worpitzkyPolyBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (degreeLE ℂ n) :=
    Module.Basis.mk (v := fun i : Fin (n + 1) ↦ ⟨Ring.choose ((X : ℂ[X]) + ((n - i.val : ℕ) :
    ℂ[X])) n,
        ringChoose_poly_shift_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩)
    (linearIndependent_degreeLE_of_eval_zero n _ (fun k x ↦ Ring.choose (x + ((n - k : ℕ) : ℂ))
      n) (fun i x ↦ eval_ringChoose_poly_shift x n i.val) fun c hc k hk ↦ by
        have huniq := eq_generalizedEulerian_of_binomial_worpitzky (0 : ℂ) 0 0 n (fun j ↦
          generalizedEulerian 0 0 0 n j + c j) (fun x ↦ by
            have hexp := degenerateDescFactorial_add_eq_sum_generalizedEulerian (0 : ℂ) 0 0 x n
            simp_rw [add_mul, sum_add_distrib, ← hexp, hc x, add_zero])
          k hk
        linear_combination huniq)
    (by
      refine le_trans (span_ringChoose_eq_degreeLE n) (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩; dsimp only
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      have hrel : (⟨Ring.choose (X : ℂ[X]) i.val, ringChoose_poly_mem_degreeLE hi⟩ : degreeLE ℂ
        n) = ∑ j ∈ Icc i.val n, ((-1 : ℂ) ^ (j - i.val) * ((n - i.val).choose (n - j) : ℂ)) • if
        hj : j < n + 1 then (⟨Ring.choose ((X : ℂ[X]) + ((n - j : ℕ) : ℂ[X])) n,
              ringChoose_poly_shift_mem_degreeLE (Nat.le_of_lt_succ hj)⟩ : degreeLE ℂ n) else 0
                := by
        ext1; change Ring.choose (X : ℂ[X]) i.val = _
        rw [Submodule.coe_sum, ringChoose_poly_eq_sum_shift hi]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n + 1 := Nat.lt_succ_of_le (mem_Icc.mp hj).2
        split_ifs; simp [smul_eq_C_mul]
      rw [hrel]; refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      have hjn : j < n + 1 := Nat.lt_succ_of_le (mem_Icc.mp hj).2
      split_ifs; exact Submodule.subset_span ⟨⟨j, hjn⟩, rfl⟩)
@[simp, grind =] theorem coe_worpitzkyPolyBasis_apply (n : ℕ) (i : Fin (n + 1)) :
    ((worpitzkyPolyBasis n i : degreeLE ℂ n) : ℂ[X]) = Ring.choose ((X : ℂ[X]) + ((n - i.val :
    ℕ) : ℂ[X])) n := by
  simp [worpitzkyPolyBasis]

/-- Linear-algebraic binomial expansion of $(\beta x + r)^{\underline{n,\alpha}}$ over
$\mathbb{C}$. -/
theorem scaledStirling_binomial_expansion (α β r x : ℂ) (n : ℕ) : degenerateDescFactorial α (β *
    x + r) n = ∑ k ∈ range (n + 1), scaledGeneralizedStirling α β r n k * Ring.choose x k :=
    degenerateDescFactorial_add_eq_sum_scaledGeneralizedStirling α β r x n

/-- Polynomial form of the binomial expansion of $(\beta X + r)^{\underline{n,\alpha}}$ in
$\mathbb{C}[X]$. -/
theorem scaledStirling_binomial_poly_expansion (α β r : ℂ) (n : ℕ) : (degenerateDescPochhammer ℂ
    α n).comp (C β * X + C r) = ∑ k ∈ range (n + 1), C (scaledGeneralizedStirling α β r n k) *
    Ring.choose (X : ℂ[X]) k := poly_eq_of_eval_eq fun x ↦ by
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_degenerateDescPochhammer,
      eval_finsetSum, eval_ringChoose_poly, scaledStirling_binomial_expansion]

/-- Uniqueness of scaled generalized Stirling numbers in the binomial basis
$\bigl[\binom{x}{k}\bigr]_{k=0}^n$. -/
theorem eq_scaledGeneralizedStirling_of_binomial_expansion (α β r : ℂ) (n : ℕ) (c : ℕ → ℂ) (h :
    ∀ x : ℂ, degenerateDescFactorial α (β * x + r) n = ∑ k ∈ range (n + 1), c k * Ring.choose x
    k) : ∀ k ≤ n, c k = scaledGeneralizedStirling α β r n k := fun k hk ↦ by
  refine sub_eq_zero.mp (eq_zero_of_sum_ringChoose_eq_zero n (fun j ↦ c j -
    scaledGeneralizedStirling α β r n j) (fun x ↦ ?_) k hk)
  simp_rw [sub_mul, sum_sub_distrib, ← h x, ← scaledStirling_binomial_expansion, sub_self]

/-- Linear-algebraic Worpitzky binomial expansion of $(\beta x + r)^{\underline{n,\alpha}}$ over
$\mathbb{C}$. -/
theorem eulerian_binomial_expansion (α β r x : ℂ) (n : ℕ) : degenerateDescFactorial α (β * x +
    r) n = ∑ k ∈ range (n + 1), generalizedEulerian α β r n k * Ring.choose (x + ((n - k : ℕ) :
    ℂ)) n := degenerateDescFactorial_add_eq_sum_generalizedEulerian α β r x n

/-- Polynomial form of the shifted-binomial expansion of $(\beta X + r)^{\underline{n,\alpha}}$
in $\mathbb{C}[X]$. -/
theorem eulerian_binomial_poly_expansion (α β r : ℂ) (n : ℕ) : (degenerateDescPochhammer ℂ α
    n).comp (C β * X + C r) = ∑ k ∈ range (n + 1), C (generalizedEulerian α β r n k) *
    Ring.choose ((X : ℂ[X]) + ((n - k : ℕ) : ℂ[X])) n := poly_eq_of_eval_eq fun x ↦ by
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_degenerateDescPochhammer,
      eval_finsetSum, eval_ringChoose_poly_shift, eulerian_binomial_expansion]

/-- Uniqueness of generalized Eulerian numbers in the shifted binomial basis for all $\alpha,
\beta, r \in \mathbb{C}$ (including $\beta = 0$). -/
theorem eq_generalizedEulerian_of_binomial_expansion (α β r : ℂ) (n : ℕ) (c : ℕ → ℂ) (h : ∀ x :
    ℂ, degenerateDescFactorial α (β * x + r) n = ∑ k ∈ range (n + 1), c k * Ring.choose (x + ((n
    - k : ℕ) : ℂ)) n) : ∀ k ≤ n, c k = generalizedEulerian α β r n k :=
    eq_generalizedEulerian_of_binomial_worpitzky α β r n c h

/-- Hsu–Shiue strided falling-factorial expansion of $(x)^{\underline{n,\alpha}}$ over
$\mathbb{C}$. -/
theorem stirling_factorial_expansion (α β r x : ℂ) (n : ℕ) : degenerateDescFactorial α x n = ∑ k
    ∈ range (n + 1), generalizedStirling α β r n k * degenerateDescFactorial β (x - r) k :=
    degenerateDescFactorial_eq_sum_generalizedStirling α β r x n

/-- Uniqueness of Hsu–Shiue generalized Stirling numbers in the strided falling-factorial
expansion for all $\alpha, \beta, r \in \mathbb{C}$, including $\beta = 0$. -/
theorem eq_generalizedStirling_of_factorial_expansion (α β r : ℂ) (n : ℕ) (c : ℕ → ℂ) (h : ∀ x :
    ℂ, degenerateDescFactorial α x n = ∑ k ∈ range (n + 1), c k * degenerateDescFactorial β (x -
    r) k) : ∀ k ≤ n, c k = generalizedStirling α β r n k :=
  eq_generalizedStirling_of_degenerateDescPochhammer_eq α β r n c <|
    poly_eq_of_eval_eq fun x ↦ by simpa [eval_finsetSum, eval_comp] using h x

/-- Contrast at $\beta = 0$: $\hat S_{n,k}(\alpha, 0; r)$ vanishes for all $k \ge 1$, whereas
$S_{2,1}(-1, 0; 0) = 1 \ne 0$. -/
theorem beta_zero_scaled_vs_unscaled_stirling (α r : ℂ) (n k : ℕ) : scaledGeneralizedStirling α
    0 r n (k + 1) = 0 ∧ generalizedStirling (-1 : ℂ) 0 0 2 1 = 1 :=
  ⟨by simp, by simp only [generalizedStirling_stirlingFirst]; norm_num [Nat.stirlingFirst]⟩

/-- Unscaled strided falling-factorial expansion $\beta^n n!\, (x)^{\underline{n,\alpha}} =
\sum_{k=0}^n E_{n,k}(\alpha, \beta; r)\, [x - r + \beta (n - k)]^{\underline{n,\beta}}$. -/
theorem eulerian_factorial_expansion (α β r x : ℂ) (n : ℕ) : β ^ n * (n.factorial : ℂ) *
    degenerateDescFactorial α x n = ∑ k ∈ range (n + 1), generalizedEulerian α β r n k *
    degenerateDescFactorial β (x - r + β * ((n - k : ℕ) : ℂ)) n :=
    mul_degenerateDescFactorial_eq_sum_generalizedEulerian α β r x n

/-- Uniqueness of generalized Eulerian numbers in the unscaled strided falling-factorial
expansion whenever $\beta \ne 0$. -/
theorem eq_generalizedEulerian_of_factorial_expansion {α β r : ℂ} (hβ : β ≠ 0) (n : ℕ) (c : ℕ →
    ℂ) (h : ∀ x : ℂ, β ^ n * (n.factorial : ℂ) * degenerateDescFactorial α x n = ∑ k ∈ range (n
    + 1), c k * degenerateDescFactorial β (x - r + β * ((n - k : ℕ) : ℂ)) n) : ∀ k ≤ n, c k =
    generalizedEulerian α β r n k :=
  eq_generalizedEulerian_of_degenerateDescPochhammer_eq hβ n c <|
    poly_eq_of_eval_eq fun x ↦ by simpa [eval_finsetSum, eval_comp] using h x

/-- Continuity of $S_{n,k}$, $\hat S_{n,k}$, and $E_{n,k}$ on $\mathbb{C}^3$. -/
theorem continuous_triangles (n k : ℕ) : Continuous (fun p : ℂ × ℂ × ℂ ↦ generalizedStirling p.1
    p.2.1 p.2.2 n k) ∧ Continuous (fun p : ℂ × ℂ × ℂ ↦ scaledGeneralizedStirling p.1 p.2.1 p.2.2
    n k) ∧ Continuous (fun p : ℂ × ℂ × ℂ ↦ generalizedEulerian p.1 p.2.1 p.2.2 n k) := by
  have hS (m j : ℕ) : Continuous (fun p : ℂ × ℂ × ℂ ↦ generalizedStirling p.1 p.2.1 p.2.2 m j) := by
    induction m generalizing j with
    | zero => cases j <;> exact continuous_const
    | succ m ih =>
      cases j with
      | zero =>
        simp only [generalizedStirling_succ_zero]
        exact (continuous_snd.snd.sub (continuous_const.mul continuous_fst)).mul (ih 0)
      | succ j =>
        simp only [generalizedStirling_succ_succ]
        exact ((by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦
          -(m : ℂ) * p.1 + ((j + 1 : ℕ) : ℂ) * p.2.1 + p.2.2).mul (ih (j + 1))).add (ih j)
  have hE (m j : ℕ) : Continuous (fun p : ℂ × ℂ × ℂ ↦ generalizedEulerian p.1 p.2.1 p.2.2 m j) := by
    induction m generalizing j with
    | zero =>
      cases j <;> simp only [generalizedEulerian_zero_zero, generalizedEulerian_zero_succ] <;>
        exact continuous_const
    | succ m ih =>
      cases j with
      | zero =>
        simp only [generalizedEulerian_succ_zero]
        exact (continuous_snd.snd.sub (continuous_const.mul continuous_fst)).mul (ih 0)
      | succ j =>
        simp only [generalizedEulerian_succ_succ]
        exact ((by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦
            -(m : ℂ) * p.1 + ((j + 1 : ℕ) : ℂ) * p.2.1 + p.2.2).mul (ih (j + 1))).add
          ((by fun_prop : Continuous fun p : ℂ × ℂ × ℂ ↦
            (p.1 + p.2.1) * (m : ℂ) - p.2.1 * (j : ℂ) + (p.2.1 - p.2.2)).mul (ih j))
  refine ⟨hS n k, ?_, hE n k⟩; simp only [scaledGeneralizedStirling_def]
  exact ((continuous_snd.fst.pow k).mul continuous_const).mul (hS n k)

/-- Apex unity and joint scaling homogeneity of $S_{n,k}$, $\hat S_{n,k}$, and $E_{n,k}$. -/
theorem apex_and_homogeneity (lam α β r : ℂ) (n k : ℕ) : generalizedStirling α β r 0 0 = 1 ∧
    scaledGeneralizedStirling α β r 0 0 = 1 ∧ generalizedEulerian α β r 0 0 = 1 ∧
    generalizedStirling (lam * α) (lam * β) (lam * r) n k = lam ^ (n - k) * generalizedStirling
    α β r n k ∧ scaledGeneralizedStirling (lam * α) (lam * β) (lam * r) n k = lam ^ n *
    scaledGeneralizedStirling α β r n k ∧ generalizedEulerian (lam * α) (lam * β) (lam * r) n k
    = lam ^ n * generalizedEulerian α β r n k := ⟨generalizedStirling_zero_zero α β r,
    scaledGeneralizedStirling_zero_zero α β r, generalizedEulerian_zero_zero α β r,
    generalizedStirling_homogeneity lam α β r n k, scaledGeneralizedStirling_homogeneity lam α β
    r n k, generalizedEulerian_homogeneity lam α β r n k⟩

/-- Integrality of $S_{n,k}$, $\hat S_{n,k}$, and $E_{n,k}$ over $\mathbb{Z}$. -/
theorem intCast_triangles (a b r₀ : ℤ) (n k : ℕ) : generalizedStirling (a : ℂ) (b : ℂ) (r₀ : ℂ)
    n k = (generalizedStirling a b r₀ n k : ℤ) ∧ scaledGeneralizedStirling (a : ℂ) (b : ℂ) (r₀ :
    ℂ) n k = (scaledGeneralizedStirling a b r₀ n k : ℤ) ∧ generalizedEulerian (a : ℂ) (b : ℂ)
    (r₀ : ℂ) n k = (generalizedEulerian a b r₀ n k : ℤ) :=
  ⟨by simpa using ((Int.castRingHom ℂ).map_generalizedStirling a b r₀ n k).symm,
    by simpa using ((Int.castRingHom ℂ).map_scaledGeneralizedStirling a b r₀ n k).symm,
    by simpa using ((Int.castRingHom ℂ).map_generalizedEulerian a b r₀ n k).symm⟩

/-- Homogeneous integral multivariate polynomials in $\mathbb{Z}[\alpha, \beta, r]$ for
$S_{n,k}$ (degree $n - k$ for $k \le n$), $\hat S_{n,k}$ (degree $n$), and $E_{n,k}$ (degree $n$).
-/
theorem isHomogeneous_mvPolynomial_triangles (n k : ℕ) : (k ≤ n → (generalizedStirling
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 2)
    n k).IsHomogeneous (n - k)) ∧ (scaledGeneralizedStirling (MvPolynomial.X (0 : Fin 3) :
    MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 2) n k).IsHomogeneous n ∧
    (generalizedEulerian (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1)
    (MvPolynomial.X 2) n k).IsHomogeneous n := by
  let P := MvPolynomial (Fin 3) ℤ
  let X₀ : P := MvPolynomial.X 0; let X₁ : P := MvPolynomial.X 1; let X₂ : P := MvPolynomial.X 2
  have hX1 : X₁.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ 1
  have hlin (a b c : ℤ) : (MvPolynomial.C a * X₀ + MvPolynomial.C b * X₁ + MvPolynomial.C c * X₂ :
      P).IsHomogeneous 1 := (((MvPolynomial.isHomogeneous_X ℤ 0).C_mul a).add (hX1.C_mul b)).add
    ((MvPolynomial.isHomogeneous_X ℤ 2).C_mul c)
  have hstep0 (m : ℕ) : (X₂ - (m : P) * X₀).IsHomogeneous 1 := by
    rw [show X₂ - (m : P) * X₀ = MvPolynomial.C (-(m : ℤ)) * X₀ + MvPolynomial.C 0 * X₁ +
      MvPolynomial.C 1 * X₂ by simp [map_neg, map_natCast]; ring]; exact hlin _ _ _
  have hstep1 (m j : ℕ) : (-(m : P) * X₀ + ((j + 1 : ℕ) : P) * X₁ + X₂).IsHomogeneous 1 := by
    rw [show -(m : P) * X₀ + ((j + 1 : ℕ) : P) * X₁ + X₂ = MvPolynomial.C (-(m : ℤ)) * X₀ +
      MvPolynomial.C ((j + 1 : ℕ) : ℤ) * X₁ + MvPolynomial.C 1 * X₂ by simp [map_neg, map_natCast]]
    exact hlin _ _ _
  have hS (m j : ℕ) (hj : j ≤ m) : (generalizedStirling X₀ X₁ X₂ m j).IsHomogeneous (m - j) := by
    induction m generalizing j with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hj
      simpa [generalizedStirling_zero_zero] using MvPolynomial.isHomogeneous_one (Fin 3) ℤ
    | succ m ih =>
      cases j with
      | zero =>
        rw [generalizedStirling_succ_zero, Nat.sub_zero]
        simpa [add_comm 1 m] using (hstep0 m).mul (ih 0 (Nat.zero_le m))
      | succ j =>
        rcases eq_or_lt_of_le hj with hjeq | hjlt
        · cases Nat.succ.inj hjeq; simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℤ
        · rw [generalizedStirling_succ_succ, Nat.succ_sub_succ_eq_sub]
          refine MvPolynomial.IsHomogeneous.add ?_ (ih j (by omega))
          simpa [show 1 + (m - (j + 1)) = m - j by omega] using
            (hstep1 m j).mul (ih (j + 1) (Nat.le_of_lt_succ hjlt))
  have hShat : (scaledGeneralizedStirling X₀ X₁ X₂ n k).IsHomogeneous n := by
    by_cases hkn : k ≤ n
    · rw [scaledGeneralizedStirling_def, mul_comm (X₁ ^ k) (k.factorial : P), mul_assoc,
        ← MvPolynomial.C_eq_natCast]
      have hkpow : (X₁ ^ k).IsHomogeneous k := by simpa using hX1.pow k
      simpa only [Nat.add_sub_of_le hkn] using (hkpow.mul (hS n k hkn)).C_mul (k.factorial : ℤ)
    · rw [scaledGeneralizedStirling_eq_zero_of_lt _ _ _ (by omega)]
      exact MvPolynomial.isHomogeneous_zero (Fin 3) ℤ n
  have hE (m j : ℕ) : (generalizedEulerian X₀ X₁ X₂ m j).IsHomogeneous m := by
    induction m generalizing j with
    | zero =>
      cases j
      · simpa [generalizedEulerian_zero_zero] using MvPolynomial.isHomogeneous_one (Fin 3) ℤ
      · simpa [generalizedEulerian_zero_succ] using MvPolynomial.isHomogeneous_zero (Fin 3) ℤ 0
    | succ m ih =>
      cases j with
      | zero => rw [generalizedEulerian_succ_zero]; simpa [add_comm 1 m] using (hstep0 m).mul (ih 0)
      | succ j =>
        rw [generalizedEulerian_succ_succ]
        have hc2 : ((X₀ + X₁) * (m : P) - X₁ * (j : P) + (X₁ - X₂)).IsHomogeneous 1 := by
          rw [show (X₀ + X₁) * (m : P) - X₁ * (j : P) + (X₁ - X₂) = MvPolynomial.C (m : ℤ) * X₀ +
            MvPolynomial.C ((m : ℤ) - (j : ℤ) + 1) * X₁ + MvPolynomial.C (-1 : ℤ) * X₂ by
              simp [map_add, map_sub, map_neg, map_natCast]; ring]; exact hlin _ _ _
        simpa [add_comm 1 m] using ((hstep1 m j).mul (ih (j + 1))).add (hc2.mul (ih j))
  exact ⟨hS n k, hShat, hE n k⟩

end PolynomialBases

/-! ### 2. Infinite matrix algebra, LU/LDU factorizations, and Spivey–Pan decomposition -/

section InfiniteMatrices

/-- Infinite $\mathbb{N} \times \mathbb{N}$ matrices with entries in $\mathbb{C}$. -/
abbrev InfMatrix : Type := ℕ → ℕ → ℂ

/-- The infinite identity matrix $\mathcal{I} = [\delta_{n,k}]$. -/
def idMat : InfMatrix := fun n k ↦ if n = k then 1 else 0
theorem idMat_def : idMat = fun n k ↦ if n = k then 1 else 0 := by rfl
@[simp, grind =] theorem idMat_apply (n k : ℕ) : idMat n k = if n = k then 1 else 0 := by rfl

/-- Transpose $\mathcal{A}^t$ of an infinite matrix $\mathcal{A}$. -/
def infMatTranspose (A : InfMatrix) : InfMatrix := fun n k ↦ A k n
theorem infMatTranspose_def (A : InfMatrix) : infMatTranspose A = fun n k ↦ A k n := by rfl
@[simp, grind =] theorem infMatTranspose_apply (A : InfMatrix) (n k : ℕ) :
    infMatTranspose A n k = A k n := by rfl
@[simp] theorem infMatTranspose_involutive (A : InfMatrix) :
    infMatTranspose (infMatTranspose A) = A := by rfl

/-- Row-finiteness of an infinite matrix: each row vanishes past a finite column bound. -/
def IsRowFinite (A : InfMatrix) : Prop := ∀ n, ∃ N, ∀ k, N < k → A n k = 0
theorem isRowFinite_iff (A : InfMatrix) :
    IsRowFinite A ↔ ∀ n, ∃ N, ∀ k, N < k → A n k = 0 := by rfl

/-- Column-finiteness of an infinite matrix: each column vanishes past a finite row bound. -/
def IsColFinite (B : InfMatrix) : Prop := ∀ m, ∃ N, ∀ k, N < k → B k m = 0
theorem isColFinite_iff (B : InfMatrix) :
    IsColFinite B ↔ ∀ m, ∃ N, ∀ k, N < k → B k m = 0 := by rfl

/-- Lower triangularity ($A_{n,k} = 0$ for $n < k$) of an infinite matrix. -/
def IsLowerTriangular (A : InfMatrix) : Prop := ∀ n k, n < k → A n k = 0
theorem isLowerTriangular_iff (A : InfMatrix) :
    IsLowerTriangular A ↔ ∀ n k, n < k → A n k = 0 := by rfl

/-- Upper triangularity ($B_{n,k} = 0$ for $k < n$) of an infinite matrix. -/
def IsUpperTriangular (B : InfMatrix) : Prop := ∀ n k, k < n → B n k = 0
theorem isUpperTriangular_iff (B : InfMatrix) :
    IsUpperTriangular B ↔ ∀ n k, k < n → B n k = 0 := by rfl
theorem IsLowerTriangular.isRowFinite {A : InfMatrix} (hA : IsLowerTriangular A) : IsRowFinite A
    := fun n ↦ ⟨n, fun k hk ↦ hA n k hk⟩
theorem IsUpperTriangular.isColFinite {B : InfMatrix} (hB : IsUpperTriangular B) : IsColFinite B
    := fun m ↦ ⟨m, fun k hk ↦ hB k m hk⟩
theorem IsLowerTriangular.transpose {A : InfMatrix} (hA : IsLowerTriangular A) :
    IsUpperTriangular (infMatTranspose A) := fun n k hkn ↦ hA k n hkn

/-- Product $\mathcal{A}\mathcal{B}$ of infinite matrices, reducing to a finite sum whenever
$\mathcal{A}$ is row-finite or $\mathcal{B}$ is column-finite. -/
noncomputable def infMatMul (A B : InfMatrix) : InfMatrix := fun n m ↦ ∑ᶠ k : ℕ, A n k * B k m
theorem infMatMul_def (A B : InfMatrix) :
    infMatMul A B = fun n m ↦ ∑ᶠ k : ℕ, A n k * B k m := by rfl
@[simp, grind =] theorem infMatMul_apply (A B : InfMatrix) (n m : ℕ) :
    infMatMul A B n m = ∑ᶠ k : ℕ, A n k * B k m := by rfl
theorem infMatMul_eq_sum_range (A B : InfMatrix) (n m N : ℕ) (hvan : ∀ k, N < k → A n k * B k m
    = 0) : infMatMul A B n m = ∑ k ∈ range (N + 1), A n k * B k m := by
  rw [infMatMul_apply]
  refine finsum_eq_finsetSum_of_support_subset _ (s := range (N + 1)) fun k hk ↦ ?_
  rw [Function.mem_support] at hk; rw [Finset.mem_coe, mem_range]
  by_contra hnot; exact hk (hvan k (by omega))
theorem infMatMul_eq_sum_of_isRowFinite {A : InfMatrix} (hA : IsRowFinite A) (B : InfMatrix) (n
    m : ℕ) : ∃ N, infMatMul A B n m = ∑ k ∈ range (N + 1), A n k * B k m := by
  obtain ⟨N, hN⟩ := hA n
  exact ⟨N, infMatMul_eq_sum_range A B n m N fun k hk ↦ by rw [hN k hk, zero_mul]⟩
theorem infMatMul_eq_sum_of_isColFinite (A : InfMatrix) {B : InfMatrix} (hB : IsColFinite B) (n
    m : ℕ) : ∃ N, infMatMul A B n m = ∑ k ∈ range (N + 1), A n k * B k m := by
  obtain ⟨N, hN⟩ := hB m
  exact ⟨N, infMatMul_eq_sum_range A B n m N fun k hk ↦ by rw [hN k hk, mul_zero]⟩
theorem infMatMul_eq_sum_of_isLowerTriangular_left {A : InfMatrix} (hA : IsLowerTriangular A) (B
    : InfMatrix) (n m : ℕ) : infMatMul A B n m = ∑ k ∈ range (n + 1), A n k * B k m :=
  infMatMul_eq_sum_range A B n m n fun k hk ↦ by rw [hA n k hk, zero_mul]
theorem infMatMul_eq_sum_of_isUpperTriangular_right (A : InfMatrix) {B : InfMatrix} (hB :
    IsUpperTriangular B) (n m : ℕ) : infMatMul A B n m = ∑ k ∈ range (m + 1), A n k * B k m :=
  infMatMul_eq_sum_range A B n m m fun k hk ↦ by rw [hB k m hk, mul_zero]
theorem infMatMul_assoc_of_rowFinite_colFinite {A B C : InfMatrix} (hA : IsRowFinite A) (hC :
    IsColFinite C) : infMatMul (infMatMul A B) C = infMatMul A (infMatMul B C) := by
  ext n m; obtain ⟨NA, hNA⟩ := hA n; obtain ⟨NC, hNC⟩ := hC m
  rw [infMatMul_eq_sum_range (infMatMul A B) C n m NC (fun j hj ↦ by rw [hNC j hj, mul_zero]),
    infMatMul_eq_sum_range A (infMatMul B C) n m NA (fun k hk ↦ by rw [hNA k hk, zero_mul])]
  have h1 : ∑ j ∈ range (NC + 1), infMatMul A B n j * C j m = ∑ j ∈ range (NC + 1), (∑ k ∈ range
    (NA + 1), A n k * B k j) * C j m := sum_congr rfl fun j _ ↦ by
      rw [infMatMul_eq_sum_range A B n j NA (fun k hk ↦ by rw [hNA k hk, zero_mul])]
  have h2 : ∑ k ∈ range (NA + 1), A n k * infMatMul B C k m = ∑ k ∈ range (NA + 1), A n k * ∑ j
    ∈ range (NC + 1), B k j * C j m := sum_congr rfl fun k _ ↦ by
      rw [infMatMul_eq_sum_range B C k m NC (fun j hj ↦ by rw [hNC j hj, mul_zero])]
  rw [h1, h2]; simp_rw [sum_mul, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
theorem infMatMul_assoc_of_rowFinite_left {A B : InfMatrix} (C : InfMatrix) (hA : IsRowFinite A)
    (hB : IsRowFinite B) : infMatMul (infMatMul A B) C = infMatMul A (infMatMul B C) := by
  ext n m; obtain ⟨NA, hNA⟩ := hA n; let NB : ℕ := (range (NA + 1)).sup fun k ↦ (hB k).choose
  have hNB (k : ℕ) (hk : k ≤ NA) (j : ℕ) (hj : NB < j) : B k j = 0 := (hB k).choose_spec j
    (lt_of_le_of_lt (Finset.le_sup (f := fun i ↦ (hB i).choose) (mem_range.mpr
    (Nat.lt_succ_of_le hk))) hj)
  have hAB (j : ℕ) (hj : NB < j) : infMatMul A B n j = 0 := by
    rw [infMatMul_eq_sum_range A B n j NA (fun k hk ↦ by rw [hNA k hk, zero_mul])]
    exact sum_eq_zero fun k hk ↦ by
      rw [hNB k (Nat.lt_succ_iff.mp (mem_range.mp hk)) j hj, mul_zero]
  rw [infMatMul_eq_sum_range (infMatMul A B) C n m NB (fun j hj ↦ by rw [hAB j hj, zero_mul]),
    infMatMul_eq_sum_range A (infMatMul B C) n m NA (fun k hk ↦ by rw [hNA k hk, zero_mul])]
  have h1 : ∑ j ∈ range (NB + 1), infMatMul A B n j * C j m = ∑ j ∈ range (NB + 1), (∑ k ∈ range
    (NA + 1), A n k * B k j) * C j m := sum_congr rfl fun j _ ↦ by
      rw [infMatMul_eq_sum_range A B n j NA (fun k hk ↦ by rw [hNA k hk, zero_mul])]
  rw [h1]; simp_rw [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun k hk ↦ ?_
  rw [infMatMul_eq_sum_range B C k m NB
    (fun j hj ↦ by rw [hNB k (Nat.lt_succ_iff.mp (mem_range.mp hk)) j hj, zero_mul]),
    mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- The generalized Stirling lower-triangular matrix $\mathcal{S}(\alpha, \beta; r)$. -/
def stirlingMat (α β r : ℂ) : InfMatrix := generalizedStirling α β r
theorem stirlingMat_def (α β r : ℂ) : stirlingMat α β r = generalizedStirling α β r := by rfl
@[simp, grind =] theorem stirlingMat_apply (α β r : ℂ) (n k : ℕ) :
    stirlingMat α β r n k = generalizedStirling α β r n k := by rfl
theorem isLowerTriangular_stirlingMat (α β r : ℂ) : IsLowerTriangular (stirlingMat α β r) := fun
    _ _ h ↦ generalizedStirling_eq_zero_of_lt α β r h

/-- The scaled generalized Stirling lower-triangular matrix $\hat{\mathcal{S}}(\alpha, \beta;
r)$. -/
def scaledStirlingMat (α β r : ℂ) : InfMatrix := scaledGeneralizedStirling α β r
theorem scaledStirlingMat_def (α β r : ℂ) :
    scaledStirlingMat α β r = scaledGeneralizedStirling α β r := by rfl
@[simp, grind =] theorem scaledStirlingMat_apply (α β r : ℂ) (n k : ℕ) :
    scaledStirlingMat α β r n k = scaledGeneralizedStirling α β r n k := by rfl
theorem isLowerTriangular_scaledStirlingMat (α β r : ℂ) : IsLowerTriangular (scaledStirlingMat α
    β r) := fun _ _ h ↦ scaledGeneralizedStirling_eq_zero_of_lt α β r h

/-- The generalized Eulerian lower-triangular matrix $\mathcal{E}(\alpha, \beta; r)$. -/
def eulerianMat (α β r : ℂ) : InfMatrix := generalizedEulerian α β r
theorem eulerianMat_def (α β r : ℂ) : eulerianMat α β r = generalizedEulerian α β r := by rfl
@[simp, grind =] theorem eulerianMat_apply (α β r : ℂ) (n k : ℕ) :
    eulerianMat α β r n k = generalizedEulerian α β r n k := by rfl
theorem isLowerTriangular_eulerianMat (α β r : ℂ) : IsLowerTriangular (eulerianMat α β r) := fun
    _ _ h ↦ generalizedEulerian_eq_zero_of_lt α β r h

/-- The generalized Vandermonde matrix $\mathcal{V}(\alpha, \beta; r) = \bigl[(\beta x +
r)^{\underline{n,\alpha}}\bigr]_{n,x\ge 0}$. -/
def vandermondeMat (α β r : ℂ) : InfMatrix := fun n x ↦ degenerateDescFactorial α (β * (x : ℂ) +
    r) n
theorem vandermondeMat_def (α β r : ℂ) :
    vandermondeMat α β r = fun n (x : ℕ) ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n := by rfl
@[simp, grind =] theorem vandermondeMat_apply (α β r : ℂ) (n x : ℕ) :
    vandermondeMat α β r n x = degenerateDescFactorial α (β * (x : ℂ) + r) n := by rfl

/-- The lower-triangular Pascal matrix $\mathcal{P} = \bigl[\binom{x}{k}\bigr]_{x,k\ge 0}$. -/
def pascalMat : InfMatrix := fun x k ↦ (x.choose k : ℂ)
theorem pascalMat_def : pascalMat = fun x k ↦ (x.choose k : ℂ) := by rfl
@[simp, grind =] theorem pascalMat_apply (x k : ℕ) : pascalMat x k = (x.choose k : ℂ) := by rfl
theorem isLowerTriangular_pascalMat : IsLowerTriangular pascalMat :=
  fun _ _ h ↦ by simp [Nat.choose_eq_zero_of_lt h]

/-- Inverse Pascal matrix $\mathcal{P}^{-1} = \bigl[(-1)^{k-x} \binom{k}{x}\bigr]_{k,x\ge 0}$.
-/
def pascalInvMat : InfMatrix := fun k x ↦ (-1 : ℂ) ^ (k - x) * (k.choose x : ℂ)
theorem pascalInvMat_def :
    pascalInvMat = fun k x ↦ (-1 : ℂ) ^ (k - x) * (k.choose x : ℂ) := by rfl
@[simp, grind =] theorem pascalInvMat_apply (k x : ℕ) :
    pascalInvMat k x = (-1 : ℂ) ^ (k - x) * (k.choose x : ℂ) := by rfl
theorem isLowerTriangular_pascalInvMat : IsLowerTriangular pascalInvMat :=
  fun _ _ h ↦ by simp [Nat.choose_eq_zero_of_lt h]

/-- The infinite diagonal factorial-scaling matrix $\mathcal{D}(\beta)$ with $(k, k)$ entry
$\beta^k k!$. -/
def diagScalingMat (β : ℂ) : InfMatrix := fun k j ↦ if k = j then β ^ k * (k.factorial : ℂ) else
    0
theorem diagScalingMat_def (β : ℂ) :
    diagScalingMat β = fun k j ↦ if k = j then β ^ k * (k.factorial : ℂ) else 0 := by rfl
@[simp, grind =] theorem diagScalingMat_apply (β : ℂ) (k j : ℕ) :
    diagScalingMat β k j = if k = j then β ^ k * (k.factorial : ℂ) else 0 := by rfl
theorem isLowerTriangular_diagScalingMat (β : ℂ) : IsLowerTriangular (diagScalingMat β) :=
  fun _ _ h ↦ by simp [h.ne]
theorem isUpperTriangular_diagScalingMat (β : ℂ) : IsUpperTriangular (diagScalingMat β) :=
  fun _ _ h ↦ by simp [h.ne']

/-- Involutive row-reversal transformation $\mathcal{M} \mapsto \mathcal{M}^{\mathrm{rev}}$ on
infinite lower-triangular matrices. -/
def revLowerTri (M : InfMatrix) : InfMatrix := fun n k ↦ if k ≤ n then M n (n - k) else 0
theorem revLowerTri_def (M : InfMatrix) :
    revLowerTri M = fun n k ↦ if k ≤ n then M n (n - k) else 0 := by rfl
@[simp, grind =] theorem revLowerTri_apply (M : InfMatrix) (n k : ℕ) :
    revLowerTri M n k = if k ≤ n then M n (n - k) else 0 := by rfl
theorem isLowerTriangular_revLowerTri (M : InfMatrix) : IsLowerTriangular (revLowerTri M) :=
  fun _ _ h ↦ by simp [Nat.not_le.mpr h]
theorem revLowerTri_involutive {M : InfMatrix} (hM : IsLowerTriangular M) : revLowerTri
    (revLowerTri M) = M := by
  ext n k; rw [revLowerTri_apply]; split_ifs with hkn
  · rw [revLowerTri_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.sub_le n k) hnot,
    Nat.sub_sub_self hkn]
  · exact (hM n k (by omega)).symm

/-- Mutual inversion $\mathcal{P}\mathcal{P}^{-1} = \mathcal{I}$ and
$\mathcal{P}^{-1}\mathcal{P} = \mathcal{I}$. -/
theorem pascalMat_mul_pascalInvMat : infMatMul pascalMat pascalInvMat = idMat := by
  ext x y; rw [infMatMul_eq_sum_of_isLowerTriangular_left isLowerTriangular_pascalMat, idMat_apply]
  simp only [pascalMat_apply, pascalInvMat_apply]; rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]; exact sum_eq_zero fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hk)) hlt)]
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot, sum_range_succ,
      sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    have hsub : ∑ k ∈ range (x + 1), (x.choose k : ℂ) * ((-1 : ℂ) ^ (k - y) * (k.choose y : ℂ)) =
        ∑ k ∈ Ico y (x + 1), (x.choose k : ℂ) * ((-1 : ℂ) ^ (k - y) * (k.choose y : ℂ)) :=
      (sum_subset (fun k hj ↦ mem_range.mpr (mem_Ico.mp hj).2) fun k hk hnot ↦ by
        simp only [mem_Ico] at hnot; have := mem_range.mp hk
        simp [Nat.choose_eq_zero_of_lt (by omega : k < y)]).symm
    rw [hsub, sum_Ico_eq_sum_range, show x + 1 - y = (x - y) + 1 by omega]
    have hch : ∑ t ∈ range ((x - y) + 1), (x.choose (y + t) : ℂ) * ((-1 : ℂ) ^ (y + t - y) *
          ((y + t).choose y : ℂ)) = (x.choose y : ℂ) * ∑ t ∈ range ((x - y) + 1),
          (-1 : ℂ) ^ t * ((x - y).choose t : ℂ) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
      have hmul := congrArg (Nat.cast : ℕ → ℂ)
        (Nat.choose_mul (n := x) (k := y + t) (s := y) (Nat.le_add_right y t))
      rw [Nat.add_sub_cancel_left] at hmul ⊢; push_cast at hmul ⊢
      linear_combination (-1 : ℂ) ^ t * hmul
    have halt := congrArg (Int.cast : ℤ → ℂ) (Int.alternating_sum_range_choose (n := x - y))
    push_cast at halt; rw [hch, halt, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
theorem pascalInvMat_mul_pascalMat : infMatMul pascalInvMat pascalMat = idMat := by
  ext k j; rw [infMatMul_eq_sum_of_isLowerTriangular_left isLowerTriangular_pascalInvMat,
    idMat_apply]; simp only [pascalInvMat_apply, pascalMat_apply]
  trans Δ_[1]^[k] (fun x : ℕ ↦ (x.choose j : ℂ)) 0
  · rw [fwdDiff_iter_eq_sum_shift]; exact sum_congr rfl fun x _ ↦ by simp [zsmul_eq_mul]
  · exact fwdDiff_iter_choose_zero j k

/-- Matrix multiplication, identity, and inversion rules for $\mathcal{S}(\alpha, \beta; r)$. -/
theorem stirlingMat_mul (α β γ r₁ r₂ : ℂ) : infMatMul (stirlingMat α β r₁) (stirlingMat β γ r₂) =
    stirlingMat α γ (r₁ + r₂) := by
  ext n k; rw [infMatMul_eq_sum_of_isLowerTriangular_left (isLowerTriangular_stirlingMat α β r₁)]
  exact generalizedStirling_mul_matrix α β γ r₁ r₂ n k
theorem stirlingMat_same_zero (α : ℂ) : stirlingMat α α 0 = idMat := by ext n k; simp
theorem stirlingMat_mul_inv (α β r : ℂ) : infMatMul (stirlingMat α β r) (stirlingMat β α (-r)) =
    idMat ∧ infMatMul (stirlingMat β α (-r)) (stirlingMat α β r) = idMat :=
  ⟨by rw [stirlingMat_mul, add_neg_cancel, stirlingMat_same_zero],
    by rw [stirlingMat_mul, neg_add_cancel, stirlingMat_same_zero]⟩

/-- Generalized Vandermonde $\mathrm{LU}$ decomposition and its inverse. -/
theorem vandermondeMat_lu_and_inverse (α β r : ℂ) : vandermondeMat α β r = infMatMul
    (scaledStirlingMat α β r) (infMatTranspose pascalMat) ∧ scaledStirlingMat α β r = infMatMul
    (vandermondeMat α β r) (infMatTranspose pascalInvMat) := by
  refine ⟨?_, ?_⟩
  · ext n x; rw [vandermondeMat_apply, infMatMul_eq_sum_of_isLowerTriangular_left
      (isLowerTriangular_scaledStirlingMat α β r)]
    exact degenerateDescFactorial_natCast_add_eq_sum_scaledGeneralizedStirling α β r x n
  · ext n k; rw [scaledStirlingMat_apply, infMatMul_eq_sum_of_isUpperTriangular_right _
      isLowerTriangular_pascalInvMat.transpose, scaledGeneralizedStirling_eq_sum_choose]
    exact sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Compiling genuine-carrier counterexample to the literal $\beta^k / k!$ diagonal scaling in
the printed $\mathrm{LDU}$ formula at $(\alpha, \beta; r) = (0, 1; 0)$ and $(n, x) = (2, 2)$. -/
theorem vandermonde_ldu_div_factorial_counterexample : (∑ k ∈ range 3, generalizedStirling (0 :
    ℂ) 1 0 2 k * ((1 : ℂ) ^ k / (k.factorial : ℂ)) * ((2 : ℕ).choose k : ℂ)) = (5 / 2 : ℂ) ∧
    vandermondeMat 0 1 0 2 2 = (4 : ℂ) ∧ (∑ k ∈ range 3, generalizedStirling (0 : ℂ) 1 0 2 k *
    ((1 : ℂ) ^ k / (k.factorial : ℂ)) * ((2 : ℕ).choose k : ℂ)) ≠ vandermondeMat 0 1 0 2 2 ∧
    infMatMul (infMatMul (stirlingMat 0 1 0) (fun k j ↦ if k = j then (1 : ℂ) ^ k / (k.factorial
    : ℂ) else 0)) (infMatTranspose pascalMat) 2 2 ≠ vandermondeMat 0 1 0 2 2 := by
  have hsum : (∑ k ∈ range 3, generalizedStirling (0 : ℂ) 1 0 2 k * ((1 : ℂ) ^ k /
      (k.factorial : ℂ)) * ((2 : ℕ).choose k : ℂ)) = (5 / 2 : ℂ) := by
    simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty,
      generalizedStirling_stirlingSecond]; norm_num [Nat.stirlingSecond, Nat.factorial]
  have hv : vandermondeMat 0 1 0 2 2 = (4 : ℂ) := by simp [vandermondeMat_apply]; norm_num
  have hmat : infMatMul (infMatMul (stirlingMat 0 1 0) (fun k j ↦ if k = j then (1 : ℂ) ^ k /
      (k.factorial : ℂ) else 0)) (infMatTranspose pascalMat) 2 2 = ∑ k ∈ range 3,
      generalizedStirling (0 : ℂ) 1 0 2 k * ((1 : ℂ) ^ k / (k.factorial : ℂ)) *
        ((2 : ℕ).choose k : ℂ) := by
    rw [infMatMul_eq_sum_of_isUpperTriangular_right _ isLowerTriangular_pascalMat.transpose]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [infMatMul_eq_sum_of_isLowerTriangular_left (isLowerTriangular_stirlingMat 0 1 0)]
    simp_rw [mul_ite, mul_zero, sum_ite_eq', mem_range]; simp [mem_range.mp hk]
  have hne : (5 / 2 : ℂ) ≠ (4 : ℂ) := by norm_num
  exact ⟨hsum, hv, by rw [hsum, hv]; exact hne, by rw [hmat, hsum, hv]; exact hne⟩

/-- Repaired generalized Vandermonde $\mathrm{LDU}$ decomposition with $\mathcal{D}(\beta)_{k,k} =
\beta^k k!$ and unit diagonals on $\mathcal{S}(\alpha, \beta; r)$ and $\mathcal{P}^t$. -/
theorem vandermonde_ldu (α β r : ℂ) : infMatMul (stirlingMat α β r) (diagScalingMat β) =
    scaledStirlingMat α β r ∧ vandermondeMat α β r = infMatMul (infMatMul (stirlingMat α β r)
    (diagScalingMat β)) (infMatTranspose pascalMat) ∧ vandermondeMat α β r = infMatMul
    (stirlingMat α β r) (infMatMul (diagScalingMat β) (infMatTranspose pascalMat)) ∧ (∀ n,
    stirlingMat α β r n n = 1) ∧ (∀ n, infMatTranspose pascalMat n n = 1) := by
  have hSD : infMatMul (stirlingMat α β r) (diagScalingMat β) = scaledStirlingMat α β r := by
    ext n k; rw [infMatMul_eq_sum_of_isUpperTriangular_right _ (isUpperTriangular_diagScalingMat β)]
    simp_rw [stirlingMat_apply, diagScalingMat_apply, mul_ite, mul_zero, sum_ite_eq', mem_range]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_self k) hnot,
      scaledStirlingMat_apply, scaledGeneralizedStirling_def, mul_comm]
  have hLDU : vandermondeMat α β r = infMatMul (infMatMul (stirlingMat α β r) (diagScalingMat β))
      (infMatTranspose pascalMat) := by rw [hSD, (vandermondeMat_lu_and_inverse α β r).1]
  exact ⟨hSD, hLDU, hLDU.trans (infMatMul_assoc_of_rowFinite_colFinite
    (isLowerTriangular_stirlingMat α β r).isRowFinite
    isLowerTriangular_pascalMat.transpose.isColFinite), fun n ↦ by simp, fun n ↦ by simp⟩

/-- Classical Vandermonde specialization at $(\alpha, \beta; r) = (0, 1; 0)$ into Stirling
subset numbers. -/
theorem classical_vandermonde_specialization (n x : ℕ) : vandermondeMat 0 1 0 n x = (x : ℂ) ^ n
    ∧ (x : ℂ) ^ n = ∑ j ∈ range (n + 1), (Nat.stirlingSecond n j : ℂ) * (j.factorial : ℂ) *
    (x.choose j : ℂ) := by
  have hv : vandermondeMat 0 1 0 n x = (x : ℂ) ^ n := by simp
  have hlu := congrFun (congrFun (vandermondeMat_lu_and_inverse 0 1 0).1 n) x
  rw [hv, infMatMul_eq_sum_of_isLowerTriangular_left (isLowerTriangular_scaledStirlingMat 0 1
    0)] at hlu
  refine ⟨hv, hlu.trans (sum_congr rfl fun j _ ↦ ?_)⟩
  simp only [scaledStirlingMat_apply, scaledGeneralizedStirling_def,
    generalizedStirling_stirlingSecond, infMatTranspose_apply, pascalMat_apply, one_pow,
    one_mul]
  ring

/-- Classical combinatorial specializations of $S_{n,k}(\alpha, \beta; r)$ to Stirling subset
numbers, binomial coefficients, and unsigned/signed Stirling cycle numbers. -/
theorem classical_stirling_specializations (n k : ℕ) : generalizedStirling (0 : ℂ) 1 0 n k =
    (Nat.stirlingSecond n k : ℂ) ∧ generalizedStirling (0 : ℂ) 0 1 n k = (n.choose k : ℂ) ∧
    generalizedStirling (-1 : ℂ) 0 0 n k = (Nat.stirlingFirst n k : ℂ) ∧ generalizedStirling (1
    : ℂ) 0 0 n k = (Nat.signedStirlingFirst n k : ℂ) ∧ (-1 : ℂ) ^ (n - k) * generalizedStirling
    (1 : ℂ) 0 0 n k = (Nat.stirlingFirst n k : ℂ) := by
  have hhom := generalizedStirling_homogeneity (-1 : ℂ) 1 0 0 n k
  rw [mul_one, mul_zero] at hhom
  exact ⟨by simp, by simp, by simp, by simp,
    hhom.symm.trans (generalizedStirling_stirlingFirst (R := ℂ) n k)⟩

/-- Classical combinatorial specializations of $E_{n,k}(\alpha, \beta; r)$ to descent-indexed
and traditionally indexed Eulerian numbers. -/
theorem classical_eulerian_specializations (n k : ℕ) : generalizedEulerian (0 : ℂ) 1 1 n k =
    (n.eulerianNumber k : ℂ) ∧ generalizedEulerian (0 : ℂ) 1 0 n 0 = (if n = 0 then 1 else 0) ∧
    (1 ≤ n → generalizedEulerian (0 : ℂ) 1 0 n (k + 1) = (n.eulerianNumber k : ℂ)) :=
    ⟨generalizedEulerian_zero_one_one n k, generalizedEulerian_zero_one_zero_zero n, fun hn ↦
    generalizedEulerian_zero_one_zero_succ hn k⟩

/-- Three-factor infinite-matrix decomposition $\mathcal{S}(\alpha, \beta; r) =
\mathcal{S}(\alpha, 0; 0)\, \mathcal{S}(0, 0; r)\, \mathcal{S}(0, \beta; 0)$ and the Spivey–Pan
sum formula. -/
theorem stirlingMat_triple_factorization_and_spivey_pan (α β r : ℂ) (n k : ℕ) : infMatMul
    (infMatMul (stirlingMat α 0 0) (stirlingMat 0 0 r)) (stirlingMat 0 β 0) = stirlingMat α β r
    ∧ generalizedStirling α β r n k = ∑ j ∈ Icc k n, ∑ p ∈ Icc k j, (-α) ^ (n - j) *
    (Nat.stirlingFirst n j : ℂ) * r ^ (j - p) * (j.choose p : ℂ) * β ^ (p - k) *
    (Nat.stirlingSecond p k : ℂ) :=
  ⟨by rw [stirlingMat_mul, zero_add, stirlingMat_mul, add_zero],
    generalizedStirling_decomposition α β r n k⟩

end InfiniteMatrices

/-! ### 3. Forward and truncated backward difference formulas -/

section DifferenceFormulas

/-- Truncated backward difference operator $\nabla_x$ on $\mathbb{N} \to \mathbb{C}$, with
$(\nabla_x f)(0) = f(0)$ and $(\nabla_x f)(x + 1) = f(x + 1) - f(x)$ (matching $f(-1) := 0$). -/
def bwdDiffNat (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | x + 1 => f (x + 1) - f x
theorem bwdDiffNat_def (f : ℕ → ℂ) (x : ℕ) :
    bwdDiffNat f x = match x with | 0 => f 0 | y + 1 => f (y + 1) - f y := by cases x <;> rfl
@[simp, grind =] theorem bwdDiffNat_zero (f : ℕ → ℂ) : bwdDiffNat f 0 = f 0 := by rfl
@[simp, grind =] theorem bwdDiffNat_succ (f : ℕ → ℂ) (x : ℕ) :
    bwdDiffNat f (x + 1) = f (x + 1) - f x := by rfl
theorem bwdDiffNat_iterate_apply (f : ℕ → ℂ) (m k : ℕ) : (bwdDiffNat^[m] f) k = ∑ x ∈ range (k +
    1), (-1 : ℂ) ^ (k - x) * (m.choose (k - x) : ℂ) * f x := by
  induction m generalizing k with
  | zero =>
    rw [Function.iterate_zero, id_eq, sum_range_succ, sum_eq_zero fun x hx ↦ by
      have := mem_range.mp hx; simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k - x)]]; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']; cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [bwdDiffNat_succ, ih (k + 1), ih k, sum_range_succ _ (k + 1), sum_range_succ _ (k + 1)]
      simp only [tsub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [add_sub_right_comm, ← sum_sub_distrib]; congr 1; refine sum_congr rfl fun x hx ↦ ?_
      have := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [show k + 1 - x = (k - x) + 1 by omega, pow_succ (-1 : ℂ) (k - x),
        Nat.choose_succ_succ m (k - x), Nat.cast_add]; ring

/-- Forward difference of falling factorials: $\Delta_x^j \bigl[(x)^{\underline k}\bigr] =
k^{\underline j} (x)^{\underline{k-j}}$. -/
theorem fwdDiff_iter_descFactorial (j k x : ℕ) : (Δ_[1]^[j] (fun y : ℕ ↦ (y.descFactorial k :
    ℂ))) x = (k.descFactorial j : ℂ) * (x.descFactorial (k - j) : ℂ) := by
  have hfun : (fun y : ℕ ↦ (y.descFactorial k : ℂ)) = (k.factorial : ℂ) • fun y : ℕ ↦ (y.choose
    k : ℂ) := by
    ext y; simp [Nat.descFactorial_eq_factorial_mul_choose]
  rw [hfun, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt j k with hjk | hkj
  · have hk : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
    have hch : Δ_[1]^[j] (fun y : ℕ ↦ (y.choose k : ℂ)) =
        fun y : ℕ ↦ (y.choose (k - j) : ℂ) := by nth_rw 1 [hk]; exact fwdDiff_iter_choose (k - j) j
    rw [hch]; dsimp only
    have hnat : k.factorial * x.choose (k - j) = k.descFactorial j * x.descFactorial (k - j) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose k j,
        Nat.descFactorial_eq_factorial_mul_choose x (k - j), ←
        Nat.choose_mul_factorial_mul_factorial hjk]; ring
    exact_mod_cast hnat
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkj
    have hzero : Δ_[1]^[k + d + 1] (fun y : ℕ ↦ (y.choose k : ℂ)) = 0 := by
      rw [show k + d + 1 = d + 1 + k by omega, Function.iterate_add_apply,
        show Δ_[1]^[k] (fun y : ℕ ↦ (y.choose k : ℂ)) = fun _ ↦ 1 from
          by simpa using fwdDiff_iter_choose (R := ℂ) 0 k,
        Function.iterate_succ_apply, fwdDiff_const]; ext z; simp [fwdDiff_iter_eq_sum_shift]
    rw [hzero, Pi.zero_apply, mul_zero,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < k + d + 1), Nat.cast_zero, zero_mul]

/-- Kronecker-delta extraction via iterated forward difference at $x = 0$. -/
theorem fwdDiff_extract_kronecker (j k : ℕ) : (j.factorial : ℂ)⁻¹ * (Δ_[1]^[j] (fun x : ℕ ↦
    (x.descFactorial k : ℂ))) 0 = if j = k then 1 else 0 := by
  have hfun : (fun x : ℕ ↦ (x.descFactorial k : ℂ)) = (k.factorial : ℂ) • fun x : ℕ ↦ (x.choose
    k : ℂ) := by
    ext x; simp [Nat.descFactorial_eq_factorial_mul_choose]
  rw [hfun, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, fwdDiff_iter_choose_zero]
  split_ifs with hjk
  · subst hjk; rw [mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
  · simp
private lemma coeff_one_sub_X_pow_complex (m i : ℕ) : PowerSeries.coeff i ((1 - PowerSeries.X :
    ℂ⟦X⟧) ^ m) = (-1 : ℂ) ^ i * (m.choose i : ℂ) := by
  induction m generalizing i with
  | zero => cases i <;> simp
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih]; cases i with
    | zero => simp
    | succ i =>
      rw [PowerSeries.coeff_succ_mul_X, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring

/-- Kronecker-delta extraction via iterated truncated backward difference at $x = j$ for $k \le
n$. -/
theorem bwdDiffNat_extract_kronecker {n k : ℕ} (hk : k ≤ n) (j : ℕ) : (n.factorial : ℂ)⁻¹ *
    (bwdDiffNat^[n + 1] (fun x : ℕ ↦ ((x + (n - k)).descFactorial n : ℂ))) j = if j = k then 1
    else 0 := by
  rw [bwdDiffNat_iterate_apply]
  have hterm : ∑ x ∈ range (j + 1), (-1 : ℂ) ^ (j - x) * ((n + 1).choose (j - x) : ℂ) * ((x + (n
    - k)).descFactorial n : ℂ) = (n.factorial : ℂ) * ∑ x ∈ range (j + 1), (-1 : ℂ) ^ (j - x) *
    ((n + 1).choose (j - x) : ℂ) * ((x + (n - k)).choose n : ℂ) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; ring
  rw [hterm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  let S : ℂ⟦X⟧ := PowerSeries.mk fun x ↦ ((x + (n - k)).choose n : ℂ)
  let I : ℂ⟦X⟧ := invOneSubPow ℂ (n + 1); have hS : S = (PowerSeries.X : ℂ⟦X⟧) ^ k * I := by
    rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℂ n]; ext x
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']; split_ifs with hxk
    · rw [PowerSeries.coeff_mk, show n + (x - k) = x + (n - k) by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hprod : (1 - PowerSeries.X : ℂ⟦X⟧) ^ (n + 1) * S = (PowerSeries.X : ℂ⟦X⟧) ^ k := by
    rw [hS]; calc (1 - PowerSeries.X : ℂ⟦X⟧) ^ (n + 1) * ((PowerSeries.X : ℂ⟦X⟧) ^ k * I)
      _ = (PowerSeries.X : ℂ⟦X⟧) ^ k * (I * (1 - PowerSeries.X) ^ (n + 1)) := by ring
      _ = (PowerSeries.X : ℂ⟦X⟧) ^ k := by
        rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℂ n,
          PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff j) hprod
  rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    at hcoeff
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ PowerSeries.coeff y ((1 -
    PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) * PowerSeries.coeff x S)] at hcoeff
  rw [← hcoeff]; exact sum_congr rfl fun x _ ↦ by
    rw [coeff_one_sub_X_pow_complex, PowerSeries.coeff_mk, mul_assoc]

/-- Forward-difference and inverse-binomial-transform representations of $\hat S_{n,k}$, with
vanishing outside $0 \le k \le n$. -/
theorem scaledStirling_fwdDiff_and_sum (α β r : ℂ) (n k : ℕ) : scaledGeneralizedStirling α β r n
    k = (Δ_[1]^[k] (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) 0 ∧ (Δ_[1]^[k]
    (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) 0 = ∑ x ∈ range (k + 1), (-1 :
    ℂ) ^ (k - x) * (k.choose x : ℂ) * degenerateDescFactorial α (β * (x : ℂ) + r) n ∧ (n < k →
    (Δ_[1]^[k] (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) 0 = 0) := by
  have hdiff : (Δ_[1]^[k] (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) 0 = ∑ x ∈
    range (k + 1), (-1 : ℂ) ^ (k - x) * (k.choose x : ℂ) * degenerateDescFactorial α (β * (x :
    ℂ) + r) n := by
    rw [fwdDiff_iter_eq_sum_shift]; exact sum_congr rfl fun x _ ↦ by simp [zsmul_eq_mul]
  have hS := scaledGeneralizedStirling_eq_sum_choose α β r n k
  exact ⟨hS.trans hdiff.symm, hdiff,
    fun hnk ↦ by rw [← hS.trans hdiff.symm, scaledGeneralizedStirling_eq_zero_of_lt α β r hnk]⟩

/-- Truncated backward-difference and inverse-binomial-transform representations of $E_{n,k}$,
with vanishing outside $0 \le k \le n$. -/
theorem eulerian_bwdDiff_and_sum (α β r : ℂ) (n k : ℕ) : generalizedEulerian α β r n k =
    (bwdDiffNat^[n + 1] (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) k ∧
    (bwdDiffNat^[n + 1] (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) + r) n)) k = ∑ x ∈
    range (k + 1), (-1 : ℂ) ^ (k - x) * ((n + 1).choose (k - x) : ℂ) * degenerateDescFactorial α
    (β * (x : ℂ) + r) n ∧ (n < k → (bwdDiffNat^[n + 1] (fun x : ℕ ↦ degenerateDescFactorial α (β
    * (x : ℂ) + r) n)) k = 0) := by
  have hdiff := bwdDiffNat_iterate_apply (fun x : ℕ ↦ degenerateDescFactorial α (β * (x : ℂ) +
    r) n) (n + 1) k
  have hE := generalizedEulerian_eq_sum_choose α β r n k
  exact ⟨hE.trans hdiff.symm, hdiff,
    fun hnk ↦ by rw [← hE.trans hdiff.symm, generalizedEulerian_eq_zero_of_lt α β r hnk]⟩

end DifferenceFormulas

/-! ### 4. Mutual binomial-transform duality and row-reversal matrix identities -/

section BinomialDuality

/-- Mutual binomial-transform duality between rows of $\hat{\mathcal{S}}$ and $\mathcal{E}$ for
$0 \le k \le n$. -/
theorem scaledStirling_eulerian_binomial_duality {n k : ℕ} (hk : k ≤ n) (α β r : ℂ) :
    scaledGeneralizedStirling α β r n k = ∑ j ∈ range (k + 1), ((n - j).choose (n - k) : ℂ) *
    generalizedEulerian α β r n j ∧ generalizedEulerian α β r n k = ∑ j ∈ range (k + 1), (-1 :
    ℂ) ^ (k - j) * ((n - j).choose (n - k) : ℂ) * scaledGeneralizedStirling α β r n j :=
    ⟨scaledGeneralizedStirling_eq_sum_generalizedEulerian hk α β r,
    generalizedEulerian_eq_sum_scaledGeneralizedStirling hk α β r⟩

/-- Row-reversed infinite-matrix identity $\hat{\mathcal{S}}^{\mathrm{rev}} =
\mathcal{E}^{\mathrm{rev}} \mathcal{P}$. -/
theorem revLowerTri_scaledStirlingMat_eq (α β r : ℂ) : revLowerTri (scaledStirlingMat α β r) =
    infMatMul (revLowerTri (eulerianMat α β r)) pascalMat := by
  ext n k
  rw [infMatMul_eq_sum_of_isLowerTriangular_left (isLowerTriangular_revLowerTri _),
    revLowerTri_apply]
  split_ifs with hkn
  · rw [scaledStirlingMat_apply, scaledGeneralizedStirling_eq_sum_generalizedEulerian
    (Nat.sub_le n k) α β r]
    have hsub : ∑ j ∈ range (n + 1), revLowerTri (eulerianMat α β r) n j * pascalMat j k = ∑ j ∈
      Ico k (n + 1), generalizedEulerian α β r n (n - j) * (j.choose k : ℂ) := by
      refine (sum_subset (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) fun j hj hnot ↦
        ?_).symm.trans (sum_congr rfl fun j hj ↦ ?_)
      · simp only [mem_Ico] at hnot; have := mem_range.mp hj
        simp [pascalMat_apply, Nat.choose_eq_zero_of_lt (by omega : j < k)]
      · have hjn := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
        simp [revLowerTri_apply, hjn, eulerianMat_apply, pascalMat_apply]
    rw [hsub, sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega,
      ← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n - k + 1 - 1 - j = n - k - j by omega, show n - (n - k - j) = k + j by omega,
      Nat.sub_sub_self hkn, show n - (k + j) = n - k - j by omega, mul_comm]
  · symm; refine sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by omega)
    rw [pascalMat_apply, Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero]

/-- Row-reversed inverse infinite-matrix identity $\mathcal{E}^{\mathrm{rev}} =
\hat{\mathcal{S}}^{\mathrm{rev}} \mathcal{P}^{-1}$. -/
theorem revLowerTri_eulerianMat_eq (α β r : ℂ) : revLowerTri (eulerianMat α β r) = infMatMul
    (revLowerTri (scaledStirlingMat α β r)) pascalInvMat := by
  rw [revLowerTri_scaledStirlingMat_eq, infMatMul_assoc_of_rowFinite_left pascalInvMat
    (isLowerTriangular_revLowerTri _).isRowFinite isLowerTriangular_pascalMat.isRowFinite,
    pascalMat_mul_pascalInvMat]
  ext n k; rw [infMatMul_eq_sum_of_isLowerTriangular_left (isLowerTriangular_revLowerTri _)]
  simp_rw [idMat_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  split_ifs with hkn <;> [rfl; exact isLowerTriangular_revLowerTri _ n k (by omega)]

/-- Matrix-algebraic restatements $\mathcal{V} = (\mathcal{E}^{\mathrm{rev}}
\mathcal{P})^{\mathrm{rev}} \mathcal{P}^t$ and $\mathcal{E}^{\mathrm{rev}} = \bigl[\mathcal{V}
(\mathcal{P}^{-1})^t\bigr]^{\mathrm{rev}} \mathcal{P}^{-1}$. -/
theorem vandermondeMat_and_eulerianMat_rev_identities (α β r : ℂ) : vandermondeMat α β r =
    infMatMul (revLowerTri (infMatMul (revLowerTri (eulerianMat α β r)) pascalMat))
    (infMatTranspose pascalMat) ∧ revLowerTri (eulerianMat α β r) = infMatMul (revLowerTri
    (infMatMul (vandermondeMat α β r) (infMatTranspose pascalInvMat))) pascalInvMat := by
  rw [← revLowerTri_scaledStirlingMat_eq, revLowerTri_involutive
    (isLowerTriangular_scaledStirlingMat α β r), ← (vandermondeMat_lu_and_inverse α β r).1, ←
    (vandermondeMat_lu_and_inverse α β r).2, ← revLowerTri_eulerianMat_eq]
  exact ⟨rfl, rfl⟩

end BinomialDuality

/-! ### 5. Row polynomials, bivariate EGFs, and formal PDEs -/

section GeneratingFunctionsAndPDEs

/-- Parametric row polynomial $\hat S_n(t) = \sum_{k=0}^n \hat S_{n,k}(\alpha, \beta; r)\, t^k
\in \mathbb{C}[X]$. -/
noncomputable def scaledStirlingRowPoly (α β r : ℂ) (n : ℕ) : ℂ[X] := ∑ k ∈ range (n + 1), C
    (scaledGeneralizedStirling α β r n k) * X ^ k
theorem scaledStirlingRowPoly_def (α β r : ℂ) (n : ℕ) : scaledStirlingRowPoly α β r n =
      ∑ k ∈ range (n + 1), C (scaledGeneralizedStirling α β r n k) * X ^ k := by rfl
@[simp, grind =] theorem coeff_scaledStirlingRowPoly (α β r : ℂ) (n k : ℕ) :
    (scaledStirlingRowPoly α β r n).coeff k = scaledGeneralizedStirling α β r n k := by
  rw [scaledStirlingRowPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hk <;> [rfl; exact (scaledGeneralizedStirling_eq_zero_of_lt α β r (by omega)).symm]
@[simp] theorem scaledStirlingRowPoly_zero (α β r : ℂ) : scaledStirlingRowPoly α β r 0 = 1 := by
  simp [scaledStirlingRowPoly_def]
theorem eval_scaledStirlingRowPoly (α β r t : ℂ) (n : ℕ) : (scaledStirlingRowPoly α β r n).eval
    t = ∑ k ∈ range (n + 1), scaledGeneralizedStirling α β r n k * t ^ k := by
  simp [scaledStirlingRowPoly_def, eval_finsetSum]
theorem eval_generalizedEulerianPoly_eq_sum (α β r t : ℂ) (n : ℕ) : (generalizedEulerianPoly α β
    r n).eval t = ∑ k ∈ range (n + 1), generalizedEulerian α β r n k * t ^ k := by
  simp [generalizedEulerianPoly_def, eval_finsetSum]

/-- Polynomial and rational-argument Möbius relations between $\hat S_n(t)$ and $E_n(t)$. -/
theorem rowPoly_mobius_relations (α β r : ℂ) (n : ℕ) : scaledStirlingRowPoly α β r n = ∑ k ∈
    range (n + 1), C (generalizedEulerian α β r n k) * X ^ k * (1 + X) ^ (n - k) ∧
    generalizedEulerianPoly α β r n = ∑ k ∈ range (n + 1), C (scaledGeneralizedStirling α β r n
    k) * X ^ k * (1 - X) ^ (n - k) ∧ (∀ t : ℂ, 1 + t ≠ 0 → (scaledStirlingRowPoly α β r n).eval
    t = (1 + t) ^ n * (generalizedEulerianPoly α β r n).eval (t / (1 + t))) ∧ (∀ t : ℂ, 1 - t ≠
    0 → (generalizedEulerianPoly α β r n).eval t = (1 - t) ^ n * (scaledStirlingRowPoly α β r
    n).eval (t / (1 - t))) := by
  have hp1 : scaledStirlingRowPoly α β r n = ∑ k ∈ range (n + 1), C (generalizedEulerian α β r n
    k) * X ^ k * (1 + X) ^ (n - k) := by
    rw [scaledStirlingRowPoly_def]
    exact sum_scaledGeneralizedStirling_eq_sum_generalizedEulerian α β r n
  have hp2 := generalizedEulerianPoly_eq_sum_scaledGeneralizedStirling α β r n
  refine ⟨hp1, hp2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hev := congrArg (Polynomial.eval t) hp1
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C] at hev
    rw [hev, eval_generalizedEulerianPoly_eq_sum, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hexp : (1 + t) ^ n = (1 + t) ^ k * (1 + t) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hdiv : (1 + t) ^ k * (t / (1 + t)) ^ k = t ^ k := by rw [← mul_pow, mul_div_cancel₀ t ht]
    rw [hexp]; linear_combination generalizedEulerian α β r n k * (1 + t) ^ (n - k) * hdiv.symm
  · have hev := congrArg (Polynomial.eval t) hp2
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C] at hev
    rw [hev, eval_scaledStirlingRowPoly, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hexp : (1 - t) ^ n = (1 - t) ^ k * (1 - t) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hdiv : (1 - t) ^ k * (t / (1 - t)) ^ k = t ^ k := by rw [← mul_pow, mul_div_cancel₀ t ht]
    rw [hexp]
    linear_combination scaledGeneralizedStirling α β r n k * (1 - t) ^ (n - k) * hdiv.symm
private lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) : ((∑ i ∈ s, f i : ℂ[X]) :
    ℂ⟦X⟧) = ∑ i ∈ s, (f i : ℂ⟦X⟧) := by
  ext1 m; rw [Polynomial.coeff_coe, finsetSum_coeff, map_sum]
  exact sum_congr rfl fun _ _ ↦ (Polynomial.coeff_coe _ m).symm

/-- Mutual formal Möbius transformations between `bivarStirlingEGF` and `bivarEulerianEGF` in
$(\mathbb{C}\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
theorem bivarEGF_mobius_relation_pair (α β r : ℂ) : bivarStirlingEGF α β r = rescale (1 +
    PowerSeries.X : ℂ⟦X⟧) (PowerSeries.mk fun n ↦
          subst ((PowerSeries.X : ℂ⟦X⟧) * invOfUnit (1 + PowerSeries.X) 1) (PowerSeries.coeff n
            (bivarEulerianEGF α β r))) ∧
      bivarEulerianEGF α β r = rescale (1 - PowerSeries.X : ℂ⟦X⟧) (PowerSeries.mk fun n ↦
          subst ((PowerSeries.X : ℂ⟦X⟧) * (invOneSubPow ℂ 1 : ℂ⟦X⟧)) (PowerSeries.coeff n
            (bivarStirlingEGF α β r))) := by
  refine ⟨?_, PowerSeries.bivarEulerianEGF_eq_rescale_map_subst_bivarStirlingEGF α β r⟩
  let u : ℂ⟦X⟧ := (PowerSeries.X : ℂ⟦X⟧) * invOfUnit (1 + PowerSeries.X : ℂ⟦X⟧) 1
  have hu : HasSubst u := HasSubst.X'.mul_left
  have hu_mul : (1 + PowerSeries.X : ℂ⟦X⟧) * u = (PowerSeries.X : ℂ⟦X⟧) := by
    dsimp only [u]; rw [mul_left_comm, PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
  ext1 n
  rw [PowerSeries.coeff_bivarStirlingEGF, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    PowerSeries.coeff_bivarEulerianEGF, PowerSeries.subst_smul hu, mul_smul_comm]
  congr 1
  have hcoe_poly : ((generalizedEulerianPoly α β r n : ℂ[X]) : ℂ⟦X⟧) = ∑ k ∈ range (n + 1),
    PowerSeries.C (generalizedEulerian α β r n k) * (PowerSeries.X : ℂ⟦X⟧) ^ k := by
    simp only [generalizedEulerianPoly_def, coe_poly_sum, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
  have hcoe_lhs : ∑ k ∈ range (n + 1), PowerSeries.C (scaledGeneralizedStirling α β r n k) *
    (PowerSeries.X : ℂ⟦X⟧) ^ k = ∑ k ∈ range (n + 1), PowerSeries.C (generalizedEulerian α β r n
    k) * (PowerSeries.X : ℂ⟦X⟧) ^ k * (1 + (PowerSeries.X : ℂ⟦X⟧)) ^ (n - k) := by
    have h := congrArg (fun p : ℂ[X] ↦ (p : ℂ⟦X⟧))
      (sum_scaledGeneralizedStirling_eq_sum_generalizedEulerian α β r n)
    simpa only [coe_poly_sum, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X] using h
  rw [hcoe_lhs, hcoe_poly, ← PowerSeries.coe_substAlgHom hu, map_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hexp : (1 + PowerSeries.X : ℂ⟦X⟧) ^ n = (1 + PowerSeries.X : ℂ⟦X⟧) ^ (n - k) * (1 +
    PowerSeries.X : ℂ⟦X⟧) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have huk : (1 + PowerSeries.X : ℂ⟦X⟧) ^ k * u ^ k = (PowerSeries.X : ℂ⟦X⟧) ^ k := by
    rw [← mul_pow, hu_mul]
  let c : ℂ⟦X⟧ := PowerSeries.C (generalizedEulerian α β r n k)
  rw [map_mul, map_pow, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom hu,
    PowerSeries.subst_C, hexp]
  change c * PowerSeries.X ^ k * (1 + PowerSeries.X) ^ (n - k) = (1 + PowerSeries.X : ℂ⟦X⟧) ^ (n
    - k) * (1 + PowerSeries.X) ^ k * (c * u ^ k)
  rw [← huk]; ring

/-- Parameter-$r$ difference representation $\hat S_{n,k}(\alpha, \beta; r) =
\Delta_{r,\beta}^k\bigl[(r)^{\underline{n,\alpha}}\bigr]$ and vertical EGF identities. -/
theorem stirling_vertical_egf_and_r_diff (α β r : ℂ) (n k : ℕ) : scaledGeneralizedStirling α β r
    n k = (Δ_[β]^[k] (fun r' : ℂ ↦ degenerateDescFactorial α r' n)) r ∧ stirlingVerticalEGF α β
    r k = degExp α r * (degExp α β - 1) ^ k ∧ (∀ z : ℂ, 1 + α * z ≠ 0 → (Δ_[β]^[k] (fun r' : ℂ ↦
    (1 + α * z) ^ (r' / α))) r = (1 + α * z) ^ (r / α) * ((1 + α * z) ^ (β / α) - 1) ^ k) := by
  refine ⟨?_, PowerSeries.stirlingVerticalEGF_eq α β r k, fun z hz ↦ ?_⟩
  · rw [scaledGeneralizedStirling_eq_sum_choose, fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [zsmul_eq_mul, nsmul_eq_mul]; push_cast; rw [add_comm r, mul_comm (j : ℂ) β]
  · induction k generalizing r with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih (r + β), ih r, add_div r β α,
        Complex.cpow_add _ _ hz, pow_succ]; ring

/-- Explicit formal bivariate EGFs in $(\mathbb{C}\llbracket X \rrbracket)\llbracket X
\rrbracket$ for $\alpha \ne 0$, expressed via formal binomial series and `invOfUnit`. -/
theorem bivarEGF_explicit_formal {α : ℂ} (hα : α ≠ 0) (β r : ℂ) : bivarStirlingEGF α β r =
    PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (rescale α (binomialSeries ℂ (r / α))) *
    invOfUnit (1 - PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * (PowerSeries.map (PowerSeries.C : ℂ
    →+* ℂ⟦X⟧) (rescale α (binomialSeries ℂ (β / α))) - 1)) 1 ∧ bivarEulerianEGF α β r =
    PowerSeries.C (1 - PowerSeries.X : ℂ⟦X⟧) * rescale (1 - PowerSeries.X : ℂ⟦X⟧)
    (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (rescale α (binomialSeries ℂ (r / α)))) *
    invOfUnit (1 - PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * rescale (1 - PowerSeries.X : ℂ⟦X⟧)
    (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (rescale α (binomialSeries ℂ (β / α)))))
    (Units.mkOfMulEqOne (1 - PowerSeries.X : ℂ⟦X⟧) (invOfUnit (1 - PowerSeries.X : ℂ⟦X⟧) 1)
            (PowerSeries.mul_invOfUnit _ 1 (by simp))) := by
  have hSt := PowerSeries.one_sub_mul_bivarStirlingEGF α β r
  have hEu := PowerSeries.one_sub_mul_bivarEulerianEGF α β r
  have hc0 (s : ℂ) : PowerSeries.constantCoeff (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧)
    (rescale α (binomialSeries ℂ (s / α)))) = 1 := by
    rw [← PowerSeries.degExp_eq_rescale_binomialSeries hα s, ←
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_degExp]; simp
  rw [PowerSeries.degExp_eq_rescale_binomialSeries hα r,
    PowerSeries.degExp_eq_rescale_binomialSeries hα β] at hSt hEu
  set Bβ := rescale α (binomialSeries ℂ (β / α)); set Br := rescale α (binomialSeries ℂ (r / α))
  let denS : (ℂ⟦X⟧)⟦X⟧ := 1 - PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * (PowerSeries.map
    (PowerSeries.C : ℂ →+* ℂ⟦X⟧) Bβ - 1)
  have hdenS : PowerSeries.constantCoeff denS = (1 : (ℂ⟦X⟧)ˣ) := by simp [denS, Bβ, hc0 β]
  let u1 : (ℂ⟦X⟧)ˣ := Units.mkOfMulEqOne (1 - PowerSeries.X : ℂ⟦X⟧) (invOfUnit (1 -
    PowerSeries.X : ℂ⟦X⟧) 1)
    (PowerSeries.mul_invOfUnit _ 1 (by simp))
  let denE : (ℂ⟦X⟧)⟦X⟧ := 1 - PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * rescale (1 - PowerSeries.X
    : ℂ⟦X⟧) (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) Bβ)
  have hdenE : PowerSeries.constantCoeff denE = u1 := by
    have hresc : PowerSeries.constantCoeff (rescale (1 - PowerSeries.X : ℂ⟦X⟧) (PowerSeries.map
      (PowerSeries.C : ℂ →+* ℂ⟦X⟧) Bβ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc0 β
    simp [denE, u1, hresc]
  refine ⟨?_, ?_⟩
  · calc bivarStirlingEGF α β r
      _ = (invOfUnit denS 1 * denS) * bivarStirlingEGF α β r := by
          rw [PowerSeries.invOfUnit_mul denS 1 hdenS, one_mul]
      _ = PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) Br * invOfUnit denS 1 := by
          rw [mul_assoc, hSt, mul_comm]
  · calc bivarEulerianEGF α β r
      _ = (invOfUnit denE u1 * denE) * bivarEulerianEGF α β r := by
          rw [PowerSeries.invOfUnit_mul denE u1 hdenE, one_mul]
      _ = PowerSeries.C (1 - PowerSeries.X : ℂ⟦X⟧) * rescale (1 - PowerSeries.X : ℂ⟦X⟧)
        (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) Br) * invOfUnit denE u1 := by
          rw [mul_assoc, hEu, mul_comm]

/-- Convergent complex-analytic bivariate EGF for $\hat S(t, z)$ when $\alpha \ne 0$. -/
theorem bivarStirling_analytic_egf {α β r t z : ℂ} {R : ℝ} (hα : α ≠ 0) (hzR : ‖z‖ < R) (hR :
    ‖α‖ * R ≤ 1) (hden : ∀ w ∈ Metric.ball (0 : ℂ) R, 1 - t * ((1 + α * w) ^ (β / α) - 1) ≠ 0) :
    HasSum (fun n : ℕ ↦ (scaledStirlingRowPoly α β r n).eval t * z ^ n / (n.factorial : ℂ)) ((1
    + α * z) ^ (r / α) / (1 - t * ((1 + α * z) ^ (β / α) - 1))) := by
  simpa only [eval_scaledStirlingRowPoly] using Complex.hasSum_bivarStirling_div_factorial hα
    hzR hR hden

/-- Convergent complex-analytic bivariate EGF for $E(t, z)$ when $\alpha \ne 0$. -/
theorem bivarEulerian_analytic_egf {α β r t z : ℂ} {R : ℝ} (hα : α ≠ 0) (hzR : ‖z‖ < R) (hR : ‖α
    * (1 - t)‖ * R ≤ 1) (hden : ∀ w ∈ Metric.ball (0 : ℂ) R, 1 - t * (1 + α * w - α * t * w) ^
    (β / α) ≠ 0) : HasSum (fun n : ℕ ↦ (generalizedEulerianPoly α β r n).eval t * z ^ n /
    (n.factorial : ℂ)) ((1 - t) * (1 + α * z - α * t * z) ^ (r / α) / (1 - t * (1 + α * z - α *
    t * z) ^ (β / α))) := by
  simpa only [eval_generalizedEulerianPoly_eq_sum] using
    Complex.hasSum_bivarEulerian_div_factorial hα hzR hR hden

/-- Formal partial derivative $\frac{\partial}{\partial z}$ in the outer variable of
$(\mathbb{C}\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
noncomputable def pderivZ (F : (ℂ⟦X⟧)⟦X⟧) : (ℂ⟦X⟧)⟦X⟧ := d⁄dX F
theorem pderivZ_def (F : (ℂ⟦X⟧)⟦X⟧) : pderivZ F = d⁄dX F := by rfl

/-- Formal partial derivative $\frac{\partial}{\partial t}$ in the inner variable of
$(\mathbb{C}\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
noncomputable def pderivT (F : (ℂ⟦X⟧)⟦X⟧) : (ℂ⟦X⟧)⟦X⟧ := PowerSeries.mk fun n ↦ d⁄dX
    (PowerSeries.coeff n F)
theorem pderivT_def (F : (ℂ⟦X⟧)⟦X⟧) :
    pderivT F = PowerSeries.mk fun n ↦ d⁄dX (PowerSeries.coeff n F) := by rfl
@[simp, grind =] theorem coeff_pderivT (F : (ℂ⟦X⟧)⟦X⟧) (n : ℕ) : PowerSeries.coeff n (pderivT F)
    = d⁄dX (PowerSeries.coeff n F) := by
  rw [pderivT_def, PowerSeries.coeff_mk]

/-- Formal partial differential equations satisfied by $\hat S(t, z)$ and $E(t, z)$ in
$(\mathbb{C}\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
theorem bivarEGF_formal_pdes (α β r : ℂ) : pderivZ (bivarStirlingEGF α β r) = -(PowerSeries.C
    (PowerSeries.C α : ℂ⟦X⟧) * (PowerSeries.X : (ℂ⟦X⟧)⟦X⟧)) * pderivZ (bivarStirlingEGF α β r) +
    PowerSeries.C (PowerSeries.C β * (1 + (PowerSeries.X : ℂ⟦X⟧)) * (PowerSeries.X : ℂ⟦X⟧)) *
    pderivT (bivarStirlingEGF α β r) + PowerSeries.C (PowerSeries.C r + PowerSeries.C β *
    (PowerSeries.X : ℂ⟦X⟧)) * bivarStirlingEGF α β r ∧ pderivZ (bivarEulerianEGF α β r) =
    PowerSeries.C (PowerSeries.C (-α) + PowerSeries.C (α + β) * (PowerSeries.X : ℂ⟦X⟧)) *
    (PowerSeries.X : (ℂ⟦X⟧)⟦X⟧) * pderivZ (bivarEulerianEGF α β r) + PowerSeries.C
    (PowerSeries.C β * (1 - (PowerSeries.X : ℂ⟦X⟧)) * (PowerSeries.X : ℂ⟦X⟧)) * pderivT
    (bivarEulerianEGF α β r) + PowerSeries.C (PowerSeries.C r + PowerSeries.C (β - r) *
    (PowerSeries.X : ℂ⟦X⟧)) * bivarEulerianEGF α β r := by
  rw [pderivZ_def, pderivT_def, pderivZ_def, pderivT_def]
  refine ⟨PowerSeries.derivative_bivarStirlingEGF α β r, ?_⟩
  have heq := PowerSeries.derivative_bivarEulerianEGF α β r
  have hc1 : PowerSeries.C (α + β) * (PowerSeries.X : ℂ⟦X⟧) - PowerSeries.C α =
      PowerSeries.C (-α) + PowerSeries.C (α + β) * PowerSeries.X := by rw [map_neg]; ring
  have hc2 : PowerSeries.C β * (PowerSeries.X : ℂ⟦X⟧) * (1 - PowerSeries.X) =
      PowerSeries.C β * (1 - PowerSeries.X) * PowerSeries.X := by ring
  rw [hc1, hc2] at heq; exact heq

end GeneratingFunctionsAndPDEs

/-! ### 6. Triangular GKP recurrences, reflection symmetry, and triangle edges -/

section RecurrencesAndEdges

/-- Triangular Graham–Knuth–Patashnik recurrences for $\hat S_{n,k}$, $E_{n,k}$, and $S_{n,k}$.
-/
theorem gkp_triangular_recurrences (α β r : ℂ) (n k : ℕ) : scaledGeneralizedStirling α β r (n +
    1) (k + 1) = (-α * (n : ℂ) + β * ((k + 1 : ℕ) : ℂ) + r) * scaledGeneralizedStirling α β r n
    (k + 1) + β * ((k + 1 : ℕ) : ℂ) * scaledGeneralizedStirling α β r n k ∧ generalizedEulerian
    α β r (n + 1) (k + 1) = (-α * (n : ℂ) + β * ((k + 1 : ℕ) : ℂ) + r) * generalizedEulerian α β
    r n (k + 1) + ((α + β) * (n : ℂ) - β * (k : ℂ) + (β - r)) * generalizedEulerian α β r n k ∧
    generalizedStirling α β r (n + 1) (k + 1) = (-α * (n : ℂ) + β * ((k + 1 : ℕ) : ℂ) + r) *
    generalizedStirling α β r n (k + 1) + generalizedStirling α β r n k :=
  ⟨by rw [scaledGeneralizedStirling_succ_succ]; ring,
    by rw [generalizedEulerian_succ_succ]; ring,
    by rw [generalizedStirling_succ_succ]; ring⟩

/-- Row-reversal reflection identity $\mathcal{E}^{\mathrm{rev}}(\alpha, \beta; r) =
\mathcal{E}(-\alpha, \beta; \beta - r)$ and its classical Eulerian specialization. -/
theorem eulerian_reflection_and_classical (α β r : ℂ) (n k : ℕ) : revLowerTri (eulerianMat α β
    r) = eulerianMat (-α) β (β - r) ∧ (k ≤ n → generalizedEulerian α β r n (n - k) =
    generalizedEulerian (-α) β (β - r) n k) ∧ (k ≤ n → (n.eulerianNumber (n - k) : ℂ) =
    generalizedEulerian (0 : ℂ) 1 0 n k) ∧ (1 ≤ k → k ≤ n → n.eulerianNumber (n - k) =
    n.eulerianNumber (k - 1)) := by
  refine ⟨?_, fun hj ↦ generalizedEulerian_sub hj α β r, fun hkn ↦ ?_, fun hk1 hkn ↦ ?_⟩
  · ext m j; rw [revLowerTri_apply, eulerianMat_apply, eulerianMat_apply]
    split_ifs with hjm
    · exact generalizedEulerian_sub hjm α β r
    · exact (generalizedEulerian_eq_zero_of_lt (-α) β (β - r) (by omega)).symm
  · simpa [generalizedEulerian_zero_one_one] using generalizedEulerian_sub hkn (0 : ℂ) 1 1
  · have hn1 : 1 ≤ n := le_trans hk1 hkn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
    have h011 := generalizedEulerian_sub hkn (0 : ℂ) 1 1
    rw [neg_zero, sub_self, generalizedEulerian_zero_one_one, add_comm 1 j,
      generalizedEulerian_zero_one_zero_succ hn1 j] at h011
    rw [add_comm 1 j, Nat.add_sub_cancel]; exact Nat.cast_injective h011

/-- Left and right edge evaluations of the triangles $\mathcal{S}$, $\hat{\mathcal{S}}$, and
$\mathcal{E}$. -/
theorem triangle_left_and_right_edges (α β r : ℂ) (n : ℕ) : generalizedStirling α β r n 0 =
    degenerateDescFactorial α r n ∧ scaledGeneralizedStirling α β r n 0 =
    degenerateDescFactorial α r n ∧ generalizedEulerian α β r n 0 = degenerateDescFactorial α r
    n ∧ generalizedStirling α β r n n = 1 ∧ scaledGeneralizedStirling α β r n n = β ^ n *
    (n.factorial : ℂ) ∧ generalizedEulerian α β r n n = risingStridedFactorial α (β - r) n :=
    ⟨generalizedStirling_zero_right α β r n, scaledGeneralizedStirling_zero_right α β r n,
    generalizedEulerian_zero_right α β r n, generalizedStirling_self α β r n,
    scaledGeneralizedStirling_self α β r n, (generalizedEulerian_self α β r n).trans
    (risingStridedFactorial_eq_degenerateDescFactorial α (β - r) n).symm⟩

end RecurrencesAndEdges

/-! ### 7. Parameter-`r` difference equations and Gregory–Newton series -/

section ParameterRDifferencesAndNewton

/-- Evaluation $F(0, z)$ of a bivariate formal power series $F(t, z) \in (\mathbb{C}\llbracket X
\rrbracket)\llbracket X \rrbracket$ at $t = 0$. -/
noncomputable def evalTZero (F : (ℂ⟦X⟧)⟦X⟧) : (ℂ⟦X⟧)⟦X⟧ := PowerSeries.map ((PowerSeries.C : ℂ
    →+* ℂ⟦X⟧).comp PowerSeries.constantCoeff) F
theorem evalTZero_def (F : (ℂ⟦X⟧)⟦X⟧) : evalTZero F =
      PowerSeries.map ((PowerSeries.C : ℂ →+* ℂ⟦X⟧).comp PowerSeries.constantCoeff) F := by rfl
@[simp, grind =] theorem evalTZero_bivarStirlingEGF (α β r : ℂ) : evalTZero (bivarStirlingEGF α
    β r) = PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (degExp α r) := by
  ext n k
  rw [evalTZero_def, PowerSeries.coeff_map, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.coeff_C, PowerSeries.coeff_map, PowerSeries.coeff_C, ←
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_coeff_bivarStirlingEGF,
    PowerSeries.stirlingVerticalEGF_zero]
@[simp, grind =] theorem evalTZero_bivarEulerianEGF (α β r : ℂ) : evalTZero (bivarEulerianEGF α
    β r) = PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (degExp α r) := by
  ext n k
  rw [evalTZero_def, PowerSeries.coeff_map, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.coeff_C, PowerSeries.coeff_map, PowerSeries.coeff_C, ←
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_coeff_bivarEulerianEGF,
    generalizedEulerian_zero_right, PowerSeries.coeff_degExp]

/-- Parameter-$r$ forward-difference equations on the bivariate EGFs $\hat S(t, z)$ and $E(t,
z)$ along steps $\alpha$ and $\beta$. -/
theorem bivarEGF_r_difference_equations (α β r : ℂ) : (Δ_[α] (fun r' : ℂ ↦ bivarStirlingEGF α β
    r')) r = PowerSeries.C (PowerSeries.C α : ℂ⟦X⟧) * (PowerSeries.X : (ℂ⟦X⟧)⟦X⟧) *
    bivarStirlingEGF α β r ∧ PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * (Δ_[β] (fun r' : ℂ ↦
    bivarStirlingEGF α β r')) r = bivarStirlingEGF α β r - evalTZero (bivarStirlingEGF α β r) ∧
    (Δ_[α] (fun r' : ℂ ↦ bivarEulerianEGF α β r')) r = PowerSeries.C (PowerSeries.C α * (1 -
    (PowerSeries.X : ℂ⟦X⟧))) * (PowerSeries.X : (ℂ⟦X⟧)⟦X⟧) * bivarEulerianEGF α β r ∧
    PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * (Δ_[β] (fun r' : ℂ ↦ bivarEulerianEGF α β r')) r =
    PowerSeries.C (1 - PowerSeries.X : ℂ⟦X⟧) * (bivarEulerianEGF α β r - rescale (1 -
    PowerSeries.X : ℂ⟦X⟧) (evalTZero (bivarEulerianEGF α β r))) ∧ (α ≠ 0 → PowerSeries.C
    (PowerSeries.X : ℂ⟦X⟧) * (Δ_[β] (fun r' : ℂ ↦ bivarEulerianEGF α β r')) r = PowerSeries.C (1
    - PowerSeries.X : ℂ⟦X⟧) * (bivarEulerianEGF α β r - rescale (1 - PowerSeries.X : ℂ⟦X⟧)
    (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (rescale α (binomialSeries ℂ (r / α)))))) :=
    by
  have h4 := PowerSeries.bivarEulerianEGF_sub_X_mul_add_beta α β r
  have h4' : PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * (bivarEulerianEGF α β (r + β) -
    bivarEulerianEGF α β r) = PowerSeries.C (1 - PowerSeries.X : ℂ⟦X⟧) * (bivarEulerianEGF α β r
    - rescale (1 - PowerSeries.X : ℂ⟦X⟧) (PowerSeries.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) (degExp α
    r))) := by
    have h1sub : PowerSeries.C (1 - PowerSeries.X : ℂ⟦X⟧) =
        (1 : (ℂ⟦X⟧)⟦X⟧) - PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) := by rw [map_sub, map_one]
    rw [h1sub] at h4 ⊢; linear_combination -h4
  refine ⟨PowerSeries.bivarStirlingEGF_add_alpha α β r,
    by simpa [fwdDiff, evalTZero_bivarStirlingEGF] using
      PowerSeries.X_mul_bivarStirlingEGF_add_beta α β r,
    PowerSeries.bivarEulerianEGF_add_alpha α β r,
    by simpa [fwdDiff, evalTZero_bivarEulerianEGF] using h4',
    fun hα ↦ by rw [PowerSeries.degExp_eq_rescale_binomialSeries hα r] at h4'; exact h4'⟩

/-- Parameter-$r$ difference equations satisfied by the triangles $\hat{\mathcal{S}}$ and
$\mathcal{E}$ along steps $\alpha$ and $\beta$. -/
theorem triangle_r_difference_equations (α β r : ℂ) (n k : ℕ) : (Δ_[α] (fun r' : ℂ ↦
    scaledGeneralizedStirling α β r' (n + 1) k)) r = α * (n + 1 : ℂ) * scaledGeneralizedStirling
    α β r n k ∧ (Δ_[β] (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' n k)) r =
    scaledGeneralizedStirling α β r n (k + 1) ∧ (Δ_[α] (fun r' : ℂ ↦ generalizedEulerian α β r'
    (n + 1) (k + 1))) r = α * (n + 1 : ℂ) * (generalizedEulerian α β r n (k + 1) -
    generalizedEulerian α β r n k) ∧ (Δ_[α] (fun r' : ℂ ↦ generalizedEulerian α β r' (n + 1) 0))
    r = α * (n + 1 : ℂ) * generalizedEulerian α β r n 0 ∧ (Δ_[β] (fun r' : ℂ ↦
    generalizedEulerian α β r' n k)) r = (generalizedEulerian α β r n (k + 1) -
    generalizedEulerian α β r n k) + (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
    generalizedEulerian α β r n 0 ∧ (Δ_[β] (fun r' : ℂ ↦ generalizedEulerian α β r' n k)) r =
    (generalizedEulerian α β r n (k + 1) - generalizedEulerian α β r n k) + (-1 : ℂ) ^ k * ((n +
    1).choose (k + 1) : ℂ) * degenerateDescFactorial α r n :=
    ⟨scaledGeneralizedStirling_add_alpha α β r n k, scaledGeneralizedStirling_add_beta α β r n
    k, generalizedEulerian_add_alpha α β r n k, generalizedEulerian_add_alpha_zero α β r n,
    by simpa [fwdDiff, generalizedEulerian_zero_right] using generalizedEulerian_add_beta α β r n k,
    generalizedEulerian_add_beta α β r n k⟩

/-- Iterated parameter-$r$ forward differences $\Delta_{r,\alpha}^m \hat S_{n,k}$ and
$\Delta_{r,\beta}^m \hat S_{n,k}$ at arbitrary $r$ and at $r = 0$. -/
theorem scaledStirling_iterated_r_differences (α β r : ℂ) (m n k : ℕ) : (Δ_[α]^[m] (fun r' : ℂ ↦
    scaledGeneralizedStirling α β r' n k)) r = α ^ m * (n.descFactorial m : ℂ) *
    scaledGeneralizedStirling α β r (n - m) k ∧ (Δ_[β]^[m] (fun r' : ℂ ↦
    scaledGeneralizedStirling α β r' n k)) r = scaledGeneralizedStirling α β r n (k + m) ∧
    (Δ_[α]^[m] (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' n k)) 0 = α ^ m * (n.descFactorial
    m : ℂ) * scaledGeneralizedStirling α β 0 (n - m) k ∧ (Δ_[β]^[m] (fun r' : ℂ ↦
    scaledGeneralizedStirling α β r' n k)) 0 = scaledGeneralizedStirling α β 0 n (k + m) := by
  have hα_iter (d l : ℕ) (r₀ : ℂ) : (Δ_[α]^[d] (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' l
      k)) r₀ = α ^ d * (l.descFactorial d : ℂ) * scaledGeneralizedStirling α β r₀ (l - d) k := by
    induction d generalizing l r₀ with
    | zero => simp
    | succ d ih =>
      cases l with
      | zero =>
        have hconst : (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' 0 k) =
            fun _ ↦ if k = 0 then 1 else 0 := by ext r'; cases k <;> simp
        rw [hconst, Function.iterate_succ_apply, fwdDiff_const]; simp [fwdDiff_iter_eq_sum_shift]
      | succ l =>
        have hstep : Δ_[α] (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' (l + 1) k) =
            (α * (l + 1 : ℂ)) • fun r' : ℂ ↦ scaledGeneralizedStirling α β r' l k :=
          funext fun r' ↦ scaledGeneralizedStirling_add_alpha α β r' l k
        rw [Function.iterate_succ_apply, hstep, fwdDiff_iter_const_smul, Pi.smul_apply,
          smul_eq_mul, ih l r₀, Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub, pow_succ]
        push_cast; ring
  have hβ_iter (d : ℕ) (r₀ : ℂ) : (Δ_[β]^[d] (fun r' : ℂ ↦ scaledGeneralizedStirling α β r' n
      k)) r₀ = scaledGeneralizedStirling α β r₀ n (k + d) := by
    induction d generalizing r₀ with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih (r₀ + β), ih r₀,
        scaledGeneralizedStirling_add_beta, Nat.add_assoc]
  exact ⟨hα_iter m n r, hβ_iter m r, hα_iter m n 0, hβ_iter m 0⟩

/-- Gregory–Newton series at $r = 0$ for any complex polynomial $P \in \mathbb{C}[X]$ of degree
at most $N$ and any nonzero step $c \ne 0$. -/
theorem gregory_newton_polynomial {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {c : ℂ} (hc : c ≠ 0)
    (r : ℂ) : P.eval r = ∑ m ∈ range (N + 1), (((Δ_[c]^[m] (fun x : ℂ ↦ P.eval x)) 0) / (c ^ m *
    (m.factorial : ℂ))) * degenerateDescFactorial c r m := by
  let Q : ℂ[X] := P.comp (C c * X); have hQ_deg : Q ∈ degreeLE ℂ N := by
    rw [mem_degreeLE]; refine le_trans degree_le_natDegree (WithBot.coe_le_coe.mpr ?_)
    have h1 : (C c * X : ℂ[X]).natDegree ≤ 1 := by simpa using natDegree_C_mul_le c (X : ℂ[X])
    exact le_trans natDegree_comp_le (by nlinarith)
  let qSub : degreeLE ℂ N := ⟨Q, hQ_deg⟩
  let a : ℕ → ℂ := fun m ↦ if hm : m < N + 1 then (binomialPolyBasis N).repr qSub ⟨m, hm⟩ else 0
  have hQ_eq : Q = ∑ m ∈ range (N + 1), C (a m) * Ring.choose (X : ℂ[X]) m := by
    have hcoe := congrArg (fun v : degreeLE ℂ N ↦ (v : ℂ[X]))
      ((binomialPolyBasis N).sum_repr qSub).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_binomialPolyBasis_apply,
      smul_eq_C_mul] at hcoe
    dsimp only [qSub] at hcoe; rw [hcoe, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]; split_ifs with h <;> [rfl; exact absurd i.isLt h]
  have hP_eval (x : ℂ) : P.eval x = ∑ m ∈ range (N + 1), a m * Ring.choose (x / c) m := by
    have hQc : Q.eval (x / c) = P.eval x := by simp [Q, mul_div_cancel₀ x hc]
    rw [← hQc, hQ_eq, eval_finsetSum]
    exact sum_congr rfl fun m _ ↦ by rw [eval_mul, eval_C, eval_ringChoose_poly]
  have ha_eq (m : ℕ) (hm : m ≤ N) : (Δ_[c]^[m] (fun x : ℂ ↦ P.eval x)) 0 = a m := by
    have hnat : (Δ_[c]^[m] (fun x : ℂ ↦ P.eval x)) 0 =
        (Δ_[1]^[m] (fun y : ℕ ↦ P.eval ((y : ℂ) * c))) 0 := by
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      exact sum_congr rfl fun y _ ↦ by simp [nsmul_eq_mul]
    have hy : (fun y : ℕ ↦ P.eval ((y : ℂ) * c)) =
        ∑ j ∈ range (N + 1), a j • fun y : ℕ ↦ (y.choose j : ℂ) := by
      ext y; rw [hP_eval ((y : ℂ) * c), mul_div_cancel_right₀ (y : ℂ) hc, Finset.sum_apply]
      exact sum_congr rfl fun j _ ↦ by rw [Ring.choose_natCast, Pi.smul_apply, smul_eq_mul]
    rw [hnat, hy, fwdDiff_iter_finsetSum, Finset.sum_apply]
    simp_rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_of_le hm) hnot
  rw [hP_eval r]; refine sum_congr rfl fun m hm ↦ ?_
  rw [ha_eq m (Nat.lt_succ_iff.mp (mem_range.mp hm))]
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hcm0 : c ^ m ≠ 0 := pow_ne_zero m hc
  have hdesc : degenerateDescFactorial c r m =
      c ^ m * (m.factorial : ℂ) * Ring.choose (r / c) m := by
    have hscale := pow_mul_degenerateDescFactorial c (1 : ℂ) (r / c) m
    rw [mul_one, mul_div_cancel₀ r hc, degenerateDescFactorial_one_left] at hscale
    have hch := congrArg (Polynomial.eval (r / c))
      (ringChoose_poly_eq_inv_factorial_mul_descPochhammer m)
    rw [eval_ringChoose_poly, eval_mul, eval_C] at hch; rw [← hscale, hch]; field_simp [hm0]
  rw [hdesc]; field_simp [hm0, hcm0]

/-- Newton shift formulas expressing $\hat S_{n,k}(\alpha, \beta; r)$ and $S_{n,k}(\alpha,
\beta; r)$ in terms of their $r = 0$ specializations, together with the equal-step identity
$S_{n,k}(\beta, \beta; r) = \binom{n}{k} (r)^{\underline{n-k,\beta}}$. -/
theorem stirling_newton_shift_formulas (α β r : ℂ) (n k : ℕ) : scaledGeneralizedStirling α β r n
    k = ∑ m ∈ range (n - k + 1), (n.choose m : ℂ) * scaledGeneralizedStirling α β 0 (n - m) k *
    degenerateDescFactorial α r m ∧ (β ≠ 0 → scaledGeneralizedStirling α β r n k = ∑ m ∈ range
    (n - k + 1), (1 / (β ^ m * (m.factorial : ℂ))) * scaledGeneralizedStirling α β 0 n (k + m) *
    degenerateDescFactorial β r m) ∧ generalizedStirling α β r n k = ∑ m ∈ range (n - k + 1),
    (n.choose m : ℂ) * generalizedStirling α β 0 (n - m) k * degenerateDescFactorial α r m ∧
    generalizedStirling α β r n k = ∑ m ∈ range (n - k + 1), ((k + m).choose m : ℂ) *
    generalizedStirling α β 0 n (k + m) * degenerateDescFactorial β r m ∧ generalizedStirling β
    β r n k = (n.choose k : ℂ) * degenerateDescFactorial β r (n - k) :=
    ⟨scaledGeneralizedStirling_eq_sum_newton_alpha α β r n k,
    fun hβ ↦ by simpa only [one_div] using scaledGeneralizedStirling_eq_sum_newton_beta hβ n k,
    generalizedStirling_eq_sum_newton_alpha α β r n k,
    generalizedStirling_eq_sum_newton_beta α β r n k,
    generalizedStirling_same β r n k⟩

end ParameterRDifferencesAndNewton

end Papers.arxiv_2308_10332
end
