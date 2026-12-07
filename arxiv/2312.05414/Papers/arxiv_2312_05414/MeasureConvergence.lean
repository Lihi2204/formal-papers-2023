module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2312_05414.PolynomialFactorization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Section 4: Convergence Behavior of the Fisher Zero Measures

Formalization of Section 4 (`Lemma 4.2`, `Theorem 1.4`, and `Corollary 4.1`) of Shaosong Liu,
*Fisher Zeros and its Critical Behavior for the Ising Model on Sierpinski Gasket*
(`arXiv:2312.05414v2`), under standard Lean axioms.

We prove that the iterated quadratic factors $g^{\circ n}(z) + 1$ and $g^{\circ j}(z) + 2$
($0 \le j < n$) of $T_n(z)$ have only simple roots and are pairwise coprime (`Lemma 4.2`),
construct the exact preimage fibers under $g^{\circ j}$, $f^{\circ j}$, and $q(y) = y^4$ together
with their cardinalities and the root-multiplicity factorization of $M_n(x)$, define the
normalized Laplacian signed measures $\mu_n, \mu_\infty, \zeta_n, \zeta_\infty$ on the Riemann
sphere `OnePoint ℂ`, and prove that $\|\zeta_n - \zeta_\infty\|_{\mathrm{TV}} = 2(2/3)^n \to 0$
(`Theorem 1.4`) and $\|\mu_n - \mu_\infty\|_{\mathrm{TV}} = 2(2/3)^n \to 0$ (`Corollary 4.1`).

## Main declarations

- `simple_roots_evalG_iterate_add_one`, `simple_roots_evalG_iterate_add_two`,
  `disjoint_roots_evalG_iterate`: root simplicity and pairwise disjointness for factors of $T_n$
  (`Lemma 4.2`).
- `fiberG`, `fiberF`, `quarticFiber`, `fiberZNegOne`, `fiberZNegThree`: preimage fiber `Finset ℂ`
  constructions, cardinalities, disjointness, and root-multiplicity factorization
  `aeval_polyM_eq_prod` of $M_n$.
- `diracSphere`, `diracInfty`, `muMeasure`, `muLimitMeasure`, `zetaMeasure`, `zetaLimitMeasure`:
  Dirac measures and normalized Laplacian signed measures on `OnePoint ℂ`.
- `zetaMeasure_sub_zetaLimitMeasure_totalVariation`, `tendsto_zetaMeasure_totalVariation`: total
  variation convergence $\zeta_n \to \zeta_\infty$ (`Theorem 1.4`).
- `muMeasure_sub_muLimitMeasure_totalVariation`, `tendsto_muMeasure_totalVariation`: total
  variation convergence $\mu_n \to \mu_\infty$ (`Corollary 4.1`).

## Source correspondence

- Section 4 (Lemma 4.2): `simple_roots_evalG_iterate_add_one`,
  `simple_roots_evalG_iterate_add_two`, `disjoint_roots_evalG_iterate`.
- Section 1.4 & Section 4 (Theorem 1.4, eqs. (1.4) & (4.2)):
  `zetaMeasure`, `zetaLimitMeasure`, `zetaMeasure_sub_zetaLimitMeasure_totalVariation`,
  `tendsto_zetaMeasure_totalVariation`.
- Section 4 (Corollary 4.1, eq. (4.1)):
  `muMeasure`, `muLimitMeasure`, `muMeasure_sub_muLimitMeasure_totalVariation`,
  `tendsto_muMeasure_totalVariation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05414

open Complex Filter Topology Set MeasureTheory Polynomial
open scoped OnePoint ENNReal NNReal

/-- Borel measurable space on the Riemann sphere `OnePoint ℂ`. -/
noncomputable scoped instance instMeasurableSpaceOnePointComplex :
    MeasurableSpace (OnePoint ℂ) :=
  borel (OnePoint ℂ)

scoped instance instBorelSpaceOnePointComplex :
    BorelSpace (OnePoint ℂ) := ⟨rfl⟩

scoped instance instMeasurableSingletonClassOnePointComplex :
    MeasurableSingletonClass (OnePoint ℂ) :=
  ⟨fun _ ↦ isClosed_singleton.measurableSet⟩

open scoped Papers.arxiv_2312_05414

/-! ### Lemma 4.2: Root Simplicity and Pairwise Disjointness for $T_n$ -/

private lemma hasDerivAt_evalG (z : ℂ) : HasDerivAt evalG (2 * z + 1) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 + w) (2 * z ^ 1 + 1) z := h1.add (hasDerivAt_id z)
  have hfn : (fun w : ℂ ↦ w ^ 2 + w) = evalG := by ext w; simp [evalG_apply]
  rw [hfn] at h2
  convert h2 using 1
  ring

private lemma hasDerivAt_evalG_iterate (j : ℕ) (z : ℂ) :
    HasDerivAt (evalG^[j]) (∏ k ∈ Finset.range j, (2 * evalG^[k] z + 1)) z := by
  induction j with
  | zero => simpa using hasDerivAt_id z
  | succ j ih =>
    rw [Function.iterate_succ']
    have hcomp := HasDerivAt.comp z (hasDerivAt_evalG (evalG^[j] z)) ih
    convert hcomp using 1
    rw [Finset.prod_range_succ, mul_comm]

private lemma deriv_evalG_iterate_add_const (j : ℕ) (c z : ℂ) :
    deriv (fun w : ℂ ↦ evalG^[j] w + c) z = ∏ k ∈ Finset.range j, (2 * evalG^[k] z + 1) := by
  rw [deriv_add_const, (hasDerivAt_evalG_iterate j z).deriv]

private def realG (x : ℝ) : ℝ := x ^ 2 + x

private lemma evalG_iterate_ofReal (m : ℕ) (x : ℝ) :
    evalG^[m] (x : ℂ) = (realG^[m] x : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [evalG_apply, realG]

private lemma realG_iterate_Ico {u : ℝ} (hlo : -1 < u) (hhi : u < 0) (m : ℕ) :
    u ≤ realG^[m] u ∧ realG^[m] u < 0 := by
  induction m with
  | zero => exact ⟨le_rfl, hhi⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hsq : 0 < (realG^[m] u) ^ 2 := sq_pos_of_neg ih.2
    have h1 : realG^[m] u < realG (realG^[m] u) := by dsimp [realG]; linarith
    have h2 : realG (realG^[m] u) < 0 := by
      have hlo' : -1 < realG^[m] u := lt_of_lt_of_le hlo ih.1
      dsimp [realG]; nlinarith
    exact ⟨le_trans ih.1 (le_of_lt h1), h2⟩

private lemma deriv_evalG_iterate_add_const_ne_zero {j : ℕ} {c z : ℂ}
    (hz : evalG^[j] z + c = 0) (hc : (-c).re < -1 / 2) :
    deriv (fun w : ℂ ↦ evalG^[j] w + c) z ≠ 0 := by
  intro hzero
  rw [deriv_evalG_iterate_add_const, Finset.prod_eq_zero_iff] at hzero
  rcases hzero with ⟨k, hk, hfac⟩
  have hklt : k < j := Finset.mem_range.mp hk
  have hkhalf : evalG^[k] z = -1 / 2 := by linear_combination (1 / 2 : ℂ) * hfac
  have hj_eq : evalG^[j] z = evalG^[j - k] ((-1 / 2 : ℝ) : ℂ) := by
    have hcast : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    conv_lhs => rw [show j = (j - k) + k by omega, Function.iterate_add_apply, hkhalf, hcast]
  have hz_eq : evalG^[j] z = -c := eq_neg_of_add_eq_zero_left hz
  have heq : evalG^[j - k] ((-1 / 2 : ℝ) : ℂ) = -c := hj_eq.symm.trans hz_eq
  rw [evalG_iterate_ofReal] at heq
  have hre := congr_arg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hb := (realG_iterate_Ico (u := -1 / 2) (by norm_num) (by norm_num) (j - k)).1
  linarith

/-- Simplicity of roots of $g^{\circ n}(z) + 1 = 0$ (Lemma 4.2, item 1). -/
theorem simple_roots_evalG_iterate_add_one (n : ℕ) (z : ℂ) (hz : evalG^[n] z + 1 = 0) :
    deriv (fun w : ℂ ↦ evalG^[n] w + 1) z ≠ 0 :=
  deriv_evalG_iterate_add_const_ne_zero hz (by norm_num)

/-- Simplicity of roots of $g^{\circ j}(z) + 2 = 0$ for $j < n$ (Lemma 4.2, item 1). -/
theorem simple_roots_evalG_iterate_add_two {j n : ℕ} (_hj : j < n) (z : ℂ)
    (hz : evalG^[j] z + 2 = 0) :
    deriv (fun w : ℂ ↦ evalG^[j] w + 2) z ≠ 0 :=
  deriv_evalG_iterate_add_const_ne_zero hz (by norm_num)

private lemma realG_iterate_ge_two_of_ge_two {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    2 ≤ realG^[m] x := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; dsimp [realG]; nlinarith

private lemma evalG_iterate_zero (m : ℕ) : evalG^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, evalG_apply]; ring

private lemma evalG_iterate_re_ge_two_of_eq_neg_two {j k : ℕ} (hjk : j < k) {z : ℂ}
    (hz : evalG^[j] z + 2 = 0) :
    2 ≤ (evalG^[k] z).re := by
  have hzj : evalG^[j] z = -2 := eq_neg_of_add_eq_zero_left hz
  have hzj1 : evalG^[j + 1] z = (2 : ℝ) := by
    rw [Function.iterate_succ_apply', hzj, evalG_apply]; norm_num
  have hk_eq : evalG^[k] z = (realG^[k - (j + 1)] 2 : ℂ) := by
    conv_lhs => rw [show k = (k - (j + 1)) + (j + 1) by omega]
    rw [Function.iterate_add_apply, hzj1, evalG_iterate_ofReal]
  rw [hk_eq, Complex.ofReal_re]
  exact realG_iterate_ge_two_of_ge_two le_rfl _

/-- Pairwise disjointness of roots among $g^{\circ j}(z) + 2 = 0$ and $g^{\circ n}(z) + 1 = 0$
(Lemma 4.2, item 2). -/
theorem disjoint_roots_evalG_iterate (z : ℂ) :
    (∀ {j₁ j₂ : ℕ}, j₁ < j₂ → evalG^[j₁] z + 2 = 0 → evalG^[j₂] z + 2 ≠ 0) ∧
      (∀ j n : ℕ, evalG^[j] z + 2 = 0 → evalG^[n] z + 1 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro j₁ j₂ hlt hz₁ hz₂
    have hre := evalG_iterate_re_ge_two_of_eq_neg_two hlt hz₁
    have hval : evalG^[j₂] z = -2 := eq_neg_of_add_eq_zero_left hz₂
    rw [hval] at hre
    norm_num at hre
  · intro j n hzj hzn
    rcases lt_trichotomy j n with hlt | rfl | hgt
    · have hre := evalG_iterate_re_ge_two_of_eq_neg_two hlt hzj
      have hval : evalG^[n] z = -1 := eq_neg_of_add_eq_zero_left hzn
      rw [hval] at hre
      norm_num at hre
    · have h10 : (1 : ℂ) = 0 := by linear_combination hzj - hzn
      norm_num at h10
    · have hzn' : evalG^[n] z = -1 := eq_neg_of_add_eq_zero_left hzn
      have hzn1 : evalG^[n + 1] z = 0 := by
        rw [Function.iterate_succ_apply', hzn', evalG_apply]; ring
      have hzj0 : evalG^[j] z = 0 := by
        conv_lhs => rw [show j = (j - (n + 1)) + (n + 1) by omega]
        rw [Function.iterate_add_apply, hzn1, evalG_iterate_zero]
      rw [hzj0] at hzj
      norm_num at hzj

/-! ### Preimage Fibers under $g^{\circ j}$, $f^{\circ j}$, and $q(y) = y^4$ -/

private lemma separable_of_no_common_root_deriv {P : ℂ[X]} (hP : P ≠ 0)
    (hno : ∀ z : ℂ, P.IsRoot z → ¬P.derivative.IsRoot z) : P.Separable := by
  rw [separable_def]
  let g := EuclideanDomain.gcd P P.derivative
  have hg_ne : g ≠ 0 := fun hg0 ↦ hP (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (Polynomial.degree_ne_of_natDegree_ne hpos)
    have hzg : g.IsRoot z := hz
    exact hno z (hzg.dvd (EuclideanDomain.gcd_dvd_left P P.derivative))
      (hzg.dvd (EuclideanDomain.gcd_dvd_right P P.derivative))
  have hg_eq : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg_deg
  have hc_ne : g.coeff 0 ≠ 0 := fun hc0 ↦ hg_ne (by rw [hg_eq, hc0, map_zero])
  obtain ⟨u, hu⟩ : IsUnit g := by rw [hg_eq]; exact isUnit_C.mpr (Ne.isUnit hc_ne)
  refine ⟨EuclideanDomain.gcdA P P.derivative * ↑u⁻¹,
    EuclideanDomain.gcdB P P.derivative * ↑u⁻¹, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P P.derivative
  calc (EuclideanDomain.gcdA P P.derivative * ↑u⁻¹) * P +
        (EuclideanDomain.gcdB P P.derivative * ↑u⁻¹) * P.derivative
      = (P * EuclideanDomain.gcdA P P.derivative +
          P.derivative * EuclideanDomain.gcdB P P.derivative) * ↑u⁻¹ := by ring
    _ = g * ↑u⁻¹ := by rw [← hbez]
    _ = (u : ℂ[X]) * ↑u⁻¹ := by rw [← hu]
    _ = 1 := Units.mul_inv u

private lemma polyG_monic_deg : polyG.Monic ∧ polyG.natDegree = 2 := by
  refine ⟨?_, ?_⟩
  · rw [polyG_def]; exact (monic_X_pow 2).add_of_left (by simp)
  · rw [polyG_def, natDegree_add_eq_left_of_natDegree_lt] <;> simp

private lemma iterate_comp_polyG_monic_deg (j : ℕ) :
    (polyG.comp^[j] X).Monic ∧ (polyG.comp^[j] X).natDegree = 2 ^ j := by
  obtain ⟨hgM, hgD⟩ := polyG_monic_deg
  induction j with
  | zero => exact ⟨monic_X, by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨hgM.comp ih.1 (Nat.ne_of_gt (by rw [ih.2]; exact Nat.one_le_two_pow)), ?_⟩
    rw [natDegree_comp, hgD, ih.2, pow_succ']

private lemma polyGSub_monic (j : ℕ) (w : ℂ) :
    ((polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w).Monic := by
  obtain ⟨hM, hD⟩ := iterate_comp_polyG_monic_deg j
  have hM' : ((polyG.comp^[j] X).map (algebraMap ℤ ℂ)).Monic := hM.map _
  have hD' : ((polyG.comp^[j] X).map (algebraMap ℤ ℂ)).natDegree = 2 ^ j := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, hD]
  refine hM'.sub_of_left (lt_of_le_of_lt degree_C_le ?_)
  rw [degree_eq_natDegree hM'.ne_zero, hD']
  exact WithBot.coe_lt_coe.mpr Nat.one_le_two_pow

private lemma polyGSub_natDegree (j : ℕ) (w : ℂ) :
    ((polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w).natDegree = 2 ^ j := by
  obtain ⟨_, hD⟩ := iterate_comp_polyG_monic_deg j
  rw [natDegree_sub_C, natDegree_map_eq_of_injective Int.cast_injective, hD]

private lemma eval_polyGSub (j : ℕ) (w z : ℂ) :
    ((polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w).eval z = evalG^[j] z - w := by
  have haeval : Polynomial.aeval z (polyG.comp^[j] X) = evalG^[j] z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aeval_comp, ih, aeval_polyG]
  rw [eval_sub, eval_map, eval_C]
  exact congr_arg (· - w) haeval

/-- Finite preimage fiber $\{z \in \mathbb{C} \mid g^{\circ j}(z) = w\}$. -/
@[expose] noncomputable def fiberG (j : ℕ) (w : ℂ) : Finset ℂ :=
  ((polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w).roots.toFinset

@[simp]
theorem mem_fiberG {j : ℕ} {w z : ℂ} : z ∈ fiberG j w ↔ evalG^[j] z = w := by
  rw [fiberG, Multiset.mem_toFinset, mem_roots (polyGSub_monic j w).ne_zero, IsRoot.def,
    eval_polyGSub, sub_eq_zero]

private lemma polyGSub_eq_prod_fiberG (j : ℕ) (w : ℂ)
    (hsimple : ∀ z : ℂ, evalG^[j] z = w → deriv (fun u : ℂ ↦ evalG^[j] u - w) z ≠ 0) :
    ((polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w) =
      ∏ z ∈ fiberG j w, (X - C z) := by
  let P := (polyG.comp^[j] X).map (algebraMap ℤ ℂ) - C w
  have hsep : P.Separable := by
    refine separable_of_no_common_root_deriv (polyGSub_monic j w).ne_zero fun z hroot hder ↦ ?_
    have hzw : evalG^[j] z = w := by
      rw [IsRoot.def, eval_polyGSub, sub_eq_zero] at hroot; exact hroot
    have hderiv_eq : P.derivative.eval z = deriv (fun u : ℂ ↦ evalG^[j] u - w) z := by
      have h1 : deriv (fun u : ℂ ↦ P.eval u) z = P.derivative.eval z := (P.hasDerivAt z).deriv
      have hfun : (fun u : ℂ ↦ P.eval u) = (fun u : ℂ ↦ evalG^[j] u - w) := by
        ext u; exact eval_polyGSub j w u
      rw [← h1, hfun]
    apply hsimple z hzw
    rw [← hderiv_eq]
    exact hder
  have hs := (IsAlgClosed.splits P).eq_prod_roots
  rw [(polyGSub_monic j w).leadingCoeff, map_one, one_mul] at hs
  change P = (Multiset.map (fun z ↦ X - C z) P.roots.toFinset.val).prod
  rw [Multiset.toFinset_val, (nodup_roots hsep).dedup]
  exact hs

private lemma card_fiberG_of_simple (j : ℕ) (w : ℂ)
    (hsimple : ∀ z : ℂ, evalG^[j] z = w → deriv (fun u : ℂ ↦ evalG^[j] u - w) z ≠ 0) :
    (fiberG j w).card = 2 ^ j := by
  have heq := polyGSub_eq_prod_fiberG j w hsimple
  have hdeg := congr_arg Polynomial.natDegree heq
  rw [polyGSub_natDegree, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)] at hdeg
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
  exact hdeg.symm

/-- Exact cardinality $|g^{-j}(-2)| = 2^j$. -/
theorem card_fiberG_neg_two (j : ℕ) : (fiberG j (-2)).card = 2 ^ j := by
  refine card_fiberG_of_simple j (-2) fun z hz ↦ ?_
  have hfn : (fun u : ℂ ↦ evalG^[j] u - -2) = (fun u : ℂ ↦ evalG^[j] u + 2) := by ext u; ring
  rw [hfn]
  exact simple_roots_evalG_iterate_add_two (Nat.lt_succ_self j) z (by linear_combination hz)

/-- Exact cardinality $|g^{-n}(-1)| = 2^n$. -/
theorem card_fiberG_neg_one (n : ℕ) : (fiberG n (-1)).card = 2 ^ n := by
  refine card_fiberG_of_simple n (-1) fun z hz ↦ ?_
  have hfn : (fun u : ℂ ↦ evalG^[n] u - -1) = (fun u : ℂ ↦ evalG^[n] u + 1) := by ext u; ring
  rw [hfn]
  exact simple_roots_evalG_iterate_add_one n z (by linear_combination hz)

/-- Distinct fibers $g^{-j_1}(-2)$ and $g^{-j_2}(-2)$ are disjoint. -/
theorem disjoint_fiberG_neg_two {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (fiberG j₁ (-2)) (fiberG j₂ (-2)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_fiberG] at hz₁ hz₂
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact (disjoint_roots_evalG_iterate z).1 hlt (by linear_combination hz₁)
      (by linear_combination hz₂)
  · exact (disjoint_roots_evalG_iterate z).1 hgt (by linear_combination hz₂)
      (by linear_combination hz₁)

/-- Every fiber $g^{-j}(-2)$ is disjoint from every fiber $g^{-n}(-1)$. -/
theorem disjoint_fiberG_neg_two_neg_one (j n : ℕ) :
    Disjoint (fiberG j (-2)) (fiberG n (-1)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_fiberG] at hz₁ hz₂
  exact (disjoint_roots_evalG_iterate z).2 j n (by linear_combination hz₁)
    (by linear_combination hz₂)

/-- $0 \notin g^{-j}(-2)$. -/
theorem zero_notMem_fiberG_neg_two (j : ℕ) : (0 : ℂ) ∉ fiberG j (-2) := by
  rw [mem_fiberG, evalG_iterate_zero]; norm_num

/-- $0 \notin g^{-n}(-1)$. -/
theorem zero_notMem_fiberG_neg_one (n : ℕ) : (0 : ℂ) ∉ fiberG n (-1) := by
  rw [mem_fiberG, evalG_iterate_zero]; norm_num

/-- Finite preimage fiber $f^{-j}(w) = \phi^{-1}(g^{-j}(\phi(w)))$ for $w \ne 1$. -/
@[expose] noncomputable def fiberF (j : ℕ) (w : ℂ) : Finset ℂ :=
  (fiberG j (mobiusPhi w)).image mobiusPhiInv

private lemma mobiusPhi_neg_one : mobiusPhi (-1) = -2 := by
  simp only [mobiusPhi_apply]; norm_num

private lemma mobiusPhi_neg_three : mobiusPhi (-3) = -1 := by
  simp only [mobiusPhi_apply]; norm_num

private lemma mobiusPhiInv_ne_one {z : ℂ} (hz : z ≠ 0) : mobiusPhiInv z ≠ 1 := by
  intro h
  have h1 : (z + 4) / z = 1 := h
  rw [div_eq_one_iff_eq hz] at h1
  have h0 : (4 : ℂ) = 0 := by linear_combination h1
  norm_num at h0

private lemma mobiusPhiInv_inj_of_ne_zero {u₁ u₂ : ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (heq : mobiusPhiInv u₁ = mobiusPhiInv u₂) : u₁ = u₂ := by
  calc u₁ = mobiusPhi (mobiusPhiInv u₁) := (mobiusPhi_mobiusPhiInv hu₁).symm
    _ = mobiusPhi (mobiusPhiInv u₂) := by rw [heq]
    _ = u₂ := mobiusPhi_mobiusPhiInv hu₂

private lemma ratF_ne_one_of_ne_one_ne_neg_three {x : ℂ} (hx1 : x ≠ 1) (hx3 : x ≠ -3) :
    ratF x ≠ 1 := by
  intro h
  have hadd3 : x + 3 ≠ 0 := fun h0 ↦ hx3 (eq_neg_of_add_eq_zero_left h0)
  rw [ratF_apply, div_eq_one_iff_eq hadd3] at h
  have hsq : (x - 1) ^ 2 = 0 := by linear_combination h
  exact hx1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))

private lemma iterate_ratF_semiconj {x : ℂ} (hx1 : x ≠ 1) {m : ℕ}
    (havoid : ∀ k < m, ratF^[k] x ≠ -3) :
    ∀ k ≤ m, ratF^[k] x ≠ 1 ∧ evalG^[k] (mobiusPhi x) = mobiusPhi (ratF^[k] x) := by
  intro k hk
  induction k with
  | zero => exact ⟨hx1, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
    have hk3 : ratF^[k] x ≠ -3 := havoid k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih2, evalG_mobiusPhi ih1 hk3]
    exact ⟨ratF_ne_one_of_ne_one_ne_neg_three ih1 hk3, rfl⟩

private lemma iterate_ratF_one (m : ℕ) : ratF^[m] 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, ratF_apply]; norm_num

private lemma mem_fiberF_iff {j : ℕ} {w z : ℂ} (hw : w ≠ 1) :
    z ∈ fiberF j w ↔ (∀ k < j, ratF^[k] z ≠ -3) ∧ ratF^[j] z = w := by
  have hphiw : mobiusPhi w ≠ 0 := mobiusPhi_ne_zero hw
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    rw [mem_fiberG] at hu
    have hu0 : u ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu; exact hphiw hu.symm
    have hz1 : mobiusPhiInv u ≠ 1 := mobiusPhiInv_ne_one hu0
    have hphiz : mobiusPhi (mobiusPhiInv u) = u := mobiusPhi_mobiusPhiInv hu0
    have havoid : ∀ k < j, ratF^[k] (mobiusPhiInv u) ≠ -3 := by
      by_contra hnot
      push Not at hnot
      have hex : ∃ k, k < j ∧ ratF^[k] (mobiusPhiInv u) = -3 := ⟨hnot.choose, hnot.choose_spec⟩
      classical
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      have hmin : ∀ i < k₀, ratF^[i] (mobiusPhiInv u) ≠ -3 :=
        fun i hi h3 ↦ Nat.find_min hex hi ⟨lt_trans hi hk₀.1, h3⟩
      have hconj := (iterate_ratF_semiconj hz1 hmin k₀ le_rfl).2
      rw [hphiz, hk₀.2, mobiusPhi_neg_three] at hconj
      have hjk : evalG^[j] u = 0 := by
        conv_lhs => rw [show j = (j - (k₀ + 1)) + (k₀ + 1) by omega]
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', hconj, evalG_apply]
        norm_num
        exact evalG_iterate_zero _
      exact hphiw (hu.symm.trans hjk)
    refine ⟨havoid, ?_⟩
    have hconj := (iterate_ratF_semiconj hz1 havoid j le_rfl).2
    rw [hphiz, hu] at hconj
    calc ratF^[j] (mobiusPhiInv u)
        = mobiusPhiInv (mobiusPhi (ratF^[j] (mobiusPhiInv u))) :=
          (mobiusPhiInv_mobiusPhi (iterate_ratF_semiconj hz1 havoid j le_rfl).1).symm
      _ = mobiusPhiInv (mobiusPhi w) := by rw [hconj]
      _ = w := mobiusPhiInv_mobiusPhi hw
  · rintro ⟨havoid, hjw⟩
    have hz1 : z ≠ 1 := by rintro rfl; rw [iterate_ratF_one] at hjw; exact hw hjw.symm
    have hconj := (iterate_ratF_semiconj hz1 havoid j le_rfl).2
    rw [hjw] at hconj
    rw [fiberF, Finset.mem_image]
    exact ⟨mobiusPhi z, mem_fiberG.mpr hconj, mobiusPhiInv_mobiusPhi hz1⟩

/-- Exact characterization of $f^{-j}(-1)$. -/
theorem mem_fiberF_neg_one {j : ℕ} {z : ℂ} :
    z ∈ fiberF j (-1) ↔ (∀ k < j, ratF^[k] z ≠ -3) ∧ ratF^[j] z = -1 :=
  mem_fiberF_iff (by norm_num)

/-- Exact characterization of $f^{-n}(-3)$. -/
theorem mem_fiberF_neg_three {n : ℕ} {z : ℂ} :
    z ∈ fiberF n (-3) ↔ (∀ k < n, ratF^[k] z ≠ -3) ∧ ratF^[n] z = -3 :=
  mem_fiberF_iff (by norm_num)

private lemma card_fiberF_of_ne_one {j : ℕ} {w : ℂ} (hw : w ≠ 1) :
    (fiberF j w).card = (fiberG j (mobiusPhi w)).card := by
  have hphiw : mobiusPhi w ≠ 0 := mobiusPhi_ne_zero hw
  rw [fiberF]
  refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
  rw [Finset.mem_coe, mem_fiberG] at hu₁ hu₂
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₁; exact hphiw hu₁.symm
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₂; exact hphiw hu₂.symm
  exact mobiusPhiInv_inj_of_ne_zero hu₁0 hu₂0 heq

/-- Exact cardinality $|f^{-j}(-1)| = 2^j$. -/
theorem card_fiberF_neg_one (j : ℕ) : (fiberF j (-1)).card = 2 ^ j := by
  rw [card_fiberF_of_ne_one (by norm_num), mobiusPhi_neg_one, card_fiberG_neg_two]

/-- Exact cardinality $|f^{-n}(-3)| = 2^n$. -/
theorem card_fiberF_neg_three (n : ℕ) : (fiberF n (-3)).card = 2 ^ n := by
  rw [card_fiberF_of_ne_one (by norm_num), mobiusPhi_neg_three, card_fiberG_neg_one]

/-- Distinct fibers $f^{-j_1}(-1)$ and $f^{-j_2}(-1)$ are disjoint. -/
theorem disjoint_fiberF_neg_one {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (fiberF j₁ (-1)) (fiberF j₂ (-1)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨u₂, hu₂, heq⟩
  rw [mobiusPhi_neg_one, mem_fiberG] at hu₁ hu₂
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₁; norm_num at hu₁
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₂; norm_num at hu₂
  have hu_eq := mobiusPhiInv_inj_of_ne_zero hu₁0 hu₂0 heq.symm
  subst hu_eq
  exact Finset.disjoint_left.mp (disjoint_fiberG_neg_two hj)
    (mem_fiberG.mpr hu₁) (mem_fiberG.mpr hu₂)

/-- Every fiber $f^{-j}(-1)$ is disjoint from every fiber $f^{-n}(-3)$. -/
theorem disjoint_fiberF_neg_one_neg_three (j n : ℕ) :
    Disjoint (fiberF j (-1)) (fiberF n (-3)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨u₂, hu₂, heq⟩
  rw [mobiusPhi_neg_one, mem_fiberG] at hu₁
  rw [mobiusPhi_neg_three, mem_fiberG] at hu₂
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₁; norm_num at hu₁
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₂; norm_num at hu₂
  have hu_eq := mobiusPhiInv_inj_of_ne_zero hu₁0 hu₂0 heq.symm
  subst hu_eq
  exact Finset.disjoint_left.mp (disjoint_fiberG_neg_two_neg_one j n)
    (mem_fiberG.mpr hu₁) (mem_fiberG.mpr hu₂)

private lemma zero_notMem_fiberF_of_ne_one {j : ℕ} {w : ℂ} (hw : w ≠ 1)
    (hphi : (mobiusPhi w).re < 0 ∧ mobiusPhi w ≠ -4) : (0 : ℂ) ∉ fiberF j w := by
  intro h0
  rcases Finset.mem_image.mp h0 with ⟨u, hu, hu0⟩
  rw [mem_fiberG] at hu
  have u_ne : u ≠ 0 := by
    rintro rfl; rw [evalG_iterate_zero] at hu; exact mobiusPhi_ne_zero hw hu.symm
  have h_eq : (u + 4) / u = 0 := hu0
  rw [div_eq_zero_iff] at h_eq
  rcases h_eq with h4 | h0'
  · have hu4 : u = -4 := eq_neg_of_add_eq_zero_left h4
    subst hu4
    cases j with
    | zero => simp only [Function.iterate_zero, id_eq] at hu; exact hphi.2 hu.symm
    | succ j =>
      rw [Function.iterate_succ_apply] at hu
      have h12 : evalG (-4) = ((12 : ℝ) : ℂ) := by simp [evalG_apply]; norm_num
      rw [h12, evalG_iterate_ofReal] at hu
      have hre := congr_arg Complex.re hu
      simp only [Complex.ofReal_re] at hre
      have hge := realG_iterate_ge_two_of_ge_two (by norm_num : (2 : ℝ) ≤ 12) j
      have hhi := hphi.1
      linarith
  · exact u_ne h0'

/-- $0 \notin f^{-j}(-1)$. -/
theorem zero_notMem_fiberF_neg_one (j : ℕ) : (0 : ℂ) ∉ fiberF j (-1) :=
  zero_notMem_fiberF_of_ne_one (by norm_num) (by rw [mobiusPhi_neg_one]; constructor <;> norm_num)

/-- $0 \notin f^{-n}(-3)$. -/
theorem zero_notMem_fiberF_neg_three (n : ℕ) : (0 : ℂ) ∉ fiberF n (-3) :=
  zero_notMem_fiberF_of_ne_one (by norm_num) (by rw [mobiusPhi_neg_three]; constructor <;> norm_num)

private lemma prod_neg_fiberG (j : ℕ) (w : ℂ)
    (hsimple : ∀ z : ℂ, evalG^[j] z = w → deriv (fun u : ℂ ↦ evalG^[j] u - w) z ≠ 0) :
    ∏ z ∈ fiberG j w, (-z) = -w := by
  have heq := congr_arg (fun P : ℂ[X] ↦ P.eval 0) (polyGSub_eq_prod_fiberG j w hsimple)
  rw [eval_polyGSub, evalG_iterate_zero, zero_sub, eval_prod] at heq
  simp only [eval_sub, eval_X, eval_C, zero_sub] at heq
  exact heq.symm

private lemma evalG_iterate_sub_mobiusPhi_eq (j : ℕ) {w x : ℂ} (hw : w ≠ 1) (hx1 : x ≠ 1)
    (hcard : (fiberG j (mobiusPhi w)).card = 2 ^ j)
    (hsimple : ∀ z : ℂ, evalG^[j] z = mobiusPhi w →
      deriv (fun u : ℂ ↦ evalG^[j] u - mobiusPhi w) z ≠ 0) :
    evalG^[j] (mobiusPhi x) - mobiusPhi w =
      (-mobiusPhi w) * (1 / 4 : ℂ) ^ (2 ^ j) * (mobiusPhi x) ^ (2 ^ j) *
        ∏ ω ∈ fiberF j w, (x - ω) := by
  have hphiw : mobiusPhi w ≠ 0 := mobiusPhi_ne_zero hw
  have hxsub1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have heval := congr_arg (fun P : ℂ[X] ↦ P.eval (mobiusPhi x))
    (polyGSub_eq_prod_fiberG j (mobiusPhi w) hsimple)
  rw [eval_polyGSub, eval_prod] at heval
  simp only [eval_sub, eval_X, eval_C] at heval
  have hprod_factor :
      ∏ z ∈ fiberG j (mobiusPhi w), (mobiusPhi x - z) =
        (∏ z ∈ fiberG j (mobiusPhi w), (-z)) * (1 / 4 : ℂ) ^ (2 ^ j) * (mobiusPhi x) ^ (2 ^ j) *
          ∏ z ∈ fiberG j (mobiusPhi w), (x - mobiusPhiInv z) := by
    have hterm : ∀ z ∈ fiberG j (mobiusPhi w),
        mobiusPhi x - z = (-z) * ((1 / 4 : ℂ) * mobiusPhi x * (x - mobiusPhiInv z)) := by
      intro z hz
      rw [mem_fiberG] at hz
      have hz0 : z ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hz; exact hphiw hz.symm
      simp only [mobiusPhi_apply, mobiusPhiInv_apply]
      field_simp [hxsub1, hz0]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard]
    ring
  have himage :
      ∏ ω ∈ fiberF j w, (x - ω) = ∏ z ∈ fiberG j (mobiusPhi w), (x - mobiusPhiInv z) := by
    rw [fiberF, Finset.prod_image]
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, mem_fiberG] at hu₁ hu₂
    have hu₁0 : u₁ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₁; exact hphiw hu₁.symm
    have hu₂0 : u₂ ≠ 0 := by rintro rfl; rw [evalG_iterate_zero] at hu₂; exact hphiw hu₂.symm
    exact mobiusPhiInv_inj_of_ne_zero hu₁0 hu₂0 heq
  rw [heval, hprod_factor, prod_neg_fiberG j (mobiusPhi w) hsimple, himage]

private lemma pow_three_split_two_pow (n : ℕ) :
    3 ^ n = 2 ^ n + ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n - 1 = 0 by omega, pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n + 1 - j - 1) =
          3 * ∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - j - 1 = (n - j - 1) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

private lemma two_mul_sum_three_pow (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, 3 ^ (n - j - 1) = 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n - 1 = 0 by omega, pow_zero]
    have hshift :
        ∑ j ∈ Finset.range n, 3 ^ (n + 1 - j - 1) =
          3 * ∑ j ∈ Finset.range n, 3 ^ (n - j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - j - 1 = (n - j - 1) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

/-- Exact polynomial factorization of $M_n(X)$ over $\mathbb{C}$ into linear factors:
$M_n(X) = \prod_{\omega \in f^{-n}(-3)} (X - \omega)
  \prod_{j=0}^{n-1} \prod_{\omega \in f^{-j}(-1)} (X - \omega)^{3^{n-j-1}}$. -/
theorem polyM_map_eq_prod (n : ℕ) :
    (polyM n).map (algebraMap ℤ ℂ) =
      (∏ ω ∈ fiberF n (-3), (X - C ω)) *
        ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), (X - C ω)) ^ (3 ^ (n - j - 1)) := by
  let PLHS : ℂ[X] := (polyM n).map (algebraMap ℤ ℂ)
  let PRHS : ℂ[X] :=
    (∏ ω ∈ fiberF n (-3), (X - C ω)) *
      ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), (X - C ω)) ^ (3 ^ (n - j - 1))
  change PLHS = PRHS
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot (PLHS - PRHS) ?_
  have hsub : (fun t : ℝ ↦ (t : ℂ)) '' Set.Ioi 1 ⊆ {z : ℂ | IsRoot (PLHS - PRHS) z} := by
    rintro _ ⟨t, ht, rfl⟩
    have hx1 : (t : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt ht)
    have hphi_ne : mobiusPhi (t : ℂ) ≠ 0 := mobiusPhi_ne_zero hx1
    have h1 : evalG^[n] (mobiusPhi (t : ℂ)) + 1 =
        (1 / 4 : ℂ) ^ (2 ^ n) * (mobiusPhi (t : ℂ)) ^ (2 ^ n) *
          ∏ ω ∈ fiberF n (-3), ((t : ℂ) - ω) := by
      have h := evalG_iterate_sub_mobiusPhi_eq n (w := -3) (by norm_num) hx1
        (by rw [mobiusPhi_neg_three, card_fiberG_neg_one]) (fun z hz ↦ by
          rw [mobiusPhi_neg_three] at hz ⊢
          have hfn : (fun u : ℂ ↦ evalG^[n] u - -1) = (fun u : ℂ ↦ evalG^[n] u + 1) := by
            ext u; ring
          rw [hfn]
          exact simple_roots_evalG_iterate_add_one n z (by linear_combination hz))
      rw [mobiusPhi_neg_three] at h
      linear_combination h
    have h2 : ∀ j : ℕ, evalG^[j] (mobiusPhi (t : ℂ)) + 2 =
        2 * (1 / 4 : ℂ) ^ (2 ^ j) * (mobiusPhi (t : ℂ)) ^ (2 ^ j) *
          ∏ ω ∈ fiberF j (-1), ((t : ℂ) - ω) := by
      intro j
      have h := evalG_iterate_sub_mobiusPhi_eq j (w := -1) (by norm_num) hx1
        (by rw [mobiusPhi_neg_one, card_fiberG_neg_two]) (fun z hz ↦ by
          rw [mobiusPhi_neg_one] at hz ⊢
          have hfn : (fun u : ℂ ↦ evalG^[j] u - -2) = (fun u : ℂ ↦ evalG^[j] u + 2) := by
            ext u; ring
          rw [hfn]
          exact simple_roots_evalG_iterate_add_two (Nat.lt_succ_self j) z
            (by linear_combination hz))
      rw [mobiusPhi_neg_one] at h
      linear_combination h
    have hlhs : PLHS.eval (t : ℂ) = Polynomial.aeval (t : ℂ) (polyM n) := by
      dsimp [PLHS]; rw [eval_map]; rfl
    have hrhs : PRHS.eval (t : ℂ) =
        (∏ ω ∈ fiberF n (-3), ((t : ℂ) - ω)) *
          ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), ((t : ℂ) - ω)) ^ (3 ^ (n - j - 1)) := by
      dsimp [PRHS]; simp [eval_prod]
    change IsRoot (PLHS - PRHS) (t : ℂ)
    rw [IsRoot.def, eval_sub, hlhs, hrhs, sub_eq_zero,
      aeval_polyM_eq_polyT_comp_mobiusPhi n hx1, aeval_polyT_eq_prod, h1]
    simp_rw [h2, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    have hphi_pow :
        (mobiusPhi (t : ℂ)) ^ (2 ^ n) *
          (mobiusPhi (t : ℂ)) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1)) =
        (mobiusPhi (t : ℂ)) ^ (3 ^ n) := by
      rw [← pow_add, ← pow_three_split_two_pow n]
    have hquarter_pow :
        (1 / 4 : ℂ) ^ (2 ^ n) *
          (1 / 4 : ℂ) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1)) =
        (1 / 4 : ℂ) ^ (3 ^ n) := by
      rw [← pow_add, ← pow_three_split_two_pow n]
    have htwo_pow :
        (2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
          (2 : ℂ) ^ (∑ j ∈ Finset.range n, 3 ^ (n - j - 1)) =
        (4 : ℂ) ^ (3 ^ n) := by
      rw [← pow_add, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      have hsum := two_mul_sum_three_pow n
      obtain ⟨k, hk⟩ := Odd.pow (by decide : Odd 3) (n := n)
      have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      omega
    calc ((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) / (mobiusPhi (t : ℂ)) ^ (3 ^ n)) *
          ((1 / 4 : ℂ) ^ (2 ^ n) * (mobiusPhi (t : ℂ)) ^ (2 ^ n) *
            (∏ ω ∈ fiberF n (-3), ((t : ℂ) - ω)) *
            (((2 : ℂ) ^ (∑ j ∈ Finset.range n, 3 ^ (n - j - 1)) *
                (1 / 4 : ℂ) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1)) *
                (mobiusPhi (t : ℂ)) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1))) *
              ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), ((t : ℂ) - ω)) ^ (3 ^ (n - j - 1))))
        = (((2 : ℂ) ^ ((3 ^ (n + 1) + 1) / 2) *
              (2 : ℂ) ^ (∑ j ∈ Finset.range n, 3 ^ (n - j - 1))) *
            ((1 / 4 : ℂ) ^ (2 ^ n) *
              (1 / 4 : ℂ) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1)))) *
            (((mobiusPhi (t : ℂ)) ^ (2 ^ n) *
              (mobiusPhi (t : ℂ)) ^ (∑ j ∈ Finset.range n, 2 ^ j * 3 ^ (n - j - 1))) /
              (mobiusPhi (t : ℂ)) ^ (3 ^ n)) *
            ((∏ ω ∈ fiberF n (-3), ((t : ℂ) - ω)) *
              ∏ j ∈ Finset.range n,
                (∏ ω ∈ fiberF j (-1), ((t : ℂ) - ω)) ^ (3 ^ (n - j - 1))) := by ring
      _ = (∏ ω ∈ fiberF n (-3), ((t : ℂ) - ω)) *
            ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), ((t : ℂ) - ω)) ^ (3 ^ (n - j - 1)) := by
          rw [htwo_pow, hquarter_pow, hphi_pow, ← mul_pow,
            show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_pow,
            div_self (pow_ne_zero _ hphi_ne), mul_one, one_mul]
  exact (Set.Ioi_infinite 1 |>.image Complex.ofReal_injective.injOn).mono hsub

/-- Exact root-multiplicity factorization of $M_n(x)$ over $\mathbb{C}$:
$M_n(x) = \prod_{\omega \in f^{-n}(-3)} (x - \omega)
  \prod_{j=0}^{n-1} \prod_{\omega \in f^{-j}(-1)} (x - \omega)^{3^{n-j-1}}$. -/
theorem aeval_polyM_eq_prod (n : ℕ) (x : ℂ) :
    Polynomial.aeval x (polyM n) =
      (∏ ω ∈ fiberF n (-3), (x - ω)) *
        ∏ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), (x - ω)) ^ (3 ^ (n - j - 1)) := by
  have hat := congr_arg (fun P : ℂ[X] ↦ P.eval x) (polyM_map_eq_prod n)
  simpa [eval_map, eval_prod, aeval_def] using hat

/-! ### Quartic Fibers $q^{-1}(w)$ and Fisher Zero Fibers -/

/-- Finite quartic fiber $\{z \in \mathbb{C} \mid z^4 = w\}$. -/
@[expose] noncomputable def quarticFiber (w : ℂ) : Finset ℂ :=
  ((X : ℂ[X]) ^ 4 - C w).roots.toFinset

private lemma X_pow_four_sub_C_monic (w : ℂ) : ((X : ℂ[X]) ^ 4 - C w).Monic := by
  refine (monic_X_pow 4).sub_of_left (lt_of_le_of_lt degree_C_le ?_)
  rw [degree_X_pow]
  decide

@[simp]
theorem mem_quarticFiber {w z : ℂ} : z ∈ quarticFiber w ↔ z ^ 4 = w := by
  rw [quarticFiber, Multiset.mem_toFinset, mem_roots (X_pow_four_sub_C_monic w).ne_zero, IsRoot.def,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]

private lemma X_pow_four_sub_C_eq_prod_quarticFiber {w : ℂ} (hw : w ≠ 0) :
    ((X : ℂ[X]) ^ 4 - C w) = ∏ z ∈ quarticFiber w, (X - C z) := by
  have hsep : ((X : ℂ[X]) ^ 4 - C w).Separable := by
    refine separable_of_no_common_root_deriv (X_pow_four_sub_C_monic w).ne_zero
      fun z hroot hder ↦ ?_
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
    have hz0 : z ≠ 0 := by rintro rfl; simp at hroot; exact hw hroot.symm
    rw [IsRoot.def, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X] at hder
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at hder
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hz0) hder
  have hs := (IsAlgClosed.splits ((X : ℂ[X]) ^ 4 - C w)).eq_prod_roots
  rw [(X_pow_four_sub_C_monic w).leadingCoeff, map_one, one_mul] at hs
  change ((X : ℂ[X]) ^ 4 - C w) =
    (Multiset.map (fun z ↦ X - C z) ((X : ℂ[X]) ^ 4 - C w).roots.toFinset.val).prod
  rw [Multiset.toFinset_val, (nodup_roots hsep).dedup]
  exact hs

/-- Exact cardinality $|q^{-1}(w)| = 4$ for $w \ne 0$. -/
theorem card_quarticFiber {w : ℂ} (hw : w ≠ 0) : (quarticFiber w).card = 4 := by
  have hdeg := congr_arg Polynomial.natDegree (X_pow_four_sub_C_eq_prod_quarticFiber hw)
  rw [natDegree_sub_C, natDegree_X_pow,
    natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)] at hdeg
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
  exact hdeg.symm

/-- $0 \notin q^{-1}(w)$ for $w \ne 0$. -/
theorem zero_notMem_quarticFiber {w : ℂ} (hw : w ≠ 0) : (0 : ℂ) ∉ quarticFiber w := by
  rw [mem_quarticFiber]; simp [hw.symm]

/-- Preimage fiber $q^{-1}(f^{-j}(-1))$ of cardinality $4 \cdot 2^j$. -/
@[expose] noncomputable def fiberZNegOne (j : ℕ) : Finset ℂ :=
  (fiberF j (-1)).biUnion quarticFiber

theorem fiberZ_neg1_def (j : ℕ) :
    fiberZNegOne j = (fiberF j (-1)).biUnion quarticFiber := rfl

/-- Preimage fiber $q^{-1}(f^{-n}(-3))$ of cardinality $4 \cdot 2^n$. -/
@[expose] noncomputable def fiberZNegThree (n : ℕ) : Finset ℂ :=
  (fiberF n (-3)).biUnion quarticFiber

theorem fiberZ_neg3_def (n : ℕ) :
    fiberZNegThree n = (fiberF n (-3)).biUnion quarticFiber := rfl

private lemma pairwiseDisjoint_quarticFiber (S : Set ℂ) :
    S.PairwiseDisjoint quarticFiber := by
  intro w₁ _ w₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_quarticFiber] at hz₁ hz₂
  exact hne (hz₁.symm.trans hz₂)

/-- Exact cardinality $|q^{-1}(f^{-j}(-1))| = 4 \cdot 2^j$. -/
theorem card_fiberZ_neg1 (j : ℕ) : (fiberZNegOne j).card = 4 * 2 ^ j := by
  rw [fiberZNegOne, Finset.card_biUnion (pairwiseDisjoint_quarticFiber _)]
  have hsum : ∑ w ∈ fiberF j (-1), (quarticFiber w).card = ∑ _ ∈ fiberF j (-1), 4 :=
    Finset.sum_congr rfl fun w hw ↦
      card_quarticFiber fun h0 ↦ zero_notMem_fiberF_neg_one j (h0 ▸ hw)
  rw [hsum, Finset.sum_const, smul_eq_mul, card_fiberF_neg_one, mul_comm]

/-- Exact cardinality $|q^{-1}(f^{-n}(-3))| = 4 \cdot 2^n$. -/
theorem card_fiberZ_neg3 (n : ℕ) : (fiberZNegThree n).card = 4 * 2 ^ n := by
  rw [fiberZNegThree, Finset.card_biUnion (pairwiseDisjoint_quarticFiber _)]
  have hsum : ∑ w ∈ fiberF n (-3), (quarticFiber w).card = ∑ _ ∈ fiberF n (-3), 4 :=
    Finset.sum_congr rfl fun w hw ↦
      card_quarticFiber fun h0 ↦ zero_notMem_fiberF_neg_three n (h0 ▸ hw)
  rw [hsum, Finset.sum_const, smul_eq_mul, card_fiberF_neg_three, mul_comm]

/-- $0 \notin q^{-1}(f^{-j}(-1))$. -/
theorem zero_notMem_fiberZ_neg1 (j : ℕ) : (0 : ℂ) ∉ fiberZNegOne j := by
  rw [fiberZNegOne, Finset.mem_biUnion]
  rintro ⟨w, hw, h0⟩
  rw [mem_quarticFiber] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  subst h0
  exact zero_notMem_fiberF_neg_one j hw

/-- $0 \notin q^{-1}(f^{-n}(-3))$. -/
theorem zero_notMem_fiberZ_neg3 (n : ℕ) : (0 : ℂ) ∉ fiberZNegThree n := by
  rw [fiberZNegThree, Finset.mem_biUnion]
  rintro ⟨w, hw, h0⟩
  rw [mem_quarticFiber] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  subst h0
  exact zero_notMem_fiberF_neg_three n hw

private lemma disjoint_fiberZ_neg1_neg3 (j n : ℕ) :
    Disjoint (fiberZNegOne j) (fiberZNegThree n) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_biUnion.mp hz₁ with ⟨w₁, hw₁, hzw₁⟩
  rcases Finset.mem_biUnion.mp hz₂ with ⟨w₂, hw₂, hzw₂⟩
  rw [mem_quarticFiber] at hzw₁ hzw₂
  have hw_eq : w₁ = w₂ := hzw₁.symm.trans hzw₂
  subst hw_eq
  exact Finset.disjoint_left.mp (disjoint_fiberF_neg_one_neg_three j n) hw₁ hw₂

/-! ### Normalized Laplacian Signed Measures on the Riemann Sphere -/

/-- Dirac probability measure at a finite point $z \in \mathbb{C} \subset \hat{\mathbb{C}}$. -/
@[expose] noncomputable def diracSphere (z : ℂ) : MeasureTheory.Measure (OnePoint ℂ) :=
  MeasureTheory.Measure.dirac (↑z : OnePoint ℂ)

theorem diracSphere_def (z : ℂ) :
    diracSphere z = MeasureTheory.Measure.dirac (↑z : OnePoint ℂ) := rfl

/-- Dirac probability measure at $\infty \in \hat{\mathbb{C}}$. -/
@[expose] noncomputable def diracInfty : MeasureTheory.Measure (OnePoint ℂ) :=
  MeasureTheory.Measure.dirac (∞ : OnePoint ℂ)

theorem diracInfty_def : diracInfty = MeasureTheory.Measure.dirac (∞ : OnePoint ℂ) := rfl

lemma isFiniteMeasure_diracInfty : IsFiniteMeasure diracInfty := by
  rw [diracInfty_def]
  infer_instance

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Finite sum of Dirac point measures on `OnePoint ℂ` over a `Finset ℂ`. -/
@[expose] noncomputable def finsetDiracMeasure (S : Finset ℂ) : Measure (OnePoint ℂ) :=
  ∑ ω ∈ S, diracSphere ω

theorem finsetDiracMeasure_def (S : Finset ℂ) :
    finsetDiracMeasure S = ∑ ω ∈ S, diracSphere ω := rfl

private lemma finsetDiracMeasure_univ (S : Finset ℂ) :
    finsetDiracMeasure S Set.univ = (S.card : ℝ≥0∞) := by
  simp [finsetDiracMeasure, diracSphere]

private lemma finsetDiracMeasure_apply_zero_of_disjoint {S T : Finset ℂ} (hdisj : Disjoint S T) :
    finsetDiracMeasure S ((↑) '' (T : Set ℂ)) = 0 := by
  rw [finsetDiracMeasure, measure_finset_sum_apply, Finset.sum_eq_zero]
  intro ω hω
  have hnot : (↑ω : OnePoint ℂ) ∉ ((↑) '' (T : Set ℂ) : Set (OnePoint ℂ)) := by
    rintro ⟨ω', hω', hcoe⟩
    exact Finset.disjoint_left.mp hdisj hω (OnePoint.coe_injective hcoe ▸ hω')
  simp [diracSphere, hnot]

private lemma finsetDiracMeasure_compl_eq_zero (S : Finset ℂ) :
    finsetDiracMeasure S (((↑) '' (S : Set ℂ)) : Set (OnePoint ℂ))ᶜ = 0 := by
  rw [finsetDiracMeasure, measure_finset_sum_apply, Finset.sum_eq_zero]
  intro ω hω
  have hmem : (↑ω : OnePoint ℂ) ∈ (((↑) '' (S : Set ℂ)) : Set (OnePoint ℂ)) := ⟨ω, hω, rfl⟩
  simp [diracSphere, hmem]

/-- Root-counting measure $\sum_{\omega \in \mathrm{roots}(P)} \delta_\omega$ (counting
multiplicity) of a complex polynomial $P \in \mathbb{C}[X]$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def polyRootMeasure (P : ℂ[X]) : Measure (OnePoint ℂ) :=
  (P.roots.map diracSphere).sum

theorem polyRootMeasure_def (P : ℂ[X]) :
    polyRootMeasure P = (P.roots.map diracSphere).sum := rfl

private lemma multiset_dirac_sum_univ (m : Multiset ℂ) :
    (m.map diracSphere).sum Set.univ = (m.card : ℝ≥0∞) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [diracSphere_def, ih, add_comm]

/-- Finiteness of the root-counting measure of any complex polynomial. -/
lemma isFiniteMeasure_polyRootMeasure (P : ℂ[X]) : IsFiniteMeasure (polyRootMeasure P) :=
  ⟨by rw [polyRootMeasure, multiset_dirac_sum_univ]; exact ENNReal.natCast_lt_top _⟩

private lemma polyRootMeasure_C (c : ℂ) : polyRootMeasure (C c) = 0 := by
  simp [polyRootMeasure, Polynomial.roots_C]

private lemma polyRootMeasure_X : polyRootMeasure (X : ℂ[X]) = diracSphere 0 := by
  simp [polyRootMeasure, Polynomial.roots_X]

private lemma polyRootMeasure_X_sub_C (ω : ℂ) : polyRootMeasure (X - C ω) = diracSphere ω := by
  simp [polyRootMeasure, Polynomial.roots_X_sub_C]

private lemma polyRootMeasure_mul {P Q : ℂ[X]} (h : P * Q ≠ 0) :
    polyRootMeasure (P * Q) = polyRootMeasure P + polyRootMeasure Q := by
  rw [polyRootMeasure, polyRootMeasure, polyRootMeasure, Polynomial.roots_mul h,
    Multiset.map_add, Multiset.sum_add]

private lemma polyRootMeasure_pow (P : ℂ[X]) (k : ℕ) :
    polyRootMeasure (P ^ k) = (k : ℝ≥0) • polyRootMeasure P := by
  rw [polyRootMeasure, polyRootMeasure, Polynomial.roots_pow, Multiset.map_nsmul,
    Multiset.sum_nsmul]
  ext s _; simp [smul_apply, nsmul_eq_mul]

private lemma polyRootMeasure_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) : polyRootMeasure (∏ i ∈ s, f i) = ∑ i ∈ s, polyRootMeasure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyRootMeasure]
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul := mul_ne_zero hfa (Finset.prod_ne_zero_iff.mpr hfs)
      rw [Finset.prod_insert ha, polyRootMeasure_mul hmul, ih hfs, Finset.sum_insert ha]

private lemma polyRootMeasure_prod_X_sub_C (S : Finset ℂ) :
    polyRootMeasure (∏ ω ∈ S, (X - C ω)) = finsetDiracMeasure S := by
  rw [polyRootMeasure_finset_prod S _ (fun ω _ ↦ (monic_X_sub_C ω).ne_zero), finsetDiracMeasure]
  exact Finset.sum_congr rfl fun ω _ ↦ polyRootMeasure_X_sub_C ω

/-- Distributional Laplacian signed measure
$\Delta \log |P| = \sum_{\omega \in \mathrm{roots}(P)} \delta_\omega - (\deg P)\,\delta_\infty$
of a complex polynomial $P \in \mathbb{C}[X]$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def polyLaplacianMeasure (P : ℂ[X]) : SignedMeasure (OnePoint ℂ) :=
  have := isFiniteMeasure_polyRootMeasure P; have := isFiniteMeasure_diracInfty
  (polyRootMeasure P).toSignedMeasure - ((P.natDegree : ℝ≥0) • diracInfty).toSignedMeasure

theorem polyLaplacianMeasure_def (P : ℂ[X]) :
    polyLaplacianMeasure P =
      have := isFiniteMeasure_polyRootMeasure P; have := isFiniteMeasure_diracInfty
      (polyRootMeasure P).toSignedMeasure - ((P.natDegree : ℝ≥0) • diracInfty).toSignedMeasure :=
  rfl

/-- Distributional Laplacian signed measure
$\Delta \log |R| = \Delta \log |R.\mathrm{num}| - \Delta \log |R.\mathrm{denom}|$
of a rational function $R \in \mathbb{C}(X)$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def ratFuncLaplacianMeasure (R : RatFunc ℂ) : SignedMeasure (OnePoint ℂ) :=
  polyLaplacianMeasure R.num - polyLaplacianMeasure R.denom

theorem ratFuncLaplacianMeasure_def (R : RatFunc ℂ) :
    ratFuncLaplacianMeasure R = polyLaplacianMeasure R.num - polyLaplacianMeasure R.denom := rfl

/-- Positive part of $\mu_n$: normalized root-counting measure
$\frac{1}{3^n} \sum_{\omega \in \mathrm{roots}(M_n)} \delta_\omega$ of $M_n$ on
$\hat{\mathbb{C}}$. -/
@[expose] noncomputable def muPosMeasure (n : ℕ) : Measure (OnePoint ℂ) :=
  (1 / (3 : ℝ≥0) ^ n) • polyRootMeasure ((polyM n).map (algebraMap ℤ ℂ))

theorem muPosMeasure_def (n : ℕ) :
    muPosMeasure n = (1 / (3 : ℝ≥0) ^ n) • polyRootMeasure ((polyM n).map (algebraMap ℤ ℂ)) := rfl

/-- Positive part of $\mu_\infty$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def muLimitPosMeasure : Measure (OnePoint ℂ) :=
  Measure.sum fun j : ℕ ↦ (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))

theorem muLimitPosMeasure_def :
    muLimitPosMeasure =
      Measure.sum fun j : ℕ ↦ (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1)) := rfl

/-- Positive part of $\zeta_n$: normalized zero-counting measure
$\frac{1}{4 \cdot 3^n} \sum_{\omega \in \mathrm{roots}(Z_n.\mathrm{num})} \delta_\omega$ of
the rational partition function $Z_n \in \mathbb{C}(X)$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def zetaPosMeasure (n : ℕ) : Measure (OnePoint ℂ) :=
  (1 / (4 * (3 : ℝ≥0) ^ n)) • polyRootMeasure (ratPartitionFun ℂ n).num

theorem zetaPosMeasure_def (n : ℕ) :
    zetaPosMeasure n = (1 / (4 * (3 : ℝ≥0) ^ n)) • polyRootMeasure (ratPartitionFun ℂ n).num := rfl

/-- Positive part of $\zeta_\infty$ on $\hat{\mathbb{C}}$. -/
@[expose] noncomputable def zetaLimitPosMeasure : Measure (OnePoint ℂ) :=
  Measure.sum fun j : ℕ ↦ (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j)

theorem zetaLimitPosMeasure_def :
    zetaLimitPosMeasure =
      Measure.sum fun j : ℕ ↦
        (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j) := rfl

/-- Negative part $\frac{1}{4}\delta(0) + \frac{3}{4}\delta(\infty)$ of $\zeta_n$ and
$\zeta_\infty$. -/
@[expose] noncomputable def zetaNegMeasure : Measure (OnePoint ℂ) :=
  (1 / (4 : ℝ≥0)) • diracSphere 0 + (3 / (4 : ℝ≥0)) • diracInfty

theorem zetaNegMeasure_def :
    zetaNegMeasure = (1 / (4 : ℝ≥0)) • diracSphere 0 + (3 / (4 : ℝ≥0)) • diracInfty := rfl

private lemma isFiniteMeasure_finsetDirac (S : Finset ℂ) :
    IsFiniteMeasure (finsetDiracMeasure S) :=
  ⟨by rw [finsetDiracMeasure_univ]; exact ENNReal.natCast_lt_top S.card⟩

/-- Finiteness of the positive part of $\mu_n$. -/
lemma isFiniteMeasure_muPos (n : ℕ) : IsFiniteMeasure (muPosMeasure n) := by
  have := isFiniteMeasure_polyRootMeasure ((polyM n).map (algebraMap ℤ ℂ))
  dsimp [muPosMeasure]; infer_instance

/-- Finiteness of the positive part of $\zeta_n$. -/
lemma isFiniteMeasure_zetaPos (n : ℕ) : IsFiniteMeasure (zetaPosMeasure n) := by
  have := isFiniteMeasure_polyRootMeasure (ratPartitionFun ℂ n).num
  dsimp [zetaPosMeasure]; infer_instance

/-- Finiteness of the negative part $\frac{1}{4}\delta(0) + \frac{3}{4}\delta(\infty)$. -/
lemma isFiniteMeasure_zetaNeg : IsFiniteMeasure zetaNegMeasure := by
  dsimp [zetaNegMeasure, diracSphere, diracInfty]; infer_instance

private lemma nnreal_smul_natCast_eq_ofReal (r : ℝ≥0) (m : ℕ) :
    r • (m : ℝ≥0∞) = ENNReal.ofReal ((r : ℝ) * (m : ℝ)) := by
  change (r : ℝ≥0∞) * (m : ℝ≥0∞) = ENNReal.ofReal ((r : ℝ) * (m : ℝ))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]

private lemma tsum_ennreal_geom_two_thirds (n : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n * (2 / 3 : ℝ) ^ k)) =
      ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  have hsum : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n * (2 / 3 : ℝ) ^ k)
      ((2 / 3 : ℝ) ^ n) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).mul_left ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n)
    convert hg using 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq]

/-- Finiteness of the positive part of $\mu_\infty$. -/
lemma isFiniteMeasure_muLimitPos : IsFiniteMeasure muLimitPosMeasure := by
  refine ⟨?_⟩
  rw [muLimitPosMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ j : ℕ,
      ((1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))) Set.univ =
        ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 0 * (2 / 3 : ℝ) ^ j) := by
    intro j
    rw [smul_apply, finsetDiracMeasure_univ, card_fiberF_neg_one, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [pow_succ', pow_zero, mul_one, div_pow]; ring
  simp_rw [hterm]; rw [tsum_ennreal_geom_two_thirds 0]; exact ENNReal.ofReal_lt_top

/-- Finiteness of the positive part of $\zeta_\infty$. -/
lemma isFiniteMeasure_zetaLimitPos : IsFiniteMeasure zetaLimitPosMeasure := by
  refine ⟨?_⟩
  rw [zetaLimitPosMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ j : ℕ,
      ((1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j)) Set.univ =
        ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 0 * (2 / 3 : ℝ) ^ j) := by
    intro j
    rw [smul_apply, finsetDiracMeasure_univ, card_fiberZ_neg1, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [pow_succ', pow_zero, mul_one, div_pow]; ring
  simp_rw [hterm]; rw [tsum_ennreal_geom_two_thirds 0]; exact ENNReal.ofReal_lt_top

/-- Normalized Laplacian signed measure $\mu_n = \frac{1}{3^n} \Delta \log |M_n|$ on
$\hat{\mathbb{C}}$ (eq. (4.1)). -/
@[expose] noncomputable def muMeasure (n : ℕ) : MeasureTheory.SignedMeasure (OnePoint ℂ) :=
  (1 / (3 : ℝ) ^ n) • polyLaplacianMeasure ((polyM n).map (algebraMap ℤ ℂ))

theorem muMeasure_def (n : ℕ) :
    muMeasure n = (1 / (3 : ℝ) ^ n) • polyLaplacianMeasure ((polyM n).map (algebraMap ℤ ℂ)) := rfl

/-- Limiting Fisher zero distribution $\mu_\infty$ of $M_n$ on $\hat{\mathbb{C}}$
(Corollary 4.1). -/
@[expose] noncomputable def muLimitMeasure : MeasureTheory.SignedMeasure (OnePoint ℂ) :=
  have := isFiniteMeasure_muLimitPos; have := isFiniteMeasure_diracInfty
  muLimitPosMeasure.toSignedMeasure - diracInfty.toSignedMeasure

theorem muLimitMeasure_def :
    muLimitMeasure =
      have := isFiniteMeasure_muLimitPos; have := isFiniteMeasure_diracInfty
      muLimitPosMeasure.toSignedMeasure - diracInfty.toSignedMeasure := rfl

/-- Normalized Laplacian signed measure $\zeta_n = \frac{1}{4 \cdot 3^n} \Delta \log |Z_n|$ of
the rational partition function $Z_n \in \mathbb{C}(X)$ on $\hat{\mathbb{C}}$ (eq. (1.4)). -/
@[expose] noncomputable def zetaMeasure (n : ℕ) : MeasureTheory.SignedMeasure (OnePoint ℂ) :=
  (1 / (4 * (3 : ℝ) ^ n)) • ratFuncLaplacianMeasure (ratPartitionFun ℂ n)

theorem zetaMeasure_def (n : ℕ) :
    zetaMeasure n = (1 / (4 * (3 : ℝ) ^ n)) • ratFuncLaplacianMeasure (ratPartitionFun ℂ n) := rfl

/-- Limiting Fisher zero distribution $\zeta_\infty$ of $Z_n$ on $\hat{\mathbb{C}}$
(Theorem 1.4). -/
@[expose] noncomputable def zetaLimitMeasure : MeasureTheory.SignedMeasure (OnePoint ℂ) :=
  have := isFiniteMeasure_zetaLimitPos; have := isFiniteMeasure_zetaNeg
  zetaLimitPosMeasure.toSignedMeasure - zetaNegMeasure.toSignedMeasure

theorem zetaLimitMeasure_def :
    zetaLimitMeasure =
      have := isFiniteMeasure_zetaLimitPos; have := isFiniteMeasure_zetaNeg
      zetaLimitPosMeasure.toSignedMeasure - zetaNegMeasure.toSignedMeasure := rfl

/-! ### Bridge Theorems: From $M_n$ and $Z_n$ to Preimage-Fiber Measures -/

private lemma polyM_map_eval_zero_ne_zero (n : ℕ) :
    ((polyM n).map (algebraMap ℤ ℂ)).eval 0 ≠ 0 := by
  rw [polyM_map_eq_prod n, eval_mul, eval_prod, eval_prod]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ω hω ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  · simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h ↦ zero_notMem_fiberF_neg_three n (h ▸ hω)
  · rw [eval_pow, eval_prod]
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun ω hω ↦ ?_)
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h ↦ zero_notMem_fiberF_neg_one j (h ▸ hω)

private lemma isCoprime_of_eval_zero_ne_zero_C {p : ℂ[X]} (hp : p.eval 0 ≠ 0) : IsCoprime p X := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (p - C (p.eval 0)).IsRoot 0 by simp)
  rw [C_0, sub_zero] at hq
  refine ⟨C (p.eval 0)⁻¹, -C (p.eval 0)⁻¹ * q, ?_⟩
  have hsub : p - X * q = C (p.eval 0) := by linear_combination hq
  calc C (p.eval 0)⁻¹ * p + (-C (p.eval 0)⁻¹ * q) * X
      = C (p.eval 0)⁻¹ * (p - X * q) := by ring
    _ = C (p.eval 0)⁻¹ * C (p.eval 0) := by rw [hsub]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hp, map_one]

/-- Exact reduced denominator of `ratPartitionFun ℂ n` is $X^{3^n}$. -/
theorem ratPartitionFun_denom_eq (n : ℕ) :
    (ratPartitionFun ℂ n).denom = (X : ℂ[X]) ^ (3 ^ n) := by
  let φ := ratPartitionFun ℂ n
  let numP : ℂ[X] := 2 * ((polyM n).map (algebraMap ℤ ℂ)).comp (X ^ 4)
  let denQ : ℂ[X] := X ^ (3 ^ n)
  have hrel : φ.num * denQ = numP * φ.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (pow_ne_zero _ X_ne_zero)).mpr rfl
  have hnum_eval0 : numP.eval 0 ≠ 0 := by
    simp only [numP, eval_mul, eval_ofNat, eval_comp, eval_pow, eval_X,
      show (0 : ℂ) ^ 4 = 0 by norm_num]
    exact mul_ne_zero two_ne_zero (polyM_map_eval_zero_ne_zero n)
  have hcop : IsCoprime numP denQ := (isCoprime_of_eval_zero_ne_zero_C hnum_eval0).pow_right
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom φ) (monic_X_pow (3 ^ n))
    (associated_of_dvd_dvd (RatFunc.denom_div_dvd numP denQ)
      (hcop.symm.dvd_of_dvd_mul_left ⟨φ.num, by linear_combination hrel.symm⟩))

/-- Exact reduced numerator of `ratPartitionFun ℂ n` is $2 M_n(X^4)$. -/
theorem ratPartitionFun_num_eq (n : ℕ) :
    (ratPartitionFun ℂ n).num = 2 * ((polyM n).map (algebraMap ℤ ℂ)).comp (X ^ 4) := by
  have hdenQ_ne : (X : ℂ[X]) ^ (3 ^ n) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hrel := (RatFunc.num_mul_eq_mul_denom_iff (p := 2 * ((polyM n).map (algebraMap ℤ ℂ)).comp
    (X ^ 4)) hdenQ_ne).mpr (ratPartitionFun_def ℂ n)
  rw [ratPartitionFun_denom_eq n] at hrel
  exact mul_right_cancel₀ hdenQ_ne hrel

private lemma prod_X_sub_C_comp_X_pow_four (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) :
    (∏ ω ∈ S, (X - C ω)).comp ((X : ℂ[X]) ^ 4) =
      ∏ z ∈ S.biUnion quarticFiber, (X - C z) := by
  rw [Polynomial.prod_comp, Finset.prod_biUnion (pairwiseDisjoint_quarticFiber _)]
  refine Finset.prod_congr rfl fun ω hω ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    X_pow_four_sub_C_eq_prod_quarticFiber (fun h ↦ h0 (h ▸ hω))]

/-- Exact linear-factor decomposition of `(ratPartitionFun ℂ n).num` over $\mathbb{C}$. -/
theorem ratPartitionFun_num_eq_prod (n : ℕ) :
    (ratPartitionFun ℂ n).num =
      C (2 : ℂ) * ((∏ z ∈ fiberZNegThree n, (X - C z)) *
        ∏ j ∈ Finset.range n, (∏ z ∈ fiberZNegOne j, (X - C z)) ^ (3 ^ (n - j - 1))) := by
  rw [ratPartitionFun_num_eq n, polyM_map_eq_prod n, Polynomial.mul_comp,
    prod_X_sub_C_comp_X_pow_four _ (zero_notMem_fiberF_neg_three n), Polynomial.prod_comp,
    show (2 : ℂ[X]) = C (2 : ℂ) from (map_ofNat C 2).symm]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.pow_comp, prod_X_sub_C_comp_X_pow_four _ (zero_notMem_fiberF_neg_one j)]; rfl

private lemma nnreal_smul_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (s : Finset ι) (μ : ι → Measure α) : r • (∑ i ∈ s, μ i) = ∑ i ∈ s, r • μ i := by
  ext A _; simp [smul_apply, Finset.smul_sum]

private lemma nnreal_div_pow_mul_pow {j n : ℕ} (hj : j < n) :
    (1 / (3 : ℝ≥0) ^ n) * (3 : ℝ≥0) ^ (n - j - 1) = 1 / (3 : ℝ≥0) ^ (j + 1) := by
  have hpow : (3 : ℝ≥0) ^ n = (3 : ℝ≥0) ^ (n - j - 1) * (3 : ℝ≥0) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : (3 : ℝ≥0) ≠ 0 := by norm_num
  rw [one_div, one_div, hpow, mul_inv, mul_comm ((3 : ℝ≥0) ^ (n - j - 1))⁻¹,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h3), mul_one]

private lemma toReal_nnreal_smul (c : ℝ≥0) (x : ℝ≥0∞) : (c • x).toReal = (c : ℝ) * x.toReal := by
  change ((c : ℝ≥0∞) * x).toReal = (c : ℝ) * x.toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Preimage-fiber decomposition of `muPosMeasure n` from the polynomial factorization of $M_n$. -/
theorem muPosMeasure_eq_fiber_sum (n : ℕ) :
    muPosMeasure n =
      (∑ j ∈ Finset.range n, (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))) +
        (1 / (3 : ℝ≥0) ^ n) • finsetDiracMeasure (fiberF n (-3)) := by
  rw [muPosMeasure_def, polyM_map_eq_prod n]
  have hne₁ : (∏ ω ∈ fiberF n (-3), (X - C ω)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ω _ ↦ (monic_X_sub_C ω).ne_zero
  have hne₂ : ∀ j ∈ Finset.range n, (∏ ω ∈ fiberF j (-1), (X - C ω)) ^ (3 ^ (n - j - 1)) ≠ 0 :=
    fun j _ ↦ pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ (monic_X_sub_C ω).ne_zero)
  rw [polyRootMeasure_mul (mul_ne_zero hne₁ (Finset.prod_ne_zero_iff.mpr hne₂)),
    polyRootMeasure_prod_X_sub_C, polyRootMeasure_finset_prod _ _ hne₂,
    smul_add, add_comm, nnreal_smul_finset_sum_measure]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [polyRootMeasure_pow, polyRootMeasure_prod_X_sub_C, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    nnreal_div_pow_mul_pow (Finset.mem_range.mp hj)]

/-- Positive-minus-negative decomposition of $\mu_n = \frac{1}{3^n} \Delta \log |M_n|$. -/
theorem muMeasure_eq_sub_toSignedMeasure (n : ℕ) :
    muMeasure n =
      have := isFiniteMeasure_muPos n; have := isFiniteMeasure_diracInfty
      (muPosMeasure n).toSignedMeasure - diracInfty.toSignedMeasure := by
  have := isFiniteMeasure_polyRootMeasure ((polyM n).map (algebraMap ℤ ℂ))
  have := isFiniteMeasure_muPos n; have := isFiniteMeasure_diracInfty
  have hdeg : ((polyM n).map (algebraMap ℤ ℂ)).natDegree = 3 ^ n := by
    rw [Polynomial.Monic.natDegree_map (polyM_monic n) (algebraMap ℤ ℂ), natDegree_polyM]
  ext s hs
  rw [muMeasure_def, polyLaplacianMeasure_def, hdeg]
  simp only [smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hs, measureReal_def,
    muPosMeasure_def, toReal_nnreal_smul, smul_eq_mul, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have h3 : ((3 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h3]

/-- Exact preimage-fiber formula for $\mu_n = \frac{1}{3^n} \Delta \log |M_n|$ (Section 4,
proof of Corollary 4.1). -/
theorem muMeasure_eq_fiber_sum (n : ℕ) :
    muMeasure n =
      have : IsFiniteMeasure
          ((∑ j ∈ Finset.range n,
              (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))) +
            (1 / (3 : ℝ≥0) ^ n) • finsetDiracMeasure (fiberF n (-3))) := by
        rw [← muPosMeasure_eq_fiber_sum n]; exact isFiniteMeasure_muPos n
      have := isFiniteMeasure_diracInfty
      ((∑ j ∈ Finset.range n, (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))) +
        (1 / (3 : ℝ≥0) ^ n) • finsetDiracMeasure (fiberF n (-3))).toSignedMeasure -
        diracInfty.toSignedMeasure := by
  have := isFiniteMeasure_muPos n; have := isFiniteMeasure_diracInfty
  rw [muMeasure_eq_sub_toSignedMeasure n]
  ext s hs; simp [Measure.toSignedMeasure_apply_measurable hs, muPosMeasure_eq_fiber_sum n]

/-- Preimage-fiber decomposition of `zetaPosMeasure n` from the factorization of
`ratPartitionFun ℂ n`. -/
theorem zetaPosMeasure_eq_fiber_sum (n : ℕ) :
    zetaPosMeasure n =
      (∑ j ∈ Finset.range n,
          (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j)) +
        (1 / (4 * (3 : ℝ≥0) ^ n)) • finsetDiracMeasure (fiberZNegThree n) := by
  rw [zetaPosMeasure_def, ratPartitionFun_num_eq_prod n]
  have hne₁ : (∏ z ∈ fiberZNegThree n, (X - C z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ ↦ (monic_X_sub_C z).ne_zero
  have hne₂ : ∀ j ∈ Finset.range n, (∏ z ∈ fiberZNegOne j, (X - C z)) ^ (3 ^ (n - j - 1)) ≠ 0 :=
    fun j _ ↦ pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun z _ ↦ (monic_X_sub_C z).ne_zero)
  have hne₁₂ := mul_ne_zero hne₁ (Finset.prod_ne_zero_iff.mpr hne₂)
  rw [polyRootMeasure_mul (mul_ne_zero (C_ne_zero.mpr two_ne_zero) hne₁₂), polyRootMeasure_C,
    zero_add, polyRootMeasure_mul hne₁₂, polyRootMeasure_prod_X_sub_C,
    polyRootMeasure_finset_prod _ _ hne₂, smul_add, add_comm, nnreal_smul_finset_sum_measure]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [polyRootMeasure_pow, polyRootMeasure_prod_X_sub_C, smul_smul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  calc (1 / (4 * (3 : ℝ≥0) ^ n)) * (3 : ℝ≥0) ^ (n - j - 1)
      = (1 / (4 : ℝ≥0)) * ((1 / (3 : ℝ≥0) ^ n) * (3 : ℝ≥0) ^ (n - j - 1)) := by ring
    _ = (1 / (4 : ℝ≥0)) * (1 / (3 : ℝ≥0) ^ (j + 1)) := by
        rw [nnreal_div_pow_mul_pow (Finset.mem_range.mp hj)]
    _ = 1 / (4 * (3 : ℝ≥0) ^ (j + 1)) := by ring

/-- Positive-minus-negative decomposition of $\zeta_n = \frac{1}{4 \cdot 3^n} \Delta \log |Z_n|$. -/
theorem zetaMeasure_eq_sub_toSignedMeasure (n : ℕ) :
    zetaMeasure n =
      have := isFiniteMeasure_zetaPos n; have := isFiniteMeasure_zetaNeg
      (zetaPosMeasure n).toSignedMeasure - zetaNegMeasure.toSignedMeasure := by
  have := isFiniteMeasure_polyRootMeasure (ratPartitionFun ℂ n).num
  have := isFiniteMeasure_polyRootMeasure (ratPartitionFun ℂ n).denom
  have := isFiniteMeasure_zetaPos n; have := isFiniteMeasure_zetaNeg
  have := isFiniteMeasure_diracInfty
  have : IsFiniteMeasure (diracSphere 0) := by rw [diracSphere_def]; infer_instance
  have hnum_deg : (ratPartitionFun ℂ n).num.natDegree = 4 * 3 ^ n := by
    rw [ratPartitionFun_num_eq n, show (2 : ℂ[X]) = C (2 : ℂ) from (map_ofNat C 2).symm,
      natDegree_C_mul (two_ne_zero (α := ℂ)), natDegree_comp,
      Polynomial.Monic.natDegree_map (polyM_monic n) (algebraMap ℤ ℂ), natDegree_polyM,
      natDegree_X_pow, mul_comm]
  have hden_eq := ratPartitionFun_denom_eq n
  have hden_deg : (ratPartitionFun ℂ n).denom.natDegree = 3 ^ n := by rw [hden_eq, natDegree_X_pow]
  have hden_roots : polyRootMeasure (ratPartitionFun ℂ n).denom =
      ((3 ^ n : ℕ) : ℝ≥0) • diracSphere 0 := by rw [hden_eq, polyRootMeasure_pow, polyRootMeasure_X]
  ext s hs
  have h0_ne : (1 / (4 : ℝ≥0)) • (diracSphere 0) s ≠ ⊤ := by
    rw [← smul_apply]; exact measure_ne_top _ s
  have hi_ne : (3 / (4 : ℝ≥0)) • diracInfty s ≠ ⊤ := by
    rw [← smul_apply]; exact measure_ne_top _ s
  rw [zetaMeasure_def, ratFuncLaplacianMeasure_def, polyLaplacianMeasure_def,
    polyLaplacianMeasure_def, hnum_deg, hden_deg]
  simp only [smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hs, measureReal_def,
    zetaPosMeasure_def, zetaNegMeasure_def, hden_roots, add_apply, ENNReal.toReal_add h0_ne hi_ne,
    toReal_nnreal_smul, smul_eq_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h3 : ((3 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h3]; ring

/-- Exact preimage-fiber formula for $\zeta_n = \frac{1}{4 \cdot 3^n} \Delta \log |Z_n|$ (Section 4,
eq. (4.2)). -/
theorem zetaMeasure_eq_fiber_sum (n : ℕ) :
    zetaMeasure n =
      have : IsFiniteMeasure
          ((∑ j ∈ Finset.range n,
              (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j)) +
            (1 / (4 * (3 : ℝ≥0) ^ n)) • finsetDiracMeasure (fiberZNegThree n)) := by
        rw [← zetaPosMeasure_eq_fiber_sum n]; exact isFiniteMeasure_zetaPos n
      have := isFiniteMeasure_zetaNeg
      ((∑ j ∈ Finset.range n,
          (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZNegOne j)) +
        (1 / (4 * (3 : ℝ≥0) ^ n)) • finsetDiracMeasure (fiberZNegThree n)).toSignedMeasure -
        zetaNegMeasure.toSignedMeasure := by
  have := isFiniteMeasure_zetaPos n; have := isFiniteMeasure_zetaNeg
  rw [zetaMeasure_eq_sub_toSignedMeasure n]
  ext s hs; simp [Measure.toSignedMeasure_apply_measurable hs, zetaPosMeasure_eq_fiber_sum n]

private lemma ennreal_tsum_split (g : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' i : ℕ, g i) = (∑ j ∈ Finset.range n, g j) + ∑' k : ℕ, g (k + n) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun m ↦ ?_) (iSup_le fun k ↦ ?_)
  · by_cases hm : m ≤ n
    · exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hm))
        (le_iSup_of_le 0 (by simp))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hm)
      refine le_iSup_of_le k (le_of_eq ?_)
      rw [Finset.sum_range_add]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm n i]
  · refine le_iSup_of_le (n + k) (le_of_eq ?_)
    rw [Finset.sum_range_add]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm n i]

private lemma measure_sum_split_nat {α : Type*} [MeasurableSpace α] (f : ℕ → Measure α) (n : ℕ) :
    Measure.sum f = (∑ j ∈ Finset.range n, f j) + Measure.sum (fun k : ℕ ↦ f (k + n)) := by
  ext s hs
  rw [add_apply, Measure.sum_apply _ hs, measure_finset_sum_apply,
    Measure.sum_apply _ hs, ennreal_tsum_split (fun i ↦ f i s) n]

private lemma totalVariation_sub_toSignedMeasure_of_mutuallySingular
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmut : μ ⟂ₘ ν) :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation = μ + ν := by
  let j : JordanDecomposition α := ⟨μ, ν, hmut⟩
  have hj : μ.toSignedMeasure - ν.toSignedMeasure = j.toSignedMeasure := rfl
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj]

private lemma totalVariation_series_diff_univ (n : ℕ)
    (c : ℕ → ℝ≥0) (cTop : ℝ≥0) (A : ℕ → Finset ℂ) (B : Finset ℂ)
    (posPart limPos negPart : Measure (OnePoint ℂ))
    [IsFiniteMeasure posPart] [IsFiniteMeasure limPos] [IsFiniteMeasure negPart]
    (hpos : posPart =
      (∑ j ∈ Finset.range n, c j • finsetDiracMeasure (A j)) + cTop • finsetDiracMeasure B)
    (hlim : limPos = Measure.sum fun j : ℕ ↦ c j • finsetDiracMeasure (A j))
    (hdisj : ∀ k : ℕ, Disjoint B (A (k + n)))
    (hB_univ : (cTop • finsetDiracMeasure B) Set.univ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n))
    (hA_univ : ∀ k : ℕ, (c (k + n) • finsetDiracMeasure (A (k + n))) Set.univ =
      ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n * (2 / 3 : ℝ) ^ k)) :
    ((posPart.toSignedMeasure - negPart.toSignedMeasure) -
        (limPos.toSignedMeasure - negPart.toSignedMeasure)).totalVariation Set.univ =
      ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := by
  let f : ℕ → Measure (OnePoint ℂ) := fun j ↦ c j • finsetDiracMeasure (A j)
  let posDiff : Measure (OnePoint ℂ) := cTop • finsetDiracMeasure B
  let negDiff : Measure (OnePoint ℂ) := Measure.sum (fun k : ℕ ↦ f (k + n))
  have hf_fin : ∀ j : ℕ, IsFiniteMeasure (f j) := fun j ↦ by
    have := isFiniteMeasure_finsetDirac (A j); dsimp [f]; infer_instance
  have hpos_fin : IsFiniteMeasure posDiff := by
    have := isFiniteMeasure_finsetDirac B; dsimp [posDiff]; infer_instance
  have hsum_fin : IsFiniteMeasure (∑ j ∈ Finset.range n, f j) := inferInstance
  have hsplit : limPos = (∑ j ∈ Finset.range n, f j) + negDiff :=
    hlim.trans (measure_sum_split_nat f n)
  have hneg_fin : IsFiniteMeasure negDiff := isFiniteMeasure_of_le limPos
    (Measure.le_intro fun s _ _ ↦ by rw [hsplit, add_apply]; exact le_add_self)
  have hdiff_eq :
      (posPart.toSignedMeasure - negPart.toSignedMeasure) -
        (limPos.toSignedMeasure - negPart.toSignedMeasure) =
      posDiff.toSignedMeasure - negDiff.toSignedMeasure := by
    ext s hs
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs, measureReal_def, hpos,
      hsplit, add_apply, ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)]
    ring
  let S : Set (OnePoint ℂ) := (↑) '' (B : Set ℂ)
  have hS : MeasurableSet S := B.finite_toSet.image _ |>.measurableSet
  have hmut : posDiff ⟂ₘ negDiff := by
    refine ⟨Sᶜ, hS.compl, ?_, ?_⟩
    · dsimp [posDiff, S]; rw [finsetDiracMeasure_compl_eq_zero, mul_zero]
    · dsimp [negDiff, S]; rw [compl_compl, Measure.sum_apply _ hS, tsum_eq_zero_iff]
      intro k; dsimp [f]; rw [finsetDiracMeasure_apply_zero_of_disjoint (hdisj k).symm, mul_zero]
  rw [hdiff_eq, totalVariation_sub_toSignedMeasure_of_mutuallySingular hmut, add_apply]
  have hneg_univ : negDiff Set.univ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
    dsimp [negDiff]; rw [Measure.sum_apply _ MeasurableSet.univ]
    change (∑' k : ℕ, (c (k + n) • finsetDiracMeasure (A (k + n))) Set.univ) = _
    simp only [hA_univ]; exact tsum_ennreal_geom_two_thirds n
  rw [hB_univ, hneg_univ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Total variation distance $\|\zeta_n - \zeta_\infty\|_{\mathrm{TV}} = 2(2/3)^n$ for $n \ge 1$
(Theorem 1.4). -/
theorem zetaMeasure_sub_zetaLimitMeasure_totalVariation {n : ℕ} (_hn : 1 ≤ n) :
    (zetaMeasure n - zetaLimitMeasure).totalVariation Set.univ =
      ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := by
  have := isFiniteMeasure_zetaPos n
  have := isFiniteMeasure_zetaLimitPos
  have := isFiniteMeasure_zetaNeg
  rw [zetaMeasure_eq_sub_toSignedMeasure n, zetaLimitMeasure_def]
  refine totalVariation_series_diff_univ n
    (fun j ↦ 1 / (4 * (3 : ℝ≥0) ^ (j + 1))) (1 / (4 * (3 : ℝ≥0) ^ n))
    fiberZNegOne (fiberZNegThree n) (zetaPosMeasure n) zetaLimitPosMeasure zetaNegMeasure
    (zetaPosMeasure_eq_fiber_sum n) rfl
    (fun k ↦ (disjoint_fiberZ_neg1_neg3 (k + n) n).symm) ?_ ?_
  · rw [smul_apply, finsetDiracMeasure_univ, card_fiberZ_neg3, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [div_pow]; ring
  · intro k
    rw [smul_apply, finsetDiracMeasure_univ, card_fiberZ_neg1, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [pow_add, pow_add, pow_succ', div_pow, div_pow]; ring

/-- Convergence $\|\zeta_n - \zeta_\infty\|_{\mathrm{TV}} \to 0$ as $n \to \infty$
(Theorem 1.4). -/
theorem tendsto_zetaMeasure_totalVariation :
    Filter.Tendsto (fun n : ℕ ↦ ((zetaMeasure n - zetaLimitMeasure).totalVariation Set.univ).toReal)
      Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ 2 * (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 2
  refine hgeom.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [zetaMeasure_sub_zetaLimitMeasure_totalVariation hn, ENNReal.toReal_ofReal (by positivity)]

/-- Total variation distance $\|\mu_n - \mu_\infty\|_{\mathrm{TV}} = 2(2/3)^n$ for $n \ge 1$
(Corollary 4.1). -/
theorem muMeasure_sub_muLimitMeasure_totalVariation {n : ℕ} (_hn : 1 ≤ n) :
    (muMeasure n - muLimitMeasure).totalVariation Set.univ =
      ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ n) := by
  have := isFiniteMeasure_muPos n
  have := isFiniteMeasure_muLimitPos
  have : IsFiniteMeasure diracInfty := by dsimp [diracInfty]; infer_instance
  rw [muMeasure_eq_sub_toSignedMeasure n, muLimitMeasure_def]
  refine totalVariation_series_diff_univ n
    (fun j ↦ 1 / (3 : ℝ≥0) ^ (j + 1)) (1 / (3 : ℝ≥0) ^ n)
    (fun j ↦ fiberF j (-1)) (fiberF n (-3)) (muPosMeasure n) muLimitPosMeasure diracInfty
    (muPosMeasure_eq_fiber_sum n) rfl
    (fun k ↦ (disjoint_fiberF_neg_one_neg_three (k + n) n).symm) ?_ ?_
  · rw [smul_apply, finsetDiracMeasure_univ, card_fiberF_neg_three, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [div_pow]; ring
  · intro k
    rw [smul_apply, finsetDiracMeasure_univ, card_fiberF_neg_one, nnreal_smul_natCast_eq_ofReal]
    congr 1; push_cast; rw [pow_add, pow_add, pow_succ', div_pow, div_pow]; ring

/-- Convergence $\|\mu_n - \mu_\infty\|_{\mathrm{TV}} \to 0$ as $n \to \infty$
(Corollary 4.1). -/
theorem tendsto_muMeasure_totalVariation :
    Filter.Tendsto (fun n : ℕ ↦ ((muMeasure n - muLimitMeasure).totalVariation Set.univ).toReal)
      Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ 2 * (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 2
  refine hgeom.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [muMeasure_sub_muLimitMeasure_totalVariation hn, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2312_05414
