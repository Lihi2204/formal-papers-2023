module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.LemniscateComponents
public import Mathlib.Probability.IdentDistrib

import TauCeti.Topology.ConnectedComponents

/-!
# Lemniscate Foundations, Taylor Identities, Measurability, and Conditioning

Foundational definitions and deterministic, topological, measure-theoretic, and conditioning
lemmas for Subhajit Ghosh, *On the Number of components of random polynomial lemniscates*
(`main.tex`, Sections 1–4). Root-isolation, good-root criteria,
and root-partition identities are developed in `Papers.arxiv_2306_10795.RootCriteria`.

## Main declarations

- **Polynomials from roots** (`\eqref{deterministic poly}`, `\eqref{01}`):
  `Papers.arxiv_2306_10795.monicFromRoots`, `Papers.arxiv_2306_10795.monicFromRoots_def`,
  `Papers.arxiv_2306_10795.monicFromRoots_zero`, `Papers.arxiv_2306_10795.monicFromRoots_succ`,
  `Papers.arxiv_2306_10795.monicFromRoots_monic`,
  `Papers.arxiv_2306_10795.natDegree_monicFromRoots`,
  `Papers.arxiv_2306_10795.monicFromRoots_ne_zero`,
  `Papers.arxiv_2306_10795.eval_monicFromRoots`,
  `Papers.arxiv_2306_10795.isRoot_monicFromRoots_iff`,
  `Papers.arxiv_2306_10795.monicFromRoots_eq_X_sub_mul`,
  `Papers.arxiv_2306_10795.monicFromRoots_eq_monicFromRoots_of_lt`,
  `Papers.arxiv_2306_10795.randomRootPoly`, `Papers.arxiv_2306_10795.randomRootPoly_def`,
  `Papers.arxiv_2306_10795.eval_randomRootPoly`,
  `Papers.arxiv_2306_10795.natDegree_randomRootPoly`,
  `Papers.arxiv_2306_10795.randomRootPoly_monic`,
  `Papers.arxiv_2306_10795.randomRootPoly_ne_zero`.
- **Taylor & Hasse-derivative identities**:
  `Papers.arxiv_2306_10795.eval_add_eq_sum_hasseDeriv`,
  `Papers.arxiv_2306_10795.eval_eq_sum_hasseDeriv_sub`,
  `Papers.arxiv_2306_10795.factorial_mul_eval_hasseDeriv`,
  `Papers.arxiv_2306_10795.hasseDeriv_prod_sub_C_eval`,
  `Papers.arxiv_2306_10795.hasseDeriv_prod_sub_C_eval_div`,
  `Papers.arxiv_2306_10795.hasseDeriv_X_sub_C_mul_eval`,
  `Papers.arxiv_2306_10795.derivative_monicFromRoots_eval_zero`,
  `Papers.arxiv_2306_10795.hasseDeriv_monicFromRoots_eval_zero_div`.
- **Critical-point component counts**:
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_eq`,
  `Papers.arxiv_2306_10795.one_add_card_criticalPoints_le_lemniscate_one_natCard`,
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_eq_one_add_card_of_separable`,
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_le_natDegree_sub_card_filter`,
  `Papers.arxiv_2306_10795.natCard_connectedComponents_lemniscate_one_monicFromRoots_le`.
- **Borel measurability & integrability of `C(\Lambda_n)`**:
  `Papers.arxiv_2306_10795.measurable_natCard_connectedComponents_lemniscate_monicFromRoots`,
  `Papers.arxiv_2306_10795.measurableSet_connectedComponentIn_eq_monicFromRoots`,
  `Papers.arxiv_2306_10795.aemeasurable_natCard_connectedComponents_randomRootPoly`,
  `Papers.arxiv_2306_10795.integrable_natCard_connectedComponents_randomRootPoly`.
- **Fubini conditioning, permutation symmetry, and expectation bounds**:
  `Papers.arxiv_2306_10795.measureReal_mem_and_prod_eq_setIntegral`,
  `Papers.arxiv_2306_10795.lintegral_mem_comp_eq_setLIntegral`,
  `Papers.arxiv_2306_10795.integral_mem_comp_eq_setIntegral`,
  `Papers.arxiv_2306_10795.measureReal_pi_comp_perm_eq`,
  `Papers.arxiv_2306_10795.measureReal_randomRootPoly_eq_zero`,
  `Papers.arxiv_2306_10795.sum_measureReal_le_integral_natCard_connectedComponents`,
  `Papers.arxiv_2306_10795.mul_measureReal_le_integral_natCard_connectedComponents`,
  `Papers.arxiv_2306_10795.integral_natCard_connectedComponents_le_sub_sum_add`,
  `Papers.arxiv_2306_10795.integral_natCard_connectedComponents_le_sub_mul_add`.

## Source correspondence

- `\eqref{deterministic poly}` (`main.tex`, line 208) — `Papers.arxiv_2306_10795.monicFromRoots`.
- `\eqref{01}` (`main.tex`, line 222) — `Papers.arxiv_2306_10795.randomRootPoly`.
- `\label{Components and critical points}` (`main.tex`, lines 438–451) —
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_eq`,
  `Papers.arxiv_2306_10795.one_add_card_criticalPoints_le_lemniscate_one_natCard`,
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_eq_one_add_card_of_separable`,
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_le_natDegree_sub_card_filter`.
- Lemma 2.6, Lemma 2.7, and expectation linearity (`main.tex`, lines 399, 430, 495, 578, 810) —
  `Papers.arxiv_2306_10795.measureReal_mem_and_prod_eq_setIntegral`,
  `Papers.arxiv_2306_10795.integral_mem_comp_eq_setIntegral`,
  `Papers.arxiv_2306_10795.measureReal_randomRootPoly_eq_zero`,
  `Papers.arxiv_2306_10795.mul_measureReal_le_integral_natCard_connectedComponents`,
  `Papers.arxiv_2306_10795.integral_natCard_connectedComponents_le_sub_mul_add`.

## Formalization Notes

- In `main.tex`, line 575, `C(\Lambda_n) = n - |\{\beta_j : |P(\beta_j)| < 1\}| + 1` has an
  off-by-one `+ 1` arithmetic slip: substituting `n - 1` into `\label{Components and critical
  points}` gives `1 + ((n - 1) - k) = n - k` (failing as an equality at `Q = X ^ 2`, where
  `C(\Lambda_2) = 1` and `k = 1`).
  `Papers.arxiv_2306_10795.lemniscate_one_natCard_le_natDegree_sub_card_filter`
  proves the unconditional inequality `C(\Lambda) \le \mathrm{natDegree}(Q) - k` for all
  `1 \le \mathrm{natDegree}(Q)` without requiring `Q'` to be separable.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Polynomials from roots -/

/-- The monic complex polynomial of degree `n` whose roots are `z 0, ..., z (n - 1)`. -/
def monicFromRoots (n : ℕ) (z : ℕ → ℂ) : ℂ[X] :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (z i))

/-- Definitional unfolding of `monicFromRoots`. -/
theorem monicFromRoots_def (n : ℕ) (z : ℕ → ℂ) :
    monicFromRoots n z = ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (z i)) := rfl

@[simp, grind =]
theorem monicFromRoots_zero (z : ℕ → ℂ) : monicFromRoots 0 z = 1 := by
  simp [monicFromRoots_def]

/-- Successor recurrence for `monicFromRoots`. -/
theorem monicFromRoots_succ (n : ℕ) (z : ℕ → ℂ) :
    monicFromRoots (n + 1) z = monicFromRoots n z * (Polynomial.X - Polynomial.C (z n)) := by
  simp only [monicFromRoots_def, Finset.prod_range_succ]

/-- Every `monicFromRoots n z` is monic. -/
theorem monicFromRoots_monic (n : ℕ) (z : ℕ → ℂ) : (monicFromRoots n z).Monic := by
  rw [monicFromRoots_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (z i)

/-- The natural degree of `monicFromRoots n z` is `n`. -/
theorem natDegree_monicFromRoots (n : ℕ) (z : ℕ → ℂ) : (monicFromRoots n z).natDegree = n := by
  rw [monicFromRoots_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (z i)]
  simp

/-- Every `monicFromRoots n z` is nonzero. -/
theorem monicFromRoots_ne_zero (n : ℕ) (z : ℕ → ℂ) : monicFromRoots n z ≠ 0 :=
  (monicFromRoots_monic n z).ne_zero

@[simp, grind =]
theorem eval_monicFromRoots (n : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    (monicFromRoots n z).eval w = ∏ i ∈ Finset.range n, (w - z i) := by
  simp [monicFromRoots_def, Polynomial.eval_prod]

/-- Root characterization for `monicFromRoots n z`. -/
theorem isRoot_monicFromRoots_iff (n : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    (monicFromRoots n z).IsRoot w ↔ ∃ i ∈ Finset.range n, w = z i := by
  simp [Polynomial.IsRoot.def, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- For `1 ≤ n`, `monicFromRoots n z` factors out `(X - C (z 0))`. -/
theorem monicFromRoots_eq_X_sub_mul {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ) :
    monicFromRoots n z =
      (Polynomial.X - Polynomial.C (z 0)) *
        ∏ i ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (z i)) := by
  rw [monicFromRoots_def, Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico hn,
    Finset.prod_insert (by simp)]
  rfl

/-- Congruence of `monicFromRoots n` under root agreement on `< n`. -/
theorem monicFromRoots_eq_monicFromRoots_of_lt {n : ℕ} {z₁ z₂ : ℕ → ℂ}
    (h : ∀ i < n, z₁ i = z₂ i) : monicFromRoots n z₁ = monicFromRoots n z₂ := by
  rw [monicFromRoots_def, monicFromRoots_def]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- The random monic polynomial of degree `n` with roots `X 0 ω, ..., X (n - 1) ω`. -/
def randomRootPoly {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) : ℂ[X] :=
  monicFromRoots n (fun i ↦ X i ω)

/-- Definitional unfolding of `randomRootPoly`. -/
theorem randomRootPoly_def {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randomRootPoly X n ω = monicFromRoots n (fun i ↦ X i ω) := rfl

@[simp, grind =]
theorem eval_randomRootPoly {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (w : ℂ) :
    (randomRootPoly X n ω).eval w = ∏ i ∈ Finset.range n, (w - X i ω) := by
  rw [randomRootPoly_def, eval_monicFromRoots]

/-- The natural degree of `randomRootPoly X n ω` is `n`. -/
theorem natDegree_randomRootPoly {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randomRootPoly X n ω).natDegree = n := by
  rw [randomRootPoly_def, natDegree_monicFromRoots]

/-- Every `randomRootPoly X n ω` is monic. -/
theorem randomRootPoly_monic {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randomRootPoly X n ω).Monic := by
  rw [randomRootPoly_def]
  exact monicFromRoots_monic n _

/-- Every `randomRootPoly X n ω` is nonzero. -/
theorem randomRootPoly_ne_zero {Ω : Type*} (X : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randomRootPoly X n ω ≠ 0 :=
  (randomRootPoly_monic X n ω).ne_zero

/-! ### 2. Taylor and Hasse-derivative identities -/

/-- Taylor expansion of `Q.eval (w + h)` via Hasse derivatives over any commutative semiring. -/
theorem eval_add_eq_sum_hasseDeriv {R : Type*} [CommSemiring R] (Q : R[X]) (w h : R) :
    Q.eval (w + h) =
      ∑ k ∈ Finset.range (Q.natDegree + 1), (Polynomial.hasseDeriv k Q).eval w * h ^ k := by
  rw [add_comm, ← Polynomial.taylor_eval w Q h, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_taylor]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.taylor_coeff]

/-- Centered Taylor expansion of `Q.eval ζ` around `w` via Hasse derivatives. -/
theorem eval_eq_sum_hasseDeriv_sub {R : Type*} [CommRing R] (Q : R[X]) (w ζ : R) :
    Q.eval ζ =
      ∑ k ∈ Finset.range (Q.natDegree + 1), (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k := by
  simpa [add_sub_cancel] using eval_add_eq_sum_hasseDeriv Q w (ζ - w)

/-- Factorial relation between Hasse derivatives and iterated polynomial derivatives. -/
theorem factorial_mul_eval_hasseDeriv {R : Type*} [CommSemiring R] (k : ℕ) (Q : R[X]) (w : R) :
    ((Nat.factorial k : ℕ) : R) * (Polynomial.hasseDeriv k Q).eval w =
      (Polynomial.derivative^[k] Q).eval w := by
  have h := congrArg (fun p : R[X] ↦ p.eval w)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := R) k) Q)
  simpa [LinearMap.smul_apply, nsmul_eq_mul] using h

/-- Hasse derivative of a finite product of linear factors evaluated at `w`. -/
theorem hasseDeriv_prod_sub_C_eval {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (z : ι → R) (k : ℕ) (w : R) :
    (Polynomial.hasseDeriv k (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j)))).eval w =
      ∑ t ∈ s.powersetCard k, ∏ j ∈ s \ t, (w - z j) := by
  rw [← Polynomial.taylor_coeff]
  have hmap : (Polynomial.taylorAlgHom w) (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))) =
      ∏ j ∈ s, (Polynomial.X + Polynomial.C (w - z j)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change Polynomial.taylor w (Polynomial.X - Polynomial.C (z j)) = _
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
    ring
  change ((Polynomial.taylorAlgHom w) (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j)))).coeff k = _
  rw [hmap, Finset.prod_add, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ t ∈ s.powerset,
      (∏ _j ∈ t, (Polynomial.X : R[X])) * (∏ j ∈ s \ t, Polynomial.C (w - z j)) =
        Polynomial.C (∏ j ∈ s \ t, (w - z j)) * Polynomial.X ^ t.card := fun t _ ↦ by
    rw [Finset.prod_const, ← map_prod Polynomial.C, mul_comm]
  rw [Finset.sum_congr rfl fun t ht ↦
    congrArg (fun p : R[X] ↦ Polynomial.lcoeff R k p) (hterm t ht)]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  exact and_congr_right fun _ ↦ eq_comm

/-- Divided Hasse derivative of a finite product of linear factors away from its roots. -/
theorem hasseDeriv_prod_sub_C_eval_div {ι K : Type*} [Field K]
    (s : Finset ι) (z : ι → K) (k : ℕ) {w : K} (hw : ∀ j ∈ s, w ≠ z j) :
    (Polynomial.hasseDeriv k (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j)))).eval w /
        ∏ j ∈ s, (w - z j) =
      ∑ t ∈ s.powersetCard k, ∏ j ∈ t, (w - z j)⁻¹ := by
  classical
  rw [hasseDeriv_prod_sub_C_eval, Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
  have hsplit : ∏ j ∈ s, (w - z j) = (∏ j ∈ t, (w - z j)) * (∏ j ∈ s \ t, (w - z j)) := by
    rw [← Finset.prod_sdiff hts, mul_comm]
  have hne : ∏ j ∈ s \ t, (w - z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hw j (Finset.sdiff_subset hj))
  rw [hsplit, Finset.prod_inv_distrib]
  field_simp [hne]

/-- For `1 ≤ k`, the `k`-th Hasse derivative of `(X - C w) * g` at `w` equals the `(k - 1)`-th
Hasse derivative of `g` at `w`. -/
theorem hasseDeriv_X_sub_C_mul_eval {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (g : R[X]) (w : R) :
    (Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C w) * g)).eval w =
      (Polynomial.hasseDeriv (k - 1) g).eval w := by
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_mul]
  have hxw : Polynomial.taylor w (Polynomial.X - Polynomial.C w) = Polynomial.X := by
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]
  rw [hxw]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Polynomial.coeff_X_mul, Polynomial.taylor_coeff]

/-- For `1 ≤ n`, `(monicFromRoots n z).derivative.eval (z 0)` equals
`∏ j ∈ Ico 1 n, (z 0 - z j)`. -/
theorem derivative_monicFromRoots_eval_zero {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ) :
    (monicFromRoots n z).derivative.eval (z 0) = ∏ j ∈ Finset.Ico 1 n, (z 0 - z j) := by
  rw [monicFromRoots_eq_X_sub_mul hn z, ← Polynomial.hasseDeriv_one',
    hasseDeriv_X_sub_C_mul_eval le_rfl]
  simp [Polynomial.eval_prod]

/-- Divided Hasse-derivative expansion of `monicFromRoots n z` at the root `z 0`. -/
theorem hasseDeriv_monicFromRoots_eval_zero_div {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {z : ℕ → ℂ} (hz : ∀ j ∈ Finset.Ico 1 n, z 0 ≠ z j) :
    (Polynomial.hasseDeriv k (monicFromRoots n z)).eval (z 0) /
        (monicFromRoots n z).derivative.eval (z 0) =
      ∑ t ∈ (Finset.Ico 1 n).powersetCard (k - 1), ∏ j ∈ t, (z 0 - z j)⁻¹ := by
  rw [monicFromRoots_eq_X_sub_mul hn z, hasseDeriv_X_sub_C_mul_eval hk,
    ← monicFromRoots_eq_X_sub_mul hn z, derivative_monicFromRoots_eval_zero hn z]
  exact hasseDeriv_prod_sub_C_eval_div (Finset.Ico 1 n) z (k - 1) hz

/-! ### 3. Critical-point component counts (Lemma 2.8 specialization) -/

/-- Exact weighted critical-point formula for `Q.lemniscate 1` when `1 ≤ Q.natDegree`. -/
theorem lemniscate_one_natCard_eq {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) =
      1 + ∑ β ∈ Q.criticalPointsFinset.filter (fun β ↦ 1 ≤ ‖Q.eval β‖),
        Q.derivative.rootMultiplicity β := by
  rw [Polynomial.natCard_connectedComponents_lemniscate_eq hQ one_pos,
    Polynomial.criticalPointsFinset_def]

/-- Distinct-critical-point lower bound for `Q.lemniscate 1`. -/
theorem one_add_card_criticalPoints_le_lemniscate_one_natCard {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    1 + (Q.criticalPointsFinset.filter (fun β ↦ 1 ≤ ‖Q.eval β‖)).card ≤
      Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) :=
  Q.one_add_card_criticalPointsFinset_le_natCard_connectedComponents_lemniscate hQ one_pos

/-- Exact distinct-critical-point formula for `Q.lemniscate 1` when `Q'` is separable. -/
theorem lemniscate_one_natCard_eq_one_add_card_of_separable {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    (hsep : Q.derivative.Separable) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) =
      1 + (Q.criticalPointsFinset.filter (fun β ↦ 1 ≤ ‖Q.eval β‖)).card :=
  Q.natCard_connectedComponents_lemniscate_eq_one_add_card_of_separable hQ hsep one_pos

/-- Unconditional upper bound on the number of connected components of `Q.lemniscate 1` in terms
of distinct critical points inside `Q.lemniscate 1`, without assuming `Q'` is separable. -/
theorem lemniscate_one_natCard_le_natDegree_sub_card_filter {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) ≤
      Q.natDegree - (Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1)).card := by
  classical
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have htot :
      ∑ β ∈ Q.criticalPointsFinset, Q.derivative.rootMultiplicity β = Q.natDegree - 1 := by
    rw [Polynomial.criticalPointsFinset_def]
    have hcnt : ∑ β ∈ Q.derivative.roots.toFinset, Q.derivative.rootMultiplicity β =
        Q.derivative.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq Q.derivative.roots]
      exact Finset.sum_congr rfl fun β _ ↦ (Q.derivative.count_roots).symm
    rw [hcnt, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_derivative]
  have hsplit :
      (∑ β ∈ Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1),
          Q.derivative.rootMultiplicity β) +
        (∑ β ∈ Q.criticalPointsFinset.filter (fun β ↦ 1 ≤ ‖Q.eval β‖),
          Q.derivative.rootMultiplicity β) = Q.natDegree - 1 := by
    have hnot : Q.criticalPointsFinset.filter (fun β ↦ 1 ≤ ‖Q.eval β‖) =
        Q.criticalPointsFinset.filter (fun β ↦ ¬ ‖Q.eval β‖ < 1) := by
      ext β; simp [not_lt]
    rw [hnot, Finset.sum_filter_add_sum_filter_not, htot]
  have hcard_le : (Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1)).card ≤
      ∑ β ∈ Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1),
        Q.derivative.rootMultiplicity β := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun β hβ ↦ ?_
    have hβr : Q.derivative.IsRoot β :=
      (Polynomial.mem_roots hQ'0).mp (Multiset.mem_toFinset.mp
        (by rw [← Polynomial.criticalPointsFinset_def]; exact (Finset.mem_filter.mp hβ).1))
    exact (Polynomial.rootMultiplicity_pos hQ'0).mpr hβr
  rw [lemniscate_one_natCard_eq hQ]
  omega

/-- Every `monicFromRoots n z` unit lemniscate has at most `n` connected components, for all
`n : ℕ` (including `n = 0`). -/
theorem natCard_connectedComponents_lemniscate_one_monicFromRoots_le (n : ℕ) (z : ℕ → ℂ) :
    Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) ≤ n := by
  by_cases hn : n = 0
  · subst hn
    have hdeg : (monicFromRoots 0 z).natDegree = 0 := natDegree_monicFromRoots 0 z
    rw [Polynomial.natCard_connectedComponents_lemniscate_of_natDegree_eq_zero hdeg]
    norm_num [monicFromRoots_zero]
  · have hdeg : 1 ≤ (monicFromRoots n z).natDegree := by
      rw [natDegree_monicFromRoots]; exact Nat.one_le_iff_ne_zero.mpr hn
    exact (Polynomial.natCard_connectedComponents_lemniscate_le_natDegree hdeg one_pos).trans_eq
      (natDegree_monicFromRoots n z)

/-! ### 4. Borel measurability and integrability of component counts -/

private def ratComplex (p : ℚ × ℚ) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I

private def segPointC (w₁ w₂ : ℂ) (t : ℝ) : ℂ :=
  ((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂

private def segInLemniscateC (Q : ℂ[X]) (w₁ w₂ : ℂ) : Prop :=
  ∃ k : ℕ, ∀ t ∈ Set.Icc (0 : ℚ) 1, ‖Q.eval (segPointC w₁ w₂ t)‖ ≤ 1 - 1 / ((k : ℝ) + 1)

private def segPoint (p q : ℚ × ℚ) (t : ℝ) : ℂ :=
  segPointC (ratComplex p) (ratComplex q) t

private def segInLemniscate (Q : ℂ[X]) (p q : ℚ × ℚ) : Prop :=
  segInLemniscateC Q (ratComplex p) (ratComplex q)

private def polyPathHolds {α : Type*} (R : α → α → Prop) : α → List α → α → Prop
  | a, [], b => R a b
  | a, c :: l, b => R a c ∧ polyPathHolds R c l b

private lemma dense_ratComplex_open {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p : ℚ × ℚ, ratComplex p ∈ U := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show c.re - r / 2 < c.re + r / 2 by linarith)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show c.im - r / 2 < c.im + r / 2 by linarith)
  refine ⟨(q₁, q₂), hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdecomp : ratComplex (q₁, q₂) - c =
      (((q₁ : ℝ) - c.re : ℝ) : ℂ) + (((q₂ : ℝ) - c.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ratComplex]
  have hnorm_le : ‖ratComplex (q₁, q₂) - c‖ ≤ |(q₁ : ℝ) - c.re| + |(q₂ : ℝ) - c.im| := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have h1 : |(q₁ : ℝ) - c.re| < r / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have h2 : |(q₂ : ℝ) - c.im| < r / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma closure_rat_Icc : closure ((↑) '' Set.Icc (0 : ℚ) 1 : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) fun x hx ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Rat.cast_zero⟩, by simpa using hε⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact ⟨1, ⟨1, ⟨zero_le_one, le_rfl⟩, Rat.cast_one⟩, by simpa using hε⟩
      · have hlt : max 0 (x - ε) < min 1 (x + ε) :=
          lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
        obtain ⟨q, hql, hqr⟩ := exists_rat_btwn hlt
        refine ⟨(q : ℝ), ⟨q, ⟨by exact_mod_cast (le_max_left 0 (x - ε)).trans hql.le,
          by exact_mod_cast hqr.le.trans (min_le_left 1 (x + ε))⟩, rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [le_max_right 0 (x - ε)], by linarith [min_le_right 1 (x + ε)]⟩

private lemma segPoint_mem_ball {c x y : ℂ} {r : ℝ} (hx : x ∈ Metric.ball c r)
    (hy : y ∈ Metric.ball c r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa using hx
  · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsub : ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y - c =
        ((1 - t : ℝ) : ℂ) * (x - c) + (t : ℂ) * (y - c) := by push_cast; ring
    have hle : ‖((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y - c‖ ≤
        (1 - t) * ‖x - c‖ + t * ‖y - c‖ := by
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    have h1 : (1 - t) * ‖x - c‖ ≤ (1 - t) * r := mul_le_mul_of_nonneg_left hx.le h1t
    have h2 : t * ‖y - c‖ < t * r := mul_lt_mul_of_pos_left hy ht_pos
    linarith

private lemma segInLemniscateC_of_ball {Q : ℂ[X]} {c : ℂ} {r : ℝ}
    (hsub : Metric.ball c r ⊆ Q.lemniscate 1) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Metric.ball c r) (hw₂ : w₂ ∈ Metric.ball c r) :
    segInLemniscateC Q w₁ w₂ := by
  have hcont : Continuous fun t : ℝ ↦ ‖Q.eval (segPointC w₁ w₂ t)‖ :=
    (Q.continuous.comp (by unfold segPointC; fun_prop)).norm
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    hcont.continuousOn
  have hlt1 : ‖Q.eval (segPointC w₁ w₂ t₀)‖ < 1 :=
    Polynomial.mem_lemniscate.mp (hsub (segPoint_mem_ball hw₁ hw₂ ht₀.1 ht₀.2))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt1)
  refine ⟨k, fun t ht ↦ ?_⟩
  have hle : ‖Q.eval (segPointC w₁ w₂ (t : ℝ))‖ ≤ ‖Q.eval (segPointC w₁ w₂ t₀)‖ :=
    hmax ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  linarith

private lemma segInLemniscate_of_ball {Q : ℂ[X]} {c : ℂ} {r : ℝ}
    (hsub : Metric.ball c r ⊆ Q.lemniscate 1) {p q : ℚ × ℚ}
    (hp : ratComplex p ∈ Metric.ball c r) (hq : ratComplex q ∈ Metric.ball c r) :
    segInLemniscate Q p q :=
  segInLemniscateC_of_ball hsub hp hq

private lemma polyPathHolds_append_singleton {α : Type*} {R : α → α → Prop}
    {a b c : α} {l : List α} (hl : polyPathHolds R a l b) (hbc : R b c) :
    polyPathHolds R a (l ++ [b]) c := by
  induction l generalizing a with
  | nil => exact ⟨hl, hbc⟩
  | cons x xs ih => exact ⟨hl.1, ih hl.2⟩

private lemma segInLemniscateC_mem_connectedComponentIn {Q : ℂ[X]} {w₁ w₂ : ℂ}
    (h : segInLemniscateC Q w₁ w₂) :
    w₁ ∈ Q.lemniscate 1 ∧
      connectedComponentIn (Q.lemniscate 1) w₁ =
        connectedComponentIn (Q.lemniscate 1) w₂ := by
  obtain ⟨k, hk⟩ := h
  have hcont : Continuous fun t : ℝ ↦ ‖Q.eval (segPointC w₁ w₂ t)‖ :=
    (Q.continuous.comp (by unfold segPointC; fun_prop)).norm
  have hclosed : IsClosed {t : ℝ | ‖Q.eval (segPointC w₁ w₂ t)‖ ≤ 1 - 1 / ((k : ℝ) + 1)} :=
    isClosed_Iic.preimage hcont
  have hIcc_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Q.eval (segPointC w₁ w₂ t)‖ ≤ 1 - 1 / ((k : ℝ) + 1) := fun t ht ↦
    closure_minimal (by rintro _ ⟨q', hq', rfl⟩; exact hk q' hq') hclosed (closure_rat_Icc ▸ ht)
  have hsub_lem : segPointC w₁ w₂ '' Set.Icc (0 : ℝ) 1 ⊆ Q.lemniscate 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Polynomial.mem_lemniscate]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hIcc_le t ht]
  have hp0 : segPointC w₁ w₂ 0 = w₁ := by simp [segPointC]
  have hq1 : segPointC w₁ w₂ 1 = w₂ := by simp [segPointC]
  have hp_mem : w₁ ∈ Q.lemniscate 1 :=
    hp0 ▸ hsub_lem ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hconn : IsPreconnected (segPointC w₁ w₂ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (by unfold segPointC; fun_prop)
  have hq_in : w₂ ∈ connectedComponentIn (Q.lemniscate 1) w₁ :=
    hconn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, hp0⟩ hsub_lem
      ⟨1, ⟨zero_le_one, le_rfl⟩, hq1⟩
  exact ⟨hp_mem, connectedComponentIn_eq hq_in⟩

private lemma segInLemniscate_mem_connectedComponentIn {Q : ℂ[X]} {p q : ℚ × ℚ}
    (h : segInLemniscate Q p q) :
    ratComplex p ∈ Q.lemniscate 1 ∧
      connectedComponentIn (Q.lemniscate 1) (ratComplex p) =
        connectedComponentIn (Q.lemniscate 1) (ratComplex q) :=
  segInLemniscateC_mem_connectedComponentIn h

private lemma polyPathHolds_lemniscate_iff (Q : ℂ[X]) {a b : ℚ × ℚ}
    (ha : ratComplex a ∈ Q.lemniscate 1) (hb : ratComplex b ∈ Q.lemniscate 1) :
    connectedComponentIn (Q.lemniscate 1) (ratComplex a) =
        connectedComponentIn (Q.lemniscate 1) (ratComplex b) ↔
      ∃ l : List (ℚ × ℚ), polyPathHolds (segInLemniscate Q) a l b := by
  classical
  constructor
  · intro hcomp
    set U := Q.lemniscate 1
    set C := connectedComponentIn U (ratComplex a)
    let Reach : (ℚ × ℚ) → Prop :=
      fun p ↦ ∃ l : List (ℚ × ℚ), polyPathHolds (segInLemniscate Q) a l p
    let S : Set ℂ := {z ∈ C | ∃ (p : ℚ × ℚ) (r : ℝ), 0 < r ∧ z ∈ Metric.ball (ratComplex p) r ∧
      Metric.ball (ratComplex p) r ⊆ U ∧ Reach p}
    have hU_open : IsOpen U := Q.isOpen_lemniscate 1
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have haS : ratComplex a ∈ S := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (ratComplex a) ha
      exact ⟨mem_connectedComponentIn ha, a, r, hr, Metric.mem_ball_self hr, hball, [],
        segInLemniscate_of_ball hball (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)⟩
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun z ⟨hzC, p, r, hr, hzp, hball, hp⟩ ↦ by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hC_open.inter Metric.isOpen_ball) z ⟨hzC, hzp⟩
      exact ⟨δ, hδ, fun y hy ↦ ⟨(hδ_sub hy).1, p, r, hr, (hδ_sub hy).2, hball, hp⟩⟩
    have hCS_open : IsOpen (C \ S) := Metric.isOpen_iff.mpr fun z ⟨hzC, hzS⟩ ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z (connectedComponentIn_subset U _ hzC)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hC_open.inter Metric.isOpen_ball) z
        ⟨hzC, Metric.mem_ball_self (half_pos hr)⟩
      refine ⟨δ, hδ, fun y hy ↦ ⟨(hδ_sub hy).1, fun ⟨_, p₀, r₀, hr₀, hyp₀, hball₀, l₀, hl₀⟩ ↦ ?_⟩⟩
      obtain ⟨p₁, hp₁_b0, hp₁_bz⟩ := dense_ratComplex_open
        (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨y, hyp₀, (hδ_sub hy).2⟩
      have hz_p₁ : z ∈ Metric.ball (ratComplex p₁) (r / 2) :=
        Metric.mem_ball.mpr (dist_comm z (ratComplex p₁) ▸ Metric.mem_ball.mp hp₁_bz)
      have hp₁_sub : Metric.ball (ratComplex p₁) (r / 2) ⊆ U := fun w hw ↦ hball <| by
        rw [Metric.mem_ball] at hw hp₁_bz ⊢
        exact (dist_triangle w (ratComplex p₁) z).trans_lt (by linarith)
      exact hzS ⟨hzC, p₁, r / 2, half_pos hr, hz_p₁, hp₁_sub, l₀ ++ [p₀],
        polyPathHolds_append_singleton hl₀
          (segInLemniscate_of_ball hball₀ (Metric.mem_ball_self hr₀) hp₁_b0)⟩
    have hC_sub_S : C ⊆ S :=
      (isConnected_connectedComponentIn_iff.mpr ha).isPreconnected.subset_left_of_subset_union
        hS_open hCS_open disjoint_sdiff_self_right
        (fun z hz ↦ if hzS : z ∈ S then Or.inl hzS else Or.inr ⟨hz, hzS⟩)
        ⟨ratComplex a, mem_connectedComponentIn ha, haS⟩
    have hbC : ratComplex b ∈ C := by
      have hb_in : ratComplex b ∈ connectedComponentIn U (ratComplex b) :=
        mem_connectedComponentIn hb
      rwa [← hcomp] at hb_in
    obtain ⟨_, p₀, r₀, hr₀, hbp₀, hball₀, l₀, hl₀⟩ := hC_sub_S hbC
    exact ⟨l₀ ++ [p₀], polyPathHolds_append_singleton hl₀
      (segInLemniscate_of_ball hball₀ (Metric.mem_ball_self hr₀) hbp₀)⟩
  · rintro ⟨l, hl⟩
    induction l generalizing a with
    | nil => exact (segInLemniscate_mem_connectedComponentIn hl).2
    | cons c l' ih =>
      have hac := segInLemniscate_mem_connectedComponentIn hl.1
      have hc_mem : ratComplex c ∈ Q.lemniscate 1 := by
        by_contra hc_not
        have h1 : connectedComponentIn (Q.lemniscate 1) (ratComplex a) = ∅ :=
          hac.2.trans (connectedComponentIn_eq_empty hc_not)
        have h2 : ratComplex a ∈ connectedComponentIn (Q.lemniscate 1) (ratComplex a) :=
          mem_connectedComponentIn ha
        rw [h1] at h2
        exact h2
      exact hac.2.trans (ih hc_mem hl.2)

private lemma natCard_connectedComponents_lemniscate_ge_iff (Q : ℂ[X]) (m : ℕ) :
    m ≤ Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) ↔
      ∃ f : Fin m → ℚ × ℚ, (∀ i, ratComplex (f i) ∈ Q.lemniscate 1) ∧
        ∀ i j, i ≠ j →
          connectedComponentIn (Q.lemniscate 1) (ratComplex (f i)) ≠
            connectedComponentIn (Q.lemniscate 1) (ratComplex (f j)) := by
  classical
  have : Finite (ConnectedComponents ↥(Q.lemniscate 1)) :=
    Q.finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥(Q.lemniscate 1)) := Fintype.ofFinite _
  constructor
  · intro hm
    let e := (Fintype.equivFin (ConnectedComponents ↥(Q.lemniscate 1))).symm
    have hcard : Fintype.card (ConnectedComponents ↥(Q.lemniscate 1)) =
        Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) := (Nat.card_eq_fintype_card).symm
    let rep : Fin m → ↥(Q.lemniscate 1) :=
      fun i ↦ Quotient.out (e (Fin.castLE (hm.trans_eq hcard.symm) i))
    have hc : ∀ i : Fin m,
        ∃ p : ℚ × ℚ, ratComplex p ∈ connectedComponentIn (Q.lemniscate 1) (rep i).1 := fun i ↦
      dense_ratComplex_open (Q.isOpen_lemniscate 1).connectedComponentIn
        ⟨(rep i).1, mem_connectedComponentIn (rep i).2⟩
    choose f hf using hc
    refine ⟨f, fun i ↦ connectedComponentIn_subset _ _ (hf i), fun i j hij heq ↦ ?_⟩
    have hcomp : ∀ k : Fin m,
        connectedComponentIn (Q.lemniscate 1) (ratComplex (f k)) =
          connectedComponentIn (Q.lemniscate 1) (rep k).1 :=
      fun k ↦ (connectedComponentIn_eq (hf k)).symm
    rw [hcomp i, hcomp j] at heq
    have hcoe := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (rep i).2 (rep j).2).mpr heq
    have hquot : e (Fin.castLE (hm.trans_eq hcard.symm) i) =
        e (Fin.castLE (hm.trans_eq hcard.symm) j) :=
      (Quotient.out_eq' (e (Fin.castLE (hm.trans_eq hcard.symm) i))).symm.trans
        (hcoe.trans (Quotient.out_eq' (e (Fin.castLE (hm.trans_eq hcard.symm) j))))
    exact hij (Fin.castLE_injective _ (e.injective hquot))
  · rintro ⟨f, hf_mem, hf_ne⟩
    let g : Fin m → ConnectedComponents ↥(Q.lemniscate 1) :=
      fun i ↦ ConnectedComponents.mk ⟨ratComplex (f i), hf_mem i⟩
    have hinj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      exact hf_ne i j hne
        ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (hf_mem i) (hf_mem j)).mp hij)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_le_card_of_injective g hinj

private lemma continuous_eval_monicFromRoots_fin (n : ℕ) (w : ℂ) :
    Continuous fun z : Fin n → ℂ ↦
      (monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).eval w := by
  have heq : (fun z : Fin n → ℂ ↦
      (monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).eval w) =
      fun z : Fin n → ℂ ↦ ∏ i : Fin n, (w - z i) := by
    ext z
    rw [eval_monicFromRoots, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  rw [heq]
  fun_prop

/-- The connected-component count `C(\Lambda_n)` of `monicFromRoots n` is Borel measurable on
`Fin n → ℂ`. -/
theorem measurable_natCard_connectedComponents_lemniscate_monicFromRoots (n : ℕ) :
    Measurable fun z : Fin n → ℂ ↦
      Nat.card (ConnectedComponents
        ↥((monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).lemniscate 1)) := by
  let poly : (Fin n → ℂ) → ℂ[X] :=
    fun z ↦ monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)
  have hmem_meas : ∀ w : ℂ, MeasurableSet {z : Fin n → ℂ | w ∈ (poly z).lemniscate 1} := fun w ↦ by
    have heq : {z : Fin n → ℂ | w ∈ (poly z).lemniscate 1} =
        (fun z ↦ ‖(poly z).eval w‖) ⁻¹' Set.Iio 1 := by ext z; simp [Polynomial.mem_lemniscate]
    rw [heq]
    exact (isOpen_Iio.preimage (continuous_eval_monicFromRoots_fin n w).norm).measurableSet
  have hseg_meas : ∀ p q : ℚ × ℚ,
      MeasurableSet {z : Fin n → ℂ | segInLemniscate (poly z) p q} := fun p q ↦ by
    have heq : {z : Fin n → ℂ | segInLemniscate (poly z) p q} =
        ⋃ k : ℕ, ⋂ t : {t : ℚ // t ∈ Set.Icc (0 : ℚ) 1},
          {z : Fin n → ℂ | ‖(poly z).eval (segPoint p q t.1)‖ ≤ 1 - 1 / ((k : ℝ) + 1)} := by
      ext z; simp [segInLemniscate, segInLemniscateC, segPoint]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun t ↦
      (isClosed_Iic.preimage (continuous_eval_monicFromRoots_fin n _).norm).measurableSet
  have hpath_meas : ∀ a b : ℚ × ℚ, ∀ l : List (ℚ × ℚ),
      MeasurableSet {z : Fin n → ℂ | polyPathHolds (segInLemniscate (poly z)) a l b} := by
    intro a b l
    induction l generalizing a with
    | nil => exact hseg_meas a b
    | cons c l' ih => exact (hseg_meas a c).inter (ih c)
  have hsame_meas : ∀ a b : ℚ × ℚ, MeasurableSet {z : Fin n → ℂ |
      ratComplex a ∈ (poly z).lemniscate 1 ∧ ratComplex b ∈ (poly z).lemniscate 1 ∧
        connectedComponentIn ((poly z).lemniscate 1) (ratComplex a) =
          connectedComponentIn ((poly z).lemniscate 1) (ratComplex b)} := fun a b ↦ by
    have heq : {z : Fin n → ℂ |
        ratComplex a ∈ (poly z).lemniscate 1 ∧ ratComplex b ∈ (poly z).lemniscate 1 ∧
          connectedComponentIn ((poly z).lemniscate 1) (ratComplex a) =
            connectedComponentIn ((poly z).lemniscate 1) (ratComplex b)} =
        {z | ratComplex a ∈ (poly z).lemniscate 1} ∩
          {z | ratComplex b ∈ (poly z).lemniscate 1} ∩
            ⋃ l : List (ℚ × ℚ), {z | polyPathHolds (segInLemniscate (poly z)) a l b} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ha, hb, hcomp⟩ ↦
          ⟨⟨ha, hb⟩, (polyPathHolds_lemniscate_iff (poly z) ha hb).mp hcomp⟩,
        fun ⟨⟨ha, hb⟩, l, hl⟩ ↦
          ⟨ha, hb, (polyPathHolds_lemniscate_iff (poly z) ha hb).mpr ⟨l, hl⟩⟩⟩
    rw [heq]
    exact ((hmem_meas _).inter (hmem_meas _)).inter (MeasurableSet.iUnion (hpath_meas a b))
  have hge_meas : ∀ m : ℕ, MeasurableSet {z : Fin n → ℂ |
      m ≤ Nat.card (ConnectedComponents ↥((poly z).lemniscate 1))} := fun m ↦ by
    have heq : {z : Fin n → ℂ |
        m ≤ Nat.card (ConnectedComponents ↥((poly z).lemniscate 1))} =
        ⋃ f : Fin m → ℚ × ℚ,
          (⋂ i : Fin m, {z | ratComplex (f i) ∈ (poly z).lemniscate 1}) ∩
            ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j),
              {z | ratComplex (f i) ∈ (poly z).lemniscate 1 ∧
                ratComplex (f j) ∈ (poly z).lemniscate 1 ∧
                connectedComponentIn ((poly z).lemniscate 1) (ratComplex (f i)) =
                  connectedComponentIn ((poly z).lemniscate 1) (ratComplex (f j))}ᶜ := by
      ext z
      rw [Set.mem_ofPred_eq, natCard_connectedComponents_lemniscate_ge_iff]
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_and]
      exact ⟨fun ⟨f, hf1, hf2⟩ ↦ ⟨f, hf1, fun i j hij _ _ ↦ hf2 i j hij⟩,
        fun ⟨f, hf1, hf2⟩ ↦ ⟨f, hf1, fun i j hij ↦ hf2 i j hij (hf1 i) (hf1 j)⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun f ↦ (MeasurableSet.iInter fun i ↦ hmem_meas _).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun _ ↦ (hsame_meas (f i) (f j)).compl)
  refine measurable_to_countable' fun m ↦ ?_
  have heq : (fun z : Fin n → ℂ ↦
      Nat.card (ConnectedComponents ↥((poly z).lemniscate 1))) ⁻¹' {m} =
      {z | m ≤ Nat.card (ConnectedComponents ↥((poly z).lemniscate 1))} \
        {z | m + 1 ≤ Nat.card (ConnectedComponents ↥((poly z).lemniscate 1))} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq]
  exact (hge_meas m).diff (hge_meas (m + 1))

private lemma connectedComponentIn_eq_iff_ratPath {Q : ℂ[X]} {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Q.lemniscate 1) (hw₂ : w₂ ∈ Q.lemniscate 1) :
    connectedComponentIn (Q.lemniscate 1) w₁ = connectedComponentIn (Q.lemniscate 1) w₂ ↔
      ∃ a b : ℚ × ℚ, segInLemniscateC Q w₁ (ratComplex a) ∧
        segInLemniscateC Q w₂ (ratComplex b) ∧
        ∃ l : List (ℚ × ℚ), polyPathHolds (segInLemniscate Q) a l b := by
  constructor
  · intro hcomp
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp (Q.isOpen_lemniscate 1) w₁ hw₁
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp (Q.isOpen_lemniscate 1) w₂ hw₂
    obtain ⟨a, ha_ball⟩ := dense_ratComplex_open Metric.isOpen_ball ⟨w₁, Metric.mem_ball_self hr₁⟩
    obtain ⟨b, hb_ball⟩ := dense_ratComplex_open Metric.isOpen_ball ⟨w₂, Metric.mem_ball_self hr₂⟩
    have h1 := segInLemniscateC_of_ball hb₁ (Metric.mem_ball_self hr₁) ha_ball
    have h2 := segInLemniscateC_of_ball hb₂ (Metric.mem_ball_self hr₂) hb_ball
    have ha_mem : ratComplex a ∈ Q.lemniscate 1 := hb₁ ha_ball
    have hb_mem : ratComplex b ∈ Q.lemniscate 1 := hb₂ hb_ball
    have hab : connectedComponentIn (Q.lemniscate 1) (ratComplex a) =
        connectedComponentIn (Q.lemniscate 1) (ratComplex b) :=
      (segInLemniscateC_mem_connectedComponentIn h1).2.symm.trans
        (hcomp.trans (segInLemniscateC_mem_connectedComponentIn h2).2)
    exact ⟨a, b, h1, h2, (polyPathHolds_lemniscate_iff Q ha_mem hb_mem).mp hab⟩
  · rintro ⟨a, b, h1, h2, l, hl⟩
    have ha_mem : ratComplex a ∈ Q.lemniscate 1 := by
      have := (segInLemniscateC_mem_connectedComponentIn h1).2
      by_contra ha_not
      have hempty := connectedComponentIn_eq_empty ha_not
      rw [hempty] at this
      have hw₁_in : w₁ ∈ connectedComponentIn (Q.lemniscate 1) w₁ := mem_connectedComponentIn hw₁
      rw [this] at hw₁_in
      exact hw₁_in
    have hb_mem : ratComplex b ∈ Q.lemniscate 1 := by
      have := (segInLemniscateC_mem_connectedComponentIn h2).2
      by_contra hb_not
      have hempty := connectedComponentIn_eq_empty hb_not
      rw [hempty] at this
      have hw₂_in : w₂ ∈ connectedComponentIn (Q.lemniscate 1) w₂ := mem_connectedComponentIn hw₂
      rw [this] at hw₂_in
      exact hw₂_in
    have hab := (polyPathHolds_lemniscate_iff Q ha_mem hb_mem).mpr ⟨l, hl⟩
    exact (segInLemniscateC_mem_connectedComponentIn h1).2.trans
      (hab.trans (segInLemniscateC_mem_connectedComponentIn h2).2.symm)

/-- For fixed indices `i, j : Fin n`, the event that `z i` and `z j` lie in the same connected
component of `(monicFromRoots n z).lemniscate 1` is Borel measurable on `Fin n → ℂ`. -/
theorem measurableSet_connectedComponentIn_eq_monicFromRoots (n : ℕ) (i j : Fin n) :
    MeasurableSet {z : Fin n → ℂ |
      connectedComponentIn
          ((monicFromRoots n (fun k ↦ if h : k < n then z ⟨k, h⟩ else 0)).lemniscate 1)
          (z i) =
        connectedComponentIn
          ((monicFromRoots n (fun k ↦ if h : k < n then z ⟨k, h⟩ else 0)).lemniscate 1)
          (z j)} := by
  let poly : (Fin n → ℂ) → ℂ[X] :=
    fun z ↦ monicFromRoots n (fun k ↦ if h : k < n then z ⟨k, h⟩ else 0)
  have heval_cont : ∀ (idx : Fin n) (w : ℂ) (t : ℝ),
      Continuous fun z : Fin n → ℂ ↦ ‖(poly z).eval (segPointC (z idx) w t)‖ := by
    intro idx w t
    have heq : (fun z : Fin n → ℂ ↦ ‖(poly z).eval (segPointC (z idx) w t)‖) =
        fun z : Fin n → ℂ ↦ ‖∏ m : Fin n, (segPointC (z idx) w t - z m)‖ := by
      ext z
      rw [eval_monicFromRoots, ← Fin.prod_univ_eq_prod_range]
      congr 1
      exact Finset.prod_congr rfl fun m _ ↦ by simp [m.2]
    rw [heq]
    exact (by unfold segPointC; fun_prop : Continuous fun z : Fin n → ℂ ↦ ∏ m : Fin n,
      (segPointC (z idx) w t - z m)).norm
  have hseg_idx : ∀ (idx : Fin n) (a : ℚ × ℚ),
      MeasurableSet {z : Fin n → ℂ | segInLemniscateC (poly z) (z idx) (ratComplex a)} := by
    intro idx a
    have heq : {z : Fin n → ℂ | segInLemniscateC (poly z) (z idx) (ratComplex a)} =
        ⋃ k : ℕ, ⋂ t : {t : ℚ // t ∈ Set.Icc (0 : ℚ) 1},
          {z : Fin n → ℂ | ‖(poly z).eval (segPointC (z idx) (ratComplex a) t.1)‖ ≤
            1 - 1 / ((k : ℝ) + 1)} := by
      ext z; simp [segInLemniscateC]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun t ↦
      (isClosed_Iic.preimage (heval_cont idx _ _)).measurableSet
  have hseg_rat : ∀ (p q : ℚ × ℚ),
      MeasurableSet {z : Fin n → ℂ | segInLemniscate (poly z) p q} := fun p q ↦ by
    have heq : {z : Fin n → ℂ | segInLemniscate (poly z) p q} =
        ⋃ k : ℕ, ⋂ t : {t : ℚ // t ∈ Set.Icc (0 : ℚ) 1},
          {z : Fin n → ℂ | ‖(poly z).eval (segPoint p q t.1)‖ ≤ 1 - 1 / ((k : ℝ) + 1)} := by
      ext z; simp [segInLemniscate, segInLemniscateC, segPoint]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun t ↦
      (isClosed_Iic.preimage (continuous_eval_monicFromRoots_fin n _).norm).measurableSet
  have hpath_meas : ∀ a b : ℚ × ℚ, ∀ l : List (ℚ × ℚ),
      MeasurableSet {z : Fin n → ℂ | polyPathHolds (segInLemniscate (poly z)) a l b} := by
    intro a b l
    induction l generalizing a with
    | nil => exact hseg_rat a b
    | cons c l' ih => exact (hseg_rat a c).inter (ih c)
  have hroot_mem : ∀ (idx : Fin n) (z : Fin n → ℂ), z idx ∈ (poly z).lemniscate 1 := by
    intro idx z
    rw [Polynomial.mem_lemniscate]
    have hroot : (poly z).IsRoot (z idx) :=
      (isRoot_monicFromRoots_iff n _ (z idx)).mpr
        ⟨idx.1, Finset.mem_range.mpr idx.2, by simp [idx.2]⟩
    rw [hroot.eq_zero, norm_zero]
    exact one_pos
  have heq : {z : Fin n → ℂ |
      connectedComponentIn ((poly z).lemniscate 1) (z i) =
        connectedComponentIn ((poly z).lemniscate 1) (z j)} =
      ⋃ a : ℚ × ℚ, ⋃ b : ℚ × ℚ,
        {z | segInLemniscateC (poly z) (z i) (ratComplex a)} ∩
          {z | segInLemniscateC (poly z) (z j) (ratComplex b)} ∩
            ⋃ l : List (ℚ × ℚ), {z | polyPathHolds (segInLemniscate (poly z)) a l b} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    simpa only [and_assoc] using connectedComponentIn_eq_iff_ratPath (hroot_mem i z) (hroot_mem j z)
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
    ((hseg_idx i a).inter (hseg_idx j b)).inter (MeasurableSet.iUnion (hpath_meas a b))

/-- The real-valued component count of `randomRootPoly X n` is a.e. measurable when each `X j`
(`j < n`) is a.e. measurable. -/
theorem aemeasurable_natCard_connectedComponents_randomRootPoly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℂ} {n : ℕ}
    (hX : ∀ j < n, AEMeasurable (X j) P) :
    AEMeasurable (fun ω : Ω ↦
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ)) P := by
  let Y : Ω → (Fin n → ℂ) := fun ω i ↦ X i.1 ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun i ↦ hX i.1 i.2
  have hpoly : ∀ ω, randomRootPoly X n ω =
      monicFromRoots n (fun i ↦ if h : i < n then Y ω ⟨i, h⟩ else 0) := fun ω ↦ by
    rw [randomRootPoly_def]
    exact monicFromRoots_eq_monicFromRoots_of_lt fun i hi ↦ by simp [Y, hi]
  have hcomp : (fun ω : Ω ↦
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ)) =
      (fun k : ℕ ↦ (k : ℝ)) ∘
        (fun z : Fin n → ℂ ↦
          Nat.card (ConnectedComponents
            ↥((monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).lemniscate 1))) ∘
        Y := by
    ext ω
    dsimp only [Function.comp_apply]
    rw [hpoly ω]
  rw [hcomp]
  exact measurable_from_top.comp_aemeasurable
    ((measurable_natCard_connectedComponents_lemniscate_monicFromRoots n).comp_aemeasurable hY)

/-- On a probability space, the real-valued component count of `randomRootPoly X n` is
`Integrable` whenever `∀ j < n, AEMeasurable (X j) P`. -/
theorem integrable_natCard_connectedComponents_randomRootPoly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P) :
    Integrable (fun ω : Ω ↦
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ)) P := by
  refine Integrable.of_bound
    (aemeasurable_natCard_connectedComponents_randomRootPoly hX).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), randomRootPoly_def]
  exact_mod_cast natCard_connectedComponents_lemniscate_one_monicFromRoots_le n (fun i ↦ X i ω)

/-! ### 5. Fubini conditioning, permutation symmetry, and expectation bounds -/

private lemma indepFun_head_tail {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {X : ℕ → Ω → E} (hind : iIndepFun X P)
    {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P) (hn : 1 ≤ n) :
    X 0 ⟂ᵢ[P] (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω) := by
  have hind_r : iIndepFun (fun i : Finset.range n ↦ X i.1) P :=
    hind.precomp Subtype.val_injective
  have hmeas_r : ∀ i : Finset.range n, AEMeasurable (X i.1) P := fun i ↦
    hX i.1 (Finset.mem_range.mp i.2)
  let S0 : Finset (Finset.range n) := {⟨0, Finset.mem_range.mpr hn⟩}
  let T1 : Finset (Finset.range n) := (Finset.Ico 1 n).subtype (· ∈ Finset.range n)
  have hdisj : Disjoint S0 T1 := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact absurd (Finset.mem_Ico.mp (Finset.mem_subtype.mp hmem)).1 (by norm_num)
  have hcomp := (hind_r.indepFun_finset₀ S0 T1 hdisj hmeas_r).comp
    (measurable_pi_apply ⟨⟨0, Finset.mem_range.mpr hn⟩, Finset.mem_singleton_self _⟩)
    (measurable_pi_iff.mpr fun j : Finset.Ico 1 n ↦
      measurable_pi_apply (⟨⟨j.1, Finset.mem_range.mpr (Finset.mem_Ico.mp j.2).2⟩,
        Finset.mem_subtype.mpr j.2⟩ : T1))
  exact hcomp

private lemma map_head_tail_eq_prod {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] {X : ℕ → Ω → E} (hind : iIndepFun X P)
    {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P) (hn : 1 ≤ n) :
    P.map (fun ω ↦ (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω)) =
      (P.map (X 0)).prod (P.map (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω)) := by
  have hY : AEMeasurable (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  exact (indepFun_head_tail hind hX hn).map_prod_eq_prod_map_map (hX 0 hn) hY

/-- Fubini conditioning for probabilities of events involving `X 0` and `(X j)_{1 ≤ j < n}` when
`X` is mutually independent (`1 ≤ n`). -/
theorem measureReal_mem_and_prod_eq_setIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X P) {n : ℕ} (hn : 1 ≤ n) (hX : ∀ j < n, AEMeasurable (X j) P)
    {B : Set E} (hB : MeasurableSet B) {S : Set (E × (Finset.Ico 1 n → E))}
    (hS : MeasurableSet S) :
    P.real {ω | X 0 ω ∈ B ∧ (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S} =
      ∫ z in B, P.real {ω | (z, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S} ∂(P.map (X 0)) := by
  let Y : Ω → (Finset.Ico 1 n → E) := fun ω j ↦ X j.1 ω
  let Z : Ω → E × (Finset.Ico 1 n → E) := fun ω ↦ (X 0 ω, Y ω)
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  have hZ_aem : AEMeasurable Z P := (hX 0 hn).prodMk hY_aem
  let T : Set (E × (Finset.Ico 1 n → E)) := (B ×ˢ Set.univ) ∩ S
  have hT : MeasurableSet T := (hB.prod MeasurableSet.univ).inter hS
  have hpre : Z ⁻¹' T = {ω | X 0 ω ∈ B ∧ (X 0 ω, Y ω) ∈ S} := by ext ω; simp [T, Z]
  have hlhs : P {ω | X 0 ω ∈ B ∧ (X 0 ω, Y ω) ∈ S} =
      ∫⁻ z in B, (P.map Y) {y | (z, y) ∈ S} ∂(P.map (X 0)) := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hZ_aem hT, map_head_tail_eq_prod hind hX hn,
      Measure.prod_apply hT, ← lintegral_indicator hB]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B
    · have hsub : Prod.mk z ⁻¹' T = {y : Finset.Ico 1 n → E | (z, y) ∈ S} := by
        ext y; simp [T, hz]
      rw [Set.indicator_of_mem hz, hsub]
    · have hnsub : Prod.mk z ⁻¹' T = ∅ := by ext y; simp [T, hz]
      rw [Set.indicator_of_notMem hz, hnsub, measure_empty]
  have hrhs_fib : ∀ z : E,
      ((P.map Y) {y | (z, y) ∈ S}).toReal = P.real {ω | (z, Y ω) ∈ S} := fun z ↦ by
    have hfib : MeasurableSet {y : Finset.Ico 1 n → E | (z, y) ∈ S} :=
      hS.preimage measurable_prodMk_left
    change ((P.map Y) {y | (z, y) ∈ S}).toReal = (P (Y ⁻¹' {y | (z, y) ∈ S})).toReal
    rw [Measure.map_apply_of_aemeasurable hY_aem hfib]
  rw [Measure.real, hlhs, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z ↦ measureReal_nonneg)
    ((Measurable.ennreal_toReal (measurable_measure_prodMk_left hS)).aestronglyMeasurable.congr
      (Eventually.of_forall hrhs_fib))]
  congr 1
  refine setLIntegral_congr_fun hB fun z _ ↦ ?_
  rw [← hrhs_fib z, ENNReal.ofReal_toReal (measure_ne_top (P.map Y) _)]

/-- Tonelli/Fubini conditioning for `ENNReal` expectations involving `X 0` and
`(X j)_{1 ≤ j < n}`. -/
theorem lintegral_mem_comp_eq_setLIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X P) {n : ℕ} (hn : 1 ≤ n) (hX : ∀ j < n, AEMeasurable (X j) P)
    {B : Set E} (hB : MeasurableSet B) {f : E → (Finset.Ico 1 n → E) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω in {ω | X 0 ω ∈ B}, f (X 0 ω) (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P =
      ∫⁻ z in B, (∫⁻ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P) ∂(P.map (X 0)) := by
  let Y : Ω → (Finset.Ico 1 n → E) := fun ω j ↦ X j.1 ω
  let Z : Ω → E × (Finset.Ico 1 n → E) := fun ω ↦ (X 0 ω, Y ω)
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  have hZ_aem : AEMeasurable Z P := (hX 0 hn).prodMk hY_aem
  have hlhs : ∫⁻ ω in {ω | X 0 ω ∈ B}, f (X 0 ω) (Y ω) ∂P =
      ∫⁻ p in B ×ˢ Set.univ, Function.uncurry f p ∂((P.map (X 0)).prod (P.map Y)) := by
    have hpre_eq : {ω | X 0 ω ∈ B} = X 0 ⁻¹' B := rfl
    rw [← map_head_tail_eq_prod hind hX hn, ← lintegral_indicator (hB.prod MeasurableSet.univ),
      lintegral_map' (hf.indicator (hB.prod MeasurableSet.univ)).aemeasurable hZ_aem,
      hpre_eq, ← lintegral_indicator₀ ((hX 0 hn).nullMeasurableSet_preimage hB)]
    refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : X 0 ω ∈ B <;> simp [Z, hω]
  rw [hlhs, ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.aemeasurable]
  refine setLIntegral_congr_fun hB fun z _ ↦ ?_
  simpa only [Function.comp_apply, Function.uncurry_apply_pair] using
    lintegral_map' (hf.comp (measurable_prodMk_left (x := z))).aemeasurable hY_aem

/-- Bochner/Fubini conditioning for integrable functions of `X 0` and `(X j)_{1 ≤ j < n}`. -/
theorem integral_mem_comp_eq_setIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X P) {n : ℕ} (hn : 1 ≤ n) (hX : ∀ j < n, AEMeasurable (X j) P)
    {B : Set E} (hB : MeasurableSet B) {f : E → (Finset.Ico 1 n → E) → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun p : E × (Finset.Ico 1 n → E) ↦ f p.1 p.2)
      (((P.map (X 0)).restrict B).prod (P.map (fun ω (j : Finset.Ico 1 n) ↦ X j.1 ω)))) :
    ∫ ω in {ω | X 0 ω ∈ B}, f (X 0 ω) (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P =
      ∫ z in B, (∫ ω, f z (fun j : Finset.Ico 1 n ↦ X j.1 ω) ∂P) ∂(P.map (X 0)) := by
  let Y : Ω → (Finset.Ico 1 n → E) := fun ω j ↦ X j.1 ω
  let Z : Ω → E × (Finset.Ico 1 n → E) := fun ω ↦ (X 0 ω, Y ω)
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  have hZ_aem : AEMeasurable Z P := (hX 0 hn).prodMk hY_aem
  have hres : (P.restrict {ω | X 0 ω ∈ B}).map Z =
      ((P.map (X 0)).restrict B).prod (P.map Y) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← map_head_tail_eq_prod hind hX hn]
    ext s hs
    have hpre_eq : {ω | X 0 ω ∈ B} = X 0 ⁻¹' B := rfl
    rw [Measure.map_apply_of_aemeasurable hZ_aem.restrict hs, hpre_eq,
      Measure.restrict_apply₀' ((hX 0 hn).nullMeasurableSet_preimage hB),
      Measure.restrict_apply hs,
      Measure.map_apply_of_aemeasurable hZ_aem (hs.inter (hB.prod MeasurableSet.univ))]
    congr 1; ext ω; simp [Z]
  calc ∫ ω in {ω | X 0 ω ∈ B}, f (X 0 ω) (Y ω) ∂P
      = ∫ p, Function.uncurry f p ∂((P.restrict {ω | X 0 ω ∈ B}).map Z) :=
        (integral_map hZ_aem.restrict hf.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry f p ∂(((P.map (X 0)).restrict B).prod (P.map Y)) := by rw [hres]
    _ = ∫ z in B, (∫ y, f z y ∂(P.map Y)) ∂(P.map (X 0)) := integral_prod _ hint
    _ = ∫ z in B, (∫ ω, f z (Y ω) ∂P) ∂(P.map (X 0)) := by
        refine setIntegral_congr_fun hB fun z _ ↦ ?_
        exact integral_map hY_aem (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- Permutation invariance of the joint law of `(X 0, ..., X (n - 1))` for i.i.d. `X`. -/
theorem measureReal_pi_comp_perm_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {X : ℕ → Ω → E} (hind : iIndepFun X P) {n : ℕ}
    (hident : ∀ j < n, IdentDistrib (X j) (X 0) P P) (σ : Equiv.Perm (Fin n))
    {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    P.real {ω | (fun k : Fin n ↦ X (σ k).1 ω) ∈ S} =
      P.real {ω | (fun k : Fin n ↦ X k.1 ω) ∈ S} := by
  have hX : ∀ j < n, AEMeasurable (X j) P := fun j hj ↦ (hident j hj).aemeasurable_fst
  have h1 : P.map (fun ω (k : Fin n) ↦ X (σ k).1 ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (X 0)) := by
    rw [(hind.precomp (Fin.val_injective.comp σ.injective)).map_fun_eq_pi_map
      (fun k ↦ hX (σ k).1 (σ k).2)]
    congr 1; funext k; exact (hident (σ k).1 (σ k).2).map_eq
  have h2 : P.map (fun ω (k : Fin n) ↦ X k.1 ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (X 0)) := by
    let X' : Fin n → Ω → E := fun k ↦ X k.1
    have hX' : ∀ k : Fin n, AEMeasurable (X' k) P := fun k ↦ hX k.1 k.2
    have heq2 : P.map (fun ω k ↦ X' k ω) = Measure.pi (fun k ↦ P.map (X' k)) :=
      (hind.precomp Fin.val_injective).map_fun_eq_pi_map hX'
    change P.map (fun ω k ↦ X' k ω) = _
    rw [heq2]
    congr 1; funext k; exact (hident k.1 k.2).map_eq
  have hm1 : AEMeasurable (fun ω (k : Fin n) ↦ X (σ k).1 ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ hX (σ k).1 (σ k).2
  have hm2 : AEMeasurable (fun ω (k : Fin n) ↦ X k.1 ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ hX k.1 k.2
  change (P ((fun ω (k : Fin n) ↦ X (σ k).1 ω) ⁻¹' S)).toReal =
    (P ((fun ω (k : Fin n) ↦ X k.1 ω) ⁻¹' S)).toReal
  rw [← Measure.map_apply_of_aemeasurable hm1 hS,
    ← Measure.map_apply_of_aemeasurable hm2 hS, h1, h2]

/-- Root-permutation symmetry for events depending only on `randomRootPoly X n ω` and the `i`-th
root `X i ω` (`i < n`). -/
theorem measureReal_randomRootPoly_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P) {n : ℕ}
    (hident : ∀ j < n, IdentDistrib (X j) (X 0) P P)
    {Φ : ℂ[X] → ℂ → Prop}
    (hΦ : MeasurableSet {p : (Fin n → ℂ) × ℂ |
      Φ (monicFromRoots n (fun k ↦ if hk : k < n then p.1 ⟨k, hk⟩ else 0)) p.2})
    {i : ℕ} (hi : i < n) :
    P.real {ω | Φ (randomRootPoly X n ω) (X i ω)} =
      P.real {ω | Φ (randomRootPoly X n ω) (X 0 ω)} := by
  let i₀ : Fin n := ⟨0, hi.bot_lt⟩
  let ii : Fin n := ⟨i, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ ii
  let S : Set (Fin n → ℂ) :=
    {z | Φ (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)) (z i₀)}
  have hS : MeasurableSet S := by
    simpa only [S, Set.preimage_ofPred_eq, id_eq] using
      hΦ.preimage (measurable_id.prodMk (measurable_pi_apply i₀))
  have hpoly_perm : ∀ z : Fin n → ℂ,
      monicFromRoots n (fun k ↦ if hk : k < n then z (σ ⟨k, hk⟩) else 0) =
        monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0) := fun z ↦ by
    rw [monicFromRoots_def, monicFromRoots_def, ← Fin.prod_univ_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range]
    have hl : (∏ k : Fin n,
        (Polynomial.X - Polynomial.C (if hk : k.1 < n then z (σ ⟨k.1, hk⟩) else 0))) =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (z (σ k))) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
    have hr : (∏ k : Fin n,
        (Polynomial.X - Polynomial.C (if hk : k.1 < n then z ⟨k.1, hk⟩ else 0))) =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (z k)) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
    exact hl.trans ((Equiv.prod_comp σ (fun k : Fin n ↦ Polynomial.X - Polynomial.C (z k))).trans
      hr.symm)
  have hpre1 : {ω | Φ (randomRootPoly X n ω) (X i ω)} =
      {ω | (fun k : Fin n ↦ X (σ k).1 ω) ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, σ, Equiv.swap_apply_left]
    have hpoly : randomRootPoly X n ω =
        monicFromRoots n (fun k ↦ if hk : k < n then X (σ ⟨k, hk⟩).1 ω else 0) := by
      calc randomRootPoly X n ω
          = monicFromRoots n (fun k ↦ if hk : k < n then X (⟨k, hk⟩ : Fin n).1 ω else 0) := by
            rw [randomRootPoly_def]
            exact monicFromRoots_eq_monicFromRoots_of_lt fun k hk ↦ by simp [hk]
        _ = monicFromRoots n (fun k ↦ if hk : k < n then X (σ ⟨k, hk⟩).1 ω else 0) :=
            (hpoly_perm (fun k : Fin n ↦ X k.1 ω)).symm
    rw [hpoly]
  have hpre2 : {ω | Φ (randomRootPoly X n ω) (X 0 ω)} =
      {ω | (fun k : Fin n ↦ X k.1 ω) ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S]
    have hpoly : randomRootPoly X n ω =
        monicFromRoots n (fun k ↦ if hk : k < n then X (⟨k, hk⟩ : Fin n).1 ω else 0) := by
      rw [randomRootPoly_def]
      exact monicFromRoots_eq_monicFromRoots_of_lt fun k hk ↦ by simp [hk]
    rw [hpoly]
  rw [hpre1, hpre2]
  exact measureReal_pi_comp_perm_eq hind hident σ hS

/-- Linearity lower bound on `𝔼[C(\Lambda_n)]` from any family of measurable events `E i` (`i < n`)
whose count is pointwise at most `C(\Lambda_n)`. -/
theorem sum_measureReal_le_integral_natCard_connectedComponents
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P)
    {E : ℕ → Set Ω} (hE_meas : ∀ i < n, NullMeasurableSet (E i) P)
    (hE_le : ∀ ω, (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
        (Finset.range n)).card ≤
      Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1))) :
    ∑ i ∈ Finset.range n, P.real (E i) ≤
      ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P := by
  classical
  have hint_ind : ∀ i ∈ Finset.range n,
      Integrable ((E i).indicator (fun _ ↦ (1 : ℝ))) P := fun i hi ↦
    (integrable_const (1 : ℝ)).indicator₀ (hE_meas i (Finset.mem_range.mp hi))
  have hint_sum : Integrable
      (fun ω ↦ ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_finsetSum _ hint_ind
  have hmono : ∀ ω, (∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) := by
    intro ω
    have hcard : (∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) =
        ((@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card : ℝ) := by
      rw [Finset.card_filter]
      simp only [Nat.cast_sum, Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard]
    exact_mod_cast hE_le ω
  have hle :=
    integral_mono hint_sum (integrable_natCard_connectedComponents_randomRootPoly hX) hmono
  rw [integral_finsetSum _ hint_ind] at hle
  have hlhs : ∑ i ∈ Finset.range n, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∑ i ∈ Finset.range n, P.real (E i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_indicator₀ (hE_meas i (Finset.mem_range.mp hi)), setIntegral_const,
      smul_eq_mul, mul_one]
  rwa [hlhs] at hle

/-- Symmetric `n * P.real (E 0)` lower bound on `𝔼[C(\Lambda_n)]` when all `P.real (E i)` agree. -/
theorem mul_measureReal_le_integral_natCard_connectedComponents
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P)
    {E : ℕ → Set Ω} (hE_meas : ∀ i < n, NullMeasurableSet (E i) P)
    (hE_eq : ∀ i < n, P.real (E i) = P.real (E 0))
    (hE_le : ∀ ω, (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
        (Finset.range n)).card ≤
      Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1))) :
    (n : ℝ) * P.real (E 0) ≤
      ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P := by
  have hsum := sum_measureReal_le_integral_natCard_connectedComponents hX hE_meas hE_le
  have hcongr : ∑ i ∈ Finset.range n, P.real (E i) = (n : ℝ) * P.real (E 0) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hE_eq i (Finset.mem_range.mp hi), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rwa [hcongr] at hsum

/-- Linearity upper bound on `𝔼[C(\Lambda_n)]` from any family of measurable events `E i` (`i < n`)
and integrable remainder `R`. -/
theorem integral_natCard_connectedComponents_le_sub_sum_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P)
    {E : ℕ → Set Ω} (hE_meas : ∀ i < n, NullMeasurableSet (E i) P)
    {R : Ω → ℝ} (hR : Integrable R P)
    (hE_ub : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        (n : ℝ) - (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card + R ω) :
    ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
      (n : ℝ) - ∑ i ∈ Finset.range n, P.real (E i) + ∫ ω, R ω ∂P := by
  classical
  have hint_ind : ∀ i ∈ Finset.range n,
      Integrable ((E i).indicator (fun _ ↦ (1 : ℝ))) P := fun i hi ↦
    (integrable_const (1 : ℝ)).indicator₀ (hE_meas i (Finset.mem_range.mp hi))
  have hint_sum : Integrable
      (fun ω ↦ ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_finsetSum _ hint_ind
  have hint_rhs : Integrable
      (fun ω ↦ ((n : ℝ) - ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) + R ω) P :=
    ((integrable_const (n : ℝ)).sub hint_sum).add hR
  have hmono : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        ((n : ℝ) - ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) + R ω := by
    intro ω
    have hcard : (∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) =
        ((@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card : ℝ) := by
      rw [Finset.card_filter]
      simp only [Nat.cast_sum, Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard]
    exact hE_ub ω
  have hle :=
    integral_mono (integrable_natCard_connectedComponents_randomRootPoly hX) hint_rhs hmono
  have h1 := integral_add (f := fun ω ↦ (n : ℝ) - ∑ i ∈ Finset.range n,
      (E i).indicator (fun _ ↦ (1 : ℝ)) ω) (g := R)
    ((integrable_const (n : ℝ)).sub hint_sum) hR
  have h2 := integral_sub (f := fun _ : Ω ↦ (n : ℝ))
    (g := fun ω ↦ ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω)
    (integrable_const (n : ℝ)) hint_sum
  have hlin :
      ∫ ω, (((n : ℝ) - ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) + R ω) ∂P =
        (n : ℝ) - ∑ i ∈ Finset.range n, P.real (E i) + ∫ ω, R ω ∂P := by
    rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ hint_ind]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_indicator₀ (hE_meas i (Finset.mem_range.mp hi)), setIntegral_const,
      smul_eq_mul, mul_one]
  rwa [hlin] at hle

/-- Symmetric `n * (1 - P.real (E 0))` upper bound on `𝔼[C(\Lambda_n)]` when all `P.real (E i)`
agree. -/
theorem integral_natCard_connectedComponents_le_sub_mul_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P)
    {E : ℕ → Set Ω} (hE_meas : ∀ i < n, NullMeasurableSet (E i) P)
    (hE_eq : ∀ i < n, P.real (E i) = P.real (E 0))
    {R : Ω → ℝ} (hR : Integrable R P)
    (hE_ub : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        (n : ℝ) - (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card + R ω) :
    ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
      (n : ℝ) * (1 - P.real (E 0)) + ∫ ω, R ω ∂P := by
  have hub := integral_natCard_connectedComponents_le_sub_sum_add hX hE_meas hR hE_ub
  have hcongr : ∑ i ∈ Finset.range n, P.real (E i) = (n : ℝ) * P.real (E 0) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hE_eq i (Finset.mem_range.mp hi), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hcongr] at hub
  linarith

end

end Papers.arxiv_2306_10795
