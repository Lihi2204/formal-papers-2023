module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.GeneralEigenpoly
public import Papers.arxiv_2305_09170.OrthogonalityMeasure
public import Papers.arxiv_2305_09170.SymmetricOperators

/-!
# Orthogonality and Completeness of Multivariate Hahn Polynomials

This module formalizes the orthogonality and completeness conclusions of `Theorem
\ref{theo:main}` and the eigenbasis completeness conclusion of `Theorem \ref{theo:HT}` of
Ryu Sasaki, "Multivariate Hahn polynomials and difference equations" (`arXiv:2305.09170v3`) under
standard Lean axioms:

1. **Joint eigenvalue injectivity**: `hahnJointEigenvalues` combines the `hahnTotalDiffOp`
   eigenvalue `|m|(|m| + |a| + b - 1)` with the nested `hahnMinorDiffOp` eigenvalues
   `(\sum_{k > r} m_k)(\sum_{k > r} m_k + \sum_{j \ge r} a_j - 1)`, and
   `hahnJointEigenvalues_injective` proves that distinct degree tuples `m ≠ m'` have distinct
   joint spectra for `a_i > 0` and `b > 0`.
2. **Pairwise `W`-orthogonality**:
   `hahnWeightedInner_multivariateHahnPoly_eq_zero` deduces `(P_m, P_{m'}) = 0` for `m ≠ m'` in
   `simplexLattice n N` from symmetry of `hahnTotalDiffOp` and `hahnMinorDiffOp` with respect to
   `hahnWeightedInner a b N`.
3. **Witness evaluation and strict norm positivity**: evaluating `multivariateHahnPoly a b N m` at
   the shifted degree point `x₀ = (m_1, ..., m_{n-1}, 0)` reduces the type-two product to
   `eval_hahnTypeTwoBivPoly_self_zero` and the radial factor to
   `eval_zero_hahnPoly` (`= 1`), yielding `eval_multivariateHahnPoly_witness_ne_zero` and strict
   positivity `hahnWeightedInner_multivariateHahnPoly_self_pos`.
4. **Polynomial and Hilbert-space completeness (`Theorem \ref{theo:main}` &
   `Theorem \ref{theo:HT}`)**: `linearIndependent_multivariateHahnPoly` and
   `span_multivariateHahnPoly_eq_restrictTotalDegree` show that `{P_m | m ∈ X}` forms a basis of
   `MvPolynomial.restrictTotalDegree (Fin n) ℝ N`, and `span_hahnMultivariateEigenvector_eq_top`
   shows that `{P_m φ₀ | m ∈ X}` spans `EuclideanSpace ℝ (SimplexLattice n N)`.

## Main declarations

* Joint spectrum: `Papers.arxiv_2305_09170.hahnJointEigenvalues`,
  `Papers.arxiv_2305_09170.hahnJointEigenvalues_def`,
  `Papers.arxiv_2305_09170.hahnJointEigenvalues_injective`.
* Orthogonality & witness evaluation:
  `Papers.arxiv_2305_09170.hahnWeightedInner_multivariateHahnPoly_eq_zero`,
  `Papers.arxiv_2305_09170.eval_multivariateHahnPoly_witness`,
  `Papers.arxiv_2305_09170.eval_multivariateHahnPoly_witness_ne_zero`,
  `Papers.arxiv_2305_09170.hahnWeightedInner_multivariateHahnPoly_self_pos`.
* Polynomial & eigenvector completeness:
  `Papers.arxiv_2305_09170.linearIndependent_multivariateHahnPoly`,
  `Papers.arxiv_2305_09170.span_multivariateHahnPoly_eq_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.hahnMultivariateEigenvector`,
  `Papers.arxiv_2305_09170.hahnMultivariateEigenvector_def`,
  `Papers.arxiv_2305_09170.hahnMultivariateEigenvector_apply`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp_hahnMultivariateEigenvector`,
  `Papers.arxiv_2305_09170.inner_hahnMultivariateEigenvector_eq_hahnWeightedInner`,
  `Papers.arxiv_2305_09170.inner_hahnMultivariateEigenvector_eq_zero`,
  `Papers.arxiv_2305_09170.hahnMultivariateEigenvector_ne_zero`,
  `Papers.arxiv_2305_09170.span_hahnMultivariateEigenvector_eq_top`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset
open scoped Polynomial

/-! ### 1. Helper Lemmas -/

section Helpers

private lemma nat_quad_injective {c : ℝ} (hc : 0 < c) {d₁ d₂ : ℕ}
    (heq : (d₁ : ℝ) * ((d₁ : ℝ) + c - 1) = (d₂ : ℝ) * ((d₂ : ℝ) + c - 1)) : d₁ = d₂ := by
  by_contra hne
  have hge : (1 : ℝ) ≤ (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast (show 1 ≤ d₁ + d₂ by omega)
  have hdiff : (d₁ : ℝ) - (d₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have hfac : ((d₁ : ℝ) - (d₂ : ℝ)) * ((d₁ : ℝ) + (d₂ : ℝ) + c - 1) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hdiff h1
  · linarith

private lemma hahnWeightedInner_zero_left {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (q : MvPolynomial (Fin n) ℝ) : hahnWeightedInner a b N 0 q = 0 := by
  simp [hahnWeightedInner_def]

private lemma hahnWeightedInner_add_left {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (p₁ p₂ q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (p₁ + p₂) q =
      hahnWeightedInner a b N p₁ q + hahnWeightedInner a b N p₂ q := by
  simp only [hahnWeightedInner_def, eval_add, add_mul, sum_add_distrib]

private lemma hahnWeightedInner_smul_left {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (c • p) q = c * hahnWeightedInner a b N p q := by
  simp only [hahnWeightedInner_def, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C,
    mul_assoc, mul_sum]

private lemma hahnWeightedInner_smul_right {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N p (c • q) = c * hahnWeightedInner a b N p q := by
  rw [hahnWeightedInner_comm, hahnWeightedInner_smul_left, hahnWeightedInner_comm]

private lemma hahnWeightedInner_sum_left {ι : Type*} {n : ℕ} (a : Fin n → ℝ)
    (b : ℝ) (N : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    hahnWeightedInner a b N (∑ i ∈ s, f i) q = ∑ i ∈ s, hahnWeightedInner a b N (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hahnWeightedInner_zero_left]
  | insert x s hx ih =>
    rw [sum_insert hx, hahnWeightedInner_add_left, ih, sum_insert hx]

private lemma hahnWeightedInner_eq_zero_of_symm_eigen {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hsymm : ∀ p q, hahnWeightedInner a b N (T p) q = hahnWeightedInner a b N p (T q))
    {p q : MvPolynomial (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hp : T p = c₁ • p) (hq : T q = c₂ • q) (hne : c₁ ≠ c₂) :
    hahnWeightedInner a b N p q = 0 := by
  have h := hsymm p q
  rw [hp, hq, hahnWeightedInner_smul_left, hahnWeightedInner_smul_right] at h
  have hprod : (c₁ - c₂) * hahnWeightedInner a b N p q = 0 := by linear_combination h
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

private def witnessCoords {n : ℕ} (m : Fin n → ℕ) (r : Fin n) : ℕ :=
  if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0

private lemma sum_witnessCoords_eq {n : ℕ} (m : Fin n → ℕ) :
    ∑ r : Fin n, witnessCoords m r = ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < k.1), m k := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_castSucc]
    have hlast : witnessCoords m (Fin.last k) = 0 := by simp [witnessCoords]
    have hcast : ∀ i : Fin k, witnessCoords m i.castSucc = m i.succ := fun i ↦ by
      simp [witnessCoords, i.2, Fin.succ]
    simp_rw [hcast]
    rw [hlast, add_zero]
    have hfilt :
        (univ.filter fun r : Fin (k + 1) ↦ 0 < r.1) = (univ : Finset (Fin (k + 1))).erase 0 := by
      ext ⟨r, hr⟩
      simp only [mem_filter, mem_univ, true_and, and_true, mem_erase, ne_eq, Fin.ext_iff]
      change 0 < r ↔ r ≠ 0; omega
    rw [hfilt]
    linarith [Fin.sum_univ_succ m, Finset.add_sum_erase univ m (mem_univ (0 : Fin (k + 1)))]

private lemma witnessCoords_mem_simplexLattice {n N : ℕ} {m : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) : witnessCoords m ∈ simplexLattice n N := by
  rw [mem_simplexLattice, sum_witnessCoords_eq]
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (mem_simplexLattice.mp hm)

private lemma eval_witnessCoords_totalCoordPoly {n : ℕ} (m : Fin n → ℕ) :
    eval (fun r : Fin n ↦ (witnessCoords m r : ℝ)) (totalCoordPoly n) = higherDegSum m := by
  rw [eval_totalCoordPoly, ← Nat.cast_sum, sum_witnessCoords_eq, higherDegSum_def, Nat.cast_sum]

private lemma eval_witnessCoords_tailCoordPoly {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    eval (fun r : Fin n ↦ (witnessCoords m r : ℝ)) (tailCoordPoly j) = tailDegSum m j.1 := by
  rw [eval_tailCoordPoly, tailDegSum_def]
  set S := univ.filter fun r : Fin n ↦ j < r ∧ r.1 + 1 < n
  set T := univ.filter fun k : Fin n ↦ j.1 + 1 < k.1
  have hsplit :
      ∑ r ∈ univ.filter (fun r : Fin n ↦ j < r), (witnessCoords m r : ℝ) =
        ∑ r ∈ S, (witnessCoords m r : ℝ) := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun r : Fin n ↦ j < r)
      (fun r : Fin n ↦ r.1 + 1 < n)]
    have hz : ∑ r ∈ (univ.filter fun r : Fin n ↦ j < r).filter (fun r : Fin n ↦ ¬ r.1 + 1 < n),
        (witnessCoords m r : ℝ) = 0 :=
      sum_eq_zero fun r hr ↦ by simp [witnessCoords, (mem_filter.mp hr).2]
    have hS : (univ.filter fun r : Fin n ↦ j < r).filter (fun r : Fin n ↦ r.1 + 1 < n) = S := by
      ext r; simp [S]
    rw [hS, hz, add_zero]
  rw [hsplit]
  refine sum_bij (fun r hr ↦ (⟨r.1 + 1, (mem_filter.mp hr).2.2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro r hr
    have hjr : j.1 < r.1 := (mem_filter.mp hr).2.1
    simp only [T, mem_filter, mem_univ, true_and]; omega
  · intro r₁ _ r₂ _ heq
    ext; have := congrArg Fin.val heq; dsimp at this; omega
  · intro k hk
    have hjk : j.1 + 1 < k.1 := (mem_filter.mp hk).2
    refine ⟨⟨k.1 - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
    simp only [S, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  · intro r hr
    simp [witnessCoords, (mem_filter.mp hr).2.2]

end Helpers

/-! ### 2. Joint Eigenvalue Injectivity -/

section JointEigenvalues

/-- Joint spectrum `(λ_T(m), (λ_r(m))_{r : Fin n})` of `hahnTotalDiffOp` and the nested
exchange operators `hahnMinorDiffOp a r.1` on degree tuple `m : Fin n → ℕ`. -/
def hahnJointEigenvalues {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (m : Fin n → ℕ) : ℝ × (Fin n → ℝ) :=
  (((∑ i : Fin n, m i : ℕ) : ℝ) *
      (((∑ i : Fin n, m i : ℕ) : ℝ) + ∑ i : Fin n, a i + b - 1),
    fun r : Fin n ↦
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) *
        (((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) +
          ∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j - 1))

theorem hahnJointEigenvalues_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (m : Fin n → ℕ) :
    hahnJointEigenvalues a b m =
      (((∑ i : Fin n, m i : ℕ) : ℝ) *
          (((∑ i : Fin n, m i : ℕ) : ℝ) + ∑ i : Fin n, a i + b - 1),
        fun r : Fin n ↦
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) *
            (((∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m k : ℕ) : ℝ) +
              ∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j - 1)) := rfl

/-- For positive parameters `a_i > 0` and `b > 0`, the joint eigenvalues of `hahnTotalDiffOp`
and `hahnMinorDiffOp` uniquely determine the multi-degree `m : Fin n → ℕ`. -/
theorem hahnJointEigenvalues_injective {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) : Function.Injective (hahnJointEigenvalues a b) := by
  intro m₁ m₂ heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  have hab : 0 < ∑ i : Fin n, a i + b := by
    have ha_nn : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le
    linarith
  have htot : ∑ i : Fin n, m₁ i = ∑ i : Fin n, m₂ i :=
    nat_quad_injective hab (by simpa only [hahnJointEigenvalues_def, add_assoc] using h1)
  have htail : ∀ r : Fin n,
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m₁ k =
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r.1 < k.1), m₂ k := by
    intro r
    have har : 0 < ∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), a j :=
      sum_pos (fun j _ ↦ ha j) ⟨r, mem_filter.mpr ⟨mem_univ r, le_rfl⟩⟩
    exact nat_quad_injective har
      (by simpa only [hahnJointEigenvalues_def, add_assoc] using congrFun h2 r)
  ext i
  cases hi : i.1 with
  | zero =>
    have herase : (univ : Finset (Fin n)).erase i = univ.filter fun k : Fin n ↦ i.1 < k.1 := by
      ext k; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff, hi]
      omega
    have hs1 := Finset.add_sum_erase univ m₁ (mem_univ i)
    have hs2 := Finset.add_sum_erase univ m₂ (mem_univ i)
    rw [herase] at hs1 hs2
    have ht := htail i
    omega
  | succ r =>
    let r₀ : Fin n := ⟨r, by omega⟩
    have hir₀ : i ∈ univ.filter fun k : Fin n ↦ r₀.1 < k.1 := by
      simp [r₀, hi]
    have herase : (univ.filter fun k : Fin n ↦ r₀.1 < k.1).erase i =
        univ.filter fun k : Fin n ↦ i.1 < k.1 := by
      ext k; simp only [r₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff, hi]
      omega
    have hs1 := Finset.add_sum_erase (univ.filter fun k : Fin n ↦ r₀.1 < k.1) m₁ hir₀
    have hs2 := Finset.add_sum_erase (univ.filter fun k : Fin n ↦ r₀.1 < k.1) m₂ hir₀
    rw [herase] at hs1 hs2
    have htr₀ := htail r₀
    have hti := htail i
    omega

end JointEigenvalues

/-! ### 3. Pairwise Weighted Orthogonality (`Theorem \ref{theo:main}`) -/

section Orthogonality

/-- **Main Theorem**: for `a_i > 0`, `b > 0`, and distinct multi-degrees
`m ≠ m'` in `simplexLattice n N`, the general multivariate Hahn polynomials
`multivariateHahnPoly a b N m` and `multivariateHahnPoly a b N m'` are orthogonal with respect to
`hahnWeightedInner a b N`. -/
theorem hahnWeightedInner_multivariateHahnPoly_eq_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) {N : ℕ} {m m' : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    hahnWeightedInner a b N (multivariateHahnPoly a b (N : ℝ) m)
      (multivariateHahnPoly a b (N : ℝ) m') = 0 := by
  have hspec : hahnJointEigenvalues a b m ≠ hahnJointEigenvalues a b m' :=
    (hahnJointEigenvalues_injective ha hb).ne hne
  by_cases hfst : (hahnJointEigenvalues a b m).1 ≠ (hahnJointEigenvalues a b m').1
  · exact hahnWeightedInner_eq_zero_of_symm_eigen a b N (hahnTotalDiffOp a b (N : ℝ))
      (hahnWeightedInner_hahnTotalDiffOp_symm a b N)
      (hahnTotalDiffOp_multivariateHahnPoly b ha hm)
      (hahnTotalDiffOp_multivariateHahnPoly b ha hm') hfst
  · push Not at hfst
    have hex :
        ∃ r : Fin n, (hahnJointEigenvalues a b m).2 r ≠ (hahnJointEigenvalues a b m').2 r := by
      by_contra hall; push Not at hall
      exact hspec (Prod.ext hfst (funext hall))
    obtain ⟨r, hr⟩ := hex
    have heig : ∀ u : Fin n → ℕ,
        hahnMinorDiffOp a r.1 (multivariateHahnPoly a b (N : ℝ) u) =
          ((hahnJointEigenvalues a b u).2 r) • multivariateHahnPoly a b (N : ℝ) u := fun u ↦ by
      simpa only [hahnJointEigenvalues_def, Nat.cast_sum] using
        hahnMinorDiffOp_multivariateHahnPoly a b (N : ℝ) u r.1
    exact hahnWeightedInner_eq_zero_of_symm_eigen a b N (hahnMinorDiffOp a r.1)
      (hahnWeightedInner_hahnMinorDiffOp_symm a b N r.1) (heig m) (heig m') hr

end Orthogonality

/-! ### 4. Witness Lattice Evaluation and Strict Positivity -/

section WitnessEvaluation

/-- Explicit evaluation of `multivariateHahnPoly a b N m` at the shifted degree point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`) via `\label{sPval}` and `H_{m_0}(0) = 1`. -/
theorem eval_multivariateHahnPoly_witness {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateHahnPoly a b N m) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        (-1 : ℝ) ^ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩) *
          ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).factorial : ℝ) *
          (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩)).eval
            (tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ)) := by
  change eval (fun r : Fin n ↦ (witnessCoords m r : ℝ)) (multivariateHahnPoly a b N m) = _
  rw [multivariateHahnPoly_def, map_mul, eval_hahnTypeTwoProd, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  have hcomp : (eval (fun r : Fin n ↦ (witnessCoords m r : ℝ))).comp
      (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ :=
    RingHom.ext fun r ↦ eval_C r
  rw [hcomp, Polynomial.eval₂_id, map_sub, eval_witnessCoords_totalCoordPoly, eval_C, sub_self,
    eval_zero_hahnPoly, mul_one]
  refine prod_bij
    (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
    (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
      mem_attach _ _, rfl⟩)
    fun j _ ↦ ?_
  have hj : (j.1 : ℕ) + 1 < n := (mem_filter.mp j.2).2.2
  rw [eval_witnessCoords_tailCoordPoly, sub_self]
  simp only [witnessCoords, hj, ↓reduceDIte]
  exact eval_hahnTypeTwoBivPoly_self_zero _ _ _

/-- Nonvanishing of `multivariateHahnPoly a b (N : ℝ) m` at the witness lattice point
`x₀(r) = m_{r+1}` (`0` at `r = n - 1`) for `a_i > 0`. -/
theorem eval_multivariateHahnPoly_witness_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ} (b : ℝ)
    {N : ℕ} (ha : ∀ i, 0 < a i) {m : Fin n → ℕ} (_hm : m ∈ simplexLattice n N) :
    eval (fun r : Fin n ↦
        ((if h : r.1 + 1 < n then m ⟨r.1 + 1, h⟩ else 0 : ℕ) : ℝ))
      (multivariateHahnPoly a b (N : ℝ) m) ≠ 0 := by
  rw [eval_multivariateHahnPoly_witness]
  refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hj : (j.1 : ℕ) + 1 < n := (mem_filter.mp j.2).2
  set d := m ⟨(j.1 : ℕ) + 1, hj⟩
  have hparam_pos : 0 < tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ) := by
    have hk₀ : (⟨(j.1 : ℕ) + 1, hj⟩ : Fin n) ∈ univ.filter fun r : Fin n ↦ j.1 < r := by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    have htp : 0 < tailParamSum a j.1 := by
      rw [tailParamSum_def]; exact sum_pos (fun r _ ↦ ha r) ⟨_, hk₀⟩
    have htd : 0 ≤ tailDegSum m (j.1 : ℕ) := by
      rw [tailDegSum_def]; exact sum_nonneg fun k _ ↦ Nat.cast_nonneg (m k)
    linarith
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero d (by norm_num)) (Nat.cast_ne_zero.mpr d.factorial_ne_zero))
    (ascPochhammer_pos d _ hparam_pos).ne'

/-- Strict positivity `(P_m, P_m) > 0` for `a_i > 0`, `b > 0`, and `m ∈ simplexLattice n N`. -/
theorem hahnWeightedInner_multivariateHahnPoly_self_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} {N : ℕ} (ha : ∀ i, 0 < a i) (hb : 0 < b) {m : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) :
    0 < hahnWeightedInner a b N (multivariateHahnPoly a b (N : ℝ) m)
      (multivariateHahnPoly a b (N : ℝ) m) := by
  rw [hahnWeightedInner_def]
  let x₀ : SimplexLattice n N := ⟨witnessCoords m, witnessCoords_mem_simplexLattice hm⟩
  have hnonneg : ∀ x ∈ (univ : Finset (SimplexLattice n N)),
      0 ≤ eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
        eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
        hypergeomMultinomialWeight a b N x := fun x _ ↦
    mul_nonneg (mul_self_nonneg _) (hypergeomMultinomialWeight_pos ha hb x).le
  have hne := eval_multivariateHahnPoly_witness_ne_zero (a := a) b ha hm
  have hpos : 0 < eval (fun r ↦ (x₀.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
      eval (fun r ↦ (x₀.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
      hypergeomMultinomialWeight a b N x₀ :=
    mul_pos (mul_self_pos.mpr hne) (hypergeomMultinomialWeight_pos ha hb x₀)
  exact lt_of_lt_of_le hpos (single_le_sum hnonneg (mem_univ x₀))

end WitnessEvaluation

/-! ### 5. Completeness on `restrictTotalDegree` and `EuclideanSpace` -/

section Completeness

/-- Linear independence over `ℝ` of the family `{multivariateHahnPoly a b N m | m ∈ X}` in
`MvPolynomial (Fin n) ℝ` for `a_i > 0` and `b > 0`. -/
theorem linearIndependent_multivariateHahnPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ} {b : ℝ}
    (N : ℕ) (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    LinearIndependent ℝ fun m : SimplexLattice n N ↦ multivariateHahnPoly a b (N : ℝ) m.1 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m₀
  have h0 : hahnWeightedInner a b N
      (∑ m : SimplexLattice n N, g m • multivariateHahnPoly a b (N : ℝ) m.1)
      (multivariateHahnPoly a b (N : ℝ) m₀.1) = 0 := by
    rw [hg, hahnWeightedInner_zero_left]
  rw [hahnWeightedInner_sum_left] at h0
  simp_rw [hahnWeightedInner_smul_left] at h0
  rw [sum_eq_single m₀] at h0
  · exact (mul_eq_zero.mp h0).resolve_right
      (hahnWeightedInner_multivariateHahnPoly_self_pos ha hb m₀.2).ne'
  · intro m _ hne
    have hm_ne : m.1 ≠ m₀.1 := fun h ↦ hne (Subtype.ext h)
    rw [hahnWeightedInner_multivariateHahnPoly_eq_zero ha hb m.2 m₀.2 hm_ne, mul_zero]
  · intro hm₀; exact absurd (mem_univ m₀) hm₀

/-- **Main Theorem (`Theorem \ref{theo:main}`, completeness)**: the multivariate Hahn polynomials
`multivariateHahnPoly a b N m` (`m ∈ simplexLattice n N`) span `restrictTotalDegree (Fin n) ℝ N`. -/
theorem span_multivariateHahnPoly_eq_restrictTotalDegree {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} (N : ℕ) (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    Submodule.span ℝ
        (Set.range fun m : SimplexLattice n N ↦ multivariateHahnPoly a b (N : ℝ) m.1) =
      restrictTotalDegree (Fin n) ℝ N := by
  have hle :
      Submodule.span ℝ
          (Set.range fun m : SimplexLattice n N ↦ multivariateHahnPoly a b (N : ℝ) m.1) ≤
        restrictTotalDegree (Fin n) ℝ N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact multivariateHahnPoly_mem_restrictTotalDegree a b (N : ℝ) m.2
  have hfg : (restrictTotalDegree (Fin n) ℝ N).FG := by
    refine ⟨(simplexLattice n N).image fun m : Fin n → ℕ ↦ ∏ i : Fin n, X i ^ m i, ?_⟩
    rw [Finset.coe_image, restrictTotalDegree_eq_span_monomial]
    congr 1; ext p; simp [eq_comm]
  have hfd : FiniteDimensional ℝ (restrictTotalDegree (Fin n) ℝ N) :=
    Module.Finite.iff_fg.mpr hfg
  have hfin :
      Module.finrank ℝ
          (Submodule.span ℝ
            (Set.range fun m : SimplexLattice n N ↦ multivariateHahnPoly a b (N : ℝ) m.1)) =
        Module.finrank ℝ (restrictTotalDegree (Fin n) ℝ N) := by
    rw [finrank_span_eq_card (linearIndependent_multivariateHahnPoly N ha hb),
      finrank_restrictTotalDegree_eq_card_simplexLattice]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- The normalized eigenvector `ψ_m(x) = P_m(x) φ₀(x)` in
`EuclideanSpace ℝ (SimplexLattice n N)`. -/
noncomputable def hahnMultivariateEigenvector {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b : ℝ)
    (N : ℕ) (m : Fin n → ℕ) : EuclideanSpace ℝ (SimplexLattice n N) :=
  WithLp.toLp 2 fun x : SimplexLattice n N ↦
    eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
      hahnMultivariateGroundState a b N x

theorem hahnMultivariateEigenvector_def {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b : ℝ)
    (N : ℕ) (m : Fin n → ℕ) :
    hahnMultivariateEigenvector a b N m =
      WithLp.toLp 2 fun x : SimplexLattice n N ↦
        eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
          hahnMultivariateGroundState a b N x := rfl

@[simp, grind =]
theorem hahnMultivariateEigenvector_apply {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b : ℝ)
    (N : ℕ) (m : Fin n → ℕ) (x : SimplexLattice n N) :
    hahnMultivariateEigenvector a b N m x =
      eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
        hahnMultivariateGroundState a b N x := rfl

/-- Eigenvalue equation `H_T (P_m φ₀) = |m|(|m| + |a| + b - 1) (P_m φ₀)` for the symmetric
operator `hahnSymTotalOp` (`Theorem \ref{theo:HT}`). -/
theorem hahnSymTotalOp_hahnMultivariateEigenvector {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} {N : ℕ} (ha : ∀ i, 0 < a i) (hb : 0 < b) {m : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) :
    hahnSymTotalOp a b N (hahnMultivariateEigenvector a b N m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) *
          (((∑ i : Fin n, m i : ℕ) : ℝ) + ∑ i : Fin n, a i + b - 1)) •
        hahnMultivariateEigenvector a b N m := by
  rw [hahnMultivariateEigenvector_def, hahnSymTotalOp_mul_groundState N ha hb,
    hahnTotalDiffOp_multivariateHahnPoly b ha hm]
  ext x
  simp only [PiLp.smul_apply, smul_eq_mul, Algebra.smul_def, algebraMap_eq, eval_mul, eval_C]
  ring

/-- Equality between the Euclidean inner product `⟪P_m φ₀, P_{m'} φ₀⟫` and the weighted polynomial
inner product `(P_m, P_{m'})`. -/
theorem inner_hahnMultivariateEigenvector_eq_hahnWeightedInner {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} {b : ℝ} {N : ℕ} (ha : ∀ i, 0 < a i) (hb : 0 < b)
    (m m' : Fin n → ℕ) :
    inner ℝ (hahnMultivariateEigenvector a b N m) (hahnMultivariateEigenvector a b N m') =
      hahnWeightedInner a b N (multivariateHahnPoly a b (N : ℝ) m)
        (multivariateHahnPoly a b (N : ℝ) m') := by
  simp only [PiLp.inner_apply, hahnMultivariateEigenvector_apply,
    hahnMultivariateGroundState_apply, RCLike.inner_apply, conj_trivial, hahnWeightedInner_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hsq : Real.sqrt (hypergeomMultinomialWeight a b N x) *
      Real.sqrt (hypergeomMultinomialWeight a b N x) = hypergeomMultinomialWeight a b N x :=
    Real.mul_self_sqrt (hypergeomMultinomialWeight_pos ha hb x).le
  linear_combination
    eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m) *
      eval (fun r ↦ (x.1 r : ℝ)) (multivariateHahnPoly a b (N : ℝ) m') * hsq

/-- Mutual orthogonality `⟪P_m φ₀, P_{m'} φ₀⟫ = 0` for `m ≠ m'` in `simplexLattice n N`. -/
theorem inner_hahnMultivariateEigenvector_eq_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) {N : ℕ} {m m' : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    inner ℝ (hahnMultivariateEigenvector a b N m)
      (hahnMultivariateEigenvector a b N m') = 0 := by
  rw [inner_hahnMultivariateEigenvector_eq_hahnWeightedInner ha hb]
  exact hahnWeightedInner_multivariateHahnPoly_eq_zero ha hb hm hm' hne

/-- Nonvanishing `P_m φ₀ ≠ 0` in `EuclideanSpace ℝ (SimplexLattice n N)` for
`m ∈ simplexLattice n N`. -/
theorem hahnMultivariateEigenvector_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) {N : ℕ} {m : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) :
    hahnMultivariateEigenvector a b N m ≠ 0 := by
  intro h0
  have hpos : 0 < inner ℝ (hahnMultivariateEigenvector a b N m)
      (hahnMultivariateEigenvector a b N m) := by
    rw [inner_hahnMultivariateEigenvector_eq_hahnWeightedInner ha hb]
    exact hahnWeightedInner_multivariateHahnPoly_self_pos ha hb hm
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem `theo:HT` (eigenbasis completeness)**: `{P_m φ₀ | m ∈ simplexLattice n N}` spans
all of `EuclideanSpace ℝ (SimplexLattice n N)`. -/
theorem span_hahnMultivariateEigenvector_eq_top {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    {b : ℝ} (N : ℕ) (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    Submodule.span ℝ (Set.range fun m : SimplexLattice n N ↦
      hahnMultivariateEigenvector a b N m.1) = ⊤ := by
  have hli : LinearIndependent ℝ fun m : SimplexLattice n N ↦
      hahnMultivariateEigenvector a b N m.1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg m₀
    have h0 : inner ℝ
        (∑ m : SimplexLattice n N, g m • hahnMultivariateEigenvector a b N m.1)
        (hahnMultivariateEigenvector a b N m₀.1) = 0 := by
      rw [hg, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [inner_smul_left, RCLike.conj_to_real] at h0
    rw [sum_eq_single m₀] at h0
    · have hpos : 0 < inner ℝ (hahnMultivariateEigenvector a b N m₀.1)
          (hahnMultivariateEigenvector a b N m₀.1) := by
        rw [inner_hahnMultivariateEigenvector_eq_hahnWeightedInner ha hb]
        exact hahnWeightedInner_multivariateHahnPoly_self_pos ha hb m₀.2
      exact (mul_eq_zero.mp h0).resolve_right hpos.ne'
    · intro m _ hne
      have hm_ne : m.1 ≠ m₀.1 := fun h ↦ hne (Subtype.ext h)
      rw [inner_hahnMultivariateEigenvector_eq_zero ha hb m.2 m₀.2 hm_ne, mul_zero]
    · intro hm₀; exact absurd (mem_univ m₀) hm₀
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, finrank_euclideanSpace]

end Completeness

end Papers.arxiv_2305_09170
