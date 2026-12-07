module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2306_00216.MultiIndexOrder

import Mathlib.Tactic

/-!
# Multivariate Monomial Basis, Iterated Partial Derivatives, and Triangular Polynomials

This module formalizes the polynomial calculus from Sections 2 and 3 of Dimitri Jordan Kenne,
*A new estimate of the transfinite diameter of Bernstein sets* (`arXiv:2306.00216`):

- The graded-lexicographic monomial basis $e_j(z) = z^{\alpha(j)}$ (`basisMonomial`) in
  `MvPolynomial (Fin n) ℂ`, its evaluation `Fin.tupleMonomial z (gradedLexIndex hn j)`, and
  its first-order partial derivative formula $\partial e_j / \partial z_m = \alpha_m(j)
  z^{\partial_m \alpha(j)}$.
- Action of the canonical iterated multi-index partial differential operator
  `MvPolynomial.multiPDeriv` (`PaperLib.Analysis.Complex.HalfPlaneStability.Preservers`),
  $D^\beta = \prod_{i} (\partial / \partial z_i)^{\beta_i}$, proving $D^\beta(z^\beta) = \beta!$
  and $D^\beta(z^\gamma) = 0$ for $\gamma \prec \beta$.
- The triangular polynomial class $\mathcal{P}^i = \{e_i + \sum_{0 \le j < i} c_j e_j\}$
  (`IsLeadingMonomialPoly`), its total-degree membership in `MvPolynomial.restrictTotalDegree`,
  its diagonal derivative $D^{\alpha(i)} P = \alpha(i)!$, and its partial-derivative reduction
  $\partial P_k / \partial z_m = \alpha_m(k) Q_{k_0}$ with $Q_{k_0} \in \mathcal{P}^{k_0}$.

## Main declarations

- `Papers.arxiv_2306_00216.basisMonomial`,
  `Papers.arxiv_2306_00216.eval_basisMonomial`,
  `Papers.arxiv_2306_00216.basisMonomial_mem_restrictTotalDegree`,
  `Papers.arxiv_2306_00216.pderiv_basisMonomial`.
- `Papers.arxiv_2306_00216.multiPDeriv_eq_comp_pderiv_of_pos`,
  `Papers.arxiv_2306_00216.multiPDeriv_monomial_self`,
  `Papers.arxiv_2306_00216.multiPDeriv_monomial_eq_zero_of_gradedLexLt`.
- `Papers.arxiv_2306_00216.IsLeadingMonomialPoly`,
  `Papers.arxiv_2306_00216.multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly`,
  `Papers.arxiv_2306_00216.exists_pderiv_eq_mul_isLeadingMonomialPoly`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib MvPolynomial

section MonomialBasis

private lemma finsupp_sum_id_symm {n : ℕ} (β : Fin n → ℕ) :
    ((Finsupp.addEquivFunOnFinite.symm β).sum fun _ ↦ id) = Fin.multiDegree β := by
  rw [Fin.multiDegree_def]
  exact Finsupp.equivFunOnFinite_symm_sum β

private lemma finsupp_addEquivFunOnFinite_symm_sub_single_of_pos {n : ℕ} {i : Fin n}
    {β : Fin n → ℕ} (h : 1 ≤ β i) :
    Finsupp.addEquivFunOnFinite.symm β - Finsupp.single i 1 =
      Finsupp.addEquivFunOnFinite.symm (multiIndexDeriv i β) := by
  ext j
  rw [Finsupp.tsub_apply]
  change β j - Finsupp.single i 1 j = multiIndexDeriv i β j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, multiIndexDeriv_apply_of_ne h hji]

/-- The $j$-th graded-lexicographic basis monomial $e_j(z) = z^{\alpha(j)}$ in
`MvPolynomial (Fin n) ℂ` (Section 2 of `arXiv:2306.00216`). -/
noncomputable def basisMonomial {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : MvPolynomial (Fin n) ℂ :=
  monomial (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn j)) 1

lemma basisMonomial_def {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    basisMonomial hn j =
      monomial (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn j)) 1 :=
  rfl

@[simp]
lemma basisMonomial_zero {n : ℕ} (hn : 1 ≤ n) : basisMonomial hn 0 = 1 := by
  simp [basisMonomial_def, monomial_zero']

/-- Evaluation of $e_j$ at $z \in \mathbb{C}^n$ equals
$z^{\alpha(j)} = \prod_i z_i^{\alpha_i(j)}$. -/
@[simp]
lemma eval_basisMonomial {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (z : Fin n → ℂ) :
    eval z (basisMonomial hn j) = Fin.tupleMonomial z (gradedLexIndex hn j) := by
  rw [basisMonomial_def, eval_monomial, one_mul, Fin.tupleMonomial_def]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

lemma basisMonomial_mem_restrictTotalDegree {n d j : ℕ} (hn : 1 ≤ n)
    (hj : j < polySpaceDim n d) :
    basisMonomial hn j ∈ restrictTotalDegree (Fin n) ℂ d := by
  rw [mem_restrictTotalDegree, basisMonomial_def]
  refine le_trans (totalDegree_monomial_le _ _) ?_
  rw [finsupp_sum_id_symm]
  exact (multiDegree_gradedLexIndex_le_iff hn d j).2 hj

/-- First-order partial derivative formula $\partial e_j / \partial z_m = \alpha_m(j)
z^{\partial_m \alpha(j)}$ (Section 2 of `arXiv:2306.00216`). -/
lemma pderiv_basisMonomial {n : ℕ} (hn : 1 ≤ n) (m : Fin n) (j : ℕ) :
    pderiv m (basisMonomial hn j) =
      C (gradedLexIndex hn j m : ℂ) *
        monomial
          (Finsupp.addEquivFunOnFinite.symm (multiIndexDeriv m (gradedLexIndex hn j))) 1 := by
  rw [basisMonomial_def, pderiv_monomial, one_mul]
  change monomial (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn j) - Finsupp.single m 1)
      (gradedLexIndex hn j m : ℂ) = _
  by_cases hm : gradedLexIndex hn j m = 0
  · simp [hm]
  · have hmpos : 1 ≤ gradedLexIndex hn j m := Nat.pos_of_ne_zero hm
    rw [finsupp_addEquivFunOnFinite_symm_sub_single_of_pos hmpos, C_mul_monomial, mul_one]

end MonomialBasis

section MultiPDeriv

/-- Factoring out one differentiation along coordinate `i` when `1 ≤ β i`. -/
lemma multiPDeriv_eq_comp_pderiv_of_pos {n : ℕ} {i : Fin n} {β : Fin n → ℕ}
    (h : 1 ≤ β i) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm β) P =
      MvPolynomial.multiPDeriv
        (Finsupp.addEquivFunOnFinite.symm (multiIndexDeriv i β)) (pderiv i P) := by
  have hsplit :
      Finsupp.addEquivFunOnFinite.symm β =
        Finsupp.addEquivFunOnFinite.symm (multiIndexDeriv i β) + Finsupp.single i 1 := by
    ext j
    rw [Finsupp.add_apply]
    change β j = multiIndexDeriv i β j + Finsupp.single i 1 j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [hji, multiIndexDeriv_apply_of_ne h hji]
  conv_lhs => rw [hsplit]
  rw [MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_single_one]

/-- Diagonal action $D^\beta(z^\beta) = \beta!$ (Proof of Theorem 1 in `arXiv:2306.00216`). -/
theorem multiPDeriv_monomial_self {n : ℕ} (β : Fin n → ℕ) :
    MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm β)
        (monomial (Finsupp.addEquivFunOnFinite.symm β) (1 : ℂ)) =
      C (Fin.multiFactorial β : ℂ) := by
  rw [MvPolynomial.multiPDeriv_monomial, tsub_self, ← C_apply]
  congr 1
  have hprod :
      ((Finsupp.addEquivFunOnFinite.symm β).prod fun i k ↦
          ((Finsupp.addEquivFunOnFinite.symm β) i).descFactorial k) =
        Fin.multiFactorial β := by
    calc
      ((Finsupp.addEquivFunOnFinite.symm β).prod fun i k ↦
          ((Finsupp.addEquivFunOnFinite.symm β) i).descFactorial k)
          = (Finsupp.addEquivFunOnFinite.symm β).prod fun _ k ↦ k.factorial :=
        Finsupp.prod_congr fun _ _ ↦ Nat.descFactorial_self _
      _ = ∏ i : Fin n, ((Finsupp.addEquivFunOnFinite.symm β) i).factorial :=
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ ↦ Nat.factorial_zero
      _ = Fin.multiFactorial β := rfl
  rw [hprod, nsmul_eq_mul, mul_one]

/-- Sub-diagonal annihilation $D^\beta(z^\gamma) = 0$ whenever $\gamma \prec \beta$. -/
theorem multiPDeriv_monomial_eq_zero_of_gradedLexLt {n : ℕ} {β γ : Fin n → ℕ}
    (hlt : Fin.gradedLexLt γ β) :
    MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm β)
        (monomial (Finsupp.addEquivFunOnFinite.symm γ) (1 : ℂ)) =
      0 := by
  rw [MvPolynomial.multiPDeriv_monomial]
  have hex : ∃ i : Fin n, γ i < β i := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ i : Fin n, β i ≤ ∑ i : Fin n, γ i :=
      Finset.sum_le_sum fun i _ ↦ hall i
    have hdeg_le : Fin.multiDegree γ ≤ Fin.multiDegree β := multiDegree_le_of_gradedLexLt hlt
    have hsum_eq : ∑ i : Fin n, β i = ∑ i : Fin n, γ i := le_antisymm hsum_le hdeg_le
    have hβγ : β = γ :=
      funext fun i ↦
        (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hall j)).1 hsum_eq i (Finset.mem_univ i)
    subst hβγ
    exact Fin.gradedLexLt_irrefl _ hlt
  obtain ⟨i, hi⟩ := hex
  have hisupp : i ∈ (Finsupp.addEquivFunOnFinite.symm β).support := by
    rw [Finsupp.mem_support_iff]
    change β i ≠ 0
    omega
  have hzero :
      ((Finsupp.addEquivFunOnFinite.symm β).prod fun j k ↦
          ((Finsupp.addEquivFunOnFinite.symm γ) j).descFactorial k) = 0 := by
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hisupp ?_
    change (γ i).descFactorial (β i) = 0
    exact Nat.descFactorial_eq_zero_iff_lt.2 hi
  rw [hzero, zero_smul, monomial_zero]

end MultiPDeriv

section TriangularClass

/-- The class
$\mathcal{P}^i = \{P_i(z) = e_i(z) + \sum_{0 \le j < i} c_j e_j(z) : c_j \in \mathbb{C}\}$
of polynomials with leading graded-lexicographic monomial $e_i$
(Section 3 of `arXiv:2306.00216`). -/
def IsLeadingMonomialPoly {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ c : ℕ → ℂ, P = basisMonomial hn i + ∑ j ∈ Finset.range i, C (c j) * basisMonomial hn j

lemma isLeadingMonomialPoly_def {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    IsLeadingMonomialPoly hn i P ↔
      ∃ c : ℕ → ℂ, P = basisMonomial hn i + ∑ j ∈ Finset.range i, C (c j) * basisMonomial hn j :=
  Iff.rfl

@[simp]
lemma isLeadingMonomialPoly_zero_iff {n : ℕ} (hn : 1 ≤ n) (P : MvPolynomial (Fin n) ℂ) :
    IsLeadingMonomialPoly hn 0 P ↔ P = 1 := by
  simp [IsLeadingMonomialPoly]

/-- Every $P \in \mathcal{P}^i$ has total degree at most $|\alpha(i)|$. -/
lemma mem_restrictTotalDegree_of_isLeadingMonomialPoly {n i : ℕ} {hn : 1 ≤ n}
    {P : MvPolynomial (Fin n) ℂ} (hP : IsLeadingMonomialPoly hn i P) :
    P ∈ restrictTotalDegree (Fin n) ℂ (Fin.multiDegree (gradedLexIndex hn i)) := by
  rcases hP with ⟨c, rfl⟩
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj ↦ ?_)
  · rw [mem_restrictTotalDegree, basisMonomial_def]
    refine le_trans (totalDegree_monomial_le _ _) ?_
    rw [finsupp_sum_id_symm]
  · rw [Finset.mem_range] at hj
    rw [mem_restrictTotalDegree, ← smul_eq_C_mul]
    refine le_trans (totalDegree_smul_le _ _) (le_trans (totalDegree_monomial_le _ _) ?_)
    rw [finsupp_sum_id_symm]
    exact multiDegree_le_of_gradedLexLt ((gradedLexIndex_lt_iff hn).1 hj)

/-- For every $P \in \mathcal{P}^i$, $D^{\alpha(i)} P = \alpha(i)!$
(Proof of Theorem 1 in `arXiv:2306.00216`). -/
theorem multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly {n i : ℕ} {hn : 1 ≤ n}
    {P : MvPolynomial (Fin n) ℂ} (hP : IsLeadingMonomialPoly hn i P) :
    MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P =
      C (Fin.multiFactorial (gradedLexIndex hn i) : ℂ) := by
  rcases hP with ⟨c, rfl⟩
  rw [map_add, map_sum, basisMonomial_def, multiPDeriv_monomial_self]
  have hzero :
      ∑ j ∈ Finset.range i,
        MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i))
          (C (c j) * basisMonomial hn j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← smul_eq_C_mul, map_smul, basisMonomial_def,
      multiPDeriv_monomial_eq_zero_of_gradedLexLt ((gradedLexIndex_lt_iff hn).1 hj), smul_zero]
  rw [hzero, add_zero]

/-- Partial-derivative reduction on $\mathcal{P}^k$ (Section 3, eq. (9) of `arXiv:2306.00216`):
for $k \ge 1$ and $\alpha_m(k) \ge 1$, letting $k_0 = \mathrm{rank}(\partial_m \alpha(k)) < k$,
there exists $Q \in \mathcal{P}^{k_0}$ such that
$\partial P_k / \partial z_m = \alpha_m(k) Q$. -/
theorem exists_pderiv_eq_mul_isLeadingMonomialPoly {n k : ℕ} {hn : 1 ≤ n}
    {P : MvPolynomial (Fin n) ℂ} (hP : IsLeadingMonomialPoly hn k P) {m : Fin n}
    (hm : 1 ≤ gradedLexIndex hn k m) :
    let k₀ := gradedLexRank (multiIndexDeriv m (gradedLexIndex hn k))
    k₀ < k ∧ gradedLexIndex hn k₀ = multiIndexDeriv m (gradedLexIndex hn k) ∧
      ∃ Q : MvPolynomial (Fin n) ℂ, IsLeadingMonomialPoly hn k₀ Q ∧
        pderiv m P = C (gradedLexIndex hn k m : ℂ) * Q := by
  intro k₀
  have hk₀_eq : gradedLexIndex hn k₀ = multiIndexDeriv m (gradedLexIndex hn k) :=
    gradedLexIndex_gradedLexRank hn _
  have hk₀_lt : k₀ < k := by
    rw [gradedLexIndex_lt_iff hn, hk₀_eq]
    exact multiIndexDeriv_gradedLexLt_of_pos hm
  refine ⟨hk₀_lt, hk₀_eq, ?_⟩
  rcases hP with ⟨c, rfl⟩
  classical
  have hαm_ne : (gradedLexIndex hn k m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by omega)
  let b : ℕ → ℂ := fun j ↦
    if gradedLexIndex hn j m = 0 then 0 else c j * (gradedLexIndex hn j m : ℂ)
  let r : ℕ → ℕ := fun j ↦ gradedLexRank (multiIndexDeriv m (gradedLexIndex hn j))
  let c' : ℕ → ℂ := fun j' ↦
    (∑ j ∈ (Finset.range k).filter (fun j ↦ gradedLexIndex hn j m ≠ 0 ∧ r j = j'), b j) /
      (gradedLexIndex hn k m : ℂ)
  refine ⟨basisMonomial hn k₀ + ∑ j' ∈ Finset.range k₀, C (c' j') * basisMonomial hn j',
    ⟨c', rfl⟩, ?_⟩
  rw [map_add, map_sum, pderiv_basisMonomial hn m k]
  conv_rhs => rw [basisMonomial_def, hk₀_eq]
  have hsum_step :
      ∑ j ∈ Finset.range k, pderiv m (C (c j) * basisMonomial hn j) =
        ∑ j ∈ (Finset.range k).filter (fun j ↦ gradedLexIndex hn j m ≠ 0),
          C (b j) * basisMonomial hn (r j) := by
    have hterm :
        ∀ j ∈ Finset.range k,
          pderiv m (C (c j) * basisMonomial hn j) =
            if gradedLexIndex hn j m ≠ 0 then C (b j) * basisMonomial hn (r j) else 0 := by
      intro j _
      rw [pderiv_C_mul, pderiv_basisMonomial]
      by_cases hjm : gradedLexIndex hn j m = 0
      · simp [hjm]
      · simp only [hjm, ne_eq, not_false_eq_true, ↓reduceIte, b, r, basisMonomial_def,
          gradedLexIndex_gradedLexRank, ← mul_assoc, ← map_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  rw [hsum_step]
  have hfiber :
      ∑ j ∈ (Finset.range k).filter (fun j ↦ gradedLexIndex hn j m ≠ 0),
        C (b j) * basisMonomial hn (r j) =
      ∑ j' ∈ Finset.range k₀,
        (∑ j ∈ (Finset.range k).filter (fun j ↦ gradedLexIndex hn j m ≠ 0 ∧ r j = j'),
          C (b j)) * basisMonomial hn j' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.range k₀)]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr ?_ fun j hj ↦ ?_
      · ext j
        simp only [Finset.mem_filter]
        tauto
      · simp only [Finset.mem_filter] at hj
        rw [hj.2.2]
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      have hlt_j : Fin.gradedLexLt (gradedLexIndex hn j) (gradedLexIndex hn k) :=
        (gradedLexIndex_lt_iff hn).1 hj.1
      rcases gradedLexLt_multiIndexDeriv_or_eq_zero hlt_j hm with hlt' | ⟨_, hk_zero⟩
      · have hrank_lt : r j < k₀ := gradedLexRank_lt_of_lt hlt'
        exact hrank_lt
      · exfalso
        have hdegk : Fin.multiDegree (gradedLexIndex hn k) = 1 := by
          have := multiDegree_multiIndexDeriv_of_pos hm
          rw [hk_zero, Fin.multiDegree_zero] at this
          omega
        have hdegj_le := multiDegree_le_of_gradedLexLt hlt_j
        have hdegj_ge : 1 ≤ Fin.multiDegree (gradedLexIndex hn j) := by
          calc
            1 ≤ gradedLexIndex hn j m := Nat.pos_of_ne_zero hj.2
            _ ≤ ∑ l : Fin n, gradedLexIndex hn j l :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
            _ = Fin.multiDegree (gradedLexIndex hn j) := rfl
        have hdegj : Fin.multiDegree (gradedLexIndex hn j) = 1 := by omega
        have hj_eq : gradedLexIndex hn j = Pi.single m 1 := by
          ext l
          by_cases hlm : l = m
          · subst hlm
            have hle : gradedLexIndex hn j l ≤ Fin.multiDegree (gradedLexIndex hn j) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
            simp; omega
          · simp only [Pi.single_apply, hlm, ↓reduceIte]
            by_contra hlne
            have hsum : gradedLexIndex hn j m + gradedLexIndex hn j l ≤
                Fin.multiDegree (gradedLexIndex hn j) :=
              Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ m) (Finset.mem_univ l) (Ne.symm hlm)
            omega
        have hk_eq : gradedLexIndex hn k = Pi.single m 1 := by
          ext l
          by_cases hlm : l = m
          · subst hlm
            have hle : gradedLexIndex hn k l ≤ Fin.multiDegree (gradedLexIndex hn k) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
            simp; omega
          · simp only [Pi.single_apply, hlm, ↓reduceIte]
            by_contra hlne
            have hsum : gradedLexIndex hn k m + gradedLexIndex hn k l ≤
                Fin.multiDegree (gradedLexIndex hn k) :=
              Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ m) (Finset.mem_univ l) (Ne.symm hlm)
            omega
        have hjk : j = k := gradedLexIndex_injective hn (hj_eq.trans hk_eq.symm)
        omega
  rw [hfiber, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  dsimp only [c']
  rw [← map_sum C, ← mul_assoc, ← map_mul C, mul_div_cancel₀ _ hαm_ne]

end TriangularClass

end Papers.arxiv_2306_00216
