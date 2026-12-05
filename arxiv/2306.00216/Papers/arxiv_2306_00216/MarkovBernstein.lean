module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial
public import Papers.arxiv_2306_00216.PolynomialCalculus

import Mathlib.Tactic

/-!
# Markov and Bernstein Sets and Multi-Index Derivative Estimates

This module formalizes the Markov and Bernstein inequalities and general-set derivative estimates
from Sections 1 and 3 of Dimitri Jordan Kenne, *A new estimate of the transfinite diameter of
Bernstein sets* (`arXiv:2306.00216`):

- The uniform supremum norm `supNormOn K P` ($\max_{z \in K} |P(z)|$) on compact nonempty sets
  `K : Set (Fin n → ℂ)`.
- The Markov set predicate `IsMarkovSet K M r` (`\eqref{equ1}`) and the Bernstein set predicate
  `IsBernsteinSet K M` ($r = 1$).
- **Lemma 3.1 (`\label{lem1}`, `\eqref{equ2}`)** (`IsMarkovSet.supNormOn_multiPDeriv_le`):
  $\max_{z \in K} |D^{\alpha(i)} P_i(z)| \le M^{|\alpha(i)|} (|\alpha(i)|!)^r$ times
  $\max_{z \in K} |P_i(z)|$ for all $P_i \in \mathcal{P}^i$.
- **Remark 2** (`IsMarkovSet.supNormOn_multiPDeriv_le_of_sum_le`): extension of Lemma 3.1 to
  arbitrary polynomials $P(z) = \sum_{j=0}^i c_j e_j(z)$ with $c_j \in \mathbb{C}$.

The product-set derivative estimate (Lemma 3.2) and product equivalences
(Remark 3) reside in `Papers.arxiv_2306_00216.MarkovProductBound`.

## Main declarations

- `Papers.arxiv_2306_00216.supNormOn`,
  `Papers.arxiv_2306_00216.IsMarkovSet`,
  `Papers.arxiv_2306_00216.IsBernsteinSet`.
- `Papers.arxiv_2306_00216.IsMarkovSet.supNormOn_multiPDeriv_le`,
  `Papers.arxiv_2306_00216.IsMarkovSet.supNormOn_multiPDeriv_le_of_sum_le`.

## Source correspondence

- `main.tex` (`\label{equ1}`, Remark 2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib MvPolynomial

section SupNorm

private lemma continuous_finset_prod_apply_pow {n : ℕ} {ι : Type*} (S : Finset ι)
    (idx : ι → Fin n) (exp : ι → ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ ∏ i ∈ S, z (idx i) ^ exp i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hstep :
        (fun z : Fin n → ℂ ↦ ∏ i ∈ insert a S, z (idx i) ^ exp i) =
          fun z : Fin n → ℂ ↦ z (idx a) ^ exp a * ∏ i ∈ S, z (idx i) ^ exp i := by
      ext z
      exact Finset.prod_insert ha
    rw [hstep]
    exact ((continuous_apply (idx a)).pow (exp a)).mul ih

/-- Continuity of multivariate polynomial evaluation `z ↦ MvPolynomial.eval z P` on `Fin n → ℂ`. -/
lemma continuous_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ eval z P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : Fin n → ℂ ↦ eval z (p + q)) = fun z ↦ eval z p + eval z q := by
      ext z; exact eval_add
    rw [heq]
    exact hp.add hq
  | monomial s a =>
    have heq :
        (fun z : Fin n → ℂ ↦ eval z (monomial s a)) =
          fun z ↦ a * ∏ i ∈ s.support, z i ^ s i := by
      ext z; simp [eval_monomial, Finsupp.prod]
    rw [heq]
    exact continuous_const.mul (continuous_finset_prod_apply_pow s.support id s)

/-- Continuity of `z ↦ ‖eval z P‖` on `Fin n → ℂ`. -/
lemma continuous_norm_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ ‖eval z P‖) :=
  (continuous_eval_mvPolynomial P).norm

/-- The uniform supremum norm $\max_{z \in K} |P(z)|$ of a multivariate polynomial `P` on
`K : Set (Fin n → ℂ)`. -/
noncomputable def supNormOn {n : ℕ} (K : Set (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) : ℝ :=
  sSup ((fun z ↦ ‖eval z P‖) '' K)

lemma supNormOn_def {n : ℕ} (K : Set (Fin n → ℂ)) (P : MvPolynomial (Fin n) ℂ) :
    supNormOn K P = sSup ((fun z ↦ ‖eval z P‖) '' K) :=
  rfl

lemma bddAbove_norm_eval_image {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (P : MvPolynomial (Fin n) ℂ) :
    BddAbove ((fun z ↦ ‖eval z P‖) '' K) :=
  (hK.image (continuous_norm_eval_mvPolynomial P)).bddAbove

lemma norm_eval_le_supNormOn {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    {z : Fin n → ℂ} (hz : z ∈ K) (P : MvPolynomial (Fin n) ℂ) :
    ‖eval z P‖ ≤ supNormOn K P :=
  le_csSup (bddAbove_norm_eval_image hK P) ⟨z, hz, rfl⟩

lemma exists_norm_eval_eq_supNormOn {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hne : K.Nonempty) (P : MvPolynomial (Fin n) ℂ) :
    ∃ z ∈ K, ‖eval z P‖ = supNormOn K P := by
  have hcomp : IsCompact ((fun z ↦ ‖eval z P‖) '' K) :=
    hK.image (continuous_norm_eval_mvPolynomial P)
  have hmem : supNormOn K P ∈ (fun z ↦ ‖eval z P‖) '' K :=
    hcomp.sSup_mem (hne.image _)
  rcases hmem with ⟨z, hz, hzeq⟩
  exact ⟨z, hz, hzeq⟩

lemma supNormOn_nonneg {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hne : K.Nonempty) (P : MvPolynomial (Fin n) ℂ) :
    0 ≤ supNormOn K P := by
  rcases hne with ⟨z₀, hz₀⟩
  exact le_trans (norm_nonneg _) (norm_eval_le_supNormOn hK hz₀ P)

lemma supNormOn_le_iff {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hne : K.Nonempty) (P : MvPolynomial (Fin n) ℂ) {C : ℝ} :
    supNormOn K P ≤ C ↔ ∀ z ∈ K, ‖eval z P‖ ≤ C := by
  constructor
  · intro h z hz
    exact le_trans (norm_eval_le_supNormOn hK hz P) h
  · intro h
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

@[simp]
lemma supNormOn_zero {n : ℕ} {K : Set (Fin n → ℂ)} (hne : K.Nonempty) :
    supNormOn K (0 : MvPolynomial (Fin n) ℂ) = 0 := by
  have himg : ((fun z : Fin n → ℂ ↦ ‖eval z (0 : MvPolynomial (Fin n) ℂ)‖) '' K) = {0} := by
    ext x
    simp only [map_zero, norm_zero, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases hne with ⟨z₀, hz₀⟩; exact ⟨z₀, hz₀, rfl⟩
  rw [supNormOn_def, himg]
  exact csSup_singleton 0

@[simp]
lemma supNormOn_C {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hne : K.Nonempty) (c : ℂ) :
    supNormOn K (C c) = ‖c‖ := by
  apply le_antisymm
  · rw [supNormOn_le_iff hK hne]
    intro z _
    simp
  · rcases hne with ⟨z₀, hz₀⟩
    have h := norm_eval_le_supNormOn hK hz₀ (C c)
    simpa using h

lemma supNormOn_C_mul {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hne : K.Nonempty) (c : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    supNormOn K (C c * P) = ‖c‖ * supNormOn K P := by
  apply le_antisymm
  · rw [supNormOn_le_iff hK hne]
    intro z hz
    rw [map_mul, eval_C, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_supNormOn hK hz P) (norm_nonneg c)
  · rcases exists_norm_eval_eq_supNormOn hK hne P with ⟨z₀, hz₀, hzeq⟩
    calc
      ‖c‖ * supNormOn K P = ‖eval z₀ (C c * P)‖ := by
        rw [← hzeq, map_mul, eval_C, norm_mul]
      _ ≤ supNormOn K (C c * P) := norm_eval_le_supNormOn hK hz₀ (C c * P)

lemma supNormOn_mono {n : ℕ} {K₁ K₂ : Set (Fin n → ℂ)} (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hsub : K₁ ⊆ K₂) (P : MvPolynomial (Fin n) ℂ) :
    supNormOn K₁ P ≤ supNormOn K₂ P :=
  csSup_le_csSup (bddAbove_norm_eval_image hK₂ P) (hne₁.image _) (Set.image_mono hsub)

end SupNorm

section MarkovAndBernstein

/-- A compact nonempty set $K \subset \mathbb{C}^n$ is a **Markov set** of parameters $(M, r)$
(`M > 0`, `r > 0`) if for every $d \in \mathbb{N}$, every coordinate $m \in \{0, \dots, n-1\}$, and
every $P \in \mathcal{P}_d(\mathbb{C}^n)$,
$\max_{z \in K} |\partial P / \partial z_m(z)| \le M d^r \max_{z \in K} |P(z)|$
(Section 1, eq. (1) of `arXiv:2306.00216`). -/
def IsMarkovSet {n : ℕ} (K : Set (Fin n → ℂ)) (M r : ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ 0 < M ∧ 0 < r ∧
    ∀ (d : ℕ) (m : Fin n) (P : MvPolynomial (Fin n) ℂ),
      P ∈ restrictTotalDegree (Fin n) ℂ d →
      supNormOn K (pderiv m P) ≤ M * (d : ℝ) ^ r * supNormOn K P

/-- A compact nonempty set $K \subset \mathbb{C}^n$ is a **Bernstein set** of parameter $M > 0$
if it is a Markov set with exponent $r = 1$ (Section 1 of `arXiv:2306.00216`). -/
def IsBernsteinSet {n : ℕ} (K : Set (Fin n → ℂ)) (M : ℝ) : Prop :=
  IsMarkovSet K M 1

lemma isBernsteinSet_iff {n : ℕ} {K : Set (Fin n → ℂ)} {M : ℝ} :
    IsBernsteinSet K M ↔
      IsCompact K ∧ K.Nonempty ∧ 0 < M ∧
        ∀ (d : ℕ) (m : Fin n) (P : MvPolynomial (Fin n) ℂ),
          P ∈ restrictTotalDegree (Fin n) ℂ d →
          supNormOn K (pderiv m P) ≤ M * (d : ℝ) * supNormOn K P := by
  simp [IsBernsteinSet, IsMarkovSet]

/-- **Lemma 3.1** of `arXiv:2306.00216`: if $K \subset \mathbb{C}^n$ is a Markov
set of parameters $(M, r)$, then for every $i \in \mathbb{N}$ and every $P \in \mathcal{P}^i$,
$\max_{z \in K} |D^{\alpha(i)} P(z)| \le M^{|\alpha(i)|} (|\alpha(i)|!)^r \max_{z \in K} |P(z)|$. -/
theorem IsMarkovSet.supNormOn_multiPDeriv_le {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} {M r : ℝ} (hK : IsMarkovSet K M r)
    (i : ℕ) {P : MvPolynomial (Fin n) ℂ} (hP : IsLeadingMonomialPoly hn i P) :
    supNormOn K (MvPolynomial.multiPDeriv
        (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P) ≤
      M ^ Fin.multiDegree (gradedLexIndex hn i) *
        ((Fin.multiDegree (gradedLexIndex hn i)).factorial : ℝ) ^ r *
        supNormOn K P := by
  rcases hK with ⟨hK_comp, hK_ne, hM, hr, hmarkov⟩
  induction i using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [MvPolynomial.multiPDeriv_zero]
    · have hne_idx : gradedLexIndex hn k ≠ 0 := by
        intro hzero
        exact hk0 (gradedLexIndex_injective hn (hzero.trans (gradedLexIndex_zero hn).symm))
      have hex : ∃ m : Fin n, 1 ≤ gradedLexIndex hn k m := by
        by_contra hall
        push Not at hall
        exact hne_idx (funext fun m ↦ Nat.lt_one_iff.1 (hall m))
      obtain ⟨m, hm⟩ := hex
      obtain ⟨hk₀_lt, hk₀_eq, Q, hQ, hpderiv⟩ :=
        exists_pderiv_eq_mul_isLeadingMonomialPoly hP hm
      set k₀ := gradedLexRank (multiIndexDeriv m (gradedLexIndex hn k))
      have hderiv_eq :
          MvPolynomial.multiPDeriv
              (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn k)) P =
            C (gradedLexIndex hn k m : ℂ) *
              MvPolynomial.multiPDeriv
                (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn k₀)) Q := by
        rw [multiPDeriv_eq_comp_pderiv_of_pos hm, ← hk₀_eq, hpderiv,
          ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      have hnorm_deriv :
          supNormOn K
              (MvPolynomial.multiPDeriv
                (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn k)) P) =
            (gradedLexIndex hn k m : ℝ) *
              supNormOn K
                (MvPolynomial.multiPDeriv
                  (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn k₀)) Q) := by
        rw [hderiv_eq, supNormOn_C_mul hK_comp hK_ne, Complex.norm_natCast]
      have hnorm_pderiv :
          supNormOn K (pderiv m P) = (gradedLexIndex hn k m : ℝ) * supNormOn K Q := by
        rw [hpderiv, supNormOn_C_mul hK_comp hK_ne, Complex.norm_natCast]
      have hih := ih k₀ hk₀_lt hQ
      have hdeg_rel :
          Fin.multiDegree (gradedLexIndex hn k) =
            Fin.multiDegree (gradedLexIndex hn k₀) + 1 := by
        rw [hk₀_eq, multiDegree_multiIndexDeriv_of_pos hm]
      have hP_deg := mem_restrictTotalDegree_of_isLeadingMonomialPoly hP
      have hmk := hmarkov (Fin.multiDegree (gradedLexIndex hn k)) m P hP_deg
      rw [hnorm_deriv]
      calc
        (gradedLexIndex hn k m : ℝ) *
            supNormOn K
              (MvPolynomial.multiPDeriv
                (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn k₀)) Q)
            ≤ (gradedLexIndex hn k m : ℝ) *
                (M ^ Fin.multiDegree (gradedLexIndex hn k₀) *
                  ((Fin.multiDegree (gradedLexIndex hn k₀)).factorial : ℝ) ^ r *
                  supNormOn K Q) :=
              mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
        _ = M ^ Fin.multiDegree (gradedLexIndex hn k₀) *
              ((Fin.multiDegree (gradedLexIndex hn k₀)).factorial : ℝ) ^ r *
              supNormOn K (pderiv m P) := by
              rw [hnorm_pderiv]; ring
        _ ≤ M ^ Fin.multiDegree (gradedLexIndex hn k₀) *
              ((Fin.multiDegree (gradedLexIndex hn k₀)).factorial : ℝ) ^ r *
              (M * (Fin.multiDegree (gradedLexIndex hn k) : ℝ) ^ r * supNormOn K P) :=
              mul_le_mul_of_nonneg_left hmk (mul_nonneg (pow_nonneg (le_of_lt hM) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = (M ^ Fin.multiDegree (gradedLexIndex hn k₀) * M) *
              (((Fin.multiDegree (gradedLexIndex hn k) : ℝ) ^ r) *
                (((Fin.multiDegree (gradedLexIndex hn k₀)).factorial : ℝ) ^ r)) *
              supNormOn K P := by ring
        _ = M ^ Fin.multiDegree (gradedLexIndex hn k) *
              ((Fin.multiDegree (gradedLexIndex hn k)).factorial : ℝ) ^ r *
              supNormOn K P := by
              congr 1
              congr 1
              · rw [hdeg_rel, pow_succ]
              · rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
                  hdeg_rel, ← Nat.factorial_succ]

/-- **Remark 2** of `arXiv:2306.00216` (generalization of Lemma 3.1 to arbitrary linear
combinations $P(z) = \sum_{j=0}^i c_j e_j(z)$): if $K \subset \mathbb{C}^n$ is a Markov set of
parameters $(M, r)$, then for every $P = \sum_{j=0}^i c_j e_j$,
$\max_{z \in K} |D^{\alpha(i)} P(z)| \le M^{|\alpha(i)|} (|\alpha(i)|!)^r \max_{z \in K} |P(z)|$. -/
theorem IsMarkovSet.supNormOn_multiPDeriv_le_of_sum_le {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} {M r : ℝ} (hK : IsMarkovSet K M r)
    (i : ℕ) (c : ℕ → ℂ) :
    let P : MvPolynomial (Fin n) ℂ := ∑ j ∈ Finset.range (i + 1), C (c j) * basisMonomial hn j
    supNormOn K
        (MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P) ≤
      M ^ Fin.multiDegree (gradedLexIndex hn i) *
        ((Fin.multiDegree (gradedLexIndex hn i)).factorial : ℝ) ^ r *
        supNormOn K P := by
  intro P
  rcases hK with ⟨hK_comp, hK_ne, hM, hr, hmarkov⟩
  have hK' : IsMarkovSet K M r := ⟨hK_comp, hK_ne, hM, hr, hmarkov⟩
  by_cases hci : c i = 0
  · have hzero :
        MvPolynomial.multiPDeriv
            (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P = 0 := by
      dsimp only [P]
      rw [Finset.sum_range_succ, hci, map_zero, zero_mul, add_zero, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← smul_eq_C_mul, map_smul, basisMonomial_def,
        multiPDeriv_monomial_eq_zero_of_gradedLexLt ((gradedLexIndex_lt_iff hn).1 hj), smul_zero]
    rw [hzero, supNormOn_zero hK_ne]
    exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hM) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (supNormOn_nonneg hK_comp hK_ne P)
  · let Q : MvPolynomial (Fin n) ℂ :=
      basisMonomial hn i + ∑ j ∈ Finset.range i, C (c j / c i) * basisMonomial hn j
    have hQ : IsLeadingMonomialPoly hn i Q := ⟨fun j ↦ c j / c i, rfl⟩
    have hPQ : P = C (c i) * Q := by
      dsimp only [P, Q]
      rw [Finset.sum_range_succ, add_comm, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hci]
    have hderiv_eq :
        MvPolynomial.multiPDeriv (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) P =
          C (c i) *
            MvPolynomial.multiPDeriv
              (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) Q := by
      rw [hPQ, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    rw [hderiv_eq, hPQ, supNormOn_C_mul hK_comp hK_ne, supNormOn_C_mul hK_comp hK_ne]
    have hlem := hK'.supNormOn_multiPDeriv_le hn i hQ
    calc
      ‖c i‖ *
          supNormOn K
            (MvPolynomial.multiPDeriv
              (Finsupp.addEquivFunOnFinite.symm (gradedLexIndex hn i)) Q) ≤
          ‖c i‖ * (M ^ Fin.multiDegree (gradedLexIndex hn i) *
            ((Fin.multiDegree (gradedLexIndex hn i)).factorial : ℝ) ^ r * supNormOn K Q) :=
        mul_le_mul_of_nonneg_left hlem (norm_nonneg _)
      _ = M ^ Fin.multiDegree (gradedLexIndex hn i) *
            ((Fin.multiDegree (gradedLexIndex hn i)).factorial : ℝ) ^ r *
            (‖c i‖ * supNormOn K Q) := by ring

end MarkovAndBernstein

end Papers.arxiv_2306_00216
