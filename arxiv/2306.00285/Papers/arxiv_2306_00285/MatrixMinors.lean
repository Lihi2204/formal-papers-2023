module

/-
Source paper attribution (adapted work):
- Authors: Maouche Youcef
- Title: Linear codes with arbitrary dimensional hull and pure LCD code
- Source: arXiv:2306.00285 (v1), https://arxiv.org/abs/2306.00285v1
- Copyright: Copyright © 2023 Maouche Youcef. Retained under the license below.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 legalcode).
- Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
  mathematical content of the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original author(s) or
  attribution parties.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Principal Minor Deletion, Diagonal Perturbations, and Rank Bounds for Matrices

This module develops the matrix-theoretic machinery used in Maouche Youcef's paper
*Linear codes with arbitrary dimensional hull and pure LCD code* (`arXiv:2306.00285v1`):

## Main declarations

* `Papers.arxiv_2306_00285.principalDelete`: the principal submatrix $M_I$ obtained from a
  square matrix $M$ by deleting the rows and columns indexed by a finite set $I$.
* `Papers.arxiv_2306_00285.det_principalDelete_empty`,
  `Papers.arxiv_2306_00285.det_principalDelete_univ`,
  `Papers.arxiv_2306_00285.det_principalDelete_singleton`: basic determinant identities for
  $M_\emptyset = M$, $M_{\mathrm{univ}}$, and iterated deletion
  $(M_I)_{\{i_0\}} = M_{I \cup \{i_0\}}$.
* `Papers.arxiv_2306_00285.det_add_diagonal_single`: single-coordinate diagonal perturbation
  formula $\det(M + \mathrm{diag}(c e_{i_0})) = \det(M) + c \det(M_{\{i_0\}})$.
* `Papers.arxiv_2306_00285.det_add_diagonal_eq_sum_powerset`: universal subset expansion
  $\det(M + \mathrm{diag}(u)) = \sum_{I \subseteq J} (\prod_{i \in I} u_i) \det(M_I)$
  whenever $\mathrm{supp}(u) \subseteq J$.
* `Papers.arxiv_2306_00285.det_add_diagonal_of_det_principalDelete_eq_zero`: Lemma 2.6 of
  `arXiv:2306.00285v1`.
* `Papers.arxiv_2306_00285.det_add_diagonal_of_det_principalDelete_subset_eq_zero`: Lemma 2.7 of
  `arXiv:2306.00285v1`.
* `Papers.arxiv_2306_00285.exists_add_diagonal_det_ne_zero`: inductive existence of a diagonal
  perturbation $u \in \{0, c\}^\kappa$ ($c \neq 0$) making $\det(M + \mathrm{diag}(u)) \neq 0$
  (algebraic engine for Theorem 2.5).
* `Papers.arxiv_2306_00285.exists_unit_sq_sub_one_ne_zero`: in any finite field $F$ with
  $|F| > 3$, there exists $a \in F^\times$ such that $a^2 - 1 \neq 0$.
* `Papers.arxiv_2306_00285.rank_add_diagonal_single_le`,
  `Papers.arxiv_2306_00285.rank_le_add_diagonal_single`: rank-1 diagonal perturbation bounds
  $\mathrm{rank}(M) - 1 \le \mathrm{rank}(M + \mathrm{diag}(c e_{i_0})) \le \mathrm{rank}(M) + 1$
  (algebraic engine for Lemma 3.1 and Theorem 4.4).
* `Papers.arxiv_2306_00285.card_sub_rank_add_diagonal_single_eq_one`,
  `Papers.arxiv_2306_00285.exists_add_diagonal_det_eq_zero_of_two_le_card`: rank-drop and
  vanishing-determinant diagonal perturbation engines for Theorem 4.4 and Theorem 4.7.

## Source correspondence

* Section 2, line 186 (`M_I` notation): `Papers.arxiv_2306_00285.principalDelete`.
* Theorem 2.5 (`\label{carlthe}`, line 180):
  `Papers.arxiv_2306_00285.exists_add_diagonal_det_ne_zero`,
  `Papers.arxiv_2306_00285.exists_unit_sq_sub_one_ne_zero`.
* Lemma 2.6 (`\label{matrixlemma}`, line 189):
  `Papers.arxiv_2306_00285.det_add_diagonal_of_det_principalDelete_eq_zero`.
* Lemma 2.7 (unlabelled lemma, line 192):
  `Papers.arxiv_2306_00285.det_add_diagonal_of_det_principalDelete_subset_eq_zero`.
* Lemma 3.1 (`\label{lemma1}`, line 218):
  `Papers.arxiv_2306_00285.rank_add_diagonal_single_le`,
  `Papers.arxiv_2306_00285.rank_le_add_diagonal_single`.
* Theorem 4.4 (`\label{th41}`, line 325) and Theorem 4.7 (`\label{theorem42}`, line 359):
  `Papers.arxiv_2306_00285.card_sub_rank_add_diagonal_single_eq_one`,
  `Papers.arxiv_2306_00285.exists_add_diagonal_det_eq_zero_of_two_le_card`.
-/

public section

namespace Papers.arxiv_2306_00285

open Matrix

variable {κ m n R F : Type*}

/-! ### Principal submatrix by row and column deletion -/

/-- The principal submatrix $M_I$ obtained from a square matrix $M$ by deleting the rows and
columns indexed by a finite set $I$ (Section 2, line 186 of `arXiv:2306.00285v1`). -/
def principalDelete (M : Matrix κ κ R) (I : Finset κ) :
    Matrix {i : κ // i ∉ I} {i : κ // i ∉ I} R :=
  M.submatrix Subtype.val Subtype.val

theorem principalDelete_def (M : Matrix κ κ R) (I : Finset κ) :
    principalDelete M I = M.submatrix Subtype.val Subtype.val := by
  rfl

@[simp, grind =]
theorem principalDelete_apply (M : Matrix κ κ R) (I : Finset κ)
    (i j : {x : κ // x ∉ I}) :
    principalDelete M I i j = M i.1 j.1 := by
  rfl

@[simp]
theorem principalDelete_add [Add R] (M N : Matrix κ κ R) (I : Finset κ) :
    principalDelete (M + N) I = principalDelete M I + principalDelete N I := by
  rfl

@[simp]
theorem principalDelete_diagonal [DecidableEq κ] [Zero R] (u : κ → R) (I : Finset κ) :
    principalDelete (Matrix.diagonal u) I =
      Matrix.diagonal (fun i : {x : κ // x ∉ I} => u i.1) := by
  ext i j
  simp [principalDelete, diagonal_apply, Subtype.ext_iff]

/-- Deleting the empty set of indices preserves the determinant: $\det(M_\emptyset) = \det(M)$. -/
@[simp]
theorem det_principalDelete_empty [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) :
    (principalDelete M ∅).det = M.det := by
  let e : {i : κ // i ∉ (∅ : Finset κ)} ≃ κ := Equiv.subtypeUnivEquiv (by simp)
  exact det_submatrix_equiv_self e M

/-- Deleting all indices gives the empty matrix with determinant $1$:
$\det(M_{\mathrm{univ}}) = 1$. -/
@[simp]
theorem det_principalDelete_univ [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) :
    (principalDelete M Finset.univ).det = 1 := by
  have : IsEmpty {i : κ // i ∉ (Finset.univ : Finset κ)} := ⟨fun i => i.2 (Finset.mem_univ i.1)⟩
  exact det_isEmpty

/-- Congruence of principal minor determinants under equality of deleted index sets. -/
theorem det_principalDelete_congr [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) {I J : Finset κ} (hIJ : I = J) :
    (principalDelete M I).det = (principalDelete M J).det := by
  subst hIJ
  rfl

/-- Iterated principal deletion of a single index satisfies
$\det((M_I)_{\{i_0\}}) = \det(M_{I \cup \{i_0\}})$. -/
theorem det_principalDelete_singleton [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) (I : Finset κ) (i₀ : {i : κ // i ∉ I}) :
    (principalDelete (principalDelete M I) {i₀}).det =
      (principalDelete M (insert i₀.1 I)).det := by
  let e : {x : {i : κ // i ∉ I} // x ∉ ({i₀} : Finset {i : κ // i ∉ I})} ≃
      {i : κ // i ∉ insert i₀.1 I} :=
    { toFun := fun x =>
        ⟨x.1.1, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact x.2 (Finset.mem_singleton.mpr (Subtype.ext h1))
          · exact x.1.2 h2⟩
      invFun := fun y =>
        ⟨⟨y.1, fun h => y.2 (Finset.mem_insert_of_mem h)⟩,
          fun h => y.2 (by
            have hy : y.1 = i₀.1 := congrArg Subtype.val (Finset.mem_singleton.mp h)
            rw [hy]
            exact Finset.mem_insert_self i₀.1 I)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact det_submatrix_equiv_self e (principalDelete M (insert i₀.1 I))

/-! ### Single-coordinate and general diagonal perturbations of determinants -/

/-- Replacing row $i_0$ of $M$ by the standard basis vector $e_{i_0}$ gives a matrix whose
determinant is the principal minor $\det(M_{\{i_0\}})$. -/
theorem det_updateRow_single_one [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) (i₀ : κ) :
    (M.updateRow i₀ (Pi.single i₀ 1)).det = (principalDelete M {i₀}).det := by
  let A := M.updateRow i₀ (Pi.single i₀ 1)
  let e : {i : κ // i ∈ ({i₀} : Finset κ)} ⊕ {i : κ // i ∉ ({i₀} : Finset κ)} ≃ κ :=
    Equiv.sumCompl (· ∈ ({i₀} : Finset κ))
  have hsub :
      A.submatrix e e =
        Matrix.fromBlocks
          (1 : Matrix {i : κ // i ∈ ({i₀} : Finset κ)} {i : κ // i ∈ ({i₀} : Finset κ)} R)
          0
          (Matrix.of fun (i : {i : κ // i ∉ ({i₀} : Finset κ)})
            (j : {i : κ // i ∈ ({i₀} : Finset κ)}) => M i.1 j.1)
          (principalDelete M {i₀}) := by
    ext (i | i) (j | j)
    · have hi : i.1 = i₀ := Finset.mem_singleton.mp i.2
      have hj : j.1 = i₀ := Finset.mem_singleton.mp j.2
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp [A, e, hj, hij]
    · have hi : i.1 = i₀ := Finset.mem_singleton.mp i.2
      have hj : j.1 ≠ i₀ := Finset.notMem_singleton.mp j.2
      simp [A, e, hi, Pi.single_eq_of_ne hj]
    · have hi : i.1 ≠ i₀ := Finset.notMem_singleton.mp i.2
      simp [A, e, updateRow_ne hi]
    · have hi : i.1 ≠ i₀ := Finset.notMem_singleton.mp i.2
      simp [A, e, updateRow_ne hi, principalDelete_apply]
  calc
    A.det = (A.submatrix e e).det := (det_submatrix_equiv_self e A).symm
    _ = (principalDelete M {i₀}).det := by
      rw [hsub, det_fromBlocks_zero₁₂, det_one, one_mul]

/-- **Single-coordinate diagonal perturbation of the determinant**
(Section 2, line 198 and Section 4, line 334 of `arXiv:2306.00285v1`):
$\det(M + \mathrm{diag}(c e_{i_0})) = \det(M) + c \det(M_{\{i_0\}})$. -/
theorem det_add_diagonal_single [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) (i₀ : κ) (c : R) :
    (M + Matrix.diagonal (Pi.single i₀ c)).det = M.det + c * (principalDelete M {i₀}).det := by
  have hrow :
      M + Matrix.diagonal (Pi.single i₀ c) =
        M.updateRow i₀ (M i₀ + c • Pi.single i₀ (1 : R)) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp
      · simp [diagonal_apply_ne _ (Ne.symm hj), Pi.single_eq_of_ne hj]
    · by_cases hij : i = j
      · subst hij
        simp [updateRow_ne hi, Pi.single_eq_of_ne hi]
      · simp [updateRow_ne hi, diagonal_apply_ne _ hij]
  rw [hrow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, det_updateRow_single_one]

/-- Single-coordinate diagonal perturbation after deleting a set of indices $I$ not containing
$a$: $\det((M + \mathrm{diag}(c e_a))_I) = \det(M_I) + c \det(M_{I \cup \{a\}})$. -/
theorem det_principalDelete_add_diagonal_single [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) (I : Finset κ) {a : κ} (ha : a ∉ I) (c : R) :
    (principalDelete (M + Matrix.diagonal (Pi.single a c)) I).det =
      (principalDelete M I).det + c * (principalDelete M (insert a I)).det := by
  let a' : {i : κ // i ∉ I} := ⟨a, ha⟩
  have hdiag :
      principalDelete (M + Matrix.diagonal (Pi.single a c)) I =
        principalDelete M I + Matrix.diagonal (Pi.single a' c) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [a', Pi.single_apply, Subtype.ext_iff]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij']
  rw [hdiag, det_add_diagonal_single, det_principalDelete_singleton]

/-- **Universal subset expansion of $\det(M + \mathrm{diag}(u))$**:
for any finite set $J$ containing the support of $u$,
$\det(M + \mathrm{diag}(u)) = \sum_{I \subseteq J} (\prod_{i \in I} u_i) \det(M_I)$. -/
theorem det_add_diagonal_eq_sum_powerset [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ R) (u : κ → R) (J : Finset κ) (hJ : ∀ i ∉ J, u i = 0) :
    (M + Matrix.diagonal u).det =
      ∑ I ∈ J.powerset, (∏ i ∈ I, u i) * (principalDelete M I).det := by
  induction J using Finset.induction_on generalizing M u with
  | empty =>
    have hu : u = 0 := by
      ext i
      exact hJ i (Finset.notMem_empty i)
    simp [hu]
  | insert a s ha ih =>
    let u' : κ → R := Function.update u a 0
    have hu' : ∀ i ∉ s, u' i = 0 := by
      intro i hi
      by_cases hia : i = a
      · simp [u', hia]
      · have hi' : i ∉ insert a s := by simp [hia, hi]
        simp [u', hia, hJ i hi']
    have hsplit : M + Matrix.diagonal u =
        (M + Matrix.diagonal (Pi.single a (u a))) + Matrix.diagonal u' := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a
        · subst hia
          simp [u']
        · simp [u', hia]
      · simp [diagonal_apply_ne _ hij]
    rw [hsplit, ih (M + Matrix.diagonal (Pi.single a (u a))) u' hu',
      Finset.sum_powerset_insert ha]
    have hsum :
        (∑ I ∈ s.powerset,
          (∏ i ∈ I, u' i) *
            (principalDelete (M + Matrix.diagonal (Pi.single a (u a))) I).det) =
        ∑ I ∈ s.powerset,
          ((∏ i ∈ I, u i) * (principalDelete M I).det +
            (∏ i ∈ insert a I, u i) * (principalDelete M (insert a I)).det) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
      have hprod : (∏ i ∈ I, u' i) = ∏ i ∈ I, u i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => haI (h ▸ hi)
        simp [u', hia]
      rw [hprod, det_principalDelete_add_diagonal_single M I haI (u a), Finset.prod_insert haI]
      ring
    rw [hsum, Finset.sum_add_distrib]

/-- Version of Lemma 2.6 for any vector $u$ whose support is contained in $J$. -/
theorem det_add_diagonal_of_det_principalDelete_eq_zero_of_support_subset
    [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} {t : ℕ}
    (ht : ∀ I : Finset κ, I.card ≤ t → (principalDelete M I).det = 0)
    {u : κ → R} {J : Finset κ} (hJ : ∀ i ∉ J, u i = 0) (hj : J.card ≤ t + 1) :
    (M + Matrix.diagonal u).det = (∏ i ∈ J, u i) * (principalDelete M J).det := by
  rw [det_add_diagonal_eq_sum_powerset M u J hJ]
  refine Finset.sum_eq_single J ?_ ?_
  · intro I hI hIJ
    have hlt : I.card < J.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hI, hIJ⟩)
    rw [ht I (by omega), mul_zero]
  · intro hJmem
    exact False.elim (hJmem (Finset.mem_powerset.mpr Finset.Subset.rfl))

/-- **Lemma 2.6** (`\label{matrixlemma}`, line 189 of `arXiv:2306.00285v1`):
if $\det(M_I) = 0$ for all $I$ with $|I| \le t$, then for any vector $u$ with support $J$ of
cardinality $|J| \le t + 1$,
$\det(M + \mathrm{diag}(u)) = (\prod_{i \in J} u_i) \det(M_J)$. -/
theorem det_add_diagonal_of_det_principalDelete_eq_zero
    [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} {t : ℕ}
    (ht : ∀ I : Finset κ, I.card ≤ t → (principalDelete M I).det = 0)
    {u : κ → R} {J : Finset κ} (hJ : ∀ i, i ∈ J ↔ u i ≠ 0) (hj : J.card ≤ t + 1) :
    (M + Matrix.diagonal u).det = (∏ i ∈ J, u i) * (principalDelete M J).det :=
  det_add_diagonal_of_det_principalDelete_eq_zero_of_support_subset ht
    (fun i hi => not_imp_comm.mp (hJ i).mpr hi) hj

/-- Version of Lemma 2.7 for any vector $u$ whose support is contained in a nonempty set $J$. -/
theorem det_add_diagonal_of_det_principalDelete_subset_eq_zero_of_support_subset
    [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} {u : κ → R} {J : Finset κ}
    (hJ : ∀ i ∉ J, u i = 0) (hne : J.Nonempty)
    (hsub : ∀ I ⊆ J, 1 ≤ I.card → I.card < J.card → (principalDelete M I).det = 0) :
    (M + Matrix.diagonal u).det = M.det + (∏ i ∈ J, u i) * (principalDelete M J).det := by
  rw [det_add_diagonal_eq_sum_powerset M u J hJ]
  have hpair_sub : ({∅, J} : Finset (Finset κ)) ⊆ J.powerset := by
    intro I hI
    rcases Finset.mem_insert.mp hI with rfl | hIJ
    · exact Finset.empty_mem_powerset J
    · rw [Finset.mem_singleton.mp hIJ]
      exact Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [← Finset.sum_subset hpair_sub]
  · rw [Finset.sum_pair hne.ne_empty.symm, Finset.prod_empty, one_mul,
      det_principalDelete_empty]
  · intro I hI hnot
    have hIJ_sub : I ⊆ J := Finset.mem_powerset.mp hI
    have hI_ne_empty : I ≠ ∅ := fun h => hnot (by simp [h])
    have hI_ne_J : I ≠ J := fun h => hnot (by simp [h])
    have h1 : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_ne_empty)
    have hlt : I.card < J.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIJ_sub, hI_ne_J⟩)
    rw [hsub I hIJ_sub h1 hlt, mul_zero]

/-- **Lemma 2.7** (unlabelled lemma at line 192 of `arXiv:2306.00285v1`):
for any vector $u$ with nonempty support $J$ such that $\det(M_I) = 0$ for every proper nonempty
subset $I \subsetneq J$,
$\det(M + \mathrm{diag}(u)) = \det(M) + (\prod_{i \in J} u_i) \det(M_J)$. -/
theorem det_add_diagonal_of_det_principalDelete_subset_eq_zero
    [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} {u : κ → R} {J : Finset κ}
    (hJ : ∀ i, i ∈ J ↔ u i ≠ 0) (hne : J.Nonempty)
    (hsub : ∀ I ⊆ J, 1 ≤ I.card → I.card < J.card → (principalDelete M I).det = 0) :
    (M + Matrix.diagonal u).det = M.det + (∏ i ∈ J, u i) * (principalDelete M J).det :=
  det_add_diagonal_of_det_principalDelete_subset_eq_zero_of_support_subset
    (fun i hi => not_imp_comm.mp (hJ i).mpr hi) hne hsub

/-! ### Inductive existence of a nonvanishing diagonal perturbation (Theorem 2.5 engine) -/

/-- Inductive step for Theorem 2.5: for any finite subset $S \subseteq \kappa$ and any nonzero
scalar $c \in F^\times$, there exists $u : \kappa \to F$ supported on $S$ taking values in
$\{0, c\}$ such that the $S \times S$ principal minor $\det((M + \mathrm{diag}(u))_{S^c})$
is nonzero. -/
theorem exists_add_diagonal_det_principalDelete_compl_ne_zero
    [Field F] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F) {c : F} (hc : c ≠ 0) (S : Finset κ) :
    ∃ u : κ → F, (∀ i ∉ S, u i = 0) ∧ (∀ i, u i = 0 ∨ u i = c) ∧
      (principalDelete (M + Matrix.diagonal u) Sᶜ).det ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ _ => rfl, fun _ => Or.inl rfl, ?_⟩
    rw [Finset.compl_empty, det_principalDelete_univ]
    exact one_ne_zero
  | insert a s ha ih =>
    rcases ih with ⟨u, husupp, huval, hdet⟩
    have ha_compl : a ∉ (insert a s)ᶜ := by simp
    have hinsert_compl : insert a ((insert a s)ᶜ) = sᶜ := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_compl]
      grind
    by_cases h0 : (principalDelete (M + Matrix.diagonal u) (insert a s)ᶜ).det ≠ 0
    · refine ⟨u, fun i hi => husupp i (fun h => hi (Finset.mem_insert_of_mem h)), huval, h0⟩
    · push Not at h0
      refine ⟨u + Pi.single a c, ?_, ?_, ?_⟩
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [husupp i his, Pi.single_eq_of_ne hia]
      · intro i
        by_cases hia : i = a
        · subst hia
          right
          simp [husupp i ha]
        · simpa [Pi.single_eq_of_ne hia] using huval i
      · have hadd :
            M + Matrix.diagonal (u + Pi.single a c) =
              (M + Matrix.diagonal u) + Matrix.diagonal (Pi.single a c) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [add_assoc]
          · simp [diagonal_apply_ne _ hij]
        rw [hadd, det_principalDelete_add_diagonal_single _ _ ha_compl, h0, zero_add,
          det_principalDelete_congr _ hinsert_compl]
        exact mul_ne_zero hc hdet

/-- **Existence of a nonvanishing diagonal perturbation** (algebraic engine for Theorem 2.5):
over any field $F$, for any square matrix $M$ and any nonzero scalar $c \neq 0$,
there exists $u : \kappa \to F$ with $u_i \in \{0, c\}$ for all $i$ such that
$\det(M + \mathrm{diag}(u)) \neq 0$. -/
theorem exists_add_diagonal_det_ne_zero [Field F] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F) {c : F} (hc : c ≠ 0) :
    ∃ u : κ → F, (∀ i, u i = 0 ∨ u i = c) ∧ (M + Matrix.diagonal u).det ≠ 0 := by
  rcases exists_add_diagonal_det_principalDelete_compl_ne_zero M hc Finset.univ with
    ⟨u, -, huval, hdet⟩
  rw [Finset.compl_univ, det_principalDelete_empty] at hdet
  exact ⟨u, huval, hdet⟩

/-- In any finite field $F$ with $|F| > 3$, there exists a unit $a \in F^\times$ such that
$a^2 - 1 \neq 0$. -/
theorem exists_unit_sq_sub_one_ne_zero [Field F] [Fintype F] (hF : 3 < Fintype.card F) :
    ∃ a : Fˣ, (a : F) ^ 2 - 1 ≠ 0 := by
  classical
  let bad : Finset F := {0, 1, -1}
  have hbad : bad.card < (Finset.univ : Finset F).card := by
    calc
      bad.card ≤ 3 := Finset.card_le_three
      _ < Fintype.card F := hF
      _ = (Finset.univ : Finset F).card := rfl
  rcases Finset.exists_mem_notMem_of_card_lt_card hbad with ⟨x, -, hx⟩
  have hx0 : x ≠ 0 := fun h => hx (by simp [bad, h])
  have hx1 : x ≠ 1 := fun h => hx (by simp [bad, h])
  have hxm1 : x ≠ -1 := fun h => hx (by simp [bad, h])
  refine ⟨Units.mk0 x hx0, ?_⟩
  simp only [Units.val_mk0, sub_ne_zero]
  intro hsq
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact hx1 rfl
  · exact hxm1 rfl

/-- Variant of `exists_unit_sq_sub_one_ne_zero` formulated with `3 < Nat.card F`. -/
theorem exists_unit_sq_sub_one_ne_zero_of_natCard_gt_three [Field F] [Finite F]
    (hF : 3 < Nat.card F) :
    ∃ a : Fˣ, (a : F) ^ 2 - 1 ≠ 0 := by
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card] at hF
  exact exists_unit_sq_sub_one_ne_zero hF

/-- For Theorem 4.7 Case 2 (`\label{theorem42}`, lines 371–384 of `arXiv:2306.00285v1`):
over any finite field $F$ with $|F| > 3$, if $M$ is nonsingular and $J$ is a subset with
$|J| \ge 2$, $\det(M_J) \neq 0$, and $\det(M_I) = 0$ for all $I \subseteq J$ with
$1 \le |I| < |J|$, then there exists $u : \kappa \to F$ with $u_i \neq 1$ for all $i$ (and
$u_i = 0$ outside $J$) such that $\det(M + \mathrm{diag}(u)) = 0$. -/
theorem exists_add_diagonal_det_eq_zero_of_two_le_card [Field F] [Fintype F]
    [Fintype κ] [DecidableEq κ]
    (hF : 3 < Fintype.card F) {M : Matrix κ κ F} (hM : M.det ≠ 0)
    {J : Finset κ} (hJcard : 2 ≤ J.card) (hMJ : (principalDelete M J).det ≠ 0)
    (hsub : ∀ I ⊆ J, 1 ≤ I.card → I.card < J.card → (principalDelete M I).det = 0) :
    ∃ u : κ → F, (∀ i ∉ J, u i = 0) ∧ (∀ i, u i ≠ 1) ∧
      (M + Matrix.diagonal u).det = 0 := by
  classical
  rcases Finset.one_lt_card.mp hJcard with ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩
  rcases exists_unit_sq_sub_one_ne_zero hF with ⟨cUnit, hcUnit⟩
  let c : F := cUnit
  have hc0 : c ≠ 0 := cUnit.ne_zero
  have hc1 : c ≠ 1 := by
    intro h
    apply hcUnit
    simp [c, h]
  let Rset : Finset κ := (J.erase j₁).erase j₂
  let target : F := -M.det * ((principalDelete M J).det)⁻¹
  have htarget0 : target ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hM) (inv_ne_zero hMJ)
  have hRprod0 : (∏ _i ∈ Rset, c) ≠ 0 := by
    rw [Finset.prod_const]
    exact pow_ne_zero _ hc0
  let P : F := target * (∏ _i ∈ Rset, c)⁻¹
  let bad : Finset F := {0, 1, P}
  have hbad : bad.card < (Finset.univ : Finset F).card := by
    calc
      bad.card ≤ 3 := Finset.card_le_three
      _ < Fintype.card F := hF
      _ = (Finset.univ : Finset F).card := rfl
  rcases Finset.exists_mem_notMem_of_card_lt_card hbad with ⟨x, -, hx⟩
  have hx0 : x ≠ 0 := fun h => hx (by simp [bad, h])
  have hx1 : x ≠ 1 := fun h => hx (by simp [bad, h])
  have hxP : x ≠ P := fun h => hx (by simp [bad, h])
  let y : F := P * x⁻¹
  have hy1 : y ≠ 1 := by
    intro h
    apply hxP
    calc
      x = 1 * x := (one_mul x).symm
      _ = (P * x⁻¹) * x := by rw [← h]
      _ = P := by rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  let u : κ → F := fun i =>
    if i = j₁ then x else if i = j₂ then y else if i ∈ J then c else 0
  have huJ : ∀ i ∉ J, u i = 0 := by
    intro i hi
    have hij₁ : i ≠ j₁ := fun h => hi (h ▸ hj₁)
    have hij₂ : i ≠ j₂ := fun h => hi (h ▸ hj₂)
    simp [u, hij₁, hij₂, hi]
  have hu1 : ∀ i, u i ≠ 1 := by
    intro i
    dsimp [u]
    split_ifs with h1 h2 h3
    · exact hx1
    · exact hy1
    · exact hc1
    · exact zero_ne_one
  have hprod : (∏ i ∈ J, u i) = target := by
    have hj₂_erase : j₂ ∈ J.erase j₁ := Finset.mem_erase.mpr ⟨hj₁₂.symm, hj₂⟩
    rw [← Finset.mul_prod_erase J u hj₁, ← Finset.mul_prod_erase (J.erase j₁) u hj₂_erase]
    have hu_j₁ : u j₁ = x := by simp [u]
    have hu_j₂ : u j₂ = y := by simp [u, hj₁₂.symm]
    have hu_R : (∏ i ∈ Rset, u i) = ∏ _i ∈ Rset, c := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi₂ : i ≠ j₂ := (Finset.mem_erase.mp hi).1
      have hi_erase₁ : i ∈ J.erase j₁ := (Finset.mem_erase.mp hi).2
      have hi₁ : i ≠ j₁ := (Finset.mem_erase.mp hi_erase₁).1
      have hiJ : i ∈ J := (Finset.mem_erase.mp hi_erase₁).2
      simp [u, hi₁, hi₂, hiJ]
    rw [hu_j₁, hu_j₂, show (J.erase j₁).erase j₂ = Rset from rfl, hu_R]
    dsimp [y, P]
    calc
      x * (target * (∏ _i ∈ Rset, c)⁻¹ * x⁻¹ * ∏ _i ∈ Rset, c) =
          target * ((x * x⁻¹) * ((∏ _i ∈ Rset, c)⁻¹ * ∏ _i ∈ Rset, c)) := by ring
      _ = target := by rw [mul_inv_cancel₀ hx0, inv_mul_cancel₀ hRprod0, mul_one, mul_one]
  refine ⟨u, huJ, hu1, ?_⟩
  rw [det_add_diagonal_of_det_principalDelete_subset_eq_zero_of_support_subset huJ ⟨j₁, hj₁⟩ hsub,
    hprod]
  dsimp [target]
  rw [mul_assoc, inv_mul_cancel₀ hMJ, mul_one, add_neg_cancel]

/-! ### Rank-1 diagonal perturbation bounds (Lemma 3.1 and Theorem 4.4 engine) -/

/-- The rank of a sum of two matrices over a field is at most the sum of their ranks. -/
theorem rank_add_le [Field F] [Fintype n] (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, rank, rank]
  have hadd : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext v i
    simp
  rw [hadd]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A diagonal matrix with at most a single nonzero diagonal entry has rank at most $1$. -/
theorem rank_diagonal_single_le [CommSemiring R] [StrongRankCondition R]
    [Fintype κ] [DecidableEq κ] (i₀ : κ) (c : R) :
    (Matrix.diagonal (Pi.single i₀ c)).rank ≤ 1 := by
  calc
    (Matrix.diagonal (Pi.single i₀ c)).rank ≤ ({i₀} : Finset κ).card := by
      refine (Matrix.diagonal (Pi.single i₀ c)).rank_le_card_of_support_subset {i₀} ?_
      intro i hi
      rw [Function.mem_support, ne_eq] at hi
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hne
      apply hi
      ext j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.row, Pi.single_eq_of_ne hne]
      · simp [Matrix.row, diagonal_apply_ne _ hij]
    _ = 1 := Finset.card_singleton i₀

/-- **Upper rank bound under single-coordinate diagonal perturbation**
(algebraic engine for Lemma 3.1, line 227 of `arXiv:2306.00285v1`):
$\mathrm{rank}(M + \mathrm{diag}(c e_{i_0})) \le \mathrm{rank}(M) + 1$. -/
theorem rank_add_diagonal_single_le [Field F] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F) (i₀ : κ) (c : F) :
    (M + Matrix.diagonal (Pi.single i₀ c)).rank ≤ M.rank + 1 :=
  (rank_add_le M (Matrix.diagonal (Pi.single i₀ c))).trans
    (Nat.add_le_add_left (rank_diagonal_single_le i₀ c) M.rank)

/-- **Lower rank bound under single-coordinate diagonal perturbation**
(algebraic engine for Lemma 3.1, line 227 of `arXiv:2306.00285v1`):
$\mathrm{rank}(M) \le \mathrm{rank}(M + \mathrm{diag}(c e_{i_0})) + 1$. -/
theorem rank_le_add_diagonal_single [Field F] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F) (i₀ : κ) (c : F) :
    M.rank ≤ (M + Matrix.diagonal (Pi.single i₀ c)).rank + 1 := by
  have hM :
      M = (M + Matrix.diagonal (Pi.single i₀ c)) + Matrix.diagonal (Pi.single i₀ (-c)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    · simp [diagonal_apply_ne _ hij]
  calc
    M.rank = ((M + Matrix.diagonal (Pi.single i₀ c)) +
        Matrix.diagonal (Pi.single i₀ (-c))).rank := by rw [← hM]
    _ ≤ (M + Matrix.diagonal (Pi.single i₀ c)).rank + 1 :=
      rank_add_diagonal_single_le (M + Matrix.diagonal (Pi.single i₀ c)) i₀ (-c)

/-- Over a field, a square matrix has full rank $|\kappa|$ if and only if its determinant is
nonzero. -/
theorem rank_eq_card_iff_det_ne_zero [Field F] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F) :
    M.rank = Fintype.card κ ↔ M.det ≠ 0 := by
  constructor
  · intro hrank
    have hsurj : M.mulVec.Surjective := mulVec_surjective_iff_rank_eq_card.mpr hrank
    choose v hv using fun j : κ => hsurj (Pi.single j (1 : F) : κ → F)
    let N : Matrix κ κ F := Matrix.of fun i j => v j i
    have hMN : M * N = 1 := by
      ext i j
      have hji := congrFun (hv j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        Matrix.one_apply] using hji
    intro hdet
    have h1 : (M * N).det = 0 := by rw [det_mul, hdet, zero_mul]
    rw [hMN, det_one] at h1
    exact one_ne_zero h1
  · exact rank_of_det_ne_zero

/-- If $M$ is nonsingular ($\det(M) \neq 0$) and a single-coordinate diagonal perturbation
$M + \mathrm{diag}(c e_{i_0})$ is singular ($\det(M + \mathrm{diag}(c e_{i_0})) = 0$),
then the rank drops by exactly $1$:
$|\kappa| - \mathrm{rank}(M + \mathrm{diag}(c e_{i_0})) = 1$
(algebraic engine for Theorem 4.4, lines 336–337 of `arXiv:2306.00285v1`). -/
theorem card_sub_rank_add_diagonal_single_eq_one [Field F] [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ F} (hM : M.det ≠ 0) {i₀ : κ} {c : F}
    (hdet : (M + Matrix.diagonal (Pi.single i₀ c)).det = 0) :
    Fintype.card κ - (M + Matrix.diagonal (Pi.single i₀ c)).rank = 1 := by
  have hMrank : M.rank = Fintype.card κ := rank_of_det_ne_zero hM
  have hne : (M + Matrix.diagonal (Pi.single i₀ c)).rank ≠ Fintype.card κ := by
    intro h
    exact (rank_eq_card_iff_det_ne_zero _).mp h hdet
  have hle : (M + Matrix.diagonal (Pi.single i₀ c)).rank ≤ Fintype.card κ :=
    rank_le_card_width _
  have hge : Fintype.card κ ≤ (M + Matrix.diagonal (Pi.single i₀ c)).rank + 1 := by
    rw [← hMrank]
    exact rank_le_add_diagonal_single M i₀ c
  omega

end Papers.arxiv_2306_00285

end
