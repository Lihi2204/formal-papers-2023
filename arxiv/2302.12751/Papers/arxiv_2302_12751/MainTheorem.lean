module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decomposition of matrices into a sum of invertible matrices and matrices of fixed
   index", arXiv:2302.12751, https://arxiv.org/abs/2302.12751v1, DOI:
   https://doi.org/10.13001/ela.2023.7851. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12751.NilBlockPerturbations

import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Main Characterization Theorem and Fine-Matrix-Ring Specialization (Theorem 2.7)

Complete formalization of the main theorem of Danchev, García, and Gómez Lozano
(`arXiv:2302.12751v1`, `main.tex`, Theorem 2.7 `\label{main}`,
lines 526–570, and Introduction Theorem, line 107), together with the field case of the
Călugăreanu–Lam (2016) fine-matrix-ring theorem (`main.tex`, line 77) and explicit
non-degenerate witnesses over `ℚ`.

## Main declarations

- `Papers.arxiv_2302_12751.isUnit_sigmaBlockDiag`:
  block-diagonal invertibility for `Matrix.sigmaBlockDiag` over a field.
- `Papers.arxiv_2302_12751.companion_X_pow_eq_nilpotentSubdiagBlock`:
  identification of type-(iii) companion matrices $C(x^t)$ with `nilpotentSubdiagBlock F t t`.
- `Papers.arxiv_2302_12751.exists_isUnit_add_pow_eq_zero_iff_div_le_rank`:
  **Theorem 2.7**: for a field $F$, $k \ge 1$, and any matrix $A \in M_n(F)$
  (generalizing the paper's $n \ge 2$, $A \ne 0$ hypotheses), there exist $U \in GL_n(F)$ and
  $N \in M_n(F)$ with $N^k = 0$ and $A = U + N$ if and only if $\mathrm{rank}(A) \ge n / k$.
- `Papers.arxiv_2302_12751.intro_exists_isUnit_add_pow_eq_zero_iff_div_le_rank`:
  Introduction Theorem (`main.tex`, line 107).
- `Papers.arxiv_2302_12751.exists_isUnit_add_isNilpotent_of_ne_zero`:
  Călugăreanu–Lam (2016) fine-matrix-ring specialization over arbitrary fields (`main.tex`,
  line 77): every nonzero $A \in M_n(F)$ ($n \ge 1$) is the sum of an invertible matrix and a
  nilpotent matrix.
- `Papers.arxiv_2302_12751.main_theorem_rat_four_two_witness`,
  `Papers.arxiv_2302_12751.main_theorem_rat_four_two_obstruction_witness`:
  non-degenerate rank-2 (decomposable) and rank-1 (obstructed) witnesses in $M_4(\mathbb{Q})$
  at $k = 2$.

## Source correspondence

- Introduction Theorem (`main.tex` line 107) and Theorem 2.7 (`\label{main}`, `main.tex` lines
  526–570): `exists_isUnit_add_pow_eq_zero_iff_div_le_rank`,
  `intro_exists_isUnit_add_pow_eq_zero_iff_div_le_rank`.
- Călugăreanu–Lam (2016) fine-matrix-ring result over fields (`main.tex` line 77):
  `exists_isUnit_add_isNilpotent_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2302_12751

open PaperLib Matrix Polynomial

/-! ### 1. Block-diagonal invertibility, type-(iii) companions, and greedy allocation -/

section BlockHelpers

/-- Over a field `F`, a flattened block-diagonal matrix `Matrix.sigmaBlockDiag r hsum B` is
invertible whenever every diagonal block `B i` is invertible. -/
theorem isUnit_sigmaBlockDiag {p n : ℕ} {F : Type*} [Field F] (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) F)
    (hB : ∀ i, IsUnit (B i)) :
    IsUnit (Matrix.sigmaBlockDiag r hsum B) := by
  refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ ?_
  let e_idx : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hv_block (i : Fin p) : (B i) *ᵥ (fun j' ↦ v (e_idx ⟨i, j'⟩)) = 0 := by
    ext j
    rw [Pi.zero_apply]
    have ha0 := congrFun hv (e_idx ⟨i, j⟩)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← e_idx.sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single i] at ha0
    · rw [Matrix.mulVec, dotProduct]
      refine Eq.trans ?_ ha0
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change _ = Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) * v (e_idx ⟨i, j'⟩)
      rw [Matrix.sigmaBlockDiag_apply_same]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩)) * v (e_idx ⟨i', j'⟩) = 0
      rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hi'.symm, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))
  have hv_zero (i : Fin p) : (fun j' ↦ v (e_idx ⟨i, j'⟩)) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr (hB i))
      ((hv_block i).trans (Matrix.mulVec_zero (B i)).symm)
  ext a
  rw [Pi.zero_apply]
  obtain ⟨⟨i, j⟩, rfl⟩ := e_idx.surjective a
  exact congrFun (hv_zero i) j

/-- Over any ring `F`, the `t × t` companion matrix of `X ^ t` coincides with the subdiagonal
nilpotent block `nilpotentSubdiagBlock F t t`. -/
theorem companion_X_pow_eq_nilpotentSubdiagBlock (F : Type*) [Ring F] (t : ℕ) :
    Matrix.companion t (Polynomial.X ^ t : F[X]) = nilpotentSubdiagBlock F t t := by
  ext i j
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Fin.elim0 i
  · obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    rw [nilpotentSubdiagBlock_apply]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [Matrix.companion_last_apply, Polynomial.coeff_X_pow,
        ite_eq_right (Nat.ne_of_lt i.2), neg_zero, ite_eq_right (by simp)]
    · rw [Matrix.companion_castSucc_apply]
      by_cases hij : i = j'.succ
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left ⟨j'.succ.2, rfl⟩]
      · have hne : j'.1 + 1 ≠ i.1 := fun h ↦
          hij (Fin.ext (by rw [Fin.val_succ]; exact h.symm))
        rw [ite_eq_right hij, ite_eq_right (fun h ↦ hne h.2.symm)]

/-- Greedy bounded allocation of a finite set `Z` into pairwise disjoint subsets indexed by `I`,
each of cardinality at most `cap u`, whenever `Z.card ≤ ∑ u ∈ I, cap u`. -/
private lemma exists_disjoint_subfinsets_card_le {α ι : Type*} [DecidableEq α]
    (Z : Finset α) (I : Finset ι) (cap : ι → ℕ)
    (hcap : Z.card ≤ ∑ u ∈ I, cap u) :
    ∃ S : ι → Finset α,
      (∀ u ∈ I, (S u).card ≤ cap u) ∧
      (∀ u ∈ I, S u ⊆ Z) ∧
      (∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ ≠ u₂ → Disjoint (S u₁) (S u₂)) ∧
      Z ⊆ I.biUnion S := by
  classical
  induction I using Finset.induction_on generalizing Z with
  | empty =>
    rw [Finset.sum_empty, Nat.le_zero, Finset.card_eq_zero] at hcap
    subst hcap
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp⟩
  | @insert u I hu ih =>
    rw [Finset.sum_insert hu] at hcap
    obtain ⟨Su, hSu_sub, hSu_card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_left Z.card (cap u))
    have hrem_card : (Z \ Su).card ≤ ∑ v ∈ I, cap v := by
      rw [Finset.card_sdiff_of_subset hSu_sub, hSu_card]
      omega
    obtain ⟨S', hS'_cap, hS'_sub, hS'_disj, hS'_cov⟩ := ih (Z \ Su) hrem_card
    refine ⟨fun v ↦ if v = u then Su else S' v, ?_, ?_, ?_, ?_⟩
    · intro v hv
      dsimp only
      rcases Finset.mem_insert.mp hv with rfl | hvI
      · rw [ite_eq_left rfl, hSu_card]
        exact Nat.min_le_right _ _
      · have hne : v ≠ u := fun h ↦ hu (h ▸ hvI)
        rw [ite_eq_right hne]
        exact hS'_cap v hvI
    · intro v hv
      dsimp only
      rcases Finset.mem_insert.mp hv with rfl | hvI
      · rw [ite_eq_left rfl]; exact hSu_sub
      · have hne : v ≠ u := fun h ↦ hu (h ▸ hvI)
        rw [ite_eq_right hne]
        exact (hS'_sub v hvI).trans Finset.sdiff_subset
    · intro v₁ hv₁ v₂ hv₂ hne
      dsimp only
      rcases Finset.mem_insert.mp hv₁ with rfl | hv₁I <;>
        rcases Finset.mem_insert.mp hv₂ with rfl | hv₂I
      · exact False.elim (hne rfl)
      · have hne₂ : v₂ ≠ v₁ := fun h ↦ hu (h ▸ hv₂I)
        rw [ite_eq_left rfl, ite_eq_right hne₂]
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (hS'_sub v₂ hv₂I hx₂)).2 hx₁
      · have hne₁ : v₁ ≠ v₂ := fun h ↦ hu (h ▸ hv₁I)
        rw [ite_eq_right hne₁, ite_eq_left rfl]
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (hS'_sub v₁ hv₁I hx₁)).2 hx₂
      · have hne₁ : v₁ ≠ u := fun h ↦ hu (h ▸ hv₁I)
        have hne₂ : v₂ ≠ u := fun h ↦ hu (h ▸ hv₂I)
        rw [ite_eq_right hne₁, ite_eq_right hne₂]
        exact hS'_disj v₁ hv₁I v₂ hv₂I hne
    · intro x hx
      by_cases hxSu : x ∈ Su
      · refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_insert_self u I, ?_⟩
        rw [ite_eq_left rfl]; exact hxSu
      · obtain ⟨v, hvI, hxv⟩ := Finset.mem_biUnion.mp (hS'_cov (Finset.mem_sdiff.mpr ⟨hx, hxSu⟩))
        have hne : v ≠ u := fun h ↦ hu (h ▸ hvI)
        refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_of_mem hvI, ?_⟩
        rw [ite_eq_right hne]; exact hxv

end BlockHelpers

/-! ### 2. Main Theorem (Theorem 2.7 and Introduction Theorem) -/

section MainTheorem

/-- Constructive sufficient half of Theorem 2.7 for $2 \le k$: if $A \in M_n(F)$ has
$\mathrm{rank}(A) \ge n / k$, then $A = U + N$ with $U$ invertible and $N^k = 0$. -/
private theorem exists_isUnit_add_pow_eq_zero_of_two_le_k {F : Type*} [Field F]
    {n k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin n) (Fin n) F)
    (hrank : (n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ)) :
    ∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ N ^ k = 0 ∧ A = U + N := by
  classical
  obtain ⟨m, p, e, hdim, hpe, hsim⟩ := Matrix.exists_isSimilar_sigmaBlockDiag_companion A
  let d : Fin m → ℕ := fun i ↦ (p i ^ e i).natDegree
  let M : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F :=
    fun i ↦ Matrix.companion (d i) (p i ^ e i)
  let D : Matrix (Fin n) (Fin n) F := Matrix.sigmaBlockDiag d hdim M
  have htrich (i : Fin m) :
      (p i ^ e i).coeff 0 ≠ 0 ∨ (p i = Polynomial.X ∧ e i = 1) ∨ (p i = Polynomial.X ∧ 2 ≤ e i) :=
    Polynomial.monic_irreducible_pow_trichotomy (hpe i).1 (hpe i).2.1 (hpe i).2.2
  let I₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ (p i ^ e i).coeff 0 ≠ 0
  let I₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ (p i ^ e i).coeff 0 = 0 ∧ e i = 1
  let I₃ : Finset (Fin m) := Finset.univ.filter fun i ↦ (p i ^ e i).coeff 0 = 0 ∧ 2 ≤ e i
  have hI₁_spec {i : Fin m} (hi : i ∈ I₁) :
      1 ≤ d i ∧ IsUnit (M i) ∧ (M i).rank = d i := by
    have hc0 : (p i ^ e i).coeff 0 ≠ 0 := (Finset.mem_filter.mp hi).2
    have hdeg_pos : 1 ≤ d i := by
      dsimp [d]
      rw [Polynomial.natDegree_pow]
      have hp_pos : 1 ≤ (p i).natDegree := (hpe i).2.1.natDegree_pos
      have he_pos : 1 ≤ e i := (hpe i).2.2
      exact Nat.mul_pos he_pos hp_pos
    obtain ⟨t', ht'⟩ : ∃ t', d i = t' + 1 := ⟨d i - 1, (Nat.sub_add_cancel hdeg_pos).symm⟩
    refine ⟨hdeg_pos, ?_, ?_⟩
    · dsimp [M]; rw [ht']; exact Matrix.isUnit_companion_of_coeff_zero_ne_zero hc0
    · dsimp [M]; rw [ht']; exact Matrix.rank_companion_of_coeff_zero_ne_zero hc0
  have hI₂_spec {i : Fin m} (hi : i ∈ I₂) :
      p i = Polynomial.X ∧ e i = 1 ∧ d i = 1 ∧ M i = 0 ∧ (M i).rank = 0 := by
    obtain ⟨hc0, he1⟩ := (Finset.mem_filter.mp hi).2
    rcases htrich i with hc | ⟨hpX, _⟩ | ⟨_, he2⟩
    · exact False.elim (hc hc0)
    · have hd1 : d i = 1 := by dsimp [d]; rw [hpX, he1, pow_one, Polynomial.natDegree_X]
      have hM0 : M i = 0 := by
        dsimp [M]
        have hpeX : p i ^ e i = Polynomial.X := by rw [hpX, he1, pow_one]
        rw [hd1, hpeX, Matrix.companion_one_X]
      refine ⟨hpX, he1, hd1, hM0, ?_⟩
      rw [hM0, Matrix.rank_zero]
    · omega
  have hI₃_spec {i : Fin m} (hi : i ∈ I₃) :
      p i = Polynomial.X ∧ 2 ≤ e i ∧ d i = e i ∧
        M i = nilpotentSubdiagBlock F (d i) (d i) ∧ (M i).rank = d i - 1 := by
    obtain ⟨hc0, he2⟩ := (Finset.mem_filter.mp hi).2
    rcases htrich i with hc | ⟨_, he1⟩ | ⟨hpX, _⟩
    · exact False.elim (hc hc0)
    · omega
    · have hde : d i = e i := by dsimp [d]; rw [hpX, Polynomial.natDegree_X_pow]
      have hpeX : p i ^ e i = Polynomial.X ^ d i := by rw [hpX, hde]
      have hM_eq : M i = nilpotentSubdiagBlock F (d i) (d i) := by
        dsimp [M]; rw [hpeX]; exact companion_X_pow_eq_nilpotentSubdiagBlock F (d i)
      obtain ⟨t', ht'⟩ : ∃ t', d i = t' + 1 := ⟨d i - 1, by omega⟩
      have hMrank : (M i).rank = d i - 1 := by
        dsimp [M]; rw [hpeX, ht', Matrix.rank_companion_X_pow]; omega
      exact ⟨hpX, he2, hde, hM_eq, hMrank⟩
  have hpart_cov : ∀ i : Fin m, i ∈ I₁ ∨ i ∈ I₂ ∨ i ∈ I₃ := fun i ↦ by
    by_cases hc0 : (p i ^ e i).coeff 0 = 0
    · by_cases he1 : e i = 1
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc0, he1⟩))
      · have he_pos := (hpe i).2.2
        exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc0, by omega⟩))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc0⟩)
  have hdisj₁₂ : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hdisj₁₃ : Disjoint I₁ I₃ := Finset.disjoint_left.mpr fun i h1 h3 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h3).2.1
  have hdisj₂₃ : Disjoint I₂ I₃ := Finset.disjoint_left.mpr fun i h2 h3 ↦ by
    have := (Finset.mem_filter.mp h2).2.2
    have := (Finset.mem_filter.mp h3).2.2
    omega
  let I : Finset (Fin m) := I₁ ∪ I₃
  have hdisjI₂ : Disjoint I I₂ := Finset.disjoint_union_left.mpr ⟨hdisj₁₂, hdisj₂₃.symm⟩
  have huniv_eq : (Finset.univ : Finset (Fin m)) = I ∪ I₂ := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, I, true_iff]
    rcases hpart_cov i with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  have hArank : A.rank = ∑ i, (M i).rank := by
    rw [hsim.rank_eq, Matrix.rank_sigmaBlockDiag]
  have hn_split : n = (∑ i ∈ I₁, d i) + I₂.card + ∑ j ∈ I₃, d j := by
    calc n = ∑ i : Fin m, d i := hdim.symm
      _ = (∑ u ∈ I, d u) + ∑ x ∈ I₂, d x := by
          rw [← Finset.sum_union hdisjI₂, ← huniv_eq]
      _ = (∑ i ∈ I₁, d i) + (∑ j ∈ I₃, d j) + ∑ x ∈ I₂, 1 := by
          rw [Finset.sum_union hdisj₁₃]
          congr 1
          exact Finset.sum_congr rfl fun x hx ↦ (hI₂_spec hx).2.2.1
      _ = (∑ i ∈ I₁, d i) + I₂.card + ∑ j ∈ I₃, d j := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]; ring
  have hr_split : A.rank = (∑ i ∈ I₁, d i) + ∑ j ∈ I₃, (d j - 1) := by
    calc A.rank = (∑ u ∈ I, (M u).rank) + ∑ x ∈ I₂, (M x).rank := by
          rw [hArank, ← Finset.sum_union hdisjI₂, ← huniv_eq]
      _ = (∑ i ∈ I₁, d i) + (∑ j ∈ I₃, (d j - 1)) + ∑ _x ∈ I₂, 0 := by
          rw [Finset.sum_union hdisj₁₃]
          congr 1
          · congr 1
            · exact Finset.sum_congr rfl fun i hi ↦ (hI₁_spec hi).2.2
            · exact Finset.sum_congr rfl fun j hj ↦ (hI₃_spec hj).2.2.2.2
          · exact Finset.sum_congr rfl fun x hx ↦ (hI₂_spec hx).2.2.2.2
      _ = (∑ i ∈ I₁, d i) + ∑ j ∈ I₃, (d j - 1) := by simp
  let cap : Fin m → ℕ := fun u ↦
    if u ∈ I₁ then d u * (k - 1) else (k - 2) + (d u - 2) * (k - 1)
  have hcard3 : I₃.card = ∑ _j ∈ I₃, 1 := by simp
  have hcap_sum : (∑ u ∈ I, cap u) + I₃.card = A.rank * (k - 1) := by
    rw [Finset.sum_union hdisj₁₃]
    have hsum1 : ∑ i ∈ I₁, cap i = (∑ i ∈ I₁, d i) * (k - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [cap]; rw [ite_eq_left hi]
    have hsum3 : (∑ j ∈ I₃, cap j) + I₃.card = (∑ j ∈ I₃, (d j - 1)) * (k - 1) := by
      rw [Finset.sum_mul, hcard3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hdj : 2 ≤ d j := by
        have := (hI₃_spec hj).2.1; have := (hI₃_spec hj).2.2.1; omega
      dsimp [cap]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj₁₃ hj)]
      have h1 : d j - 1 = (d j - 2) + 1 := by omega
      have h2 : k = (k - 2) + 2 := by omega
      have h3 : k - 1 = (k - 2) + 1 := by omega
      rw [h1, h3]; ring
    rw [hsum1, add_assoc, hsum3, ← Nat.add_mul, ← hr_split]
  have hsum3_le : ∑ j ∈ I₃, d j = (∑ j ∈ I₃, (d j - 1)) + I₃.card := by
    rw [hcard3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdj : 2 ≤ d j := by
      have := (hI₃_spec hj).2.1; have := (hI₃_spec hj).2.2.1; omega
    omega
  have hn_le_rk : n ≤ A.rank * k := by
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hq : (n : ℚ) ≤ (A.rank : ℚ) * (k : ℚ) := (div_le_iff₀ hk_pos).mp hrank
    exact_mod_cast hq
  have hAk : A.rank * k = A.rank + A.rank * (k - 1) := by
    have hk_eq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk_eq]
    rw [Nat.mul_add, Nat.mul_one]
  have hI₂_cap : I₂.card ≤ ∑ u ∈ I, cap u := by omega
  obtain ⟨S, hS_cap, hS_sub, hS_disj, hS_cov⟩ :=
    exists_disjoint_subfinsets_card_le I₂ I cap hI₂_cap
  have hI₂_eq_biUnion : I₂ = I.biUnion S :=
    Finset.Subset.antisymm hS_cov (Finset.biUnion_subset.mpr hS_sub)
  have hI₂_card_sum : I₂.card = ∑ u ∈ I, (S u).card := by
    rw [hI₂_eq_biUnion, Finset.card_biUnion hS_disj]
  let eI : Fin I.card ≃ I := I.equivFin.symm
  let gSize : Fin I.card → ℕ := fun idxI ↦ d (eI idxI).1 + (S (eI idxI).1).card
  have hGsum : ∑ idxI : Fin I.card, gSize idxI = n := by
    change ∑ idxI : Fin I.card, (d (eI idxI).1 + (S (eI idxI).1).card) = n
    rw [Equiv.sum_comp eI (fun u : I ↦ d u.1 + (S u.1).card),
      Finset.sum_coe_sort I (fun u ↦ d u + (S u).card), Finset.sum_add_distrib,
      ← hI₂_card_sum]
    have hI_sum : (∑ x ∈ I, d x) + ∑ x ∈ I₂, d x = n := by
      rw [← Finset.sum_union hdisjI₂, ← huniv_eq, hdim]
    have hI₂_d : ∑ x ∈ I₂, d x = I₂.card := by
      calc ∑ x ∈ I₂, d x = ∑ _x ∈ I₂, 1 := Finset.sum_congr rfl fun x hx ↦ (hI₂_spec hx).2.2.1
        _ = I₂.card := by simp
    omega
  let G_mat : ∀ idxI : Fin I.card, Matrix (Fin (gSize idxI)) (Fin (gSize idxI)) F := fun idxI ↦
    if (eI idxI).1 ∈ I₁ then
      companionWithZeroBlocks F (gSize idxI) (d (eI idxI).1) (p (eI idxI).1 ^ e (eI idxI).1)
    else nilpotentSubdiagBlock F (gSize idxI) (d (eI idxI).1)
  have hG_block_eq (idxI : Fin I.card) (y₁ y₂ : Fin (gSize idxI)) :
      G_mat idxI y₁ y₂ =
        if hy : y₁.1 < d (eI idxI).1 ∧ y₂.1 < d (eI idxI).1 then
          M (eI idxI).1 ⟨y₁.1, hy.1⟩ ⟨y₂.1, hy.2⟩
        else 0 := by
    dsimp [G_mat]
    by_cases hu1 : (eI idxI).1 ∈ I₁
    · rw [ite_eq_left hu1, companionWithZeroBlocks_def, topLeftBlock_def, Matrix.of_apply]
      by_cases hy : y₁.1 < d (eI idxI).1 ∧ y₂.1 < d (eI idxI).1
      · rw [dite_eq_left hy, dite_eq_left hy.1, dite_eq_left hy.2]
      · rw [dite_eq_right hy]
        by_cases hy1 : y₁.1 < d (eI idxI).1
        · have hy2 : ¬ y₂.1 < d (eI idxI).1 := fun h2 ↦ hy ⟨hy1, h2⟩
          rw [dite_eq_left hy1, dite_eq_right hy2]
        · rw [dite_eq_right hy1]
    · rw [ite_eq_right hu1]
      have hu3 : (eI idxI).1 ∈ I₃ := Or.resolve_left (Finset.mem_union.mp (eI idxI).2) hu1
      have hM_sub := (hI₃_spec hu3).2.2.2.1
      by_cases hy : y₁.1 < d (eI idxI).1 ∧ y₂.1 < d (eI idxI).1
      · rw [dite_eq_left hy, hM_sub, nilpotentSubdiagBlock_apply, nilpotentSubdiagBlock_apply]
      · rw [dite_eq_right hy, nilpotentSubdiagBlock_apply, ite_eq_right (by omega)]
  have hI₂_owner : ∀ x ∈ I₂, ∃! u : I, x ∈ S u.1 := fun x hx ↦ by
    obtain ⟨u, huI, hxu⟩ := Finset.mem_biUnion.mp (hS_cov hx)
    refine ⟨⟨u, huI⟩, hxu, fun v hxv ↦ Subtype.ext ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj v.1 v.2 u huI hne) hxv hxu
  let owner : ∀ x ∈ I₂, I := fun x hx ↦ Classical.choose (hI₂_owner x hx)
  have howner_mem {x : Fin m} (hx : x ∈ I₂) : x ∈ S (owner x hx).1 :=
    (Classical.choose_spec (hI₂_owner x hx)).1
  have howner_uniq {x : Fin m} (hx : x ∈ I₂) {u : I} (hxu : x ∈ S u.1) : u = owner x hx :=
    (Classical.choose_spec (hI₂_owner x hx)).2 u hxu
  let e_src : (Σ i : Fin m, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hdim)
  let e_tgt : (Σ idxI : Fin I.card, Fin (gSize idxI)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hGsum)
  let φ : (Σ i : Fin m, Fin (d i)) → (Σ idxI : Fin I.card, Fin (gSize idxI)) := fun ⟨i, x⟩ ↦
    if hi : i ∈ I then
      let idxI := eI.symm ⟨i, hi⟩
      ⟨idxI, ⟨x.1, by
        have h_eq : (eI idxI).1 = i := congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)
        dsimp [gSize]; rw [h_eq]; exact Nat.lt_add_right _ x.2⟩⟩
    else
      have hx2 : i ∈ I₂ := Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i)) hi
      let u := owner i hx2
      let idxI := eI.symm u
      let idx := ((S u.1).orderIsoOfFin rfl).symm ⟨i, howner_mem hx2⟩
      ⟨idxI, ⟨d u.1 + idx.1, by
        have h_eq : (eI idxI).1 = u.1 := congrArg Subtype.val (eI.apply_symm_apply u)
        dsimp [gSize]; rw [h_eq]; exact Nat.add_lt_add_left idx.2 (d u.1)⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    dsimp [φ] at heq
    by_cases hi₁ : i₁ ∈ I <;> by_cases hi₂ : i₂ ∈ I
    · rw [dite_eq_left hi₁, dite_eq_left hi₂] at heq
      have hidx : eI.symm ⟨i₁, hi₁⟩ = eI.symm ⟨i₂, hi₂⟩ := congrArg Sigma.fst heq
      have hi12 : i₁ = i₂ := congrArg Subtype.val (eI.symm.injective hidx)
      subst hi12
      have hx12 : x₁.1 = x₂.1 := by
        have hval := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) heq
        exact hval
      exact congrArg (Sigma.mk i₁) (Fin.ext hx12)
    · rw [dite_eq_left hi₁, dite_eq_right hi₂] at heq
      exfalso
      have hx2₂ : i₂ ∈ I₂ :=
        Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₂)) hi₂
      have hidx : eI.symm ⟨i₁, hi₁⟩ = eI.symm (owner i₂ hx2₂) := congrArg Sigma.fst heq
      have hu_eq : (⟨i₁, hi₁⟩ : I) = owner i₂ hx2₂ := eI.symm.injective hidx
      have hval := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) heq
      dsimp at hval
      have hi1_eq : i₁ = (owner i₂ hx2₂).1 := congrArg Subtype.val hu_eq
      have hd_eq : d i₁ = d (owner i₂ hx2₂).1 := congrArg d hi1_eq
      have hx1_lt := x₁.2
      omega
    · rw [dite_eq_right hi₁, dite_eq_left hi₂] at heq
      exfalso
      have hx2₁ : i₁ ∈ I₂ :=
        Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₁)) hi₁
      have hidx : eI.symm (owner i₁ hx2₁) = eI.symm ⟨i₂, hi₂⟩ := congrArg Sigma.fst heq
      have hu_eq : owner i₁ hx2₁ = ⟨i₂, hi₂⟩ := eI.symm.injective hidx
      have hval := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) heq
      dsimp at hval
      have hi2_eq : (owner i₁ hx2₁).1 = i₂ := congrArg Subtype.val hu_eq
      have hd_eq : d (owner i₁ hx2₁).1 = d i₂ := congrArg d hi2_eq
      have hx2_lt := x₂.2
      omega
    · rw [dite_eq_right hi₁, dite_eq_right hi₂] at heq
      have hx2₁ : i₁ ∈ I₂ :=
        Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₁)) hi₁
      have hx2₂ : i₂ ∈ I₂ :=
        Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₂)) hi₂
      have hu_eq : owner i₁ hx2₁ = owner i₂ hx2₂ := eI.symm.injective (congrArg Sigma.fst heq)
      have hval := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) heq
      dsimp at hval
      have hsub12 : (⟨i₁, howner_mem hx2₁⟩ : S (owner i₁ hx2₁).1) =
          ⟨i₂, hu_eq ▸ howner_mem hx2₂⟩ := by
        apply ((S (owner i₁ hx2₁).1).orderIsoOfFin rfl).symm.injective
        ext
        generalize_proofs hp1 hp2 hp3
        have hd_own : d (owner i₁ hx2₁).1 = d (owner i₂ hx2₂).1 :=
          congrArg (fun u : I ↦ d u.1) hu_eq
        have h_jq :
            (((S (owner i₂ hx2₂).1).orderIsoOfFin rfl).symm ⟨i₂, howner_mem hx2₂⟩).1 =
              (((S (owner i₁ hx2₁).1).orderIsoOfFin hp1).symm ⟨i₂, hp3⟩).1 := by
          generalize_proofs hp4 hp5
          revert hp1 hp3 hp4 hp5
          rw [hu_eq]
          intro _ _ _ _
          rfl
        omega
      have hi12 : i₁ = i₂ := congrArg Subtype.val hsub12
      subst hi12
      have hd1 : d i₁ = 1 := (hI₂_spec hx2₁).2.2.1
      have hx12 : x₁.1 = x₂.1 := by have := x₁.2; have := x₂.2; omega
      exact congrArg (Sigma.mk i₁) (Fin.ext hx12)
  have fin_heq : ∀ {a b : Fin I.card} (h : a = b) (x : Fin (gSize a)) (y : Fin (gSize b)),
      x.1 = y.1 → x ≍ y := by
    rintro a _ rfl x y hxy
    exact heq_of_eq (Fin.ext hxy)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨idxI, y⟩
    by_cases hy : y.1 < d (eI idxI).1
    · refine ⟨⟨(eI idxI).1, ⟨y.1, hy⟩⟩, ?_⟩
      dsimp [φ]
      rw [dite_eq_left (eI idxI).2]
      have hidx_eq : eI.symm ⟨(eI idxI).1, (eI idxI).2⟩ = idxI := eI.symm_apply_apply idxI
      exact Sigma.ext hidx_eq (fin_heq hidx_eq _ _ rfl)
    · have hy_lt : y.1 - d (eI idxI).1 < (S (eI idxI).1).card := by
        have := y.2; dsimp [gSize] at this; omega
      set z := (S (eI idxI).1).orderIsoOfFin rfl ⟨y.1 - d (eI idxI).1, hy_lt⟩ with hz_def
      have hz2 : z.1 ∈ I₂ := hS_sub (eI idxI).1 (eI idxI).2 z.2
      have hz_not_I : z.1 ∉ I := Finset.disjoint_right.mp hdisjI₂ hz2
      refine ⟨⟨z.1, ⟨0, by rw [(hI₂_spec hz2).2.2.1]; omega⟩⟩, ?_⟩
      dsimp [φ]
      rw [dite_eq_right hz_not_I]
      have hu_eq : eI idxI = owner z.1 hz2 := howner_uniq hz2 z.2
      have hsub_idx : ((S (owner z.1 hz2).1).orderIsoOfFin rfl).symm ⟨z.1, howner_mem hz2⟩ =
          ⟨y.1 - d (eI idxI).1, by rw [← hu_eq]; exact hy_lt⟩ := by
        apply ((S (owner z.1 hz2).1).orderIsoOfFin rfl).injective
        rw [OrderIso.apply_symm_apply]
        ext
        generalize_proofs hp1 hp2 hp3; revert hp1 hp2 hp3; rw [← hu_eq]; intro _ _ _; rfl
      have hidx_eq : eI.symm (owner z.1 hz2) = idxI := by rw [← hu_eq, eI.symm_apply_apply]
      refine Sigma.ext hidx_eq (fin_heq hidx_eq _ _ ?_)
      dsimp
      rw [hsub_idx]
      dsimp
      rw [← hu_eq]
      omega
  let φEquiv : (Σ i : Fin m, Fin (d i)) ≃ (Σ idxI : Fin I.card, Fin (gSize idxI)) :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let σ : Fin n ≃ Fin n := e_src.symm.trans (φEquiv.trans e_tgt)
  let D_grp : Matrix (Fin n) (Fin n) F := Matrix.sigmaBlockDiag gSize hGsum G_mat
  have hD_reindex : D.reindex σ σ = D_grp := by
    ext a b
    obtain ⟨p₁, hp₁⟩ := e_src.surjective (σ.symm a)
    obtain ⟨p₂, hp₂⟩ := e_src.surjective (σ.symm b)
    have ha_eq : a = e_tgt (φ p₁) := by
      have h := Equiv.apply_symm_apply σ a
      rw [← h, ← hp₁]; simp [σ, φEquiv]; rfl
    have hb_eq : b = e_tgt (φ p₂) := by
      have h := Equiv.apply_symm_apply σ b
      rw [← h, ← hp₂]; simp [σ, φEquiv]; rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hp₁, ← hp₂, ha_eq, hb_eq]
    obtain ⟨i₁, x₁⟩ := p₁
    obtain ⟨i₂, x₂⟩ := p₂
    dsimp [D, D_grp, e_src, e_tgt]
    simp only [finCongr_apply]
    by_cases hi12 : i₁ = i₂
    · subst hi12
      rw [Matrix.sigmaBlockDiag_apply_same]
      dsimp [φ]
      by_cases hi₁ : i₁ ∈ I
      · simp only [dite_eq_left hi₁]
        rw [Matrix.sigmaBlockDiag_apply_same, hG_block_eq]
        have h_eq : (eI (eI.symm ⟨i₁, hi₁⟩)).1 = i₁ :=
          congrArg Subtype.val (eI.apply_symm_apply ⟨i₁, hi₁⟩)
        have hx_lt : x₁.1 < d (eI (eI.symm ⟨i₁, hi₁⟩)).1 ∧
            x₂.1 < d (eI (eI.symm ⟨i₁, hi₁⟩)).1 := by
          rw [h_eq]; exact ⟨x₁.2, x₂.2⟩
        rw [dite_eq_left hx_lt]
        generalize_proofs h1 h2 h3 h4
        revert h1 h2 h3 h4
        rw [h_eq]
        intro _ _ _ _
        rfl
      · simp only [dite_eq_right hi₁]
        rw [Matrix.sigmaBlockDiag_apply_same, hG_block_eq]
        have hx2₁ : i₁ ∈ I₂ :=
          Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₁)) hi₁
        have hM0 : M i₁ = 0 := (hI₂_spec hx2₁).2.2.2.1
        have hu_eq : (eI (eI.symm (owner i₁ hx2₁))).1 = (owner i₁ hx2₁).1 :=
          congrArg Subtype.val (eI.apply_symm_apply _)
        have hnot_lt : ¬ (d (owner i₁ hx2₁).1 +
            (((S (owner i₁ hx2₁).1).orderIsoOfFin rfl).symm ⟨i₁, howner_mem hx2₁⟩).1 <
              d (eI (eI.symm (owner i₁ hx2₁))).1 ∧
            d (owner i₁ hx2₁).1 +
            (((S (owner i₁ hx2₁).1).orderIsoOfFin rfl).symm ⟨i₁, howner_mem hx2₁⟩).1 <
              d (eI (eI.symm (owner i₁ hx2₁))).1) := by rw [hu_eq]; omega
        rw [dite_eq_right hnot_lt, hM0, Matrix.zero_apply]
    · rw [Matrix.sigmaBlockDiag_apply_ne d hdim M hi12]
      by_cases hgrp : (φ ⟨i₁, x₁⟩).1 = (φ ⟨i₂, x₂⟩).1
      · rcases hφ₁ : φ ⟨i₁, x₁⟩ with ⟨idx₁, y₁⟩
        rcases hφ₂ : φ ⟨i₂, x₂⟩ with ⟨idx₂, y₂⟩
        rw [hφ₁, hφ₂] at hgrp
        subst hgrp
        rw [Matrix.sigmaBlockDiag_apply_same, hG_block_eq]
        have hnot_both : ¬ (y₁.1 < d (eI idx₁).1 ∧ y₂.1 < d (eI idx₁).1) := by
          rintro ⟨hy1, hy2⟩
          have hi₁_I : i₁ ∈ I := by
            by_contra hni₁
            have hx2₁ : i₁ ∈ I₂ :=
              Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₁)) hni₁
            have h_y1 := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) hφ₁
            dsimp [φ] at h_y1
            rw [dite_eq_right hni₁] at h_y1
            have hu_eq : (eI (eI.symm (owner i₁ hx2₁))).1 = (owner i₁ hx2₁).1 :=
              congrArg Subtype.val (eI.apply_symm_apply (owner i₁ hx2₁))
            have hidx_eq : idx₁ = eI.symm (owner i₁ hx2₁) := by
              have h := congrArg Sigma.fst hφ₁
              dsimp [φ] at h; rw [dite_eq_right hni₁] at h; exact h.symm
            have hd_idx1 : d (eI idx₁).1 = d (owner i₁ hx2₁).1 := by
              rw [← hu_eq]; exact congrArg (fun idx : Fin I.card ↦ d (eI idx).1) hidx_eq
            dsimp at hy1 h_y1
            omega
          have hi₂_I : i₂ ∈ I := by
            by_contra hni₂
            have hx2₂ : i₂ ∈ I₂ :=
              Or.resolve_left (Finset.mem_union.mp (huniv_eq ▸ Finset.mem_univ i₂)) hni₂
            have h_y2 := congrArg (fun p : Σ idxI, Fin (gSize idxI) ↦ p.2.1) hφ₂
            dsimp [φ] at h_y2
            rw [dite_eq_right hni₂] at h_y2
            have hu_eq : (eI (eI.symm (owner i₂ hx2₂))).1 = (owner i₂ hx2₂).1 :=
              congrArg Subtype.val (eI.apply_symm_apply (owner i₂ hx2₂))
            have hidx_eq : idx₁ = eI.symm (owner i₂ hx2₂) := by
              have h := congrArg Sigma.fst hφ₂
              dsimp [φ] at h; rw [dite_eq_right hni₂] at h; exact h.symm
            have hd_idx2 : d (eI idx₁).1 = d (owner i₂ hx2₂).1 := by
              rw [← hu_eq]; exact congrArg (fun idx : Fin I.card ↦ d (eI idx).1) hidx_eq
            dsimp at hy2 h_y2
            omega
          have h1 : idx₁ = eI.symm ⟨i₁, hi₁_I⟩ := by
            have h := congrArg Sigma.fst hφ₁
            dsimp [φ] at h; rw [dite_eq_left hi₁_I] at h; exact h.symm
          have h2 : idx₁ = eI.symm ⟨i₂, hi₂_I⟩ := by
            have h := congrArg Sigma.fst hφ₂
            dsimp [φ] at h; rw [dite_eq_left hi₂_I] at h; exact h.symm
          exact hi12 (congrArg Subtype.val (eI.symm.injective (h1.symm.trans h2)))
        rw [dite_eq_right hnot_both]
      · exact (Matrix.sigmaBlockDiag_apply_ne gSize hGsum G_mat hgrp _ _).symm
  have hblock_pert (idxI : Fin I.card) :
      ∃ N_u : Matrix (Fin (gSize idxI)) (Fin (gSize idxI)) F,
        N_u ^ k = 0 ∧ IsUnit (G_mat idxI + N_u) := by
    dsimp [G_mat]
    by_cases hu1 : (eI idxI).1 ∈ I₁
    · rw [ite_eq_left hu1]
      have hcap_u : (S (eI idxI).1).card ≤ d (eI idxI).1 * (k - 1) := by
        have h := hS_cap (eI idxI).1 (eI idxI).2; dsimp [cap] at h; rwa [ite_eq_left hu1] at h
      have hdeg_pos : 1 ≤ d (eI idxI).1 := (hI₁_spec hu1).1
      have hdeg_le : d (eI idxI).1 ≤ gSize idxI := Nat.le_add_right _ _
      have hsub_le : gSize idxI - d (eI idxI).1 ≤ d (eI idxI).1 * (k - 1) := by
        dsimp [gSize]; omega
      exact exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks (k := k) (by omega)
        hdeg_pos hdeg_le (Finset.mem_filter.mp hu1).2 hsub_le
    · rw [ite_eq_right hu1]
      have hu3 : (eI idxI).1 ∈ I₃ := Or.resolve_left (Finset.mem_union.mp (eI idxI).2) hu1
      have hcap_u : (S (eI idxI).1).card ≤ (k - 2) + (d (eI idxI).1 - 2) * (k - 1) := by
        have h := hS_cap (eI idxI).1 (eI idxI).2; dsimp [cap] at h
        rwa [ite_eq_right (Finset.disjoint_right.mp hdisj₁₃ hu3)] at h
      have ht2 : 2 ≤ d (eI idxI).1 := by
        have := (hI₃_spec hu3).2.1; have := (hI₃_spec hu3).2.2.1; omega
      have htn : d (eI idxI).1 ≤ gSize idxI := Nat.le_add_right _ _
      have hsub_le : gSize idxI - d (eI idxI).1 ≤ (k - 2) + (d (eI idxI).1 - 2) * (k - 1) := by
        dsimp [gSize]; omega
      exact exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock hk ht2 htn hsub_le
  choose N_blk hN_blk_pow hU_blk_unit using hblock_pert
  let N_grp : Matrix (Fin n) (Fin n) F := Matrix.sigmaBlockDiag gSize hGsum N_blk
  let U_grp : Matrix (Fin n) (Fin n) F :=
    Matrix.sigmaBlockDiag gSize hGsum (fun idxI ↦ G_mat idxI + N_blk idxI)
  have hN_grp_pow : N_grp ^ k = 0 := by
    dsimp [N_grp]
    rw [← Matrix.sigmaBlockDiag_pow]
    have hzero_fn : (fun idxI : Fin I.card ↦ N_blk idxI ^ k) = fun _ ↦ 0 := funext hN_blk_pow
    rw [hzero_fn]
    ext a b
    simp [Matrix.sigmaBlockDiag_def, Matrix.blockDiagonal']
  have hU_grp_unit : IsUnit U_grp := isUnit_sigmaBlockDiag gSize hGsum _ hU_blk_unit
  have hD_grp_eq : D_grp = U_grp + (-N_grp) := by
    ext a b
    simp only [D_grp, U_grp, N_grp, Matrix.add_apply, Matrix.neg_apply,
      Matrix.sigmaBlockDiag_def, Matrix.blockDiagonal', Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply]
    split_ifs <;> simp
  let U_D : Matrix (Fin n) (Fin n) F := U_grp.reindex σ.symm σ.symm
  let N_D : Matrix (Fin n) (Fin n) F := (-N_grp).reindex σ.symm σ.symm
  have hD_eq : D = U_D + N_D := by
    have h1 : D = D_grp.reindex σ.symm σ.symm := by
      rw [← hD_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_submatrix]
      simp
    rw [h1, hD_grp_eq]
    ext a b
    simp [U_D, N_D, Matrix.reindex_apply]
  have hU_D_unit : IsUnit U_D := by
    refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ ?_
    have hv' : U_grp *ᵥ (fun b ↦ v (σ.symm b)) = 0 := by
      ext a
      have ha := congrFun hv (σ.symm a)
      dsimp [U_D] at ha
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.submatrix_apply] at ha ⊢
      rw [← σ.sum_comp]
      simpa using ha
    have hv0 := (Matrix.mulVec_injective_iff_isUnit.mpr hU_grp_unit)
      (hv'.trans (Matrix.mulVec_zero U_grp).symm)
    ext a
    have ha := congrFun hv0 (σ a)
    simpa using ha
  have hreindex_pow (X : Matrix (Fin n) (Fin n) F) (m' : ℕ) :
      (X.reindex σ.symm σ.symm) ^ m' = (X ^ m').reindex σ.symm σ.symm := by
    induction m' with
    | zero =>
      ext a b
      simp [Matrix.reindex_apply, Matrix.one_apply]
    | succ m' ih =>
      rw [pow_succ, ih, pow_succ]
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm]
      rw [← σ.sum_comp (fun j ↦ (X ^ m') (σ a) j * X j (σ b))]
  have hN_D_pow : N_D ^ k = 0 := by
    change ((-N_grp).reindex σ.symm σ.symm) ^ k = 0
    rw [hreindex_pow, neg_pow, hN_grp_pow, mul_zero]
    ext a b
    simp [Matrix.reindex_apply]
  obtain ⟨P, hP⟩ := hsim
  have hA_conj : A = P.inv * D * P.val := by
    calc A = P.inv * (P.val * A * P.inv) * P.val := by simp [mul_assoc]
      _ = P.inv * D * P.val := by rw [hP]
  have hconj_pow (X : Matrix (Fin n) (Fin n) F) (m' : ℕ) :
      (P.inv * X * P.val) ^ m' = P.inv * (X ^ m') * P.val := by
    induction m' with
    | zero => simp [mul_assoc]
    | succ m' ih =>
      rw [pow_succ, ih, pow_succ]
      calc P.inv * X ^ m' * P.val * (P.inv * X * P.val)
          = P.inv * X ^ m' * (P.val * P.inv) * X * P.val := by simp only [mul_assoc]
        _ = P.inv * (X ^ m' * X) * P.val := by simp [mul_assoc]
  refine ⟨P.inv * U_D * P.val, P.inv * N_D * P.val, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact (P⁻¹).isUnit.mul (hU_D_unit.mul P.isUnit)
  · rw [hconj_pow, hN_D_pow, Matrix.mul_zero, Matrix.zero_mul]
  · calc A = P.inv * (U_D + N_D) * P.val := by rw [hA_conj, hD_eq]
      _ = P.inv * U_D * P.val + P.inv * N_D * P.val := by
          rw [Matrix.mul_add, Matrix.add_mul]

/-- **Theorem 2.7** (`\label{main}`, `main.tex` lines 526–570): let $F$ be a field and $k \ge 1$.
For any matrix $A \in M_n(F)$, there exist an invertible matrix $U \in M_n(F)$ and a nilpotent
matrix $N \in M_n(F)$ with $N^k = 0$ such that $A = U + N$ if and only if
$\mathrm{rank}(A) \ge n / k$. (Strictly stronger than the paper statement: the redundant
hypotheses $n \ge 2$ and $A \ne 0$ are dropped and recovered by specialization.) -/
theorem exists_isUnit_add_pow_eq_zero_iff_div_le_rank {F : Type*} [Field F]
    {n k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) F) :
    (∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ N ^ k = 0 ∧ A = U + N) ↔
      (n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ) := by
  constructor
  · rintro ⟨U, N, hU, hN, hA_eq⟩
    exact (rank_ge_div_of_eq_isUnit_add_pow_eq_zero hk hU hN hA_eq).1
  · intro hrank
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.cast_one, div_one] at hrank
      have hrank_ge : n ≤ A.rank := by exact_mod_cast hrank
      have hunit : IsUnit A := by
        refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ ?_
        have htot := A.mulVecLin.finrank_range_add_finrank_ker
        rw [← Matrix.rank, Module.finrank_fin_fun] at htot
        have hker0 : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
        have hv_mem : v ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hv
        have hbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
        rwa [hbot, Submodule.mem_bot] at hv_mem
      exact ⟨A, 0, hunit, pow_one 0, (add_zero A).symm⟩
    · exact exists_isUnit_add_pow_eq_zero_of_two_le_k hk2 A hrank

/-- **Introduction Theorem** (`main.tex`, line 107): identical statement of the main rank
characterization in Section 1. -/
theorem intro_exists_isUnit_add_pow_eq_zero_iff_div_le_rank {F : Type*} [Field F]
    {n k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) F) :
    (∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ N ^ k = 0 ∧ A = U + N) ↔
      (n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ) :=
  exists_isUnit_add_pow_eq_zero_iff_div_le_rank hk A

/-- **Călugăreanu–Lam (2016) fine-matrix-ring specialization over arbitrary fields** (`main.tex`,
line 77): for any field $F$ and $n \ge 1$, every nonzero matrix $A \in M_n(F)$ can be written as
the sum of an invertible matrix $U$ and a nilpotent matrix $N$ (taking $k = n$ in Theorem 2.7). -/
theorem exists_isUnit_add_isNilpotent_of_ne_zero {F : Type*} [Field F]
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) F} (hA : A ≠ 0) :
    ∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ IsNilpotent N ∧ A = U + N := by
  have hrank_pos : 1 ≤ A.rank := by
    by_contra h0
    push Not at h0
    have hr0 : A.rank = 0 := by omega
    apply hA
    ext i j
    have htot := A.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hr0, zero_add, Module.finrank_fin_fun] at htot
    have hker_top : LinearMap.ker A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact htot)
    have hmem : Pi.single j (1 : F) ∈ LinearMap.ker A.mulVecLin := by
      rw [hker_top]; trivial
    have hv0 := congrFun (LinearMap.mem_ker.mp hmem) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv0
  have hdiv : (n : ℚ) / (n : ℚ) ≤ (A.rank : ℚ) := by
    rw [div_self (Nat.cast_ne_zero.mpr (by omega))]
    exact_mod_cast hrank_pos
  obtain ⟨U, N, hU, hN, hA_eq⟩ :=
    (exists_isUnit_add_pow_eq_zero_iff_div_le_rank hn A).mpr hdiv
  exact ⟨U, N, hU, ⟨n, hN⟩, hA_eq⟩

end MainTheorem

/-! ### 3. Non-degenerate witnesses over `ℚ` -/

section Witnesses

/-- Non-degenerate rank-2 witness in $M_4(\mathbb{Q})$ at $k = 2$: the block matrix
$A = \mathrm{diag}(C(x^2 + 1), 0_2)$ has $\mathrm{rank}(A) = 2 \ge 4 / 2$ and decomposes as
$A = U + N$ with $U$ invertible and $N^2 = 0$. -/
theorem main_theorem_rat_four_two_witness :
    let A : Matrix (Fin 4) (Fin 4) ℚ :=
      companionWithZeroBlocks ℚ 4 2 (Polynomial.X ^ 2 + 1)
    A ≠ 0 ∧ A.rank = 2 ∧ (4 : ℚ) / (2 : ℚ) ≤ (A.rank : ℚ) ∧
      ∃ U N : Matrix (Fin 4) (Fin 4) ℚ, IsUnit U ∧ N ^ 2 = 0 ∧ A = U + N := by
  intro A
  have hc0 : (Polynomial.X ^ 2 + 1 : ℚ[X]).coeff 0 ≠ 0 := by simp
  have hrank : A.rank = 2 :=
    rank_companionWithZeroBlocks (by omega) (by omega) hc0
  have hne : A ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hrank
    omega
  have hdiv : (4 : ℚ) / (2 : ℚ) ≤ (A.rank : ℚ) := by rw [hrank]; norm_num
  obtain ⟨U, N, hU, hN, hA_eq⟩ :=
    (exists_isUnit_add_pow_eq_zero_iff_div_le_rank (k := 2) (by omega) A).mpr hdiv
  exact ⟨hne, hrank, hdiv, U, N, hU, hN, hA_eq⟩

/-- Non-degenerate rank-1 obstruction witness in $M_4(\mathbb{Q})$ at $k = 2$:
$e_{1,2} \in M_4(\mathbb{Q})$ is nonzero of rank $1 < 4 / 2$ and admits no decomposition
$e_{1,2} = U + N$ with $U$ invertible and $N^2 = 0$. -/
theorem main_theorem_rat_four_two_obstruction_witness :
    let A : Matrix (Fin 4) (Fin 4) ℚ := matUnit ℚ 4 1 2
    A ≠ 0 ∧ A.rank = 1 ∧
      ¬ ∃ U N : Matrix (Fin 4) (Fin 4) ℚ, IsUnit U ∧ N ^ 2 = 0 ∧ A = U + N := by
  intro A
  have hrank : A.rank = 1 := rank_matUnit ℚ le_rfl (by omega) (by omega) (by omega)
  have hne : A ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hrank
    omega
  refine ⟨hne, hrank, fun hex ↦ ?_⟩
  have hdiv :=
    (exists_isUnit_add_pow_eq_zero_iff_div_le_rank (k := 2) (by omega) A).mp hex
  rw [hrank] at hdiv
  norm_num at hdiv

end Witnesses

end Papers.arxiv_2302_12751
