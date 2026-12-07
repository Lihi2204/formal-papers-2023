module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2301_08241.FreeLieWitt
public import Papers.arxiv_2301_08241.ZariskiMeasure

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Special Unitary Lie Algebra `𝔰𝔲(n)` and Generic Minimal Lie-Length

This module formalizes Sections 6.3–6.4 of Yifan Jia and Ángela Capel, *A generic quantum
Wielandt's inequality* (`arXiv:2301.08241v3`), under standard Lean axioms.

## Main Definitions & Results

- `specialUnitaryLieSubalgebra`, `suBasis`, `suCoordEquiv`, `exists_lieGeneratingTuple_su`:
  the real Lie algebra `𝔰𝔲(n)` of traceless skew-Hermitian `n × n` complex matrices, its explicit
  `(n ^ 2 - 1)`-element real basis, coordinate equivalence, and explicit generating pairs.
- `minSULieLength`, `SULieLengthConjecture`, `generic_su_lieLength_eq_min`: minimal Lie-length
  among `g`-tuples generating `𝔰𝔲(n)`, the asymptotic `Θ(log n)` conjecture (Conjecture 6,
  `conj:lielength`), and Lebesgue nullity of the locus of non-minimal `g`-tuples in
  `(ℝ^(n ^ 2 - 1))^g` (Lemma 4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open scoped BigOperators Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 6.3–6.4: Special Unitary Lie Algebra `𝔰𝔲(n)`, Conjecture 6, and Lemma 4 -/

/-- The special unitary Lie algebra `𝔰𝔲(n)` over `ℝ`, instantiated via the canonical
`PaperLib` carrier `LieAlgebra.Unitary.su (Fin n)`. -/
public abbrev specialUnitaryLieSubalgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LieAlgebra.Unitary.su (Fin n)

/-- Index set parameterizing the standard real basis of `𝔰𝔲(n)` of cardinality `n ^ 2 - 1`. -/
abbrev SUIdx (n : ℕ) : Type :=
  Fin (n - 1) ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}

theorem card_suIdx (n : ℕ) : Fintype.card (SUIdx n) = n ^ 2 - 1 := by
  classical
  rcases n with _ | m
  · simp
  · let n := m + 1
    let P := {p : Fin n × Fin n // p.1 < p.2}; let Q := {p : Fin n × Fin n // p.2 < p.1}
    let Neq := {p : Fin n × Fin n // p.1 ≠ p.2}
    have hPQ : P ≃ Q :=
      ⟨fun p => ⟨(p.1.2, p.1.1), p.2⟩, fun q => ⟨(q.1.2, q.1.1), q.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hsum : (P ⊕ Q) ≃ Neq :=
      { toFun := fun s => match s with
          | Sum.inl p => ⟨p.1, ne_of_lt p.2⟩ | Sum.inr q => ⟨q.1, ne_of_gt q.2⟩
        invFun := fun x => if h : x.1.1 < x.1.2 then Sum.inl ⟨x.1, h⟩
          else Sum.inr ⟨x.1, lt_of_le_of_ne (le_of_not_gt h) x.2.symm⟩
        left_inv := fun s => by
          rcases s with p | q
          · dsimp; split_ifs with h
            · rfl
            · exact absurd p.2 h
          · dsimp; split_ifs with h
            · exact absurd q.2 (not_lt_of_gt h)
            · rfl
        right_inv := fun x => by dsimp; split_ifs <;> rfl }
    have hneq_card : Fintype.card Neq + n = n * n := by
      have htot : (Neq ⊕ Fin n) ≃ (Fin n × Fin n) :=
        { toFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr i => (i, i)
          invFun := fun p => if h : p.1 = p.2 then Sum.inr p.1 else Sum.inl ⟨p, h⟩
          left_inv := fun s => by
            rcases s with x | i
            · dsimp; split_ifs with h
              · exact absurd h x.2
              · rfl
            · dsimp; split_ifs with h
              · rfl
              · exact absurd rfl h
          right_inv := fun p => by
            dsimp; split_ifs with h
            · exact Prod.ext rfl h
            · rfl }
      simpa [Fintype.card_sum, Fintype.card_prod] using Fintype.card_congr htot
    have h1 := Fintype.card_congr hsum; rw [Fintype.card_sum] at h1
    have h2 := Fintype.card_congr hPQ
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hneq' : Fintype.card Neq + (m + 1) = (m + 1) * (m + 1) := hneq_card
    have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
    dsimp only [P, Q, Neq, n] at h1 h2 hneq'
    omega

/-- The `idx`-th standard skew-Hermitian traceless basis matrix of `𝔰𝔲(n)`. -/
def suBasisMatrix (n : ℕ) : SUIdx n → Matrix (Fin n) (Fin n) ℂ
  | Sum.inl h => Complex.I • (Matrix.single ⟨h.1, by omega⟩ ⟨h.1, by omega⟩ 1 -
      Matrix.single ⟨h.1 + 1, by omega⟩ ⟨h.1 + 1, by omega⟩ 1)
  | Sum.inr (Sum.inl p) => Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1
  | Sum.inr (Sum.inr p) => Complex.I • (Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1)

theorem suBasisMatrix_apply (n : ℕ) (idx : SUIdx n) (r s : Fin n) :
    suBasisMatrix n idx r s = match idx with
      | Sum.inl h => if r = s then
          (if r.1 = h.1 then Complex.I else if r.1 = h.1 + 1 then -Complex.I else 0) else 0
      | Sum.inr (Sum.inl p) =>
          if p.1.1 = r ∧ p.1.2 = s then 1 else if p.1.2 = r ∧ p.1.1 = s then -1 else 0
      | Sum.inr (Sum.inr p) =>
          if p.1.1 = r ∧ p.1.2 = s then Complex.I
          else if p.1.2 = r ∧ p.1.1 = s then Complex.I else 0 := by
  rcases idx with h | p | p
  · simp only [suBasisMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [suBasisMatrix, Matrix.sub_apply, Matrix.single_apply]
    by_cases h1 : p.1.1 = r ∧ p.1.2 = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [ne_of_lt p.2, ne_of_gt p.2]
    · by_cases h2 : p.1.2 = r ∧ p.1.1 = s
      · rcases h2 with ⟨rfl, rfl⟩
        simp [ne_of_lt p.2, ne_of_gt p.2]
      · simp [h1, h2]
  · simp only [suBasisMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h1 : p.1.1 = r ∧ p.1.2 = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [ne_of_lt p.2, ne_of_gt p.2]
    · by_cases h2 : p.1.2 = r ∧ p.1.1 = s
      · rcases h2 with ⟨rfl, rfl⟩
        simp [ne_of_lt p.2, ne_of_gt p.2]
      · simp [h1, h2]

theorem suBasisMatrix_mem (n : ℕ) (idx : SUIdx n) :
    suBasisMatrix n idx ∈ specialUnitaryLieSubalgebra n := by
  refine LieAlgebra.Unitary.mem_su.mpr ⟨?_, ?_⟩
  · ext r s; rcases idx with h | p | p
    · simp only [suBasisMatrix_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
        Complex.star_def]
      split_ifs <;> simp_all [Complex.conj_I, Fin.ext_iff]
    · simp only [suBasisMatrix_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
        Complex.star_def]
      by_cases h1 : p.1.1 = s ∧ p.1.2 = r
      · rcases h1 with ⟨rfl, rfl⟩
        simp [ne_of_lt p.2, ne_of_gt p.2]
      · by_cases h2 : p.1.2 = s ∧ p.1.1 = r
        · rcases h2 with ⟨rfl, rfl⟩
          simp [ne_of_lt p.2, ne_of_gt p.2]
        · have h1' : ¬ (p.1.1 = r ∧ p.1.2 = s) := fun h => h2 ⟨h.2, h.1⟩
          have h2' : ¬ (p.1.2 = r ∧ p.1.1 = s) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
    · simp only [suBasisMatrix_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
        Complex.star_def]
      by_cases h1 : p.1.1 = s ∧ p.1.2 = r
      · rcases h1 with ⟨rfl, rfl⟩
        simp [ne_of_lt p.2, ne_of_gt p.2, Complex.conj_I]
      · by_cases h2 : p.1.2 = s ∧ p.1.1 = r
        · rcases h2 with ⟨rfl, rfl⟩
          simp [ne_of_lt p.2, ne_of_gt p.2, Complex.conj_I]
        · have h1' : ¬ (p.1.1 = r ∧ p.1.2 = s) := fun h => h2 ⟨h.2, h.1⟩
          have h2' : ¬ (p.1.2 = r ∧ p.1.1 = s) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
  · simp only [Matrix.trace, Matrix.diag]
    rcases idx with h | p | p
    · rw [← Finset.sum_subset (s₁ := {⟨h.1, by omega⟩, ⟨h.1 + 1, by omega⟩})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro heq; injection heq; omega)]
        simp only [suBasisMatrix_apply, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | ring
      · intro r _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        simp [suBasisMatrix_apply, show r.1 ≠ h.1 from fun heq => hnot (Or.inl (Fin.ext heq)),
          show r.1 ≠ h.1 + 1 from fun heq => hnot (Or.inr (Fin.ext heq))]
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [suBasisMatrix_apply]; split_ifs with h1 h2
      · exact absurd (h1.1.trans h1.2.symm) (ne_of_lt p.2)
      · exact absurd (h2.2.trans h2.1.symm) (ne_of_lt p.2)
      · rfl
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [suBasisMatrix_apply]; split_ifs with h1 h2
      · exact absurd (h1.1.trans h1.2.symm) (ne_of_lt p.2)
      · exact absurd (h2.2.trans h2.1.symm) (ne_of_lt p.2)
      · rfl

/-- The `idx`-th standard basis element of `𝔰𝔲(n)` as a subtype element. -/
def suElem (n : ℕ) (idx : SUIdx n) : specialUnitaryLieSubalgebra n :=
  ⟨suBasisMatrix n idx, suBasisMatrix_mem n idx⟩

private def matAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) : ℂ := M r s

private def suEntry (n : ℕ) (idx : SUIdx n) (r s : Fin n) : ℂ := suBasisMatrix n idx r s

theorem suIndexEquiv_toFun_apply (n : ℕ) (c : SUIdx n → ℝ) (r s : Fin n) :
    ((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
      Matrix (Fin n) (Fin n) ℂ) r s =
    ∑ idx : SUIdx n, (c idx : ℂ) * suBasisMatrix n idx r s := by
  rw [Submodule.coe_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp [Complex.real_smul, suElem]

private theorem matAt_suIndexEquiv_toFun (n : ℕ) (c : SUIdx n → ℝ) (r s : Fin n) :
    matAt ((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
      Matrix (Fin n) (Fin n) ℂ) r s =
    ∑ idx : SUIdx n, (c idx : ℂ) * suEntry n idx r s :=
  suIndexEquiv_toFun_apply n c r s

/-- Real linear equivalence `(SUIdx n → ℝ) ≃ₗ[ℝ] 𝔰𝔲(n)` given by the standard basis `suElem`. -/
def suIndexEquiv (n : ℕ) : (SUIdx n → ℝ) ≃ₗ[ℝ] specialUnitaryLieSubalgebra n where
  toFun c := ∑ idx : SUIdx n, c idx • suElem n idx
  invFun A := fun idx => match idx with
    | Sum.inl h => ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 ≤ h.1), (A.1 r r).im
    | Sum.inr (Sum.inl p) => (A.1 p.1.1 p.1.2).re
    | Sum.inr (Sum.inr p) => (A.1 p.1.1 p.1.2).im
  left_inv c := by
    ext idx
    rcases idx with h | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩
    · have hsum_im : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 ≤ h.1),
          (((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
            Matrix (Fin n) (Fin n) ℂ) r r).im =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 ≤ h.1),
            (∑ idx : SUIdx n, (c idx : ℂ) * suEntry n idx r r).im :=
        Finset.sum_congr rfl fun r _ => by
          change (matAt _ r r).im = _; rw [matAt_suIndexEquiv_toFun]
      change ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 ≤ h.1),
        (((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
          Matrix (Fin n) (Fin n) ℂ) r r).im = c (Sum.inl h)
      rw [hsum_im]
      simp_rw [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [Finset.sum_comm, Finset.sum_eq_single (Sum.inl h)]
      · simp only [suEntry, suBasisMatrix_apply, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨h.1, by omega⟩]
        · simp
        · intro r hr hne; have := (Finset.mem_filter.mp hr).2
          simp [show r.1 ≠ h.1 from fun heq => hne (Fin.ext heq), show r.1 ≠ h.1 + 1 by omega]
        · intro hnot; exact absurd (by simp) hnot
      · intro idx' _ hne; rcases idx' with h' | ⟨⟨j', k'⟩, hjk'⟩ | ⟨⟨j', k'⟩, hjk'⟩
        · have hh : h'.1 ≠ h.1 := fun heq => hne (congrArg Sum.inl (Fin.ext heq))
          have hsum0 : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 ≤ h.1),
              (suEntry n (Sum.inl h') r r).im = 0 := by
            simp only [suEntry, suBasisMatrix_apply, ↓reduceIte]
            by_cases hlt : h'.1 < h.1
            · rw [← Finset.sum_subset (s₁ := {⟨h'.1, by omega⟩, ⟨h'.1 + 1, by omega⟩})]
              · rw [Finset.sum_pair (by intro heq; injection heq; omega)]
                simp
              · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl <;> simp <;> omega
              · intro r _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
                simp [show r.1 ≠ h'.1 from fun heq => hnot (Or.inl (Fin.ext heq)),
                  show r.1 ≠ h'.1 + 1 from fun heq => hnot (Or.inr (Fin.ext heq))]
            · exact Finset.sum_eq_zero fun r hr => by
                have := (Finset.mem_filter.mp hr).2
                simp [show r.1 ≠ h'.1 by omega, show r.1 ≠ h'.1 + 1 by omega]
          rw [← Finset.mul_sum, hsum0, mul_zero]
        · exact Finset.sum_eq_zero fun r _ => by
            have h1 : ¬ (j' = r ∧ k' = r) := fun h => ne_of_lt hjk' (h.1.trans h.2.symm)
            have h2 : ¬ (k' = r ∧ j' = r) := fun h => ne_of_gt hjk' (h.1.trans h.2.symm)
            simp [suEntry, suBasisMatrix_apply, h1, h2]
        · exact Finset.sum_eq_zero fun r _ => by
            have h1 : ¬ (j' = r ∧ k' = r) := fun h => ne_of_lt hjk' (h.1.trans h.2.symm)
            have h2 : ¬ (k' = r ∧ j' = r) := fun h => ne_of_gt hjk' (h.1.trans h.2.symm)
            simp [suEntry, suBasisMatrix_apply, h1, h2]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · change (matAt ((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
          Matrix (Fin n) (Fin n) ℂ) j k).re = c (Sum.inr (Sum.inl ⟨(j, k), hjk⟩))
      rw [matAt_suIndexEquiv_toFun]
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl ⟨(j, k), hjk⟩))]
      · simp [suEntry, suBasisMatrix_apply]
      · intro idx' _ hne; rcases idx' with h' | ⟨⟨j', k'⟩, hjk'⟩ | ⟨⟨j', k'⟩, hjk'⟩
        · simp [suEntry, suBasisMatrix_apply, ne_of_lt hjk]
        · simp only [suEntry, suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim
              (hne (congrArg (fun p => Sum.inr (Sum.inl p)) (Subtype.ext (Prod.ext h1.1 h1.2))))
          · exact False.elim (lt_asymm hjk (h2.1 ▸ h2.2 ▸ hjk'))
          · simp
        · simp only [suEntry, suBasisMatrix_apply]; split_ifs <;> simp
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · change (matAt ((∑ idx : SUIdx n, c idx • suElem n idx : specialUnitaryLieSubalgebra n) :
          Matrix (Fin n) (Fin n) ℂ) j k).im = c (Sum.inr (Sum.inr ⟨(j, k), hjk⟩))
      rw [matAt_suIndexEquiv_toFun]
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ⟨(j, k), hjk⟩))]
      · simp [suEntry, suBasisMatrix_apply]
      · intro idx' _ hne; rcases idx' with h' | ⟨⟨j', k'⟩, hjk'⟩ | ⟨⟨j', k'⟩, hjk'⟩
        · simp [suEntry, suBasisMatrix_apply, ne_of_lt hjk]
        · simp only [suEntry, suBasisMatrix_apply]; split_ifs <;> simp
        · simp only [suEntry, suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim
              (hne (congrArg (fun p => Sum.inr (Sum.inr p)) (Subtype.ext (Prod.ext h1.1 h1.2))))
          · exact False.elim (lt_asymm hjk (h2.1 ▸ h2.2 ▸ hjk'))
          · simp
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  right_inv A := by
    ext1; ext r s
    change matAt ((∑ idx : SUIdx n, _ • suElem n idx : specialUnitaryLieSubalgebra n) :
      Matrix (Fin n) (Fin n) ℂ) r s = (A : Matrix (Fin n) (Fin n) ℂ) r s
    rw [matAt_suIndexEquiv_toFun, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [suEntry]
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · have h0 : ∑ h : Fin (n - 1),
          ((∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ h.1), (A.1 u u).im : ℝ) : ℂ) *
            suBasisMatrix n (Sum.inl h) r s = 0 :=
        Finset.sum_eq_zero fun h _ => by simp [suBasisMatrix_apply, ne_of_lt hrs]
      have hre : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).re : ℂ) * suBasisMatrix n (Sum.inr (Sum.inl p)) r s =
            ((A.1 r s).re : ℂ) := by
        rw [Finset.sum_eq_single ⟨(r, s), hrs⟩]
        · simp [suBasisMatrix_apply]
        · intro p _ hne; simp only [suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim (hne (Subtype.ext (Prod.ext h1.1 h1.2)))
          · exact False.elim (lt_asymm hrs (h2.1 ▸ h2.2 ▸ p.2))
          · simp
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have him : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).im : ℂ) * suBasisMatrix n (Sum.inr (Sum.inr p)) r s =
            ((A.1 r s).im : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single ⟨(r, s), hrs⟩]
        · simp [suBasisMatrix_apply, mul_comm]
        · intro p _ hne; simp only [suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim (hne (Subtype.ext (Prod.ext h1.1 h1.2)))
          · exact False.elim (lt_asymm hrs (h2.1 ▸ h2.2 ▸ p.2))
          · simp
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h0, hre, him, zero_add, Complex.re_add_im]
    · have h0_re : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).re : ℂ) * suBasisMatrix n (Sum.inr (Sum.inl p)) r r = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        simp only [suBasisMatrix_apply]; split_ifs with h1 h2
        · exact absurd (h1.1.trans h1.2.symm) (ne_of_lt p.2)
        · exact absurd (h2.2.trans h2.1.symm) (ne_of_lt p.2)
        · simp
      have h0_im : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).im : ℂ) * suBasisMatrix n (Sum.inr (Sum.inr p)) r r = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        simp only [suBasisMatrix_apply]; split_ifs with h1 h2
        · exact absurd (h1.1.trans h1.2.symm) (ne_of_lt p.2)
        · exact absurd (h2.2.trans h2.1.symm) (ne_of_lt p.2)
        · simp
      rw [h0_re, h0_im, add_zero, add_zero]
      have hskew := congrFun (congrFun (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su A.2) r) r
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
        Complex.ext_iff, Complex.conj_re, Complex.neg_re] at hskew
      have hAre : (A.1 r r).re = 0 := by linarith [hskew.1]
      have htrace : ∑ u : Fin n, (A.1 u u).im = 0 := by
        simpa [Matrix.trace] using
          congrArg Complex.im (LieAlgebra.Unitary.trace_eq_zero_of_mem_su A.2)
      let c : ℕ → ℝ := fun m => if hm : m < n - 1 then
        ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ m), (A.1 u u).im else 0
      have hdiag_sum : ∑ h : Fin (n - 1),
          ((∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ h.1), (A.1 u u).im : ℝ) : ℂ) *
            suBasisMatrix n (Sum.inl h) r r =
          Complex.I * ((c r.1 - (if 0 < r.1 then c (r.1 - 1) else 0) : ℝ) : ℂ) := by
        have hterm : ∀ h : Fin (n - 1),
            ((∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ h.1), (A.1 u u).im : ℝ) : ℂ) *
              suBasisMatrix n (Sum.inl h) r r =
            Complex.I *
              ((if h.1 = r.1 then c h.1 else 0) - (if h.1 + 1 = r.1 then c h.1 else 0) : ℝ) := by
          intro h
          have hch :
              (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ h.1), (A.1 u u).im) = c h.1 := by
            simp only [c, h.2, ↓reduceDIte]
          rw [hch]; simp only [suBasisMatrix_apply, ↓reduceIte]
          split_ifs <;> first | (exfalso; omega) | simp [mul_comm, mul_neg, neg_mul]
        simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_sub_distrib]; congr 3
        · by_cases hr : r.1 < n - 1
          · rw [Finset.sum_eq_single ⟨r.1, hr⟩]
            · simp
            · intro h _ hne; simp [show h.1 ≠ r.1 from fun heq => hne (Fin.ext heq)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero fun h _ => by
              simp only [show h.1 ≠ r.1 from fun heq => hr (by rw [← heq]; exact h.2), ↓reduceIte]]
            simp only [c, hr, ↓reduceDIte]
        · by_cases hr0 : 0 < r.1
          · simp only [hr0, ↓reduceIte]; rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
            · simp [show r.1 - 1 + 1 = r.1 by omega]
            · intro h _ hne
              simp [show h.1 + 1 ≠ r.1 from fun heq => hne (Fin.ext (by dsimp only; omega))]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · simp only [hr0, ↓reduceIte]
            exact Finset.sum_eq_zero fun h _ => by
              simp only [show h.1 + 1 ≠ r.1 by omega, ↓reduceIte]
      rw [hdiag_sum]
      have hprev_eq : (if 0 < r.1 then c (r.1 - 1) else 0) =
          if 0 < r.1 then
            ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ r.1 - 1), (A.1 u u).im
          else 0 := by
        split_ifs with hr0
        · simp only [c, show r.1 - 1 < n - 1 by omega, ↓reduceDIte]
        · rfl
      have hdiff : c r.1 - (if 0 < r.1 then c (r.1 - 1) else 0) = (A.1 r r).im := by
        rw [hprev_eq]; dsimp only [c]
        split_ifs with hr hr0
        · have hsplit : Finset.univ.filter (fun u : Fin n => u.1 ≤ r.1) =
              insert r (Finset.univ.filter (fun u : Fin n => u.1 ≤ r.1 - 1)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hsplit, Finset.sum_insert (by simp; omega)]; ring
        · have hsing : Finset.univ.filter (fun u : Fin n => u.1 ≤ r.1) = {r} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hsing, Finset.sum_singleton]; ring
        · have hcompl : Finset.univ.filter (fun u : Fin n => u.1 ≤ r.1 - 1) =
              Finset.univ.erase r := by
            have hr_lt : r.1 < n := r.2
            have hr_eq : r.1 = n - 1 := by omega
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
            have hu_lt : u.1 < n := u.2
            omega
          have htrace' : ∑ u : Fin n, (A.1 u u).im = 0 := htrace
          rw [← Finset.add_sum_erase Finset.univ
            (fun u : Fin n => (A.1 u u).im) (Finset.mem_univ r), ← hcompl] at htrace'
          linarith
        · have hn1 : n = 1 := by omega
          subst hn1; simp at htrace; simpa [Subsingleton.elim r 0] using htrace.symm
      rw [hdiff]; apply Complex.ext <;> simp [hAre]
    · have h0 : ∑ h : Fin (n - 1),
          ((∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 ≤ h.1), (A.1 u u).im : ℝ) : ℂ) *
            suBasisMatrix n (Sum.inl h) r s = 0 :=
        Finset.sum_eq_zero fun h _ => by simp [suBasisMatrix_apply, ne_of_gt hsr]
      have hre : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).re : ℂ) * suBasisMatrix n (Sum.inr (Sum.inl p)) r s =
            -((A.1 s r).re : ℂ) := by
        rw [Finset.sum_eq_single ⟨(s, r), hsr⟩]
        · simp [suBasisMatrix_apply, ne_of_lt hsr]
        · intro p _ hne; simp only [suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim (lt_asymm hsr (h1.1 ▸ h1.2 ▸ p.2))
          · exact False.elim (hne (Subtype.ext (Prod.ext h2.2 h2.1)))
          · simp
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have him : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ((A.1 p.1.1 p.1.2).im : ℂ) * suBasisMatrix n (Sum.inr (Sum.inr p)) r s =
            ((A.1 s r).im : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single ⟨(s, r), hsr⟩]
        · simp [suBasisMatrix_apply, ne_of_lt hsr, mul_comm]
        · intro p _ hne; simp only [suBasisMatrix_apply]; split_ifs with h1 h2
          · exact False.elim (lt_asymm hsr (h1.1 ▸ h1.2 ▸ p.2))
          · exact False.elim (hne (Subtype.ext (Prod.ext h2.2 h2.1)))
          · simp
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [h0, hre, him, zero_add]
      have hskew := congrFun (congrFun (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su A.2) r) s
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
        Complex.ext_iff, Complex.conj_re, Complex.conj_im,
        Complex.neg_re, Complex.neg_im, neg_inj] at hskew
      apply Complex.ext <;> simp [hskew.1, hskew.2]
  map_add' c₁ c₂ := by ext1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by ext1; simp [smul_smul, Finset.smul_sum]

/-- Coordinate linear equivalence `(Fin (n ^ 2 - 1) → ℝ) ≃ₗ[ℝ] 𝔰𝔲(n)` with respect to the
explicit `(n ^ 2 - 1)`-element basis
`{i(E_{hh} - E_{h+1,h+1}), E_{jk} - E_{kj}, i(E_{jk} + E_{kj})}`. -/
def suCoordEquiv (n : ℕ) : (Fin (n ^ 2 - 1) → ℝ) ≃ₗ[ℝ] specialUnitaryLieSubalgebra n :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFinOfCardEq (card_suIdx n))).trans (suIndexEquiv n)

/-- The explicit `(n ^ 2 - 1)`-element real basis of `𝔰𝔲(n)` consisting of diagonal
traceless skew-Hermitian units and off-diagonal skew-symmetric/skew-Hermitian pairs. -/
def suBasis (n : ℕ) : Module.Basis (Fin (n ^ 2 - 1)) ℝ (specialUnitaryLieSubalgebra n) :=
  (Pi.basisFun ℝ (Fin (n ^ 2 - 1))).map (suCoordEquiv n)

private theorem finrank_specialUnitaryLieSubalgebra (n : ℕ) :
    Module.finrank ℝ (specialUnitaryLieSubalgebra n) = n ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (suBasis n), Fintype.card_fin]

private theorem matrix_single_mul_single {n : ℕ} (a b c d : Fin n) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  ext r s; simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with hbc
  · subst hbc; rw [Finset.sum_eq_single b]
    · split_ifs <;> simp_all
    · intro u _ hu; split_ifs <;> simp_all
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun u _ => by split_ifs <;> simp_all

private theorem bracket_suElem_adj (n : ℕ) (h₁ h₂ : Fin (n - 1)) :
    ⁅suElem n (Sum.inl h₁), suElem n (Sum.inr (Sum.inl ⟨(⟨h₂.1, by omega⟩, ⟨h₂.1 + 1, by omega⟩),
      by simp⟩))⁆ =
    ((if h₁.1 = h₂.1 then (2 : ℝ) else if h₁.1 + 1 = h₂.1 ∨ h₂.1 + 1 = h₁.1 then -1 else 0) •
      suElem n (Sum.inr (Sum.inr ⟨(⟨h₂.1, by omega⟩, ⟨h₂.1 + 1, by omega⟩), by simp⟩))) := by
  ext1
  simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, LieRing.of_associative_ring_bracket,
    suElem, suBasisMatrix, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul,
    matrix_single_mul_single]
  have hcases : h₁.1 = h₂.1 ∨ h₁.1 + 1 = h₂.1 ∨ h₂.1 + 1 = h₁.1 ∨
      (h₁.1 ≠ h₂.1 ∧ h₁.1 + 1 ≠ h₂.1 ∧ h₂.1 + 1 ≠ h₁.1) := by omega
  rcases hcases with heq | hadj1 | hadj2 | ⟨hf1, hf2, hf3⟩
  · have hne : h₂.1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, heq, hne, hne.symm, ↓reduceIte, mul_one]; module
  · have h1 : h₁.1 ≠ h₂.1 := by omega
    have h2 : h₁.1 ≠ h₂.1 + 1 := by omega
    have h3 : h₂.1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, hadj1, h1, h1.symm, h2, h2.symm, h3, h3.symm, true_or,
      ↓reduceIte, mul_one]; module
  · have h1 : h₁.1 ≠ h₂.1 := by omega
    have h2 : h₁.1 + 1 ≠ h₂.1 := by omega
    have h3 : h₁.1 + 1 ≠ h₁.1 := by omega
    simp only [Fin.ext_iff, hadj2, h1, h1.symm, h2, h2.symm, h3, h3.symm, false_or,
      ↓reduceIte, mul_one]; module
  · have h1 : h₁.1 ≠ h₂.1 + 1 := by omega
    have h2 : h₁.1 + 1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, hf1, hf1.symm, hf2, hf2.symm, hf3, hf3.symm,
      h2, h2.symm, ↓reduceIte, or_self, sub_self, smul_zero, zero_smul]

private theorem bracket_suElem_adj_imag (n : ℕ) (h₁ h₂ : Fin (n - 1)) :
    ⁅suElem n (Sum.inl h₁), suElem n (Sum.inr (Sum.inr ⟨(⟨h₂.1, by omega⟩, ⟨h₂.1 + 1, by omega⟩),
      by simp⟩))⁆ =
    ((if h₁.1 = h₂.1 then (-2 : ℝ) else if h₁.1 + 1 = h₂.1 ∨ h₂.1 + 1 = h₁.1 then 1 else 0) •
      suElem n (Sum.inr (Sum.inl ⟨(⟨h₂.1, by omega⟩, ⟨h₂.1 + 1, by omega⟩), by simp⟩))) := by
  ext1
  simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, LieRing.of_associative_ring_bracket,
    suElem, suBasisMatrix, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul,
    mul_sub, sub_mul, matrix_single_mul_single]
  have hcases : h₁.1 = h₂.1 ∨ h₁.1 + 1 = h₂.1 ∨ h₂.1 + 1 = h₁.1 ∨
      (h₁.1 ≠ h₂.1 ∧ h₁.1 + 1 ≠ h₂.1 ∧ h₂.1 + 1 ≠ h₁.1) := by omega
  rcases hcases with heq | hadj1 | hadj2 | ⟨hf1, hf2, hf3⟩
  · have hne : h₂.1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, heq, hne, hne.symm, ↓reduceIte, mul_one]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.ext_iff]
    by_cases hr1 : r.1 = h₂.1 ∧ s.1 = h₂.1 + 1
    · rcases hr1 with ⟨hr1', hs1'⟩; simp [hr1', hs1']; norm_num [Complex.real_smul]
    · by_cases hr2 : r.1 = h₂.1 + 1 ∧ s.1 = h₂.1
      · rcases hr2 with ⟨hr2', hs2'⟩; simp [hr2', hs2']; norm_num [Complex.real_smul]
      · have hr1' : ¬ (h₂.1 = r.1 ∧ h₂.1 + 1 = s.1) := fun h => hr1 ⟨h.1.symm, h.2.symm⟩
        have hr2' : ¬ (h₂.1 + 1 = r.1 ∧ h₂.1 = s.1) := fun h => hr2 ⟨h.1.symm, h.2.symm⟩
        simp [hr1', hr2']
  · have h1 : h₁.1 ≠ h₂.1 := by omega
    have h2 : h₁.1 ≠ h₂.1 + 1 := by omega
    have h3 : h₂.1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, hadj1, h1, h1.symm, h2, h2.symm, h3, h3.symm, true_or,
      ↓reduceIte, mul_one]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.ext_iff]
    by_cases hr1 : r.1 = h₂.1 ∧ s.1 = h₂.1 + 1
    · rcases hr1 with ⟨hr1', hs1'⟩; simp [hr1', hs1']
    · by_cases hr2 : r.1 = h₂.1 + 1 ∧ s.1 = h₂.1
      · rcases hr2 with ⟨hr2', hs2'⟩; simp [hr2', hs2']
      · have hr1' : ¬ (h₂.1 = r.1 ∧ h₂.1 + 1 = s.1) := fun h => hr1 ⟨h.1.symm, h.2.symm⟩
        have hr2' : ¬ (h₂.1 + 1 = r.1 ∧ h₂.1 = s.1) := fun h => hr2 ⟨h.1.symm, h.2.symm⟩
        simp [hr1', hr2']
  · have h1 : h₁.1 ≠ h₂.1 := by omega
    have h2 : h₁.1 + 1 ≠ h₂.1 := by omega
    have h3 : h₁.1 + 1 ≠ h₁.1 := by omega
    simp only [Fin.ext_iff, hadj2, h1, h1.symm, h2, h2.symm, h3, h3.symm, false_or,
      ↓reduceIte, mul_one]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.ext_iff, hadj2.symm]
    by_cases hr1 : r.1 = h₂.1 ∧ s.1 = h₂.1 + 1
    · rcases hr1 with ⟨hr1', hs1'⟩; simp [hr1', hs1']
    · by_cases hr2 : r.1 = h₂.1 + 1 ∧ s.1 = h₂.1
      · rcases hr2 with ⟨hr2', hs2'⟩; simp [hr2', hs2']
      · have hr1' : ¬ (h₂.1 = r.1 ∧ h₂.1 + 1 = s.1) := fun h => hr1 ⟨h.1.symm, h.2.symm⟩
        have hr2' : ¬ (h₂.1 + 1 = r.1 ∧ h₂.1 = s.1) := fun h => hr2 ⟨h.1.symm, h.2.symm⟩
        simp [hr1', hr2']
  · have h1 : h₁.1 ≠ h₂.1 + 1 := by omega
    have h2 : h₁.1 + 1 ≠ h₂.1 + 1 := by omega
    simp only [Fin.ext_iff, hf1, hf1.symm, hf2, hf2.symm, hf3, hf3.symm,
      h2, h2.symm, ↓reduceIte, or_self, sub_self, add_zero, smul_zero, zero_smul]

private theorem bracket_suElem_chain_real (n : ℕ) (j m k : Fin n) (hjm : j < m) (hmk : m < k) :
    ⁅suElem n (Sum.inr (Sum.inl ⟨(j, m), hjm⟩)), suElem n (Sum.inr (Sum.inl ⟨(m, k), hmk⟩))⁆ =
    suElem n (Sum.inr (Sum.inl ⟨(j, k), lt_trans hjm hmk⟩)) := by
  ext1; have hjm' : j ≠ m := ne_of_lt hjm; have hmk' : m ≠ k := ne_of_lt hmk
  have hjk' : j ≠ k := ne_of_lt (lt_trans hjm hmk)
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, suElem, suBasisMatrix,
    mul_sub, sub_mul, hjm', hjm'.symm, hmk', hmk'.symm, hjk', hjk'.symm]

private theorem bracket_suElem_chain_imag (n : ℕ) (j m k : Fin n) (hjm : j < m) (hmk : m < k) :
    ⁅suElem n (Sum.inr (Sum.inl ⟨(j, m), hjm⟩)), suElem n (Sum.inr (Sum.inr ⟨(m, k), hmk⟩))⁆ =
    suElem n (Sum.inr (Sum.inr ⟨(j, k), lt_trans hjm hmk⟩)) := by
  ext1; have hjm' : j ≠ m := ne_of_lt hjm; have hmk' : m ≠ k := ne_of_lt hmk
  have hjk' : j ≠ k := ne_of_lt (lt_trans hjm hmk)
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, suElem, suBasisMatrix,
    mul_add, add_mul, mul_sub, sub_mul, hjm', hjm'.symm, hmk', hmk'.symm, hjk', hjk'.symm]

private theorem bracket_suElem_diag (n : ℕ) (h : Fin (n - 1)) :
    ⁅suElem n (Sum.inr (Sum.inl ⟨(⟨h.1, by omega⟩, ⟨h.1 + 1, by omega⟩), by simp⟩)),
      suElem n (Sum.inr (Sum.inr ⟨(⟨h.1, by omega⟩, ⟨h.1 + 1, by omega⟩), by simp⟩))⁆ =
    (2 : ℝ) • suElem n (Sum.inl h) := by
  ext1; have hne : (⟨h.1, by omega⟩ : Fin n) ≠ ⟨h.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  simp only [LieSubalgebra.coe_bracket, SetLike.val_smul, LieRing.of_associative_ring_bracket,
    suElem, suBasisMatrix, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul,
    mul_sub, sub_mul, matrix_single_mul_single, hne, hne.symm, ↓reduceIte, mul_one]; module

private theorem finset_sum_lie {ι L : Type*} [LieRing L]
    (s : Finset ι) (f : ι → L) (y : L) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, add_lie, ih]

private theorem finset_lie_sum {ι L : Type*} [LieRing L]
    (x : L) (s : Finset ι) (f : ι → L) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, lie_add, ih]

/-- For every `n ≥ 1` and `g ≥ 2`, there exists a `g`-tuple of elements of `𝔰𝔲(n)` that generates
`𝔰𝔲(n)` as a real Lie algebra. -/
theorem exists_lieGeneratingTuple_su {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    ∃ S : Fin g → specialUnitaryLieSubalgebra n, IsLieGeneratingSystem ℝ (Set.range S) := by
  rcases eq_or_ne n 1 with rfl | hn2
  · refine ⟨fun _ => 0, top_unique fun A _ => ?_⟩
    have h0 : A = 0 := by
      ext1; ext r s; have hr := Subsingleton.elim r 0; have hs := Subsingleton.elim s 0
      subst hr hs
      simpa [Matrix.trace] using LieAlgebra.Unitary.trace_eq_zero_of_mem_su A.2
    rw [h0]; exact zero_mem _
  · let m := n - 1
    let Xadj : Fin m → specialUnitaryLieSubalgebra n := fun h =>
      suElem n (Sum.inr (Sum.inl ⟨(⟨h.1, by omega⟩, ⟨h.1 + 1, by omega⟩), by simp⟩))
    let Yadj : Fin m → specialUnitaryLieSubalgebra n := fun h =>
      suElem n (Sum.inr (Sum.inr ⟨(⟨h.1, by omega⟩, ⟨h.1 + 1, by omega⟩), by simp⟩))
    let wNat : ℕ → ℝ := fun k =>
      ∑ u ∈ Finset.range (k + 1), (((m : ℝ) * ((m : ℝ) + 2) - 3 * (u : ℝ) * ((u : ℝ) + 1)) / 6)
    let wt : Fin m → ℝ := fun h => wNat h.1
    let A : specialUnitaryLieSubalgebra n := ∑ u : Fin m, wt u • suElem n (Sum.inl u)
    let B : specialUnitaryLieSubalgebra n := ∑ h : Fin m, Xadj h
    let S : Fin g → specialUnitaryLieSubalgebra n :=
      fun r => if r.1 = 0 then A else if r.1 = 1 then B else 0
    refine ⟨S, ?_⟩
    let L := LieSubalgebra.lieSpan ℝ (specialUnitaryLieSubalgebra n) (Set.range S)
    have hA_mem : A ∈ L := LieSubalgebra.subset_lieSpan ⟨⟨0, by omega⟩, by simp [S]⟩
    have hB_mem : B ∈ L := LieSubalgebra.subset_lieSpan ⟨⟨1, by omega⟩, by simp [S]⟩
    have hwNat_m : wNat m = 0 := by
      have hsum3 : ∀ k : ℕ, 3 * ∑ u ∈ Finset.range k, ((u : ℝ) * ((u : ℝ) + 1)) =
          ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      have h6 : 6 * wNat m = 0 := by
        dsimp only [wNat]
        simp only [Finset.mul_sum, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h3 : ∑ u ∈ Finset.range (m + 1), 3 * (u : ℝ) * ((u : ℝ) + 1) =
            (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
          have h3' := hsum3 (m + 1); rw [Finset.mul_sum] at h3'; push_cast at h3'
          convert h3' using 2 with u <;> ring
        push_cast; linarith
      linarith
    have hwt_diff : ∀ h : Fin m,
        2 * wt h - (if h' : h.1 + 1 < m then wt ⟨h.1 + 1, h'⟩ else 0) -
          (if h0 : 0 < h.1 then wt ⟨h.1 - 1, by omega⟩ else 0) = (h.1 + 1 : ℝ) := by
      intro h; dsimp only [wt]
      have hnext_val : (if h' : h.1 + 1 < m then wNat (h.1 + 1) else 0) =
          wNat h.1 + (((m : ℝ) * ((m : ℝ) + 2) -
            3 * ((h.1 + 1 : ℕ) : ℝ) * (((h.1 + 1 : ℕ) : ℝ) + 1)) / 6) := by
        have hw_succ : wNat (h.1 + 1) = wNat h.1 + (((m : ℝ) * ((m : ℝ) + 2) -
            3 * ((h.1 + 1 : ℕ) : ℝ) * (((h.1 + 1 : ℕ) : ℝ) + 1)) / 6) := by
          dsimp only [wNat]; rw [Finset.sum_range_succ]
        split_ifs with hnext
        · exact hw_succ
        · have hm_eq : h.1 + 1 = m := by omega
          rw [← hw_succ, hm_eq, hwNat_m]
      have hprev_val : (if h0 : 0 < h.1 then wNat (h.1 - 1) else 0) =
          wNat h.1 - (((m : ℝ) * ((m : ℝ) + 2) - 3 * (h.1 : ℝ) * ((h.1 : ℝ) + 1)) / 6) := by
        split_ifs with h0
        · have hsucc : h.1 - 1 + 1 = h.1 := by omega
          have hw : wNat (h.1 - 1 + 1) = wNat (h.1 - 1) +
              (((m : ℝ) * ((m : ℝ) + 2) -
                3 * ((h.1 - 1 + 1 : ℕ) : ℝ) * (((h.1 - 1 + 1 : ℕ) : ℝ) + 1)) / 6) := by
            dsimp only [wNat]; rw [Finset.sum_range_succ]
          rw [hsucc] at hw; linarith
        · have hh0 : h.1 = 0 := by omega
          simp [wNat, hh0]
      rw [hnext_val, hprev_val]; push_cast; ring
    have hcoeff_sum : ∀ h : Fin m, ∑ u : Fin m, wt u *
        (if u.1 = h.1 then (2 : ℝ) else if u.1 + 1 = h.1 ∨ h.1 + 1 = u.1 then -1 else 0) =
        2 * wt h - (if h' : h.1 + 1 < m then wt ⟨h.1 + 1, h'⟩ else 0) -
          (if h0 : 0 < h.1 then wt ⟨h.1 - 1, by omega⟩ else 0) := by
      intro h
      let sNext : Finset (Fin m) := if h' : h.1 + 1 < m then {⟨h.1 + 1, h'⟩} else ∅
      let sPrev : Finset (Fin m) := if h0 : 0 < h.1 then {⟨h.1 - 1, by omega⟩} else ∅
      rw [← Finset.sum_subset (Finset.subset_univ (insert h (sNext ∪ sPrev)))]
      · have hnot_mem : h ∉ sNext ∪ sPrev := by
          simp only [sNext, sPrev, Finset.mem_union]; split_ifs <;> simp [Fin.ext_iff] <;> omega
        have hsNext : ∑ u ∈ sNext, wt u *
            (if u.1 = h.1 then (2 : ℝ) else if u.1 + 1 = h.1 ∨ h.1 + 1 = u.1 then -1 else 0) =
            -(if h' : h.1 + 1 < m then wt ⟨h.1 + 1, h'⟩ else 0) := by
          dsimp only [sNext]; split_ifs with h'
          · rw [Finset.sum_singleton]; simp
          · simp
        have hsPrev : ∑ u ∈ sPrev, wt u *
            (if u.1 = h.1 then (2 : ℝ) else if u.1 + 1 = h.1 ∨ h.1 + 1 = u.1 then -1 else 0) =
            -(if h0 : 0 < h.1 then wt ⟨h.1 - 1, by omega⟩ else 0) := by
          dsimp only [sPrev]; split_ifs with h0
          · rw [Finset.sum_singleton]
            simp [show h.1 - 1 ≠ h.1 by omega, show h.1 - 1 + 1 = h.1 by omega]
          · simp
        rw [Finset.sum_insert hnot_mem, Finset.sum_union (by
          simp only [sNext, sPrev]; split_ifs <;>
            simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
              Finset.disjoint_singleton, ne_eq, Fin.ext_iff]; omega), hsNext, hsPrev]
        simp only [↓reduceIte]; ring
      · intro u _ hnot; simp only [sNext, sPrev, Finset.mem_insert, Finset.mem_union] at hnot
        split_ifs with h1 h2
        · exact False.elim (hnot (Or.inl (Fin.ext h1)))
        · rcases h2 with h2a | h2b
          · exact False.elim
              (hnot (Or.inr (Or.inr (by split_ifs <;> simp [Fin.ext_iff] <;> omega))))
          · exact False.elim
              (hnot (Or.inr (Or.inl (by split_ifs <;> simp [Fin.ext_iff] <;> omega))))
        · ring
    have hAX : ∀ h : Fin m, ⁅A, Xadj h⁆ = ((h.1 + 1 : ℝ)) • Yadj h := by
      intro h; dsimp only [A, Xadj, Yadj]; rw [finset_sum_lie]
      simp_rw [smul_lie, bracket_suElem_adj, smul_smul]
      rw [← Finset.sum_smul, hcoeff_sum, hwt_diff]
    have hAY : ∀ h : Fin m, ⁅A, Yadj h⁆ = -((h.1 + 1 : ℝ)) • Xadj h := by
      intro h; dsimp only [A, Xadj, Yadj]; rw [finset_sum_lie]
      simp_rw [smul_lie, bracket_suElem_adj_imag, smul_smul]; rw [← Finset.sum_smul]
      have hneg : ∑ u : Fin m, wt u *
          (if u.1 = h.1 then (-2 : ℝ) else if u.1 + 1 = h.1 ∨ h.1 + 1 = u.1 then 1 else 0) =
          -(∑ u : Fin m, wt u *
            (if u.1 = h.1 then (2 : ℝ) else if u.1 + 1 = h.1 ∨ h.1 + 1 = u.1 then -1 else 0)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [hneg, hcoeff_sum, hwt_diff]
    let adA := LieAlgebra.ad ℝ (specialUnitaryLieSubalgebra n) A
    have had2 : ∀ k : ℕ, (adA ^ (2 * k)) B = ∑ h : Fin m, (-((h.1 + 1 : ℝ) ^ 2)) ^ k • Xadj h := by
      intro k; induction k with
      | zero => simp [B]
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_two,
          mul_apply_eq_comp, mul_apply_eq_comp, ih, map_sum, map_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [map_smul, map_smul, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hAX h, lie_smul, hAY h]
        module
    have had_mem : ∀ r : ℕ, (adA ^ r) B ∈ L := by
      intro r; induction r with | zero => simpa using hB_mem | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]; exact L.lie_mem hA_mem ih
    let ev : Fin m → ℝ := fun h => -((h.1 + 1 : ℝ) ^ 2)
    have hev_inj : Function.Injective ev := by
      intro h₁ h₂ heq; dsimp only [ev] at heq
      have hpos1 : (0 : ℝ) < (h₁.1 : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (h₂.1 : ℝ) + 1 := by positivity
      have hlin : (h₁.1 : ℝ) + 1 = (h₂.1 : ℝ) + 1 := by nlinarith
      exact Fin.ext (by exact_mod_cast (by linarith : (h₁.1 : ℝ) = (h₂.1 : ℝ)))
    let V : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde ev
    have hV_inv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hev_inj))
    have hXadj_mem : ∀ h₀ : Fin m, Xadj h₀ ∈ L := by
      intro h₀
      have hlin : ∑ r : Fin m, V⁻¹ r h₀ • (adA ^ (2 * r.1)) B = Xadj h₀ := by
        simp_rw [had2, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        simp_rw [mul_comm (V⁻¹ _ h₀), ← Finset.sum_smul]; rw [Finset.sum_eq_single h₀]
        · have hent : ∑ r : Fin m, V h₀ r * V⁻¹ r h₀ = 1 := by
            change (V * V⁻¹) h₀ h₀ = 1; rw [hV_inv]; simp
          dsimp only [V, Matrix.vandermonde_apply, ev] at hent; rw [hent, one_smul]
        · intro h _ hne
          have hent : ∑ r : Fin m, V h r * V⁻¹ r h₀ = 0 := by
            change (V * V⁻¹) h h₀ = 0; rw [hV_inv]; simp [hne]
          dsimp only [V, Matrix.vandermonde_apply, ev] at hent; rw [hent, zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hlin]
      exact L.toSubmodule.sum_mem fun r _ => L.toSubmodule.smul_mem _ (had_mem (2 * r.1))
    have hYadj_mem : ∀ h : Fin m, Yadj h ∈ L := by
      intro h; have h1 := L.lie_mem hA_mem (hXadj_mem h); rw [hAX h] at h1
      have hpos : (0 : ℝ) < (h.1 : ℝ) + 1 := by positivity
      have hne : (h.1 : ℝ) + 1 ≠ 0 := by linarith
      rw [← one_smul ℝ (Yadj h), ← inv_mul_cancel₀ hne, mul_smul]; exact L.toSubmodule.smul_mem _ h1
    have hDiag_mem : ∀ h : Fin m, suElem n (Sum.inl h) ∈ L := by
      intro h; have h1 := L.lie_mem (hXadj_mem h) (hYadj_mem h); rw [bracket_suElem_diag] at h1
      simpa [smul_smul] using L.toSubmodule.smul_mem ((2 : ℝ)⁻¹) h1
    have hOff_mem : ∀ (d : ℕ) (j k : Fin n) (hjk : j < k), k.1 - j.1 = d →
        suElem n (Sum.inr (Sum.inl ⟨(j, k), hjk⟩)) ∈ L ∧
          suElem n (Sum.inr (Sum.inr ⟨(j, k), hjk⟩)) ∈ L := by
      intro d; induction d with
      | zero => intro j k hjk hd; have : j.1 < k.1 := hjk; omega
      | succ d ih =>
        intro j k hjk hd
        rcases eq_or_ne d 0 with rfl | hd0
        · have hk_eq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 : suElem n (Sum.inr (Sum.inl ⟨(j, k), hjk⟩)) = Xadj ⟨j.1, by omega⟩ := by
            dsimp only [Xadj]; congr 3; ext1; ext <;> simp [hk_eq]
          have h2 : suElem n (Sum.inr (Sum.inr ⟨(j, k), hjk⟩)) = Yadj ⟨j.1, by omega⟩ := by
            dsimp only [Yadj]; congr 3; ext1; ext <;> simp [hk_eq]
          exact ⟨h1 ▸ hXadj_mem _, h2 ▸ hYadj_mem _⟩
        · let mid : Fin n := ⟨j.1 + 1, by omega⟩
          have hjk_lt : j.1 < k.1 := hjk
          have hjm : j < mid := by simp [mid, Fin.lt_def]
          have hmk : mid < k := by simp only [mid, Fin.lt_def]; omega
          have hXjm : suElem n (Sum.inr (Sum.inl ⟨(j, mid), hjm⟩)) ∈ L := by
            have h1 : suElem n (Sum.inr (Sum.inl ⟨(j, mid), hjm⟩)) = Xadj ⟨j.1, by omega⟩ := rfl
            exact h1 ▸ hXadj_mem _
          obtain ⟨hXmk, hYmk⟩ := ih mid k hmk (by dsimp only [mid]; omega)
          exact ⟨bracket_suElem_chain_real n j mid k hjm hmk ▸ L.lie_mem hXjm hXmk,
            bracket_suElem_chain_imag n j mid k hjm hmk ▸ L.lie_mem hXjm hYmk⟩
    rw [isLieGeneratingSystem_iff, eq_top_iff]; intro A' _
    have hsum : ∑ idx : SUIdx n, (suIndexEquiv n).symm A' idx • suElem n idx ∈ L := by
      refine Submodule.sum_mem L.toSubmodule fun idx _ => Submodule.smul_mem L.toSubmodule _ ?_
      rcases idx with h | ⟨⟨j, k⟩, hjk⟩ | ⟨⟨j, k⟩, hjk⟩
      · exact hDiag_mem h
      · exact (hOff_mem (k.1 - j.1) j k hjk rfl).1
      · exact (hOff_mem (k.1 - j.1) j k hjk rfl).2
    rw [← (suIndexEquiv n).apply_symm_apply A']
    exact hsum

/-- The minimal Lie-length among all `g`-tuples generating `𝔰𝔲(n)` (defaulting to `0` if none
exists, e.g., when `g = 0` or `g = 1` for `n ≥ 2`). -/
def minSULieLength (n g : ℕ) : ℕ := by
  classical
  exact if _ : ∃ S : Fin g → specialUnitaryLieSubalgebra n,
      IsLieGeneratingSystem ℝ (Set.range S) then
    sInf {l : ℕ | ∃ S : Fin g → specialUnitaryLieSubalgebra n,
      IsLieGeneratingSystem ℝ (Set.range S) ∧ lieLength ℝ (Set.range S) = l}
  else 0

theorem minSULieLength_le {n g : ℕ} {S : Fin g → specialUnitaryLieSubalgebra n}
    (hgen : IsLieGeneratingSystem ℝ (Set.range S)) :
    minSULieLength n g ≤ lieLength ℝ (Set.range S) := by
  classical
  simp only [minSULieLength]; split_ifs with hex
  · exact Nat.sInf_le ⟨S, hgen, rfl⟩
  · exact absurd ⟨S, hgen⟩ hex

theorem exists_minSULieLength_tuple {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    ∃ S : Fin g → specialUnitaryLieSubalgebra n,
      IsLieGeneratingSystem ℝ (Set.range S) ∧ lieLength ℝ (Set.range S) = minSULieLength n g := by
  classical
  obtain ⟨S₀, hgen₀⟩ := exists_lieGeneratingTuple_su (n := n) (g := g) hn hg
  simp only [minSULieLength]; split_ifs with hex
  · exact Nat.sInf_mem (s := {l : ℕ | ∃ S : Fin g → specialUnitaryLieSubalgebra n,
      IsLieGeneratingSystem ℝ (Set.range S) ∧ lieLength ℝ (Set.range S) = l}) ⟨_, S₀, hgen₀, rfl⟩
  · exact absurd ⟨S₀, hgen₀⟩ hex

/-- For any fixed `g ≥ 2`, a generic `g`-tuple of elements of `𝔰𝔲(n)` has Lie-length scaling as
`Θ(log n)` almost surely with respect to Lebesgue measure on `(ℝ^(n ^ 2 - 1))^g`
(`conj:lielength`). -/
def SULieLengthConjecture : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
      MeasureTheory.volume
        {X : Fin g → Fin (n ^ 2 - 1) → ℝ |
          let S := fun r => suCoordEquiv n (X r)
          ¬(IsLieGeneratingSystem ℝ (Set.range S) ∧
            c₁ * Real.log n ≤ (lieLength ℝ (Set.range S) : ℝ) ∧
            (lieLength ℝ (Set.range S) : ℝ) ≤ c₂ * Real.log n)} = 0

private inductive RightNestedWord (g : ℕ) : Type
  | single (r : Fin g) | cons (r : Fin g) (tail : RightNestedWord g)

private def RightNestedWord.length {g : ℕ} : RightNestedWord g → ℕ
  | .single _ => 1 | .cons _ t => t.length + 1

private theorem RightNestedWord.length_pos {g : ℕ} : ∀ w : RightNestedWord g, 1 ≤ w.length
  | .single _ => le_rfl | .cons _ t => Nat.le_add_left 1 t.length

private def RightNestedWord.evalLie {g : ℕ} {L : Type*} [LieRing L] (S : Fin g → L) :
    RightNestedWord g → L
  | .single r => S r | .cons r t => ⁅S r, t.evalLie S⁆

private theorem nestedBracketSubmodule_range_eq_span_words (R : Type*) {L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {g : ℕ} (S : Fin g → L) :
    ∀ m : ℕ, 1 ≤ m → nestedBracketSubmodule R (Set.range S) m =
      Submodule.span R {x : L | ∃ w : RightNestedWord g, w.length = m ∧ w.evalLie S = x} := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    rw [nestedBracketSubmodule_one]; congr 1; ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨.single r, rfl, rfl⟩
    · rintro ⟨w, hw, hwx⟩; subst hwx; cases w with
      | single r => exact ⟨r, rfl⟩
      | cons _ t => have := t.length_pos; simp [RightNestedWord.length] at hw; omega
  | succ k hk ih =>
    rw [nestedBracketSubmodule_succ_of_one_le _ hk, ih]; apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨r, rfl⟩, x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem _ hw =>
        obtain ⟨w, hw_len, rfl⟩ := hw
        exact Submodule.subset_span ⟨.cons r w, by simp [RightNestedWord.length, hw_len], rfl⟩
      | zero => simp | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
    · rw [Submodule.span_le]; rintro _ ⟨w, hw_len, rfl⟩; cases w with
      | single _ => simp [RightNestedWord.length] at hw_len; omega
      | cons r t =>
        exact Submodule.subset_span ⟨S r, ⟨r, rfl⟩, t.evalLie S,
          Submodule.subset_span ⟨t, by simp [RightNestedWord.length] at hw_len; omega, rfl⟩, rfl⟩

private def suBracketPoly (n : ℕ) {σ : Type*}
    (x y : Fin (n ^ 2 - 1) → MvPolynomial σ ℝ) (i : Fin (n ^ 2 - 1)) : MvPolynomial σ ℝ :=
  ∑ a : Fin (n ^ 2 - 1), ∑ b : Fin (n ^ 2 - 1),
    MvPolynomial.C ((suCoordEquiv n).symm ⁅suBasis n a, suBasis n b⁆ i) * x a * y b

private theorem aeval_suBracketPoly (n : ℕ) {σ : Type*} (z : σ → ℝ)
    (x y : Fin (n ^ 2 - 1) → MvPolynomial σ ℝ) (i : Fin (n ^ 2 - 1)) :
    MvPolynomial.aeval z (suBracketPoly n x y i) =
      ((suCoordEquiv n).symm
        ⁅suCoordEquiv n (fun a => MvPolynomial.aeval z (x a)),
          suCoordEquiv n (fun b => MvPolynomial.aeval z (y b))⁆) i := by
  have hx_eq : suCoordEquiv n (fun a => MvPolynomial.aeval z (x a)) =
      ∑ a : Fin (n ^ 2 - 1), MvPolynomial.aeval z (x a) • suBasis n a := by
    conv_lhs =>
      rw [← (Pi.basisFun ℝ (Fin (n ^ 2 - 1))).sum_repr (fun a => MvPolynomial.aeval z (x a))]
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by simp [suBasis]
  have hy_eq : suCoordEquiv n (fun b => MvPolynomial.aeval z (y b)) =
      ∑ b : Fin (n ^ 2 - 1), MvPolynomial.aeval z (y b) • suBasis n b := by
    conv_lhs =>
      rw [← (Pi.basisFun ℝ (Fin (n ^ 2 - 1))).sum_repr (fun b => MvPolynomial.aeval z (y b))]
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by simp [suBasis]
  rw [hx_eq, hy_eq, finset_sum_lie]; simp_rw [finset_lie_sum, smul_lie, lie_smul]
  rw [map_sum]; simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [suBracketPoly]; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]; ring

private def RightNestedWord.evalPoly (n g : ℕ) :
    RightNestedWord g → Fin (n ^ 2 - 1) → MvPolynomial (Fin g × Fin (n ^ 2 - 1)) ℝ
  | .single r, i => MvPolynomial.X (r, i)
  | .cons r t, i => suBracketPoly n (fun a => MvPolynomial.X (r, a)) (t.evalPoly n g) i

private theorem aeval_evalPoly (n g : ℕ) (X : Fin g → Fin (n ^ 2 - 1) → ℝ) :
    ∀ (w : RightNestedWord g) (i : Fin (n ^ 2 - 1)),
      MvPolynomial.aeval (realTupleCoordEquiv g (n ^ 2 - 1) X) (w.evalPoly n g i) =
        ((suCoordEquiv n).symm (w.evalLie (fun r => suCoordEquiv n (X r)))) i
  | .single r, i => by
    simp only [RightNestedWord.evalPoly, RightNestedWord.evalLie, MvPolynomial.aeval_X]
    rw [realTupleCoordEquiv_apply g (n ^ 2 - 1) X (r, i), LinearEquiv.symm_apply_apply]
  | .cons r t, i => by
    simp only [RightNestedWord.evalPoly, RightNestedWord.evalLie]; rw [aeval_suBracketPoly]
    have hx : (fun a => MvPolynomial.aeval (realTupleCoordEquiv g (n ^ 2 - 1) X)
        (MvPolynomial.X (r, a) : MvPolynomial (Fin g × Fin (n ^ 2 - 1)) ℝ)) = X r := by
      ext a; rw [MvPolynomial.aeval_X, realTupleCoordEquiv_apply]
    have hy : (fun b => MvPolynomial.aeval (realTupleCoordEquiv g (n ^ 2 - 1) X)
        (t.evalPoly n g b)) =
        (suCoordEquiv n).symm (t.evalLie (fun r' => suCoordEquiv n (X r'))) := by
      ext b; exact aeval_evalPoly n g X t b
    rw [hx, hy, (suCoordEquiv n).apply_symm_apply]

/-- For every `n ≥ 1` and `g ≥ 2`, the set of `g`-tuples in `𝔰𝔲(n)` (parameterized via
`suCoordEquiv n : (Fin (n ^ 2 - 1) → ℝ) ≃ₗ[ℝ] 𝔰𝔲(n)`) that fail to generate `𝔰𝔲(n)` with minimal
Lie-length `minSULieLength n g` has Lebesgue measure zero. -/
theorem generic_su_lieLength_eq_min {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    MeasureTheory.volume
      {X : Fin g → Fin (n ^ 2 - 1) → ℝ |
        let S := fun r => suCoordEquiv n (X r)
        ¬(IsLieGeneratingSystem ℝ (Set.range S) ∧
          lieLength ℝ (Set.range S) = minSULieLength n g)} = 0 := by
  let d := n ^ 2 - 1; let l := minSULieLength n g
  obtain ⟨S₀, hgen₀, hlen₀⟩ := exists_minSULieLength_tuple (n := n) (g := g) hn hg
  have htop₀ : cumulNestedBracketSubmodule ℝ (Set.range S₀) l = ⊤ := by
    dsimp only [l]; rw [← hlen₀]
    refine cumulNestedBracketSubmodule_lieLength_eq_top ?_
    obtain ⟨k, _, hk⟩ := exists_cumulNestedBracketSubmodule_eq_top_of_finiteDimensional hgen₀
    exact ⟨k, hk⟩
  let WSet : Set (specialUnitaryLieSubalgebra n) :=
    {x | ∃ w : RightNestedWord g, 1 ≤ w.length ∧ w.length ≤ l ∧ w.evalLie S₀ = x}
  have hspan₀ : Submodule.span ℝ WSet = ⊤ := by
    rw [eq_top_iff, ← htop₀, cumulNestedBracketSubmodule_def]; refine iSup₂_le fun m hm => ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hml⟩
    rw [nestedBracketSubmodule_range_eq_span_words ℝ S₀ m hm1, Submodule.span_le]
    rintro _ ⟨w, hw_len, rfl⟩
    exact Submodule.subset_span ⟨w, hm1.trans_eq hw_len.symm, hw_len.trans_le hml, rfl⟩
  obtain ⟨b, hb_sub, hb_span_eq, hb_li⟩ := exists_linearIndependent ℝ WSet
  let _ : Finite b := hb_li.finite
  let _ : Fintype b := Fintype.ofFinite b
  let bBasis : Module.Basis b ℝ (specialUnitaryLieSubalgebra n) := Module.Basis.mk hb_li
    (by rw [Subtype.range_coe_subtype]; exact le_of_eq (hb_span_eq.trans hspan₀).symm)
  have hcard_b : Fintype.card b = d := by
    rw [← Module.finrank_eq_card_basis bBasis, finrank_specialUnitaryLieSubalgebra]
  let eIdx : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard_b).symm
  let w : Fin d → RightNestedWord g := fun h => Classical.choose (hb_sub (eIdx h).2)
  have hw_spec : ∀ h : Fin d, 1 ≤ (w h).length ∧ (w h).length ≤ l ∧ (w h).evalLie S₀ = (eIdx h).1 :=
    fun h => Classical.choose_spec (hb_sub (eIdx h).2)
  have hw_li₀ : LinearIndependent ℝ (fun h : Fin d => (w h).evalLie S₀) := by
    have heq : (fun h : Fin d => (w h).evalLie S₀) = (fun x : b => x.1) ∘ eIdx :=
      funext fun h => (hw_spec h).2.2
    rw [heq]; exact hb_li.comp eIdx eIdx.injective
  let Mpoly : Matrix (Fin d) (Fin d) (MvPolynomial (Fin g × Fin d) ℝ) :=
    Matrix.of fun i h => (w h).evalPoly n g i
  let P : MvPolynomial (Fin g × Fin d) ℝ := Mpoly.det
  let X₀ : Fin g → Fin d → ℝ := fun r => (suCoordEquiv n).symm (S₀ r)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have heval0 : MvPolynomial.aeval (realTupleCoordEquiv g d X₀) P = 0 := by rw [hP0, map_zero]
    have hmat : MvPolynomial.aeval (realTupleCoordEquiv g d X₀) P =
        (Matrix.of fun i h : Fin d => ((suCoordEquiv n).symm ((w h).evalLie S₀)) i).det := by
      dsimp only [P, Mpoly]; rw [AlgHom.map_det]; congr 1; ext i h
      have hS₀ : (fun r => suCoordEquiv n (X₀ r)) = S₀ :=
        funext fun r => (suCoordEquiv n).apply_symm_apply (S₀ r)
      simpa [hS₀] using aeval_evalPoly n g X₀ (w h) i
    rw [hmat] at heval0
    have hcols_li :
        LinearIndependent ℝ (fun h : Fin d => (suCoordEquiv n).symm ((w h).evalLie S₀)) :=
      ((suCoordEquiv n).symm.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mpr hw_li₀
    have hdet_ne :
        (Matrix.of fun i h : Fin d => ((suCoordEquiv n).symm ((w h).evalLie S₀)) i).det ≠ 0 := by
      intro h0; obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; apply hv_ne
      rw [Fintype.linearIndependent_iff] at hcols_li; ext i
      exact hcols_li v
        (funext fun j => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_mul j) i
    exact hdet_ne heval0
  refine MeasureTheory.measure_mono_null
    (fun X hX => ?_) (volume_setOf_realTuple_poly_eq_zero hP_ne)
  simp only [Set.mem_ofPred_eq] at hX ⊢; by_contra hP_nz; apply hX
  let S : Fin g → specialUnitaryLieSubalgebra n := fun r => suCoordEquiv n (X r)
  have hdet_nz :
      (Matrix.of fun i h : Fin d => ((suCoordEquiv n).symm ((w h).evalLie S)) i).det ≠ 0 := by
    have hmat : MvPolynomial.aeval (realTupleCoordEquiv g d X) P =
        (Matrix.of fun i h : Fin d => ((suCoordEquiv n).symm ((w h).evalLie S)) i).det := by
      dsimp only [P, Mpoly]; rw [AlgHom.map_det]; congr 1; ext i h
      exact aeval_evalPoly n g X (w h) i
    rwa [← hmat]
  have hli : LinearIndependent ℝ (fun h : Fin d => (w h).evalLie S) :=
    ((suCoordEquiv n).symm.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mp
      (Matrix.linearIndependent_cols_of_det_ne_zero hdet_nz)
  have hspan_top : Submodule.span ℝ (Set.range (fun h : Fin d => (w h).evalLie S)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_specialUnitaryLieSubalgebra]
  have hcumul_top : cumulNestedBracketSubmodule ℝ (Set.range S) l = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]; rintro _ ⟨h, rfl⟩
    obtain ⟨hw1, hwl, _⟩ := hw_spec h
    have hmem_nested : (w h).evalLie S ∈ nestedBracketSubmodule ℝ (Set.range S) (w h).length := by
      rw [nestedBracketSubmodule_range_eq_span_words ℝ S (w h).length hw1]
      exact Submodule.subset_span ⟨w h, rfl, rfl⟩
    exact (le_biSup (nestedBracketSubmodule ℝ (Set.range S))
      (Finset.mem_Icc.mpr ⟨hw1, hwl⟩)) hmem_nested
  have hgen : IsLieGeneratingSystem ℝ (Set.range S) := by
    rw [isLieGeneratingSystem_iff, ← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule,
      lieSpan_eq_iSup_nestedBracketSubmodule, eq_top_iff, ← hcumul_top,
      cumulNestedBracketSubmodule_def]
    exact iSup₂_le fun m hm => le_iSup₂_of_le m (Finset.mem_Icc.mp hm).1 le_rfl
  exact ⟨hgen, le_antisymm (lieLength_le_of_cumulNestedBracketSubmodule_eq_top hcumul_top)
    (minSULieLength_le hgen)⟩

end Papers.arxiv_2301_08241
