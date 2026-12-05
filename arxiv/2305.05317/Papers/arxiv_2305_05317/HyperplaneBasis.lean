module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Wu, W. Lu, X. P. Qin, X. W. Cao,
   "Minimal Linear Codes Constructed from hierarchical posets with two levels", arXiv:2305.05317
   (v1), https://arxiv.org/abs/2305.05317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2305_05317.Defs
public import Papers.arxiv_2305_05317.MinimalCodes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Standard Bases, Orthogonal Hyperplane Bases, Rank of $D_0$, and Hamming Weight Parity

This module formalizes the linear-algebraic and Hamming-weight infrastructure from Section 3 of
X. Wu, W. Lu, X. P. Qin, and X. W. Cao, *"Minimal Linear Codes Constructed from hierarchical posets
with two levels"* (`arXiv:2305.05317v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2305_05317`:

1. **Standard basis and block linear independence**: `stdBasis` ($\mathbf{e}_i$),
   `linearIndependent_stdBasis`, `stdBasis_ne_one`, `linearIndependent_block_right`, and
   `isMinimalCodeword_of_li_in_orthSection` (deducing codeword minimality from $m + l - 1$
   linearly independent vectors in $H(\mathbf{u}, D)$).
2. **Hyperplane and affine bases avoiding the all-ones vector**: `orthHyperplaneBasis`,
   `exists_orthHyperplane_basis_ne_one` (constructing a basis of $\mathbf{u}^\perp \subseteq
   \mathbb{F}_2^m$ avoiding $\mathbf{1}$ when $m > 2$), and `exists_basis_dotProduct_one_ne_one`
   (constructing a basis of $\mathbb{F}_2^m$ with dot product $1$ against $\mathbf{u}$ and avoiding
   $\mathbf{1}$ when $m > 2$).
3. **Rank of $D_0$ and Hamming weight parity helpers**: `finrank_span_definingSetD0`
   ($\mathrm{rank}(D_0) = m + l$ when $m \ge 2$ and $l \ge 1$),
   `finrank_span_definingSetD0_of_eq_one` ($\mathrm{rank}(D_0) = l = n - 1$ when $m = 1$),
   `one_dotProduct_eq_zero_iff_even_hammingNorm`, `one_dotProduct_eq_one_iff_odd_hammingNorm`,
   `hammingNorm_one`, `hammingNorm_one_add_stdBasis`,
   `exists_weight_sub_one_dotProduct_zero_of_odd`,
   `exists_weight_sub_one_dotProduct_one_of_even`, and `mem_definingSetD1_of_hammingNorm_ge`.

## Main declarations

* `Papers.arxiv_2305_05317.stdBasis`, `Papers.arxiv_2305_05317.linearIndependent_stdBasis`,
  `Papers.arxiv_2305_05317.linearIndependent_block_right`,
  `Papers.arxiv_2305_05317.isMinimalCodeword_of_li_in_orthSection`.
* `Papers.arxiv_2305_05317.orthHyperplaneBasis`,
  `Papers.arxiv_2305_05317.exists_orthHyperplane_basis_ne_one`,
  `Papers.arxiv_2305_05317.exists_basis_dotProduct_one_ne_one`.
* `Papers.arxiv_2305_05317.finrank_span_definingSetD0`,
  `Papers.arxiv_2305_05317.finrank_span_definingSetD0_of_eq_one`.
* `Papers.arxiv_2305_05317.one_dotProduct_eq_zero_iff_even_hammingNorm`,
  `Papers.arxiv_2305_05317.one_dotProduct_eq_one_iff_odd_hammingNorm`,
  `Papers.arxiv_2305_05317.hammingNorm_one_add_stdBasis`,
  `Papers.arxiv_2305_05317.exists_weight_sub_one_dotProduct_zero_of_odd`,
  `Papers.arxiv_2305_05317.exists_weight_sub_one_dotProduct_one_of_even`,
  `Papers.arxiv_2305_05317.mem_definingSetD1_of_hammingNorm_ge`.

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`):
  * Section 3, standard basis notation (`main.tex` L248–253): `stdBasis`,
    `linearIndependent_stdBasis`.
  * Section 3, proof of `\label{32}` (`main.tex` L265–282): `finrank_span_definingSetD0`,
    `finrank_span_definingSetD0_of_eq_one`, `linearIndependent_block_right`,
    `isMinimalCodeword_of_li_in_orthSection`, `orthHyperplaneBasis`,
    `exists_orthHyperplane_basis_ne_one`, `exists_basis_dotProduct_one_ne_one`.
  * Section 3, proof of `\label{33}(4)(iii)` (`main.tex` L338–343):
    `one_dotProduct_eq_zero_iff_even_hammingNorm`, `one_dotProduct_eq_one_iff_odd_hammingNorm`,
    `hammingNorm_one_add_stdBasis`, `exists_weight_sub_one_dotProduct_zero_of_odd`,
    `exists_weight_sub_one_dotProduct_one_of_even`, `mem_definingSetD1_of_hammingNorm_ge`.
-/

public section

namespace Papers.arxiv_2305_05317

open Finset Matrix Set

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma nextFin_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (if h : i.1 + 1 < m then (⟨i.1 + 1, h⟩ : Fin m) else ⟨0, by omega⟩) ≠ i := by
  by_cases h : i.1 + 1 < m
  · simp [h, Fin.ext_iff]
  · simp [h, Fin.ext_iff]
    omega

/-! ### 1. Standard basis and block linear independence -/

section StandardBasisAndBlocks

/-- Standard basis vector $\mathbf{e}_i$ in `Fin n → ZMod 2`. -/
def stdBasis (n : ℕ) (i : Fin n) : Fin n → ZMod 2 :=
  Pi.single i 1

/-- Definitional expansion of `stdBasis`. -/
theorem stdBasis_def (n : ℕ) (i : Fin n) :
    stdBasis n i = Pi.single i 1 := by
  rfl

/-- Coordinate evaluation of `stdBasis n i`. -/
@[simp, grind =]
theorem stdBasis_apply (n : ℕ) (i j : Fin n) :
    stdBasis n i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ZMod 2) j

/-- Every standard basis vector `stdBasis n i` is nonzero. -/
theorem stdBasis_ne_zero (n : ℕ) (i : Fin n) : stdBasis n i ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

/-- The standard basis vectors `stdBasis n` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_stdBasis (n : ℕ) :
    LinearIndependent (ZMod 2) (stdBasis n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hci := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hci
  exact hci

/-- When `2 ≤ m`, no standard basis vector `stdBasis m i` equals the all-ones vector `1`. -/
theorem stdBasis_ne_one {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    stdBasis m i ≠ 1 := by
  intro h
  let j : Fin m := if hlt : i.1 + 1 < m then ⟨i.1 + 1, hlt⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := nextFin_ne hm i
  have hj := congrFun h j
  simp [hij] at hj

/-- Right dot product with `stdBasis n i` extracts the `i`-th coordinate. -/
@[simp]
theorem dotProduct_stdBasis (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    x ⬝ᵥ stdBasis n i = x i := by
  simp only [dotProduct, stdBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Left dot product with `stdBasis n i` extracts the `i`-th coordinate. -/
@[simp]
theorem stdBasis_dotProduct (n : ℕ) (i : Fin n) (x : Fin n → ZMod 2) :
    stdBasis n i ⬝ᵥ x = x i := by
  rw [dotProduct_comm, dotProduct_stdBasis]

/-- Block linear independence in `Fin (m + l) → ZMod 2`: if `v : Fin p → (Fin l → ZMod 2)` is
linearly independent and `y : Fin q → (Fin m → ZMod 2)` is linearly independent, then the
concatenated `Fin (p + q)` family `{(0, v r)} ∪ {(y s, w s)}` is linearly independent. -/
theorem linearIndependent_block_right {m l p q : ℕ}
    {v : Fin p → (Fin l → ZMod 2)} (hv : LinearIndependent (ZMod 2) v)
    {y : Fin q → (Fin m → ZMod 2)} (hy : LinearIndependent (ZMod 2) y)
    (w : Fin q → (Fin l → ZMod 2)) :
    LinearIndependent (ZMod 2)
      (Fin.addCases (fun r ↦ (finSplitEquiv m l).symm (0, v r))
        (fun s ↦ (finSplitEquiv m l).symm (y s, w s))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.addCases_left, Fin.addCases_right] at hc
  have hc1 := congrArg (fun x ↦ (finSplitEquiv m l x).1) hc
  have hc2 := congrArg (fun x ↦ (finSplitEquiv m l x).2) hc
  simp only [map_add, map_sum, LinearEquiv.map_smul, (finSplitEquiv m l).apply_symm_apply,
    map_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_zero, Finset.sum_const_zero,
    zero_add] at hc1 hc2
  have hcq : ∀ s : Fin q, c (Fin.natAdd p s) = 0 :=
    Fintype.linearIndependent_iff.mp hy (fun s ↦ c (Fin.natAdd p s)) hc1
  have hcp : ∀ r : Fin p, c (Fin.castAdd q r) = 0 := by
    refine Fintype.linearIndependent_iff.mp hv (fun r ↦ c (Fin.castAdd q r)) ?_
    simpa [hcq] using hc2
  intro k
  exact Fin.addCases (fun r ↦ hcp r) (fun s ↦ hcq s) k

/-- If `k = m + l - 1` linearly independent vectors in `D` are all orthogonal to a nonzero vector
`u : Fin (m + l) → ZMod 2`, then `codeword Subtype.val u` is minimal in `setDefiningCode D`. -/
theorem isMinimalCodeword_of_li_in_orthSection {m l k : ℕ}
    {D : Set (Fin (m + l) → ZMod 2)} {u : Fin (m + l) → ZMod 2} (hu : u ≠ 0)
    (v : Fin k → (Fin (m + l) → ZMod 2))
    (hvD : ∀ i, v i ∈ D) (hvu : ∀ i, v i ⬝ᵥ u = 0)
    (hvli : LinearIndependent (ZMod 2) v) (hk : k = m + l - 1) :
    IsMinimalCodeword (setDefiningCode D) (codeword (Subtype.val : D → _) u) := by
  rw [setDefiningCode_def]
  refine isMinimalCodeword_of_finrank_orthSectionSpan (Subtype.val : D → _) hu ?_
  rw [Subtype.range_val]
  have hle : Submodule.span (ZMod 2) (Set.range v) ≤ orthSectionSpan u D := by
    rw [orthSectionSpan_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact mem_orthSection_iff.mpr ⟨hvD i, hvu i⟩
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤
      Module.finrank (ZMod 2) (orthSectionSpan u D) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank (ZMod 2) (orthSectionSpan u D) ≤
      Module.finrank (ZMod 2) (orthHyperplane u) :=
    Submodule.finrank_mono (orthSectionSpan_le_orthHyperplane u D)
  rw [finrank_span_eq_card hvli, Fintype.card_fin] at h1
  rw [finrank_orthHyperplane hu, Fintype.card_fin] at h2
  rw [Fintype.card_fin]
  omega

end StandardBasisAndBlocks

/-! ### 2. Hyperplane bases avoiding the all-ones vector -/

section HyperplaneBases

/-- Chosen basis of `orthHyperplane u` indexed by `Fin (k - 1)` for any nonzero
`u : Fin k → ZMod 2`. -/
noncomputable def orthHyperplaneBasis {k : ℕ} (u : Fin k → ZMod 2) (hu : u ≠ 0) :
    Fin (k - 1) → (Fin k → ZMod 2) :=
  let e := Module.finBasis (ZMod 2) (orthHyperplane u)
  have _hdim : Module.finrank (ZMod 2) (orthHyperplane u) = k - 1 := by
    simpa using finrank_orthHyperplane hu
  fun r ↦ (e ⟨r.1, by omega⟩ : Fin k → ZMod 2)

/-- Every vector in `orthHyperplaneBasis u hu` is orthogonal to `u`. -/
theorem orthHyperplaneBasis_dotProduct {k : ℕ} (u : Fin k → ZMod 2) (hu : u ≠ 0)
    (r : Fin (k - 1)) :
    orthHyperplaneBasis u hu r ⬝ᵥ u = 0 := by
  dsimp only [orthHyperplaneBasis]
  exact mem_orthHyperplane_iff.mp (Module.finBasis (ZMod 2) (orthHyperplane u) _).2

/-- `orthHyperplaneBasis u hu` is linearly independent over `ZMod 2`. -/
theorem linearIndependent_orthHyperplaneBasis {k : ℕ} (u : Fin k → ZMod 2) (hu : u ≠ 0) :
    LinearIndependent (ZMod 2) (orthHyperplaneBasis u hu) := by
  let e := Module.finBasis (ZMod 2) (orthHyperplane u)
  have hdim : Module.finrank (ZMod 2) (orthHyperplane u) = k - 1 := by
    simpa using finrank_orthHyperplane hu
  let f : Fin (k - 1) → Fin (Module.finrank (ZMod 2) (orthHyperplane u)) :=
    fun r ↦ ⟨r.1, by omega⟩
  have hf : Function.Injective f := fun r s h ↦ Fin.ext (by simpa [f] using h)
  exact ((orthHyperplane u).subtype.linearIndependent_iff_of_injOn
    (Subtype.val_injective.injOn)).mpr (e.linearIndependent.comp f hf)

/-- Every vector in `orthHyperplaneBasis u hu` is nonzero. -/
theorem orthHyperplaneBasis_ne_zero {k : ℕ} (u : Fin k → ZMod 2) (hu : u ≠ 0)
    (r : Fin (k - 1)) :
    orthHyperplaneBasis u hu r ≠ 0 :=
  (linearIndependent_orthHyperplaneBasis u hu).ne_zero r

/-- When `2 < m` and `u : Fin m → ZMod 2` is nonzero, there exists a linearly independent family
`β : Fin (m - 1) → (Fin m → ZMod 2)` in `orthHyperplane u` such that `β r ≠ 1` for all `r`. -/
theorem exists_orthHyperplane_basis_ne_one {m : ℕ} (hm : 2 < m)
    {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    ∃ β : Fin (m - 1) → (Fin m → ZMod 2),
      LinearIndependent (ZMod 2) β ∧
      (∀ r, β r ⬝ᵥ u = 0) ∧
      (∀ r, β r ≠ 1) := by
  classical
  let b := orthHyperplaneBasis u hu
  have hb_li := linearIndependent_orthHyperplaneBasis u hu
  have hb_dot := orthHyperplaneBasis_dotProduct u hu
  have hb_ne0 := orthHyperplaneBasis_ne_zero u hu
  by_cases h1 : ∀ r, b r ≠ 1
  · exact ⟨b, hb_li, hb_dot, h1⟩
  · push Not at h1
    obtain ⟨r0, hr0⟩ := h1
    let r1 : Fin (m - 1) := if hlt : r0.1 + 1 < m - 1 then ⟨r0.1 + 1, hlt⟩ else ⟨0, by omega⟩
    have hr01 : r1 ≠ r0 := nextFin_ne (by omega) r0
    let β : Fin (m - 1) → (Fin m → ZMod 2) :=
      fun r ↦ if r = r0 then b r0 + b r1 else b r
    refine ⟨β, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have htermL : ∀ r : Fin (m - 1),
          c r • β r = c r • b r + (if r = r0 then c r0 • b r1 else 0) := by
        intro r
        dsimp only [β]
        by_cases hrr0 : r = r0
        · subst hrr0
          simp [smul_add]
        · simp [hrr0]
      have htermR : ∀ r : Fin (m - 1),
          (if r = r1 then c r1 + c r0 else c r) • b r =
            c r • b r + (if r = r1 then c r0 • b r1 else 0) := by
        intro r
        by_cases hrr1 : r = r1
        · subst hrr1
          simp [add_smul]
        · simp [hrr1]
      have hsum : (∑ r : Fin (m - 1), c r • β r) =
          ∑ r : Fin (m - 1), (if r = r1 then c r1 + c r0 else c r) • b r := by
        rw [Finset.sum_congr rfl fun r _ ↦ htermL r, Finset.sum_add_distrib,
          Finset.sum_congr rfl fun r _ ↦ htermR r, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc' : (∑ r : Fin (m - 1), (if r = r1 then c r1 + c r0 else c r) • b r) = 0 :=
        hsum.symm.trans hc
      have hcoeff := Fintype.linearIndependent_iff.mp hb_li _ hc'
      have hcr0 : c r0 = 0 := by simpa [hr01.symm] using hcoeff r0
      intro r
      by_cases hrr1 : r = r1
      · subst hrr1
        have hcr1 := hcoeff r1
        simpa [hcr0] using hcr1
      · simpa [hrr1] using hcoeff r
    · intro r
      dsimp only [β]
      by_cases hrr0 : r = r0
      · subst hrr0
        simp only [↓reduceIte]
        rw [add_dotProduct, hb_dot, hb_dot, add_zero]
      · simp only [hrr0, ↓reduceIte]
        exact hb_dot r
    · intro r hreq1
      dsimp only [β] at hreq1
      by_cases hrr0 : r = r0
      · subst hrr0
        simp only [↓reduceIte, hr0] at hreq1
        have hb1 : b r1 = 0 := by
          ext i
          have hi := congrFun hreq1 i
          rcases zmod2_eq_zero_or_one (b r1 i) with hb1i | hb1i
          · exact hb1i
          · simp [hb1i] at hi
        exact hb_ne0 r1 hb1
      · simp only [hrr0, ↓reduceIte] at hreq1
        have hrinj : r = r0 := hb_li.injective (hreq1.trans hr0.symm)
        exact hrr0 hrinj

/-- When `2 < m` and `u : Fin m → ZMod 2` is nonzero, there exists a basis
`β : Fin m → (Fin m → ZMod 2)` such that `β i ⬝ᵥ u = 1` and `β i ≠ 1` for all `i : Fin m`. -/
theorem exists_basis_dotProduct_one_ne_one {m : ℕ} (hm : 2 < m)
    {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    ∃ β : Fin m → (Fin m → ZMod 2),
      LinearIndependent (ZMod 2) β ∧
      (∀ i, β i ⬝ᵥ u = 1) ∧
      (∀ i, β i ≠ 1) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have huj : u j = 1 := zmod2_ne_zero_iff_eq_one.mp hj
  let β0 : Fin m → ZMod 2 := stdBasis m j
  have hβ0_dot : β0 ⬝ᵥ u = 1 := by
    rw [stdBasis_dotProduct, huj]
  let b := orthHyperplaneBasis u hu
  have hb_li := linearIndependent_orthHyperplaneBasis u hu
  have hb_dot := orthHyperplaneBasis_dotProduct u hu
  let tildeβ : Fin m → (Fin m → ZMod 2) :=
    fun i ↦ if hi : i.1 = 0 then β0 else β0 + b ⟨i.1 - 1, by omega⟩
  have htilde_dot : ∀ i, tildeβ i ⬝ᵥ u = 1 := by
    intro i
    dsimp only [tildeβ]
    split_ifs with hi
    · exact hβ0_dot
    · rw [add_dotProduct, hβ0_dot, hb_dot ⟨i.1 - 1, by omega⟩, add_zero]
  have htilde_li : LinearIndependent (ZMod 2) tildeβ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdot := congrArg (· ⬝ᵥ u) hc
    rw [zero_dotProduct, sum_dotProduct] at hdot
    simp_rw [smul_dotProduct, htilde_dot, smul_eq_mul, mul_one] at hdot
    have hm_eq : 1 + (m - 1) = m := by omega
    let e : Fin (1 + (m - 1)) ≃ Fin m := finCongr hm_eq
    have he0 : e (Fin.castAdd (m - 1) 0) = ⟨0, by omega⟩ := Fin.ext rfl
    have hes : ∀ r : Fin (m - 1), e (Fin.natAdd 1 r) = ⟨r.1 + 1, by omega⟩ :=
      fun r ↦ Fin.ext (Nat.add_comm 1 r.1)
    have htilde0 : tildeβ ⟨0, by omega⟩ = β0 := by simp [tildeβ]
    have htildeS : ∀ r : Fin (m - 1), tildeβ ⟨r.1 + 1, by omega⟩ = β0 + b r := fun r ↦ by
      simp [tildeβ]
    have hsplit : (∑ i : Fin m, c i • tildeβ i) =
        (∑ i : Fin m, c i) • β0 +
          ∑ r : Fin (m - 1), c ⟨r.1 + 1, by omega⟩ • b r := by
      rw [← Fintype.sum_equiv e (fun k ↦ c (e k) • tildeβ (e k)) (fun i ↦ c i • tildeβ i)
        fun _ ↦ rfl]
      rw [← Fintype.sum_equiv e (fun k ↦ c (e k)) c fun _ ↦ rfl]
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, he0,
        htilde0]
      simp only [hes, htildeS, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [add_smul, add_assoc]
    rw [hsplit, hdot, zero_smul, zero_add] at hc
    have hcr := Fintype.linearIndependent_iff.mp hb_li _ hc
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      rw [← Fintype.sum_equiv e (fun k ↦ c (e k)) c fun _ ↦ rfl, Fin.sum_univ_add,
        Fin.sum_univ_one, he0] at hdot
      simp only [hes, hcr, Finset.sum_const_zero, add_zero] at hdot
      exact hdot
    intro i
    by_cases hi : i.1 = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
      rwa [hieq]
    · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi
      have hieq : i = ⟨(i.1 - 1) + 1, (Nat.sub_add_cancel hi1).symm ▸ i.2⟩ :=
        Fin.ext (Nat.sub_add_cancel hi1).symm
      rw [hieq]
      exact hcr ⟨i.1 - 1, Nat.sub_lt_sub_right hi1 i.2⟩
  by_cases h1 : ∀ i, tildeβ i ≠ 1
  · exact ⟨tildeβ, htilde_li, htilde_dot, h1⟩
  · push Not at h1
    obtain ⟨i0, hi0⟩ := h1
    let i1 : Fin m := if hlt : i0.1 + 1 < m then ⟨i0.1 + 1, hlt⟩ else ⟨0, by omega⟩
    let i2 : Fin m := if hlt : i1.1 + 1 < m then ⟨i1.1 + 1, hlt⟩ else ⟨0, by omega⟩
    have hi01 : i1 ≠ i0 := nextFin_ne (by omega) i0
    have hi12 : i2 ≠ i1 := nextFin_ne (by omega) i1
    have hi1_val : i1.1 = if i0.1 + 1 < m then i0.1 + 1 else 0 := by
      dsimp only [i1]
      split_ifs <;> rfl
    have hi2_val : i2.1 = if i1.1 + 1 < m then i1.1 + 1 else 0 := by
      dsimp only [i2]
      split_ifs <;> rfl
    have hi02 : i2 ≠ i0 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hi2_val, hi1_val] at hval
      split_ifs at hval <;> omega
    let β : Fin m → (Fin m → ZMod 2) :=
      fun i ↦ if i = i0 then tildeβ i0 + tildeβ i1 + tildeβ i2 else tildeβ i
    refine ⟨β, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : (∑ i : Fin m, c i • β i) =
          ∑ i : Fin m,
            (if i = i1 then c i1 + c i0 else if i = i2 then c i2 + c i0 else c i) •
              tildeβ i := by
        have htermL : ∀ i : Fin m,
            c i • β i = c i • tildeβ i +
              ((if i = i0 then c i0 • tildeβ i1 else 0) +
               (if i = i0 then c i0 • tildeβ i2 else 0)) := by
          intro i
          dsimp only [β]
          by_cases h_0 : i = i0
          · subst h_0
            simp only [↓reduceIte, smul_add]
            abel
          · simp [h_0]
        have htermR : ∀ i : Fin m,
            (if i = i1 then c i1 + c i0 else if i = i2 then c i2 + c i0 else c i) • tildeβ i =
              c i • tildeβ i +
                ((if i = i1 then c i0 • tildeβ i1 else 0) +
                 (if i = i2 then c i0 • tildeβ i2 else 0)) := by
          intro i
          by_cases h_1 : i = i1 <;> by_cases h_2 : i = i2
          · subst h_1; exact absurd h_2.symm hi12
          · subst h_1; simp only [↓reduceIte, h_2, add_zero]; rw [add_smul, add_comm]
          · subst h_2; simp only [h_1, ↓reduceIte, zero_add]; rw [add_smul, add_comm]
          · simp [h_1, h_2]
        rw [Finset.sum_congr rfl fun i _ ↦ htermL i, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ htermR i,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc' : (∑ i : Fin m,
          (if i = i1 then c i1 + c i0 else if i = i2 then c i2 + c i0 else c i) •
            tildeβ i) = 0 :=
        hsum.symm.trans hc
      have hcoeff := Fintype.linearIndependent_iff.mp htilde_li _ hc'
      have hci0 : c i0 = 0 := by simpa [hi01.symm, hi02.symm] using hcoeff i0
      intro i
      by_cases h_1 : i = i1
      · subst h_1
        have hci1 := hcoeff i1
        simpa [hci0] using hci1
      · by_cases h_2 : i = i2
        · subst h_2
          have hci2 := hcoeff i2
          simpa [h_1, hci0] using hci2
        · simpa [h_1, h_2] using hcoeff i
    · intro i
      dsimp only [β]
      by_cases h_0 : i = i0
      · subst h_0
        simp only [↓reduceIte, add_dotProduct, htilde_dot]
        decide
      · simp [h_0, htilde_dot]
    · intro i hreq1
      dsimp only [β] at hreq1
      by_cases h_0 : i = i0
      · subst h_0
        simp only [↓reduceIte, hi0] at hreq1
        have h12 : tildeβ i1 = tildeβ i2 := by
          ext k
          have hk := congrFun hreq1 k
          rcases zmod2_eq_zero_or_one (tildeβ i1 k) with hv1 | hv1 <;>
            rcases zmod2_eq_zero_or_one (tildeβ i2 k) with hv2 | hv2 <;>
            simp_all
        exact hi12 (htilde_li.injective h12).symm
      · simp only [h_0, ↓reduceIte] at hreq1
        exact h_0 (htilde_li.injective (hreq1.trans hi0.symm))

end HyperplaneBases

/-! ### 3. Rank of $D_0$ and Hamming weight parity helpers -/

section RankAndHammingParity

private lemma zero_ne_one_fin {m : ℕ} (hm : 0 < m) : (0 : Fin m → ZMod 2) ≠ 1 := by
  intro h
  have := congrFun h ⟨0, hm⟩
  simp at this

/-- When `2 ≤ m` and `1 ≤ l`, `definingSetD0 m l` spans `Fin (m + l) → ZMod 2`, so its rank
equals `m + l`. -/
theorem finrank_span_definingSetD0 {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (definingSetD0 m l)) =
      Fintype.card (Fin (m + l)) := by
  have htop : Submodule.span (ZMod 2) (definingSetD0 m l) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsplit : x = (finSplitEquiv m l).symm ((finSplitEquiv m l x).1, 0) +
        (finSplitEquiv m l).symm (0, (finSplitEquiv m l x).2) := by
      apply (finSplitEquiv m l).injective
      ext i <;> simp
    rw [hsplit]
    have hpart2 : ∀ γ : Fin l → ZMod 2,
        (finSplitEquiv m l).symm (0, γ) ∈ Submodule.span (ZMod 2) (definingSetD0 m l) := by
      intro γ
      have hsum : (finSplitEquiv m l).symm (0, γ) =
          ∑ j : Fin l, γ j • (finSplitEquiv m l).symm (0, stdBasis l j) := by
        apply (finSplitEquiv m l).injective
        simp only [map_sum, LinearEquiv.map_smul, (finSplitEquiv m l).apply_symm_apply]
        ext i
        · simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, smul_zero,
            Finset.sum_const_zero, Pi.zero_apply]
        · simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            stdBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [finSplitEquiv_symm_mem_definingSetD0_iff]
      exact ⟨zero_ne_one_fin (by omega), stdBasis_ne_zero l j⟩
    have hpart1 : ∀ β : Fin m → ZMod 2,
        (finSplitEquiv m l).symm (β, 0) ∈ Submodule.span (ZMod 2) (definingSetD0 m l) := by
      intro β
      have hsum : (finSplitEquiv m l).symm (β, 0) =
          ∑ i : Fin m, β i • (finSplitEquiv m l).symm (stdBasis m i, 0) := by
        apply (finSplitEquiv m l).injective
        simp only [map_sum, LinearEquiv.map_smul, (finSplitEquiv m l).apply_symm_apply]
        ext j
        · simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            stdBasis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        · simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, smul_zero,
            Finset.sum_const_zero, Pi.zero_apply]
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      let j0 : Fin l := ⟨0, by omega⟩
      have heq : (finSplitEquiv m l).symm (stdBasis m i, 0) =
          (finSplitEquiv m l).symm (stdBasis m i, stdBasis l j0) -
            (finSplitEquiv m l).symm (0, stdBasis l j0) := by
        apply (finSplitEquiv m l).injective
        ext k <;> simp
      rw [heq]
      refine (Submodule.span (ZMod 2) (definingSetD0 m l)).sub_mem
        (Submodule.subset_span ?_) (Submodule.subset_span ?_)
      · rw [finSplitEquiv_symm_mem_definingSetD0_iff]
        exact ⟨stdBasis_ne_one hm i, stdBasis_ne_zero l j0⟩
      · rw [finSplitEquiv_symm_mem_definingSetD0_iff]
        exact ⟨zero_ne_one_fin (by omega), stdBasis_ne_zero l j0⟩
    exact Submodule.add_mem _ (hpart1 _) (hpart2 _)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- When `m = 1`, `definingSetD0 m l` consists of all vectors `(0, γ)` with `γ ≠ 0`, so its
linear span has dimension `l` (`= n - 1`). -/
theorem finrank_span_definingSetD0_of_eq_one {m : ℕ} (hm : m = 1) {l : ℕ} :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (definingSetD0 m l)) = l := by
  subst hm
  let ι₂ : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin (1 + l) → ZMod 2) :=
    (finSplitEquiv 1 l).symm.toLinearMap.comp
      (LinearMap.inr (ZMod 2) (Fin 1 → ZMod 2) (Fin l → ZMod 2))
  have hspan : Submodule.span (ZMod 2) (definingSetD0 1 l) = LinearMap.range ι₂ := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) ?_
    · obtain ⟨hβ, _⟩ := mem_definingSetD0_iff.mp hv
      have hβ0 : (finSplitEquiv 1 l v).1 = 0 := by
        ext i
        fin_cases i
        rcases zmod2_eq_zero_or_one ((finSplitEquiv 1 l v).1 0) with h0 | h1
        · exact h0
        · refine absurd ?_ hβ
          ext j
          fin_cases j
          exact h1
      refine ⟨(finSplitEquiv 1 l v).2, ?_⟩
      change (finSplitEquiv 1 l).symm (0, (finSplitEquiv 1 l v).2) = v
      rw [← hβ0, Prod.mk.eta, (finSplitEquiv 1 l).symm_apply_apply]
    · rintro _ ⟨γ, rfl⟩
      by_cases hγ : γ = 0
      · subst hγ
        simp [ι₂]
      · refine Submodule.subset_span ?_
        change (finSplitEquiv 1 l).symm (0, γ) ∈ definingSetD0 1 l
        exact finSplitEquiv_symm_mem_definingSetD0_iff.mpr ⟨zero_ne_one_fin Nat.one_pos, hγ⟩
  have hinj : Function.Injective ι₂ := fun γ₁ γ₂ h ↦ by
    have h' := (finSplitEquiv 1 l).symm.injective h
    exact (Prod.mk.inj h').2
  rw [hspan, ← (LinearEquiv.ofInjective ι₂ hinj).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma hammingNorm_eq_card_filter {l : ℕ} (u : Fin l → ZMod 2) :
    hammingNorm u = #{i : Fin l | u i ≠ 0} :=
  rfl

private lemma one_dotProduct_eq_natCast_hammingNorm {l : ℕ} (u : Fin l → ZMod 2) :
    (1 : Fin l → ZMod 2) ⬝ᵥ u = (hammingNorm u : ZMod 2) := by
  have hu : ∀ i : Fin l, u i = if u i ≠ 0 then 1 else 0 := by
    intro i
    rcases zmod2_eq_zero_or_one (u i) with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    (1 : Fin l → ZMod 2) ⬝ᵥ u = ∑ i : Fin l, u i := by simp [dotProduct]
    _ = ∑ i : Fin l, (if u i ≠ 0 then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ hu i
    _ = ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ 0), (1 : ZMod 2) :=
      (Finset.sum_filter _ _).symm
    _ = (hammingNorm u : ZMod 2) := by
      rw [hammingNorm_eq_card_filter]
      simp

private lemma natCast_zmod2_eq_zero_iff_even (n : ℕ) :
    (n : ZMod 2) = 0 ↔ Even n := by
  constructor
  · intro h
    rcases Nat.even_or_odd n with he | ⟨k, rfl⟩
    · exact he
    · push_cast at h
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add] at h
      exact absurd h one_ne_zero
  · rintro ⟨k, rfl⟩
    push_cast
    have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hadd (k : ZMod 2)

/-- Over `ZMod 2`, the dot product `1 ⬝ᵥ u` vanishes if and only if the Hamming weight
`hammingNorm u` is even. -/
theorem one_dotProduct_eq_zero_iff_even_hammingNorm {l : ℕ} (u : Fin l → ZMod 2) :
    (1 : Fin l → ZMod 2) ⬝ᵥ u = 0 ↔ Even (hammingNorm u) := by
  rw [one_dotProduct_eq_natCast_hammingNorm, natCast_zmod2_eq_zero_iff_even]

/-- Over `ZMod 2`, the dot product `1 ⬝ᵥ u` equals `1` if and only if the Hamming weight
`hammingNorm u` is odd. -/
theorem one_dotProduct_eq_one_iff_odd_hammingNorm {l : ℕ} (u : Fin l → ZMod 2) :
    (1 : Fin l → ZMod 2) ⬝ᵥ u = 1 ↔ Odd (hammingNorm u) := by
  rw [← zmod2_ne_zero_iff_eq_one, ne_eq, one_dotProduct_eq_zero_iff_even_hammingNorm,
    Nat.not_even_iff_odd]

/-- The all-ones vector `(1 : Fin l → ZMod 2)` has Hamming weight `l`. -/
theorem hammingNorm_one (l : ℕ) :
    hammingNorm (1 : Fin l → ZMod 2) = l := by
  rw [hammingNorm_eq_card_filter]
  have hfilter : ({i : Fin l | (1 : Fin l → ZMod 2) i ≠ 0} : Finset (Fin l)) = Finset.univ := by
    ext i
    simp
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Flipping a single coordinate of the all-ones vector `(1 : Fin l → ZMod 2)` produces a vector of
Hamming weight `l - 1`. -/
theorem hammingNorm_one_add_stdBasis (l : ℕ) (j : Fin l) :
    hammingNorm ((1 : Fin l → ZMod 2) + stdBasis l j) = l - 1 := by
  rw [hammingNorm_eq_card_filter]
  have hfilter :
      ({i : Fin l | ((1 : Fin l → ZMod 2) + stdBasis l j) i ≠ 0} : Finset (Fin l)) =
        Finset.univ.erase j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Pi.add_apply, Pi.one_apply, stdBasis_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ne_eq, not_true_eq_false, iff_false, not_not]
      decide
    · simp [hij]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- If `u2 : Fin l → ZMod 2` has odd Hamming weight, then there exists `γ0 : Fin l → ZMod 2` of
Hamming weight `l - 1` orthogonal to `u2`. -/
theorem exists_weight_sub_one_dotProduct_zero_of_odd {l : ℕ} {u2 : Fin l → ZMod 2}
    (hodd : Odd (hammingNorm u2)) :
    ∃ γ0 : Fin l → ZMod 2, hammingNorm γ0 = l - 1 ∧ γ0 ⬝ᵥ u2 = 0 := by
  have hdot1 : (1 : Fin l → ZMod 2) ⬝ᵥ u2 = 1 :=
    (one_dotProduct_eq_one_iff_odd_hammingNorm u2).mpr hodd
  have hu2 : u2 ≠ 0 := fun h0 ↦ by
    rw [h0, dotProduct_zero] at hdot1
    exact zero_ne_one hdot1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu2
  have hu2j : u2 j = 1 := zmod2_ne_zero_iff_eq_one.mp hj
  refine ⟨(1 : Fin l → ZMod 2) + stdBasis l j, hammingNorm_one_add_stdBasis l j, ?_⟩
  rw [add_dotProduct, hdot1, stdBasis_dotProduct, hu2j]
  decide

/-- If `u2 : Fin l → ZMod 2` is nonzero and has even Hamming weight, then there exists
`γ0 : Fin l → ZMod 2` of Hamming weight `l - 1` satisfying `γ0 ⬝ᵥ u2 = 1`. -/
theorem exists_weight_sub_one_dotProduct_one_of_even {l : ℕ} {u2 : Fin l → ZMod 2}
    (hu2 : u2 ≠ 0) (heven : Even (hammingNorm u2)) :
    ∃ γ0 : Fin l → ZMod 2, hammingNorm γ0 = l - 1 ∧ γ0 ⬝ᵥ u2 = 1 := by
  have hdot0 : (1 : Fin l → ZMod 2) ⬝ᵥ u2 = 0 :=
    (one_dotProduct_eq_zero_iff_even_hammingNorm u2).mpr heven
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu2
  have hu2j : u2 j = 1 := zmod2_ne_zero_iff_eq_one.mp hj
  refine ⟨(1 : Fin l → ZMod 2) + stdBasis l j, hammingNorm_one_add_stdBasis l j, ?_⟩
  rw [add_dotProduct, hdot0, stdBasis_dotProduct, hu2j, zero_add]

/-- When `(B i).card < l - 1` for every `i : Fin t`, any vector `γ : Fin l → ZMod 2` of Hamming
weight at least `l - 1` defines an element `(1, γ)` of `definingSetD1 m l B`. -/
theorem mem_definingSetD1_of_hammingNorm_ge {m l t : ℕ} {B : Fin t → Finset (Fin l)}
    (hcard : ∀ i : Fin t, (B i).card < l - 1) {γ : Fin l → ZMod 2}
    (hwt : l - 1 ≤ hammingNorm γ) :
    (finSplitEquiv m l).symm (1, γ) ∈ definingSetD1 m l B := by
  rw [finSplitEquiv_symm_mem_definingSetD1_iff]
  refine ⟨rfl, fun i hsub ↦ ?_⟩
  have hfin : ({j : Fin l | γ j ≠ 0} : Finset (Fin l)) ⊆ B i := fun j hj ↦
    hsub (Finset.mem_filter.mp hj).2
  have hle : hammingNorm γ ≤ (B i).card := by
    rw [hammingNorm_eq_card_filter]
    exact Finset.card_le_card hfin
  have hlt := hcard i
  omega

end RankAndHammingParity

end Papers.arxiv_2305_05317
