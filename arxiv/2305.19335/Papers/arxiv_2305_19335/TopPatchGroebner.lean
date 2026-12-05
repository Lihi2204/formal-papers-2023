/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.TriangularElimination
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2305_19335.Defs

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Gröbner Geometry and Torus Weights on the Top Opposite-Borel Patch

Triangular recursion, leading-term analysis, lexicographic Gröbner basis, primality, Krull
dimension, weighted homogeneity, and circle-action coordinates on $\mathcal{N}_{w_0}$.
Corresponds to `main.tex` (`arXiv:2305.19335`, Sections 2.1–2.3:
`\label{eg:w_0M}`, `\eqref{seq:f^w0s}`). Source discrepancies: none in Sections 2.1–2.3.
-/

@[expose] public section

open Matrix Module Module.CompleteFlag
open scoped MonomialOrder

namespace Papers.arxiv_2305_19335

/-! ### 1. Triangular recursion, `w0Pivot`, and tail decomposition -/

section TriangularRecursion
private lemma lt_revPerm_symm_rev {n : ℕ} {k m : Fin n} (hm : m < k) :
    m < (Fin.revPerm (n := n)).symm k.rev := by simpa using hm
private lemma rev_val_add_one_lt_iff {n : ℕ} (k : Fin n) : k.rev.val + 1 < n ↔ 0 < k.val := by
  have := k.isLt; simp only [Fin.val_rev]; omega
private lemma rev_mk_rev_val_add_one {n : ℕ} {k : Fin n} (hk : 0 < k.val) :
    (Fin.revPerm (n := n)).symm ⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr hk⟩ =
      ⟨k.val - 1, by omega⟩ := by ext; have := k.isLt; simp [Fin.val_rev]; omega

/-- Triangular recursion for $f^{w_0}_{k,\ell}$ from
$M_{w_0} ((M_{w_0})^{-1} \mathsf{N} M_{w_0}) = \mathsf{N} M_{w_0}$ at entry $(w_0(k), \ell)$. -/
theorem patchPoly_revPerm_recursion (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n) :
    patchPoly R Fin.revPerm k l + ∑ m : {m : Fin n // m < k},
        MvPolynomial.X ⟨(k.rev, m.1), by simpa using m.2⟩ * patchPoly R Fin.revPerm m.1 l =
      if _hk : 0 < k.val then (patchGenGL R Fin.revPerm).val
        ⟨k.rev.val + 1, by have := k.isLt; simp only [Fin.val_rev]; omega⟩ l else 0 := by
  let A := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R
  let M := (patchGenGL R (Fin.revPerm (n := n))).val
  let F := (patchGenGL R (Fin.revPerm (n := n)))⁻¹.val * regNilpotent n A * M
  have hMF : M * F = regNilpotent n A * M := by
    rw [show M * F = (M * (patchGenGL R (Fin.revPerm (n := n)))⁻¹.val) * (regNilpotent n A * M)
      by simp only [F, Matrix.mul_assoc], Units.mul_inv, Matrix.one_mul]
  have hrhs : (regNilpotent n A * M) k.rev l =
      if _hk : 0 < k.val then M ⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr ‹_›⟩ l else 0 := by
    rw [regNilpotent_mul_apply]; split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd ((rev_val_add_one_lt_iff k).mp h1) h2 |
        exact absurd ((rev_val_add_one_lt_iff k).mpr h2) h1
  have hF (m : Fin n) : F m l = patchPoly R Fin.revPerm m l := (patchPoly_def R _ m l).symm
  have hlhs : (M * F) k.rev l = patchPoly R Fin.revPerm k l + ∑ m : {m : Fin n // m < k},
      MvPolynomial.X ⟨(k.rev, m.1), lt_revPerm_symm_rev m.2⟩ * patchPoly R Fin.revPerm m.1 l := by
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k), add_comm]
    congr 1
    · rw [Finset.sum_eq_single k (fun m hm hne ↦ ?_) (by simp),
        show M k.rev k = 1 from coe_patchGenGL_apply_eq R Fin.revPerm k, one_mul, hF k]
      have hklt : (Fin.revPerm (n := n)).symm k.rev < m := by
        have := not_lt.mp (Finset.mem_filter.mp hm).2; simpa using lt_of_le_of_ne this hne.symm
      rw [show M k.rev m = 0 from coe_patchGenGL_apply_of_gt R Fin.revPerm hklt, zero_mul]
    · refine Finset.sum_bij (fun m hm ↦ ⟨m, (Finset.mem_filter.mp hm).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun m _ ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩) fun m hm ↦ ?_
      have hmlt := lt_revPerm_symm_rev (Finset.mem_filter.mp hm).2
      rw [show M k.rev m = MvPolynomial.X ⟨(k.rev, m), hmlt⟩ from
        coe_patchGenGL_apply_of_lt R Fin.revPerm hmlt, hF m]
  rw [← hlhs, congrArg (fun X : Matrix (Fin n) (Fin n) A ↦ X k.rev l) hMF, hrhs]

/-- For `k ≤ l`, the opposite-Borel patch polynomial $f^{w_0}_{k,\ell}$ vanishes identically. -/
theorem patchPoly_revPerm_eq_zero_of_le (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : k ≤ l) : patchPoly R Fin.revPerm k l = 0 := by
  suffices h : ∀ kVal : ℕ, ∀ (hk : kVal < n) {l : Fin n}, ⟨kVal, hk⟩ ≤ l →
      patchPoly R Fin.revPerm ⟨kVal, hk⟩ l = 0 from h k.val k.isLt hkl
  intro kVal; induction kVal using Nat.strongRecOn with
  | ind kVal ih =>
    intro hk l hkl; let k : Fin n := ⟨kVal, hk⟩
    have hrec := patchPoly_revPerm_recursion R k l
    have hsum : ∑ m : {m : Fin n // m < k}, MvPolynomial.X ⟨(k.rev, m.1), by simpa using m.2⟩ *
        patchPoly R Fin.revPerm m.1 l = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [ih m.1.val m.2 m.1.isLt (m.2.le.trans hkl), mul_zero]
    rw [hsum, add_zero] at hrec; split_ifs at hrec with hpos
    · rw [coe_patchGenGL_apply_of_gt R Fin.revPerm (by
        rw [rev_mk_rev_val_add_one hpos]
        exact Fin.lt_def.mpr (by have : kVal ≤ l.val := hkl; dsimp [k] at hpos ⊢; omega))] at hrec
      exact hrec
    · exact hrec

/-- Just below the diagonal (`k = l + 1`), $f^{w_0}_{\ell+1,\ell} = 1$. -/
theorem patchPoly_revPerm_succ_self (R : Type*) [CommRing R] {n : ℕ} {l : Fin n}
    (hl : l.val + 1 < n) : patchPoly R Fin.revPerm ⟨l.val + 1, hl⟩ l = 1 := by
  let k : Fin n := ⟨l.val + 1, hl⟩
  have hrec := patchPoly_revPerm_recursion R k l
  have hsum : ∑ m : {m : Fin n // m < k}, MvPolynomial.X ⟨(k.rev, m.1), by simpa using m.2⟩ *
      patchPoly R Fin.revPerm m.1 l = 0 := Finset.sum_eq_zero fun m _ ↦ by
    rw [patchPoly_revPerm_eq_zero_of_le R (Fin.le_def.mpr (Nat.lt_succ_iff.mp m.2)), mul_zero]
  have hpos : 0 < k.val := Nat.succ_pos l.val
  have heq : (⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr hpos⟩ : Fin n) = Fin.revPerm l := by
    ext; simp only [k, Fin.val_rev, Fin.revPerm_apply]; omega
  simp only [hsum, add_zero, hpos, ↓reduceDIte] at hrec
  rwa [heq, coe_patchGenGL_apply_eq] at hrec

/-- Pivot variable $x_{n+1-k, \ell+1}$ (0-indexed `(k.rev, l + 1)`) of $f^{w_0}_{k,\ell}$. -/
def w0Pivot {n : ℕ} (k l : Fin n) (hkl : l.val + 1 < k.val) :
    PatchIdx (Fin.revPerm (n := n)) :=
  ⟨(k.rev, ⟨l.val + 1, by have := k.isLt; omega⟩), by simpa [Fin.lt_def] using hkl⟩
@[simp] theorem w0Pivot_val_fst {n : ℕ} (k l : Fin n) (hkl : l.val + 1 < k.val) :
    (w0Pivot k l hkl).1.1 = k.rev := rfl
@[simp] theorem w0Pivot_val_snd {n : ℕ} (k l : Fin n) (hkl : l.val + 1 < k.val) :
    (w0Pivot k l hkl).1.2 = ⟨l.val + 1, by have := k.isLt; omega⟩ := rfl
theorem w0Pivot_val_snd_val {n : ℕ} (k l : Fin n) (hkl : l.val + 1 < k.val) :
    (w0Pivot k l hkl).1.2.val = l.val + 1 := rfl
/-- Distinct pairs `(k, l)` with `l.val + 1 < k.val` yield distinct pivot variables. -/
theorem w0Pivot_injective {n : ℕ} {k₁ l₁ k₂ l₂ : Fin n}
    (h₁ : l₁.val + 1 < k₁.val) (h₂ : l₂.val + 1 < k₂.val)
    (heq : w0Pivot k₁ l₁ h₁ = w0Pivot k₂ l₂ h₂) : k₁ = k₂ ∧ l₁ = l₂ :=
  ⟨Fin.rev_injective (by simpa using congrArg (fun p : PatchIdx _ ↦ p.1.1) heq),
   Fin.ext (by have := congrArg (fun p : PatchIdx _ ↦ p.1.2.val) heq; simp at this; omega)⟩

/-- The tail polynomial $f^{w_0}_{k,\ell} + x_{n+1-k, \ell+1}$ for $\ell + 1 < k$. -/
noncomputable def w0PatchTail (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n)
    (hkl : l.val + 1 < k.val) : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R :=
  patchPoly R Fin.revPerm k l + MvPolynomial.X (w0Pivot k l hkl)
theorem w0PatchTail_def (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n)
    (hkl : l.val + 1 < k.val) :
    w0PatchTail R k l hkl = patchPoly R Fin.revPerm k l + MvPolynomial.X (w0Pivot k l hkl) := rfl
/-- Decomposition $f^{w_0}_{k,\ell} = -x_{n+1-k,\ell+1} + \mathrm{tail}$ for $\ell + 1 < k$. -/
theorem patchPoly_revPerm_eq_neg_X_add_tail (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n)
    (hkl : l.val + 1 < k.val) :
    patchPoly R Fin.revPerm k l = -MvPolynomial.X (w0Pivot k l hkl) + w0PatchTail R k l hkl := by
  rw [w0PatchTail_def]; abel

private lemma patchPoly_revPerm_rec_step (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    patchPoly R Fin.revPerm k l + ∑ m : {m : Fin n // m < k},
      MvPolynomial.X ⟨(k.rev, m.1), by simpa using m.2⟩ * patchPoly R Fin.revPerm m.1 l =
      MvPolynomial.X ⟨(⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr (by omega)⟩, l), by
        rw [rev_mk_rev_val_add_one (by omega)]; exact Fin.lt_def.mpr (by dsimp; omega)⟩ := by
  have hrec := patchPoly_revPerm_recursion R k l
  simp only [show 0 < k.val by omega, ↓reduceDIte] at hrec
  rw [hrec]; exact coe_patchGenGL_apply_of_lt R Fin.revPerm _

private lemma w0PatchTail_eq_explicit (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n)
    (hkl : l.val + 1 < k.val) :
    let l' : {m : Fin n // m < k} := ⟨⟨l.val + 1, by have := k.isLt; omega⟩, Fin.lt_def.mpr hkl⟩
    w0PatchTail R k l hkl = MvPolynomial.X
      ⟨(⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr (by omega)⟩, l), by
        rw [rev_mk_rev_val_add_one (by omega)]; exact Fin.lt_def.mpr (by dsimp; omega)⟩ -
      ∑ m ∈ Finset.univ.erase l',
        MvPolynomial.X ⟨(k.rev, m.1), lt_revPerm_symm_rev m.2⟩ *
          patchPoly R Fin.revPerm m.1 l := by
  intro l'; have hrec := patchPoly_revPerm_rec_step R hkl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l'), show MvPolynomial.X ⟨(k.rev, l'.1),
      by simpa using l'.2⟩ * patchPoly R Fin.revPerm l'.1 l = MvPolynomial.X (w0Pivot k l hkl) by
    change MvPolynomial.X ⟨(k.rev, ⟨l.val + 1, _⟩), _⟩ *
      patchPoly R Fin.revPerm ⟨l.val + 1, _⟩ l = MvPolynomial.X (w0Pivot k l hkl)
    rw [patchPoly_revPerm_succ_self R (by have := k.isLt; omega), mul_one]; rfl,
    ← add_assoc] at hrec
  rw [w0PatchTail_def]; exact eq_sub_of_add_eq hrec
end TriangularRecursion

/-! ### 2. Initial terms, variable ordering, and triangular exclusion -/

section InitialTerms
private lemma mem_vars_X_imp {σ R : Type*} [CommRing R] {x y : σ}
    (h : y ∈ (MvPolynomial.X x : MvPolynomial σ R).vars) : y = x := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X x : MvPolynomial σ R) 0, MvPolynomial.vars_0] at h
    exact absurd h (Finset.notMem_empty _)
  · rwa [MvPolynomial.vars_X, Finset.mem_singleton] at h

/-- Every variable $x_{i, j}$ appearing in `w0PatchTail R k l hkl` satisfies $i > n + 1 - k$,
or $i = n + 1 - k$ and $j > \ell + 1$. -/
theorem mem_vars_patchPoly_revPerm_tail (R : Type*) [CommRing R] {n : ℕ} :
    ∀ {k l : Fin n} (hkl : l.val + 1 < k.val) {p : PatchIdx (Fin.revPerm (n := n))},
      p ∈ (w0PatchTail R k l hkl).vars →
        k.rev < p.1.1 ∨ (p.1.1 = k.rev ∧ l.val + 1 < p.1.2.val) := by
  classical
  suffices h : ∀ kVal : ℕ, ∀ (hk : kVal < n) {l : Fin n} (hkl : l.val + 1 < kVal)
      {p : PatchIdx (Fin.revPerm (n := n))}, p ∈ (w0PatchTail R ⟨kVal, hk⟩ l hkl).vars →
        (⟨kVal, hk⟩ : Fin n).rev < p.1.1 ∨
          (p.1.1 = (⟨kVal, hk⟩ : Fin n).rev ∧ l.val + 1 < p.1.2.val) from
    fun {k l} hkl {p} hp ↦ h k.val k.isLt hkl hp
  intro kVal; induction kVal using Nat.strongRecOn with
  | ind kVal ih =>
    intro hk l hkl p hp
    rw [w0PatchTail_eq_explicit R ⟨kVal, hk⟩ l hkl, sub_eq_add_neg] at hp
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hp) with hp1 | hp2
    · obtain rfl := mem_vars_X_imp hp1; exact Or.inl (Fin.lt_def.mpr (by simp [Fin.val_rev]))
    · rw [MvPolynomial.vars_neg] at hp2
      obtain ⟨m, hm_mem, hm_vars⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hp2)
      rcases lt_trichotomy m.1.val (l.val + 1) with hlt | heq | hgt
      · rw [patchPoly_revPerm_eq_zero_of_le R (Fin.le_def.mpr (by omega)), mul_zero,
          MvPolynomial.vars_0] at hm_vars; exact absurd hm_vars (Finset.notMem_empty _)
      · exact absurd (Subtype.ext (Fin.ext heq)) (Finset.mem_erase.mp hm_mem).1
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm_vars) with hm1 | hm2
        · obtain rfl := mem_vars_X_imp hm1; exact Or.inr ⟨rfl, hgt⟩
        · rw [patchPoly_revPerm_eq_neg_X_add_tail R m.1 l hgt] at hm2
          have hkm : (⟨kVal, hk⟩ : Fin n).rev < m.1.rev := by
            have := m.2; simp only [Fin.lt_def, Fin.val_rev] at this ⊢; omega
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm2) with hpv | hpt
          · rw [MvPolynomial.vars_neg] at hpv; obtain rfl := mem_vars_X_imp hpv; exact Or.inl hkm
          · rcases ih m.1.val m.2 m.1.isLt hgt hpt with h1 | h2 <;>
              [exact Or.inl (hkm.trans h1); exact Or.inl (h2.1 ▸ hkm)]

/-- Every variable in `w0PatchTail R k l hkl` is strictly smaller in `<_n` than `w0Pivot`. -/
theorem w0PatchTail_single_lt_w0Pivot (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) {p : PatchIdx (Fin.revPerm (n := n))}
    (hp : p ∈ (w0PatchTail R k l hkl).vars) :
    Finsupp.single p 1 ≺[w0MonomialOrder n] Finsupp.single (w0Pivot k l hkl) 1 := by
  rw [w0MonomialOrder_single_lt_iff, w0Pivot_val_fst, w0Pivot_val_snd, Fin.lt_def]
  rcases mem_vars_patchPoly_revPerm_tail R hkl hp with h | ⟨h1, h2⟩ <;>
    [exact Or.inl h; exact Or.inr ⟨h1.symm, h2⟩]

/-- Every exponent `d` in `(w0PatchTail R k l hkl).support` vanishes on `w0Pivot k l hkl`. -/
theorem w0Pivot_notMem_support_tail (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) {d : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ}
    (hd : d ∈ (w0PatchTail R k l hkl).support) : d (w0Pivot k l hkl) = 0 := by
  refine MvPolynomial.mem_support_notMem_vars_zero hd fun hmem ↦ ?_
  rcases mem_vars_patchPoly_revPerm_tail R hkl hmem with h1 | ⟨_, h2⟩ <;>
    [exact h1.ne rfl; exact h2.ne rfl]

private lemma w0PatchTail_support_lt (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) {d : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ}
    (hd : d ∈ (w0PatchTail R k l hkl).support) :
    d ≺[w0MonomialOrder n] Finsupp.single (w0Pivot k l hkl) 1 := by
  classical
  let q := w0Pivot k l hkl
  have hnot (j : Fin n ×ₗ Fin n) (hj : j ≤ w0OrderKey q) : (d.mapDomain w0OrderKey) j = 0 := by
    by_contra h0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.mpr h0))
    have hlt := w0PatchTail_single_lt_w0Pivot R hkl
      ((MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨d, hd, hp⟩)
    rw [w0MonomialOrder_single_lt_iff, ← Prod.Lex.toLex_lt_toLex] at hlt; exact hlt.not_ge hj
  rw [w0MonomialOrder_lt_iff, Finsupp.mapDomain_single, MonomialOrder.lex_lt_iff,
    Finsupp.Lex.lt_iff]; simp only [ofLex_toLex]
  exact ⟨w0OrderKey q, fun j hj ↦ by rw [Finsupp.single_eq_of_ne hj.ne, hnot j hj.le],
    by rw [Finsupp.single_eq_same, hnot _ le_rfl]; exact Nat.zero_lt_one⟩

private lemma neg_X_eq_monomial {σ R : Type*} [CommRing R] (q : σ) :
    (-MvPolynomial.X q : MvPolynomial σ R) = MvPolynomial.monomial (Finsupp.single q 1) (-1) := by
  rw [← neg_one_mul, ← map_one (MvPolynomial.C : R →+* _), ← map_neg MvPolynomial.C,
    MvPolynomial.C_mul_X_eq_monomial]
private lemma degree_neg_X_w0Pivot (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    (w0MonomialOrder n).degree (-MvPolynomial.X (w0Pivot k l hkl) : MvPolynomial _ R) =
      Finsupp.single (w0Pivot k l hkl) 1 := by
  classical
  rw [neg_X_eq_monomial, MonomialOrder.degree_monomial, ite_eq_right_iff]
  exact fun h ↦ absurd h (neg_ne_zero.mpr one_ne_zero)
private lemma degree_tail_lt_neg_X (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) (htail : w0PatchTail R k l hkl ≠ 0) :
    (w0MonomialOrder n).degree (w0PatchTail R k l hkl) ≺[w0MonomialOrder n]
      (w0MonomialOrder n).degree (-MvPolynomial.X (w0Pivot k l hkl) : MvPolynomial _ R) :=
  (degree_neg_X_w0Pivot R hkl).symm ▸ w0PatchTail_support_lt R hkl
    ((w0MonomialOrder n).degree_mem_support htail)

/-- Leading exponent of $f^{w_0}_{k,\ell}$ ($\ell + 1 < k$) with respect to `<_n`. -/
theorem degree_patchPoly_revPerm (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    (w0MonomialOrder n).degree (patchPoly R Fin.revPerm k l) =
      Finsupp.single (w0Pivot k l hkl) 1 := by
  rw [patchPoly_revPerm_eq_neg_X_add_tail R k l hkl]
  by_cases ht : w0PatchTail R k l hkl = 0
  · rw [ht, add_zero, degree_neg_X_w0Pivot]
  · rw [MonomialOrder.degree_add_of_lt (degree_tail_lt_neg_X R hkl ht), degree_neg_X_w0Pivot]

/-- Leading coefficient of $f^{w_0}_{k,\ell}$ ($\ell + 1 < k$) with respect to `<_n` is $-1$. -/
theorem leadingCoeff_patchPoly_revPerm (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    (w0MonomialOrder n).leadingCoeff (patchPoly R Fin.revPerm k l) = -1 := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hlcX : (w0MonomialOrder n).leadingCoeff
        (-MvPolynomial.X (w0Pivot k l hkl) : MvPolynomial _ R) = -1 := by
      rw [neg_X_eq_monomial, MonomialOrder.leadingCoeff_monomial]
    rw [patchPoly_revPerm_eq_neg_X_add_tail R k l hkl]
    by_cases ht : w0PatchTail R k l hkl = 0
    · rw [ht, add_zero, hlcX]
    · rw [MonomialOrder.leadingCoeff_add_of_lt (degree_tail_lt_neg_X R hkl ht), hlcX]

/-- Initial term $\mathrm{in}_{<_n}(f^{w_0}_{k,\ell}) = -x_{n+1-k,\ell+1}$ for $\ell + 1 < k$. -/
theorem leadingTerm_patchPoly_revPerm (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    (w0MonomialOrder n).leadingTerm (patchPoly R Fin.revPerm k l) =
      -MvPolynomial.X (w0Pivot k l hkl) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [MonomialOrder.leadingTerm, degree_patchPoly_revPerm R hkl,
      leadingCoeff_patchPoly_revPerm R hkl, ← neg_X_eq_monomial]

/-- For `l.val + 1 < k.val` over a nontrivial commutative ring, $f^{w_0}_{k,\ell} \neq 0$. -/
theorem patchPoly_revPerm_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) : patchPoly R Fin.revPerm k l ≠ 0 := fun h0 ↦ by
  have hlc := leadingCoeff_patchPoly_revPerm R hkl
  rw [h0, MonomialOrder.leadingCoeff_zero] at hlc; simp at hlc

/-- The pivot variable $x_{n+1-k,\ell+1}$ appears in $f^{w_0}_{k,\ell}$ with coefficient $-1$. -/
theorem coeff_w0Pivot_patchPoly_revPerm (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) :
    (patchPoly R Fin.revPerm k l).coeff (Finsupp.single (w0Pivot k l hkl) 1) = -1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [← degree_patchPoly_revPerm R hkl]; exact leadingCoeff_patchPoly_revPerm R hkl

/-- Every non-pivot monomial in `(patchPoly R Fin.revPerm k l).support` vanishes on `w0Pivot`. -/
theorem apply_w0Pivot_eq_zero_of_ne (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) {d : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ}
    (hd : d ∈ (patchPoly R Fin.revPerm k l).support)
    (hne : d ≠ Finsupp.single (w0Pivot k l hkl) 1) : d (w0Pivot k l hkl) = 0 := by
  classical
  rw [patchPoly_revPerm_eq_neg_X_add_tail R k l hkl] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · rw [MvPolynomial.support_neg, MvPolynomial.X] at h1
    exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)) hne
  · exact w0Pivot_notMem_support_tail R hkl h2

/-- Every variable other than `w0Pivot k l hkl` in $f^{w_0}_{k,\ell}$ satisfies
$i > n + 1 - k$, or $i = n + 1 - k$ and $j > \ell + 1$. -/
theorem mem_vars_patchPoly_revPerm_of_ne (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (hkl : l.val + 1 < k.val) {p : PatchIdx (Fin.revPerm (n := n))}
    (hp : p ∈ (patchPoly R Fin.revPerm k l).vars) (hne : p ≠ w0Pivot k l hkl) :
    k.rev < p.1.1 ∨ (p.1.1 = k.rev ∧ l.val + 1 < p.1.2.val) := by
  classical
  rw [patchPoly_revPerm_eq_neg_X_add_tail R k l hkl] at hp
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hp) with hp1 | hp2
  · rw [MvPolynomial.vars_neg] at hp1; exact absurd (mem_vars_X_imp hp1) hne
  · exact mem_vars_patchPoly_revPerm_tail R hkl hp2

/-- `w0Pivot k l hkl` does not appear in any later $f^{w_0}_{k',\ell'}$
(`k' < k ∨ k' = k ∧ l < l'`). -/
theorem w0Pivot_notMem_vars_patchPoly_revPerm_of_after (R : Type*) [CommRing R] {n : ℕ}
    {k l k' l' : Fin n} (hkl : l.val + 1 < k.val) (hafter : k' < k ∨ (k' = k ∧ l < l')) :
    w0Pivot k l hkl ∉ (patchPoly R Fin.revPerm k' l').vars := by
  intro hmem; rcases le_or_gt k' l' with hle | hlt
  · rw [patchPoly_revPerm_eq_zero_of_le R hle, MvPolynomial.vars_0] at hmem
    exact Finset.notMem_empty _ hmem
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) with heq | hkl'
    · rw [show k' = ⟨l'.val + 1, by have := k'.isLt; omega⟩ from Fin.ext heq.symm,
        patchPoly_revPerm_succ_self R (l := l') (by have := k'.isLt; omega),
        MvPolynomial.vars_one] at hmem; exact Finset.notMem_empty _ hmem
    · by_cases heq : w0Pivot k l hkl = w0Pivot k' l' hkl'
      · obtain ⟨rfl, rfl⟩ := w0Pivot_injective hkl hkl' heq
        rcases hafter with hlt' | ⟨_, hlt'⟩ <;> exact hlt'.ne rfl
      · rcases mem_vars_patchPoly_revPerm_of_ne R hkl' hmem heq with h1 | ⟨h2a, h2b⟩
        · simp only [w0Pivot_val_fst, Fin.lt_def, Fin.val_rev] at h1
          rcases hafter with hlt' | ⟨rfl, _⟩ <;>
            [exact absurd (Fin.lt_def.mp hlt') (by omega); omega]
        · simp only [w0Pivot_val_fst, w0Pivot_val_snd_val, Fin.ext_iff, Fin.val_rev] at h2a h2b
          rcases hafter with hlt' | ⟨_, hlt'⟩ <;> exact absurd (Fin.lt_def.mp hlt') (by omega)

/-- Support form of triangular exclusion for `k' < k ∨ (k' = k ∧ l < l')`. -/
theorem apply_w0Pivot_eq_zero_of_after (R : Type*) [CommRing R] {n : ℕ}
    {k l k' l' : Fin n} (hkl : l.val + 1 < k.val) (hafter : k' < k ∨ (k' = k ∧ l < l'))
    {d : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ}
    (hd : d ∈ (patchPoly R Fin.revPerm k' l').support) : d (w0Pivot k l hkl) = 0 :=
  MvPolynomial.mem_support_notMem_vars_zero hd
    (w0Pivot_notMem_vars_patchPoly_revPerm_of_after R hkl hafter)
end InitialTerms

/-! ### 3. Gröbner basis, initial ideal, primality, and Krull dimension -/

section W0Grobner
/-- Ordering bijection `Fin (lambdaSize h) ≃ {p : Fin n × Fin n // h p.2 < p.1}`: decreasing in
`k` and increasing in `l`. -/
noncomputable def w0SeqEquiv {n : ℕ} (h : Fin n → Fin n) :
    Fin (lambdaSize h) ≃ {p : Fin n × Fin n // h p.2 < p.1} :=
  let s : Finset (OrderDual (Fin n) ×ₗ Fin n) :=
    Finset.univ.filter fun q ↦ h (ofLex q).2 < OrderDual.ofDual (ofLex q).1
  let e : {q // q ∈ s} ≃ {p : Fin n × Fin n // h p.2 < p.1} :=
    ⟨fun q ↦ ⟨(OrderDual.ofDual (ofLex q.1).1, (ofLex q.1).2), (Finset.mem_filter.mp q.2).2⟩,
     fun p ↦ ⟨toLex (OrderDual.toDual p.1.1, p.1.2), Finset.mem_filter.mpr ⟨by simp, p.2⟩⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  (s.orderIsoOfFin (by
    rw [lambdaSize_eq_card, ← Fintype.card_coe s]; exact Fintype.card_congr e)).toEquiv.trans e

/-- Characterization of index comparison in `w0SeqEquiv h`. -/
theorem w0SeqEquiv_lt_iff {n : ℕ} (h : Fin n → Fin n) (i j : Fin (lambdaSize h)) :
    i < j ↔ (w0SeqEquiv h j).1.1 < (w0SeqEquiv h i).1.1 ∨
      ((w0SeqEquiv h j).1.1 = (w0SeqEquiv h i).1.1 ∧
        (w0SeqEquiv h i).1.2 < (w0SeqEquiv h j).1.2) := by
  let s : Finset (OrderDual (Fin n) ×ₗ Fin n) :=
    Finset.univ.filter fun q ↦ h (ofLex q).2 < OrderDual.ofDual (ofLex q).1
  let e : {q // q ∈ s} ≃ {p : Fin n × Fin n // h p.2 < p.1} :=
    ⟨fun q ↦ ⟨(OrderDual.ofDual (ofLex q.1).1, (ofLex q.1).2), (Finset.mem_filter.mp q.2).2⟩,
     fun p ↦ ⟨toLex (OrderDual.toDual p.1.1, p.1.2), Finset.mem_filter.mpr ⟨by simp, p.2⟩⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let iso : Fin (lambdaSize h) ≃o s := s.orderIsoOfFin (by
    rw [lambdaSize_eq_card, ← Fintype.card_coe s]; exact Fintype.card_congr e)
  rw [show i < j ↔ (iso i).1 < (iso j).1 from iso.lt_iff_lt.symm]
  change toLex (OrderDual.toDual (w0SeqEquiv h i).1.1, (w0SeqEquiv h i).1.2) <
    toLex (OrderDual.toDual (w0SeqEquiv h j).1.1, (w0SeqEquiv h j).1.2) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual.injective.eq_iff, eq_comm]

/-- Sequence of generators $f^{w_0}_{k,\ell}$ ($h(\ell) < k$) ordered by `w0SeqEquiv`. -/
noncomputable def w0SeqPoly (R : Type*) [CommRing R] {n : ℕ} (h : Fin n → Fin n) :
    Fin (lambdaSize h) → MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R :=
  fun i ↦ patchPoly R Fin.revPerm (w0SeqEquiv h i).1.1 (w0SeqEquiv h i).1.2
/-- Pivot variable sequence matching `w0SeqPoly R h` for indecomposable `h`. -/
noncomputable def w0SeqPivot {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    Fin (lambdaSize h) → PatchIdx (Fin.revPerm (n := n)) :=
  fun i ↦ w0Pivot (w0SeqEquiv h i).1.1 (w0SeqEquiv h i).1.2 (hh.lt_of_apply_lt (w0SeqEquiv h i).2)
/-- Set of pivot variables $x_{n+1-k,\ell+1}$ ($h(\ell) < k$) generating the initial ideal. -/
def w0PivotSet {n : ℕ} (h : Fin n → Fin n) (hh : IsIndecomposableHessenberg h) :
    Set (PatchIdx (Fin.revPerm (n := n))) :=
  {p | ∃ (k l : Fin n) (hkl : h l < k), p = w0Pivot k l (hh.lt_of_apply_lt hkl)}

theorem w0PivotSet_eq_range {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    w0PivotSet h hh = Set.range (w0SeqPivot hh) := by
  ext p; constructor
  · rintro ⟨k, l, hkl, rfl⟩
    exact ⟨(w0SeqEquiv h).symm ⟨(k, l), hkl⟩, by dsimp [w0SeqPivot]; ext <;> simp⟩
  · rintro ⟨i, rfl⟩; exact ⟨(w0SeqEquiv h i).1.1, (w0SeqEquiv h i).1.2, (w0SeqEquiv h i).2, rfl⟩
theorem range_w0SeqPoly_eq (R : Type*) [CommRing R] {n : ℕ} (h : Fin n → Fin n) :
    Set.range (w0SeqPoly R h) = {p | ∃ k l : Fin n, h l < k ∧ p = patchPoly R Fin.revPerm k l} := by
  ext p; constructor
  · rintro ⟨i, rfl⟩; exact ⟨(w0SeqEquiv h i).1.1, (w0SeqEquiv h i).1.2, (w0SeqEquiv h i).2, rfl⟩
  · rintro ⟨k, l, hkl, rfl⟩; exact ⟨(w0SeqEquiv h).symm ⟨(k, l), hkl⟩, by dsimp [w0SeqPoly]; simp⟩
theorem span_range_w0SeqPoly (R : Type*) [CommRing R] {n : ℕ} (h : Fin n → Fin n) :
    Ideal.span (Set.range (w0SeqPoly R h)) = hessPatchIdeal R Fin.revPerm h := by
  rw [hessPatchIdeal_def, range_w0SeqPoly_eq]

/-- For an indecomposable Hessenberg function `h`, `w0SeqPoly R h` is `<_n`-triangular. -/
theorem isTriangularSeq_w0SeqPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (w0MonomialOrder n).IsTriangularSeq (w0SeqPoly R h) (w0SeqPivot hh) where
  injective i j hij := by
    have hkl := w0Pivot_injective (hh.lt_of_apply_lt (w0SeqEquiv h i).2)
      (hh.lt_of_apply_lt (w0SeqEquiv h j).2) hij
    exact (w0SeqEquiv h).injective (Subtype.ext (Prod.ext hkl.1 hkl.2))
  ne_zero i := patchPoly_revPerm_ne_zero R (hh.lt_of_apply_lt (w0SeqEquiv h i).2)
  degree_eq i := degree_patchPoly_revPerm R (hh.lt_of_apply_lt (w0SeqEquiv h i).2)
  isUnit_leadingCoeff i := by
    change IsUnit ((w0MonomialOrder n).leadingCoeff (patchPoly R Fin.revPerm _ _))
    rw [leadingCoeff_patchPoly_revPerm R (hh.lt_of_apply_lt (w0SeqEquiv h i).2)]
    exact isUnit_one.neg
  apply_eq_zero_of_lt {i j} hij α hα := apply_w0Pivot_eq_zero_of_after R
    (hh.lt_of_apply_lt (w0SeqEquiv h i).2) ((w0SeqEquiv_lt_iff h i j).mp hij) hα

/-- For indecomposable `h`, `{f^{w_0}_{k,\ell} | h(\ell) < k}` is a `<_n`-Gröbner basis for
`hessPatchIdeal R Fin.revPerm h`. -/
theorem isGroebnerBasis_hessPatchIdeal_revPerm (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (w0MonomialOrder n).IsGroebnerBasis
      {p | ∃ k l : Fin n, h l < k ∧ p = patchPoly R Fin.revPerm k l}
      (hessPatchIdeal R Fin.revPerm h) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact MonomialOrder.IsGroebnerBasis.mk (hessPatchIdeal_def R Fin.revPerm h ▸ Ideal.subset_span)
      (Subsingleton.elim _ _)
  · simpa only [range_w0SeqPoly_eq, ← hessPatchIdeal_def] using
      (isTriangularSeq_w0SeqPoly R hh).isGroebnerBasis

/-- `<_n`-initial ideal of `hessPatchIdeal R Fin.revPerm h`, generated by `w0PivotSet h hh`. -/
theorem initialIdeal_hessPatchIdeal_revPerm (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (w0MonomialOrder n).initialIdeal (hessPatchIdeal R Fin.revPerm h) =
      Ideal.span (MvPolynomial.X '' w0PivotSet h hh) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · simpa only [span_range_w0SeqPoly, ← w0PivotSet_eq_range hh] using
      (isTriangularSeq_w0SeqPoly R hh).initialIdeal_eq

/-- Over any integral domain, `hessPatchIdeal R Fin.revPerm h` is a prime ideal. -/
theorem isPrime_hessPatchIdeal_revPerm (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (hessPatchIdeal R Fin.revPerm h).IsPrime :=
  span_range_w0SeqPoly R h ▸ (isTriangularSeq_w0SeqPoly R hh).isPrime_of_isDomain

/-- Over any integral domain, `hessPatchIdeal R Fin.revPerm h` is a radical ideal. -/
theorem isRadical_hessPatchIdeal_revPerm (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (hessPatchIdeal R Fin.revPerm h).IsRadical := (isPrime_hessPatchIdeal_revPerm R hh).isRadical

/-- Over a field, `hessPatchIdeal K Fin.revPerm h` is a complete intersection of height
`lambdaSize h`. -/
theorem isCompleteIntersectionOfHeight_hessPatchIdeal_revPerm (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (hessPatchIdeal K Fin.revPerm h).IsCompleteIntersectionOfHeight (lambdaSize h) :=
  span_range_w0SeqPoly K h ▸ (isTriangularSeq_w0SeqPoly K hh).isCompleteIntersectionOfHeight

/-- For any Hessenberg function `h`, `n.choose 2 - lambdaSize h = Matrix.hessenbergDim h`. -/
theorem choose_two_sub_lambdaSize_eq_hessenbergDim {n : ℕ} {h : Fin n → Fin n}
    (hh : Matrix.IsHessenbergFunction h) : n.choose 2 - lambdaSize h = Matrix.hessenbergDim h := by
  have hsum : ∑ i : Fin n, (n - 1 - i.val) = n.choose 2 := by
    rw [Fintype.sum_equiv Fin.revPerm _ (fun i : Fin n ↦ i.val) fun i ↦ by
        have := i.isLt; simp only [Fin.revPerm_apply, Fin.val_rev]; omega,
      Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id, Nat.choose_two_right,
      Nat.mul_comm]
  have hadd : lambdaSize h + Matrix.hessenbergDim h = n.choose 2 := by
    rw [lambdaSize_def, Matrix.hessenbergDim_def, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hh.val_le i; have := (h i).isLt; rw [lambdaPart_def]; omega
  omega

/-- Krull dimension of `K[x_{w_0}] ⧸ hessPatchIdeal K Fin.revPerm h` equals
`n.choose 2 - lambdaSize h`. -/
theorem ringKrullDim_quotient_hessPatchIdeal_revPerm (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    ringKrullDim (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K ⧸
        hessPatchIdeal K Fin.revPerm h) = ((n.choose 2 - lambdaSize h : ℕ) : WithBot ℕ∞) := by
  rw [← span_range_w0SeqPoly]; have hdim := (isTriangularSeq_w0SeqPoly K hh).ringKrullDim_quotient
  rwa [Nat.card_eq_fintype_card, card_patchIdx] at hdim

/-- Krull dimension of `K[x_{w_0}] ⧸ hessPatchIdeal K Fin.revPerm h` equals
`Matrix.hessenbergDim h`. -/
theorem ringKrullDim_quotient_hessPatchIdeal_revPerm_eq_hessenbergDim (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    ringKrullDim (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K ⧸
        hessPatchIdeal K Fin.revPerm h) = ((Matrix.hessenbergDim h : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient_hessPatchIdeal_revPerm K hh,
    choose_two_sub_lambdaSize_eq_hessenbergDim hh.isHessenbergFunction]
end W0Grobner

/-! ### 4. Weighted homogeneity and circle action on opposite-Borel patches -/

section WeightedHomogeneityAndSAction
@[simp] theorem w0Weight_w0Pivot {n : ℕ} (k l : Fin n) (hkl : l.val + 1 < k.val) :
    w0Weight (w0Pivot k l hkl) = k.val - l.val - 1 := by
  rw [w0Weight_def, w0Pivot_val_fst, w0Pivot_val_snd]
  have := k.isLt; simp only [Fin.revPerm_apply, Fin.val_rev]; omega

/-- For `k ≤ l`, $f^{w_0}_{k,\ell} = 0$ is weighted homogeneous of any degree `d`. -/
theorem isWeightedHomogeneous_patchPoly_revPerm_of_le (R : Type*) [CommRing R] {n : ℕ}
    {k l : Fin n} (hkl : k ≤ l) (d : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w0Weight (patchPoly R Fin.revPerm k l) d :=
  (patchPoly_revPerm_eq_zero_of_le R hkl).symm ▸ MvPolynomial.isWeightedHomogeneous_zero R _ d

/-- For `k = l + 1`, $f^{w_0}_{\ell+1,\ell} = 1$ is weighted homogeneous of degree `0`. -/
theorem isWeightedHomogeneous_patchPoly_revPerm_succ_self (R : Type*) [CommRing R] {n : ℕ}
    {l : Fin n} (hl : l.val + 1 < n) :
    MvPolynomial.IsWeightedHomogeneous w0Weight (patchPoly R Fin.revPerm ⟨l.val + 1, hl⟩ l) 0 :=
  (patchPoly_revPerm_succ_self R hl).symm ▸ MvPolynomial.isWeightedHomogeneous_one R w0Weight

/-- $f^{w_0}_{k,\ell}$ is `w0Weight`-homogeneous of degree `k.val - l.val - 1`. -/
theorem isWeightedHomogeneous_patchPoly_revPerm (R : Type*) [CommRing R] {n : ℕ} (k l : Fin n) :
    MvPolynomial.IsWeightedHomogeneous w0Weight (patchPoly R Fin.revPerm k l)
      (k.val - l.val - 1) := by
  suffices h : ∀ kVal : ℕ, ∀ (hk : kVal < n) (l : Fin n), MvPolynomial.IsWeightedHomogeneous
      w0Weight (patchPoly R Fin.revPerm ⟨kVal, hk⟩ l) (kVal - l.val - 1) from h k.val k.isLt l
  intro kVal; induction kVal using Nat.strongRecOn with
  | ind kVal ih =>
    intro hk l; let k : Fin n := ⟨kVal, hk⟩
    rcases le_or_gt k l with hle | hlt
    · exact isWeightedHomogeneous_patchPoly_revPerm_of_le R hle _
    · have hlt' : l.val < kVal := Fin.lt_def.mp hlt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt') with heq | hkl
      · change MvPolynomial.IsWeightedHomogeneous w0Weight (patchPoly R Fin.revPerm k l) _
        rw [show kVal - l.val - 1 = 0 by omega,
          show k = ⟨l.val + 1, by omega⟩ from Fin.ext heq.symm]
        exact isWeightedHomogeneous_patchPoly_revPerm_succ_self R (by omega)
      · have hw : w0Weight ⟨(⟨k.rev.val + 1, (rev_val_add_one_lt_iff k).mpr (by omega)⟩, l), by
            rw [rev_mk_rev_val_add_one (by omega)]; exact Fin.lt_def.mpr (by dsimp [k]; omega)⟩ =
            kVal - l.val - 1 := by
          rw [w0Weight_def]; have := l.isLt; simp only [Fin.revPerm_apply, Fin.val_rev, k]; omega
        rw [show (⟨kVal, hk⟩ : Fin n) = k from rfl,
          eq_sub_of_add_eq (patchPoly_revPerm_rec_step R (k := k) (l := l) hkl)]
        refine (hw ▸ MvPolynomial.isWeightedHomogeneous_X R w0Weight _).sub
          (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m _ ↦ ?_)
        rcases le_or_gt m.1 l with hmle | hmlt
        · rw [patchPoly_revPerm_eq_zero_of_le R hmle, mul_zero]
          exact MvPolynomial.isWeightedHomogeneous_zero R w0Weight _
        · have hwm : w0Weight ⟨(k.rev, m.1), lt_revPerm_symm_rev m.2⟩ = kVal - m.1.val := by
            rw [w0Weight_def]; simp only [Fin.revPerm_apply, Fin.val_rev, k]; omega
          have hm_lt : m.1.val < kVal := m.2; have hm_gt : l.val < m.1.val := Fin.lt_def.mp hmlt
          rw [show kVal - l.val - 1 = w0Weight ⟨(k.rev, m.1), lt_revPerm_symm_rev m.2⟩ +
              (m.1.val - l.val - 1) by rw [hwm]; omega]
          exact (MvPolynomial.isWeightedHomogeneous_X R w0Weight _).mul (ih m.1.val hm_lt _ l)

/-- Circle-action coordinate formula on any opposite-Borel patch $\mathcal{N}_w$:
$\underline{t} \cdot [w M] = [w M']$ where $x'_{i, j} = t^{i - w(j)} x_{i, j}$. -/
theorem sTorusGL_smul_patchGL_smul_stdCompleteFlag {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (t : Kˣ) (x : PatchIdx w → K) :
    sTorusGL n t • (patchGL w x • stdCompleteFlag K n) =
      patchGL w (fun p ↦ (t : K) ^ ((p.1.1.val : ℤ) - (w p.1.2).val) * x p) •
        stdCompleteFlag K n := by
  let d : Fin n → Kˣ := fun j ↦ t ^ ((w j).val + 1)
  let x' : PatchIdx w → K := fun p ↦ (t : K) ^ ((p.1.1.val : ℤ) - (w p.1.2).val) * x p
  have hperm : sTorusGL n t * TauCeti.permutationGL (k := K) w =
      TauCeti.permutationGL (k := K) w * TauCeti.diagGL d :=
    sTorusGL_def n t ▸ TauCeti.diagGL_mul_permutationGL w fun i ↦ t ^ (i.val + 1)
  have hconj : TauCeti.diagGL d * patchLowerGL w x * (TauCeti.diagGL d)⁻¹ = patchLowerGL w x' := by
    apply Units.ext; ext a j
    rw [Units.val_mul, Units.val_mul, show ((TauCeti.diagGL d)⁻¹ : GL (Fin n) K) =
        TauCeti.diagGL (fun i ↦ (d i)⁻¹) from by rw [← map_inv]; rfl,
      TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases lt_trichotomy a j with haj | rfl | hja
    · rw [coe_patchLowerGL_apply_of_lt w x haj, coe_patchLowerGL_apply_of_lt w x' haj,
        mul_zero, zero_mul]
    · rw [coe_patchLowerGL_apply_self, coe_patchLowerGL_apply_self, mul_one, Units.mul_inv]
    · have ha : ((d a : Kˣ) : K) = (t : K) ^ ((w a).val + 1 : ℕ) := by simp [d]
      have hj : (((d j)⁻¹ : Kˣ) : K) = ((t : K) ^ ((w j).val + 1 : ℕ))⁻¹ := by simp [d]
      rw [coe_patchLowerGL_apply_of_gt w x hja, coe_patchLowerGL_apply_of_gt w x' hja, ha, hj,
        ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, mul_right_comm, ← zpow_add₀ t.ne_zero]
      dsimp only [x']; congr 2; push_cast; ring
  have hfix : (TauCeti.diagGL d)⁻¹ • stdCompleteFlag K n = stdCompleteFlag K n :=
    (smul_stdCompleteFlag_eq_iff _).mpr <| TauCeti.UpperTriangularGroup.mem_iff.mp <|
      (TauCeti.upperTriangularGroup (Fin n) K).inv_mem
        (TauCeti.UpperTriangularGroup.diagonalTorus_le <|
          TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩)
  have hact : sTorusGL n t * patchGL w x * (TauCeti.diagGL d)⁻¹ = patchGL w x' := by
    rw [patchGL_def, ← mul_assoc (sTorusGL n t), hperm,
      mul_assoc (TauCeti.permutationGL (k := K) w), mul_assoc (TauCeti.permutationGL (k := K) w),
      hconj, ← patchGL_def]
  rw [← hact, mul_smul, mul_smul, hfix]

private lemma finset_prod_zpow {ι K : Type*} [CommGroupWithZero K] (a : K) (ha : a ≠ 0)
    (s : Finset ι) (g : ι → ℤ) : (∏ i ∈ s, a ^ g i) = a ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zpow_add₀ ha]

/-- Evaluating a `w0Weight`-homogeneous polynomial of degree `d` at the $\underline{t}$-rescaled
point multiplies its value by $t^{-d}$. -/
theorem eval_sTorusGL_of_isWeightedHomogeneous {K : Type*} [Field K] {n d : ℕ}
    {f : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K}
    (hf : MvPolynomial.IsWeightedHomogeneous w0Weight f d) (t : Kˣ)
    (x : PatchIdx (Fin.revPerm (n := n)) → K) :
    MvPolynomial.eval (fun p ↦ (t : K) ^ ((p.1.1.val : ℤ) - (Fin.revPerm p.1.2).val) * x p) f =
      (t : K) ^ (-(d : ℤ)) * MvPolynomial.eval x f := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hpow (p : PatchIdx (Fin.revPerm (n := n))) :
      ((t : K) ^ ((p.1.1.val : ℤ) - (Fin.revPerm p.1.2).val)) ^ α p =
        (t : K) ^ (-((α p * w0Weight p : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1
    have hp_le : p.1.1.val ≤ (Fin.revPerm p.1.2).val := by
      have hp := Fin.lt_def.mp p.2; have := p.1.1.isLt; have := p.1.2.isLt
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at hp ⊢; omega
    rw [w0Weight_def]; push_cast [hp_le]; ring
  rw [Finset.prod_congr rfl (fun p _ ↦ mul_pow _ _ _), Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun p _ ↦ hpow p), finset_prod_zpow _ t.ne_zero, Finset.sum_neg_distrib,
    show -(∑ p : PatchIdx (Fin.revPerm (n := n)), ((α p * w0Weight p : ℕ) : ℤ)) = -(d : ℤ) from by
      congr 1; norm_cast; simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using
        hf (MvPolynomial.mem_support_iff.mp hα)]
  ring
end WeightedHomogeneityAndSAction

/-! ### 5. Concrete $n = 4$ examples -/

section Examples
/-- Coordinate index `(i, j)` in the $n = 4$ opposite-Borel patch $\mathcal{P}_{w_0}$. -/
abbrev pIdx4 (i j : ℕ) (h : i + j + 1 < 4) : PatchIdx (Fin.revPerm (n := 4)) :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), Fin.lt_def.mpr (by simp [Fin.val_rev]; omega)⟩

private lemma fin4_eq_or (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private lemma patchGenGL_four_apply (R : Type*) [CommRing R] (i j : Fin 4) :
    (patchGenGL R (Fin.revPerm (n := 4))).val i j =
      if h : i.val + j.val + 1 < 4 then MvPolynomial.X (pIdx4 i.val j.val h)
      else if i.val + j.val + 1 = 4 then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt; split_ifs with hlt heq
  · exact coe_patchGenGL_apply_of_lt R Fin.revPerm (Fin.lt_def.mpr (by simp [Fin.val_rev]; omega))
  · rw [show i = Fin.revPerm (n := 4) j from by ext; simp [Fin.val_rev]; omega,
      coe_patchGenGL_apply_eq]
  · exact coe_patchGenGL_apply_of_gt R Fin.revPerm (Fin.lt_def.mpr (by simp [Fin.val_rev]; omega))

/-- Explicit $4 \times 4$ generic opposite-Borel patch matrix $w_0 M$ for $w_0 = 4321 \in S_4$. -/
theorem example_w0M_four (R : Type*) [CommRing R] :
    (patchGenGL R (Fin.revPerm (n := 4))).val = Matrix.of fun i j : Fin 4 ↦ match i, j with
      | 0, 0 => MvPolynomial.X (pIdx4 0 0 (by decide))
      | 0, 1 => MvPolynomial.X (pIdx4 0 1 (by decide))
      | 0, 2 => MvPolynomial.X (pIdx4 0 2 (by decide)) | 0, 3 => 1
      | 1, 0 => MvPolynomial.X (pIdx4 1 0 (by decide))
      | 1, 1 => MvPolynomial.X (pIdx4 1 1 (by decide)) | 1, 2 => 1 | 1, 3 => 0
      | 2, 0 => MvPolynomial.X (pIdx4 2 0 (by decide)) | 2, 1 => 1 | 2, _ => 0
      | 3, 0 => 1 | 3, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_; rw [patchGenGL_four_apply]
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> rfl

private lemma sum_fin4_lt {M : Type*} [AddCommMonoid M] {k : Fin 4} {kVal : ℕ} (hk : k.val = kVal)
    (f : {m : Fin 4 // m < k} → M) : ∑ m, f m = ∑ j : Fin kVal,
      f ⟨⟨j.1, by have := j.isLt; omega⟩, Fin.lt_def.mpr (by have := j.isLt; dsimp; omega)⟩ :=
  Fintype.sum_equiv ⟨fun m ↦ ⟨m.1.1, by have := Fin.lt_def.mp m.2; omega⟩,
    fun j ↦ ⟨⟨j.1, by have := j.isLt; omega⟩, Fin.lt_def.mpr (by have := j.isLt; dsimp; omega)⟩,
    fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩ _ _ fun _ ↦ rfl
private lemma patchPoly_revPerm_zero_val (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (h : k.val ≤ l.val) : patchPoly R Fin.revPerm k l = 0 :=
  patchPoly_revPerm_eq_zero_of_le R (Fin.le_def.mpr h)
private lemma patchPoly_revPerm_succ_val (R : Type*) [CommRing R] {n : ℕ} {k l : Fin n}
    (h : k.val = l.val + 1) : patchPoly R Fin.revPerm k l = 1 := by
  rw [show k = ⟨l.val + 1, h ▸ k.isLt⟩ from Fin.ext h, patchPoly_revPerm_succ_self]

private noncomputable abbrev x4 (R : Type*) [CommRing R] (i j : ℕ)
    (h : i + j + 1 < 4 := by decide) := MvPolynomial.X (R := R) (pIdx4 i j h)

private lemma patchPoly_four_two_zero (R : Type*) [CommRing R] :
    patchPoly R Fin.revPerm (2 : Fin 4) (0 : Fin 4) =
      -MvPolynomial.X (pIdx4 1 1 (by decide)) + MvPolynomial.X (pIdx4 2 0 (by decide)) := by
  have hrec := patchPoly_revPerm_rec_step R (k := (2 : Fin 4)) (l := (0 : Fin 4)) (by decide)
  rw [sum_fin4_lt (kVal := 2) rfl, Fin.sum_univ_two] at hrec
  let P := patchPoly R (Fin.revPerm (n := 4))
  change P 2 0 + (x4 R 1 0 * P 0 0 + x4 R 1 1 * P 1 0) = x4 R 2 0 at hrec
  dsimp only [P, x4] at hrec
  rw [patchPoly_revPerm_zero_val R le_rfl, patchPoly_revPerm_succ_val R (k := 1) rfl,
    mul_zero, zero_add, mul_one, add_comm] at hrec; exact eq_neg_add_of_add_eq hrec

private lemma patchPoly_four_three_one (R : Type*) [CommRing R] :
    patchPoly R Fin.revPerm (3 : Fin 4) (1 : Fin 4) =
      -MvPolynomial.X (pIdx4 0 2 (by decide)) + MvPolynomial.X (pIdx4 1 1 (by decide)) := by
  have hrec := patchPoly_revPerm_rec_step R (k := (3 : Fin 4)) (l := (1 : Fin 4)) (by decide)
  rw [sum_fin4_lt (kVal := 3) rfl, Fin.sum_univ_three] at hrec
  let P := patchPoly R (Fin.revPerm (n := 4))
  change P 3 1 + (x4 R 0 0 * P 0 1 + x4 R 0 1 * P 1 1 + x4 R 0 2 * P 2 1) = x4 R 1 1 at hrec
  dsimp only [P, x4] at hrec
  rw [patchPoly_revPerm_zero_val R (k := 0) (by decide), patchPoly_revPerm_zero_val R le_rfl,
    patchPoly_revPerm_succ_val R (k := 2) rfl, mul_zero, mul_zero, zero_add, zero_add, mul_one,
    add_comm] at hrec; exact eq_neg_add_of_add_eq hrec

private lemma patchPoly_four_three_zero (R : Type*) [CommRing R] :
    patchPoly R Fin.revPerm (3 : Fin 4) (0 : Fin 4) = -MvPolynomial.X (pIdx4 0 1 (by decide)) +
      MvPolynomial.X (pIdx4 0 2 (by decide)) *
        (MvPolynomial.X (pIdx4 1 1 (by decide)) - MvPolynomial.X (pIdx4 2 0 (by decide))) +
      MvPolynomial.X (pIdx4 1 0 (by decide)) := by
  have hrec := patchPoly_revPerm_rec_step R (k := (3 : Fin 4)) (l := (0 : Fin 4)) (by decide)
  rw [sum_fin4_lt (kVal := 3) rfl, Fin.sum_univ_three] at hrec
  let P := patchPoly R (Fin.revPerm (n := 4))
  change P 3 0 + (x4 R 0 0 * P 0 0 + x4 R 0 1 * P 1 0 + x4 R 0 2 * P 2 0) = x4 R 1 0 at hrec
  dsimp only [P, x4] at hrec
  rw [patchPoly_revPerm_zero_val R le_rfl, patchPoly_revPerm_succ_val R (k := 1) rfl,
    patchPoly_four_two_zero R, mul_zero, zero_add, mul_one] at hrec
  rw [eq_sub_of_add_eq hrec]; ring

/-- Explicit entries of $(w_0 M)^{-1} \mathsf{N} (w_0 M)$ for $n = 4$. -/
theorem example_conj_regNilpotent_four (R : Type*) [CommRing R] :
    ((patchGenGL R (Fin.revPerm (n := 4)))⁻¹.val *
        regNilpotent 4 (MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R) *
        (patchGenGL R (Fin.revPerm (n := 4))).val) =
      Matrix.of fun k l : Fin 4 ↦ match k, l with
        | 0, _ => 0 | 1, 0 => 1 | 1, _ => 0
        | 2, 0 => -MvPolynomial.X (pIdx4 1 1 (by decide)) + MvPolynomial.X (pIdx4 2 0 (by decide))
        | 2, 1 => 1 | 2, _ => 0
        | 3, 0 => -MvPolynomial.X (pIdx4 0 1 (by decide)) + MvPolynomial.X (pIdx4 0 2 (by decide)) *
            (MvPolynomial.X (pIdx4 1 1 (by decide)) - MvPolynomial.X (pIdx4 2 0 (by decide))) +
            MvPolynomial.X (pIdx4 1 0 (by decide))
        | 3, 1 => -MvPolynomial.X (pIdx4 0 2 (by decide)) + MvPolynomial.X (pIdx4 1 1 (by decide))
        | 3, 2 => 1 | 3, 3 => 0 := by
  refine Matrix.ext fun k l ↦ ?_; rw [← patchPoly_def]
  rcases fin4_eq_or k with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or l with rfl | rfl | rfl | rfl <;> dsimp only [Matrix.of_apply]
  all_goals first | exact patchPoly_revPerm_zero_val R (by decide) |
    exact patchPoly_revPerm_succ_val R (by decide) | exact patchPoly_four_two_zero R |
    exact patchPoly_four_three_zero R | exact patchPoly_four_three_one R

/-- For $n = 4$ and $h = (2, 3, 4, 4)$ (`Matrix.tridiagonalHessenberg 4`), `hessPatchIdeal` is
generated by the three explicit non-unit subdiagonal polynomials. -/
theorem example_hessPatchIdeal_four_tridiagonal (R : Type*) [CommRing R] :
    IsIndecomposableHessenberg (Matrix.tridiagonalHessenberg 4) ∧
      hessPatchIdeal R Fin.revPerm (Matrix.tridiagonalHessenberg 4) = Ideal.span
        { -MvPolynomial.X (pIdx4 1 1 (by decide)) + MvPolynomial.X (pIdx4 2 0 (by decide)),
          -MvPolynomial.X (pIdx4 0 1 (by decide)) + MvPolynomial.X (pIdx4 0 2 (by decide)) *
            (MvPolynomial.X (pIdx4 1 1 (by decide)) - MvPolynomial.X (pIdx4 2 0 (by decide))) +
            MvPolynomial.X (pIdx4 1 0 (by decide)),
          -MvPolynomial.X (pIdx4 0 2 (by decide)) + MvPolynomial.X (pIdx4 1 1 (by decide)) } := by
  refine ⟨⟨Matrix.isHessenbergFunction_tridiagonalHessenberg 4,
    Matrix.isIrreducibleHessenberg_tridiagonalHessenberg 4⟩, ?_⟩
  rw [hessPatchIdeal_def]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, l, hlk, rfl⟩
    rcases fin4_eq_or l with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or k with rfl | rfl | rfl | rfl <;>
      simp only [Fin.lt_def, Matrix.tridiagonalHessenberg_apply_val] at hlk <;>
      first | exact absurd hlk (by decide) | exact Or.inl (patchPoly_four_two_zero R) |
        exact Or.inr (Or.inl (patchPoly_four_three_zero R)) |
        exact Or.inr (Or.inr (patchPoly_four_three_one R))
  · rintro (rfl | rfl | rfl) <;> [exact ⟨2, 0, by decide, (patchPoly_four_two_zero R).symm⟩;
      exact ⟨3, 0, by decide, (patchPoly_four_three_zero R).symm⟩;
      exact ⟨3, 1, by decide, (patchPoly_four_three_one R).symm⟩]
end Examples

end Papers.arxiv_2305_19335
