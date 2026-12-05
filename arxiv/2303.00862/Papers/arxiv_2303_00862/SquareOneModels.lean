module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Papers.arxiv_2303_00862.SquareOneVariety

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Models and Classification in `E^n`

Formalization of the canonical structure constant tensors, classification of algebras in `E^n`,
and characterization of nilpotent algebras in `E^n` from Section 5 ("The variety of evolution
algebras with (one or zero)-dimensional square") of Calderón Martín, Fernández Ouaridi, and
Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under standard Lean
axioms.

## Main declarations

- **Canonical structure constant models**: `ePadStruct`, `eAlgStruct`, `iPadStruct`, `iAlgStruct`,
  `nilpPadStruct`, `nilpGenericStruct`, `eAlgStructAlgEquiv`, `iAlgStructAlgEquiv`, and their
  `*_mem_varietyEn` membership theorems
- **Classification and nilpotency in `E^n`**: `varietyEn_classification`,
  `varietyEn_isNilpotent_iff`, `lowerPower_three_eq_bot_of_triple_zero`,
  `nilpPadStruct_triple_zero`, `isNilpotent_nilpPadStruct`, `sum_fin_two_of_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 5, lines 1821–1860):
  - Classification of algebras in `E^n` (`\label{Enirreducible}`, lines 1839–1856):
    `ePadStruct`, `eAlgStruct`, `iPadStruct`, `iAlgStruct`, `nilpPadStruct`, `nilpGenericStruct`,
    `varietyEn_classification`.
  - Characterization of nilpotent algebras in `E^n` (lines 1848–1855, 1875–1884):
    `varietyEn_isNilpotent_iff`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2303_00862

open AlgebraVariety

/-- Collapse a `Fin n`-indexed sum (`2 ≤ n`) to its first two terms when all higher terms vanish.
-/
theorem sum_fin_two_of_eq_zero {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → R) (hf : ∀ r : Fin n, r.val ≠ 0 → r.val ≠ 1 → f r = 0) :
    ∑ r : Fin n, f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)]
  have hz : ∑ r ∈ (Finset.univ.erase e0).erase e1, f r = 0 := Finset.sum_eq_zero fun r hr ↦
    hf r (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h))
  rw [hz, add_zero]

/-! ### 1. Canonical structure constant models -/

section CanonicalStructs

/-- Structure constant tensor of `E_k ⊕ ℂ^{n-k}`: `e_i² = e_0` for `i < k`, all other products
zero. -/
def ePadStruct (n k : ℕ) : AlgStruct ℂ n :=
  fun p ↦ if p.1 = p.2.1 ∧ p.1.val < k ∧ p.2.2.val = 0 then 1 else 0

theorem ePadStruct_def (n k : ℕ) :
    ePadStruct n k = fun p ↦ if p.1 = p.2.1 ∧ p.1.val < k ∧ p.2.2.val = 0 then 1 else 0 := (rfl)

@[simp, grind =] theorem ePadStruct_apply (n k : ℕ) (i j m : Fin n) :
    ePadStruct n k (i, j, m) = if i = j ∧ i.val < k ∧ m.val = 0 then 1 else 0 := (rfl)

/-- Structure constant tensor of the generic algebra `E_n` (`e_i² = e_0` for all `i`). -/
def eAlgStruct (n : ℕ) : AlgStruct ℂ n := ePadStruct n n

theorem eAlgStruct_def (n : ℕ) : eAlgStruct n = ePadStruct n n := (rfl)

@[simp, grind =] theorem eAlgStruct_apply (n : ℕ) (i j m : Fin n) :
    eAlgStruct n (i, j, m) = if i = j ∧ m.val = 0 then 1 else 0 := by
  simp [eAlgStruct_def, ePadStruct_apply, i.isLt]

/-- Structure constant tensor of `I_k ⊕ ℂ^{n-k}`: `e_i² = e_0 + I • e_1` for `i < k`, all other
products zero. -/
def iPadStruct (n k : ℕ) : AlgStruct ℂ n :=
  fun p ↦ if p.1 = p.2.1 ∧ p.1.val < k then
    if p.2.2.val = 0 then 1 else if p.2.2.val = 1 then Complex.I else 0
  else 0

theorem iPadStruct_def (n k : ℕ) :
    iPadStruct n k = fun p ↦ if p.1 = p.2.1 ∧ p.1.val < k then
      if p.2.2.val = 0 then 1 else if p.2.2.val = 1 then Complex.I else 0
    else 0 := (rfl)

@[simp, grind =] theorem iPadStruct_apply (n k : ℕ) (i j m : Fin n) :
    iPadStruct n k (i, j, m) = if i = j ∧ i.val < k then
      if m.val = 0 then 1 else if m.val = 1 then Complex.I else 0
    else 0 := (rfl)

/-- Structure constant tensor of `I_n` (`e_i² = e_0 + I • e_1` for all `i`). -/
def iAlgStruct (n : ℕ) : AlgStruct ℂ n := iPadStruct n n

theorem iAlgStruct_def (n : ℕ) : iAlgStruct n = iPadStruct n n := (rfl)

@[simp, grind =] theorem iAlgStruct_apply (n : ℕ) (i j m : Fin n) :
    iAlgStruct n (i, j, m) = if i = j then
      if m.val = 0 then 1 else if m.val = 1 then Complex.I else 0
    else 0 := by
  simp [iAlgStruct_def, iPadStruct_apply, i.isLt]

/-- Structure constant tensor of the `2`-step nilpotent algebra `N_{n,r}`: `e_i² = e_0` for
`1 ≤ i ≤ r`, all other products zero (`r = 0` gives the zero algebra). -/
def nilpPadStruct (n r : ℕ) : AlgStruct ℂ n :=
  fun p ↦ if p.1 = p.2.1 ∧ 0 < p.1.val ∧ p.1.val ≤ r ∧ p.2.2.val = 0 then 1 else 0

theorem nilpPadStruct_def (n r : ℕ) :
    nilpPadStruct n r =
      fun p ↦ if p.1 = p.2.1 ∧ 0 < p.1.val ∧ p.1.val ≤ r ∧ p.2.2.val = 0 then 1 else 0 := (rfl)

@[simp, grind =] theorem nilpPadStruct_apply (n r : ℕ) (i j m : Fin n) :
    nilpPadStruct n r (i, j, m) =
      if i = j ∧ 0 < i.val ∧ i.val ≤ r ∧ m.val = 0 then 1 else 0 := (rfl)

/-- Structure constant tensor of the generic nilpotent algebra `N_n`: `e_i² = e_0` for all
`1 ≤ i < n`. -/
def nilpGenericStruct (n : ℕ) : AlgStruct ℂ n := nilpPadStruct n (n - 1)

theorem nilpGenericStruct_def (n : ℕ) : nilpGenericStruct n = nilpPadStruct n (n - 1) := (rfl)

@[simp, grind =] theorem nilpGenericStruct_apply (n : ℕ) (i j m : Fin n) :
    nilpGenericStruct n (i, j, m) = if i = j ∧ 0 < i.val ∧ m.val = 0 then 1 else 0 := by
  have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  simp [nilpGenericStruct_def, nilpPadStruct_apply, hi]

/-- Canonical algebra isomorphism `(eAlgStruct n).Alg ≃ₙₐ[ℂ] matEAlg ℂ n`. -/
def eAlgStructAlgEquiv (n : ℕ) : (eAlgStruct n).Alg ≃ₙₐ[ℂ] matEAlg ℂ n where
  toEquiv := (LinearMap.ofBilinAlg (eAlgStruct n).toBilinMap).toEquiv.trans
    (EvolutionAlgebra.ofMatrixEquiv (eAlgMatrix ℂ n).transpose).symm.toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' x y := funext fun m ↦ by
    change ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * eAlgStruct n (i, j, m) =
      ∑ i : Fin n, eAlgMatrix ℂ n m i * (x.val i * y.val i)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [eAlgStruct_apply, true_and, eAlgMatrix_apply]; split_ifs <;> ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =] theorem eAlgStructAlgEquiv_apply (n : ℕ) (x : (eAlgStruct n).Alg) (m : Fin n) :
    (eAlgStructAlgEquiv n x) m = x.val m := (rfl)

@[simp, grind =] theorem eAlgStructAlgEquiv_symm_apply (n : ℕ) (y : matEAlg ℂ n) (m : Fin n) :
    ((eAlgStructAlgEquiv n).symm y).val m = y m := (rfl)

/-- Canonical algebra isomorphism `(iAlgStruct n).Alg ≃ₙₐ[ℂ] matIAlg ℂ n Complex.I`. -/
def iAlgStructAlgEquiv (n : ℕ) : (iAlgStruct n).Alg ≃ₙₐ[ℂ] matIAlg ℂ n Complex.I where
  toEquiv := (LinearMap.ofBilinAlg (iAlgStruct n).toBilinMap).toEquiv.trans
    (EvolutionAlgebra.ofMatrixEquiv (iAlgMatrix ℂ n Complex.I).transpose).symm.toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' x y := funext fun m ↦ by
    change ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * iAlgStruct n (i, j, m) =
      ∑ i : Fin n, iAlgMatrix ℂ n Complex.I m i * (x.val i * y.val i)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [iAlgStruct_apply, ↓reduceIte, iAlgMatrix_apply]; split_ifs <;> ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =] theorem iAlgStructAlgEquiv_apply (n : ℕ) (x : (iAlgStruct n).Alg) (m : Fin n) :
    (iAlgStructAlgEquiv n x) m = x.val m := (rfl)

@[simp, grind =] theorem iAlgStructAlgEquiv_symm_apply (n : ℕ)
    (y : matIAlg ℂ n Complex.I) (m : Fin n) :
    ((iAlgStructAlgEquiv n).symm y).val m = y m := (rfl)

theorem ePadStruct_mem_varietyEn (n k : ℕ) : ePadStruct n k ∈ varietyEn n := by
  rw [mem_varietyEn_iff_coords]
  refine ⟨fun i j m ↦ ?_, fun i₁ j₁ k₁ i₂ j₂ k₂ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · have hsplit (i j m : Fin n) : ePadStruct n k (i, j, m) =
        (if i = j ∧ i.val < k then (1 : ℂ) else 0) * (if m.val = 0 then 1 else 0) := by
      by_cases hij : i = j ∧ i.val < k <;> by_cases hm : m.val = 0 <;>
        simp [ePadStruct_apply, hij, hm]
    rw [hsplit, hsplit, hsplit, hsplit]; ring

theorem eAlgStruct_mem_varietyEn (n : ℕ) : eAlgStruct n ∈ varietyEn n :=
  ePadStruct_mem_varietyEn n n

theorem iPadStruct_mem_varietyEn (n k : ℕ) : iPadStruct n k ∈ varietyEn n := by
  rw [mem_varietyEn_iff_coords]
  refine ⟨fun i j m ↦ ?_, fun i₁ j₁ k₁ i₂ j₂ k₂ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · have hsplit (i j m : Fin n) : iPadStruct n k (i, j, m) =
        (if i = j ∧ i.val < k then (1 : ℂ) else 0) *
          (if m.val = 0 then 1 else if m.val = 1 then Complex.I else 0) := by
      simp only [iPadStruct_apply]; split_ifs <;> simp_all
    rw [hsplit, hsplit, hsplit, hsplit]; ring

theorem iAlgStruct_mem_varietyEn (n : ℕ) : iAlgStruct n ∈ varietyEn n :=
  iPadStruct_mem_varietyEn n n

theorem nilpPadStruct_mem_varietyEn (n r : ℕ) : nilpPadStruct n r ∈ varietyEn n := by
  rw [mem_varietyEn_iff_coords]
  refine ⟨fun i j m ↦ ?_, fun i₁ j₁ k₁ i₂ j₂ k₂ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · have hsplit (i j m : Fin n) : nilpPadStruct n r (i, j, m) =
        (if i = j ∧ 0 < i.val ∧ i.val ≤ r then (1 : ℂ) else 0) *
          (if m.val = 0 then 1 else 0) := by
      by_cases hij : i = j ∧ 0 < i.val ∧ i.val ≤ r <;> by_cases hm : m.val = 0 <;>
        simp [nilpPadStruct_apply, hij, hm]
    rw [hsplit, hsplit, hsplit, hsplit]; ring

theorem nilpGenericStruct_mem_varietyEn (n : ℕ) : nilpGenericStruct n ∈ varietyEn n :=
  nilpPadStruct_mem_varietyEn n (n - 1)

end CanonicalStructs

/-! ### 2. Classification of algebras in `E^n` -/

section Classification

/-- If a basis `f` of `c.Alg` has multiplication table `d`, then `c` is isomorphic to `d`. -/
private theorem isomorphic_of_basis_mul {n : ℕ} {c d : AlgStruct ℂ n}
    (f : Module.Basis (Fin n) ℂ c.Alg)
    (hmul : ∀ i j : Fin n, f i * f j = ∑ m : Fin n, d (i, j, m) • f m) :
    Isomorphic c d := by
  rw [isomorphic_iff_nonempty_algEquiv]
  let eLin : c.Alg ≃ₗ[ℂ] d.Alg := f.equivFun.trans (LinearMap.toBilinAlg d.toBilinMap)
  refine ⟨{ toEquiv := eLin.toEquiv
            map_add' := eLin.map_add
            map_smul' := eLin.map_smul
            map_mul' := fun x y ↦ ?_ }⟩
  ext k
  change f.equivFun (x * y) k = d.toBilinMap (f.equivFun x) (f.equivFun y) k
  conv_lhs => rw [← f.sum_equivFun x, ← f.sum_equivFun y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hmul,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AlgStruct.toBilinMap_apply]
  have hsingle (i j : Fin n) :
      (∑ m : Fin n, d (i, j, m) * f.equivFun (f m) k) = d (i, j, k) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ m : Fin n, f.equivFun y j * (f.equivFun x i * (d (i, j, m) * f.equivFun (f m) k))
      = f.equivFun y j * (f.equivFun x i * ∑ m : Fin n, d (i, j, m) * f.equivFun (f m) k) := by
          simp only [Finset.mul_sum]
    _ = f.equivFun x i * f.equivFun y j * d (i, j, k) := by rw [hsingle]; ring

private noncomputable def basisOfCompl {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S U : Submodule ℂ V} (hcompl : IsCompl S U) {p q n : ℕ} (hpq : p + q = n)
    (bS : Module.Basis (Fin p) ℂ S) (bU : Module.Basis (Fin q) ℂ U) :
    Module.Basis (Fin n) ℂ V :=
  ((bS.prod bU).map (Submodule.prodEquivOfIsCompl S U hcompl)).reindex
    (finSumFinEquiv.trans (finCongr hpq))

private theorem basisOfCompl_apply_lt {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S U : Submodule ℂ V} (hcompl : IsCompl S U) {p q n : ℕ} (hpq : p + q = n)
    (bS : Module.Basis (Fin p) ℂ S) (bU : Module.Basis (Fin q) ℂ U)
    (i : Fin n) (hi : i.val < p) :
    basisOfCompl hcompl hpq bS bU i = (bS ⟨i.val, hi⟩ : V) := by
  have heq : (finSumFinEquiv.trans (finCongr hpq)).symm i = Sum.inl ⟨i.val, hi⟩ :=
    (finSumFinEquiv.trans (finCongr hpq)).injective (by simp)
  rw [basisOfCompl, Module.Basis.reindex_apply, heq]
  simp [Submodule.coe_prodEquivOfIsCompl']

private theorem basisOfCompl_apply_ge {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S U : Submodule ℂ V} (hcompl : IsCompl S U) {p q n : ℕ} (hpq : p + q = n)
    (bS : Module.Basis (Fin p) ℂ S) (bU : Module.Basis (Fin q) ℂ U)
    (i : Fin n) (hi : p ≤ i.val) :
    basisOfCompl hcompl hpq bS bU i = (bU ⟨i.val - p, by omega⟩ : V) := by
  have heq : (finSumFinEquiv.trans (finCongr hpq)).symm i = Sum.inr ⟨i.val - p, by omega⟩ :=
    (finSumFinEquiv.trans (finCongr hpq)).injective (by
      simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega)
  rw [basisOfCompl, Module.Basis.reindex_apply, heq]
  simp [Submodule.coe_prodEquivOfIsCompl']

/-- Structure classification of `varietyEn n`: every `c ∈ varietyEn n` is isomorphic to either a
nilpotent algebra `N_{n,r}` (`r ≤ n - 1`), or `E_k ⊕ ℂ^{n-k}` (`1 ≤ k ≤ n`), or
`I_k ⊕ ℂ^{n-k}` (`2 ≤ k ≤ n`). -/
theorem varietyEn_classification {n : ℕ} {c : AlgStruct ℂ n} (hc : c ∈ varietyEn n) :
    (∃ r : ℕ, r ≤ n - 1 ∧ Isomorphic c (nilpPadStruct n r)) ∨
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Isomorphic c (ePadStruct n k)) ∨
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ Isomorphic c (iPadStruct n k)) := by
  rw [mem_varietyEn_iff] at hc
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  have : FiniteDimensional ℂ c.Alg := Module.Finite.of_basis c.basis
  have hdimA : Module.finrank ℂ c.Alg = n := by
    rw [Module.finrank_eq_card_basis c.basis, Fintype.card_fin]
  by_cases h0 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 0
  · left; refine ⟨0, Nat.zero_le _, ?_⟩
    have hbot : NonAssocAlgebra.squareSubmodule ℂ c.Alg = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hczero : c = nilpPadStruct n 0 := by
      ext ⟨i, j, m⟩
      have hmul : c.basisElem i * c.basisElem j = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule _ _)
      rw [← basisElem_mul_val c i j m, hmul]
      change (0 : ℂ) = nilpPadStruct n 0 (i, j, m)
      simp only [nilpPadStruct_apply]
      split_ifs with h
      · omega
      · rfl
    rw [hczero]; exact Isomorphic.refl _
  · have h1 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 1 := by
      have := hc.2; omega
    obtain ⟨v, hv_nz, B, hSymm, hmul, _⟩ :=
      exists_symm_bilinForm_of_finrank_squareSubmodule_eq_one hc.1 h1
    have hnpos : 1 ≤ n := by
      by_contra hlt; have hn0 : n = 0 := by omega
      have : Subsingleton c.Alg := Module.finrank_zero_iff.mp (hdimA.trans hn0)
      exact hv_nz (Subsingleton.elim v 0)
    by_cases hvv : B v v ≠ 0
    · right; left
      let u : c.Alg := (B v v)⁻¹ • v
      have hu_nz : u ≠ 0 := smul_ne_zero (inv_ne_zero hvv) hv_nz
      let B' : LinearMap.BilinForm ℂ c.Alg := B v v • B
      have hB'_app : ∀ x y : c.Alg, B' x y = B v v * B x y := fun x y ↦ rfl
      have hB'_symm : B'.IsSymm := by
        rw [LinearMap.BilinForm.isSymm_def]; intro x y; rw [hB'_app, hB'_app, hSymm.eq x y]
      have hB'_mul : ∀ x y : c.Alg, x * y = B' x y • u := fun x y ↦ by
        rw [hB'_app, hmul, smul_smul]; congr 1; field_simp
      have hB'_uu : B' u u = 1 := by
        rw [hB'_app]; simp only [u, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
        field_simp
      let U : Submodule ℂ c.Alg := B'.orthogonal (ℂ ∙ u)
      have hcompl : IsCompl (ℂ ∙ u) U := by
        constructor
        · rw [Submodule.disjoint_def]; intro y hy1 hy2
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy1
          have h0 := hy2 u (Submodule.mem_span_singleton_self u)
          rw [LinearMap.BilinForm.smul_right, hB'_uu, mul_one] at h0; rw [h0, zero_smul]
        · rw [codisjoint_iff, eq_top_iff]; intro y _
          have hmem : y - B' u y • u ∈ U := fun z hz ↦ by
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
            simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sub_right,
              LinearMap.BilinForm.smul_right, hB'_uu, mul_one]
            ring
          rw [show y = B' u y • u + (y - B' u y • u) by abel]
          exact Submodule.add_mem_sup
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)) hmem
      have hdimU : Module.finrank ℂ U = n - 1 := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
        rw [hdimA, finrank_span_singleton hu_nz] at hadd; omega
      obtain ⟨r, hr, bU, hbU⟩ :=
        exists_diag_zero_one_basis hchar hdimU (B'.restrict U) (hB'_symm.restrict U)
      let bS : Module.Basis (Fin 1) ℂ (ℂ ∙ u) :=
        (Module.Basis.singleton (Fin 1) ℂ).map (LinearEquiv.toSpanNonzeroSingleton ℂ c.Alg u hu_nz)
      let f : Module.Basis (Fin n) ℂ c.Alg := basisOfCompl hcompl (by omega) bS bU
      have hf0 : f ⟨0, by omega⟩ = u := by
        rw [basisOfCompl_apply_lt hcompl (by omega) bS bU ⟨0, by omega⟩ (by simp)]; simp [bS]
      refine ⟨r + 1, by omega, by omega, isomorphic_of_basis_mul f fun i j ↦ ?_⟩
      rw [hB'_mul, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [ePadStruct_apply, and_true, hf0]; congr 1
        by_cases hi0 : i.val = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
          by_cases hj0 : j.val = 0
          · simp [hi', show j = ⟨0, by omega⟩ from Fin.ext hj0, hf0, hB'_uu]
          · have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (by rw [← h])
            rw [hi', hf0, basisOfCompl_apply_ge hcompl (by omega) bS bU j (by omega)]
            simp [h0j, (bU ⟨j.val - 1, by omega⟩).2 u (Submodule.mem_span_singleton_self u)]
        · by_cases hj0 : j.val = 0
          · have hi0' : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
            rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hf0,
              basisOfCompl_apply_ge hcompl (by omega) bS bU i (by omega), hB'_symm.eq]
            simp [hi0', (bU ⟨i.val - 1, by omega⟩).2 u (Submodule.mem_span_singleton_self u)]
          · rw [basisOfCompl_apply_ge hcompl (by omega) bS bU i (by omega),
              basisOfCompl_apply_ge hcompl (by omega) bS bU j (by omega)]
            change (B'.restrict U) (bU ⟨i.val - 1, by omega⟩) (bU ⟨j.val - 1, by omega⟩) = _
            have hiff : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ ∧
                i.val - 1 < r ↔ i = j ∧ i.val < r + 1 := by
              constructor <;> intro ⟨h1, h2⟩
              · have := congrArg Fin.val h1; dsimp at this; exact ⟨Fin.ext (by omega), by omega⟩
              · exact ⟨Fin.ext (by dsimp; omega), by omega⟩
            rw [hbU]; dsimp only; simp only [hiff]
      · intro m _ hm; simp [show m.val ≠ 0 from fun h ↦ hm (Fin.ext h)]
      · intro h0'; exact (h0' (Finset.mem_univ _)).elim
    · push Not at hvv
      by_cases hex : ∃ w : c.Alg, B v w ≠ 0
      · right; right
        obtain ⟨w₀, hw₀⟩ := hex
        let w₁ : c.Alg := (B v w₀)⁻¹ • w₀
        have hvw₁ : B v w₁ = 1 := by simp only [w₁, LinearMap.BilinForm.smul_right]; field_simp
        let w : c.Alg := w₁ - (B w₁ w₁ / 2) • v
        have hvw : B v w = 1 := by
          simp only [w, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_right, hvw₁, hvv,
            mul_zero, sub_zero]
        have hww : B w w = 0 := by
          simp only [w, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq w₁ v, hvw₁, hvv]
          ring
        let f₀ : c.Alg := (1 / 2 : ℂ) • v + w
        let f₁ : c.Alg := (-Complex.I / 2 : ℂ) • v + Complex.I • w
        have hf₀₁_v : f₀ + Complex.I • f₁ = v := by
          simp only [f₀, f₁, smul_add, smul_smul]
          have h1 : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
            have := Complex.I_mul_I; linear_combination -this / 2
          have h2 : (1 : ℂ) + Complex.I * Complex.I = 0 := by rw [Complex.I_mul_I]; ring
          calc (1 / 2 : ℂ) • v + w + ((Complex.I * (-Complex.I / 2)) • v +
                (Complex.I * Complex.I) • w)
              = ((1 / 2 : ℂ) + Complex.I * (-Complex.I / 2)) • v +
                ((1 : ℂ) + Complex.I * Complex.I) • w := by
                  rw [add_smul, add_smul, one_smul]; abel
            _ = v := by rw [h1, h2, one_smul, zero_smul, add_zero]
        have hBf₀₀ : B f₀ f₀ = 1 := by
          simp only [f₀, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq w v, hvv, hvw,
            hww]; ring
        have hBf₁₁ : B f₁ f₁ = 1 := by
          simp only [f₁, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq w v, hvv, hvw,
            hww]
          have := Complex.I_mul_I; linear_combination -this
        have hBf₀₁ : B f₀ f₁ = 0 := by
          simp only [f₀, f₁, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hSymm.eq w v, hvv, hvw,
            hww]; ring
        let pair : Fin 2 → c.Alg := ![f₀, f₁]
        have hpair_ortho : ∀ a b : Fin 2, B (pair a) (pair b) = if a = b then 1 else 0 :=
          fun a b ↦ by
          fin_cases a <;> fin_cases b <;> simp [pair, hBf₀₀, hBf₁₁, hBf₀₁, hSymm.eq f₁ f₀]
        have hpair_li : LinearIndependent ℂ pair := by
          rw [Fintype.linearIndependent_iff]; intro g hg a
          have h0 : B (pair a) (∑ b : Fin 2, g b • pair b) = 0 := by
            rw [hg, LinearMap.BilinForm.zero_right]
          simp only [map_sum, LinearMap.BilinForm.smul_right, hpair_ortho] at h0
          simpa using h0
        let P : Submodule ℂ c.Alg := Submodule.span ℂ (Set.range pair)
        let bP : Module.Basis (Fin 2) ℂ P := Module.Basis.span hpair_li
        have hdimP : Module.finrank ℂ P = 2 := by
          rw [Module.finrank_eq_card_basis bP, Fintype.card_fin]
        have hn2 : 2 ≤ n := by
          calc 2 = Module.finrank ℂ P := hdimP.symm
            _ ≤ Module.finrank ℂ c.Alg := Submodule.finrank_le P
            _ = n := hdimA
        let U : Submodule ℂ c.Alg := B.orthogonal P
        have hcompl : IsCompl P U := by
          constructor
          · rw [Submodule.disjoint_def]; intro y hyP hyU
            let y' : P := ⟨y, hyP⟩
            have hy_eq : y = bP.repr y' 0 • f₀ + bP.repr y' 1 • f₁ := by
              have h := congrArg Subtype.val (bP.sum_repr y')
              rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h
              simpa [bP, P, Module.Basis.coe_span_apply, pair] using h.symm
            have h0 : B f₀ y = 0 := hyU f₀ (Submodule.subset_span ⟨0, rfl⟩)
            have h1 : B f₁ y = 0 := hyU f₁ (Submodule.subset_span ⟨1, rfl⟩)
            rw [hy_eq, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right,
              LinearMap.BilinForm.smul_right, hBf₀₀, hBf₀₁, mul_one, mul_zero, add_zero] at h0
            rw [hy_eq, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right,
              LinearMap.BilinForm.smul_right, hSymm.eq f₁ f₀, hBf₀₁, hBf₁₁, mul_zero, mul_one,
              zero_add] at h1
            rw [hy_eq, h0, h1, zero_smul, zero_smul, add_zero]
          · rw [codisjoint_iff, eq_top_iff]; intro y _
            let p : c.Alg := B f₀ y • f₀ + B f₁ y • f₁
            have hpP : p ∈ P := Submodule.add_mem P
              (Submodule.smul_mem P _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem P _ (Submodule.subset_span ⟨1, rfl⟩))
            have hmemU : y - p ∈ U := fun z hz ↦ by
              let z' : P := ⟨z, hz⟩
              have hz_eq : z = bP.repr z' 0 • f₀ + bP.repr z' 1 • f₁ := by
                have h := congrArg Subtype.val (bP.sum_repr z')
                rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
                  Submodule.coe_smul] at h
                simpa [bP, P, Module.Basis.coe_span_apply, pair] using h.symm
              rw [hz_eq]
              simp only [p, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
                LinearMap.BilinForm.sub_right, LinearMap.BilinForm.add_right,
                LinearMap.BilinForm.smul_right, hBf₀₀, hBf₁₁, hBf₀₁, hSymm.eq f₁ f₀]; ring
            rw [show y = p + (y - p) by abel]
            exact Submodule.add_mem_sup hpP hmemU
        have hdimU : Module.finrank ℂ U = n - 2 := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
          rw [hdimA, hdimP] at hadd; omega
        obtain ⟨r, hr, bU, hbU⟩ :=
          exists_diag_zero_one_basis hchar hdimU (B.restrict U) (hSymm.restrict U)
        let f : Module.Basis (Fin n) ℂ c.Alg := basisOfCompl hcompl (by omega) bP bU
        have hf0 : f ⟨0, by omega⟩ = f₀ := by
          rw [basisOfCompl_apply_lt hcompl (by omega) bP bU ⟨0, by omega⟩ (by simp)]
          simp [bP, P, pair]
        have hf1 : f ⟨1, by omega⟩ = f₁ := by
          rw [basisOfCompl_apply_lt hcompl (by omega) bP bU ⟨1, by omega⟩ (by simp)]
          simp [bP, P, pair]
        refine ⟨r + 2, by omega, by omega, isomorphic_of_basis_mul f fun i j ↦ ?_⟩
        rw [hmul, ← hf₀₁_v, ← hf0, ← hf1, sum_fin_two_of_eq_zero hn2 _ (fun m hm0 hm1 ↦ by
          simp [iPadStruct_apply, hm0, hm1])]
        have hsum2 : iPadStruct n (r + 2) (i, j, ⟨0, by omega⟩) • f ⟨0, by omega⟩ +
            iPadStruct n (r + 2) (i, j, ⟨1, by omega⟩) • f ⟨1, by omega⟩ =
            (if i = j ∧ i.val < r + 2 then (1 : ℂ) else 0) •
              (f ⟨0, by omega⟩ + Complex.I • f ⟨1, by omega⟩) := by
          by_cases hcond : i = j ∧ i.val < r + 2 <;> simp [iPadStruct_apply, hcond]
        rw [hsum2]; congr 1
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
        · rw [basisOfCompl_apply_lt hcompl (by omega) bP bU i hi,
            basisOfCompl_apply_lt hcompl (by omega) bP bU j hj]
          simp only [bP, P, Module.Basis.coe_span_apply, hpair_ortho]
          have hiff : (⟨i.val, hi⟩ : Fin 2) = ⟨j.val, hj⟩ ↔ i = j ∧ i.val < r + 2 :=
            ⟨fun h ↦ ⟨Fin.ext (by have := congrArg Fin.val h; exact this), by omega⟩,
             fun ⟨h, _⟩ ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩
          simp only [hiff]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          rw [basisOfCompl_apply_lt hcompl (by omega) bP bU i hi,
            basisOfCompl_apply_ge hcompl (by omega) bP bU j (by omega)]
          simp [hij, (bU ⟨j.val - 2, by omega⟩).2 (bP ⟨i.val, hi⟩) (bP ⟨i.val, hi⟩).2]
        · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
          rw [basisOfCompl_apply_ge hcompl (by omega) bP bU i (by omega),
            basisOfCompl_apply_lt hcompl (by omega) bP bU j hj, hSymm.eq]
          simp [hij, (bU ⟨i.val - 2, by omega⟩).2 (bP ⟨j.val, hj⟩) (bP ⟨j.val, hj⟩).2]
        · rw [basisOfCompl_apply_ge hcompl (by omega) bP bU i (by omega),
            basisOfCompl_apply_ge hcompl (by omega) bP bU j (by omega)]
          change (B.restrict U) (bU ⟨i.val - 2, by omega⟩) (bU ⟨j.val - 2, by omega⟩) = _
          have hiff : (⟨i.val - 2, by omega⟩ : Fin (n - 2)) = ⟨j.val - 2, by omega⟩ ∧
              i.val - 2 < r ↔ i = j ∧ i.val < r + 2 := by
            constructor <;> intro ⟨h1, h2⟩
            · have := congrArg Fin.val h1; dsimp at this; exact ⟨Fin.ext (by omega), by omega⟩
            · exact ⟨Fin.ext (by dsimp; omega), by omega⟩
          rw [hbU]; dsimp only; simp only [hiff]
      · left; push Not at hex
        obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl (ℂ ∙ v)
        have hdimU : Module.finrank ℂ U = n - 1 := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
          rw [hdimA, finrank_span_singleton hv_nz] at hadd; omega
        obtain ⟨r, hr, bU, hbU⟩ :=
          exists_diag_zero_one_basis hchar hdimU (B.restrict U) (hSymm.restrict U)
        let bS : Module.Basis (Fin 1) ℂ (ℂ ∙ v) :=
          (Module.Basis.singleton (Fin 1) ℂ).map
            (LinearEquiv.toSpanNonzeroSingleton ℂ c.Alg v hv_nz)
        let f : Module.Basis (Fin n) ℂ c.Alg := basisOfCompl hcompl (by omega) bS bU
        have hf0 : f ⟨0, by omega⟩ = v := by
          rw [basisOfCompl_apply_lt hcompl (by omega) bS bU ⟨0, by omega⟩ (by simp)]; simp [bS]
        refine ⟨r, hr, isomorphic_of_basis_mul f fun i j ↦ ?_⟩
        rw [hmul, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp only [nilpPadStruct_apply, and_true, hf0]; congr 1
          by_cases hi0 : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hf0, hex]; simp
          · by_cases hj0 : j.val = 0
            · have hi0' : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
              rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hf0, hSymm.eq, hex]; simp [hi0']
            · rw [basisOfCompl_apply_ge hcompl (by omega) bS bU i (by omega),
                basisOfCompl_apply_ge hcompl (by omega) bS bU j (by omega)]
              change (B.restrict U) (bU ⟨i.val - 1, by omega⟩) (bU ⟨j.val - 1, by omega⟩) = _
              have hiff : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ ∧
                  i.val - 1 < r ↔ i = j ∧ 0 < i.val ∧ i.val ≤ r := by
                constructor <;> intro h
                · rcases h with ⟨h1, h2⟩
                  have := congrArg Fin.val h1; dsimp at this
                  exact ⟨Fin.ext (by omega), by omega, by omega⟩
                · rcases h with ⟨h1, _, h3⟩
                  exact ⟨Fin.ext (by dsimp; omega), by omega⟩
              rw [hbU]; dsimp only; simp only [hiff]
        · intro m _ hm; simp [show m.val ≠ 0 from fun h ↦ hm (Fin.ext h)]
        · intro h0'; exact (h0' (Finset.mem_univ _)).elim

end Classification

/-! ### 3. Characterization of nilpotent algebras in `E^n` -/

section Nilpotency

/-- Any algebra satisfying `(x * y) * z = 0` and `z * (x * y) = 0` has `A^3 = ⊥`. -/
theorem lowerPower_three_eq_bot_of_triple_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (h3 : ∀ x y z : A, (x * y) * z = 0 ∧ z * (x * y) = 0) :
    NonAssocAlgebra.lowerPower ℂ A 3 = ⊥ := by
  have hann : ∀ u ∈ NonAssocAlgebra.squareSubmodule ℂ A, ∀ z : A, u * z = 0 ∧ z * u = 0 := by
    intro u hu
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hu
    refine Submodule.span_induction ?_ (fun z ↦ by simp)
      (fun a b _ _ ha hb z ↦ by
        simp [add_mul, mul_add, (ha z).1, (hb z).1, (ha z).2, (hb z).2])
      (fun s a _ ha z ↦ by
        simp [smul_mul_assoc, mul_smul_comm, (ha z).1, (ha z).2]) hu
    rintro _ ⟨x, _, y, _, rfl⟩ z; exact h3 x y z
  rw [NonAssocAlgebra.lowerPower_eq_iSup ℂ A (by omega), iSup_eq_bot]; intro i
  rw [iSup_eq_bot]; intro hi
  have hi_mem : i = 1 ∨ i = 2 := by have := Finset.mem_Ico.mp hi; omega
  rcases hi_mem with rfl | rfl
  · rw [show (3 - 1 : ℕ) = 2 by rfl, NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_two,
      eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro z _ u hu; exact (Submodule.mem_bot ℂ).mpr (hann u hu z).2
  · rw [show (3 - 2 : ℕ) = 1 by rfl, NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_two,
      eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu z _; exact (Submodule.mem_bot ℂ).mpr (hann u hu z).1

/-- Every `nilpPadStruct n r` satisfies `(x * y) * z = 0` and `z * (x * y) = 0`. -/
theorem nilpPadStruct_triple_zero (n r : ℕ) (x y z : (nilpPadStruct n r).Alg) :
    (x * y) * z = 0 ∧ z * (x * y) = 0 := by
  have hsq : ∀ k : Fin n, k.val ≠ 0 → (x * y).val k = 0 := fun k hk ↦ by
    change ∑ a, ∑ b, x.val a * y.val b * nilpPadStruct n r (a, b, k) = 0
    simp [nilpPadStruct_apply, hk]
  refine ⟨?_, ?_⟩
  · ext k
    change ∑ a, ∑ b, (x * y).val a * z.val b * nilpPadStruct n r (a, b, k) = 0
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : a.val = 0
    · simp [nilpPadStruct_apply, ha]
    · rw [hsq a ha, zero_mul, zero_mul]
  · ext k
    change ∑ a, ∑ b, z.val a * (x * y).val b * nilpPadStruct n r (a, b, k) = 0
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b.val = 0
    · by_cases hab : a = b
      · subst hab; simp [nilpPadStruct_apply, hb]
      · simp [nilpPadStruct_apply, hab]
    · rw [hsq b hb, mul_zero, zero_mul]

/-- Each model `nilpPadStruct n r` is nilpotent (`A^3 = ⊥`). -/
theorem isNilpotent_nilpPadStruct (n r : ℕ) :
    NonAssocAlgebra.IsNilpotent ℂ (nilpPadStruct n r).Alg :=
  (NonAssocAlgebra.isNilpotent_iff ℂ (nilpPadStruct n r).Alg).mpr
    ⟨3, by omega, lowerPower_three_eq_bot_of_triple_zero (nilpPadStruct_triple_zero n r)⟩

private theorem not_isNilpotent_of_fixed_mul {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    {v a : A} (hv : v ≠ 0) (hmul : v * a = v) :
    ¬ NonAssocAlgebra.IsNilpotent ℂ A := by
  have hmem : ∀ m ≥ 1, v ∈ NonAssocAlgebra.lowerPower ℂ A m := by
    intro m hm
    induction m with
    | zero => omega
    | succ d ih =>
      by_cases hd : d = 0
      · subst hd; rw [NonAssocAlgebra.lowerPower_one]; trivial
      · rw [← hmul]
        exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega)
          (ih (by omega)) (by rw [NonAssocAlgebra.lowerPower_one]; trivial)
  intro hnilp
  obtain ⟨m, hm, hbot⟩ := (NonAssocAlgebra.isNilpotent_iff ℂ A).mp hnilp
  exact hv ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem m hm))

private theorem not_isNilpotent_ePadStruct {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ¬ NonAssocAlgebra.IsNilpotent ℂ (ePadStruct n k).Alg := by
  let e0 : (ePadStruct n k).Alg := (ePadStruct n k).basisElem ⟨0, by omega⟩
  refine not_isNilpotent_of_fixed_mul (v := e0) (a := e0) (fun h0 ↦ ?_) ?_
  · have h1 := congrArg (fun z : (ePadStruct n k).Alg ↦ z.val ⟨0, by omega⟩) h0
    simp [e0] at h1
  · ext m
    rw [basisElem_mul_val, ePadStruct_apply, AlgStruct.basisElem_val, Pi.single_apply]
    by_cases hm : m.val = 0
    · simp [show m = ⟨0, by omega⟩ from Fin.ext hm, show (0 : ℕ) < k by omega]
    · simp [hm, show m ≠ ⟨0, by omega⟩ from fun h ↦ hm (congrArg Fin.val h)]

private theorem not_isNilpotent_iPadStruct {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ¬ NonAssocAlgebra.IsNilpotent ℂ (iPadStruct n k).Alg := by
  let e0 : (iPadStruct n k).Alg := (iPadStruct n k).basisElem ⟨0, by omega⟩
  let e1 : (iPadStruct n k).Alg := (iPadStruct n k).basisElem ⟨1, by omega⟩
  let v : (iPadStruct n k).Alg := e0 + Complex.I • e1
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  refine not_isNilpotent_of_fixed_mul (v := v) (a := e0) (fun h0 ↦ ?_) ?_
  · have h1 := congrArg (fun z : (iPadStruct n k).Alg ↦ z.val ⟨0, by omega⟩) h0
    simp [v, e0, e1, h01] at h1
  · ext m
    have hmul0 : (e0 * e0).val m = if m.val = 0 then 1 else if m.val = 1 then Complex.I else 0 := by
      rw [basisElem_mul_val, iPadStruct_apply]; simp [show (0 : ℕ) < k by omega]
    have hmul1 : (e1 * e0).val m = 0 := by
      rw [basisElem_mul_val, iPadStruct_apply]; simp [h01.symm]
    change ((e0 + Complex.I • e1) * e0).val m = (e0 + Complex.I • e1).val m
    rw [add_mul, smul_mul_assoc]
    change (e0 * e0).val m + Complex.I * (e1 * e0).val m =
      Pi.single (M := fun _ ↦ ℂ) ⟨0, by omega⟩ 1 m +
        Complex.I * Pi.single (M := fun _ ↦ ℂ) ⟨1, by omega⟩ 1 m
    rw [hmul0, hmul1, mul_zero, add_zero, Pi.single_apply, Pi.single_apply]
    by_cases hm0 : m.val = 0
    · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
      simp [hm, h01]
    · by_cases hm1 : m.val = 1
      · have hm : m = ⟨1, by omega⟩ := Fin.ext hm1
        simp [hm, h01.symm]
      · simp [hm0, hm1, show m ≠ ⟨0, by omega⟩ from fun h ↦ hm0 (congrArg Fin.val h),
          show m ≠ ⟨1, by omega⟩ from fun h ↦ hm1 (congrArg Fin.val h)]

/-- Characterization of nilpotent algebras in `varietyEn n`: `c ∈ varietyEn n` is nilpotent if and
only if `c` is isomorphic to `nilpPadStruct n r` for some `r ≤ n - 1`. -/
theorem varietyEn_isNilpotent_iff {n : ℕ} {c : AlgStruct ℂ n} (hc : c ∈ varietyEn n) :
    NonAssocAlgebra.IsNilpotent ℂ c.Alg ↔
      ∃ r : ℕ, r ≤ n - 1 ∧ Isomorphic c (nilpPadStruct n r) := by
  constructor
  · intro hnilp
    rcases varietyEn_classification hc with hN | ⟨k, hk1, hkn, hiso⟩ | ⟨k, hk2, hkn, hiso⟩
    · exact hN
    · obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
      exact ((not_isNilpotent_ePadStruct hk1 hkn)
        ((NonAssocAlgebra.isNilpotent_congr e).mp hnilp)).elim
    · obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
      exact ((not_isNilpotent_iPadStruct hk2 hkn)
        ((NonAssocAlgebra.isNilpotent_congr e).mp hnilp)).elim
  · rintro ⟨r, _, hiso⟩
    obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
    exact (NonAssocAlgebra.isNilpotent_congr e).mpr (isNilpotent_nilpPadStruct n r)

end Nilpotency

end Papers.arxiv_2303_00862
