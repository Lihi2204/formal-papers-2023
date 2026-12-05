module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.Tensor.Power
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Multi-Factor Littlewood–Richardson Coefficients and First-Part Bounds

This module formalizes under standard Lean axioms the compositions, consecutive-block Young
subgroups, multi-factor Littlewood–Richardson coefficients, and first-part / length bounds from
Section 2 of `arXiv:2301.07580v1`:

## Main declarations

- **Compositions and consecutive-block Young subgroups**:
  `compositions`, `compBlockEquiv`, `compPermHom`, `compPermHom_injective`, `compPermSubgroup`,
  `compPermMulEquiv`, `natCard_compPermSubgroup`, `compPermHom_cons`.
- **Multi-factor Littlewood–Richardson coefficients**:
  `compSpechtRep`, `compSubgroupSpechtRep`, `multiLR`,
  `spechtCharacter_mem_irreducibleConstituents_indFDRep_iff`,
  `character_res_compPermHom_spechtModuleℂ`, `multiLR_zero`, `multiLR_one`, `multiLR_two`,
  `multiLR_cons`, `multiLR_cast`, `multiLR_perm`, `littlewoodRichardsonCoeff_comm`,
  `littlewoodRichardsonCoeff_conj`, `multiLR_conj`.
- **First-part and length bounds (Lemma 2.1)**:
  `rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero`,
  `rowLen_zero_le_sum_of_multiLR_ne_zero`, `colLen_zero_le_sum_of_multiLR_ne_zero`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07580v1`):

- §2 (lines 145–149) and §2.2 (lines 184–201): compositions
  $\mathcal{C}(n)$, Young subgroups $\mathfrak{S}_{(n_1,\dots,n_k)}$,
  $\mathcal{LR}(\lambda; \mu_1, \dots, \mu_k)$, and Lemma 2.1
  ($\lambda_1 \le \sum_{j=1}^k (\mu_j)_1$).
-/

@[expose] public section

open CategoryTheory Finset MvPolynomial YoungDiagram
open scoped BigOperators TensorProduct

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Compositions, Consecutive-Block Young Subgroups, and Multi-Factor LR -/

/-- The set $\mathcal{C}(n)$ of compositions of $n \in \mathbb{N}$, represented as finite lists of
natural numbers summing to $n$. -/
def compositions (n : ℕ) : Set (List ℕ) :=
  {L | L.sum = n}

/-- Defining equation for `compositions`. -/
theorem compositions_def (n : ℕ) : compositions n = {L | L.sum = n} :=
  rfl

/-- A list of natural numbers belongs to `compositions n` if and only if its entries sum to $n$. -/
@[simp, grind =]
theorem mem_compositions_iff {n : ℕ} {L : List ℕ} :
    L ∈ compositions n ↔ L.sum = n :=
  Iff.rfl

/-- A tuple $\alpha : \mathrm{Fin}\, k \to \mathbb{N}$ defines a list in `compositions n` via
`List.ofFn` if and only if $\sum_i \alpha(i) = n$. -/
@[grind =]
theorem ofFn_mem_compositions_iff {k n : ℕ} {α : Fin k → ℕ} :
    List.ofFn α ∈ compositions n ↔ ∑ i, α i = n := by
  rw [mem_compositions_iff, Fin.sum_ofFn]

/-- Canonical consecutive-block bijection $(\Sigma_{i : \mathrm{Fin}\, k}\, \mathrm{Fin}(\alpha_i))
\simeq \mathrm{Fin}\, n$ associated to a tuple $\alpha : \mathrm{Fin}\, k \to \mathbb{N}$ with
$\sum_i \alpha_i = n$. -/
def compBlockEquiv {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    (Σ i : Fin k, Fin (α i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hα)

/-- Defining equation for `compBlockEquiv`. -/
theorem compBlockEquiv_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    compBlockEquiv α hα = finSigmaFinEquiv.trans (finCongr hα) :=
  rfl

/-- Underlying natural-number index of `compBlockEquiv α hα ⟨i, j⟩`. -/
@[simp, grind =]
theorem val_compBlockEquiv_apply {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (p : Σ i : Fin k, Fin (α i)) :
    ((compBlockEquiv α hα p : Fin n) : ℕ) =
      ∑ r : Fin p.1, α (Fin.castLE p.1.2.le r) + p.2 := by
  simp [compBlockEquiv_def]

/-- Blockwise permutation embedding $(\prod_{i : \mathrm{Fin}\, k} \mathfrak{S}_{\alpha_i}) \to
\mathfrak{S}_n$ acting on consecutive intervals via `compBlockEquiv`. -/
def compPermHom {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    (∀ i : Fin k, Equiv.Perm (Fin (α i))) →* Equiv.Perm (Fin n) :=
  (compBlockEquiv α hα).permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sigmaCongrRightHom fun i : Fin k ↦ Fin (α i))

/-- Defining equation for `compPermHom`. -/
theorem compPermHom_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    compPermHom α hα =
      (compBlockEquiv α hα).permCongrHom.toMonoidHom.comp
        (Equiv.Perm.sigmaCongrRightHom fun i : Fin k ↦ Fin (α i)) :=
  rfl

/-- `compPermHom α hα g` permutes the $i$-th block according to $g(i)$. -/
@[simp, grind =]
theorem compPermHom_apply_compBlockEquiv {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (g : ∀ i : Fin k, Equiv.Perm (Fin (α i))) (i : Fin k) (j : Fin (α i)) :
    compPermHom α hα g (compBlockEquiv α hα ⟨i, j⟩) = compBlockEquiv α hα ⟨i, g i j⟩ := by
  simp [compPermHom_def]

/-- The consecutive-block Young subgroup homomorphism `compPermHom α hα` is injective. -/
theorem compPermHom_injective {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    Function.Injective (compPermHom α hα) :=
  (compBlockEquiv α hα).permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

/-- The consecutive-block Young subgroup $\mathfrak{S}_{(\alpha_1,\dots,\alpha_k)} \le
\mathfrak{S}_n$, defined as the range of `compPermHom α hα`. -/
def compPermSubgroup {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (compPermHom α hα).range

/-- Defining equation for `compPermSubgroup`. -/
theorem compPermSubgroup_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    compPermSubgroup α hα = (compPermHom α hα).range :=
  rfl

/-- Membership in `compPermSubgroup α hα` via `compPermHom`. -/
@[simp, grind =]
theorem mem_compPermSubgroup_iff {k n : ℕ} {α : Fin k → ℕ} {hα : ∑ i, α i = n}
    {π : Equiv.Perm (Fin n)} :
    π ∈ compPermSubgroup α hα ↔
      ∃ g : ∀ i : Fin k, Equiv.Perm (Fin (α i)), compPermHom α hα g = π :=
  Iff.rfl

/-- Canonical multiplicative isomorphism $(\prod_{i : \mathrm{Fin}\, k} \mathfrak{S}_{\alpha_i})
\simeq^* \mathfrak{S}_{(\alpha_1,\dots,\alpha_k)}$ onto `compPermSubgroup α hα`. -/
noncomputable def compPermMulEquiv {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    (∀ i : Fin k, Equiv.Perm (Fin (α i))) ≃* compPermSubgroup α hα :=
  MonoidHom.ofInjective (compPermHom_injective α hα)

/-- Defining equation for `compPermMulEquiv`. -/
theorem compPermMulEquiv_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    compPermMulEquiv α hα = MonoidHom.ofInjective (compPermHom_injective α hα) :=
  rfl

/-- Coercing `compPermMulEquiv α hα g` to `Equiv.Perm (Fin n)` yields `compPermHom α hα g`. -/
@[simp, grind =]
theorem coe_compPermMulEquiv_apply {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (g : ∀ i : Fin k, Equiv.Perm (Fin (α i))) :
    (compPermMulEquiv α hα g : Equiv.Perm (Fin n)) = compPermHom α hα g :=
  rfl

/-- Applying `(compPermMulEquiv α hα).symm` to `⟨compPermHom α hα g, h⟩` recovers `g`. -/
@[simp, grind =]
theorem compPermMulEquiv_symm_compPermHom {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (g : ∀ i : Fin k, Equiv.Perm (Fin (α i)))
    (h : compPermHom α hα g ∈ compPermSubgroup α hα) :
    (compPermMulEquiv α hα).symm ⟨compPermHom α hα g, h⟩ = g := by
  rw [MulEquiv.symm_apply_eq]
  rfl

/-- The cardinality of `compPermSubgroup α hα` is $\prod_{i : \mathrm{Fin}\, k} (\alpha_i)!$. -/
theorem natCard_compPermSubgroup {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) :
    Nat.card (compPermSubgroup α hα) = ∏ i : Fin k, (α i).factorial := by
  rw [← Nat.card_congr (compPermMulEquiv α hα).toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.card_perm, Nat.card_fin]

private theorem compBlockEquiv_zero_left {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (hab : α 0 + ∑ j : Fin k, α j.succ = n) (x : Fin (α 0)) :
    compBlockEquiv α hα ⟨0, x⟩ = finCongr hab (Fin.castAdd (∑ j : Fin k, α j.succ) x) := by
  ext
  simp [compBlockEquiv_def]

private theorem compBlockEquiv_succ_left {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (hab : α 0 + ∑ j : Fin k, α j.succ = n) (j : Fin k) (x : Fin (α j.succ)) :
    compBlockEquiv α hα ⟨j.succ, x⟩ =
      finCongr hab (Fin.natAdd (α 0)
        (compBlockEquiv (fun s : Fin k ↦ α s.succ) rfl ⟨j, x⟩)) := by
  ext
  simp only [val_compBlockEquiv_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.castLE_zero]
  have hcast : ∀ r : Fin j.val,
      Fin.castLE (Nat.succ_le_succ j.2.le) r.succ = (Fin.castLE j.2.le r).succ := fun _ ↦ rfl
  simp_rw [hcast]
  omega

/-- Splitting the first block of `compPermHom` on `Fin (k + 1)` expresses `compPermHom α hα g` via
`Equiv.Perm.finSumPerm` of `g 0` and the tail block permutation. -/
theorem compPermHom_cons {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (g : ∀ i : Fin (k + 1), Equiv.Perm (Fin (α i))) :
    compPermHom α hα g =
      (finCongr ((Fin.sum_univ_succ α).symm.trans hα)).permCongr
        (Equiv.Perm.finSumPerm (g 0)
          (compPermHom (fun j : Fin k ↦ α j.succ) rfl (fun j : Fin k ↦ g j.succ))) := by
  set hab := (Fin.sum_univ_succ α).symm.trans hα
  apply Equiv.ext
  intro y
  obtain ⟨⟨i, x⟩, rfl⟩ := (compBlockEquiv α hα).surjective y
  cases i using Fin.cases with
  | zero =>
    rw [compPermHom_apply_compBlockEquiv, compBlockEquiv_zero_left α hα hab,
      compBlockEquiv_zero_left α hα hab, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.finSumPerm_apply_castAdd]
  | succ j =>
    rw [compPermHom_apply_compBlockEquiv, compBlockEquiv_succ_left α hα hab,
      compBlockEquiv_succ_left α hα hab, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.finSumPerm_apply_natAdd, compPermHom_apply_compBlockEquiv]

/-- The external $k$-fold complex Specht representation
$\bigboxtimes_{i=1}^k S_{\mathbb{C}}^{\mu_i}$ of
$\prod_{i : \mathrm{Fin}\, k} \mathfrak{S}_{\alpha_i}$. -/
noncomputable def compSpechtRep {k : ℕ} {α : Fin k → ℕ}
    (mu : ∀ i : Fin k, (α i).Partition) :
    FDRep ℂ (∀ i : Fin k, Equiv.Perm (Fin (α i))) :=
  FDRep.of (Representation.piTensorProduct fun i : Fin k ↦
    (TauCeti.spechtModuleℂ (mu i)).ρ.comp
      (Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Fin (α j))) i))

/-- Defining equation for `compSpechtRep`. -/
theorem compSpechtRep_def {k : ℕ} {α : Fin k → ℕ} (mu : ∀ i : Fin k, (α i).Partition) :
    compSpechtRep mu =
      FDRep.of (Representation.piTensorProduct fun i : Fin k ↦
        (TauCeti.spechtModuleℂ (mu i)).ρ.comp
          (Pi.evalMonoidHom (fun j ↦ Equiv.Perm (Fin (α j))) i)) :=
  rfl

/-- The character of `compSpechtRep mu` at $g = (g_1, \dots, g_k)$ equals $\prod_i
\chi^{\mu_i}(g_i)$. -/
@[simp, grind =]
theorem character_compSpechtRep {k : ℕ} {α : Fin k → ℕ}
    (mu : ∀ i : Fin k, (α i).Partition) (g : ∀ i : Fin k, Equiv.Perm (Fin (α i))) :
    (compSpechtRep mu).character g =
      ∏ i : Fin k, (TauCeti.spechtModuleℂ (mu i)).character (g i) := by
  rw [compSpechtRep_def, FDRep.character_of, Representation.char_piTensorProduct]
  exact Finset.prod_congr rfl fun i _ ↦ rfl

/-- The external $k$-fold complex Specht representation transported to the consecutive-block Young
subgroup `compPermSubgroup α hα` along `(compPermMulEquiv α hα).symm`. -/
noncomputable def compSubgroupSpechtRep {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (mu : ∀ i : Fin k, (α i).Partition) :
    FDRep ℂ (compPermSubgroup α hα) :=
  (Action.res (FGModuleCat ℂ) (compPermMulEquiv α hα).symm.toMonoidHom).obj (compSpechtRep mu)

/-- Defining equation for `compSubgroupSpechtRep`. -/
theorem compSubgroupSpechtRep_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (mu : ∀ i : Fin k, (α i).Partition) :
    compSubgroupSpechtRep α hα mu =
      (Action.res (FGModuleCat ℂ) (compPermMulEquiv α hα).symm.toMonoidHom).obj
        (compSpechtRep mu) :=
  rfl

/-- Character evaluation of `compSubgroupSpechtRep` on elements of `compPermSubgroup α hα`. -/
@[simp, grind =]
theorem character_compSubgroupSpechtRep {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (mu : ∀ i : Fin k, (α i).Partition) (x : compPermSubgroup α hα) :
    (compSubgroupSpechtRep α hα mu).character x =
      ∏ i : Fin k, (TauCeti.spechtModuleℂ (mu i)).character
        ((compPermMulEquiv α hα).symm x i) := by
  change (compSpechtRep mu).character ((compPermMulEquiv α hα).symm x) = _
  exact character_compSpechtRep mu _

/-- The multi-factor Littlewood–Richardson coefficient $\mathcal{LR}(\lambda; \mu_1, \dots, \mu_k)$,
defined as the multiplicity of $S_{\mathbb{C}}^\lambda$ in the representation induced from
$\bigboxtimes_{i=1}^k S_{\mathbb{C}}^{\mu_i}$ on `compPermSubgroup α hα` to $\mathfrak{S}_n$. -/
noncomputable def multiLR {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) : ℕ :=
  Module.finrank ℂ
    (TauCeti.spechtModuleℂ lam ⟶ TauCeti.indFDRep (compSubgroupSpechtRep α hα mu))

/-- Defining equation for `multiLR`. -/
theorem multiLR_def {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR α hα lam mu =
      Module.finrank ℂ
        (TauCeti.spechtModuleℂ lam ⟶ TauCeti.indFDRep (compSubgroupSpechtRep α hα mu)) :=
  rfl

/-- An irreducible Specht character $\chi^\lambda$ is an irreducible constituent of the induced
character $(\chi^{\mu_1} \times \cdots \times \chi^{\mu_k}) \uparrow_Y^{\mathfrak{S}_n}$ if and only
if `0 < multiLR α hα lam mu`. -/
theorem spechtCharacter_mem_irreducibleConstituents_indFDRep_iff {k n : ℕ}
    (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    (TauCeti.spechtModuleℂ lam).character ∈
        TauCeti.irreducibleConstituents ℂ
          (TauCeti.indFDRep (compSubgroupSpechtRep α hα mu)).character ↔
      0 < multiLR α hα lam mu := by
  rw [multiLR_def, TauCeti.mem_irreducibleConstituents_character_of_simple_iff]

private noncomputable instance instInvertibleNatCardFiniteGroup {G : Type*} [Group G] [Fintype G] :
    Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- Orthonormality of the external $k$-fold Specht characters on
$\prod_{i : \mathrm{Fin}\, k} \mathfrak{S}_{\alpha_i}$. -/
theorem characterPairing_compSpechtRep {k : ℕ} {α : Fin k → ℕ} [DecidableEq (∀ i, (α i).Partition)]
    (mu nu : ∀ i : Fin k, (α i).Partition) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (compSpechtRep mu))
        (TauCeti.ClassFunction.ofFDRep (compSpechtRep nu)) =
      if mu = nu then 1 else 0 := by
  classical
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep, Nat.card_pi, Nat.cast_prod,
    ← Finset.prod_inv_distrib]
  have hterm : ∀ g : (∀ i : Fin k, Equiv.Perm (Fin (α i))),
      (compSpechtRep mu).character g * (compSpechtRep nu).character g⁻¹ =
        ∏ i : Fin k, (TauCeti.spechtModuleℂ (mu i)).character (g i) *
          (TauCeti.spechtModuleℂ (nu i)).character (g i)⁻¹ := fun g ↦ by
    rw [character_compSpechtRep, character_compSpechtRep, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (x : Equiv.Perm (Fin (α i))) ↦
    (TauCeti.spechtModuleℂ (mu i)).character x *
      (TauCeti.spechtModuleℂ (nu i)).character x⁻¹),
    ← Finset.prod_mul_distrib]
  have hfac : ∀ i : Fin k,
      (Nat.card (Equiv.Perm (Fin (α i))) : ℂ)⁻¹ *
        ∑ x : Equiv.Perm (Fin (α i)),
          (TauCeti.spechtModuleℂ (mu i)).character x *
            (TauCeti.spechtModuleℂ (nu i)).character x⁻¹ =
        if mu i = nu i then 1 else 0 := fun i ↦ by
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep,
      TauCeti.ClassFunction.characterPairing_ofFDRep_orthonormal]
    simp [TauCeti.spechtModuleℂ_iso_iff]
  simp_rw [hfac]
  by_cases h : mu = nu
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, mu i ≠ nu i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every $k$-fold external Specht representation `compSpechtRep mu` is simple. -/
instance instSimpleCompSpechtRep {k : ℕ} {α : Fin k → ℕ}
    (mu : ∀ i : Fin k, (α i).Partition) : Simple (compSpechtRep mu) := by
  classical
  rw [FDRep.simple_iff_char_is_norm_one]
  have h := characterPairing_compSpechtRep mu mu
  rw [ite_eq_left rfl, TauCeti.ClassFunction.characterPairing_ofFDRep] at h
  have hN : (Nat.card (∀ i : Fin k, Equiv.Perm (Fin (α i))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact ((inv_mul_eq_one₀ hN).mp h).symm

/-- Frobenius reciprocity expresses `multiLR α hα lam mu` as the character pairing of the
restricted Specht module `(spechtModuleℂ lam) ↓` with `compSpechtRep mu`. -/
theorem natCast_multiLR_eq_characterPairing {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    (multiLR α hα lam mu : ℂ) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (compSpechtRep mu))
        (TauCeti.ClassFunction.ofFDRep
          ((Action.res (FGModuleCat ℂ) (compPermHom α hα)).obj
            (TauCeti.spechtModuleℂ lam))) := by
  classical
  have hG : IsUnit (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [multiLR_def, ← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
    TauCeti.characterPairing_indFDRep hG, TauCeti.ClassFunction.characterPairing_ofFDRep,
    TauCeti.ClassFunction.characterPairing_ofFDRep,
    ← Nat.card_congr (compPermMulEquiv α hα).toEquiv]
  congr 1
  refine (Fintype.sum_equiv (compPermMulEquiv α hα).toEquiv _ _ fun g ↦ ?_).symm
  change (compSpechtRep mu).character g *
      (TauCeti.spechtModuleℂ lam).character (compPermHom α hα g⁻¹) =
    (compSpechtRep mu).character ((compPermMulEquiv α hα).symm (compPermMulEquiv α hα g)) *
      (TauCeti.spechtModuleℂ lam).character ((compPermMulEquiv α hα g : Equiv.Perm (Fin n))⁻¹)
  rw [MulEquiv.symm_apply_apply, coe_compPermMulEquiv_apply, map_inv]

/-- Frobenius reciprocity expresses `multiLR α hα lam mu` as the dimension of the $\prod_i
\mathfrak{S}_{\alpha_i}$-intertwiner space from `compSpechtRep mu` into the restricted Specht
module. -/
theorem multiLR_eq_finrank_hom_res {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR α hα lam mu =
      Module.finrank ℂ
        (compSpechtRep mu ⟶
          (Action.res (FGModuleCat ℂ) (compPermHom α hα)).obj
            (TauCeti.spechtModuleℂ lam)) := by
  apply Nat.cast_injective (R := ℂ)
  rw [natCast_multiLR_eq_characterPairing, TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]

private theorem character_spechtModuleℂ_permCongr {m n : ℕ} (h : m = n) (lam : n.Partition)
    (π : Equiv.Perm (Fin m)) :
    (TauCeti.spechtModuleℂ lam).character ((finCongr h).permCongr π) =
      (TauCeti.spechtModuleℂ (Equiv.cast (congrArg Nat.Partition h.symm) lam)).character π := by
  subst h
  rfl

private theorem character_spechtModuleℂ_finSumPerm {a b : ℕ} (lam : (a + b).Partition)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (TauCeti.spechtModuleℂ lam).character (Equiv.Perm.finSumPerm σ τ) =
      ∑ μ : a.Partition, ∑ θ : b.Partition,
        (TauCeti.littlewoodRichardsonCoeff μ θ lam : ℂ) *
          ((TauCeti.spechtModuleℂ μ).character σ * (TauCeti.spechtModuleℂ θ).character τ) := by
  let ρ : ∀ p : a.Partition × b.Partition,
      Representation ℂ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))
        ((TauCeti.spechtModuleℂ p.1).V ⊗[ℂ] (TauCeti.spechtModuleℂ p.2).V) :=
    fun p ↦ Representation.externalTensor (TauCeti.spechtModuleℂ p.1).ρ
      (TauCeti.spechtModuleℂ p.2).ρ
  have : ∀ p, (ρ p).IsIrreducible := fun p ↦
    Representation.isIrreducible_externalTensor _ _
      (FDRep.isIrreducible_of_simple _) (FDRep.isIrreducible_of_simple _)
  have hind : Pairwise fun p q ↦ IsEmpty ((ρ p).Equiv (ρ q)) := by
    intro p q hpq
    have := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ p.1)
    have := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ p.2)
    have := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ q.1)
    have := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ q.2)
    rw [← not_nonempty_iff, Representation.nonempty_equiv_externalTensor_iff]
    rintro ⟨h1, h2⟩
    refine hpq (Prod.ext ?_ ?_)
    · exact (TauCeti.spechtModuleℂ_iso_iff _ _).mp (TauCeti.nonempty_fdRepIso_iff.mpr h1)
    · exact (TauCeti.spechtModuleℂ_iso_iff _ _).mp (TauCeti.nonempty_fdRepIso_iff.mpr h2)
  have hcard : Nat.card (a.Partition × b.Partition) =
      Nat.card (ConjClasses (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))) := by
    rw [Nat.card_prod, ConjClasses.natCard_prod,
      Nat.card_congr (TauCeti.partitionEquivConjClasses a),
      Nat.card_congr (TauCeti.partitionEquivConjClasses b)]
  let U : FDRep ℂ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
    (Action.res (FGModuleCat ℂ) (Equiv.Perm.finSumPermHom a b)).obj (TauCeti.spechtModuleℂ lam)
  have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character ρ hind hcard
    (TauCeti.ClassFunction.ofFDRep U) (σ, τ)
  rw [TauCeti.ClassFunction.ofFDRep_apply] at hexp
  have hU : U.character (σ, τ) =
      (TauCeti.spechtModuleℂ lam).character (Equiv.Perm.finSumPerm σ τ) := by
    change (TauCeti.spechtModuleℂ lam).character (Equiv.Perm.finSumPermHom a b (σ, τ)) = _
    rw [Equiv.Perm.finSumPermHom_apply]
  rw [hU] at hexp
  rw [hexp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
  have hpair : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter (ρ (μ, θ))) (TauCeti.ClassFunction.ofFDRep U) =
      (TauCeti.littlewoodRichardsonCoeff μ θ lam : ℂ) := by
    have hof : TauCeti.ClassFunction.ofCharacter (ρ (μ, θ)) =
        TauCeti.ClassFunction.ofFDRep (FDRep.of (ρ (μ, θ))) := by
      ext g
      simp [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofFDRep_apply]
    rw [hof, TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      FDRep.finrank_hom_externalTensor_res_finSumPermHom,
      FDRep.finrank_hom_comm, TauCeti.finrank_hom_spechtModuleℂ_outerTensorInd]
  rw [hpair, Representation.char_externalTensor]
  rfl

private noncomputable def multiLRRec :
    ∀ {k n : ℕ} (α : Fin k → ℕ) (_hα : ∑ i, α i = n)
      (_lam : n.Partition) (_mu : ∀ i : Fin k, (α i).Partition), ℕ
  | 0, _, _, _, _, _ => 1
  | _ + 1, _, α, hα, lam, mu =>
      ∑ θ : (∑ j : Fin _, α j.succ).Partition,
        TauCeti.littlewoodRichardsonCoeff (mu 0) θ
          (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
          multiLRRec (fun j ↦ α j.succ) rfl θ (fun j ↦ mu j.succ)

private theorem character_spechtModuleℂ_zero_eq_one (lam : (0 : ℕ).Partition)
    (π : Equiv.Perm (Fin 0)) : (TauCeti.spechtModuleℂ lam).character π = 1 := by
  have hπ : π = 1 := Subsingleton.elim _ _
  subst hπ
  have hdef : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  have h := TauCeti.ClassFunction.characterPairing_ofFDRep_self (TauCeti.spechtModuleℂ lam)
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep, Nat.card_perm, Nat.card_fin,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, hdef, inv_one,
    FDRep.char_one, ← Nat.cast_mul, Nat.cast_eq_one, mul_eq_one] at h
  rw [FDRep.char_one, h.1, Nat.cast_one]

private theorem character_res_eq_sum_multiLRRec :
    ∀ {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) (lam : n.Partition)
      (g : ∀ i : Fin k, Equiv.Perm (Fin (α i))),
      (TauCeti.spechtModuleℂ lam).character (compPermHom α hα g) =
        ∑ mu : (∀ i : Fin k, (α i).Partition),
          (multiLRRec α hα lam mu : ℂ) * (compSpechtRep mu).character g
  | 0, n, α, hα, lam, g => by
      have hn : n = 0 := by simpa using hα.symm
      subst hn
      rw [character_spechtModuleℂ_zero_eq_one, Fintype.sum_unique]
      simp [multiLRRec]
  | k + 1, n, α, hα, lam, g => by
      set m := ∑ j : Fin k, α j.succ
      set hab : α 0 + m = n := (Fin.sum_univ_succ α).symm.trans hα
      set lam' : (α 0 + m).Partition := Equiv.cast (congrArg Nat.Partition hab.symm) lam
      rw [compPermHom_cons α hα g, character_spechtModuleℂ_permCongr hab lam,
        character_spechtModuleℂ_finSumPerm lam']
      have hih : ∀ θ : m.Partition,
          (TauCeti.spechtModuleℂ θ).character
            (compPermHom (fun j : Fin k ↦ α j.succ) rfl (fun j : Fin k ↦ g j.succ)) =
            ∑ mu' : (∀ j : Fin k, (α j.succ).Partition),
              (multiLRRec (fun j ↦ α j.succ) rfl θ mu' : ℂ) *
                ∏ j : Fin k, (TauCeti.spechtModuleℂ (mu' j)).character (g j.succ) := fun θ ↦ by
        simpa only [character_compSpechtRep] using
          character_res_eq_sum_multiLRRec (fun j ↦ α j.succ) rfl θ (fun j ↦ g j.succ)
      simp_rw [hih, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun μ₀ _ ↦ Finset.sum_comm]
      let e : ((α 0).Partition × ∀ j : Fin k, (α j.succ).Partition) ≃
          (∀ i : Fin (k + 1), (α i).Partition) :=
        (Fin.consEquiv fun i : Fin (k + 1) ↦ (α i).Partition)
      rw [← Fintype.sum_prod_type (f := fun p : (α 0).Partition ×
            (∀ j : Fin k, (α j.succ).Partition) ↦
          ∑ θ : m.Partition,
            (TauCeti.littlewoodRichardsonCoeff p.1 θ lam' : ℂ) *
              ((TauCeti.spechtModuleℂ p.1).character (g 0) *
                ((multiLRRec (fun j ↦ α j.succ) rfl θ p.2 : ℂ) *
                  ∏ j : Fin k, (TauCeti.spechtModuleℂ (p.2 j)).character (g j.succ)))),
        ← Fintype.sum_equiv e _
          (fun mu : (∀ i : Fin (k + 1), (α i).Partition) ↦
            (multiLRRec α hα lam mu : ℂ) * (compSpechtRep mu).character g)]
      intro ⟨μ₀, mu'⟩
      have he0 : e (μ₀, mu') 0 = μ₀ := by simp [e]
      have hes : ∀ j : Fin k, e (μ₀, mu') j.succ = mu' j := fun j ↦ by simp [e]
      simp only [multiLRRec, he0, hes, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
        character_compSpechtRep, Fin.prod_univ_succ]
      exact Finset.sum_congr rfl fun θ _ ↦ by ring

private theorem multiLR_eq_multiLRRec {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR α hα lam mu = multiLRRec α hα lam mu := by
  classical
  apply Nat.cast_injective (R := ℂ)
  have hcf : TauCeti.ClassFunction.ofFDRep
      ((Action.res (FGModuleCat ℂ) (compPermHom α hα)).obj (TauCeti.spechtModuleℂ lam)) =
      ∑ nu : (∀ i : Fin k, (α i).Partition),
        multiLRRec α hα lam nu • TauCeti.ClassFunction.ofFDRep (compSpechtRep nu) := by
    ext g
    simpa [Submodule.coe_sum, Finset.sum_apply, nsmul_eq_mul] using
      character_res_eq_sum_multiLRRec α hα lam g
  rw [natCast_multiLR_eq_characterPairing, hcf, map_sum]
  simp_rw [map_nsmul, characterPairing_compSpechtRep, nsmul_eq_mul]
  simp

/-- **Character restriction decomposition along a Young subgroup**: restricting the complex Specht
module $S_{\mathbb{C}}^\lambda$ along `compPermHom α hα` expands in external Specht characters with
multiplicities `multiLR α hα lam mu`. -/
theorem character_res_compPermHom_spechtModuleℂ {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (g : ∀ i : Fin k, Equiv.Perm (Fin (α i))) :
    FDRep.character
        ((Action.res (FGModuleCat ℂ) (compPermHom α hα)).obj (TauCeti.spechtModuleℂ lam)) g =
      ∑ mu : (∀ i : Fin k, (α i).Partition),
        (multiLR α hα lam mu : ℂ) *
          ∏ i : Fin k, (TauCeti.spechtModuleℂ (mu i)).character (g i) := by
  change (TauCeti.spechtModuleℂ lam).character (compPermHom α hα g) = _
  rw [character_res_eq_sum_multiLRRec]
  exact Finset.sum_congr rfl fun mu _ ↦ by rw [multiLR_eq_multiLRRec, character_compSpechtRep]

/-- **Recursive formula for multi-factor Littlewood–Richardson coefficients**: splitting off the
first factor of `Fin (k + 1)` expresses `multiLR` as a convolution against binary
Littlewood–Richardson coefficients. -/
theorem multiLR_cons {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin (k + 1), (α i).Partition) :
    multiLR α hα lam mu =
      ∑ θ : (∑ j : Fin k, α j.succ).Partition,
        TauCeti.littlewoodRichardsonCoeff (mu 0) θ
          (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
          multiLR (fun j ↦ α j.succ) rfl θ (fun j ↦ mu j.succ) := by
  rw [multiLR_eq_multiLRRec]
  change (∑ θ : (∑ j : Fin k, α j.succ).Partition,
      TauCeti.littlewoodRichardsonCoeff (mu 0) θ
        (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
        multiLRRec (fun j ↦ α j.succ) rfl θ (fun j ↦ mu j.succ)) = _
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [multiLR_eq_multiLRRec]

/-- At $k = 0$ factors (forcing $n = 0$), `multiLR` is identically $1$. -/
@[simp]
theorem multiLR_zero {n : ℕ} (α : Fin 0 → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin 0, (α i).Partition) :
    multiLR α hα lam mu = 1 :=
  multiLR_eq_multiLRRec α hα lam mu

private theorem ofPartition_zero_eq_bot (θ : (0 : ℕ).Partition) : ofPartition θ = ⊥ := by
  ext c
  simp only [YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
  intro hc
  have hpos : 0 < (ofPartition θ).card := Finset.card_pos.mpr ⟨c, hc⟩
  rw [YoungDiagram.card_ofPartition] at hpos
  exact Nat.lt_irrefl 0 hpos

private theorem ofPartition_equivCast {m n : ℕ} (h : m = n) (lam : m.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) lam) = ofPartition lam := by
  subst h; rfl

private theorem equivCast_trans_partition {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (p : a.Partition) :
    Equiv.cast (congrArg Nat.Partition (h1.trans h2)) p =
      Equiv.cast (congrArg Nat.Partition h2) (Equiv.cast (congrArg Nat.Partition h1) p) := by
  subst h1; subst h2; rfl

private theorem littlewoodRichardsonCoeff_cast_right {a b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (μ : a.Partition) (ν : b₁.Partition) (lam : (a + b₁).Partition) :
    TauCeti.littlewoodRichardsonCoeff μ (Equiv.cast (congrArg Nat.Partition hb) ν)
      (Equiv.cast (congrArg Nat.Partition (congrArg (a + ·) hb)) lam) =
      TauCeti.littlewoodRichardsonCoeff μ ν lam := by
  subst hb; rfl

private theorem littlewoodRichardsonCoeff_bot_right {a : ℕ} [DecidableEq a.Partition]
    (μ lam : a.Partition) (θ : (0 : ℕ).Partition) :
    TauCeti.littlewoodRichardsonCoeff μ θ (Equiv.cast (congrArg Nat.Partition (add_zero a).symm)
      lam) = if lam = μ then 1 else 0 := by
  have hθ : ofPartition θ = ⊥ := ofPartition_zero_eq_bot θ
  have hcast : ofPartition (Equiv.cast (congrArg Nat.Partition (add_zero a).symm) lam) =
      ofPartition lam := ofPartition_equivCast (add_zero a).symm lam
  rw [TauCeti.littlewoodRichardsonCoeff_def, hθ, hcast, TauCeti.natCard_lrTableau_bot_right]
  by_cases h : lam = μ
  · subst h; simp
  · have hne : ofPartition lam ≠ ofPartition μ := fun he ↦ h (YoungDiagram.ofPartition_injective he)
    simp [h, hne]

private theorem littlewoodRichardsonCoeff_bot_left {b : ℕ} [DecidableEq b.Partition]
    (θ : (0 : ℕ).Partition) (μ : b.Partition) (lam : (0 + b).Partition) :
    TauCeti.littlewoodRichardsonCoeff θ μ lam =
      if Equiv.cast (congrArg Nat.Partition (zero_add b)) lam = μ then 1 else 0 := by
  have hθ : ofPartition θ = ⊥ := ofPartition_zero_eq_bot θ
  have hcast : ofPartition (Equiv.cast (congrArg Nat.Partition (zero_add b)) lam) =
      ofPartition lam := ofPartition_equivCast (zero_add b) lam
  rw [TauCeti.littlewoodRichardsonCoeff_def, hθ, TauCeti.natCard_lrTableau_bot_left, ← hcast]
  by_cases h : Equiv.cast (congrArg Nat.Partition (zero_add b)) lam = μ
  · rw [ite_eq_left (congrArg ofPartition h), ite_eq_left h]
  · have hne : ofPartition (Equiv.cast (congrArg Nat.Partition (zero_add b)) lam) ≠
        ofPartition μ := fun he ↦ h (YoungDiagram.ofPartition_injective he)
    rw [ite_eq_right hne, ite_eq_right h]

/-- At $k = 1$ factor, `multiLR` equals $1$ if $\lambda$ matches $\mu_0$ along $\alpha_0 = n$, and
$0$ otherwise. -/
theorem multiLR_one {n : ℕ} [DecidableEq n.Partition] (α : Fin 1 → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin 1, (α i).Partition) :
    multiLR α hα lam mu =
      if lam = Equiv.cast (congrArg Nat.Partition (by simpa using hα)) (mu 0) then 1 else 0 := by
  have h0 : α 0 = n := by simpa using hα
  subst h0
  rw [multiLR_cons]
  have hsum0 : (∑ j : Fin 0, α j.succ) = 0 := by simp
  let e0 : (0 : ℕ).Partition ≃ (∑ j : Fin 0, α j.succ).Partition :=
    Equiv.cast (congrArg Nat.Partition hsum0.symm)
  have hsum_eq : (∑ θ : (∑ j : Fin 0, α j.succ).Partition,
      TauCeti.littlewoodRichardsonCoeff (mu 0) θ
        (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
        multiLR (fun j ↦ α j.succ) rfl θ (fun j ↦ mu j.succ)) =
      ∑ θ : (0 : ℕ).Partition,
        TauCeti.littlewoodRichardsonCoeff (mu 0) (e0 θ)
          (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam) *
          multiLR (fun j ↦ α j.succ) rfl (e0 θ) (fun j ↦ mu j.succ) :=
    (Fintype.sum_equiv e0 _ _ fun _ ↦ rfl).symm
  rw [hsum_eq, Fintype.sum_unique]
  simp only [multiLR_zero, mul_one]
  have hlam : Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm) lam =
      Equiv.cast (congrArg Nat.Partition (congrArg (α 0 + ·) hsum0.symm))
        (Equiv.cast (congrArg Nat.Partition (add_zero (α 0)).symm) lam) :=
    equivCast_trans_partition (add_zero (α 0)).symm (congrArg (α 0 + ·) hsum0.symm) lam
  rw [hlam, show e0 default = Equiv.cast (congrArg Nat.Partition hsum0.symm) default from rfl,
    littlewoodRichardsonCoeff_cast_right hsum0.symm (mu 0) default]
  exact littlewoodRichardsonCoeff_bot_right (mu 0) lam default

/-- At $k = 2$ factors, `multiLR ![a, b]` coincides with `TauCeti.littlewoodRichardsonCoeff`. -/
@[simp]
theorem multiLR_two {a b : ℕ} (lam : (a + b).Partition)
    (μ : a.Partition) (ν : b.Partition) :
    multiLR ![a, b] (by simp) lam
        (Fin.cons (α := fun i : Fin 2 ↦ (![a, b] i).Partition) μ
          (Fin.cons (α := fun i : Fin 1 ↦ (![a, b] i.succ).Partition) ν (fun i ↦ i.elim0))) =
      TauCeti.littlewoodRichardsonCoeff μ ν lam := by
  classical
  have hsum : (∑ j : Fin 1, (![a, b] : Fin 2 → ℕ) j.succ) = b := by simp
  rw [multiLR_cons]
  have hsub : ∀ θ : (∑ j : Fin 1, (![a, b] : Fin 2 → ℕ) j.succ).Partition,
      multiLR (fun j : Fin 1 ↦ (![a, b] : Fin 2 → ℕ) j.succ) rfl θ
        (fun j : Fin 1 ↦
          (Fin.cons (α := fun i : Fin 2 ↦ (![a, b] i).Partition) μ
            (Fin.cons (α := fun i : Fin 1 ↦ (![a, b] i.succ).Partition) ν
              (fun i ↦ i.elim0))) j.succ) =
      if θ = Equiv.cast (congrArg Nat.Partition hsum.symm) ν then 1 else 0 := fun θ ↦ by
    rw [multiLR_one]
    rfl
  simp_rw [hsub]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h0 : Fin.cons (α := fun i : Fin 2 ↦ (![a, b] i).Partition) μ
      (Fin.cons (α := fun i : Fin 1 ↦ (![a, b] i.succ).Partition) ν (fun i ↦ i.elim0)) 0 = μ := rfl
  rw [h0]
  exact littlewoodRichardsonCoeff_cast_right hsum.symm μ ν lam

/-- Transporting `multiLR` along a cast of the ambient size $n = n'$. -/
theorem multiLR_cast {k n n' : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n) (hn : n = n')
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR α (hα.trans hn) (Equiv.cast (congrArg Nat.Partition hn) lam) mu =
      multiLR α hα lam mu := by
  subst hn
  rfl

/-- Permuting the blocks of a composition by $\sigma \in \mathfrak{S}_k$ leaves `multiLR`
unchanged. -/
theorem multiLR_perm {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (σ : Equiv.Perm (Fin k)) (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR (α ∘ σ) (by rw [← hα]; exact Equiv.sum_comp σ α) lam (fun i ↦ mu (σ i)) =
      multiLR α hα lam mu := by
  set hασ : ∑ i, (α ∘ σ) i = n := (Equiv.sum_comp σ α).trans hα
  let τ : Equiv.Perm (Fin n) :=
    (compBlockEquiv (α ∘ σ) hασ).symm.trans
      ((Equiv.sigmaCongrLeft (β := fun i ↦ Fin (α i)) σ).trans (compBlockEquiv α hα))
  have hconj : ∀ g : ∀ i : Fin k, Equiv.Perm (Fin (α i)),
      compPermHom α hα g = τ * compPermHom (α ∘ σ) hασ (fun i ↦ g (σ i)) * τ⁻¹ := by
    intro g
    apply Equiv.ext
    intro y
    obtain ⟨⟨i, x⟩, rfl⟩ := (compBlockEquiv α hα).surjective y
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hτinv : τ⁻¹ (compBlockEquiv α hα ⟨σ j, x⟩) = compBlockEquiv (α ∘ σ) hασ ⟨j, x⟩ := by
      simp [τ, Equiv.sigmaCongrLeft]
    have hτ : ∀ z : Fin (α (σ j)),
        τ (compBlockEquiv (α ∘ σ) hασ ⟨j, z⟩) = compBlockEquiv α hα ⟨σ j, z⟩ := fun z ↦ by
      simp [τ, Equiv.sigmaCongrLeft]
    change compPermHom α hα g (compBlockEquiv α hα ⟨σ j, x⟩) =
      τ (compPermHom (α ∘ σ) hασ (fun r ↦ g (σ r)) (τ⁻¹ (compBlockEquiv α hα ⟨σ j, x⟩)))
    rw [compPermHom_apply_compBlockEquiv, hτinv, compPermHom_apply_compBlockEquiv, hτ]
  apply Nat.cast_injective (R := ℂ)
  rw [natCast_multiLR_eq_characterPairing, natCast_multiLR_eq_characterPairing,
    TauCeti.ClassFunction.characterPairing_ofFDRep,
    TauCeti.ClassFunction.characterPairing_ofFDRep]
  let eG : (∀ i : Fin k, Equiv.Perm (Fin (α i))) ≃
      (∀ i : Fin k, Equiv.Perm (Fin ((α ∘ σ) i))) :=
    Equiv.piCongrLeft' (fun i ↦ Equiv.Perm (Fin (α i))) σ.symm
  rw [Nat.card_congr eG.symm]
  congr 1
  refine (Fintype.sum_equiv eG _ _ fun g ↦ ?_).symm
  change (compSpechtRep mu).character g *
      (TauCeti.spechtModuleℂ lam).character ((compPermHom α hα g)⁻¹) =
    (compSpechtRep (fun i ↦ mu (σ i))).character (fun i ↦ g (σ i)) *
      (TauCeti.spechtModuleℂ lam).character
        ((compPermHom (α ∘ σ) hασ fun i ↦ g (σ i))⁻¹)
  rw [character_compSpechtRep, character_compSpechtRep,
    Equiv.prod_comp σ (fun i ↦ (TauCeti.spechtModuleℂ (mu i)).character (g i)),
    ← map_inv, ← map_inv, hconj g⁻¹]
  exact congrArg _ (FDRep.char_conj (TauCeti.spechtModuleℂ lam)
    (compPermHom (α ∘ σ) hασ fun i ↦ g⁻¹ (σ i)) τ)

/-- **Symmetry of Littlewood–Richardson coefficients**: $c^\lambda_{\mu \nu} = c^\lambda_{\nu \mu}$
along `add_comm a b`. -/
theorem littlewoodRichardsonCoeff_comm {a b : ℕ} (μ : a.Partition) (ν : b.Partition)
    (lam : (a + b).Partition) :
    TauCeti.littlewoodRichardsonCoeff μ ν lam =
      TauCeti.littlewoodRichardsonCoeff ν μ
        (Equiv.cast (congrArg Nat.Partition (add_comm a b)) lam) := by
  have hcast_schur : ∀ {m n : ℕ} (h : m = n) (kap : m.Partition),
      TauCeti.schurPoly (Fin (a + b)) ℤ (Equiv.cast (congrArg Nat.Partition h) kap) =
        TauCeti.schurPoly (Fin (a + b)) ℤ kap := by
    intro m n h kap; subst h; rfl
  have h1 := TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff
    (R := ℤ) (Fin (a + b)) μ ν
  have h2 := TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff
    (R := ℤ) (Fin (a + b)) ν μ
  let e : (a + b).Partition ≃ (b + a).Partition :=
    Equiv.cast (congrArg Nat.Partition (add_comm a b))
  have h2' : ∑ kap' : (b + a).Partition,
      TauCeti.littlewoodRichardsonCoeff ν μ kap' • TauCeti.schurPoly (Fin (a + b)) ℤ kap' =
      ∑ kap : (a + b).Partition,
        TauCeti.littlewoodRichardsonCoeff ν μ (e kap) • TauCeti.schurPoly (Fin (a + b)) ℤ kap := by
    refine (Fintype.sum_equiv e _ _ fun kap ↦ ?_).symm
    rw [hcast_schur (add_comm a b) kap]
  have heq : ∑ kap : (a + b).Partition,
      (TauCeti.littlewoodRichardsonCoeff μ ν kap : ℤ) • TauCeti.schurPoly (Fin (a + b)) ℤ kap =
      ∑ kap : (a + b).Partition,
        (TauCeti.littlewoodRichardsonCoeff ν μ (e kap) : ℤ) •
          TauCeti.schurPoly (Fin (a + b)) ℤ kap := by
    simp_rw [natCast_zsmul]
    rw [← h1, mul_comm, h2, h2']
  have hli := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_schurPoly (R := ℤ) (σ := Fin (a + b)) (n := a + b) (by simp))
  have hdiff : ∑ kap : (a + b).Partition,
      ((TauCeti.littlewoodRichardsonCoeff μ ν kap : ℤ) -
        (TauCeti.littlewoodRichardsonCoeff ν μ (e kap) : ℤ)) •
        TauCeti.schurPoly (Fin (a + b)) ℤ kap = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
  exact Int.ofNat.inj (sub_eq_zero.mp (hli _ hdiff lam))

/-- **Conjugate invariance of binary Littlewood–Richardson coefficients**:
$c^{\lambda'}_{\mu' \nu'} = c^\lambda_{\mu \nu}$. -/
theorem littlewoodRichardsonCoeff_conj {a b : ℕ} (μ : a.Partition) (ν : b.Partition)
    (lam : (a + b).Partition) :
    TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate lam.conjugate =
      TauCeti.littlewoodRichardsonCoeff μ ν lam := by
  let sgn : Equiv.Perm (Fin (a + b)) → ℤ := fun π ↦ (Equiv.Perm.sign π : ℤ)
  have hsgn : sgn ∈ TauCeti.ClassFunction ℤ (Equiv.Perm (Fin (a + b))) :=
    TauCeti.ClassFunction.mem_iff.mpr fun g c ↦ by
      simp only [sgn, map_mul, map_inv, Units.val_mul]
      have hcc : (Equiv.Perm.sign c : ℤ) * ((Equiv.Perm.sign c)⁻¹ : ℤˣ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (Equiv.Perm.sign c : ℤ) * (Equiv.Perm.sign g : ℤ) * ((Equiv.Perm.sign c)⁻¹ : ℤˣ)
          = (Equiv.Perm.sign c : ℤ) * ((Equiv.Perm.sign c)⁻¹ : ℤˣ) *
              (Equiv.Perm.sign g : ℤ) := by ring
        _ = (Equiv.Perm.sign g : ℤ) := by rw [hcc, one_mul]
  have hchar_eq : ∀ π : Equiv.Perm (Fin (a + b)),
      (∑ kap : (a + b).Partition,
        TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
          TauCeti.spechtChar kap π) =
      ∑ kap : (a + b).Partition,
        TauCeti.littlewoodRichardsonCoeff μ ν kap • TauCeti.spechtChar kap π := by
    intro π
    have hproj : (TauCeti.ClassFunction.outerIndProd
        (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) μ.conjugate))
        (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν.conjugate))).1 π =
        sgn π * (TauCeti.ClassFunction.outerIndProd
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) μ))
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν))).1 π := by
      rw [TauCeti.ClassFunction.outerIndProd_apply, TauCeti.ClassFunction.outerIndProd_apply]
      set ψ₀ := (TauCeti.ClassFunction.comap
        (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
        (TauCeti.ClassFunction.externalProd
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) μ))
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν)))).1
      set ψ₁ := (TauCeti.ClassFunction.comap
        (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
        (TauCeti.ClassFunction.externalProd
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) μ.conjugate))
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν.conjugate)))).1
      have hψ : ψ₁ = (fun s : Equiv.Perm.finBlockSubgroup a b ↦ sgn s) * ψ₀ := by
        funext s
        set p := (Equiv.Perm.finSumPermRangeEquiv a b).symm s
        have hs : (s : Equiv.Perm (Fin (a + b))) = Equiv.Perm.finSumPerm p.1 p.2 :=
          (Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply a b s).symm
        simp only [ψ₁, ψ₀, Pi.mul_apply, TauCeti.ClassFunction.comap_apply,
          TauCeti.ClassFunction.externalProd_apply, MulEquiv.coe_toMonoidHom,
          FDRep.intClassFunction_apply, ← TauCeti.spechtChar_def, TauCeti.spechtChar_conjugate,
          hs, sgn, Equiv.Perm.sign_finSumPerm, Units.val_mul]
        ring
      rw [hψ]
      exact congrFun (Subgroup.indClassFun_comp_subtype_mul
        (Equiv.Perm.finBlockSubgroup a b) hsgn ψ₀) π
    rw [TauCeti.outerIndProd_spechtChar_eq_sum, TauCeti.outerIndProd_spechtChar_eq_sum] at hproj
    have hreind : (∑ kap : (a + b).Partition,
        TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap •
          TauCeti.spechtChar kap π) =
        sgn π * ∑ kap : (a + b).Partition,
          TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
            TauCeti.spechtChar kap π := by
      let eConj : (a + b).Partition ≃ (a + b).Partition :=
        { toFun := Nat.Partition.conjugate
          invFun := Nat.Partition.conjugate
          left_inv := Nat.Partition.conjugate_conjugate
          right_inv := Nat.Partition.conjugate_conjugate }
      rw [← Fintype.sum_equiv eConj _ (fun kap ↦
        TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap • TauCeti.spechtChar kap π)
        (fun _ ↦ rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun kap _ ↦ ?_
      change _ = sgn π * (TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
        TauCeti.spechtChar kap π)
      change TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
        TauCeti.spechtChar kap.conjugate π = _
      rw [TauCeti.spechtChar_conjugate, nsmul_eq_mul, nsmul_eq_mul]
      simp only [sgn]; ring
    rw [hreind] at hproj
    have hsgn2 : sgn π * sgn π = 1 := Int.units_coe_mul_self (Equiv.Perm.sign π)
    calc (∑ kap, TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
            TauCeti.spechtChar kap π)
        = (sgn π * sgn π) * ∑ kap,
            TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate •
              TauCeti.spechtChar kap π := by rw [hsgn2, one_mul]
      _ = sgn π * (sgn π * ∑ kap, _) := by ring
      _ = sgn π * (sgn π * ∑ kap, TauCeti.littlewoodRichardsonCoeff μ ν kap •
            TauCeti.spechtChar kap π) := by rw [hproj]
      _ = (sgn π * sgn π) * ∑ kap, _ := by ring
      _ = ∑ kap, TauCeti.littlewoodRichardsonCoeff μ ν kap • TauCeti.spechtChar kap π := by
          rw [hsgn2, one_mul]
  have hli : LinearIndependent ℂ
      (fun kap : (a + b).Partition ↦ (TauCeti.spechtModuleℂ kap).character) :=
    TauCeti.ClassFunction.linearIndependent_character_fdRep TauCeti.spechtModuleℂ
      fun p q hpq ↦ not_nonempty_iff.mp fun h ↦ hpq ((TauCeti.spechtModuleℂ_iso_iff p q).mp h)
  have hℂ : ∑ kap : (a + b).Partition,
      (TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate : ℂ) •
        (TauCeti.spechtModuleℂ kap).character =
      ∑ kap : (a + b).Partition,
        (TauCeti.littlewoodRichardsonCoeff μ ν kap : ℂ) •
          (TauCeti.spechtModuleℂ kap).character := by
    funext π
    have hπ := congrArg (Int.cast : ℤ → ℂ) (hchar_eq π)
    simpa [Finset.sum_apply, TauCeti.character_spechtModuleℂ_intCast, nsmul_eq_mul] using hπ
  have hdiff : ∑ kap : (a + b).Partition,
      ((TauCeti.littlewoodRichardsonCoeff μ.conjugate ν.conjugate kap.conjugate : ℂ) -
        (TauCeti.littlewoodRichardsonCoeff μ ν kap : ℂ)) •
        (TauCeti.spechtModuleℂ kap).character = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hℂ, sub_self]
  exact Nat.cast_injective (R := ℂ)
    (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff lam))

private theorem conjugate_equivCast {m n : ℕ} (h : m = n) (lam : m.Partition) :
    (Equiv.cast (congrArg Nat.Partition h) lam).conjugate =
      Equiv.cast (congrArg Nat.Partition h) lam.conjugate := by
  subst h; rfl

/-- **Conjugate invariance of multi-factor Littlewood–Richardson coefficients**:
$\mathcal{LR}(\lambda'; \mu_1', \dots, \mu_k') = \mathcal{LR}(\lambda; \mu_1, \dots, \mu_k)$. -/
theorem multiLR_conj {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    (lam : n.Partition) (mu : ∀ i : Fin k, (α i).Partition) :
    multiLR α hα lam.conjugate (fun i ↦ (mu i).conjugate) = multiLR α hα lam mu := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [multiLR_cons, multiLR_cons]
    let eConj : (∑ j : Fin k, α j.succ).Partition ≃ (∑ j : Fin k, α j.succ).Partition :=
      { toFun := Nat.Partition.conjugate
        invFun := Nat.Partition.conjugate
        left_inv := Nat.Partition.conjugate_conjugate
        right_inv := Nat.Partition.conjugate_conjugate }
    rw [← Fintype.sum_equiv eConj _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    change TauCeti.littlewoodRichardsonCoeff (mu 0).conjugate θ.conjugate _ *
        multiLR (fun j ↦ α j.succ) rfl θ.conjugate (fun j ↦ (mu j.succ).conjugate) = _
    rw [← conjugate_equivCast ((Fin.sum_univ_succ α).symm.trans hα).symm,
      littlewoodRichardsonCoeff_conj, ih]

/-! ### Section 2: First-Part and Length Bounds (Lemma 2.1) -/

/-- **Binary first-row Littlewood–Richardson bound**: if $c^\lambda_{\mu \nu} \neq 0$, then
$\lambda_1 \le \mu_1 + \nu_1$. -/
theorem rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero {a b : ℕ}
    {μ : a.Partition} {ν : b.Partition} {lam : (a + b).Partition}
    (h : TauCeti.littlewoodRichardsonCoeff μ ν lam ≠ 0) :
    (ofPartition lam).rowLen 0 ≤ (ofPartition μ).rowLen 0 + (ofPartition ν).rowLen 0 := by
  rw [TauCeti.littlewoodRichardsonCoeff_def] at h
  have hne : Nonempty (TauCeti.LRTableau (ofPartition μ) (ofPartition lam) (ofPartition ν)) :=
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  obtain ⟨T⟩ := hne
  have hle0 : (ofPartition μ).rowLen 0 ≤ (ofPartition lam).rowLen 0 :=
    YoungDiagram.rowLen_le_of_le T.1.le 0
  have hrc : T.1.rowCount 0 0 = (ofPartition lam).rowLen 0 - (ofPartition μ).rowLen 0 := by
    rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
      Finset.filter_true_of_mem fun j _ ↦ Nat.le_zero.mp (T.entry_le 0 j), Nat.card_Ico]
  set N := max ((ofPartition lam).colLen 0) 1
  have hcont : ∑ r ∈ Finset.range N, T.1.rowCount r 0 = (ofPartition ν).rowLen 0 := by
    rw [TauCeti.SkewSemistandardYoungTableau.sum_range_rowCount_eq_content T.1 0
      (le_max_left _ _), T.2.1]
  have hr0 : T.1.rowCount 0 0 ≤ ∑ r ∈ Finset.range N, T.1.rowCount r 0 :=
    Finset.single_le_sum (f := fun r ↦ T.1.rowCount r 0) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  omega

/-- **Multi-factor first-row Littlewood–Richardson bound** (**Lemma 2.1**, `lem: LR_prop`): if
$\mathcal{LR}(\lambda; \mu_1, \dots, \mu_k) \neq 0$, then $\lambda_1 \le \sum_{i=1}^k (\mu_i)_1$. -/
theorem rowLen_zero_le_sum_of_multiLR_ne_zero {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    {lam : n.Partition} {mu : ∀ i : Fin k, (α i).Partition}
    (h : multiLR α hα lam mu ≠ 0) :
    (ofPartition lam).rowLen 0 ≤ ∑ i : Fin k, (ofPartition (mu i)).rowLen 0 := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hα.symm
    subst hn
    have hbot : ofPartition lam = ⊥ := ofPartition_zero_eq_bot lam
    simp [hbot]
  | succ k ih =>
    rw [multiLR_cons] at h
    obtain ⟨θ, _, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero (left_ne_zero_of_mul hθ)
    have h2 := ih (fun j ↦ α j.succ) rfl (right_ne_zero_of_mul hθ)
    have hcast : (ofPartition
        (Equiv.cast (congrArg Nat.Partition ((Fin.sum_univ_succ α).symm.trans hα).symm)
          lam)).rowLen 0 = (ofPartition lam).rowLen 0 := by
      rw [ofPartition_equivCast ((Fin.sum_univ_succ α).symm.trans hα).symm]
    rw [hcast] at h1
    rw [Fin.sum_univ_succ]
    omega

/-- **Multi-factor length bound**: if $\mathcal{LR}(\lambda; \mu_1, \dots, \mu_k) \neq 0$, then the
number of parts $l(\lambda)$ is at most $\sum_{i=1}^k l(\mu_i)$. -/
theorem colLen_zero_le_sum_of_multiLR_ne_zero {k n : ℕ} (α : Fin k → ℕ) (hα : ∑ i, α i = n)
    {lam : n.Partition} {mu : ∀ i : Fin k, (α i).Partition}
    (h : multiLR α hα lam mu ≠ 0) :
    (ofPartition lam).colLen 0 ≤ ∑ i : Fin k, (ofPartition (mu i)).colLen 0 := by
  rw [← multiLR_conj] at h
  have h' := rowLen_zero_le_sum_of_multiLR_ne_zero α hα h
  have hcol : ∀ {m : ℕ} (p : m.Partition),
      (ofPartition p.conjugate).rowLen 0 = (ofPartition p).colLen 0 := fun p ↦ by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  simpa only [hcol] using h'

end Papers.arxiv_2301_07580
