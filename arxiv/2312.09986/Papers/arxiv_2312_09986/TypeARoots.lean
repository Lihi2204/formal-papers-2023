module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09986.Defs
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type $A_r$ Root System Setup for $\mathfrak{sl}_{r+1}(\mathbb{C})$

This module specializes the general definitions of `Papers.arxiv_2312_09986.Defs` to the
pinned rational root system of type $A_r$ (`r ≥ 1`) from `TauCeti.DynkinType.rationalRootSystem`,
connecting 1-indexed simple roots `\alpha_1, \dots, \alpha_r`, positive roots
`\alpha_i + \dots + \alpha_j`, the highest root `\tilde{\alpha} = \alpha_1 + \dots + \alpha_r`,
and Weyl group elements `\sigma \in \mathfrak{S}_{r+1}` to simple-root coordinates and
inversions.

## Main definitions

* `Papers.arxiv_2312_09986.TypeAWeightSpace`: the weight space `Fin (DynkinType.A r).rank → ℚ`.
* `Papers.arxiv_2312_09986.typeARootSystem`: the rational root system of type $A_r$.
* `Papers.arxiv_2312_09986.typeABase`: its Bourbaki-numbered base.
* `Papers.arxiv_2312_09986.typeASimpleRoot`: the 1-indexed simple root `\alpha_m` (`1 ≤ m ≤ r`).
* `Papers.arxiv_2312_09986.typeAPosRootIdx`: the root index of `\alpha_i + \dots + \alpha_j`
  (`1 ≤ i ≤ j ≤ r`).
* `Papers.arxiv_2312_09986.typeAPosRoot`: the positive root `\alpha_i + \dots + \alpha_j`.
* `Papers.arxiv_2312_09986.typeAHighestRoot`: the highest root
  `\tilde{\alpha} = \alpha_1 + \dots + \alpha_r`.
* `Papers.arxiv_2312_09986.typeASimpleRefl`: the simple reflection `s_m` (`1 ≤ m ≤ r`).
* `Papers.arxiv_2312_09986.simpleRootSpan`: linear combination of `\alpha_1, \dots, \alpha_r`.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Section 1 (`\Delta`, `\Phi^+`, `\tilde{\alpha}`, `W`), Section 2
  (action of `s_\ell` on `\tilde{\alpha} + \rho`), and Definition 3.3 (`h(\mu) = j - i + 1`),
  `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

section TypeASetup

/-- The rational weight space `Fin (DynkinType.A r).rank → ℚ` of `typeARootSystem r hr`. -/
abbrev TypeAWeightSpace (r : ℕ) := Fin (DynkinType.A r).rank → ℚ

variable (r : ℕ) (hr : 1 ≤ r)

/-- The rational root system of type `A_r` (`\mathfrak{sl}_{r+1}(\mathbb{C})`) for `r ≥ 1`. -/
noncomputable abbrev typeARootSystem :=
  (DynkinType.A r).rationalRootSystem (DynkinType.valid_A.mpr hr)

/-- The Bourbaki-numbered base of `typeARootSystem r hr`. -/
noncomputable abbrev typeABase :=
  (DynkinType.A r).rationalBase (DynkinType.valid_A.mpr hr)

/-- The canonical isomorphism `(typeARootSystem r hr).weylGroup ≃* Equiv.Perm (Fin (r + 1))`. -/
noncomputable def typeAWeylPermEquiv :
    (typeARootSystem r hr).weylGroup ≃* Equiv.Perm (Fin (r + 1)) :=
  DynkinType.typeARationalWeylGroupEquiv r hr

/-- Definitional unfolding of `typeAWeylPermEquiv`. -/
theorem typeAWeylPermEquiv_def :
    typeAWeylPermEquiv r hr = DynkinType.typeARationalWeylGroupEquiv r hr :=
  rfl

/-- The `m`-th simple root `\alpha_m` (`1 ≤ m ≤ r`) of `\mathfrak{sl}_{r+1}(\mathbb{C})`. -/
noncomputable def typeASimpleRoot (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r) : TypeAWeightSpace r :=
  (typeARootSystem r hr).root (typeASimpleIndex r ⟨m - 1, by omega⟩)

/-- The root index in `Fin (DynkinType.A r).numRoots` corresponding to the positive root
`\alpha_i + \alpha_{i+1} + \dots + \alpha_j` (`1 ≤ i ≤ j ≤ r`), i.e., `e_{i-1} - e_j`. -/
def typeAPosRootIdx (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    Fin (DynkinType.A r).numRoots :=
  typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩

/-- Definitional unfolding of `typeAPosRootIdx`. -/
theorem typeAPosRootIdx_def (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    typeAPosRootIdx r i j hi hij hj =
      typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩ :=
  rfl

/-- The positive root `\mu = \alpha_i + \alpha_{i+1} + \dots + \alpha_j` (`1 ≤ i ≤ j ≤ r`). -/
noncomputable def typeAPosRoot (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    TypeAWeightSpace r :=
  (typeARootSystem r hr).root (typeAPosRootIdx r i j hi hij hj)

/-- The highest root `\tilde{\alpha} = \alpha_1 + \dots + \alpha_r` of
`\mathfrak{sl}_{r+1}(\mathbb{C})`. -/
noncomputable def typeAHighestRoot : TypeAWeightSpace r :=
  let _ : Nonempty (Fin (DynkinType.A r).numRoots) :=
    ⟨⟨0, by change 0 < r * (r + 1); nlinarith⟩⟩
  (typeARootSystem r hr).root (typeABase r hr).highestRoot

/-- The `m`-th simple reflection `s_m` (`1 ≤ m ≤ r`) in the Weyl group of
`\mathfrak{sl}_{r+1}(\mathbb{C})`. -/
noncomputable def typeASimpleRefl (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    (typeARootSystem r hr).weylGroup :=
  RootPairing.weylGroup.ofIdx (typeARootSystem r hr) (typeASimpleIndex r ⟨m - 1, by omega⟩)

/-- Definitional unfolding of `typeASimpleRefl`. -/
theorem typeASimpleRefl_def (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    typeASimpleRefl r hr m hm1 hmr =
      RootPairing.weylGroup.ofIdx (typeARootSystem r hr) (typeASimpleIndex r ⟨m - 1, by omega⟩) :=
  rfl

/-- The classical basis vector `e_a` (`0 ≤ a ≤ r`) in fundamental-weight coordinates
`TypeAWeightSpace r`. -/
def typeAStdBasisWeight (a : ℕ) : TypeAWeightSpace r :=
  fun k ↦ (if a = (k : ℕ) then 1 else 0) - (if a = (k : ℕ) + 1 then 1 else 0)

private def rankEquiv : Fin (DynkinType.A r).rank ≃ Fin r where
  toFun k := ⟨k.1, k.2⟩
  invFun k := ⟨k.1, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def numRootsEquiv : Fin (DynkinType.A r).numRoots ≃ Fin (r * (r + 1)) where
  toFun i := ⟨i.1, i.2⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma val_numRootsEquiv_symm (x : Fin (r * (r + 1))) :
    (((numRootsEquiv r).symm x : Fin (DynkinType.A r).numRoots) : ℕ) = (x : ℕ) := rfl

private lemma val_rankEquiv (k : Fin (DynkinType.A r).rank) :
    ((rankEquiv r k : Fin r) : ℕ) = (k : ℕ) := rfl

private lemma val_rankEquiv_symm (k : Fin r) :
    (((rankEquiv r).symm k : Fin (DynkinType.A r).rank) : ℕ) = (k : ℕ) := rfl

private lemma typeARootSystem_root_apply (i : Fin (DynkinType.A r).numRoots)
    (k : Fin (DynkinType.A r).rank) :
    (typeARootSystem r hr).root i k =
      ((typeASimplyConnectedRootDatum r).root (numRootsEquiv r i) (rankEquiv r k) : ℚ) := by
  rw [typeARootSystem, root_rationalRootSystem,
    simplyConnectedRootDatum_A r (DynkinType.valid_A.mpr hr)]
  rfl

private lemma typeARootSystem_coroot_apply (i : Fin (DynkinType.A r).numRoots)
    (k : Fin (DynkinType.A r).rank) :
    (typeARootSystem r hr).coroot i k =
      ((typeASimplyConnectedRootDatum r).coroot (numRootsEquiv r i) (rankEquiv r k) : ℚ) := by
  rw [typeARootSystem, coroot_rationalRootSystem,
    simplyConnectedRootDatum_A r (DynkinType.valid_A.mpr hr)]
  rfl

private lemma mem_typeABase_support_iff (i : Fin (DynkinType.A r).numRoots) :
    i ∈ (typeABase r hr).support ↔ (i : ℕ) < r :=
  (DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)

private lemma typeABase_height_eq (i : Fin (DynkinType.A r).numRoots) :
    (typeABase r hr).height i = (typeASimplyConnectedBase r).height (numRootsEquiv r i) := by
  rw [typeABase, height_rationalBase]
  have hb := simplyConnectedBase_A r (DynkinType.valid_A.mpr hr)
  have heq : ∀ (P₁ P₂ : RootDatum (Fin (DynkinType.A r).numRoots)
        (Fin (DynkinType.A r).rank → ℤ) (Fin (DynkinType.A r).rank → ℤ))
      (hP : P₁ = P₂) (b₁ : RootPairing.Base P₁) (j : Fin (DynkinType.A r).numRoots),
      (Eq.mp (congrArg RootPairing.Base hP) b₁).height j = b₁.height j := by
    rintro P₁ _ rfl b₁ j; rfl
  rw [← heq _ _ (simplyConnectedRootDatum_A r (DynkinType.valid_A.mpr hr)) _ i, hb]
  rfl

private lemma typeARootSystem_toLinearMap (x y : TypeAWeightSpace r) :
    (typeARootSystem r hr).toLinearMap x y = x ⬝ᵥ y :=
  toLinearMap_rationalRootSystem (DynkinType.A r) (DynkinType.valid_A.mpr hr) x y

theorem typeAPosRoot_eq_sub_stdBasis {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    typeAPosRoot r hr i j hi hij hj =
      typeAStdBasisWeight r (i - 1) - typeAStdBasisWeight r j := by
  funext k
  rw [typeAPosRoot, typeARootSystem_root_apply]
  have hidx : numRootsEquiv r (typeAPosRootIdx r i j hi hij hj) =
      typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
    ext; rfl
  rw [hidx, root_typeAIndexEquiv]
  simp only [Pi.sub_apply, typeAStdBasisWeight, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, rankEquiv, Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

theorem typeASimpleRoot_eq_typeAPosRoot {m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    typeASimpleRoot r hr m hm1 hmr = typeAPosRoot r hr m m hm1 le_rfl hmr := by
  rw [typeASimpleRoot, typeAPosRoot, typeAPosRootIdx]
  congr 1
  apply (typeAIndexEquiv r).symm.injective
  rw [Equiv.symm_apply_apply, typeAIndexEquiv_symm_typeASimpleIndex]
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp; omega

theorem typeAPosRoot_eq_sum_simpleRoots {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    typeAPosRoot r hr i j hi hij hj =
      ∑ m ∈ (Finset.Icc i j).attach,
        typeASimpleRoot r hr m.1
          (le_trans hi (Finset.mem_Icc.mp m.2).1)
          (le_trans (Finset.mem_Icc.mp m.2).2 hj) := by
  have hsum : ∑ m ∈ (Finset.Icc i j).attach,
      typeASimpleRoot r hr m.1
        (le_trans hi (Finset.mem_Icc.mp m.2).1)
        (le_trans (Finset.mem_Icc.mp m.2).2 hj) =
      ∑ m ∈ Finset.Icc i j,
        (typeAStdBasisWeight r (m - 1) - typeAStdBasisWeight r m) := by
    rw [← Finset.sum_attach (Finset.Icc i j)
      (fun m ↦ typeAStdBasisWeight r (m - 1) - typeAStdBasisWeight r m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 := le_trans hi (Finset.mem_Icc.mp m.2).1
    have hmr := le_trans (Finset.mem_Icc.mp m.2).2 hj
    rw [typeASimpleRoot_eq_typeAPosRoot, typeAPosRoot_eq_sub_stdBasis]
  rw [hsum, typeAPosRoot_eq_sub_stdBasis]
  clear hsum
  induction j, hij using Nat.le_induction with
  | base =>
    simp
  | succ j hij ih =>
    have hj' : j ≤ r := by omega
    have hIcc : Finset.Icc i (j + 1) = insert (j + 1) (Finset.Icc i j) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : j + 1 ∉ Finset.Icc i j := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ← ih hj']
    simp only [Nat.add_sub_cancel]
    abel

private theorem height_typeAPosRootIdx {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    (typeABase r hr).height (typeAPosRootIdx r i j hi hij hj) = ((j + 1 - i : ℕ) : ℤ) := by
  rw [typeABase_height_eq]
  let wStd (a : ℕ) : Fin r → ℤ :=
    fun l ↦ (if a = (l : ℕ) then 1 else 0) - (if a = (l : ℕ) + 1 then 1 else 0)
  refine (typeASimplyConnectedBase r).height_eq_sum
    (f := fun k : Fin (r * (r + 1)) ↦
      if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℤ) else 0) ?_ |>.trans ?_
  · have hsum : ∑ k ∈ (typeASimplyConnectedBase r).support.filter
          (fun k : Fin (r * (r + 1)) ↦ i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j),
        (if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum r).root k =
        ∑ m ∈ (Finset.Icc i j).attach,
          (typeASimplyConnectedRootDatum r).root
            (typeASimpleIndex r ⟨m.1 - 1, by
              have hm' := Finset.mem_Icc.mp m.2
              omega⟩) := by
      refine Finset.sum_nbij'
        (fun k : Fin (r * (r + 1)) ↦
          if hk : i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then
            ⟨(k : ℕ) + 1, Finset.mem_Icc.mpr hk⟩
          else ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩)
        (fun m : ↥(Finset.Icc i j) ↦
          typeASimpleIndex r ⟨m.1 - 1, by
            have hm' := Finset.mem_Icc.mp m.2
            omega⟩)
        (fun k hk ↦ Finset.mem_univ _)
        (fun m _ ↦ by
          have hm' := Finset.mem_Icc.mp m.2
          simp only [Finset.mem_filter, mem_typeASimplyConnectedBase_support,
            typeASimpleIndex_val]
          refine ⟨by omega, by omega, by omega⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, mem_typeASimplyConnectedBase_support] at hk
          split_ifs with hcond
          · ext
            simp only [typeASimpleIndex_val]
            omega
          · exact absurd hk.2 hcond)
        (fun m _ ↦ by
          have hm' := Finset.mem_Icc.mp m.2
          have hcond : i ≤ (typeASimpleIndex r ⟨m.1 - 1, by omega⟩ : ℕ) + 1 ∧
              (typeASimpleIndex r ⟨m.1 - 1, by omega⟩ : ℕ) + 1 ≤ j := by
            simp only [typeASimpleIndex_val]; omega
          split_ifs with hcond'
          · ext
            simp only [typeASimpleIndex_val]
            omega
          · exact absurd hcond hcond')
        (fun k hk ↦ by
          simp only [Finset.mem_filter, mem_typeASimplyConnectedBase_support] at hk
          split_ifs with hcond
          · rw [one_smul]
            congr 1
            ext
            simp only [typeASimpleIndex_val]
            omega
          · exact absurd hk.2 hcond)
    have hsum_zero : ∑ k ∈ (typeASimplyConnectedBase r).support,
        (if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum r).root k =
        ∑ k ∈ (typeASimplyConnectedBase r).support.filter
          (fun k : Fin (r * (r + 1)) ↦ i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j),
        (if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum r).root k := by
      refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
      by_contra hcond
      simp only [hcond, ↓reduceIte, zero_smul, ne_eq, not_true_eq_false] at hne
    rw [hsum_zero, hsum]
    have hroot : (typeASimplyConnectedRootDatum r).root
        (numRootsEquiv r (typeAPosRootIdx r i j hi hij hj)) =
        wStd (i - 1) - wStd j := by
      funext l
      have hidx : numRootsEquiv r (typeAPosRootIdx r i j hi hij hj) =
          typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
        ext; rfl
      rw [hidx, root_typeAIndexEquiv]
      simp only [wStd, Pi.sub_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    rw [hroot]
    have hstep : ∑ m ∈ (Finset.Icc i j).attach,
          (typeASimplyConnectedRootDatum r).root
            (typeASimpleIndex r ⟨m.1 - 1, by
              have hm' := Finset.mem_Icc.mp m.2
              omega⟩) =
        ∑ m ∈ Finset.Icc i j, (wStd (m - 1) - wStd m) := by
      rw [← Finset.sum_attach (Finset.Icc i j) (fun m ↦ wStd (m - 1) - wStd m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      funext l
      rw [root_typeASimpleIndex]
      simp only [CartanMatrix.A, Matrix.of_apply, wStd, Pi.sub_apply, Fin.ext_iff]
      have hm' := Finset.mem_Icc.mp m.2
      split_ifs <;> omega
    rw [hstep]
    clear hsum hsum_zero hroot hstep
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hIcc : Finset.Icc i (j + 1) = insert (j + 1) (Finset.Icc i j) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : j + 1 ∉ Finset.Icc i j := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ← ih (by omega)]
      simp only [Nat.add_sub_cancel]
      abel
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    congr 1
    have hfilter : ((typeASimplyConnectedBase r).support.filter
        fun k : Fin (r * (r + 1)) ↦ i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j) =
        (Finset.Icc i j).image
          (fun m : ℕ ↦
            if hm : m - 1 < r then typeASimpleIndex r ⟨m - 1, hm⟩ else ⟨0, by nlinarith⟩) := by
      ext k
      simp only [Finset.mem_filter, mem_typeASimplyConnectedBase_support, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hk, hi', hj'⟩
        have hk' : (k : ℕ) + 1 - 1 < r := by omega
        refine ⟨(k : ℕ) + 1, ⟨hi', hj'⟩, ?_⟩
        simp only [hk', ↓reduceDIte]
        ext
        simp only [typeASimpleIndex_val]
        omega
      · rintro ⟨m, hmem, rfl⟩
        rcases hmem with ⟨hi', hj'⟩
        have hm1 : 1 ≤ m := le_trans hi hi'
        have hm' : m - 1 < r := by omega
        simp only [hm', ↓reduceDIte, typeASimpleIndex_val]
        refine ⟨trivial, by omega, by omega⟩
    rw [hfilter, Finset.card_image_of_injOn (fun a ha b hb hab ↦ ?_), Nat.card_Icc]
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha' : a - 1 < r := by omega
    have hb' : b - 1 < r := by omega
    simp only [ha', hb', ↓reduceDIte] at hab
    have := congrArg Fin.val hab
    simp only [typeASimpleIndex_val] at this
    omega

/-- Every positive root index of `(typeARootSystem r hr, typeABase r hr)` belongs to
`posRootsFinset`. -/
theorem typeAPosRootIdx_mem_posRootsFinset {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    typeAPosRootIdx r i j hi hij hj ∈
      posRootsFinset (typeARootSystem r hr) (typeABase r hr) := by
  have hpos : (typeABase r hr).IsPos (typeAPosRootIdx r i j hi hij hj) := by
    rw [RootPairing.Base.isPos_iff, height_typeAPosRootIdx r hr hi hij hj]
    omega
  exact (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) _).mpr
    ((mem_posRoots (typeARootSystem r hr) (typeABase r hr) _).mpr hpos)

/-- Every element of `posRootsFinset (typeARootSystem r hr) (typeABase r hr)` is uniquely of the
form `typeAPosRootIdx r i j` with `1 ≤ i ≤ j ≤ r`. -/
theorem existsUnique_posRootIdx {α : Fin (DynkinType.A r).numRoots}
    (hα : α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr)) :
    ∃! p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ r},
      typeAPosRootIdx r p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 = α := by
  let q := (typeAIndexEquiv r).symm α
  have hlt : (q.val.1 : ℕ) < (q.val.2 : ℕ) := by
    by_contra hge
    have hle : (q.val.2 : ℕ) ≤ (q.val.1 : ℕ) := Nat.le_of_not_lt hge
    have hne : q.val.2 ≠ q.val.1 := q.2.symm
    have hlt' : (q.val.2 : ℕ) < (q.val.1 : ℕ) :=
      lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
    have hq2pos : 1 ≤ (q.val.2 : ℕ) + 1 := by omega
    have hq1le : (q.val.1 : ℕ) ≤ r := Nat.lt_succ_iff.mp q.val.1.isLt
    let β := typeAPosRootIdx r ((q.val.2 : ℕ) + 1) (q.val.1 : ℕ) hq2pos hlt' hq1le
    have hβpos : β ∈ posRoots (typeARootSystem r hr) (typeABase r hr) :=
      (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) β).mp
        (typeAPosRootIdx_mem_posRootsFinset r hr hq2pos hlt' hq1le)
    have hαpos : α ∈ posRoots (typeARootSystem r hr) (typeABase r hr) :=
      (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) α).mp hα
    have hneg : (typeARootSystem r hr).root α = -(typeARootSystem r hr).root β := by
      funext k
      rw [Pi.neg_apply, typeARootSystem_root_apply, typeARootSystem_root_apply]
      have h1 : numRootsEquiv r α = typeAIndexEquiv r q := by
        apply (typeAIndexEquiv r).symm.injective
        rw [Equiv.symm_apply_apply]
        rfl
      have h2 : numRootsEquiv r β =
          typeAIndexEquiv r ⟨(⟨(q.val.2 : ℕ), by omega⟩, ⟨(q.val.1 : ℕ), by omega⟩),
            by simp [Fin.ext_iff]; omega⟩ := by
        ext; rfl
      rw [h1, h2, root_typeAIndexEquiv, root_typeAIndexEquiv]
      simp only [Fin.eta, rankEquiv, Equiv.coe_fn_mk]
      push_cast
      ring
    have hneαβ : α ≠ β := by
      intro heq
      rw [heq] at hneg
      have h2zero : ((2 : ℚ) • (typeARootSystem r hr).root β) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr hneg
      have hzero : (typeARootSystem r hr).root β = 0 :=
        (smul_eq_zero.mp h2zero).resolve_left (by norm_num)
      have hpair : (typeARootSystem r hr).toLinearMap ((typeARootSystem r hr).root β)
          ((typeARootSystem r hr).coroot β) = 2 :=
        (typeARootSystem r hr).pairing_same β
      rw [hzero, map_zero, LinearMap.zero_apply] at hpair
      norm_num at hpair
    let S : Finset (Fin (DynkinType.A r).numRoots) := {α, β}
    have hS : S.Nonempty := ⟨α, Finset.mem_insert_self α _⟩
    have hsum_ne := sum_root_ne_zero_of_mem_posRoots (typeARootSystem r hr) (typeABase r hr) hS
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hαpos
        · rw [Finset.mem_singleton] at hx'
          exact hx' ▸ hβpos)
      (f := id)
    rw [Finset.sum_pair hneαβ] at hsum_ne
    simp only [id_eq, hneg, neg_add_cancel, ne_eq, not_true_eq_false] at hsum_ne
  refine ⟨⟨((q.val.1 : ℕ) + 1, (q.val.2 : ℕ)),
    by omega, by omega, Nat.lt_succ_iff.mp q.val.2.isLt⟩, ?_, ?_⟩
  · apply (typeAIndexEquiv r).symm.injective
    rw [typeAPosRootIdx, Equiv.symm_apply_apply]
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [q]
  · rintro ⟨⟨i, j⟩, hi, hij, hj⟩ heq
    have heq' := congrArg (typeAIndexEquiv r).symm heq
    rw [typeAPosRootIdx, Equiv.symm_apply_apply] at heq'
    have h1 := congrArg (fun x : TypeAIndex r ↦ (x.val.1 : ℕ)) heq'
    have h2 := congrArg (fun x : TypeAIndex r ↦ (x.val.2 : ℕ)) heq'
    dsimp only [q] at h1 h2
    have hi_eq : i = (((typeAIndexEquiv r).symm α).val.1 : ℕ) + 1 := by omega
    have hj_eq : j = (((typeAIndexEquiv r).symm α).val.2 : ℕ) := by omega
    refine Subtype.ext (Prod.ext hi_eq hj_eq)

/-- The highest root `\tilde{\alpha}` of `typeARootSystem r hr` equals `typeAPosRoot r hr 1 r`. -/
theorem typeAHighestRoot_eq_typeAPosRoot :
    typeAHighestRoot r hr = typeAPosRoot r hr 1 r le_rfl hr le_rfl := by
  let _ : Nonempty (Fin (DynkinType.A r).numRoots) :=
    ⟨⟨0, by change 0 < r * (r + 1); nlinarith⟩⟩
  have h1 : (typeABase r hr).height (typeAPosRootIdx r 1 r le_rfl hr le_rfl) = (r : ℤ) := by
    rw [height_typeAPosRootIdx]
    omega
  have hmax : (typeABase r hr).height (typeABase r hr).highestRoot ≤ (r : ℤ) := by
    have hpos := (typeABase r hr).isPos_highestRoot
    have hmem : (typeABase r hr).highestRoot ∈
        posRootsFinset (typeARootSystem r hr) (typeABase r hr) := by
      rw [mem_posRootsFinset, mem_posRoots]
      exact hpos
    obtain ⟨p, heq, _⟩ := existsUnique_posRootIdx r hr hmem
    have hp1 := p.2.1
    have hp2 := p.2.2.1
    have hp3 := p.2.2.2
    rw [← heq, height_typeAPosRootIdx]
    omega
  have hne : ¬((typeAPosRootIdx r 1 r le_rfl hr le_rfl) ≠ (typeABase r hr).highestRoot) := by
    intro hne
    have hlt := (typeABase r hr).height_lt_height_highestRoot hne
    omega
  push Not at hne
  rw [typeAHighestRoot, typeAPosRoot]
  exact congrArg (typeARootSystem r hr).root hne.symm

/-- Linear combination of the simple roots `\alpha_1, \dots, \alpha_r` with coefficients
`c : TypeAWeightSpace r`. -/
noncomputable def simpleRootSpan (c : TypeAWeightSpace r) : TypeAWeightSpace r :=
  ∑ k : Fin (DynkinType.A r).rank, c k • (typeARootSystem r hr).root (typeASimpleIndex r k)

/-- Definitional unfolding of `simpleRootSpan`. -/
theorem simpleRootSpan_def (c : TypeAWeightSpace r) :
    simpleRootSpan r hr c =
      ∑ k : Fin (DynkinType.A r).rank, c k • (typeARootSystem r hr).root (typeASimpleIndex r k) :=
  rfl

@[simp]
theorem simpleRootSpan_add (c₁ c₂ : TypeAWeightSpace r) :
    simpleRootSpan r hr (c₁ + c₂) = simpleRootSpan r hr c₁ + simpleRootSpan r hr c₂ := by
  funext k
  simp only [simpleRootSpan, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]

@[simp]
theorem simpleRootSpan_sub (c₁ c₂ : TypeAWeightSpace r) :
    simpleRootSpan r hr (c₁ - c₂) = simpleRootSpan r hr c₁ - simpleRootSpan r hr c₂ := by
  funext k
  simp only [simpleRootSpan, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib]

@[simp]
theorem simpleRootSpan_smul (a : ℚ) (c : TypeAWeightSpace r) :
    simpleRootSpan r hr (a • c) = a • simpleRootSpan r hr c := by
  funext k
  simp only [simpleRootSpan, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The simple roots of `typeARootSystem r hr` are linearly independent, so `simpleRootSpan` is
injective. -/
theorem simpleRootSpan_injective : Function.Injective (simpleRootSpan r hr) := by
  refine (injective_iff_map_eq_zero'
    ({ toFun := simpleRootSpan r hr
       map_zero' := by
         funext k
         unfold simpleRootSpan
         rw [Finset.sum_apply]
         exact Finset.sum_eq_zero fun c _ ↦ by rw [Pi.zero_apply, zero_smul, Pi.zero_apply]
       map_add' := simpleRootSpan_add r hr } :
      TypeAWeightSpace r →+ TypeAWeightSpace r)).mpr ?_
  intro c
  constructor
  · intro hc
    change simpleRootSpan r hr c = 0 at hc
    have hli : LinearIndependent ℚ
        (fun i : (typeABase r hr).support ↦ (typeARootSystem r hr).root i.1) := by
      convert (typeABase r hr).toWeightBasis.linearIndependent using 1
      funext i x
      exact congrFun ((typeABase r hr).toWeightBasis_apply i).symm x
    have hmem : ∀ k : Fin (DynkinType.A r).rank,
        (numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)) ∈ (typeABase r hr).support := by
      intro k
      rw [mem_typeABase_support_iff, val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv]
      exact k.isLt
    have hsum : ∑ i : (typeABase r hr).support,
        (if h : (i.1 : ℕ) < r then c ((rankEquiv r).symm ⟨i.1, h⟩) else 0) •
          (typeARootSystem r hr).root i.1 = 0 := by
      have hbij : ∑ i : (typeABase r hr).support,
          (if h : (i.1 : ℕ) < r then c ((rankEquiv r).symm ⟨i.1, h⟩) else 0) •
            (typeARootSystem r hr).root i.1 =
          simpleRootSpan r hr c := by
        refine Finset.sum_nbij'
          (fun i : (typeABase r hr).support ↦
            (rankEquiv r).symm ⟨(i.1 : ℕ), (mem_typeABase_support_iff r hr i.1).mp i.2⟩)
          (fun k : Fin (DynkinType.A r).rank ↦
            ⟨(numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)), hmem k⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun i _ ↦ Subtype.ext (Fin.ext (by
            rw [val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv, val_rankEquiv_symm])))
          (fun k _ ↦ Fin.ext (by
            rw [val_rankEquiv_symm, val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv]))
          (fun i _ ↦ by
            have hi := (mem_typeABase_support_iff r hr i.1).mp i.2
            simp only [hi, ↓reduceDIte]
            refine congrArg (fun idx ↦ c ((rankEquiv r).symm ⟨(i.1 : ℕ), hi⟩) •
              (typeARootSystem r hr).root idx) (Fin.ext ?_)
            have harg : (⟨(((rankEquiv r).symm ⟨(i.1 : ℕ), hi⟩ :
                Fin (DynkinType.A r).rank) : ℕ), hi⟩ : Fin r) = ⟨(i.1 : ℕ), hi⟩ :=
              Fin.ext (val_rankEquiv_symm r ⟨(i.1 : ℕ), hi⟩)
            change (i.1 : ℕ) = (typeASimpleIndex r
              ⟨(((rankEquiv r).symm ⟨(i.1 : ℕ), hi⟩ : Fin (DynkinType.A r).rank) : ℕ), hi⟩ : ℕ)
            rw [harg, typeASimpleIndex_val])
      rw [hbij, hc]
    have hzero := Fintype.linearIndependent_iff.mp hli
      (fun i : (typeABase r hr).support ↦
        if h : (i.1 : ℕ) < r then c ((rankEquiv r).symm ⟨i.1, h⟩) else 0) hsum
    funext k
    have hk := hzero ⟨(numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)), hmem k⟩
    have hlt : (((numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)) :
        Fin (DynkinType.A r).numRoots) : ℕ) < r := by
      rw [val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv]
      exact k.isLt
    split_ifs at hk with hnot
    · have hkeq : (rankEquiv r).symm
          ⟨(((numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)) :
            Fin (DynkinType.A r).numRoots) : ℕ), hnot⟩ = k := Fin.ext (by
        rw [val_rankEquiv_symm, val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv])
      rwa [hkeq] at hk
    · exact absurd hlt hnot
  · rintro rfl
    funext k
    change simpleRootSpan r hr 0 k = 0
    unfold simpleRootSpan
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [Pi.zero_apply, zero_smul, Pi.zero_apply]

/-- Difference of two classical basis vectors `e_a - e_b` (`a, b ≤ r`) expanded in the simple
roots `\alpha_1, \dots, \alpha_r`. -/
theorem typeAStdBasisWeight_sub_eq_simpleRootSpan {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) :
    typeAStdBasisWeight r a - typeAStdBasisWeight r b =
      simpleRootSpan r hr (fun k ↦
        (if (k : ℕ) + 1 ≤ b then (1 : ℚ) else 0) - (if (k : ℕ) + 1 ≤ a then 1 else 0)) := by
  have h0 : ∀ m : ℕ, m ≤ r →
      typeAStdBasisWeight r 0 - typeAStdBasisWeight r m =
        simpleRootSpan r hr (fun k ↦ if (k : ℕ) + 1 ≤ m then (1 : ℚ) else 0) := by
    intro m hm
    induction m with
    | zero =>
      funext k
      unfold simpleRootSpan
      rw [Finset.sum_apply, sub_self, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
      have h0c : (fun k : Fin (DynkinType.A r).rank ↦
          if (k : ℕ) + 1 ≤ 0 then (1 : ℚ) else 0) c = 0 := by
        dsimp only
        split_ifs with hle
        · exfalso; omega
        · rfl
      rw [h0c, zero_smul, Pi.zero_apply]
    | succ m ih =>
      have hm' : m ≤ r := by omega
      let idx : Fin (DynkinType.A r).rank := (rankEquiv r).symm ⟨m, hm⟩
      have hstep : typeAStdBasisWeight r m - typeAStdBasisWeight r (m + 1) =
          (typeARootSystem r hr).root ((numRootsEquiv r).symm (typeASimpleIndex r ⟨m, hm⟩)) := by
        have h1 := typeASimpleRoot_eq_typeAPosRoot r hr (hm1 := by omega) (hmr := hm)
        have h2 := typeAPosRoot_eq_sub_stdBasis r hr (by omega) le_rfl hm
        rw [typeASimpleRoot] at h1
        have h3 := h1.trans h2
        simp only [Nat.add_sub_cancel] at h3
        exact h3.symm
      have hfun : (fun k : Fin (DynkinType.A r).rank ↦
            if (k : ℕ) + 1 ≤ m + 1 then (1 : ℚ) else 0) =
          (fun k : Fin (DynkinType.A r).rank ↦
            if (k : ℕ) + 1 ≤ m then (1 : ℚ) else 0) +
            Pi.single idx (1 : ℚ) := by
        funext k
        have hk : (k : ℕ) < r := k.isLt
        have hidx_val : (idx : ℕ) = m := val_rankEquiv_symm r ⟨m, hm⟩
        simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff, hidx_val]
        split_ifs <;> norm_num at * <;> omega
      have hsingle : simpleRootSpan r hr (Pi.single idx (1 : ℚ)) =
          (typeARootSystem r hr).root ((numRootsEquiv r).symm (typeASimpleIndex r ⟨m, hm⟩)) := by
        funext l
        simp only [simpleRootSpan, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single idx]
        · rw [Pi.single_eq_same, one_mul]
          congr 2
        · intro b _ hbne
          rw [Pi.single_eq_of_ne hbne, zero_mul]
        · intro hnot
          exact absurd (Finset.mem_univ idx) hnot
      calc
        typeAStdBasisWeight r 0 - typeAStdBasisWeight r (m + 1)
            = (typeAStdBasisWeight r 0 - typeAStdBasisWeight r m) +
                (typeAStdBasisWeight r m - typeAStdBasisWeight r (m + 1)) := by abel
        _ = simpleRootSpan r hr (fun k ↦ if (k : ℕ) + 1 ≤ m then (1 : ℚ) else 0) +
              (typeARootSystem r hr).root
                ((numRootsEquiv r).symm (typeASimpleIndex r ⟨m, hm⟩)) := by
              rw [ih hm', hstep]
        _ = simpleRootSpan r hr (fun k ↦ if (k : ℕ) + 1 ≤ m + 1 then (1 : ℚ) else 0) := by
              rw [hfun, simpleRootSpan_add, hsingle]
  calc
    typeAStdBasisWeight r a - typeAStdBasisWeight r b
        = (typeAStdBasisWeight r 0 - typeAStdBasisWeight r b) -
            (typeAStdBasisWeight r 0 - typeAStdBasisWeight r a) := by abel
    _ = simpleRootSpan r hr (fun k ↦ if (k : ℕ) + 1 ≤ b then (1 : ℚ) else 0) -
          simpleRootSpan r hr (fun k ↦ if (k : ℕ) + 1 ≤ a then (1 : ℚ) else 0) := by
          rw [h0 b hb, h0 a ha]
    _ = simpleRootSpan r hr (fun k ↦
          (if (k : ℕ) + 1 ≤ b then (1 : ℚ) else 0) - (if (k : ℕ) + 1 ≤ a then 1 else 0)) := by
          rw [← simpleRootSpan_sub]
          rfl

/-- Simple reflection `s_m` (`m : Fin r`) acts on `typeAStdBasisWeight r a` (`a : Fin (r + 1)`)
by swapping coordinates `m.castSucc` and `m.succ`. -/
private theorem simpleRefl_smul_typeAStdBasisWeight (m : Fin r) (a : Fin (r + 1)) :
    RootPairing.weylGroup.ofIdx (typeARootSystem r hr)
        ((numRootsEquiv r).symm (typeASimpleIndex r m)) •
        typeAStdBasisWeight r (a : ℕ) =
      typeAStdBasisWeight r ((Equiv.swap m.castSucc m.succ a : Fin (r + 1)) : ℕ) := by
  let rIdx : Fin (DynkinType.A r).numRoots := (numRootsEquiv r).symm (typeASimpleIndex r m)
  change RootPairing.weylGroup.ofIdx (typeARootSystem r hr) rIdx •
      typeAStdBasisWeight r (a : ℕ) = _
  rw [RootPairing.weylGroup.ofIdx_smul]
  change (typeARootSystem r hr).reflection rIdx (typeAStdBasisWeight r (a : ℕ)) = _
  rw [RootPairing.reflection_apply]
  let idx : Fin (DynkinType.A r).rank := (rankEquiv r).symm m
  have hcoroot : (typeARootSystem r hr).coroot' rIdx
      (typeAStdBasisWeight r (a : ℕ)) = typeAStdBasisWeight r (a : ℕ) idx := by
    dsimp only [RootPairing.coroot', LinearMap.flip_apply]
    rw [typeARootSystem_toLinearMap]
    have hci : (typeARootSystem r hr).coroot rIdx = Pi.single idx (1 : ℚ) := by
      funext l
      rw [typeARootSystem_coroot_apply]
      have hidx : numRootsEquiv r rIdx = typeASimpleIndex r m :=
        Equiv.apply_symm_apply (numRootsEquiv r) _
      rw [hidx, coroot_typeASimpleIndex]
      simp only [Pi.single_apply, idx, rankEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Fin.ext_iff]
      split_ifs <;> rfl
    rw [hci, dotProduct_single, mul_one]
  have hroot : (typeARootSystem r hr).root rIdx =
      typeAStdBasisWeight r (m : ℕ) - typeAStdBasisWeight r ((m : ℕ) + 1) := by
    have h1 := typeASimpleRoot_eq_typeAPosRoot r hr (hm1 := by omega) (hmr := m.isLt)
    have h2 := typeAPosRoot_eq_sub_stdBasis r hr (by omega) le_rfl m.isLt
    rw [typeASimpleRoot] at h1
    have h3 := h1.trans h2
    simp only [Nat.succ_sub_one] at h3
    exact h3
  rw [hcoroot, hroot]
  funext k
  obtain ⟨l, rfl⟩ := (rankEquiv r).symm.surjective k
  have hl : (l : ℕ) < r := l.isLt
  have hm : (m : ℕ) < r := m.isLt
  have hl_val : (((rankEquiv r).symm l : Fin (DynkinType.A r).rank) : ℕ) = (l : ℕ) :=
    val_rankEquiv_symm r l
  have hidx_val : (idx : ℕ) = (m : ℕ) := val_rankEquiv_symm r m
  have hm_cast : (m.castSucc : ℕ) = (m : ℕ) := rfl
  have hm_succ : (m.succ : ℕ) = (m : ℕ) + 1 := rfl
  simp only [typeAStdBasisWeight, Equiv.swap_apply_def, Fin.ext_iff, hm_cast, hm_succ,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hl_val, hidx_val]
  by_cases ham0 : (a : ℕ) = (m : ℕ)
  · simp [ham0]
  · by_cases ham1 : (a : ℕ) = (m : ℕ) + 1
    · simp [ham1]
    · simp [ham0, ham1]

/-- Every Weyl group element `w` acts on `typeAStdBasisWeight r a` via the permutation
`typeAWeylPermEquiv r hr w`. -/
theorem weylGroup_smul_typeAStdBasisWeight (w : (typeARootSystem r hr).weylGroup)
    (a : Fin (r + 1)) :
    w • typeAStdBasisWeight r (a : ℕ) =
      typeAStdBasisWeight r ((typeAWeylPermEquiv r hr w a : Fin (r + 1)) : ℕ) := by
  have hw : w ∈ Subgroup.closure (Set.range fun i : (typeABase r hr).support ↦
      RootPairing.weylGroup.ofIdx (typeARootSystem r hr) (i : Fin (DynkinType.A r).numRoots)) := by
    rw [← weylGroup_eq_closure_simple (typeARootSystem r hr) (typeABase r hr)]
    exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction generalizing a with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    dsimp only
    have hi := (mem_typeABase_support_iff r hr i.1).mp i.2
    let m : Fin r := ⟨(i.1 : ℕ), hi⟩
    have him : i.1 = (numRootsEquiv r).symm (typeASimpleIndex r m) :=
      Fin.ext (by rw [val_numRootsEquiv_symm, typeASimpleIndex_val])
    rw [him, simpleRefl_smul_typeAStdBasisWeight r hr m a, typeAWeylPermEquiv]
    have him2 : ((numRootsEquiv r).symm (typeASimpleIndex r m) :
        Fin (DynkinType.A r).numRoots) = typeASimpleIndex r m := rfl
    rw [him2, typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex]
  | one =>
    simp only [one_smul, map_one, Equiv.Perm.coe_one, id_eq]
  | mul u v _ _ ihu ihv =>
    rw [mul_smul, ihv, ihu, map_mul, Equiv.Perm.mul_apply]
  | inv u _ ihu =>
    have h1 := ihu ((typeAWeylPermEquiv r hr u)⁻¹ a)
    have h2 : (typeAWeylPermEquiv r hr u) ((typeAWeylPermEquiv r hr u)⁻¹ a) = a := by simp
    rw [h2] at h1
    rw [← h1, inv_smul_smul, map_inv]

/-- Explicit model for the Weyl vector `\rho` of `typeARootSystem r hr`. -/
theorem weylVector_typeARootSystem_eq :
    weylVector (typeARootSystem r hr) (typeABase r hr) =
      ∑ a ∈ Finset.range (r + 1), ((r - a : ℕ) : ℚ) • typeAStdBasisWeight r a := by
  funext k
  have hk : (k : ℕ) < r := k.isLt
  let rIdx : Fin (DynkinType.A r).numRoots :=
    (numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k))
  have hk_mem : rIdx ∈ (typeABase r hr).support := by
    rw [mem_typeABase_support_iff, val_numRootsEquiv_symm, typeASimpleIndex_val, val_rankEquiv]
    exact hk
  have hcoroot := coroot'_weylVector (typeARootSystem r hr) (typeABase r hr) hk_mem
  have hcoroot_val : (typeARootSystem r hr).coroot' rIdx
      (weylVector (typeARootSystem r hr) (typeABase r hr)) =
      weylVector (typeARootSystem r hr) (typeABase r hr) k := by
    dsimp only [RootPairing.coroot', LinearMap.flip_apply]
    rw [typeARootSystem_toLinearMap]
    have hci : (typeARootSystem r hr).coroot rIdx = Pi.single k (1 : ℚ) := by
      funext l
      rw [typeARootSystem_coroot_apply]
      have hidx : numRootsEquiv r rIdx = typeASimpleIndex r (rankEquiv r k) :=
        Equiv.apply_symm_apply (numRootsEquiv r) _
      rw [hidx, coroot_typeASimpleIndex]
      simp only [Pi.single_apply, rankEquiv, Equiv.coe_fn_mk, Fin.ext_iff]
      split_ifs <;> rfl
    rw [hci, dotProduct_single, mul_one]
  rw [hcoroot_val] at hcoroot
  rw [hcoroot]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, typeAStdBasisWeight, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (r + 1)) (k : ℕ) (fun a ↦ ((r - a : ℕ) : ℚ)),
    Finset.sum_ite_eq' (Finset.range (r + 1)) ((k : ℕ) + 1) (fun a ↦ ((r - a : ℕ) : ℚ))]
  have hk1 : (k : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hk2 : (k : ℕ) + 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  simp only [hk1, hk2, ↓reduceIte]
  have hsub : ((r - (k : ℕ) : ℕ) : ℚ) - ((r - ((k : ℕ) + 1) : ℕ) : ℚ) = 1 := by
    have : r - (k : ℕ) = (r - ((k : ℕ) + 1)) + 1 := by omega
    rw [this]
    push_cast
    ring
  exact hsub.symm

/-- The simple-root coordinates of `w • (\tilde{\alpha} + \rho) - \rho - \mu` for
`\mu = \alpha_i + \dots + \alpha_j` in terms of the permutation
`\sigma = typeAWeylPermEquiv r hr w`. -/
theorem weylDotAction_highestRoot_sub_eq_simpleRootSpan
    (w : (typeARootSystem r hr).weylGroup) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr i j hi hij hj =
      simpleRootSpan r hr fun k ↦
        let σ := typeAWeylPermEquiv r hr w
        let m : ℕ := (k : ℕ) + 1
        ((if m ≤ (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) then (1 : ℚ) else 0) -
            (if m ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) then 1 else 0)) -
          (((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m).sum
              (fun a ↦ (a : ℕ)) : ℤ) -
            ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).sum
              (fun a ↦ (a : ℕ)) : ℤ)) -
          (if i ≤ m ∧ m ≤ j then 1 else 0) := by
  let σ := typeAWeylPermEquiv r hr w
  have hw_high : w • typeAHighestRoot r hr =
      simpleRootSpan r hr fun k ↦
        (if (k : ℕ) + 1 ≤ (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) then (1 : ℚ) else 0) -
          (if (k : ℕ) + 1 ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) then 1 else 0) := by
    rw [typeAHighestRoot_eq_typeAPosRoot, typeAPosRoot_eq_sub_stdBasis, smul_sub]
    change w • typeAStdBasisWeight r ((⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) : ℕ) -
      w • typeAStdBasisWeight r ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) : ℕ) = _
    rw [weylGroup_smul_typeAStdBasisWeight, weylGroup_smul_typeAStdBasisWeight,
      typeAStdBasisWeight_sub_eq_simpleRootSpan r hr
        (Nat.lt_succ_iff.mp (σ ⟨0, _⟩).isLt) (Nat.lt_succ_iff.mp (σ ⟨r, _⟩).isLt)]
  have hspan_sum : ∀ (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → TypeAWeightSpace r),
      (∑ x ∈ s, simpleRootSpan r hr (f x)) = simpleRootSpan r hr (∑ x ∈ s, f x) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      funext k
      simp only [Finset.sum_empty, simpleRootSpan, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, zero_mul, Finset.sum_const_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← simpleRootSpan_add, Finset.sum_insert ha]
  have hw_rho : w • weylVector (typeARootSystem r hr) (typeABase r hr) -
      weylVector (typeARootSystem r hr) (typeABase r hr) =
      simpleRootSpan r hr fun k ↦
        let m : ℕ := (k : ℕ) + 1;
        -(((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m).sum
            (fun a ↦ (a : ℕ)) : ℤ) -
          ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).sum
            (fun a ↦ (a : ℕ)) : ℤ)) := by
    rw [weylVector_typeARootSystem_eq,
      ← Fin.sum_univ_eq_sum_range
        (fun a : ℕ ↦ ((r - a : ℕ) : ℚ) • typeAStdBasisWeight r a),
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∑ a : Fin (r + 1),
        (w • (((r - (a : ℕ) : ℕ) : ℚ) • typeAStdBasisWeight r (a : ℕ)) -
          ((r - (a : ℕ) : ℕ) : ℚ) • typeAStdBasisWeight r (a : ℕ)) =
        ∑ a : Fin (r + 1),
          simpleRootSpan r hr fun k ↦
            ((r - (a : ℕ) : ℕ) : ℚ) *
              ((if (k : ℕ) + 1 ≤ (a : ℕ) then (1 : ℚ) else 0) -
                (if (k : ℕ) + 1 ≤ (σ a : ℕ) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_comm, ← smul_sub, weylGroup_smul_typeAStdBasisWeight,
        typeAStdBasisWeight_sub_eq_simpleRootSpan r hr
          (Nat.lt_succ_iff.mp (σ a).isLt) (Nat.lt_succ_iff.mp a.isLt),
        ← simpleRootSpan_smul]
      rfl
    rw [hterm, hspan_sum]
    congr 1
    funext k
    dsimp only
    set m : ℕ := (k : ℕ) + 1
    have hsplit : ∀ a : Fin (r + 1),
        ((r - (a : ℕ) : ℕ) : ℚ) *
          ((if m ≤ (a : ℕ) then (1 : ℚ) else 0) - (if m ≤ (σ a : ℕ) then 1 else 0)) =
        (r : ℚ) * ((if m ≤ (a : ℕ) then (1 : ℚ) else 0) - (if m ≤ (σ a : ℕ) then 1 else 0)) -
          (((a : ℕ) : ℚ) * (if (σ a : ℕ) < m then (1 : ℚ) else 0) -
            ((a : ℕ) : ℚ) * (if (a : ℕ) < m then (1 : ℚ) else 0)) := by
      intro a
      have ha : ((r - (a : ℕ) : ℕ) : ℚ) = (r : ℚ) - ((a : ℕ) : ℚ) :=
        Nat.cast_sub (Nat.lt_succ_iff.mp a.isLt)
      rw [ha]
      have h1 : (if m ≤ (a : ℕ) then (1 : ℚ) else 0) - (if m ≤ (σ a : ℕ) then 1 else 0) =
          (if (σ a : ℕ) < m then (1 : ℚ) else 0) - (if (a : ℕ) < m then 1 else 0) := by
        split_ifs <;> norm_num at * <;> omega
      rw [h1]
      ring
    have hsum_split : (∑ a : Fin (r + 1),
          ((r - (a : ℕ) : ℕ) : ℚ) *
            ((if m ≤ (a : ℕ) then (1 : ℚ) else 0) - (if m ≤ (σ a : ℕ) then 1 else 0))) =
        ∑ a : Fin (r + 1),
          ((r : ℚ) * ((if m ≤ (a : ℕ) then (1 : ℚ) else 0) - (if m ≤ (σ a : ℕ) then 1 else 0)) -
            (((a : ℕ) : ℚ) * (if (σ a : ℕ) < m then (1 : ℚ) else 0) -
              ((a : ℕ) : ℚ) * (if (a : ℕ) < m then (1 : ℚ) else 0))) :=
      Finset.sum_congr rfl fun a _ ↦ hsplit a
    rw [Finset.sum_apply, hsum_split, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun b : Fin (r + 1) ↦ if m ≤ (b : ℕ) then (1 : ℚ) else 0),
      sub_self, mul_zero, zero_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    push_cast
    rfl
  have hmu : typeAPosRoot r hr i j hi hij hj =
      simpleRootSpan r hr fun k ↦
        if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℚ) else 0 := by
    rw [typeAPosRoot_eq_sub_stdBasis,
      typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) hj]
    congr 1
    funext k
    have hk : (k : ℕ) < r := k.isLt
    split_ifs <;> norm_num at * <;> omega
  calc
    w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr i j hi hij hj
        = (w • typeAHighestRoot r hr +
            (w • weylVector (typeARootSystem r hr) (typeABase r hr) -
              weylVector (typeARootSystem r hr) (typeABase r hr))) -
          typeAPosRoot r hr i j hi hij hj := by
          rw [smul_add]
          abel
    _ = simpleRootSpan r hr _ := by
          rw [hw_high, hw_rho, hmu, ← simpleRootSpan_add, ← simpleRootSpan_sub]
          congr 1
          funext k
          simp only [Pi.sub_apply, Pi.add_apply]
          ring

end TypeASetup

end Papers.arxiv_2312_09986
