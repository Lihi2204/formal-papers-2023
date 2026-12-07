module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2307_03023.SubmanifoldsAndRenyi
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Mixed Hessian Bilinear Forms, Signature Condition, and Sylvester Diagonalization

This module formalizes the differential-geometric and quadratic-form constructions from
Sections 2 and 4 of Nenna and Pegon (2024):

* Nontrivial bipartitions $P$ of $\{1, \dots, m\}$ (`Bipartition m`), their separation relation
  `Bipartition.separates`, total cardinality $|P| = 2^{m-1} - 1$, and pair-separation count
  $|\{p \in P \mid p \text{ separates } i, j\}| = 2^{m-2}$ for $i \ne j$.
* Local chart mixed second derivatives $D^2_{x_i x_j} c$ (`mixedHessianBlock`), bipartition
  bilinear forms $g_p = D^2_{p_- p_+} c + D^2_{p_+ p_-} c$ (`mixedHessianForm`), their convex
  hull $G_c$ (`inConvexHullMixedForms`), and the uniform average $\overline{g}$
  (`uniformMixedForm`).
* Inertia triple $(d^+(g), d^-(g), d^0(g))$ (`formSigPos`, `formSigNeg`, `formSigZero`),
  Sylvester diagonalization (`exists_linearEquiv_diagonal_signature`), $C^2$ chart-change
  invariance (`formSigPos_congr_chart`), the upper bound $d^+(g) \le \sum_i d_i - \max_i d_i$
  (`formSigPos_le_sum_dim_sub_max_dim`), the two-marginal signature formula $(r, r, d_1 + d_2 - 2r)$
  (`signature_two_marginals`), and the positive signature condition $(\mathrm{PS}(\kappa))$
  (`PositiveSignatureCondition`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2307_03023

/-! ### Nontrivial Bipartitions of `{0, ..., m - 1}` -/

section Bipartitions

/-- An unordered nontrivial bipartition `{left, right}` of `Fin m` into two nonempty disjoint
subsets, canonically represented by requiring `0 ∈ left` and `left ≠ Finset.univ`. -/
structure Bipartition (m : ℕ) where
  /-- The side of the bipartition containing `0 : Fin m`. -/
  left : Finset (Fin m)
  /-- `0 : Fin m` lies in `left` to select a canonical representative of `{left, right}`. -/
  zero_mem_left : ∃ h0 : 0 < m, (⟨0, h0⟩ : Fin m) ∈ left
  /-- The complement `right = leftᶜ` is nonempty. -/
  left_ne_univ : left ≠ Finset.univ

/-- The complementary side `right = leftᶜ` of a bipartition. -/
def Bipartition.right {m : ℕ} (p : Bipartition m) : Finset (Fin m) :=
  p.leftᶜ

/-- Definitional unfolding of `Bipartition.right`. -/
theorem Bipartition.right_def {m : ℕ} (p : Bipartition m) : p.right = p.leftᶜ :=
  rfl

@[ext]
theorem Bipartition.ext {m : ℕ} {p q : Bipartition m} (h : p.left = q.left) : p = q := by
  cases p
  cases q
  simp only [Bipartition.mk.injEq] at h ⊢
  exact h

instance instDecidableEqBipartition (m : ℕ) : DecidableEq (Bipartition m) :=
  fun p q ↦ decidable_of_iff (p.left = q.left) Bipartition.ext_iff.symm

lemma Bipartition.left_nonempty {m : ℕ} (p : Bipartition m) : p.left.Nonempty :=
  let ⟨h0, hm⟩ := p.zero_mem_left
  ⟨⟨0, h0⟩, hm⟩

lemma Bipartition.right_nonempty {m : ℕ} (p : Bipartition m) : p.right.Nonempty := by
  rw [Bipartition.right_def, Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
  exact p.left_ne_univ

lemma Bipartition.disjoint_left_right {m : ℕ} (p : Bipartition m) : Disjoint p.left p.right :=
  disjoint_compl_right

lemma Bipartition.left_union_right {m : ℕ} (p : Bipartition m) : p.left ∪ p.right = Finset.univ :=
  Finset.union_compl p.left

@[simp]
lemma Bipartition.mem_right_iff {m : ℕ} (p : Bipartition m) (i : Fin m) :
    i ∈ p.right ↔ i ∉ p.left :=
  Finset.mem_compl

/-- A bipartition `p` separates `i` and `j` when one belongs to `p.left` and the other to
`p.right`. -/
def Bipartition.separates {m : ℕ} (p : Bipartition m) (i j : Fin m) : Prop :=
  (i ∈ p.left ∧ j ∈ p.right) ∨ (i ∈ p.right ∧ j ∈ p.left)

/-- Definitional unfolding of `Bipartition.separates`. -/
theorem Bipartition.separates_def {m : ℕ} (p : Bipartition m) (i j : Fin m) :
    p.separates i j ↔ (i ∈ p.left ∧ j ∈ p.right) ∨ (i ∈ p.right ∧ j ∈ p.left) :=
  Iff.rfl

instance instDecidableBipartitionSeparates {m : ℕ} (p : Bipartition m) (i j : Fin m) :
    Decidable (p.separates i j) :=
  inferInstanceAs (Decidable ((i ∈ p.left ∧ j ∈ p.right) ∨ (i ∈ p.right ∧ j ∈ p.left)))

lemma Bipartition.separates_iff_xor {m : ℕ} (p : Bipartition m) (i j : Fin m) :
    p.separates i j ↔ (i ∈ p.left ↔ j ∉ p.left) := by
  simp only [Bipartition.separates_def, Bipartition.mem_right_iff]
  tauto

lemma Bipartition.separates_comm {m : ℕ} (p : Bipartition m) (i j : Fin m) :
    p.separates i j ↔ p.separates j i := by
  simp only [Bipartition.separates_iff_xor]
  tauto

lemma Bipartition.not_separates_self {m : ℕ} (p : Bipartition m) (i : Fin m) :
    ¬ p.separates i i := by
  simp [Bipartition.separates_iff_xor]

/-- Canonical equivalence between nontrivial bipartitions of `Fin (k + 1)` and proper subsets
of `Fin k`. -/
noncomputable def bipartitionSuccEquiv (k : ℕ) :
    Bipartition (k + 1) ≃ {S : Finset (Fin k) // S ≠ Finset.univ} where
  toFun p :=
    ⟨p.left.preimage Fin.succ (Fin.succ_injective k).injOn, by
      intro huniv
      apply p.left_ne_univ
      ext i
      simp only [Finset.mem_univ, iff_true]
      cases i using Fin.cases with
      | zero => exact p.zero_mem_left.2
      | succ j =>
        have hj : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
        rw [← huniv, Finset.mem_preimage] at hj
        exact hj⟩
  invFun S :=
    ⟨insert 0 (S.1.map ⟨Fin.succ, Fin.succ_injective k⟩),
      ⟨Nat.succ_pos k, Finset.mem_insert_self 0 _⟩,
      by
        intro huniv
        apply S.2
        ext j
        simp only [Finset.mem_univ, iff_true]
        have hj : j.succ ∈ insert (0 : Fin (k + 1)) (S.1.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
          rw [huniv]
          exact Finset.mem_univ j.succ
        rcases Finset.mem_insert.mp hj with h0 | hmem
        · exact absurd h0 (Fin.succ_ne_zero j)
        · rw [Finset.mem_map] at hmem
          rcases hmem with ⟨a, ha, ha_eq⟩
          exact Fin.succ_injective k ha_eq ▸ ha⟩
  left_inv p := by
    ext i
    rw [Finset.mem_insert, Finset.mem_map]
    cases i using Fin.cases with
    | zero =>
      simp only [Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false, or_false,
        true_iff]
      exact p.zero_mem_left.2
    | succ j =>
      simp only [Function.Embedding.coeFn_mk, Fin.succ_ne_zero, Fin.succ_inj, exists_eq_right,
        Finset.mem_preimage, false_or]
  right_inv S := by
    ext j
    rw [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map]
    simp

noncomputable instance instFintypeBipartition (m : ℕ) : Fintype (Bipartition m) := by
  classical
  exact match m with
  | 0 =>
    { elems := ∅
      complete := fun p ↦ absurd p.zero_mem_left.1 (Nat.lt_irrefl 0) }
  | k + 1 => Fintype.ofEquiv {S : Finset (Fin k) // S ≠ Finset.univ} (bipartitionSuccEquiv k).symm

/-- The number of nontrivial bipartitions of `Fin m` is `2 ^ (m - 1) - 1`. -/
theorem card_bipartition (m : ℕ) : Fintype.card (Bipartition m) = 2 ^ (m - 1) - 1 := by
  cases m with
  | zero =>
    have hempty : IsEmpty (Bipartition 0) := ⟨fun p ↦ absurd p.zero_mem_left.1 (Nat.lt_irrefl 0)⟩
    simp
  | succ k =>
    rw [Fintype.card_congr (bipartitionSuccEquiv k), Fintype.card_subtype_compl]
    simp [Fintype.card_finset, Fintype.card_fin]

private def subsetNotMemEquiv {k : ℕ} (b : Fin k) :
    {S : Finset (Fin k) // b ∉ S} ≃ Finset {x : Fin k // x ≠ b} where
  toFun S := S.1.subtype (fun x ↦ x ≠ b)
  invFun T :=
    ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, by
      rw [Finset.mem_map]
      rintro ⟨x, _, hxb⟩
      exact x.2 hxb⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, fun hxb ↦ S.2 (hxb ▸ hx)⟩, hx, rfl⟩⟩
  right_inv T := by
    ext x
    simp

private def subsetXorEquiv {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    {S : Finset (Fin k) // (a ∈ S ↔ b ∉ S)} ≃ Finset {x : Fin k // x ≠ a} where
  toFun S := S.1.subtype (fun x ↦ x ≠ a)
  invFun T :=
    let base : Finset (Fin k) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    ⟨if b ∈ base then base else insert a base, by
      have ha_not : a ∉ base := by
        rw [Finset.mem_map]
        rintro ⟨x, _, hxa⟩
        exact x.2 hxa
      split_ifs with hb
      · simp [ha_not, hb]
      · simp [hab.symm, hb]⟩
  left_inv S := by
    ext x
    dsimp only
    split_ifs with hb
    · rw [Finset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Finset.mem_subtype] at hy
        exact hy
      · intro hx
        rw [Finset.mem_map] at hb
        rcases hb with ⟨y, hy, hyb⟩
        rw [Finset.mem_subtype] at hy
        have hbS : b ∈ S.1 := hyb ▸ hy
        have ha_not : a ∉ S.1 := fun haS ↦ (S.2.mp haS) hbS
        have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
        refine ⟨⟨x, hxa⟩, ?_, rfl⟩
        rw [Finset.mem_subtype]
        exact hx
    · rw [Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · have hb_not : b ∉ S.1 := fun hbS ↦ by
            apply hb
            rw [Finset.mem_map]
            refine ⟨⟨b, hab.symm⟩, ?_, rfl⟩
            rw [Finset.mem_subtype]
            exact hbS
          exact S.2.mpr hb_not
        · rw [Finset.mem_subtype] at hy
          exact hy
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · refine Or.inr ⟨⟨x, hxa⟩, ?_, rfl⟩
          rw [Finset.mem_subtype]
          exact hx
  right_inv T := by
    ext x
    dsimp only
    rw [Finset.mem_subtype]
    split_ifs
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · simp only [Finset.mem_insert, x.2, false_or, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- For `2 ≤ m` and distinct indices `i ≠ j`, exactly `2 ^ (m - 2)` nontrivial bipartitions
separate `i` and `j`. -/
theorem card_bipartition_separates {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    (Finset.univ.filter fun p : Bipartition m ↦ p.separates i j).card = 2 ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hk_eq : 2 + k - 2 = k := by omega
  rw [hk_eq]
  let m' := k + 1
  have hm'_eq : 2 + k = m' + 1 := by omega
  revert i j
  rw [hm'_eq]
  have card_zero_succ : ∀ b : Fin m',
      Fintype.card {p : Bipartition (m' + 1) // p.separates 0 b.succ} = 2 ^ k := by
    intro b
    let e1 : {p : Bipartition (m' + 1) // p.separates 0 b.succ} ≃
        {S : Finset (Fin m') // b ∉ S} :=
      { toFun := fun p ↦
          ⟨(bipartitionSuccEquiv m' p.1).1, by
            have hsep := (p.1.separates_iff_xor 0 b.succ).mp p.2
            have h0 : (0 : Fin (m' + 1)) ∈ p.1.left := p.1.zero_mem_left.2
            have hb_not : b.succ ∉ p.1.left := hsep.mp h0
            simpa [bipartitionSuccEquiv] using hb_not⟩
        invFun := fun S ↦
          have hS_ne : S.1 ≠ Finset.univ := fun huniv ↦ S.2 (huniv ▸ Finset.mem_univ b)
          ⟨(bipartitionSuccEquiv m').symm ⟨S.1, hS_ne⟩, by
            rw [Bipartition.separates_iff_xor]
            have h0 : (0 : Fin (m' + 1)) ∈ ((bipartitionSuccEquiv m').symm ⟨S.1, hS_ne⟩).left :=
              ((bipartitionSuccEquiv m').symm ⟨S.1, hS_ne⟩).zero_mem_left.2
            have hb_not : b.succ ∉ ((bipartitionSuccEquiv m').symm ⟨S.1, hS_ne⟩).left := by
              simp [bipartitionSuccEquiv, S.2]
            exact iff_of_true h0 hb_not⟩
        left_inv := fun p ↦ Subtype.ext ((bipartitionSuccEquiv m').left_inv p.1)
        right_inv := fun S ↦ by
          ext1
          dsimp only
          exact congrArg Subtype.val ((bipartitionSuccEquiv m').apply_symm_apply
            ⟨S.1, fun huniv ↦ S.2 (huniv ▸ Finset.mem_univ b)⟩) }
    rw [Fintype.card_congr e1, Fintype.card_congr (subsetNotMemEquiv b), Fintype.card_finset,
      Fintype.card_subtype_compl]
    simp [Fintype.card_fin, m']
  intro a b hab
  rw [← Fintype.card_subtype]
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd rfl hab
    | succ b' => exact card_zero_succ b'
  | succ a' =>
    cases b using Fin.cases with
    | zero =>
      have ecomm : {p : Bipartition (m' + 1) // p.separates a'.succ 0} ≃
          {p : Bipartition (m' + 1) // p.separates 0 a'.succ} :=
        Equiv.subtypeEquivRight fun p ↦ p.separates_comm a'.succ 0
      rw [Fintype.card_congr ecomm]
      exact card_zero_succ a'
    | succ b' =>
      have ha'b' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
      let e2 : {p : Bipartition (m' + 1) // p.separates a'.succ b'.succ} ≃
          {S : Finset (Fin m') // (a' ∈ S ↔ b' ∉ S)} :=
        { toFun := fun p ↦
            ⟨(bipartitionSuccEquiv m' p.1).1, by
              have hsep := (p.1.separates_iff_xor a'.succ b'.succ).mp p.2
              simpa [bipartitionSuccEquiv] using hsep⟩
          invFun := fun S ↦
            have hS_ne : S.1 ≠ Finset.univ := fun huniv ↦
              (S.2.mp (huniv ▸ Finset.mem_univ a')) (huniv ▸ Finset.mem_univ b')
            ⟨(bipartitionSuccEquiv m').symm ⟨S.1, hS_ne⟩, by
              rw [Bipartition.separates_iff_xor]
              simpa [bipartitionSuccEquiv] using S.2⟩
          left_inv := fun p ↦ Subtype.ext ((bipartitionSuccEquiv m').left_inv p.1)
          right_inv := fun S ↦ by
            ext1
            dsimp only
            exact congrArg Subtype.val ((bipartitionSuccEquiv m').apply_symm_apply
              ⟨S.1, fun huniv ↦
                (S.2.mp (huniv ▸ Finset.mem_univ a')) (huniv ▸ Finset.mem_univ b')⟩) }
      rw [Fintype.card_congr e2, Fintype.card_congr (subsetXorEquiv ha'b'), Fintype.card_finset,
        Fintype.card_subtype_compl]
      simp [Fintype.card_fin, m']

end Bipartitions

/-! ### Tangent Product Carrier and Mixed Second Derivatives -/

section MixedHessian

/-- The local product tangent space `ℝ^{∑_i d_i}` modeled as `EuclideanSpace ℝ (Σ i, Fin (d i))`. -/
abbrev TangentProd {m : ℕ} (d : Fin m → ℕ) :=
  EuclideanSpace ℝ (Σ i : Fin m, Fin (d i))

/-- The dimension of `TangentProd d` is `∑ i, d i`. -/
theorem finrank_tangentProd {m : ℕ} (d : Fin m → ℕ) :
    Module.finrank ℝ (TangentProd d) = ∑ i : Fin m, d i := by
  simp [finrank_euclideanSpace, Fintype.card_sigma]

/-- Canonical projection from `TangentProd d` onto the `i`-th tangent block `ℝ^{d_i}`. -/
noncomputable def tangentBlockProj {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    TangentProd d →L[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun k : Fin (d i) ↦ v.ofLp ⟨i, k⟩)
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }

/-- Canonical isometric inclusion of the `i`-th tangent block `ℝ^{d_i}` into `TangentProd d`. -/
noncomputable def tangentBlockInj {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    EuclideanSpace ℝ (Fin (d i)) →L[ℝ] TangentProd d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2
        (fun ik : Σ j : Fin m, Fin (d j) ↦ if h : ik.1 = i then u.ofLp (h ▸ ik.2) else 0)
      map_add' := fun u₁ u₂ ↦ by
        ext ⟨j, k⟩
        dsimp
        split_ifs <;> simp
      map_smul' := fun r u ↦ by
        ext ⟨j, k⟩
        dsimp
        split_ifs <;> simp }

@[simp]
lemma tangentBlockProj_tangentBlockInj_self {m : ℕ} (d : Fin m → ℕ) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin (d i))) :
    tangentBlockProj d i (tangentBlockInj d i u) = u := by
  ext k
  simp [tangentBlockProj, tangentBlockInj]

@[simp]
lemma tangentBlockProj_tangentBlockInj_of_ne {m : ℕ} (d : Fin m → ℕ) {i j : Fin m} (hij : j ≠ i)
    (u : EuclideanSpace ℝ (Fin (d i))) :
    tangentBlockProj d j (tangentBlockInj d i u) = 0 := by
  ext k
  simp [tangentBlockProj, tangentBlockInj, hij]

lemma sum_tangentBlockInj_tangentBlockProj {m : ℕ} (d : Fin m → ℕ) (v : TangentProd d) :
    ∑ i : Fin m, tangentBlockInj d i (tangentBlockProj d i v) = v := by
  ext ⟨j, k⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply, tangentBlockInj, tangentBlockProj,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma tangentBlockInj_injective {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    Function.Injective (tangentBlockInj d i) := by
  intro u₁ u₂ h
  have := congrArg (tangentBlockProj d i) h
  simpa using this

lemma finrank_range_tangentBlockInj {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    Module.finrank ℝ (LinearMap.range (tangentBlockInj d i).toLinearMap) = d i := by
  rw [LinearMap.finrank_range_of_inj (tangentBlockInj_injective d i), finrank_euclideanSpace,
    Fintype.card_fin]

/-- The mixed second derivative bilinear block `D^2_{y_i y_j} cChart(y)` acting on
`ℝ^{d_i} × ℝ^{d_j}`. -/
noncomputable def mixedHessianBlock {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (i j : Fin m) :
    EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d j)) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun w ↦ fderiv ℝ (fderiv ℝ cChart) y (Pi.single i u) (Pi.single j w)
      map_add' := fun w₁ w₂ ↦ by rw [Pi.single_add, map_add]
      map_smul' := fun r w ↦ by rw [Pi.single_smul, map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext w
    simp [Pi.single_add]
  map_smul' r u := by
    ext w
    simp [Pi.single_smul]

/-- Evaluates `mixedHessianBlock cChart y i j` on tangent vectors `u` and `w`. -/
@[simp]
theorem mixedHessianBlock_apply {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (i j : Fin m)
    (u : EuclideanSpace ℝ (Fin (d i))) (w : EuclideanSpace ℝ (Fin (d j))) :
    mixedHessianBlock cChart y i j u w =
      fderiv ℝ (fderiv ℝ cChart) y (Pi.single i u) (Pi.single j w) :=
  rfl

/-- Symmetry of mixed second derivatives for a `C^2` chart function `cChart`. -/
theorem mixedHessianBlock_symm {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y) (i j : Fin m)
    (u : EuclideanSpace ℝ (Fin (d i))) (w : EuclideanSpace ℝ (Fin (d j))) :
    mixedHessianBlock cChart y i j u w = mixedHessianBlock cChart y j i w u :=
  (hc.isSymmSndFDerivAt (by simp)).eq (Pi.single i u) (Pi.single j w)

/-- Decomposition of the full second Fréchet derivative `D^2 cChart(y)` into mixed blocks. -/
theorem fderiv_fderiv_eq_sum_mixedHessianBlock {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y a b : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    fderiv ℝ (fderiv ℝ cChart) y a b =
      ∑ i : Fin m, ∑ j : Fin m, mixedHessianBlock cChart y i j (a i) (b j) := by
  have ha : ∑ i : Fin m, Pi.single i (a i) = a := Finset.univ_sum_single a
  have hb : ∑ j : Fin m, Pi.single j (b j) = b := Finset.univ_sum_single b
  calc
    fderiv ℝ (fderiv ℝ cChart) y a b
      = fderiv ℝ (fderiv ℝ cChart) y (∑ i : Fin m, Pi.single i (a i))
          (∑ j : Fin m, Pi.single j (b j)) := by rw [ha, hb]
    _ = ∑ i : Fin m, fderiv ℝ (fderiv ℝ cChart) y (Pi.single i (a i))
          (∑ j : Fin m, Pi.single j (b j)) := by
          rw [map_sum (fderiv ℝ (fderiv ℝ cChart) y), sum_apply]
    _ = ∑ i : Fin m, ∑ j : Fin m, mixedHessianBlock cChart y i j (a i) (b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]
          rfl

end MixedHessian

/-! ### Bipartition Bilinear Forms `g_p`, Convex Hull `G_c`, and Uniform Average -/

section BipartitionForms

/-- For a bipartition `p = {p_-, p_+}`, the bilinear form
`g_p = D^2_{p_- p_+} c + D^2_{p_+ p_-} c` on `TangentProd d`. -/
noncomputable def mixedHessianForm {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (p : Bipartition m) :
    LinearMap.BilinForm ℝ (TangentProd d) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ ∑ i ∈ p.left, ∑ j ∈ p.right,
      (mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w) +
       mixedHessianBlock cChart y j i (tangentBlockProj d j v) (tangentBlockProj d i w)))
    (fun v₁ v₂ w ↦ by
      simp only [map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun r v w ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun v w₁ w₂ ↦ by
      simp only [map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun r v w ↦ by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

/-- Evaluates `mixedHessianForm cChart y p` on tangent vectors `v` and `w`. -/
@[simp]
theorem mixedHessianForm_apply {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (p : Bipartition m)
    (v w : TangentProd d) :
    mixedHessianForm cChart y p v w =
      ∑ i ∈ p.left, ∑ j ∈ p.right,
        (mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w) +
         mixedHessianBlock cChart y j i (tangentBlockProj d j v) (tangentBlockProj d i w)) :=
  rfl

/-- Each bilinear form `g_p` is symmetric whenever `cChart` is `C^2` at `y`. -/
theorem isSymm_mixedHessianForm {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y) (p : Bipartition m) :
    (mixedHessianForm cChart y p).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [mixedHessianForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedHessianBlock_symm hc j i, mixedHessianBlock_symm hc j i, add_comm]

/-- Diagonal evaluation `g_p(v, v) = 2 ∑_{i ∈ p_-} ∑_{j ∈ p_+} D^2_{y_i y_j} c(v_i, v_j)`
for a `C^2` cost `cChart`. -/
theorem mixedHessianForm_apply_self {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y) (p : Bipartition m) (v : TangentProd d) :
    mixedHessianForm cChart y p v v =
      2 * ∑ i ∈ p.left, ∑ j ∈ p.right,
        mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j v) := by
  simp only [mixedHessianForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedHessianBlock_symm hc j i, two_mul]

/-- Every coordinate slice `V_{i₀}` is totally isotropic for every `g_p`. -/
theorem mixedHessianForm_tangentBlockInj_self {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (p : Bipartition m)
    (i₀ : Fin m) (u : EuclideanSpace ℝ (Fin (d i₀))) :
    mixedHessianForm cChart y p (tangentBlockInj d i₀ u) (tangentBlockInj d i₀ u) = 0 := by
  simp only [mixedHessianForm_apply]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  by_cases hi₀ : i = i₀
  · have hj₀ : j ≠ i₀ := fun hji ↦
      Finset.disjoint_left.mp p.disjoint_left_right hi (hi₀ ▸ hji.symm ▸ hj)
    simp [tangentBlockProj_tangentBlockInj_of_ne d hj₀]
  · simp [tangentBlockProj_tangentBlockInj_of_ne d hi₀]

/-- Membership `g ∈ G_c` in the convex hull generated by `{g_p | p ∈ P}`. -/
def inConvexHullMixedForms {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)))
    (g : LinearMap.BilinForm ℝ (TangentProd d)) : Prop :=
  ∃ t : Bipartition m → ℝ,
    (∀ p, 0 ≤ t p) ∧ (∑ p : Bipartition m, t p = 1) ∧
    g = ∑ p : Bipartition m, t p • mixedHessianForm cChart y p

/-- Definitional unfolding of `inConvexHullMixedForms`. -/
theorem inConvexHullMixedForms_def {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)))
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    inConvexHullMixedForms cChart y g ↔
      ∃ t : Bipartition m → ℝ,
        (∀ p, 0 ≤ t p) ∧ (∑ p : Bipartition m, t p = 1) ∧
        g = ∑ p : Bipartition m, t p • mixedHessianForm cChart y p :=
  Iff.rfl

/-- Every generator `g_p` belongs to `G_c`. -/
theorem mixedHessianForm_mem_convexHull {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (p : Bipartition m) :
    inConvexHullMixedForms cChart y (mixedHessianForm cChart y p) := by
  refine ⟨fun q ↦ if q = p then 1 else 0, fun q ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp
  · simp

/-- Every bilinear form `g ∈ G_c` is symmetric when `cChart` is `C^2` at `y`. -/
theorem isSymm_of_inConvexHullMixedForms {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y) {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hg : inConvexHullMixedForms cChart y g) :
    g.IsSymm := by
  rcases hg with ⟨t, _, _, rfl⟩
  refine ⟨fun v w ↦ ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(isSymm_mixedHessianForm hc p).eq v w]

/-- Every coordinate slice `V_{i₀}` is totally isotropic for every `g ∈ G_c`. -/
theorem inConvexHullMixedForms_tangentBlockInj_self {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hg : inConvexHullMixedForms cChart y g) (i₀ : Fin m)
    (u : EuclideanSpace ℝ (Fin (d i₀))) :
    g (tangentBlockInj d i₀ u) (tangentBlockInj d i₀ u) = 0 := by
  rcases hg with ⟨t, _, _, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mixedHessianForm_tangentBlockInj_self,
    smul_zero, Finset.sum_const_zero]

/-- The uniform average `ḡ = (2^{m-1} - 1)⁻¹ ∑_{p ∈ P} g_p` from Section 5. -/
noncomputable def uniformMixedForm {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    LinearMap.BilinForm ℝ (TangentProd d) :=
  ((Fintype.card (Bipartition m) : ℝ)⁻¹) • ∑ p : Bipartition m, mixedHessianForm cChart y p

/-- Definitional unfolding of `uniformMixedForm`. -/
theorem uniformMixedForm_def {m : ℕ} {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    uniformMixedForm cChart y =
      ((Fintype.card (Bipartition m) : ℝ)⁻¹) • ∑ p : Bipartition m, mixedHessianForm cChart y p :=
  rfl

/-- For `2 ≤ m`, the uniform average `ḡ` belongs to `G_c`. -/
theorem uniformMixedForm_mem_convexHull {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    inConvexHullMixedForms cChart y (uniformMixedForm cChart y) := by
  have hcard_pos : 0 < Fintype.card (Bipartition m) := by
    rw [card_bipartition]
    have hpow : 2 ≤ 2 ^ (m - 1) := by
      have : 1 ≤ m - 1 := by omega
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hcard_ne : (Fintype.card (Bipartition m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  refine ⟨fun _ ↦ (Fintype.card (Bipartition m) : ℝ)⁻¹, fun _ ↦ by positivity, ?_, ?_⟩
  · simp [hcard_ne]
  · rw [uniformMixedForm_def, Finset.smul_sum]

/-- Symmetry of the uniform average `ḡ` when `cChart` is `C^2` at `y`. -/
theorem isSymm_uniformMixedForm {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y) :
    (uniformMixedForm cChart y).IsSymm :=
  isSymm_of_inConvexHullMixedForms hc (uniformMixedForm_mem_convexHull hm cChart y)

/-- Explicit off-diagonal expansion of `uniformMixedForm` using the separation count `2 ^ (m - 2)`:
for `2 ≤ m`, `ḡ(v, w) = (2^{m-1} - 1)⁻¹ * 2^{m-2} * ∑_{i ≠ j} D^2_{y_i y_j} c(v_i, w_j)`. -/
theorem uniformMixedForm_apply {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℕ}
    (cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ)
    (y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (v w : TangentProd d) :
    uniformMixedForm cChart y v w =
      ((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w) := by
  have hcard_cast : (Fintype.card (Bipartition m) : ℝ) = 2 ^ (m - 1) - 1 := by
    rw [card_bipartition]
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [uniformMixedForm_def, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    hcard_cast, mul_assoc]
  congr 1
  simp only [LinearMap.sum_apply, mixedHessianForm_apply]
  have hterm : ∀ p : Bipartition m,
      (∑ i ∈ p.left, ∑ j ∈ p.right,
        (mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w) +
         mixedHessianBlock cChart y j i (tangentBlockProj d j v) (tangentBlockProj d i w))) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        if p.separates i j then
          mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w)
        else 0 := by
    intro p
    let f : Fin m → Fin m → ℝ := fun i j ↦
      mixedHessianBlock cChart y i j (tangentBlockProj d i v) (tangentBlockProj d j w)
    have hsplit_left : ∀ i ∈ p.left,
        (∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0) =
          ∑ j ∈ p.right, f i j := by
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Bipartition.separates_iff_xor, hi, true_iff, Bipartition.mem_right_iff]
      constructor
      · exact fun h ↦ h.2
      · intro hj
        exact ⟨fun hji ↦ hj (hji ▸ hi), hj⟩
    have hsplit_right : ∀ i ∈ p.right,
        (∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0) =
          ∑ j ∈ p.left, f i j := by
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext j
      rw [Bipartition.mem_right_iff] at hi
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Bipartition.separates_iff_xor, hi, false_iff, not_not]
      constructor
      · exact fun h ↦ h.2
      · intro hj
        exact ⟨fun hji ↦ hi (hji ▸ hj), hj⟩
    have huniv : (Finset.univ : Finset (Fin m)) = p.left ∪ p.right := p.left_union_right.symm
    have hswap : (∑ i ∈ p.left, ∑ j ∈ p.right, f j i) = ∑ i ∈ p.right, ∑ j ∈ p.left, f i j :=
      Finset.sum_comm
    calc
      ∑ i ∈ p.left, ∑ j ∈ p.right, (f i j + f j i)
        = (∑ i ∈ p.left, ∑ j ∈ p.right, f i j) +
          (∑ i ∈ p.left, ∑ j ∈ p.right, f j i) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i ∈ p.left, ∑ j ∈ p.right, f i j) +
          (∑ i ∈ p.right, ∑ j ∈ p.left, f i j) := by
            rw [hswap]
      _ = (∑ i ∈ p.left, ∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0) +
          (∑ i ∈ p.right, ∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0) := by
            rw [Finset.sum_congr rfl hsplit_left, Finset.sum_congr rfl hsplit_right]
      _ = ∑ i ∈ p.left ∪ p.right,
            ∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0 := by
            rw [Finset.sum_union p.disjoint_left_right]
      _ = ∑ i : Fin m,
            ∑ j ∈ Finset.univ.erase i, if p.separates i j then f i j else 0 := by
            rw [huniv]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_bipartition_separates hm hij]
  push_cast
  rfl

end BipartitionForms

/-! ### Signature Triple, Sylvester Diagonalization, Chart Invariance & Condition `(PS(κ))` -/

section SignatureAndCondition

/-- The positive index of inertia `d^+(g)` of a bilinear form `g` on `TangentProd d`. -/
noncomputable def formSigPos {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) : ℕ :=
  _root_.sigPos g.toQuadraticMap

/-- Definitional unfolding of `formSigPos`. -/
theorem formSigPos_def {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    formSigPos g = _root_.sigPos g.toQuadraticMap :=
  rfl

/-- The negative index of inertia `d^-(g)` of a bilinear form `g` on `TangentProd d`. -/
noncomputable def formSigNeg {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) : ℕ :=
  _root_.sigNeg g.toQuadraticMap

/-- Definitional unfolding of `formSigNeg`. -/
theorem formSigNeg_def {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    formSigNeg g = _root_.sigNeg g.toQuadraticMap :=
  rfl

/-- The nullity `d^0(g) = ∑_i d_i - d^+(g) - d^-(g)` of a bilinear form `g` on `TangentProd d`. -/
noncomputable def formSigZero {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) : ℕ :=
  Fintype.card (Σ i : Fin m, Fin (d i)) - formSigPos g - formSigNeg g

/-- Definitional unfolding of `formSigZero`. -/
theorem formSigZero_def {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    formSigZero g = Fintype.card (Σ i : Fin m, Fin (d i)) - formSigPos g - formSigNeg g :=
  rfl

/-- The nullity `formSigZero g` equals the dimension of the radical of `g.toQuadraticMap`. -/
theorem formSigZero_eq_finrank_radical {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    formSigZero g = Module.finrank ℝ g.toQuadraticMap.radical := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := g.toQuadraticMap)
  rw [finrank_euclideanSpace] at hsum
  rw [formSigZero_def, formSigPos_def, formSigNeg_def]
  omega

/-- The three inertia indices `(d^+(g), d^-(g), d^0(g))` sum to `∑ i, d i`. -/
theorem formSigPos_add_formSigNeg_add_formSigZero {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    formSigPos g + formSigNeg g + formSigZero g = ∑ i : Fin m, d i := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := g.toQuadraticMap)
  rw [finrank_euclideanSpace, Fintype.card_sigma] at hsum
  simp only [Fintype.card_fin] at hsum
  rw [formSigZero_eq_finrank_radical, formSigPos_def, formSigNeg_def]
  exact hsum

/-- **Sylvester diagonalization**: for any bilinear form `g` on `TangentProd d` with signature
`(dPlus, dMinus, dZero)`, there exists a linear equivalence
`Q : TangentProd d ≃ₗ[ℝ] ℝ^{dPlus} × ℝ^{dMinus} × ℝ^{dZero}` such that for every `v`,
`(1 / 4) * g v v = ‖(Q v).1‖^2 - ‖(Q v).2.1‖^2`. -/
theorem exists_linearEquiv_diagonal_signature {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) :
    ∃ Q : TangentProd d ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (formSigPos g)) ×
        EuclideanSpace ℝ (Fin (formSigNeg g)) ×
        EuclideanSpace ℝ (Fin (formSigZero g)),
      ∀ v : TangentProd d, (1 / 4 : ℝ) * g v v = ‖(Q v).1‖ ^ 2 - ‖(Q v).2.1‖ ^ 2 := by
  classical
  let M := TangentProd d
  set n : ℕ := Fintype.card (Σ i : Fin m, Fin (d i))
  have hfinrank : Module.finrank ℝ M = n := finrank_euclideanSpace
  let Q4 : QuadraticForm ℝ M := (1 / 4 : ℝ) • g.toQuadraticMap
  have hpos_Q4 : _root_.sigPos Q4 = formSigPos g :=
    QuadraticForm.sigPos_smul_of_pos g.toQuadraticMap (by norm_num)
  have hneg_Q4 : _root_.sigNeg Q4 = formSigNeg g :=
    QuadraticForm.sigNeg_smul_of_pos g.toQuadraticMap (by norm_num)
  obtain ⟨w0, hw0_sign, hequiv0⟩ :=
    QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q4
  let w : Fin n → ℝ := fun k ↦ w0 ((finCongr hfinrank).symm k)
  have hw_sign : ∀ k : Fin n, w k = -1 ∨ w k = 0 ∨ w k = 1 := fun k ↦
    hw0_sign ((finCongr hfinrank).symm k)
  have hequiv : QuadraticMap.Equivalent Q4 (QuadraticMap.weightedSumSquares ℝ w) := by
    refine hequiv0.trans ⟨?_⟩
    refine
      { toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfinrank).symm
        map_app' := fun f ↦ ?_ }
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, w]
    exact Equiv.sum_comp (finCongr hfinrank).symm (fun x ↦ w0 x * (f x * f x))
  obtain ⟨e⟩ := hequiv
  let SPlus : Finset (Fin n) := Finset.univ.filter fun k ↦ 0 < w k
  let SMinus : Finset (Fin n) := Finset.univ.filter fun k ↦ w k < 0
  let SZero : Finset (Fin n) := Finset.univ.filter fun k ↦ w k = 0
  have hcard_plus : SPlus.card = formSigPos g := by
    rw [← hpos_Q4, QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hcard_minus : SMinus.card = formSigNeg g := by
    rw [← hneg_Q4, QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hdisj_pm : Disjoint SPlus SMinus :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj_pmz : Disjoint (SPlus ∪ SMinus) SZero :=
    Finset.disjoint_left.mpr fun k hpm hz ↦ by
      simp only [SPlus, SMinus, SZero, Finset.mem_union, Finset.mem_filter] at hpm hz
      rcases hpm with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith [hz.2]
  have hunion_all : (SPlus ∪ SMinus) ∪ SZero = Finset.univ := by
    ext k
    simp only [SPlus, SMinus, SZero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases hw_sign k with h | h | h
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr h
    · exact Or.inl (Or.inl (by linarith))
  have hcard_total : SPlus.card + SMinus.card + SZero.card = n := by
    have h1 := Finset.card_union_of_disjoint hdisj_pmz
    rw [hunion_all, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_pm] at h1
    exact h1.symm
  have hcard_zero : SZero.card = formSigZero g := by
    rw [formSigZero_def]
    omega
  let ePlus : Fin (formSigPos g) ≃ SPlus := (SPlus.equivFinOfCardEq hcard_plus).symm
  let eMinus : Fin (formSigNeg g) ≃ SMinus := (SMinus.equivFinOfCardEq hcard_minus).symm
  let eZero : Fin (formSigZero g) ≃ SZero := (SZero.equivFinOfCardEq hcard_zero).symm
  let idxSum : Fin (formSigPos g) ⊕ Fin (formSigNeg g) ⊕ Fin (formSigZero g) ≃ Fin n :=
    { toFun := fun s ↦ match s with
        | Sum.inl a => (ePlus a).1
        | Sum.inr (Sum.inl b) => (eMinus b).1
        | Sum.inr (Sum.inr c) => (eZero c).1
      invFun := fun k ↦
        if hk1 : k ∈ SPlus then Sum.inl (ePlus.symm ⟨k, hk1⟩)
        else if hk2 : k ∈ SMinus then Sum.inr (Sum.inl (eMinus.symm ⟨k, hk2⟩))
        else
          have hk3 : k ∈ SZero := by
            have hkU : k ∈ (SPlus ∪ SMinus) ∪ SZero := by rw [hunion_all]; exact Finset.mem_univ k
            simp only [Finset.mem_union] at hkU
            tauto
          Sum.inr (Sum.inr (eZero.symm ⟨k, hk3⟩))
      left_inv := fun s ↦ by
        rcases s with a | b | c
        · have ha : (ePlus a).1 ∈ SPlus := (ePlus a).2
          simp [ha]
        · have hb : (eMinus b).1 ∈ SMinus := (eMinus b).2
          have hb_not : (eMinus b).1 ∉ SPlus := Finset.disjoint_right.mp hdisj_pm hb
          simp [hb_not, hb]
        · have hc : (eZero c).1 ∈ SZero := (eZero c).2
          have hc_not : (eZero c).1 ∉ SPlus ∪ SMinus := Finset.disjoint_right.mp hdisj_pmz hc
          simp only [Finset.mem_union, not_or] at hc_not
          simp [hc_not.1, hc_not.2]
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with hk1 hk2
        · simp
        · simp
        · simp }
  let Q : M ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (formSigPos g)) ×
      EuclideanSpace ℝ (Fin (formSigNeg g)) ×
      EuclideanSpace ℝ (Fin (formSigZero g)) :=
    { toFun := fun v ↦
        (WithLp.toLp 2 (fun a ↦ e v (idxSum (Sum.inl a))),
         WithLp.toLp 2 (fun b ↦ e v (idxSum (Sum.inr (Sum.inl b)))),
         WithLp.toLp 2 (fun c ↦ e v (idxSum (Sum.inr (Sum.inr c)))))
      invFun := fun u ↦ e.symm fun k ↦ match idxSum.symm k with
        | Sum.inl a => u.1.ofLp a
        | Sum.inr (Sum.inl b) => u.2.1.ofLp b
        | Sum.inr (Sum.inr c) => u.2.2.ofLp c
      map_add' := fun v₁ v₂ ↦ by
        ext <;> simp
      map_smul' := fun r v ↦ by
        ext <;> simp
      left_inv := fun v ↦ by
        suffices h : (fun k ↦ match idxSum.symm k with
            | Sum.inl a => e v (idxSum (Sum.inl a))
            | Sum.inr (Sum.inl b) => e v (idxSum (Sum.inr (Sum.inl b)))
            | Sum.inr (Sum.inr c) => e v (idxSum (Sum.inr (Sum.inr c)))) = e v by
          dsimp only
          rw [h, e.symm_apply_apply]
        ext k
        rcases h : idxSum.symm k with a | b | c
        · have hk : idxSum (Sum.inl a) = k := by rw [← h, idxSum.apply_symm_apply]
          simp [hk]
        · have hk : idxSum (Sum.inr (Sum.inl b)) = k := by rw [← h, idxSum.apply_symm_apply]
          simp [hk]
        · have hk : idxSum (Sum.inr (Sum.inr c)) = k := by rw [← h, idxSum.apply_symm_apply]
          simp [hk]
      right_inv := fun u ↦ by
        rcases u with ⟨u1, u2, u3⟩
        ext a <;> simp }
  refine ⟨Q, fun v ↦ ?_⟩
  have hQ4v : (1 / 4 : ℝ) * g v v = Q4 v := rfl
  have hev : Q4 v = QuadraticMap.weightedSumSquares ℝ w (e v) := (e.map_app v).symm
  rw [hQ4v, hev, QuadraticMap.weightedSumSquares_apply]
  rw [← Equiv.sum_comp idxSum (fun k ↦ w k • (e v k * e v k))]
  simp only [Fintype.sum_sum_type, smul_eq_mul]
  have hplus_val : ∀ a : Fin (formSigPos g), w (idxSum (Sum.inl a)) = 1 := fun a ↦ by
    dsimp only [idxSum, Equiv.coe_fn_mk]
    have ha : (ePlus a).1 ∈ SPlus := (ePlus a).2
    simp only [SPlus, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases hw_sign (ePlus a).1 with h | h | h <;> linarith
  have hminus_val : ∀ b : Fin (formSigNeg g), w (idxSum (Sum.inr (Sum.inl b))) = -1 := fun b ↦ by
    dsimp only [idxSum, Equiv.coe_fn_mk]
    have hb : (eMinus b).1 ∈ SMinus := (eMinus b).2
    simp only [SMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hw_sign (eMinus b).1 with h | h | h <;> linarith
  have hzero_val : ∀ c : Fin (formSigZero g), w (idxSum (Sum.inr (Sum.inr c))) = 0 := fun c ↦ by
    dsimp only [idxSum, Equiv.coe_fn_mk]
    have hc : (eZero c).1 ∈ SZero := (eZero c).2
    simp only [SZero, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hc
  simp only [hplus_val, hminus_val, hzero_val, one_mul, neg_one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, ← sq, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Real.norm_eq_abs, sq_abs]

/-- Pullback of a bilinear form along a linear equivalence preserves `formSigPos`. -/
theorem formSigPos_comp_linearEquiv {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) (e : TangentProd d ≃ₗ[ℝ] TangentProd d) :
    formSigPos (g.comp e.toLinearMap e.toLinearMap) = formSigPos g := by
  apply QuadraticMap.Equivalent.sigPos_eq
  exact ⟨{ toLinearEquiv := e, map_app' := fun _ ↦ rfl }⟩

/-- Pullback of a bilinear form along a linear equivalence preserves `formSigNeg`. -/
theorem formSigNeg_comp_linearEquiv {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) (e : TangentProd d ≃ₗ[ℝ] TangentProd d) :
    formSigNeg (g.comp e.toLinearMap e.toLinearMap) = formSigNeg g := by
  apply QuadraticMap.Equivalent.sigNeg_eq
  exact ⟨{ toLinearEquiv := e, map_app' := fun _ ↦ rfl }⟩

/-- Pullback of a bilinear form along a linear equivalence preserves `formSigZero`. -/
theorem formSigZero_comp_linearEquiv {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) (e : TangentProd d ≃ₗ[ℝ] TangentProd d) :
    formSigZero (g.comp e.toLinearMap e.toLinearMap) = formSigZero g := by
  rw [formSigZero_def, formSigZero_def, formSigPos_comp_linearEquiv, formSigNeg_comp_linearEquiv]

/-- Transformation law of off-diagonal mixed second derivatives (`i ≠ j`) under a product of
`C^2` coordinate chart maps `Φ : ∀ i, ℝ^{d_i} → ℝ^{d_i}`. -/
theorem mixedHessianBlock_comp_chart {m : ℕ} {d : Fin m → ℕ}
    {cChart₂ : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {Φ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {z : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hΦ : ∀ i, ContDiffAt ℝ 2 (Φ i) (z i))
    (hc₂ : ContDiffAt ℝ 2 cChart₂ (fun i ↦ Φ i (z i)))
    {i j : Fin m} (hij : i ≠ j)
    (u : EuclideanSpace ℝ (Fin (d i))) (w : EuclideanSpace ℝ (Fin (d j))) :
    mixedHessianBlock (fun z' ↦ cChart₂ (fun k ↦ Φ k (z' k))) z i j u w =
      mixedHessianBlock cChart₂ (fun k ↦ Φ k (z k)) i j
        (fderiv ℝ (Φ i) (z i) u) (fderiv ℝ (Φ j) (z j) w) := by
  let ΦProd : (∀ k : Fin m, EuclideanSpace ℝ (Fin (d k))) →
      (∀ k : Fin m, EuclideanSpace ℝ (Fin (d k))) := fun z' k ↦ Φ k (z' k)
  let cChart₁ : (∀ k : Fin m, EuclideanSpace ℝ (Fin (d k))) → ℝ := fun z' ↦ cChart₂ (ΦProd z')
  have hΦProd_c2 : ContDiffAt ℝ 2 ΦProd z :=
    contDiffAt_pi.mpr fun k ↦ (hΦ k).comp z (contDiffAt_pi.mp contDiffAt_id k)
  have hc₁_c2 : ContDiffAt ℝ 2 cChart₁ z := hc₂.comp z hΦProd_c2
  have hΦ_diff : ∀ k, DifferentiableAt ℝ (Φ k) (z k) := fun k ↦
    (hΦ k).differentiableAt (by norm_num)
  have hΦProd_diff : DifferentiableAt ℝ ΦProd z :=
    differentiableAt_pi.mpr fun k ↦
      (hΦ_diff k).comp z (differentiableAt_pi.mp differentiableAt_id k)
  have hfΦProd_single : ∀ (k : Fin m) (v : EuclideanSpace ℝ (Fin (d k))),
      fderiv ℝ ΦProd z (Pi.single k v) = Pi.single k (fderiv ℝ (Φ k) (z k) v) := by
    intro k v
    ext r
    have hproj : HasFDerivAt (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ x r)
        (ContinuousLinearMap.proj r) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun l ↦ EuclideanSpace ℝ (Fin (d l))) r).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ Φ r (x r))
        ((fderiv ℝ (Φ r) (z r)).comp (ContinuousLinearMap.proj r)) z :=
      (hΦ_diff r).hasFDerivAt.comp z hproj
    have h1 : fderiv ℝ ΦProd z (Pi.single k v) r =
        fderiv ℝ (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ Φ r (x r)) z
          (Pi.single k v) :=
      congrArg (fun L : (∀ l : Fin m, EuclideanSpace ℝ (Fin (d l))) →L[ℝ]
          (∀ l : Fin m, EuclideanSpace ℝ (Fin (d l))) ↦ L (Pi.single k v) r)
        (fderiv_pi (fun r ↦ (hΦ_diff r).comp z
          (differentiableAt_pi.mp differentiableAt_id r)))
    rw [h1, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    by_cases hrk : r = k
    · subst hrk
      simp
    · simp [hrk]
  have hΦ_ev_pt : ∀ k, ∀ᶠ x in 𝓝 (z k), DifferentiableAt ℝ (Φ k) x := by
    intro k
    rcases (hΦ k).contDiffOn le_rfl (by simp) with ⟨U, hU_nhds, hU_c2⟩
    exact (hU_c2.differentiableOn (by norm_num)).eventually_differentiableAt hU_nhds
  have hΦ_ev : ∀ k, ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ (Φ k) (z' k) := fun k ↦
    (continuous_apply k).continuousAt.eventually (hΦ_ev_pt k)
  have hc₂_ev_pt : ∀ᶠ y' in 𝓝 (ΦProd z), DifferentiableAt ℝ cChart₂ y' := by
    rcases hc₂.contDiffOn le_rfl (by simp) with ⟨U, hU_nhds, hU_c2⟩
    exact (hU_c2.differentiableOn (by norm_num)).eventually_differentiableAt hU_nhds
  have hc₂_ev : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ cChart₂ (ΦProd z') :=
    hΦProd_diff.continuousAt.eventually hc₂_ev_pt
  let dir : ∀ k : Fin m, EuclideanSpace ℝ (Fin (d k)) := Pi.single i u
  have hline_deriv : HasDerivAt (fun s : ℝ ↦ z + s • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add z
  have hcurve_eq :
      (fun s : ℝ ↦ fderiv ℝ cChart₁ (z + s • dir) (Pi.single j w)) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ fderiv ℝ cChart₂ (ΦProd (z + s • dir))
        (Pi.single j (fderiv ℝ (Φ j) (z j) w))) := by
    have hnear_Φ : ∀ᶠ z' in 𝓝 z,
        fderiv ℝ ΦProd z' (Pi.single j w) = Pi.single j (fderiv ℝ (Φ j) (z' j) w) := by
      filter_upwards [eventually_all.mpr hΦ_ev] with z' hz'
      ext r
      have hproj : HasFDerivAt (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ x r)
          (ContinuousLinearMap.proj r) z' :=
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun l ↦ EuclideanSpace ℝ (Fin (d l))) r).hasFDerivAt
      have hcomp : HasFDerivAt (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ Φ r (x r))
          ((fderiv ℝ (Φ r) (z' r)).comp (ContinuousLinearMap.proj r)) z' :=
        (hz' r).hasFDerivAt.comp z' hproj
      have h1 : fderiv ℝ ΦProd z' (Pi.single j w) r =
          fderiv ℝ (fun x : ∀ l : Fin m, EuclideanSpace ℝ (Fin (d l)) ↦ Φ r (x r)) z'
            (Pi.single j w) :=
        congrArg (fun L : (∀ l : Fin m, EuclideanSpace ℝ (Fin (d l))) →L[ℝ]
            (∀ l : Fin m, EuclideanSpace ℝ (Fin (d l))) ↦ L (Pi.single j w) r)
          (fderiv_pi (fun r ↦ (hz' r).comp z'
            (differentiableAt_pi.mp differentiableAt_id r)))
      rw [h1, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      by_cases hrj : r = j
      · subst hrj
        simp
      · simp [hrj]
    have hev_z : ∀ᶠ z' in 𝓝 z,
        fderiv ℝ cChart₁ z' (Pi.single j w) =
          fderiv ℝ cChart₂ (ΦProd z') (Pi.single j (fderiv ℝ (Φ j) (z' j) w)) := by
      filter_upwards [hnear_Φ, hc₂_ev, eventually_all.mpr hΦ_ev] with z' hΦ' hc₂' hz'
      change fderiv ℝ (cChart₂ ∘ ΦProd) z' (Pi.single j w) = _
      rw [fderiv_comp z' hc₂' (differentiableAt_pi.mpr fun k ↦
        (hz' k).comp z' (differentiableAt_pi.mp differentiableAt_id k)),
        ContinuousLinearMap.comp_apply, hΦ']
    have hev_s := hline_deriv.continuousAt.eventually (by simpa using hev_z)
    filter_upwards [hev_s] with s hs
    have hcoord_j : (z + s • dir) j = z j := by
      simp [dir, hij.symm]
    rw [hs, hcoord_j]
  have h0_eq : z + (0 : ℝ) • dir = z := by simp
  have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ cChart₁ (z + s • dir) (Pi.single j w))
      (fderiv ℝ (fderiv ℝ cChart₁) z dir (Pi.single j w)) 0 := by
    have hdf : HasFDerivAt (fderiv ℝ cChart₁) (fderiv ℝ (fderiv ℝ cChart₁) z)
        (z + (0 : ℝ) • dir) :=
      h0_eq.symm ▸ ((hc₁_c2.fderiv_right (m := 1) le_rfl).differentiableAt
        (by norm_num)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j w)).hasFDerivAt.comp_hasDerivAt
      0 (hdf.comp_hasDerivAt 0 hline_deriv)
  have h2 : HasDerivAt
      (fun s : ℝ ↦ fderiv ℝ cChart₂ (ΦProd (z + s • dir))
        (Pi.single j (fderiv ℝ (Φ j) (z j) w)))
      (fderiv ℝ (fderiv ℝ cChart₂) (ΦProd z)
        (Pi.single i (fderiv ℝ (Φ i) (z i) u)) (Pi.single j (fderiv ℝ (Φ j) (z j) w))) 0 := by
    have hΦ_at : HasFDerivAt ΦProd (fderiv ℝ ΦProd z) (z + (0 : ℝ) • dir) :=
      h0_eq.symm ▸ hΦProd_diff.hasFDerivAt
    have hΦ_line : HasDerivAt (fun s : ℝ ↦ ΦProd (z + s • dir))
        (Pi.single i (fderiv ℝ (Φ i) (z i) u)) 0 := by
      rw [← hfΦProd_single i u]
      exact hΦ_at.comp_hasDerivAt 0 hline_deriv
    have hΦ0_eq : ΦProd (z + (0 : ℝ) • dir) = fun i ↦ Φ i (z i) := by rw [h0_eq]
    have hdf₂ : HasFDerivAt (fderiv ℝ cChart₂)
        (fderiv ℝ (fderiv ℝ cChart₂) (fun i ↦ Φ i (z i))) (ΦProd (z + (0 : ℝ) • dir)) :=
      hΦ0_eq.symm ▸ ((hc₂.fderiv_right (m := 1) le_rfl).differentiableAt
        (by norm_num)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single j (fderiv ℝ (Φ j) (z j) w))).hasFDerivAt.comp_hasDerivAt
      0 (hdf₂.comp_hasDerivAt 0 hΦ_line)
  have h2' := h2.congr_of_eventuallyEq hcurve_eq
  exact h1.unique h2'

/-- Block-diagonal linear equivalence on `TangentProd d` induced by a family of linear
equivalences `DΦ : ∀ i, ℝ^{d_i} ≃ₗ[ℝ] ℝ^{d_i}`. -/
noncomputable def blockDiagonalEquiv {m : ℕ} {d : Fin m → ℕ}
    (DΦ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d i))) :
    TangentProd d ≃ₗ[ℝ] TangentProd d where
  toFun v := ∑ i : Fin m, tangentBlockInj d i (DΦ i (tangentBlockProj d i v))
  invFun w := ∑ i : Fin m, tangentBlockInj d i ((DΦ i).symm (tangentBlockProj d i w))
  map_add' v₁ v₂ := by
    simp only [map_add, ← Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
  left_inv v := by
    have hproj : ∀ j : Fin m,
        tangentBlockProj d j (∑ i : Fin m, tangentBlockInj d i (DΦ i (tangentBlockProj d i v))) =
          DΦ j (tangentBlockProj d j v) := by
      intro j
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [tangentBlockProj_tangentBlockInj_of_ne d hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hproj, LinearEquiv.symm_apply_apply]
    exact sum_tangentBlockInj_tangentBlockProj d v
  right_inv w := by
    have hproj : ∀ j : Fin m,
        tangentBlockProj d j
          (∑ i : Fin m, tangentBlockInj d i ((DΦ i).symm (tangentBlockProj d i w))) =
          (DΦ j).symm (tangentBlockProj d j w) := by
      intro j
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [tangentBlockProj_tangentBlockInj_of_ne d hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hproj, LinearEquiv.apply_symm_apply]
    exact sum_tangentBlockInj_tangentBlockProj d w

@[simp]
lemma tangentBlockProj_blockDiagonalEquiv {m : ℕ} {d : Fin m → ℕ}
    (DΦ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d i)))
    (j : Fin m) (v : TangentProd d) :
    tangentBlockProj d j (blockDiagonalEquiv DΦ v) = DΦ j (tangentBlockProj d j v) := by
  simp only [blockDiagonalEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [tangentBlockProj_tangentBlockInj_of_ne d hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Chart-change transformation of `g_p` and `G_c` (`formSigPos_congr_chart`)**: under a `C^2`
product chart transition `Φ` with invertible differentials `DΦ`, every `g ∈ G_{c ∘ Φ}` is the
pullback along `blockDiagonalEquiv DΦ` of a corresponding `g' ∈ G_c`, preserving
`(formSigPos, formSigNeg, formSigZero)`. -/
theorem formSigPos_congr_chart {m : ℕ} {d : Fin m → ℕ}
    {cChart₂ : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {Φ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {z : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hΦ : ∀ i, ContDiffAt ℝ 2 (Φ i) (z i))
    (hc₂ : ContDiffAt ℝ 2 cChart₂ (fun i ↦ Φ i (z i)))
    (DΦ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d i)))
    (hDΦ : ∀ i u, DΦ i u = fderiv ℝ (Φ i) (z i) u)
    {g' : LinearMap.BilinForm ℝ (TangentProd d)}
    (hg' : inConvexHullMixedForms cChart₂ (fun i ↦ Φ i (z i)) g') :
    let g := g'.comp (blockDiagonalEquiv DΦ).toLinearMap (blockDiagonalEquiv DΦ).toLinearMap
    inConvexHullMixedForms (fun z' ↦ cChart₂ (fun k ↦ Φ k (z' k))) z g ∧
      formSigPos g = formSigPos g' ∧
      formSigNeg g = formSigNeg g' ∧
      formSigZero g = formSigZero g' := by
  dsimp only
  have hform : ∀ p : Bipartition m,
      mixedHessianForm (fun z' ↦ cChart₂ (fun k ↦ Φ k (z' k))) z p =
        (mixedHessianForm cChart₂ (fun k ↦ Φ k (z k)) p).comp
          (blockDiagonalEquiv DΦ).toLinearMap (blockDiagonalEquiv DΦ).toLinearMap := by
    intro p
    ext v w
    simp only [mixedHessianForm_apply, LinearMap.BilinForm.comp_apply,
      LinearEquiv.coe_coe, tangentBlockProj_blockDiagonalEquiv, hDΦ]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := fun hji ↦
      Finset.disjoint_left.mp p.disjoint_left_right hi (hji.symm ▸ hj)
    rw [mixedHessianBlock_comp_chart hΦ hc₂ hij, mixedHessianBlock_comp_chart hΦ hc₂ hij.symm]
  refine ⟨?_, formSigPos_comp_linearEquiv g' (blockDiagonalEquiv DΦ),
    formSigNeg_comp_linearEquiv g' (blockDiagonalEquiv DΦ),
    formSigZero_comp_linearEquiv g' (blockDiagonalEquiv DΦ)⟩
  rcases hg' with ⟨t, ht0, htsum, rfl⟩
  refine ⟨t, ht0, htsum, ?_⟩
  ext v w
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hform]

/-- **Remark 2.2**: For every `g ∈ G_c`, `d^+(g) ≤ ∑_{i=1}^m d_i - max_{1 ≤ i ≤ m} d_i`. -/
theorem formSigPos_le_sum_dim_sub_max_dim {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hg : inConvexHullMixedForms cChart y g) :
    formSigPos g ≤ (∑ i : Fin m, d i) - Finset.univ.sup d := by
  have hpos_le : formSigPos g ≤ ∑ i : Fin m, d i :=
    (_root_.sigPos_le_finrank g.toQuadraticMap).trans_eq (finrank_tangentProd d)
  have hle_i : ∀ i₀ : Fin m, formSigPos g + d i₀ ≤ ∑ i : Fin m, d i := by
    intro i₀
    let V : Subspace ℝ (TangentProd d) := LinearMap.range (tangentBlockInj d i₀).toLinearMap
    have hnonpos : ∀ v ∈ V, g.toQuadraticMap v ≤ 0 := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.BilinMap.toQuadraticMap_apply]
      exact (inConvexHullMixedForms_tangentBlockInj_self hg i₀ u).le
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
    rw [finrank_range_tangentBlockInj, finrank_tangentProd] at hsig
    exact hsig
  have hsup : Finset.univ.sup d ≤ (∑ i : Fin m, d i) - formSigPos g := by
    refine Finset.sup_le fun i₀ _ ↦ ?_
    have := hle_i i₀
    omega
  omega

/-- **Remark 2.3 (Two marginals case)**: When `m = 2`, the unique `g ∈ G_c` has signature
`(r, r, d_0 + d_1 - 2r)` where `r = rank(D^2_{y_0 y_1} c)`. -/
theorem signature_two_marginals {d : Fin 2 → ℕ}
    {cChart : (∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {y : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart y)
    {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hg : inConvexHullMixedForms cChart y g) :
    let r := Module.finrank ℝ (LinearMap.range (mixedHessianBlock cChart y 0 1))
    formSigPos g = r ∧ formSigNeg g = r ∧ formSigZero g = d 0 + d 1 - 2 * r := by
  dsimp only
  set r : ℕ := Module.finrank ℝ (LinearMap.range (mixedHessianBlock cChart y 0 1))
  let p₀ : Bipartition 2 :=
    ⟨{0}, ⟨Nat.zero_lt_two, Finset.mem_singleton_self 0⟩, by
      intro huniv
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := huniv ▸ Finset.mem_univ 1
      simp at h1⟩
  have hp₀_unique : ∀ p : Bipartition 2, p = p₀ := by
    intro p
    ext i
    fin_cases i
    · simpa [p₀] using p.zero_mem_left.2
    · simp only [p₀, Finset.mem_singleton]
      constructor
      · intro h1
        exfalso
        apply p.left_ne_univ
        ext j
        fin_cases j
        · exact iff_of_true p.zero_mem_left.2 (Finset.mem_univ _)
        · exact iff_of_true h1 (Finset.mem_univ _)
      · intro h
        exact absurd h (by decide)
  have hg_eq : g = mixedHessianForm cChart y p₀ := by
    rcases hg with ⟨t, _, htsum, rfl⟩
    have hsum1 : t p₀ = 1 := by
      have : ∑ p : Bipartition 2, t p = t p₀ :=
        Finset.sum_eq_single p₀ (fun p _ hp ↦ absurd (hp₀_unique p) hp)
          (fun hp ↦ absurd (Finset.mem_univ p₀) hp)
      linarith
    rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ absurd (hp₀_unique p) hp)
      (fun hp ↦ absurd (Finset.mem_univ p₀) hp), hsum1, one_smul]
  have hp₀_right : p₀.right = {1} := by
    ext i
    fin_cases i <;> simp [p₀, Bipartition.right]
  let B := mixedHessianBlock cChart y 0 1
  have hg_apply : ∀ v w : TangentProd d,
      g v w = B (tangentBlockProj d 0 v) (tangentBlockProj d 1 w) +
        B (tangentBlockProj d 0 w) (tangentBlockProj d 1 v) := by
    intro v w
    rw [hg_eq, mixedHessianForm_apply, hp₀_right]
    simp only [p₀, Finset.sum_singleton]
    rw [mixedHessianBlock_symm hc 1 0]
  let V₀ : Subspace ℝ (TangentProd d) := LinearMap.range (tangentBlockInj d 0).toLinearMap
  let V₁ : Subspace ℝ (TangentProd d) := LinearMap.range (tangentBlockInj d 1).toLinearMap
  have hcompl : IsCompl V₀ V₁ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro v ⟨⟨u₀, rfl⟩, ⟨u₁, hu₁⟩⟩
      have h0 := congrArg (tangentBlockProj d 0) hu₁
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        tangentBlockProj_tangentBlockInj_self,
        tangentBlockProj_tangentBlockInj_of_ne d (by decide : (0 : Fin 2) ≠ 1)] at h0
      subst h0
      simp
    · rw [eq_top_iff]
      intro v _
      have hv : v = tangentBlockInj d 0 (tangentBlockProj d 0 v) +
          tangentBlockInj d 1 (tangentBlockProj d 1 v) := by
        simpa [Fin.sum_univ_two] using (sum_tangentBlockInj_tangentBlockProj d v).symm
      rw [hv]
      exact Submodule.add_mem_sup ⟨tangentBlockProj d 0 v, rfl⟩ ⟨tangentBlockProj d 1 v, rfl⟩
  have hiso₀ : g.toQuadraticMap.IsTotallyIsotropic V₀ :=
    QuadraticMap.isTotallyIsotropic_iff.mpr fun {v} hv ↦ by
      rcases hv with ⟨u, rfl⟩
      rw [LinearMap.BilinMap.toQuadraticMap_apply, hg_apply]
      simp
  have hiso₁ : g.toQuadraticMap.IsTotallyIsotropic V₁ :=
    QuadraticMap.isTotallyIsotropic_iff.mpr fun {v} hv ↦ by
      rcases hv with ⟨u, rfl⟩
      rw [LinearMap.BilinMap.toQuadraticMap_apply, hg_apply]
      simp
  have hpos_eq_neg : formSigNeg g = formSigPos g :=
    QuadraticForm.sigNeg_eq_sigPos_of_isCompl g.toQuadraticMap hcompl hiso₀ hiso₁
  have hrad_iff : ∀ v : TangentProd d,
      v ∈ g.toQuadraticMap.radical ↔
        tangentBlockProj d 0 v ∈ LinearMap.ker B ∧
        tangentBlockProj d 1 v ∈ LinearMap.ker B.flip := by
    intro v
    rw [QuadraticMap.mem_radical_iff']
    constructor
    · intro hv
      have hv0 := hv.1
      rw [LinearMap.BilinMap.toQuadraticMap_apply, hg_apply] at hv0
      refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
      · ext w₁
        have h := hv.2 (tangentBlockInj d 1 w₁)
        rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply] at h
        simp only [map_add, LinearMap.add_apply, hg_apply,
          tangentBlockProj_tangentBlockInj_of_ne d (by decide : (0 : Fin 2) ≠ 1),
          tangentBlockProj_tangentBlockInj_self, map_zero, LinearMap.zero_apply,
          add_zero, zero_add] at h
        simp only [LinearMap.zero_apply]
        linarith
      · ext w₀
        have h := hv.2 (tangentBlockInj d 0 w₀)
        rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply] at h
        simp only [map_add, LinearMap.add_apply, hg_apply,
          tangentBlockProj_tangentBlockInj_of_ne d (by decide : (1 : Fin 2) ≠ 0),
          tangentBlockProj_tangentBlockInj_self, map_zero, add_zero, zero_add] at h
        simp only [LinearMap.flip_apply, LinearMap.zero_apply]
        linarith
    · rintro ⟨h0, h1⟩
      have h0' : B (tangentBlockProj d 0 v) = 0 := LinearMap.mem_ker.mp h0
      have h1' : ∀ w₀, B w₀ (tangentBlockProj d 1 v) = 0 := fun w₀ ↦
        LinearMap.ext_iff.mp (LinearMap.mem_ker.mp h1) w₀
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [LinearMap.BilinMap.toQuadraticMap_apply, hg_apply, h0']
        simp
      · rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply]
        simp [hg_apply, h0', h1']
  let radEquiv : g.toQuadraticMap.radical ≃ₗ[ℝ] LinearMap.ker B × LinearMap.ker B.flip :=
    { toFun := fun v ↦
        (⟨tangentBlockProj d 0 v.1, (hrad_iff v.1).mp v.2 |>.1⟩,
         ⟨tangentBlockProj d 1 v.1, (hrad_iff v.1).mp v.2 |>.2⟩)
      invFun := fun p ↦
        ⟨tangentBlockInj d 0 p.1.1 + tangentBlockInj d 1 p.2.1,
          (hrad_iff _).mpr ⟨by simp [p.1.2], by simp [p.2.2]⟩⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun v ↦ by
        apply Subtype.ext
        simpa [Fin.sum_univ_two] using sum_tangentBlockInj_tangentBlockProj d v.1
      right_inv := fun ⟨p0, p1⟩ ↦ by
        ext <;> simp }
  have hrank_flip : Module.finrank ℝ (LinearMap.range B.flip) = r := by
    have hflip_eq : LinearMap.range B.flip = LinearMap.range B.dualMap := by
      have hcomp : B.flip =
          B.dualMap.comp (Module.evalEquiv ℝ (EuclideanSpace ℝ (Fin (d 1)))).toLinearMap := by
        ext u₁ u₀
        rfl
      rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    rw [hflip_eq, LinearMap.range_dualMap_eq_dualAnnihilator_ker B,
      LinearEquiv.finrank_eq (Subspace.quotEquivAnnihilator (LinearMap.ker B)).symm,
      LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange B)]
  have hrk0 : r + Module.finrank ℝ (LinearMap.ker B) = d 0 := by
    have h := LinearMap.finrank_range_add_finrank_ker B
    simpa [r, finrank_euclideanSpace] using h
  have hrk1 : r + Module.finrank ℝ (LinearMap.ker B.flip) = d 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker B.flip
    simpa [hrank_flip, finrank_euclideanSpace] using h
  have hrad_dim : Module.finrank ℝ g.toQuadraticMap.radical = d 0 + d 1 - 2 * r := by
    rw [LinearEquiv.finrank_eq radEquiv, Module.finrank_prod]
    omega
  have htotal : formSigPos g + formSigNeg g + formSigZero g = d 0 + d 1 := by
    simpa [Fin.sum_univ_two] using formSigPos_add_formSigNeg_add_formSigZero g
  rw [formSigZero_eq_finrank_radical, hrad_dim, hpos_eq_neg] at htotal
  have hpos_r : formSigPos g = r := by omega
  have hneg_r : formSigNeg g = r := by omega
  have hzero_r : formSigZero g = d 0 + d 1 - 2 * r := by
    rw [formSigZero_eq_finrank_radical, hrad_dim]
  exact ⟨hpos_r, hneg_r, hzero_r⟩

/-- Local $C^2$ submanifold chart around `x ∈ X` identifying `W ∩ X` with `Metric.ball 0 R` in
`ℝ^d`, as produced by `IsC2Submanifold.exists_convex_bilipschitz_chart`. -/
def IsLocalC2Chart {N d : ℕ} (X : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (W : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsOpen W ∧ x ∈ W ∧ 0 < R ∧
  ContDiffOn ℝ 2 ψ W ∧
  ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) ∧
  MapsTo ψ (W ∩ X) (Metric.ball 0 R) ∧
  MapsTo ψ_inv (Metric.ball 0 R) (W ∩ X) ∧
  LeftInvOn ψ_inv ψ (W ∩ X) ∧
  RightInvOn ψ_inv ψ (Metric.ball 0 R)

/-- Every `C^2` embedded submanifold admits a local `C^2` chart around every point. -/
theorem IsC2Submanifold.exists_isLocalC2Chart {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ X) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
      (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
      IsLocalC2Chart X x W R ψ ψ_inv := by
  obtain ⟨W₀, R, ψ, ψ_inv, _, _, hW₀, hxW₀, hR, hψ, hψ_inv, hmaps_to, hmaps_from, _, hleft,
    hright, _, _⟩ := hX.exists_convex_bilipschitz_chart hx
  exact ⟨W₀, R, ψ, ψ_inv, hW₀, hxW₀, hR, hψ, hψ_inv, hmaps_to, hmaps_from, hleft, hright⟩

/-- **Positive Signature Condition `(PS(κ))`** (`\label{signature-condition}`): at every point
`x ∈ ∏_i X_i`, there exist local `C^2` submanifold charts `(ψ_i, ψ_i^{-1})` around `x_i` and a
bilinear form `g ∈ G_c` in these charts with at least `κ` positive eigenvalues (`κ ≤ d^+(g)`). -/
def PositiveSignatureCondition (N : ℕ) (m : ℕ) (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) (κ : ℕ) : Prop :=
  ∀ x : Fin m → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
    ∃ (W : Fin m → Set (EuclideanSpace ℝ (Fin N)))
      (R : Fin m → ℝ)
      (ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (g : LinearMap.BilinForm ℝ (TangentProd d)),
      (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
      inConvexHullMixedForms (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (x i)) g ∧
      κ ≤ formSigPos g

/-- Definitional unfolding of `PositiveSignatureCondition`. -/
theorem positiveSignatureCondition_def (N : ℕ) (m : ℕ) (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ) (κ : ℕ) :
    PositiveSignatureCondition N m d X c κ ↔
      ∀ x : Fin m → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
        ∃ (W : Fin m → Set (EuclideanSpace ℝ (Fin N)))
          (R : Fin m → ℝ)
          (ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
          (ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
          (g : LinearMap.BilinForm ℝ (TangentProd d)),
          (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
          inConvexHullMixedForms (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (x i)) g ∧
          κ ≤ formSigPos g :=
  Iff.rfl

/-- Under `(PS(κ))`, if every `X_i` is nonempty, then `κ ≤ ∑_i d_i - max_i d_i` (Remark 2.2). -/
theorem PositiveSignatureCondition.le_sum_dim_sub_max_dim {N m : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} {κ : ℕ}
    (hPS : PositiveSignatureCondition N m d X c κ)
    (hX_ne : ∀ i : Fin m, (X i).Nonempty) :
    κ ≤ (∑ i : Fin m, d i) - Finset.univ.sup d := by
  choose x hx using hX_ne
  obtain ⟨_, _, _, _, g, _, hg, hκ⟩ := hPS x hx
  exact hκ.trans (formSigPos_le_sum_dim_sub_max_dim hg)

end SignatureAndCondition

end Papers.arxiv_2307_03023
