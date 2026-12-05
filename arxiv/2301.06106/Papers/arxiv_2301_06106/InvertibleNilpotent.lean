module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
import Papers.arxiv_2301_06106.Defs

/-!
# Invertible-Plus-Nilpotent Matrix Decompositions of Fixed Nilpotence Index

Self-contained proof over an arbitrary field of the rank characterization of matrices expressible
as `U + N` with `IsUnit U` and `N ^ k = 0`, proved directly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.isUnit_add_pow_eq_zero_iff`: for any `n : ℕ`, `1 ≤ k`, a field `F`,
  and `A : Matrix (Fin n) (Fin n) F`, `A` decomposes as `U + N` with `IsUnit U` and `N ^ k = 0`
  iff `n ≤ k * A.rank`.

## Source correspondence

* Section 2 (`main.tex:97-99`, citing `[DGL3, Theorem 2.7]`): proved
  directly over an arbitrary field `F` for all `n : ℕ` and all `A : Matrix (Fin n) (Fin n) F`
  (strictly generalizing the `n ≥ 2, A ≠ 0` hypotheses of Theorem 2.1, since the equivalence also
  holds for `A = 0` and for `n < 2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open PaperLib Polynomial
open scoped Matrix

/-! ### Forward direction and basic invertibility helpers -/

section BasicHelpers

variable {F : Type*} [Field F]

private lemma finrank_ker_pow_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) (k : ℕ) :
    Module.finrank F (LinearMap.ker (f ^ k)) ≤ k * Module.finrank F (LinearMap.ker f) := by
  induction k with
  | zero =>
    rw [show LinearMap.ker (f ^ 0) = ⊥ by ext v; simp [pow_zero]]; simp
  | succ k ih =>
    let g : LinearMap.ker (f ^ (k + 1)) →ₗ[F] LinearMap.ker f :=
      { toFun := fun v ↦ ⟨(f ^ k) v.1, LinearMap.mem_ker.mpr (by
          simpa [pow_succ', mul_apply_eq_comp] using LinearMap.mem_ker.mp v.2)⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hrange : Module.finrank F (LinearMap.range g) ≤ Module.finrank F (LinearMap.ker f) :=
      Submodule.finrank_le _
    let inc : LinearMap.ker g →ₗ[F] LinearMap.ker (f ^ k) :=
      { toFun := fun v ↦ ⟨v.1.1, LinearMap.mem_ker.mpr (congrArg Subtype.val
          (LinearMap.mem_ker.mp v.2))⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    have hker_le : Module.finrank F (LinearMap.ker g) ≤ Module.finrank F (LinearMap.ker (f ^ k)) :=
      LinearMap.finrank_le_finrank_of_injective (f := inc) fun _ _ huv ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker (f ^ k) ↦ z.1) huv))
    have hsum : Module.finrank F (LinearMap.ker (f ^ (k + 1))) ≤
        Module.finrank F (LinearMap.ker f) + k * Module.finrank F (LinearMap.ker f) := by omega
    linarith

private lemma mulVecLin_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) (k : ℕ) : M.mulVecLin ^ k = (M ^ k).mulVecLin := by
  induction k with
  | zero => apply LinearMap.ext; intro v; ext i; simp
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.mulVecLin_mul]; rfl

private lemma rank_bound_of_isUnit_add_pow_eq_zero {n k : ℕ} {A U N : Matrix (Fin n) (Fin n) F}
    (hU : IsUnit U) (hN : N ^ k = 0) (hA : A = U + N) : n ≤ k * A.rank := by
  have hfin_top : Module.finrank F (LinearMap.ker (N.mulVecLin ^ k)) = n := by
    rw [show LinearMap.ker (N.mulVecLin ^ k) = ⊤ by rw [mulVecLin_pow_eq, hN]; ext v; simp,
      finrank_top, Module.finrank_fin_fun]
  let φ : LinearMap.ker N.mulVecLin →ₗ[F] LinearMap.range A.mulVecLin :=
    A.mulVecLin.rangeRestrict.comp (Submodule.subtype _)
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have hAv : A *ᵥ (u.1 - v.1) = 0 := by
      rw [Matrix.mulVec_sub, show A *ᵥ u.1 = A *ᵥ v.1 from congrArg Subtype.val huv, sub_self]
    have hNv : N *ᵥ (u.1 - v.1) = 0 := by
      rw [Matrix.mulVec_sub, show N *ᵥ u.1 = 0 from LinearMap.mem_ker.mp u.2,
        show N *ᵥ v.1 = 0 from LinearMap.mem_ker.mp v.2, sub_self]
    have hUv : U *ᵥ (u.1 - v.1) = 0 := by rwa [hA, Matrix.add_mulVec, hNv, add_zero] at hAv
    obtain ⟨uM, rfl⟩ := hU
    exact Subtype.ext (sub_eq_zero.mp (by
      calc u.1 - v.1 = ((uM.inv * uM.val) : Matrix (Fin n) (Fin n) F) *ᵥ (u.1 - v.1) := by simp
        _ = uM.inv *ᵥ (uM.val *ᵥ (u.1 - v.1)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hUv, Matrix.mulVec_zero]))
  have hker_le_rank : Module.finrank F (LinearMap.ker N.mulVecLin) ≤ A.rank := by
    simpa [Matrix.rank] using LinearMap.finrank_le_finrank_of_injective hφ_inj
  calc n = Module.finrank F (LinearMap.ker (N.mulVecLin ^ k)) := hfin_top.symm
    _ ≤ k * Module.finrank F (LinearMap.ker N.mulVecLin) := finrank_ker_pow_le N.mulVecLin k
    _ ≤ k * A.rank := Nat.mul_le_mul_left k hker_le_rank

private lemma isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hM : ∀ v : ι → F, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; exact hM
  let e : (ι → F) ≃ₗ[F] (ι → F) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let M' : Matrix ι ι F := LinearMap.toMatrix' e.symm.toLinearMap
  have hM' : ∀ v, M'.mulVecLin v = e.symm v := fun v ↦ by
    change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) v = e.symm v
    rw [Matrix.toLin'_toMatrix']; rfl
  refine ⟨⟨M, M', ?_, ?_⟩, rfl⟩ <;>
    (apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_one]; apply LinearMap.ext;
      intro v)
  · change M.mulVecLin (M'.mulVecLin v) = v; rw [hM']; exact e.apply_symm_apply v
  · change M'.mulVecLin (M.mulVecLin v) = v; rw [hM']; exact e.symm_apply_apply v

private lemma exists_le_sum_eq {α : Type*} (s : Finset α) (cap : α → ℕ)
    (z : ℕ) (hz : z ≤ ∑ a ∈ s, cap a) :
    ∃ f : α → ℕ, (∀ a ∈ s, f a ≤ cap a) ∧ ∑ a ∈ s, f a = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp at hz ⊢; omega⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hz
    let fa := min z (cap a)
    obtain ⟨g, hg_le, hg_sum⟩ := ih (z - fa) (by omega)
    refine ⟨fun x ↦ if x = a then fa else g x, fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxt
      · simp [fa]
      · simp [show x ≠ a from fun h ↦ ha (h ▸ hxt), hg_le x hxt]
    · have htsum : ∑ x ∈ t, (if x = a then fa else g x) = ∑ x ∈ t, g x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [show x ≠ a from fun h ↦ ha (h ▸ hx)]
      rw [Finset.sum_insert ha, ite_eq_left rfl, htsum, hg_sum]; omega

end BasicHelpers

/-! ### Decomposition predicate and structural closure properties -/

section DecompClosure

variable {F : Type*} [Field F]

private def HasUnitNilpDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) (k : ℕ) : Prop :=
  ∃ U N : Matrix ι ι F, IsUnit U ∧ N ^ k = 0 ∧ M = U + N

private lemma hasUnitNilpDecomp_of_isSimilar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι F} (hAB : Matrix.IsSimilar A B) {k : ℕ}
    (hB : HasUnitNilpDecomp B k) : HasUnitNilpDecomp A k := by
  obtain ⟨P, hP⟩ := hAB
  obtain ⟨U, N, hU, hN, rfl⟩ := hB
  have hconj_pow : ∀ (X : Matrix ι ι F) (m : ℕ),
      (P.inv * X * P.val) ^ m = P.inv * X ^ m * P.val := fun X m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, show P.inv * X ^ m * P.val * (P.inv * X * P.val) =
        P.inv * X ^ m * (P.val * P.inv) * X * P.val by simp only [mul_assoc],
        P.val_inv, mul_one, pow_succ]; simp only [mul_assoc]
  refine ⟨P.inv * U * P.val, P.inv * N * P.val, (P⁻¹.isUnit.mul hU).mul P.isUnit,
    by rw [hconj_pow, hN]; simp, ?_⟩
  calc A = P.inv * (P.val * A * P.inv) * P.val := by simp [mul_assoc]
    _ = P.inv * (U + N) * P.val := by rw [hP]
    _ = P.inv * U * P.val + P.inv * N * P.val := by simp [mul_add, add_mul]

private lemma hasUnitNilpDecomp_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {M : Matrix ι₁ ι₁ F} {k : ℕ}
    (hM : HasUnitNilpDecomp M k) : HasUnitNilpDecomp (M.reindex e e) k := by
  obtain ⟨U, N, hU, hN, rfl⟩ := hM
  let φ := Matrix.reindexAlgEquiv F F e
  exact ⟨φ U, φ N, hU.map φ.toRingHom, by rw [← map_pow, hN, map_zero], map_add φ U N⟩

private lemma fromBlocks_diag_pow {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ F) (B : Matrix ι₂ ι₂ F) (k : ℕ) :
    Matrix.fromBlocks A 0 0 B ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]; simp

private lemma hasUnitNilpDecomp_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ F} {B : Matrix ι₂ ι₂ F} {k : ℕ}
    (hA : HasUnitNilpDecomp A k) (hB : HasUnitNilpDecomp B k) :
    HasUnitNilpDecomp (Matrix.fromBlocks A 0 0 B) k := by
  obtain ⟨_, N₁, ⟨u₁, rfl⟩, hN₁, rfl⟩ := hA
  obtain ⟨_, N₂, ⟨u₂, rfl⟩, hN₂, rfl⟩ := hB
  exact ⟨Matrix.fromBlocks u₁.val 0 0 u₂.val, Matrix.fromBlocks N₁ 0 0 N₂,
    ⟨⟨Matrix.fromBlocks u₁.val 0 0 u₂.val, Matrix.fromBlocks u₁.inv 0 0 u₂.inv,
      by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
      by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩, rfl⟩,
    by rw [fromBlocks_diag_pow, hN₁, hN₂, Matrix.fromBlocks_zero],
    by rw [Matrix.fromBlocks_add]; simp⟩

private lemma blockDiagonal'_pow {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i, Matrix (m i) (m i) F) (k : ℕ) :
    Matrix.blockDiagonal' B ^ k = Matrix.blockDiagonal' (fun i ↦ B i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Matrix.blockDiagonal'_one.symm
  | succ k ih => rw [pow_succ, ih, ← Matrix.blockDiagonal'_mul]; simp only [← pow_succ]

private lemma isUnit_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) F} (hB : ∀ i, IsUnit (B i)) :
    IsUnit (Matrix.blockDiagonal' B) := by
  choose u hu using hB
  refine ⟨⟨Matrix.blockDiagonal' B, Matrix.blockDiagonal' (fun i ↦ (u i).inv), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ B i * (u i).inv) = 1 from
      funext fun i ↦ by rw [← hu i, Units.val_inv]; rfl, Matrix.blockDiagonal'_one]
  · rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ (u i).inv * B i) = 1 from
      funext fun i ↦ by rw [← hu i, Units.inv_val]; rfl, Matrix.blockDiagonal'_one]

private lemma hasUnitNilpDecomp_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) F} {k : ℕ} (hB : ∀ i, HasUnitNilpDecomp (B i) k) :
    HasUnitNilpDecomp (Matrix.blockDiagonal' B) k := by
  classical
  choose U N hU hN hEq using hB
  exact ⟨Matrix.blockDiagonal' U, Matrix.blockDiagonal' N, isUnit_blockDiagonal' hU,
    by rw [blockDiagonal'_pow, show (fun i ↦ N i ^ k) = 0 from funext hN,
      Matrix.blockDiagonal'_zero],
    by rw [← Matrix.blockDiagonal'_add]; exact congrArg _ (funext hEq)⟩

end DecompClosure

/-! ### Building Blocks A and B via chain-nilpotent endomorphisms -/

section BuildingBlocks

variable {F : Type*} [Field F]

/-- Chain-nilpotent action on `α ⊕ (Σ i : α, Fin (p i))`: for each `i` with `p i ≥ 1`, cycles
`f_{i,0} ↦ f_{i,1} ↦ ⋯ ↦ f_{i,p i - 1} ↦ e_i - f_{i,0} ↦ 0` with `N(e_i) = N(f_{i,0})`. -/
private def chainFun {α : Type*} (p : α → ℕ) (v : α ⊕ (Σ i : α, Fin (p i)) → F) :
    α ⊕ (Σ i : α, Fin (p i)) → F
  | Sum.inl i =>
      if hp : 0 < p i then
        v (Sum.inr ⟨i, ⟨p i - 1, by omega⟩⟩) + if p i = 1 then v (Sum.inl i) else 0
      else 0
  | Sum.inr ⟨i, j⟩ =>
      if hj : j.1 = 0 then
        -(v (Sum.inr ⟨i, ⟨p i - 1, Nat.sub_lt (Nat.pos_of_ne_zero
          (Nat.ne_zero_of_lt j.2)) Nat.one_pos⟩⟩) +
            if p i = 1 then v (Sum.inl i) else 0)
      else
        v (Sum.inr ⟨i, ⟨j.1 - 1, by omega⟩⟩) + if j.1 = 1 then v (Sum.inl i) else 0

private def chainLin {α : Type*} (p : α → ℕ) :
    Module.End F (α ⊕ (Σ i : α, Fin (p i)) → F) where
  toFun := chainFun p
  map_add' _ _ := by
    ext x; rcases x with i | ⟨i, j⟩ <;> simp only [chainFun, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' _ _ := by
    ext x; rcases x with i | ⟨i, j⟩ <;>
      simp only [chainFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> split_ifs <;> ring

private lemma chainLin_apply {α : Type*} (p : α → ℕ) (v : α ⊕ (Σ i : α, Fin (p i)) → F) :
    chainLin (F := F) p v = chainFun p v := rfl

private lemma chainLin_inr_zero {α : Type*} (p : α → ℕ)
    (v : α ⊕ (Σ i : α, Fin (p i)) → F) (i : α) (hp : 0 < p i) :
    chainLin (F := F) p v (Sum.inr ⟨i, ⟨0, hp⟩⟩) = -(chainLin (F := F) p v (Sum.inl i)) := by
  simp [chainLin_apply, chainFun, hp]

/-- Coordinate-wise nilpotency invariant after `t` applications of `chainLin p`. -/
private def ChainState {α : Type*} (p : α → ℕ) (i : α) (t : ℕ)
    (v : α ⊕ (Σ a : α, Fin (p a)) → F) : Prop :=
  (∀ hp : 0 < p i, v (Sum.inr ⟨i, ⟨0, hp⟩⟩) + v (Sum.inl i) = 0) ∧
  (∀ j : Fin (p i), 1 ≤ j.1 → j.1 < t → v (Sum.inr ⟨i, j⟩) = 0) ∧
  (p i < t → v (Sum.inl i) = 0)

private lemma chainState_one {α : Type*} (p : α → ℕ) (i : α)
    (v : α ⊕ (Σ a : α, Fin (p a)) → F) : ChainState (F := F) p i 1 (chainLin (F := F) p v) :=
  ⟨fun hp ↦ by rw [chainLin_inr_zero, neg_add_cancel], fun _ _ _ ↦ by omega,
    fun hlt ↦ by simp [chainLin_apply, chainFun, show ¬ 0 < p i by omega]⟩

private lemma chainState_step {α : Type*} (p : α → ℕ) (i : α) (t : ℕ)
    {v : α ⊕ (Σ a : α, Fin (p a)) → F} (hv : ChainState (F := F) p i t v) :
    ChainState (F := F) p i (t + 1) (chainLin (F := F) p v) := by
  refine ⟨fun hp ↦ by rw [chainLin_inr_zero, neg_add_cancel], fun j hj1 hjt ↦ ?_, fun hpt ↦ ?_⟩
  · rw [chainLin_apply, chainFun, dite_eq_right (by omega)]
    by_cases h1 : j.1 = 1
    · have hpos : 0 < p i := by omega
      rw [ite_eq_left h1, show (⟨j.1 - 1, by omega⟩ : Fin (p i)) = ⟨0, hpos⟩ from
        Fin.ext (by dsimp; omega)]; exact hv.1 hpos
    · rw [ite_eq_right h1, add_zero]
      exact hv.2.1 ⟨j.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · rw [chainLin_apply, chainFun]
    by_cases hp : 0 < p i
    · rw [dite_eq_left hp]
      by_cases hp1 : p i = 1
      · rw [ite_eq_left hp1, show (⟨p i - 1, by omega⟩ : Fin (p i)) = ⟨0, hp⟩ from
          Fin.ext (by dsimp; omega)]; exact hv.1 hp
      · rw [ite_eq_right hp1, add_zero]
        exact hv.2.1 ⟨p i - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · rw [dite_eq_right hp]

private lemma chainState_pow_of_state {α : Type*} (p : α → ℕ) (i : α) (t d : ℕ)
    {v : α ⊕ (Σ a : α, Fin (p a)) → F} (hv : ChainState (F := F) p i t v) :
    ChainState (F := F) p i (t + d) ((chainLin (F := F) p ^ d) v) := by
  induction d with
  | zero => simpa using hv
  | succ d ih => rw [pow_succ', mul_apply_eq_comp]; exact chainState_step p i (t + d) ih

private lemma chainState_pow {α : Type*} (p : α → ℕ) (i : α) {t : ℕ} (ht : 1 ≤ t)
    (v : α ⊕ (Σ a : α, Fin (p a)) → F) :
    ChainState (F := F) p i t ((chainLin (F := F) p ^ t) v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm, pow_add, pow_one, mul_apply_eq_comp, add_comm]
  exact chainState_pow_of_state p i 1 d (chainState_one p i v)

private lemma chainState_eq_zero {α : Type*} (p : α → ℕ) (i : α) (t : ℕ)
    {v : α ⊕ (Σ a : α, Fin (p a)) → F} (hv : ChainState (F := F) p i t v) (hp : p i < t) :
    v (Sum.inl i) = 0 ∧ ∀ j : Fin (p i), v (Sum.inr ⟨i, j⟩) = 0 := by
  have hinl : v (Sum.inl i) = 0 := hv.2.2 hp
  refine ⟨hinl, fun j ↦ ?_⟩
  by_cases hj0 : j.1 = 0
  · have hpos : 0 < p i := by omega
    rw [show j = ⟨0, hpos⟩ from Fin.ext (by dsimp; omega)]
    have hsum := hv.1 hpos; rwa [hinl, add_zero] at hsum
  · exact hv.2.1 j (by omega) (by omega)

private lemma chainLin_eq_zero_of_inl_zero {α : Type*} (p : α → ℕ)
    {v : α ⊕ (Σ i : α, Fin (p i)) → F} (hinl : ∀ i : α, v (Sum.inl i) = 0)
    (hL : chainLin (F := F) p v = 0) : v = 0 := by
  ext x; rcases x with i | ⟨i, j⟩
  · exact hinl i
  · by_cases hlast : j.1 + 1 < p i
    · have h1 := congrFun hL (Sum.inr ⟨i, ⟨j.1 + 1, hlast⟩⟩)
      rwa [chainLin_apply, chainFun, dite_eq_right (by dsimp; omega),
        show (if j.1 + 1 = 1 then v (Sum.inl i) else 0) = 0 by split_ifs <;> simp [hinl],
        show (⟨j.1 + 1 - 1, by omega⟩ : Fin (p i)) = j from Fin.ext rfl, add_zero] at h1
    · have h1 := congrFun hL (Sum.inl i)
      rw [chainLin_apply, chainFun, dite_eq_left (by omega : 0 < p i),
        show (if p i = 1 then v (Sum.inl i) else 0) = 0 by split_ifs <;> simp [hinl],
        add_zero] at h1
      rwa [show j = ⟨p i - 1, by omega⟩ from Fin.ext (by dsimp; omega)]

/-- Shared matrix-to-endomorphism reduction for Building Blocks A and B. -/
private lemma hasUnitNilpDecomp_fromBlocks_of_lin {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℕ} {s k : ℕ} (hp_sum : ∑ i : α, p i = s) {M : Matrix α α F}
    (L : Module.End F (α ⊕ (Σ i : α, Fin (p i)) → F)) (hLpow : L ^ k = 0)
    (hU : ∀ v : α ⊕ (Σ i : α, Fin (p i)) → F,
      Matrix.fromBlocks M 0 0 (0 : Matrix (Σ i : α, Fin (p i)) (Σ i : α, Fin (p i)) F) *ᵥ v =
        L v → v = 0) :
    HasUnitNilpDecomp (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin s) (Fin s) F)) k := by
  let ι₀ := Σ i : α, Fin (p i)
  let e : (α ⊕ ι₀) ≃ (α ⊕ Fin s) := Equiv.sumCongr (Equiv.refl α)
    (Fintype.equivFinOfCardEq (by simp [ι₀, Fintype.card_sigma, hp_sum]))
  rw [show Matrix.fromBlocks M 0 0 (0 : Matrix (Fin s) (Fin s) F) =
      (Matrix.fromBlocks M 0 0 (0 : Matrix ι₀ ι₀ F)).reindex e e by
    ext x y; cases x <;> cases y <;> simp [e, Matrix.fromBlocks]]
  apply hasUnitNilpDecomp_reindex e
  let N : Matrix (α ⊕ ι₀) (α ⊕ ι₀) F := LinearMap.toMatrix' L
  let A : Matrix (α ⊕ ι₀) (α ⊕ ι₀) F := Matrix.fromBlocks M 0 0 0
  refine ⟨A - N, N, isUnit_of_mulVec_eq_zero fun v hv ↦ hU v ?_, ?_, by abel⟩
  · have h1 : A *ᵥ v - N *ᵥ v = 0 := by simpa [Matrix.sub_mulVec] using hv
    have hNv : N *ᵥ v = L v := by
      change (Matrix.toLin' (LinearMap.toMatrix' L)) v = L v; rw [Matrix.toLin'_toMatrix']
    rw [hNv] at h1; exact sub_eq_zero.mp h1
  · apply Matrix.toLin'.injective; rw [Matrix.toLin'_pow, Matrix.toLin'_toMatrix', hLpow, map_zero]

/-- **Building Block A**: `fromBlocks B₀ 0 0 0` with `IsUnit B₀` and `s₀ ≤ (k - 1) * card α`
decomposes as `U + N` with `IsUnit U` and `N ^ k = 0`. -/
private lemma hasUnitNilpDecomp_fromBlocks_unit_zero {α : Type*} [Fintype α] [DecidableEq α]
    {s₀ k : ℕ} (hk : 2 ≤ k) {B₀ : Matrix α α F} (hB₀ : IsUnit B₀)
    (hs₀ : s₀ ≤ (k - 1) * Fintype.card α) :
    HasUnitNilpDecomp (Matrix.fromBlocks B₀ 0 0 (0 : Matrix (Fin s₀) (Fin s₀) F)) k := by
  obtain ⟨p, hp_le, hp_sum⟩ := exists_le_sum_eq Finset.univ (fun _ : α ↦ k - 1) s₀
    (by simpa [mul_comm] using hs₀)
  refine hasUnitNilpDecomp_fromBlocks_of_lin hp_sum (chainLin p) ?_ ?_
  · apply LinearMap.ext; intro v; ext x; rcases x with i | ⟨i, j⟩
    · have hi := hp_le i (Finset.mem_univ i)
      exact (chainState_eq_zero p i k (chainState_pow p i (by omega) v) (by omega)).1
    · have hi := hp_le i (Finset.mem_univ i)
      exact (chainState_eq_zero p i k (chainState_pow p i (by omega) v) (by omega)).2 j
  · intro v hAv
    have hinr0 : ∀ (i : α) (j : Fin (p i)), chainLin (F := F) p v (Sum.inr ⟨i, j⟩) = 0 :=
      fun i j ↦ by rw [← hAv]; simp [Matrix.fromBlocks_mulVec]
    have hB0x : B₀ *ᵥ (v ∘ Sum.inl) = 0 := by
      ext i
      rw [show (B₀ *ᵥ (v ∘ Sum.inl)) i =
          (Matrix.fromBlocks B₀ 0 0 (0 : Matrix (Σ a, Fin (p a)) _ F) *ᵥ v) (Sum.inl i) by
        simp [Matrix.fromBlocks_mulVec], hAv]
      by_cases hp : 0 < p i
      · exact neg_eq_zero.mp ((chainLin_inr_zero (F := F) p v i hp).symm.trans (hinr0 i ⟨0, hp⟩))
      · simp [chainLin_apply, chainFun, hp]
    obtain ⟨u₀, hu₀⟩ := hB₀
    have hx0 : v ∘ Sum.inl = 0 := by
      calc v ∘ Sum.inl = (u₀.inv * u₀.val) *ᵥ (v ∘ Sum.inl) := by simp
        _ = u₀.inv *ᵥ (B₀ *ᵥ (v ∘ Sum.inl)) := by rw [Matrix.mulVec_mulVec, hu₀]
        _ = 0 := by rw [hB0x, Matrix.mulVec_zero]
    have hLv0 : chainLin (F := F) p v = 0 := by
      rw [← hAv]; ext x; rcases x with i | ⟨i, j⟩
      · rw [show (Matrix.fromBlocks B₀ 0 0 (0 : Matrix (Σ a, Fin (p a)) _ F) *ᵥ v) (Sum.inl i) =
            (B₀ *ᵥ (v ∘ Sum.inl)) i by simp [Matrix.fromBlocks_mulVec], hB0x]; rfl
      · simp [Matrix.fromBlocks_mulVec]
    exact chainLin_eq_zero_of_inl_zero p (fun i ↦ congrFun hx0 i) hLv0

/-- Perturbed chain-nilpotent action for a nilpotent Jordan block of size `m ≥ 2`: extends
`chainFun p` by mapping `e_{m-1}` to `f_{0,0}` (when `p 0 > 0`) or `-e_0` (when `p 0 = 0`). -/
private def jordanChainFun {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℕ)
    (v : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F) : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F
  | Sum.inl i =>
      chainFun p v (Sum.inl i) -
        if i.1 = 0 ∧ p ⟨0, by omega⟩ = 0 then v (Sum.inl ⟨m - 1, by omega⟩) else 0
  | Sum.inr ⟨i, j⟩ =>
      chainFun p v (Sum.inr ⟨i, j⟩) +
        if i.1 = 0 ∧ j.1 = 0 then v (Sum.inl ⟨m - 1, by omega⟩) else 0

private def jordanChainLin {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℕ) :
    Module.End F (Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F) where
  toFun := jordanChainFun hm p
  map_add' u v := by
    ext x
    have h := congrFun ((chainLin (F := F) p).map_add u v) x
    simp only [chainLin_apply, Pi.add_apply] at h
    rcases x with i | ⟨i, j⟩ <;> simp only [jordanChainFun, Pi.add_apply, h] <;> split_ifs <;> ring
  map_smul' c v := by
    ext x
    have h := congrFun ((chainLin (F := F) p).map_smul c v) x
    simp only [chainLin_apply, Pi.smul_apply, smul_eq_mul] at h
    rcases x with i | ⟨i, j⟩ <;>
      simp only [jordanChainFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h] <;>
      split_ifs <;> ring

private lemma jordanChainLin_inl {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℕ)
    (v : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F) (i : Fin m) :
    jordanChainLin (F := F) hm p v (Sum.inl i) =
      chainLin (F := F) p v (Sum.inl i) -
        if i.1 = 0 ∧ p ⟨0, by omega⟩ = 0 then v (Sum.inl ⟨m - 1, by omega⟩) else 0 := rfl

private lemma jordanChainLin_inr {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℕ)
    (v : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F) (i : Fin m) (j : Fin (p i)) :
    jordanChainLin (F := F) hm p v (Sum.inr ⟨i, j⟩) =
      chainLin (F := F) p v (Sum.inr ⟨i, j⟩) +
        if i.1 = 0 ∧ j.1 = 0 then v (Sum.inl ⟨m - 1, by omega⟩) else 0 := rfl

private lemma jordanChainLin_eq_chainLin_of_last_zero {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℕ)
    {v : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F} (hlast : v (Sum.inl ⟨m - 1, by omega⟩) = 0) :
    jordanChainLin (F := F) hm p v = chainLin (F := F) p v := by
  ext x; rcases x with i | ⟨i, j⟩ <;> simp [jordanChainLin_inl, jordanChainLin_inr, hlast]

private lemma jordanChainLin_pow_succ_eq {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℕ}
    (hp_last : p ⟨m - 1, by omega⟩ = 0) (v : Fin m ⊕ (Σ i : Fin m, Fin (p i)) → F) (d : ℕ) :
    (jordanChainLin (F := F) hm p ^ (d + 1)) v =
      (chainLin (F := F) p ^ d) (jordanChainLin (F := F) hm p v) := by
  have hw_last : jordanChainLin (F := F) hm p v (Sum.inl ⟨m - 1, by omega⟩) = 0 := by
    simp [jordanChainLin_inl, chainLin_apply, chainFun, hp_last, show m - 1 ≠ 0 by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    apply jordanChainLin_eq_chainLin_of_last_zero
    cases d with
    | zero => simpa using hw_last
    | succ d' => rw [pow_succ', mul_apply_eq_comp]; simp [chainLin_apply, chainFun, hp_last]

/-- **Building Block B**: `fromBlocks (singleJordanAndZeros m 0) 0 0 0` with `2 ≤ m`, `2 ≤ k`,
and `s ≤ (k - 1) * (m - 1) - 1` decomposes as `U + N` with `IsUnit U` and `N ^ k = 0`. -/
private lemma hasUnitNilpDecomp_fromBlocks_jordan_zero {m s k : ℕ}
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hs : s ≤ (k - 1) * (m - 1) - 1) :
    HasUnitNilpDecomp (Matrix.fromBlocks (singleJordanAndZeros (R := F) m 0) 0 0
      (0 : Matrix (Fin s) (Fin s) F)) k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  let cap : Fin (d + 2) → ℕ := fun i ↦
    if i.1 = 0 then k - 2 else if i.1 + 1 < d + 2 then k - 1 else 0
  have hcap_sum : ∑ i : Fin (d + 2), cap i = (k - 1) * (d + 2 - 1) - 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, show cap 0 = k - 2 by simp [cap],
      show cap (Fin.last d).succ = 0 by simp [cap],
      show ∑ i : Fin d, cap i.castSucc.succ = d * (k - 1) by
        simp [show ∀ i : Fin d, cap i.castSucc.succ = k - 1 from fun i ↦ by simp [cap]],
      add_zero]
    have hmul : (k - 1) * (d + 2 - 1) = (k - 1) + d * (k - 1) := by
      calc (k - 1) * (d + 2 - 1) = (k - 1) * (1 + d) := by congr 1; omega
        _ = (k - 1) + d * (k - 1) := by ring
    omega
  obtain ⟨p, hp_le, hp_sum⟩ := exists_le_sum_eq Finset.univ cap s (by omega)
  have hp0_le : p ⟨0, by omega⟩ ≤ k - 2 := by
    simpa [cap] using hp_le ⟨0, by omega⟩ (Finset.mem_univ _)
  have hp_last : p ⟨d + 2 - 1, by omega⟩ = 0 := by
    have h1 := hp_le ⟨d + 2 - 1, by omega⟩ (Finset.mem_univ _)
    simp only [cap, show d + 2 - 1 ≠ 0 by omega, ↓reduceIte,
      show ¬ (d + 2 - 1 + 1 < d + 2) by omega] at h1; omega
  have hp_lt : ∀ i : Fin (d + 2), p i < k := fun i ↦ by
    have hi := hp_le i (Finset.mem_univ i); simp only [cap] at hi; split_ifs at hi <;> omega
  refine hasUnitNilpDecomp_fromBlocks_of_lin hp_sum (jordanChainLin hm p) ?_ ?_
  · apply LinearMap.ext; intro v
    rw [show (jordanChainLin (F := F) hm p ^ k) v =
        (chainLin (F := F) p ^ (k - 1)) (jordanChainLin (F := F) hm p v) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact jordanChainLin_pow_succ_eq hm hp_last v (k - 1)]
    have hstate : ∀ i : Fin (d + 2),
        (chainLin (F := F) p ^ (k - 1)) (jordanChainLin (F := F) hm p v) (Sum.inl i) = 0 ∧
          ∀ j : Fin (p i), (chainLin (F := F) p ^ (k - 1)) (jordanChainLin (F := F) hm p v)
              (Sum.inr ⟨i, j⟩) = 0 := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · exact chainState_eq_zero p i (k - 1)
          (chainState_pow p i (by omega) (jordanChainLin (F := F) hm p v))
          (by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; omega)
      · have hc1 := chainState_one (F := F) p i v
        have hst1 : ChainState (F := F) p i 1 (jordanChainLin (F := F) hm p v) :=
          ⟨fun hp ↦ by simp only [jordanChainLin_inr, jordanChainLin_inl, hi0, false_and,
              ↓reduceIte, add_zero, sub_zero]; exact hc1.1 hp,
            fun _ _ _ ↦ by omega,
            fun hlt ↦ by simp only [jordanChainLin_inl, hi0, false_and, ↓reduceIte, sub_zero]
                         exact hc1.2.2 hlt⟩
        exact chainState_eq_zero p i (1 + (k - 1))
          (chainState_pow_of_state p i 1 (k - 1) hst1) (by have := hp_lt i; omega)
    ext x; rcases x with i | ⟨i, j⟩ <;> [exact (hstate i).1; exact (hstate i).2 j]
  · intro v hAv
    have hJ_eval : ∀ i : Fin (d + 2),
        (Matrix.fromBlocks (singleJordanAndZeros (R := F) (d + 2) 0) 0 0
          (0 : Matrix (Σ a, Fin (p a)) _ F) *ᵥ v) (Sum.inl i) =
        if h : 0 < i.1 then v (Sum.inl ⟨i.1 - 1, by omega⟩) else 0 := fun i ↦ by
      rw [show (Matrix.fromBlocks (singleJordanAndZeros (R := F) (d + 2) 0) 0 0
          (0 : Matrix (Σ a, Fin (p a)) _ F) *ᵥ v) (Sum.inl i) =
          (singleJordanAndZeros (R := F) (d + 2) 0 *ᵥ (v ∘ Sum.inl)) i by
        simp [Matrix.fromBlocks_mulVec], Matrix.mulVec, dotProduct]
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [singleJordanAndZeros_apply, show i.1 - 1 + 1 = i.1 by omega, i.2]
        · intro j _ hj; simp [singleJordanAndZeros_apply,
            show i.1 ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hi]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [singleJordanAndZeros_apply, show i.1 ≠ j.1 + 1 by omega]
    have hinr0 : ∀ (i : Fin (d + 2)) (j : Fin (p i)),
        jordanChainLin (F := F) hm p v (Sum.inr ⟨i, j⟩) = 0 := fun i j ↦ by
      rw [← hAv]; simp [Matrix.fromBlocks_mulVec]
    have hinl_lt : ∀ j : Fin (d + 2), j.1 + 1 < d + 2 → v (Sum.inl j) = 0 := fun j hj ↦ by
      let i : Fin (d + 2) := ⟨j.1 + 1, hj⟩
      have hne0 : i.1 ≠ 0 := by dsimp [i]; omega
      rw [← show (Matrix.fromBlocks (singleJordanAndZeros (R := F) (d + 2) 0) 0 0
          (0 : Matrix (Σ a, Fin (p a)) _ F) *ᵥ v) (Sum.inl i) = v (Sum.inl j) by
          rw [hJ_eval i, dite_eq_left (by dsimp [i]; omega)]
          exact congrArg (fun x ↦ v (Sum.inl x)) (Fin.ext rfl),
        hAv, jordanChainLin_inl, ite_eq_right (fun h ↦ hne0 h.1), sub_zero]
      by_cases hpi : 0 < p i
      · have hz := hinr0 i ⟨0, hpi⟩
        rw [jordanChainLin_inr, ite_eq_right (fun h ↦ hne0 h.1), add_zero] at hz
        exact neg_eq_zero.mp ((chainLin_inr_zero (F := F) p v i hpi).symm.trans hz)
      · simp [chainLin_apply, chainFun, hpi]
    have hLv_0 : jordanChainLin (F := F) hm p v (Sum.inl ⟨0, by omega⟩) = 0 := by
      rw [← hAv, hJ_eval ⟨0, by omega⟩]; simp
    have hv_last : v (Sum.inl ⟨d + 2 - 1, by omega⟩) = 0 := by
      by_cases hp0 : 0 < p ⟨0, by omega⟩
      · have hch0 : chainLin (F := F) p v (Sum.inl ⟨0, by omega⟩) = 0 := by
          rwa [jordanChainLin_inl, ite_eq_right (fun h ↦ by omega), sub_zero] at hLv_0
        have hr0 := hinr0 ⟨0, by omega⟩ ⟨0, hp0⟩
        rwa [jordanChainLin_inr, ite_eq_left ⟨rfl, rfl⟩,
          chainLin_inr_zero (F := F) p v ⟨0, by omega⟩ hp0, hch0, neg_zero, zero_add] at hr0
      · have hp0_eq : p ⟨0, by omega⟩ = 0 := by omega
        have hch0 : chainLin (F := F) p v (Sum.inl ⟨0, by omega⟩) = 0 := by
          rw [chainLin_apply, chainFun, dite_eq_right (by omega)]
        rwa [jordanChainLin_inl, ite_eq_left ⟨rfl, hp0_eq⟩, hch0, zero_sub, neg_eq_zero] at hLv_0
    have hinl0 : ∀ i : Fin (d + 2), v (Sum.inl i) = 0 := fun i ↦ by
      by_cases hi : i.1 + 1 < d + 2
      · exact hinl_lt i hi
      · rw [show i = ⟨d + 2 - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hv_last
    have hch_zero : chainLin (F := F) p v = 0 := by
      rw [← jordanChainLin_eq_chainLin_of_last_zero hm p hv_last, ← hAv]
      ext x; rcases x with i | ⟨i, j⟩
      · rw [hJ_eval i]; split_ifs <;> [exact hinl0 _; rfl]
      · simp [Matrix.fromBlocks_mulVec]
    exact chainLin_eq_zero_of_inl_zero p hinl0 hch_zero

end BuildingBlocks

/-! ### Main Theorem (Theorem 2.1) -/

section MainTheorem

private lemma isUnit_add_pow_eq_zero_of_rank_bound {F : Type*} [Field F] {n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) F) (hrank : n ≤ k * A.rank) :
    HasUnitNilpDecomp A k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hrank_le : A.rank ≤ n := by
      simpa [Matrix.rank, Module.finrank_fin_fun] using
        Submodule.finrank_le (LinearMap.range A.mulVecLin)
    have hker0 : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [show Module.finrank F (LinearMap.range A.mulVecLin) = n by
        simpa [Matrix.rank] using (show A.rank = n by omega), Module.finrank_fin_fun] at hrn
      omega
    exact ⟨A, 0, isUnit_of_mulVec_eq_zero fun v hv ↦ by
      have hmem : v ∈ (⊥ : Submodule F (Fin n → F)) :=
        (Submodule.finrank_eq_zero.mp hker0) ▸ LinearMap.mem_ker.mpr hv
      simpa using hmem, by simp, by simp⟩
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨s, p, e, hsum, hpe, hsim⟩ := Matrix.exists_isSimilar_sigmaBlockDiag_companion A
    let r : Fin s → ℕ := fun i ↦ (p i ^ e i).natDegree
    let C : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) F :=
      fun i ↦ Matrix.companion (r i) (p i ^ e i)
    have hrank_B : A.rank = ∑ i : Fin s, (C i).rank := by
      rw [hsim.rank_eq, Matrix.rank_sigmaBlockDiag]
    have htri : ∀ i : Fin s, (p i ^ e i).coeff 0 ≠ 0 ∨ (p i = Polynomial.X ∧ e i = 1) ∨
        (p i = Polynomial.X ∧ 2 ≤ e i) := fun i ↦
      Polynomial.monic_irreducible_pow_trichotomy (hpe i).1 (hpe i).2.1 (hpe i).2.2
    have hr_pos : ∀ i : Fin s, 1 ≤ r i := fun i ↦ by
      have hp_deg : 1 ≤ (p i).natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        (hpe i).2.1.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero (hpe i).1 h0 ▸ isUnit_one)
      have hr_eq : r i = e i * (p i).natDegree := by simp only [r, (hpe i).1.natDegree_pow]
      have he1 : 1 ≤ e i := (hpe i).2.2; nlinarith
    let I₁ := {i : Fin s // (p i ^ e i).coeff 0 ≠ 0}
    let I₀ := {i : Fin s // p i = Polynomial.X ∧ e i = 1}
    let I₂ := {i : Fin s // p i = Polynomial.X ∧ 2 ≤ e i}
    have hI1_ne_I0 : ∀ (a : I₁) (b : I₀), a.1 ≠ b.1 := fun a b h ↦
      a.2 (by rw [h, b.2.1, b.2.2, pow_one]; simp)
    have hI1_ne_I2 : ∀ (a : I₁) (b : I₂), a.1 ≠ b.1 := fun a b h ↦
      a.2 (by rw [h, b.2.1, Polynomial.coeff_X_pow, ite_eq_right (by have := b.2.2; omega)])
    have hI2_ne_I0 : ∀ (a : I₂) (b : I₀), a.1 ≠ b.1 := fun a b h ↦ by
      have h1 := a.2.2; have h2 := b.2.2; rw [h] at h1; omega
    let eIdx : Fin s ≃ (I₁ ⊕ I₂) ⊕ I₀ :=
      { toFun := fun i ↦
          if h1 : (p i ^ e i).coeff 0 ≠ 0 then Sum.inl (Sum.inl ⟨i, h1⟩)
          else if h0 : p i = Polynomial.X ∧ e i = 1 then Sum.inr ⟨i, h0⟩
          else Sum.inl (Sum.inr ⟨i, ((htri i).resolve_left h1).resolve_left h0⟩)
        invFun := fun x ↦ match x with
          | Sum.inl (Sum.inl a) => a.1 | Sum.inl (Sum.inr a) => a.1 | Sum.inr a => a.1
        left_inv := fun i ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun x ↦ by
          rcases x with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
          · simp [hi]
          · simp [show ¬ (p i ^ e i).coeff 0 ≠ 0 from fun h ↦ hI1_ne_I2 ⟨i, h⟩ ⟨i, hi⟩ rfl,
              show ¬ (p i = Polynomial.X ∧ e i = 1) from fun h ↦ hI2_ne_I0 ⟨i, hi⟩ ⟨i, h⟩ rfl]
          · simp [hi] }
    have hC_reindex : ∀ (i : Fin s),
        C i = Matrix.reindex (finCongr (show (r i - 1) + 1 = r i by have := hr_pos i; omega))
          (finCongr (show (r i - 1) + 1 = r i by have := hr_pos i; omega))
          (Matrix.companion ((r i - 1) + 1) (p i ^ e i)) := fun i ↦ by
      have hpos := hr_pos i; ext a b
      simp [C, Matrix.companion_apply, show b.1 + 1 < r i ↔ b.1 < r i - 1 by omega]
    have hI1_unit : ∀ a : I₁, IsUnit (C a.1) := fun ⟨i, hi⟩ ↦ by
      rw [hC_reindex i]; exact (Matrix.isUnit_companion_of_coeff_zero_ne_zero hi).map
        (Matrix.reindexAlgEquiv F F _).toRingHom
    have hI1_rank : ∀ a : I₁, (C a.1).rank = r a.1 := fun ⟨i, hi⟩ ↦ by
      have hpos := hr_pos i
      rw [hC_reindex i, Matrix.rank_reindex, Matrix.rank_companion_of_coeff_zero_ne_zero hi]
      dsimp only; omega
    have hI0_zero : ∀ a : I₀, C a.1 = 0 := fun ⟨i, hpX, he1⟩ ↦ by
      have hr1 : r i = 1 := by simp [r, hpX, he1]
      ext x y; have hx_lt : x.1 < r i := x.2
      simp [C, Matrix.companion_apply, show ¬ y.1 + 1 < r i by omega, hpX, he1,
        show x.1 = 0 by omega]
    have hI0_rank : ∀ a : I₀, (C a.1).rank = 0 := fun a ↦ by rw [hI0_zero a]; simp [Matrix.rank]
    have hI2_r : ∀ a : I₂, r a.1 = e a.1 := fun ⟨_, hpX, _⟩ ↦ by simp [r, hpX]
    have hI2_ge : ∀ a : I₂, 2 ≤ r a.1 := fun a ↦ by rw [hI2_r a]; exact a.2.2
    have hI2_eq : ∀ a : I₂, C a.1 = singleJordanAndZeros (R := F) (r a.1) 0 :=
      fun ⟨i, hpX, he2⟩ ↦ by
        rw [singleJordanAndZeros_zero_eq_companion]; simp only [C, hpX, hI2_r ⟨i, hpX, he2⟩]
    have hI2_rank : ∀ a : I₂, (C a.1).rank = r a.1 - 1 := fun ⟨i, hpX, he2⟩ ↦ by
      have hpos := hr_pos i
      rw [hC_reindex i, Matrix.rank_reindex,
        show p i ^ e i = (Polynomial.X : F[X]) ^ ((r i - 1) + 1) by
          rw [hpX, ← hI2_r ⟨i, hpX, he2⟩, show (r i - 1) + 1 = r i by omega],
        Matrix.rank_companion_X_pow]
    let n₀ := ∑ a : I₁, r a.1
    let z := ∑ a : I₀, r a.1
    have hsum_split : n = n₀ + ∑ a : I₂, r a.1 + z := by
      rw [← hsum, ← Equiv.sum_comp eIdx.symm r]; simp [Fintype.sum_sum_type, eIdx, n₀, z]
    have hrank_split : A.rank = n₀ + ∑ a : I₂, (r a.1 - 1) := by
      rw [hrank_B, ← Equiv.sum_comp eIdx.symm fun i ↦ (C i).rank]
      simp [Fintype.sum_sum_type, eIdx, n₀, hI1_rank, hI2_rank, hI0_rank]
    have hz_bound : z ≤ (k - 1) * n₀ + ∑ a : I₂, ((k - 1) * (r a.1 - 1) - 1) := by
      have hmul_sub : ∀ x : ℕ, k * x = x + (k - 1) * x := fun x ↦ by
        rcases k with _ | k'
        · omega
        · simp [Nat.succ_mul, add_comm]
      have hk_sum : k * ∑ a : I₂, (r a.1 - 1) =
          ∑ a : I₂, (r a.1 + ((k - 1) * (r a.1 - 1) - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hge := hI2_ge a
        have hprod : 0 < (k - 1) * (r a.1 - 1) := Nat.mul_pos (by omega) (by omega)
        have hmul := hmul_sub (r a.1 - 1); omega
      have hrank' := hrank
      rw [hrank_split, mul_add, hmul_sub n₀, hk_sum, Finset.sum_add_distrib] at hrank'
      omega
    let s₀ := min z ((k - 1) * n₀)
    obtain ⟨sJ, hsJ_le, hsJ_sum⟩ :=
      exists_le_sum_eq Finset.univ (fun a : I₂ ↦ (k - 1) * (r a.1 - 1) - 1) (z - s₀) (by omega)
    have hz_eq : z = s₀ + ∑ a : I₂, sJ a := by have := min_le_left z ((k - 1) * n₀); omega
    apply hasUnitNilpDecomp_of_isSimilar hsim
    rw [Matrix.sigmaBlockDiag_def]; apply hasUnitNilpDecomp_reindex
    let α₁ := Σ a : I₁, Fin (r a.1)
    let α₀ := Σ a : I₀, Fin (r a.1)
    let eZero : α₀ ≃ Fin s₀ ⊕ (Σ a : I₂, Fin (sJ a)) :=
      Fintype.equivOfCardEq (by simp [α₀, z, Fintype.card_sigma, hz_eq])
    let eSigma : (Σ i : Fin s, Fin (r i)) ≃
        ((α₁ ⊕ Fin s₀) ⊕ (Σ a : I₂, Fin (r a.1) ⊕ Fin (sJ a))) :=
      (Equiv.sigmaCongrLeft' eIdx :
        (Σ i : Fin s, Fin (r i)) ≃ (Σ x : (I₁ ⊕ I₂) ⊕ I₀, Fin (r (eIdx.symm x)))).trans <|
      (Equiv.sumSigmaDistrib (fun x : (I₁ ⊕ I₂) ⊕ I₀ ↦ Fin (r (eIdx.symm x)))).trans <|
      (Equiv.sumCongr
        (Equiv.sumSigmaDistrib (fun x : I₁ ⊕ I₂ ↦ Fin (r (eIdx.symm (Sum.inl x)))))
        eZero).trans <|
      (Equiv.sumSumSumComm α₁ (Σ a : I₂, Fin (r a.1)) (Fin s₀) (Σ a : I₂, Fin (sJ a))).trans <|
      Equiv.sumCongr (Equiv.refl _)
        (Equiv.sigmaSumDistrib (fun a : I₂ ↦ Fin (r a.1)) (fun a : I₂ ↦ Fin (sJ a))).symm
    let B₁ : Matrix α₁ α₁ F := Matrix.blockDiagonal' (fun a : I₁ ↦ C a.1)
    let Mtarget := Matrix.fromBlocks
      (Matrix.fromBlocks B₁ 0 0 (0 : Matrix (Fin s₀) (Fin s₀) F)) 0 0
      (Matrix.blockDiagonal' fun a : I₂ ↦
        Matrix.fromBlocks (singleJordanAndZeros (R := F) (r a.1) 0) 0 0
          (0 : Matrix (Fin (sJ a)) (Fin (sJ a)) F))
    have hI0_l : ∀ (q : α₀) (y : Σ i : Fin s, Fin (r i)),
        Matrix.blockDiagonal' C ⟨q.1.1, q.2⟩ y = 0 := fun q y ↦ by
      rw [Matrix.blockDiagonal'_apply]; split_ifs
      · exact congrFun (congrFun (hI0_zero q.1) _) _
      · rfl
    have hI0_r : ∀ (y : Σ i : Fin s, Fin (r i)) (q : α₀),
        Matrix.blockDiagonal' C y ⟨q.1.1, q.2⟩ = 0 := fun y q ↦ by
      rw [Matrix.blockDiagonal'_apply]; split_ifs with h
      · rw [show C y.1 = 0 by rw [h]; exact hI0_zero q.1]; rfl
      · rfl
    have hM_inr0 : ∀ {a₂ b₂ : I₂} (x : Fin (r a₂.1) ⊕ Fin (sJ a₂))
        (y : Fin (r b₂.1) ⊕ Fin (sJ b₂)),
        (∀ h : a₂ = b₂, Matrix.fromBlocks (singleJordanAndZeros (R := F) (r a₂.1) 0) 0 0
          (0 : Matrix (Fin (sJ a₂)) (Fin (sJ a₂)) F) x (h ▸ y) = 0) →
        Mtarget (Sum.inr ⟨a₂, x⟩) (Sum.inr ⟨b₂, y⟩) = 0 := fun {a₂ b₂} x y hxy ↦ by
      simp only [Mtarget, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
      by_cases hab : a₂ = b₂
      · subst hab; simpa using hxy rfl
      · simp [hab]
    have hM_eq : Matrix.blockDiagonal' C = Mtarget.reindex eSigma.symm eSigma.symm := by
      apply (Matrix.reindexAlgEquiv F F eSigma).injective; ext x y
      change Matrix.blockDiagonal' C (eSigma.symm x) (eSigma.symm y) =
        Mtarget (eSigma (eSigma.symm x)) (eSigma (eSigma.symm y))
      rw [eSigma.apply_symm_apply, eSigma.apply_symm_apply]
      rcases x with (⟨a₁, i₁⟩ | t₁) | ⟨a₂, i₂ | t₂⟩
      · rcases y with (⟨b₁, j₁⟩ | u₁) | ⟨b₂, j₂ | u₂⟩
        · change Matrix.blockDiagonal' C ⟨a₁.1, i₁⟩ ⟨b₁.1, j₁⟩ = B₁ ⟨a₁, i₁⟩ ⟨b₁, j₁⟩
          simp only [B₁, Matrix.blockDiagonal'_apply]
          by_cases hab : a₁ = b₁
          · subst hab; simp
          · simp [hab, show a₁.1 ≠ b₁.1 from fun h ↦ hab (Subtype.ext h)]
        · exact hI0_r ⟨a₁.1, i₁⟩ (eZero.symm (Sum.inl u₁))
        · change Matrix.blockDiagonal' C ⟨a₁.1, i₁⟩ ⟨b₂.1, j₂⟩ = 0
          rw [Matrix.blockDiagonal'_apply, dite_eq_right (hI1_ne_I2 a₁ b₂)]
        · exact hI0_r ⟨a₁.1, i₁⟩ (eZero.symm (Sum.inr ⟨b₂, u₂⟩))
      · rcases y with (_ | _) | ⟨_, _ | _⟩ <;> exact hI0_l (eZero.symm (Sum.inl t₁)) _
      · rcases y with (⟨b₁, j₁⟩ | u₁) | ⟨b₂, j₂ | u₂⟩
        · change Matrix.blockDiagonal' C ⟨a₂.1, i₂⟩ ⟨b₁.1, j₁⟩ = 0
          rw [Matrix.blockDiagonal'_apply, dite_eq_right (hI1_ne_I2 b₁ a₂).symm]
        · exact hI0_r ⟨a₂.1, i₂⟩ (eZero.symm (Sum.inl u₁))
        · change Matrix.blockDiagonal' C ⟨a₂.1, i₂⟩ ⟨b₂.1, j₂⟩ =
            Mtarget (Sum.inr ⟨a₂, Sum.inl i₂⟩) (Sum.inr ⟨b₂, Sum.inl j₂⟩)
          simp only [Mtarget, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
          by_cases hab : a₂ = b₂
          · subst hab; simp [hI2_eq a₂]
          · simp [hab, show a₂.1 ≠ b₂.1 from fun h ↦ hab (Subtype.ext h)]
        · rw [hM_inr0 _ _ fun h ↦ by subst h; simp]
          exact hI0_r ⟨a₂.1, i₂⟩ (eZero.symm (Sum.inr ⟨b₂, u₂⟩))
      · rcases y with (_ | _) | ⟨_, _ | _⟩
        · exact hI0_l (eZero.symm (Sum.inr ⟨a₂, t₂⟩)) _
        · exact hI0_l (eZero.symm (Sum.inr ⟨a₂, t₂⟩)) _
        · rw [hM_inr0 _ _ fun h ↦ by subst h; simp]; exact hI0_l (eZero.symm (Sum.inr ⟨a₂, t₂⟩)) _
        · rw [hM_inr0 _ _ fun h ↦ by subst h; simp]; exact hI0_l (eZero.symm (Sum.inr ⟨a₂, t₂⟩)) _
    rw [hM_eq]; apply hasUnitNilpDecomp_reindex eSigma.symm; apply hasUnitNilpDecomp_fromBlocks
    · have hcard : Fintype.card α₁ = n₀ := by simp [α₁, n₀, Fintype.card_sigma]
      exact hasUnitNilpDecomp_fromBlocks_unit_zero hk2 (isUnit_blockDiagonal' hI1_unit)
        (hcard.symm ▸ min_le_right z ((k - 1) * n₀))
    · exact hasUnitNilpDecomp_blockDiagonal' fun a ↦
        hasUnitNilpDecomp_fromBlocks_jordan_zero (hI2_ge a) hk2 (hsJ_le a (Finset.mem_univ a))

/-- **Theorem 2.1** (`\label{nilpotentmain}`, citing `[DGL3, Theorem 2.7]`): over any field `F`,
for any `n : ℕ` and `1 ≤ k`, a matrix `A : Matrix (Fin n) (Fin n) F` can be written as `A = U + N`
with `U` invertible and `N ^ k = 0` if and only if `n ≤ k * A.rank`. This strictly generalizes the
`n ≥ 2, A ≠ 0` statement in Theorem 2.1, holding for all `n : ℕ` and all matrices `A` (including
`A = 0`). -/
theorem isUnit_add_pow_eq_zero_iff {n k : ℕ} (hk : 1 ≤ k)
    {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    (∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ N ^ k = 0 ∧ A = U + N) ↔
      n ≤ k * A.rank :=
  ⟨fun ⟨_, _, hU, hN, hA⟩ ↦ rank_bound_of_isUnit_add_pow_eq_zero hU hN hA,
    fun hrank ↦ isUnit_add_pow_eq_zero_of_rank_bound hk A hrank⟩

end MainTheorem

end Papers.arxiv_2301_06106
