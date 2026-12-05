module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_01085.MatrixRank
public import Papers.arxiv_2305_01085.OrderedBases

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Forward and Reverse Block-Exchange Counting Bounds

This module formalizes Lemmas 3.3 and 3.4 of Sean McGuinness, *Serial Exchanges in Random
Bases* (`arXiv:2305.01085v1`), under standard Lean axioms.

## Main declarations

- `firstKCols`, `natCard_firstKCols_fiber`: restriction of `W ∈ GL(n, 𝔽)` to its first `k`
  linearly independent columns, with constant fiber size `∏ j ∈ Ico k n, (q^n - q^j)`.
- `prefixXBlocks`, `natCard_prefixXBlocks_isUnit_ge`, `natCard_indX_prefix_ge`: forward
  block-exchange conditioning bound (Lemma 3.3): for every prefix realization of
  $(X_s)_{s < r}$, at least an $\alpha_k$ fraction of extensions satisfy $X_r = 1$.
- `TotalExt`, `GoodExt`, `natCard_totalExt`, `natCard_goodExt_ge`, `prefixYCols`,
  `natCard_prefixYCols_isUnit_ge`, `natCard_indY_prefix_ge`: column-extension rank-filtration
  counting bound and reverse block-exchange conditioning bound (Lemma 3.4): for every prefix
  realization of $(Y_s)_{s < r}$, at least an $\alpha_k$ fraction of extensions satisfy
  $Y_r = 1$.

## Source correspondence

In `main.tex`:

- Section 3,  (lines 405–416): `firstKCols`, `natCard_firstKCols_fiber`,
  `prefixXBlocks`, `natCard_prefixXBlocks_isUnit_ge`, `natCard_indX_prefix_ge`.
- Section 3,  (lines 418–481): `TotalExt`, `GoodExt`, `natCard_totalExt`,
  `natCard_goodExt_ge`, `prefixYCols`, `natCard_prefixYCols_isUnit_ge`, `natCard_indY_prefix_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01085

open Set Function
open Matrix (GeneralLinearGroup)
open scoped Matrix

private lemma natCard_sigmaFiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

private lemma natCard_linIndep_append {𝔽 V : Type*} [Field 𝔽] [Fintype 𝔽]
    [AddCommGroup V] [Module 𝔽 V] [Finite V] {m : ℕ} (s : ℕ)
    {u : Fin m → V} (hu : LinearIndependent 𝔽 u) :
    Nat.card {w : Fin s → V // LinearIndependent 𝔽 (Fin.append u w)} =
      ∏ j : Fin s, (Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ (m + j.val)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  induction s with
  | zero =>
    have hli : ∀ w : Fin 0 → V, LinearIndependent 𝔽 (Fin.append u w) := fun w ↦ by
      have heq : Fin.append u w ∘ Fin.cast (Nat.add_zero m).symm = u :=
        funext fun i ↦ Fin.append_left u w i
      refine (linearIndependent_equiv (finCongr (Nat.add_zero m).symm)).mp ?_
      change LinearIndependent 𝔽 (Fin.append u w ∘ Fin.cast (Nat.add_zero m).symm)
      rw [heq]; exact hu
    have _ : Subsingleton {w : Fin 0 → V // LinearIndependent 𝔽 (Fin.append u w)} :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have _ : Nonempty {w : Fin 0 → V // LinearIndependent 𝔽 (Fin.append u w)} :=
      ⟨⟨Fin.elim0, hli Fin.elim0⟩⟩
    rw [Nat.card_unique]; simp
  | succ s ih =>
    let Base := {w₀ : Fin s → V // LinearIndependent 𝔽 (Fin.append u w₀)}
    let _ : Finite Base := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype Base := Fintype.ofFinite Base
    let _ : Finite {w : Fin (s + 1) → V // LinearIndependent 𝔽 (Fin.append u w)} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    let proj : {w : Fin (s + 1) → V // LinearIndependent 𝔽 (Fin.append u w)} → Base :=
      fun w ↦ ⟨Fin.init w.1, by
        have hsnoc : LinearIndependent 𝔽 (Fin.snoc (Fin.append u (Fin.init w.1))
            (w.1 (Fin.last s))) := by
          rw [← Fin.append_snoc, Fin.snoc_init_self]; exact w.2
        exact (linearIndependent_finSnoc.mp hsnoc).1⟩
    rw [natCard_sigmaFiber proj]
    have hfib : ∀ w₀ : Base,
        Nat.card {w : {w : Fin (s + 1) → V // LinearIndependent 𝔽 (Fin.append u w)} //
          proj w = w₀} =
          Fintype.card 𝔽 ^ Module.finrank 𝔽 V - Fintype.card 𝔽 ^ (m + s) := by
      intro w₀
      let S_w₀ := Submodule.span 𝔽 (Set.range (Fin.append u w₀.1))
      let e : {w : {w : Fin (s + 1) → V // LinearIndependent 𝔽 (Fin.append u w)} //
          proj w = w₀} ≃ ↥((S_w₀ : Set V)ᶜ) :=
        { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1 (Fin.last s), by
            have hw' : Fin.init w.1 = w₀.1 := congr_arg Subtype.val hw
            have hsnoc : LinearIndependent 𝔽 (Fin.snoc (Fin.append u w₀.1) (w.1 (Fin.last s))) := by
              rw [← hw', ← Fin.append_snoc, Fin.snoc_init_self]; exact w.2
            exact (linearIndependent_finSnoc.mp hsnoc).2⟩
          invFun := fun v ↦ ⟨⟨Fin.snoc w₀.1 v.1, by
              rw [Fin.append_snoc]; exact linearIndependent_finSnoc.mpr ⟨w₀.2, v.2⟩⟩,
            Subtype.ext <| funext fun j ↦ by
              change Fin.snoc (α := fun _ ↦ V) w₀.1 v.1 j.castSucc = w₀.1 j; simp⟩
          left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| Subtype.ext <| by
            have hw' : Fin.init w.1 = w₀.1 := congr_arg Subtype.val hw
            change Fin.snoc w₀.1 (w.1 (Fin.last s)) = w.1
            rw [← hw']; exact Fin.snoc_init_self w.1
          right_inv := fun v ↦ Subtype.ext (by simp) }
      have hcS : Fintype.card ↥(S_w₀ : Set V) = Fintype.card 𝔽 ^ (m + s) := by
        change Fintype.card S_w₀ = _
        rw [Module.card_eq_pow_finrank (K := 𝔽) (V := S_w₀), finrank_span_eq_card w₀.2,
          Fintype.card_fin]
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_compl_set,
        Module.card_eq_pow_finrank (K := 𝔽) (V := V), hcS]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := Base)]
    rw [ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- Restriction of `W ∈ GL(n, 𝔽)` to its first `k` linearly independent columns (`k ≤ n`). -/
def firstKCols {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (W : GeneralLinearGroup (Fin n) 𝔽) :
    {M : Matrix (Fin n) (Fin k) 𝔽 // LinearIndependent 𝔽 M.col} :=
  ⟨W.1.submatrix id (Fin.castLE hk),
    (col_linearIndependent W).comp (Fin.castLE hk) (Fin.castLE_injective hk)⟩

/-- Explicit unfolding of `(firstKCols hk W).1`. -/
@[simp] theorem val_firstKCols {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (W : GeneralLinearGroup (Fin n) 𝔽) :
    (firstKCols hk W).1 = W.1.submatrix id (Fin.castLE hk) := by rfl

/-- Restricting `W ∈ GL(n, 𝔽)` to its first `k` columns has constant fiber size
`∏ j ∈ Finset.Ico k n, (q^n - q^j)` over every rank-`k` `n × k` matrix `M`. -/
theorem natCard_firstKCols_fiber {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ} (hk : k ≤ n)
    (M : {M : Matrix (Fin n) (Fin k) 𝔽 // LinearIndependent 𝔽 M.col}) :
    Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hk W = M} =
      ∏ j ∈ Finset.Ico k n, (Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ j) := by
  let ecast : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hk)
  let e : {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hk W = M} ≃
      {w : Fin (n - k) → (Fin n → 𝔽) // LinearIndependent 𝔽 (Fin.append M.1.col w)} :=
    { toFun := fun ⟨W, hW⟩ ↦
        let w : Fin (n - k) → (Fin n → 𝔽) := fun j ↦ W.1.col ⟨k + j.val, by omega⟩
        have happ : Fin.append M.1.col w = W.1.col ∘ ecast := by
          ext x i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) x
          · rw [Fin.append_left]
            have hM := congr_fun (congr_fun (congr_arg Subtype.val hW) i) j
            exact hM.symm
          · rw [Fin.append_right]; rfl
        ⟨w, happ.symm ▸ (linearIndependent_equiv ecast).mpr (col_linearIndependent W)⟩
      invFun := fun w ↦
        let cols : Fin n → (Fin n → 𝔽) := Fin.append M.1.col w.1 ∘ ecast.symm
        let A : Matrix (Fin n) (Fin n) 𝔽 := Matrix.of fun i j ↦ cols j i
        have hli : LinearIndependent 𝔽 A.col := (linearIndependent_equiv ecast.symm).mpr w.2
        ⟨Matrix.GeneralLinearGroup.mk'' A (linearIndependent_col_iff_isUnit_det.mp hli),
          Subtype.ext <| Matrix.ext fun i j ↦ by
            have heq : ecast.symm (Fin.castLE hk j) = Fin.castAdd (n - k) j := by ext; simp [ecast]
            change Fin.append M.1.col w.1 (ecast.symm (Fin.castLE hk j)) i = M.1 i j
            rw [heq, Fin.append_left]; rfl⟩
      left_inv := fun ⟨W, hW⟩ ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        by_cases hj : j.val < k
        · have heq : ecast.symm j = Fin.castAdd (n - k) ⟨j.val, hj⟩ := by ext; simp [ecast]
          change Fin.append M.1.col _ (ecast.symm j) i = W.1 i j
          rw [heq, Fin.append_left]
          exact (congr_fun (congr_fun (congr_arg Subtype.val hW) i) ⟨j.val, hj⟩).symm
        · have heq : ecast.symm j = Fin.natAdd k ⟨j.val - k, by omega⟩ := by
            ext; dsimp [ecast]; omega
          change Fin.append M.1.col _ (ecast.symm j) i = W.1 i j
          rw [heq, Fin.append_right]
          have hfin : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          exact congr_arg (W.1 i) hfin
      right_inv := fun w ↦ Subtype.ext <| funext fun j ↦ funext fun i ↦ by
        have heq : ecast.symm ⟨k + j.val, by omega⟩ = Fin.natAdd k j := by ext; simp [ecast]
        change Fin.append M.1.col w.1 (ecast.symm ⟨k + j.val, by omega⟩) i = w.1 j i
        rw [heq, Fin.append_right] }
  rw [Nat.card_congr e, natCard_linIndep_append (n - k) M.2,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ (k + j)) (n - k)]
  symm
  refine Finset.prod_bij (fun j _ ↦ j - k)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun u hu ↦ ⟨k + u, Finset.mem_Ico.mpr ⟨Nat.le_add_right k u,
      by rw [Finset.mem_range] at hu; omega⟩, Nat.add_sub_cancel_left k u⟩)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Nat.add_sub_of_le hj.1])

/-! #### Section 1: Forward Block-Exchange Conditioning Bound (Lemma 3.3) -/

/-- Tuple of earlier `k × k` blocks `s < r` in the first `k` columns of `W ∈ GL(n, 𝔽)`. -/
def prefixXBlocks {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n) (r : Fin (n / k))
    (W : GeneralLinearGroup (Fin n) 𝔽) :
    {s : Fin (n / k) // s < r} → Matrix (Fin k) (Fin k) 𝔽 :=
  fun s ↦ W.1.submatrix (blockIndex s.1) (Fin.castLE hk)

private def matchXPrefixEquiv {𝔽 : Type*} {n k : ℕ} (r : Fin (n / k))
    (P : {s : Fin (n / k) // s < r} → Matrix (Fin k) (Fin k) 𝔽) :
    {M : Matrix (Fin n) (Fin k) 𝔽 //
      ∀ s : {s : Fin (n / k) // s < r}, M.submatrix (blockIndex s.1) id = P s} ≃
      Matrix (Fin k) (Fin k) 𝔽 × Matrix (Fin (n - (r.val + 1) * k)) (Fin k) 𝔽 :=
  have hk0 : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    exact Nat.not_lt_zero r.val (by simpa using r.isLt)
  { toFun := fun M ↦ (M.1.submatrix (blockIndex r) id,
      Matrix.of fun u j ↦ M.1 ⟨(r.val + 1) * k + u.val, by have := u.isLt; omega⟩ j)
    invFun := fun pair ↦
      ⟨Matrix.of fun i j ↦
        if h₁ : i.val < r.val * k then
          have hs_lt : i.val / k < r.val := (Nat.div_lt_iff_lt_mul hk0).mpr h₁
          P ⟨⟨i.val / k, hs_lt.trans r.isLt⟩, Fin.lt_def.mpr hs_lt⟩
            ⟨i.val % k, Nat.mod_lt i.val hk0⟩ j
        else if h₂ : i.val < (r.val + 1) * k then
          pair.1 ⟨i.val - r.val * k, by
            have hmul : (r.val + 1) * k = r.val * k + k := by ring
            omega⟩ j
        else
          pair.2 ⟨i.val - (r.val + 1) * k, by omega⟩ j,
        fun s ↦ by
          ext t j
          have ht_lt : (blockIndex s.1 t).val < r.val * k := by
            have hs1 : (s.1.val + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k s.2
            have hmul : (s.1.val + 1) * k = s.1.val * k + k := by ring
            rw [val_blockIndex]; have := t.isLt; omega
          simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, ht_lt, ↓reduceDIte]
          congr 1
          · ext; rw [Fin.val_mk, val_blockIndex]
            rw [mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt t.isLt, add_zero]
          · ext; rw [Fin.val_mk, val_blockIndex]
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]⟩
    left_inv := fun M ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      split_ifs with h₁ h₂
      · have hs_lt : i.val / k < r.val := (Nat.div_lt_iff_lt_mul hk0).mpr h₁
        let s₀ : {s : Fin (n / k) // s < r} :=
          ⟨⟨i.val / k, hs_lt.trans r.isLt⟩, Fin.lt_def.mpr hs_lt⟩
        rw [← M.2 s₀]; simp only [Matrix.submatrix_apply, id_eq]
        have hidx : blockIndex s₀.1 ⟨i.val % k, Nat.mod_lt i.val hk0⟩ = i := by
          ext; rw [val_blockIndex]; dsimp [s₀]; rw [mul_comm, Nat.div_add_mod]
        rw [hidx]
      · have hidx : blockIndex r ⟨i.val - r.val * k, by
            have hmul : (r.val + 1) * k = r.val * k + k := by ring
            omega⟩ = i := Fin.ext (by rw [val_blockIndex]; dsimp; omega)
        exact congr_fun (congr_arg M.1 hidx) j
      · have hidx : (⟨(r.val + 1) * k + (i.val - (r.val + 1) * k), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        exact congr_fun (congr_arg M.1 hidx) j
    right_inv := fun ⟨B, R⟩ ↦ Prod.ext
      (Matrix.ext fun t j ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
        have h1 : ¬ (blockIndex r t).val < r.val * k := by rw [val_blockIndex]; omega
        have h2 : (blockIndex r t).val < (r.val + 1) * k := by
          have hmul : (r.val + 1) * k = r.val * k + k := by ring
          rw [val_blockIndex]; have := t.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have ht : (⟨(blockIndex r t).val - r.val * k, by
            have hmul : (r.val + 1) * k = r.val * k + k := by ring
            omega⟩ : Fin k) = t := Fin.ext (by dsimp; rw [val_blockIndex]; omega)
        exact congr_fun (congr_arg B ht) j)
      (Matrix.ext fun u j ↦ by
        simp only [Matrix.of_apply]
        have h1 : ¬ ((r.val + 1) * k + u.val < r.val * k) := by
          have hle : r.val * k ≤ (r.val + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ _)
          omega
        have h2 : ¬ ((r.val + 1) * k + u.val < (r.val + 1) * k) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hu : (⟨(r.val + 1) * k + u.val - (r.val + 1) * k, by omega⟩ :
            Fin (n - (r.val + 1) * k)) = u := Fin.ext (by dsimp; omega)
        exact congr_fun (congr_arg R hu) j) }

private lemma linIndep_col_of_isUnit_block {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    {M : Matrix (Fin n) (Fin k) 𝔽} (r : Fin (n / k))
    (hdet : IsUnit (M.submatrix (blockIndex r) id).det) : LinearIndependent 𝔽 M.col := by
  have hblk : LinearIndependent 𝔽 (M.submatrix (blockIndex r) id).col :=
    linearIndependent_col_iff_isUnit_det.mpr hdet
  let proj : (Fin n → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) :=
    { toFun := fun v t ↦ v (blockIndex r t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearIndependent.of_comp proj hblk

/-- Conditioned on any earlier-block tuple `P` for `s < r`, at least an
`α_k = nonsingularProb q k` fraction of matrices `W ∈ GL(n, 𝔽)` have a nonsingular `r`-th `k × k`
block. -/
theorem natCard_prefixXBlocks_isUnit_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k))
    (P : {s : Fin (n / k) // s < r} → Matrix (Fin k) (Fin k) 𝔽) :
    nonsingularProb (Fintype.card 𝔽) k *
        (Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P} : ℝ) ≤
      (Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 //
        prefixXBlocks hk r W = P ∧
          IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} : ℝ) := by
  classical
  set q := Fintype.card 𝔽
  set F := ∏ j ∈ Finset.Ico k n, (q ^ n - q ^ j)
  let BaseTot := {M : {M : Matrix (Fin n) (Fin k) 𝔽 // LinearIndependent 𝔽 M.col} //
    ∀ s : {s : Fin (n / k) // s < r}, M.1.submatrix (blockIndex s.1) id = P s}
  let BaseGood := {M : {M : Matrix (Fin n) (Fin k) 𝔽 // LinearIndependent 𝔽 M.col} //
    (∀ s : {s : Fin (n / k) // s < r}, M.1.submatrix (blockIndex s.1) id = P s) ∧
      IsUnit (M.1.submatrix (blockIndex r) id).det}
  have hTot_card : Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P} =
      F * Nat.card BaseTot := by
    let proj : {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P} → BaseTot :=
      fun ⟨W, hW⟩ ↦ ⟨firstKCols hk W, fun s ↦ congr_fun hW s⟩
    rw [natCard_sigmaFiber proj]
    have hfib : ∀ M : BaseTot,
        Nat.card {w : {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P} //
          proj w = M} = F := fun M ↦ by
      let eqv : {w : {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P} //
          proj w = M} ≃ {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hk W = M.1} :=
        { toFun := fun ⟨⟨W, _⟩, hM⟩ ↦ ⟨W, congr_arg Subtype.val hM⟩
          invFun := fun ⟨W, hW⟩ ↦ ⟨⟨W, funext fun s ↦ by
              have hs := M.2 s; rw [← hW] at hs; exact hs⟩, Subtype.ext hW⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eqv, natCard_firstKCols_fiber hk M.1]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_comm F]
  have hGood_card : Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 //
      prefixXBlocks hk r W = P ∧ IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} =
      F * Nat.card BaseGood := by
    let proj : {W : GeneralLinearGroup (Fin n) 𝔽 //
        prefixXBlocks hk r W = P ∧ IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} →
        BaseGood :=
      fun ⟨W, hW₁, hW₂⟩ ↦ ⟨firstKCols hk W, ⟨fun s ↦ congr_fun hW₁ s, hW₂⟩⟩
    rw [natCard_sigmaFiber proj]
    have hfib : ∀ M : BaseGood,
        Nat.card {w : {W : GeneralLinearGroup (Fin n) 𝔽 //
          prefixXBlocks hk r W = P ∧
            IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} // proj w = M} = F :=
      fun M ↦ by
        let eqv : {w : {W : GeneralLinearGroup (Fin n) 𝔽 //
            prefixXBlocks hk r W = P ∧
              IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} // proj w = M} ≃
            {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hk W = M.1} :=
          { toFun := fun ⟨⟨W, _⟩, hM⟩ ↦ ⟨W, congr_arg Subtype.val hM⟩
            invFun := fun ⟨W, hW⟩ ↦ ⟨⟨W, funext fun s ↦ by
                have hs := M.2.1 s; rw [← hW] at hs; exact hs, by
                have hd := M.2.2; rw [← hW] at hd; exact hd⟩, Subtype.ext hW⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Nat.card_congr eqv, natCard_firstKCols_fiber hk M.1]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_comm F]
  have hBaseTot_le : Nat.card BaseTot ≤ q ^ (k * k) * q ^ (k * (n - (r.val + 1) * k)) := by
    let Target := {M : Matrix (Fin n) (Fin k) 𝔽 //
      ∀ s : {s : Fin (n / k) // s < r}, M.submatrix (blockIndex s.1) id = P s}
    let inj : BaseTot → Target := fun M ↦ ⟨M.1.1, M.2⟩
    refine (Nat.card_le_card_of_injective inj (fun a b h ↦ ?_)).trans_eq ?_
    · have hm : (inj a).1 = (inj b).1 := congr_arg Subtype.val h
      exact Subtype.ext (Subtype.ext hm)
    · rw [Nat.card_congr (matchXPrefixEquiv r P), Nat.card_prod, Matrix.card_matrix,
        Matrix.card_matrix, Nat.card_eq_fintype_card, Nat.card_fin, Nat.card_fin]
  have hBaseGood_eq : Nat.card BaseGood =
      Nat.card {B : Matrix (Fin k) (Fin k) 𝔽 // IsUnit B.det} *
        q ^ (k * (n - (r.val + 1) * k)) := by
    let e₁ : BaseGood ≃ {M : Matrix (Fin n) (Fin k) 𝔽 //
        (∀ s : {s : Fin (n / k) // s < r}, M.submatrix (blockIndex s.1) id = P s) ∧
          IsUnit (M.submatrix (blockIndex r) id).det} :=
      { toFun := fun M ↦ ⟨M.1.1, M.2⟩
        invFun := fun M ↦ ⟨⟨M.1, linIndep_col_of_isUnit_block r M.2.2⟩, M.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e₂ : {M : Matrix (Fin n) (Fin k) 𝔽 //
        (∀ s : {s : Fin (n / k) // s < r}, M.submatrix (blockIndex s.1) id = P s) ∧
          IsUnit (M.submatrix (blockIndex r) id).det} ≃
        {B : Matrix (Fin k) (Fin k) 𝔽 // IsUnit B.det} ×
          Matrix (Fin (n - (r.val + 1) * k)) (Fin k) 𝔽 :=
      { toFun := fun M ↦ ⟨⟨(matchXPrefixEquiv r P ⟨M.1, M.2.1⟩).1, M.2.2⟩,
          (matchXPrefixEquiv r P ⟨M.1, M.2.1⟩).2⟩
        invFun := fun ⟨B, R⟩ ↦
          let M₀ := (matchXPrefixEquiv r P).symm (B.1, R)
          ⟨M₀.1, M₀.2, by
            have h := congr_arg Prod.fst (Equiv.apply_symm_apply (matchXPrefixEquiv r P) (B.1, R))
            have hsub : M₀.1.submatrix (blockIndex r) id = B.1 := h
            rw [hsub]; exact B.2⟩
        left_inv := fun M ↦ Subtype.ext <| by
          have h : ((matchXPrefixEquiv r P).symm ((matchXPrefixEquiv r P) ⟨M.1, M.2.1⟩)).1 = M.1 :=
            congr_arg Subtype.val (Equiv.symm_apply_apply (matchXPrefixEquiv r P) ⟨M.1, M.2.1⟩)
          exact h
        right_inv := fun ⟨B, R⟩ ↦ by
          have h := Equiv.apply_symm_apply (matchXPrefixEquiv r P) (B.1, R)
          have h1 : ((matchXPrefixEquiv r P) ((matchXPrefixEquiv r P).symm (B.1, R))).1 = B.1 :=
            congr_arg Prod.fst h
          have h2 : ((matchXPrefixEquiv r P) ((matchXPrefixEquiv r P).symm (B.1, R))).2 = R :=
            congr_arg Prod.snd h
          exact Prod.ext (Subtype.ext h1) h2 }
    rw [Nat.card_congr (e₁.trans e₂), Nat.card_prod, Matrix.card_matrix,
      Nat.card_eq_fintype_card (α := 𝔽), Nat.card_fin, Nat.card_fin]
  have hns_eq : (Nat.card {B : Matrix (Fin k) (Fin k) 𝔽 // IsUnit B.det} : ℝ) =
      nonsingularProb q k * (q : ℝ) ^ (k * k) := by
    have hdiv := card_nonsingular_div (𝔽 := 𝔽) k
    have hmat : (Fintype.card (Matrix (Fin k) (Fin k) 𝔽) : ℝ) = (q : ℝ) ^ (k * k) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
        Nat.card_fin, Nat.cast_pow]
    have hpos : (0 : ℝ) < (q : ℝ) ^ (k * k) := by have : 0 < q := Fintype.card_pos; positivity
    rw [← Nat.card_eq_fintype_card, hmat, div_eq_iff hpos.ne'] at hdiv; exact hdiv
  rw [hTot_card, hGood_card, hBaseGood_eq]; push_cast; rw [hns_eq]
  have hle_real : (Nat.card BaseTot : ℝ) ≤
      (q : ℝ) ^ (k * k) * (q : ℝ) ^ (k * (n - (r.val + 1) * k)) := by exact_mod_cast hBaseTot_le
  calc nonsingularProb q k * ((F : ℝ) * (Nat.card BaseTot : ℝ))
      ≤ nonsingularProb q k * ((F : ℝ) *
          ((q : ℝ) ^ (k * k) * (q : ℝ) ^ (k * (n - (r.val + 1) * k)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle_real (Nat.cast_nonneg F))
          (nonsingularProb_nonneg Fintype.card_pos k)
    _ = (F : ℝ) * (nonsingularProb q k * (q : ℝ) ^ (k * k) *
          (q : ℝ) ^ (k * (n - (r.val + 1) * k))) := by ring

/-- Forward block-exchange prefix conditioning bound: for any prefix indicator assignment `x` on
`s < r`, at least an `α_k = nonsingularProb q k` fraction of ordered-basis pairs matching `x` also
satisfy `indX hk r p = 1`. -/
theorem natCard_indX_prefix_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (x : {s : Fin (n / k) // s < r} → ℕ) :
    nonsingularProb (Fintype.card 𝔽) k *
        (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
          ∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 p = x s} : ℝ) ≤
      (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
        (∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 p = x s) ∧ indX hk r p = 1} : ℝ) := by
  classical
  let PSub := {P : {s : Fin (n / k) // s < r} → Matrix (Fin k) (Fin k) 𝔽 //
    ∀ s : {s : Fin (n / k) // s < r}, propInd (IsUnit (P s).det) = x s}
  have hindX_W : ∀ (U V : GeneralLinearGroup (Fin n) 𝔽) (s : Fin (n / k)),
      indX hk s (U, V) = propInd (IsUnit ((V⁻¹ * U).1.submatrix (blockIndex s)
        (Fin.castLE hk)).det) := by
    intro U V s; have hiff := canExchangeInto_iff_isUnit_submatrix hk s U V
    by_cases h1 : indX hk s (U, V) = 1
    · rw [h1, propInd_eq_one_iff.mpr (hiff.mp h1)]
    · have h0 : indX hk s (U, V) = 0 := by have := indX_le_one hk s (U, V); omega
      rw [h0, propInd_eq_zero_iff.mpr (fun hu ↦ h1 (hiff.mpr hu))]
  let projTot : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
      ∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 p = x s} →
      GeneralLinearGroup (Fin n) 𝔽 × PSub :=
    fun ⟨⟨U, V⟩, hp⟩ ↦ (V, ⟨prefixXBlocks hk r (V⁻¹ * U), fun s ↦ by
      change propInd (IsUnit ((V⁻¹ * U).1.submatrix (blockIndex s.1) (Fin.castLE hk)).det) = x s
      rw [← hindX_W U V s.1]; exact hp s⟩)
  let projGood : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
      (∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 p = x s) ∧ indX hk r p = 1} →
      GeneralLinearGroup (Fin n) 𝔽 × PSub :=
    fun ⟨⟨U, V⟩, hp, _⟩ ↦ (V, ⟨prefixXBlocks hk r (V⁻¹ * U), fun s ↦ by
      change propInd (IsUnit ((V⁻¹ * U).1.submatrix (blockIndex s.1) (Fin.castLE hk)).det) = x s
      rw [← hindX_W U V s.1]; exact hp s⟩)
  rw [natCard_sigmaFiber projTot, natCard_sigmaFiber projGood]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨V, P⟩ _ ↦ ?_
  let eqvTot : {z // projTot z = (V, P)} ≃
      {W : GeneralLinearGroup (Fin n) 𝔽 // prefixXBlocks hk r W = P.1} :=
    { toFun := fun ⟨⟨⟨U, V'⟩, _⟩, hz⟩ ↦ ⟨V'⁻¹ * U, congr_arg Subtype.val (congr_arg Prod.snd hz)⟩
      invFun := fun ⟨W, hW⟩ ↦ ⟨⟨(V * W, V), fun s ↦ by
          rw [hindX_W (V * W) V s.1, inv_mul_cancel_left]
          have hs := P.2 s; rw [← hW] at hs; exact hs⟩,
        Prod.ext rfl (Subtype.ext (by
          change prefixXBlocks hk r (V⁻¹ * (V * W)) = P.1
          rw [inv_mul_cancel_left]; exact hW))⟩
      left_inv := fun ⟨⟨⟨U, V'⟩, _⟩, hz⟩ ↦ Subtype.ext <| Subtype.ext <| by
        have hV : V' = V := congr_arg Prod.fst hz; subst hV; simp
      right_inv := fun ⟨W, _⟩ ↦ Subtype.ext (by simp) }
  let eqvGood : {z // projGood z = (V, P)} ≃
      {W : GeneralLinearGroup (Fin n) 𝔽 //
        prefixXBlocks hk r W = P.1 ∧
          IsUnit (W.1.submatrix (blockIndex r) (Fin.castLE hk)).det} :=
    { toFun := fun ⟨⟨⟨U, V'⟩, _, hr1⟩, hz⟩ ↦ ⟨V'⁻¹ * U,
        congr_arg Subtype.val (congr_arg Prod.snd hz),
        (canExchangeInto_iff_isUnit_submatrix hk r U V').mp hr1⟩
      invFun := fun ⟨W, hW, hdet⟩ ↦ ⟨⟨(V * W, V), fun s ↦ by
          rw [hindX_W (V * W) V s.1, inv_mul_cancel_left]
          have hs := P.2 s; rw [← hW] at hs; exact hs,
        (canExchangeInto_iff_isUnit_submatrix hk r (V * W) V).mpr
          (by simpa [inv_mul_cancel_left] using hdet)⟩,
        Prod.ext rfl (Subtype.ext (by
          change prefixXBlocks hk r (V⁻¹ * (V * W)) = P.1
          rw [inv_mul_cancel_left]; exact hW))⟩
      left_inv := fun ⟨⟨⟨U, V'⟩, _, _⟩, hz⟩ ↦ Subtype.ext <| Subtype.ext <| by
        have hV : V' = V := congr_arg Prod.fst hz; subst hV; simp
      right_inv := fun ⟨W, _, _⟩ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr eqvTot, Nat.card_congr eqvGood]
  exact natCard_prefixXBlocks_isUnit_ge hk r P.1

/-! #### Section 2: Reverse Block-Exchange Counting Engine (Lemma 3.4) -/

/-- All rank-preserving `k`-column extensions `w` of a linearly independent `m`-tuple `u₀`. -/
def TotalExt {𝔽 : Type*} [Field 𝔽] {n m : ℕ} (k : ℕ) (u₀ : Fin m → (Fin n → 𝔽)) : Type _ :=
  {w : Fin k → (Fin n → 𝔽) // LinearIndependent 𝔽 (Fin.append u₀ w)}

/-- Exact cardinality `∏ j : Fin k, (q^n - q^{m + j})` of `TotalExt k u₀`. -/
theorem natCard_totalExt {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n m : ℕ} (k : ℕ)
    {u₀ : Fin m → (Fin n → 𝔽)} (hu₀ : LinearIndependent 𝔽 u₀) :
    Nat.card (TotalExt k u₀) =
      ∏ j : Fin k, (Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ (m + j.val)) := by
  simpa [TotalExt, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    natCard_linIndep_append k hu₀

/-- Extensions `w ∈ TotalExt k u₀` whose top `k × k` block (`hk : k ≤ n`) has unit determinant. -/
def GoodExt {𝔽 : Type*} [Field 𝔽] {n m k : ℕ} (hk : k ≤ n) (u₀ : Fin m → (Fin n → 𝔽)) : Type _ :=
  {w : Fin k → (Fin n → 𝔽) // LinearIndependent 𝔽 (Fin.append u₀ w) ∧
    IsUnit (Matrix.of fun i j : Fin k ↦ w j (Fin.castLE hk i)).det}

private def topProjLM {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n) :
    (Fin n → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) where
  toFun v i := v (Fin.castLE hk i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def botProj {𝔽 : Type*} {n k : ℕ} (_hk : k ≤ n) (v : Fin n → 𝔽) : Fin (n - k) → 𝔽 :=
  fun i ↦ v ⟨k + i.val, by omega⟩

private def joinVec {𝔽 : Type*} {n k : ℕ} (_hk : k ≤ n)
    (a : Fin k → 𝔽) (b : Fin (n - k) → 𝔽) : Fin n → 𝔽 :=
  fun i ↦ if h : i.val < k then a ⟨i.val, h⟩ else b ⟨i.val - k, by omega⟩

private lemma topProjLM_joinVec {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (a : Fin k → 𝔽) (b : Fin (n - k) → 𝔽) : topProjLM hk (joinVec hk a b) = a := by
  ext i; simp [topProjLM, joinVec, i.isLt]

private lemma botProj_joinVec {𝔽 : Type*} {n k : ℕ} (hk : k ≤ n)
    (a : Fin k → 𝔽) (b : Fin (n - k) → 𝔽) : botProj hk (joinVec hk a b) = b := by
  ext i; simp only [botProj, joinVec]
  have h : ¬ (k + i.val < k) := by omega
  simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma joinVec_top_bot {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n) (v : Fin n → 𝔽) :
    joinVec hk (topProjLM hk v) (botProj hk v) = v := by
  ext i; simp only [joinVec, topProjLM, LinearMap.coe_mk, AddHom.coe_mk, botProj]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

private lemma prod_Ico_succ_bot_mul (f : ℕ → ℕ) {a b : ℕ} (hab : a < b) :
    f a * ∏ j ∈ Finset.Ico (a + 1) b, f j = ∏ j ∈ Finset.Ico a b, f j := by
  have hsplit := Finset.prod_Ico_consecutive f (Nat.le_succ a) hab
  have hs : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
  rw [hs, Finset.prod_singleton] at hsplit
  exact hsplit

private lemma prod_rank_step_eq (q n m k : ℕ) (r : ℕ → ℕ)
    (hr_step : ∀ u < k, u ≤ r u ∧ (r (u + 1) = r u ∨ r (u + 1) = r u + 1))
    (hr_k : r k = k) :
    ∀ t ≤ k,
      ∏ u ∈ Finset.Ico (k - t) k,
          (if r (u + 1) = r u then q ^ n - q ^ (m + (k - (r u - u))) else q ^ n) =
        (q ^ n) ^ (t - (r (k - t) - (k - t))) *
          ∏ j ∈ Finset.Ico (k - (r (k - t) - (k - t))) k, (q ^ n - q ^ (m + j)) := by
  intro t ht
  induction t with
  | zero => rw [Nat.sub_zero, hr_k, Nat.sub_self, Nat.sub_zero]; simp
  | succ s ih =>
    have hs : s ≤ k := Nat.le_of_succ_le ht
    have hbound : ∀ v ≤ k, k ≤ r (k - v) + v ∧ r (k - v) ≤ k := by
      intro v hv; induction v with
      | zero => rw [Nat.sub_zero, hr_k, add_zero]; exact ⟨le_rfl, le_rfl⟩
      | succ w ihw =>
        have hw_lt : k - (w + 1) < k := by omega
        have hsw : k - (w + 1) + 1 = k - w := by omega
        have hstep_w := (hr_step (k - (w + 1)) hw_lt).2
        have hih_w := ihw (Nat.le_of_succ_le hv)
        rw [hsw] at hstep_w
        omega
    have hp_lt : k - (s + 1) < k := by omega
    have hp_succ : k - (s + 1) + 1 = k - s := by omega
    obtain ⟨hp_le, hstep⟩ := hr_step (k - (s + 1)) hp_lt
    obtain ⟨hbs, hr_le_s⟩ := hbound s hs
    obtain ⟨hbs1, hr_le_s1⟩ := hbound (s + 1) ht
    have hd'_le : r (k - s) - (k - s) ≤ s := by omega
    have hd_le_s1 : r (k - (s + 1)) - (k - (s + 1)) ≤ s + 1 := by omega
    rw [← prod_Ico_succ_bot_mul _ hp_lt, hp_succ, ih hs]
    set d := r (k - (s + 1)) - (k - (s + 1))
    set d' := r (k - s) - (k - s)
    rcases hstep with heq | hinc
    · rw [hp_succ] at heq
      have hp1_le : k - s ≤ r (k - s) :=
        if hs0 : s = 0 then by subst hs0; rw [Nat.sub_zero, hr_k]
        else (hr_step (k - s) (by omega)).1
      have hd_pos : 1 ≤ d := by dsimp [d]; omega
      have hd'_eq : d' = d - 1 := by dsimp [d, d']; omega
      have hsub_eq : s + 1 - d = s - d' := by omega
      have hkd_lt : k - d < k := by omega
      have hkd_succ : k - d + 1 = k - d' := by omega
      have hite : (if r (k - s) = r (k - (s + 1)) then q ^ n - q ^ (m + (k - d)) else q ^ n) =
          q ^ n - q ^ (m + (k - d)) :=
        ite_eq_left_iff.mpr fun h ↦ (h heq).elim
      rw [hite, hsub_eq]
      calc (q ^ n - q ^ (m + (k - d))) *
            ((q ^ n) ^ (s - d') * ∏ j ∈ Finset.Ico (k - d') k, (q ^ n - q ^ (m + j)))
          = (q ^ n) ^ (s - d') * ((q ^ n - q ^ (m + (k - d))) *
              ∏ j ∈ Finset.Ico (k - d + 1) k, (q ^ n - q ^ (m + j))) := by rw [hkd_succ]; ring
        _ = (q ^ n) ^ (s - d') * ∏ j ∈ Finset.Ico (k - d) k, (q ^ n - q ^ (m + j)) := by
              rw [prod_Ico_succ_bot_mul (fun j ↦ q ^ n - q ^ (m + j)) hkd_lt]
    · rw [hp_succ] at hinc
      have hne : r (k - s) ≠ r (k - (s + 1)) := by omega
      have hd'_eq : d' = d := by dsimp [d, d']; omega
      have hsub_eq : s + 1 - d = (s - d') + 1 := by omega
      have hite : (if r (k - s) = r (k - (s + 1)) then q ^ n - q ^ (m + (k - d)) else q ^ n) =
          q ^ n :=
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      rw [hite, hsub_eq, hd'_eq, pow_succ]; ring

private lemma natCard_goodBot_eq {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n m k : ℕ}
    (hk : k ≤ n) {u₀ : Fin m → (Fin n → 𝔽)} (hu₀ : LinearIndependent 𝔽 u₀)
    (A : Matrix (Fin k) (Fin k) 𝔽) :
    let S : ℕ → Submodule 𝔽 (Fin k → 𝔽) := fun p ↦
      Submodule.span 𝔽 (Set.range (topProjLM hk ∘ u₀) ∪ (A.col '' {j : Fin k | j.val < p}))
    let r : ℕ → ℕ := fun p ↦ Module.finrank 𝔽 (S p)
    ∀ (p : ℕ) (hp : p ≤ k),
      Nat.card {B : Fin p → (Fin (n - k) → 𝔽) //
          LinearIndependent 𝔽
            (Fin.append u₀ (fun j : Fin p ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)))} =
        ∏ u ∈ Finset.Ico 0 p,
          (if r (u + 1) = r u then
            Fintype.card 𝔽 ^ (n - k) - Fintype.card 𝔽 ^ (m + u - r u)
          else Fintype.card 𝔽 ^ (n - k)) := by
  classical
  intro S r p hp
  set q := Fintype.card 𝔽
  induction p with
  | zero =>
    have hli : ∀ B : Fin 0 → (Fin (n - k) → 𝔽),
        LinearIndependent 𝔽 (Fin.append u₀ (fun j ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j))) :=
      fun B ↦ by
        let g : Fin 0 → (Fin n → 𝔽) := fun j ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)
        have heq : Fin.append u₀ g ∘ Fin.cast (Nat.add_zero m).symm = u₀ :=
          funext fun i ↦ Fin.append_left u₀ g i
        refine (linearIndependent_equiv (finCongr (Nat.add_zero m).symm)).mp ?_
        change LinearIndependent 𝔽 (Fin.append u₀ g ∘ Fin.cast (Nat.add_zero m).symm)
        rw [heq]; exact hu₀
    have _ : Subsingleton {B : Fin 0 → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
        (Fin.append u₀ (fun j ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)))} :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have _ : Nonempty {B : Fin 0 → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
        (Fin.append u₀ (fun j ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)))} :=
      ⟨⟨Fin.elim0, hli Fin.elim0⟩⟩
    rw [Nat.card_unique]; simp
  | succ p ih =>
    have hp_le : p ≤ k := Nat.le_of_succ_le hp
    let Base := {B₀ : Fin p → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
      (Fin.append u₀ (fun j : Fin p ↦ joinVec hk (A.col (Fin.castLE hp_le j)) (B₀ j)))}
    let _ : Finite Base := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype Base := Fintype.ofFinite Base
    let _ : Finite {B : Fin (p + 1) → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
        (Fin.append u₀ (fun j : Fin (p + 1) ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)))} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    let vecOf : Base → Fin (m + p) → (Fin n → 𝔽) := fun B₀ ↦
      Fin.append u₀ (fun j : Fin p ↦ joinVec hk (A.col (Fin.castLE hp_le j)) (B₀.1 j))
    have snocStep : ∀ B : Fin (p + 1) → (Fin (n - k) → 𝔽),
        (fun j : Fin (p + 1) ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)) =
          Fin.snoc (fun j : Fin p ↦ joinVec hk (A.col (Fin.castLE hp_le j)) (Fin.init B j))
            (joinVec hk (A.col ⟨p, hp⟩) (B (Fin.last p))) := fun B ↦ by
      ext j i; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · rw [Fin.snoc_last]; rfl
      · simp [Fin.snoc_castSucc, Fin.init]
    let proj : {B : Fin (p + 1) → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
        (Fin.append u₀ (fun j : Fin (p + 1) ↦ joinVec hk (A.col (Fin.castLE hp j)) (B j)))} →
        Base :=
      fun B ↦ ⟨Fin.init B.1, by
        have h := B.2; rw [snocStep B.1, Fin.append_snoc] at h
        exact (linearIndependent_finSnoc.mp h).1⟩
    rw [natCard_sigmaFiber proj]
    have hSp1_eq : S (p + 1) = S p ⊔ Submodule.span 𝔽 {A.col ⟨p, hp⟩} := by
      dsimp [S]; rw [← Submodule.span_union]; congr 1; ext v
      simp only [mem_union, mem_range, comp_apply, mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro (hu | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inl hu)
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjp | hjp
          · right; congr 1; ext; exact hjp
          · exact Or.inl (Or.inr ⟨j, hjp, rfl⟩)
      · rintro ((hu | ⟨j, hj, rfl⟩) | rfl)
        · exact Or.inl hu
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact Or.inr ⟨⟨p, hp⟩, Nat.lt_succ_self p, rfl⟩
    have hfib : ∀ B₀ : Base, Nat.card {B // proj B = B₀} =
        (if r (p + 1) = r p then q ^ (n - k) - q ^ (m + p - r p) else q ^ (n - k)) := by
      intro B₀
      let U_p := Submodule.span 𝔽 (Set.range (vecOf B₀))
      let Fiber := {b : Fin (n - k) → 𝔽 // joinVec hk (A.col ⟨p, hp⟩) b ∉ U_p}
      let eqvFib : {B // proj B = B₀} ≃ Fiber :=
        { toFun := fun ⟨B, hB⟩ ↦ ⟨B.1 (Fin.last p), by
            have hB' : Fin.init B.1 = B₀.1 := congr_arg Subtype.val hB
            have h := B.2; rw [snocStep B.1, hB', Fin.append_snoc] at h
            exact (linearIndependent_finSnoc.mp h).2⟩
          invFun := fun b ↦ ⟨⟨Fin.snoc (α := fun _ ↦ Fin (n - k) → 𝔽) B₀.1 b.1, by
              rw [snocStep, Fin.init_snoc, Fin.snoc_last, Fin.append_snoc]
              exact linearIndependent_finSnoc.mpr ⟨B₀.2, b.2⟩⟩,
            Subtype.ext <| funext fun j ↦ by
              change Fin.snoc (α := fun _ ↦ Fin (n - k) → 𝔽) B₀.1 b.1 j.castSucc = B₀.1 j
              simp⟩
          left_inv := fun ⟨B, hB⟩ ↦ Subtype.ext <| Subtype.ext <| by
            have hB' : Fin.init B.1 = B₀.1 := congr_arg Subtype.val hB
            change Fin.snoc B₀.1 (B.1 (Fin.last p)) = B.1
            rw [← hB']; exact Fin.snoc_init_self B.1
          right_inv := fun b ↦ Subtype.ext (by simp) }
      rw [Nat.card_congr eqvFib]
      have hmap : Submodule.map (topProjLM hk) U_p = S p := by
        dsimp [U_p, S]; rw [LinearMap.map_span]; congr 1; ext v
        simp only [mem_image, mem_range, mem_union, comp_apply, mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
          · dsimp [vecOf]; rw [Fin.append_left]; exact Or.inl ⟨i, rfl⟩
          · dsimp [vecOf]; rw [Fin.append_right, topProjLM_joinVec]
            exact Or.inr ⟨Fin.castLE hp_le j, j.isLt, rfl⟩
        · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact ⟨u₀ i, ⟨Fin.castAdd p i, by dsimp [vecOf]; rw [Fin.append_left]⟩, rfl⟩
          · refine ⟨joinVec hk (A.col j) (B₀.1 ⟨j.val, hj⟩),
              ⟨Fin.natAdd m ⟨j.val, hj⟩, ?_⟩, topProjLM_joinVec hk _ _⟩
            change Fin.append u₀ _ (Fin.natAdd m ⟨j.val, hj⟩) = _
            rw [Fin.append_right]; rfl
      by_cases hmem : A.col ⟨p, hp⟩ ∈ S p
      · have hSp_eq : S (p + 1) = S p := by
          rw [hSp1_eq, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem
        have hr_eq : r (p + 1) = r p := by change Module.finrank 𝔽 (S (p + 1)) = _; rw [hSp_eq]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hr_eq).elim]
        obtain ⟨z₀, hz₀U, hz₀top⟩ := Submodule.mem_map.mp (hmap.symm ▸ hmem)
        let b₀ := botProj hk z₀
        have hz₀_eq : joinVec hk (A.col ⟨p, hp⟩) b₀ = z₀ := by
          rw [← hz₀top]; exact joinVec_top_bot hk z₀
        let Bad : Set (Fin (n - k) → 𝔽) := {b | joinVec hk (A.col ⟨p, hp⟩) b ∈ U_p}
        let φ : ↥Bad ≃ LinearMap.ker ((topProjLM hk).domRestrict U_p) :=
          { toFun := fun b ↦
              have hsub : joinVec hk 0 (b.1 - b₀) = joinVec hk (A.col ⟨p, hp⟩) b.1 - z₀ := by
                rw [← hz₀_eq]; ext i; simp only [joinVec, Pi.sub_apply, Pi.zero_apply]
                split_ifs <;> ring
              ⟨⟨joinVec hk 0 (b.1 - b₀), hsub ▸ U_p.sub_mem b.2 hz₀U⟩,
                by simp [LinearMap.mem_ker, topProjLM_joinVec]⟩
            invFun := fun w ↦
              have hw0 : topProjLM hk w.1.1 = 0 := LinearMap.mem_ker.mp w.2
              have hsum : joinVec hk (A.col ⟨p, hp⟩) (botProj hk w.1.1 + b₀) = w.1.1 + z₀ := by
                have h1 := joinVec_top_bot hk w.1.1; rw [hw0] at h1
                conv_rhs => rw [← h1, ← hz₀_eq]
                ext i; simp only [joinVec, Pi.add_apply, Pi.zero_apply]
                split_ifs <;> ring
              ⟨botProj hk w.1.1 + b₀, show joinVec hk (A.col ⟨p, hp⟩) (botProj hk w.1.1 + b₀) ∈ U_p
                from hsum ▸ U_p.add_mem w.1.2 hz₀U⟩
            left_inv := fun b ↦ Subtype.ext (by simp [botProj_joinVec])
            right_inv := fun w ↦ by
              ext i; have hw0 : topProjLM hk w.1.1 = 0 := LinearMap.mem_ker.mp w.2
              have h1 := joinVec_top_bot hk w.1.1; rw [hw0] at h1
              change joinVec hk 0 (botProj hk w.1.1 + b₀ - b₀) i = w.1.1 i
              rw [add_sub_cancel_right]; exact congr_fun h1 i }
        have hrn := LinearMap.finrank_range_add_finrank_ker ((topProjLM hk).domRestrict U_p)
        have hrange : LinearMap.range ((topProjLM hk).domRestrict U_p) = S p := by
          rw [← hmap]; ext x; simp [Submodule.mem_map]
        have hfinU : Module.finrank 𝔽 U_p = m + p := by
          rw [finrank_span_eq_card B₀.2, Fintype.card_fin]
        rw [hrange, hfinU] at hrn
        have hker_fin : Module.finrank 𝔽 ↥(LinearMap.ker ((topProjLM hk).domRestrict U_p)) =
            m + p - r p := by dsimp [r]; omega
        have _ : Fintype ↥Bad := Fintype.ofFinite _
        have hBad_card : Fintype.card ↥Bad = q ^ (m + p - r p) := by
          rw [← Nat.card_eq_fintype_card, Nat.card_congr φ, Nat.card_eq_fintype_card,
            Module.card_eq_pow_finrank (K := 𝔽), hker_fin]
        change Nat.card ↥(Badᶜ) = _
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, hBad_card, Fintype.card_fun,
          Fintype.card_fin]
      · have hnot_le : r p < r (p + 1) := by
          refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
          · rw [hSp1_eq]; exact le_sup_left
          · intro heq; apply hmem; rw [heq, hSp1_eq]
            exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        have hr_ne : r (p + 1) ≠ r p := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hr_ne h).elim]
        have hall : ∀ b : Fin (n - k) → 𝔽, joinVec hk (A.col ⟨p, hp⟩) b ∉ U_p := by
          intro b hb; apply hmem; rw [← hmap]
          exact ⟨joinVec hk (A.col ⟨p, hp⟩) b, hb, topProjLM_joinVec hk _ _⟩
        let eqv : Fiber ≃ (Fin (n - k) → 𝔽) :=
          { toFun := Subtype.val, invFun := fun b ↦ ⟨b, hall b⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := Base)]
    rw [ih hp_le, Finset.prod_Ico_succ_top (Nat.zero_le p)]

/-- Lower bound `q^{k^2} * |GoodExt| ≥ |GL_k| * |TotalExt|` for reverse block extensions. -/
theorem natCard_goodExt_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n m k : ℕ}
    (hk : k ≤ n) {u₀ : Fin m → (Fin n → 𝔽)} (hu₀ : LinearIndependent 𝔽 u₀) :
    Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} * Nat.card (TotalExt k u₀) ≤
      Fintype.card 𝔽 ^ (k * k) * Nat.card (GoodExt hk u₀) := by
  classical
  set q := Fintype.card 𝔽
  let _ : Finite (GoodExt hk u₀) := Finite.of_injective Subtype.val Subtype.val_injective
  let GoodBot (A : Matrix (Fin k) (Fin k) 𝔽) :=
    {B : Fin k → (Fin (n - k) → 𝔽) // LinearIndependent 𝔽
      (Fin.append u₀ (fun j : Fin k ↦ joinVec hk (A.col j) (B j)))}
  let proj : GoodExt hk u₀ → {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} :=
    fun w ↦ ⟨Matrix.of fun i j ↦ w.1 j (Fin.castLE hk i), w.2.2⟩
  rw [natCard_sigmaFiber proj, Finset.mul_sum, natCard_totalExt k hu₀]
  have hfib_eq : ∀ A : {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det},
      Nat.card {w : GoodExt hk u₀ // proj w = A} = Nat.card (GoodBot A.1) := fun A ↦ by
    let eqv : {w : GoodExt hk u₀ // proj w = A} ≃ GoodBot A.1 :=
      { toFun := fun ⟨w, hw⟩ ↦
          have hw' : (Matrix.of fun i j ↦ w.1 j (Fin.castLE hk i)) = A.1 :=
            congr_arg Subtype.val hw
          have hfn : (fun j : Fin k ↦ joinVec hk (A.1.col j) (botProj hk (w.1 j))) = w.1 := by
            rw [← hw']; ext j i; exact congr_fun (joinVec_top_bot hk (w.1 j)) i
          ⟨fun j ↦ botProj hk (w.1 j), hfn.symm ▸ w.2.1⟩
        invFun := fun B ↦
          have hA : (Matrix.of fun i j : Fin k ↦ joinVec hk (A.1.col j) (B.1 j) (Fin.castLE hk i)) =
              A.1 := Matrix.ext fun i j ↦ congr_fun (topProjLM_joinVec hk (A.1.col j) (B.1 j)) i
          ⟨⟨fun j ↦ joinVec hk (A.1.col j) (B.1 j), B.2, by
              change IsUnit (Matrix.of fun i j ↦
                joinVec hk (A.1.col j) (B.1 j) (Fin.castLE hk i)).det
              rw [hA]; exact A.2⟩,
            Subtype.ext hA⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun j ↦ by
          have hw' : (Matrix.of fun i j ↦ w.1 j (Fin.castLE hk i)) = A.1 :=
            congr_arg Subtype.val hw
          change joinVec hk (A.1.col j) (botProj hk (w.1 j)) = w.1 j
          rw [← hw']; exact joinVec_top_bot hk (w.1 j)
        right_inv := fun B ↦ Subtype.ext <| funext fun j ↦ botProj_joinVec hk (A.1.col j) (B.1 j) }
    exact Nat.card_congr eqv
  simp only [hfib_eq]
  suffices hA_bound : ∀ A : {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det},
      (∏ j : Fin k, (q ^ n - q ^ (m + j.val))) ≤ q ^ (k * k) * Nat.card (GoodBot A.1) by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset {A : Matrix (Fin k) (Fin k) 𝔽 //
      IsUnit A.det})) fun A _ ↦ hA_bound A
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
    exact hsum
  intro A
  let S : ℕ → Submodule 𝔽 (Fin k → 𝔽) := fun p ↦
    Submodule.span 𝔽 (Set.range (topProjLM hk ∘ u₀) ∪ (A.1.col '' {j : Fin k | j.val < p}))
  let r : ℕ → ℕ := fun p ↦ Module.finrank 𝔽 (S p)
  have hcard := natCard_goodBot_eq hk hu₀ A.1 k le_rfl
  change Nat.card (GoodBot A.1) = _ at hcard
  have hpow_kk : q ^ (k * k) = ∏ _u ∈ Finset.Ico 0 k, q ^ k := by
    rw [Finset.prod_const, Nat.card_Ico, Nat.sub_zero, ← pow_mul]
  rw [hcard, hpow_kk, ← Finset.prod_mul_distrib]
  have hr_le_k : ∀ u, r u ≤ k := fun u ↦
    (Submodule.finrank_le (S u)).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hr_k : r k = k := by
    refine le_antisymm (hr_le_k k) ?_
    have hliA : LinearIndependent 𝔽 A.1.col := linearIndependent_col_iff_isUnit_det.mpr A.2
    have hsub : Submodule.span 𝔽 (Set.range A.1.col) ≤ S k := by
      apply Submodule.span_mono; rintro _ ⟨j, rfl⟩; exact Or.inr ⟨j, j.isLt, rfl⟩
    have hfin_span : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.1.col)) = k := by
      rw [finrank_span_eq_card hliA, Fintype.card_fin]
    calc k = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.1.col)) := hfin_span.symm
      _ ≤ r k := Submodule.finrank_mono hsub
  have hr_step_one : ∀ u < k, r (u + 1) = r u ∨ r (u + 1) = r u + 1 := by
    intro u hu
    have hSu1 : S (u + 1) = S u ⊔ Submodule.span 𝔽 {A.1.col ⟨u, hu⟩} := by
      dsimp [S]; rw [← Submodule.span_union]; congr 1; ext v
      simp only [mem_union, mem_range, comp_apply, mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro (hu' | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inl hu')
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hju | hju
          · right; congr 1; ext; exact hju
          · exact Or.inl (Or.inr ⟨j, hju, rfl⟩)
      · rintro ((hu' | ⟨j, hj, rfl⟩) | rfl)
        · exact Or.inl hu'
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact Or.inr ⟨⟨u, hu⟩, Nat.lt_succ_self u, rfl⟩
    by_cases hmem : A.1.col ⟨u, hu⟩ ∈ S u
    · left; change Module.finrank 𝔽 (S (u + 1)) = Module.finrank 𝔽 (S u)
      rw [hSu1, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)]
    · right
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S u)
        (Submodule.span 𝔽 {A.1.col ⟨u, hu⟩})
      have hinf : S u ⊓ Submodule.span 𝔽 {A.1.col ⟨u, hu⟩} = ⊥ := by
        rw [eq_bot_iff]; intro x hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
        by_cases hc : c = 0
        · simp [hc]
        · exact (hmem ((Submodule.smul_mem_iff _ hc).mp hx.1)).elim
      have hne0 : A.1.col ⟨u, hu⟩ ≠ 0 := fun h0 ↦ hmem (h0 ▸ (S u).zero_mem)
      have h1 : Module.finrank 𝔽 (Submodule.span 𝔽 {A.1.col ⟨u, hu⟩}) = 1 :=
        finrank_span_singleton hne0
      change Module.finrank 𝔽 (S (u + 1)) = Module.finrank 𝔽 (S u) + 1
      rw [hSu1]; rw [hinf, finrank_bot, add_zero, h1] at hmod; exact hmod
  have hr_ge : ∀ u ≤ k, u ≤ r u := by
    intro u hu
    have hdiff : ∀ t ≤ k, k ≤ r (k - t) + t := by
      intro t ht; induction t with
      | zero => rw [Nat.sub_zero, hr_k, add_zero]
      | succ s ihs =>
        have hs_lt : k - (s + 1) < k := by omega
        have hstep := hr_step_one (k - (s + 1)) hs_lt
        have hsub : k - (s + 1) + 1 = k - s := by omega
        rw [hsub] at hstep
        have := ihs (Nat.le_of_succ_le ht); omega
    have h := hdiff (k - u) (Nat.sub_le k u); rw [Nat.sub_sub_self hu] at h; omega
  have hr_le_mu : ∀ u ≤ k, r u ≤ m + u := by
    intro u _; induction u with
    | zero =>
      have h0 : {j : Fin k | j.val < 0} = ∅ := by ext j; simp
      have hS0 : S 0 = Submodule.span 𝔽 (Set.range (topProjLM hk ∘ u₀)) := by
        dsimp [S]; rw [h0, image_empty, union_empty]
      change Module.finrank 𝔽 (S 0) ≤ m + 0
      rw [hS0, Nat.add_zero]
      exact (finrank_range_le_card (topProjLM hk ∘ u₀)).trans_eq (Fintype.card_fin m)
    | succ u ihu =>
      by_cases huk : u < k
      · have := ihu (Nat.le_of_lt huk); have := hr_step_one u huk; omega
      · have := hr_le_k (u + 1); omega
  have hfac_eq : ∀ u ∈ Finset.Ico 0 k,
      q ^ k * (if r (u + 1) = r u then q ^ (n - k) - q ^ (m + u - r u) else q ^ (n - k)) =
        if r (u + 1) = r u then q ^ n - q ^ (m + (k - (r u - u))) else q ^ n := by
    intro u hu
    have hu_lt : u < k := (Finset.mem_Ico.mp hu).2
    have hqn : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    split_ifs with heq
    · rw [Nat.mul_sub, hqn, ← pow_add]
      have hu_le : u ≤ r u := hr_ge u hu_lt.le
      have hru_mu : r u ≤ m + u := hr_le_mu u hu_lt.le
      have hru_k : r u ≤ k := hr_le_k u
      have hexp : k + (m + u - r u) = m + (k - (r u - u)) := by omega
      rw [hexp]
    · exact hqn
  rw [Finset.prod_congr rfl hfac_eq]
  have hprod := prod_rank_step_eq q n m k r (fun u hu ↦ ⟨hr_ge u hu.le, hr_step_one u hu⟩)
    hr_k k le_rfl
  rw [Nat.sub_self, Nat.sub_zero] at hprod; rw [hprod]
  set r₀ := r 0
  have hr₀_le : r₀ ≤ k := hr_le_k 0
  have hpow_Ico : (q ^ n) ^ (k - r₀) = ∏ _j ∈ Finset.Ico 0 (k - r₀), q ^ n := by
    rw [Finset.prod_const, Nat.card_Ico, Nat.sub_zero]
  have hge_Ico : (∏ j ∈ Finset.Ico 0 (k - r₀), (q ^ n - q ^ (m + j))) ≤
      (q ^ n) ^ (k - r₀) := by
    rw [hpow_Ico]
    exact Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ _
  have hfin_prod : (∏ j : Fin k, (q ^ n - q ^ (m + j.val))) =
      ∏ j ∈ Finset.Ico 0 k, (q ^ n - q ^ (m + j)) := by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ q ^ n - q ^ (m + j)) k, Finset.range_eq_Ico]
  calc (∏ j : Fin k, (q ^ n - q ^ (m + j.val)))
      = ∏ j ∈ Finset.Ico 0 k, (q ^ n - q ^ (m + j)) := hfin_prod
    _ = (∏ j ∈ Finset.Ico 0 (k - r₀), (q ^ n - q ^ (m + j))) *
          (∏ j ∈ Finset.Ico (k - r₀) k, (q ^ n - q ^ (m + j))) :=
          (Finset.prod_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le k r₀)).symm
    _ ≤ (q ^ n) ^ (k - r₀) * ∏ j ∈ Finset.Ico (k - r₀) k, (q ^ n - q ^ (m + j)) :=
          Nat.mul_le_mul_right _ hge_Ico

/-- First `r * k` columns of `W ∈ GL(n, 𝔽)`, determining all earlier `Y_s` (`s < r`). -/
def prefixYCols {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (r : Fin (n / k))
    (W : GeneralLinearGroup (Fin n) 𝔽) :
    {M : Matrix (Fin n) (Fin (r.val * k)) 𝔽 // LinearIndependent 𝔽 M.col} :=
  have hmr : r.val * k ≤ n :=
    (Nat.mul_le_mul_right k (Nat.le_of_lt r.isLt)).trans (Nat.div_mul_le_self n k)
  firstKCols hmr W

/-- Conditioned on any realizable prefix `V₀` of the first `r * k` columns of `W ∈ GL(n, 𝔽)`, at
least an `α_k = nonsingularProb q k` fraction of completions `W` have a nonsingular top-`k` ×
`r`-th-block submatrix. -/
theorem natCard_prefixYCols_isUnit_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k))
    (V₀ : {M : Matrix (Fin n) (Fin (r.val * k)) 𝔽 // LinearIndependent 𝔽 M.col}) :
    nonsingularProb (Fintype.card 𝔽) k *
        (Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 // prefixYCols r W = V₀} : ℝ) ≤
      (Nat.card {W : GeneralLinearGroup (Fin n) 𝔽 //
        prefixYCols r W = V₀ ∧
          IsUnit (W.1.submatrix (Fin.castLE hk) (blockIndex r)).det} : ℝ) := by
  classical
  set q := Fintype.card 𝔽
  have hmr1 : r.val * k + k ≤ n := by
    have hr : (r.val + 1) * k ≤ n :=
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.isLt)).trans (Nat.div_mul_le_self n k)
    have : (r.val + 1) * k = r.val * k + k := by ring
    omega
  let MidOf : TotalExt k V₀.1.col →
      {M : Matrix (Fin n) (Fin (r.val * k + k)) 𝔽 // LinearIndependent 𝔽 M.col} :=
    fun w ↦ ⟨Matrix.of fun i j ↦ Fin.append V₀.1.col w.1 j i, w.2⟩
  let _ : Finite (TotalExt k V₀.1.col) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (TotalExt k V₀.1.col) := Fintype.ofFinite _
  let _ : Finite (GoodExt hk V₀.1.col) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (GoodExt hk V₀.1.col) := Fintype.ofFinite _
  let projTot : {W : GeneralLinearGroup (Fin n) 𝔽 // prefixYCols r W = V₀} →
      TotalExt k V₀.1.col := fun ⟨W, hW⟩ ↦
    let w : Fin k → (Fin n → 𝔽) := W.1.col ∘ blockIndex r
    have happ : Fin.append V₀.1.col w = (firstKCols hmr1 W).1.col := by
      rw [← hW]; ext x i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) x
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    ⟨w, happ.symm ▸ (firstKCols hmr1 W).2⟩
  let projGood : {W : GeneralLinearGroup (Fin n) 𝔽 //
      prefixYCols r W = V₀ ∧ IsUnit (W.1.submatrix (Fin.castLE hk) (blockIndex r)).det} →
      GoodExt hk V₀.1.col := fun ⟨W, hW, hdet⟩ ↦
    let p := projTot ⟨W, hW⟩
    ⟨p.1, p.2, hdet⟩
  have hfibTot : ∀ w : TotalExt k V₀.1.col,
      Nat.card {z // projTot z = w} = ∏ j ∈ Finset.Ico (r.val * k + k) n, (q ^ n - q ^ j) :=
    fun w ↦ by
      let eqv : {z // projTot z = w} ≃
          {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hmr1 W = MidOf w} :=
        { toFun := fun ⟨⟨W, hW⟩, hw⟩ ↦ ⟨W, Subtype.ext <| Matrix.ext fun i x ↦ by
            refine Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_) x
            · change (prefixYCols r W).1 i j = Fin.append V₀.1.col w.1 (Fin.castAdd k j) i
              rw [hW, Fin.append_left]; rfl
            · have hw' : W.1.col ∘ blockIndex r = w.1 := congr_arg Subtype.val hw
              change W.1 i (blockIndex r t) = Fin.append V₀.1.col w.1 (Fin.natAdd (r.val * k) t) i
              rw [Fin.append_right]; exact congr_fun (congr_fun hw' t) i⟩
          invFun := fun ⟨W, hW⟩ ↦ ⟨⟨W, Subtype.ext <| Matrix.ext fun i j ↦ by
              have h := congr_fun (congr_fun (congr_arg Subtype.val hW) i) (Fin.castAdd k j)
              change (firstKCols hmr1 W).1 i (Fin.castAdd k j) =
                Fin.append V₀.1.col w.1 (Fin.castAdd k j) i at h
              rw [Fin.append_left] at h; exact h⟩,
            Subtype.ext <| funext fun t ↦ funext fun i ↦ by
              have h := congr_fun (congr_fun (congr_arg Subtype.val hW) i)
                (Fin.natAdd (r.val * k) t)
              change (firstKCols hmr1 W).1 i (Fin.natAdd (r.val * k) t) =
                Fin.append V₀.1.col w.1 (Fin.natAdd (r.val * k) t) i at h
              rw [Fin.append_right] at h; exact h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eqv, natCard_firstKCols_fiber hmr1]
  have hfibGood : ∀ w : GoodExt hk V₀.1.col,
      Nat.card {z // projGood z = w} = ∏ j ∈ Finset.Ico (r.val * k + k) n, (q ^ n - q ^ j) :=
    fun w ↦ by
      let eqv : {z // projGood z = w} ≃
          {W : GeneralLinearGroup (Fin n) 𝔽 // firstKCols hmr1 W = MidOf ⟨w.1, w.2.1⟩} :=
        { toFun := fun ⟨⟨W, hW, _⟩, hw⟩ ↦ ⟨W, Subtype.ext <| Matrix.ext fun i x ↦ by
            refine Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_) x
            · change (prefixYCols r W).1 i j = Fin.append V₀.1.col w.1 (Fin.castAdd k j) i
              rw [hW, Fin.append_left]; rfl
            · have hw' : W.1.col ∘ blockIndex r = w.1 := congr_arg Subtype.val hw
              change W.1 i (blockIndex r t) = Fin.append V₀.1.col w.1 (Fin.natAdd (r.val * k) t) i
              rw [Fin.append_right]; exact congr_fun (congr_fun hw' t) i⟩
          invFun := fun ⟨W, hW⟩ ↦
            have hsub : W.1.submatrix (Fin.castLE hk) (blockIndex r) =
                Matrix.of fun i t : Fin k ↦ w.1 t (Fin.castLE hk i) := Matrix.ext fun i t ↦ by
              have h := congr_fun (congr_fun (congr_arg Subtype.val hW) (Fin.castLE hk i))
                (Fin.natAdd (r.val * k) t)
              change (firstKCols hmr1 W).1 (Fin.castLE hk i) (Fin.natAdd (r.val * k) t) =
                Fin.append V₀.1.col w.1 (Fin.natAdd (r.val * k) t) (Fin.castLE hk i) at h
              rw [Fin.append_right] at h; exact h
            ⟨⟨W, Subtype.ext <| Matrix.ext fun i j ↦ by
                have h := congr_fun (congr_fun (congr_arg Subtype.val hW) i) (Fin.castAdd k j)
                change (firstKCols hmr1 W).1 i (Fin.castAdd k j) =
                  Fin.append V₀.1.col w.1 (Fin.castAdd k j) i at h
                rw [Fin.append_left] at h; exact h,
              hsub ▸ w.2.2⟩,
              Subtype.ext <| funext fun t ↦ funext fun i ↦ by
                have h := congr_fun (congr_fun (congr_arg Subtype.val hW) i)
                  (Fin.natAdd (r.val * k) t)
                change (firstKCols hmr1 W).1 i (Fin.natAdd (r.val * k) t) =
                  Fin.append V₀.1.col w.1 (Fin.natAdd (r.val * k) t) i at h
                rw [Fin.append_right] at h; exact h⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr eqv, natCard_firstKCols_fiber hmr1]
  rw [natCard_sigmaFiber projTot, natCard_sigmaFiber projGood]
  simp only [hfibTot, hfibGood, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  push_cast
  have hmain := natCard_goodExt_ge hk V₀.2
  have hmain_real : (Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} : ℝ) *
      (Nat.card (TotalExt k V₀.1.col) : ℝ) ≤
      (q : ℝ) ^ (k * k) * (Nat.card (GoodExt hk V₀.1.col) : ℝ) := by exact_mod_cast hmain
  have hns_eq : (Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} : ℝ) =
      nonsingularProb q k * (q : ℝ) ^ (k * k) := by
    have hdiv := card_nonsingular_div (𝔽 := 𝔽) k
    have hmat : (Fintype.card (Matrix (Fin k) (Fin k) 𝔽) : ℝ) = (q : ℝ) ^ (k * k) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
        Nat.card_fin, Nat.cast_pow]
    have hpos : (0 : ℝ) < (q : ℝ) ^ (k * k) := by have : 0 < q := Fintype.card_pos; positivity
    rw [← Nat.card_eq_fintype_card, hmat, div_eq_iff hpos.ne'] at hdiv; exact hdiv
  rw [hns_eq] at hmain_real
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (k * k) := by have : 0 < q := Fintype.card_pos; positivity
  have htot_le : nonsingularProb q k * (Nat.card (TotalExt k V₀.1.col) : ℝ) ≤
      (Nat.card (GoodExt hk V₀.1.col) : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hq_pos
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right htot_le (by positivity)

/-- Reverse block-exchange prefix conditioning bound: for any prefix indicator assignment `y` on
`s < r`, at least an `α_k = nonsingularProb q k` fraction of ordered-basis pairs matching `y` also
satisfy `indY hk r p = 1`. -/
theorem natCard_indY_prefix_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (y : {s : Fin (n / k) // s < r} → ℕ) :
    nonsingularProb (Fintype.card 𝔽) k *
        (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
          ∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 p = y s} : ℝ) ≤
      (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
        (∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 p = y s) ∧ indY hk r p = 1} : ℝ) := by
  classical
  let subIdx : (s : {s : Fin (n / k) // s < r}) → Fin k → Fin (r.val * k) :=
    fun s t ↦ ⟨s.1.val * k + t.val, by
      have hs1 : (s.1.val + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k s.2
      have : (s.1.val + 1) * k = s.1.val * k + k := by ring
      have := t.isLt; omega⟩
  let VSub := {V₀ : {M : Matrix (Fin n) (Fin (r.val * k)) 𝔽 // LinearIndependent 𝔽 M.col} //
    ∀ s : {s : Fin (n / k) // s < r},
      propInd (IsUnit (V₀.1.submatrix (Fin.castLE hk) (subIdx s)).det) = y s}
  let _ : Finite {M : Matrix (Fin n) (Fin (r.val * k)) 𝔽 // LinearIndependent 𝔽 M.col} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite VSub := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype VSub := Fintype.ofFinite VSub
  have hindY_W : ∀ (U V : GeneralLinearGroup (Fin n) 𝔽) (s : Fin (n / k)),
      indY hk s (U, V) = propInd (IsUnit ((U⁻¹ * V).1.submatrix (Fin.castLE hk)
        (blockIndex s)).det) := by
    intro U V s; have hiff := canExchangeFrom_iff_isUnit_submatrix hk s U V
    by_cases h1 : indY hk s (U, V) = 1
    · rw [h1, propInd_eq_one_iff.mpr (hiff.mp h1)]
    · have h0 : indY hk s (U, V) = 0 := by have := indY_le_one hk s (U, V); omega
      rw [h0, propInd_eq_zero_iff.mpr (fun hu ↦ h1 (hiff.mpr hu))]
  have hsub_eq : ∀ (W : GeneralLinearGroup (Fin n) 𝔽) (s : {s : Fin (n / k) // s < r}),
      (prefixYCols r W).1.submatrix (Fin.castLE hk) (subIdx s) =
        W.1.submatrix (Fin.castLE hk) (blockIndex s.1) := fun _ _ ↦ rfl
  let projTot : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
      ∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 p = y s} →
      GeneralLinearGroup (Fin n) 𝔽 × VSub :=
    fun ⟨⟨U, V⟩, hp⟩ ↦ (U, ⟨prefixYCols r (U⁻¹ * V), fun s ↦ by
      rw [hsub_eq, ← hindY_W U V s.1]; exact hp s⟩)
  let projGood : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
      (∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 p = y s) ∧ indY hk r p = 1} →
      GeneralLinearGroup (Fin n) 𝔽 × VSub :=
    fun ⟨⟨U, V⟩, hp, _⟩ ↦ (U, ⟨prefixYCols r (U⁻¹ * V), fun s ↦ by
      rw [hsub_eq, ← hindY_W U V s.1]; exact hp s⟩)
  rw [natCard_sigmaFiber projTot, natCard_sigmaFiber projGood]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨U, V₀⟩ _ ↦ ?_
  let eqvTot : {z // projTot z = (U, V₀)} ≃
      {W : GeneralLinearGroup (Fin n) 𝔽 // prefixYCols r W = V₀.1} :=
    { toFun := fun ⟨⟨⟨U', V⟩, _⟩, hz⟩ ↦ ⟨U'⁻¹ * V, congr_arg Subtype.val (congr_arg Prod.snd hz)⟩
      invFun := fun ⟨W, hW⟩ ↦ ⟨⟨(U, U * W), fun s ↦ by
          rw [hindY_W U (U * W) s.1, inv_mul_cancel_left, ← hsub_eq W s, hW]; exact V₀.2 s⟩,
        Prod.ext rfl (Subtype.ext (by
          change prefixYCols r (U⁻¹ * (U * W)) = V₀.1
          rw [inv_mul_cancel_left]; exact hW))⟩
      left_inv := fun ⟨⟨⟨U', V⟩, _⟩, hz⟩ ↦ Subtype.ext <| Subtype.ext <| by
        have hU : U' = U := congr_arg Prod.fst hz; subst hU; simp
      right_inv := fun ⟨W, _⟩ ↦ Subtype.ext (by simp) }
  let eqvGood : {z // projGood z = (U, V₀)} ≃
      {W : GeneralLinearGroup (Fin n) 𝔽 //
        prefixYCols r W = V₀.1 ∧
          IsUnit (W.1.submatrix (Fin.castLE hk) (blockIndex r)).det} :=
    { toFun := fun ⟨⟨⟨U', V⟩, _, hr1⟩, hz⟩ ↦ ⟨U'⁻¹ * V,
        congr_arg Subtype.val (congr_arg Prod.snd hz),
        (canExchangeFrom_iff_isUnit_submatrix hk r U' V).mp hr1⟩
      invFun := fun ⟨W, hW, hdet⟩ ↦ ⟨⟨(U, U * W), fun s ↦ by
          rw [hindY_W U (U * W) s.1, inv_mul_cancel_left, ← hsub_eq W s, hW]; exact V₀.2 s,
        (canExchangeFrom_iff_isUnit_submatrix hk r U (U * W)).mpr
          (by simpa [inv_mul_cancel_left] using hdet)⟩,
        Prod.ext rfl (Subtype.ext (by
          change prefixYCols r (U⁻¹ * (U * W)) = V₀.1
          rw [inv_mul_cancel_left]; exact hW))⟩
      left_inv := fun ⟨⟨⟨U', V⟩, _, _⟩, hz⟩ ↦ Subtype.ext <| Subtype.ext <| by
        have hU : U' = U := congr_arg Prod.fst hz; subst hU; simp
      right_inv := fun ⟨W, _, _⟩ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr eqvTot, Nat.card_congr eqvGood]
  exact natCard_prefixYCols_isUnit_ge hk r V₀.1

end Papers.arxiv_2305_01085
