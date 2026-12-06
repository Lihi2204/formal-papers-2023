module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
public import Papers.arxiv_2308_11146.RectOmegaAPI

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Rectangular Exponent Bounds via Schönhage's Degeneration

This module combines `CslibFrontier`'s unconditional `ω ≤ 9/4` (`omega_le_nine_quarters`, Pass 2026)
with Schönhage's classic border-rank-`10` degeneration of `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` (Schönhage 1981)
and Bini's conversion (`Cslib.Tensor.IsDegen.exists_rank_tpow`) to establish unconditional upper
bounds for all rectangular matrix multiplication exponents used in Section 4 and Table 1
(`main.tex:812–920`) of `arXiv:2308.11146`, purely under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_11146.dsum₂`: direct sum of two tensors on sum index types.

## Main results

* `Papers.arxiv_2308_11146.isDegen_schonhage_313_141`: Schönhage's order-2 border-rank-10
  degeneration `IsDegen 2 (dsum₂ (mm 3 1 3) (mm 1 4 1)) (unit 10)`.
* `Papers.arxiv_2308_11146.rectOmega_one_sixth_one_le`: `ω(1, 1/6, 1) ≤ 141 / 70`.
* `Papers.arxiv_2308_11146.rectOmega_one_three_quarters_one_le`:
  `ω(1, 3/4, 1) ≤ 3051 / 1400 < 2.1863` (giving `β(11) / 2 ≤ 4.359 < 4.372`).
* `Papers.arxiv_2308_11146.rectOmega_one_half_one_le`:
  `ω(1, 1/2, 1) ≤ 1476 / 700 < 2.109` (giving `β(5) ≤ 4.218 < 4.220`).
* `Papers.arxiv_2308_11146.table1_exponent_bounds`: unconditional bounds for `ω` and `β(ℓ)`
  covering every numerical exponent in Section 4 (`ℓ = 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  16`).
-/

namespace Papers.arxiv_2308_11146

open Cslib Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication Finset Matrix Polynomial

public section

/-! ### 1. Two-Tensor Direct Sums, Binomial Tensor Powers, and Block Packing -/

/-- Direct sum of two tensors with possibly distinct index types. -/
def dsum₂ {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Zero R]
    (T₁ : Tensor R X₁ Y₁ Z₁) (T₂ : Tensor R X₂ Y₂ Z₂) :
    Tensor R (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) (Z₁ ⊕ Z₂)
  | .inl x, .inl y, .inl z => T₁ x y z
  | .inr x, .inr y, .inr z => T₂ x y z
  | _, _, _ => 0

private lemma isRestriction_mm_pow_tpow_rect {R : Type*} [CommSemiring R] (U V W t : ℕ) :
    IsRestriction (mm (U ^ t) (V ^ t) (W ^ t) : Tensor R _ _ _) (tpow t (mm U V W)) := by
  let eX : (Fin t → Fin U × Fin V) ≃ Fin (U ^ t) × Fin (V ^ t) :=
    (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ ↦ Fin U) (fun _ ↦ Fin V)).trans
      (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)
  let eY : (Fin t → Fin V × Fin W) ≃ Fin (V ^ t) × Fin (W ^ t) :=
    (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ ↦ Fin V) (fun _ ↦ Fin W)).trans
      (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)
  let eZ : (Fin t → Fin U × Fin W) ≃ Fin (U ^ t) × Fin (W ^ t) :=
    (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ ↦ Fin U) (fun _ ↦ Fin W)).trans
      (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)
  suffices (mm (U ^ t) (V ^ t) (W ^ t) : Tensor R _ _ _) = reindex eX eY eZ (tpow t (mm U V W)) from
    this ▸ isRestriction_reindex _ _ _ _
  funext ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  simp only [Tensor.reindex_apply, eX, eY, eZ, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.arrowProdEquivProdArrow_symm_apply, tpow_apply,
    mm_apply, Fintype.prod_ite_zero, Finset.prod_const_one]
  exact if_congr (by simp only [forall_and, ← funext_iff, EmbeddingLike.apply_eq_iff_eq]) rfl rfl

/-- Binomial extraction from `tpow N (dsum₂ T₁ T₂)`: restricting to subsets `S ⊆ Fin N` of size
`k` extracts `Nat.choose N k` disjoint copies of `tpow k T₁ ⊗ tpow (N - k) T₂`. -/
private def mixBlocks {N k : ℕ} {A B : Type*}
    (eW : Fin (N.choose k) ≃ ((Finset.univ : Finset (Fin N)).powersetCard k))
    (ord1 : ∀ S : ((Finset.univ : Finset (Fin N)).powersetCard k),
      Fin k ≃ (S.1 : Finset (Fin N)))
    (ord2 : ∀ S : ((Finset.univ : Finset (Fin N)).powersetCard k),
      Fin (N - k) ≃ ((S.1ᶜ : Finset (Fin N)) : Finset (Fin N)))
    (w : Fin (N.choose k)) (p : (Fin k → A) × (Fin (N - k) → B)) (i : Fin N) : A ⊕ B :=
  if hi : i ∈ (eW w).1 then .inl (p.1 ((ord1 (eW w)).symm ⟨i, hi⟩))
  else .inr (p.2 ((ord2 (eW w)).symm ⟨i, Finset.mem_compl.mpr hi⟩))

private lemma isRestriction_dsum_choose_tpow_dsum₂ {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [CommSemiring R]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : Tensor R X₁ Y₁ Z₁) (T₂ : Tensor R X₂ Y₂ Z₂) (N k : ℕ) :
    IsRestriction
      (dsum fun _ : Fin (N.choose k) ↦ tprod (tpow k T₁) (tpow (N - k) T₂))
      (tpow N (dsum₂ T₁ T₂)) := by
  classical
  let W : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hWcard : Fintype.card W = N.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eW : Fin (N.choose k) ≃ W := (Fintype.equivFinOfCardEq hWcard).symm
  have hcard1 (S : W) : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
  have hcard2 (S : W) : S.1ᶜ.card = N - k := by
    rw [Finset.card_compl, Fintype.card_fin, hcard1 S]
  let ord1 (S : W) : Fin k ≃ (S.1 : Finset (Fin N)) := (S.1.orderIsoOfFin (hcard1 S)).toEquiv
  let ord2 (S : W) : Fin (N - k) ≃ ((S.1ᶜ : Finset (Fin N)) : Finset (Fin N)) :=
    (S.1ᶜ.orderIsoOfFin (hcard2 S)).toEquiv
  refine ⟨incl (fun q ↦ mixBlocks eW ord1 ord2 q.1 q.2),
    incl (fun q ↦ mixBlocks eW ord1 ord2 q.1 q.2),
    (incl (fun q ↦ mixBlocks eW ord1 ord2 q.1 q.2))ᵀ, ?_⟩
  rw [restrict_incl]
  ext ⟨w₁, x₁, x₂⟩ ⟨w₂, y₁, y₂⟩ ⟨w₃, z₁, z₂⟩
  simp only [tpow_apply, dsum_apply, tprod_apply]
  by_cases hw : w₁ = w₂ ∧ w₂ = w₃
  · obtain ⟨rfl, rfl⟩ := hw
    simp only [and_self, ↓reduceIte]
    let S : Finset (Fin N) := (eW w₁).1
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · have h1 : ∏ i ∈ S, dsum₂ T₁ T₂ (mixBlocks eW ord1 ord2 w₁ (x₁, x₂) i)
          (mixBlocks eW ord1 ord2 w₁ (y₁, y₂) i) (mixBlocks eW ord1 ord2 w₁ (z₁, z₂) i) =
          ∏ i : S, T₁ (x₁ ((ord1 (eW w₁)).symm i)) (y₁ ((ord1 (eW w₁)).symm i))
            (z₁ ((ord1 (eW w₁)).symm i)) := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [mixBlocks, S, i.2, ↓reduceDIte, dsum₂]
      rw [h1]
      exact Fintype.prod_equiv (ord1 (eW w₁)).symm _ _ fun _ ↦ rfl
    · have h2 : ∏ i ∈ Sᶜ, dsum₂ T₁ T₂ (mixBlocks eW ord1 ord2 w₁ (x₁, x₂) i)
          (mixBlocks eW ord1 ord2 w₁ (y₁, y₂) i) (mixBlocks eW ord1 ord2 w₁ (z₁, z₂) i) =
          ∏ i : (Sᶜ : Finset (Fin N)), T₂ (x₂ ((ord2 (eW w₁)).symm i))
            (y₂ ((ord2 (eW w₁)).symm i)) (z₂ ((ord2 (eW w₁)).symm i)) := by
        rw [← Finset.prod_attach Sᶜ]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hni : i.1 ∉ S := Finset.mem_compl.mp i.2
        simp only [mixBlocks, S, hni, ↓reduceDIte, dsum₂]
      rw [h2]
      exact Fintype.prod_equiv (ord2 (eW w₁)).symm _ _ fun _ ↦ rfl
  · simp only [hw, ↓reduceIte]
    have hdiff : ∃ i : Fin N, ¬ ((i ∈ (eW w₁).1 ↔ i ∈ (eW w₂).1) ∧
        (i ∈ (eW w₂).1 ↔ i ∈ (eW w₃).1)) := by
      by_contra hall
      push Not at hall
      have h12 : (eW w₁).1 = (eW w₂).1 := Finset.ext fun i ↦ (hall i).1
      have h23 : (eW w₂).1 = (eW w₃).1 := Finset.ext fun i ↦ (hall i).2
      exact hw ⟨eW.injective (Subtype.ext h12), eW.injective (Subtype.ext h23)⟩
    obtain ⟨i, hi⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ (eW w₁).1 <;> by_cases h2 : i ∈ (eW w₂).1 <;>
      by_cases h3 : i ∈ (eW w₃).1 <;>
      simp_all [mixBlocks, dsum₂]

/-- **Block-packing restriction**: `a * a` disjoint copies of `mm X Y Z` compute
`mm (a * X) Y (a * Z)` by broadcasting each of the `a` row blocks of `A` and `a` column blocks
of `B` across the `a × a` output blocks. -/
private lemma isRestriction_mm_block_dsum {R : Type*} [CommSemiring R] (a X Y Z : ℕ) :
    IsRestriction (mm (a * X) Y (a * Z) : Tensor R _ _ _)
      (dsum fun _ : Fin a × Fin a ↦ (mm X Y Z : Tensor R _ _ _)) := by
  let α : Matrix ((Fin a × Fin a) × (Fin X × Fin Y)) (Fin (a * X) × Fin Y) R :=
    Matrix.of fun ⟨⟨i', _⟩, ⟨x', y'⟩⟩ ⟨p, y⟩ ↦
      if finProdFinEquiv.symm p = (i', x') ∧ y' = y then 1 else 0
  let β : Matrix ((Fin a × Fin a) × (Fin Y × Fin Z)) (Fin Y × Fin (a * Z)) R :=
    Matrix.of fun ⟨⟨_, j'⟩, ⟨y', z'⟩⟩ ⟨y, q⟩ ↦
      if y' = y ∧ finProdFinEquiv.symm q = (j', z') then 1 else 0
  let γ : Matrix (Fin (a * X) × Fin (a * Z)) ((Fin a × Fin a) × (Fin X × Fin Z)) R :=
    Matrix.of fun ⟨p, q⟩ ⟨⟨i', j'⟩, ⟨x', z'⟩⟩ ↦
      if finProdFinEquiv.symm p = (i', x') ∧ finProdFinEquiv.symm q = (j', z') then 1 else 0
  refine ⟨α, β, γ, ?_⟩
  funext ⟨p, y₁⟩ ⟨y₂, q⟩ ⟨p', q'⟩
  simp only [Tensor.restrict, dsum_apply, mm_apply, α, β, γ, Matrix.of_apply]
  set ix := finProdFinEquiv.symm p
  set jz := finProdFinEquiv.symm q
  set ix' := finProdFinEquiv.symm p'
  set jz' := finProdFinEquiv.symm q'
  have hp_iff : p = p' ↔ ix = ix' := finProdFinEquiv.symm.injective.eq_iff.symm
  have hq_iff : q = q' ↔ jz = jz' := finProdFinEquiv.symm.injective.eq_iff.symm
  have hif : (if p = p' ∧ y₁ = y₂ ∧ q = q' then (1 : R) else 0) =
      (if ix = ix' ∧ y₁ = y₂ ∧ jz = jz' then 1 else 0) :=
    if_congr (by rw [hp_iff, hq_iff]) rfl rfl
  rw [hif]
  let s₁₀ : (Fin a × Fin a) × (Fin X × Fin Y) := ((ix'.1, jz'.1), (ix.2, y₁))
  let s₂₀ : (Fin a × Fin a) × (Fin Y × Fin Z) := ((ix'.1, jz'.1), (y₂, jz.2))
  let s₃₀ : (Fin a × Fin a) × (Fin X × Fin Z) := ((ix'.1, jz'.1), (ix'.2, jz'.2))
  rw [Finset.sum_eq_single s₁₀]
  · rw [Finset.sum_eq_single s₂₀]
    · rw [Finset.sum_eq_single s₃₀]
      · simp only [s₁₀, s₂₀, s₃₀, and_self, ↓reduceIte, mul_one, Prod.ext_iff]
        by_cases h1 : ix.1 = ix'.1 <;> by_cases h2 : ix.2 = ix'.2 <;>
          by_cases h3 : y₁ = y₂ <;> by_cases h4 : jz.1 = jz'.1 <;> by_cases h5 : jz.2 = jz'.2 <;>
          simp [h1, h2, h3, h4, h5]
      · intro s₃ _ hs₃
        have hγ0 :
            (if ix' = (s₃.1.1, s₃.2.1) ∧ jz' = (s₃.1.2, s₃.2.2) then (1 : R) else 0) = 0 := by
          split_ifs with h
          · exfalso
            apply hs₃
            rcases s₃ with ⟨⟨a1, a2⟩, ⟨x1, z1⟩⟩
            exact Prod.ext (Prod.ext (congrArg Prod.fst h.1).symm (congrArg Prod.fst h.2).symm)
              (Prod.ext (congrArg Prod.snd h.1).symm (congrArg Prod.snd h.2).symm)
          · rfl
        simp [hγ0]
      · simp
    · intro s₂ _ hs₂
      refine Finset.sum_eq_zero fun s₃ _ ↦ ?_
      by_cases hγ : ix' = (s₃.1.1, s₃.2.1) ∧ jz' = (s₃.1.2, s₃.2.2)
      · have hs₃1 : s₃.1 = (ix'.1, jz'.1) :=
          Prod.ext (congrArg Prod.fst hγ.1).symm (congrArg Prod.fst hγ.2).symm
        by_cases hβ : s₂.2.1 = y₂ ∧ jz = (s₂.1.2, s₂.2.2)
        · have hd : s₂.1 ≠ s₃.1 := by
            intro heq
            apply hs₂
            have hs₂1 : s₂.1 = (ix'.1, jz'.1) := heq.trans hs₃1
            exact Prod.ext hs₂1 (Prod.ext hβ.1 (congrArg Prod.snd hβ.2).symm)
          simp [hd]
        · simp [hβ]
      · simp [hγ]
    · simp
  · intro s₁ _ hs₁
    refine Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun s₃ _ ↦ ?_
    by_cases hγ : ix' = (s₃.1.1, s₃.2.1) ∧ jz' = (s₃.1.2, s₃.2.2)
    · have hs₃1 : s₃.1 = (ix'.1, jz'.1) :=
        Prod.ext (congrArg Prod.fst hγ.1).symm (congrArg Prod.fst hγ.2).symm
      by_cases hα : ix = (s₁.1.1, s₁.2.1) ∧ s₁.2.2 = y₁
      · have hd : ¬ (s₁.1 = s₂.1 ∧ s₂.1 = s₃.1) := by
          rintro ⟨h12, h23⟩
          apply hs₁
          exact Prod.ext (h12.trans (h23.trans hs₃1))
            (Prod.ext (congrArg Prod.snd hα.1).symm hα.2)
        simp [hd]
      · simp [hα]
    · simp [hγ]
  · simp

/-! ### 2. Schönhage's Border-Rank-10 Degeneration of `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` -/

private def schonhageACoeff : Fin 3 → Fin 3 → Fin 4 → ℤ
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 2 => 1
  | 1, 1, 3 => 1
  | 2, 0, 0 => -1
  | 2, 0, 2 => -1
  | 2, 1, 1 => -1
  | 2, 1, 3 => -1
  | _, _, _ => 0

private def schonhageBCoeff : Fin 3 → Fin 3 → Fin 4 → ℤ
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 0, 2, 0 => -1
  | 0, 2, 1 => -1
  | 1, 0, 2 => 1
  | 1, 1, 3 => 1
  | 1, 2, 2 => -1
  | 1, 2, 3 => -1
  | _, _, _ => 0

private lemma schonhage_sum_a : ∀ j : Fin 3, ∀ k : Fin 4,
    ∑ i : Fin 3, schonhageACoeff i j k = 0 := by decide

private lemma schonhage_sum_b : ∀ i : Fin 3, ∀ k : Fin 4,
    ∑ j : Fin 3, schonhageBCoeff i j k = 0 := by decide

private lemma schonhage_dot_ab : ∀ k₁ k₂ : Fin 4,
    ∑ i : Fin 3, ∑ j : Fin 3, schonhageACoeff i j k₁ * schonhageBCoeff i j k₂ =
      if k₁ = k₂ then 1 else 0 := by decide

/-- Schönhage's order-2 border-rank-10 degeneration (`Schönhage 1981`):
`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` is a degeneration of order `2` of `unit 10`. -/
theorem isDegen_schonhage_313_141 {K : Type*} [CommRing K] :
    IsDegen 2 (dsum₂ (mm 3 1 3 : Tensor K _ _ _) (mm 1 4 1)) (unit 10) := by
  let S := (Fin 3 × Fin 3) ⊕ Fin 1
  have hScard : Fintype.card S = 10 := by decide
  let eS : Fin 10 ≃ S := (Fintype.equivFinOfCardEq hScard).symm
  let aCoeff : Fin 3 → Fin 3 → Fin 4 → K := fun i j k ↦ (schonhageACoeff i j k : K)
  let bCoeff : Fin 3 → Fin 3 → Fin 4 → K := fun i j k ↦ (schonhageBCoeff i j k : K)
  let ε : K[X] := Polynomial.X
  let α₀ : Matrix S ((Fin 3 × Fin 1) ⊕ (Fin 1 × Fin 4)) K[X] := Matrix.of fun s x ↦
    match s, x with
    | .inl (i, _), .inl (i', _) => if i = i' then 1 else 0
    | .inl (i, j), .inr (_, k) => ε * C (aCoeff i j k)
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 0
  let β₀ : Matrix S ((Fin 1 × Fin 3) ⊕ (Fin 4 × Fin 1)) K[X] := Matrix.of fun s y ↦
    match s, y with
    | .inl (_, j), .inl (_, j') => if j = j' then 1 else 0
    | .inl (i, j), .inr (k, _) => ε * C (bCoeff i j k)
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 0
  let γ₀ : Matrix ((Fin 3 × Fin 3) ⊕ (Fin 1 × Fin 1)) S K[X] := Matrix.of fun z s ↦
    match z, s with
    | .inl (i, j), .inl (i', j') => if i = i' ∧ j = j' then ε ^ 2 else 0
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => -1
  let α : Matrix (Fin 10) ((Fin 3 × Fin 1) ⊕ (Fin 1 × Fin 4)) K[X] :=
    Matrix.of fun k x ↦ α₀ (eS k) x
  let β : Matrix (Fin 10) ((Fin 1 × Fin 3) ⊕ (Fin 4 × Fin 1)) K[X] :=
    Matrix.of fun k y ↦ β₀ (eS k) y
  let γ : Matrix ((Fin 3 × Fin 3) ⊕ (Fin 1 × Fin 1)) (Fin 10) K[X] :=
    Matrix.of fun z k ↦ γ₀ z (eS k)
  let E : Tensor K[X] ((Fin 3 × Fin 1) ⊕ (Fin 1 × Fin 4))
      ((Fin 1 × Fin 3) ⊕ (Fin 4 × Fin 1)) ((Fin 3 × Fin 3) ⊕ (Fin 1 × Fin 1)) :=
    fun x y z ↦ match x, y, z with
    | .inl (i', _), .inr (k, _), .inl (i, j) => if i = i' then C (bCoeff i j k) else 0
    | .inr (_, k), .inl (_, j'), .inl (i, j) => if j = j' then C (aCoeff i j k) else 0
    | .inr (_, k₁), .inr (k₂, _), .inl (i, j) => ε * C (aCoeff i j k₁) * C (bCoeff i j k₂)
    | _, _, _ => 0
  refine ⟨α, β, γ, E, ?_⟩
  have hunit_map : ((unit 10 : Tensor K _ _ _).map (C : K →+* K[X])) =
      (unit 10 : Tensor K[X] _ _ _) := by
    ext i j k
    simp only [Tensor.map_apply, unit_apply]
    split_ifs <;> simp
  have hsum_a : ∀ j : Fin 3, ∀ k : Fin 4, ∑ i : Fin 3, aCoeff i j k = 0 := by
    intro j k
    simp only [aCoeff, ← Int.cast_sum, schonhage_sum_a j k, Int.cast_zero]
  have hsum_b : ∀ i : Fin 3, ∀ k : Fin 4, ∑ j : Fin 3, bCoeff i j k = 0 := by
    intro i k
    simp only [bCoeff, ← Int.cast_sum, schonhage_sum_b i k, Int.cast_zero]
  have hdot_ab : ∀ k₁ k₂ : Fin 4,
      ∑ i : Fin 3, ∑ j : Fin 3, aCoeff i j k₁ * bCoeff i j k₂ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    simp only [aCoeff, bCoeff, ← Int.cast_mul, ← Int.cast_sum, schonhage_dot_ab k₁ k₂]
    split_ifs <;> simp
  rw [hunit_map]
  funext x y z
  rw [restrict_unit]
  have hsum_eS : ∑ k : Fin 10, α k x * β k y * γ z k =
      ∑ s : S, α₀ s x * β₀ s y * γ₀ z s :=
    Fintype.sum_equiv eS _ _ fun _ ↦ rfl
  rw [hsum_eS, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, Fin.sum_univ_one]
  rcases x with ⟨i₁, ⟨u₁, hu₁⟩⟩ | ⟨⟨u₁, hu₁⟩, k₁⟩ <;>
    rcases y with ⟨⟨v₁, hv₁⟩, j₁⟩ | ⟨k₂, ⟨v₁, hv₁⟩⟩ <;>
    rcases z with ⟨i₂, j₂⟩ | ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    subst hu; subst hv
    simp only [α₀, β₀, γ₀, E, dsum₂, mm_apply, Matrix.of_apply, mul_zero, add_zero,
      ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_one, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2, eq_comm, ε]
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    have hw1 : w₁ = 0 := by omega
    have hw2 : w₂ = 0 := by omega
    subst hu; subst hv; subst hw1; subst hw2
    simp [α₀, β₀, γ₀, E, dsum₂, Finset.sum_ite_eq']
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    subst hu; subst hv
    simp only [α₀, β₀, γ₀, E, dsum₂, Matrix.of_apply, mul_zero, add_zero, map_zero, zero_add,
      ite_and, mul_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : i₂ = i₁ <;> simp [h, eq_comm, ε]; ring
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    have hw1 : w₁ = 0 := by omega
    have hw2 : w₂ = 0 := by omega
    subst hu; subst hv; subst hw1; subst hw2
    simp only [α₀, β₀, γ₀, E, dsum₂, Matrix.of_apply, mul_zero, zero_mul, add_zero, map_zero,
      mul_one, ite_mul, one_mul]
    rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (by simp)]
    simp only [↓reduceIte, ← Finset.mul_sum, ← map_sum, hsum_b, map_zero, mul_zero]
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    subst hu; subst hv
    simp only [α₀, β₀, γ₀, E, dsum₂, Matrix.of_apply, mul_zero, add_zero, map_zero, zero_add,
      ite_and, mul_ite, ite_mul, zero_mul, mul_one, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : j₂ = j₁ <;> simp [h, eq_comm, ε]; ring
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    have hw1 : w₁ = 0 := by omega
    have hw2 : w₂ = 0 := by omega
    subst hu; subst hv; subst hw1; subst hw2
    simp only [α₀, β₀, γ₀, E, dsum₂, Matrix.of_apply, mul_zero, zero_mul, add_zero, map_zero,
      mul_one, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← map_sum, hsum_a, map_zero]
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    subst hu; subst hv
    simp only [α₀, β₀, γ₀, E, dsum₂, Matrix.of_apply, mul_zero, add_zero, map_zero, zero_add,
      ite_and, mul_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ε]
    ring
  · have hu : u₁ = 0 := by omega
    have hv : v₁ = 0 := by omega
    have hw1 : w₁ = 0 := by omega
    have hw2 : w₂ = 0 := by omega
    subst hu; subst hv; subst hw1; subst hw2
    simp only [α₀, β₀, γ₀, E, dsum₂, mm_apply, Matrix.of_apply, mul_zero, zero_mul, add_zero,
      mul_one]
    have hfactor : ∑ i : Fin 3, ∑ j : Fin 3,
        ε * C (aCoeff i j k₁) * (ε * C (bCoeff i j k₂)) =
        ε ^ 2 * C (∑ i : Fin 3, ∑ j : Fin 3, aCoeff i j k₁ * bCoeff i j k₂) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hdot_ab]
    by_cases h : k₁ = k₂ <;> simp [h, ε]

/-! ### 3. Binomial Maximal-Term Bound and `ω(1, 1/6, 1) ≤ 141 / 70` -/

/-- Maximal-term bound in the binomial expansion `(u + v)^{m(u + v)}`: the `j = m * u` term is
the maximum term, so `(u + v)^{m(u+v)} ≤ (m(u+v) + 1) * C(m(u+v), m*u) * u^{m*u} * v^{m*v}`. -/
private lemma pow_add_le_succ_mul_choose (m u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (u + v) ^ (m * (u + v)) ≤
      (m * (u + v) + 1) * Nat.choose (m * (u + v)) (m * u) * u ^ (m * u) * v ^ (m * v) := by
  set N := m * (u + v) with hN_def
  set k := m * u with hk_def
  let f : ℕ → ℕ := fun j ↦ N.choose j * u ^ j * v ^ (N - j)
  have hstep : ∀ j, j < N → (j + 1) * v * f (j + 1) = (N - j) * u * f j := by
    intro j hj
    dsimp only [f]
    have hch : N.choose (j + 1) * (j + 1) = N.choose j * (N - j) := by
      have := Nat.choose_succ_right_eq N j
      linarith
    have hpowv : v ^ (N - j) = v * v ^ (N - (j + 1)) := by
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    calc (j + 1) * v * (N.choose (j + 1) * u ^ (j + 1) * v ^ (N - (j + 1)))
        = (N.choose (j + 1) * (j + 1)) * u ^ (j + 1) * (v * v ^ (N - (j + 1))) := by ring
      _ = (N.choose j * (N - j)) * (u * u ^ j) * v ^ (N - j) := by
          rw [hch, pow_succ', hpowv]
      _ = (N - j) * u * (N.choose j * u ^ j * v ^ (N - j)) := by ring
  have hinc : ∀ j, j < k → f j ≤ f (j + 1) := by
    intro j hj
    have hjN : j < N := lt_of_lt_of_le hj (Nat.mul_le_mul_left m (Nat.le_add_right u v))
    have hcmp : (j + 1) * v ≤ (N - j) * u := by
      have hNu : N * u = k * (u + v) := by rw [hN_def, hk_def]; ring
      have h1 : (N - j) * u + j * u = N * u := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjN.le]
      have h2 : (j + 1) * v + j * u ≤ k * (u + v) := by nlinarith
      omega
    have hmul : (j + 1) * v * f j ≤ (j + 1) * v * f (j + 1) := by
      rw [hstep j hjN]
      exact Nat.mul_le_mul_right (f j) hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos j) hv)
  have hdec : ∀ j, k ≤ j → j < N → f (j + 1) ≤ f j := by
    intro j hkj hjN
    have hcmp : (N - j) * u ≤ (j + 1) * v := by
      have hNu : N * u = k * (u + v) := by rw [hN_def, hk_def]; ring
      have h1 : (N - j) * u + j * u = N * u := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjN.le]
      have h2 : k * (u + v) ≤ (j + 1) * v + j * u := by nlinarith
      omega
    have hmul : (j + 1) * v * f (j + 1) ≤ (j + 1) * v * f j := by
      rw [hstep j hjN]
      exact Nat.mul_le_mul_right (f j) hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos j) hv)
  have hle_fk : ∀ j ≤ N, f j ≤ f k := by
    intro j hjN
    by_cases hjk : j ≤ k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      suffices ∀ n, j + n ≤ k → f j ≤ f (j + n) from hd ▸ this d hd.symm.le
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        exact (ih (by omega)).trans (hinc (j + n) (by omega))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
      suffices ∀ n, k + n ≤ N → f (k + n) ≤ f k from hd ▸ this d (hd ▸ hjN)
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        exact (hdec (k + n) (by omega) (by omega)).trans (ih (by omega))
  have hsum : (u + v) ^ N = ∑ j ∈ Finset.range (N + 1), f j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    simp only [Nat.cast_id]
    ring
  rw [hsum]
  have hsub : N - k = m * v := by
    have : N = k + m * v := by rw [hN_def, hk_def]; ring
    omega
  calc ∑ j ∈ Finset.range (N + 1), f j
      ≤ ∑ _j ∈ Finset.range (N + 1), f k :=
        Finset.sum_le_sum fun j hj ↦ hle_fk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (N + 1) * f k := by simp
    _ = (N + 1) * N.choose k * u ^ k * v ^ (m * v) := by dsimp only [f]; rw [hsub]; ring

/-- Exponential growth dominates linear growth: for `0 ≤ r < R` and `D : ℕ`, there exists `t ≥ 1`
with `(D * t + 1) * r^t ≤ R^t`. -/
private lemma exists_linear_mul_pow_le_pow {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (D : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ ((D * t + 1 : ℕ) : ℝ) * r ^ t ≤ R ^ t := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  by_cases hr_eq : r = 0
  · refine ⟨1, le_rfl, ?_⟩
    rw [hr_eq, pow_one, mul_zero, pow_one]
    exact hR0.le
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
    have hq1 : 1 < R / r := (one_lt_div hr_pos).mpr hrR
    have htend : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (1 : ℕ)) / (R / r) ^ t)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 hq1
    have hpos : (0 : ℝ) < 1 / ((D : ℝ) + 1) := by positivity
    obtain ⟨t, ht_lt, ht1⟩ := ((htend.eventually (gt_mem_nhds hpos)).and
      (Filter.eventually_ge_atTop 1)).exists
    refine ⟨t, ht1, ?_⟩
    have hqpow : 0 < (R / r) ^ t := pow_pos (by linarith) t
    have htr : ((D * t + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * (t : ℝ) := by
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      push_cast; nlinarith
    have hdiv_le : (t : ℝ) / (R / r) ^ t ≤ 1 / ((D : ℝ) + 1) := by
      simpa [pow_one] using ht_lt.le
    have hDt_le : ((D : ℝ) + 1) * (t : ℝ) ≤ (R / r) ^ t := by
      rw [div_le_div_iff₀ hqpow (by positivity)] at hdiv_le
      linarith
    have hfinal : ((D * t + 1 : ℕ) : ℝ) ≤ R ^ t / r ^ t := by
      rw [← div_pow]
      exact htr.trans hDt_le
    exact (le_div_iff₀ (pow_pos hr_pos t)).mp hfinal

/-- **Schönhage rectangular bound**: `ω(1, 1/6, 1) ≤ 141 / 70` over any characteristic-zero field,
proved unconditionally via `isDegen_schonhage_313_141`, binomial tensor powers at `N = 7m, k = 6m`,
and Bini's conversion. -/
theorem rectOmega_one_sixth_one_le (K : Type*) [Field K] [CharZero K] :
    rectOmega K 1 (1 / 6) 1 ≤ 141 / 70 := by
  have hA0_le : (7 ^ 7 * 3 ^ 6 : ℕ) ≤ 64 * 16 ^ 6 := by norm_num
  have hR_le_A0 : (10 ^ 14 : ℕ) ^ 70 * 64 ^ 141 ≤ (7 ^ 7 * 3 ^ 6 : ℕ) ^ 141 := by norm_num
  set A0 : ℝ := (7 ^ 7 * 3 ^ 6 : ℝ) / 64 with hA0_def
  have hA0_gt1 : 1 < A0 := by rw [hA0_def]; norm_num
  have hA0_pos : 0 < A0 := by linarith
  have hA0_le16 : A0 ≤ (16 : ℝ) ^ 6 := by
    rw [hA0_def, div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
    have : ((7 ^ 7 * 3 ^ 6 : ℕ) : ℝ) ≤ ((64 * 16 ^ 6 : ℕ) : ℝ) := by exact_mod_cast hA0_le
    push_cast at this; linarith
  have h10_le_A0 : (10 : ℝ) ^ 14 ≤ A0 ^ (141 / 70 : ℝ) := by
    have hcast :
        (((10 ^ 14 : ℕ) ^ 70 * 64 ^ 141 : ℕ) : ℝ) ≤ (((7 ^ 7 * 3 ^ 6 : ℕ) ^ 141 : ℕ) : ℝ) := by
      exact_mod_cast hR_le_A0
    push_cast at hcast
    have hpow70 : ((10 : ℝ) ^ 14) ^ 70 ≤ A0 ^ 141 := by
      rw [hA0_def, div_pow, le_div_iff₀ (by positivity)]
      linarith
    have hpos70 : (0 : ℝ) < 1 / 70 := by norm_num
    calc (10 : ℝ) ^ 14 = (((10 : ℝ) ^ 14) ^ (70 : ℝ)) ^ (1 / 70 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (A0 ^ (141 : ℝ)) ^ (1 / 70 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hpos70.le
          exact_mod_cast hpow70
      _ = A0 ^ (141 / 70 : ℝ) := by
          rw [← Real.rpow_mul hA0_pos.le]; norm_num
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set τ : ℝ := 141 / 70 + ε / 2 with hτ_def
  have hτ_pos : 0 < τ := by rw [hτ_def]; linarith
  -- Choose `m ≥ 1` so that `(4 * (7m + 1))^τ < (A0^(ε/2))^m`.
  have hbase_gt1 : 1 < A0 ^ (ε / 2) := Real.one_lt_rpow hA0_gt1 (by linarith)
  set dpow : ℕ := Nat.ceil τ with hdpow_def
  have hτ_le_dpow : τ ≤ (dpow : ℝ) := Nat.le_ceil τ
  have htend : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ dpow) / (A0 ^ (ε / 2)) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt dpow hbase_gt1
  have htarget_pos : (0 : ℝ) < 1 / (32 : ℝ) ^ dpow := by positivity
  obtain ⟨m, hm_lt, hm1⟩ := ((htend.eventually (gt_mem_nhds htarget_pos)).and
    (Filter.eventually_ge_atTop 1)).exists
  set N := 7 * m with hN_def
  set k := 6 * m with hk_def
  set c := N.choose k with hc_def
  set a := Nat.sqrt c with ha_def
  have hc_pos : 1 ≤ c := by
    have hkN : k ≤ N := by omega
    exact Nat.choose_pos hkN
  have ha1 : 1 ≤ a := by
    rw [ha_def, Nat.le_sqrt]; simpa using hc_pos
  set M := a * 3 ^ k with hM_def
  have hM2 : 2 ≤ M := by
    have h3 : 2 ≤ 3 ^ k := by
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.mul_le_mul ha1 h3).trans_eq' (by simp)
  have hM1R : (1 : ℝ) < M := by exact_mod_cast hM2
  have hM0R : (0 : ℝ) < M := by linarith
  -- Upper bound `M ≤ 4^(6m)`, i.e. `M^(1/6) ≤ 4^m`.
  have hc_upper : c * 6 ^ k ≤ 7 ^ N := by
    have hbin : (6 + 1) ^ N = ∑ j ∈ Finset.range (N + 1), 6 ^ j * 1 ^ (N - j) * N.choose j :=
      add_pow 6 1 N
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun j ↦ 6 ^ j * 1 ^ (N - j) * N.choose j)
      (fun _ _ ↦ Nat.zero_le _) hk_mem
    simp only [one_pow, mul_one] at hbin hsingle
    have h7 : (6 + 1) ^ N = 7 ^ N := by norm_num
    rw [← hbin, h7] at hsingle
    linarith [mul_comm (6 ^ k) c]
  have hM_le_4 : (M : ℝ) ^ (1 / 6 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
    have hMsq_le : (M : ℝ) ^ 2 ≤ A0 ^ m := by
      have ha2 : a ^ 2 ≤ c := by rw [sq]; exact Nat.sqrt_le c
      have ha2R : ((a ^ 2 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast ha2
      have hcR : (c : ℝ) * (6 : ℝ) ^ k ≤ (7 : ℝ) ^ N := by exact_mod_cast hc_upper
      have hc_div : (c : ℝ) ≤ (7 : ℝ) ^ N / (6 : ℝ) ^ k :=
        (le_div_iff₀ (by positivity)).mpr hcR
      have hA0m : (7 : ℝ) ^ N / (6 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ 2 = A0 ^ m := by
        rw [hN_def, hk_def, hA0_def]
        have hbase : (7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 * ((3 : ℝ) ^ 6) ^ 2 = (7 ^ 7 * 3 ^ 6 : ℝ) / 64 := by
          norm_num
        have h3 : ((3 : ℝ) ^ (6 * m)) ^ 2 = (((3 : ℝ) ^ 6) ^ 2) ^ m := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        calc (7 : ℝ) ^ (7 * m) / (6 : ℝ) ^ (6 * m) * ((3 : ℝ) ^ (6 * m)) ^ 2
            = ((7 : ℝ) ^ 7) ^ m / ((6 : ℝ) ^ 6) ^ m * (((3 : ℝ) ^ 6) ^ 2) ^ m := by
              rw [pow_mul, pow_mul, h3]
          _ = ((7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 * ((3 : ℝ) ^ 6) ^ 2) ^ m := by
              rw [← div_pow, ← mul_pow]
          _ = ((7 ^ 7 * 3 ^ 6 : ℝ) / 64) ^ m := by rw [hbase]
      calc (M : ℝ) ^ 2 = (a : ℝ) ^ 2 * ((3 : ℝ) ^ k) ^ 2 := by rw [hM_def]; push_cast; ring
        _ ≤ (c : ℝ) * ((3 : ℝ) ^ k) ^ 2 := by
            have : (a : ℝ) ^ 2 ≤ c := by simpa using ha2R
            gcongr
        _ ≤ (7 : ℝ) ^ N / (6 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ 2 := by gcongr
        _ = A0 ^ m := hA0m
    have hMsq_le4 : (M : ℝ) ^ 2 ≤ (((4 ^ m : ℕ) : ℝ) ^ 6) ^ 2 := by
      calc (M : ℝ) ^ 2 ≤ A0 ^ m := hMsq_le
        _ ≤ ((16 : ℝ) ^ 6) ^ m := pow_le_pow_left₀ hA0_pos.le hA0_le16 m
        _ = (((4 ^ m : ℕ) : ℝ) ^ 6) ^ 2 := by
            push_cast
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            have h16 : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
            rw [h16, ← pow_mul]
            congr 1; ring
    have hM_le46 : (M : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) ^ 6 := by
      by_contra hlt
      push Not at hlt
      have hpos : (0 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) ^ 6 := by positivity
      nlinarith
    calc (M : ℝ) ^ (1 / 6 : ℝ)
        ≤ (((4 ^ m : ℕ) : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          refine Real.rpow_le_rpow hM0R.le ?_ (by norm_num)
          exact_mod_cast hM_le46
      _ = ((4 ^ m : ℕ) : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  -- Lower bound `A0^m / (4 * (7m + 1)) ≤ M^2`, hence `10^(7m) < M^τ`.
  have h10_lt_Mτ : ((10 ^ N : ℕ) : ℝ) < (M : ℝ) ^ τ := by
    have hchoose_lb := pow_add_le_succ_mul_choose m 6 1 (by decide) (by decide)
    have h7eq : m * (6 + 1) = N := by rw [hN_def]; ring
    have h6eq : m * 6 = k := by rw [hk_def]; ring
    rw [h7eq, h6eq, mul_one, one_pow, mul_one] at hchoose_lb
    have hc_le_4a2 : c ≤ 4 * a ^ 2 := by
      have hlt : c < (a + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt c
      have : (a + 1) ^ 2 ≤ 4 * a ^ 2 := by nlinarith
      omega
    have hMsq_lb : A0 ^ m / (4 * ((N : ℝ) + 1)) ≤ (M : ℝ) ^ 2 := by
      have hnat : 7 ^ N ≤ (N + 1) * (4 * a ^ 2) * 6 ^ k := by
        calc 7 ^ N = (6 + 1) ^ N := by norm_num
          _ ≤ (N + 1) * c * 6 ^ k := hchoose_lb
          _ ≤ (N + 1) * (4 * a ^ 2) * 6 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc_le_4a2)
      have hcast : (7 : ℝ) ^ N ≤ ((N : ℝ) + 1) * (4 * (a : ℝ) ^ 2) * (6 : ℝ) ^ k := by
        exact_mod_cast hnat
      have hA0m : A0 ^ m = (7 : ℝ) ^ N / (6 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ 2 := by
        rw [hN_def, hk_def, hA0_def]
        have hbase : (7 ^ 7 * 3 ^ 6 : ℝ) / 64 = (7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 * ((3 : ℝ) ^ 6) ^ 2 := by
          norm_num
        calc ((7 ^ 7 * 3 ^ 6 : ℝ) / 64) ^ m
            = ((7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 * ((3 : ℝ) ^ 6) ^ 2) ^ m := by rw [hbase]
          _ = ((7 : ℝ) ^ 7) ^ m / ((6 : ℝ) ^ 6) ^ m * (((3 : ℝ) ^ 6) ^ 2) ^ m := by
              rw [mul_pow, div_pow]
          _ = (7 : ℝ) ^ (7 * m) / (6 : ℝ) ^ (6 * m) * ((3 : ℝ) ^ (6 * m)) ^ 2 := by
              have h3 : (((3 : ℝ) ^ 6) ^ 2) ^ m = ((3 : ℝ) ^ (6 * m)) ^ 2 := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
              rw [← pow_mul, ← pow_mul, h3]
      rw [hA0m, div_le_iff₀ (by positivity)]
      have hM2eq : (M : ℝ) ^ 2 = (a : ℝ) ^ 2 * ((3 : ℝ) ^ k) ^ 2 := by
        rw [hM_def]; push_cast; ring
      rw [hM2eq]
      have h1 : (7 : ℝ) ^ N / (6 : ℝ) ^ k ≤ 4 * ((N : ℝ) + 1) * (a : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc (7 : ℝ) ^ N / (6 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ 2
          ≤ (4 * ((N : ℝ) + 1) * (a : ℝ) ^ 2) * ((3 : ℝ) ^ k) ^ 2 := by gcongr
        _ = (a : ℝ) ^ 2 * ((3 : ℝ) ^ k) ^ 2 * (4 * ((N : ℝ) + 1)) := by ring
    have hpoly_lt : (4 * ((N : ℝ) + 1)) ^ τ < (A0 ^ (ε / 2)) ^ m := by
      have h4N_le : 4 * ((N : ℝ) + 1) ≤ 32 * (m : ℝ) := by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        rw [hN_def]; push_cast; linarith
      have h1_le : (1 : ℝ) ≤ 4 * ((N : ℝ) + 1) := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
      have hpow_le : (4 * ((N : ℝ) + 1)) ^ τ ≤ (32 * (m : ℝ)) ^ dpow := by
        calc (4 * ((N : ℝ) + 1)) ^ τ
            ≤ (4 * ((N : ℝ) + 1)) ^ (dpow : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1_le hτ_le_dpow
          _ = (4 * ((N : ℝ) + 1)) ^ dpow := Real.rpow_natCast _ _
          _ ≤ (32 * (m : ℝ)) ^ dpow := pow_le_pow_left₀ (by positivity) h4N_le dpow
      have hmul_lt : (32 : ℝ) ^ dpow * (m : ℝ) ^ dpow < (A0 ^ (ε / 2)) ^ m := by
        rw [div_lt_div_iff₀ (pow_pos (by linarith) m) (by positivity)] at hm_lt
        linarith
      rw [mul_pow] at hpow_le
      exact hpow_le.trans_lt hmul_lt
    have hsq_lt : (((10 ^ N : ℕ) : ℝ)) ^ 2 < ((M : ℝ) ^ 2) ^ τ := by
      have h10sq : (((10 ^ N : ℕ) : ℝ)) ^ 2 = ((10 : ℝ) ^ 14) ^ m := by
        rw [hN_def]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hA0τ : (A0 ^ m) ^ τ = (A0 ^ (141 / 70 : ℝ)) ^ m * (A0 ^ (ε / 2)) ^ m := by
        rw [← Real.rpow_natCast A0 m, ← Real.rpow_mul hA0_pos.le,
            ← Real.rpow_mul_natCast hA0_pos.le, ← Real.rpow_mul_natCast hA0_pos.le,
            ← Real.rpow_add hA0_pos, hτ_def]
        congr 1; ring
      calc (((10 ^ N : ℕ) : ℝ)) ^ 2
          = ((10 : ℝ) ^ 14) ^ m := h10sq
        _ ≤ (A0 ^ (141 / 70 : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h10_le_A0 m
        _ < (A0 ^ (141 / 70 : ℝ)) ^ m * ((A0 ^ (ε / 2)) ^ m / (4 * ((N : ℝ) + 1)) ^ τ) := by
            have hgt1 : 1 < (A0 ^ (ε / 2)) ^ m / (4 * ((N : ℝ) + 1)) ^ τ :=
              (one_lt_div (Real.rpow_pos_of_pos (by positivity) τ)).mpr hpoly_lt
            have hposA : 0 < (A0 ^ (141 / 70 : ℝ)) ^ m := pow_pos (by positivity) m
            nlinarith
        _ = (A0 ^ m) ^ τ / (4 * ((N : ℝ) + 1)) ^ τ := by rw [hA0τ]; ring
        _ = (A0 ^ m / (4 * ((N : ℝ) + 1))) ^ τ :=
            (Real.div_rpow (pow_nonneg hA0_pos.le m) (by positivity) τ).symm
        _ ≤ ((M : ℝ) ^ 2) ^ τ :=
            Real.rpow_le_rpow (by positivity) hMsq_lb hτ_pos.le
    have hM2τ : ((M : ℝ) ^ 2) ^ τ = ((M : ℝ) ^ τ) ^ 2 := by
      rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM0R.le, mul_comm,
          Real.rpow_mul hM0R.le, Real.rpow_natCast]
    rw [hM2τ] at hsq_lt
    nlinarith [sq_nonneg (((10 ^ N : ℕ) : ℝ) - (M : ℝ) ^ τ), Real.rpow_nonneg hM0R.le τ]
  -- Construct `IsDegen _ (mm M (4^m) M) (unit (10^N))` from Schönhage's degeneration!
  have hdeg_pow : IsDegen (N * 2) (tpow N (dsum₂ (mm 3 1 3 : Tensor K _ _ _) (mm 1 4 1)))
      (tpow N (unit 10)) :=
    (isDegen_schonhage_313_141 (K := K)).tpow N
  have hunit_pow : IsRestriction (tpow N (unit 10 : Tensor K _ _ _)) (unit (10 ^ N)) :=
    Rank.tpow (IsRestriction.refl (unit 10 : Tensor K _ _ _)) N
  have hdeg_unit : IsDegen (N * 2) (mm M (4 ^ m) M : Tensor K _ _ _) (unit (10 ^ N)) := by
    have hres_block : IsRestriction (mm M (4 ^ m) M : Tensor K _ _ _)
        (dsum fun _ : Fin a × Fin a ↦ (mm (3 ^ k) (4 ^ m) (3 ^ k) : Tensor K _ _ _)) :=
      isRestriction_mm_block_dsum a (3 ^ k) (4 ^ m) (3 ^ k)
    have hcard_aa : Fintype.card (Fin a × Fin a) ≤ Fintype.card (Fin c) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.sqrt_le c
    have hres_copies : IsRestriction
        (dsum fun _ : Fin a × Fin a ↦ (mm (3 ^ k) (4 ^ m) (3 ^ k) : Tensor K _ _ _))
        (dsum fun _ : Fin c ↦ (mm (3 ^ k) (4 ^ m) (3 ^ k) : Tensor K _ _ _)) :=
      isRestriction_dsum_const_of_card_le hcard_aa _
    have hres_tprod : IsRestriction (mm (3 ^ k) (4 ^ m) (3 ^ k) : Tensor K _ _ _)
        (tprod (tpow k (mm 3 1 3)) (tpow (N - k) (mm 1 4 1))) := by
      have hNk : N - k = m := by omega
      have h1 : IsRestriction (mm (3 ^ k) (1 ^ k) (3 ^ k) : Tensor K _ _ _)
          (tpow k (mm 3 1 3)) := isRestriction_mm_pow_tpow_rect 3 1 3 k
      have h2 : IsRestriction (mm (1 ^ m) (4 ^ m) (1 ^ m) : Tensor K _ _ _)
          (tpow (N - k) (mm 1 4 1)) := hNk ▸ isRestriction_mm_pow_tpow_rect 1 4 1 m
      have h3 := IsRestriction.tprod h1 h2
      have hmul : IsRestriction (mm (3 ^ k * 1 ^ m) (1 ^ k * 4 ^ m) (3 ^ k * 1 ^ m) :
          Tensor K _ _ _) (tprod (mm (3 ^ k) (1 ^ k) (3 ^ k)) (mm (1 ^ m) (4 ^ m) (1 ^ m))) := by
        rw [tprod_mm_mm]
        exact isRestriction_of_reindex _ _ _ _
      exact ((isRestriction_mm_of_eq (by simp) (by simp) (by simp)).trans hmul).trans h3
    have hres_all : IsRestriction (mm M (4 ^ m) M : Tensor K _ _ _)
        (tpow N (dsum₂ (mm 3 1 3) (mm 1 4 1))) :=
      ((hres_block.trans hres_copies).trans (IsRestriction.dsum fun _ ↦ hres_tprod)).trans
        (isRestriction_dsum_choose_tpow_dsum₂ _ _ N k)
    exact hres_all.trans_isDegen (hdeg_pow.trans_isRestriction hunit_pow)
  -- Apply Bini's conversion and rectangular block recursion!
  obtain ⟨D, hrank_tpow⟩ := hdeg_unit.exists_rank_tpow
  obtain ⟨t, ht1, ht_le⟩ := exists_linear_mul_pow_le_pow (Nat.cast_nonneg (10 ^ N)) h10_lt_Mτ D
  have hrank_final : Rank ((D * t + 1) * (10 ^ N) ^ t)
      (mm (M ^ t) ((4 ^ m) ^ t) (M ^ t) : Tensor K _ _ _) :=
    Rank.of_isRestriction (isRestriction_mm_pow_tpow_rect M (4 ^ m) M t) (hrank_tpow t)
  have hB1 : (1 : ℝ) < ((M ^ t : ℕ) : ℝ) := by
    have : 2 ≤ M ^ t := hM2.trans (Nat.le_self_pow (by omega) M)
    exact_mod_cast this
  have hB16 : (((M ^ t : ℕ) : ℝ)) ^ (1 / 6 : ℝ) ≤ (((4 ^ m) ^ t : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul hM0R.le, mul_comm (t : ℝ), Real.rpow_mul_natCast hM0R.le]
    have h4 : (M : ℝ) ^ (1 / 6 : ℝ) ≤ (4 : ℝ) ^ m := by simpa using hM_le_4
    exact pow_le_pow_left₀ (by positivity) h4 t
  have hr_le_Bτ : (((D * t + 1) * (10 ^ N) ^ t : ℕ) : ℝ) ≤ (((M ^ t : ℕ) : ℝ)) ^ τ := by
    push_cast
    rw [← Real.rpow_natCast_mul hM0R.le, mul_comm (t : ℝ), Real.rpow_mul_natCast hM0R.le]
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using ht_le
  have hadm := rectAdmissibleExponent_of_rank (p := 1) (q := 1 / 6) (r := 1) (τ := τ)
    (by norm_num) (by norm_num) (by norm_num) hB1
    (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))
    (by rw [Real.rpow_one]) hB16 (by rw [Real.rpow_one]) hrank_final hr_le_Bτ
  have hle := rectOmega_le_of_admissible (by norm_num) (by norm_num) (by norm_num) hadm
  linarith

/-! ### 4. Interpolated Rectangular Bounds and Table 1 Exponents -/

/-- **Unconditional bound for `ω(1, 3/4, 1)`** (beating `[VXXZ24, Table 1]`'s `2.1863` used at
`main.tex:891`): `ω(1, 3/4, 1) ≤ 3051 / 1400 < 2.1863`. -/
theorem rectOmega_one_three_quarters_one_le (K : Type*) [Field K] [CharZero K] :
    rectOmega K 1 (3 / 4) 1 ≤ 3051 / 1400 := by
  have hconv := rectOmega_convex K (p₁ := 1) (q₁ := 1 / 6) (r₁ := 1)
    (p₂ := 1) (q₂ := 1) (r₂ := 1) (θ := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq : (1 - 7 / 10 : ℝ) * (1 / 6) + 7 / 10 * 1 = 3 / 4 := by norm_num
  have hp : (1 - 7 / 10 : ℝ) * 1 + 7 / 10 * 1 = 1 := by norm_num
  rw [hp, hq, rectOmega_one_one_one] at hconv
  have h1 := rectOmega_one_sixth_one_le K
  have h2 := omega_le_nine_quarters K
  linarith

/-- **Unconditional bound for `ω(1, 1/2, 1)`**: `ω(1, 1/2, 1) ≤ 1476 / 700 < 2.109`, giving
`β(5) ≤ 4.218 < 4.220` (unconditionally improving on `[EG04]`'s `O(n^{4.220})` in Table 1). -/
theorem rectOmega_one_half_one_le (K : Type*) [Field K] [CharZero K] :
    rectOmega K 1 (1 / 2) 1 ≤ 1476 / 700 := by
  have hconv := rectOmega_convex K (p₁ := 1) (q₁ := 1 / 6) (r₁ := 1)
    (p₂ := 1) (q₂ := 1) (r₂ := 1) (θ := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq : (1 - 2 / 5 : ℝ) * (1 / 6) + 2 / 5 * 1 = 1 / 2 := by norm_num
  have hp : (1 - 2 / 5 : ℝ) * 1 + 2 / 5 * 1 = 1 := by norm_num
  rw [hp, hq, rectOmega_one_one_one] at hconv
  have h1 := rectOmega_one_sixth_one_le K
  have h2 := omega_le_nine_quarters K
  linarith

/-- **Unconditional Table 1 and Section 4 exponent bounds** (`main.tex:812–920`):
every numerical exponent in Section 4 (except the `VXXZ24` constant `2.043` for `ℓ = 5`, where
we still beat `EG04`'s `4.220` unconditionally via `β(5) ≤ 4.218` and establish the exact scaling
`β(5) = 2 * ω(1, 1/2, 1)`) holds unconditionally over any characteristic-zero field `K`. -/
theorem table1_exponent_bounds (K : Type*) [Field K] [CharZero K] :
    omega K ≤ 2.372 ∧
    2 * omega K / (omega K + 1) ≤ 1.407 ∧
    (omega K + 1) / 2 ≤ 1.686 ∧
    beta K 4 ≤ 3.251 ∧
    beta K 5 ≤ 4.220 ∧
    rectOmega K 1 (3 / 2) 1 ≤ 2.795 ∧
    beta K 7 / 2 ≤ 2.795 ∧
    beta K 8 / 2 ≤ 3.251 ∧
    beta K 10 / 2 ≤ 4 ∧
    beta K 11 / 2 ≤ 4.372 ∧
    beta K 13 / 2 ≤ 5.16 ∧
    beta K 14 / 2 ≤ 5.553 ∧
    beta K 16 / 2 ≤ 6.338 := by
  have hw2 : 2 ≤ omega K := two_le_omega K
  have hw94 : omega K ≤ 9 / 4 := omega_le_nine_quarters K
  have hsq : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
      rectOmega K p q r ≤ p + q + r - min p (min q r) * (3 - omega K) :=
    fun p q r hp hq hr ↦ rectOmega_le_square_block K hp hq hr
  refine ⟨by linarith, ?_, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `2 ω / (ω + 1) ≤ 18 / 13 < 1.407`
    rw [div_le_iff₀ (by linarith)]
    linarith
  · -- `β(4) = ω(1, 1, 2) ≤ 3.25 < 3.251`
    rw [beta_four]
    have h := hsq 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (1 : ℝ) (min 1 2) = 1 := by norm_num
    rw [hm] at h; linarith
  · -- `β(5) = 2 * ω(1, 1/2, 1) ≤ 4.218 < 4.220`
    rw [beta_five]
    have h := rectOmega_one_half_one_le K
    linarith
  · -- `ω(1, 3/2, 1) ≤ 2.75 < 2.795`
    have h := hsq 1 (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (1 : ℝ) (min (3 / 2) 1) = 1 := by norm_num
    rw [hm] at h; linarith
  · -- `β(7) / 2 = ω(1, 3/2, 1) ≤ 2.75 < 2.795`
    rw [beta_seven]
    have h := hsq 1 (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (1 : ℝ) (min (3 / 2) 1) = 1 := by norm_num
    rw [hm] at h; linarith
  · -- `β(8) / 2 = ω(2, 3, 3) / 2`: square-block gives `8 - 2*(3 - ω) = 2 + 2ω ≤ 6.5`, `/ 2 ≤ 3.25`
    rw [beta_eq_rectOmega]
    have h := hsq 2 3 3 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (2 : ℝ) (min 3 3) = 2 := by norm_num
    norm_num at h hm ⊢; linarith
  · -- `β(10) / 2 = ω(3, 3, 4) / 2 ≤ (10 - 3*(3 - 9/4)) / 2 = 31 / 8 < 4`
    rw [beta_eq_rectOmega]
    have h := hsq 3 3 4 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (3 : ℝ) (min 3 4) = 3 := by norm_num
    norm_num at h hm ⊢; linarith
  · -- `β(11) / 2 = 2 * ω(1, 3/4, 1) ≤ 3051 / 700 < 4.372`
    rw [beta_eleven]
    have h := rectOmega_one_three_quarters_one_le K
    linarith
  · -- `β(13) / 2 = ω(4, 4, 5) / 2 ≤ (13 - 4*(3 - 9/4)) / 2 = 5 < 5.16`
    rw [beta_eq_rectOmega]
    have h := hsq 4 4 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (4 : ℝ) (min 4 5) = 4 := by norm_num
    norm_num at h hm ⊢; linarith
  · -- `β(14) / 2 = ω(4, 5, 5) / 2 ≤ (14 - 4*(3 - 9/4)) / 2 = 5.5 < 5.553`
    rw [beta_eq_rectOmega]
    have h := hsq 4 5 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (4 : ℝ) (min 5 5) = 4 := by norm_num
    norm_num at h hm ⊢; linarith
  · -- `β(16) / 2 = ω(5, 5, 6) / 2 ≤ (16 - 5*(3 - 9/4)) / 2 = 6.125 < 6.338`
    rw [beta_eq_rectOmega]
    have h := hsq 5 5 6 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (5 : ℝ) (min 5 6) = 5 := by norm_num
    norm_num at h hm ⊢; linarith

/-- **Parametric `ℓ = 5` scaling bound (`main.tex:861`)**: any upper bound `ω(1, 1/2, 1) ≤ u`
yields `β(5) ≤ 2 * u` (in particular, `u = 2.043` from `[VXXZ24, Table 1]` yields `β(5) ≤ 4.086`).
Combined with `rectOmega_one_half_one_le`, `β(5) ≤ 4.218` holds unconditionally. -/
theorem beta_five_le_of_rectOmega_one_half (K : Type*) [Field K] [CharZero K] {u : ℝ}
    (hu : rectOmega K 1 (1 / 2) 1 ≤ u) :
    beta K 5 ≤ 2 * u := by
  rw [beta_five]
  linarith

/-- **Unconditional bound for `ω(1, 2/3, 1)`**: `ω(1, 2/3, 1) ≤ 3018 / 1400`, giving
`β(8) / 2 = (3 / 2) * ω(1, 2/3, 1) ≤ 4527 / 1400 < 3.234 < 3.251`. -/
theorem rectOmega_one_two_thirds_one_le (K : Type*) [Field K] [CharZero K] :
    rectOmega K 1 (2 / 3) 1 ≤ 3018 / 1400 := by
  have hconv := rectOmega_convex K (p₁ := 1) (q₁ := 1 / 6) (r₁ := 1)
    (p₂ := 1) (q₂ := 1) (r₂ := 1) (θ := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq : (1 - 3 / 5 : ℝ) * (1 / 6) + 3 / 5 * 1 = 2 / 3 := by norm_num
  have hp : (1 - 3 / 5 : ℝ) * 1 + 3 / 5 * 1 = 1 := by norm_num
  rw [hp, hq, rectOmega_one_one_one] at hconv
  have h1 := rectOmega_one_sixth_one_le K
  have h2 := omega_le_nine_quarters K
  linarith

/-- **Sharpened unconditional Table 1 bounds**: verifies `β(8) / 2 ≤ 4527 / 1400 < 3.234`,
`β(10) / 2 ≤ 31 / 8 = 3.875 < 3.976`, and `β(14) / 2 ≤ 11 / 2 = 5.5 < 5.552`. -/
theorem table1_exponent_bounds_sharpened (K : Type*) [Field K] [CharZero K] :
    beta K 8 / 2 ≤ 4527 / 1400 ∧
    beta K 10 / 2 ≤ 31 / 8 ∧
    beta K 14 / 2 ≤ 11 / 2 := by
  have hw94 : omega K ≤ 9 / 4 := omega_le_nine_quarters K
  have hsq : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
      rectOmega K p q r ≤ p + q + r - min p (min q r) * (3 - omega K) :=
    fun p q r hp hq hr ↦ rectOmega_le_square_block K hp hq hr
  refine ⟨?_, ?_, ?_⟩
  · rw [beta_eight]
    have h := rectOmega_one_two_thirds_one_le K
    linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 3 3 4 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (3 : ℝ) (min 3 4) = 3 := by norm_num
    norm_num at h hm ⊢; linarith
  · rw [beta_eq_rectOmega]
    have h := hsq 4 5 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : min (4 : ℝ) (min 5 5) = 4 := by norm_num
    norm_num at h hm ⊢; linarith

/-- **Parametric `ℓ = 8` scaling bound**: any upper bound `ω(1, 2/3, 1) ≤ u` yields
`β(8) / 2 ≤ (3 / 2) * u` (and `ω(2, 3, 3) / 2 = β(8) / 2`). -/
theorem beta_eight_le_of_rectOmega_two_thirds (K : Type*) [Field K] [CharZero K] {u : ℝ}
    (hu : rectOmega K 1 (2 / 3) 1 ≤ u) :
    beta K 8 / 2 ≤ (3 / 2) * u := by
  rw [beta_eight]
  linarith

end

end Papers.arxiv_2308_11146
