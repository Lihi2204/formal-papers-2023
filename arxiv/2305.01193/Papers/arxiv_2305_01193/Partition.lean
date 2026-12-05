module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, "Wickets in 3-uniform
   hypergraphs", arXiv:2305.01193, https://arxiv.org/abs/2305.01193, DOI:
   https://doi.org/10.1016/j.disc.2024.114029. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01193.Defs

import Mathlib.Data.Fintype.Perm

/-!
# Equipartite Six-Part Extraction for `(6, 3)`-Quadruples

This module proves the probabilistic partitioning step used in both proofs of Solymosi's theorem
on wickets in linear `3`-uniform hypergraphs (`main.tex`, Section 2,
Steps 1–2):

1. Starting from `δ₀ * |V| ^ 3 ≤ #H.sixThreeSubsets` on any finite vertex type `V` with `30 ≤ |V|`
   and a linear `3`-uniform hypergraph `H`, averaging over all vertex permutations produces six
   pairwise disjoint vertex parts `V' 0, V' 1, V' 2, V'' 0, V'' 1, V'' 2` of equal size
   `s := |V| / 6` containing at least `(δ₀ / 343) * s ^ 3` partitioned `(6, 3)`-quadruples
   `IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃` (`exists_sixPart_many_isSixThreeQuad`).
2. Combining this partitioning bound with `exists_six_three_supersaturation_of_isLinear` yields the
   density-threshold version `exists_sixPart_many_isSixThreeQuad_of_dense` directly from
   `c * |V| ^ 2 ≤ #H.edges`.

## Main declarations

- `Papers.arxiv_2305_01193.exists_sixPart_many_isSixThreeQuad`
- `Papers.arxiv_2305_01193.exists_sixPart_many_isSixThreeQuad_of_dense`

## Source correspondence

Corresponds to `main.tex`, Section 2 (partitioning steps
`\label{63_1}` and initial setup of `\label{Main}`, without requiring `6 ∣ |V|`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph
open scoped Nat

namespace Papers.arxiv_2305_01193

/-! ### 1. Fixed Six-Block Base Partition and Permutation Counting -/

section PartitionHelpers

private def blockFin (N s : ℕ) (hs : 6 * s ≤ N) (j : Fin 6) : Finset (Fin N) :=
  (univ : Finset (Fin s)).map
    ⟨fun i ↦ ⟨j.1 * s + i.1, by
        have hi : i.1 < s := i.isLt
        have hj : j.1 + 1 ≤ 6 := j.isLt
        have hmul : (j.1 + 1) * s ≤ 6 * s := Nat.mul_le_mul_right s hj
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

private lemma card_blockFin (N s : ℕ) (hs : 6 * s ≤ N) (j : Fin 6) :
    #(blockFin N s hs j) = s := by
  rw [blockFin, card_map, card_univ, Fintype.card_fin]

private lemma disjoint_blockFin {N s : ℕ} (hs : 6 * s ≤ N) {j₁ j₂ : Fin 6} (hj : j₁ ≠ j₂) :
    Disjoint (blockFin N s hs j₁) (blockFin N s hs j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_map.mp hx₁ with ⟨i₁, _, rfl⟩
  rcases mem_map.mp hx₂ with ⟨i₂, _, hEq⟩
  have hv := congrArg Fin.val hEq
  change j₂.1 * s + i₂.1 = j₁.1 * s + i₁.1 at hv
  have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (j₁.1 + 1) * s ≤ j₂.1 * s := Nat.mul_le_mul_right s hlt
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · have hle : (j₂.1 + 1) * s ≤ j₁.1 * s := Nat.mul_le_mul_right s hlt
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega

private noncomputable def baseParts (V : Type*) [Fintype V] : Fin 6 → Finset V :=
  fun j ↦ (blockFin (Fintype.card V) (Fintype.card V / 6)
    (Nat.mul_div_le (Fintype.card V) 6) j).map (Fintype.equivFin V).symm.toEmbedding

private lemma card_baseParts {V : Type*} [Fintype V] (j : Fin 6) :
    #(baseParts V j) = Fintype.card V / 6 := by
  rw [baseParts, card_map, card_blockFin]

private lemma disjoint_baseParts {V : Type*} [Fintype V]
    {j₁ j₂ : Fin 6} (hj : j₁ ≠ j₂) : Disjoint (baseParts V j₁) (baseParts V j₂) :=
  (Finset.disjoint_map _).mpr (disjoint_blockFin _ hj)

private def sumFinsetCompl {V : Type*} [DecidableEq V] (S : Finset V) :
    S ⊕ {x : V // x ∉ S} ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
  left_inv x := by rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv]
  right_inv v := by by_cases hv : v ∈ S <;> simp [hv]

private noncomputable def embEquivImage {α V : Type*} [Fintype α] [DecidableEq V]
    (g : α ↪ V) : α ≃ (univ.image g : Finset V) :=
  Equiv.ofBijective (fun a ↦ ⟨g a, mem_image_of_mem g (mem_univ a)⟩)
    ⟨fun _ _ h ↦ g.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
      rcases mem_image.mp hv with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩

private lemma card_compl_image_fin6 {V : Type*} [Fintype V] [DecidableEq V] (g : Fin 6 ↪ V) :
    Fintype.card {x : V // x ∉ (univ.image g : Finset V)} = Fintype.card V - 6 := by
  have hsum := Fintype.card_congr (sumFinsetCompl (univ.image g))
  rw [Fintype.card_sum, Fintype.card_coe, card_image_of_injective _ g.injective,
    card_univ, Fintype.card_fin] at hsum
  omega

private lemma card_perm_hitting_ge {V : Type*} [Fintype V] [DecidableEq V]
    (A : Fin 6 → Finset V) {s : ℕ} (hAcard : ∀ j, #(A j) = s)
    (hAdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂)) (g : Fin 6 ↪ V) :
    s ^ 6 * (Fintype.card V - 6)! ≤
      #((univ : Finset (Equiv.Perm V)).filter fun τ ↦ ∀ j : Fin 6, τ (g j) ∈ A j) := by
  classical
  let S_g : Finset V := univ.image g
  let R_g := {x : V // x ∉ S_g}
  let Y := (j : Fin 6) → A j
  have hcardR_g : Fintype.card R_g = Fintype.card V - 6 := card_compl_image_fin6 g
  let h_y (y : Y) : Fin 6 ↪ V :=
    ⟨fun j ↦ (y j).1, fun i j hEq ↦ by
      by_contra hne
      dsimp only at hEq
      exact Finset.disjoint_left.mp (hAdisj i j hne) (y i).2 (hEq ▸ (y j).2)⟩
  let S_y (y : Y) : Finset V := univ.image (h_y y)
  let R_y (y : Y) := {x : V // x ∉ S_y y}
  let e_y (y : Y) : R_g ≃ R_y y :=
    Fintype.equivOfCardEq (by rw [hcardR_g, card_compl_image_fin6 (h_y y)])
  let L : Fin 6 ⊕ R_g ≃ V :=
    ((embEquivImage g).sumCongr (Equiv.refl R_g)).trans (sumFinsetCompl S_g)
  let R (y : Y) : Fin 6 ⊕ R_g ≃ V :=
    ((embEquivImage (h_y y)).sumCongr (e_y y)).trans (sumFinsetCompl (S_y y))
  let buildPerm (y : Y) (ψ : Equiv.Perm R_g) : Equiv.Perm V :=
    L.symm.trans (((Equiv.refl (Fin 6)).sumCongr ψ).trans (R y))
  have hbuild_apply (y : Y) (ψ : Equiv.Perm R_g) (j : Fin 6) :
      buildPerm y ψ (g j) = (y j).1 := by
    have hL : L (Sum.inl j) = g j := rfl
    have hLsymm : L.symm (g j) = Sum.inl j := by rw [← hL, L.symm_apply_apply]
    simp only [buildPerm, Equiv.trans_apply, hLsymm, Equiv.sumCongr_apply, Equiv.refl_apply,
      Sum.map_inl]
    rfl
  have hbuild_inj : Function.Injective (fun p : Y × Equiv.Perm R_g ↦ buildPerm p.1 p.2) := by
    rintro ⟨y₁, ψ₁⟩ ⟨y₂, ψ₂⟩ hEq
    have hy : y₁ = y₂ := funext fun j ↦ Subtype.ext <| by
      have hval := DFunLike.congr_fun hEq (g j)
      rwa [hbuild_apply, hbuild_apply] at hval
    subst hy
    have hmid : (Equiv.refl (Fin 6)).sumCongr ψ₁ = (Equiv.refl (Fin 6)).sumCongr ψ₂ := by
      ext x
      have hR := DFunLike.congr_fun hEq (L x)
      simp only [buildPerm, Equiv.trans_apply, Equiv.symm_apply_apply] at hR
      exact (R y₁).injective hR
    have hψ : ψ₁ = ψ₂ := Equiv.ext fun v ↦ Subtype.ext <| by
      have hv := DFunLike.congr_fun hmid (Sum.inr v)
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hv
      exact congrArg Subtype.val hv
    exact Prod.ext rfl hψ
  let embedPerm : Y × Equiv.Perm R_g → Equiv.Perm V := fun p ↦ buildPerm p.1 p.2
  have hcard_dom : Fintype.card (Y × Equiv.Perm R_g) = s ^ 6 * (Fintype.card V - 6)! := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, hcardR_g]
    have hprod : (∏ j : Fin 6, Fintype.card (A j)) = s ^ 6 := by
      simp only [Fintype.card_coe, hAcard, prod_const, card_univ, Fintype.card_fin]
    rw [hprod]
  rw [← hcard_dom, ← card_univ]
  refine card_le_card_of_injOn embedPerm (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ hbuild_inj h)
  refine mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩
  change buildPerm p.1 p.2 (g j) ∈ A j
  rw [hbuild_apply]
  exact (p.1 j).2

end PartitionHelpers

/-! ### 2. Six-Part Partition Existence Theorems -/

section PartitionTheorems

private lemma sixThreeSubset_mem_of_isEmbed {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} (hS : #S = 6)
    {f : Fin 6 → V} (hf : sixThreeHypergraph.IsEmbed (H.induce S) f) :
    univ.image f = S ∧
      ({f 0, f 4, f 5} ∈ H.edges ∧ {f 3, f 4, f 2} ∈ H.edges ∧ {f 3, f 1, f 5} ∈ H.edges) := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have he0 : ({0, 4, 5} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges := by
    rw [sixThreeHypergraph_edges_def]; decide
  have he1 : ({1, 3, 5} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges := by
    rw [sixThreeHypergraph_edges_def]; decide
  have he2 : ({2, 3, 4} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges := by
    rw [sixThreeHypergraph_edges_def]; decide
  rcases mem_induce_edges_iff.mp (hhom.image_mem he0) with ⟨he0H, he0S⟩
  rcases mem_induce_edges_iff.mp (hhom.image_mem he1) with ⟨he1H, he1S⟩
  rcases mem_induce_edges_iff.mp (hhom.image_mem he2) with ⟨he2H, he2S⟩
  have hsub : univ.image f ⊆ S := by
    intro v hv
    rcases mem_image.mp hv with ⟨i, _, rfl⟩
    fin_cases i
    · exact he0S (mem_image_of_mem f (by decide))
    · exact he1S (mem_image_of_mem f (by decide))
    · exact he2S (mem_image_of_mem f (by decide))
    · exact he1S (mem_image_of_mem f (by decide))
    · exact he0S (mem_image_of_mem f (by decide))
    · exact he0S (mem_image_of_mem f (by decide))
  have himg_eq : univ.image f = S := eq_of_subset_of_card_le hsub <| by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hS]
  refine ⟨himg_eq, ?_, ?_, ?_⟩
  · simpa using he0H
  · simp only [image_insert, image_singleton] at he2H
    rwa [insert_comm (f 2), pair_comm (f 2) (f 4)] at he2H
  · simp only [image_insert, image_singleton] at he1H
    rwa [insert_comm] at he1H

private lemma eq_middle_of_endpoints_eq {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {A B M : Finset V}
    (hAB : Disjoint A B) (hAM : Disjoint A M) (hBM : Disjoint B M)
    {a b m₁ m₂ : V} (ha : a ∈ A) (hb : b ∈ B) (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (he₁ : {a, m₁, b} ∈ H.edges) (he₂ : {a, m₂, b} ∈ H.edges) : m₁ = m₂ := by
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
  have heq : ({a, m₁, b} : Finset V) = {a, m₂, b} :=
    hH.eq_of_pair_subset he₁ he₂ hab (by simp) (by simp) (by simp) (by simp)
  have hmem : m₁ ∈ ({a, m₂, b} : Finset V) := heq ▸ (by simp)
  have hma : m₁ ≠ a := fun h ↦ Finset.disjoint_left.mp hAM ha (h ▸ hm₁)
  have hmb : m₁ ≠ b := fun h ↦ Finset.disjoint_left.mp hBM hb (h ▸ hm₁)
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hma
  · rfl
  · exact absurd rfl hmb

private lemma factorial_le_pow_mul_factorial_sub {N : ℕ} (hN : 6 ≤ N) :
    N ! ≤ N ^ 6 * (N - 6)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel]
  have h6 : (m + 6)! =
      (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * m ! := by
    simp only [Nat.factorial_succ, mul_assoc]
  rw [h6]
  have h1 : m + 1 ≤ m + 6 := by omega
  have h2 : m + 2 ≤ m + 6 := by omega
  have h3 : m + 3 ≤ m + 6 := by omega
  have h4 : m + 4 ≤ m + 6 := by omega
  have h5 : m + 5 ≤ m + 6 := by omega
  calc (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * m !
      ≤ (m + 6) * (m + 6) * (m + 6) * (m + 6) * (m + 6) * (m + 6) * m ! := by gcongr
    _ = (m + 6) ^ 6 * m ! := by ring

private lemma sixPart_real_scaling {N s k q : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hN6 : 6 ≤ N)
    (hs_pos : 0 < s) (hN_le_7s : N ≤ 7 * s) (hsix : δ₀ * (N : ℝ) ^ 3 ≤ (k : ℝ))
    (hmax_nat : k * (s ^ 6 * (N - 6)!) ≤ N ! * q) :
    (δ₀ / 343) * (s : ℝ) ^ 3 ≤ (q : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hfac_pos : (0 : ℝ) < ((N - 6)! : ℝ) := by exact_mod_cast Nat.factorial_pos (N - 6)
  have hmax_real : (k : ℝ) * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ)) ≤ ((N ! : ℝ) * (q : ℝ)) := by
    exact_mod_cast hmax_nat
  have hfac_real : (N ! : ℝ) ≤ (N : ℝ) ^ 6 * ((N - 6)! : ℝ) := by
    exact_mod_cast factorial_le_pow_mul_factorial_sub hN6
  have hsix_div : (N : ℝ) ^ 3 ≤ (k : ℝ) / δ₀ :=
    (le_div_iff₀ hδ₀).mpr (by rw [mul_comm]; exact hsix)
  have hstep1 : (N : ℝ) ^ 3 * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ)) ≤
      ((N : ℝ) ^ 6 * ((N - 6)! : ℝ) * (q : ℝ)) / δ₀ := by
    have h1 : (N : ℝ) ^ 3 * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ)) ≤
        ((k : ℝ) / δ₀) * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ)) :=
      mul_le_mul_of_nonneg_right hsix_div (by positivity)
    have h2 : (N ! : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ 6 * ((N - 6)! : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hfac_real (Nat.cast_nonneg _)
    calc (N : ℝ) ^ 3 * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ))
        ≤ ((k : ℝ) * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ))) / δ₀ := by rwa [← div_mul_eq_mul_div]
      _ ≤ ((N : ℝ) ^ 6 * ((N - 6)! : ℝ) * (q : ℝ)) / δ₀ :=
          div_le_div_of_nonneg_right (hmax_real.trans h2) hδ₀.le
  have hstep2 : (s : ℝ) ^ 6 ≤ (N : ℝ) ^ 3 * (q : ℝ) / δ₀ := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (N : ℝ) ^ 3 * ((N - 6)! : ℝ))
    calc (s : ℝ) ^ 6 * ((N : ℝ) ^ 3 * ((N - 6)! : ℝ))
        = (N : ℝ) ^ 3 * ((s : ℝ) ^ 6 * ((N - 6)! : ℝ)) := by ring
      _ ≤ ((N : ℝ) ^ 6 * ((N - 6)! : ℝ) * (q : ℝ)) / δ₀ := hstep1
      _ = ((N : ℝ) ^ 3 * (q : ℝ) / δ₀) * ((N : ℝ) ^ 3 * ((N - 6)! : ℝ)) := by ring
  have hN3_le : (N : ℝ) ^ 3 ≤ 343 * (s : ℝ) ^ 3 := by
    have hN_leR : (N : ℝ) ≤ 7 * (s : ℝ) := by exact_mod_cast hN_le_7s
    calc (N : ℝ) ^ 3 ≤ (7 * (s : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_leR 3
      _ = 343 * (s : ℝ) ^ 3 := by ring
  have hstep3 : (s : ℝ) ^ 6 ≤ 343 * (s : ℝ) ^ 3 * (q : ℝ) / δ₀ :=
    hstep2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN3_le (Nat.cast_nonneg _)) hδ₀.le)
  have hdiv : (s : ℝ) ^ 3 / 343 ≤ (q : ℝ) / δ₀ := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 343 * (s : ℝ) ^ 3)
    calc ((s : ℝ) ^ 3 / 343) * (343 * (s : ℝ) ^ 3) = (s : ℝ) ^ 6 := by ring
      _ ≤ 343 * (s : ℝ) ^ 3 * (q : ℝ) / δ₀ := hstep3
      _ = ((q : ℝ) / δ₀) * (343 * (s : ℝ) ^ 3) := by ring
  have hmul := (le_div_iff₀ hδ₀).mp hdiv
  calc (δ₀ / 343) * (s : ℝ) ^ 3 = ((s : ℝ) ^ 3 / 343) * δ₀ := by ring
    _ ≤ (q : ℝ) := hmul

/-- **Six-part `(6, 3)`-partition theorem**: for any linear `3`-uniform hypergraph `H` on a finite
vertex type `V` with `30 ≤ |V|` and `δ₀ * |V| ^ 3 ≤ #H.sixThreeSubsets` (`0 < δ₀`), there exist six
pairwise disjoint vertex parts `V' 0, V' 1, V' 2, V'' 0, V'' 1, V'' 2` of equal size
`s := |V| / 6` containing at least `(δ₀ / 343) * s ^ 3` partitioned `(6, 3)`-quadruples
`IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃`. -/
theorem exists_sixPart_many_isSixThreeQuad {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hN : 30 ≤ Fintype.card V)
    (hsix : δ₀ * (Fintype.card V : ℝ) ^ 3 ≤ (#H.sixThreeSubsets : ℝ)) :
    let s := Fintype.card V / 6
    ∃ V' V'' : Fin 3 → Finset V,
      (∀ i, #(V' i) = s) ∧
      (∀ i, #(V'' i) = s) ∧
      (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
      (∀ i j, i ≠ j → Disjoint (V'' i) (V'' j)) ∧
      (∀ i j, Disjoint (V' i) (V'' j)) ∧
      (δ₀ / 343) * (s : ℝ) ^ 3 ≤
        (#((V' 0 ×ˢ V' 2 ×ˢ V'' 0 ×ˢ V'' 2).filter
          fun q ↦ IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2) : ℝ) := by
  classical
  intro s
  let A : Fin 6 → Finset V := baseParts V
  have hAcard : ∀ j, #(A j) = s := fun j ↦ card_baseParts j
  have hAdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂) := fun _ _ h ↦ disjoint_baseParts h
  let V' (σ : Equiv.Perm V) (i : Fin 3) : Finset V := (A ⟨i.1, by omega⟩).map σ.toEmbedding
  let V'' (σ : Equiv.Perm V) (i : Fin 3) : Finset V := (A ⟨i.1 + 3, by omega⟩).map σ.toEmbedding
  have hV'card (σ : Equiv.Perm V) (i : Fin 3) : #(V' σ i) = s := by
    dsimp only [V']; rw [card_map, hAcard]
  have hV''card (σ : Equiv.Perm V) (i : Fin 3) : #(V'' σ i) = s := by
    dsimp only [V'']; rw [card_map, hAcard]
  have hV'disj (σ : Equiv.Perm V) (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (V' σ i) (V' σ j) :=
    (Finset.disjoint_map _).mpr (hAdisj _ _ fun h ↦
      hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hV''disj (σ : Equiv.Perm V) (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (V'' σ i) (V'' σ j) :=
    (Finset.disjoint_map _).mpr (hAdisj _ _ fun h ↦ hij (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)))
  have hV'V''disj (σ : Equiv.Perm V) (i j : Fin 3) : Disjoint (V' σ i) (V'' σ j) :=
    (Finset.disjoint_map _).mpr (hAdisj _ _ fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega)
  have hex_emb : ∀ S ∈ H.sixThreeSubsets,
      ∃ f : Fin 6 → V, sixThreeHypergraph.IsEmbed (H.induce S) f := fun S hS ↦
    embeds_iff.mp (mem_sixThreeSubsets_iff.mp hS).2
  let fS (S : H.sixThreeSubsets) : Fin 6 → V := (hex_emb S.1 S.2).choose
  let goodQuads (σ : Equiv.Perm V) : Finset (V × V × V × V) :=
    (V' σ 0 ×ˢ V' σ 2 ×ˢ V'' σ 0 ×ˢ V'' σ 2).filter
      fun q ↦ IsSixThreeQuad H (V' σ) (V'' σ) q.1 q.2.1 q.2.2.1 q.2.2.2
  let hitSubsets (σ : Equiv.Perm V) : Finset {S : Finset V // S ∈ H.sixThreeSubsets} :=
    H.sixThreeSubsets.attach.filter fun S ↦ ∀ j : Fin 6, fS S j ∈ (A j).map σ.toEmbedding
  have hhit_le (σ : Equiv.Perm V) : #(hitSubsets σ) ≤ #(goodQuads σ) := by
    let mapQ (S : {S : Finset V // S ∈ H.sixThreeSubsets}) : V × V × V × V :=
      (fS S 0, fS S 2, fS S 3, fS S 5)
    refine card_le_card_of_injOn mapQ ?_ ?_
    · intro S hS
      have hcond := (mem_filter.mp hS).2
      have hS6 : #S.1 = 6 := (mem_sixThreeSubsets_iff.mp S.2).1
      have hprop := sixThreeSubset_mem_of_isEmbed hS6 (hex_emb S.1 S.2).choose_spec
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hcond 0, mem_product.mpr ⟨hcond 2,
        mem_product.mpr ⟨hcond 3, hcond 5⟩⟩⟩, ?_⟩
      exact isSixThreeQuad_iff.mpr ⟨hcond 0, hcond 2, hcond 3, hcond 5,
        ⟨fS S 4, hcond 4, hprop.2.1, hprop.2.2.1⟩,
        ⟨fS S 1, hcond 1, hprop.2.2.2⟩⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hcond₁ := (mem_filter.mp hS₁).2
      have hcond₂ := (mem_filter.mp hS₂).2
      simp only [mapQ, Prod.mk.injEq] at hEq
      rcases hEq with ⟨h0, h2, h3, h5⟩
      have hp1 := sixThreeSubset_mem_of_isEmbed (mem_sixThreeSubsets_iff.mp S₁.2).1
        (show sixThreeHypergraph.IsEmbed (H.induce S₁.1) (fS S₁) from
          (hex_emb S₁.1 S₁.2).choose_spec)
      have hp2 := sixThreeSubset_mem_of_isEmbed (mem_sixThreeSubsets_iff.mp S₂.2).1
        (show sixThreeHypergraph.IsEmbed (H.induce S₂.1) (fS S₂) from
          (hex_emb S₂.1 S₂.2).choose_spec)
      have h4 : fS S₁ 4 = fS S₂ 4 :=
        eq_middle_of_endpoints_eq hH (hV'V''disj σ 0 2) (hV'V''disj σ 0 1)
          (hV''disj σ 2 1 (by decide))
          (hcond₁ 0) (hcond₁ 5) (hcond₁ 4) (hcond₂ 4)
          hp1.2.1 (h0 ▸ h5 ▸ hp2.2.1)
      have h1 : fS S₁ 1 = fS S₂ 1 :=
        eq_middle_of_endpoints_eq hH (hV''disj σ 0 2 (by decide))
          (hV'V''disj σ 1 0).symm (hV'V''disj σ 1 2).symm
          (hcond₁ 3) (hcond₁ 5) (hcond₁ 1) (hcond₂ 1)
          hp1.2.2.2 (h3 ▸ h5 ▸ hp2.2.2.2)
      have hfun : fS S₁ = fS S₂ := by ext j; fin_cases j <;> assumption
      exact Subtype.ext (by rw [← hp1.1, ← hp2.1, hfun])
  have hdouble :
      #H.sixThreeSubsets * (s ^ 6 * (Fintype.card V - 6)!) ≤
        ∑ σ : Equiv.Perm V, #(goodQuads σ) := by
    have hsum_hit :
        (∑ σ : Equiv.Perm V, #(hitSubsets σ)) =
          ∑ S ∈ H.sixThreeSubsets.attach,
            #{σ ∈ (univ : Finset (Equiv.Perm V)) |
              ∀ j : Fin 6, fS S j ∈ (A j).map σ.toEmbedding} := by
      simp_rw [hitSubsets, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    have hterm : ∀ S ∈ H.sixThreeSubsets.attach,
        s ^ 6 * (Fintype.card V - 6)! ≤
          #{σ ∈ (univ : Finset (Equiv.Perm V)) |
            ∀ j : Fin 6, fS S j ∈ (A j).map σ.toEmbedding} := by
      intro S _
      have hinj : Function.Injective (fS S) :=
        (isEmbed_iff.mp (hex_emb S.1 S.2).choose_spec).1
      have hbij :
          #{σ ∈ (univ : Finset (Equiv.Perm V)) |
            ∀ j : Fin 6, fS S j ∈ (A j).map σ.toEmbedding} =
          #{τ ∈ (univ : Finset (Equiv.Perm V)) |
            ∀ j : Fin 6, τ (fS S j) ∈ A j} := by
        refine card_bij (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_
        · intro σ hσ
          refine mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩
          rcases mem_map.mp ((mem_filter.mp hσ).2 j) with ⟨x, hx, hxEq⟩
          have : σ⁻¹ (fS S j) = x := by rw [← hxEq]; exact σ.symm_apply_apply x
          rwa [this]
        · intro σ₁ _ σ₂ _ hEq; exact inv_injective hEq
        · intro τ hτ
          refine ⟨τ⁻¹, mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩, inv_inv τ⟩
          refine mem_map.mpr ⟨τ (fS S j), (mem_filter.mp hτ).2 j, ?_⟩
          exact τ.symm_apply_apply _
      rw [hbij]
      exact card_perm_hitting_ge A hAcard hAdisj ⟨fS S, hinj⟩
    calc #H.sixThreeSubsets * (s ^ 6 * (Fintype.card V - 6)!)
        = ∑ _S ∈ H.sixThreeSubsets.attach, s ^ 6 * (Fintype.card V - 6)! := by
            rw [sum_const, card_attach, smul_eq_mul]
      _ ≤ ∑ S ∈ H.sixThreeSubsets.attach,
            #{σ ∈ (univ : Finset (Equiv.Perm V)) |
              ∀ j : Fin 6, fS S j ∈ (A j).map σ.toEmbedding} := sum_le_sum hterm
      _ = ∑ σ : Equiv.Perm V, #(hitSubsets σ) := hsum_hit.symm
      _ ≤ ∑ σ : Equiv.Perm V, #(goodQuads σ) := sum_le_sum fun σ _ ↦ hhit_le σ
  obtain ⟨σ₀, _, hσ₀max⟩ :=
    exists_max_image (univ : Finset (Equiv.Perm V)) (fun σ ↦ #(goodQuads σ)) univ_nonempty
  have hmax_nat :
      #H.sixThreeSubsets * (s ^ 6 * (Fintype.card V - 6)!) ≤
        (Fintype.card V)! * #(goodQuads σ₀) := by
    calc #H.sixThreeSubsets * (s ^ 6 * (Fintype.card V - 6)!)
        ≤ ∑ σ : Equiv.Perm V, #(goodQuads σ) := hdouble
      _ ≤ ∑ _σ : Equiv.Perm V, #(goodQuads σ₀) :=
            sum_le_sum fun σ _ ↦ hσ₀max σ (mem_univ σ)
      _ = (Fintype.card V)! * #(goodQuads σ₀) := by
            rw [sum_const, card_univ, Fintype.card_perm, smul_eq_mul]
  have hstep4 : (δ₀ / 343) * (s : ℝ) ^ 3 ≤ (#(goodQuads σ₀) : ℝ) :=
    sixPart_real_scaling hδ₀ (by omega) (by dsimp only [s]; omega)
      (by dsimp only [s]; omega) hsix hmax_nat
  exact ⟨V' σ₀, V'' σ₀, hV'card σ₀, hV''card σ₀, hV'disj σ₀, hV''disj σ₀, hV'V''disj σ₀, hstep4⟩

/-- **Dense linear six-part `(6, 3)`-partition corollary**: for every `c > 0`, there exist `δ > 0`
and `N₀ ≥ 30` such that every linear `3`-uniform hypergraph on `|V| ≥ N₀` vertices with at least
`c * |V| ^ 2` hyperedges admits six pairwise disjoint vertex parts of equal size `s := |V| / 6`
containing at least `δ * s ^ 3` partitioned `(6, 3)`-quadruples `IsSixThreeQuad`. -/
theorem exists_sixPart_many_isSixThreeQuad_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, 30 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V],
        N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
        c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
        let s := Fintype.card V / 6
        ∃ V' V'' : Fin 3 → Finset V,
          (∀ i, #(V' i) = s) ∧
          (∀ i, #(V'' i) = s) ∧
          (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
          (∀ i j, i ≠ j → Disjoint (V'' i) (V'' j)) ∧
          (∀ i j, Disjoint (V' i) (V'' j)) ∧
          δ * (s : ℝ) ^ 3 ≤
            (#((V' 0 ×ˢ V' 2 ×ˢ V'' 0 ×ˢ V'' 2).filter
              fun q ↦ IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2) : ℝ) := by
  obtain ⟨δ₀, hδ₀, N₀, hsup⟩ := exists_six_three_supersaturation_of_isLinear.{u} hc
  refine ⟨δ₀ / 343, by positivity, max N₀ 30, le_max_right _ _, ?_⟩
  intro V _ _ hN H hH hdens
  exact exists_sixPart_many_isSixThreeQuad hH hδ₀ ((le_max_right N₀ 30).trans hN)
    (hsup ((le_max_left N₀ 30).trans hN) H hH hdens)

end PartitionTheorems

end Papers.arxiv_2305_01193
