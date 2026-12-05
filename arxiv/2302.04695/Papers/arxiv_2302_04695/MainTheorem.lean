/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Multipartite
public import Papers.arxiv_2302_04695.ClaimThree
public import Papers.arxiv_2302_04695.SpectralSwitching

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Main Spectral Extremal Theorem (`spex(n, {K_{k+1}, M_{s+1}}) = λ(G_k(n, s))`)

This module completes Section 3 of Wang, Hou, and Ma (arXiv:2302.04695):
- Case 1 (`a₁ = 1`, `spectral_bound_of_all_singletons`): the barrier `B` has size `s` and `A`
  is independent; for `ℓ ≤ k - 1`, `G` embeds into a complete `k`-partite graph with first
  `k - 1` parts summing to `s`; for `ℓ = k`, switching edges between `A` and `B` onto the
  minimum-Perron-weight missing barrier class embeds into a complete `k`-partite graph with
  first `k - 1` parts summing strictly below `s`.
- Case 2 (`a₁ ≥ 3`, `spectral_bound_of_large_component`): `|A₁| = 2t + 1` and `|B| + t = s`;
  for `ℓ = 0`, `G` embeds into `K_{2s+1} ∪ \overline{K_a}`; for `1 ≤ ℓ ≤ k - 1`, `G` embeds
  into `tildeGraph`; for `ℓ = k`, switching `A` onto the minimum-weight missing class embeds
  into `tildeGraph` with `k - 1` barrier parts, resolved by Claim 3 (`\label{A}`).
- Theorem 1.2 (`\label{main}`, `spex_clique_matching_eq`) for all `k ≥ 2` and `n ≥ 4s² + 9s`,
  including `s = 0`, together with a joint non-vacuity witness (`spex_clique_matching_nonvacuous`).
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix

section PartitionEquivs

private noncomputable def sigmaPartIndex {n : ℕ} {ι : Type*}
    {parts : ι → Finset (Fin n)} (hcov : ∀ v : Fin n, ∃ i : ι, v ∈ parts i)
    (v : Fin n) : ι :=
  (hcov v).choose

private lemma sigmaPartIndex_mem {n : ℕ} {ι : Type*}
    {parts : ι → Finset (Fin n)} (hcov : ∀ v : Fin n, ∃ i : ι, v ∈ parts i)
    (v : Fin n) : v ∈ parts (sigmaPartIndex hcov v) :=
  (hcov v).choose_spec

private lemma sigmaPartIndex_eq_iff {n : ℕ} {ι : Type*}
    {parts : ι → Finset (Fin n)} (hdisj : Pairwise (Function.onFun Disjoint parts))
    (hcov : ∀ v : Fin n, ∃ i : ι, v ∈ parts i) {v : Fin n} {i : ι} :
    sigmaPartIndex hcov v = i ↔ v ∈ parts i := by
  refine ⟨fun h ↦ h ▸ sigmaPartIndex_mem hcov v, fun hv ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) (sigmaPartIndex_mem hcov v) hv

private noncomputable def equivSigmaOfPartition {n : ℕ} {ι : Type*} [Fintype ι]
    (parts : ι → Finset (Fin n)) (hdisj : Pairwise (Function.onFun Disjoint parts))
    (hcov : ∀ v : Fin n, ∃ i : ι, v ∈ parts i) :
    Fin n ≃ Σ i : ι, Fin (parts i).card :=
  let eqi (i : ι) : (parts i : Set (Fin n)) ≃ Fin (parts i).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (parts i))
  let toF (v : Fin n) : Σ i : ι, Fin (parts i).card :=
    let i := sigmaPartIndex hcov v
    ⟨i, eqi i ⟨v, sigmaPartIndex_mem hcov v⟩⟩
  let invF : (Σ i : ι, Fin (parts i).card) → Fin n :=
    fun ⟨i, x⟩ ↦ ((eqi i).symm x).1
  have hleft : Function.LeftInverse invF toF := fun v ↦ by
    dsimp only [invF, toF]
    rw [Equiv.symm_apply_apply]
  have hinj : Function.Injective toF := hleft.injective
  have hunion : Finset.univ.biUnion parts = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov v
  have hsum : ∑ i : ι, (parts i).card = n := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij), hunion, Finset.card_univ,
      Fintype.card_fin]
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ i : ι, Fin (parts i).card) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, hsum]
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)

private lemma equivSigmaOfPartition_fst_eq_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {parts : ι → Finset (Fin n)} (hdisj : Pairwise (Function.onFun Disjoint parts))
    (hcov : ∀ v : Fin n, ∃ i : ι, v ∈ parts i) {v : Fin n} {i : ι} :
    (equivSigmaOfPartition parts hdisj hcov v).1 = i ↔ v ∈ parts i := by
  change sigmaPartIndex hcov v = i ↔ v ∈ parts i
  exact sigmaPartIndex_eq_iff hdisj hcov

private def equivTildeParts {n ℓ' : ℕ}
    (B' : Fin ℓ' → Finset (Fin n)) (Atilde A₁ : Finset (Fin n)) :
    Fin ℓ' ⊕ Fin 2 → Finset (Fin n)
  | .inl r => B' r
  | .inr 0 => Atilde
  | .inr 1 => A₁

private lemma equivTildeParts_disj {n ℓ' : ℕ}
    {B' : Fin ℓ' → Finset (Fin n)} {Atilde A₁ : Finset (Fin n)}
    (hB_disj : Pairwise (Function.onFun Disjoint B'))
    (hB_At : ∀ r, Disjoint (B' r) Atilde) (hB_A₁ : ∀ r, Disjoint (B' r) A₁)
    (hAt_A₁ : Disjoint Atilde A₁) :
    Pairwise (Function.onFun Disjoint (equivTildeParts B' Atilde A₁)) := by
  intro a b hab
  rcases a with ra | ra <;> rcases b with rb | rb
  · exact hB_disj (fun h ↦ hab (congrArg Sum.inl h))
  · fin_cases rb
    · exact hB_At ra
    · exact hB_A₁ ra
  · fin_cases ra
    · exact (hB_At rb).symm
    · exact (hB_A₁ rb).symm
  · fin_cases ra <;> fin_cases rb
    · exact (hab rfl).elim
    · exact hAt_A₁
    · exact hAt_A₁.symm
    · exact (hab rfl).elim

private lemma equivTildeParts_cov {n ℓ' : ℕ}
    {B' : Fin ℓ' → Finset (Fin n)} {Atilde A₁ : Finset (Fin n)}
    (hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁) :
    ∀ v : Fin n, ∃ i : Fin ℓ' ⊕ Fin 2, v ∈ equivTildeParts B' Atilde A₁ i := fun v ↦ by
  rcases hcov v with ⟨r, hr⟩ | hv | hv
  · exact ⟨.inl r, hr⟩
  · exact ⟨.inr 0, hv⟩
  · exact ⟨.inr 1, hv⟩

private noncomputable def equivTildeOfPartition {n ℓ' t' : ℕ}
    (B' : Fin ℓ' → Finset (Fin n)) (Atilde A₁ : Finset (Fin n))
    (hA₁_card : A₁.card = t')
    (hB_disj : Pairwise (Function.onFun Disjoint B'))
    (hB_At : ∀ r, Disjoint (B' r) Atilde) (hB_A₁ : ∀ r, Disjoint (B' r) A₁)
    (hAt_A₁ : Disjoint Atilde A₁)
    (hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁) :
    Fin n ≃ (Σ r : Fin ℓ', Fin (B' r).card) ⊕ (Fin Atilde.card ⊕ Fin t') :=
  let e₁ := equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
    (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov)
  let map₁ : Fin (equivTildeParts B' Atilde A₁ (.inr 1)).card ≃ Fin t' := finCongr hA₁_card
  let toS : (Σ i : Fin ℓ' ⊕ Fin 2, Fin (equivTildeParts B' Atilde A₁ i).card) →
      (Σ r : Fin ℓ', Fin (B' r).card) ⊕ (Fin Atilde.card ⊕ Fin t')
    | ⟨.inl r, x⟩ => .inl ⟨r, x⟩
    | ⟨.inr 0, x⟩ => .inr (.inl x)
    | ⟨.inr 1, x⟩ => .inr (.inr (map₁ x))
  let invS : ((Σ r : Fin ℓ', Fin (B' r).card) ⊕ (Fin Atilde.card ⊕ Fin t')) →
      Σ i : Fin ℓ' ⊕ Fin 2, Fin (equivTildeParts B' Atilde A₁ i).card
    | .inl ⟨r, x⟩ => ⟨.inl r, x⟩
    | .inr (.inl x) => ⟨.inr 0, x⟩
    | .inr (.inr x) => ⟨.inr 1, map₁.symm x⟩
  let e₂ : (Σ i : Fin ℓ' ⊕ Fin 2, Fin (equivTildeParts B' Atilde A₁ i).card) ≃
      (Σ r : Fin ℓ', Fin (B' r).card) ⊕ (Fin Atilde.card ⊕ Fin t') :=
    { toFun := toS
      invFun := invS
      left_inv := fun ⟨i, x⟩ ↦ by
        rcases i with r | ⟨_ | _ | j, hj⟩
        · rfl
        · rfl
        · exact Sigma.ext rfl (heq_of_eq (map₁.symm_apply_apply x))
        · omega
      right_inv := fun s ↦ by
        rcases s with ⟨r, x⟩ | x | x
        · rfl
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr) (map₁.apply_symm_apply x) }
  e₁.trans e₂

private lemma equivTildeOfPartition_B' {n ℓ' t' : ℕ}
    {B' : Fin ℓ' → Finset (Fin n)} {Atilde A₁ : Finset (Fin n)}
    {hA₁_card : A₁.card = t'} {hB_disj : Pairwise (Function.onFun Disjoint B')}
    {hB_At : ∀ r, Disjoint (B' r) Atilde} {hB_A₁ : ∀ r, Disjoint (B' r) A₁}
    {hAt_A₁ : Disjoint Atilde A₁}
    {hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁}
    {v : Fin n} {r : Fin ℓ'} (hv : v ∈ B' r) :
    ∃ x : Fin (B' r).card,
      equivTildeOfPartition B' Atilde A₁ hA₁_card hB_disj hB_At hB_A₁ hAt_A₁ hcov v =
        .inl ⟨r, x⟩ := by
  dsimp only [equivTildeOfPartition, Equiv.trans_apply]
  have hfst :
      (equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v).1 =
        (Sum.inl r : Fin ℓ' ⊕ Fin 2) :=
    (equivSigmaOfPartition_fst_eq_iff _ _).mpr
      (show v ∈ equivTildeParts B' Atilde A₁ (.inl r) from hv)
  rcases hσ :
      equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v with
    ⟨i, y⟩
  rw [hσ] at hfst
  subst hfst
  exact ⟨y, rfl⟩

private lemma equivTildeOfPartition_Atilde {n ℓ' t' : ℕ}
    {B' : Fin ℓ' → Finset (Fin n)} {Atilde A₁ : Finset (Fin n)}
    {hA₁_card : A₁.card = t'} {hB_disj : Pairwise (Function.onFun Disjoint B')}
    {hB_At : ∀ r, Disjoint (B' r) Atilde} {hB_A₁ : ∀ r, Disjoint (B' r) A₁}
    {hAt_A₁ : Disjoint Atilde A₁}
    {hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁}
    {v : Fin n} (hv : v ∈ Atilde) :
    ∃ x : Fin Atilde.card,
      equivTildeOfPartition B' Atilde A₁ hA₁_card hB_disj hB_At hB_A₁ hAt_A₁ hcov v =
        .inr (.inl x) := by
  dsimp only [equivTildeOfPartition, Equiv.trans_apply]
  have hfst :
      (equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v).1 =
        (Sum.inr 0 : Fin ℓ' ⊕ Fin 2) :=
    (equivSigmaOfPartition_fst_eq_iff _ _).mpr
      (show v ∈ equivTildeParts B' Atilde A₁ (.inr 0) from hv)
  rcases hσ :
      equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v with
    ⟨i, y⟩
  rw [hσ] at hfst
  subst hfst
  exact ⟨y, rfl⟩

private lemma equivTildeOfPartition_A₁ {n ℓ' t' : ℕ}
    {B' : Fin ℓ' → Finset (Fin n)} {Atilde A₁ : Finset (Fin n)}
    {hA₁_card : A₁.card = t'} {hB_disj : Pairwise (Function.onFun Disjoint B')}
    {hB_At : ∀ r, Disjoint (B' r) Atilde} {hB_A₁ : ∀ r, Disjoint (B' r) A₁}
    {hAt_A₁ : Disjoint Atilde A₁}
    {hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁}
    {v : Fin n} (hv : v ∈ A₁) :
    ∃ x : Fin t',
      equivTildeOfPartition B' Atilde A₁ hA₁_card hB_disj hB_At hB_A₁ hAt_A₁ hcov v =
        .inr (.inr x) := by
  dsimp only [equivTildeOfPartition, Equiv.trans_apply]
  have hfst :
      (equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v).1 =
        (Sum.inr 1 : Fin ℓ' ⊕ Fin 2) :=
    (equivSigmaOfPartition_fst_eq_iff _ _).mpr
      (show v ∈ equivTildeParts B' Atilde A₁ (.inr 1) from hv)
  rcases hσ :
      equivSigmaOfPartition (equivTildeParts B' Atilde A₁)
        (equivTildeParts_disj hB_disj hB_At hB_A₁ hAt_A₁) (equivTildeParts_cov hcov) v with
    ⟨i, y⟩
  rw [hσ] at hfst
  subst hfst
  exact ⟨finCongr hA₁_card y, rfl⟩

end PartitionEquivs

section MissPartSwitching

private def switchMissGraph {n k : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (part : Fin k → Finset (Fin n)) (j₀ : Fin k) : SimpleGraph (Fin n) where
  Adj u v :=
    if u ∈ B ∧ v ∈ B then G.Adj u v
    else if u ∉ B ∧ v ∉ B then G.Adj u v
    else if u ∈ B then u ∉ part j₀
    else v ∉ part j₀
  symm := ⟨fun u v h ↦ by
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · simp only [hu, hv, and_self, ↓reduceIte] at h ⊢; exact h.symm
    · simp only [hu, hv, and_false, not_true_eq_false, false_and, ↓reduceIte] at h ⊢; exact h
    · simp only [hu, hv, and_false, not_false_eq_true, false_and, ↓reduceIte] at h ⊢; exact h
    · simp only [hu, hv, and_self, not_false_eq_true, ↓reduceIte] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u ∈ B
    · simp only [hu, and_self, ↓reduceIte] at h; exact G.loopless.irrefl u h
    · simp only [hu, and_self, ↓reduceIte] at h; exact G.loopless.irrefl u h⟩

private lemma switchMissGraph_adj {n k : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    {part : Fin k → Finset (Fin n)} {j₀ : Fin k} {u v : Fin n} :
    (switchMissGraph G B part j₀).Adj u v ↔
      if u ∈ B ∧ v ∈ B then G.Adj u v
      else if u ∉ B ∧ v ∉ B then G.Adj u v
      else if u ∈ B then u ∉ part j₀
      else v ∉ part j₀ :=
  Iff.rfl

private lemma exists_switchMissGraph_adjSpectralRadius_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n))
    (part : Fin k → Finset (Fin n)) (hunion : Finset.univ.biUnion part = B)
    (hmiss : ∀ v ∉ B, ∃ j : Fin k, ∀ w ∈ part j, ¬ G.Adj v w) :
    ∃ j₀ : Fin k,
      let G' := switchMissGraph G B part j₀
      let := Classical.decRel G'.Adj
      G.adjSpectralRadius ≤ G'.adjSpectralRadius := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨x, hx_nn, hxx, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := by
    intro hzero
    subst hzero
    simp at hxx
  obtain ⟨j₀, -, hj₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin k)) (fun j ↦ ∑ w ∈ part j, x w) hk_ne
  refine ⟨j₀, ?_⟩
  let G' := switchMissGraph G B part j₀
  let term : Fin n → Fin n → ℝ := fun u v ↦
    ((if G'.Adj u v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) * (x u * x v)
  have hpart_sub : ∀ j : Fin k, part j ⊆ B := fun j w hw ↦ by
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩
  have hquad_eq :
      x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) = ∑ u : Fin n, ∑ v : Fin n, term u v :=
    SimpleGraph.dotProduct_adjMatrix_sub_mulVec G G' x x
  have hterm_BB : ∀ u ∈ B, ∀ v ∈ B, term u v = 0 := fun u hu v hv ↦ by
    simp [term, G', switchMissGraph_adj, hu, hv]
  have hterm_AA : ∀ u ∉ B, ∀ v ∉ B, term u v = 0 := fun u hu v hv ↦ by
    simp [term, G', switchMissGraph_adj, hu, hv]
  have hterm_symm : ∀ u v : Fin n, term u v = term v u := fun u v ↦ by
    simp only [term, G'.adj_comm u v, G.adj_comm u v, mul_comm (x u) (x v)]
  let Aall : Finset (Fin n) := Finset.univ \ B
  have hrow_ge : ∀ u ∈ Aall, 0 ≤ ∑ v ∈ B, term u v := fun u hu ↦ by
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    have hterm_u : ∀ v ∈ B,
        term u v = x u * ((if v ∉ part j₀ then x v else 0) - (if G.Adj u v then x v else 0)) :=
      fun v hv ↦ by
        by_cases hvj : v ∈ part j₀ <;> by_cases huv : G.Adj u v <;>
          simp [term, G', switchMissGraph_adj, huB, hv, hvj, huv]
    rw [Finset.sum_congr rfl hterm_u, ← Finset.mul_sum, Finset.sum_sub_distrib]
    refine mul_nonneg (hx_nn u) (sub_nonneg.mpr ?_)
    obtain ⟨ju, hju⟩ := hmiss u huB
    have hsum_nb : ∑ v ∈ B, (if G.Adj u v then x v else 0) ≤ ∑ v ∈ B \ part ju, x v := by
      have hsub_sdiff : ∀ v ∈ B, (if G.Adj u v then x v else 0) ≤
          (if v ∈ B \ part ju then x v else 0) := fun v hv ↦ by
        by_cases huv : G.Adj u v
        · have hv_not : v ∉ part ju := fun hvj ↦ hju v hvj huv
          have hmem : v ∈ B \ part ju := Finset.mem_sdiff.mpr ⟨hv, hv_not⟩
          simp [huv, hmem]
        · by_cases hmem : v ∈ B \ part ju <;> simp [huv, hmem, hx_nn v]
      calc ∑ v ∈ B, (if G.Adj u v then x v else 0)
          ≤ ∑ v ∈ B, (if v ∈ B \ part ju then x v else 0) :=
            Finset.sum_le_sum fun v hv ↦ hsub_sdiff v hv
        _ = ∑ v ∈ B \ part ju, x v := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
    have hsdiff_j₀ :
        ∑ v ∈ B, (if v ∉ part j₀ then x v else 0) = ∑ v ∈ B \ part j₀, x v := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [Finset.mem_sdiff, Finset.mem_filter]
    have hsum_cmp : ∑ v ∈ B \ part ju, x v ≤ ∑ v ∈ B \ part j₀, x v := by
      have h1 := Finset.sum_sdiff (hpart_sub ju) (f := x)
      have h2 := Finset.sum_sdiff (hpart_sub j₀) (f := x)
      have hmin := hj₀_min ju (Finset.mem_univ ju)
      linarith
    rw [hsdiff_j₀]
    exact le_trans hsum_nb hsum_cmp
  have hsum_split :
      ∑ u : Fin n, ∑ v : Fin n, term u v = 2 * ∑ u ∈ Aall, ∑ v ∈ B, term u v := by
    have hsplit_u : ∀ f : Fin n → ℝ,
        ∑ u : Fin n, f u = ∑ u ∈ B, f u + ∑ u ∈ Aall, f u := fun f ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
    rw [hsplit_u fun u ↦ ∑ v : Fin n, term u v]
    have hB_row : ∑ u ∈ B, ∑ v : Fin n, term u v = ∑ u ∈ B, ∑ v ∈ Aall, term u v := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hsplit_u (term u), Finset.sum_eq_zero (fun v hv ↦ hterm_BB u hu v hv), zero_add]
    have hA_row : ∑ u ∈ Aall, ∑ v : Fin n, term u v = ∑ u ∈ Aall, ∑ v ∈ B, term u v := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hsplit_u (term u), Finset.sum_eq_zero (fun v hv ↦
        hterm_AA u (Finset.mem_sdiff.mp hu).2 v (Finset.mem_sdiff.mp hv).2), add_zero]
    rw [hB_row, hA_row, Finset.sum_comm (s := B) (t := Aall)]
    have hswap : ∑ v ∈ Aall, ∑ u ∈ B, term u v = ∑ u ∈ Aall, ∑ v ∈ B, term u v :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm_symm v u
    rw [hswap]
    ring
  have hnonneg : 0 ≤ x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
    rw [hquad_eq, hsum_split]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg hrow_ge)
  rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul, sub_nonneg]
    at hnonneg
  exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hnonneg

end MissPartSwitching

section MainProof

private lemma mem_Aall_iff_notMem_B {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (hP : OddComponentPartition G B A)
    {v : V} : v ∈ Finset.univ.biUnion A ↔ v ∉ B := by
  refine ⟨fun hv hvB ↦ ?_, fun hvB ↦ ?_⟩
  · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hP.disjoint_B i) hvB hvi
  · obtain ⟨i, hvi⟩ := (hP.cover v).resolve_left hvB
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩

private lemma spectral_bound_of_all_singletons {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (h2s : 2 * s ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree (k + 1)) {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    (hclaim1 : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w)
    (hall1 : ∀ i : Fin m, (A i).card = 1) :
    G.adjSpectralRadius ≤ (extremalGraph k n s).adjSpectralRadius := by
  classical
  let Aall := Finset.univ.biUnion A
  have hBs : B.card = s := by
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp [hall1 i]), add_zero] at hsum
    exact hsum
  have hdisj_BA : Disjoint B Aall :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ hP.disjoint_B i
  have hAall_ind : G.IsIndepSet (Aall : Set (Fin n)) := by
    intro u hu v hv huv hadj
    obtain ⟨iu, -, huiu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    obtain ⟨iv, -, hviv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    by_cases hiu : iu = iv
    · subst hiu
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hall1 iu)
      rw [hw, Finset.mem_singleton] at huiu hviv
      exact huv (huiu.trans hviv.symm)
    · exact hP.no_cross_adj hiu huiu hviv hadj
  obtain ⟨ℓ, part, hℓ_le, hpart_card, hpart_disj, hpart_union, hpart_ind, _, _, hpart_miss⟩ :=
    exists_barrierClasses_of_claim1 hcf B hclaim1
  rcases Nat.lt_or_eq_of_le hℓ_le with hℓ_lt | hℓ_eq
  · have hℓk : ℓ ≤ k - 1 := by omega
    let parts : Fin k → Finset (Fin n) := fun j ↦
      if hj : j.val < ℓ then part ⟨j.val, hj⟩ else if j.val = k - 1 then Aall else ∅
    have hp_disj : Pairwise (Function.onFun Disjoint parts) := by
      intro i j hij
      rw [Function.onFun]
      by_cases hi : i.val < ℓ <;> by_cases hj : j.val < ℓ
      · simp only [parts, hi, hj, ↓reduceDIte]
        exact hpart_disj (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
      · simp only [parts, hi, hj, ↓reduceDIte]
        by_cases hj' : j.val = k - 1
        · simp only [hj', ↓reduceIte]
          exact hdisj_BA.mono_left (hpart_union ▸
            Finset.subset_biUnion_of_mem part (Finset.mem_univ (⟨i.val, hi⟩ : Fin ℓ)))
        · simp [hj']
      · simp only [parts, hi, hj, ↓reduceDIte]
        by_cases hi' : i.val = k - 1
        · simp only [hi', ↓reduceIte]
          exact hdisj_BA.symm.mono_right (hpart_union ▸
            Finset.subset_biUnion_of_mem part (Finset.mem_univ (⟨j.val, hj⟩ : Fin ℓ)))
        · simp [hi']
      · by_cases hi' : i.val = k - 1 <;> by_cases hj' : j.val = k - 1
        · exact (hij (Fin.ext (hi'.trans hj'.symm))).elim
        · simp [parts, hj, hj']
        · simp [parts, hi, hi']
        · simp [parts, hi, hi']
    have hp_cov : ∀ v : Fin n, ∃ j : Fin k, v ∈ parts j := fun v ↦ by
      by_cases hvB : v ∈ B
      · rw [← hpart_union, Finset.mem_biUnion] at hvB
        obtain ⟨r, -, hvr⟩ := hvB
        have hr_lt : r.val < k := lt_of_lt_of_le r.isLt hℓ_le
        refine ⟨⟨r.val, hr_lt⟩, ?_⟩
        simpa [parts, r.isLt] using hvr
      · have hvA : v ∈ Aall := (mem_Aall_iff_notMem_B hP).mpr hvB
        have hnot_lt : ¬ k - 1 < ℓ := by omega
        refine ⟨⟨k - 1, by omega⟩, ?_⟩
        simp [parts, hnot_lt, hvA]
    have hp_ind : ∀ j : Fin k, G.IsIndepSet (parts j : Set (Fin n)) := fun j ↦ by
      by_cases hj : j.val < ℓ
      · simpa [parts, hj] using hpart_ind ⟨j.val, hj⟩
      · by_cases hj' : j.val = k - 1
        · have h1 : parts j = Aall := by
            have hnot : ¬ k - 1 < ℓ := by omega
            simp only [parts, hj', hnot, ↓reduceDIte, ↓reduceIte]
          rw [h1]
          exact hAall_ind
        · intro u hu
          have h1 : parts j = ∅ := by simp only [parts, hj, ↓reduceDIte, hj', ↓reduceIte]
          rw [h1] at hu
          exact (Finset.notMem_empty u (Finset.mem_coe.mp hu)).elim
    let p : Fin k → ℕ := fun j ↦ (parts j).card
    let e := equivSigmaOfPartition parts hp_disj hp_cov
    let K := completeMultipartiteGraphFin p
    let eIso : K.comap e ≃g K := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hle : G ≤ K.comap e := by
      intro u v hadj
      change (e u).1 ≠ (e v).1
      intro hfst
      have hu : u ∈ parts (e u).1 := (equivSigmaOfPartition_fst_eq_iff hp_disj hp_cov).mp rfl
      have hv : v ∈ parts (e u).1 := (equivSigmaOfPartition_fst_eq_iff hp_disj hp_cov).mp hfst.symm
      exact hp_ind (e u).1 hu hv (G.ne_of_adj hadj) hadj
    have hsum_n : ∑ j : Fin k, p j = n := by
      have hunion : Finset.univ.biUnion parts = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hp_cov v
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hp_disj hij), hunion, Finset.card_univ,
        Fintype.card_fin]
    have hsum_s : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < k - 1), p j ≤ s := by
      let S₀ := Finset.univ.filter (fun j : Fin k ↦ j.val < k - 1)
      have hsub_union : S₀.biUnion parts ⊆ B := by
        intro v hv
        obtain ⟨j, hjS, hvj⟩ := Finset.mem_biUnion.mp hv
        have hj_last : j.val ≠ k - 1 := by have := (Finset.mem_filter.mp hjS).2; omega
        by_cases hj : j.val < ℓ
        · simp only [parts, hj, ↓reduceDIte] at hvj
          rw [← hpart_union]
          exact Finset.mem_biUnion.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hvj⟩
        · simp [parts, hj, hj_last] at hvj
      calc ∑ j ∈ S₀, p j = (S₀.biUnion parts).card :=
            (Finset.card_biUnion (fun i _ j _ hij ↦ hp_disj hij)).symm
        _ ≤ B.card := Finset.card_le_card hsub_union
        _ = s := hBs
    let := Classical.decRel (K.comap e).Adj
    have hspec1 : G.adjSpectralRadius ≤ (K.comap e).adjSpectralRadius := adjSpectralRadius_mono hle
    have hspec2 : (K.comap e).adjSpectralRadius = K.adjSpectralRadius := eIso.adjSpectralRadius_eq
    have hspec3 := adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph hk p hsum_n
      hsum_s h2s
    exact le_trans hspec1 (hspec2 ▸ hspec3)
  · subst ℓ
    have hn : 1 ≤ n := by omega
    obtain ⟨j₀, hj₀⟩ := exists_switchMissGraph_adjSpectralRadius_ge (by omega : 1 ≤ k) hn G B
      part hpart_union (hpart_miss rfl)
    let G' := switchMissGraph G B part j₀
    let last : Fin k := ⟨k - 1, by omega⟩
    let σ : Fin k ≃ Fin k := Equiv.swap j₀ last
    let parts : Fin k → Finset (Fin n) := fun m ↦
      if m.val < k - 1 then part (σ m) else part j₀ ∪ Aall
    have hlast_not : ¬ last.val < k - 1 := by simp [last]
    have hp_disj : Pairwise (Function.onFun Disjoint parts) := by
      intro i j hij
      rw [Function.onFun]
      by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
      · simp only [parts, hi, hj, ↓reduceIte]
        exact hpart_disj (fun h ↦ hij (σ.injective h))
      · have hj_eq : j = last := Fin.ext (by omega)
        have hne_j₀ : σ i ≠ j₀ := fun h ↦ by
          have : i = last := σ.injective (h.trans (Equiv.swap_apply_right j₀ last).symm)
          rw [this] at hi; exact hlast_not hi
        simp only [parts, hi, hj, ↓reduceIte, Finset.disjoint_union_right]
        exact ⟨hpart_disj hne_j₀, hdisj_BA.mono_left (hpart_union ▸
          Finset.subset_biUnion_of_mem part (Finset.mem_univ (σ i)))⟩
      · have hi_eq : i = last := Fin.ext (by omega)
        have hne_j₀ : σ j ≠ j₀ := fun h ↦ by
          have : j = last := σ.injective (h.trans (Equiv.swap_apply_right j₀ last).symm)
          rw [this] at hj; exact hlast_not hj
        simp only [parts, hi, hj, ↓reduceIte, Finset.disjoint_union_left]
        exact ⟨hpart_disj hne_j₀.symm, (hdisj_BA.mono_left (hpart_union ▸
          Finset.subset_biUnion_of_mem part (Finset.mem_univ (σ j)))).symm⟩
      · exfalso
        exact hij (Fin.ext (by omega))
    have hp_cov : ∀ v : Fin n, ∃ m : Fin k, v ∈ parts m := fun v ↦ by
      by_cases hvB : v ∈ B
      · rw [← hpart_union, Finset.mem_biUnion] at hvB
        obtain ⟨r, -, hvr⟩ := hvB
        by_cases hr : r = j₀
        · subst r
          exact ⟨last, by simp [parts, hlast_not, hvr]⟩
        · have hm_ne : σ.symm r ≠ last := fun h ↦
            hr (by have := congrArg σ h; simpa [σ] using this)
          have hm_lt : (σ.symm r).val < k - 1 := by
            have := (σ.symm r).isLt
            have : (σ.symm r).val ≠ last.val := fun h ↦ hm_ne (Fin.ext h)
            simp only [last] at this
            omega
          refine ⟨σ.symm r, ?_⟩
          simp only [parts, hm_lt, ↓reduceIte, Equiv.apply_symm_apply, hvr]
      · have hvA : v ∈ Aall := (mem_Aall_iff_notMem_B hP).mpr hvB
        exact ⟨last, by simp [parts, hlast_not, hvA]⟩
    have hp_ind : ∀ m : Fin k, G'.IsIndepSet (parts m : Set (Fin n)) := by
      intro m u hu v hv huv hadj
      by_cases hm : m.val < k - 1
      · simp only [parts, hm, ↓reduceIte, Finset.mem_coe] at hu hv
        have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨σ m, Finset.mem_univ _, hu⟩
        have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨σ m, Finset.mem_univ _, hv⟩
        simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
        exact hpart_ind (σ m) hu hv huv hadj
      · simp only [parts, hm, ↓reduceIte, Finset.mem_coe, Finset.mem_union] at hu hv
        rcases hu with huJ | huA <;> rcases hv with hvJ | hvA
        · have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, huJ⟩
          have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hvJ⟩
          simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
          exact hpart_ind j₀ huJ hvJ huv hadj
        · have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, huJ⟩
          have hvB : v ∉ B := (mem_Aall_iff_notMem_B hP).mp hvA
          simp [G', switchMissGraph_adj, huB, hvB, huJ] at hadj
        · have huB : u ∉ B := (mem_Aall_iff_notMem_B hP).mp huA
          have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hvJ⟩
          simp [G', switchMissGraph_adj, huB, hvB, hvJ] at hadj
        · have huB : u ∉ B := (mem_Aall_iff_notMem_B hP).mp huA
          have hvB : v ∉ B := (mem_Aall_iff_notMem_B hP).mp hvA
          simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
          exact hAall_ind huA hvA huv hadj
    let p : Fin k → ℕ := fun m ↦ (parts m).card
    let e := equivSigmaOfPartition parts hp_disj hp_cov
    let K := completeMultipartiteGraphFin p
    let eIso : K.comap e ≃g K := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hle : G' ≤ K.comap e := by
      intro u v hadj
      change (e u).1 ≠ (e v).1
      intro hfst
      have hu : u ∈ parts (e u).1 := (equivSigmaOfPartition_fst_eq_iff hp_disj hp_cov).mp rfl
      have hv : v ∈ parts (e u).1 := (equivSigmaOfPartition_fst_eq_iff hp_disj hp_cov).mp hfst.symm
      exact hp_ind (e u).1 hu hv (G'.ne_of_adj hadj) hadj
    have hsum_n : ∑ m : Fin k, p m = n := by
      have hunion : Finset.univ.biUnion parts = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hp_cov v
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hp_disj hij), hunion, Finset.card_univ,
        Fintype.card_fin]
    have hsum_s : ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m < s := by
      let S₀ := Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1)
      have hS₀_erase : S₀ = Finset.univ.erase last := by
        ext m
        have hm : m.val < k := m.isLt
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, last]
        exact ⟨fun h ↦ ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega,
            trivial⟩,
          fun ⟨hne, _⟩ ↦ by have : m.val ≠ k - 1 := fun hval ↦ hne (Fin.ext hval); omega⟩
      have hsum_eq : ∑ m ∈ S₀, p m = ∑ m ∈ Finset.univ.erase last, (part (σ m)).card := by
        rw [hS₀_erase]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' : m.val < k - 1 := by rw [← hS₀_erase] at hm; exact (Finset.mem_filter.mp hm).2
        simp [p, parts, hm']
      have htotal : (part j₀).card + ∑ m ∈ Finset.univ.erase last, (part (σ m)).card = B.card := by
        have h1 := Finset.add_sum_erase Finset.univ (fun m : Fin k ↦ (part (σ m)).card)
          (Finset.mem_univ last)
        have hlast_eq : σ last = j₀ := Equiv.swap_apply_right j₀ last
        have h2 : ∑ m : Fin k, (part (σ m)).card = ∑ r : Fin k, (part r).card :=
          Equiv.sum_comp σ fun r ↦ (part r).card
        have h3 : ∑ r : Fin k, (part r).card = B.card := by
          rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpart_disj hij), hpart_union]
        rw [hlast_eq, h2, h3] at h1
        exact h1
      have hj₀_pos : 1 ≤ (part j₀).card := hpart_card j₀
      change ∑ m ∈ S₀, p m < s
      rw [hsum_eq]
      omega
    let := Classical.decRel G'.Adj
    let := Classical.decRel (K.comap e).Adj
    have hspec1 : G'.adjSpectralRadius ≤ (K.comap e).adjSpectralRadius := adjSpectralRadius_mono hle
    have hspec2 : (K.comap e).adjSpectralRadius = K.adjSpectralRadius := eIso.adjSpectralRadius_eq
    have hspec3 := adjSpectralRadius_completeMultipartiteGraphFin_lt_extremalGraph hk p hsum_n
      hsum_s h2s
    exact le_trans hj₀ (le_trans hspec1 (hspec2 ▸ hspec3.le))

private lemma tildeGraph_embed_bound {n k s ℓ' t : ℕ} (hℓ₁ : 1 ≤ ℓ') (hℓ₂ : ℓ' ≤ k - 1)
    (hk : 2 ≤ k) (ht : 1 ≤ t) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (B' : Fin ℓ' → Finset (Fin n)) (Atilde A₁ : Finset (Fin n))
    (hA₁_card : A₁.card = 2 * t + 1)
    (hB_card : ∀ r, 1 ≤ (B' r).card)
    (hB_disj : Pairwise (Function.onFun Disjoint B'))
    (hB_At : ∀ r, Disjoint (B' r) Atilde) (hB_A₁ : ∀ r, Disjoint (B' r) A₁)
    (hAt_A₁ : Disjoint Atilde A₁)
    (hcov : ∀ v : Fin n, (∃ r : Fin ℓ', v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A₁)
    (hB_ind : ∀ r, H.IsIndepSet (B' r : Set (Fin n)))
    (hAt_ind : H.IsIndepSet (Atilde : Set (Fin n)))
    (hno_At_A₁ : ∀ u ∈ Atilde, ∀ v ∈ A₁, ¬ H.Adj u v)
    (hs_sum : ∑ r : Fin ℓ', (B' r).card + t ≤ s)
    (ha_lo : 4 * s ^ 2 + 6 * s - 1 ≤ Atilde.card)
    (hn_sum : ∑ r : Fin ℓ', (B' r).card + Atilde.card + (2 * t + 1) = n) :
    H.adjSpectralRadius < (extremalGraph k n s).adjSpectralRadius := by
  classical
  let b' : Fin ℓ' → ℕ := fun r ↦ (B' r).card
  let a : ℕ := Atilde.card
  let e := equivTildeOfPartition B' Atilde A₁ hA₁_card hB_disj hB_At hB_A₁ hAt_A₁ hcov
  let T := tildeGraph b' a (2 * t + 1)
  let eIso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hle : H ≤ T.comap e := by
    intro u v hadj
    have huv : u ≠ v := H.ne_of_adj hadj
    change T.Adj (e u) (e v)
    rcases hcov u with ⟨ru, hru⟩ | huAt | huA₁ <;>
      rcases hcov v with ⟨rv, hrv⟩ | hvAt | hvA₁
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_B' hru
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_B' hrv
      rw [hxu, hxv, tildeGraph_adj]
      rintro rfl
      exact hB_ind ru hru hrv huv hadj
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_B' hru
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_Atilde hvAt
      rw [hxu, hxv, tildeGraph_adj]; trivial
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_B' hru
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_A₁ hvA₁
      rw [hxu, hxv, tildeGraph_adj]; trivial
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_Atilde huAt
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_B' hrv
      rw [hxu, hxv, tildeGraph_adj]; trivial
    · exact absurd hadj (hAt_ind huAt hvAt huv)
    · exact absurd hadj (hno_At_A₁ u huAt v hvA₁)
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_A₁ huA₁
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_B' hrv
      rw [hxu, hxv, tildeGraph_adj]; trivial
    · exact absurd hadj.symm (hno_At_A₁ v hvAt u huA₁)
    · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_A₁ huA₁
      obtain ⟨xv, hxv⟩ := equivTildeOfPartition_A₁ hvA₁
      rw [hxu, hxv, tildeGraph_adj]
      intro heq
      apply huv
      apply e.injective
      rw [hxu, hxv, heq]
  let := Classical.decRel (T.comap e).Adj
  have h1 : H.adjSpectralRadius ≤ (T.comap e).adjSpectralRadius := adjSpectralRadius_mono hle
  have h2 : (T.comap e).adjSpectralRadius = T.adjSpectralRadius := eIso.adjSpectralRadius_eq
  have h3 := tildeGraph_adjSpectralRadius_lt_extremalGraph hk ht hℓ₁ hℓ₂ b' hB_card hs_sum ha_lo
    hn_sum
  exact lt_of_le_of_lt (h2 ▸ h1) h3

private lemma spectral_bound_of_large_component {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : 4 * s ^ 2 + 9 * s ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree (k + 1)) {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    (hclaim1 : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w)
    (hclaim2 : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → (A i₁).card = 1 ∨ (A i₂).card = 1)
    {i₁ : Fin m} (hi₁ : 3 ≤ (A i₁).card) :
    G.adjSpectralRadius < (extremalGraph k n s).adjSpectralRadius := by
  classical
  let t : ℕ := ((A i₁).card - 1) / 2
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have ha₁_eq : (A i₁).card = 2 * t + 1 := by
    obtain ⟨q, _⟩ := hP.odd_card i₁
    dsimp only [t]; omega
  have hother1 : ∀ j : Fin m, j ≠ i₁ → (A j).card = 1 := fun j hj ↦
    (hclaim2 i₁ j hj.symm).resolve_left (by omega)
  have htail_zero : ∑ j ∈ Finset.univ.erase i₁, ((A j).card - 1) / 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hother1 j (Finset.ne_of_mem_erase hj)]; norm_num
  have hbt : B.card + t = s := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ((A i).card - 1) / 2) (Finset.mem_univ i₁),
      htail_zero, add_zero] at hsum
    exact hsum
  let Aall := Finset.univ.biUnion A
  let Arest := Aall \ A i₁
  have hdisj_BA : Disjoint B Aall :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ hP.disjoint_B i
  have hA₁_sub : A i₁ ⊆ Aall := Finset.subset_biUnion_of_mem A (Finset.mem_univ i₁)
  have hcard_total : B.card + Aall.card = n := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hP.pairwise_disjoint hij)]
    simpa [Fintype.card_fin] using hP.card_add_sum_card
  have hArest_ind : G.IsIndepSet (Arest : Set (Fin n)) := by
    intro u hu v hv huv hadj
    obtain ⟨huA, huN⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)
    obtain ⟨hvA, hvN⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
    obtain ⟨iu, -, huiu⟩ := Finset.mem_biUnion.mp huA
    obtain ⟨iv, -, hviv⟩ := Finset.mem_biUnion.mp hvA
    have hiu_ne : iu ≠ i₁ := fun h ↦ huN (h ▸ huiu)
    by_cases hiu_iv : iu = iv
    · subst hiu_iv
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hother1 iu hiu_ne)
      rw [hw, Finset.mem_singleton] at huiu hviv
      exact huv (huiu.trans hviv.symm)
    · exact hP.no_cross_adj hiu_iv huiu hviv hadj
  have hno_Arest_A₁ : ∀ u ∈ Arest, ∀ v ∈ A i₁, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    obtain ⟨huA, huN⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨iu, -, huiu⟩ := Finset.mem_biUnion.mp huA
    have hiu_ne : iu ≠ i₁ := fun h ↦ huN (h ▸ huiu)
    exact hP.no_cross_adj hiu_ne huiu hv hadj
  obtain ⟨ℓ, part, hℓ_le, hpart_card, hpart_disj, hpart_union, hpart_ind, _, _, hpart_miss⟩ :=
    exists_barrierClasses_of_claim1 hcf B hclaim1
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hB_emp : B = ∅ := by
      ext v
      rw [← hpart_union, Finset.mem_biUnion]
      exact ⟨fun ⟨r, _⟩ ↦ Fin.elim0 r, fun hv ↦ (Finset.notMem_empty v hv).elim⟩
    have hts : t = s := by rw [hB_emp, Finset.card_empty, zero_add] at hbt; exact hbt
    have ha₁_s : (A i₁).card = 2 * s + 1 := by rw [ha₁_eq, hts]
    have hcov0 : ∀ v : Fin n,
        (∃ r : Fin 0, v ∈ (Fin.elim0 : Fin 0 → Finset (Fin n)) r) ∨
          v ∈ Arest ∨ v ∈ A i₁ := by
      intro v
      have hvA : v ∈ Aall := (mem_Aall_iff_notMem_B hP).mpr (hB_emp ▸ Finset.notMem_empty v)
      by_cases hv1 : v ∈ A i₁
      · exact Or.inr (Or.inr hv1)
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hvA, hv1⟩))
    let e₀ := equivTildeOfPartition (Fin.elim0 : Fin 0 → Finset (Fin n)) Arest (A i₁) ha₁_s
      (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r)
      disjoint_sdiff_self_left hcov0
    let eSigma : (Σ r : Fin 0, Fin ((Fin.elim0 : Fin 0 → Finset (Fin n)) r).card) ≃
        (Σ i : Fin 0, Fin ((Fin.elim0 : Fin 0 → ℕ) i)) :=
      { toFun := fun x ↦ Fin.elim0 x.1
        invFun := fun x ↦ Fin.elim0 x.1
        left_inv := fun x ↦ Fin.elim0 x.1
        right_inv := fun x ↦ Fin.elim0 x.1 }
    let e := e₀.trans (Equiv.sumCongr eSigma (Equiv.refl _))
    let T := tildeGraph (Fin.elim0 : Fin 0 → ℕ) Arest.card (2 * s + 1)
    let eIso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hle : G ≤ T.comap e := by
      intro u v hadj
      have huv : u ≠ v := G.ne_of_adj hadj
      change T.Adj (e u) (e v)
      rcases hcov0 u with ⟨r, _⟩ | huR | hu1
      · exact Fin.elim0 r
      · rcases hcov0 v with ⟨r, _⟩ | hvR | hv1
        · exact Fin.elim0 r
        · exact absurd hadj (hArest_ind huR hvR huv)
        · exact absurd hadj (hno_Arest_A₁ u huR v hv1)
      · rcases hcov0 v with ⟨r, _⟩ | hvR | hv1
        · exact Fin.elim0 r
        · exact absurd hadj.symm (hno_Arest_A₁ v hvR u hu1)
        · obtain ⟨xu, hxu⟩ := equivTildeOfPartition_A₁
            (B' := (Fin.elim0 : Fin 0 → Finset (Fin n))) (Atilde := Arest)
            (hA₁_card := ha₁_s) (hB_disj := fun r ↦ Fin.elim0 r)
            (hB_At := fun r ↦ Fin.elim0 r) (hB_A₁ := fun r ↦ Fin.elim0 r)
            (hAt_A₁ := disjoint_sdiff_self_left) (hcov := hcov0) hu1
          obtain ⟨xv, hxv⟩ := equivTildeOfPartition_A₁
            (B' := (Fin.elim0 : Fin 0 → Finset (Fin n))) (Atilde := Arest)
            (hA₁_card := ha₁_s) (hB_disj := fun r ↦ Fin.elim0 r)
            (hB_At := fun r ↦ Fin.elim0 r) (hB_A₁ := fun r ↦ Fin.elim0 r)
            (hAt_A₁ := disjoint_sdiff_self_left) (hcov := hcov0) hv1
          have hxu' : e u = .inr (.inr xu) := by
            dsimp only [e, e₀, Equiv.trans_apply]; rw [hxu]; rfl
          have hxv' : e v = .inr (.inr xv) := by
            dsimp only [e, e₀, Equiv.trans_apply]; rw [hxv]; rfl
          rw [hxu', hxv', tildeGraph_adj]
          intro heq
          exact huv (e.injective (hxu'.trans (heq ▸ hxv'.symm)))
    let := Classical.decRel (T.comap e).Adj
    have h1 : G.adjSpectralRadius ≤ (T.comap e).adjSpectralRadius := adjSpectralRadius_mono hle
    have h2 : (T.comap e).adjSpectralRadius = T.adjSpectralRadius := eIso.adjSpectralRadius_eq
    have h3 := tildeGraph_empty_adjSpectralRadius_lt_extremalGraph
      (a := Arest.card) hk hs hn Fin.elim0
    exact lt_of_le_of_lt (h2 ▸ h1) h3
  · have hℓ₁ : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    rcases Nat.lt_or_eq_of_le hℓ_le with hℓ_lt | hℓ_eq
    · have hℓ₂ : ℓ ≤ k - 1 := by omega
      have hcov : ∀ v : Fin n, (∃ r : Fin ℓ, v ∈ part r) ∨ v ∈ Arest ∨ v ∈ A i₁ := fun v ↦ by
        by_cases hvB : v ∈ B
        · rw [← hpart_union, Finset.mem_biUnion] at hvB
          obtain ⟨r, -, hvr⟩ := hvB
          exact Or.inl ⟨r, hvr⟩
        · have hvA : v ∈ Aall := (mem_Aall_iff_notMem_B hP).mpr hvB
          by_cases hv1 : v ∈ A i₁
          · exact Or.inr (Or.inr hv1)
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hvA, hv1⟩))
      have hB_part_sum : ∑ r : Fin ℓ, (part r).card = B.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpart_disj hij), hpart_union]
      have hArest_card : Arest.card = Aall.card - (2 * t + 1) := by
        rw [Finset.card_sdiff_of_subset hA₁_sub, ha₁_eq]
      have hA₁_le_Aall : 2 * t + 1 ≤ Aall.card := ha₁_eq ▸ Finset.card_le_card hA₁_sub
      have ha_lo : 4 * s ^ 2 + 6 * s - 1 ≤ Arest.card := by
        have ht_le : t ≤ s := by omega
        omega
      have hn_sum : ∑ r : Fin ℓ, (part r).card + Arest.card + (2 * t + 1) = n := by omega
      exact tildeGraph_embed_bound hℓ₁ hℓ₂ hk ht G part Arest (A i₁) ha₁_eq hpart_card
        hpart_disj (fun r ↦ (hdisj_BA.mono (hpart_union ▸
          Finset.subset_biUnion_of_mem part (Finset.mem_univ r)) Finset.sdiff_subset))
        (fun r ↦ hdisj_BA.mono (hpart_union ▸
          Finset.subset_biUnion_of_mem part (Finset.mem_univ r)) hA₁_sub)
        disjoint_sdiff_self_left hcov hpart_ind hArest_ind hno_Arest_A₁
        (by rw [hB_part_sum]; exact hbt.le) ha_lo hn_sum
    · subst ℓ
      obtain ⟨j₀, hj₀⟩ := exists_switchMissGraph_adjSpectralRadius_ge (by omega : 1 ≤ k)
        (by omega : 1 ≤ n) G B part hpart_union (hpart_miss rfl)
      let G' := switchMissGraph G B part j₀
      let last : Fin k := ⟨k - 1, by omega⟩
      let σ : Fin k ≃ Fin k := Equiv.swap j₀ last
      let B' : Fin (k - 1) → Finset (Fin n) := fun r ↦ part (σ ⟨r.val, by omega⟩)
      let Atilde : Finset (Fin n) := part j₀ ∪ Arest
      have hB_At : ∀ r : Fin (k - 1), Disjoint (B' r) Atilde := fun r ↦ by
        have hr_ne : σ ⟨r.val, by omega⟩ ≠ j₀ := fun h ↦ by
          have := σ.injective (h.trans (Equiv.swap_apply_right j₀ last).symm)
          have hval := congrArg Fin.val this
          simp only [last] at hval
          omega
        refine Finset.disjoint_union_right.mpr ⟨hpart_disj hr_ne, ?_⟩
        exact hdisj_BA.mono (hpart_union ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ _))
          Finset.sdiff_subset
      have hB_A₁ : ∀ r : Fin (k - 1), Disjoint (B' r) (A i₁) := fun r ↦
        hdisj_BA.mono (hpart_union ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ _)) hA₁_sub
      have hAt_A₁ : Disjoint Atilde (A i₁) := Finset.disjoint_union_left.mpr
        ⟨hdisj_BA.mono (hpart_union ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ j₀))
          hA₁_sub, disjoint_sdiff_self_left⟩
      have hB_disj : Pairwise (Function.onFun Disjoint B') := fun r₁ r₂ hr ↦
        hpart_disj (fun h ↦ hr (Fin.ext (Fin.mk.inj (σ.injective h))))
      have hcov : ∀ v : Fin n, (∃ r : Fin (k - 1), v ∈ B' r) ∨ v ∈ Atilde ∨ v ∈ A i₁ := fun v ↦ by
        by_cases hvB : v ∈ B
        · rw [← hpart_union, Finset.mem_biUnion] at hvB
          obtain ⟨j, -, hvj⟩ := hvB
          by_cases hj : j = j₀
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (hj ▸ hvj)))
          · have hm_ne : σ.symm j ≠ last := fun h ↦
              hj (by have := congrArg σ h; simpa [σ] using this)
            have hm_lt : (σ.symm j).val < k - 1 := by
              have := (σ.symm j).isLt
              have hval : (σ.symm j).val ≠ last.val := fun h ↦ hm_ne (Fin.ext h)
              simp only [last] at hval
              omega
            refine Or.inl ⟨⟨(σ.symm j).val, hm_lt⟩, ?_⟩
            change v ∈ part (σ (σ.symm j))
            rw [Equiv.apply_symm_apply]
            exact hvj
        · have hvA : v ∈ Aall := (mem_Aall_iff_notMem_B hP).mpr hvB
          by_cases hv1 : v ∈ A i₁
          · exact Or.inr (Or.inr hv1)
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvA, hv1⟩)))
      have hB'_ind : ∀ r : Fin (k - 1), G'.IsIndepSet (B' r : Set (Fin n)) := by
        intro r u hu v hv huv hadj
        have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hu⟩
        have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hv⟩
        simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
        exact hpart_ind _ hu hv huv hadj
      have hAt_ind : G'.IsIndepSet (Atilde : Set (Fin n)) := by
        intro u hu v hv huv hadj
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huJ | huR <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvJ | hvR
        · have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, huJ⟩
          have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hvJ⟩
          simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
          exact hpart_ind j₀ huJ hvJ huv hadj
        · have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, huJ⟩
          have hvB : v ∉ B := (mem_Aall_iff_notMem_B hP).mp (Finset.mem_sdiff.mp hvR).1
          simp [G', switchMissGraph_adj, huB, hvB, huJ] at hadj
        · have huB : u ∉ B := (mem_Aall_iff_notMem_B hP).mp (Finset.mem_sdiff.mp huR).1
          have hvB : v ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hvJ⟩
          simp [G', switchMissGraph_adj, huB, hvB, hvJ] at hadj
        · have huB : u ∉ B := (mem_Aall_iff_notMem_B hP).mp (Finset.mem_sdiff.mp huR).1
          have hvB : v ∉ B := (mem_Aall_iff_notMem_B hP).mp (Finset.mem_sdiff.mp hvR).1
          simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
          exact hArest_ind huR hvR huv hadj
      have hno_At_A₁ : ∀ u ∈ Atilde, ∀ v ∈ A i₁, ¬ G'.Adj u v := fun u hu v hv hadj ↦ by
        have hvB : v ∉ B := (mem_Aall_iff_notMem_B hP).mp (hA₁_sub hv)
        rcases Finset.mem_union.mp hu with huJ | huR
        · have huB : u ∈ B := hpart_union ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, huJ⟩
          simp [G', switchMissGraph_adj, huB, hvB, huJ] at hadj
        · have huB : u ∉ B := (mem_Aall_iff_notMem_B hP).mp (Finset.mem_sdiff.mp huR).1
          simp only [G', switchMissGraph_adj, huB, hvB, and_self, ↓reduceIte] at hadj
          exact hno_Arest_A₁ u huR v hv hadj
      have hB'_sum : ∑ r : Fin (k - 1), (B' r).card + (part j₀).card = B.card := by
        have hsum_er : ∑ r : Fin (k - 1), (B' r).card =
            ∑ m ∈ Finset.univ.erase last, (part (σ m)).card := by
          refine Finset.sum_nbij' (fun r : Fin (k - 1) ↦ (⟨r.val, by omega⟩ : Fin k))
            (fun m : Fin k ↦ if hm : m.val < k - 1 then ⟨m.val, hm⟩ else ⟨0, by omega⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro r _
            refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
            have hval := congrArg Fin.val heq
            dsimp only [last] at hval
            omega
          · intro m _; exact Finset.mem_univ _
          · intro r _; simp
          · intro m hm
            have hne : m ≠ last := Finset.ne_of_mem_erase hm
            have hlt : m.val < k - 1 := by
              have hm_lt := m.isLt
              have hval : m.val ≠ last.val := fun h ↦ hne (Fin.ext h)
              dsimp only [last] at hval
              omega
            simp [hlt]
          · intro r _; rfl
        have h1 := Finset.add_sum_erase Finset.univ (fun m : Fin k ↦ (part (σ m)).card)
          (Finset.mem_univ last)
        have hlast_eq : σ last = j₀ := Equiv.swap_apply_right j₀ last
        have h2 : ∑ m : Fin k, (part (σ m)).card = ∑ j : Fin k, (part j).card :=
          Equiv.sum_comp σ fun j ↦ (part j).card
        have h3 : ∑ j : Fin k, (part j).card = B.card := by
          rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpart_disj hij), hpart_union]
        rw [hlast_eq, h2, h3] at h1
        rw [← hsum_er, add_comm] at h1
        exact h1
      have hAt_card : Atilde.card = (part j₀).card + Arest.card := Finset.card_union_of_disjoint
        (hdisj_BA.mono (hpart_union ▸ Finset.subset_biUnion_of_mem part (Finset.mem_univ j₀))
          Finset.sdiff_subset)
      have hArest_card : Arest.card = Aall.card - (2 * t + 1) := by
        rw [Finset.card_sdiff_of_subset hA₁_sub, ha₁_eq]
      have hA₁_le_Aall : 2 * t + 1 ≤ Aall.card := ha₁_eq ▸ Finset.card_le_card hA₁_sub
      have ha_lo : 4 * s ^ 2 + 6 * s - 1 ≤ Atilde.card := by
        have ht_le : t ≤ s := by omega
        omega
      have hn_sum : ∑ r : Fin (k - 1), (B' r).card + Atilde.card + (2 * t + 1) = n := by omega
      let := Classical.decRel G'.Adj
      have hbound := tildeGraph_embed_bound (by omega : 1 ≤ k - 1) le_rfl hk ht G' B' Atilde
        (A i₁) ha₁_eq (fun r ↦ hpart_card _) hB_disj hB_At hB_A₁ hAt_A₁ hcov hB'_ind hAt_ind
        hno_At_A₁ (by omega : ∑ r : Fin (k - 1), (B' r).card + t ≤ s) ha_lo hn_sum
      exact lt_of_le_of_lt hj₀ hbound

/-- **Theorem 1.2 (`\label{main}`)**: for `2 ≤ k` and `4 * s ^ 2 + 9 * s ≤ n`,
`spex(n, {K_{k+1}, M_{s+1}}) = λ(G_k(n, s))`. -/
theorem spex_clique_matching_eq {n k s : ℕ} (hk : 2 ≤ k) (hn : 4 * s ^ 2 + 9 * s ≤ n) :
    spexCliqueMatching n k s = (extremalGraph k n s).adjSpectralRadius := by
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hex_iso : extremalGraph k n 0 ≃g (⊥ : SimpleGraph (Fin n)) :=
        ⟨Equiv.refl _, by simp [extremalGraph_adj]⟩
      rw [hex_iso.adjSpectralRadius_eq, adjSpectralRadius_bot]
      refine spexCliqueMatching_le (by omega) fun G dG hG ↦ ?_
      have hG_noadj : ∀ u v : Fin n, ¬ G.Adj u v := fun u v huv ↦
        (isMatchingFree_iff.mp (isForbiddenFree_iff.mp hG).2) ⟨{s(u, v)}, ⟨fun e he ↦ by
          rw [Finset.mem_singleton.mp he]
          exact huv, fun e₁ he₁ e₂ he₂ hne ↦ by
          rw [Finset.mem_coe, Finset.mem_singleton] at he₁ he₂
          exact (hne (he₁.trans he₂.symm)).elim⟩, Finset.card_singleton _⟩
      have hG_iso : G ≃g (⊥ : SimpleGraph (Fin n)) :=
        ⟨Equiv.refl _, fun {u v} ↦ by simp [hG_noadj u v]⟩
      rw [hG_iso.adjSpectralRadius_eq, adjSpectralRadius_bot]
    · classical
      have hsn : s ≤ n := by
        have := Nat.one_le_pow 2 s hs
        nlinarith
      have h2s : 2 * s ≤ n := by nlinarith
      obtain ⟨G, B, m, A, hGfree, hGspec, hP, hsum, hclaim1, hclaim2⟩ :=
        exists_optimal_spectral_partition (n := n) hk hsn
      let := Classical.decRel G.Adj
      rw [← hGspec]
      by_cases hbig : ∃ i₁ : Fin m, 3 ≤ (A i₁).card
      · obtain ⟨i₁, hi₁⟩ := hbig
        exact (spectral_bound_of_large_component hk hs hn G (isForbiddenFree_iff.mp hGfree).1
          hP hsum hclaim1 hclaim2 hi₁).le
      · push Not at hbig
        have hall1 : ∀ i : Fin m, (A i).card = 1 := fun i ↦ by
          have hlt := hbig i
          obtain ⟨q, _⟩ := hP.odd_card i
          omega
        exact spectral_bound_of_all_singletons hk hs h2s G (isForbiddenFree_iff.mp hGfree).1
          hP hsum hclaim1 hall1
  · exact adjSpectralRadius_extremalGraph_le_spexCliqueMatching hk

/-- Joint non-vacuity of the standing hypotheses of Theorem 1.2 (`k = 2`, `s = 1`, `n = 13`):
`extremalGraph 2 13 1` is non-empty, `{K_3, M_2}`-free, and attains `spexCliqueMatching 13 2 1`
with strictly positive spectral radius `≥ √12`. -/
theorem spex_clique_matching_nonvacuous :
    2 ≤ (2 : ℕ) ∧ 4 * 1 ^ 2 + 9 * 1 ≤ (13 : ℕ) ∧
      IsForbiddenFree (extremalGraph 2 13 1) 2 1 ∧
      spexCliqueMatching 13 2 1 = (extremalGraph 2 13 1).adjSpectralRadius ∧
      Real.sqrt 12 ≤ (extremalGraph 2 13 1).adjSpectralRadius ∧
      0 < (extremalGraph 2 13 1).adjSpectralRadius := by
  have hfree := extremalGraph_isForbiddenFree (k := 2) (n := 13) (s := 1) (by omega)
  have heq := spex_clique_matching_eq (n := 13) (k := 2) (s := 1) (by omega) (by norm_num)
  have hsqrt : Real.sqrt 12 ≤ (extremalGraph 2 13 1).adjSpectralRadius := by
    have h1 := sqrt_sub_le_adjSpectralRadius_extremalGraph (k := 2) (n := 13) (s := 1)
      (by omega) (by omega) (by omega)
    simpa [show ((13 : ℝ) - 1) = 12 by norm_num] using h1
  have hpos : 0 < (extremalGraph 2 13 1).adjSpectralRadius :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt
  exact ⟨le_rfl, by norm_num, hfree, heq, hsqrt, hpos⟩

end MainProof

end Papers.arxiv_2302_04695
