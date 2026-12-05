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

public import Papers.arxiv_2305_01193.Partition
public import Papers.arxiv_2305_01193.Patterns
public import Papers.arxiv_2305_01193.Witnesses

import PaperLib.Combinatorics.ExtremalGraphTheory.InducedMatching
import Mathlib.Data.Fintype.Perm

/-!
# Solymosi's First Proof of the Wicket Theorem

This module formalizes József Solymosi's first proof that dense linear `3`-uniform hypergraphs
embed a `wicket` (`main.tex`, Section 2.1 and Section 3, Figure
`\label{First}`), without assuming `6 ∣ |V|`:

1. **Two-term Bonferroni permutation averaging**: Starting from
   `exists_sixPart_many_isSixThreeQuad_of_dense` with equal parts
   `V' 0, V' 1, V' 2, V'' 0, V'' 1, V'' 2` of size `s := |V| / 6`, each pair
   `(w₁, w₃) ∈ V'' 0 ×ˢ V'' 2` determines a matching between `V' 0` and `V' 2`. Averaging over a
   random bijection `π₀ : Equiv.Perm (Fin s)` via `#P * (s - 1)! ≤ 2 * #{π | ∃ p ∈ P, π p.1 = p.2}`
   produces an auxiliary bipartite graph `G` on `↥(V'' 0) ⊕ ↥(V'' 2)` with at least
   `(δ₁ / 2) * s ^ 2` edges covered by `s` matchings `M i` (`i : Fin s`).
2. **Induced-matching failure and `(14, 9)` / `(13, 9)` extraction**: Applying
   `SimpleGraph.bipartite_double_union_isInducedMatching_bound` yields an index `i : Fin s` for
   which `M i` is not an induced matching of `G`. The resulting cross-edge supplies three
   `IsSixThreeQuad` configurations realizing either `firstUnavoidable` (`14` vertices, `9` edges)
   or `firstUnavoidableMerged` (`13` vertices, `9` edges, when `I` and `K` coincide), and hence
   either `firstSevenEdge` or `firstSevenEdgeMerged`, and therefore `wicket`.
3. **Asymptotic linear Turán consequence**: Every `c > 0` bounds `linearExtremalNumber wicket n`
   strictly below `c * n ^ 2` for all sufficiently large `n`, proving
   `(linearExtremalNumber wicket n : ℝ) / n ^ 2 → 0` and `ex_L(n, wicket) = o(n ^ 2)`, as well as
   subquadratic growth for `{firstUnavoidable, firstUnavoidableMerged}`, plus joint non-vacuity and
   sharpness witnesses.

## Main declarations

- `Papers.arxiv_2305_01193.exists_firstUnavoidable_or_merged_of_dense`
- `Papers.arxiv_2305_01193.exists_firstSevenEdge_or_merged_of_dense`
- `Papers.arxiv_2305_01193.exists_wicket_of_dense_first`
- `Papers.arxiv_2305_01193.linearExtremalNumber_wicket_lt_of_dense_first`
- `Papers.arxiv_2305_01193.tendsto_linearExtremalNumber_wicket_div_sq_first`
- `Papers.arxiv_2305_01193.isLittleO_linearExtremalNumber_wicket_sq_first`
- `Papers.arxiv_2305_01193.tendsto_linearTuranNumber_firstUnavoidable_div_sq`
- `Papers.arxiv_2305_01193.exists_sumZeroHypergraph_embeds_firstUnavoidable_or_merged`
- `Papers.arxiv_2305_01193.not_embeds_firstUnavoidable_fanoUnion`
- `Papers.arxiv_2305_01193.not_exists_firstUnavoidable_of_dense_without_isLinear`

## Source correspondence

Corresponds to `main.tex`, Section 2, Subsection
2.1 (First Proof), and Section 3, Figure `\label{First}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph
open scoped Nat

namespace Papers.arxiv_2305_01193

/-! ### 1. Two-Term Bonferroni Permutation Averaging -/

section BonferroniPerm

private lemma nat_le_ite_add_choose_two (n : ℕ) :
    n ≤ (if 0 < n then 1 else 0) + n.choose 2 := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.succ_pos, ↓reduceIte]
    omega

private lemma card_subtype_ne_one {s : ℕ} (a : Fin s) :
    Fintype.card {x : Fin s // x ≠ a} = s - 1 := by
  have hsub : {x : Fin s // x ≠ a} ≃ ↥((univ : Finset (Fin s)).erase a) :=
    { toFun := fun x ↦ ⟨x.1, mem_erase.mpr ⟨x.2, mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hsub, Fintype.card_coe, card_erase_of_mem (mem_univ a),
    card_univ, Fintype.card_fin]

private lemma card_subtype_ne_two {s : ℕ} {a₁ a₂ : Fin s} (ha : a₁ ≠ a₂) :
    Fintype.card {x : Fin s // x ≠ a₁ ∧ x ≠ a₂} = s - 2 := by
  have hsub : {x : Fin s // x ≠ a₁ ∧ x ≠ a₂} ≃ ↥(univ \ ({a₁, a₂} : Finset (Fin s))) :=
    { toFun := fun x ↦ ⟨x.1, mem_sdiff.mpr ⟨mem_univ _, by simp [x.2.1, x.2.2]⟩⟩
      invFun := fun x ↦ ⟨x.1, by
        have h := (mem_sdiff.mp x.2).2
        simp only [mem_insert, mem_singleton, not_or] at h
        exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hsub, Fintype.card_coe, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, card_pair ha]

private lemma card_perm_fix_one {s : ℕ} (a b : Fin s) :
    #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ π a = b) = (s - 1)! := by
  let A := {x : Fin s // x ≠ a}
  let B := {y : Fin s // y ≠ b}
  let e : A ≃ B := Fintype.equivOfCardEq (by rw [card_subtype_ne_one a, card_subtype_ne_one b])
  let restrictEquiv (π : Equiv.Perm (Fin s)) (hπ : π a = b) : A ≃ B :=
    { toFun := fun x ↦ ⟨π x.1, fun h ↦ x.2 (π.injective (h.trans hπ.symm))⟩
      invFun := fun y ↦ ⟨π.symm y.1, fun h ↦ y.2 (by
        have h' := congrArg π h
        rwa [π.apply_symm_apply, hπ] at h')⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  have hbij :
      #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ π a = b) =
        #(univ : Finset (Equiv.Perm A)) := by
    refine card_bij
      (fun π hπ ↦ (restrictEquiv π (mem_filter.mp hπ).2).trans e.symm) ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro π₁ h₁ π₂ h₂ hEq
      have hπ₁ : π₁ a = b := (mem_filter.mp h₁).2
      have hπ₂ : π₂ a = b := (mem_filter.mp h₂).2
      refine Equiv.ext fun x ↦ ?_
      by_cases hx : x = a
      · subst hx; exact hπ₁.trans hπ₂.symm
      · exact congrArg (fun z : B ↦ z.1) (e.symm.injective (DFunLike.congr_fun hEq ⟨x, hx⟩))
    · intro ψ _
      let ψ' : A ≃ B := ψ.trans e
      let π : Equiv.Perm (Fin s) :=
        { toFun := fun x ↦ if hx : x = a then b else (ψ' ⟨x, hx⟩).1
          invFun := fun y ↦ if hy : y = b then a else (ψ'.symm ⟨y, hy⟩).1
          left_inv := fun x ↦ by
            by_cases hx : x = a
            · simp [hx]
            · simp [hx, (ψ' ⟨x, hx⟩).2]
          right_inv := fun y ↦ by
            by_cases hy : y = b
            · simp [hy]
            · simp [hy, (ψ'.symm ⟨y, hy⟩).2] }
      have hπa : π a = b := by simp [π]
      refine ⟨π, mem_filter.mpr ⟨mem_univ _, hπa⟩, Equiv.ext fun x ↦ Subtype.ext ?_⟩
      have hx : x.1 ≠ a := x.2
      simp only [Equiv.trans_apply, restrictEquiv, Equiv.coe_fn_mk, π, hx, ↓reduceDIte, ψ']
      change (e.symm (e (ψ x))).1 = (ψ x).1
      rw [e.symm_apply_apply]
  rw [hbij, card_univ, Fintype.card_perm, card_subtype_ne_one a]

private lemma card_perm_fix_two_le {s : ℕ} {a₁ a₂ b₁ b₂ : Fin s} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ π a₁ = b₁ ∧ π a₂ = b₂) ≤ (s - 2)! := by
  let A := {x : Fin s // x ≠ a₁ ∧ x ≠ a₂}
  let B := {y : Fin s // y ≠ b₁ ∧ y ≠ b₂}
  let e : A ≃ B := Fintype.equivOfCardEq (by rw [card_subtype_ne_two ha, card_subtype_ne_two hb])
  let restrictEquiv (π : Equiv.Perm (Fin s)) (h₁ : π a₁ = b₁) (h₂ : π a₂ = b₂) : A ≃ B :=
    { toFun := fun x ↦ ⟨π x.1,
        ⟨fun h ↦ x.2.1 (π.injective (h.trans h₁.symm)),
         fun h ↦ x.2.2 (π.injective (h.trans h₂.symm))⟩⟩
      invFun := fun y ↦ ⟨π.symm y.1,
        ⟨fun h ↦ y.2.1 (by have h' := congrArg π h; rwa [π.apply_symm_apply, h₁] at h'),
         fun h ↦ y.2.2 (by have h' := congrArg π h; rwa [π.apply_symm_apply, h₂] at h')⟩⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  let toSubPerm : Equiv.Perm (Fin s) → Equiv.Perm A := fun π ↦
    if h : π a₁ = b₁ ∧ π a₂ = b₂ then (restrictEquiv π h.1 h.2).trans e.symm else Equiv.refl A
  have hle :
      #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ π a₁ = b₁ ∧ π a₂ = b₂) ≤
        #(univ : Finset (Equiv.Perm A)) := by
    refine card_le_card_of_injOn toSubPerm (fun _ _ ↦ mem_univ _) fun π₁ h₁ π₂ h₂ hEq ↦ ?_
    have hc₁ : π₁ a₁ = b₁ ∧ π₁ a₂ = b₂ := (mem_filter.mp h₁).2
    have hc₂ : π₂ a₁ = b₁ ∧ π₂ a₂ = b₂ := (mem_filter.mp h₂).2
    have hφ₁ : toSubPerm π₁ = (restrictEquiv π₁ hc₁.1 hc₁.2).trans e.symm := by
      dsimp only [toSubPerm]; split_ifs; rfl
    have hφ₂ : toSubPerm π₂ = (restrictEquiv π₂ hc₂.1 hc₂.2).trans e.symm := by
      dsimp only [toSubPerm]; split_ifs; rfl
    rw [hφ₁, hφ₂] at hEq
    refine Equiv.ext fun x ↦ ?_
    by_cases hx₁ : x = a₁
    · subst hx₁; exact hc₁.1.trans hc₂.1.symm
    · by_cases hx₂ : x = a₂
      · subst hx₂; exact hc₁.2.trans hc₂.2.symm
      · exact congrArg (fun z : B ↦ z.1)
          (e.symm.injective (DFunLike.congr_fun hEq ⟨x, hx₁, hx₂⟩))
  simpa [A, card_univ, Fintype.card_perm, card_subtype_ne_two ha] using hle

private lemma card_matching_mul_factorial_le_two_mul_hits {s : ℕ} (hs : 2 ≤ s)
    (P : Finset (Fin s × Fin s))
    (hp1 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 → p₁ = p₂)
    (hp2 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.2 = p₂.2 → p₁ = p₂) :
    #P * (s - 1)! ≤
      2 * #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ ∃ p ∈ P, π p.1 = p.2) := by
  let hits (π : Equiv.Perm (Fin s)) : Finset (Fin s × Fin s) := P.filter fun p ↦ π p.1 = p.2
  have hP_le : #P ≤ s := by
    calc #P = #(P.image Prod.fst) := (card_image_of_injOn fun _ h₁ _ h₂ h ↦
          hp1 _ h₁ _ h₂ h).symm
      _ ≤ #(univ : Finset (Fin s)) := card_le_univ _
      _ = s := by simp
  have hsum1 : (∑ π : Equiv.Perm (Fin s), #(hits π)) = #P * (s - 1)! := by
    have h1 : ∀ π : Equiv.Perm (Fin s),
        #(hits π) = ∑ p ∈ P, if π p.1 = p.2 then 1 else 0 := fun π ↦ by
      dsimp only [hits]
      rw [card_eq_sum_ones, sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    have h2 : ∀ p ∈ P, (∑ π : Equiv.Perm (Fin s), if π p.1 = p.2 then 1 else 0) = (s - 1)! := by
      intro p _
      rw [← sum_filter, ← card_eq_sum_ones]
      exact card_perm_fix_one p.1 p.2
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  have hpoint : ∀ π : Equiv.Perm (Fin s),
      #(hits π) ≤ (if 0 < #(hits π) then 1 else 0) + (#(hits π)).choose 2 :=
    fun π ↦ nat_le_ite_add_choose_two #(hits π)
  have hsum_ind :
      (∑ π : Equiv.Perm (Fin s), if 0 < #(hits π) then 1 else 0) =
        #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ ∃ p ∈ P, π p.1 = p.2) := by
    have hiff : ∀ π : Equiv.Perm (Fin s),
        0 < #(hits π) ↔ ∃ p ∈ P, π p.1 = p.2 := fun π ↦ by
      rw [Finset.card_pos, Finset.Nonempty]
      simp [hits]
    simp_rw [hiff, ← sum_filter, card_eq_sum_ones]
  have hsum_choose :
      (∑ π : Equiv.Perm (Fin s), (#(hits π)).choose 2) ≤ (#P).choose 2 * (s - 2)! := by
    have hpow : ∀ π : Equiv.Perm (Fin s),
        (#(hits π)).choose 2 =
          ∑ S ∈ P.powersetCard 2, if ∀ p ∈ S, π p.1 = p.2 then 1 else 0 := fun π ↦ by
      rw [← card_powersetCard 2 (hits π), card_eq_sum_ones]
      have hsub : (hits π).powersetCard 2 =
          (P.powersetCard 2).filter fun S ↦ ∀ p ∈ S, π p.1 = p.2 := by
        ext S
        simp only [mem_powersetCard, mem_filter, hits, subset_iff]
        exact ⟨fun ⟨hS, h2⟩ ↦ ⟨⟨fun p hp ↦ (hS hp).1, h2⟩, fun p hp ↦ (hS hp).2⟩,
          fun ⟨⟨hSP, h2⟩, hcond⟩ ↦ ⟨fun p hp ↦ ⟨hSP hp, hcond p hp⟩, h2⟩⟩
      rw [hsub, sum_filter]
    simp_rw [hpow]
    rw [sum_comm]
    have hterm : ∀ S ∈ P.powersetCard 2,
        (∑ π : Equiv.Perm (Fin s), if ∀ p ∈ S, π p.1 = p.2 then 1 else 0) ≤ (s - 2)! := by
      intro S hS
      rcases mem_powersetCard.mp hS with ⟨hSP, hS2⟩
      obtain ⟨p₁, p₂, hp_ne, rfl⟩ := card_eq_two.mp hS2
      have hp₁P : p₁ ∈ P := hSP (mem_insert_self _ _)
      have hp₂P : p₂ ∈ P := hSP (mem_insert_of_mem (mem_singleton_self _))
      have ha : p₁.1 ≠ p₂.1 := fun h ↦ hp_ne (hp1 p₁ hp₁P p₂ hp₂P h)
      have hb : p₁.2 ≠ p₂.2 := fun h ↦ hp_ne (hp2 p₁ hp₁P p₂ hp₂P h)
      have hsub_eq :
          (∑ π : Equiv.Perm (Fin s), if ∀ p ∈ ({p₁, p₂} : Finset (Fin s × Fin s)), π p.1 = p.2
            then 1 else 0) =
            #((univ : Finset (Equiv.Perm (Fin s))).filter
              fun π ↦ π p₁.1 = p₁.2 ∧ π p₂.1 = p₂.2) := by
        rw [← sum_filter, ← card_eq_sum_ones]
        congr 1
        ext π
        simp
      rw [hsub_eq]
      exact card_perm_fix_two_le ha hb
    calc (∑ S ∈ P.powersetCard 2, ∑ π : Equiv.Perm (Fin s),
            if ∀ p ∈ S, π p.1 = p.2 then 1 else 0)
        ≤ ∑ _S ∈ P.powersetCard 2, (s - 2)! := sum_le_sum hterm
      _ = (#P).choose 2 * (s - 2)! := by rw [sum_const, card_powersetCard, smul_eq_mul]
  have hbonf :
      #P * (s - 1)! ≤
        #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ ∃ p ∈ P, π p.1 = p.2) +
          (#P).choose 2 * (s - 2)! := by
    calc #P * (s - 1)! = ∑ π : Equiv.Perm (Fin s), #(hits π) := hsum1.symm
      _ ≤ ∑ π : Equiv.Perm (Fin s),
            ((if 0 < #(hits π) then 1 else 0) + (#(hits π)).choose 2) :=
          sum_le_sum fun π _ ↦ hpoint π
      _ = (∑ π : Equiv.Perm (Fin s), if 0 < #(hits π) then 1 else 0) +
            (∑ π : Equiv.Perm (Fin s), (#(hits π)).choose 2) := sum_add_distrib
      _ ≤ #((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ ∃ p ∈ P, π p.1 = p.2) +
            (#P).choose 2 * (s - 2)! := Nat.add_le_add_left hsum_choose _ |>.trans_eq
              (by rw [hsum_ind])
  have h2choose : 2 * (#P).choose 2 = #P * (#P - 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose #P 2
    rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    linarith
  have hfac_step : (s - 1)! = (s - 1) * (s - 2)! := by
    have hs1 : s - 1 = (s - 2) + 1 := by omega
    rw [hs1, Nat.factorial_succ]
  have hsecond_le : 2 * ((#P).choose 2 * (s - 2)!) ≤ #P * (s - 1)! := by
    calc 2 * ((#P).choose 2 * (s - 2)!)
        = (2 * (#P).choose 2) * (s - 2)! := by ring
      _ = #P * (#P - 1) * (s - 2)! := by rw [h2choose]
      _ ≤ #P * (s - 1) * (s - 2)! :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hP_le 1))
      _ = #P * ((s - 1) * (s - 2)!) := by ring
      _ = #P * (s - 1)! := by rw [hfac_step]
  omega

private lemma exists_perm_many_bipartite_pairs {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {V' V'' : Fin 3 → Finset V} {s : ℕ}
    (hs : 2 ≤ s) (hV'card : ∀ i, #(V' i) = s)
    (hV''disj : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V''disj : ∀ i j, Disjoint (V' i) (V'' j)) {δ₁ : ℝ}
    (hquad : δ₁ * (s : ℝ) ^ 3 ≤
      (#((V' 0 ×ˢ V' 2 ×ˢ V'' 0 ×ˢ V'' 2).filter
        fun q ↦ IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2) : ℝ)) :
    ∃ (φ₀ : Fin s ≃ ↥(V' 0)) (φ₂ : Fin s ≃ ↥(V' 2)) (π₀ : Equiv.Perm (Fin s)),
      (δ₁ / 2) * (s : ℝ) ^ 2 ≤
        (#((V'' 0 ×ˢ V'' 2).filter fun w ↦
          ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w.1 w.2) : ℝ) := by
  classical
  let φ₀ : Fin s ≃ ↥(V' 0) := Fintype.equivOfCardEq (by simp [hV'card 0])
  let φ₂ : Fin s ≃ ↥(V' 2) := Fintype.equivOfCardEq (by simp [hV'card 2])
  let Q : Finset (V × V × V × V) :=
    (V' 0 ×ˢ V' 2 ×ˢ V'' 0 ×ˢ V'' 2).filter
      fun q ↦ IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2
  let P (w₁ w₃ : V) : Finset (Fin s × Fin s) :=
    univ.filter fun p ↦ IsSixThreeQuad H V' V'' (φ₀ p.1).1 (φ₂ p.2).1 w₁ w₃
  have hQ_eq : #Q = ∑ w ∈ V'' 0 ×ˢ V'' 2, #(P w.1 w.2) := by
    rw [← card_sigma]
    refine card_bij
      (fun q hq ↦ ⟨(q.2.2.1, q.2.2.2),
        (φ₀.symm ⟨q.1, (mem_product.mp (mem_filter.mp hq).1).1⟩,
         φ₂.symm ⟨q.2.1, (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).2).1⟩)⟩)
      ?_ ?_ ?_
    · intro q hq
      rcases mem_filter.mp hq with ⟨hprod, hquad_q⟩
      have hw : (q.2.2.1, q.2.2.2) ∈ V'' 0 ×ˢ V'' 2 :=
        (mem_product.mp (mem_product.mp hprod).2).2
      refine mem_sigma.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simpa only [Equiv.apply_symm_apply] using hquad_q
    · intro q₁ h₁ q₂ h₂ hEq
      have hw : (q₁.2.2.1, q₁.2.2.2) = (q₂.2.2.1, q₂.2.2.2) :=
        congrArg Sigma.fst hEq
      have hp := Sigma.ext_iff.mp hEq
      have hp' :
          (φ₀.symm ⟨q₁.1, (mem_product.mp (mem_filter.mp h₁).1).1⟩,
           φ₂.symm ⟨q₁.2.1, (mem_product.mp (mem_product.mp (mem_filter.mp h₁).1).2).1⟩) =
          (φ₀.symm ⟨q₂.1, (mem_product.mp (mem_filter.mp h₂).1).1⟩,
           φ₂.symm ⟨q₂.2.1, (mem_product.mp (mem_product.mp (mem_filter.mp h₂).1).2).1⟩) :=
        eq_of_heq hp.2
      have h1 : q₁.1 = q₂.1 :=
        congrArg Subtype.val (φ₀.symm.injective (congrArg Prod.fst hp'))
      have h2 : q₁.2.1 = q₂.2.1 :=
        congrArg Subtype.val (φ₂.symm.injective (congrArg Prod.snd hp'))
      rcases Prod.ext_iff.mp hw with ⟨h3, h4⟩
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    · rintro ⟨⟨w₁, w₃⟩, ⟨i, j⟩⟩ hmem
      rcases mem_sigma.mp hmem with ⟨hw, hp⟩
      have hquad_ij := (mem_filter.mp hp).2
      have hqmem : ((φ₀ i).1, (φ₂ j).1, w₁, w₃) ∈ Q :=
        mem_filter.mpr ⟨mem_product.mpr ⟨(φ₀ i).2, mem_product.mpr ⟨(φ₂ j).2, hw⟩⟩, hquad_ij⟩
      refine ⟨((φ₀ i).1, (φ₂ j).1, w₁, w₃), hqmem, Sigma.ext rfl ?_⟩
      refine heq_of_eq (Prod.ext ?_ ?_)
      · exact (congrArg φ₀.symm (Subtype.eta (φ₀ i) (φ₀ i).2)).trans (φ₀.symm_apply_apply i)
      · exact (congrArg φ₂.symm (Subtype.eta (φ₂ j) (φ₂ j).2)).trans (φ₂.symm_apply_apply j)
  let hitPairs (π : Equiv.Perm (Fin s)) : Finset (V × V) :=
    (V'' 0 ×ˢ V'' 2).filter fun w ↦
      ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2
  have hterm : ∀ w ∈ V'' 0 ×ˢ V'' 2,
      #(P w.1 w.2) * (s - 1)! ≤
        2 * #((univ : Finset (Equiv.Perm (Fin s))).filter
          fun π ↦ ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2) := by
    intro w _
    have hp1 : ∀ p₁ ∈ P w.1 w.2, ∀ p₂ ∈ P w.1 w.2, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ h1
      have hq₁ := (mem_filter.mp hp₁).2
      have hq₂ := (mem_filter.mp hp₂).2
      rw [h1] at hq₁
      have hu₃ := hq₁.eq_second_of_eq hH hV''disj hV'V''disj hq₂
      exact Prod.ext h1 (φ₂.injective (Subtype.ext hu₃))
    have hp2 : ∀ p₁ ∈ P w.1 w.2, ∀ p₂ ∈ P w.1 w.2, p₁.2 = p₂.2 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ h2
      have hq₁ := (mem_filter.mp hp₁).2
      have hq₂ := (mem_filter.mp hp₂).2
      rw [h2] at hq₁
      have hu₁ := hq₁.eq_first_of_eq hH hV''disj hV'V''disj hq₂
      exact Prod.ext (φ₀.injective (Subtype.ext hu₁)) h2
    have hbonf := card_matching_mul_factorial_le_two_mul_hits hs (P w.1 w.2) hp1 hp2
    have heq_filter :
        ((univ : Finset (Equiv.Perm (Fin s))).filter fun π ↦ ∃ p ∈ P w.1 w.2, π p.1 = p.2) =
          (univ : Finset (Equiv.Perm (Fin s))).filter
            fun π ↦ ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2 := by
      ext π
      simp only [mem_filter, mem_univ, true_and, P, Prod.exists]
      exact ⟨fun ⟨i, j, hq, hij⟩ ↦ ⟨i, hij ▸ hq⟩,
        fun ⟨i, hq⟩ ↦ ⟨i, π i, hq, rfl⟩⟩
    rwa [← heq_filter]
  have hsum_ineq : #Q * (s - 1)! ≤ 2 * ∑ π : Equiv.Perm (Fin s), #(hitPairs π) := by
    have hswap :
        (∑ w ∈ V'' 0 ×ˢ V'' 2,
          #((univ : Finset (Equiv.Perm (Fin s))).filter
            fun π ↦ ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2)) =
          ∑ π : Equiv.Perm (Fin s), #(hitPairs π) := by
      dsimp only [hitPairs]
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    calc #Q * (s - 1)!
        = (∑ w ∈ V'' 0 ×ˢ V'' 2, #(P w.1 w.2)) * (s - 1)! := by rw [hQ_eq]
      _ = ∑ w ∈ V'' 0 ×ˢ V'' 2, #(P w.1 w.2) * (s - 1)! := sum_mul _ _ _
      _ ≤ ∑ w ∈ V'' 0 ×ˢ V'' 2,
            2 * #((univ : Finset (Equiv.Perm (Fin s))).filter
              fun π ↦ ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2) :=
          sum_le_sum hterm
      _ = 2 * ∑ w ∈ V'' 0 ×ˢ V'' 2,
            #((univ : Finset (Equiv.Perm (Fin s))).filter
              fun π ↦ ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π i)).1 w.1 w.2) :=
          (mul_sum _ _ _).symm
      _ = 2 * ∑ π : Equiv.Perm (Fin s), #(hitPairs π) := by rw [hswap]
  obtain ⟨π₀, _, hπ₀_max⟩ :=
    exists_max_image (univ : Finset (Equiv.Perm (Fin s))) (fun π ↦ #(hitPairs π)) univ_nonempty
  have hmax_fac : #Q * (s - 1)! ≤ (2 * s * #(hitPairs π₀)) * (s - 1)! := by
    have hs_fac : s ! = s * (s - 1)! := by
      have hs1 : s = (s - 1) + 1 := by omega
      conv_lhs => rw [hs1, Nat.factorial_succ, ← hs1]
    calc #Q * (s - 1)!
        ≤ 2 * ∑ π : Equiv.Perm (Fin s), #(hitPairs π) := hsum_ineq
      _ ≤ 2 * ∑ _π : Equiv.Perm (Fin s), #(hitPairs π₀) :=
          Nat.mul_le_mul_left 2 (sum_le_sum fun π _ ↦ hπ₀_max π (mem_univ π))
      _ = 2 * (s ! * #(hitPairs π₀)) := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      _ = (2 * s * #(hitPairs π₀)) * (s - 1)! := by rw [hs_fac]; ring
  have hQ_le : #Q ≤ 2 * s * #(hitPairs π₀) :=
    Nat.le_of_mul_le_mul_right hmax_fac (Nat.factorial_pos (s - 1))
  have hQ_leR : (#Q : ℝ) ≤ 2 * (s : ℝ) * (#(hitPairs π₀) : ℝ) := by exact_mod_cast hQ_le
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  refine ⟨φ₀, φ₂, π₀, ?_⟩
  nlinarith [hquad, hQ_leR]

end BonferroniPerm

/-! ### 2. Induced-Matching Reduction and `(14, 9)` / `(13, 9)` Extraction -/

section InducedMatchingStep

private lemma third_eq_of_mem_pair_disjoint {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {p q r₁ r₂ : V} {P Q R : Finset V}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hp : p ∈ P) (hq : q ∈ Q) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    (hp₁ : p ∈ e₁) (hq₁ : q ∈ e₁) (hr₁_mem : r₁ ∈ e₁)
    (hp₂ : p ∈ e₂) (hq₂ : q ∈ e₂) (he₂_sub : e₂ ⊆ {p, q, r₂}) : r₁ = r₂ := by
  have hpq : p ≠ q := fun h ↦ Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  have heq : e₁ = e₂ := hH.eq_of_pair_subset he₁ he₂ hpq hp₁ hq₁ hp₂ hq₂
  have hmem : r₁ ∈ ({p, q, r₂} : Finset V) := he₂_sub (heq ▸ hr₁_mem)
  have hrp : r₁ ≠ p := fun h ↦ Finset.disjoint_left.mp hPR hp (h ▸ hr₁)
  have hrq : r₁ ≠ q := fun h ↦ Finset.disjoint_left.mp hQR hq (h ▸ hr₁)
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hrp
  · exact absurd rfl hrq
  · rfl

private lemma inj_of_part {m : ℕ} {V : Type*} {P : Fin 6 → Finset V}
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    {f : Fin m → V} {p : Fin m → Fin 6} (hf : ∀ k, f k ∈ P (p k))
    (hpair : ∀ k₁ k₂, k₁ < k₂ → p k₁ = p k₂ → f k₁ ≠ f k₂) :
    Function.Injective f := by
  intro k₁ k₂ hEq
  by_contra hne
  have hp : p k₁ = p k₂ := by
    by_contra hpne
    exact Finset.disjoint_left.mp (hdisj _ _ hpne) (hf k₁) (hEq ▸ hf k₂)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hpair k₁ k₂ hlt hp hEq
  · exact hne rfl
  · exact hpair k₂ k₁ hgt hp.symm hEq.symm

private lemma triple_swap_outer {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, b, a} := by
  rw [insert_comm a b, pair_comm a c, insert_comm b c]

private lemma firstUnavoidable_or_merged_of_three_quads {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {A A' D D' C E B F : V} (hAA' : A ≠ A') (hDD' : D ≠ D') (hCE : C ≠ E) (hBF : B ≠ F)
    (hq₁ : IsSixThreeQuad H V' V'' A D C B)
    (hq₂ : IsSixThreeQuad H V' V'' A D E F)
    (hq₃ : IsSixThreeQuad H V' V'' A' D' C F) :
    firstUnavoidable.Embeds H ∨ firstUnavoidableMerged.Embeds H := by
  let G₁ := hq₁.w₂
  let G₂ := hq₂.w₂
  let G₃ := hq₃.w₂
  let I₁ := hq₁.u₂
  let K₂ := hq₂.u₂
  let L₃ := hq₃.u₂
  have hI₁L₃ : I₁ ≠ L₃ := fun h ↦ hBF <| by
    have he₂ : ({C, I₁, F} : Finset V) ∈ H.edges := by simpa only [I₁, L₃, h] using hq₃.edge₃_mem
    exact third_eq_of_mem_pair_disjoint hH (hV'V'' 1 0).symm (hV'' 0 2 (by decide)) (hV'V'' 1 2)
      hq₁.2.2.1 hq₁.u₂_mem hq₁.2.2.2.1 hq₃.2.2.2.1 hq₁.edge₃_mem he₂
      (by simp) (by simp) (by simp) (by simp) (by simp [I₁]) (by simp [I₁])
  have hK₂L₃ : K₂ ≠ L₃ := fun h ↦ hCE.symm <| by
    have he₂ : ({C, K₂, F} : Finset V) ∈ H.edges := by simpa only [K₂, L₃, h] using hq₃.edge₃_mem
    exact third_eq_of_mem_pair_disjoint hH (hV'V'' 1 2).symm (hV'' 2 0 (by decide)) (hV'V'' 1 0)
      hq₂.2.2.2.1 hq₂.u₂_mem hq₂.2.2.1 hq₃.2.2.1 hq₂.edge₃_mem he₂
      (by simp) (by simp) (by simp) (by simp) (by simp [K₂]) (triple_swap_outer C _ F).subset
  have hG₁G₂ : G₁ ≠ G₂ := fun h ↦ hBF <| by
    have he₂ : ({A, G₁, F} : Finset V) ∈ H.edges := by simpa only [G₁, G₂, h] using hq₂.edge₁_mem
    exact third_eq_of_mem_pair_disjoint hH (hV'V'' 0 1) (hV'V'' 0 2) (hV'' 1 2 (by decide))
      hq₁.1 hq₁.w₂_mem hq₁.2.2.2.1 hq₂.2.2.2.1 hq₁.edge₁_mem he₂
      (by simp) (by simp) (by simp) (by simp) (by simp [G₁]) (by simp [G₁])
  have hG₁G₃ : G₁ ≠ G₃ := fun h ↦ hDD' <| by
    have he₂ : ({C, G₁, D'} : Finset V) ∈ H.edges :=
      by simpa only [G₁, G₃, h] using hq₃.edge₂_mem
    exact third_eq_of_mem_pair_disjoint hH (hV'' 0 1 (by decide)) (hV'V'' 2 0).symm
      (hV'V'' 2 1).symm hq₁.2.2.1 hq₁.w₂_mem hq₁.2.1 hq₃.2.1 hq₁.edge₂_mem he₂
      (by simp) (by simp) (by simp) (by simp) (by simp [G₁]) (by simp [G₁])
  have hG₂G₃ : G₂ ≠ G₃ := fun h ↦ hAA' <| by
    have he₂ : ({A', G₂, F} : Finset V) ∈ H.edges :=
      by simpa only [G₂, G₃, h] using hq₃.edge₁_mem
    exact third_eq_of_mem_pair_disjoint hH (hV'' 2 1 (by decide)) (hV'V'' 0 2).symm
      (hV'V'' 0 1).symm hq₂.2.2.2.1 hq₂.w₂_mem hq₂.1 hq₃.1 hq₂.edge₁_mem he₂
      (by simp) (by simp) (by simp) (by simp) (by simp [G₂]) (triple_swap_outer A' _ F).subset
  let P : Fin 6 → Finset V := fun k ↦
    if hk : k.1 < 3 then V' ⟨k.1, hk⟩ else V'' ⟨k.1 - 3, by omega⟩
  have hPdisj : ∀ a b : Fin 6, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    by_cases ha : a.1 < 3 <;> by_cases hb : b.1 < 3
    · simp only [P, ha, hb, ↓reduceDIte]
      exact hV' _ _ fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [P, ha, hb, ↓reduceDIte]
      exact hV'V'' _ _
    · simp only [P, ha, hb, ↓reduceDIte]
      exact (hV'V'' _ _).symm
    · simp only [P, ha, hb, ↓reduceDIte]
      exact hV'' _ _ fun h ↦ hab (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
  by_cases hIK : I₁ = K₂
  · refine Or.inr ?_
    let f : Fin 13 → V := ![A, B, C, D, E, F, G₁, G₂, I₁, L₃, A', D', G₃]
    let p : Fin 13 → Fin 6 := ![0, 5, 3, 2, 3, 5, 4, 4, 1, 1, 0, 2, 4]
    have hf_mem : ∀ k : Fin 13, f k ∈ P (p k) := fun k ↦ by
      fin_cases k
      · exact hq₁.1
      · exact hq₁.2.2.2.1
      · exact hq₁.2.2.1
      · exact hq₁.2.1
      · exact hq₂.2.2.1
      · exact hq₂.2.2.2.1
      · exact hq₁.w₂_mem
      · exact hq₂.w₂_mem
      · exact hq₁.u₂_mem
      · exact hq₃.u₂_mem
      · exact hq₃.1
      · exact hq₃.2.1
      · exact hq₃.w₂_mem
    have hinj : Function.Injective f := by
      refine inj_of_part hPdisj hf_mem fun k₁ k₂ hlt hp ↦ ?_
      have hcases :
          (k₁ = 0 ∧ k₂ = 10) ∨ (k₁ = 8 ∧ k₂ = 9) ∨ (k₁ = 3 ∧ k₂ = 11) ∨ (k₁ = 2 ∧ k₂ = 4) ∨
          (k₁ = 6 ∧ k₂ = 7) ∨ (k₁ = 6 ∧ k₂ = 12) ∨ (k₁ = 7 ∧ k₂ = 12) ∨ (k₁ = 1 ∧ k₂ = 5) := by
        revert k₁ k₂; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    exact (isEmbed_firstUnavoidableMerged_of hinj
      hq₃.edge₁_mem
      (triple_swap_outer C G₃ D' ▸ hq₃.edge₂_mem)
      hq₁.edge₁_mem
      (triple_swap_outer C G₁ D ▸ hq₁.edge₂_mem)
      hq₂.edge₁_mem
      (triple_swap_outer E G₂ D ▸ hq₂.edge₂_mem)
      hq₁.edge₃_mem
      hq₃.edge₃_mem
      (by simpa [f, I₁, hIK] using hq₂.edge₃_mem)).embeds
  · refine Or.inl ?_
    let f : Fin 14 → V := ![A, B, C, D, E, F, G₁, G₂, I₁, L₃, K₂, A', D', G₃]
    let p : Fin 14 → Fin 6 := ![0, 5, 3, 2, 3, 5, 4, 4, 1, 1, 1, 0, 2, 4]
    have hf_mem : ∀ k : Fin 14, f k ∈ P (p k) := fun k ↦ by
      fin_cases k
      · exact hq₁.1
      · exact hq₁.2.2.2.1
      · exact hq₁.2.2.1
      · exact hq₁.2.1
      · exact hq₂.2.2.1
      · exact hq₂.2.2.2.1
      · exact hq₁.w₂_mem
      · exact hq₂.w₂_mem
      · exact hq₁.u₂_mem
      · exact hq₃.u₂_mem
      · exact hq₂.u₂_mem
      · exact hq₃.1
      · exact hq₃.2.1
      · exact hq₃.w₂_mem
    have hinj : Function.Injective f := by
      refine inj_of_part hPdisj hf_mem fun k₁ k₂ hlt hp ↦ ?_
      have hcases :
          (k₁ = 0 ∧ k₂ = 11) ∨ (k₁ = 8 ∧ k₂ = 9) ∨ (k₁ = 8 ∧ k₂ = 10) ∨ (k₁ = 9 ∧ k₂ = 10) ∨
          (k₁ = 3 ∧ k₂ = 12) ∨ (k₁ = 2 ∧ k₂ = 4) ∨ (k₁ = 6 ∧ k₂ = 7) ∨ (k₁ = 6 ∧ k₂ = 13) ∨
          (k₁ = 7 ∧ k₂ = 13) ∨ (k₁ = 1 ∧ k₂ = 5) := by
        revert k₁ k₂; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hK₂L₃.symm | assumption
    exact (isEmbed_firstUnavoidable_of hinj
      hq₃.edge₁_mem
      (triple_swap_outer C G₃ D' ▸ hq₃.edge₂_mem)
      hq₁.edge₁_mem
      (triple_swap_outer C G₁ D ▸ hq₁.edge₂_mem)
      hq₂.edge₁_mem
      (triple_swap_outer E G₂ D ▸ hq₂.edge₂_mem)
      hq₁.edge₃_mem
      hq₃.edge₃_mem
      hq₂.edge₃_mem).embeds

private lemma firstUnavoidable_or_merged_of_not_isInducedMatching
    {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} (hH : H.IsLinear)
    {V' V'' : Fin 3 → Finset V} {s : ℕ}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    (φ₀ : Fin s ≃ ↥(V' 0)) (φ₂ : Fin s ≃ ↥(V' 2)) (π₀ : Equiv.Perm (Fin s))
    (G : SimpleGraph (↥(V'' 0) ⊕ ↥(V'' 2)))
    (hG : ∀ w₁ w₃, G.Adj (.inl w₁) (.inr w₃) ↔
      ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w₁.1 w₃.1)
    (hG_no_left : ∀ w₁ w₁', ¬ G.Adj (.inl w₁) (.inl w₁'))
    (hG_no_right : ∀ w₃ w₃', ¬ G.Adj (.inr w₃) (.inr w₃'))
    (M : Fin s → Set (Sym2 (↥(V'' 0) ⊕ ↥(V'' 2))))
    (hM : ∀ k e, e ∈ M k ↔ ∃ (w₁ : ↥(V'' 0)) (w₃ : ↥(V'' 2)),
      e = s(.inl w₁, .inr w₃) ∧
      IsSixThreeQuad H V' V'' (φ₀ k).1 (φ₂ (π₀ k)).1 w₁.1 w₃.1)
    {i : Fin s} (hnot : ¬ G.IsInducedMatching (M i)) :
    firstUnavoidable.Embeds H ∨ firstUnavoidableMerged.Embeds H := by
  have hsub : ∀ e ∈ M i, e ∈ G.edgeSet := by
    intro e he
    rcases (hM i e).mp he with ⟨w₁, w₃, rfl, hq⟩
    exact (hG w₁ w₃).mpr ⟨i, hq⟩
  have hdisj_e : ∀ ⦃e₁⦄, e₁ ∈ M i → ∀ ⦃e₂⦄, e₂ ∈ M i → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v := by
    intro e₁ he₁ e₂ he₂ hne u hu v hv huv
    subst huv
    rcases (hM i e₁).mp he₁ with ⟨w₁, w₃, rfl, hq₁⟩
    rcases (hM i e₂).mp he₂ with ⟨w₁', w₃', rfl, hq₂⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with hEq | hEq
    · have hw₁ : w₁ = w₁' := Sum.inl.inj hEq
      rw [hw₁] at hq₁
      have hw₃ : w₃ = w₃' := Subtype.ext (hq₁.eq_fourth_of_eq hH hV'' hV'V'' hq₂)
      exact hne (by rw [hw₁, hw₃])
    · exact absurd hEq Sum.inl_ne_inr
    · exact absurd hEq Sum.inr_ne_inl
    · have hw₃ : w₃ = w₃' := Sum.inr.inj hEq
      rw [hw₃] at hq₁
      have hw₁ : w₁ = w₁' := Subtype.ext (hq₁.eq_third_of_eq hH hV'' hV'V'' hq₂)
      exact hne (by rw [hw₁, hw₃])
  rw [SimpleGraph.isInducedMatching_iff] at hnot
  push Not at hnot
  obtain ⟨e₁, he₁, e₂, he₂, hne, u, hu, v, hv, hadj_or⟩ := hnot hsub
  have hadj : G.Adj u v := hadj_or (hdisj_e he₁ he₂ hne hu hv)
  rcases (hM i e₁).mp he₁ with ⟨c', b', rfl, hqcb'⟩
  rcases (hM i e₂).mp he₂ with ⟨e', f', rfl, hqef'⟩
  have hcross : ∃ (c e : ↥(V'' 0)) (b f : ↥(V'' 2)),
      s(Sum.inl c, Sum.inr b) ≠ s(Sum.inl e, Sum.inr f) ∧
      IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 c.1 b.1 ∧
      IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 e.1 f.1 ∧
      G.Adj (.inl c) (.inr f) := by
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact False.elim (hG_no_left _ _ hadj)
    · exact ⟨c', e', b', f', hne, hqcb', hqef', hadj⟩
    · exact ⟨e', c', f', b', hne.symm, hqef', hqcb', hadj.symm⟩
    · exact False.elim (hG_no_right _ _ hadj)
  rcases hcross with ⟨c, e, b, f, hne_cb, hq₁, hq₂, hGcf⟩
  have hbf : b ≠ f := fun h ↦ hne_cb (by
    rw [h] at hq₁ ⊢
    have hce := Subtype.ext (hq₁.eq_third_of_eq hH hV'' hV'V'' hq₂)
    rw [hce])
  have hce : c ≠ e := fun h ↦ hbf (by
    rw [h] at hq₁
    exact Subtype.ext (hq₁.eq_fourth_of_eq hH hV'' hV'V'' hq₂))
  obtain ⟨j, hq₃⟩ := (hG c f).mp hGcf
  have hij : i ≠ j := fun h ↦ hbf (by
    rw [← h] at hq₃
    exact Subtype.ext (hq₁.eq_fourth_of_eq hH hV'' hV'V'' hq₃))
  have hAA' : (φ₀ i).1 ≠ (φ₀ j).1 := fun h ↦ hij (φ₀.injective (Subtype.ext h))
  have hDD' : (φ₂ (π₀ i)).1 ≠ (φ₂ (π₀ j)).1 :=
    fun h ↦ hij (π₀.injective (φ₂.injective (Subtype.ext h)))
  exact firstUnavoidable_or_merged_of_three_quads hH hV' hV'' hV'V''
    hAA' hDD' (fun h ↦ hce (Subtype.ext h)) (fun h ↦ hbf (Subtype.ext h)) hq₁ hq₂ hq₃

end InducedMatchingStep

/-! ### 3. Main Theorems (First Proof) -/

section MainTheorems

/-- **First Proof (`(14, 9)` / `(13, 9)` unavoidable configuration)**: for every `c > 0`, there
exists `N₀ : ℕ` such that every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with
`N₀ ≤ |V|` and `c * |V| ^ 2 ≤ #H.edges` embeds either `firstUnavoidable` (`14` vertices, `9` edges)
or `firstUnavoidableMerged` (`13` vertices, `9` edges). -/
theorem exists_firstUnavoidable_or_merged_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      firstUnavoidable.Embeds H ∨ firstUnavoidableMerged.Embeds H := by
  classical
  obtain ⟨δ₁, hδ₁, N₁, hN₁, hpart⟩ := exists_sixPart_many_isSixThreeQuad_of_dense.{u} hc
  obtain ⟨Nₘ, hNₘ⟩ :=
    SimpleGraph.bipartite_double_union_isInducedMatching_bound.{u, 0} (half_pos hδ₁)
  refine ⟨max N₁ (6 * (Nₘ + 1)), fun {V} _ _ hN H hH hdens ↦ ?_⟩
  have hN₁_le : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hNm_le : 6 * (Nₘ + 1) ≤ Fintype.card V := (le_max_right _ _).trans hN
  let s : ℕ := Fintype.card V / 6
  have hs_gt : Nₘ < s := by dsimp only [s]; omega
  have hs_ge5 : 5 ≤ s := by dsimp only [s]; omega
  obtain ⟨V', V'', hV'card, hV''card, hV'disj, hV''disj, hV'V''disj, hquad⟩ :=
    hpart hN₁_le H hH hdens
  obtain ⟨φ₀, φ₂, π₀, hbip_dense⟩ :=
    exists_perm_many_bipartite_pairs hH (by omega : 2 ≤ s) hV'card hV''disj hV'V''disj hquad
  let adjPair (w₁ : ↥(V'' 0)) (w₃ : ↥(V'' 2)) : Prop :=
    ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w₁.1 w₃.1
  let G : SimpleGraph (↥(V'' 0) ⊕ ↥(V'' 2)) :=
    { Adj := fun x y ↦ match x, y with
        | .inl w₁, .inr w₃ => adjPair w₁ w₃
        | .inr w₃, .inl w₁ => adjPair w₁ w₃
        | _, _ => False
      symm := ⟨fun x y h ↦ match x, y, h with
        | .inl _, .inr _, h => h
        | .inr _, .inl _, h => h⟩
      loopless := ⟨fun x h ↦ match x, h with
        | .inl _, h => h
        | .inr _, h => h⟩ }
  have hG_adj : ∀ w₁ w₃, G.Adj (.inl w₁) (.inr w₃) ↔
      ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w₁.1 w₃.1 :=
    fun _ _ ↦ Iff.rfl
  have hG_no_left : ∀ w₁ w₁', ¬ G.Adj (.inl w₁) (.inl w₁') := fun _ _ h ↦ h
  have hG_no_right : ∀ w₃ w₃', ¬ G.Adj (.inr w₃) (.inr w₃') := fun _ _ h ↦ h
  have hGbip : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) ?_⟩
    intro x y hxy
    rcases x with w₁ | w₃ <;> rcases y with w₁' | w₃'
    · exact False.elim (hG_no_left _ _ hxy)
    · simp
    · simp
    · exact False.elim (hG_no_right _ _ hxy)
  have hcardV : Fintype.card (↥(V'' 0) ⊕ ↥(V'' 2)) = 2 * s := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hV''card 0, hV''card 2, two_mul]
  have hcardι : Fintype.card (Fin s) = s := Fintype.card_fin s
  let M (i : Fin s) : Set (Sym2 (↥(V'' 0) ⊕ ↥(V'' 2))) :=
    {e | ∃ (w₁ : ↥(V'' 0)) (w₃ : ↥(V'' 2)),
      e = s(.inl w₁, .inr w₃) ∧
      IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w₁.1 w₃.1}
  have hM_mem : ∀ k e, e ∈ M k ↔ ∃ (w₁ : ↥(V'' 0)) (w₃ : ↥(V'' 2)),
      e = s(.inl w₁, .inr w₃) ∧
      IsSixThreeQuad H V' V'' (φ₀ k).1 (φ₂ (π₀ k)).1 w₁.1 w₃.1 := fun _ _ ↦ Iff.rfl
  have hcov : G.edgeSet ⊆ ⋃ i, M i := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with w₁ | w₃ <;> rcases y with w₁' | w₃'
      · exact False.elim (hG_no_left w₁ w₁' he)
      · obtain ⟨i, hq⟩ := (hG_adj w₁ w₃').mp he
        exact Set.mem_iUnion.mpr ⟨i, w₁, w₃', rfl, hq⟩
      · obtain ⟨i, hq⟩ := (hG_adj w₁' w₃).mp he.symm
        exact Set.mem_iUnion.mpr ⟨i, w₁', w₃, Sym2.eq_swap, hq⟩
      · exact False.elim (hG_no_right w₃ w₃' he)
  have hG_edges_eq :
      #G.edgeFinset = #((V'' 0 ×ˢ V'' 2).filter fun w ↦
        ∃ i : Fin s, IsSixThreeQuad H V' V'' (φ₀ i).1 (φ₂ (π₀ i)).1 w.1 w.2) := by
    refine Eq.symm (card_bij
      (fun w hw ↦ s(.inl ⟨w.1, (mem_product.mp (mem_filter.mp hw).1).1⟩,
        .inr ⟨w.2, (mem_product.mp (mem_filter.mp hw).1).2⟩)) ?_ ?_ ?_)
    · intro w hw
      rw [SimpleGraph.mem_edgeFinset]
      exact (hG_adj _ _).mpr (mem_filter.mp hw).2
    · intro w₁ _ w₂ _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (congrArg Subtype.val (Sum.inl.inj h1))
          (congrArg Subtype.val (Sum.inr.inj h2))
      · exact absurd h1 Sum.inl_ne_inr
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with w₁ | w₃ <;> rcases y with w₁' | w₃'
        · exact False.elim (hG_no_left w₁ w₁' he)
        · exact ⟨(w₁.1, w₃'.1), mem_filter.mpr ⟨mem_product.mpr ⟨w₁.2, w₃'.2⟩,
            (hG_adj w₁ w₃').mp he⟩, rfl⟩
        · exact ⟨(w₁'.1, w₃.1), mem_filter.mpr ⟨mem_product.mpr ⟨w₁'.2, w₃.2⟩,
            (hG_adj w₁' w₃).mp he.symm⟩, Sym2.eq_swap⟩
        · exact False.elim (hG_no_right w₃ w₃' he)
  have hG_dense : (δ₁ / 2) * (s : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
    rw [hG_edges_eq]
    exact hbip_dense
  have hnot_all : ∃ i : Fin s, ¬ G.IsInducedMatching (M i) := by
    by_contra! hall
    have hle := hNₘ G hcardV hcardι hGbip M hcov hall hG_dense
    omega
  obtain ⟨i, hi⟩ := hnot_all
  exact firstUnavoidable_or_merged_of_not_isInducedMatching hH hV'disj hV''disj hV'V''disj
    φ₀ φ₂ π₀ G hG_adj hG_no_left hG_no_right M hM_mem hi

/-- **First Proof (`7`-edge unavoidable configuration)**: for every `c > 0`, there exists `N₀ : ℕ`
such that every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|` and
`c * |V| ^ 2 ≤ #H.edges` embeds either `firstSevenEdge` (`11` vertices, `7` edges) or
`firstSevenEdgeMerged` (`10` vertices, `7` edges). -/
theorem exists_firstSevenEdge_or_merged_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      firstSevenEdge.Embeds H ∨ firstSevenEdgeMerged.Embeds H := by
  obtain ⟨N₀, hN₀⟩ := exists_firstUnavoidable_or_merged_of_dense.{u} hc
  refine ⟨N₀, fun hN H hH hdens ↦ ?_⟩
  rcases hN₀ hN H hH hdens with h | h
  · exact Or.inl (embeds_trans firstSevenEdge_embeds_firstUnavoidable h)
  · exact Or.inr (embeds_trans firstSevenEdgeMerged_embeds_firstUnavoidableMerged h)

/-- **Solymosi's Wicket Theorem (First Proof)**: for every `c > 0`, there exists `N₀ : ℕ` such that
every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|` and
`c * |V| ^ 2 ≤ #H.edges` embeds a `wicket`. -/
theorem exists_wicket_of_dense_first.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      wicket.Embeds H := by
  obtain ⟨N₀, hN₀⟩ := exists_firstSevenEdge_or_merged_of_dense.{u} hc
  refine ⟨N₀, fun hN H hH hdens ↦ ?_⟩
  rcases hN₀ hN H hH hdens with h | h
  · exact embeds_trans wicket_embeds_firstSevenEdge h
  · exact embeds_trans wicket_embeds_firstSevenEdgeMerged h

/-- **Subquadratic linear Turán bound for `wicket` (First Proof)**: for every `c > 0`, there exists
`N₀ : ℕ` such that `linearExtremalNumber wicket n < c * n ^ 2` for all `N₀ ≤ n`. -/
theorem linearExtremalNumber_wicket_lt_of_dense_first {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n → (linearExtremalNumber wicket n : ℝ) < c * (n : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_wicket_of_dense_first.{0} hc
  refine ⟨N₀, fun n hn ↦ ?_⟩
  by_contra! hle
  have hnot_empty : ¬ wicket.Embeds (empty 3 (Fin n)) := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hedge : ({0, 1, 2} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
    have himg := (isHom_iff.mp (isEmbed_iff.mp hf).2) _ hedge
    rw [edges_empty] at himg
    exact notMem_empty _ himg
  obtain ⟨H, hHlin, hHfree, hHcard⟩ :=
    exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty
  have hN_card : N₀ ≤ Fintype.card (Fin n) := by simpa using hn
  have hdens : c * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
    rw [Fintype.card_fin, hHcard]
    exact hle
  exact hHfree (hN₀ hN_card H hHlin hdens)

/-- **Asymptotic sparsity of `wicket`-free linear `3`-uniform hypergraphs (First Proof)**:
`ex_L(n, wicket) / n ^ 2 → 0` as `n → ∞`. -/
theorem tendsto_linearExtremalNumber_wicket_div_sq_first :
    Filter.Tendsto (fun n : ℕ ↦ (linearExtremalNumber wicket n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := linearExtremalNumber_wicket_lt_of_dense_first hε
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hlt := hN₀ ((le_max_left _ _).trans hn)
  have hnonneg : 0 ≤ (linearExtremalNumber wicket n : ℝ) / (n : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hn_pos]
  exact hlt

/-- **Little-`o` sparsity of `wicket`-free linear `3`-uniform hypergraphs (First Proof)**:
`ex_L(n, wicket) = o(n ^ 2)`. -/
theorem isLittleO_linearExtremalNumber_wicket_sq_first :
    (fun n : ℕ ↦ (linearExtremalNumber wicket n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isLittleO_linearExtremalNumber_sq_of_tendsto tendsto_linearExtremalNumber_wicket_div_sq_first

/-- **First unavoidable pair linear Turán bound**: forbidding both `firstUnavoidable` (`14`
vertices, `9` edges) and `firstUnavoidableMerged` (`13` vertices, `9` edges) yields `o(n ^ 2)`
edges in any linear `3`-uniform hypergraph. -/
theorem tendsto_linearTuranNumber_firstUnavoidable_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linearTuranNumber 3 ({⟨14, firstUnavoidable⟩, ⟨13, firstUnavoidableMerged⟩} :
          Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) :=
  tendsto_linearTuranNumber_pair_div_sq_of_dense
    ⟨{0, 6, 1}, by rw [firstUnavoidable_edges_def]; decide⟩
    ⟨{0, 6, 1}, by rw [firstUnavoidableMerged_edges_def]; decide⟩
    exists_firstUnavoidable_or_merged_of_dense.{0}

end MainTheorems

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section WitnessesAndSharpness

/-- **Intended-domain joint non-vacuity (First Proof)**: there exists `m : ℕ` for which the
`3`-partite linear `3`-uniform hypergraph `sumZeroHypergraph m` satisfies `N₀ ≤ |V|` and
`(1 / 9) * |V| ^ 2 ≤ #edges` and embeds `firstUnavoidable` or `firstUnavoidableMerged`. -/
theorem exists_sumZeroHypergraph_embeds_firstUnavoidable_or_merged :
    ∃ m : ℕ, (sumZeroHypergraph m).IsLinear ∧
      (1 / 9 : ℝ) * (Fintype.card (Fin 3 × Fin (m + 1)) : ℝ) ^ 2 ≤
        (#(sumZeroHypergraph m).edges : ℝ) ∧
      (firstUnavoidable.Embeds (sumZeroHypergraph m) ∨
        firstUnavoidableMerged.Embeds (sumZeroHypergraph m)) := by
  obtain ⟨N₀, hN₀⟩ := exists_firstUnavoidable_or_merged_of_dense.{0} (c := 1 / 9) (by positivity)
  let m : ℕ := N₀
  have hcard : N₀ ≤ Fintype.card (Fin 3 × Fin (m + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdens : (1 / 9 : ℝ) * (Fintype.card (Fin 3 × Fin (m + 1)) : ℝ) ^ 2 ≤
      (#(sumZeroHypergraph m).edges : ℝ) := by
    rw [card_edges_sumZeroHypergraph, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact (by ring : (1 / 9 : ℝ) * (3 * ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) + 1) ^ 2).le
  exact ⟨m, isLinear_sumZeroHypergraph m, hdens, hN₀ hcard (sumZeroHypergraph m)
    (isLinear_sumZeroHypergraph m) hdens⟩

/-- **Quadratic-density sharpness on linear hypergraphs (First Proof)**: for every `k : ℕ`,
`fanoUnion k` is linear with `7 * k` hyperedges (`|V| = 7 * k`) yet embeds neither
`firstUnavoidable` nor `firstUnavoidableMerged`. -/
theorem not_embeds_firstUnavoidable_fanoUnion (k : ℕ) :
    (fanoUnion k).IsLinear ∧ ¬ firstUnavoidable.Embeds (fanoUnion k) ∧
      ¬ firstUnavoidableMerged.Embeds (fanoUnion k) := by
  refine ⟨isLinear_fanoUnion k, ?_, ?_⟩
  · exact fun h ↦ not_embeds_wicket_fanoUnion k (embeds_trans wicket_embeds_firstUnavoidable h)
  · exact fun h ↦ not_embeds_wicket_fanoUnion k
      (embeds_trans wicket_embeds_firstUnavoidableMerged h)

/-- **Sharpness of `H.IsLinear` (First Proof)**: without linearity, `starHypergraph n` achieves
quadratic edge density `(1 / 4) * |V| ^ 2 ≤ #H.edges` for arbitrarily large `n` yet embeds neither
`firstUnavoidable` nor `firstUnavoidableMerged`. -/
theorem not_exists_firstUnavoidable_of_dense_without_isLinear :
    ¬ ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ Fintype.card (Fin (n + 1)) →
      ∀ H : UniformHypergraph 3 (Fin (n + 1)),
        (1 / 4 : ℝ) * (Fintype.card (Fin (n + 1)) : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
        firstUnavoidable.Embeds H ∨ firstUnavoidableMerged.Embeds H := by
  rintro ⟨N₀, hN₀⟩
  obtain ⟨n, hcard, hdens, hnoW⟩ := exists_dense_starHypergraph_not_embeds_wicket N₀
  rcases hN₀ hcard (starHypergraph n) hdens with h1 | h2
  · exact hnoW (embeds_trans wicket_embeds_firstUnavoidable h1)
  · exact hnoW (embeds_trans wicket_embeds_firstUnavoidableMerged h2)

end WitnessesAndSharpness

end Papers.arxiv_2305_01193
