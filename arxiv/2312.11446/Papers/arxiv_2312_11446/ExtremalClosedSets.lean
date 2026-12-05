module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11446.ConsecutiveClosedSets

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Closed-Set Covering of Extremal TCMs (Proposition 4.7)

This module formalizes Proposition 4.7 (`mainr_3.tex:668`) and its maximal-closed-set partition
corollary from Section 4.2 of Peaslee, Sali, and Yan, `arXiv:2312.11446v1`, generalized to all real
bases `2 ≤ α`, under standard Lean axioms.

## Main declarations

- `TCM.exists_extremal_closedSet_two_or_three_type`, `TCM.exists_extremal_closedSet_two_or_three`:
  Proposition 4.7 — for `2 ≤ m` and `2 ≤ α`, there exists an extremal TCM on `Fin m` in which every
  vertex belongs to a closed set of size 2 or 3.
- `TCM.two_le_card_of_mem_maximalClosedSetPartition`,
  `TCM.exists_extremal_maximalClosedSets_two_le`: for `4 ≤ m` and `2 ≤ α`, there exists an
  extremal TCM on `Fin m` whose maximal closed sets all have size at least 2.

## Source correspondence

- Proposition 4.7 (`mainr_3.tex:668`): `TCM.exists_extremal_closedSet_two_or_three_type`,
  `TCM.exists_extremal_closedSet_two_or_three`, `TCM.two_le_card_of_mem_maximalClosedSetPartition`,
  `TCM.exists_extremal_maximalClosedSets_two_le`.
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

namespace TCM

section HelperLemmas

variable {V : Type*}

private lemma card_triple_insert [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) :
    G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

private lemma choice_triple_cases [DecidableEq V] (G : TCM V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : ({x, y, z} : Finset V).card = 3) :
    G.choice {x, y, z} hT = s(x, y) ∨ G.choice {x, y, z} hT = s(x, z) ∨
      G.choice {x, y, z} hT = s(y, z) := by
  have hmem := G.choice_mem {x, y, z} hT
  have hnd := G.not_isDiag {x, y, z} hT
  generalize G.choice {x, y, z} hT = e at hmem hnd
  induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have ha := hmem a (Sym2.mem_mk_left a b)
    have hb := hmem b (Sym2.mem_mk_right a b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hab
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd rfl hab

private lemma edgeMult_le_card_sub_three_of_mem_uncovered [Fintype V] {G : TCM V} {x y : V}
    (hx : x ∈ G.uncoveredVertices) (hV : 3 ≤ Fintype.card V) (hyx : y ≠ x) :
    G.edgeMult x y ≤ Fintype.card V - 3 := by
  have hle := G.edgeMult_le_card_sub_two hyx.symm
  have hne : G.edgeMult x y ≠ Fintype.card V - 2 := by
    intro heq
    have hcl : G.IsClosedSet ({x, y} : Set V) := (G.isClosedSet_pair_iff hyx.symm).mpr heq
    exact (G.mem_uncoveredVertices_iff x).mp hx {x, y} hcl (Or.inl (Set.ncard_pair hyx.symm))
      (by simp)
  omega

private lemma edgeMult_add_card_nonChoice [Fintype V] [DecidableEq V] (G : TCM V)
    {u v : V} (huv : u ≠ v) :
    G.edgeMult u v +
      ((Finset.univ \ {u, v}).filter fun w ↦
        if h : ({u, v, w} : Finset V).card = 3 then
          G.choice {u, v, w} h ≠ s(u, v) else False).card =
      Fintype.card V - 2 := by
  rw [G.edgeMult_eq_card_third huv]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ \ {u, v})
    (fun w ↦ if h : ({u, v, w} : Finset V).card = 3 then G.choice {u, v, w} h = s(u, v) else False)
  have hW_eq : ((Finset.univ \ {u, v}).filter fun w ↦
        if h : ({u, v, w} : Finset V).card = 3 then
          G.choice {u, v, w} h ≠ s(u, v) else False) =
      (Finset.univ \ {u, v}).filter (fun w ↦
        ¬ (if h : ({u, v, w} : Finset V).card = 3 then
          G.choice {u, v, w} h = s(u, v) else False)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and]
    refine and_congr_right fun ⟨hwu, hwv⟩ ↦ ?_
    have h3 := card_triple_insert huv hwu hwv
    simp [h3]
  rw [hW_eq, hsum, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair huv]

end HelperLemmas

/-! ### Sorting helper and geometric sum bounds for `α ≥ 2` -/

section SequenceBounds

variable {V : Type*}

/-- Every finite set `W` admits a bijection `g : Fin W.card ≃ W` along which `f : V → ℕ` is
antitone (`f (g j) ≤ f (g i)` for `i ≤ j`). -/
private lemma exists_antitone_equiv (W : Finset V) (f : V → ℕ) :
    ∃ g : Fin W.card ≃ W, ∀ i j : Fin W.card, i ≤ j → f (g j).1 ≤ f (g i).1 := by
  classical
  induction hcard : W.card generalizing W with
  | zero =>
    have hemp : W = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp
    exact ⟨⟨fun i ↦ Fin.elim0 i, fun x ↦ absurd x.2 (Finset.notMem_empty _),
      fun i ↦ Fin.elim0 i, fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩,
      fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀, hmax⟩ := W.exists_max_image f hne
    let W' := W.erase w₀
    have hcard' : W'.card = k := by
      have h : W'.card = W.card - 1 := Finset.card_erase_of_mem hw₀
      rw [hcard] at h; omega
    obtain ⟨g', hg'⟩ := ih W' hcard'
    let toFun : Fin (k + 1) → W := fun i ↦
      if hi : i.1 = 0 then ⟨w₀, hw₀⟩
      else ⟨(g' ⟨i.1 - 1, by omega⟩).1, Finset.mem_of_mem_erase (g' ⟨i.1 - 1, by omega⟩).2⟩
    let invFun : W → Fin (k + 1) := fun x ↦
      if hx : x.1 = w₀ then ⟨0, by omega⟩
      else ⟨(g'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1, by
        have := (g'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2; omega⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro i; dsimp only [toFun, invFun]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
      · simp only [hi, ↓reduceDIte]
        have hne₀ : (g' ⟨i.1 - 1, by omega⟩).1 ≠ w₀ :=
          (Finset.mem_erase.mp (g' ⟨i.1 - 1, by omega⟩).2).1
        simp only [hne₀, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        exact Fin.ext (by dsimp only; omega)
    have hright : Function.RightInverse invFun toFun := by
      intro x; dsimp only [toFun, invFun]
      by_cases hx : x.1 = w₀
      · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
      · simp only [hx, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        apply Subtype.ext
        have h := congrArg Subtype.val
          (g'.apply_symm_apply ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
        exact h
    refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i j hij ↦ ?_⟩
    dsimp only [Equiv.coe_fn_mk, toFun]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceDIte, le_rfl]
      · simp only [hj, ↓reduceDIte]
        exact hmax _ (Finset.mem_of_mem_erase (g' ⟨j.1 - 1, by omega⟩).2)
    · have hj : j.1 ≠ 0 := by have : i.1 ≤ j.1 := hij; omega
      simp only [hi, hj, ↓reduceDIte]
      exact hg' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (Fin.mk_le_mk.mpr (by have : i.1 ≤ j.1 := hij; omega))

/-- By Lemma 4.6, if `g : Fin A.card ≃ A` sorts `A ⊆ Finset.univ.erase u` in decreasing order of
`G.edgeMult u ·` in an extremal TCM (`1 < α`), then `G.edgeMult u (g idx).1 ≤ |V| - 2 - idx.1`. -/
private lemma edgeMult_antitone_le [Fintype V] {G : TCM V} {α : ℝ}
    (hα : 1 < α) (hG : G.IsExtremal α) {u : V} {A : Finset V} (huA : u ∉ A)
    (g : Fin A.card ≃ A)
    (hanti : ∀ i j : Fin A.card, i ≤ j → G.edgeMult u (g j).1 ≤ G.edgeMult u (g i).1)
    (idx : Fin A.card) :
    G.edgeMult u (g idx).1 ≤ Fintype.card V - 2 - idx.1 := by
  classical
  let t := G.edgeMult u (g idx).1
  let F := (Finset.univ.erase u).filter fun y ↦ t ≤ G.edgeMult u y
  have hle : F.card ≤ Fintype.card V - 1 - t :=
    card_filter_edgeMult_ge_le_of_isExtremal hα hG u t
  let S : Finset (Fin A.card) := Finset.univ.filter fun j ↦ j.1 ≤ idx.1
  have hS_card : S.card = idx.1 + 1 := by
    have hbij : S.card = (Finset.range (idx.1 + 1)).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩,
          rfl⟩)
    rw [hbij, Finset.card_range]
  have himg_sub : S.image (fun j ↦ (g j).1) ⊆ F := by
    intro y hy
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hy
    have hji : j ≤ idx := Fin.le_def.mpr (Finset.mem_filter.mp hjS).2
    have hne : (g j).1 ≠ u := fun h ↦ huA (h ▸ (g j).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hanti j idx hji⟩
  have hS_le_F : idx.1 + 1 ≤ F.card := by
    rw [← hS_card]
    calc S.card = (S.image (fun j ↦ (g j).1)).card :=
          (Finset.card_image_of_injective S fun j₁ j₂ h ↦ g.injective (Subtype.ext h)).symm
      _ ≤ F.card := Finset.card_le_card himg_sub
  have ht_le : t ≤ Fintype.card V - 2 :=
    G.edgeMult_le_card_sub_two (fun h ↦ huA (h ▸ (g idx).2))
  omega

/-- Geometric telescoping identity on `ℕ`-exponents: for `c + k ≤ M`,
`(α - 1) * ∑ j : Fin k, α ^ (M - 1 - (c + j.1)) = α ^ (M - c) - α ^ (M - (c + k))`. -/
private lemma mul_sum_pow_sub_eq (α : ℝ) (M c k : ℕ) (hck : c + k ≤ M) :
    (α - 1) * ∑ j : Fin k, α ^ (M - 1 - (c + j.1)) =
      α ^ (M - c) - α ^ (M - (c + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have hcast : ∑ i : Fin k, α ^ (M - 1 - (c + (i.castSucc : ℕ))) =
        ∑ j : Fin k, α ^ (M - 1 - (c + j.1)) := rfl
    rw [hcast, ih (by omega)]
    have hexp : M - (c + k) = (M - 1 - (c + k)) + 1 := by omega
    have hexp2 : M - (c + (k + 1)) = M - 1 - (c + k) := by omega
    simp only [Fin.val_last]
    rw [hexp2]
    conv_lhs => rw [hexp, pow_succ]
    ring

/-- Sum bound when a sequence `a : Fin k → ℕ` (`k ≤ M`) satisfies `a j ≤ M - j.1` for all `j` and
`a j ≤ M - 2` for `j ≤ 2`: for all `2 ≤ α`,
`(α - 1) * ∑ j : Fin k, α ^ a j ≤ α ^ M - α ^ (M - k)`. -/
private lemma geom_head_drop_bound {α : ℝ} (hα : 2 ≤ α) {M k : ℕ} (hk : k ≤ M)
    {a : Fin k → ℕ}
    (ha_le : ∀ j : Fin k, a j ≤ M - j.1)
    (ha_head : ∀ j : Fin k, j.1 ≤ 2 → a j ≤ M - 2) :
    (α - 1) * ∑ j : Fin k, α ^ a j ≤ α ^ M - α ^ (M - k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · by_cases hk3 : k ≤ 3
    · have hconst : ∑ j : Fin k, α ^ a j ≤ (k : ℝ) * α ^ (M - 2) := by
        calc ∑ j : Fin k, α ^ a j ≤ ∑ _ : Fin k, α ^ (M - 2) :=
              Finset.sum_le_sum fun j _ ↦
                pow_le_pow_right₀ (by linarith) (ha_head j (by omega))
          _ = (k : ℝ) * α ^ (M - 2) := by simp
      have hmul := mul_le_mul_of_nonneg_left hconst (by linarith : (0 : ℝ) ≤ α - 1)
      have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · by_cases hM1 : M = 1
        · subst hM1
          have h0 : a 0 = 0 := by have := ha_head 0 (by simp); omega
          simp [h0]
        · have hM2 : M - 1 = (M - 2) + 1 := by omega
          have hM0 : M = (M - 2) + 2 := by omega
          have hpow : 0 ≤ α ^ (M - 2) := pow_nonneg (by linarith) _
          have hgap : 0 ≤ α ^ (M - 2) * (α - 1) ^ 2 := mul_nonneg hpow (sq_nonneg _)
          have hpowM : α ^ M = α ^ (M - 2) * α ^ 2 := by
            conv_lhs => rw [hM0, pow_add]
          have hpowM1 : α ^ (M - 1) = α ^ (M - 2) * α := by
            conv_lhs => rw [hM2, pow_succ]
          have hmul' : (α - 1) * ∑ j : Fin 1, α ^ a j ≤ (α - 1) * α ^ (M - 2) := by
            simpa using hmul
          rw [hpowM, hpowM1]
          linarith [show α ^ (M - 2) * α ^ 2 - α ^ (M - 2) * α - (α - 1) * α ^ (M - 2) =
            α ^ (M - 2) * (α - 1) ^ 2 by ring]
      · have hM0 : M = (M - 2) + 2 := by omega
        have hpow : 0 ≤ α ^ (M - 2) := pow_nonneg (by linarith) _
        have hgap : 0 ≤ α ^ (M - 2) * (α - 1) ^ 2 := mul_nonneg hpow (sq_nonneg _)
        have hmul' : (α - 1) * ∑ j : Fin 2, α ^ a j ≤ (α - 1) * (2 * α ^ (M - 2)) := by
          simpa using hmul
        have hpowM : α ^ M = α ^ (M - 2) * α ^ 2 := by
          conv_lhs => rw [hM0, pow_add]
        rw [hpowM]
        linarith [show α ^ (M - 2) * α ^ 2 - α ^ (M - 2) - (α - 1) * (2 * α ^ (M - 2)) =
          α ^ (M - 2) * (α - 1) ^ 2 by ring]
      · have hM0 : M = (M - 3) + 3 := by omega
        have hM2 : M - 2 = (M - 3) + 1 := by omega
        have hpow : 0 ≤ α ^ (M - 3) := pow_nonneg (by linarith) _
        have hgap : 0 ≤ α ^ (M - 3) * (α - 1) ^ 3 :=
          mul_nonneg hpow (pow_nonneg (by linarith) 3)
        have hmul' : (α - 1) * ∑ j : Fin 3, α ^ a j ≤
            (α - 1) * (3 * (α ^ (M - 3) * α)) := by
          rw [hM2, pow_succ] at hmul; simpa using hmul
        have hpowM : α ^ M = α ^ (M - 3) * α ^ 3 := by
          conv_lhs => rw [hM0, pow_add]
        rw [hpowM]
        linarith [show α ^ (M - 3) * α ^ 3 - α ^ (M - 3) - (α - 1) * (3 * (α ^ (M - 3) * α)) =
          α ^ (M - 3) * (α - 1) ^ 3 by ring]
    · push Not at hk3
      let B1 : Finset (Fin k) := Finset.univ.filter fun j ↦ j.1 ≤ 2
      let B2 : Finset (Fin k) := Finset.univ.filter fun j ↦ ¬ j.1 ≤ 2
      have hsplit : ∑ j : Fin k, α ^ a j = (∑ j ∈ B1, α ^ a j) + ∑ j ∈ B2, α ^ a j :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.1 ≤ 2) _).symm
      have hB1_card : B1.card = 3 := by
        have hB1_eq : B1 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext j; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hB1_eq]
        exact card_triple_insert (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])
      have hB1 : ∑ j ∈ B1, α ^ a j ≤ 3 * α ^ (M - 2) := by
        calc ∑ j ∈ B1, α ^ a j ≤ ∑ _ ∈ B1, α ^ (M - 2) :=
              Finset.sum_le_sum fun j hj ↦
                pow_le_pow_right₀ (by linarith) (ha_head j (Finset.mem_filter.mp hj).2)
          _ = 3 * α ^ (M - 2) := by simp [hB1_card]
      have hB2 : (α - 1) * ∑ j ∈ B2, α ^ a j ≤ α ^ (M - 2) - α ^ (M - (k - 1)) := by
        have hbij : ∑ j ∈ B2, α ^ a j ≤ ∑ r : Fin (k - 3), α ^ (M - 1 - (2 + r.1)) := by
          calc ∑ j ∈ B2, α ^ a j
              ≤ ∑ j ∈ B2, α ^ (M - j.1) :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_right₀ (by linarith) (ha_le j)
            _ = ∑ r : Fin (k - 3), α ^ (M - 1 - (2 + r.1)) := by
                refine Finset.sum_bij
                  (fun j hj ↦ ⟨j.1 - 3, by have := (Finset.mem_filter.mp hj).2; omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun j₁ hj₁ j₂ hj₂ h ↦ by
                    have h1 := (Finset.mem_filter.mp hj₁).2
                    have h2 := (Finset.mem_filter.mp hj₂).2
                    have hv := congrArg Fin.val h; dsimp only at hv
                    exact Fin.ext (by omega))
                  (fun r _ ↦ ⟨⟨3 + r.1, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                    Fin.ext (by dsimp only; omega)⟩)
                  (fun j hj ↦ by
                    have h1 := (Finset.mem_filter.mp hj).2
                    dsimp only
                    congr 1; omega)
        calc (α - 1) * ∑ j ∈ B2, α ^ a j
            ≤ (α - 1) * ∑ r : Fin (k - 3), α ^ (M - 1 - (2 + r.1)) :=
              mul_le_mul_of_nonneg_left hbij (by linarith)
          _ = α ^ (M - 2) - α ^ (M - (k - 1)) := by
              rw [mul_sum_pow_sub_eq α M 2 (k - 3) (by omega)]
              congr 2; omega
      have hM0 : M = (M - 2) + 2 := by omega
      have hpowM : α ^ M = α ^ (M - 2) * α ^ 2 := by
        conv_lhs => rw [hM0, pow_add]
      have htail : α ^ (M - k) ≤ α ^ (M - (k - 1)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpow_nn : 0 ≤ α ^ (M - 2) := pow_nonneg (by linarith) _
      have hquad : 0 ≤ α ^ (M - 2) * ((α - 1) * (α - 2)) :=
        mul_nonneg hpow_nn (mul_nonneg (by linarith) (by linarith))
      rw [hsplit, mul_add, hpowM]
      have hB1' := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ α - 1)
      linarith

/-- Shifted geometric sum bound for Case 2.1 (`M = |V| - 2`) and Case 2.2 (`M = |V| - 3`): if
`a : Fin k → ℕ` (`1 ≤ k ≤ M`) satisfies `a 0 ≤ M - 1` and `a (r + 1) ≤ M - 1 - r`, then for all
`1 < α`, `(α - 1) * ∑ j, α ^ a j ≤ (α - 1) * α ^ (M - 1) + (α ^ M - α ^ (M + 1 - k))`. -/
private lemma geom_shifted_bound {α : ℝ} (hα : 1 < α) {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {a : Fin k → ℕ} (ha0 : a ⟨0, hk1⟩ ≤ M - 1)
    (ha_tail : ∀ r : Fin (k - 1), a ⟨r.1 + 1, by omega⟩ ≤ M - 1 - r.1) :
    (α - 1) * ∑ j : Fin k, α ^ a j ≤
      (α - 1) * α ^ (M - 1) + (α ^ M - α ^ (M + 1 - k)) := by
  have hsplit : ∑ j : Fin k, α ^ a j =
      α ^ a ⟨0, hk1⟩ + ∑ r : Fin (k - 1), α ^ a ⟨r.1 + 1, by omega⟩ := by
    let e : Fin k ≃ Option (Fin (k - 1)) :=
      { toFun := fun j ↦ if hj : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
        invFun := fun o ↦ match o with | none => ⟨0, hk1⟩ | some r => ⟨r.1 + 1, by omega⟩
        left_inv := fun j ↦ by
          by_cases hj : j.1 = 0
          · simp [hj, Fin.ext_iff]
          · simp [hj, Fin.ext_iff]; omega
        right_inv := fun o ↦ by cases o <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_option]
    rfl
  rw [hsplit, mul_add]
  have h0 : (α - 1) * α ^ a ⟨0, hk1⟩ ≤ (α - 1) * α ^ (M - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) ha0) (by linarith)
  have htail : (α - 1) * ∑ r : Fin (k - 1), α ^ a ⟨r.1 + 1, by omega⟩ ≤
      α ^ M - α ^ (M + 1 - k) := by
    calc (α - 1) * ∑ r : Fin (k - 1), α ^ a ⟨r.1 + 1, by omega⟩
        ≤ (α - 1) * ∑ r : Fin (k - 1), α ^ (M - 1 - (0 + r.1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by linarith)
          exact pow_le_pow_right₀ (by linarith) (by simpa using ha_tail r)
      _ = α ^ M - α ^ (M + 1 - k) := by
          rw [mul_sum_pow_sub_eq α M 0 (k - 1) (by omega)]
          congr 2; omega
  linarith

end SequenceBounds

/-! ### Proposition 4.7: Every maximal closed set of an extremal TCM has size at least 2 -/

section SizeAtLeastTwo

variable {V : Type*} [Fintype V]

/-- Case 1 (`|S(G)| ≥ 2`) when no vertex `x ∈ S(G)` has an edge of multiplicity `|V| - 3` to a
closed pair `{a, b}`: consolidating a maximum-multiplicity edge `x x'` in `S(G)` strictly increases
`w(G, α)` for `2 ≤ α`. -/
private lemma not_two_le_card_uncovered_of_no_shrink {G : TCM V} {α : ℝ}
    (hα : 2 ≤ α) (hG : G.IsExtremal α) (hS2 : 2 ≤ G.uncoveredVertices.card)
    (hno_shrink : ∀ x ∈ G.uncoveredVertices, ∀ a b : V, a ≠ b →
      G.IsClosedSet ({a, b} : Set V) → G.edgeMult x a ≠ Fintype.card V - 3) : False := by
  classical
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hmax := (G.isExtremal_iff_le α).mp hG
  let P := (G.uncoveredVertices ×ˢ G.uncoveredVertices).filter fun p ↦ p.1 ≠ p.2
  have hP_ne : P.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < G.uncoveredVertices.card)
    exact ⟨(u, v), by simp [P, hu, hv, huv]⟩
  obtain ⟨⟨x, x'⟩, hxx'_P, hxx'_max⟩ := P.exists_max_image (fun p ↦ G.edgeMult p.1 p.2) hP_ne
  simp only [P, Finset.mem_filter, Finset.mem_product] at hxx'_P
  rcases hxx'_P with ⟨⟨hxS, hx'S⟩, hxx'⟩
  have hV2 : 2 ≤ Fintype.card V := by
    calc 2 ≤ G.uncoveredVertices.card := hS2
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  have hV3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    have hV_eq2 : Fintype.card V = 2 := by omega
    have hcl : G.IsClosedSet ({x, x'} : Set V) := by
      rw [G.isClosedSet_pair_iff hxx', hV_eq2]
      have hle := G.edgeMult_le_card_sub_two hxx'; omega
    exact (G.mem_uncoveredVertices_iff x).mp hxS {x, x'} hcl (Or.inl (Set.ncard_pair hxx'))
      (by simp)
  have hx_le3 : ∀ y : V, y ≠ x → G.edgeMult x y ≤ Fintype.card V - 3 :=
    fun y hy ↦ edgeMult_le_card_sub_three_of_mem_uncovered hxS hV3 hy
  let W := (Finset.univ \ {x, x'}).filter fun w ↦
    if h : ({x, x', w} : Finset V).card = 3 then G.choice {x, x', w} h ≠ s(x, x') else False
  have hW_card : G.edgeMult x x' + W.card = Fintype.card V - 2 :=
    G.edgeMult_add_card_nonChoice hxx'
  let A := W.filter fun w ↦
    if h : ({x, x', w} : Finset V).card = 3 then G.choice {x, x', w} h = s(x, w) else False
  let B := W.filter fun w ↦
    if h : ({x, x', w} : Finset V).card = 3 then G.choice {x, x', w} h = s(x', w) else False
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have hws := (Finset.mem_filter.mp (Finset.mem_filter.mp hwA).1).1
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hws
    have hwx : w ≠ x := hws.1
    have hwx' : w ≠ x' := hws.2
    have h3 := card_triple_insert hxx' hwx hwx'
    have hcA := (Finset.mem_filter.mp hwA).2; simp only [h3, ↓reduceDIte] at hcA
    have hcB := (Finset.mem_filter.mp hwB).2; simp only [h3, ↓reduceDIte] at hcB
    rcases Sym2.eq_iff.mp (hcA.symm.trans hcB) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxx' h1
    · exact hwx h1.symm
  have hAB_union : A ∪ B = W := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hw ↦ ?_⟩
    have hws := (Finset.mem_filter.mp hw).1
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hws
    have hwx : w ≠ x := hws.1
    have hwx' : w ≠ x' := hws.2
    have h3 := card_triple_insert hxx' hwx hwx'
    have hne := (Finset.mem_filter.mp hw).2; simp only [h3, ↓reduceDIte] at hne
    rcases G.choice_triple_cases hxx' hwx.symm hwx'.symm h3 with hc | hc | hc
    · exact absurd hc hne
    · exact Or.inl ⟨hw, by simp [h3, hc]⟩
    · exact Or.inr ⟨hw, by simp [h3, hc]⟩
  have hW_cov : ∀ w ∈ W, w ∉ G.uncoveredVertices := by
    intro w hwW hwS
    have hws := (Finset.mem_filter.mp hwW).1
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hws
    have hwx : w ≠ x := hws.1
    have hwx' : w ≠ x' := hws.2
    have h3 := card_triple_insert hxx' hwx hwx'
    have hne := (Finset.mem_filter.mp hwW).2; simp only [h3, ↓reduceDIte] at hne
    rcases G.choice_triple_cases hxx' hwx.symm hwx'.symm h3 with hc | hc | hc
    · exact absurd hc hne
    · have h3' := card_triple_insert hwx.symm hxx'.symm hwx'.symm
      have heqT : ({x, w, x'} : Finset V) = {x, x', w} :=
        congrArg (insert x) (Finset.pair_comm w x')
      have hc' : G.choice {x, w, x'} h3' = s(x, w) := (G.choice_eq_of_eq h3' h3 heqT).trans hc
      have hlt := ((isExtremal_choice_eq_iff hα1 hG hwx.symm hxx' hwx' h3').mpr hc').1
      have hle := hxx'_max (x, w) (by simp [P, hxS, hwS, hwx.symm])
      dsimp only at hle; omega
    · have h3' := card_triple_insert hwx'.symm hxx' hwx.symm
      have heqT : ({x', w, x} : Finset V) = {x, x', w} := by
        rw [Finset.pair_comm w x, Finset.insert_comm x' x]
      have hc' : G.choice {x', w, x} h3' = s(x', w) := (G.choice_eq_of_eq h3' h3 heqT).trans hc
      have hlt := ((isExtremal_choice_eq_iff hα1 hG hwx'.symm hxx'.symm hwx h3').mpr hc').1
      have hle := hxx'_max (x', w) (by simp [P, hx'S, hwS, hwx'.symm])
      dsimp only at hle
      rw [G.edgeMult_comm x' x] at hlt
      omega
  have hcov_le4 : ∀ u ∈ G.uncoveredVertices, ∀ w ∈ W, w ≠ u →
      G.edgeMult u w ≤ Fintype.card V - 4 := by
    intro u huS w hwW hwu
    have hw_le3 := edgeMult_le_card_sub_three_of_mem_uncovered huS hV3 hwu
    have hw_cov := hW_cov w hwW
    rw [mem_uncoveredVertices_iff] at hw_cov
    push Not at hw_cov
    obtain ⟨C, hC, hC23, hwC⟩ := hw_cov
    have huC : u ∉ C := (G.mem_uncoveredVertices_iff u).mp huS C hC hC23
    rcases hC23 with hC2 | hC3
    · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hC2
      rcases hwC with rfl | rfl
      · have hne := hno_shrink u huS w b hab hC; omega
      · have hC' : G.IsClosedSet ({w, a} : Set V) := by rwa [Set.pair_comm]
        have hne := hno_shrink u huS w a hab.symm hC'; omega
    · have hle := edgeMult_cross_le_of_isClosedSet hC hwC huC
      rw [G.edgeMult_comm, hC3] at hle; omega
  have hA_le4 : ∀ w ∈ A, G.edgeMult x w ≤ Fintype.card V - 4 := fun w hwA ↦ by
    have hwW := (Finset.mem_filter.mp hwA).1
    have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW).1).2 (by simp [h])
    exact hcov_le4 x hxS w hwW hwx
  have hB_le4 : ∀ w ∈ B, G.edgeMult x' w ≤ Fintype.card V - 4 := fun w hwB ↦ by
    have hwW := (Finset.mem_filter.mp hwB).1
    have hwx' : w ≠ x' := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW).1).2 (by simp [h])
    exact hcov_le4 x' hx'S w hwW hwx'
  have hW_ne : W.Nonempty := by
    have hle := hx_le3 x' hxx'.symm; exact Finset.card_pos.mp (by omega)
  have hxx'_le4 : G.edgeMult x x' ≤ Fintype.card V - 4 := by
    obtain ⟨w, hwW⟩ := hW_ne
    have hws := (Finset.mem_filter.mp hwW).1
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hws
    have hwx : w ≠ x := hws.1
    have hwx' : w ≠ x' := hws.2
    have h3 := card_triple_insert hxx' hwx hwx'
    rcases Finset.mem_union.mp (hAB_union.symm ▸ hwW) with hwA | hwB
    · have hcA := (Finset.mem_filter.mp hwA).2; simp only [h3, ↓reduceDIte] at hcA
      have h3' := card_triple_insert hwx.symm hxx'.symm hwx'.symm
      have heqT : ({x, w, x'} : Finset V) = {x, x', w} :=
        congrArg (insert x) (Finset.pair_comm w x')
      have hc' : G.choice {x, w, x'} h3' = s(x, w) := (G.choice_eq_of_eq h3' h3 heqT).trans hcA
      have hlt := ((isExtremal_choice_eq_iff hα1 hG hwx.symm hxx' hwx' h3').mpr hc').1
      have h4 := hA_le4 w hwA; omega
    · have hcB := (Finset.mem_filter.mp hwB).2; simp only [h3, ↓reduceDIte] at hcB
      have h3' := card_triple_insert hwx'.symm hxx' hwx.symm
      have heqT : ({x', w, x} : Finset V) = {x, x', w} := by
        rw [Finset.pair_comm w x, Finset.insert_comm x' x]
      have hc' : G.choice {x', w, x} h3' = s(x', w) := (G.choice_eq_of_eq h3' h3 heqT).trans hcB
      have hlt := ((isExtremal_choice_eq_iff hα1 hG hwx'.symm hxx'.symm hwx h3').mpr hc').1
      have h4 := hB_le4 w hwB; rw [G.edgeMult_comm x' x] at hlt; omega
  have hW_card_ge2 : 2 ≤ W.card := by
    have hV4 : 4 ≤ Fintype.card V := by
      obtain ⟨w, hwW⟩ := hW_ne
      have hw_cov := hW_cov w hwW
      rw [mem_uncoveredVertices_iff] at hw_cov
      push Not at hw_cov
      obtain ⟨C, hC, hC23, _⟩ := hw_cov
      have hxC : x ∉ C := (G.mem_uncoveredVertices_iff x).mp hxS C hC hC23
      have hx'C : x' ∉ C := (G.mem_uncoveredVertices_iff x').mp hx'S C hC hC23
      have hsub : insert x (insert x' C.toFinset) ⊆ Finset.univ := Finset.subset_univ _
      have hx'_not : x' ∉ C.toFinset := by simpa using hx'C
      have hx_not : x ∉ insert x' C.toFinset := by simp [hxx', hxC]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hx'_not,
        ← Set.ncard_eq_toFinset_card' C, Finset.card_univ] at hle
      omega
    omega
  have hsum_bound : ∀ (u : V) (D : Finset V), u ∉ D → D ⊆ W →
      (∀ w ∈ D, G.edgeMult u w ≤ Fintype.card V - 4) →
      (α - 1) * ∑ w ∈ D, α ^ G.edgeMult u w ≤
        α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 2 - D.card) := by
    intro u D huD hDW hD4
    obtain ⟨g, hanti⟩ := exists_antitone_equiv D (G.edgeMult u)
    have hD_le_M : D.card ≤ Fintype.card V - 2 := by
      have := Finset.card_le_card hDW; omega
    have hsum_eq : ∑ w ∈ D, α ^ G.edgeMult u w = ∑ j : Fin D.card, α ^ G.edgeMult u (g j).1 := by
      rw [← Finset.sum_attach D (fun w ↦ α ^ G.edgeMult u w)]
      exact (Equiv.sum_comp g (fun y : D ↦ α ^ G.edgeMult u y.1)).symm
    rw [hsum_eq]
    exact geom_head_drop_bound hα hD_le_M
      (fun j ↦ edgeMult_antitone_le hα1 hG huD g hanti j)
      (fun j _ ↦ by have := hD4 (g j).1 (g j).2; omega)
  have hxA : x ∉ A := fun h ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1; simp at this
  have hx'B : x' ∉ B := fun h ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1; simp at this
  have hsum_A := hsum_bound x A hxA (Finset.filter_subset _ W) hA_le4
  have hsum_B := hsum_bound x' B hx'B (Finset.filter_subset _ W) hB_le4
  have hxW : x ∉ W := fun h ↦ by have := (Finset.mem_filter.mp h).1; simp at this
  have hx'W : x' ∉ W := fun h ↦ by have := (Finset.mem_filter.mp h).1; simp at this
  have hW_ne_ch : ∀ w ∈ W, ∀ hT : ({x, x', w} : Finset V).card = 3,
      G.choice {x, x', w} hT ≠ s(x, x') := fun w hw hT ↦ by
    have h := (Finset.mem_filter.mp hw).2; simpa [hT] using h
  have hcons := G.mul_tcmWeight_consolidatePair_sub hxx' W hxW hx'W hW_ne_ch α
  have hsum_W : ∑ w ∈ W, α ^ G.tripleChoiceMult x x' w =
      (∑ w ∈ A, α ^ G.edgeMult x w) + ∑ w ∈ B, α ^ G.edgeMult x' w := by
    rw [← hAB_union, Finset.sum_union hAB_disj]
    congr 1
    · refine Finset.sum_congr rfl fun w hwA ↦ ?_
      have hws := (Finset.mem_filter.mp (Finset.mem_filter.mp hwA).1).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have h3 := card_triple_insert hxx' hws.1 hws.2
      have hcA := (Finset.mem_filter.mp hwA).2; simp only [h3, ↓reduceDIte] at hcA
      rw [G.tripleChoiceMult_eq h3, hcA, ← edgeMult_def]
    · refine Finset.sum_congr rfl fun w hwB ↦ ?_
      have hws := (Finset.mem_filter.mp (Finset.mem_filter.mp hwB).1).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have h3 := card_triple_insert hxx' hws.1 hws.2
      have hcB := (Finset.mem_filter.mp hwB).2; simp only [h3, ↓reduceDIte] at hcB
      rw [G.tripleChoiceMult_eq h3, hcB, ← edgeMult_def]
  rw [hW_card, hsum_W, mul_add] at hcons
  have hW_ab : W.card = A.card + B.card := by
    rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
  have hRHS_pos : 0 < α * (α ^ (Fintype.card V - 2) - α ^ G.edgeMult x x') -
      ((α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 2 - A.card)) +
        (α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 2 - B.card))) := by
    have hpow_M : 0 ≤ (α - 2) * α ^ (Fintype.card V - 2) :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    have hexp_eq : α * α ^ G.edgeMult x x' = α ^ (G.edgeMult x x' + 1) := by rw [pow_succ]; ring
    have hkey : 0 < α ^ (Fintype.card V - 2 - A.card) + α ^ (Fintype.card V - 2 - B.card) -
        α ^ (G.edgeMult x x' + 1) := by
      by_cases ha0 : A.card = 0
      · have h1 : α ^ (G.edgeMult x x' + 1) < α ^ (Fintype.card V - 2 - A.card) :=
          pow_lt_pow_right₀ hα1 (by omega)
        have h2 : 0 < α ^ (Fintype.card V - 2 - B.card) := pow_pos hα0 _
        linarith
      · by_cases hb0 : B.card = 0
        · have h1 : α ^ (G.edgeMult x x' + 1) < α ^ (Fintype.card V - 2 - B.card) :=
            pow_lt_pow_right₀ hα1 (by omega)
          have h2 : 0 < α ^ (Fintype.card V - 2 - A.card) := pow_pos hα0 _
          linarith
        · have h1 : α ^ (G.edgeMult x x' + 1) ≤ α ^ (Fintype.card V - 2 - A.card) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h2 : α ^ (G.edgeMult x x' + 1) ≤ α ^ (Fintype.card V - 2 - B.card) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hpos : 0 < α ^ (G.edgeMult x x' + 1) := pow_pos hα0 _
          linarith
    linarith [show α * (α ^ (Fintype.card V - 2) - α ^ G.edgeMult x x') -
        ((α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 2 - A.card)) +
          (α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 2 - B.card))) =
        (α - 2) * α ^ (Fintype.card V - 2) +
          (α ^ (Fintype.card V - 2 - A.card) + α ^ (Fintype.card V - 2 - B.card) -
            α ^ (G.edgeMult x x' + 1)) by rw [← hexp_eq]; ring]
  have hmul_pos : 0 < α * ((G.consolidatePair x x' hxx' W).tcmWeight α - G.tcmWeight α) := by
    linarith
  have hle_ext := hmax (G.consolidatePair x x' hxx' W)
  have hmul_le : α * ((G.consolidatePair x x' hxx' W).tcmWeight α - G.tcmWeight α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Case 2 (`|S(G)| = 1`) when `x` has no edge of multiplicity `|V| - 3` to a closed pair `{a, b}`:
consolidating `x` with a highest-multiplicity neighbor `z` strictly increases `w(G, α)`. -/
private lemma not_card_uncovered_eq_one_of_no_shrink {G : TCM V} {α : ℝ}
    (hα : 2 ≤ α) (hG : G.IsExtremal α) (hV2 : 2 ≤ Fintype.card V)
    (hS1 : G.uncoveredVertices.card = 1)
    (hno_shrink : ∀ x ∈ G.uncoveredVertices, ∀ a b : V, a ≠ b →
      G.IsClosedSet ({a, b} : Set V) → G.edgeMult x a ≠ Fintype.card V - 3) : False := by
  classical
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hmax := (G.isExtremal_iff_le α).mp hG
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hS1
  have hxS : x ∈ G.uncoveredVertices := hx_eq ▸ Finset.mem_singleton_self x
  have hother_cov : ∀ y : V, y ≠ x → y ∉ G.uncoveredVertices := fun y hyx hmem ↦
    hyx (Finset.mem_singleton.mp (hx_eq ▸ hmem))
  have her_ne : (Finset.univ.erase x : Finset V).Nonempty := by
    have hc : (Finset.univ.erase x : Finset V).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hz_er, hz_max⟩ := (Finset.univ.erase x).exists_max_image (G.edgeMult x) her_ne
  have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
  have hz_cov := hother_cov z hzx
  rw [mem_uncoveredVertices_iff] at hz_cov
  push Not at hz_cov
  obtain ⟨C, hC, hC23, hzC⟩ := hz_cov
  have hxC : x ∉ C := (G.mem_uncoveredVertices_iff x).mp hxS C hC hC23
  have hV3 : 3 ≤ Fintype.card V := by
    have hsub : insert x C.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hxC),
      ← Set.ncard_eq_toFinset_card' C, Finset.card_univ] at hle
    omega
  by_cases hz3 : ∃ C₃ : Set V, G.IsClosedSet C₃ ∧ C₃.ncard = 3 ∧ z ∈ C₃
  · -- **Case 2.1**: `z ∈ C₃` closed of size 3.
    obtain ⟨C₃, hC₃, hC₃_card, hzC₃⟩ := hz3
    have hxC₃ : x ∉ C₃ := (G.mem_uncoveredVertices_iff x).mp hxS C₃ hC₃ (Or.inr hC₃_card)
    have hV4 : 4 ≤ Fintype.card V := by
      have hsub : insert x C₃.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa using hxC₃),
        ← Set.ncard_eq_toFinset_card' C₃, Finset.card_univ] at hle
      omega
    obtain ⟨u, v, huv, hzu, hzv, hC₃_eq⟩ :
        ∃ u v : V, u ≠ v ∧ z ≠ u ∧ z ≠ v ∧ C₃ = {z, u, v} := by
      have hnc_er : (C₃ \ {z}).ncard = 2 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzC₃), Set.ncard_singleton, hC₃_card]
      obtain ⟨u, v, huv, hdiff⟩ := Set.ncard_eq_two.mp hnc_er
      have hu_mem : u ∈ C₃ \ {z} := hdiff ▸ by simp
      have hv_mem : v ∈ C₃ \ {z} := hdiff ▸ by simp
      refine ⟨u, v, huv, fun h ↦ hu_mem.2 h.symm, fun h ↦ hv_mem.2 h.symm, ?_⟩
      ext w
      have hiff := congrArg (w ∈ ·) hdiff
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff] at hiff ⊢
      by_cases hwz : w = z
      · subst hwz; simp [hzC₃]
      · simp [hwz, ← hiff]
    have h3zuv := card_triple_insert hzu hzv.symm huv.symm
    let hm_uv : ∀ w ∈ (s(u, v) : Sym2 V), w ∈ ({z, u, v} : Finset V) :=
      fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
    let hd_uv : ¬ (s(u, v) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
    let G₁ := G.replaceChoice {z, u, v} s(u, v) hm_uv hd_uv
    have htr := (G.isClosedSet_triple_iff hzu hzv huv).mp (hC₃_eq ▸ hC₃)
    have hG₁_w : G₁.tcmWeight α = G.tcmWeight α := by
      rcases G.choice_triple_cases hzu hzv huv h3zuv with hc | hc | hc
      · have hm1 : G.edgeMult z u = Fintype.card V - 2 := by
          rcases htr with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact h1
          · exfalso
            have hlt := ((isExtremal_choice_eq_iff hα1 hG hzu hzv huv h3zuv).mpr hc).1; omega
          · exfalso
            have hlt := ((isExtremal_choice_eq_iff hα1 hG hzu hzv huv h3zuv).mpr hc).2; omega
        have hm2 : G.edgeMult u v = Fintype.card V - 3 := by
          rcases htr with ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
        exact G.tcmWeight_eq_replaceChoice h3zuv hm_uv hd_uv
          (by rw [hc, ← edgeMult_def, ← edgeMult_def]; omega) α
      · have hm1 : G.edgeMult z v = Fintype.card V - 2 := by
          have h3' := card_triple_insert hzv hzu.symm huv
          have heq : ({z, v, u} : Finset V) = {z, u, v} :=
            congrArg (insert z) (Finset.pair_comm v u)
          have hc' : G.choice {z, v, u} h3' = s(z, v) := (G.choice_eq_of_eq h3' h3zuv heq).trans hc
          have hlt := (isExtremal_choice_eq_iff hα1 hG hzv hzu huv.symm h3').mpr hc'
          rw [G.edgeMult_comm v u] at hlt
          rcases htr with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, h3⟩ <;> omega
        have hm2 : G.edgeMult u v = Fintype.card V - 3 := by
          rcases htr with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
        exact G.tcmWeight_eq_replaceChoice h3zuv hm_uv hd_uv
          (by rw [hc, ← edgeMult_def, ← edgeMult_def]; omega) α
      · have hself : G₁ = G := by
          dsimp only [G₁]; conv_rhs => rw [← G.replaceChoice_self h3zuv]
          congr 1; exact hc.symm
        rw [hself]
    have hG₁_ext : G₁.IsExtremal α := by
      rw [isExtremal_iff_le]; intro H; rw [hG₁_w]; exact hmax H
    have hG₁_edge_x : ∀ y : V, G₁.edgeMult x y = G.edgeMult x y := by
      intro y
      have hne1 : s(x, y) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left x y) with rfl | rfl <;>
          exact hxC₃ (by simp [hC₃_eq])
      have hne2 : s(x, y) ≠ G.choice {z, u, v} h3zuv := fun h ↦ by
        have hx_in := G.choice_mem {z, u, v} h3zuv x (h ▸ Sym2.mem_mk_left x y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | rfl | rfl <;> exact hxC₃ (by simp [hC₃_eq])
      exact G.edgeMult_replaceChoice_ne h3zuv hm_uv hd_uv hne1 hne2
    have hG₁_C₃ : G₁.IsClosedSet C₃ := by
      rw [hC₃_eq, isClosedSet_iff_choice_pair]
      intro a b w ha hb hw hab hT
      have hTne : ({a, b, w} : Finset V) ≠ {z, u, v} := fun heq ↦ by
        have hw_in : w ∈ ({z, u, v} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        exact hw (by simpa using hw_in)
      rw [G.replaceChoice_choice_of_ne hT s(u, v) hm_uv hd_uv hTne]
      exact (hC₃_eq ▸ hC₃).choice_triple ha hb hw hab hT
    have hG₁_zuv : G₁.edgeMult z u = Fintype.card V - 3 ∧ G₁.edgeMult z v = Fintype.card V - 3 := by
      have hch := G.replaceChoice_choice_of_eq h3zuv s(u, v) hm_uv hd_uv rfl
      have htr1 := (G₁.isClosedSet_triple_iff hzu hzv huv).mp (hC₃_eq ▸ hG₁_C₃)
      have heq_uvz : ({u, v, z} : Finset V) = {z, u, v} := by
        rw [Finset.pair_comm v z, Finset.insert_comm u z]
      have hlt := (isExtremal_choice_eq_iff hα1 hG₁_ext huv hzu.symm hzv.symm
        (card_triple_insert huv hzu hzv)).mpr ((G₁.choice_eq_of_eq _ h3zuv heq_uvz).trans hch)
      rw [G₁.edgeMult_comm u z, G₁.edgeMult_comm v z] at hlt
      rcases htr1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    let W := (Finset.univ \ {x, z}).filter fun w ↦
      if h : ({x, z, w} : Finset V).card = 3 then G₁.choice {x, z, w} h ≠ s(x, z) else False
    have hW_card : G₁.edgeMult x z + W.card = Fintype.card V - 2 :=
      G₁.edgeMult_add_card_nonChoice hzx.symm
    have hW_ch : ∀ w ∈ W, ∀ hT : ({x, z, w} : Finset V).card = 3,
        G₁.choice {x, z, w} hT = s(z, w) := by
      intro w hwW hT
      have hws := (Finset.mem_filter.mp hwW).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have hwx : w ≠ x := hws.1
      have hwz : w ≠ z := hws.2
      have hne := (Finset.mem_filter.mp hwW).2; simp only [hT, ↓reduceDIte] at hne
      rcases G₁.choice_triple_cases hzx.symm hwx.symm hwz.symm hT with hc | hc | hc
      · exact absurd hc hne
      · exfalso
        have h3' := card_triple_insert hwx.symm hzx hwz.symm
        have heq : ({x, w, z} : Finset V) = {x, z, w} :=
          congrArg (insert x) (Finset.pair_comm w z)
        have hc' : G₁.choice {x, w, z} h3' = s(x, w) := (G₁.choice_eq_of_eq h3' hT heq).trans hc
        have hlt := ((isExtremal_choice_eq_iff hα1 hG₁_ext hwx.symm hzx.symm hwz h3').mpr hc').1
        rw [hG₁_edge_x w, hG₁_edge_x z] at hlt
        have hle := hz_max w (Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩)
        omega
      · exact hc
    have hux : u ≠ x := fun h ↦ hxC₃ (by simp [hC₃_eq, h])
    have hvx : v ≠ x := fun h ↦ hxC₃ (by simp [hC₃_eq, h])
    have huW : u ∈ W := by
      have h3 := card_triple_insert hzx.symm hux hzu.symm
      have hc : G₁.choice {x, z, u} h3 = s(z, u) :=
        hG₁_C₃ {x, z, u} h3 z u x (by simp) (by simp) (by simp) (by simp [hC₃_eq])
          (by simp [hC₃_eq]) hxC₃ hzu
      have hne : s(z, u) ≠ s(x, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hzx h1; exact hux h2]
      exact Finset.mem_filter.mpr ⟨by simp [hux, hzu.symm], by simp [h3, hc, hne]⟩
    have hvW : v ∈ W := by
      have h3 := card_triple_insert hzx.symm hvx hzv.symm
      have hc : G₁.choice {x, z, v} h3 = s(z, v) :=
        hG₁_C₃ {x, z, v} h3 z v x (by simp) (by simp) (by simp) (by simp [hC₃_eq])
          (by simp [hC₃_eq]) hxC₃ hzv
      have hne : s(z, v) ≠ s(x, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hzx h1; exact hvx h2]
      exact Finset.mem_filter.mpr ⟨by simp [hvx, hzv.symm], by simp [h3, hc, hne]⟩
    have hW_ge2 : 2 ≤ W.card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
        _ ≤ W.card := Finset.card_le_card (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact huW
            · rw [Finset.mem_singleton.mp hw']; exact hvW)
    have hW_le3 : ∀ w ∈ W, G₁.edgeMult z w ≤ Fintype.card V - 3 := by
      intro w hwW
      by_cases hwC₃ : w ∈ C₃
      · rw [hC₃_eq] at hwC₃
        have hwz : w ≠ z := fun h ↦ by
          have := (Finset.mem_filter.mp hwW).1; simp [h] at this
        rcases hwC₃ with rfl | rfl | rfl
        · exact absurd rfl hwz
        · exact hG₁_zuv.1.le
        · exact hG₁_zuv.2.le
      · have hle := edgeMult_cross_le_of_isClosedSet hG₁_C₃ hzC₃ hwC₃
        rw [hC₃_card] at hle; omega
    obtain ⟨g, hanti⟩ := exists_antitone_equiv W (G₁.edgeMult z)
    have hzW : z ∉ W := fun h ↦ by have := (Finset.mem_filter.mp h).1; simp at this
    have hxW : x ∉ W := fun h ↦ by have := (Finset.mem_filter.mp h).1; simp at this
    have hsum_W_bound : (α - 1) * ∑ w ∈ W, α ^ G₁.edgeMult z w ≤
        (α - 1) * α ^ (Fintype.card V - 3) +
          (α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 1 - W.card)) := by
      have hsum_eq : ∑ w ∈ W, α ^ G₁.edgeMult z w =
          ∑ j : Fin W.card, α ^ G₁.edgeMult z (g j).1 := by
        rw [← Finset.sum_attach W (fun w ↦ α ^ G₁.edgeMult z w)]
        exact (Equiv.sum_comp g (fun y : W ↦ α ^ G₁.edgeMult z y.1)).symm
      rw [hsum_eq]
      have h := geom_shifted_bound hα1 (M := Fintype.card V - 2) (k := W.card) (by omega)
        (by omega) (a := fun j ↦ G₁.edgeMult z (g j).1)
        (by have := hW_le3 _ (g ⟨0, by omega⟩).2; omega)
        (fun r ↦ by
          have hle := edgeMult_antitone_le hα1 hG₁_ext hzW g hanti ⟨r.1 + 1, by omega⟩
          dsimp only at hle; omega)
      have heq1 : Fintype.card V - 2 - 1 = Fintype.card V - 3 := by omega
      have heq2 : Fintype.card V - 2 + 1 - W.card = Fintype.card V - 1 - W.card := by omega
      rwa [heq1, heq2] at h
    have hW_ne_ch : ∀ w ∈ W, ∀ hT : ({x, z, w} : Finset V).card = 3,
        G₁.choice {x, z, w} hT ≠ s(x, z) := fun w hw hT ↦ by
      have h := (Finset.mem_filter.mp hw).2; simpa [hT] using h
    have hcons := G₁.mul_tcmWeight_consolidatePair_sub hzx.symm W hxW hzW hW_ne_ch α
    have hsum_tr : ∑ w ∈ W, α ^ G₁.tripleChoiceMult x z w = ∑ w ∈ W, α ^ G₁.edgeMult z w := by
      refine Finset.sum_congr rfl fun w hwW ↦ ?_
      have hws := (Finset.mem_filter.mp hwW).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have h3 := card_triple_insert hzx.symm hws.1 hws.2
      rw [G₁.tripleChoiceMult_eq h3, hW_ch w hwW h3, ← edgeMult_def]
    rw [hW_card, hsum_tr] at hcons
    have hexp1 : α * α ^ G₁.edgeMult x z = α ^ (Fintype.card V - 1 - W.card) := by
      have heq : G₁.edgeMult x z + 1 = Fintype.card V - 1 - W.card := by omega
      rw [← heq, pow_succ]; ring
    have hexp2 : α ^ (Fintype.card V - 2) = α ^ (Fintype.card V - 3) * α := by
      rw [show Fintype.card V - 2 = (Fintype.card V - 3) + 1 by omega, pow_succ]
    have hpos_gain : 0 < α * (α ^ (Fintype.card V - 2) - α ^ G₁.edgeMult x z) -
        ((α - 1) * α ^ (Fintype.card V - 3) +
          (α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 1 - W.card))) := by
      have hfac : α * (α ^ (Fintype.card V - 2) - α ^ G₁.edgeMult x z) -
          ((α - 1) * α ^ (Fintype.card V - 3) +
            (α ^ (Fintype.card V - 2) - α ^ (Fintype.card V - 1 - W.card))) =
          α ^ (Fintype.card V - 3) * (α - 1) ^ 2 := by
        rw [mul_sub, hexp1, hexp2]; ring
      rw [hfac]
      exact mul_pos (pow_pos hα0 _) (sq_pos_of_pos (by linarith))
    have hmul_pos : 0 < α * ((G₁.consolidatePair x z hzx.symm W).tcmWeight α - G₁.tcmWeight α) := by
      linarith
    have hle_ext := (G₁.isExtremal_iff_le α).mp hG₁_ext (G₁.consolidatePair x z hzx.symm W)
    have hmul_le : α * ((G₁.consolidatePair x z hzx.symm W).tcmWeight α - G₁.tcmWeight α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · -- **Case 2.2**: `z` is NOT in any closed set of size 3, so `C = {z, z'}` has size 2.
    have hC2 : C.ncard = 2 := by
      rcases hC23 with h2 | h3
      · exact h2
      · exact absurd ⟨C, hC, h3, hzC⟩ hz3
    obtain ⟨z', hzz', hC_eq⟩ : ∃ z' : V, z ≠ z' ∧ C = {z, z'} := by
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hC2
      rcases hzC with rfl | rfl
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Set.pair_comm a z⟩
    have hC_zz' : G.IsClosedSet ({z, z'} : Set V) := hC_eq ▸ hC
    have hx_ne_z' : x ≠ z' := fun h ↦ hxC (by simp [hC_eq, h])
    have hmxz_le3 := edgeMult_le_card_sub_three_of_mem_uncovered hxS hV3 hzx
    have hmxz_ne3 := hno_shrink x hxS z z' hzz' hC_zz'
    have hmxz_le4 : G.edgeMult x z ≤ Fintype.card V - 4 := by omega
    let W := (Finset.univ \ {x, z}).filter fun w ↦
      if h : ({x, z, w} : Finset V).card = 3 then G.choice {x, z, w} h ≠ s(x, z) else False
    have hW_card : G.edgeMult x z + W.card = Fintype.card V - 2 :=
      G.edgeMult_add_card_nonChoice hzx.symm
    have hz'_W : z' ∈ W := by
      have h3 := card_triple_insert hzx.symm hx_ne_z'.symm hzz'.symm
      have hc : G.choice {x, z, z'} h3 = s(z, z') :=
        hC_zz' {x, z, z'} h3 z z' x (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp [hzx.symm, hx_ne_z']) hzz'
      have hne : s(z, z') ≠ s(x, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hzx h1; exact hx_ne_z'.symm h2]
      exact Finset.mem_filter.mpr ⟨by simp [hx_ne_z'.symm, hzz'.symm], by simp [h3, hc, hne]⟩
    have hV4 : 4 ≤ Fintype.card V := by
      by_contra hlt
      have hV_eq3 : Fintype.card V = 3 := by omega
      omega
    let W' := W.erase z'
    have hW'_card : W'.card = W.card - 1 := Finset.card_erase_of_mem hz'_W
    have hW'_pos : 1 ≤ W'.card := by omega
    have hW_ch : ∀ w ∈ W, ∀ hT : ({x, z, w} : Finset V).card = 3,
        G.choice {x, z, w} hT = s(z, w) := by
      intro w hwW hT
      have hws := (Finset.mem_filter.mp hwW).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have hwx : w ≠ x := hws.1
      have hwz : w ≠ z := hws.2
      have hne := (Finset.mem_filter.mp hwW).2; simp only [hT, ↓reduceDIte] at hne
      rcases G.choice_triple_cases hzx.symm hwx.symm hwz.symm hT with hc | hc | hc
      · exact absurd hc hne
      · exfalso
        have h3' := card_triple_insert hwx.symm hzx hwz.symm
        have heq : ({x, w, z} : Finset V) = {x, z, w} :=
          congrArg (insert x) (Finset.pair_comm w z)
        have hc' : G.choice {x, w, z} h3' = s(x, w) := (G.choice_eq_of_eq h3' hT heq).trans hc
        have hlt := ((isExtremal_choice_eq_iff hα1 hG hwx.symm hzx.symm hwz h3').mpr hc').1
        have hle := hz_max w (Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩)
        omega
      · exact hc
    have hW'_disj_closed : ∀ w ∈ W',
        ∃ C' : Set V, G.IsClosedSet C' ∧ (C'.ncard = 2 ∨ C'.ncard = 3) ∧
          w ∈ C' ∧ Disjoint ({z, z'} : Set V) C' := by
      intro w hwW'
      have hwz' : w ≠ z' := (Finset.mem_erase.mp hwW').1
      have hwW : w ∈ W := (Finset.mem_erase.mp hwW').2
      have hws := (Finset.mem_filter.mp hwW).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have hw_cov := hother_cov w hws.1
      rw [mem_uncoveredVertices_iff] at hw_cov
      push Not at hw_cov
      obtain ⟨C', hC', hC'23, hwC'⟩ := hw_cov
      refine ⟨C', hC', hC'23, hwC', ?_⟩
      rcases disjoint_or_subset_or_subset_of_isClosedSet hC_zz' hC' with hd | hsub | hsub
      · exact hd
      · exfalso
        rcases hC'23 with h2 | h3
        · have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hzz', h2])
          have : w ∈ ({z, z'} : Set V) := heq ▸ hwC'
          rcases this with rfl | rfl <;> [exact hws.2 rfl; exact hwz' rfl]
        · exact hz3 ⟨C', hC', h3, hsub (by simp)⟩
      · exfalso
        have : w ∈ ({z, z'} : Set V) := hsub hwC'
        rcases this with rfl | rfl <;> [exact hws.2 rfl; exact hwz' rfl]
    have hW'_le4 : ∀ w ∈ W', G.edgeMult z w ≤ Fintype.card V - 4 := by
      intro w hwW'
      obtain ⟨C', hC', hC'23, hwC', hdisj_CC'⟩ := hW'_disj_closed w hwW'
      have hle := edgeMult_cross_le_of_disjoint_isClosedSet hC_zz' hC' hdisj_CC'
        (by simp : z ∈ ({z, z'} : Set V)) hwC'
      rw [Set.ncard_pair hzz'] at hle
      omega
    have hV5 : 5 ≤ Fintype.card V := by
      obtain ⟨w, hwW'⟩ := Finset.card_pos.mp hW'_pos
      obtain ⟨C', hC', hC'23, _, hdisj_CC'⟩ := hW'_disj_closed w hwW'
      have hxC' : x ∉ C' := (G.mem_uncoveredVertices_iff x).mp hxS C' hC' hC'23
      have hdisj_fin : Disjoint ({x, z, z'} : Finset V) C'.toFinset := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huC' : u ∈ C' := Set.mem_toFinset.mp hu2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact hxC' huC'
        · exact hdisj_CC'.notMem_of_mem_left (by simp) huC'
        · exact hdisj_CC'.notMem_of_mem_left (by simp) huC'
      have h3_xzz' := card_triple_insert hzx.symm hx_ne_z'.symm hzz'.symm
      have hle := Finset.card_le_univ ({x, z, z'} ∪ C'.toFinset)
      rw [Finset.card_union_of_disjoint hdisj_fin, h3_xzz',
        ← Set.ncard_eq_toFinset_card' C'] at hle
      omega
    obtain ⟨g, hanti⟩ := exists_antitone_equiv W' (G.edgeMult z)
    have hzW' : z ∉ W' := fun h ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1; simp at this
    have hxW' : x ∉ W' := fun h ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1; simp at this
    have hanti_shift : ∀ r : Fin W'.card,
        G.edgeMult z (g r).1 ≤ Fintype.card V - 3 - r.1 := by
      intro r
      let t := G.edgeMult z (g r).1
      let F := (Finset.univ.erase z).filter fun y ↦ t ≤ G.edgeMult z y
      have hle : F.card ≤ Fintype.card V - 1 - t :=
        card_filter_edgeMult_ge_le_of_isExtremal hα1 hG z t
      let S : Finset (Fin W'.card) := Finset.univ.filter fun j ↦ j.1 ≤ r.1
      have hS_card : S.card = r.1 + 1 := by
        have hbij : S.card = (Finset.range (r.1 + 1)).card :=
          Finset.card_bij (fun j _ ↦ j.1)
            (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩,
              rfl⟩)
        rw [hbij, Finset.card_range]
      have hz'_in_F : z' ∈ F := by
        have hmzz' : G.edgeMult z z' = Fintype.card V - 2 := (G.isClosedSet_pair_iff hzz').mp hC_zz'
        have ht_le : t ≤ Fintype.card V - 2 :=
          G.edgeMult_le_card_sub_two (fun h ↦ hzW' (h ▸ (g r).2))
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzz'.symm, Finset.mem_univ _⟩, by omega⟩
      have hz'_not_img : z' ∉ S.image (fun j ↦ (g j).1) := by
        intro hmem
        obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_erase.mp (g j).2).1 hj_eq
      have hsub : insert z' (S.image (fun j ↦ (g j).1)) ⊆ F := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hz'_in_F
        · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hy'
          have hjr : j ≤ r := Fin.le_def.mpr (Finset.mem_filter.mp hjS).2
          have hne : (g j).1 ≠ z := fun h ↦ hzW' (h ▸ (g j).2)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hanti j r hjr⟩
      have hcard_le : r.1 + 2 ≤ F.card := by
        have h := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz'_not_img,
          Finset.card_image_of_injective S (fun j₁ j₂ h ↦ g.injective (Subtype.ext h)),
          hS_card] at h
        omega
      have ht_le : t ≤ Fintype.card V - 2 :=
        G.edgeMult_le_card_sub_two (fun h ↦ hzW' (h ▸ (g r).2))
      omega
    have hW'_ne_ch : ∀ w ∈ W', ∀ hT : ({x, z, w} : Finset V).card = 3,
        G.choice {x, z, w} hT ≠ s(x, z) := fun w hw hT ↦ by
      have h := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2; simpa [hT] using h
    have hcons := G.mul_tcmWeight_consolidatePair_sub hzx.symm W' hxW' hzW' hW'_ne_ch α
    have hsum_tr : ∑ w ∈ W', α ^ G.tripleChoiceMult x z w = ∑ w ∈ W', α ^ G.edgeMult z w := by
      refine Finset.sum_congr rfl fun w hwW' ↦ ?_
      have hwW := (Finset.mem_erase.mp hwW').2
      have hws := (Finset.mem_filter.mp hwW).1
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hws
      have h3 := card_triple_insert hzx.symm hws.1 hws.2
      rw [G.tripleChoiceMult_eq h3, hW_ch w hwW h3, ← edgeMult_def]
    have hsum_W'_bound : (α - 1) * ∑ w ∈ W', α ^ G.edgeMult z w ≤
        (α - 1) * α ^ (Fintype.card V - 4) +
          (α ^ (Fintype.card V - 3) - α ^ (Fintype.card V - 2 - W'.card)) := by
      have hsum_eq : ∑ w ∈ W', α ^ G.edgeMult z w =
          ∑ r : Fin W'.card, α ^ G.edgeMult z (g r).1 := by
        rw [← Finset.sum_attach W' (fun w ↦ α ^ G.edgeMult z w)]
        exact (Equiv.sum_comp g (fun y : W' ↦ α ^ G.edgeMult z y.1)).symm
      rw [hsum_eq]
      have h := geom_shifted_bound hα1 (M := Fintype.card V - 3) (k := W'.card) hW'_pos
        (by omega) (a := fun r ↦ G.edgeMult z (g r).1)
        (by have := hW'_le4 _ (g ⟨0, hW'_pos⟩).2; omega)
        (fun r ↦ by
          have hle := hanti_shift ⟨r.1 + 1, by omega⟩
          dsimp only at hle; omega)
      have heq1 : Fintype.card V - 3 - 1 = Fintype.card V - 4 := by omega
      have heq2 : Fintype.card V - 3 + 1 - W'.card = Fintype.card V - 2 - W'.card := by omega
      rwa [heq1, heq2] at h
    have hmxz_add : G.edgeMult x z + W'.card = Fintype.card V - 3 := by omega
    rw [hmxz_add, hsum_tr] at hcons
    have hexp1 : α * α ^ G.edgeMult x z = α ^ (Fintype.card V - 2 - W'.card) := by
      have heq : G.edgeMult x z + 1 = Fintype.card V - 2 - W'.card := by omega
      rw [← heq, pow_succ]; ring
    have hexp2 : α ^ (Fintype.card V - 3) = α ^ (Fintype.card V - 4) * α := by
      rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega, pow_succ]
    have hpos_gain : 0 < α * (α ^ (Fintype.card V - 3) - α ^ G.edgeMult x z) -
        ((α - 1) * α ^ (Fintype.card V - 4) +
          (α ^ (Fintype.card V - 3) - α ^ (Fintype.card V - 2 - W'.card))) := by
      have hfac : α * (α ^ (Fintype.card V - 3) - α ^ G.edgeMult x z) -
          ((α - 1) * α ^ (Fintype.card V - 4) +
            (α ^ (Fintype.card V - 3) - α ^ (Fintype.card V - 2 - W'.card))) =
          α ^ (Fintype.card V - 4) * (α - 1) ^ 2 := by
        rw [mul_sub, hexp1, hexp2]; ring
      rw [hfac]
      exact mul_pos (pow_pos hα0 _) (sq_pos_of_pos (by linarith))
    have hmul_pos : 0 < α * ((G.consolidatePair x z hzx.symm W').tcmWeight α - G.tcmWeight α) := by
      linarith
    have hle_ext := hmax (G.consolidatePair x z hzx.symm W')
    have hmul_le : α * ((G.consolidatePair x z hzx.symm W').tcmWeight α - G.tcmWeight α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- Proposition 4.7 (type-generic form, `mainr_3.tex:668`): for every finite vertex type `V` with
`2 ≤ |V|` and every real base `2 ≤ α`, there exists an extremal TCM `G` on `V` such that every
vertex of `G` belongs to a closed set of size 2 or 3. -/
theorem exists_extremal_closedSet_two_or_three_type (hV2 : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 2 ≤ α) :
    ∃ G : TCM V, G.IsExtremal α ∧
      ∀ x : V, ∃ C : Set V, G.IsClosedSet C ∧ (C.ncard = 2 ∨ C.ncard = 3) ∧ x ∈ C := by
  classical
  have hα1 : 1 < α := by linarith
  let Ext : Finset (TCM V) := Finset.univ.filter fun G ↦ G.IsExtremal α
  have hExt_ne : Ext.Nonempty := by
    obtain ⟨G₀, hG₀⟩ := exists_extremal_tcm (Fintype.card V) α
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨G₀.comap e.toEmbedding, ?_⟩
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isExtremal_comap_equiv, isExtremal_iff_le]
    intro H
    rw [hG₀]
    exact tcmWeight_le_maxTCMWeight H α
  obtain ⟨G, hG_mem, hG_min⟩ := Ext.exists_min_image (fun H ↦ H.uncoveredVertices.card) hExt_ne
  have hG_ext : G.IsExtremal α := (Finset.mem_filter.mp hG_mem).2
  have hno_shrink : ∀ x ∈ G.uncoveredVertices, ∀ a b : V, a ≠ b →
      G.IsClosedSet ({a, b} : Set V) → G.edgeMult x a ≠ Fintype.card V - 3 := by
    intro x hx a b hab hS hmult
    obtain ⟨hGa_ext, _, hGa_uncov⟩ :=
      isExtremal_and_uncoveredVertices_cloneClosedPair hα1 hG_ext hx hab hS hmult
    have hGa_mem : G.cloneClosedPair a b hab ∈ Ext := by simp [Ext, hGa_ext]
    have hle := hG_min _ hGa_mem
    rw [hGa_uncov] at hle
    have hlt := Finset.card_erase_lt_of_mem hx
    omega
  have hcard0 : G.uncoveredVertices.card = 0 := by
    by_contra hne0
    by_cases h1 : G.uncoveredVertices.card = 1
    · exact not_card_uncovered_eq_one_of_no_shrink hα hG_ext hV2 h1 hno_shrink
    · exact not_two_le_card_uncovered_of_no_shrink hα hG_ext (by omega) hno_shrink
  have hemp : G.uncoveredVertices = ∅ := Finset.card_eq_zero.mp hcard0
  refine ⟨G, hG_ext, fun x ↦ ?_⟩
  have hnot : x ∉ G.uncoveredVertices := hemp ▸ Finset.notMem_empty x
  rw [mem_uncoveredVertices_iff] at hnot
  push Not at hnot
  exact hnot

/-- Proposition 4.7 (`mainr_3.tex:668`): for every `2 ≤ m` and `2 ≤ α`, there exists an extremal
TCM `G` on `Fin m` (`w(G, α) = H(m, α)`) such that every vertex of `G` belongs to a closed set of
size 2 or 3. -/
theorem exists_extremal_closedSet_two_or_three {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    ∃ G : TCM (Fin m), G.tcmWeight α = maxTCMWeight m α ∧
      ∀ x : Fin m, ∃ C : Set (Fin m), G.IsClosedSet C ∧ (C.ncard = 2 ∨ C.ncard = 3) ∧ x ∈ C := by
  obtain ⟨G, hG, hcov⟩ := exists_extremal_closedSet_two_or_three_type (V := Fin m) (by simpa) hα
  obtain ⟨G₀, hG₀⟩ := exists_extremal_tcm m α
  have hGw : G.tcmWeight α = maxTCMWeight m α :=
    le_antisymm (tcmWeight_le_maxTCMWeight G α) (hG₀ ▸ (G.isExtremal_iff_le α).mp hG G₀)
  exact ⟨G, hGw, hcov⟩

/-- Corollary of Proposition 4.7: when `4 ≤ |V|` and every vertex of `G` belongs to a closed set of
size 2 or 3, every maximal closed set in `G.maximalClosedSetPartition` has size at least 2. -/
theorem two_le_card_of_mem_maximalClosedSetPartition [DecidableEq V] {G : TCM V}
    (hV : 4 ≤ Fintype.card V)
    (hcov : ∀ x : V, ∃ C : Set V, G.IsClosedSet C ∧ (C.ncard = 2 ∨ C.ncard = 3) ∧ x ∈ C)
    {A : Finset V} (hA : A ∈ (G.maximalClosedSetPartition (by omega)).parts) :
    2 ≤ A.card := by
  rw [mem_maximalClosedSetPartition_iff] at hA
  obtain ⟨x, hxA⟩ := hA.nonempty (by omega)
  obtain ⟨C, hC, hC23, hxC⟩ := hcov x
  have hC_ne_univ : C ≠ Set.univ := by
    intro huniv
    have hnc := congrArg Set.ncard huniv
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hnc
    omega
  have hsub : C ⊆ (A : Set V) := by
    rcases closedSet_subset_or_subset hC hA.1 ⟨x, hxC, hxA⟩ with h | h
    · exact h
    · rw [hA.2.2 C hC hC_ne_univ h]
  have hle : C.ncard ≤ (A : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  omega

/-- Existence of an extremal TCM on `Fin m` (`4 ≤ m`, `2 ≤ α`) whose maximal closed sets all have
size at least 2. -/
theorem exists_extremal_maximalClosedSets_two_le {m : ℕ} (hm : 4 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    ∃ G : TCM (Fin m), G.tcmWeight α = maxTCMWeight m α ∧
      ∀ A ∈ (G.maximalClosedSetPartition (by simpa using (by omega : 2 ≤ m))).parts,
        2 ≤ A.card := by
  obtain ⟨G, hG, hcov⟩ := exists_extremal_closedSet_two_or_three (by omega : 2 ≤ m) hα
  exact ⟨G, hG, fun A hA ↦
    two_le_card_of_mem_maximalClosedSetPartition (by simpa using hm) hcov hA⟩

end SizeAtLeastTwo

end TCM

end Papers.arxiv_2312_11446
