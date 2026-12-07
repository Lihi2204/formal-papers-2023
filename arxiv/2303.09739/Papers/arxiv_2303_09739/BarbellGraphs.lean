/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v1 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2303_09739.LollipopGraphs

/-!
# Spectral Realizations and Strong Spectral Property Analysis on Generalized Barbell Graphs

This module formalizes the generalized barbell spectral characterization of Section 2
(`main.tex:330-384`):

1. **Generalized barbell spectral characterization** (`exists_mem_symmPattern_genBarbellGraph_iff`,
   Theorem 2.2, `main.tex:379`): for $k_1, k_2 \ge 2$ and $|\Lambda| = k_1 + p + k_2$, $\Lambda$
   is realized by a matrix $A \in \mathcal{S}(B_{k_1,p,k_2})$ if and only if $\Lambda$ has at
   least $p + 4$ distinct elements.
2. **SSP sufficiency when $k_1 = 2$ or $k_2 = 2$**
   (`exists_mem_symmPattern_genBarbellGraph_ssp_of_two`): whenever either clique has order $2$,
   $B_{k_1,p,k_2}$ reduces to a lollipop graph so every realizing matrix automatically satisfies
   `HasStrongSpectralProperty`.
3. **SSP obstruction on $B_{4,0,4}$** (`not_exists_ssp_genBarbellGraph_four_zero_four`): for
   $\Lambda_0 = \{0, 0, 0, 0, 0, 1, 2, 3\}$ ($8 = 4 + 0 + 4$ elements, $4 = 0 + 4$ distinct),
   $\Lambda_0$ is realized in $\mathcal{S}(B_{4,0,4})$ yet **no** realizing matrix in
   $\mathcal{S}(B_{4,0,4})$ satisfies `HasStrongSpectralProperty`.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open scoped Matrix

/-! ### Distinct Eigenvalue Lower Bound and Spectral Realization on Barbell Graphs -/

/-- Every matrix $A \in \mathcal{S}(B_{k_1,p,k_2})$ ($k_1, k_2 \ge 2$) has at least $p + 4$
distinct eigenvalues. -/
theorem genBarbellGraph_distinctEigenvalueCount_ge {k₁ p k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {A : Matrix (Fin k₁ ⊕ Fin p ⊕ Fin k₂) (Fin k₁ ⊕ Fin p ⊕ Fin k₂) ℝ}
    (hA : A ∈ (genBarbellGraph k₁ p k₂).symmPattern ℝ) :
    p + 4 ≤ distinctEigenvalueCount A := by
  let ℓ : Fin k₁ ⊕ Fin p ⊕ Fin k₂ → ℕ
    | .inl i => if i.1 = 0 then 0 else 1
    | .inr (.inl j) => j.1 + 2
    | .inr (.inr j) => if j.1 = 0 then p + 2 else p + 3
  let w : Fin (p + 4) → Fin k₁ ⊕ Fin p ⊕ Fin k₂ := fun r ↦
    if hr0 : r.1 = 0 then .inl ⟨0, by omega⟩
    else if hr1 : r.1 = 1 then .inl ⟨k₁ - 1, by omega⟩
    else if hrp : r.1 < p + 2 then .inr (.inl ⟨r.1 - 2, by omega⟩)
    else if hrp2 : r.1 = p + 2 then .inr (.inr ⟨0, by omega⟩)
    else .inr (.inr ⟨1, by omega⟩)
  have hw0 : w ⟨0, by omega⟩ = .inl ⟨0, by omega⟩ := by simp [w]
  have hw1 : w ⟨1, by omega⟩ = .inl ⟨k₁ - 1, by omega⟩ := by simp [w]
  have hw_mid : ∀ (s : ℕ) (hs : s < p + 4) (h2 : 2 ≤ s) (hp : s < p + 2),
      w ⟨s, hs⟩ = .inr (.inl ⟨s - 2, by omega⟩) := by
    intro s hs h2 hp
    have h0 : ¬(s = 0) := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)
    have h1 : ¬(s = 1) := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
    simp [w, h0, h1, hp]
  have hwp2 : w ⟨p + 2, by omega⟩ = .inr (.inr ⟨0, by omega⟩) := by
    have h1 : ¬(p + 2 = 1) := by omega
    simp [w, h1]
  have hwp3 : w ⟨p + 3, by omega⟩ = .inr (.inr ⟨1, by omega⟩) := by
    have h1 : ¬(p + 3 = 1) := by omega
    have hnlt : ¬(p + 3 < p + 2) := by omega
    simp [w, h1, hnlt]
  refine distinctEigenvalueCount_ge_of_levelWalk hA (p + 3) ℓ ?_ w ?_ ?_ ?_
  · rintro (i | (i | i)) (j | (j | j)) hadj
    · simp only [ℓ]
      split_ifs <;> omega
    · change i.1 + 1 = k₁ ∧ j.1 = 0 at hadj
      have hi0 : i.1 ≠ 0 := by omega
      simp [ℓ, hi0, hadj.2]
    · change p = 0 ∧ i.1 + 1 = k₁ ∧ j.1 = 0 at hadj
      have hi0 : i.1 ≠ 0 := by omega
      simp [ℓ, hi0, hadj.1, hadj.2.2]
    · change j.1 + 1 = k₁ ∧ i.1 = 0 at hadj
      simp only [ℓ]
      split_ifs <;> omega
    · change (SimpleGraph.pathGraph p).Adj i j at hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      simp only [ℓ]
      omega
    · change i.1 + 1 = p ∧ j.1 = 0 at hadj
      simp only [ℓ, hadj.2, ↓reduceIte]
      omega
    · change p = 0 ∧ j.1 + 1 = k₁ ∧ i.1 = 0 at hadj
      simp only [ℓ]
      split_ifs <;> omega
    · change j.1 + 1 = p ∧ i.1 = 0 at hadj
      simp only [ℓ, hadj.2, ↓reduceIte]
      omega
    · simp only [ℓ]
      split_ifs <;> omega
  · intro r
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq, hw0]
      simp [ℓ]
    · by_cases hr1 : r.1 = 1
      · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
        have hk0 : ¬(k₁ - 1 = 0) := by omega
        rw [hr_eq, hw1]
        simp [ℓ, hk0]
      · by_cases hrp : r.1 < p + 2
        · have hr_eq : r = ⟨r.1, r.2⟩ := rfl
          rw [hr_eq, hw_mid r.1 r.2 (by omega) hrp]
          simp only [ℓ]
          omega
        · by_cases hrp2 : r.1 = p + 2
          · have hr_eq : r = ⟨p + 2, by omega⟩ := Fin.ext hrp2
            rw [hr_eq, hwp2]
            simp [ℓ]
          · have hr3 : r.1 = p + 3 := by omega
            have hr_eq : r = ⟨p + 3, by omega⟩ := Fin.ext hr3
            rw [hr_eq, hwp3]
            simp [ℓ]
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [hw0, hw1]
      change (⟨0, by omega⟩ : Fin k₁) ≠ ⟨k₁ - 1, by omega⟩
      intro h
      have hv := Fin.mk.inj h
      omega
    · by_cases hr1 : r = 1
      · subst hr1
        rw [hw1]
        by_cases hp0 : p = 0
        · subst hp0
          have heq2 : (⟨1 + 1, by omega⟩ : Fin (0 + 4)) = ⟨0 + 2, by omega⟩ := rfl
          rw [heq2, hwp2]
          exact ⟨rfl, by dsimp; omega, rfl⟩
        · rw [hw_mid 2 (by omega) (by omega) (by omega)]
          exact ⟨by dsimp; omega, rfl⟩
      · by_cases hrp1 : r + 1 < p + 2
        · rw [hw_mid r (by omega) (by omega) (by omega),
            hw_mid (r + 1) (by omega) (by omega) hrp1]
          change (SimpleGraph.pathGraph p).Adj _ _
          rw [SimpleGraph.pathGraph_adj]
          left
          dsimp
          omega
        · by_cases hrp2 : r + 1 = p + 2
          · have heq2 : (⟨r + 1, by omega⟩ : Fin (p + 4)) = ⟨p + 2, by omega⟩ := Fin.ext hrp2
            rw [hw_mid r (by omega) (by omega) (by omega), heq2, hwp2]
            exact ⟨by dsimp; omega, rfl⟩
          · have hr_eq_p2 : r = p + 2 := by omega
            have hr1_eq_p3 : r + 1 = p + 3 := by omega
            have heq1 : (⟨r, by omega⟩ : Fin (p + 4)) = ⟨p + 2, by omega⟩ := Fin.ext hr_eq_p2
            have heq2 : (⟨r + 1, by omega⟩ : Fin (p + 4)) = ⟨p + 3, by omega⟩ := Fin.ext hr1_eq_p3
            rw [heq1, heq2, hwp2, hwp3]
            change (⟨0, by omega⟩ : Fin k₂) ≠ ⟨1, by omega⟩
            intro h
            have hv := Fin.mk.inj h
            omega
  · intro r hr z hadj hℓz
    by_cases hr0 : r = 0
    · subst hr0
      rw [hw0]
      rcases z with i | (j | j)
      · by_cases hi0 : i.1 = 0
        · exact congr_arg Sum.inl (Fin.ext hi0)
        · simp only [ℓ, hi0, ↓reduceIte] at hℓz
          omega
      · simp only [ℓ] at hℓz
        omega
      · simp only [ℓ] at hℓz
        split_ifs at hℓz <;> omega
    · by_cases hr1 : r = 1
      · subst hr1
        rw [hw1]
        by_cases hp0 : p = 0
        · subst hp0
          have heq2 : (⟨1 + 1, by omega⟩ : Fin (0 + 4)) = ⟨0 + 2, by omega⟩ := rfl
          rw [heq2, hwp2] at hadj
          rcases z with i | (j | j)
          · change 0 = 0 ∧ i.1 + 1 = k₁ ∧ 0 = 0 at hadj
            exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
          · exact Fin.elim0 j
          · change j ≠ ⟨0, by omega⟩ at hadj
            have hj0 : j.1 ≠ 0 := fun h ↦ hadj (Fin.ext h)
            simp only [ℓ, hj0, ↓reduceIte] at hℓz
            omega
        · rw [hw_mid 2 (by omega) (by omega) (by omega)] at hadj
          rcases z with i | (j | j)
          · change i.1 + 1 = k₁ ∧ 0 = 0 at hadj
            exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
          · change (SimpleGraph.pathGraph p).Adj j ⟨0, by omega⟩ at hadj
            rw [SimpleGraph.pathGraph_adj] at hadj
            simp only [ℓ] at hℓz
            dsimp at hadj
            omega
          · simp only [ℓ] at hℓz
            split_ifs at hℓz <;> omega
      · by_cases hrp1 : r + 1 < p + 2
        · rw [hw_mid r (by omega) (by omega) (by omega)]
          rw [hw_mid (r + 1) (by omega) (by omega) hrp1] at hadj
          rcases z with i | (j | j)
          · change i.1 + 1 = k₁ ∧ r + 1 - 2 = 0 at hadj
            omega
          · change (SimpleGraph.pathGraph p).Adj j ⟨r + 1 - 2, by omega⟩ at hadj
            rw [SimpleGraph.pathGraph_adj] at hadj
            simp only [ℓ] at hℓz
            dsimp at hadj
            exact congr_arg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
          · simp only [ℓ] at hℓz
            split_ifs at hℓz <;> omega
        · by_cases hrp2 : r + 1 = p + 2
          · have heq2 : (⟨r + 1, by omega⟩ : Fin (p + 4)) = ⟨p + 2, by omega⟩ := Fin.ext hrp2
            rw [hw_mid r (by omega) (by omega) (by omega)]
            rw [heq2, hwp2] at hadj
            rcases z with i | (j | j)
            · change p = 0 ∧ i.1 + 1 = k₁ ∧ 0 = 0 at hadj
              omega
            · change j.1 + 1 = p ∧ 0 = 0 at hadj
              exact congr_arg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
            · change j ≠ ⟨0, by omega⟩ at hadj
              have hj0 : j.1 ≠ 0 := fun h ↦ hadj (Fin.ext h)
              simp only [ℓ, hj0, ↓reduceIte] at hℓz
              omega
          · have hr_eq_p2 : r = p + 2 := by omega
            have hr1_eq_p3 : r + 1 = p + 3 := by omega
            have heq1 : (⟨r, by omega⟩ : Fin (p + 4)) = ⟨p + 2, by omega⟩ := Fin.ext hr_eq_p2
            have heq2 : (⟨r + 1, by omega⟩ : Fin (p + 4)) = ⟨p + 3, by omega⟩ := Fin.ext hr1_eq_p3
            rw [heq1, hwp2]
            rw [heq2, hwp3] at hadj
            rcases z with i | (j | j)
            · change p = 0 ∧ i.1 + 1 = k₁ ∧ 1 = 0 at hadj
              omega
            · change j.1 + 1 = p ∧ 1 = 0 at hadj
              omega
            · change j ≠ ⟨1, by omega⟩ at hadj
              by_cases hj0 : j.1 = 0
              · exact congr_arg (Sum.inr ∘ Sum.inr) (Fin.ext hj0)
              · simp only [ℓ, hj0, ↓reduceIte] at hℓz
                omega

/-- **Generalized Barbell Graph Spectral Characterization**: for $k_1 \ge 2$, $k_2 \ge 2$,
$p \ge 0$, and any multiset $\Lambda$ of $k_1 + p + k_2$ real numbers, $\Lambda$ is the spectrum of
a matrix $A \in \mathcal{S}(B_{k_1,p,k_2})$ if and only if $\Lambda$ contains at least $p + 4$
distinct elements. -/
theorem exists_mem_symmPattern_genBarbellGraph_iff {k₁ p k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (Λ : Multiset ℝ) (hcard : Λ.card = k₁ + p + k₂) :
    (∃ A ∈ (genBarbellGraph k₁ p k₂).symmPattern ℝ, symmSpectrum A = Λ) ↔
      p + 4 ≤ Λ.toFinset.card := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact genBarbellGraph_distinctEigenvalueCount_ge hk₁ hk₂ hA
  · intro hdist
    rcases extract_strictAnti_subset Λ hdist with ⟨α, U_tot, hα, hαU, hUtot_card⟩
    let L_tot : List ℝ := U_tot.sort (· ≤ ·)
    have hL_len : L_tot.length = (k₁ - 2) + (k₂ - 2) := by
      rw [Multiset.length_sort, hUtot_card, hcard]
      omega
    let U₁ : Multiset ℝ := (L_tot.take (k₁ - 2) : Multiset ℝ)
    let U₂ : Multiset ℝ := (L_tot.drop (k₁ - 2) : Multiset ℝ)
    have hU₁₂_sum : U₁ + U₂ = U_tot := by
      have happ := congr_arg (fun l : List ℝ ↦ (l : Multiset ℝ))
        (List.take_append_drop (k₁ - 2) L_tot)
      rw [← Multiset.coe_add] at happ
      exact happ.trans (Multiset.sort_eq U_tot (· ≤ ·))
    have hU₁_card : U₁.card = k₁ - 2 := by
      simp [U₁, List.length_take, hL_len]
    have hU₂_card : U₂.card = k₂ - 2 := by
      simp [U₂, List.length_drop, hL_len]
    let c₁ : ℝ := if h : U₁ = 0 then 0 else (Multiset.exists_mem_of_ne_zero h).choose
    let c₂ : ℝ := if h : U₂ = 0 then 0 else (Multiset.exists_mem_of_ne_zero h).choose
    have hc₁_mem : 2 ≤ k₁ - 1 → c₁ ∈ U₁ := by
      intro h3
      have hne : U₁ ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hU₁_card
        omega
      simp only [c₁, hne, ↓reduceDIte]
      exact (Multiset.exists_mem_of_ne_zero hne).choose_spec
    have hc₂_mem : 2 ≤ k₂ - 1 → c₂ ∈ U₂ := by
      intro h3
      have hne : U₂ ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hU₂_card
        omega
      simp only [c₂, hne, ↓reduceDIte]
      exact (Multiset.exists_mem_of_ne_zero hne).choose_spec
    rcases exists_isJacobiMatrix_avoiding_leaves (m := p + 4) (by omega) α hα c₁ c₂ with
      ⟨J, hJ, hJ_spec, hJ0_ne, hJlast_ne⟩
    let idx0 : Fin (p + 4) := ⟨0, by omega⟩
    let idxL : Fin (p + 4) := ⟨p + 3, by omega⟩
    have hJlast_ne' : J idxL idxL ≠ c₂ := by
      simpa [idxL] using hJlast_ne
    rcases exists_clique_gluing_block (m := k₁ - 1) (by omega) (J idx0 idx0) U₁
      (by rw [hU₁_card]; omega)
      (fun h3 ↦ ⟨c₁, hc₁_mem h3, hJ0_ne.symm⟩) with
      ⟨B₁, u₁, hB₁_pat, hu₁_norm, hu₁_eig, hu₁_nz, hB₁_erase⟩
    rcases exists_clique_gluing_block (m := k₂ - 1) (by omega) (J idxL idxL) U₂
      (by rw [hU₂_card]; omega)
      (fun h3 ↦ ⟨c₂, hc₂_mem h3, hJlast_ne'.symm⟩) with
      ⟨B₂, u₂, hB₂_pat, hu₂_norm, hu₂_eig, hu₂_nz, hB₂_erase⟩
    rw [SimpleGraph.mem_symmPattern_top_iff] at hB₁_pat hB₂_pat
    -- Step 1: glue (B₁, u₁) at leaf `0` of J
    let M₁_core : Matrix (Fin (p + 3)) (Fin (p + 3)) ℝ :=
      Matrix.of fun i j ↦ J i.succ j.succ
    let b₁ : Fin (p + 3) → ℝ := fun i ↦ J i.succ idx0
    let C₁ : Matrix (Fin (p + 3) ⊕ Fin (k₁ - 1)) (Fin (p + 3) ⊕ Fin (k₁ - 1)) ℝ :=
      smigocBlockMatrix M₁_core b₁ u₁ B₁
    let eJ₁ : (Fin (p + 3) ⊕ Unit) ≃ Fin (p + 4) :=
      { toFun := fun x ↦ match x with
          | .inl i => i.succ
          | .inr () => idx0
        invFun := fun y ↦
          if hy : y.1 = 0 then .inr () else .inl ⟨y.1 - 1, by omega⟩
        left_inv := by
          rintro (i | ⟨⟩)
          · have hne : ¬(i.succ.1 = 0) := by dsimp; omega
            simp only [hne, ↓reduceDIte]
            congr 1
          · simp [idx0]
        right_inv := by
          intro y
          by_cases hy : y.1 = 0
          · simp only [hy, ↓reduceDIte]
            exact Fin.ext hy.symm
          · simp only [hy, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega) }
    have hfrom₁ : Matrix.fromBlocks M₁_core (Matrix.of fun i (_ : Unit) ↦ b₁ i)
        (Matrix.of fun (_ : Unit) j ↦ b₁ j) (Matrix.of fun _ _ ↦ J idx0 idx0) =
        J.reindex eJ₁.symm eJ₁.symm := by
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · rfl
      · rfl
      · simp [b₁, eJ₁, hJ.1.apply j.succ idx0]
      · rfl
    have hC₁_spec : symmSpectrum C₁ = (List.ofFn α : Multiset ℝ) + U₁ := by
      rw [symmSpectrum_smigocBlockMatrix M₁_core b₁ (J idx0 idx0) B₁ u₁ hu₁_norm hu₁_eig, hfrom₁]
      change (J.reindex eJ₁.symm eJ₁.symm).charpoly.roots + _ = _
      rw [Matrix.charpoly_reindex]
      change symmSpectrum J + _ = _
      rw [hJ_spec, hB₁_erase]
    have hC₁_symm : C₁.IsSymm := by
      refine Matrix.IsSymm.fromBlocks ?_ ?_ hB₁_pat.1
      · ext i j
        simp only [M₁_core, Matrix.transpose_apply, Matrix.of_apply]
        exact hJ.1.apply i.succ j.succ
      · ext i w
        simp [mul_comm]
    -- Step 2: glue (B₂, u₂) at vertex `.inl ⟨p + 2, _⟩` (corresponding to `idxL = p + 3` of J)
    let end₁ : Fin (p + 3) := ⟨p + 2, by omega⟩
    let M₂_core : Matrix (Fin (p + 2) ⊕ Fin (k₁ - 1)) (Fin (p + 2) ⊕ Fin (k₁ - 1)) ℝ :=
      Matrix.of fun x y ↦
        C₁ (match x with | .inl r => .inl r.castSucc | .inr w => .inr w)
           (match y with | .inl r => .inl r.castSucc | .inr w => .inr w)
    let b₂ : (Fin (p + 2) ⊕ Fin (k₁ - 1)) → ℝ := fun x ↦
      C₁ (match x with | .inl r => .inl r.castSucc | .inr w => .inr w) (.inl end₁)
    let C₂ : Matrix ((Fin (p + 2) ⊕ Fin (k₁ - 1)) ⊕ Fin (k₂ - 1))
        ((Fin (p + 2) ⊕ Fin (k₁ - 1)) ⊕ Fin (k₂ - 1)) ℝ :=
      smigocBlockMatrix M₂_core b₂ u₂ B₂
    let eC₁ : ((Fin (p + 2) ⊕ Fin (k₁ - 1)) ⊕ Unit) ≃ (Fin (p + 3) ⊕ Fin (k₁ - 1)) :=
      { toFun := fun x ↦ match x with
          | .inl (.inl r) => .inl r.castSucc
          | .inl (.inr w) => .inr w
          | .inr () => .inl end₁
        invFun := fun y ↦ match y with
          | .inl s =>
            if hs : s.1 < p + 2 then .inl (.inl ⟨s.1, hs⟩) else .inr ()
          | .inr w => .inl (.inr w)
        left_inv := by
          rintro ((r | w) | ⟨⟩)
          · simp [r.2]
          · rfl
          · have hnlt : ¬(end₁.1 < p + 2) := by dsimp [end₁]; omega
            simp [hnlt]
        right_inv := by
          rintro (s | w)
          · by_cases hs : s.1 < p + 2
            · simp only [hs, ↓reduceDIte]
              rfl
            · simp only [hs, ↓reduceDIte]
              exact congr_arg Sum.inl (Fin.ext (by dsimp [end₁]; omega))
          · rfl }
    have hend_diag : C₁ (.inl end₁) (.inl end₁) = J idxL idxL := by
      simp only [C₁, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁, M₁_core, Matrix.of_apply]
      have hend_succ : end₁.succ = idxL := Fin.ext (by dsimp [end₁, idxL])
      rw [hend_succ]
    have hfrom₂ : Matrix.fromBlocks M₂_core (Matrix.of fun x (_ : Unit) ↦ b₂ x)
        (Matrix.of fun (_ : Unit) y ↦ b₂ y) (Matrix.of fun _ _ ↦ J idxL idxL) =
        C₁.reindex eC₁.symm eC₁.symm := by
      ext x y
      rcases x with (r | w) | ⟨⟩ <;> rcases y with (s | v) | ⟨⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [b₂, eC₁, hC₁_symm.apply (.inl s.castSucc) (.inl end₁)]
      · simp [b₂, eC₁, hC₁_symm.apply (.inr v) (.inl end₁)]
      · simp [eC₁, hend_diag]
    have hC₂_spec : symmSpectrum C₂ = Λ := by
      rw [symmSpectrum_smigocBlockMatrix M₂_core b₂ (J idxL idxL) B₂ u₂ hu₂_norm hu₂_eig, hfrom₂]
      change (C₁.reindex eC₁.symm eC₁.symm).charpoly.roots + _ = Λ
      rw [Matrix.charpoly_reindex]
      change symmSpectrum C₁ + _ = Λ
      rw [hC₁_spec, hB₂_erase, add_assoc, hU₁₂_sum, hαU]
    let eBar : (Fin k₁ ⊕ Fin p ⊕ Fin k₂) ≃ ((Fin (p + 2) ⊕ Fin (k₁ - 1)) ⊕ Fin (k₂ - 1)) :=
      { toFun := fun x ↦ match x with
          | .inl i =>
            if hi : i.1 < k₁ - 1 then .inl (.inr ⟨i.1, hi⟩)
            else .inl (.inl ⟨0, by omega⟩)
          | .inr (.inl j) => .inl (.inl ⟨j.1 + 1, by omega⟩)
          | .inr (.inr j) =>
            if hj0 : j.1 = 0 then .inl (.inl ⟨p + 1, by omega⟩)
            else .inr ⟨j.1 - 1, by omega⟩
        invFun := fun y ↦ match y with
          | .inl (.inl r) =>
            if hr0 : r.1 = 0 then .inl ⟨k₁ - 1, by omega⟩
            else if hrp : r.1 < p + 1 then .inr (.inl ⟨r.1 - 1, by omega⟩)
            else .inr (.inr ⟨0, by omega⟩)
          | .inl (.inr w₁) => .inl ⟨w₁.1, by omega⟩
          | .inr w₂ => .inr (.inr ⟨w₂.1 + 1, by omega⟩)
        left_inv := by
          rintro (i | (j | j))
          · by_cases hi : i.1 < k₁ - 1
            · simp only [hi, ↓reduceDIte]
            · simp only [hi, ↓reduceDIte]
              exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
          · have hne0 : ¬(j.1 + 1 = 0) := by omega
            have hltp : j.1 + 1 < p + 1 := by omega
            simp only [hne0, hltp, ↓reduceDIte]
            exact congr_arg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp))
          · by_cases hj0 : j.1 = 0
            · have hne0 : ¬(p + 1 = 0) := by omega
              have hnlt : ¬(p + 1 < p + 1) := by omega
              simp only [hj0, hne0, hnlt, ↓reduceDIte]
              exact congr_arg (Sum.inr ∘ Sum.inr) (Fin.ext hj0.symm)
            · simp only [hj0, ↓reduceDIte]
              exact congr_arg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
        right_inv := by
          rintro ((r | w₁) | w₂)
          · by_cases hr0 : r.1 = 0
            · have hnlt : ¬((⟨k₁ - 1, by omega⟩ : Fin k₁).1 < k₁ - 1) := by dsimp; omega
              simp only [hr0, hnlt, ↓reduceDIte]
              exact congr_arg (Sum.inl ∘ Sum.inl) (Fin.ext hr0.symm)
            · by_cases hrp : r.1 < p + 1
              · simp only [hr0, hrp, ↓reduceDIte]
                exact congr_arg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
              · simp only [hr0, hrp, ↓reduceDIte]
                exact congr_arg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
          · have hlt : (⟨w₁.1, by omega⟩ : Fin k₁).1 < k₁ - 1 := w₁.2
            simp only [hlt, ↓reduceDIte]
          · have hne0 : ¬((⟨w₂.1 + 1, by omega⟩ : Fin k₂).1 = 0) := by dsimp; omega
            simp only [hne0, ↓reduceDIte]
            rfl }
    let A : Matrix (Fin k₁ ⊕ Fin p ⊕ Fin k₂) (Fin k₁ ⊕ Fin p ⊕ Fin k₂) ℝ :=
      C₂.reindex eBar.symm eBar.symm
    have hC₂_symm : C₂.IsSymm := by
      refine Matrix.IsSymm.fromBlocks ?_ ?_ hB₂_pat.1
      · ext x y
        simp only [M₂_core, Matrix.transpose_apply, Matrix.of_apply]
        exact hC₁_symm.apply _ _
      · ext x w
        simp [mul_comm]
    have hJ_pat := hJ.mem_symmPattern_pathGraph
    rw [(SimpleGraph.pathGraph (p + 4)).mem_symmPattern_iff] at hJ_pat
    have hb₂_inr : ∀ w : Fin (k₁ - 1), b₂ (.inr w) = 0 := by
      intro w
      simp only [b₂, C₁, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, b₁]
      have h0 : J end₁.succ idx0 = 0 := by
        refine hJ.2.1 _ _ ?_
        change 1 < Int.natAbs ((p + 2 + 1 : ℤ) - 0)
        omega
      rw [h0, mul_zero]
    have hb₂_inl : ∀ r : Fin (p + 2), b₂ (.inl r) = J ⟨r.1 + 1, by omega⟩ idxL := by
      intro r
      simp only [b₂, C₁, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁, M₁_core,
        Matrix.of_apply]
      congr 1
    have hM₂_path : ∀ r s : Fin (p + 2),
        M₂_core (.inl r) (.inl s) = J ⟨r.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ := by
      intro r s
      rfl
    have hJ10_ne : J ((⟨0, by omega⟩ : Fin (p + 2)).castSucc.succ) idx0 ≠ 0 := by
      rw [hJ.1.apply idx0 ((⟨0, by omega⟩ : Fin (p + 2)).castSucc.succ)]
      exact (hJ.2.2 idx0 (by dsimp [idx0]; omega)).ne'
    have hA_pat : A ∈ (genBarbellGraph k₁ p k₂).symmPattern ℝ := by
      rw [(genBarbellGraph k₁ p k₂).mem_symmPattern_iff]
      refine ⟨hC₂_symm.submatrix eBar, fun x y hxy ↦ ?_⟩
      suffices hdir : ∀ u v : Fin k₁ ⊕ Fin p ⊕ Fin k₂, u ≠ v →
          (A u v ≠ 0 ↔ (genBarbellGraph k₁ p k₂).Adj u v) from hdir x y hxy
      intro u v huv
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rcases u with i | (i | i) <;> rcases v with j | (j | j)
      · -- K_{k₁} vs K_{k₁}
        have hij : i ≠ j := fun h ↦ huv (congr_arg Sum.inl h)
        change _ ↔ i ≠ j
        simp only [iff_true_right hij]
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hi : i.1 < k₁ - 1
        · by_cases hj : j.1 < k₁ - 1
          · simp only [hi, hj, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
              M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₂₂]
            exact hB₁_pat.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
          · simp only [hi, hj, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
              M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₂₁, b₁]
            exact mul_ne_zero (hu₁_nz _) hJ10_ne
        · have hj : j.1 < k₁ - 1 := by
            have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            omega
          simp only [hi, hj, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₁₂, b₁]
          exact mul_ne_zero hJ10_ne (hu₁_nz _)
      · -- K_{k₁} vs Fin p
        change _ ↔ i.1 + 1 = k₁ ∧ j.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hi : i.1 < k₁ - 1
        · have hf : ¬(i.1 + 1 = k₁ ∧ j.1 = 0) := by omega
          simp only [hi, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₂₁, b₁, hf, iff_false, not_not]
          have h0 : J ⟨j.1 + 2, by omega⟩ idx0 = 0 := by
            refine hJ.2.1 _ _ ?_
            change 1 < Int.natAbs ((j.1 + 2 : ℤ) - 0)
            omega
          change u₁ ⟨i.1, hi⟩ * J ⟨j.1 + 1 + 1, by omega⟩ idx0 = 0
          have heq : (⟨j.1 + 1 + 1, by omega⟩ : Fin (p + 4)) = ⟨j.1 + 2, by omega⟩ :=
            Fin.ext (by dsimp)
          rw [heq, h0, mul_zero]
        · have hik : i.1 + 1 = k₁ := by omega
          simp only [hi, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            hik, true_and]
          rw [hM₂_path]
          have hne_J :
              (⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ : Fin (p + 4)) ≠
                ⟨(⟨j.1 + 1, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ := by
            intro h
            have hv := Fin.mk.inj h
            simp only at hv
            omega
          rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
          simp only
          omega
      · -- K_{k₁} vs K_{k₂}
        change _ ↔ p = 0 ∧ i.1 + 1 = k₁ ∧ j.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hi : i.1 < k₁ - 1
        · by_cases hj0 : j.1 = 0
          · simp only [hi, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₁, M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₂₁,
              b₁]
            have hf' : ¬(p = 0 ∧ i.1 + 1 = k₁ ∧ True) := by omega
            simp only [hf', iff_false, not_not]
            have h0 : J ⟨p + 1 + 1, by omega⟩ idx0 = 0 := by
              refine hJ.2.1 _ _ ?_
              change 1 < Int.natAbs ((p + 1 + 1 : ℤ) - 0)
              omega
            change u₁ ⟨i.1, hi⟩ * J ⟨p + 1 + 1, by omega⟩ idx0 = 0
            rw [h0, mul_zero]
          · simp only [hi, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hb₂_inr, zero_mul, ne_eq,
              not_true_eq_false, and_false]
        · have hik : i.1 + 1 = k₁ := by omega
          by_cases hj0 : j.1 = 0
          · simp only [hi, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₁, hik, and_true]
            rw [hM₂_path]
            have hne_J :
                (⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ : Fin (p + 4)) ≠
                  ⟨(⟨p + 1, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ := by
              intro h
              have hv := Fin.mk.inj h
              simp only at hv
              omega
            rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
            simp only
            omega
          · simp only [hi, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hb₂_inl, and_false, iff_false, not_not]
            have h0 : J ⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ idxL = 0 := by
              refine hJ.2.1 _ _ ?_
              change 1 < Int.natAbs ((0 + 1 : ℤ) - (p + 3))
              omega
            rw [h0, zero_mul]
      · -- Fin p vs K_{k₁}
        change _ ↔ j.1 + 1 = k₁ ∧ i.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hj : j.1 < k₁ - 1
        · have hf : ¬(j.1 + 1 = k₁ ∧ i.1 = 0) := by omega
          simp only [hj, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₁₂, b₁, hf, iff_false, not_not]
          have h0 : J ⟨i.1 + 1 + 1, by omega⟩ idx0 = 0 := by
            refine hJ.2.1 _ _ ?_
            change 1 < Int.natAbs ((i.1 + 1 + 1 : ℤ) - 0)
            omega
          change J ⟨i.1 + 1 + 1, by omega⟩ idx0 * u₁ ⟨j.1, hj⟩ = 0
          rw [h0, zero_mul]
        · have hjk : j.1 + 1 = k₁ := by omega
          simp only [hj, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            hjk, true_and]
          rw [hM₂_path]
          have hne_J :
              (⟨(⟨i.1 + 1, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ : Fin (p + 4)) ≠
                ⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ := by
            intro h
            have hv := Fin.mk.inj h
            simp only at hv
            omega
          rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
          simp only
          omega
      · -- Fin p vs Fin p
        have hij : i ≠ j := fun h ↦ huv (congr_arg (Sum.inr ∘ Sum.inl) h)
        change _ ↔ (SimpleGraph.pathGraph p).Adj i j
        simp only [eBar, Equiv.coe_fn_mk]
        simp only [C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁, hM₂_path]
        have hne_J : (⟨i.1 + 1 + 1, by omega⟩ : Fin (p + 4)) ≠ ⟨j.1 + 1 + 1, by omega⟩ := by
          intro h
          have hv := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
        rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
        simp only
        omega
      · -- Fin p vs K_{k₂}
        change _ ↔ i.1 + 1 = p ∧ j.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
            Matrix.fromBlocks_apply₁₁, hM₂_path, and_true]
          have hne_J : (⟨i.1 + 1 + 1, by omega⟩ : Fin (p + 4)) ≠ ⟨p + 1 + 1, by omega⟩ := by
            intro h
            have hv := Fin.mk.inj h
            omega
          rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
          simp only
          omega
        · simp only [hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hb₂_inl, and_false, iff_false, not_not]
          have h0 : J ⟨i.1 + 1 + 1, by omega⟩ idxL = 0 := by
            refine hJ.2.1 _ _ ?_
            have := i.2
            change 1 < Int.natAbs ((i.1 + 1 + 1 : ℤ) - (p + 3))
            omega
          rw [h0, zero_mul]
      · -- K_{k₂} vs K_{k₁}
        change _ ↔ p = 0 ∧ j.1 + 1 = k₁ ∧ i.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hj : j.1 < k₁ - 1
        · by_cases hi0 : i.1 = 0
          · simp only [hj, hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₁, M₂_core, Matrix.of_apply, C₁, Matrix.fromBlocks_apply₁₂,
              b₁]
            have hf' : ¬(p = 0 ∧ j.1 + 1 = k₁ ∧ True) := by omega
            simp only [hf', iff_false, not_not]
            have h0 : J ⟨p + 1 + 1, by omega⟩ idx0 = 0 := by
              refine hJ.2.1 _ _ ?_
              change 1 < Int.natAbs ((p + 1 + 1 : ℤ) - 0)
              omega
            change J ⟨p + 1 + 1, by omega⟩ idx0 * u₁ ⟨j.1, hj⟩ = 0
            rw [h0, zero_mul]
          · simp only [hj, hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hb₂_inr, mul_zero, ne_eq,
              not_true_eq_false, and_false]
        · have hjk : j.1 + 1 = k₁ := by omega
          by_cases hi0 : i.1 = 0
          · simp only [hj, hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₁₁, hjk, and_true]
            rw [hM₂_path]
            have hne_J :
                (⟨(⟨p + 1, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ : Fin (p + 4)) ≠
                  ⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ := by
              intro h
              have hv := Fin.mk.inj h
              simp only at hv
              omega
            rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
            simp only
            omega
          · simp only [hj, hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def,
              Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hb₂_inl, and_false, iff_false, not_not]
            have h0 : J ⟨(⟨0, by omega⟩ : Fin (p + 2)).1 + 1, by omega⟩ idxL = 0 := by
              refine hJ.2.1 _ _ ?_
              change 1 < Int.natAbs ((0 + 1 : ℤ) - (p + 3))
              omega
            rw [h0, mul_zero]
      · -- K_{k₂} vs Fin p
        change _ ↔ j.1 + 1 = p ∧ i.1 = 0
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            hM₂_path, and_true]
          have hne_J : (⟨p + 1 + 1, by omega⟩ : Fin (p + 4)) ≠ ⟨j.1 + 1 + 1, by omega⟩ := by
            intro h
            have hv := Fin.mk.inj h
            omega
          rw [hJ_pat.2 _ _ hne_J, SimpleGraph.pathGraph_adj]
          simp only
          omega
        · simp only [hi0, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁,
            Matrix.of_apply, hb₂_inl, and_false, iff_false, not_not]
          have h0 : J ⟨j.1 + 1 + 1, by omega⟩ idxL = 0 := by
            refine hJ.2.1 _ _ ?_
            have := j.2
            change 1 < Int.natAbs ((j.1 + 1 + 1 : ℤ) - (p + 3))
            omega
          rw [h0, mul_zero]
      · -- K_{k₂} vs K_{k₂}
        have hij : i ≠ j := fun h ↦ huv (congr_arg (Sum.inr ∘ Sum.inr) h)
        change _ ↔ i ≠ j
        simp only [iff_true_right hij]
        simp only [eBar, Equiv.coe_fn_mk]
        by_cases hi0 : i.1 = 0
        · have hj0 : ¬(j.1 = 0) := fun h ↦ hij (Fin.ext (hi0.trans h.symm))
          simp only [hi0, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂,
            Matrix.of_apply, hb₂_inl]
          refine mul_ne_zero ?_ (hu₂_nz _)
          exact (hJ.2.2 ⟨p + 1 + 1, by omega⟩ (by dsimp; omega)).ne'
        · by_cases hj0 : j.1 = 0
          · simp only [hi0, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁,
              Matrix.of_apply, hb₂_inl]
            refine mul_ne_zero (hu₂_nz _) ?_
            exact (hJ.2.2 ⟨p + 1 + 1, by omega⟩ (by dsimp; omega)).ne'
          · simp only [hi0, hj0, ↓reduceDIte, C₂, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
            exact hB₂_pat.2 _ _ (fun h ↦ hij (Fin.ext (by
              have hv := Fin.mk.inj h
              omega)))
    refine ⟨A, hA_pat, ?_⟩
    change (C₂.reindex eBar.symm eBar.symm).charpoly.roots = Λ
    rw [Matrix.charpoly_reindex]
    exact hC₂_spec

/-! ### SSP Sufficiency when $k_1 = 2$ or $k_2 = 2$ and Counterexample on $B_{4,0,4}$ -/

/-- When $k_2 = 2$ ($k_1 \ge 2$), $B_{k_1, p, 2}$ is isomorphic to the lollipop graph
$L_{k_1, p + 2}$, so every matrix in $\mathcal{S}(B_{k_1, p, 2})$ automatically satisfies SSP. -/
theorem hasStrongSpectralProperty_of_mem_symmPattern_genBarbellGraph_right_two
    {k₁ p : ℕ} (hk₁ : 2 ≤ k₁)
    {A : Matrix (Fin k₁ ⊕ Fin p ⊕ Fin 2) (Fin k₁ ⊕ Fin p ⊕ Fin 2) ℝ}
    (hA : A ∈ (genBarbellGraph k₁ p 2).symmPattern ℝ) :
    HasStrongSpectralProperty A := by
  let e : (Fin k₁ ⊕ Fin (p + 2)) ≃ (Fin k₁ ⊕ Fin p ⊕ Fin 2) :=
    { toFun := fun x ↦ match x with
        | .inl i => .inl i
        | .inr r =>
          if hr : r.1 < p then .inr (.inl ⟨r.1, hr⟩)
          else .inr (.inr ⟨r.1 - p, by omega⟩)
      invFun := fun y ↦ match y with
        | .inl i => .inl i
        | .inr (.inl j) => .inr ⟨j.1, by omega⟩
        | .inr (.inr j) => .inr ⟨p + j.1, by omega⟩
      left_inv := by
        rintro (i | r)
        · rfl
        · by_cases hr : r.1 < p
          · simp [hr]
          · simp only [hr, ↓reduceDIte]
            exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := by
        rintro (i | (j | j))
        · rfl
        · simp [j.2]
        · have hnlt : ¬(p + j.1 < p) := by omega
          simp only [hnlt, ↓reduceDIte]
          exact congr_arg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega)) }
  let A' : Matrix (Fin k₁ ⊕ Fin (p + 2)) (Fin k₁ ⊕ Fin (p + 2)) ℝ :=
    A.reindex e.symm e.symm
  have hA' : A' ∈ (lollipopGraph k₁ (p + 2)).symmPattern ℝ := by
    rw [(lollipopGraph k₁ (p + 2)).mem_symmPattern_iff]
    rw [(genBarbellGraph k₁ p 2).mem_symmPattern_iff] at hA
    refine ⟨hA.1.submatrix e, fun x y hxy ↦ ?_⟩
    simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [hA.2 (e x) (e y) (e.injective.ne hxy)]
    rcases x with i | r <;> rcases y with j | s
    · rfl
    · rw [lollipopGraph_adj_inl_inr]
      simp only [e, Equiv.coe_fn_mk]
      by_cases hs : s.1 < p
      · simp only [hs, ↓reduceDIte]
        rfl
      · simp only [hs, ↓reduceDIte]
        change (p = 0 ∧ i.1 + 1 = k₁ ∧ s.1 - p = 0) ↔ i.1 + 1 = k₁ ∧ s.1 = 0
        omega
    · rw [lollipopGraph_adj_inr_inl]
      simp only [e, Equiv.coe_fn_mk]
      by_cases hr : r.1 < p
      · simp only [hr, ↓reduceDIte]
        rfl
      · simp only [hr, ↓reduceDIte]
        change (p = 0 ∧ j.1 + 1 = k₁ ∧ r.1 - p = 0) ↔ j.1 + 1 = k₁ ∧ r.1 = 0
        omega
    · rw [lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj]
      simp only [e, Equiv.coe_fn_mk]
      by_cases hr : r.1 < p
      · by_cases hs : s.1 < p
        · simp only [hr, hs, ↓reduceDIte]
          change (SimpleGraph.pathGraph p).Adj _ _ ↔ _
          rw [SimpleGraph.pathGraph_adj]
        · simp only [hr, hs, ↓reduceDIte]
          change (r.1 + 1 = p ∧ s.1 - p = 0) ↔ _
          omega
      · by_cases hs : s.1 < p
        · simp only [hr, hs, ↓reduceDIte]
          change (s.1 + 1 = p ∧ r.1 - p = 0) ↔ _
          omega
        · simp only [hr, hs, ↓reduceDIte]
          change (⟨r.1 - p, by omega⟩ : Fin 2) ≠ ⟨s.1 - p, by omega⟩ ↔ _
          rw [ne_eq, Fin.ext_iff]
          dsimp
          have := r.2
          have := s.2
          omega
  have hSSP' := hasStrongSpectralProperty_of_mem_symmPattern_lollipopGraph (by omega) hA'
  have hA_back : A = A'.reindex e e := by
    ext x y
    simp [A']
  rw [hA_back]
  exact hSSP'.reindex e

/-- When $k_1 = 2$ or $k_2 = 2$, $\Lambda$ is realized by a matrix
$A \in \mathcal{S}(B_{k_1,p,k_2})$ **with the strong spectral property** if and only if $\Lambda$
contains at least $p + 4$ distinct elements. -/
theorem exists_mem_symmPattern_genBarbellGraph_ssp_of_two {k₁ p k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (htwo : k₁ = 2 ∨ k₂ = 2) (Λ : Multiset ℝ)
    (hcard : Λ.card = k₁ + p + k₂) :
    (∃ A ∈ (genBarbellGraph k₁ p k₂).symmPattern ℝ,
      HasStrongSpectralProperty A ∧ symmSpectrum A = Λ) ↔
      p + 4 ≤ Λ.toFinset.card := by
  constructor
  · rintro ⟨A, hA, _, rfl⟩
    exact genBarbellGraph_distinctEigenvalueCount_ge hk₁ hk₂ hA
  · intro hdist
    rcases htwo with rfl | rfl
    · have hcard' : Λ.card = k₂ + p + 2 := by omega
      rcases (exists_mem_symmPattern_genBarbellGraph_iff hk₂ (by omega) Λ hcard').mpr hdist with
        ⟨A', hA', hsp'⟩
      have hSSP' := hasStrongSpectralProperty_of_mem_symmPattern_genBarbellGraph_right_two hk₂ hA'
      let eSwap : (Fin 2 ⊕ Fin p ⊕ Fin k₂) ≃ (Fin k₂ ⊕ Fin p ⊕ Fin 2) :=
        { toFun := fun x ↦ match x with
            | .inl i => .inr (.inr (Fin.rev i))
            | .inr (.inl j) => .inr (.inl (Fin.rev j))
            | .inr (.inr j) => .inl (Fin.rev j)
          invFun := fun y ↦ match y with
            | .inl i => .inr (.inr (Fin.rev i))
            | .inr (.inl j) => .inr (.inl (Fin.rev j))
            | .inr (.inr j) => .inl (Fin.rev j)
          left_inv := by rintro (i | (j | j)) <;> simp
          right_inv := by rintro (i | (j | j)) <;> simp }
      let A : Matrix (Fin 2 ⊕ Fin p ⊕ Fin k₂) (Fin 2 ⊕ Fin p ⊕ Fin k₂) ℝ :=
        A'.reindex eSwap.symm eSwap.symm
      have hA_pat : A ∈ (genBarbellGraph 2 p k₂).symmPattern ℝ := by
        rw [(genBarbellGraph 2 p k₂).mem_symmPattern_iff]
        rw [(genBarbellGraph k₂ p 2).mem_symmPattern_iff] at hA'
        refine ⟨hA'.1.submatrix eSwap, fun x y hxy ↦ ?_⟩
        simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        rw [hA'.2 (eSwap x) (eSwap y) (eSwap.injective.ne hxy)]
        rcases x with i | (i | i) <;> rcases y with j | (j | j)
        · change (Fin.rev i ≠ Fin.rev j) ↔ i ≠ j
          exact Fin.rev_injective.ne_iff
        · change (Fin.rev j).1 + 1 = p ∧ (Fin.rev i).1 = 0 ↔ i.1 + 1 = 2 ∧ j.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change (p = 0 ∧ (Fin.rev j).1 + 1 = k₂ ∧ (Fin.rev i).1 = 0) ↔
            p = 0 ∧ i.1 + 1 = 2 ∧ j.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change (Fin.rev i).1 + 1 = p ∧ (Fin.rev j).1 = 0 ↔ j.1 + 1 = 2 ∧ i.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change (SimpleGraph.pathGraph p).Adj (Fin.rev i) (Fin.rev j) ↔
            (SimpleGraph.pathGraph p).Adj i j
          rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change ((Fin.rev j).1 + 1 = k₂ ∧ (Fin.rev i).1 = 0) ↔ i.1 + 1 = p ∧ j.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change (p = 0 ∧ (Fin.rev i).1 + 1 = k₂ ∧ (Fin.rev j).1 = 0) ↔
            p = 0 ∧ j.1 + 1 = 2 ∧ i.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change ((Fin.rev i).1 + 1 = k₂ ∧ (Fin.rev j).1 = 0) ↔ j.1 + 1 = p ∧ i.1 = 0
          have := i.2; have := j.2
          simp only [Fin.val_rev]
          omega
        · change (Fin.rev i ≠ Fin.rev j) ↔ i ≠ j
          exact Fin.rev_injective.ne_iff
      refine ⟨A, hA_pat, hSSP'.reindex eSwap.symm, ?_⟩
      change (A'.reindex eSwap.symm eSwap.symm).charpoly.roots = Λ
      rw [Matrix.charpoly_reindex]
      exact hsp'
    · rcases (exists_mem_symmPattern_genBarbellGraph_iff hk₁ (by omega) Λ hcard).mpr hdist with
        ⟨A, hA, hsp⟩
      exact ⟨A, hA, hasStrongSpectralProperty_of_mem_symmPattern_genBarbellGraph_right_two hk₁ hA,
        hsp⟩

/-- **SSP Counterexample on $B_{4,0,4}$**: let $\Lambda_0 = \{0, 0, 0, 0, 0, 1, 2, 3\}$, which has
cardinality $8 = 4 + 0 + 4$ and $4 = 0 + 4$ distinct elements. While $\Lambda_0$ is realized in
$\mathcal{S}(B_{4,0,4})$ (`exists_mem_symmPattern_genBarbellGraph_iff`), **no** matrix
$A \in \mathcal{S}(B_{4,0,4})$ with $\sigma(A) = \Lambda_0$ can satisfy
`HasStrongSpectralProperty`, because $\dim \ker A = 5$ forces nonzero kernel vectors supported on
the two non-cut $3$-sets of $B_{4,0,4}$ whose symmetric outer product violates SSP. -/
theorem not_exists_ssp_genBarbellGraph_four_zero_four :
    let Λ₀ : Multiset ℝ := ([0, 0, 0, 0, 0, 1, 2, 3] : List ℝ)
    Λ₀.card = 4 + 0 + 4 ∧
      0 + 4 ≤ Λ₀.toFinset.card ∧
      (∃ A ∈ (genBarbellGraph 4 0 4).symmPattern ℝ, symmSpectrum A = Λ₀) ∧
      ¬∃ A ∈ (genBarbellGraph 4 0 4).symmPattern ℝ,
        HasStrongSpectralProperty A ∧ symmSpectrum A = Λ₀ := by
  intro Λ₀
  have hcard : Λ₀.card = 4 + 0 + 4 := by simp [Λ₀]
  have hdist : 0 + 4 ≤ Λ₀.toFinset.card := by
    have hsub : ({0, 1, 2, 3} : Finset ℝ) ⊆ Λ₀.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset]
      rcases hx with rfl | rfl | rfl | rfl <;> simp [Λ₀]
    have hc := Finset.card_le_card hsub
    have h4 : ({0, 1, 2, 3} : Finset ℝ).card = 4 := by norm_num
    omega
  refine ⟨hcard, hdist,
    (exists_mem_symmPattern_genBarbellGraph_iff (by omega) (by omega) Λ₀ hcard).mpr hdist, ?_⟩
  rintro ⟨A, hA, hSSP, hspec⟩
  let V := Fin 4 ⊕ Fin 0 ⊕ Fin 4
  have hV_card : Fintype.card V = 8 := by decide
  rw [(genBarbellGraph 4 0 4).mem_symmPattern_iff] at hA
  rcases hA with ⟨hAsymm, hApat⟩
  have hHerm : A.IsHermitian := by
    ext u v
    simpa [Matrix.conjTranspose_apply] using hAsymm.apply u v
  have hrank : A.rank = 3 := by
    rw [hHerm.rank_eq_card_non_zero_eigs]
    have hroots : Multiset.map hHerm.eigenvalues Finset.univ.val = Λ₀ := by
      have hr := hHerm.roots_charpoly_eq_eigenvalues
      change A.charpoly.roots = Multiset.map (id ∘ hHerm.eigenvalues) Finset.univ.val at hr
      rw [Function.id_comp] at hr
      exact hr.symm.trans hspec
    have hcount0 :
        Multiset.count (0 : ℝ) (Multiset.map hHerm.eigenvalues Finset.univ.val) = 5 := by
      rw [hroots]
      norm_num [Λ₀, List.count_cons]
    rw [Multiset.count_map] at hcount0
    have hfilter_zero :
        (Finset.univ.filter (fun u : V ↦ (0 : ℝ) = hHerm.eigenvalues u)).card = 5 := by
      rw [Finset.card_def, Finset.filter_val]
      exact hcount0
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun u : V ↦ (0 : ℝ) = hHerm.eigenvalues u)
    simp only [Finset.card_univ] at hcomp
    have hneq : (Finset.univ.filter (fun u : V ↦ ¬(0 : ℝ) = hHerm.eigenvalues u)) =
        Finset.univ.filter (fun u : V ↦ hHerm.eigenvalues u ≠ 0) := by
      ext u
      simp [eq_comm]
    rw [hneq, hfilter_zero, hV_card] at hcomp
    have hcard_eq : Fintype.card {u : V // hHerm.eigenvalues u ≠ 0} =
        (Finset.univ.filter (fun u : V ↦ hHerm.eigenvalues u ≠ 0)).card := by
      rw [Fintype.card_subtype]
    rw [hcard_eq]
    omega
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 5 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℝ (V → ℝ) at hrn
    rw [hrank, Module.finrank_pi, hV_card] at hrn
    omega
  let K := LinearMap.ker A.mulVecLin
  -- Find nonzero x ∈ ker A vanishing on right K_4 (and hence on .inl 3)
  let πR : (V → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z j ↦ z (.inr (.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hx_ex : ∃ x : V → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
      (∀ j : Fin 4, x (.inr (.inr j)) = 0) ∧ x (.inl 3) = 0 := by
    let fR : K →ₗ[ℝ] (Fin 4 → ℝ) := πR.comp K.subtype
    have hdimR := LinearMap.finrank_range_add_finrank_ker fR
    change Module.finrank ℝ (LinearMap.range fR) + Module.finrank ℝ (LinearMap.ker fR) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) at hdimR
    rw [hker_dim] at hdimR
    have hleR : Module.finrank ℝ (LinearMap.range fR) ≤ 4 := by
      have := Submodule.finrank_le (LinearMap.range fR)
      simpa [Module.finrank_pi] using this
    have hposR : 0 < Module.finrank ℝ (LinearMap.ker fR) := by omega
    have hne_bot : LinearMap.ker fR ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hposR
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨xK, hxK_mem, hxK_ne⟩
    let x : V → ℝ := xK.1
    have hx_ne : x ≠ 0 := fun h0 ↦ hxK_ne (Subtype.ext h0)
    have hx_ker : A *ᵥ x = 0 := LinearMap.mem_ker.mp xK.2
    have hx_right : ∀ j : Fin 4, x (.inr (.inr j)) = 0 :=
      congr_fun (LinearMap.mem_ker.mp hxK_mem)
    have hx_cut : x (.inl 3) = 0 := by
      have hrow := congr_fun hx_ker (.inr (.inr 0))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty,
        Finset.sum_empty, hx_right, mul_zero, Finset.sum_const_zero, add_zero,
        Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single (3 : Fin 4)] at hrow
      · have hA_cut : A (.inr (.inr 0)) (.inl 3) ≠ 0 :=
          (hApat (.inr (.inr 0)) (.inl 3) Sum.inr_ne_inl).mpr ⟨rfl, rfl, rfl⟩
        exact (mul_eq_zero.mp hrow).resolve_left hA_cut
      · intro i _ hi3
        have hA0 : A (.inr (.inr 0)) (.inl i) = 0 := by
          by_contra hne
          have hadj := (hApat (.inr (.inr 0)) (.inl i) Sum.inr_ne_inl).mp hne
          change 0 = 0 ∧ i.1 + 1 = 4 ∧ 0 = 0 at hadj
          exact hi3 (Fin.ext (by omega))
        rw [hA0, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    exact ⟨x, hx_ne, hx_ker, hx_right, hx_cut⟩
  -- Find nonzero y ∈ ker A vanishing on left K_4 (and hence on .inr (.inr 0))
  let πL : (V → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z i ↦ z (.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hy_ex : ∃ y : V → ℝ, y ≠ 0 ∧ A *ᵥ y = 0 ∧
      (∀ i : Fin 4, y (.inl i) = 0) ∧ y (.inr (.inr 0)) = 0 := by
    let fL : K →ₗ[ℝ] (Fin 4 → ℝ) := πL.comp K.subtype
    have hdimL := LinearMap.finrank_range_add_finrank_ker fL
    change Module.finrank ℝ (LinearMap.range fL) + Module.finrank ℝ (LinearMap.ker fL) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) at hdimL
    rw [hker_dim] at hdimL
    have hleL : Module.finrank ℝ (LinearMap.range fL) ≤ 4 := by
      have := Submodule.finrank_le (LinearMap.range fL)
      simpa [Module.finrank_pi] using this
    have hposL : 0 < Module.finrank ℝ (LinearMap.ker fL) := by omega
    have hne_bot : LinearMap.ker fL ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hposL
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨yK, hyK_mem, hyK_ne⟩
    let y : V → ℝ := yK.1
    have hy_ne : y ≠ 0 := fun h0 ↦ hyK_ne (Subtype.ext h0)
    have hy_ker : A *ᵥ y = 0 := LinearMap.mem_ker.mp yK.2
    have hy_left : ∀ i : Fin 4, y (.inl i) = 0 :=
      congr_fun (LinearMap.mem_ker.mp hyK_mem)
    have hy_cut : y (.inr (.inr 0)) = 0 := by
      have hrow := congr_fun hy_ker (.inl 3)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add, hy_left, mul_zero, Finset.sum_const_zero, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single (0 : Fin 4)] at hrow
      · have hA_cut : A (.inl 3) (.inr (.inr 0)) ≠ 0 :=
          (hApat (.inl 3) (.inr (.inr 0)) Sum.inl_ne_inr).mpr ⟨rfl, rfl, rfl⟩
        exact (mul_eq_zero.mp hrow).resolve_left hA_cut
      · intro j _ hj0
        have hA0 : A (.inl 3) (.inr (.inr j)) = 0 := by
          by_contra hne
          have hadj := (hApat (.inl 3) (.inr (.inr j)) Sum.inl_ne_inr).mp hne
          change 0 = 0 ∧ (3 : Fin 4).1 + 1 = 4 ∧ j.1 = 0 at hadj
          exact hj0 (Fin.ext hadj.2.2)
        rw [hA0, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    exact ⟨y, hy_ne, hy_ker, hy_left, hy_cut⟩
  rcases hx_ex with ⟨x, hx_ne, hx_ker, hx_right, hx_cut⟩
  rcases hy_ex with ⟨y, hy_ne, hy_ker, hy_left, hy_cut⟩
  let X : Matrix V V ℝ := Matrix.of fun u v ↦ x u * y v + y u * x v
  have hX_symm : X.IsSymm := by
    ext u v
    simp only [X, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hX_comm : A * X - X * A = 0 := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply]
    have h1 : (∑ z : V, A u z * (x z * y v + y z * x v)) =
        (A *ᵥ x) u * y v + (A *ᵥ y) u * x v := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have h2 : (∑ z : V, (x u * y z + y u * x z) * A z v) =
        x u * (A *ᵥ y) v + y u * (A *ᵥ x) v := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hAsymm.apply z v]
      ring
    rw [h1, h2, hx_ker, hy_ker]
    simp
  have hX_supp : ∀ u v : V, X u v ≠ 0 →
      (∃ i : Fin 4, i ≠ 3 ∧ u = .inl i) ∧ (∃ j : Fin 4, j ≠ 0 ∧ v = .inr (.inr j)) ∨
      (∃ j : Fin 4, j ≠ 0 ∧ u = .inr (.inr j)) ∧ (∃ i : Fin 4, i ≠ 3 ∧ v = .inl i) := by
    intro u v hne
    simp only [X, Matrix.of_apply] at hne
    have hcases : x u * y v ≠ 0 ∨ y u * x v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by rw [hall.1, hall.2, add_zero])
    have hx_pos : ∀ w : V, x w ≠ 0 → ∃ i : Fin 4, i ≠ 3 ∧ w = .inl i := by
      rintro (i | (emp | j)) hxw
      · refine ⟨i, fun hi3 ↦ ?_, rfl⟩
        subst hi3
        exact hxw hx_cut
      · exact Fin.elim0 emp
      · exact (hxw (hx_right j)).elim
    have hy_pos : ∀ w : V, y w ≠ 0 → ∃ j : Fin 4, j ≠ 0 ∧ w = .inr (.inr j) := by
      rintro (i | (emp | j)) hyw
      · exact (hyw (hy_left i)).elim
      · exact Fin.elim0 emp
      · refine ⟨j, fun hj0 ↦ ?_, rfl⟩
        subst hj0
        exact hyw hy_cut
    rcases hcases with h1 | h2
    · exact Or.inl ⟨hx_pos u (left_ne_zero_of_mul h1), hy_pos v (right_ne_zero_of_mul h1)⟩
    · exact Or.inr ⟨hy_pos u (left_ne_zero_of_mul h2), hx_pos v (right_ne_zero_of_mul h2)⟩
  have hIX : Matrix.hadamard 1 X = 0 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hX0 : X u u = 0
      · simp [Matrix.hadamard_apply, hX0]
      · rcases hX_supp u u hX0 with ⟨⟨i, _, hu1⟩, ⟨j, _, hu2⟩⟩ | ⟨⟨j, _, hu1⟩, ⟨i, _, hu2⟩⟩
        · rw [hu1] at hu2
          cases hu2
        · rw [hu1] at hu2
          cases hu2
    · simp [Matrix.hadamard_apply, huv]
  have hAX : Matrix.hadamard A X = 0 := by
    ext u v
    by_cases hX0 : X u v = 0
    · simp [Matrix.hadamard_apply, hX0]
    · have hA0 : A u v = 0 := by
        rcases hX_supp u v hX0 with ⟨⟨i, hi3, rfl⟩, ⟨j, hj0, rfl⟩⟩ | ⟨⟨j, hj0, rfl⟩, ⟨i, hi3, rfl⟩⟩
        · by_contra hne
          have hadj := (hApat (.inl i) (.inr (.inr j)) Sum.inl_ne_inr).mp hne
          change 0 = 0 ∧ i.1 + 1 = 4 ∧ j.1 = 0 at hadj
          exact hj0 (Fin.ext hadj.2.2)
        · by_contra hne
          have hadj := (hApat (.inr (.inr j)) (.inl i) Sum.inr_ne_inl).mp hne
          change 0 = 0 ∧ i.1 + 1 = 4 ∧ j.1 = 0 at hadj
          exact hj0 (Fin.ext hadj.2.2)
      simp [Matrix.hadamard_apply, hA0]
  have hX_zero : X = 0 := hSSP.2 X hX_symm hX_comm hAX hIX
  have hx_nz_ex : ∃ u₀ : V, x u₀ ≠ 0 := Function.ne_iff.mp hx_ne
  have hy_nz_ex : ∃ v₀ : V, y v₀ ≠ 0 := Function.ne_iff.mp hy_ne
  rcases hx_nz_ex with ⟨u₀, hu₀⟩
  rcases hy_nz_ex with ⟨v₀, hv₀⟩
  have hy_u₀ : y u₀ = 0 := by
    rcases u₀ with i | (emp | j)
    · exact hy_left i
    · exact Fin.elim0 emp
    · exact (hu₀ (hx_right j)).elim
  have hx_v₀ : x v₀ = 0 := by
    rcases v₀ with i | (emp | j)
    · exact (hv₀ (hy_left i)).elim
    · exact Fin.elim0 emp
    · exact hx_right j
  have hentry := congr_fun (congr_fun hX_zero u₀) v₀
  simp only [X, Matrix.of_apply, Matrix.zero_apply, hy_u₀, hx_v₀, mul_zero, add_zero] at hentry
  exact mul_ne_zero hu₀ hv₀ hentry

end Papers.arxiv_2303_09739

end
