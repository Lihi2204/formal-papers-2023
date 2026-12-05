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

public import Papers.arxiv_2312_09986.QKostantPartition
public import Papers.arxiv_2312_09986.WeylAlternation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $q$-Analog of Kostant's Partition Function on Weyl-Dot-Action Weights in Type $A_r$

This module evaluates the $q$-analog `\wp_q` on the weights
`w(\tilde{\alpha} + \rho) - \rho - \mu` appearing in the $q$-multiplicity formula for
`\mathfrak{sl}_{r+1}(\mathbb{C})`, together with the alternating binomial polynomial identity.

## Main results

* `Papers.arxiv_2312_09986.qKostantPartition_weylDotAction_full` (Proposition 3.5).
* `Papers.arxiv_2312_09986.qKostantPartition_weylDotAction_right` and
  `Papers.arxiv_2312_09986.qKostantPartition_weylDotAction_left` (Proposition 3.6).
* `Papers.arxiv_2312_09986.qKostantPartition_weylDotAction_interior` (Proposition 3.7).
* `Papers.arxiv_2312_09986.alt_choose_q_pow_sum_eq_geom_sum`.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Proposition 3.5, Proposition 3.6, Proposition 3.7, and Section 4
  equations `\eqref{expression for N_{j+1}}`--`\eqref{Expression for Y_{i-1}}`,
  `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

section TypeAQKostantWeyl

variable (r : ℕ) (hr : 1 ≤ r)

attribute [local instance 10] Classical.propDecidable

/-- **Proposition 3.5**:
For `\mu = \tilde{\alpha} = \alpha_1 + \dots + \alpha_r` and
`\sigma \in \mathcal{A}(\tilde{\alpha}, \mu)`,
`\wp_q(\sigma(\tilde{\alpha} + \rho) - \rho - \mu) = 1`. -/
theorem qKostantPartition_weylDotAction_full
    (w : (typeARootSystem r hr).weylGroup)
    (hw : w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
      (typeAHighestRoot r hr) (typeAPosRoot r hr 1 r le_rfl hr le_rfl)) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr 1 r le_rfl hr le_rfl) = 1 := by
  obtain ⟨S, hsub, _, rfl⟩ :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr le_rfl hr le_rfl w).mp hw
  have hS_empty : S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rcases Finset.mem_union.mp (hsub hx) with h | h <;> simp at h
  subst hS_empty
  rw [weylProdOfSubset_empty, one_smul, add_sub_cancel_right,
    typeAHighestRoot_eq_typeAPosRoot r hr, sub_self, qKostantPartition_zero]

/-- **Proposition 3.6 (1)**:
For `\mu = \alpha_1 + \dots + \alpha_j` (`1 \le j \le r - 1`) and
`w \in \mathcal{A}(\tilde{\alpha}, \mu)`,
`\wp_q(w(\tilde{\alpha} + \rho) - \rho - \mu)` equals
`q^{\ell(w)} (1 + q)^{r - h(\mu) - 2\ell(w)}` when `s_{j+1}` is contained in `w`, and
`q^{\ell(w) + 1} (1 + q)^{r - h(\mu) - 2\ell(w) - 1}` otherwise. -/
theorem qKostantPartition_weylDotAction_right {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1)
    (w : (typeARootSystem r hr).weylGroup)
    (hw : w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
      (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega))) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr 1 j le_rfl hj1 (by omega)) =
      if containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) then
        Polynomial.X ^ weylLengthTypeA r hr w *
          (1 + Polynomial.X) ^
            (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
              (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)) -
              2 * weylLengthTypeA r hr w)
      else
        Polynomial.X ^ (weylLengthTypeA r hr w + 1) *
          (1 + Polynomial.X) ^
            (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
              (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)) -
              2 * weylLengthTypeA r hr w - 1) := by
  obtain ⟨S, hsub_union, hnc, rfl⟩ :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr le_rfl hj1 (by omega) w).mp hw
  have hsub : S ⊆ Finset.Icc (j + 1) (r - 1) := fun x hx ↦ by
    rcases Finset.mem_union.mp (hsub_union hx) with h | h
    · have := Finset.mem_Icc.mp h; omega
    · exact h
  have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
    have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcont : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
      (by omega) (by omega) ↔ j + 1 ∈ S :=
    containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc (by omega) (by omega)
  rw [weylDotAction_weylProdOfSubset_sub r hr le_rfl hj1 (by omega) hsub_union hnc,
    weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc,
    rootConeHeight_typeAPosRoot r hr le_rfl hj1 (by omega)]
  have hset_eq : Finset.Icc 1 (1 - 1) ∪ Finset.Icc (j + 1) r = Finset.Icc (j + 1) r := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hset_eq, qKostantPartition_simpleRootSpan_Icc_sdiff_right r hr S.card
    (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r) le_rfl rfl hsub hnc]
  by_cases hj1S : j + 1 ∈ S
  · have hcont' : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
        (by omega) (by omega) := hcont.mpr hj1S
    simp only [hj1S, hcont', ↓reduceIte]
    congr 2; omega
  · have hcont' : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
        (by omega) (by omega) := fun h ↦ hj1S (hcont.mp h)
    simp only [hj1S, hcont', ↓reduceIte]
    congr 2; omega

/-- **Proposition 3.6 (2)**:
For `\mu = \alpha_i + \dots + \alpha_r` (`2 \le i \le r`) and
`w \in \mathcal{A}(\tilde{\alpha}, \mu)`,
`\wp_q(w(\tilde{\alpha} + \rho) - \rho - \mu)` equals
`q^{\ell(w)} (1 + q)^{r - h(\mu) - 2\ell(w)}` when `s_{i-1}` is contained in `w`, and
`q^{\ell(w) + 1} (1 + q)^{r - h(\mu) - 2\ell(w) - 1}` otherwise. -/
theorem qKostantPartition_weylDotAction_left {i : ℕ} (hi2 : 2 ≤ i) (hir : i ≤ r)
    (w : (typeARootSystem r hr).weylGroup)
    (hw : w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
      (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl)) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr i r (by omega) hir le_rfl) =
      if containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) then
        Polynomial.X ^ weylLengthTypeA r hr w *
          (1 + Polynomial.X) ^
            (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
              (typeAPosRoot r hr i r (by omega) hir le_rfl) -
              2 * weylLengthTypeA r hr w)
      else
        Polynomial.X ^ (weylLengthTypeA r hr w + 1) *
          (1 + Polynomial.X) ^
            (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
              (typeAPosRoot r hr i r (by omega) hir le_rfl) -
              2 * weylLengthTypeA r hr w - 1) := by
  obtain ⟨S, hsub_union, hnc, rfl⟩ :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr (by omega) hir le_rfl w).mp hw
  have hsub : S ⊆ Finset.Icc 2 (i - 1) := fun x hx ↦ by
    rcases Finset.mem_union.mp (hsub_union hx) with h | h
    · exact h
    · have := Finset.mem_Icc.mp h; omega
  have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
    have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcont : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
      (by omega) (by omega) ↔ i - 1 ∈ S :=
    containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc (by omega) (by omega)
  rw [weylDotAction_weylProdOfSubset_sub r hr (by omega) hir le_rfl hsub_union hnc,
    weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc,
    rootConeHeight_typeAPosRoot r hr (by omega) hir le_rfl]
  have hset_eq : Finset.Icc 1 (i - 1) ∪ Finset.Icc (r + 1) r = Finset.Icc 1 (i - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hset_eq]
  -- Reflect `x \in [1, i - 1]` via `x \mapsto i - x` so `S` maps to a subset of `[1, i - 2]`
  -- where `i - 1 ∈ S ↔ 1 ∈ S_refl`.
  let S_refl := S.image fun x ↦ i - x
  have hcard_refl : S_refl.card = S.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
      have := Finset.mem_Icc.mp (hsub ha)
      have := Finset.mem_Icc.mp (hsub hb)
      omega)
  have hsub_refl : S_refl ⊆ Finset.Icc 1 (i - 1 - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnc_refl : IsNonconsecutive S_refl := by
    rw [isNonconsecutive_iff_forall_ne]
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have := Finset.mem_Icc.mp (hsub hx)
    have := Finset.mem_Icc.mp (hsub hy)
    exact (isNonconsecutive_iff_forall_ne _).mp hnc y hy x hx (by omega)
  have h1_mem : (1 ∈ S_refl) ↔ (i - 1 ∈ S) := by
    simp only [S_refl, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hx1⟩
      have := Finset.mem_Icc.mp (hsub hx)
      have : x = i - 1 := by omega
      rwa [← this]
    · intro hi1
      exact ⟨i - 1, hi1, by omega⟩
  have hbij_part : qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦
          if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S then (1 : ℚ) else 0) =
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦
          if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S_refl then (1 : ℚ) else 0) := by
    let revRoot : Fin (DynkinType.A r).numRoots → Fin (DynkinType.A r).numRoots := fun α ↦
      if h : α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
          posRootHi r α ≤ i - 1 then
        typeAPosRootIdx r (i - posRootHi r α) (i - posRootLo r α)
          (by have := (posRoot_bounds r hr h.1).2.1; omega)
          (by have := (posRoot_bounds r hr h.1).2.1; omega)
          (by have := (posRoot_bounds r hr h.1).1; omega)
      else α
    have hrev_mem : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        posRootHi r α.1 ≤ i - 1 →
        revRoot α.1 ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) := by
      intro α hle
      dsimp only [revRoot]
      rw [dite_eq_left ⟨α.2, hle⟩]
      exact typeAPosRootIdx_mem_posRootsFinset r hr _ _ _
    have hrev_lo : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        posRootHi r α.1 ≤ i - 1 →
        posRootLo r (revRoot α.1) = i - posRootHi r α.1 := by
      intro α hle
      dsimp only [revRoot]
      rw [dite_eq_left ⟨α.2, hle⟩]
      exact posRootLo_typeAPosRootIdx r _ _ _
    have hrev_hi : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        posRootHi r α.1 ≤ i - 1 →
        posRootHi r (revRoot α.1) = i - posRootLo r α.1 := by
      intro α hle
      dsimp only [revRoot]
      rw [dite_eq_left ⟨α.2, hle⟩]
      exact posRootHi_typeAPosRootIdx r _ _ _
    have hrev_invol : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        posRootHi r α.1 ≤ i - 1 →
        revRoot (revRoot α.1) = α.1 := by
      intro α hle
      have hmem' := hrev_mem α hle
      have hle' : posRootHi r (revRoot α.1) ≤ i - 1 := by
        rw [hrev_hi α hle]; have := (posRoot_bounds r hr α.2).1; omega
      dsimp only [revRoot]
      rw [dite_eq_left ⟨hmem', hle'⟩]
      have h1 := (posRoot_bounds r hr α.2).1
      have h2 := (posRoot_bounds r hr α.2).2.1
      have h4 := (posRoot_bounds r hr α.2).2.2.2
      have hlo_eq : i - posRootHi r (revRoot α.1) = posRootLo r α.1 := by
        rw [hrev_hi α hle]; omega
      have hhi_eq : i - posRootLo r (revRoot α.1) = posRootHi r α.1 := by
        rw [hrev_lo α hle]; omega
      have hcongr : ∀ {a₁ b₁ a₂ b₂ : ℕ}
          (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ r)
          (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ r),
          a₁ = a₂ → b₁ = b₂ →
          typeAPosRootIdx r a₁ b₁ ha₁ hab₁ hb₁ = typeAPosRootIdx r a₂ b₂ ha₂ hab₂ hb₂ := by
        rintro _ _ _ _ _ _ _ _ _ _ rfl rfl; rfl
      exact (hcongr _ _ _ _ _ _ hlo_eq hhi_eq).trans h4.symm
    let revFun (p : Fin (DynkinType.A r).numRoots → ℕ) : Fin (DynkinType.A r).numRoots → ℕ :=
      fun β ↦
        if β ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
            posRootHi r β ≤ i - 1 then
          p (revRoot β)
        else 0
    have hrevFun_pos : ∀ (p : Fin (DynkinType.A r).numRoots → ℕ)
        (β : posRootsFinset (typeARootSystem r hr) (typeABase r hr)),
        revFun p β.1 = if posRootHi r β.1 ≤ i - 1 then p (revRoot β.1) else 0 := fun p β ↦ by
      simp only [revFun, β.2, true_and]
    have hzero_of_gt : ∀ (c : Fin (DynkinType.A r).rank → ℕ)
        (p : Fin (DynkinType.A r).numRoots → ℕ),
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦ (c k : ℚ)) p →
        (∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → c k = 0) →
        ∀ α : Fin (DynkinType.A r).numRoots,
          ¬(α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
            posRootHi r α ≤ i - 1) →
          p α = 0 := by
      intro c p hp hc0 α hα
      have hp_iff := (isKostantPartition_simpleRootSpan_iff r hr c p).mp hp
      by_cases hpos : α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr)
      · have hgt : ¬(posRootHi r α ≤ i - 1) := fun hle ↦ hα ⟨hpos, hle⟩
        by_contra hne
        obtain ⟨h1, h2, h3, _⟩ := posRoot_bounds r hr hpos
        let k_hi : Fin (DynkinType.A r).rank := ⟨posRootHi r α - 1, by
          change posRootHi r α - 1 < r; omega⟩
        have hkhi_val : (k_hi : ℕ) + 1 = posRootHi r α := by
          change posRootHi r α - 1 + 1 = posRootHi r α; omega
        have hsum_hi := hp_iff.2 k_hi
        have hck0 : c k_hi = 0 := hc0 k_hi (by omega)
        rw [hck0, Finset.sum_eq_zero_iff] at hsum_hi
        have ht := hsum_hi ⟨α, hpos⟩ (Finset.mem_univ _)
        simp only [hkhi_val, h2, le_rfl, and_self, ↓reduceIte] at ht
        exact hne ht
      · by_contra hne
        exact hpos ((mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) α).mpr
          (hp_iff.1 (Function.mem_support.mpr hne)))
    have hrev_isKP : ∀ (c₁ c₂ : Fin (DynkinType.A r).rank → ℕ)
        (p : Fin (DynkinType.A r).numRoots → ℕ),
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦ (c₁ k : ℚ)) p →
        (∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → c₁ k = 0) →
        (∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → c₂ k = 0) →
        (∀ (k : Fin (DynkinType.A r).rank) (hki : (k : ℕ) + 1 ≤ i - 1),
          c₁ ⟨i - ((k : ℕ) + 1) - 1, by change i - ((k : ℕ) + 1) - 1 < r; omega⟩ = c₂ k) →
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦ (c₂ k : ℚ)) (revFun p) := by
      intro c₁ c₂ p hp hc₁0 hc₂0 hcsym
      rw [isKostantPartition_simpleRootSpan_iff]
      have hp_iff := (isKostantPartition_simpleRootSpan_iff r hr c₁ p).mp hp
      refine ⟨?_, ?_⟩
      · intro β hβ
        rw [Function.mem_support] at hβ
        by_cases hcond :
            β ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧ posRootHi r β ≤ i - 1
        · exact (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) β).mp hcond.1
        · exfalso
          apply hβ
          simp only [revFun, hcond, ↓reduceIte]
      · intro k
        by_cases hki : (k : ℕ) + 1 ≤ i - 1
        · let k' : Fin (DynkinType.A r).rank := ⟨i - ((k : ℕ) + 1) - 1, by
            change i - ((k : ℕ) + 1) - 1 < r; omega⟩
          have hk'_val : (k' : ℕ) + 1 = i - ((k : ℕ) + 1) := by
            change i - ((k : ℕ) + 1) - 1 + 1 = i - ((k : ℕ) + 1); omega
          have hsum_k' := hp_iff.2 k'
          have hc_eq : c₁ k' = c₂ k := hcsym k hki
          rw [hc_eq] at hsum_k'
          rw [← hsum_k']
          refine Finset.sum_nbij'
            (fun β : posRootsFinset (typeARootSystem r hr) (typeABase r hr) ↦
              if h : posRootHi r β.1 ≤ i - 1 then ⟨revRoot β.1, hrev_mem β h⟩ else β)
            (fun α : posRootsFinset (typeARootSystem r hr) (typeABase r hr) ↦
              if h : posRootHi r α.1 ≤ i - 1 then ⟨revRoot α.1, hrev_mem α h⟩ else α)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun β _ ↦ by
              split_ifs with h1 h2
              · exact Subtype.ext (hrev_invol β h1)
              · exfalso; apply h2; rw [hrev_hi β h1]; have := (posRoot_bounds r hr β.2).1; omega
              · rfl)
            (fun α _ ↦ by
              split_ifs with h1 h2
              · exact Subtype.ext (hrev_invol α h1)
              · exfalso; apply h2; rw [hrev_hi α h1]; have := (posRoot_bounds r hr α.2).1; omega
              · rfl)
            (fun β _ ↦ by
              rw [hrevFun_pos p β]
              by_cases hβ : posRootHi r β.1 ≤ i - 1
              · simp only [hβ, ↓reduceDIte, ↓reduceIte]
                rw [hrev_lo β hβ, hrev_hi β hβ, hk'_val]
                by_cases hc1 : posRootLo r β.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r β.1 <;>
                  by_cases hc2 : i - posRootHi r β.1 ≤ i - ((k : ℕ) + 1) ∧
                    i - ((k : ℕ) + 1) ≤ i - posRootLo r β.1 <;>
                  simp only [hc1, hc2, ↓reduceIte]
                · exfalso; have := hc1.1; have := hc1.2; omega
                · exfalso; have := hc2.1; have := hc2.2; omega
              · simp only [hβ, ↓reduceDIte, ↓reduceIte,
                  hzero_of_gt c₁ p hp hc₁0 β.1 (fun h ↦ hβ h.2), ite_self])
        · rw [hc₂0 k hki, Finset.sum_eq_zero_iff]
          intro β _
          rw [hrevFun_pos p β]
          split_ifs <;> omega
    have hrev_invol_fun : ∀ (c : Fin (DynkinType.A r).rank → ℕ)
        (p : Fin (DynkinType.A r).numRoots → ℕ),
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦ (c k : ℚ)) p →
        (∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → c k = 0) →
        revFun (revFun p) = p := by
      intro c p hp hc0
      funext α
      by_cases hα :
          α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧ posRootHi r α ≤ i - 1
      · have hα_mem' : revRoot α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) :=
          hrev_mem ⟨α, hα.1⟩ hα.2
        have hα_le' : posRootHi r (revRoot α) ≤ i - 1 := by
          rw [hrev_hi ⟨α, hα.1⟩ hα.2]
          dsimp only
          have := (posRoot_bounds r hr hα.1).1
          omega
        simp only [revFun, hα, hα_mem', hα_le', and_self, ↓reduceIte]
        exact congrArg p (hrev_invol ⟨α, hα.1⟩ hα.2)
      · simp only [revFun, hα, ↓reduceIte]
        exact (hzero_of_gt c p hp hc0 α hα).symm
    have hrev_partCount : ∀ (c : Fin (DynkinType.A r).rank → ℕ)
        (p : Fin (DynkinType.A r).numRoots → ℕ),
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦ (c k : ℚ)) p →
        (∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → c k = 0) →
        RootPairing.kostantPartitionPartCount (typeARootSystem r hr) (typeABase r hr) p =
          RootPairing.kostantPartitionPartCount
            (typeARootSystem r hr) (typeABase r hr) (revFun p) := by
      intro c p hp hc0
      rw [RootPairing.kostantPartitionPartCount_def, RootPairing.kostantPartitionPartCount_def]
      refine Finset.sum_nbij'
        (fun α : Fin (DynkinType.A r).numRoots ↦
          if α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
              posRootHi r α ≤ i - 1 then
            revRoot α
          else α)
        (fun β : Fin (DynkinType.A r).numRoots ↦
          if β ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
              posRootHi r β ≤ i - 1 then
            revRoot β
          else β)
        ?_ ?_ ?_ ?_ ?_
      · intro α hα
        split_ifs with h
        · exact hrev_mem ⟨α, h.1⟩ h.2
        · exact hα
      · intro β hβ
        split_ifs with h
        · exact hrev_mem ⟨β, h.1⟩ h.2
        · exact hβ
      · intro α _
        split_ifs with h1 h2
        · exact hrev_invol ⟨α, h1.1⟩ h1.2
        · exfalso
          apply h2
          refine ⟨hrev_mem ⟨α, h1.1⟩ h1.2, ?_⟩
          rw [hrev_hi ⟨α, h1.1⟩ h1.2]
          dsimp only
          have := (posRoot_bounds r hr h1.1).1
          omega
        · rfl
      · intro β _
        split_ifs with h1 h2
        · exact hrev_invol ⟨β, h1.1⟩ h1.2
        · exfalso
          apply h2
          refine ⟨hrev_mem ⟨β, h1.1⟩ h1.2, ?_⟩
          rw [hrev_hi ⟨β, h1.1⟩ h1.2]
          dsimp only
          have := (posRoot_bounds r hr h1.1).1
          omega
        · rfl
      · intro α hα
        by_cases hle : posRootHi r α ≤ i - 1
        · have hcond :
              α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
                posRootHi r α ≤ i - 1 := ⟨hα, hle⟩
          have hcond' :
              revRoot α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
                posRootHi r (revRoot α) ≤ i - 1 := by
            refine ⟨hrev_mem ⟨α, hα⟩ hle, ?_⟩
            rw [hrev_hi ⟨α, hα⟩ hle]
            dsimp only
            have := (posRoot_bounds r hr hα).1
            omega
          rw [ite_eq_left hcond]
          dsimp only [revFun]
          rw [ite_eq_left hcond']
          exact (congrArg p (hrev_invol ⟨α, hα⟩ hle)).symm
        · have hnot :
              ¬(α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr) ∧
                posRootHi r α ≤ i - 1) := fun h ↦ hle h.2
          rw [ite_eq_right hnot]
          dsimp only [revFun]
          rw [ite_eq_right hnot]
          exact hzero_of_gt c p hp hc0 α hnot
    let cL : Fin (DynkinType.A r).rank → ℕ := fun k ↦
      if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S then 1 else 0
    let cR : Fin (DynkinType.A r).rank → ℕ := fun k ↦
      if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S_refl then 1 else 0
    let μL : TypeAWeightSpace r := simpleRootSpan r hr fun k ↦ (cL k : ℚ)
    let μR : TypeAWeightSpace r := simpleRootSpan r hr fun k ↦ (cR k : ℚ)
    have hcL0 : ∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → cL k = 0 := by
      intro k hki
      simp only [cL, Finset.mem_sdiff, Finset.mem_Icc]; split_ifs <;> omega
    have hcR0 : ∀ k : Fin (DynkinType.A r).rank, ¬((k : ℕ) + 1 ≤ i - 1) → cR k = 0 := by
      intro k hki
      simp only [cR, Finset.mem_sdiff, Finset.mem_Icc]; split_ifs <;> omega
    have hcLR : ∀ (k : Fin (DynkinType.A r).rank) (hki : (k : ℕ) + 1 ≤ i - 1),
        cL ⟨i - ((k : ℕ) + 1) - 1, by change i - ((k : ℕ) + 1) - 1 < r; omega⟩ = cR k := by
      intro k hki
      let k' : Fin (DynkinType.A r).rank := ⟨i - ((k : ℕ) + 1) - 1, by
        change i - ((k : ℕ) + 1) - 1 < r; omega⟩
      have hk'_val : (k' : ℕ) + 1 = i - ((k : ℕ) + 1) := by
        change i - ((k : ℕ) + 1) - 1 + 1 = i - ((k : ℕ) + 1); omega
      change cL k' = cR k
      simp only [cL, cR, hk'_val, Finset.mem_sdiff, Finset.mem_Icc, S_refl, Finset.mem_image]
      by_cases h1 : (1 ≤ i - ((k : ℕ) + 1) ∧ i - ((k : ℕ) + 1) ≤ i - 1) ∧
          i - ((k : ℕ) + 1) ∉ S <;>
        by_cases h2 : (1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i - 1) ∧
          ¬∃ x ∈ S, i - x = (k : ℕ) + 1 <;>
        simp only [h1, h2, ↓reduceIte]
      · exfalso
        apply h2
        refine ⟨⟨by omega, hki⟩, ?_⟩
        clear h2
        rintro ⟨x, hx, hxi⟩
        have hx_bounds := Finset.mem_Icc.mp (hsub hx)
        have hx_eq : x = i - ((k : ℕ) + 1) := by omega
        exact h1.2 (hx_eq ▸ hx)
      · exfalso
        apply h1
        refine ⟨⟨by omega, by omega⟩, fun hmem ↦ h2.2 ⟨i - ((k : ℕ) + 1), hmem, by omega⟩⟩
    have hcRL : ∀ (k : Fin (DynkinType.A r).rank) (hki : (k : ℕ) + 1 ≤ i - 1),
        cR ⟨i - ((k : ℕ) + 1) - 1, by change i - ((k : ℕ) + 1) - 1 < r; omega⟩ = cL k := by
      intro k hki
      let k' : Fin (DynkinType.A r).rank := ⟨i - ((k : ℕ) + 1) - 1, by
        change i - ((k : ℕ) + 1) - 1 < r; omega⟩
      have hk'_val : (k' : ℕ) + 1 = i - ((k : ℕ) + 1) := by
        change i - ((k : ℕ) + 1) - 1 + 1 = i - ((k : ℕ) + 1); omega
      change cR k' = cL k
      simp only [cL, cR, hk'_val, Finset.mem_sdiff, Finset.mem_Icc, S_refl, Finset.mem_image]
      by_cases h1 : (1 ≤ i - ((k : ℕ) + 1) ∧ i - ((k : ℕ) + 1) ≤ i - 1) ∧
          ¬∃ x ∈ S, i - x = i - ((k : ℕ) + 1) <;>
        by_cases h2 : (1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i - 1) ∧
          (k : ℕ) + 1 ∉ S <;>
        simp only [h1, h2, ↓reduceIte]
      · exfalso
        apply h2
        refine ⟨⟨by omega, hki⟩, fun hmem ↦ h1.2 ⟨(k : ℕ) + 1, hmem, by omega⟩⟩
      · exfalso
        apply h1
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        clear h1
        rintro ⟨x, hx, hxi⟩
        have hx_bounds := Finset.mem_Icc.mp (hsub hx)
        have hx_eq : x = (k : ℕ) + 1 := by omega
        exact h2.2 (hx_eq ▸ hx)
    have hcL_eq : (simpleRootSpan r hr fun k ↦
          if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S then (1 : ℚ) else 0) = μL := by
      dsimp only [μL]; congr 1; funext k; simp [cL]
    have hcR_eq : (simpleRootSpan r hr fun k ↦
          if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S_refl then (1 : ℚ) else 0) = μR := by
      dsimp only [μR]; congr 1; funext k; simp [cR]
    rw [hcL_eq, hcR_eq]
    let _ : Fintype {p : Fin (DynkinType.A r).numRoots → ℕ //
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μL p} :=
      Fintype.ofFinite _
    let _ : Fintype {q : Fin (DynkinType.A r).numRoots → ℕ //
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μR q} :=
      Fintype.ofFinite _
    change RootPairing.kostantQPartition (typeARootSystem r hr) (typeABase r hr) μL =
      RootPairing.kostantQPartition (typeARootSystem r hr) (typeABase r hr) μR
    rw [RootPairing.kostantQPartition_eq_sum, RootPairing.kostantQPartition_eq_sum]
    refine Finset.sum_nbij'
      (fun p : {p : Fin (DynkinType.A r).numRoots → ℕ //
          IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μL p} ↦
        ⟨revFun p.1, hrev_isKP cL cR p.1 p.2 hcL0 hcR0 hcLR⟩)
      (fun q : {q : Fin (DynkinType.A r).numRoots → ℕ //
          IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μR q} ↦
        ⟨revFun q.1, hrev_isKP cR cL q.1 q.2 hcR0 hcL0 hcRL⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ ↦ Subtype.ext (hrev_invol_fun cL p.1 p.2 hcL0))
      (fun q _ ↦ Subtype.ext (hrev_invol_fun cR q.1 q.2 hcR0))
      (fun p _ ↦ congrArg ((Polynomial.X : Polynomial ℤ) ^ ·) (hrev_partCount cL p.1 p.2 hcL0))
  rw [hbij_part, qKostantPartition_simpleRootSpan_Icc_sdiff_right r hr S_refl.card
    le_rfl (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ r) rfl hsub_refl hnc_refl,
    hcard_refl]
  by_cases hi1S : i - 1 ∈ S
  · have h1R : 1 ∈ S_refl := h1_mem.mpr hi1S
    have hcont' : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
        (by omega) (by omega) := hcont.mpr hi1S
    simp only [h1R, hcont', ↓reduceIte]
    congr 2; omega
  · have h1R : 1 ∉ S_refl := fun h ↦ hi1S (h1_mem.mp h)
    have hcont' : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
        (by omega) (by omega) := fun h ↦ hi1S (hcont.mp h)
    simp only [h1R, hcont', ↓reduceIte]
    congr 2; omega

/-- **Proposition 3.7**:
For `\mu = \alpha_i + \dots + \alpha_j` (`2 \le i \le j \le r - 1`) and
`w \in \mathcal{A}(\tilde{\alpha}, \mu)`,
`\wp_q(w(\tilde{\alpha} + \rho) - \rho - \mu)` is given by the four cases depending on whether
`s_{i-1}` and `s_{j+1}` appear in a reduced expression for `w`. -/
theorem qKostantPartition_weylDotAction_interior {i j : ℕ}
    (hi2 : 2 ≤ i) (hij : i ≤ j) (hjr : j ≤ r - 1)
    (w : (typeARootSystem r hr).weylGroup)
    (hw : w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
      (typeAHighestRoot r hr) (typeAPosRoot r hr i j (by omega) hij (by omega))) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (w • (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr i j (by omega) hij (by omega)) =
      if containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) then
        if containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) then
          Polynomial.X ^ weylLengthTypeA r hr w *
            (1 + Polynomial.X) ^
              (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
                (typeAPosRoot r hr i j (by omega) hij (by omega)) -
                2 * weylLengthTypeA r hr w)
        else
          Polynomial.X ^ (1 + weylLengthTypeA r hr w) *
            (1 + Polynomial.X) ^
              (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
                (typeAPosRoot r hr i j (by omega) hij (by omega)) -
                2 * weylLengthTypeA r hr w - 1)
      else
        if containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) then
          Polynomial.X ^ (1 + weylLengthTypeA r hr w) *
            (1 + Polynomial.X) ^
              (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
                (typeAPosRoot r hr i j (by omega) hij (by omega)) -
                2 * weylLengthTypeA r hr w - 1)
        else
          Polynomial.X ^ (2 + weylLengthTypeA r hr w) *
            (1 + Polynomial.X) ^
              (r - rootConeHeight (typeARootSystem r hr) (typeABase r hr)
                (typeAPosRoot r hr i j (by omega) hij (by omega)) -
                2 * weylLengthTypeA r hr w - 2) := by
  obtain ⟨S, hsub, hnc, rfl⟩ :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr (by omega) hij (by omega) w).mp hw
  let S₁ := S ∩ Finset.Icc 2 (i - 1)
  let S₂ := S ∩ Finset.Icc (j + 1) (r - 1)
  have hS_union : S = S₁ ∪ S₂ := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_inter.mp hx1).2
    have := Finset.mem_Icc.mp (Finset.mem_inter.mp hx2).2
    omega
  have hS_card : S.card = S₁.card + S₂.card := by
    rw [hS_union, Finset.card_union_of_disjoint hS_disj]
  have hS₁_sub : S₁ ⊆ Finset.Icc 2 (i - 1) := Finset.inter_subset_right
  have hS₂_sub : S₂ ⊆ Finset.Icc (j + 1) (r - 1) := Finset.inter_subset_right
  have hS₁_nc : IsNonconsecutive S₁ := hnc.subset Finset.inter_subset_left
  have hS₂_nc : IsNonconsecutive S₂ := hnc.subset Finset.inter_subset_left
  have hS_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
    rcases Finset.mem_union.mp (hsub hx) with h | h <;>
      have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₁_1r : S₁ ⊆ Finset.Icc 1 r := Finset.Subset.trans Finset.inter_subset_left hS_1r
  have hS₂_1r : S₂ ⊆ Finset.Icc 1 r := Finset.Subset.trans Finset.inter_subset_left hS_1r
  let c₁ : Fin (DynkinType.A r).rank → ℕ := fun k ↦
    if (k : ℕ) + 1 ∈ Finset.Icc 1 (i - 1) \ S₁ then 1 else 0
  let c₂ : Fin (DynkinType.A r).rank → ℕ := fun k ↦
    if (k : ℕ) + 1 ∈ Finset.Icc (j + 1) r \ S₂ then 1 else 0
  have hsplit : weylProdOfSubset r hr S •
        (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
        weylVector (typeARootSystem r hr) (typeABase r hr) -
        typeAPosRoot r hr i j (by omega) hij (by omega) =
      simpleRootSpan r hr fun k ↦ ((c₁ k + c₂ k : ℕ) : ℚ) := by
    rw [weylDotAction_weylProdOfSubset_sub r hr (by omega) hij (by omega) hsub hnc]
    congr 1
    funext k
    dsimp only
    suffices hnat : c₁ k + c₂ k =
        if (k : ℕ) + 1 ∈ (Finset.Icc 1 (i - 1) ∪ Finset.Icc (j + 1) r) \ S then 1 else 0 by
      exact_mod_cast hnat.symm
    have hk_lt : (k : ℕ) < (DynkinType.A r).rank := k.isLt
    change (k : ℕ) < r at hk_lt
    have h0 : 1 ≤ (k : ℕ) + 1 := by omega
    have hr_le : (k : ℕ) + 1 ≤ r := by omega
    have hc1 : c₁ k = if (k : ℕ) + 1 ≤ i - 1 ∧ (k : ℕ) + 1 ∉ S then 1 else 0 := by
      simp only [c₁, S₁, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_inter]
      by_cases h1 : (k : ℕ) + 1 ≤ i - 1
      · by_cases hS : (k : ℕ) + 1 ∈ S
        · have h2le : 2 ≤ (k : ℕ) + 1 := by
            rcases Finset.mem_union.mp (hsub hS) with ha | hb
            · exact (Finset.mem_Icc.mp ha).1
            · have := (Finset.mem_Icc.mp hb).1; exfalso; omega
          simp [h0, h1, hS, h2le]
        · simp [h0, h1, hS]
      · simp [h1]
    have hc2 : c₂ k = if j + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ∉ S then 1 else 0 := by
      simp only [c₂, S₂, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_inter]
      by_cases h2 : j + 1 ≤ (k : ℕ) + 1
      · by_cases hS : (k : ℕ) + 1 ∈ S
        · have hle_r1 : (k : ℕ) + 1 ≤ r - 1 := by
            rcases Finset.mem_union.mp (hsub hS) with ha | hb
            · have := (Finset.mem_Icc.mp ha).2; exfalso; omega
            · exact (Finset.mem_Icc.mp hb).2
          simp [hr_le, h2, hS, hle_r1]
        · simp [hr_le, h2, hS]
      · simp [h2]
    rw [hc1, hc2]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc]
    by_cases h1 : (k : ℕ) + 1 ≤ i - 1
    · have h2 : ¬(j + 1 ≤ (k : ℕ) + 1) := by omega
      by_cases hS : (k : ℕ) + 1 ∈ S <;> simp [h0, h1, h2, hS]
    · by_cases h2 : j + 1 ≤ (k : ℕ) + 1
      · by_cases hS : (k : ℕ) + 1 ∈ S <;> simp [hr_le, h1, h2, hS]
      · simp [h1, h2]
  have hfactor : qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦ ((c₁ k + c₂ k : ℕ) : ℚ)) =
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (weylProdOfSubset r hr S₁ •
            (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
          weylVector (typeARootSystem r hr) (typeABase r hr) -
          typeAPosRoot r hr i r (by omega) (by omega) le_rfl) *
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (weylProdOfSubset r hr S₂ •
            (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
          weylVector (typeARootSystem r hr) (typeABase r hr) -
          typeAPosRoot r hr 1 j le_rfl (by omega) (by omega)) := by
    rw [qKostantPartition_simpleRootSpan_add_of_sep r hr (i - 1) c₁ c₂
      (fun k hk ↦ by simp only [c₁, Finset.mem_sdiff, Finset.mem_Icc]; split_ifs <;> omega)
      (fun k hk ↦ by simp only [c₂, Finset.mem_sdiff, Finset.mem_Icc]; split_ifs <;> omega),
      weylDotAction_weylProdOfSubset_sub r hr (by omega) (by omega) le_rfl
        (Finset.Subset.trans hS₁_sub Finset.subset_union_left) hS₁_nc,
      weylDotAction_weylProdOfSubset_sub r hr le_rfl (by omega) (by omega)
        (Finset.Subset.trans hS₂_sub Finset.subset_union_right) hS₂_nc]
    congr 3
    · funext k
      have hk_lt : (k : ℕ) < (DynkinType.A r).rank := k.isLt
      change (k : ℕ) < r at hk_lt
      have h0 : 1 ≤ (k : ℕ) + 1 := by omega
      by_cases h1 : (k : ℕ) + 1 ≤ i - 1 <;>
        by_cases hS : (k : ℕ) + 1 ∈ S₁ <;>
        simp [c₁, h0, h1, hS] <;> omega
    · funext k
      have hk_lt : (k : ℕ) < (DynkinType.A r).rank := k.isLt
      change (k : ℕ) < r at hk_lt
      have hr_le : (k : ℕ) + 1 ≤ r := by omega
      by_cases h2 : j + 1 ≤ (k : ℕ) + 1 <;>
        by_cases hS : (k : ℕ) + 1 ∈ S₂ <;>
        simp [c₂, hr_le, h2, hS] <;> omega
  have hcard_bound : ∀ {T : Finset ℕ} {a b : ℕ},
      T ⊆ Finset.Icc a b → IsNonconsecutive T → 2 * T.card ≤ b + 2 - a := by
    intro T a b hTsub hTnc
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hab := Finset.mem_Icc.mp (hTsub hx₀)
      have hinj : Set.InjOn (fun x ↦ (x - a) / 2) (T : Set ℕ) := fun x hx y hy hxy ↦ by
        dsimp only at hxy
        have ha_x := (Finset.mem_Icc.mp (hTsub hx)).1
        have ha_y := (Finset.mem_Icc.mp (hTsub hy)).1
        by_contra hne
        have hdiff : x + 1 = y ∨ y + 1 = x := by omega
        rcases hdiff with h1 | h2
        · exact (isNonconsecutive_iff_forall_ne _).mp hTnc x hx y hy h1
        · exact (isNonconsecutive_iff_forall_ne _).mp hTnc y hy x hx h2
      have himg : T.image (fun x ↦ (x - a) / 2) ⊆ Finset.Icc 0 ((b - a) / 2) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have := Finset.mem_Icc.mp (hTsub hx)
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hle
      omega
  have hS₁_bound : 2 * S₁.card ≤ i - 1 := by
    have := hcard_bound hS₁_sub hS₁_nc; omega
  have hS₂_bound : 2 * S₂.card ≤ r - j := by
    have := hcard_bound hS₂_sub hS₂_nc; omega
  have hS₁_not_bound : i - 1 ∉ S₁ → 2 * S₁.card + 1 ≤ i - 1 := by
    intro hnot
    have hsub' : S₁ ⊆ Finset.Icc 2 (i - 2) := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hS₁_sub hx)
      have hne : x ≠ i - 1 := fun h ↦ hnot (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := hcard_bound hsub' hS₁_nc; omega
  have hS₂_not_bound : j + 1 ∉ S₂ → 2 * S₂.card + 1 ≤ r - j := by
    intro hnot
    have hsub' : S₂ ⊆ Finset.Icc (j + 2) (r - 1) := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hS₂_sub hx)
      have hne : x ≠ j + 1 := fun h ↦ hnot (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := hcard_bound hsub' hS₂_nc; omega
  have hw₁ : weylProdOfSubset r hr S₁ ∈
      weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) (by omega) le_rfl) :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr (by omega) (by omega) le_rfl _).mpr
      ⟨S₁, Finset.Subset.trans hS₁_sub Finset.subset_union_left, hS₁_nc, rfl⟩
  have hw₂ : weylProdOfSubset r hr S₂ ∈
      weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl (by omega) (by omega)) :=
    (mem_weylAlternationSet_iff_exists_nonconsecutive r hr le_rfl (by omega) (by omega) _).mpr
      ⟨S₂, Finset.Subset.trans hS₂_sub Finset.subset_union_right, hS₂_nc, rfl⟩
  rw [hsplit, hfactor,
    qKostantPartition_weylDotAction_left r hr hi2 (by omega) (weylProdOfSubset r hr S₁) hw₁,
    qKostantPartition_weylDotAction_right r hr (by omega) hjr (weylProdOfSubset r hr S₂) hw₂,
    weylLengthTypeA_weylProdOfSubset r hr hS_1r hnc,
    weylLengthTypeA_weylProdOfSubset r hr hS₁_1r hS₁_nc,
    weylLengthTypeA_weylProdOfSubset r hr hS₂_1r hS₂_nc,
    rootConeHeight_typeAPosRoot r hr (by omega) hij (by omega),
    rootConeHeight_typeAPosRoot r hr (by omega) (by omega) le_rfl,
    rootConeHeight_typeAPosRoot r hr le_rfl (by omega) (by omega),
    hS_card]
  have hi1_iff : i - 1 ∈ S₁ ↔ i - 1 ∈ S :=
    ⟨fun h ↦ (Finset.mem_inter.mp h).1, fun h ↦ Finset.mem_inter.mpr ⟨h, by
      rcases Finset.mem_union.mp (hsub h) with h1 | h2
      · exact h1
      · have := Finset.mem_Icc.mp h2; exfalso; omega⟩⟩
  have hj1_iff : j + 1 ∈ S₂ ↔ j + 1 ∈ S :=
    ⟨fun h ↦ (Finset.mem_inter.mp h).1, fun h ↦ Finset.mem_inter.mpr ⟨h, by
      rcases Finset.mem_union.mp (hsub h) with h1 | h2
      · have := Finset.mem_Icc.mp h1; exfalso; omega
      · exact h2⟩⟩
  have hcontL : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
      (by omega) (by omega) ↔ i - 1 ∈ S :=
    containsSimpleReflTypeA_weylProdOfSubset_iff r hr hS_1r hnc (by omega) (by omega)
  have hcontR : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
      (by omega) (by omega) ↔ j + 1 ∈ S :=
    containsSimpleReflTypeA_weylProdOfSubset_iff r hr hS_1r hnc (by omega) (by omega)
  have hcontL₁ : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S₁) (i - 1)
      (by omega) (by omega) ↔ i - 1 ∈ S :=
    (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hS₁_1r hS₁_nc (by omega) (by omega)).trans
      hi1_iff
  have hcontR₂ : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S₂) (j + 1)
      (by omega) (by omega) ↔ j + 1 ∈ S :=
    (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hS₂_1r hS₂_nc (by omega) (by omega)).trans
      hj1_iff
  by_cases hL : i - 1 ∈ S
  · have hL_S := hcontL.mpr hL
    have hL_S₁ := hcontL₁.mpr hL
    by_cases hR : j + 1 ∈ S
    · have hR_S := hcontR.mpr hR
      have hR_S₂ := hcontR₂.mpr hR
      simp only [hL_S, hL_S₁, hR_S, hR_S₂, ↓reduceIte]
      rw [← mul_mul_mul_comm, ← pow_add, ← pow_add]
      congr 2; omega
    · have hR_S : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
          (by omega) (by omega) := fun h ↦ hR (hcontR.mp h)
      have hR_S₂ : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S₂) (j + 1)
          (by omega) (by omega) := fun h ↦ hR (hcontR₂.mp h)
      simp only [hL_S, hL_S₁, hR_S, hR_S₂, ↓reduceIte]
      have := hS₂_not_bound (fun h ↦ hR (hj1_iff.mp h))
      rw [← mul_mul_mul_comm, ← pow_add, ← pow_add]
      congr 1
      · congr 1; omega
      · congr 1; omega
  · have hL_S : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (i - 1)
        (by omega) (by omega) := fun h ↦ hL (hcontL.mp h)
    have hL_S₁ : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S₁) (i - 1)
        (by omega) (by omega) := fun h ↦ hL (hcontL₁.mp h)
    by_cases hR : j + 1 ∈ S
    · have hR_S := hcontR.mpr hR
      have hR_S₂ := hcontR₂.mpr hR
      simp only [hL_S, hL_S₁, hR_S, hR_S₂, ↓reduceIte]
      have := hS₁_not_bound (fun h ↦ hL (hi1_iff.mp h))
      rw [← mul_mul_mul_comm, ← pow_add, ← pow_add]
      congr 1
      · congr 1; omega
      · congr 1; omega
    · have hR_S : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) (j + 1)
          (by omega) (by omega) := fun h ↦ hR (hcontR.mp h)
      have hR_S₂ : ¬ containsSimpleReflTypeA r hr (weylProdOfSubset r hr S₂) (j + 1)
          (by omega) (by omega) := fun h ↦ hR (hcontR₂.mp h)
      simp only [hL_S, hL_S₁, hR_S, hR_S₂, ↓reduceIte]
      have := hS₁_not_bound (fun h ↦ hL (hi1_iff.mp h))
      have := hS₂_not_bound (fun h ↦ hR (hj1_iff.mp h))
      rw [← mul_mul_mul_comm, ← pow_add, ← pow_add]
      congr 1
      · congr 1; omega
      · congr 1; omega

end TypeAQKostantWeyl

/-- Alternating binomial polynomial identity used in Section 4 (`\eqref{expression for N_{j+1}}`--
`\eqref{Expression for Y_{i-1}}`):
`\sum_{k=0}^{\lfloor (n-1)/2 \rfloor} (-1)^k \binom{n-1-k}{k} q^{k+1} (1+q)^{n-1-2k} =`
`\sum_{t=1}^n q^t` for all `n \ge 1`. -/
theorem alt_choose_q_pow_sum_eq_geom_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range ((n - 1) / 2 + 1),
      ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (n - 1 - k) k : Polynomial ℤ) *
        Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (n - 1 - 2 * k)) =
    ∑ t ∈ Finset.Icc 1 n, Polynomial.X ^ t := by
  let S : ℕ → Polynomial ℤ := fun m ↦
    ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (m - 1 - k) k : Polynomial ℤ) *
        Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (m - 1 - 2 * k)
  change S n = ∑ t ∈ Finset.Icc 1 n, Polynomial.X ^ t
  have hS1 : S 1 = Polynomial.X := by
    simp [S]
  have hS2 : S 2 = Polynomial.X + Polynomial.X ^ 2 := by
    simp [S]
    ring
  have hrec : ∀ m : ℕ, 1 ≤ m → S (m + 2) = (1 + Polynomial.X) * S (m + 1) - Polynomial.X * S m := by
    intro m hm
    let B := (m + 1) / 2 + 1
    have hB1 : m / 2 + 1 ≤ B := by omega
    have hB2 : (m - 1) / 2 + 1 + 1 ≤ B := by omega
    have hS_m2 : S (m + 2) =
        ∑ k ∈ Finset.range B,
          ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (m + 1 - k) k : Polynomial ℤ) *
            Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (m + 1 - 2 * k) := by
      simp only [S]
      rfl
    have hS_m1 : S (m + 1) =
        ∑ k ∈ Finset.range B,
          ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (m - k) k : Polynomial ℤ) *
            Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (m - 2 * k) := by
      simp only [S, Nat.add_sub_cancel]
      refine Finset.sum_subset (Finset.range_mono hB1) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      have hch0 : Nat.choose (m - k) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
    have hS_m : S m =
        ∑ k ∈ Finset.range (B - 1),
          ((-1 : ℤ) ^ k : Polynomial ℤ) * (Nat.choose (m - 1 - k) k : Polynomial ℤ) *
            Polynomial.X ^ (k + 1) * (1 + Polynomial.X) ^ (m - 1 - 2 * k) := by
      simp only [S]
      refine Finset.sum_subset (Finset.range_mono (by omega : (m - 1) / 2 + 1 ≤ B - 1))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      have hch0 : Nat.choose (m - 1 - k) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
    have hB_pos : 1 ≤ B := by omega
    have hB_eq : B = (B - 1) + 1 := (Nat.sub_add_cancel hB_pos).symm
    rw [hS_m2, hS_m1, hS_m]
    conv_lhs => rw [hB_eq]; rw [Finset.sum_range_succ']
    conv_rhs => lhs; arg 2; rw [hB_eq]; rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      zero_add, pow_one, mul_zero]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hexp0 : (1 + (Polynomial.X : Polynomial ℤ)) *
          ((Polynomial.X : Polynomial ℤ) * (1 + (Polynomial.X : Polynomial ℤ)) ^ m) =
        (Polynomial.X : Polynomial ℤ) * (1 + (Polynomial.X : Polynomial ℤ)) ^ (m + 1) := by
      ring
    rw [hexp0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk' : k < (m + 1) / 2 := by simpa [B] using hk
    clear hk
    have hchoose : Nat.choose (m + 1 - (k + 1)) (k + 1) =
        Nat.choose (m - (k + 1)) (k + 1) + Nat.choose (m - 1 - k) k := by
      have hsub1 : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
      have hsub2 : m - (k + 1) = m - 1 - k := by omega
      rw [hsub1, Nat.choose_succ_succ, hsub2]
      ring
    have hexp2 : m + 1 - 2 * (k + 1) = m - 1 - 2 * k := by omega
    rw [hchoose, ← hexp2]
    push_cast
    have hp1 : (1 + (Polynomial.X : Polynomial ℤ)) * ((-1 : Polynomial ℤ) ^ (k + 1) *
          (Nat.choose (m - (k + 1)) (k + 1) : Polynomial ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ (k + 1 + 1) *
          (1 + (Polynomial.X : Polynomial ℤ)) ^ (m - 2 * (k + 1))) =
        (-1 : Polynomial ℤ) ^ (k + 1) *
          (Nat.choose (m - (k + 1)) (k + 1) : Polynomial ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ (k + 1 + 1) *
          (1 + (Polynomial.X : Polynomial ℤ)) ^ (m + 1 - 2 * (k + 1)) := by
      by_cases h2k : 2 * (k + 1) ≤ m
      · have hexp1 : m + 1 - 2 * (k + 1) = (m - 2 * (k + 1)) + 1 := by omega
        rw [hexp1, pow_succ']
        ring
      · have hch0 : Nat.choose (m - (k + 1)) (k + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
    have hp2 : (Polynomial.X : Polynomial ℤ) * ((-1 : Polynomial ℤ) ^ k *
          (Nat.choose (m - 1 - k) k : Polynomial ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ (k + 1) *
          (1 + (Polynomial.X : Polynomial ℤ)) ^ (m + 1 - 2 * (k + 1))) =
        - ((-1 : Polynomial ℤ) ^ (k + 1) *
          (Nat.choose (m - 1 - k) k : Polynomial ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ (k + 1 + 1) *
          (1 + (Polynomial.X : Polynomial ℤ)) ^ (m + 1 - 2 * (k + 1))) := by
      rw [pow_succ (-1 : Polynomial ℤ) k, pow_succ (Polynomial.X : Polynomial ℤ) (k + 1)]
      ring
    rw [hp1, hp2]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · rw [hS1]
      simp
    · rw [hS2]
      have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [h12, Finset.sum_pair (by decide)]
      ring
    · rw [hrec (m + 1) (by omega), ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      have hIcc2 : Finset.Icc 1 (m + 3) = insert (m + 3) (Finset.Icc 1 (m + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m + 3 ∉ Finset.Icc 1 (m + 2) := by simp
      rw [hIcc2, Finset.sum_insert hnot2, hIcc1, Finset.sum_insert hnot1]
      ring

end Papers.arxiv_2312_09986
