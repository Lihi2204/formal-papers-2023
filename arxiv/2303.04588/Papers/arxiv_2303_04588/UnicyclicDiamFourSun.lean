module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_04588.UnicyclicDiamFourProps

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Diameter-4 Unicyclic Families `H_3` through `H_9` (`arXiv:2303.04588v2`)

Formalizes the remaining diameter-4 unicyclic families in Section 3 (lines 401–460) of Qianfen Liao
and Weijun Liu, *The group vertex magicness of unicyclic graphs and bicyclic graphs*
(`arXiv:2303.04588v2`):
- `H_3(p_1, p_2, p_3)` (Proposition 3.9),
- `H_5(p_1, p_2, p_3)` (Proposition 3.10, and Corollary 3.11),
- Generalized suns `H_4(p_1, p_2, p_3, p_4)`, `H_6(p_1, p_2, p_3, p_4, p_5)`, `H_7(p_1, p_2, p_3)`,
  `H_8(p_1, p_2, p_3)`, and `H_9(p_1, p_2, p_3)` (lines 458–459).

All results are proved under standard Lean axioms.

## Main declarations

- `isUnicyclic_unicyclicH3`, `diam_unicyclicH3`, `prop_3_9_unicyclicH3_isVertexMagic_iff`,
  `not_isGroupVertexMagic_unicyclicH3`
- `isUnicyclic_unicyclicH5`, `diam_unicyclicH5`, `prop_3_10_unicyclicH5_isVertexMagic_iff`,
  `cor_3_11_unicyclicH5_zero_deg_three_isVertexMagic_iff`, `not_isGroupVertexMagic_unicyclicH5`
- `isGeneralizedSun_unicyclicH4`, `diam_unicyclicH4`, `unicyclicH4_isGroupVertexMagic_iff`
- `isGeneralizedSun_unicyclicH6`, `diam_unicyclicH6`, `unicyclicH6_isGroupVertexMagic_iff`
- `isGeneralizedSun_unicyclicH7`, `not_isVertexMagic_unicyclicH7`
- `isGeneralizedSun_unicyclicH8`, `not_isVertexMagic_unicyclicH8`
- `isGeneralizedSun_unicyclicH9`, `not_isVertexMagic_unicyclicH9`

## Source correspondence

Section 3 (lines 401–460) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

Line 458 (and Theorem 3.12 item (ii)) writes `H_4(p_1, p_2, p_3)` for the 4-cycle generalized sun
depicted as `H_4(p_1, p_2, p_3, p_4)` in Figure 3; here `unicyclicH4` carries all
four parameters `(p_1, p_2, p_3, p_4)`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

private lemma sum_fin_cast_eq_sun {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    ∑ i : Fin m, f i = ∑ j : Fin n, g j := by
  subst h
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma diam_le_of_forall_dist_le_sun {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) {d : ℕ} (h : ∀ u v : V, G.dist u v ≤ d) : G.diam ≤ d := by
  have : Nonempty V := hConn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact huv ▸ h u v

private lemma cycleGraph_isUnicyclic_sun {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isUnicyclic_iff]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  have h2 := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin]
  omega

/-! ### 1. Family `H_3(p_1, p_2, p_3)` (Proposition 3.9) -/

private lemma cycleGraph4_neighborSum_zero {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (cycleGraph 4).neighborSum f 0 = f 1 + f 3 := by
  have hnb : (cycleGraph 4).neighborFinset 0 = {1, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph4_neighborSum_one {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (cycleGraph 4).neighborSum f 1 = f 0 + f 2 := by
  have hnb : (cycleGraph 4).neighborFinset 1 = {0, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph4_neighborSum_two {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (cycleGraph 4).neighborSum f 2 = f 1 + f 3 := by
  have hnb : (cycleGraph 4).neighborFinset 2 = {1, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph4_neighborSum_three {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (cycleGraph 4).neighborSum f 3 = f 0 + f 2 := by
  have hnb : (cycleGraph 4).neighborFinset 3 = {0, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma unicyclicH3_two_le_deg {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (p₁ p₂ p₃ : ℕ) (w : Fin 4 ⊕ Fin k) :
    2 ≤ (stemHubCore (cycleGraph 4) 1 k).degree w + Sum.elim ![p₁, p₂, p₃, 0] q w := by
  rcases w with u | i
  · rw [degree_stemHubCore_inl, cycleGraph_degree_three_le]
    omega
  · rw [degree_stemHubCore_inr]
    have := hq i
    simp; omega

/-- For all `k, p₁, p₂, p₃ : ℕ` and `q : Fin k → ℕ`, `unicyclicH3 k q p₁ p₂ p₃` is unicyclic. -/
theorem isUnicyclic_unicyclicH3 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    (unicyclicH3 k q p₁ p₂ p₃).IsUnicyclic := by
  rw [isUnicyclic_attachPendants_iff, isUnicyclic_stemHubCore_iff]
  exact cycleGraph_isUnicyclic_sun (by omega)

/-- For `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH3 k q p₁ p₂ p₃` has diameter `4`. -/
theorem diam_unicyclicH3 {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (p₁ p₂ p₃ : ℕ) : (unicyclicH3 k q p₁ p₂ p₃).diam = 4 := by
  let B := stemHubCore (cycleGraph 4) 1 k
  let eB := stemHubCoreIsoAttachPendants (cycleGraph 4) 1 k
  have hConnC : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hConnB : B.Connected :=
    (eB.connected_iff).mpr (((cycleGraph 4).connected_attachPendants_iff _).mpr hConnC)
  have hConnG : (unicyclicH3 k q p₁ p₂ p₃).Connected :=
    (B.connected_attachPendants_iff _).mpr hConnB
  have hhub_le2 : ∀ a : Fin 4 ⊕ Fin k, B.dist a (Sum.inl 1) ≤ 2 := by
    rintro (u | i)
    · fin_cases u
      · change B.dist (Sum.inl 0) (Sum.inl 1) ≤ 2
        have h01 : B.Adj (Sum.inl 0) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 0 1).mpr (by decide : (cycleGraph 4).Adj 0 1)
        exact (dist_le h01.toWalk).trans (by simp)
      · change B.dist (Sum.inl 1) (Sum.inl 1) ≤ 2
        simp [SimpleGraph.dist_self]
      · change B.dist (Sum.inl 2) (Sum.inl 1) ≤ 2
        have h21 : B.Adj (Sum.inl 2) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 2 1).mpr (by decide : (cycleGraph 4).Adj 2 1)
        exact (dist_le h21.toWalk).trans (by simp)
      · change B.dist (Sum.inl 3) (Sum.inl 1) ≤ 2
        have h30 : B.Adj (Sum.inl 3) (Sum.inl 0) :=
          (stemHubCore_adj_inl_inl _ _ _ 3 0).mpr (by decide : (cycleGraph 4).Adj 3 0)
        have h01 : B.Adj (Sum.inl 0) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 0 1).mpr (by decide : (cycleGraph 4).Adj 0 1)
        have hd30 : B.dist (Sum.inl 3) (Sum.inl 0) ≤ 1 := (dist_le h30.toWalk).trans (by simp)
        have hd01 : B.dist (Sum.inl 0) (Sum.inl 1) ≤ 1 := (dist_le h01.toWalk).trans (by simp)
        exact (hConnB.dist_triangle (v := Sum.inl 0)).trans (by omega)
    · have hi1 : B.Adj (Sum.inr i) (Sum.inl 1) := (stemHubCore_adj_inr_inl _ _ _ i 1).mpr rfl
      exact (dist_le hi1.toWalk).trans (by simp)
  have hpend_hub_le1 : ∀ p : Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0] q w),
      B.dist p.1 (Sum.inl 1) ≤ 1 := by
    rintro ⟨u | i, j⟩
    · fin_cases u
      · change B.dist (Sum.inl 0) (Sum.inl 1) ≤ 1
        have h01 : B.Adj (Sum.inl 0) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 0 1).mpr (by decide : (cycleGraph 4).Adj 0 1)
        exact (dist_le h01.toWalk).trans (by simp)
      · change B.dist (Sum.inl 1) (Sum.inl 1) ≤ 1
        simp [SimpleGraph.dist_self]
      · change B.dist (Sum.inl 2) (Sum.inl 1) ≤ 1
        have h21 : B.Adj (Sum.inl 2) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 2 1).mpr (by decide : (cycleGraph 4).Adj 2 1)
        exact (dist_le h21.toWalk).trans (by simp)
      · exact j.elim0
    · have hi1 : B.Adj (Sum.inr i) (Sum.inl 1) := (stemHubCore_adj_inr_inl _ _ _ i 1).mpr rfl
      exact (dist_le hi1.toWalk).trans (by simp)
  have hupper : (unicyclicH3 k q p₁ p₂ p₃).diam ≤ 4 := by
    refine diam_le_of_forall_dist_le_sun hConnG fun x y ↦ ?_
    rcases x with a | pa <;> rcases y with b | pb
    · rw [dist_attachPendants_inl_inl]
      exact (hConnB.dist_triangle (v := Sum.inl 1)).trans
        (by have := hhub_le2 a; have := hhub_le2 b; rw [B.dist_comm (u := Sum.inl 1)]; omega)
    · rw [dist_attachPendants_inl_inr hConnB]
      have h1 := hhub_le2 a
      have h2 := hpend_hub_le1 pb
      have := hConnB.dist_triangle (u := a) (v := Sum.inl 1) (w := pb.1)
      rw [B.dist_comm (u := Sum.inl 1) (v := pb.1)] at this
      omega
    · rw [dist_attachPendants_inr_inl hConnB]
      have h1 := hpend_hub_le1 pa
      have h2 := hhub_le2 b
      have := hConnB.dist_triangle (u := pa.1) (v := Sum.inl 1) (w := b)
      rw [B.dist_comm (u := Sum.inl 1) (v := b)] at this
      omega
    · by_cases hpq : pa = pb
      · subst hpq; simp [SimpleGraph.dist_self]
      · rw [dist_attachPendants_inr_inr_of_ne hConnB _ hpq]
        have h1 := hpend_hub_le1 pa
        have h2 := hpend_hub_le1 pb
        have := hConnB.dist_triangle (u := pa.1) (v := Sum.inl 1) (w := pb.1)
        rw [B.dist_comm (u := Sum.inl 1) (v := pb.1)] at this
        omega
  refine le_antisymm hupper ?_
  have hed := connected_ediam_ne_top hConnG
  let x : (Fin 4 ⊕ Fin k) ⊕
      Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0] q w) := Sum.inl (Sum.inl 3)
  let y : (Fin 4 ⊕ Fin k) ⊕
      Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0] q w) :=
    Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩
  have hB_dist : B.dist (Sum.inl 3) (Sum.inr ⟨0, hk⟩) = 3 := by
    rw [← eB.dist_eq]
    simp only [eB, stemHubCoreIsoAttachPendants_inl, stemHubCoreIsoAttachPendants_inr]
    rw [dist_attachPendants_inl_inr hConnC, dist_cycleGraph_eq_min (by omega : 3 ≤ 4) 3 1]
    decide
  have hdist : (unicyclicH3 k q p₁ p₂ p₃).dist x y = 4 := by
    change (B.attachPendants (Sum.elim ![p₁, p₂, p₃, 0] q)).dist x y = 4
    rw [dist_attachPendants_inl_inr hConnB, hB_dist]
  calc 4 = (unicyclicH3 k q p₁ p₂ p₃).dist x y := hdist.symm
    _ ≤ (unicyclicH3 k q p₁ p₂ p₃).diam :=
      (unicyclicH3 k q p₁ p₂ p₃).dist_le_diam hed (u := x) (v := y)

/-- Proposition 3.9: for a finite additive abelian group `A` with
`3 ≤ Fintype.card A`, `1 ≤ k`, and `∀ i, 1 ≤ q i`, `unicyclicH3 k q p₁ p₂ p₃` is `A`-vertex magic
if and only if `p₁ = 0`, `p₂ = 0`, `p₃ = 0`, and `Nat.gcd (d(v₂) - 2) |A| ≠ 1`. -/
theorem prop_3_9_unicyclicH3_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    let G := unicyclicH3 k q p₁ p₂ p₃
    G.IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧
        Nat.gcd (G.degree (Sum.inl (Sum.inl 1)) - 2) (Fintype.card A) ≠ 1 := by
  intro G
  have hDeg := unicyclicH3_two_le_deg hq p₁ p₂ p₃
  have hd_eq : G.degree (Sum.inl (Sum.inl 1)) = 2 + k + p₂ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 4) 1 ![p₁, p₂, p₃, 0] q 1
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hp₃, hgcd⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hu_sup : ∀ i : Fin k, G.IsSupportVertex (Sum.inl (Sum.inr i)) := fun i ↦
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr (hq i)
    have hℓ_u : ∀ i : Fin k, ℓ (Sum.inl (Sum.inr i)) = g := fun i ↦
      hℓ.apply_eq_of_isSupportVertex (hu_sup i)
    have hg_ne0 : g ≠ 0 := hℓ.magicConstant_ne_zero_of_isSupportVertex (hu_sup ⟨0, hk⟩)
    have hs₃ := hsum (Sum.inl (Sum.inl 3))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 4) (by decide : (3 : Fin 4) ≠ 1),
      cycleGraph4_neighborSum_three,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0]) (u := 3) rfl, add_zero] at hs₃
    have hp₁ : p₁ = 0 := by
      by_contra hp₁_ne
      have hv₁_sup : G.IsSupportVertex (Sum.inl (Sum.inl 0)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
          (by change 0 < p₁; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₁_sup] at hs₃
      exact hne0 (Sum.inl (Sum.inl 2)) (by simpa using congrArg (fun x ↦ -g + x) hs₃)
    have hp₃ : p₃ = 0 := by
      by_contra hp₃_ne
      have hv₃_sup : G.IsSupportVertex (Sum.inl (Sum.inl 2)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 2)).mpr
          (by change 0 < p₃; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₃_sup] at hs₃
      exact hne0 (Sum.inl (Sum.inl 0)) (by simpa using congrArg (fun x ↦ x - g) hs₃)
    have hs₂ := hsum (Sum.inl (Sum.inl 2))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 4) (by decide : (2 : Fin 4) ≠ 1),
      cycleGraph4_neighborSum_two,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0]) (u := 2) (by simpa using hp₃), add_zero]
      at hs₂
    have hp₂ : p₂ = 0 := by
      by_contra hp₂_ne
      have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
          (by change 0 < p₂; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₂_sup] at hs₂
      exact hne0 (Sum.inl (Sum.inl 3)) (by simpa using congrArg (fun x ↦ -g + x) hs₂)
    have hs₁ := hsum (Sum.inl (Sum.inl 1))
    rw [neighborSum_stemHub_inl_hub, cycleGraph4_neighborSum_one,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0]) (u := 1) (by simpa using hp₂), add_zero] at hs₁
    simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₁
    rw [hs₃] at hs₁
    have hkg : (G.degree (Sum.inl (Sum.inl 1)) - 2) • g = 0 := by
      rw [hd_eq, hp₂]
      have hk_eq : 2 + k + 0 - 2 = k := by omega
      rw [hk_eq]
      exact add_left_cancel (hs₁.trans (add_zero g).symm)
    exact ⟨hp₁, hp₂, hp₃, (exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one _).mp ⟨g, hg_ne0, hkg⟩⟩
  · subst hp₁; subst hp₂; subst hp₃
    have hgcd' : Nat.gcd k (Fintype.card A) ≠ 1 := by
      have : G.degree (Sum.inl (Sum.inl 1)) - 2 = k := by rw [hd_eq]; omega
      rwa [← this]
    obtain ⟨g, hg0, hkg⟩ := (exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one k).mpr hgcd'
    obtain ⟨g₁, hg₁, hg₁g⟩ := exists_ne_zero_ne_of_three_le_card hA g
    let g₂ : A := g - g₁
    have hg₂ : g₂ ≠ 0 := sub_ne_zero.mpr hg₁g.symm
    have hg₁₂ : g₁ + g₂ = g := add_sub_cancel g₁ g
    have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = g₂ :=
      fun i ↦ lemma_2_4_exists_nonzero_sum_of_one_le hA hg₂ (hq i)
    choose fq hfq_ne hfq_sum using hex_fq
    let baseLbl : Fin 4 → A := ![g₁, g₁, g₂, g₂]
    let ℓ : ((Fin 4 ⊕ Fin k) ⊕
        Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![0, 0, 0, 0] q w)) → A := fun x ↦
      match x with
      | Sum.inl (Sum.inl u) => baseLbl u
      | Sum.inl (Sum.inr _) => g
      | Sum.inr ⟨Sum.inl u, j⟩ => by exfalso; fin_cases u <;> exact j.elim0
      | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
    refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ((u | i) | ⟨u | i, j⟩)
      · fin_cases u <;> first | exact hg₁ | exact hg₂
      · exact hg0
      · fin_cases u <;> exact j.elim0
      · exact hfq_ne i j
    · rintro ((u | i) | ⟨w, j⟩)
      · fin_cases u
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 4) (by decide : (0 : Fin 4) ≠ 1),
            cycleGraph4_neighborSum_zero,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 0) rfl, add_zero]
          exact hg₁₂
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
          rw [neighborSum_stemHub_inl_hub, cycleGraph4_neighborSum_one,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 1) rfl, add_zero]
          change (g₁ + g₂) + ∑ _ : Fin k, g = g
          rw [hg₁₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hkg, add_zero]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 4) (by decide : (2 : Fin 4) ≠ 1),
            cycleGraph4_neighborSum_two,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 2) rfl, add_zero]
          exact hg₁₂
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 3)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 4) (by decide : (3 : Fin 4) ≠ 1),
            cycleGraph4_neighborSum_three,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0]) (u := 3) rfl, add_zero]
          exact hg₁₂
      · rw [neighborSum_stemHub_inr]
        have hq_sum :
            ∑ j : Fin (Sum.elim ![0, 0, 0, 0] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
              ∑ j : Fin (q i), fq i j :=
          sum_fin_cast_eq_sun rfl _ _ fun _ ↦ rfl
        rw [hq_sum, hfq_sum i]
        exact hg₁₂
      · rw [neighborSum_attachPendants_inr]
        rcases w with u | i
        · exfalso; fin_cases u <;> exact j.elim0
        · rfl

/-- For `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH3 k q p₁ p₂ p₃` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicH3 {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    ¬ (unicyclicH3 k q p₁ p₂ p₃).IsGroupVertexMagic := by
  intro hG
  have hZ2 := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
    (Sum.inl (Sum.inl 3)) (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩)
  have hd3 : (unicyclicH3 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 3)) = 2 := by
    simpa [cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 4) 1 ![p₁, p₂, p₃, 0] q 3
  have hd1 : (unicyclicH3 k q p₁ p₂ p₃).degree
      (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩) = 1 :=
    degree_attachPendants_inr _ _ _
  rw [hd3, hd1] at hZ2
  omega

/-! ### 2. Family `H_5(p_1, p_2, p_3)` (Proposition 3.10 & Corollary 3.11) -/

private lemma cycleGraph5_neighborSum_zero {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (cycleGraph 5).neighborSum f 0 = f 1 + f 4 := by
  have hnb : (cycleGraph 5).neighborFinset 0 = {1, 4} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph5_neighborSum_one {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (cycleGraph 5).neighborSum f 1 = f 0 + f 2 := by
  have hnb : (cycleGraph 5).neighborFinset 1 = {0, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph5_neighborSum_two {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (cycleGraph 5).neighborSum f 2 = f 1 + f 3 := by
  have hnb : (cycleGraph 5).neighborFinset 2 = {1, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph5_neighborSum_three {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (cycleGraph 5).neighborSum f 3 = f 2 + f 4 := by
  have hnb : (cycleGraph 5).neighborFinset 3 = {2, 4} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma cycleGraph5_neighborSum_four {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (cycleGraph 5).neighborSum f 4 = f 0 + f 3 := by
  have hnb : (cycleGraph 5).neighborFinset 4 = {0, 3} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]; simp

private lemma unicyclicH5_two_le_deg {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (p₁ p₂ p₃ : ℕ) (w : Fin 5 ⊕ Fin k) :
    2 ≤ (stemHubCore (cycleGraph 5) 1 k).degree w + Sum.elim ![p₁, p₂, p₃, 0, 0] q w := by
  rcases w with u | i
  · rw [degree_stemHubCore_inl, cycleGraph_degree_three_le]
    omega
  · rw [degree_stemHubCore_inr]
    have := hq i
    simp; omega

/-- For all `k, p₁, p₂, p₃ : ℕ` and `q : Fin k → ℕ`, `unicyclicH5 k q p₁ p₂ p₃` is unicyclic. -/
theorem isUnicyclic_unicyclicH5 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    (unicyclicH5 k q p₁ p₂ p₃).IsUnicyclic := by
  rw [isUnicyclic_attachPendants_iff, isUnicyclic_stemHubCore_iff]
  exact cycleGraph_isUnicyclic_sun (by omega)

/-- For `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH5 k q p₁ p₂ p₃` has diameter `4`. -/
theorem diam_unicyclicH5 {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (p₁ p₂ p₃ : ℕ) : (unicyclicH5 k q p₁ p₂ p₃).diam = 4 := by
  let B := stemHubCore (cycleGraph 5) 1 k
  let eB := stemHubCoreIsoAttachPendants (cycleGraph 5) 1 k
  have hConnC : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  have hConnB : B.Connected :=
    (eB.connected_iff).mpr (((cycleGraph 5).connected_attachPendants_iff _).mpr hConnC)
  have hConnG : (unicyclicH5 k q p₁ p₂ p₃).Connected :=
    (B.connected_attachPendants_iff _).mpr hConnB
  have hhub_le2 : ∀ a : Fin 5 ⊕ Fin k, B.dist a (Sum.inl 1) ≤ 2 := by
    rintro (u | i)
    · rw [← eB.dist_eq, stemHubCoreIsoAttachPendants_inl, stemHubCoreIsoAttachPendants_inl,
        dist_attachPendants_inl_inl]
      exact dist_cycleGraph_le_half (by omega) u 1
    · have hi1 : B.Adj (Sum.inr i) (Sum.inl 1) := (stemHubCore_adj_inr_inl _ _ _ i 1).mpr rfl
      exact (dist_le hi1.toWalk).trans (by simp)
  have hpend_hub_le1 : ∀ p : Σ w : Fin 5 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0, 0] q w),
      B.dist p.1 (Sum.inl 1) ≤ 1 := by
    rintro ⟨u | i, j⟩
    · fin_cases u
      · change B.dist (Sum.inl 0) (Sum.inl 1) ≤ 1
        have h01 : B.Adj (Sum.inl 0) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 0 1).mpr (by decide : (cycleGraph 5).Adj 0 1)
        exact (dist_le h01.toWalk).trans (by simp)
      · change B.dist (Sum.inl 1) (Sum.inl 1) ≤ 1
        simp [SimpleGraph.dist_self]
      · change B.dist (Sum.inl 2) (Sum.inl 1) ≤ 1
        have h21 : B.Adj (Sum.inl 2) (Sum.inl 1) :=
          (stemHubCore_adj_inl_inl _ _ _ 2 1).mpr (by decide : (cycleGraph 5).Adj 2 1)
        exact (dist_le h21.toWalk).trans (by simp)
      · exact j.elim0
      · exact j.elim0
    · have hi1 : B.Adj (Sum.inr i) (Sum.inl 1) := (stemHubCore_adj_inr_inl _ _ _ i 1).mpr rfl
      exact (dist_le hi1.toWalk).trans (by simp)
  have hupper : (unicyclicH5 k q p₁ p₂ p₃).diam ≤ 4 := by
    refine diam_le_of_forall_dist_le_sun hConnG fun x y ↦ ?_
    rcases x with a | pa <;> rcases y with b | pb
    · rw [dist_attachPendants_inl_inl]
      exact (hConnB.dist_triangle (v := Sum.inl 1)).trans
        (by have := hhub_le2 a; have := hhub_le2 b; rw [B.dist_comm (u := Sum.inl 1)]; omega)
    · rw [dist_attachPendants_inl_inr hConnB]
      have h1 := hhub_le2 a
      have h2 := hpend_hub_le1 pb
      have := hConnB.dist_triangle (u := a) (v := Sum.inl 1) (w := pb.1)
      rw [B.dist_comm (u := Sum.inl 1) (v := pb.1)] at this
      omega
    · rw [dist_attachPendants_inr_inl hConnB]
      have h1 := hpend_hub_le1 pa
      have h2 := hhub_le2 b
      have := hConnB.dist_triangle (u := pa.1) (v := Sum.inl 1) (w := b)
      rw [B.dist_comm (u := Sum.inl 1) (v := b)] at this
      omega
    · by_cases hpq : pa = pb
      · subst hpq; simp [SimpleGraph.dist_self]
      · rw [dist_attachPendants_inr_inr_of_ne hConnB _ hpq]
        have h1 := hpend_hub_le1 pa
        have h2 := hpend_hub_le1 pb
        have := hConnB.dist_triangle (u := pa.1) (v := Sum.inl 1) (w := pb.1)
        rw [B.dist_comm (u := Sum.inl 1) (v := pb.1)] at this
        omega
  refine le_antisymm hupper ?_
  have hed := connected_ediam_ne_top hConnG
  let x : (Fin 5 ⊕ Fin k) ⊕
      Σ w : Fin 5 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0, 0] q w) := Sum.inl (Sum.inl 3)
  let y : (Fin 5 ⊕ Fin k) ⊕
      Σ w : Fin 5 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0, 0] q w) :=
    Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩
  have hB_dist : B.dist (Sum.inl 3) (Sum.inr ⟨0, hk⟩) = 3 := by
    rw [← eB.dist_eq]
    simp only [eB, stemHubCoreIsoAttachPendants_inl, stemHubCoreIsoAttachPendants_inr]
    rw [dist_attachPendants_inl_inr hConnC, dist_cycleGraph_eq_min (by omega : 3 ≤ 5) 3 1]
    decide
  have hdist : (unicyclicH5 k q p₁ p₂ p₃).dist x y = 4 := by
    change (B.attachPendants (Sum.elim ![p₁, p₂, p₃, 0, 0] q)).dist x y = 4
    rw [dist_attachPendants_inl_inr hConnB, hB_dist]
  calc 4 = (unicyclicH5 k q p₁ p₂ p₃).dist x y := hdist.symm
    _ ≤ (unicyclicH5 k q p₁ p₂ p₃).diam :=
      (unicyclicH5 k q p₁ p₂ p₃).dist_le_diam hed (u := x) (v := y)

/-- Proposition 3.10: for a finite additive abelian group `A` with
`3 ≤ Fintype.card A`, `1 ≤ k`, and `∀ i, 1 ≤ q i`, `unicyclicH5 k q p₁ p₂ p₃` is `A`-vertex magic
if and only if `p₁ = 0`, `p₂ = 0`, `p₃ = 0`, and there exist distinct nonzero `g, h : A` such that
`2 • h = (3 - (d(v₂) : ℤ)) • g`. -/
theorem prop_3_10_unicyclicH5_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    let G := unicyclicH5 k q p₁ p₂ p₃
    G.IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧
        ∃ g h : A, g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧
          2 • h = (3 - (G.degree (Sum.inl (Sum.inl 1)) : ℤ)) • g := by
  intro G
  have hDeg := unicyclicH5_two_le_deg hq p₁ p₂ p₃
  have hd_eq : G.degree (Sum.inl (Sum.inl 1)) = 2 + k + p₂ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 5) 1 ![p₁, p₂, p₃, 0, 0] q 1
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hp₃, g, h, hg0, hh0, hgh, hrel⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hu_sup : ∀ i : Fin k, G.IsSupportVertex (Sum.inl (Sum.inr i)) := fun i ↦
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr (hq i)
    have hℓ_u : ∀ i : Fin k, ℓ (Sum.inl (Sum.inr i)) = g := fun i ↦
      hℓ.apply_eq_of_isSupportVertex (hu_sup i)
    have hg_ne0 : g ≠ 0 := hℓ.magicConstant_ne_zero_of_isSupportVertex (hu_sup ⟨0, hk⟩)
    have hs₄ := hsum (Sum.inl (Sum.inl 4))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (4 : Fin 5) ≠ 1),
      cycleGraph5_neighborSum_four,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0, 0]) (u := 4) rfl, add_zero] at hs₄
    have hp₁ : p₁ = 0 := by
      by_contra hp₁_ne
      have hv₁_sup : G.IsSupportVertex (Sum.inl (Sum.inl 0)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
          (by change 0 < p₁; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₁_sup] at hs₄
      exact hne0 (Sum.inl (Sum.inl 3)) (by simpa using congrArg (fun x ↦ -g + x) hs₄)
    have hs₃ := hsum (Sum.inl (Sum.inl 3))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (3 : Fin 5) ≠ 1),
      cycleGraph5_neighborSum_three,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0, 0]) (u := 3) rfl, add_zero] at hs₃
    have hp₃ : p₃ = 0 := by
      by_contra hp₃_ne
      have hv₃_sup : G.IsSupportVertex (Sum.inl (Sum.inl 2)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 2)).mpr
          (by change 0 < p₃; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₃_sup] at hs₃
      exact hne0 (Sum.inl (Sum.inl 4)) (by simpa using congrArg (fun x ↦ -g + x) hs₃)
    have hs₀ := hsum (Sum.inl (Sum.inl 0))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (0 : Fin 5) ≠ 1),
      cycleGraph5_neighborSum_zero,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0, 0]) (u := 0) (by simpa using hp₁), add_zero]
      at hs₀
    have hp₂ : p₂ = 0 := by
      by_contra hp₂_ne
      have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
          (by change 0 < p₂; omega)
      rw [hℓ.apply_eq_of_isSupportVertex hv₂_sup] at hs₀
      exact hne0 (Sum.inl (Sum.inl 4)) (by simpa using congrArg (fun x ↦ -g + x) hs₀)
    have hs₂ := hsum (Sum.inl (Sum.inl 2))
    rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (2 : Fin 5) ≠ 1),
      cycleGraph5_neighborSum_two,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0, 0]) (u := 2) (by simpa using hp₃), add_zero]
      at hs₂
    set h := ℓ (Sum.inl (Sum.inl 1))
    have hh0 : h ≠ 0 := hne0 (Sum.inl (Sum.inl 1))
    have hℓ_v₄ : ℓ (Sum.inl (Sum.inl 3)) = g - h := eq_sub_of_add_eq' hs₂
    have hℓ_v₅ : ℓ (Sum.inl (Sum.inl 4)) = g - h := eq_sub_of_add_eq' hs₀
    have hgh : g ≠ h := fun heq ↦ hne0 (Sum.inl (Sum.inl 3)) (by rw [hℓ_v₄, heq, sub_self])
    have hℓ_v₁ : ℓ (Sum.inl (Sum.inl 0)) = h := by
      rw [hℓ_v₄] at hs₄
      calc ℓ (Sum.inl (Sum.inl 0)) = g - (g - h) := eq_sub_of_add_eq hs₄
        _ = h := by abel
    have hℓ_v₃ : ℓ (Sum.inl (Sum.inl 2)) = h := by
      rw [hℓ_v₅] at hs₃
      calc ℓ (Sum.inl (Sum.inl 2)) = g - (g - h) := eq_sub_of_add_eq hs₃
        _ = h := by abel
    have hs₁ := hsum (Sum.inl (Sum.inl 1))
    rw [neighborSum_stemHub_inl_hub, cycleGraph5_neighborSum_one,
      sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃, 0, 0]) (u := 1) (by simpa using hp₂), add_zero,
      hℓ_v₁, hℓ_v₃] at hs₁
    simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₁
    have h2h : 2 • h = (3 - (G.degree (Sum.inl (Sum.inl 1)) : ℤ)) • g := by
      rw [hd_eq, hp₂]
      have hcoef : (3 : ℤ) - ((2 + k + 0 : ℕ) : ℤ) = 1 - (k : ℤ) := by omega
      rw [hcoef, sub_zsmul, one_zsmul, natCast_zsmul, two_nsmul]
      calc h + h = (h + h + k • g) - k • g := by abel
        _ = g - k • g := by rw [hs₁]
        _ = g + -(k • g) := sub_eq_add_neg _ _
    exact ⟨hp₁, hp₂, hp₃, g, h, hg_ne0, hh0, hgh, h2h⟩
  · subst hp₁; subst hp₂; subst hp₃
    have hgh_ne : g - h ≠ 0 := sub_ne_zero.mpr hgh
    have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = g - h :=
      fun i ↦ lemma_2_4_exists_nonzero_sum_of_one_le hA hgh_ne (hq i)
    choose fq hfq_ne hfq_sum using hex_fq
    let baseLbl : Fin 5 → A := ![h, h, h, g - h, g - h]
    let ℓ : ((Fin 5 ⊕ Fin k) ⊕
        Σ w : Fin 5 ⊕ Fin k, Fin (Sum.elim ![0, 0, 0, 0, 0] q w)) → A := fun x ↦
      match x with
      | Sum.inl (Sum.inl u) => baseLbl u
      | Sum.inl (Sum.inr _) => g
      | Sum.inr ⟨Sum.inl u, j⟩ => by exfalso; fin_cases u <;> exact j.elim0
      | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
    refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ((u | i) | ⟨u | i, j⟩)
      · fin_cases u <;> first | exact hh0 | exact hgh_ne
      · exact hg0
      · fin_cases u <;> exact j.elim0
      · exact hfq_ne i j
    · rintro ((u | i) | ⟨w, j⟩)
      · fin_cases u
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (0 : Fin 5) ≠ 1),
            cycleGraph5_neighborSum_zero,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0, 0]) (u := 0) rfl, add_zero]
          change h + (g - h) = g; abel
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
          rw [neighborSum_stemHub_inl_hub, cycleGraph5_neighborSum_one,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0, 0]) (u := 1) rfl, add_zero]
          change (h + h) + ∑ _ : Fin k, g = g
          rw [← two_nsmul, hrel, hd_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← natCast_zsmul, ← add_zsmul]
          have : (3 - ((2 + k + 0 : ℕ) : ℤ)) + (k : ℤ) = 1 := by omega
          rw [this, one_zsmul]
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (2 : Fin 5) ≠ 1),
            cycleGraph5_neighborSum_two,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0, 0]) (u := 2) rfl, add_zero]
          change h + (g - h) = g; abel
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 3)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (3 : Fin 5) ≠ 1),
            cycleGraph5_neighborSum_three,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0, 0]) (u := 3) rfl, add_zero]
          change h + (g - h) = g; abel
        · change G.neighborSum ℓ (Sum.inl (Sum.inl 4)) = g
          rw [neighborSum_stemHub_inl_ne (cycleGraph 5) (by decide : (4 : Fin 5) ≠ 1),
            cycleGraph5_neighborSum_four,
            sum_elim_inl_eq_zero (p := ![0, 0, 0, 0, 0]) (u := 4) rfl, add_zero]
          change h + (g - h) = g; abel
      · rw [neighborSum_stemHub_inr]
        have hq_sum :
            ∑ j : Fin (Sum.elim ![0, 0, 0, 0, 0] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
              ∑ j : Fin (q i), fq i j :=
          sum_fin_cast_eq_sun rfl _ _ fun _ ↦ rfl
        rw [hq_sum, hfq_sum i]
        change h + (g - h) = g; abel
      · rw [neighborSum_attachPendants_inr]
        rcases w with u | i
        · exfalso; fin_cases u <;> exact j.elim0
        · rfl

/-- Corollary 3.11: for a finite additive abelian group `A` with `3 ≤ Fintype.card A`, `1 ≤ k`,
`∀ i, 1 ≤ q i`, and `d(v₂) = 3`, `unicyclicH5 k q 0 0 0` is `A`-vertex magic if and only if
`|A|` is even. -/
theorem cor_3_11_unicyclicH5_zero_deg_three_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (hdeg : (unicyclicH5 k q 0 0 0).degree (Sum.inl (Sum.inl 1)) = 3) :
    (unicyclicH5 k q 0 0 0).IsVertexMagic A ↔ Even (Fintype.card A) := by
  have hiff := prop_3_10_unicyclicH5_isVertexMagic_iff hA hk hq 0 0 0
  dsimp only at hiff
  rw [hdeg] at hiff
  refine hiff.trans ?_
  simp only [Nat.cast_ofNat, sub_self, zero_zsmul, true_and]
  refine ⟨fun ⟨_, h, _, hh0, _, h2h⟩ ↦
      exists_isInvolution_iff_even_card.mp ⟨h, isInvolution_iff.mpr ⟨hh0, h2h⟩⟩,
    fun hEven ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_isInvolution_iff_even_card.mpr hEven
  obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
  obtain ⟨g, hg0, hgh⟩ := exists_ne_zero_ne_of_three_le_card hA h
  exact ⟨g, h, hg0, hh0, hgh, h2h⟩

/-- For `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH5 k q p₁ p₂ p₃` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicH5 {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    ¬ (unicyclicH5 k q p₁ p₂ p₃).IsGroupVertexMagic := by
  intro hG
  have hZ2 := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
    (Sum.inl (Sum.inl 3)) (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩)
  have hd3 : (unicyclicH5 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 3)) = 2 := by
    simpa [cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 5) 1 ![p₁, p₂, p₃, 0, 0] q 3
  have hd1 : (unicyclicH5 k q p₁ p₂ p₃).degree
      (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩) = 1 :=
    degree_attachPendants_inr _ _ _
  rw [hd3, hd1] at hZ2
  omega

/-! ### 3. Generalized Sun Families `H_4`, `H_6`, `H_7`, `H_8`, `H_9` -/

/-- When `0 < p₁ + p₂ + p₃ + p₄`, `unicyclicH4 p₁ p₂ p₃ p₄` is a generalized sun graph. -/
theorem isGeneralizedSun_unicyclicH4 {p₁ p₂ p₃ p₄ : ℕ} (hpos : 0 < p₁ + p₂ + p₃ + p₄) :
    IsGeneralizedSun (unicyclicH4 p₁ p₂ p₃ p₄) := by
  refine isGeneralizedSun_attachPendants_cycleGraph (by omega) ![p₁, p₂, p₃, p₄] ?_
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄) with h1 | h2 | h3 | h4
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩
  · exact ⟨3, h4⟩

/-- When `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ p₃`, and `1 ≤ p₄`, `unicyclicH4 p₁ p₂ p₃ p₄` has diameter `4`. -/
theorem diam_unicyclicH4 {p₁ p₂ p₃ p₄ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (hp₄ : 1 ≤ p₄) : (unicyclicH4 p₁ p₂ p₃ p₄).diam = 4 :=
  diam_attachPendants_cycleGraph_of_forall_pos (by omega) fun i ↦ by fin_cases i <;> assumption

/-- When `0 < p₁ + p₂ + p₃ + p₄`, `unicyclicH4 p₁ p₂ p₃ p₄` is group vertex magic if and only if
`p₁`, `p₂`, `p₃`, and `p₄` are all odd. -/
theorem unicyclicH4_isGroupVertexMagic_iff {p₁ p₂ p₃ p₄ : ℕ} (hpos : 0 < p₁ + p₂ + p₃ + p₄) :
    (unicyclicH4 p₁ p₂ p₃ p₄).IsGroupVertexMagic ↔ Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ := by
  have hex : ∃ i : Fin 4, 0 < (![p₁, p₂, p₃, p₄] : Fin 4 → ℕ) i := by
    rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄) with h1 | h2 | h3 | h4
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩
  rw [attachPendants_cycleGraph_isGroupVertexMagic_iff (by omega) ![p₁, p₂, p₃, p₄] hex]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

/-- When `0 < p₁ + p₂ + p₃ + p₄ + p₅`, `unicyclicH6 p₁ p₂ p₃ p₄ p₅` is a generalized sun graph. -/
theorem isGeneralizedSun_unicyclicH6 {p₁ p₂ p₃ p₄ p₅ : ℕ} (hpos : 0 < p₁ + p₂ + p₃ + p₄ + p₅) :
    IsGeneralizedSun (unicyclicH6 p₁ p₂ p₃ p₄ p₅) := by
  refine isGeneralizedSun_attachPendants_cycleGraph (by omega) ![p₁, p₂, p₃, p₄, p₅] ?_
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄ ∨ 0 < p₅) with h1 | h2 | h3 | h4 | h5
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩
  · exact ⟨3, h4⟩
  · exact ⟨4, h5⟩

/-- When `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ p₃`, `1 ≤ p₄`, and `1 ≤ p₅`, `unicyclicH6 p₁ p₂ p₃ p₄ p₅` has
diameter `4`. -/
theorem diam_unicyclicH6 {p₁ p₂ p₃ p₄ p₅ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃)
    (hp₄ : 1 ≤ p₄) (hp₅ : 1 ≤ p₅) : (unicyclicH6 p₁ p₂ p₃ p₄ p₅).diam = 4 :=
  diam_attachPendants_cycleGraph_of_forall_pos (by omega) fun i ↦ by fin_cases i <;> assumption

/-- When `0 < p₁ + p₂ + p₃ + p₄ + p₅`, `unicyclicH6 p₁ p₂ p₃ p₄ p₅` is group vertex magic if and
only if `p₁`, `p₂`, `p₃`, `p₄`, and `p₅` are all odd. -/
theorem unicyclicH6_isGroupVertexMagic_iff {p₁ p₂ p₃ p₄ p₅ : ℕ}
    (hpos : 0 < p₁ + p₂ + p₃ + p₄ + p₅) :
    (unicyclicH6 p₁ p₂ p₃ p₄ p₅).IsGroupVertexMagic ↔
      Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧ Odd p₅ := by
  have hex : ∃ i : Fin 5, 0 < (![p₁, p₂, p₃, p₄, p₅] : Fin 5 → ℕ) i := by
    rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄ ∨ 0 < p₅) with h1 | h2 | h3 | h4 | h5
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩
    · exact ⟨4, h5⟩
  rw [attachPendants_cycleGraph_isGroupVertexMagic_iff (by omega) ![p₁, p₂, p₃, p₄, p₅] hex]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma not_isVertexMagic_attachPendants_cycleGraph_of_exists_zero {A : Type*}
    [AddCommGroup A] {k : ℕ} (hk : 3 ≤ k) (count : Fin k → ℕ)
    (hpos : ∃ i : Fin k, 0 < count i) (hzero : ∃ j : Fin k, count j = 0) :
    ¬ ((cycleGraph k).attachPendants count).IsVertexMagic A := by
  intro hMagic
  by_cases hNt : Nontrivial A
  · have ⟨i₀, hi₀⟩ := hpos
    obtain ⟨j₀, hj₀⟩ := hzero
    rcases exists_pair_or_iso_zmod_two' A with hpair | hZ2iso
    · have hSun := isGeneralizedSun_attachPendants_cycleGraph hk count hpos
      have hall := (isGeneralizedSun_isVertexMagic_iff_of_exists_pair hpair hSun).mp hMagic
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      have hMin : ∀ u : Fin (m + 3), 2 ≤ (cycleGraph (m + 3)).degree u := fun u ↦ by
        rw [cycleGraph_degree_three_le]
      have hnp : ¬ ((cycleGraph (m + 3)).attachPendants count).IsPendant (Sum.inl j₀) := by
        rw [isPendant_iff, (cycleGraph (m + 3)).degree_attachPendants_inl count j₀,
          cycleGraph_degree_three_le]
        omega
      have hsup := hall (Sum.inl j₀) hnp
      have hposj := (isSupportVertex_attachPendants_inl_iff hMin count j₀).mp hsup
      omega
    · obtain ⟨isoZ2⟩ := hZ2iso
      have hZ2 : ((cycleGraph k).attachPendants count).IsVertexMagic (ZMod 2) :=
        hMagic.of_injective_addMonoidHom (ι := isoZ2.symm.toAddMonoidHom) isoZ2.symm.injective
      have hpar := isVertexMagic_zmod_two_iff.mp hZ2
        (Sum.inl j₀) (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩)
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      rw [(cycleGraph (m + 3)).degree_attachPendants_inl count j₀, cycleGraph_degree_three_le,
        (cycleGraph (m + 3)).degree_attachPendants_inr count _, hj₀] at hpar
      omega
  · rw [not_nontrivial_iff_subsingleton] at hNt
    obtain ⟨ℓ, _, hℓ⟩ := isVertexMagic_iff.mp hMagic
    exact (isVertexMagicLabeling_iff.mp hℓ).1 (Sum.inl ⟨0, by omega⟩) (Subsingleton.elim _ 0)

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH7 p₁ p₂ p₃` is a generalized sun graph. -/
theorem isGeneralizedSun_unicyclicH7 {p₁ p₂ p₃ : ℕ} (hpos : 0 < p₁ + p₂ + p₃) :
    IsGeneralizedSun (unicyclicH7 p₁ p₂ p₃) := by
  refine isGeneralizedSun_attachPendants_cycleGraph (by omega) ![p₁, p₂, p₃, 0, 0, 0] ?_
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH7 p₁ p₂ p₃` is not `A`-vertex magic for any additive
abelian group `A`. -/
theorem not_isVertexMagic_unicyclicH7 {A : Type*} [AddCommGroup A] {p₁ p₂ p₃ : ℕ}
    (hpos : 0 < p₁ + p₂ + p₃) : ¬ (unicyclicH7 p₁ p₂ p₃).IsVertexMagic A := by
  refine not_isVertexMagic_attachPendants_cycleGraph_of_exists_zero (by omega)
    ![p₁, p₂, p₃, 0, 0, 0] ?_ ⟨3, rfl⟩
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH8 p₁ p₂ p₃` is a generalized sun graph. -/
theorem isGeneralizedSun_unicyclicH8 {p₁ p₂ p₃ : ℕ} (hpos : 0 < p₁ + p₂ + p₃) :
    IsGeneralizedSun (unicyclicH8 p₁ p₂ p₃) := by
  refine isGeneralizedSun_attachPendants_cycleGraph (by omega) ![p₁, 0, p₂, 0, p₃, 0] ?_
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨2, h2⟩
  · exact ⟨4, h3⟩

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH8 p₁ p₂ p₃` is not `A`-vertex magic for any additive
abelian group `A`. -/
theorem not_isVertexMagic_unicyclicH8 {A : Type*} [AddCommGroup A] {p₁ p₂ p₃ : ℕ}
    (hpos : 0 < p₁ + p₂ + p₃) : ¬ (unicyclicH8 p₁ p₂ p₃).IsVertexMagic A := by
  refine not_isVertexMagic_attachPendants_cycleGraph_of_exists_zero (by omega)
    ![p₁, 0, p₂, 0, p₃, 0] ?_ ⟨1, rfl⟩
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨2, h2⟩
  · exact ⟨4, h3⟩

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH9 p₁ p₂ p₃` is a generalized sun graph. -/
theorem isGeneralizedSun_unicyclicH9 {p₁ p₂ p₃ : ℕ} (hpos : 0 < p₁ + p₂ + p₃) :
    IsGeneralizedSun (unicyclicH9 p₁ p₂ p₃) := by
  refine isGeneralizedSun_attachPendants_cycleGraph (by omega) ![p₁, p₂, p₃, 0, 0, 0, 0] ?_
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩

/-- When `0 < p₁ + p₂ + p₃`, `unicyclicH9 p₁ p₂ p₃` is not `A`-vertex magic for any additive
abelian group `A`. -/
theorem not_isVertexMagic_unicyclicH9 {A : Type*} [AddCommGroup A] {p₁ p₂ p₃ : ℕ}
    (hpos : 0 < p₁ + p₂ + p₃) : ¬ (unicyclicH9 p₁ p₂ p₃).IsVertexMagic A := by
  refine not_isVertexMagic_attachPendants_cycleGraph_of_exists_zero (by omega)
    ![p₁, p₂, p₃, 0, 0, 0, 0] ?_ ⟨3, rfl⟩
  rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩

end Papers.arxiv_2303_04588
