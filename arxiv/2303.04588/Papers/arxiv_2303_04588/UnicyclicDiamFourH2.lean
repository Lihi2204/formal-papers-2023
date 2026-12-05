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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_04588.UnicyclicDiamFourProps

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Diameter-4 Unicyclic Graph Family `H_2` (`arXiv:2303.04588v2`)

Formalizes the structural, `A`-vertex magic, and group vertex magic characterizations of the
diameter-4 unicyclic family `unicyclicH2` in Section 3 of Qianfen Liao and Weijun Liu, *The group
vertex magicness of unicyclic graphs and bicyclic graphs* (`arXiv:2303.04588v2`), together with the
verified `ZMod 4` counterexample and sharp repair when `k ≥ 2` and `p_2 = p_3 = 0`. All results are
proved under standard Lean axioms.

## Main declarations

- `isUnicyclic_unicyclicH2`, `diam_unicyclicH2`, `isVertexMagic_unicyclicH2_of_exists_pair`
- `prop_3_7_unicyclicH2_repaired_iff`
- `prop_3_7_counterexample_k_two`
- `prop_3_7_unicyclicH2_pos_isVertexMagic_iff`
- `cor_3_8_unicyclicH2_params_iff`, `cor_3_8_unicyclicH2_isGroupVertexMagic_iff`

## Source correspondence

Section 3 (lines 343–399) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`):
- Proposition 3.7 (`\label{pro3.7}`, lines 343–388): `isUnicyclic_unicyclicH2`,
  `diam_unicyclicH2`, `prop_3_7_counterexample_k_two`, `prop_3_7_unicyclicH2_repaired_iff`,
  `prop_3_7_unicyclicH2_pos_isVertexMagic_iff`.
- Corollary 3.8 (`\label{cor3.8}`, lines 390–399): `cor_3_8_unicyclicH2_params_iff`,
  `cor_3_8_unicyclicH2_isGroupVertexMagic_iff`.

## Formalization Notes

When `v_1` has `k ≥ 2` support neighbors outside `{v_2, v_3}`, `H_2(0, 0, 0)` still has diameter
`4` and is `(ZMod 4)`-vertex magic for `k = 2`, `q = ![1, 1]` (`prop_3_7_counterexample_k_two`);
`prop_3_7_unicyclicH2_repaired_iff` gives the sharp criterion covering all `(p_1, p_2, p_3)`.
See `README.md#formalization-notes`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

private lemma not_modEq_exponent_iff_exists_ne_zero {A : Type*} [AddCommGroup A] (a b : ℤ) :
    ¬ (a ≡ b [ZMOD (AddMonoid.exponent A : ℤ)]) ↔ ∃ g : A, g ≠ 0 ∧ (b - a) • g ≠ 0 := by
  rw [Int.modEq_iff_dvd, AddGroup.exponent_dvd_iff_forall_zsmul_eq_zero]
  push Not
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_, hg⟩, fun ⟨g, _, hg⟩ ↦ ⟨g, hg⟩⟩
  rintro rfl
  exact hg (zsmul_zero _)

private lemma sum_fin_cast_eq' {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    ∑ i : Fin m, f i = ∑ j : Fin n, g j := by
  subst h
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma diam_le_of_forall_dist_le' {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) {d : ℕ} (h : ∀ u v : V, G.dist u v ≤ d) : G.diam ≤ d := by
  have : Nonempty V := hConn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact huv ▸ h u v

private lemma cycleGraph3_neighborSum_zero {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    (cycleGraph 3).neighborSum f 0 = f 1 + f 2 := by
  have hnb : (cycleGraph 3).neighborFinset 0 = {1, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp

private lemma cycleGraph3_neighborSum_one {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    (cycleGraph 3).neighborSum f 1 = f 0 + f 2 := by
  have hnb : (cycleGraph 3).neighborFinset 1 = {0, 2} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp

private lemma cycleGraph3_neighborSum_two {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    (cycleGraph 3).neighborSum f 2 = f 0 + f 1 := by
  have hnb : (cycleGraph 3).neighborFinset 2 = {0, 1} := by ext x; fin_cases x <;> decide
  rw [neighborSum_def, hnb]
  simp

private lemma unicyclicH2_two_le_deg {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    (p₁ p₂ p₃ : ℕ) (w : Fin 3 ⊕ Fin k) :
    2 ≤ (stemHubCore (cycleGraph 3) 0 k).degree w + Sum.elim ![p₁, p₂, p₃] q w := by
  rcases w with u | i
  · rw [degree_stemHubCore_inl, cycleGraph_degree_three_le]
    omega
  · rw [degree_stemHubCore_inr]
    have := hq i
    simp; omega

/-- For all `k, p₁, p₂, p₃ : ℕ` and `q : Fin k → ℕ`, `unicyclicH2 k q p₁ p₂ p₃` is unicyclic. -/
theorem isUnicyclic_unicyclicH2 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    (unicyclicH2 k q p₁ p₂ p₃).IsUnicyclic := by
  rw [isUnicyclic_attachPendants_iff, isUnicyclic_stemHubCore_iff, isUnicyclic_iff]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum : ∑ v : Fin 3, (cycleGraph 3).degree v = 2 * 3 := by
    simp [cycleGraph_degree_three_le]
  have h2 := (cycleGraph 3).sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin]
  omega

private lemma diam_unicyclicH2_le_four {k : ℕ} (q : Fin k → ℕ)
    (p₁ p₂ p₃ : ℕ) : (unicyclicH2 k q p₁ p₂ p₃).diam ≤ 4 := by
  let B := stemHubCore (cycleGraph 3) 0 k
  let eB := stemHubCoreIsoAttachPendants (cycleGraph 3) 0 k
  have hConnC : (cycleGraph 3).Connected := connected_cycleGraph_add_one
  have hConnB : B.Connected :=
    (eB.connected_iff).mpr (((cycleGraph 3).connected_attachPendants_iff _).mpr hConnC)
  have hConnG : (unicyclicH2 k q p₁ p₂ p₃).Connected :=
    (B.connected_attachPendants_iff _).mpr hConnB
  have hB_inl_inl : ∀ u v : Fin 3, B.dist (Sum.inl u) (Sum.inl v) ≤ 1 := fun u v ↦ by
    rw [← eB.dist_eq]
    simp only [eB, stemHubCoreIsoAttachPendants_inl]
    exact (dist_attachPendants_inl_inl (cycleGraph 3) _ u v).trans_le
      (dist_cycleGraph_le_half (by omega) u v)
  have hB_inl_inr : ∀ (u : Fin 3) (i : Fin k), B.dist (Sum.inl u) (Sum.inr i) ≤ 2 := fun u i ↦ by
    rw [← eB.dist_eq]
    simp only [eB, stemHubCoreIsoAttachPendants_inl, stemHubCoreIsoAttachPendants_inr]
    rw [dist_attachPendants_inl_inr hConnC]
    change (cycleGraph 3).dist u 0 + 1 ≤ 2
    have := dist_cycleGraph_le_half (by omega : 3 ≤ 3) u 0
    omega
  have hB_inr_inr : ∀ i j : Fin k, B.dist (Sum.inr i) (Sum.inr j) ≤ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.dist_self]
    · rw [← eB.dist_eq]
      simp only [eB, stemHubCoreIsoAttachPendants_inr]
      have hne : (⟨0, ⟨i.1, by simp [i.2]⟩⟩ : Σ u : Fin 3,
          Fin (if u = 0 then k else 0)) ≠ ⟨0, ⟨j.1, by simp [j.2]⟩⟩ := fun h ↦ by
        apply hij
        have h1 : (⟨i.1, by simp [i.2]⟩ : Fin (if (0 : Fin 3) = 0 then k else 0)) =
            ⟨j.1, by simp [j.2]⟩ := by
          simpa using Sigma.ext_iff.mp h |>.2
        exact Fin.ext (congrArg Fin.val h1)
      rw [dist_attachPendants_inr_inr_of_ne hConnC _ hne, SimpleGraph.dist_self]
  have hB_le : ∀ a b : Fin 3 ⊕ Fin k, B.dist a b ≤ 2 := by
    rintro (u | i) (v | j)
    · exact (hB_inl_inl u v).trans (by omega)
    · exact hB_inl_inr u j
    · rw [B.dist_comm]; exact hB_inl_inr v i
    · exact hB_inr_inr i j
  refine diam_le_of_forall_dist_le' hConnG fun x y ↦ ?_
  rcases x with a | pa <;> rcases y with b | pb
  · rw [dist_attachPendants_inl_inl]; exact (hB_le a b).trans (by omega)
  · rw [dist_attachPendants_inl_inr hConnB]; have := hB_le a pb.1; omega
  · rw [dist_attachPendants_inr_inl hConnB]; have := hB_le pa.1 b; omega
  · by_cases hpq : pa = pb
    · subst hpq; simp [SimpleGraph.dist_self]
    · rw [dist_attachPendants_inr_inr_of_ne hConnB _ hpq]; have := hB_le pa.1 pb.1; omega

/-- For `1 ≤ k`, `∀ i, 1 ≤ q i`, and `2 ≤ k ∨ 1 ≤ p₂ ∨ 1 ≤ p₃`, `unicyclicH2 k q p₁ p₂ p₃` has
diameter `4`. -/
theorem diam_unicyclicH2 {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i)
    {p₁ p₂ p₃ : ℕ} (hd : 2 ≤ k ∨ 1 ≤ p₂ ∨ 1 ≤ p₃) :
    (unicyclicH2 k q p₁ p₂ p₃).diam = 4 := by
  let B := stemHubCore (cycleGraph 3) 0 k
  let eB := stemHubCoreIsoAttachPendants (cycleGraph 3) 0 k
  have hConnC : (cycleGraph 3).Connected := connected_cycleGraph_add_one
  have hConnB : B.Connected :=
    (eB.connected_iff).mpr (((cycleGraph 3).connected_attachPendants_iff _).mpr hConnC)
  have hConnG : (unicyclicH2 k q p₁ p₂ p₃).Connected :=
    (B.connected_attachPendants_iff _).mpr hConnB
  refine le_antisymm (diam_unicyclicH2_le_four q p₁ p₂ p₃) ?_
  have hed := connected_ediam_ne_top hConnG
  rcases hd with hk2 | hp₂ | hp₃
  · let x : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inr ⟨0, by omega⟩, ⟨0, hq ⟨0, by omega⟩⟩⟩
    let y : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inr ⟨1, by omega⟩, ⟨0, hq ⟨1, by omega⟩⟩⟩
    have hxy : (⟨Sum.inr ⟨0, by omega⟩, ⟨0, hq ⟨0, by omega⟩⟩⟩ :
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w)) ≠
        ⟨Sum.inr ⟨1, by omega⟩, ⟨0, hq ⟨1, by omega⟩⟩⟩ := fun h ↦ by
      have hfst := congrArg Sigma.fst h
      have : (0 : ℕ) = 1 := congrArg Fin.val (Sum.inr.inj hfst)
      omega
    have hB_dist : B.dist (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) = 2 := by
      rw [← eB.dist_eq]
      simp only [eB, stemHubCoreIsoAttachPendants_inr]
      have hne : (⟨0, ⟨0, by simp; omega⟩⟩ : Σ u : Fin 3, Fin (if u = 0 then k else 0)) ≠
          ⟨0, ⟨1, by simp; omega⟩⟩ := fun h ↦ by
        have h2 := Sigma.ext_iff.mp h |>.2
        have hv : (0 : ℕ) = 1 := by simpa using congrArg Fin.val (eq_of_heq h2)
        omega
      rw [dist_attachPendants_inr_inr_of_ne hConnC _ hne, SimpleGraph.dist_self]
    have hdist : (unicyclicH2 k q p₁ p₂ p₃).dist x y = 4 := by
      change (B.attachPendants (Sum.elim ![p₁, p₂, p₃] q)).dist x y = 4
      rw [dist_attachPendants_inr_inr_of_ne hConnB _ hxy, hB_dist]
    calc 4 = (unicyclicH2 k q p₁ p₂ p₃).dist x y := hdist.symm
      _ ≤ (unicyclicH2 k q p₁ p₂ p₃).diam :=
        (unicyclicH2 k q p₁ p₂ p₃).dist_le_diam hed (u := x) (v := y)
  · let x : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩
    let y : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inl 1, ⟨0, hp₂⟩⟩
    have hxy : (⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩ :
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w)) ≠
        ⟨Sum.inl 1, ⟨0, hp₂⟩⟩ := fun h ↦ by cases congrArg Sigma.fst h
    have hB_dist : B.dist (Sum.inr ⟨0, hk⟩) (Sum.inl 1) = 2 := by
      rw [← eB.dist_eq]
      simp only [eB, stemHubCoreIsoAttachPendants_inr, stemHubCoreIsoAttachPendants_inl]
      rw [dist_attachPendants_inr_inl hConnC,
        dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 3).Adj 0 1)]
    have hdist : (unicyclicH2 k q p₁ p₂ p₃).dist x y = 4 := by
      change (B.attachPendants (Sum.elim ![p₁, p₂, p₃] q)).dist x y = 4
      rw [dist_attachPendants_inr_inr_of_ne hConnB _ hxy, hB_dist]
    calc 4 = (unicyclicH2 k q p₁ p₂ p₃).dist x y := hdist.symm
      _ ≤ (unicyclicH2 k q p₁ p₂ p₃).diam :=
        (unicyclicH2 k q p₁ p₂ p₃).dist_le_diam hed (u := x) (v := y)
  · let x : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩
    let y : (Fin 3 ⊕ Fin k) ⊕
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w) :=
      Sum.inr ⟨Sum.inl 2, ⟨0, hp₃⟩⟩
    have hxy : (⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩ :
        Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w)) ≠
        ⟨Sum.inl 2, ⟨0, hp₃⟩⟩ := fun h ↦ by cases congrArg Sigma.fst h
    have hB_dist : B.dist (Sum.inr ⟨0, hk⟩) (Sum.inl 2) = 2 := by
      rw [← eB.dist_eq]
      simp only [eB, stemHubCoreIsoAttachPendants_inr, stemHubCoreIsoAttachPendants_inl]
      rw [dist_attachPendants_inr_inl hConnC,
        dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 3).Adj 0 2)]
    have hdist : (unicyclicH2 k q p₁ p₂ p₃).dist x y = 4 := by
      change (B.attachPendants (Sum.elim ![p₁, p₂, p₃] q)).dist x y = 4
      rw [dist_attachPendants_inr_inr_of_ne hConnB _ hxy, hB_dist]
    calc 4 = (unicyclicH2 k q p₁ p₂ p₃).dist x y := hdist.symm
      _ ≤ (unicyclicH2 k q p₁ p₂ p₃).diam :=
        (unicyclicH2 k q p₁ p₂ p₃).dist_le_diam hed (u := x) (v := y)

/-- In any additive abelian group `A` with at least two distinct nonzero elements (finite or
infinite), if `1 ≤ p₂`, `1 ≤ p₃`, `2 ≤ p₁`, and `∀ i, 2 ≤ q i`, then `unicyclicH2 k q p₁ p₂ p₃`
is `A`-vertex magic. -/
theorem isVertexMagic_unicyclicH2_of_exists_pair {A : Type*} [AddCommGroup A]
    (hA : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) {k : ℕ} {q : Fin k → ℕ} (hq2 : ∀ i : Fin k, 2 ≤ q i)
    {p₁ p₂ p₃ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) :
    (unicyclicH2 k q p₁ p₂ p₃).IsVertexMagic A := by
  let G := unicyclicH2 k q p₁ p₂ p₃
  have ⟨g, _, hg0, _, _⟩ := hA
  have hneg : -g ≠ 0 := neg_ne_zero.mpr hg0
  obtain ⟨fp₁, hfp₁_ne, hfp₁_sum⟩ :=
    exists_nonzero_sum_of_two_le_of_exists_pair hA ((1 - (2 + (k : ℤ))) • g) hp₁
  obtain ⟨fp₂, hfp₂_ne, hfp₂_sum⟩ :=
    exists_nonzero_sum_of_one_le_of_exists_pair hA hneg hp₂
  obtain ⟨fp₃, hfp₃_ne, hfp₃_sum⟩ :=
    exists_nonzero_sum_of_one_le_of_exists_pair hA hneg hp₃
  have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = 0 :=
    fun i ↦ exists_nonzero_sum_of_two_le_of_exists_pair hA 0 (hq2 i)
  choose fq hfq_ne hfq_sum using hex_fq
  let ℓ : ((Fin 3 ⊕ Fin k) ⊕
      Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w)) → A := fun x ↦
    match x with
    | Sum.inl _ => g
    | Sum.inr ⟨Sum.inl u, j⟩ =>
      match u with
      | 0 => fp₁ j
      | 1 => fp₂ j
      | 2 => fp₃ j
    | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
  refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rintro ((u | i) | ⟨u | i, j⟩)
    · exact hg0
    · exact hg0
    · fin_cases u
      · exact hfp₁_ne j
      · exact hfp₂_ne j
      · exact hfp₃_ne j
    · exact hfq_ne i j
  · rintro ((u | i) | ⟨w, j⟩)
    · fin_cases u
      · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
        rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero]
        have hp_sum :
            ∑ j : Fin (Sum.elim ![p₁, p₂, p₃] q (Sum.inl 0)), ℓ (Sum.inr ⟨Sum.inl 0, j⟩) =
              ∑ j : Fin p₁, fp₁ j :=
          sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
        rw [hp_sum, hfp₁_sum]
        change (g + g) + (∑ _ : Fin k, g) + (1 - (2 + (k : ℤ))) • g = g
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← two_nsmul,
          ← natCast_zsmul, ← natCast_zsmul, ← add_zsmul, ← add_zsmul]
        have : ((2 : ℕ) : ℤ) + (k : ℤ) + (1 - (2 + (k : ℤ))) = 1 := by omega
        rw [this, one_zsmul]
      · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
        rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
          cycleGraph3_neighborSum_one]
        have hp_sum :
            ∑ j : Fin (Sum.elim ![p₁, p₂, p₃] q (Sum.inl 1)), ℓ (Sum.inr ⟨Sum.inl 1, j⟩) =
              ∑ j : Fin p₂, fp₂ j :=
          sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
        rw [hp_sum, hfp₂_sum]
        change g + g + (-g) = g
        abel
      · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
        rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
          cycleGraph3_neighborSum_two]
        have hp_sum :
            ∑ j : Fin (Sum.elim ![p₁, p₂, p₃] q (Sum.inl 2)), ℓ (Sum.inr ⟨Sum.inl 2, j⟩) =
              ∑ j : Fin p₃, fp₃ j :=
          sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
        rw [hp_sum, hfp₃_sum]
        change g + g + (-g) = g
        abel
    · rw [neighborSum_stemHub_inr]
      have hq_sum :
          ∑ j : Fin (Sum.elim ![p₁, p₂, p₃] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
            ∑ j : Fin (q i), fq i j :=
        sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
      rw [hq_sum, hfq_sum i, add_zero]
    · rw [neighborSum_attachPendants_inr]

/-- Sharp characterization of `A`-vertex magicness for `unicyclicH2 k q p₁ p₂ p₃` across all
nonnegative parameter triples `(p₁, p₂, p₃)` when `3 ≤ Fintype.card A`, `1 ≤ k`, and
`∀ i, 1 ≤ q i`, covering both the `p₂ = p₃ = 0` regime and the `p₂ ≠ 0 ∧ p₃ ≠ 0` regime. -/
theorem prop_3_7_unicyclicH2_repaired_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    let G := unicyclicH2 k q p₁ p₂ p₃
    let v₁ := (Sum.inl (Sum.inl 0) :
      (Fin 3 ⊕ Fin k) ⊕ Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w))
    G.IsVertexMagic A ↔
      (p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧
        ∃ g h : A, g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧ ((G.degree v₁ : ℤ) - 1) • g = 2 • h) ∨
      (p₂ ≠ 0 ∧ p₃ ≠ 0 ∧
        ((p₁ = 0 ∧ Nat.gcd (G.degree v₁ - 1) (Fintype.card A) ≠ 1) ∨
         (p₁ = 1 ∧ (∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))) ∧
            ¬ ((G.degree v₁ : ℤ) ≡ 2 [ZMOD (AddMonoid.exponent A : ℤ)])) ∨
         (G.IsStrongSupportVertex v₁ ∧
            ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))))) := by
  intro G v₁
  have hDeg := unicyclicH2_two_le_deg hq p₁ p₂ p₃
  have hd_eq : G.degree v₁ = 2 + k + p₁ := by
    simpa [G, v₁, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 0
  refine ⟨fun hMagic ↦ ?_, fun hCond ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hu_sup : ∀ i : Fin k, G.IsSupportVertex (Sum.inl (Sum.inr i)) := fun i ↦
      (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mpr (hq i)
    have hg_ne0 : g ≠ 0 := hℓ.magicConstant_ne_zero_of_isSupportVertex (hu_sup ⟨0, hk⟩)
    have hℓ_u : ∀ i : Fin k, ℓ (Sum.inl (Sum.inr i)) = g := fun i ↦
      hℓ.apply_eq_of_isSupportVertex (hu_sup i)
    by_cases hp23 : p₂ = 0 ∧ p₃ = 0
    · left
      rcases hp23 with ⟨rfl, rfl⟩
      have hs₁ := hsum (Sum.inl (Sum.inl 1))
      rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
        cycleGraph3_neighborSum_one,
        sum_elim_inl_eq_zero (p := ![p₁, 0, 0]) (u := 1) rfl, add_zero] at hs₁
      have hs₂ := hsum (Sum.inl (Sum.inl 2))
      rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
        cycleGraph3_neighborSum_two,
        sum_elim_inl_eq_zero (p := ![p₁, 0, 0]) (u := 2) rfl, add_zero] at hs₂
      have hp₁0 : p₁ = 0 := by
        by_contra hp₁_ne
        have hv₁_sup : G.IsSupportVertex v₁ :=
          (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
            (by change 0 < p₁; omega)
        have hℓ_v₁ : ℓ v₁ = g := hℓ.apply_eq_of_isSupportVertex hv₁_sup
        rw [hℓ_v₁] at hs₁
        exact hne0 (Sum.inl (Sum.inl 2)) (by simpa using congrArg (fun x ↦ -g + x) hs₁)
      subst hp₁0
      set h := ℓ v₁
      have hh0 : h ≠ 0 := hne0 v₁
      have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g - h := eq_sub_of_add_eq' hs₂
      have hℓ_v₃ : ℓ (Sum.inl (Sum.inl 2)) = g - h := eq_sub_of_add_eq' hs₁
      have hgh : g ≠ h := fun heq ↦ hne0 (Sum.inl (Sum.inl 1)) (by rw [hℓ_v₂, heq, sub_self])
      have hs₀ := hsum v₁
      rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero,
        sum_elim_inl_eq_zero (p := ![0, 0, 0]) (u := 0) rfl, add_zero] at hs₀
      simp only [hℓ_v₂, hℓ_v₃, hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₀
      refine ⟨rfl, rfl, rfl, g, h, hg_ne0, hh0, hgh, ?_⟩
      rw [hd_eq]
      have hcoef : (((2 + k + 0 : ℕ) : ℤ) - 1) • g = (1 + (k : ℤ)) • g := by
        congr 1; omega
      rw [hcoef, add_zsmul, one_zsmul, natCast_zsmul, two_nsmul]
      calc g + k • g = ((g - h + (g - h)) + k • g - g) + (h + h) := by abel
        _ = (g - g) + (h + h) := by rw [hs₀]
        _ = h + h := by rw [sub_self, zero_add]
    · right
      have hp₂_ne : p₂ ≠ 0 := by
        intro hp₂0
        have hp₃_ne : p₃ ≠ 0 := fun hp₃0 ↦ hp23 ⟨hp₂0, hp₃0⟩
        have hv₃_sup : G.IsSupportVertex (Sum.inl (Sum.inl 2)) :=
          (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 2)).mpr
            (by change 0 < p₃; omega)
        have hℓ_v₃ : ℓ (Sum.inl (Sum.inl 2)) = g := hℓ.apply_eq_of_isSupportVertex hv₃_sup
        have hs₁ := hsum (Sum.inl (Sum.inl 1))
        rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
          cycleGraph3_neighborSum_one,
          sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃]) (u := 1) (by simpa using hp₂0),
          add_zero, hℓ_v₃] at hs₁
        exact hne0 v₁ (by simpa using congrArg (fun x ↦ x - g) hs₁)
      have hp₃_ne : p₃ ≠ 0 := by
        intro hp₃0
        have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
          (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
            (by change 0 < p₂; omega)
        have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g := hℓ.apply_eq_of_isSupportVertex hv₂_sup
        have hs₂ := hsum (Sum.inl (Sum.inl 2))
        rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
          cycleGraph3_neighborSum_two,
          sum_elim_inl_eq_zero (p := ![p₁, p₂, p₃]) (u := 2) (by simpa using hp₃0),
          add_zero, hℓ_v₂] at hs₂
        exact hne0 v₁ (by simpa using congrArg (fun x ↦ x - g) hs₂)
      have hv₂_sup : G.IsSupportVertex (Sum.inl (Sum.inl 1)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)).mpr
          (by change 0 < p₂; omega)
      have hv₃_sup : G.IsSupportVertex (Sum.inl (Sum.inl 2)) :=
        (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 2)).mpr
          (by change 0 < p₃; omega)
      have hℓ_v₂ : ℓ (Sum.inl (Sum.inl 1)) = g := hℓ.apply_eq_of_isSupportVertex hv₂_sup
      have hℓ_v₃ : ℓ (Sum.inl (Sum.inl 2)) = g := hℓ.apply_eq_of_isSupportVertex hv₃_sup
      refine ⟨hp₂_ne, hp₃_ne, ?_⟩
      rcases (by omega : p₁ = 0 ∨ p₁ = 1 ∨ 2 ≤ p₁) with rfl | rfl | hp₁2
      · left
        have hs₀ := hsum v₁
        rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero,
          sum_elim_inl_eq_zero (p := ![0, p₂, p₃]) (u := 0) rfl, add_zero, hℓ_v₂, hℓ_v₃] at hs₀
        simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₀
        have hdeg_g : (G.degree v₁ - 1) • g = 0 := by
          rw [hd_eq]
          have h1k : 2 + k + 0 - 1 = 1 + k := by omega
          rw [h1k, add_nsmul, one_nsmul]
          calc g + k • g = (g + g + k • g) - g := by abel
            _ = g - g := by rw [hs₀]
            _ = 0 := sub_self g
        exact ⟨rfl, (exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one (G.degree v₁ - 1)).mp
          ⟨g, hg_ne0, hdeg_g⟩⟩
      · have hv₁_sup : G.IsSupportVertex v₁ :=
          (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
            (by change 0 < 1; omega)
        have hℓ_v₁ : ℓ v₁ = g := hℓ.apply_eq_of_isSupportVertex hv₁_sup
        have hStrong_u : ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) := by
          intro i
          rw [isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)]
          change 2 ≤ q i
          by_contra hlt2
          have hqi1 : q i = 1 := by have := hq i; omega
          have hsu := hsum (Sum.inl (Sum.inr i))
          rw [neighborSum_stemHub_inr, hℓ_v₁,
            sum_elim_inr_eq_single_zero (p := ![1, p₂, p₃]) hqi1] at hsu
          exact hne0 _ (add_left_cancel (hsu.trans (add_zero g).symm))
        right; left
        refine ⟨rfl, hStrong_u, ?_⟩
        rw [not_modEq_exponent_iff_exists_ne_zero]
        have hs₀ := hsum v₁
        rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero, hℓ_v₂, hℓ_v₃,
          sum_elim_inl_eq_single_zero (p := ![1, p₂, p₃]) (q := q) (u := 0) rfl] at hs₀
        simp only [hℓ_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs₀
        let z : (Fin 3 ⊕ Fin k) ⊕
            Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![1, p₂, p₃] q w) :=
          Sum.inr ⟨Sum.inl 0, ⟨0, (rfl : Sum.elim ![1, p₂, p₃] q (Sum.inl 0) = 1) ▸
            Nat.zero_lt_one⟩⟩
        have hℓ_z : (2 - (G.degree v₁ : ℤ)) • g = ℓ z := by
          rw [hd_eq]
          have hcoef : (2 : ℤ) - ((2 + k + 1 : ℕ) : ℤ) = -(1 + (k : ℤ)) := by omega
          rw [hcoef, neg_zsmul, add_zsmul, one_zsmul, natCast_zsmul]
          calc -(g + k • g) = g - (g + g + k • g) := by abel
            _ = (g + g + k • g + ℓ z) - (g + g + k • g) :=
              congrArg (· - (g + g + k • g)) hs₀.symm
            _ = ℓ z := by abel
        exact ⟨g, hg_ne0, hℓ_z.symm ▸ hne0 z⟩
      · have hv₁_sup : G.IsSupportVertex v₁ :=
          (isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
            (by change 0 < p₁; omega)
        have hℓ_v₁ : ℓ v₁ = g := hℓ.apply_eq_of_isSupportVertex hv₁_sup
        have hStrong_u : ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) := by
          intro i
          rw [isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)]
          change 2 ≤ q i
          by_contra hlt2
          have hqi1 : q i = 1 := by have := hq i; omega
          have hsu := hsum (Sum.inl (Sum.inr i))
          rw [neighborSum_stemHub_inr, hℓ_v₁,
            sum_elim_inr_eq_single_zero (p := ![p₁, p₂, p₃]) hqi1] at hsu
          exact hne0 _ (add_left_cancel (hsu.trans (add_zero g).symm))
        have hStrong_v₁ : G.IsStrongSupportVertex v₁ :=
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mpr
            (by change 2 ≤ p₁; omega)
        exact Or.inr (Or.inr ⟨hStrong_v₁, hStrong_u⟩)
  · rcases hCond with ⟨rfl, rfl, rfl, g, h, hg0, hh0, hgh, hrel⟩ | ⟨hp₂, hp₃, h123⟩
    · have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = g - h :=
        fun i ↦ lemma_2_4_exists_nonzero_sum_of_one_le hA (sub_ne_zero.mpr hgh) (hq i)
      choose fq hfq_ne hfq_sum using hex_fq
      let baseLbl : Fin 3 → A := ![h, g - h, g - h]
      let ℓ : ((Fin 3 ⊕ Fin k) ⊕
          Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![0, 0, 0] q w)) → A := fun x ↦
        match x with
        | Sum.inl (Sum.inl u) => baseLbl u
        | Sum.inl (Sum.inr _) => g
        | Sum.inr ⟨Sum.inl u, j⟩ => by exfalso; fin_cases u <;> exact j.elim0
        | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
      refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
      · rintro ((u | i) | ⟨u | i, j⟩)
        · fin_cases u
          · exact hh0
          · exact sub_ne_zero.mpr hgh
          · exact sub_ne_zero.mpr hgh
        · exact hg0
        · fin_cases u <;> exact j.elim0
        · exact hfq_ne i j
      · rintro ((u | i) | ⟨w, j⟩)
        · fin_cases u
          · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
            rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero,
              sum_elim_inl_eq_zero (p := ![0, 0, 0]) (u := 0) rfl, add_zero]
            change (g - h + (g - h)) + ∑ _ : Fin k, g = g
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            have hk_rel : g + k • g = h + h := by
              rw [hd_eq] at hrel
              have hcoef : (((2 + k + 0 : ℕ) : ℤ) - 1) • g = (1 + (k : ℤ)) • g := by
                congr 1; omega
              rw [hcoef, add_zsmul, one_zsmul, natCast_zsmul, two_nsmul] at hrel
              exact hrel
            calc (g - h + (g - h)) + k • g = (g + k • g) + g - (h + h) := by abel
              _ = (h + h) + g - (h + h) := by rw [hk_rel]
              _ = g := by abel
          · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
            rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
              cycleGraph3_neighborSum_one,
              sum_elim_inl_eq_zero (p := ![0, 0, 0]) (u := 1) rfl, add_zero]
            change h + (g - h) = g; abel
          · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
            rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
              cycleGraph3_neighborSum_two,
              sum_elim_inl_eq_zero (p := ![0, 0, 0]) (u := 2) rfl, add_zero]
            change h + (g - h) = g; abel
        · rw [neighborSum_stemHub_inr]
          have hq_sum :
              ∑ j : Fin (Sum.elim ![0, 0, 0] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
                ∑ j : Fin (q i), fq i j :=
            sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
          rw [hq_sum, hfq_sum i]
          change h + (g - h) = g; abel
        · rw [neighborSum_attachPendants_inr]
          rcases w with u | i
          · exfalso; fin_cases u <;> exact j.elim0
          · rfl
    · have hp₂_pos : 1 ≤ p₂ := Nat.one_le_iff_ne_zero.mpr hp₂
      have hp₃_pos : 1 ≤ p₃ := Nat.one_le_iff_ne_zero.mpr hp₃
      rcases h123 with ⟨rfl, hgcd⟩ | ⟨rfl, hStrong_u, hmod⟩ | ⟨hStrong_v₁, hStrong_u⟩
      · have hgcd' : Nat.gcd (1 + k) (Fintype.card A) ≠ 1 := by
          have : G.degree v₁ - 1 = 1 + k := by rw [hd_eq]; omega
          rwa [← this]
        obtain ⟨g, hg0, hkg⟩ :=
          (exists_ne_zero_nsmul_eq_zero_iff_gcd_ne_one (1 + k)).mpr hgcd'
        obtain ⟨h, hh0, hhg⟩ := exists_ne_zero_ne_of_three_le_card hA g
        have hnh : -h ≠ 0 := neg_ne_zero.mpr hh0
        obtain ⟨fp₂, hfp₂_ne, hfp₂_sum⟩ :=
          lemma_2_4_exists_nonzero_sum_of_one_le hA hnh hp₂_pos
        obtain ⟨fp₃, hfp₃_ne, hfp₃_sum⟩ :=
          lemma_2_4_exists_nonzero_sum_of_one_le hA hnh hp₃_pos
        have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = g - h :=
          fun i ↦ lemma_2_4_exists_nonzero_sum_of_one_le hA (sub_ne_zero.mpr hhg.symm) (hq i)
        choose fq hfq_ne hfq_sum using hex_fq
        let baseLbl : Fin 3 → A := ![h, g, g]
        let ℓ : ((Fin 3 ⊕ Fin k) ⊕
            Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![0, p₂, p₃] q w)) → A := fun x ↦
          match x with
          | Sum.inl (Sum.inl u) => baseLbl u
          | Sum.inl (Sum.inr _) => g
          | Sum.inr ⟨Sum.inl u, j⟩ =>
            match u with
            | 0 => False.elim j.elim0
            | 1 => fp₂ j
            | 2 => fp₃ j
          | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
        refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
        · rintro ((u | i) | ⟨u | i, j⟩)
          · fin_cases u
            · exact hh0
            · exact hg0
            · exact hg0
          · exact hg0
          · fin_cases u
            · exact j.elim0
            · exact hfp₂_ne j
            · exact hfp₃_ne j
          · exact hfq_ne i j
        · rintro ((u | i) | ⟨w, j⟩)
          · fin_cases u
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
              rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero,
                sum_elim_inl_eq_zero (p := ![0, p₂, p₃]) (u := 0) rfl, add_zero]
              change (g + g) + (∑ _ : Fin k, g) = g
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              calc (g + g) + k • g = g + (1 + k) • g := by rw [add_nsmul, one_nsmul]; abel
                _ = g + 0 := by rw [hkg]
                _ = g := add_zero g
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
              rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
                cycleGraph3_neighborSum_one]
              have hp_sum :
                  ∑ j : Fin (Sum.elim ![0, p₂, p₃] q (Sum.inl 1)), ℓ (Sum.inr ⟨Sum.inl 1, j⟩) =
                    ∑ j : Fin p₂, fp₂ j :=
                sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
              rw [hp_sum, hfp₂_sum]
              change h + g + (-h) = g; abel
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
              rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
                cycleGraph3_neighborSum_two]
              have hp_sum :
                  ∑ j : Fin (Sum.elim ![0, p₂, p₃] q (Sum.inl 2)), ℓ (Sum.inr ⟨Sum.inl 2, j⟩) =
                    ∑ j : Fin p₃, fp₃ j :=
                sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
              rw [hp_sum, hfp₃_sum]
              change h + g + (-h) = g; abel
          · rw [neighborSum_stemHub_inr]
            have hq_sum :
                ∑ j : Fin (Sum.elim ![0, p₂, p₃] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
                  ∑ j : Fin (q i), fq i j :=
              sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
            rw [hq_sum, hfq_sum i]
            change h + (g - h) = g; abel
          · rw [neighborSum_attachPendants_inr]
            rcases w with u | i
            · fin_cases u
              · exact j.elim0
              · rfl
              · rfl
            · rfl
      · have hq2 : ∀ i : Fin k, 2 ≤ q i := fun i ↦
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mp
            (hStrong_u i)
        obtain ⟨g, hg0, hzg⟩ := (not_modEq_exponent_iff_exists_ne_zero _ _).mp hmod
        have hneg : -g ≠ 0 := neg_ne_zero.mpr hg0
        obtain ⟨fp₂, hfp₂_ne, hfp₂_sum⟩ :=
          lemma_2_4_exists_nonzero_sum_of_one_le hA hneg hp₂_pos
        obtain ⟨fp₃, hfp₃_ne, hfp₃_sum⟩ :=
          lemma_2_4_exists_nonzero_sum_of_one_le hA hneg hp₃_pos
        have hex_fq : ∀ i : Fin k, ∃ f : Fin (q i) → A, (∀ j, f j ≠ 0) ∧ ∑ j, f j = 0 :=
          fun i ↦ lemma_2_4_exists_nonzero_sum_of_two_le hA 0 (hq2 i)
        choose fq hfq_ne hfq_sum using hex_fq
        let zval : A := (2 - (G.degree v₁ : ℤ)) • g
        let ℓ : ((Fin 3 ⊕ Fin k) ⊕
            Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![1, p₂, p₃] q w)) → A := fun x ↦
          match x with
          | Sum.inl _ => g
          | Sum.inr ⟨Sum.inl u, j⟩ =>
            match u with
            | 0 => zval
            | 1 => fp₂ j
            | 2 => fp₃ j
          | Sum.inr ⟨Sum.inr i, j⟩ => fq i j
        refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
        · rintro ((u | i) | ⟨u | i, j⟩)
          · exact hg0
          · exact hg0
          · fin_cases u
            · exact hzg
            · exact hfp₂_ne j
            · exact hfp₃_ne j
          · exact hfq_ne i j
        · rintro ((u | i) | ⟨w, j⟩)
          · fin_cases u
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 0)) = g
              rw [neighborSum_stemHub_inl_hub, cycleGraph3_neighborSum_zero,
                sum_elim_inl_eq_single_zero (p := ![1, p₂, p₃]) (q := q) (u := 0) rfl]
              change (g + g) + (∑ _ : Fin k, g) + zval = g
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              dsimp only [zval]
              rw [hd_eq, ← two_nsmul, ← natCast_zsmul, ← natCast_zsmul, ← add_zsmul, ← add_zsmul]
              have : ((2 : ℕ) : ℤ) + (k : ℤ) + (2 - ((2 + k + 1 : ℕ) : ℤ)) = 1 := by omega
              rw [this, one_zsmul]
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 1)) = g
              rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (1 : Fin 3) ≠ 0),
                cycleGraph3_neighborSum_one]
              have hp_sum :
                  ∑ j : Fin (Sum.elim ![1, p₂, p₃] q (Sum.inl 1)), ℓ (Sum.inr ⟨Sum.inl 1, j⟩) =
                    ∑ j : Fin p₂, fp₂ j :=
                sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
              rw [hp_sum, hfp₂_sum]
              change g + g + (-g) = g; abel
            · change G.neighborSum ℓ (Sum.inl (Sum.inl 2)) = g
              rw [neighborSum_stemHub_inl_ne (cycleGraph 3) (by decide : (2 : Fin 3) ≠ 0),
                cycleGraph3_neighborSum_two]
              have hp_sum :
                  ∑ j : Fin (Sum.elim ![1, p₂, p₃] q (Sum.inl 2)), ℓ (Sum.inr ⟨Sum.inl 2, j⟩) =
                    ∑ j : Fin p₃, fp₃ j :=
                sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
              rw [hp_sum, hfp₃_sum]
              change g + g + (-g) = g; abel
          · rw [neighborSum_stemHub_inr]
            have hq_sum :
                ∑ j : Fin (Sum.elim ![1, p₂, p₃] q (Sum.inr i)), ℓ (Sum.inr ⟨Sum.inr i, j⟩) =
                  ∑ j : Fin (q i), fq i j :=
              sum_fin_cast_eq' rfl _ _ fun _ ↦ rfl
            rw [hq_sum, hfq_sum i, add_zero]
          · rw [neighborSum_attachPendants_inr]
      · have hp₁_2 : 2 ≤ p₁ :=
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mp hStrong_v₁
        have hq2 : ∀ i : Fin k, 2 ≤ q i := fun i ↦
          (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)).mp
            (hStrong_u i)
        exact isVertexMagic_unicyclicH2_of_exists_pair
          (exists_pair_ne_zero_of_three_le_card hA) hq2 hp₁_2 hp₂_pos hp₃_pos

/-- Counterexample to Proposition 3.7 for `p₂ = p₃ = 0`: `unicyclicH2 2 ![1, 1] 0 0 0` is
unicyclic of diameter `4`, `3 ≤ Fintype.card (ZMod 4)`, and it is `(ZMod 4)`-vertex magic. -/
theorem prop_3_7_counterexample_k_two :
    (unicyclicH2 2 ![1, 1] 0 0 0).IsUnicyclic ∧
      (unicyclicH2 2 ![1, 1] 0 0 0).diam = 4 ∧
      3 ≤ Fintype.card (ZMod 4) ∧
      (unicyclicH2 2 ![1, 1] 0 0 0).IsVertexMagic (ZMod 4) := by
  have hq : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  refine ⟨isUnicyclic_unicyclicH2 2 ![1, 1] 0 0 0,
    diam_unicyclicH2 (by omega) hq (Or.inl le_rfl), by decide, ?_⟩
  refine (prop_3_7_unicyclicH2_repaired_iff (by decide) (by omega) hq 0 0 0).mpr ?_
  left
  refine ⟨rfl, rfl, rfl, (2 : ZMod 4), (1 : ZMod 4), by decide, by decide, by decide, ?_⟩
  have hdeg : (unicyclicH2 2 ![1, 1] 0 0 0).degree (Sum.inl (Sum.inl 0)) = 4 := by
    simpa [cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![0, 0, 0] ![1, 1] 0
  change (((unicyclicH2 2 ![1, 1] 0 0 0).degree (Sum.inl (Sum.inl 0)) : ℤ) - 1) •
      (2 : ZMod 4) = 2 • (1 : ZMod 4)
  rw [hdeg]
  decide

/-- Literal Proposition 3.7 on the `p₂ ≠ 0 ∨ p₃ ≠ 0` regime (in particular for
`k = 1`, where diameter `4` forces `p₂ ≠ 0 ∨ p₃ ≠ 0`): for `3 ≤ Fintype.card A`, `1 ≤ k`,
`∀ i, 1 ≤ q i`, and `p₂ ≠ 0 ∨ p₃ ≠ 0`, `unicyclicH2 k q p₁ p₂ p₃` is `A`-vertex magic if and only
if `p₂ ≠ 0`, `p₃ ≠ 0`, and (i), (ii), or (iii) holds. -/
theorem prop_3_7_unicyclicH2_pos_isVertexMagic_iff
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 3 ≤ Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ} (hq : ∀ i : Fin k, 1 ≤ q i) {p₁ p₂ p₃ : ℕ}
    (hp23 : p₂ ≠ 0 ∨ p₃ ≠ 0) :
    let G := unicyclicH2 k q p₁ p₂ p₃
    let v₁ := (Sum.inl (Sum.inl 0) :
      (Fin 3 ⊕ Fin k) ⊕ Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w))
    G.IsVertexMagic A ↔
      p₂ ≠ 0 ∧ p₃ ≠ 0 ∧
        ((p₁ = 0 ∧ Nat.gcd (G.degree v₁ - 1) (Fintype.card A) ≠ 1) ∨
         (p₁ = 1 ∧ (∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i))) ∧
            ¬ ((G.degree v₁ : ℤ) ≡ 2 [ZMOD (AddMonoid.exponent A : ℤ)])) ∨
         (G.IsStrongSupportVertex v₁ ∧
            ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i)))) := by
  intro G v₁
  refine (prop_3_7_unicyclicH2_repaired_iff hA hk hq p₁ p₂ p₃).trans ?_
  constructor
  · rintro (⟨_, hp₂0, hp₃0, _⟩ | h)
    · exfalso; rcases hp23 with h2 | h3 <;> contradiction
    · exact h
  · exact Or.inr

/-- Parameter characterization for Corollary 3.8: for `1 ≤ k` and
`∀ i, 1 ≤ q i`, `unicyclicH2 k q p₁ p₂ p₃` is group vertex magic if and only if `p₂` and `p₃` are
odd, `2 ≤ p₁`, `Odd (k + p₁)`, and every `q i` is even (hence `2 ≤ q i`). -/
theorem cor_3_8_unicyclicH2_params_iff {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    (unicyclicH2 k q p₁ p₂ p₃).IsGroupVertexMagic ↔
      Odd p₂ ∧ Odd p₃ ∧ 2 ≤ p₁ ∧ Odd (k + p₁) ∧ ∀ i : Fin k, 2 ≤ q i ∧ Even (q i) := by
  let G := unicyclicH2 k q p₁ p₂ p₃
  let v₁ := (Sum.inl (Sum.inl 0) :
    (Fin 3 ⊕ Fin k) ⊕ Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w))
  have hDeg := unicyclicH2_two_le_deg hq p₁ p₂ p₃
  have hdeg_v₁ : G.degree v₁ = 2 + k + p₁ := by
    simpa [G, v₁, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 0
  have hdeg_v₂ : G.degree (Sum.inl (Sum.inl 1)) = 2 + p₂ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 1
  have hdeg_v₃ : G.degree (Sum.inl (Sum.inl 2)) = 2 + p₃ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 2
  have hdeg_u : ∀ i : Fin k, G.degree (Sum.inl (Sum.inr i)) = 1 + q i := fun i ↦
    degree_stemHub_inr (cycleGraph 3) 0 ![p₁, p₂, p₃] q i
  have hdeg_pend : G.degree (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩) = 1 :=
    degree_attachPendants_inr _ _ _
  refine ⟨fun hMagic ↦ ?_, fun ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩ ↦ ?_⟩
  · have hZ2 := isVertexMagic_zmod_two_iff.mp (hMagic.isVertexMagic (ZMod 2))
    have hpar : ∀ x, G.degree x % 2 = 1 := fun x ↦ by
      have := hZ2 x (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩)
      rwa [hdeg_pend] at this
    have ho₂ : Odd p₂ := by
      have := hpar (Sum.inl (Sum.inl 1)); rw [hdeg_v₂] at this
      exact Nat.odd_iff.mpr (by omega)
    have ho₃ : Odd p₃ := by
      have := hpar (Sum.inl (Sum.inl 2)); rw [hdeg_v₃] at this
      exact Nat.odd_iff.mpr (by omega)
    have hokp₁ : Odd (k + p₁) := by
      have := hpar v₁; rw [hdeg_v₁] at this
      exact Nat.odd_iff.mpr (by omega)
    have hq_even : ∀ i : Fin k, 2 ≤ q i ∧ Even (q i) := fun i ↦ by
      have hqi := hq i
      have hi := hpar (Sum.inl (Sum.inr i)); rw [hdeg_u i] at hi
      have hev : Even (q i) := Nat.even_iff.mpr (by omega)
      exact ⟨by obtain ⟨r, hr⟩ := hev; omega, hev⟩
    have hp₂_ne : p₂ ≠ 0 := by obtain ⟨r, hr⟩ := ho₂; omega
    have hp₃_ne : p₃ ≠ 0 := by obtain ⟨r, hr⟩ := ho₃; omega
    have hp₁2 : 2 ≤ p₁ := by
      by_contra hlt2
      rcases (by omega : p₁ = 0 ∨ p₁ = 1) with hp₁0 | hp₁1
      · have hd3 : 3 ≤ G.degree v₁ := by rw [hdeg_v₁]; omega
        have : NeZero (G.degree v₁) := ⟨by omega⟩
        have : Fact (1 < G.degree v₁) := ⟨by omega⟩
        have hCard : 3 ≤ Fintype.card (ZMod (G.degree v₁)) := by
          rw [ZMod.card]; exact hd3
        have hA := (prop_3_7_unicyclicH2_pos_isVertexMagic_iff hCard hk hq
          (Or.inl hp₂_ne)).mp (hMagic.isVertexMagic (ZMod (G.degree v₁)))
        rcases hA with ⟨_, _, ⟨_, hgcd⟩ | ⟨hp1c, _⟩ | ⟨hs, _⟩⟩
        · rw [ZMod.card] at hgcd
          change ¬ Nat.Coprime (G.degree v₁ - 1) (G.degree v₁) at hgcd
          have hcop : Nat.Coprime (G.degree v₁ - 1) (G.degree v₁) := by
            have h1 : G.degree v₁ = (G.degree v₁ - 1) + 1 := by omega
            conv_rhs => rw [h1]
            exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
          exact hgcd hcop
        · omega
        · have := (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mp hs
          change 2 ≤ p₁ at this; omega
      · have hk_even : Even k := by
          obtain ⟨r, hr⟩ := hokp₁; subst hp₁1; exact ⟨r, by omega⟩
        have hk2 : 2 ≤ k := by have := hk; obtain ⟨r, hr⟩ := hk_even; omega
        have hd5 : 5 ≤ G.degree v₁ := by rw [hdeg_v₁, hp₁1]; omega
        let m := G.degree v₁ - 2
        have hm3 : 3 ≤ m := by omega
        have : NeZero m := ⟨by omega⟩
        have : Fact (1 < m) := ⟨by omega⟩
        have hCard : 3 ≤ Fintype.card (ZMod m) := by rw [ZMod.card]; exact hm3
        have hA := (prop_3_7_unicyclicH2_pos_isVertexMagic_iff hCard hk hq
          (Or.inl hp₂_ne)).mp (hMagic.isVertexMagic (ZMod m))
        rcases hA with ⟨_, _, ⟨hp0c, _⟩ | ⟨_, _, hmod⟩ | ⟨hs, _⟩⟩
        · omega
        · apply hmod
          have hexp : AddMonoid.exponent (ZMod m) = m := ZMod.exponent m
          rw [hexp, Int.modEq_iff_dvd]
          refine ⟨-1, ?_⟩
          have : (m : ℤ) = (G.degree v₁ : ℤ) - 2 := by dsimp [m]; omega
          rw [this]; ring
        · have := (isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)).mp hs
          change 2 ≤ p₁ at this; omega
    exact ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩
  · have hp₂_pos : 1 ≤ p₂ := by obtain ⟨r, hr⟩ := ho₂; omega
    have hp₃_pos : 1 ≤ p₃ := by obtain ⟨r, hr⟩ := ho₃; omega
    have hq2 : ∀ i : Fin k, 2 ≤ q i := fun i ↦ (hq_even i).1
    refine isGroupVertexMagic_iff.mpr fun A _ _ ↦ ?_
    rcases exists_pair_or_iso_zmod_two' A with hpair | hZ2iso
    · exact isVertexMagic_unicyclicH2_of_exists_pair hpair hq2 hp₁2 hp₂_pos hp₃_pos
    · obtain ⟨isoZ2⟩ := hZ2iso
      have hZ2 : G.IsVertexMagic (ZMod 2) := by
        rw [isVertexMagic_zmod_two_iff]
        have hpar : ∀ x, G.degree x % 2 = 1 := by
          rintro ((u | i) | ⟨w, j⟩)
          · fin_cases u
            · change G.degree v₁ % 2 = 1
              rw [hdeg_v₁]; obtain ⟨r, hr⟩ := hokp₁; omega
            · change G.degree (Sum.inl (Sum.inl 1)) % 2 = 1
              rw [hdeg_v₂]; obtain ⟨r, hr⟩ := ho₂; omega
            · change G.degree (Sum.inl (Sum.inl 2)) % 2 = 1
              rw [hdeg_v₃]; obtain ⟨r, hr⟩ := ho₃; omega
          · rw [hdeg_u i]; obtain ⟨r, hr⟩ := (hq_even i).2; omega
          · rw [degree_attachPendants_inr]
        intro u v; rw [hpar u, hpar v]
      exact hZ2.of_injective_addMonoidHom (ι := isoZ2.toAddMonoidHom) isoZ2.injective

/-- Corollary 3.8: for `1 ≤ k` and `∀ i, 1 ≤ q i`, `unicyclicH2 k q p₁ p₂ p₃`
is group vertex magic if and only if `v₂` and `v₃` are odd support vertices and every other
non-pendant vertex is an odd strong support vertex. -/
theorem cor_3_8_unicyclicH2_isGroupVertexMagic_iff {k : ℕ} (hk : 1 ≤ k) {q : Fin k → ℕ}
    (hq : ∀ i : Fin k, 1 ≤ q i) (p₁ p₂ p₃ : ℕ) :
    let G := unicyclicH2 k q p₁ p₂ p₃
    G.IsGroupVertexMagic ↔
      (Odd (G.degree (Sum.inl (Sum.inl 1))) ∧ G.IsSupportVertex (Sum.inl (Sum.inl 1))) ∧
      (Odd (G.degree (Sum.inl (Sum.inl 2))) ∧ G.IsSupportVertex (Sum.inl (Sum.inl 2))) ∧
      (Odd (G.degree (Sum.inl (Sum.inl 0))) ∧ G.IsStrongSupportVertex (Sum.inl (Sum.inl 0))) ∧
      ∀ i : Fin k, Odd (G.degree (Sum.inl (Sum.inr i))) ∧
        G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) := by
  intro G
  have hDeg := unicyclicH2_two_le_deg hq p₁ p₂ p₃
  have hdeg_v₁ : G.degree (Sum.inl (Sum.inl 0)) = 2 + k + p₁ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 0
  have hdeg_v₂ : G.degree (Sum.inl (Sum.inl 1)) = 2 + p₂ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 1
  have hdeg_v₃ : G.degree (Sum.inl (Sum.inl 2)) = 2 + p₃ := by
    simpa [G, cycleGraph_degree_three_le] using
      degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 2
  have hdeg_u : ∀ i : Fin k, G.degree (Sum.inl (Sum.inr i)) = 1 + q i := fun i ↦
    degree_stemHub_inr (cycleGraph 3) 0 ![p₁, p₂, p₃] q i
  have hs₁ : G.IsSupportVertex (Sum.inl (Sum.inl 1)) ↔ 1 ≤ p₂ := by
    have h := isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 1)
    change G.IsSupportVertex (Sum.inl (Sum.inl 1)) ↔ 0 < p₂ at h
    rw [h]; omega
  have hs₂ : G.IsSupportVertex (Sum.inl (Sum.inl 2)) ↔ 1 ≤ p₃ := by
    have h := isSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 2)
    change G.IsSupportVertex (Sum.inl (Sum.inl 2)) ↔ 0 < p₃ at h
    rw [h]; omega
  have hss₀ : G.IsStrongSupportVertex (Sum.inl (Sum.inl 0)) ↔ 2 ≤ p₁ := by
    have h := isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inl 0)
    change G.IsStrongSupportVertex (Sum.inl (Sum.inl 0)) ↔ 2 ≤ p₁ at h
    exact h
  have hss_u : ∀ i : Fin k, G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) ↔ 2 ≤ q i :=
    fun i ↦ by
      have h := isStrongSupportVertex_attachPendants_inl_iff_of_two_le hDeg (Sum.inr i)
      change G.IsStrongSupportVertex (Sum.inl (Sum.inr i)) ↔ 2 ≤ q i at h
      exact h
  rw [cor_3_8_unicyclicH2_params_iff hk hq p₁ p₂ p₃,
    hs₁, hs₂, hss₀, hdeg_v₁, hdeg_v₂, hdeg_v₃]
  simp only [hss_u, hdeg_u]
  constructor
  · rintro ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩
    refine ⟨⟨by obtain ⟨r, hr⟩ := ho₂; exact ⟨r + 1, by omega⟩,
        by obtain ⟨r, hr⟩ := ho₂; omega⟩,
      ⟨by obtain ⟨r, hr⟩ := ho₃; exact ⟨r + 1, by omega⟩,
        by obtain ⟨r, hr⟩ := ho₃; omega⟩,
      ⟨by obtain ⟨r, hr⟩ := hokp₁; exact ⟨r + 1, by omega⟩, hp₁2⟩, fun i ↦ ?_⟩
    exact ⟨by obtain ⟨r, hr⟩ := (hq_even i).2; exact ⟨r, by omega⟩, (hq_even i).1⟩
  · rintro ⟨⟨ho₂, _⟩, ⟨ho₃, _⟩, ⟨hokp₁, hp₁2⟩, hq_strong⟩
    refine ⟨by obtain ⟨r, hr⟩ := ho₂; exact ⟨r - 1, by omega⟩,
      by obtain ⟨r, hr⟩ := ho₃; exact ⟨r - 1, by omega⟩, hp₁2,
      by obtain ⟨r, hr⟩ := hokp₁; exact ⟨r - 1, by omega⟩, fun i ↦ ?_⟩
    obtain ⟨ho_ui, h2_ui⟩ := hq_strong i
    exact ⟨h2_ui, by obtain ⟨r, hr⟩ := ho_ui; exact ⟨r, by omega⟩⟩

end Papers.arxiv_2303_04588
