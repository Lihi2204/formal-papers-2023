module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09011.HomogeneityCriteria
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `(Almost) 2`-`B`-Homogeneous Criteria

This module formalizes Section 4.2 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`),
characterizing when the incidence graph `Configuration.leviGraph P L` of a quasi-symmetric
`(v, b, r, k, λ₁, 0)` SPBIBD of type `(k - 1, t)` with intersection numbers `x = 0` and `y > 0`
is `(almost) 2`-`B`-homogeneous:

1. **`r = 2` and `y = 1` (Proposition 4.12)**:
   characterization of `r = 2` by `b = 2k` and isomorphism of `Configuration.leviGraph P L`
   (preserving the block partition) to the subdivision graph of $K_{k,k}$, and
   `2`-`B`-homogeneity.
2. **`y = 1` with `r ≥ 3` (Proposition 4.13)**:
   almost `2`-`B`-homogeneity holds if and only if $\mathcal{D}$ is a generalized quadrangle, and
   `2`-`B`-homogeneity never holds.
3. **`y > 1` parameter equations (Propositions 4.14 and 4.15)**:
   necessary and sufficient rational parameter equations for almost `2`-`B`-homogeneity and
   `2`-`B`-homogeneity.

All declarations live inside `namespace Papers.arxiv_2308_09011`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section BlockHomogeneity

variable {P L : Type*} [Membership P L]

private lemma nonempty_points_of_isSPBIBD [Finite P]
    {v b r k lam₁ s t : ℕ} (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hv : 0 < v) :
    Nonempty P := by
  have := Fintype.ofFinite P
  exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv)

private lemma leviGraph_eccent_four_of_spbibd [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) (p₀ : P) (B₀ : L) :
    eccentLeft (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) = 4 ∧
      eccentRight (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) = 4 := by
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS hy hyk htk
  exact ⟨by rw [hbip.symm.eccentLeft_eq ⟨B₀, rfl⟩, (hB_params B₀).1],
    by rw [hbip.symm.eccentRight_eq ⟨p₀, rfl⟩, (hp_params p₀).1]⟩

/-- **Proposition 4.12 (homogeneity part)**: When `r = 2` and `y = 1` (`1 < k`, `t ≠ k`),
the incidence graph `Configuration.leviGraph P L` is `2`-`B`-homogeneous. -/
theorem prop_r2_isTwoYHomogeneous [Finite P] [Finite L]
    {v b k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b 2 k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hyk : 1 < k) (htk : t ≠ k) :
    IsTwoYHomogeneous (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS Nat.one_pos hyk htk
  have htr := t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS hyk htk
  have ht1 : t = 1 := by omega
  have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk
  obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS Nat.one_pos hyk htk
  obtain ⟨p₀⟩ := nonempty_points_of_isSPBIBD hD hv_pos
  obtain ⟨B₀⟩ : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  obtain ⟨heccB, heccP⟩ :=
    leviGraph_eccent_four_of_spbibd hD hQS Nat.one_pos hyk htk p₀ B₀
  have hb'1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 1 = 1 := by
    rw [hbip.symm.bLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.1
  have hb2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 1 := by
    rw [hbip.symm.bRight_eq ⟨p₀, rfl⟩]
    have h2 := (hp_params p₀).2.2.2.2.2.2.2.2.1
    omega
  have hc2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 1 := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]
    have h2 := (hp_params p₀).2.2.2.1
    omega
  rw [hbip.symm.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega)]
  intro i hi1 hi2
  rw [heccB, heccP] at hi2
  have hi_le : i ≤ 3 := by omega
  interval_cases i
  · simp [deltaScalar_def, hb'1, hc2]
  · have hnot : ¬ Even 3 := by decide
    simp [deltaScalar_def, hnot, hb2, hc2]

/-- **Proposition 4.12 (structural characterization)**: For a quasi-symmetric
`(v, b, r, k, lam₁, 0)` SPBIBD of type `(k - 1, t)` with `x = 0` and `y = 1` (`1 < k`, `t ≠ k`),
`r = 2` holds if and only if `2 ≤ k`, `b = 2 * k`, and `Configuration.leviGraph P L` is isomorphic
(preserving the block partition) to `subdivisionGraph (completeBipartiteGraph (Fin k) (Fin k))`.
In this case `Configuration.leviGraph P L` is `2`-`B`-homogeneous. -/
theorem prop_r2_iff_subdivisionGraph_kkk [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hyk : 1 < k) (htk : t ≠ k) :
    (r = 2 ↔ 2 ≤ k ∧ b = 2 * k ∧ ∃ e : Configuration.leviGraph P L ≃g
        subdivisionGraph (completeBipartiteGraph k k),
        e '' Set.range (Sum.inr : L → P ⊕ L) =
          Set.range (Sum.inl : (Fin k ⊕ Fin k) →
            (Fin k ⊕ Fin k) ⊕ (completeBipartiteGraph k k).edgeSet)) ∧
      (r = 2 → IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L))) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  refine ⟨?_, fun hr2 ↦ ?_⟩
  · constructor
    · intro hr2
      subst hr2
      have hcases := cases_spbibd hD hQS Nat.one_pos hyk htk
      have htk_lt : t < k := hcases.2.1
      have htr := t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS hyk htk
      have ht1 : t = 1 := by omega
      have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk
      obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
      have hP_ne : Nonempty P := nonempty_points_of_isSPBIBD hD hv_pos
      have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
        rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
      have : Nonempty P := hP_ne
      have hDual0 := dual_isSPBIBD hD hQS Nat.one_pos htk
      rw [ht1, hlam1, mul_one, Nat.div_one] at hDual0
      have hQS_dual : IsQuasiSymmetricDesign (Configuration.Dual L) (Configuration.Dual P) 0 1 := by
        refine
          { lt := Nat.zero_lt_one
            inter_count_mem := fun {p₁ p₂} hne ↦ by
              rw [Configuration.Dual.blockInterCount_eq]
              have hmem := hD.pair_count_mem (Configuration.Dual.ofDual.injective.ne hne)
              rw [hlam1] at hmem
              exact hmem.symm
            exists_inter_eq_left := by
              obtain ⟨p₀⟩ := hP_ne
              have hecc4 := eccentVal_leviGraph_inl_eq_four hD (by omega) htk_lt (by omega) p₀
              have h4le : 4 ≤ eccentVal (Configuration.leviGraph P L) (Sum.inl p₀) := by omega
              obtain ⟨z, hz⟩ :=
                ((isDistanceSemiregular_leviGraph_inl hD (by omega) htk_lt (by omega)).1.2.2.1
                  (Sum.inl p₀) ⟨p₀, rfl⟩).exists_dist_eq h4le
              have hz_dist : (Configuration.leviGraph P L).dist (Sum.inl p₀) z = 4 :=
                (isDistanceSemiregular_leviGraph_inl hD (by omega) htk_lt
                  (by omega)).1.1.mem_distSphere_iff.mp hz
              have hz_left : z ∈ Set.range (Sum.inl : P → P ⊕ L) :=
                ((leviGraph_isBipartitePartition (P := P) (L := L)).even_dist_iff
                  (isDistanceSemiregular_leviGraph_inl hD (by omega) htk_lt (by omega)).1.1
                  (Sum.inl p₀) z).mp (hz_dist.symm ▸ (by decide : Even 4)) |>.mp ⟨p₀, rfl⟩
              obtain ⟨p₁, rfl⟩ := hz_left
              have hp01 : p₀ ≠ p₁ := fun h ↦ by
                subst h; rw [SimpleGraph.dist_self] at hz_dist; omega
              refine ⟨Configuration.Dual.toDual p₀, Configuration.Dual.toDual p₁,
                Configuration.Dual.toDual.injective.ne hp01, ?_⟩
              rw [Configuration.Dual.blockInterCount_eq]
              by_contra hne0
              rcases hD.pair_count_mem hp01 with h1 | h0
              · rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, hlam1] at h1
                obtain ⟨⟨B, hp₀B, hp₁B⟩⟩ := Fintype.card_pos_iff.mp (h1 ▸ Nat.one_pos)
                have hwalk : (Configuration.leviGraph P L).Reachable (Sum.inl p₀) (Sum.inl p₁) :=
                  Adj.reachable (Configuration.leviGraph_adj_inl_inr.mpr hp₀B) |>.trans
                    (Adj.reachable (Configuration.leviGraph_adj_inr_inl.mpr hp₁B))
                have hd2 : (Configuration.leviGraph P L).dist (Sum.inl p₀) (Sum.inl p₁) ≤ 2 := by
                  have h1' : (Configuration.leviGraph P L).dist (Sum.inl p₀) (Sum.inr B) = 1 :=
                    dist_eq_one_iff_adj.mpr (Configuration.leviGraph_adj_inl_inr.mpr hp₀B)
                  have h2' : (Configuration.leviGraph P L).dist (Sum.inr B) (Sum.inl p₁) = 1 :=
                    dist_eq_one_iff_adj.mpr (Configuration.leviGraph_adj_inr_inl.mpr hp₁B)
                  linarith [(isDistanceSemiregular_leviGraph_inl hD (by omega) htk_lt
                    (by omega)).1.1.dist_triangle
                    (u := Sum.inl p₀) (v := Sum.inr B) (w := Sum.inl p₁)]
                omega
              · exact hne0 h0
            exists_inter_eq_right := by
              obtain ⟨B₀⟩ := hL_ne
              have hB2 : 2 ≤ ({q : P | q ∈ B₀}.toFinset).card := by
                rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B₀]
                omega
              obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hB2
              rw [Set.mem_toFinset] at hp₁ hp₂
              refine ⟨Configuration.Dual.toDual p₁, Configuration.Dual.toDual p₂,
                Configuration.Dual.toDual.injective.ne hp12, ?_⟩
              rw [Configuration.Dual.blockInterCount_eq]
              rw [← hlam1]
              exact (hD.pairLineCount_eq_lam₁_iff (by omega) hp12).mpr ⟨B₀, hp₁, hp₂⟩ }
      obtain ⟨hdual_iff, _⟩ :=
        prop_k2_iff_subdivisionGraph_krr hDual0 hQS_dual (by decide : 1 < 2) (by decide : 1 ≠ 2)
      obtain ⟨hk2, e_dual, he_dual⟩ := hdual_iff.mp rfl
      let e : Configuration.leviGraph P L ≃g
          subdivisionGraph (completeBipartiteGraph k k) :=
        (Configuration.leviGraphDualIso P L).trans e_dual
      have he_range : e '' Set.range (Sum.inr : L → P ⊕ L) =
          Set.range (Sum.inl : (Fin k ⊕ Fin k) →
            (Fin k ⊕ Fin k) ⊕ (completeBipartiteGraph k k).edgeSet) := by
        rw [← he_dual]
        ext x
        simp only [e, Set.mem_image, Set.mem_range, exists_exists_eq_and]
        constructor
        · rintro ⟨B, rfl⟩
          exact ⟨Configuration.Dual.toDual B, rfl⟩
        · rintro ⟨B', rfl⟩
          exact ⟨Configuration.Dual.ofDual B', by simp⟩
      have hb_eq : b = 2 * k := by
        have h1 : (e '' Set.range (Sum.inr : L → P ⊕ L)).ncard = Fintype.card L := by
          rw [Set.ncard_image_of_injective _ e.injective,
            Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
        have h2 : (Set.range (Sum.inl : (Fin k ⊕ Fin k) →
            (Fin k ⊕ Fin k) ⊕ (completeBipartiteGraph k k).edgeSet)).ncard =
            Fintype.card (Fin k ⊕ Fin k) := by
          rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
        rw [he_range, h2, Fintype.card_sum, Fintype.card_fin] at h1
        rw [← Nat.card_eq_fintype_card, hD.card_lines] at h1
        omega
      exact ⟨hk2, hb_eq, e, he_range⟩
    · rintro ⟨_, _, e, he_range⟩
      obtain ⟨_, hv_pos, _, _, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
      obtain ⟨p⟩ := nonempty_points_of_isSPBIBD hD hv_pos
      have hnot_inl : e (Sum.inl p) ∉ Set.range (Sum.inl : (Fin k ⊕ Fin k) →
          (Fin k ⊕ Fin k) ⊕ (completeBipartiteGraph k k).edgeSet) := by
        rw [← he_range]
        rintro ⟨_, ⟨B, rfl⟩, hB⟩
        exact Sum.inl_ne_inr (e.injective hB.symm)
      obtain ⟨edge, hedge⟩ : ∃ edge : (completeBipartiteGraph k k).edgeSet,
          e (Sum.inl p) = Sum.inr edge := by
        cases h : e (Sum.inl p) with
        | inl s => exact absurd ⟨s, h.symm⟩ hnot_inl
        | inr edge => exact ⟨edge, rfl⟩
      have hdeg_p : ((Configuration.leviGraph P L).neighborSet (Sum.inl p)).ncard = r := by
        rw [leviGraph_ncard_neighborSet_inl, hD.isTactical.lineCount_eq p]
      have hdeg_edge : ((subdivisionGraph (completeBipartiteGraph k k)).neighborSet
          (Sum.inr edge)).ncard = 2 := by
        rcases edge with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h ↦ by subst h; cases a <;> exact hs
          have hset_eq : (subdivisionGraph (completeBipartiteGraph k k)).neighborSet
              (Sum.inr ⟨s(a, b), hs⟩) = {Sum.inl a, Sum.inl b} := by
            ext x
            cases x with
            | inl v => simp
            | inr _ => simp
          rw [hset_eq, Set.ncard_pair (Sum.inl_injective.ne hab)]
      have himg : e '' (Configuration.leviGraph P L).neighborSet (Sum.inl p) =
          (subdivisionGraph (completeBipartiteGraph k k)).neighborSet
            (e (Sum.inl p)) := by
        ext x
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact e.map_rel_iff.mpr hu
        · intro hx
          refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
          have h1 := e.symm.map_rel_iff.mpr hx
          simpa using h1
      rw [← hdeg_p, ← Set.ncard_image_of_injective _ e.injective, himg, hedge, hdeg_edge]
  · subst hr2
    exact prop_r2_isTwoYHomogeneous hD hQS hyk htk

/-- **Proposition 4.13**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y = 1$ (`3 ≤ r`, `1 < k`, `t ≠ k`). Then:
1. `Configuration.leviGraph P L` is almost `2`-`B`-homogeneous if and only if $\mathcal{D}$ is a
   generalized quadrangle (`IsGeneralizedQuadrangleDesign P L v b r k`);
2. `Configuration.leviGraph P L` is not `2`-`B`-homogeneous. -/
theorem prop_B1_almost_and_not_twoYHomogeneous [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hr3 : 3 ≤ r) (hyk : 1 < k) (htk : t ≠ k) :
    (IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) ↔
      IsGeneralizedQuadrangleDesign P L v b r k) ∧
    ¬ IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk
  obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS Nat.one_pos hyk htk
  obtain ⟨p₀⟩ := nonempty_points_of_isSPBIBD hD hv_pos
  obtain ⟨B₀⟩ : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  obtain ⟨heccB, heccP⟩ :=
    leviGraph_eccent_four_of_spbibd hD hQS Nat.one_pos hyk htk p₀ B₀
  have hb'1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 1 = r - 1 := by
    rw [hbip.symm.bLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.1
  have hc'3 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = t := by
    rw [hbip.symm.cLeft_eq ⟨B₀, rfl⟩]
    have h3 := (hB_params B₀).2.2.2.2.1
    rw [hlam1, mul_one, Nat.div_one] at h3
    exact h3
  have hc2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 1 := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]
    have h2 := (hp_params p₀).2.2.2.1
    omega
  have hb2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = r - 1 := by
    rw [hbip.symm.bRight_eq ⟨p₀, rfl⟩]
    have h2 := (hp_params p₀).2.2.2.2.2.2.2.2.1
    omega
  have hc4 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 4 = r := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.1
  constructor
  · rw [hbip.symm.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccB]
    have hdelta2 :
        (∀ i : ℕ, 2 ≤ i → i ≤ 4 - 2 → deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) i = 0) ↔
        t = 1 := by
      constructor
      · intro hall
        have h2 := hall 2 le_rfl (by omega)
        simp only [deltaScalar_def, show Even 2 by decide, ↓reduceIte, hb'1, hc'3, hc2,
          Nat.cast_one, sub_self, mul_zero, sub_zero, mul_eq_zero] at h2
        omega
      · intro ht1 i hi1 hi2
        have hi_eq : i = 2 := by omega
        subst hi_eq
        simp [deltaScalar_def, hb'1, hc'3, hc2, ht1]
    rw [hdelta2]
    have : Nonempty P := ⟨p₀⟩
    constructor
    · intro ht1
      subst ht1
      exact (isPartialGeometry_iff_isQuasiSymmetric_spbibd (P := P) (L := L)
        (v := v) (b := b) (r := r) (k := k) (t := 1) (le_refl 1) hyk (by omega : 1 < r)).mpr
        ⟨hlam1 ▸ hD, hQS⟩
    · intro hgq
      have hpg : IsPartialGeometry P L v b r k 1 := hgq
      obtain ⟨hD', _⟩ :=
        (isPartialGeometry_iff_isQuasiSymmetric_spbibd (le_refl 1) hyk (by omega : 1 < r)).mp hpg
      have hkv : k < v := by
        have hmul := hD.toIsOneDesign.card_points_mul_eq
        nlinarith
      obtain ⟨p₁, B₁, hp₁B₁⟩ := hD.toIsOneDesign.exists_nonflag_of_k_lt_v (by omega) hkv
      have hD1 : IsSPBIBD P L v b r k 1 0 (k - 1) t := hlam1 ▸ hD
      have hp_eq := (hD'.nonflag_assoc_count (B := B₁) (p := p₁) hp₁B₁).symm.trans
        (hD1.nonflag_assoc_count (B := B₁) (p := p₁) hp₁B₁)
      exact hp_eq.symm
  · rw [hbip.symm.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccB, heccP]
    intro hall
    have h3 := hall 3 (by omega) (by omega)
    simp only [deltaScalar_def, show ¬ Even 3 by decide, ↓reduceIte, hb2, hc4, hc2,
      Nat.cast_one, sub_self, mul_zero, sub_zero, mul_eq_zero] at h3
    omega

/-- **Proposition 4.14**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y > 1$ (`y < k`, `t ≠ k`). Then `Configuration.leviGraph P L` is almost
`2`-`B`-homogeneous if and only if
$$r = \frac{(k - y)\left(\frac{t\lambda_1}{y} - 1\right)(\lambda_1 - 1)}{\lambda_1(t - y)} + 2.$$ -/
theorem prop_k30_almostTwoYHomogeneous_iff [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 1 < y) (hyk : y < k) (htk : t ≠ k) :
    IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) ↔
      (r : ℚ) = ((k - y : ℚ) * ((t * lam₁ : ℚ) / y - 1) * (lam₁ - 1)) / (lam₁ * (t - y)) + 2 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hy_le_t, htk_lt, hgt1⟩ := cases_spbibd hD hQS (by omega) hyk htk
  obtain ⟨hy_lt_t, hdvd_y, hlam_lt_div, hdiv_lt_r⟩ := hgt1 hy
  obtain ⟨hk4, hr4⟩ := cases2_spbibd hD hQS hy hyk htk
  have hlam2 : 2 ≤ lam₁ := two_le_lam₁_of_two_le_y hD hQS hy
  obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS (by omega) htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS (by omega) hyk htk
  obtain ⟨p₀⟩ := nonempty_points_of_isSPBIBD hD hv_pos
  have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  obtain ⟨B₀⟩ := hL_ne
  have heccB : eccentLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) = 4 := by
    rw [hbip.symm.eccentLeft_eq ⟨B₀, rfl⟩, (hB_params B₀).1]
  have hb'1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 1 = r - 1 := by
    rw [hbip.symm.bLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.1
  have hc'2 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = y := by
    rw [hbip.symm.cLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hb'2 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = k - y := by
    rw [hbip.symm.bLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.2.1
  have hc'3 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = t * lam₁ / y := by
    rw [hbip.symm.cLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.1
  have hc2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = lam₁ := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.1
  have hc'3_mul : ((t * lam₁ / y : ℕ) : ℤ) * (y : ℤ) = (t : ℤ) * (lam₁ : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd_y
  have hp22 : (y : ℤ) * (pTwoI (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 : ℤ) =
      ((k : ℤ) - y) * (((t * lam₁ / y : ℕ) : ℤ) - 1) + (y : ℤ) * ((r : ℤ) - 2) := by
    have hmul := hbip.symm.cLeft_two_mul_pTwoI (by omega) (i := 2) le_rfl (by omega)
    simp only [show Even 2 by decide, ↓reduceIte, hc'2, hb'2, hc'3, hb'1] at hmul
    zify [show y ≤ k by omega, show 1 ≤ k - y by omega, show 1 ≤ t * lam₁ / y by omega,
      show 1 ≤ r by omega, show 2 ≤ r by omega, show 1 ≤ r - 1 by omega] at hmul
    rw [← (show ((t * lam₁ / y : ℕ) : ℤ) = (t : ℤ) * (lam₁ : ℤ) / (y : ℤ) by
      exact_mod_cast rfl)] at hmul
    linarith
  rw [hbip.symm.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccB]
  have hdelta2 :
      (∀ i : ℕ, 2 ≤ i → i ≤ 4 - 2 → deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) i = 0) ↔
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 0 := by
    refine ⟨fun h ↦ h 2 le_rfl (by omega), fun h2 i hi1 hi2 ↦ ?_⟩
    have hi_eq : i = 2 := by omega
    subst hi_eq; exact h2
  rw [hdelta2]
  have hd2_def : deltaScalar (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 =
      ((r : ℤ) - 2) * (((t * lam₁ / y : ℕ) : ℤ) - 1) -
        (pTwoI (Configuration.leviGraph P L)
          (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 : ℤ) *
          ((lam₁ : ℤ) - 1) := by
    simp only [deltaScalar_def, show Even 2 by decide, ↓reduceIte, hb'1, hc'3, hc2]
    zify [show 1 ≤ r by omega, show 1 ≤ r - 1 by omega, show 1 ≤ t * lam₁ / y by omega,
      show 1 ≤ lam₁ by omega]
    ring
  have hy_ne : (y : ℤ) ≠ 0 := by omega
  have hy_q : (y : ℚ) ≠ 0 := by
    have : (1 : ℚ) < y := Nat.one_lt_cast.mpr hy
    linarith
  have hlam1_q : (lam₁ : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ lam₁ := Nat.ofNat_le_cast.mpr hlam2
    linarith
  have hty_q : ((t : ℚ) - y) ≠ 0 := by
    have : (y : ℚ) < t := Nat.cast_lt.mpr hy_lt_t
    linarith
  have hc'3_q : (((t * lam₁ / y : ℕ) : ℚ)) = (t * lam₁ : ℚ) / y := by
    have h1 : (((t * lam₁ / y : ℕ) : ℚ)) * (y : ℚ) = (t * lam₁ : ℚ) := by
      exact_mod_cast hc'3_mul
    exact (eq_div_iff hy_q).mpr h1
  constructor
  · intro hd0
    have hmul0 : (y : ℤ) * deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 0 := by
      rw [hd0, mul_zero]
    rw [hd2_def] at hmul0
    have hint : ((r : ℤ) - 2) * (lam₁ : ℤ) * ((t : ℤ) - y) =
        ((k : ℤ) - y) * (((t * lam₁ / y : ℕ) : ℤ) - 1) * ((lam₁ : ℤ) - 1) := by
      linear_combination hmul0 + ((lam₁ : ℤ) - 1) * hp22 - ((r : ℤ) - 2) * hc'3_mul
    have hq : ((r : ℚ) - 2) * (lam₁ : ℚ) * ((t : ℚ) - y) =
        ((k : ℚ) - y) * ((t * lam₁ : ℚ) / y - 1) * ((lam₁ : ℚ) - 1) := by
      rw [← hc'3_q]
      exact_mod_cast hint
    have hden : (lam₁ : ℚ) * ((t : ℚ) - y) ≠ 0 := mul_ne_zero hlam1_q hty_q
    have hdiv : ((k : ℚ) - y) * ((t * lam₁ : ℚ) / y - 1) * ((lam₁ : ℚ) - 1) /
        ((lam₁ : ℚ) * ((t : ℚ) - y)) = (r : ℚ) - 2 := by
      rw [div_eq_iff hden, ← mul_assoc]
      exact hq.symm
    linarith
  · intro hreq
    have hden : (lam₁ : ℚ) * ((t : ℚ) - y) ≠ 0 := mul_ne_zero hlam1_q hty_q
    have hsub : (r : ℚ) - 2 =
        ((k - y : ℚ) * ((t * lam₁ : ℚ) / y - 1) * (lam₁ - 1)) / (lam₁ * (t - y)) :=
      sub_eq_of_eq_add hreq
    have hq : ((r : ℚ) - 2) * (lam₁ : ℚ) * ((t : ℚ) - y) =
        ((k : ℚ) - y) * (((t * lam₁ / y : ℕ) : ℚ) - 1) * ((lam₁ : ℚ) - 1) := by
      rw [hc'3_q]
      have hmul := (div_eq_iff hden).mp hsub.symm
      linear_combination -hmul
    have hint : ((r : ℤ) - 2) * (lam₁ : ℤ) * ((t : ℤ) - y) =
        ((k : ℤ) - y) * (((t * lam₁ / y : ℕ) : ℤ) - 1) * ((lam₁ : ℤ) - 1) := by
      exact_mod_cast hq
    have hmul0 : (y : ℤ) * deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = 0 := by
      rw [hd2_def]
      linear_combination hint - ((lam₁ : ℤ) - 1) * hp22 + ((r : ℤ) - 2) * hc'3_mul
    exact (mul_eq_zero.mp hmul0).resolve_left hy_ne

/-- **Proposition 4.15**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y > 1$ (`y < k`, `t ≠ k`). Then `Configuration.leviGraph P L` is `2`-`B`-homogeneous
if and only if
$$r = \frac{(k - y)\left(\frac{t\lambda_1}{y} - 1\right)(\lambda_1 - 1)}{\lambda_1(t - y)} + 2
\quad \text{and} \quad
t = \frac{(r - 1)\left[k(\lambda_1 - 1) - y(r - \lambda_1 - 1)\right]}
         {\lambda_1(\lambda_1 - 1)}.$$ -/
theorem prop_k40_twoYHomogeneous_iff [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 1 < y) (hyk : y < k) (htk : t ≠ k) :
    IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) ↔
      (r : ℚ) = ((k - y : ℚ) * ((t * lam₁ : ℚ) / y - 1) * (lam₁ - 1)) / (lam₁ * (t - y)) + 2 ∧
      (t : ℚ) = ((r - 1 : ℚ) * (k * (lam₁ - 1) - y * (r - lam₁ - 1))) / (lam₁ * (lam₁ - 1)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hy_le_t, htk_lt, hgt1⟩ := cases_spbibd hD hQS (by omega) hyk htk
  obtain ⟨hy_lt_t, _, hlam_lt_div, hdiv_lt_r⟩ := hgt1 hy
  obtain ⟨hk4, hr4⟩ := cases2_spbibd hD hQS hy hyk htk
  have hlam2 : 2 ≤ lam₁ := two_le_lam₁_of_two_le_y hD hQS hy
  obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS (by omega) htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS (by omega) hyk htk
  obtain ⟨p₀⟩ := nonempty_points_of_isSPBIBD hD hv_pos
  have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
  obtain ⟨B₀⟩ := hL_ne
  have heccB : eccentLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) = 4 := by
    rw [hbip.symm.eccentLeft_eq ⟨B₀, rfl⟩, (hB_params B₀).1]
  have heccP : eccentRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) = 4 := by
    rw [hbip.symm.eccentRight_eq ⟨p₀, rfl⟩, (hp_params p₀).1]
  have hc'2 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = y := by
    rw [hbip.symm.cLeft_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hc2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = lam₁ := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.1
  have hb2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 2 = r - lam₁ := by
    rw [hbip.symm.bRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.2.1
  have hc3 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = t := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.1
  have hb3 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = k - t := by
    rw [hbip.symm.bRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.2.2.1
  have hc4 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 4 = r := by
    rw [hbip.symm.cRight_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.1
  have hp23 : (y : ℤ) * (pTwoI (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 : ℤ) =
      ((k : ℤ) - t) * ((r : ℤ) - 1) + (t : ℤ) * ((r : ℤ) - lam₁ - 1) := by
    have hmul := hbip.symm.cLeft_two_mul_pTwoI (by omega) (i := 3) (by omega) (by omega)
    simp only [show ¬ Even 3 by decide, ↓reduceIte, hc'2, hb3, hc4, hc3, hb2] at hmul
    zify [show t ≤ k by omega, show 1 ≤ r by omega, show lam₁ ≤ r by omega,
      show 1 ≤ r - lam₁ by omega] at hmul
    linarith
  have hd3_def : deltaScalar (Configuration.leviGraph P L)
      (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 =
      ((r : ℤ) - lam₁ - 1) * ((r : ℤ) - 1) -
        (pTwoI (Configuration.leviGraph P L)
          (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 : ℤ) *
          ((lam₁ : ℤ) - 1) := by
    simp only [deltaScalar_def, show ¬ Even 3 by decide, ↓reduceIte, hb2, hc4, hc2]
    zify [show lam₁ ≤ r by omega, show 1 ≤ r - lam₁ by omega, show 1 ≤ r by omega,
      show 1 ≤ lam₁ by omega]
  have hy_ne : (y : ℤ) ≠ 0 := by omega
  have hlam1_q : (lam₁ : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ lam₁ := Nat.ofNat_le_cast.mpr hlam2
    linarith
  have hlam1_sub_q : ((lam₁ : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ lam₁ := Nat.ofNat_le_cast.mpr hlam2
    linarith
  have hdelta3_iff :
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = 0 ↔
      (t : ℚ) = ((r - 1 : ℚ) * (k * (lam₁ - 1) - y * (r - lam₁ - 1))) / (lam₁ * (lam₁ - 1)) := by
    have hden : (lam₁ : ℚ) * ((lam₁ : ℚ) - 1) ≠ 0 := mul_ne_zero hlam1_q hlam1_sub_q
    constructor
    · intro hd3
      have hmul0 : (y : ℤ) * deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = 0 := by
        rw [hd3, mul_zero]
      rw [hd3_def] at hmul0
      have hint : (t : ℤ) * (lam₁ : ℤ) * ((lam₁ : ℤ) - 1) =
          ((r : ℤ) - 1) * ((k : ℤ) * ((lam₁ : ℤ) - 1) - (y : ℤ) * ((r : ℤ) - lam₁ - 1)) := by
        linear_combination hmul0 + ((lam₁ : ℤ) - 1) * hp23
      have hq : (t : ℚ) * (lam₁ : ℚ) * ((lam₁ : ℚ) - 1) =
          ((r : ℚ) - 1) * ((k : ℚ) * ((lam₁ : ℚ) - 1) - (y : ℚ) * ((r : ℚ) - lam₁ - 1)) := by
        exact_mod_cast hint
      exact (eq_div_iff hden).mpr (by linear_combination hq)
    · intro hteq
      have hq : (t : ℚ) * (lam₁ : ℚ) * ((lam₁ : ℚ) - 1) =
          ((r : ℚ) - 1) * ((k : ℚ) * ((lam₁ : ℚ) - 1) - (y : ℚ) * ((r : ℚ) - lam₁ - 1)) := by
        have hmul := (eq_div_iff hden).mp hteq
        linear_combination hmul
      have hint : (t : ℤ) * (lam₁ : ℤ) * ((lam₁ : ℤ) - 1) =
          ((r : ℤ) - 1) * ((k : ℤ) * ((lam₁ : ℤ) - 1) - (y : ℤ) * ((r : ℤ) - lam₁ - 1)) := by
        exact_mod_cast hq
      have hmul0 : (y : ℤ) * deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = 0 := by
        rw [hd3_def]
        linear_combination hint - ((lam₁ : ℤ) - 1) * hp23
      exact (mul_eq_zero.mp hmul0).resolve_left hy_ne
  have h2_iff :
      IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) ↔
      IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) ∧
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inr : L → P ⊕ L)) (Set.range (Sum.inl : P → P ⊕ L)) 3 = 0 := by
    rw [hbip.symm.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega),
      hbip.symm.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccB, heccP]
    constructor
    · intro hall
      refine ⟨fun i hi1 hi2 ↦ hall i hi1 (by omega), hall 3 (by omega) (by omega)⟩
    · rintro ⟨halm, hd3⟩ i hi1 hi2
      have hi_cases : i = 2 ∨ i = 3 := by omega
      rcases hi_cases with rfl | rfl
      · exact halm 2 le_rfl (by omega)
      · exact hd3
  rw [h2_iff, prop_k30_almostTwoYHomogeneous_iff hD hQS hy hyk htk, hdelta3_iff]

end BlockHomogeneity

end Papers.arxiv_2308_09011
