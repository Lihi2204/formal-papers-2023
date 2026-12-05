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

public import Papers.arxiv_2308_09011.IncidenceGraph
public import Papers.arxiv_2308_09011.TwoYHomogeneousCriteria
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `(Almost) 2`-`P`-Homogeneous and `(Almost) 2`-`B`-Homogeneous Criteria

This module formalizes Section 3.1 and Section 3.2 of Fernández, Maksimović, and Rukavina
(`arXiv:2308.09011`), characterizing when the incidence graph `Configuration.leviGraph P L` of a
quasi-symmetric `(v, b, r, k, λ₁, 0)` SPBIBD of type `(k - 1, t)` with intersection numbers
`x = 0` and `y > 0` is `(almost) 2`-`P`-homogeneous or `(almost) 2`-`B`-homogeneous:

1. **Subdivision graphs and `k = 2` / `r = 2` (`Propositions \ref{k2}` and `\ref{r2}`)**:
   `completeBipartiteGraph`, `subdivisionGraph`, characterization of `k = 2` (resp. `r = 2`) by
   isomorphism to the subdivision graph of $K_{r,r}$ (resp. $K_{k,k}$ with $b = 2k$), and
   `2`-`P`-homogeneity (resp. `2`-`B`-homogeneity).
2. **`y = 1` with `k ≥ 3` or `r ≥ 3` (`Propositions \ref{P1}` and `\ref{B1}`)**:
   almost `2`-`P`-homogeneity (resp. almost `2`-`B`-homogeneity) holds if and only if
   $\mathcal{D}$ is a generalized quadrangle, and `2`-`P`-homogeneity (resp. `2`-`B`-homogeneity)
   never holds.
3. **`y > 1` parameter equations (`Propositions \ref{k3}`, `\ref{k4}`, `\ref{k30}`, `\ref{k40}`)**:
   necessary and sufficient rational/integer parameter relations for almost `2`-`P`-homogeneity,
   `2`-`P`-homogeneity, almost `2`-`B`-homogeneity, and `2`-`B`-homogeneity.

All declarations live inside `namespace Papers.arxiv_2308_09011`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section SubdivisionGraph

/-- Complete bipartite graph $K_{m,n}$ on `Fin m ⊕ Fin n`. -/
def completeBipartiteGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[scoped simp]
lemma completeBipartiteGraph_adj_inl_inl (m n : ℕ) (i j : Fin m) :
    ¬ (completeBipartiteGraph m n).Adj (Sum.inl i) (Sum.inl j) := id

@[scoped simp]
lemma completeBipartiteGraph_adj_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    (completeBipartiteGraph m n).Adj (Sum.inl i) (Sum.inr j) := trivial

@[scoped simp]
lemma completeBipartiteGraph_adj_inr_inl (m n : ℕ) (i : Fin n) (j : Fin m) :
    (completeBipartiteGraph m n).Adj (Sum.inr i) (Sum.inl j) := trivial

@[scoped simp]
lemma completeBipartiteGraph_adj_inr_inr (m n : ℕ) (i j : Fin n) :
    ¬ (completeBipartiteGraph m n).Adj (Sum.inr i) (Sum.inr j) := id

/-- The subdivision graph $S(G)$ of a simple graph $G$ on vertex type $V$, with vertex set
`V ⊕ G.edgeSet` where each original vertex `v : V` is adjacent to each incident edge `e : G.edgeSet`
(`v ∈ e.1`). -/
def subdivisionGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

@[scoped simp]
lemma subdivisionGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (subdivisionGraph G).Adj (Sum.inl u) (Sum.inl v) := id

@[scoped simp]
lemma subdivisionGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (subdivisionGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ e.1 := Iff.rfl

@[scoped simp]
lemma subdivisionGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (subdivisionGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ e.1 := Iff.rfl

@[scoped simp]
lemma subdivisionGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    ¬ (subdivisionGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) := id

lemma subdivisionGraph_isBipartitePartition {V : Type*} (G : SimpleGraph V)
    (hV : Nonempty V) (hE : G.edgeSet.Nonempty) :
    IsBipartitePartition (subdivisionGraph G)
      (Set.range (Sum.inl : V → V ⊕ G.edgeSet))
      (Set.range (Sum.inr : G.edgeSet → V ⊕ G.edgeSet)) := by
  refine ⟨⟨Set.disjoint_left.mpr fun _ ⟨v, hv⟩ ⟨e, he⟩ ↦ Sum.inl_ne_inr (hv.trans he.symm), ?_⟩,
    ?_, ?_, ?_⟩
  · intro u v hadj
    cases u <;> cases v <;> simp at hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · ext u
    cases u <;> simp
  · obtain ⟨v⟩ := hV
    exact ⟨Sum.inl v, ⟨v, rfl⟩⟩
  · obtain ⟨e, he⟩ := hE
    exact ⟨Sum.inr ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩⟩

private lemma iso_isBipartitePartition {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Y Y' : Set V} (h : IsBipartitePartition G Y Y') :
    IsBipartitePartition H (e '' Y) (e '' Y') := by
  refine ⟨⟨Set.disjoint_image_of_injective e.injective h.1.1, ?_⟩, ?_,
      h.2.2.1.image e, h.2.2.2.image e⟩
  · intro u v hadj
    have hadj' : G.Adj (e.symm u) (e.symm v) := by simpa using e.symm.map_rel_iff.mpr hadj
    rcases h.1.2 hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩, ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
    · exact Or.inr ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩, ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
  · ext w
    simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    rcases Set.eq_univ_iff_forall.mp h.2.1 (e.symm w) with hY | hY'
    · exact Or.inl ⟨e.symm w, hY, e.apply_symm_apply w⟩
    · exact Or.inr ⟨e.symm w, hY', e.apply_symm_apply w⟩

/-- Transport `IsAlmostTwoYHomogeneous` along a graph isomorphism `e : G ≃g H`. -/
lemma Iso.isAlmostTwoYHomogeneous {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Y Y' : Set V}
    (hecc_const : ∀ ⦃x₁ x₂ : V⦄, x₁ ∈ Y → x₂ ∈ Y → eccentVal G x₁ = eccentVal G x₂)
    (h : IsAlmostTwoYHomogeneous G Y Y') :
    IsAlmostTwoYHomogeneous H (e '' Y) (e '' Y') := by
  refine ⟨iso_isBipartitePartition e h.1, ?_⟩
  intro i hi1 hi2
  obtain ⟨x₀, hx₀Y⟩ := h.1.2.2.1
  have hecc : eccentLeft H (e '' Y) (e '' Y') = eccentLeft G Y Y' := by
    rw [eccentLeft_def, eccentLeft_def]
    split_ifs with h1 h2 h2
    · obtain ⟨x₁, hx₁Y, hxeq⟩ := h1.choose_spec
      rw [← hxeq, Iso.eccentVal_eq e x₁, hecc_const hx₁Y h2.choose_spec]
    · exact absurd hx₀Y (Set.notMem_subset (fun _ hy ↦ hy) (fun hmem ↦ h2 ⟨x₀, hmem⟩))
    · exact absurd ⟨e x₀, ⟨x₀, hx₀Y, rfl⟩⟩ h1
    · rfl
  rw [hecc] at hi2
  obtain ⟨α, hα⟩ := h.2 i hi1 hi2
  refine ⟨α, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ y hy z hz
  have hy' : e.symm y ∈ G.distSphere x 2 := by
    rw [← Iso.image_distSphere e x 2] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    simpa using hy₀
  have hz' : e.symm z ∈ G.distSphere x i ∩ G.distSphere (e.symm y) i := by
    refine ⟨?_, ?_⟩
    · have hz1 := hz.1
      rw [← Iso.image_distSphere e x i] at hz1
      obtain ⟨z₀, hz₀, rfl⟩ := hz1
      simpa using hz₀
    · have hz2 := hz.2
      have hys : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [hys, ← Iso.image_distSphere e (e.symm y) i] at hz2
      obtain ⟨z₀, hz₀, rfl⟩ := hz2
      simpa using hz₀
  have hset : H.distSphere (e x) 1 ∩ H.distSphere y 1 ∩ H.distSphere z (i - 1) =
      e '' (G.distSphere x 1 ∩ G.distSphere (e.symm y) 1 ∩ G.distSphere (e.symm z) (i - 1)) := by
    have hs1 : H.distSphere (e x) 1 = e '' G.distSphere x 1 := (Iso.image_distSphere e x 1).symm
    have hs2 : H.distSphere y 1 = e '' G.distSphere (e.symm y) 1 := by
      have h := Iso.image_distSphere e (e.symm y) 1
      rw [e.apply_symm_apply] at h
      exact h.symm
    have hs3 : H.distSphere z (i - 1) = e '' G.distSphere (e.symm z) (i - 1) := by
      have h := Iso.image_distSphere e (e.symm z) (i - 1)
      rw [e.apply_symm_apply] at h
      exact h.symm
    rw [hs1, hs2, hs3, ← Set.image_inter e.injective, ← Set.image_inter e.injective]
  rw [hset, Set.ncard_image_of_injective _ e.injective]
  exact hα x hx (e.symm y) hy' (e.symm z) hz'

/-- Transport `IsTwoYHomogeneous` along a graph isomorphism `e : G ≃g H`. -/
lemma Iso.isTwoYHomogeneous {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Y Y' : Set V}
    (hecc_const : ∀ ⦃x₁ x₂ : V⦄, x₁ ∈ Y → x₂ ∈ Y → eccentVal G x₁ = eccentVal G x₂)
    (h : IsTwoYHomogeneous G Y Y') :
    IsTwoYHomogeneous H (e '' Y) (e '' Y') := by
  refine ⟨iso_isBipartitePartition e h.1, ?_⟩
  intro i hi1 hi2
  obtain ⟨x₀, hx₀Y⟩ := h.1.2.2.1
  have hecc : eccentLeft H (e '' Y) (e '' Y') = eccentLeft G Y Y' := by
    rw [eccentLeft_def, eccentLeft_def]
    split_ifs with h1 h2 h2
    · obtain ⟨x₁, hx₁Y, hxeq⟩ := h1.choose_spec
      rw [← hxeq, Iso.eccentVal_eq e x₁, hecc_const hx₁Y h2.choose_spec]
    · exact absurd hx₀Y (Set.notMem_subset (fun _ hy ↦ hy) (fun hmem ↦ h2 ⟨x₀, hmem⟩))
    · exact absurd ⟨e x₀, ⟨x₀, hx₀Y, rfl⟩⟩ h1
    · rfl
  rw [hecc] at hi2
  obtain ⟨α, hα⟩ := h.2 i hi1 hi2
  refine ⟨α, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ y hy z hz
  have hy' : e.symm y ∈ G.distSphere x 2 := by
    rw [← Iso.image_distSphere e x 2] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    simpa using hy₀
  have hz' : e.symm z ∈ G.distSphere x i ∩ G.distSphere (e.symm y) i := by
    refine ⟨?_, ?_⟩
    · have hz1 := hz.1
      rw [← Iso.image_distSphere e x i] at hz1
      obtain ⟨z₀, hz₀, rfl⟩ := hz1
      simpa using hz₀
    · have hz2 := hz.2
      have hys : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [hys, ← Iso.image_distSphere e (e.symm y) i] at hz2
      obtain ⟨z₀, hz₀, rfl⟩ := hz2
      simpa using hz₀
  have hset : H.distSphere (e x) 1 ∩ H.distSphere y 1 ∩ H.distSphere z (i - 1) =
      e '' (G.distSphere x 1 ∩ G.distSphere (e.symm y) 1 ∩ G.distSphere (e.symm z) (i - 1)) := by
    have hs1 : H.distSphere (e x) 1 = e '' G.distSphere x 1 := (Iso.image_distSphere e x 1).symm
    have hs2 : H.distSphere y 1 = e '' G.distSphere (e.symm y) 1 := by
      have h := Iso.image_distSphere e (e.symm y) 1
      rw [e.apply_symm_apply] at h
      exact h.symm
    have hs3 : H.distSphere z (i - 1) = e '' G.distSphere (e.symm z) (i - 1) := by
      have h := Iso.image_distSphere e (e.symm z) (i - 1)
      rw [e.apply_symm_apply] at h
      exact h.symm
    rw [hs1, hs2, hs3, ← Set.image_inter e.injective, ← Set.image_inter e.injective]
  rw [hset, Set.ncard_image_of_injective _ e.injective]
  exact hα x hx (e.symm y) hy' (e.symm z) hz'

end SubdivisionGraph

section PointHomogeneity

variable {P L : Type*} [Membership P L]

private lemma nonempty_lines_of_isSPBIBD [Finite L]
    {v b r k lam₁ s t : ℕ} (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hb : 0 < b) :
    Nonempty L := by
  have := Fintype.ofFinite L
  exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, hD.card_lines]; exact hb)

private lemma leviGraph_eccent_four_of_spbibd [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) (p₀ : P) (B₀ : L) :
    eccentLeft (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 ∧
      eccentRight (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS hy hyk htk
  exact ⟨by rw [hbip.eccentLeft_eq ⟨p₀, rfl⟩, (hp_params p₀).1],
    by rw [hbip.eccentRight_eq ⟨B₀, rfl⟩, (hB_params B₀).1]⟩

/-- **Proposition `\ref{k2}` (homogeneity part)**: When `k = 2` and `y = 1`, the incidence graph
`Configuration.leviGraph P L` is `2`-`P`-homogeneous. -/
theorem prop_k2_isTwoYHomogeneous [Finite P] [Finite L]
    {v b r lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r 2 lam₁ 0 (2 - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (htk : t ≠ 2) :
    IsTwoYHomogeneous (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hcases := cases_spbibd hD hQS Nat.one_pos (by decide) htk
  have ht1 : t = 1 := by omega
  have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS (by decide) htk
  obtain ⟨_, _, hr_pos, _, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS Nat.one_pos (by decide) htk
  obtain ⟨_, _, _, _, hrb, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]
    exact (quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk).2.1)
  obtain ⟨p₀⟩ := hP_ne
  obtain ⟨B₀⟩ := nonempty_lines_of_isSPBIBD hD (by omega)
  obtain ⟨heccL, heccR⟩ :=
    leviGraph_eccent_four_of_spbibd hD hQS Nat.one_pos (by decide) htk p₀ B₀
  rw [hbip.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega)]
  intro i hi1 hi2
  rw [heccL, heccR] at hi2
  have hb1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 1 = 1 := by
    rw [hbip.bLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.1
  have hb'2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 1 := by
    rw [hbip.bRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.2.1
  have hc'2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 1 := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hi_le : i ≤ 3 := by omega
  interval_cases i
  · simp [deltaScalar_def, hb1, hc'2]
  · have hnot : ¬ Even 3 := by decide
    simp [deltaScalar_def, hnot, hb'2, hc'2]

/-- **Proposition `\ref{k2}` (structural characterization)**: For a quasi-symmetric
`(v, b, r, k, lam₁, 0)` SPBIBD of type `(k - 1, t)` with `x = 0` and `y = 1` (`1 < k`, `t ≠ k`),
`k = 2` holds if and only if `Configuration.leviGraph P L` is isomorphic (preserving the point
partition) to `subdivisionGraph (completeBipartiteGraph (Fin r) (Fin r))` with `2 ≤ r`.
In this case `Configuration.leviGraph P L` is `2`-`P`-homogeneous. -/
theorem prop_k2_iff_subdivisionGraph_krr [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hyk : 1 < k) (htk : t ≠ k) :
    (k = 2 ↔ 2 ≤ r ∧ ∃ e : Configuration.leviGraph P L ≃g
        subdivisionGraph (completeBipartiteGraph r r),
        e '' Set.range (Sum.inl : P → P ⊕ L) =
          Set.range (Sum.inl : (Fin r ⊕ Fin r) →
            (Fin r ⊕ Fin r) ⊕ (completeBipartiteGraph r r).edgeSet)) ∧
      (k = 2 → IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L))) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  refine ⟨?_, fun hk2 ↦ ?_⟩
  · constructor
    · intro hk2
      subst hk2
      have hcases := cases_spbibd hD hQS Nat.one_pos hyk htk
      have ht1 : t = 1 := by omega
      have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS hyk htk
      obtain ⟨_, hv_pos, hr_pos, hb_ge2, hrb, _⟩ :=
        quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
      have hr2 : 2 ≤ r := by
        by_contra hr_lt2
        have hr1 : r = 1 := by omega
        have htr := t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS hyk htk
        omega
      have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
        rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
      obtain ⟨p₀⟩ := hP_ne
      let W : Finset P := Finset.univ.filter fun q ↦
        q ≠ p₀ ∧ Configuration.pairLineCount L p₀ q = 1
      let U : Finset P := Finset.univ.filter fun q ↦
        q = p₀ ∨ Configuration.pairLineCount L p₀ q = 0
      have hdisj_UW : Disjoint U W := by
        rw [Finset.disjoint_left]
        intro q hqU hqW
        simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hqU hqW
        rcases hqU with rfl | h0
        · exact hqW.1 rfl
        · omega
      have hunion_UW : U ∪ W = Finset.univ := by
        ext q
        simp only [U, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hqp : q = p₀
        · exact Or.inl (Or.inl hqp)
        · rcases hD.pair_count_mem (Ne.symm hqp) with h1 | h0
          · rw [hlam1] at h1; exact Or.inr ⟨hqp, h1⟩
          · exact Or.inl (Or.inr h0)
      have hW_card : W.card = r := by
        let Lp₀ : Finset L := Finset.univ.filter (p₀ ∈ ·)
        have hLp₀_card : Lp₀.card = r := by
          rw [← hD.isTactical.lineCount_eq p₀, Configuration.lineCount, Nat.card_eq_fintype_card]
          refine Finset.card_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_
          rintro ⟨B, hpB⟩ _
          exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩, rfl⟩
        have hex_other : ∀ B ∈ Lp₀, ∃ q ∈ W, q ∈ B := by
          intro B hB
          have hp₀B : p₀ ∈ B := (Finset.mem_filter.mp hB).2
          have hB2 : 2 ≤ ({q : P | q ∈ B}.toFinset).card := by
            rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B]
          obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hB2
          rw [Set.mem_toFinset] at hq₁ hq₂
          have hexq : ∃ q : P, q ∈ B ∧ q ≠ p₀ := by
            by_cases h1 : q₁ = p₀
            · exact ⟨q₂, hq₂, fun h ↦ hq12 (h1.trans h.symm)⟩
            · exact ⟨q₁, hq₁, h1⟩
          obtain ⟨q, hqB, hqp⟩ := hexq
          have hplc : Configuration.pairLineCount L p₀ q = 1 := by
            rw [← hlam1]
            exact (hD.pairLineCount_eq_lam₁_iff (by omega) hqp.symm).mpr ⟨B, hp₀B, hqB⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, hplc⟩, hqB⟩
        rw [← hLp₀_card, eq_comm]
        refine Finset.card_bij
          (fun B hB ↦ (hex_other B hB).choose)
          (fun B hB ↦ (hex_other B hB).choose_spec.1)
          (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
          (fun q hqW ↦ ?_)
        · have hq1 := (hex_other B₁ hB₁).choose_spec
          have hq2 := (hex_other B₂ hB₂).choose_spec
          have hqp : (hex_other B₁ hB₁).choose ≠ p₀ := (Finset.mem_filter.mp hq1.1).2.1
          have hplc : Configuration.pairLineCount L p₀ (hex_other B₁ hB₁).choose = 1 :=
            (Finset.mem_filter.mp hq1.1).2.2
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
          have hsub : Subsingleton {B : L // p₀ ∈ B ∧ (hex_other B₁ hB₁).choose ∈ B} :=
            Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (@Subsingleton.elim _ hsub
            ⟨B₁, (Finset.mem_filter.mp hB₁).2, hq1.2⟩
            ⟨B₂, (Finset.mem_filter.mp hB₂).2, heq ▸ hq2.2⟩)
        · obtain ⟨hqp, hplc⟩ := (Finset.mem_filter.mp hqW).2
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
          obtain ⟨⟨B, ⟨hp₀B, hqB⟩⟩⟩ := Fintype.card_pos_iff.mp (hplc ▸ Nat.one_pos)
          have hBLp₀ : B ∈ Lp₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀B⟩
          refine ⟨B, hBLp₀, ?_⟩
          have hq' := (hex_other B hBLp₀).choose_spec
          have hqp' : (hex_other B hBLp₀).choose ≠ p₀ := (Finset.mem_filter.mp hq'.1).2.1
          by_contra hne
          have hB3 : 3 ≤ ({x : P | x ∈ B}.toFinset).card := by
            have hsub3 : ({p₀, q, (hex_other B hBLp₀).choose} : Finset P) ⊆
                {x : P | x ∈ B}.toFinset := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Set.mem_toFinset]
              rcases hx with rfl | rfl | rfl
              · exact hp₀B
              · exact hqB
              · exact hq'.2
            have hcard3 : ({p₀, q, (hex_other B hBLp₀).choose} : Finset P).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)]
              simp [Ne.symm hqp, Ne.symm hqp']
            exact hcard3 ▸ Finset.card_le_card hsub3
          rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B] at hB3
          omega
      have hblock_split : ∀ B : L, ∃ (u : P) (w : P),
          u ∈ U ∧ w ∈ W ∧ u ∈ B ∧ w ∈ B ∧ ∀ x : P, x ∈ B ↔ x = u ∨ x = w := by
        intro B
        have hB2 : 2 ≤ ({q : P | q ∈ B}.toFinset).card := by
          rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B]
        obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hB2
        rw [Set.mem_toFinset] at hq₁ hq₂
        have hall_two : ∀ x : P, x ∈ B ↔ x = q₁ ∨ x = q₂ := by
          intro x
          refine ⟨fun hxB ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
          by_contra hnot
          push Not at hnot
          have hsub3 : ({x, q₁, q₂} : Finset P) ⊆ {z : P | z ∈ B}.toFinset := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Set.mem_toFinset]
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({x, q₁, q₂} : Finset P).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hq12]
            simp [hnot.1, hnot.2]
          have hle2 := Finset.card_le_card hsub3
          rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B] at hle2
          omega
        by_cases hp₀B : p₀ ∈ B
        · have hp₀U : p₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hex_w : ∃ w : P, w ∈ B ∧ w ≠ p₀ := by
            by_cases h1 : q₁ = p₀
            · exact ⟨q₂, hq₂, fun h ↦ hq12 (h1.trans h.symm)⟩
            · exact ⟨q₁, hq₁, h1⟩
          obtain ⟨w, hwB, hwp₀⟩ := hex_w
          have hplc : Configuration.pairLineCount L p₀ w = 1 := by
            rw [← hlam1]
            exact (hD.pairLineCount_eq_lam₁_iff (by omega) hwp₀.symm).mpr ⟨B, hp₀B, hwB⟩
          have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp₀, hplc⟩
          refine ⟨p₀, w, hp₀U, hwW, hp₀B, hwB, fun x ↦ ?_⟩
          rw [hall_two]
          rcases hall_two p₀ |>.mp hp₀B with rfl | rfl
          · rcases hall_two w |>.mp hwB with rfl | rfl
            · exact absurd rfl hwp₀
            · tauto
          · rcases hall_two w |>.mp hwB with rfl | rfl
            · tauto
            · exact absurd rfl hwp₀
        · have hcnt := hD.nonflag_assoc_count hp₀B
          rw [ht1, hlam1] at hcnt
          have hset_eq : {q : P | q ∈ B ∧ q ≠ p₀ ∧ Configuration.pairLineCount L p₀ q = 1} =
              {q : P | q ∈ B ∧ q ∈ W} := by
            ext q
            simp [W]
          rw [hset_eq] at hcnt
          obtain ⟨w, hwB, hwW⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hcnt ▸ Nat.one_pos)
          have hex_u : ∃ u : P, u ∈ B ∧ u ≠ w := by
            by_cases h1 : q₁ = w
            · exact ⟨q₂, hq₂, fun h ↦ hq12 (h1.trans h.symm)⟩
            · exact ⟨q₁, hq₁, h1⟩
          obtain ⟨u, huB, huw⟩ := hex_u
          have hu_not_W : u ∉ W := by
            intro huW
            have hsub2 : ({u, w} : Finset P) ⊆ {q : P | q ∈ B ∧ q ∈ W}.toFinset := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Set.mem_toFinset]
              rcases hz with rfl | rfl
              · exact ⟨huB, huW⟩
              · exact ⟨hwB, hwW⟩
            have hle1 := Finset.card_le_card hsub2
            rw [← Set.ncard_eq_toFinset_card', hcnt, Finset.card_pair huw] at hle1
            omega
          have huU : u ∈ U := by
            have := Finset.mem_union.mp (hunion_UW ▸ Finset.mem_univ u)
            exact this.resolve_right hu_not_W
          refine ⟨u, w, huU, hwW, huB, hwB, fun x ↦ ?_⟩
          rw [hall_two]
          rcases hall_two u |>.mp huB with rfl | rfl
          · rcases hall_two w |>.mp hwB with rfl | rfl
            · exact absurd rfl huw
            · tauto
          · rcases hall_two w |>.mp hwB with rfl | rfl
            · tauto
            · exact absurd rfl huw
      have h_all_UW : ∀ u ∈ U, ∀ w ∈ W, Configuration.pairLineCount L u w = 1 := by
        intro u hu
        have hsub_u : (Finset.univ.filter fun q ↦
            q ≠ u ∧ Configuration.pairLineCount L u q = 1) ⊆ W := by
          intro q hq
          obtain ⟨hqu, hplc⟩ := (Finset.mem_filter.mp hq).2
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
          obtain ⟨⟨B, huB, hqB⟩⟩ := Fintype.card_pos_iff.mp (hplc ▸ Nat.one_pos)
          obtain ⟨u', w', hu'U, hw'W, hu'B, hw'B, hallB⟩ := hblock_split B
          have hu_not_W : u ∉ W := Finset.disjoint_left.mp hdisj_UW hu
          rcases (hallB u).mp huB with rfl | rfl
          · rcases (hallB q).mp hqB with rfl | rfl
            · exact absurd rfl hqu
            · exact hw'W
          · exact absurd hw'W hu_not_W
        have heq_u : (Finset.univ.filter fun q ↦
            q ≠ u ∧ Configuration.pairLineCount L u q = 1) = W := by
          refine Finset.eq_of_subset_of_card_le hsub_u ?_
          let Lp : Finset L := Finset.univ.filter (u ∈ ·)
          have hLp : Lp.card = r := by
            rw [← hD.isTactical.lineCount_eq u, Configuration.lineCount,
              Nat.card_eq_fintype_card]
            refine Finset.card_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_
            rintro ⟨B, huB⟩ _
            exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, rfl⟩
          have hex_o : ∀ B ∈ Lp, ∃ q : P, q ≠ u ∧ Configuration.pairLineCount L u q = 1 ∧
              q ∈ B := by
            intro B hB
            have huB : u ∈ B := (Finset.mem_filter.mp hB).2
            have hB2 : 2 ≤ ({q : P | q ∈ B}.toFinset).card := by
              rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B]
            obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hB2
            rw [Set.mem_toFinset] at hq₁ hq₂
            have hexq : ∃ q : P, q ∈ B ∧ q ≠ u := by
              by_cases h1 : q₁ = u
              · exact ⟨q₂, hq₂, fun h ↦ hq12 (h1.trans h.symm)⟩
              · exact ⟨q₁, hq₁, h1⟩
            obtain ⟨q, hqB, hqu⟩ := hexq
            have hplc : Configuration.pairLineCount L u q = 1 := by
              rw [← hlam1]
              exact (hD.pairLineCount_eq_lam₁_iff (by omega) hqu.symm).mpr ⟨B, huB, hqB⟩
            exact ⟨q, hqu, hplc, hqB⟩
          have hcard_f : (Finset.univ.filter fun q ↦
              q ≠ u ∧ Configuration.pairLineCount L u q = 1).card = r := by
            rw [← hLp, eq_comm]
            refine Finset.card_bij (fun B hB ↦ (hex_o B hB).choose)
              (fun B hB ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (hex_o B hB).choose_spec.1,
                  (hex_o B hB).choose_spec.2.1⟩)
              (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
              (fun q hq ↦ ?_)
            · have hq1 := (hex_o B₁ hB₁).choose_spec
              have hq2 := (hex_o B₂ hB₂).choose_spec
              have hplc := hq1.2.1
              rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
              have hsub : Subsingleton {B : L // u ∈ B ∧ (hex_o B₁ hB₁).choose ∈ B} :=
                Fintype.card_le_one_iff_subsingleton.mp (by omega)
              exact congrArg Subtype.val (@Subsingleton.elim _ hsub
                ⟨B₁, (Finset.mem_filter.mp hB₁).2, hq1.2.2⟩
                ⟨B₂, (Finset.mem_filter.mp hB₂).2, heq ▸ hq2.2.2⟩)
            · obtain ⟨hqu, hplc⟩ := (Finset.mem_filter.mp hq).2
              rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
              obtain ⟨⟨B, ⟨huB, hqB⟩⟩⟩ := Fintype.card_pos_iff.mp (hplc ▸ Nat.one_pos)
              have hBLp : B ∈ Lp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩
              refine ⟨B, hBLp, ?_⟩
              have hq' := (hex_o B hBLp).choose_spec
              by_contra hne
              have hB3 : 3 ≤ ({x : P | x ∈ B}.toFinset).card := by
                have hsub3 : ({u, q, (hex_o B hBLp).choose} : Finset P) ⊆
                    {x : P | x ∈ B}.toFinset := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rw [Set.mem_toFinset]
                  rcases hx with rfl | rfl | rfl
                  · exact huB
                  · exact hqB
                  · exact hq'.2.2
                have hcard3 : ({u, q, (hex_o B hBLp).choose} : Finset P).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)]
                  simp [Ne.symm hqu, Ne.symm hq'.1]
                exact hcard3 ▸ Finset.card_le_card hsub3
              rw [← Set.ncard_eq_toFinset_card', hD.toIsOneDesign.ncard_pointsOn B] at hB3
              omega
          omega
        intro w hwW
        have hw_in : w ∈ Finset.univ.filter fun q ↦
            q ≠ u ∧ Configuration.pairLineCount L u q = 1 := heq_u ▸ hwW
        exact (Finset.mem_filter.mp hw_in).2.2
      let blockEndpoints : L → U × W := fun B ↦
        ⟨⟨(hblock_split B).choose, (hblock_split B).choose_spec.choose_spec.1⟩,
         ⟨(hblock_split B).choose_spec.choose,
          (hblock_split B).choose_spec.choose_spec.2.1⟩⟩
      have hbij_L : Function.Bijective blockEndpoints := by
        constructor
        · intro B₁ B₂ heq
          have hu1B1 : (blockEndpoints B₁).1.1 ∈ B₁ :=
            (hblock_split B₁).choose_spec.choose_spec.2.2.1
          have hw1B1 : (blockEndpoints B₁).2.1 ∈ B₁ :=
            (hblock_split B₁).choose_spec.choose_spec.2.2.2.1
          have hu2B2 : (blockEndpoints B₂).1.1 ∈ B₂ :=
            (hblock_split B₂).choose_spec.choose_spec.2.2.1
          have hw2B2 : (blockEndpoints B₂).2.1 ∈ B₂ :=
            (hblock_split B₂).choose_spec.choose_spec.2.2.2.1
          have hu_eq : (blockEndpoints B₁).1 = (blockEndpoints B₂).1 := congrArg Prod.fst heq
          have hw_eq : (blockEndpoints B₁).2 = (blockEndpoints B₂).2 := congrArg Prod.snd heq
          have hplc := h_all_UW (blockEndpoints B₁).1.1 (blockEndpoints B₁).1.2
            (blockEndpoints B₁).2.1 (blockEndpoints B₁).2.2
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
          have hsub : Subsingleton {B : L //
              (blockEndpoints B₁).1.1 ∈ B ∧ (blockEndpoints B₁).2.1 ∈ B} :=
            Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (@Subsingleton.elim _ hsub
            ⟨B₁, hu1B1, hw1B1⟩
            ⟨B₂, hu_eq ▸ hu2B2, hw_eq ▸ hw2B2⟩)
        · rintro ⟨⟨u, huU⟩, ⟨w, hwW⟩⟩
          have hplc := h_all_UW u huU w hwW
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
          obtain ⟨⟨B, ⟨huB, hwB⟩⟩⟩ := Fintype.card_pos_iff.mp (hplc ▸ Nat.one_pos)
          refine ⟨B, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
          · have hu'U := (hblock_split B).choose_spec.choose_spec.1
            have hw'W := (hblock_split B).choose_spec.choose_spec.2.1
            have hallB := (hblock_split B).choose_spec.choose_spec.2.2.2.2
            rcases (hallB u).mp huB with h1 | h2
            · exact h1.symm
            · exact absurd (h2 ▸ hw'W) (Finset.disjoint_left.mp hdisj_UW huU)
          · have hu'U := (hblock_split B).choose_spec.choose_spec.1
            have hw'W := (hblock_split B).choose_spec.choose_spec.2.1
            have hallB := (hblock_split B).choose_spec.choose_spec.2.2.2.2
            rcases (hallB w).mp hwB with h1 | h2
            · exact absurd (h1 ▸ hu'U) (Finset.disjoint_right.mp hdisj_UW hwW)
            · exact h2.symm
      have hU_card : U.card = r := by
        have hsum : U.card + W.card = Fintype.card P := by
          rw [← Finset.card_union_of_disjoint hdisj_UW, hunion_UW, Finset.card_univ]
        have hv_nat : Fintype.card P = v := by rw [← Nat.card_eq_fintype_card, hD.card_points]
        have hb_nat : Fintype.card L = b := by rw [← Nat.card_eq_fintype_card, hD.card_lines]
        have hcard_equiv := Fintype.card_of_bijective hbij_L
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hW_card, hb_nat] at hcard_equiv
        have hmul := hD.toIsOneDesign.card_points_mul_eq
        rw [hcard_equiv] at hmul
        have hmul_eq : v * r = (2 * U.card) * r := by linarith
        have hv_twoU : v = 2 * U.card := Nat.eq_of_mul_eq_mul_right hr_pos hmul_eq
        omega
      let eU : U ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hU_card)
      let eW : W ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hW_card)
      let eP : P ≃ Fin r ⊕ Fin r :=
        { toFun := fun p ↦ if hp : p ∈ U then Sum.inl (eU ⟨p, hp⟩) else
            Sum.inr (eW ⟨p, (Finset.mem_union.mp (hunion_UW ▸ Finset.mem_univ p)).resolve_left hp⟩)
          invFun := fun s ↦ match s with
            | Sum.inl i => (eU.symm i).1
            | Sum.inr j => (eW.symm j).1
          left_inv := fun p ↦ by
            dsimp only
            split_ifs with hp <;> simp
          right_inv := fun s ↦ by
            cases s with
            | inl i =>
              have hmem : (eU.symm i).1 ∈ U := (eU.symm i).2
              simp [hmem]
            | inr j =>
              have hmem : (eW.symm j).1 ∈ W := (eW.symm j).2
              have hnotU : (eW.symm j).1 ∉ U := Finset.disjoint_right.mp hdisj_UW hmem
              simp [hnotU] }
      let eL_prod : L ≃ Fin r × Fin r :=
        (Equiv.ofBijective blockEndpoints hbij_L).trans (eU.prodCongr eW)
      let d0 : Fin r := ⟨0, by omega⟩
      let pairOfSym2 : Sym2 (Fin r ⊕ Fin r) → Fin r × Fin r :=
        Sym2.lift ⟨fun a b ↦ match a, b with
          | Sum.inl i, Sum.inr j => (i, j)
          | Sum.inr j, Sum.inl i => (i, j)
          | _, _ => (d0, d0),
          by intro a b; cases a <;> cases b <;> rfl⟩
      let eEdge : (Fin r × Fin r) ≃ (completeBipartiteGraph r r).edgeSet :=
        { toFun := fun ij ↦
            ⟨s(Sum.inl ij.1, Sum.inr ij.2),
              by simp [SimpleGraph.mem_edgeSet, completeBipartiteGraph]⟩
          invFun := fun e ↦ pairOfSym2 e.1
          left_inv := fun ⟨i, j⟩ ↦ rfl
          right_inv := fun ⟨s, hs⟩ ↦ by
            induction s using Sym2.ind with
            | _ a b =>
              cases a with
              | inl i =>
                cases b with
                | inl _ => exact False.elim hs
                | inr j => rfl
              | inr j =>
                cases b with
                | inl i =>
                  apply Subtype.ext
                  change s(Sum.inl i, Sum.inr j) = s(Sum.inr j, Sum.inl i)
                  exact Sym2.eq_swap
                | inr _ => exact False.elim hs }
      let eL : L ≃ (completeBipartiteGraph r r).edgeSet := eL_prod.trans eEdge
      refine ⟨hr2,
        { toEquiv := eP.sumCongr eL
          map_rel_iff' := fun {a b} ↦ ?_ }, ?_⟩
      · cases a with
        | inl p₁ =>
          cases b with
          | inl p₂ => simp [Configuration.not_leviGraph_adj_inl_inl]
          | inr B =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              subdivisionGraph_adj_inl_inr, Configuration.leviGraph_adj_inl_inr]
            simp only [eL, Equiv.trans_apply, eEdge, Equiv.coe_fn_mk, eL_prod, Sym2.mem_iff, eP]
            have hallB := (hblock_split B).choose_spec.choose_spec.2.2.2.2 p₁
            have huU := (hblock_split B).choose_spec.choose_spec.1
            have hwW := (hblock_split B).choose_spec.choose_spec.2.1
            rw [hallB]
            split_ifs with hp₁U
            · constructor
              · rintro (h1 | h2)
                · injection h1 with h1'
                  exact Or.inl (congrArg Subtype.val (eU.injective h1'))
                · exact False.elim h2
              · rintro (rfl | rfl)
                · exact Or.inl (congrArg Sum.inl (eU.apply_eq_iff_eq.mpr rfl))
                · exact absurd hwW (Finset.disjoint_left.mp hdisj_UW hp₁U)
            · constructor
              · rintro (h1 | h2)
                · exact False.elim h1
                · injection h2 with h2'
                  exact Or.inr (congrArg Subtype.val (eW.injective h2'))
              · rintro (rfl | rfl)
                · exact absurd huU hp₁U
                · exact Or.inr (congrArg Sum.inr (eW.apply_eq_iff_eq.mpr rfl))
        | inr B =>
          cases b with
          | inl p₂ =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              subdivisionGraph_adj_inr_inl, Configuration.leviGraph_adj_inr_inl]
            simp only [eL, Equiv.trans_apply, eEdge, Equiv.coe_fn_mk, eL_prod, Sym2.mem_iff, eP]
            have hallB := (hblock_split B).choose_spec.choose_spec.2.2.2.2 p₂
            have huU := (hblock_split B).choose_spec.choose_spec.1
            have hwW := (hblock_split B).choose_spec.choose_spec.2.1
            rw [hallB]
            split_ifs with hp₂U
            · constructor
              · rintro (h1 | h2)
                · injection h1 with h1'
                  exact Or.inl (congrArg Subtype.val (eU.injective h1'))
                · exact False.elim h2
              · rintro (rfl | rfl)
                · exact Or.inl (congrArg Sum.inl (eU.apply_eq_iff_eq.mpr rfl))
                · exact absurd hwW (Finset.disjoint_left.mp hdisj_UW hp₂U)
            · constructor
              · rintro (h1 | h2)
                · exact False.elim h1
                · injection h2 with h2'
                  exact Or.inr (congrArg Subtype.val (eW.injective h2'))
              · rintro (rfl | rfl)
                · exact absurd huU hp₂U
                · exact Or.inr (congrArg Sum.inr (eW.apply_eq_iff_eq.mpr rfl))
          | inr B₂ => simp [Configuration.not_leviGraph_adj_inr_inr]
      · ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact ⟨eP p, rfl⟩
        · rintro ⟨s, rfl⟩
          refine ⟨Sum.inl (eP.symm s), ⟨eP.symm s, rfl⟩, ?_⟩
          simp
    · rintro ⟨_, e, he_range⟩
      obtain ⟨_, _, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
      obtain ⟨B⟩ := nonempty_lines_of_isSPBIBD hD (by omega)
      have hnot_inl : e (Sum.inr B) ∉ Set.range (Sum.inl : (Fin r ⊕ Fin r) →
          (Fin r ⊕ Fin r) ⊕ (completeBipartiteGraph r r).edgeSet) := by
        rw [← he_range]
        rintro ⟨_, ⟨p, rfl⟩, hp⟩
        exact Sum.inl_ne_inr (e.injective hp)
      obtain ⟨edge, hedge⟩ : ∃ edge : (completeBipartiteGraph r r).edgeSet,
          e (Sum.inr B) = Sum.inr edge := by
        cases h : e (Sum.inr B) with
        | inl s => exact absurd ⟨s, h.symm⟩ hnot_inl
        | inr edge => exact ⟨edge, rfl⟩
      have hdeg_B : ((Configuration.leviGraph P L).neighborSet (Sum.inr B)).ncard = k := by
        rw [leviGraph_ncard_neighborSet_inr, hD.isTactical.pointCount_eq B]
      have hdeg_edge : ((subdivisionGraph (completeBipartiteGraph r r)).neighborSet
          (Sum.inr edge)).ncard = 2 := by
        rcases edge with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h ↦ by subst h; cases a <;> exact hs
          have hset_eq : (subdivisionGraph (completeBipartiteGraph r r)).neighborSet
              (Sum.inr ⟨s(a, b), hs⟩) = {Sum.inl a, Sum.inl b} := by
            ext x
            simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
            cases x with
            | inl v => simp
            | inr _ => simp
          rw [hset_eq, Set.ncard_pair (Sum.inl_injective.ne hab)]
      have himg : e '' (Configuration.leviGraph P L).neighborSet (Sum.inr B) =
          (subdivisionGraph (completeBipartiteGraph r r)).neighborSet
            (e (Sum.inr B)) := by
        ext x
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact e.map_rel_iff.mpr hu
        · intro hx
          refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
          have h1 := e.symm.map_rel_iff.mpr hx
          simpa using h1
      rw [← hdeg_B, ← Set.ncard_image_of_injective _ e.injective, himg, hedge, hdeg_edge]
  · subst hk2
    exact prop_k2_isTwoYHomogeneous hD hQS htk

/-- **Proposition `\ref{P1}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y = 1$ (`3 ≤ k`, `t ≠ k`). Then:
1. `Configuration.leviGraph P L` is almost `2`-`P`-homogeneous if and only if $\mathcal{D}$ is a
   generalized quadrangle (`IsGeneralizedQuadrangleDesign P L v b r k`);
2. `Configuration.leviGraph P L` is not `2`-`P`-homogeneous. -/
theorem prop_P1_almost_and_not_twoYHomogeneous [Finite P] [Finite L]
    {v b r k lam₁ t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 1)
    (hk3 : 3 ≤ k) (htk : t ≠ k) :
    (IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ↔
      IsGeneralizedQuadrangleDesign P L v b r k) ∧
    ¬ IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hlam1 : lam₁ = 1 := lam₁_eq_one_of_quasiSymmetric_y_eq_one hD hQS (by omega) htk
  obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS Nat.one_pos htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS Nat.one_pos (by omega) htk
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
  obtain ⟨p₀⟩ := hP_ne
  obtain ⟨B₀⟩ := nonempty_lines_of_isSPBIBD hD (by omega)
  have : Nonempty P := ⟨p₀⟩
  have heccL : eccentLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
    rw [hbip.eccentLeft_eq ⟨p₀, rfl⟩, (hp_params p₀).1]
  have heccR : eccentRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
    rw [hbip.eccentRight_eq ⟨B₀, rfl⟩, (hB_params B₀).1]
  have hb1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 1 = k - 1 := by
    rw [hbip.bLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.1
  have hc3 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = t := by
    rw [hbip.cLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.1
  have hc'2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 1 := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hb'2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = k - 1 := by
    rw [hbip.bRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.2.1
  have hc'4 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 4 = k := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.1
  constructor
  · rw [hbip.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccL]
    have hdelta2 :
        (∀ i : ℕ, 2 ≤ i → i ≤ 4 - 2 → deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) i = 0) ↔
        t = 1 := by
      constructor
      · intro hall
        have h2 := hall 2 le_rfl (by omega)
        simp only [deltaScalar_def, show Even 2 by decide, ↓reduceIte, hb1, hc3, hc'2,
          Nat.cast_one, sub_self, mul_zero, sub_zero, mul_eq_zero] at h2
        omega
      · intro ht1 i hi1 hi2
        have hi_eq : i = 2 := by omega
        subst hi_eq
        simp [deltaScalar_def, hb1, hc3, hc'2, ht1]
    rw [hdelta2]
    have htr : 1 < r := by
      obtain ⟨hy_le_t, _, _⟩ := cases_spbibd hD hQS Nat.one_pos (by omega) htk
      have htr' := t_lt_r_of_quasiSymmetric_spbibd_y_eq_one hD hQS (by omega) htk
      omega
    constructor
    · intro ht1
      subst ht1
      exact (isPartialGeometry_iff_isQuasiSymmetric_spbibd le_rfl (by omega : 1 < k) htr).mpr
        ⟨hlam1 ▸ hD, hQS⟩
    · intro hgq
      have hpg : IsPartialGeometry P L v b r k 1 := hgq
      obtain ⟨hD', _⟩ :=
        (isPartialGeometry_iff_isQuasiSymmetric_spbibd le_rfl (by omega : 1 < k) htr).mp hpg
      have hkv : k < v := by
        have hmul := hD.toIsOneDesign.card_points_mul_eq
        nlinarith
      obtain ⟨p₁, B₁, hp₁B₁⟩ := hD.toIsOneDesign.exists_nonflag_of_k_lt_v (by omega) hkv
      have hD1 : IsSPBIBD P L v b r k 1 0 (k - 1) t := hlam1 ▸ hD
      have hp_eq := (hD'.nonflag_assoc_count (B := B₁) (p := p₁) hp₁B₁).symm.trans
        (hD1.nonflag_assoc_count (B := B₁) (p := p₁) hp₁B₁)
      exact hp_eq.symm
  · rw [hbip.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccL, heccR]
    intro hall
    have h3 := hall 3 (by omega) (by omega)
    simp only [deltaScalar_def, show ¬ Even 3 by decide, ↓reduceIte, hb'2, hc'4, hc'2,
      Nat.cast_one, sub_self, mul_zero, sub_zero, mul_eq_zero] at h3
    omega

/-- **Proposition `\ref{k3}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y > 1$ (`y < k`, `t ≠ k`). Then `Configuration.leviGraph P L` is almost
`2`-`P`-homogeneous if and only if
$$k = \frac{(y - 1)(r - \lambda_1)(t - 1)}{\lambda_1(t - y)} + 2.$$ -/
theorem prop_k3_almostTwoYHomogeneous_iff [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 1 < y) (hyk : y < k) (htk : t ≠ k) :
    IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ↔
      (k : ℚ) = ((y - 1 : ℚ) * (r - lam₁) * (t - 1)) / (lam₁ * (t - y)) + 2 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hy_le_t, htk_lt, hgt1⟩ := cases_spbibd hD hQS (by omega) hyk htk
  obtain ⟨hy_lt_t, _, _, _⟩ := hgt1 hy
  obtain ⟨hk4, hr4⟩ := cases2_spbibd hD hQS hy hyk htk
  obtain ⟨_, hv_pos, _, hb_ge2, _, hlam1_pos⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS (by omega) htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS (by omega) hyk htk
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
  obtain ⟨p₀⟩ := hP_ne
  obtain ⟨B₀⟩ := nonempty_lines_of_isSPBIBD hD (by omega)
  have heccL : eccentLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
    rw [hbip.eccentLeft_eq ⟨p₀, rfl⟩, (hp_params p₀).1]
  have hb1 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 1 = k - 1 := by
    rw [hbip.bLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.1
  have hc2 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = lam₁ := by
    rw [hbip.cLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.1
  have hb2 : bLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = r - lam₁ := by
    rw [hbip.bLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.2.2.2.2.1
  have hc3 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = t := by
    rw [hbip.cLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.2.1
  have hc'2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = y := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hb2_pos : 0 < r - lam₁ := by
    rw [← hb2]
    exact hbip.pos_bLeft (by omega)
  have hp22 : (lam₁ : ℤ) * (pTwoI (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 : ℤ) =
      ((r : ℤ) - lam₁) * ((t : ℤ) - 1) + (lam₁ : ℤ) * ((k : ℤ) - 2) := by
    have hmul := hbip.cLeft_two_mul_pTwoI (by omega) (i := 2) le_rfl (by omega)
    simp only [show Even 2 by decide, ↓reduceIte, hc2, hb2, hc3, hb1] at hmul
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hmul
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show lam₁ ≤ r by omega),
      Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_sub (show 1 ≤ k - 1 by omega),
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hcast
    linarith
  rw [hbip.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccL]
  have hdelta2 :
      (∀ i : ℕ, 2 ≤ i → i ≤ 4 - 2 → deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) i = 0) ↔
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 0 := by
    refine ⟨fun h ↦ h 2 le_rfl (by omega), fun h2 i hi1 hi2 ↦ ?_⟩
    have hi_eq : i = 2 := by omega
    subst hi_eq; exact h2
  rw [hdelta2]
  have hd2_def : deltaScalar (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 =
      ((k : ℤ) - 2) * ((t : ℤ) - 1) -
        (pTwoI (Configuration.leviGraph P L)
          (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 : ℤ) *
          ((y : ℤ) - 1) := by
    rw [deltaScalar_def]
    simp only [show Even 2 by decide, ↓reduceIte, hb1, hc3, hc'2,
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    ring
  have hlam1_ne : (lam₁ : ℤ) ≠ 0 := by omega
  have hlam1_q : (lam₁ : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ lam₁ := Nat.one_le_cast.mpr hlam1_pos
    linarith
  have hty_q : ((t : ℚ) - y) ≠ 0 := by
    have : (y : ℚ) < t := Nat.cast_lt.mpr hy_lt_t
    linarith
  constructor
  · intro hd0
    have hmul0 : (lam₁ : ℤ) * deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 0 := by
      rw [hd0, mul_zero]
    rw [hd2_def] at hmul0
    have hint : (lam₁ : ℤ) * ((k : ℤ) - 2) * ((t : ℤ) - y) =
        ((y : ℤ) - 1) * ((r : ℤ) - lam₁) * ((t : ℤ) - 1) := by
      linear_combination hmul0 + ((y : ℤ) - 1) * hp22
    have hq : (lam₁ : ℚ) * ((k : ℚ) - 2) * ((t : ℚ) - y) =
        ((y : ℚ) - 1) * ((r : ℚ) - lam₁) * ((t : ℚ) - 1) := by
      exact_mod_cast hint
    have hden : (lam₁ : ℚ) * ((t : ℚ) - y) ≠ 0 := mul_ne_zero hlam1_q hty_q
    have hdiv : ((y - 1 : ℚ) * (r - lam₁) * (t - 1)) / (lam₁ * (t - y)) = (k : ℚ) - 2 :=
      (div_eq_iff hden).mpr (by linear_combination -hq)
    linarith
  · intro hkeq
    have hden : (lam₁ : ℚ) * ((t : ℚ) - y) ≠ 0 := mul_ne_zero hlam1_q hty_q
    have hsub : (k : ℚ) - 2 = ((y - 1 : ℚ) * (r - lam₁) * (t - 1)) / (lam₁ * (t - y)) :=
      sub_eq_of_eq_add hkeq
    have hq : (lam₁ : ℚ) * ((k : ℚ) - 2) * ((t : ℚ) - y) =
        ((y : ℚ) - 1) * ((r : ℚ) - lam₁) * ((t : ℚ) - 1) := by
      have hmul := (div_eq_iff hden).mp hsub.symm
      linear_combination -hmul
    have hint : (lam₁ : ℤ) * ((k : ℤ) - 2) * ((t : ℤ) - y) =
        ((y : ℤ) - 1) * ((r : ℤ) - lam₁) * ((t : ℤ) - 1) := by
      exact_mod_cast hq
    have hmul0 : (lam₁ : ℤ) * deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = 0 := by
      rw [hd2_def]
      linear_combination hint - ((y : ℤ) - 1) * hp22
    exact (mul_eq_zero.mp hmul0).resolve_left hlam1_ne

/-- **Proposition `\ref{k4}`**: Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a
quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers
$x = 0$ and $y > 1$ (`y < k`, `t ≠ k`). Then `Configuration.leviGraph P L` is `2`-`P`-homogeneous
if and only if
$$k = \frac{(y - 1)(r - \lambda_1)(t - 1)}{\lambda_1(t - y)} + 2 \quad \text{and} \quad
t = \frac{(k - 1)\left[r(y - 1) - \lambda_1(k - y - 1)\right]}{\lambda_1(y - 1)}.$$ -/
theorem prop_k4_twoYHomogeneous_iff [Finite P] [Finite L]
    {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 1 < y) (hyk : y < k) (htk : t ≠ k) :
    IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ↔
      (k : ℚ) = ((y - 1 : ℚ) * (r - lam₁) * (t - 1)) / (lam₁ * (t - y)) + 2 ∧
      (t : ℚ) = ((k - 1 : ℚ) * (r * (y - 1) - lam₁ * (k - y - 1))) / (lam₁ * (y - 1)) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hy_le_t, htk_lt, hgt1⟩ := cases_spbibd hD hQS (by omega) hyk htk
  obtain ⟨hy_lt_t, hdvd_y, _, hdiv_lt_r⟩ := hgt1 hy
  obtain ⟨hk4, hr4⟩ := cases2_spbibd hD hQS hy hyk htk
  obtain ⟨_, hv_pos, _, hb_ge2, _, hlam1_pos⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS (by omega) htk
  obtain ⟨hbip, hp_params, hB_params⟩ :=
    isBipartiteDistanceRegularized_leviGraph hD hQS (by omega) hyk htk
  have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
  obtain ⟨p₀⟩ := hP_ne
  obtain ⟨B₀⟩ := nonempty_lines_of_isSPBIBD hD (by omega)
  have heccL : eccentLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
    rw [hbip.eccentLeft_eq ⟨p₀, rfl⟩, (hp_params p₀).1]
  have heccR : eccentRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) = 4 := by
    rw [hbip.eccentRight_eq ⟨B₀, rfl⟩, (hB_params B₀).1]
  have hc2 : cLeft (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = lam₁ := by
    rw [hbip.cLeft_eq ⟨p₀, rfl⟩]; exact (hp_params p₀).2.2.2.1
  have hc'2 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = y := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.1
  have hb'2 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 2 = k - y := by
    rw [hbip.bRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.2.1
  have hc'3 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = t * lam₁ / y := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.1
  have hb'3 : bRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 =
      r - t * lam₁ / y := by
    rw [hbip.bRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.2.2.2.2.1
  have hc'4 : cRight (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 4 = k := by
    rw [hbip.cRight_eq ⟨B₀, rfl⟩]; exact (hB_params B₀).2.2.2.2.2.1
  have hc'3_mul : ((t * lam₁ / y : ℕ) : ℤ) * (y : ℤ) = (t : ℤ) * (lam₁ : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd_y
  have hp23 : (lam₁ : ℤ) * (pTwoI (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 : ℤ) =
      ((r : ℤ) - ((t * lam₁ / y : ℕ) : ℤ)) * ((k : ℤ) - 1) +
        ((t * lam₁ / y : ℕ) : ℤ) * ((k : ℤ) - y - 1) := by
    have hmul := hbip.cLeft_two_mul_pTwoI (by omega) (i := 3) (by omega) (by omega)
    simp only [show ¬ Even 3 by decide, ↓reduceIte, hc2, hb'3, hc'4, hc'3, hb'2] at hmul
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hmul
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show t * lam₁ / y ≤ r by omega),
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ k - y by omega),
      Nat.cast_sub (show y ≤ k by omega), Nat.cast_one] at hcast
    linarith
  have hd3_def : deltaScalar (Configuration.leviGraph P L)
      (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 =
      ((k : ℤ) - y - 1) * ((k : ℤ) - 1) -
        (pTwoI (Configuration.leviGraph P L)
          (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 : ℤ) *
          ((y : ℤ) - 1) := by
    rw [deltaScalar_def]
    simp only [show ¬ Even 3 by decide, ↓reduceIte, hb'2, hc'4, hc'2,
      Nat.cast_sub (show y ≤ k by omega)]
  have hlam1_ne : (lam₁ : ℤ) ≠ 0 := by omega
  have hlam1_q : (lam₁ : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ lam₁ := Nat.one_le_cast.mpr hlam1_pos
    linarith
  have hy1_q : ((y : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < y := Nat.one_lt_cast.mpr hy
    linarith
  have hdelta3_iff :
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = 0 ↔
      (t : ℚ) = ((k - 1 : ℚ) * (r * (y - 1) - lam₁ * (k - y - 1))) / (lam₁ * (y - 1)) := by
    have hden : (lam₁ : ℚ) * ((y : ℚ) - 1) ≠ 0 := mul_ne_zero hlam1_q hy1_q
    constructor
    · intro hd3
      have hmul0 : (lam₁ : ℤ) * deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = 0 := by
        rw [hd3, mul_zero]
      rw [hd3_def] at hmul0
      have hint : (t : ℤ) * (lam₁ : ℤ) * ((y : ℤ) - 1) =
          ((k : ℤ) - 1) * ((r : ℤ) * ((y : ℤ) - 1) - (lam₁ : ℤ) * ((k : ℤ) - y - 1)) := by
        linear_combination hmul0 + ((y : ℤ) - 1) * hp23 - ((y : ℤ) - 1) * hc'3_mul
      have hq : (t : ℚ) * (lam₁ : ℚ) * ((y : ℚ) - 1) =
          ((k : ℚ) - 1) * ((r : ℚ) * ((y : ℚ) - 1) - (lam₁ : ℚ) * ((k : ℚ) - y - 1)) := by
        exact_mod_cast hint
      exact (eq_div_iff hden).mpr (by linear_combination hq)
    · intro hteq
      have hq : (t : ℚ) * (lam₁ : ℚ) * ((y : ℚ) - 1) =
          ((k : ℚ) - 1) * ((r : ℚ) * ((y : ℚ) - 1) - (lam₁ : ℚ) * ((k : ℚ) - y - 1)) := by
        have hmul := (eq_div_iff hden).mp hteq
        linear_combination hmul
      have hint : (t : ℤ) * (lam₁ : ℤ) * ((y : ℤ) - 1) =
          ((k : ℤ) - 1) * ((r : ℤ) * ((y : ℤ) - 1) - (lam₁ : ℤ) * ((k : ℤ) - y - 1)) := by
        exact_mod_cast hq
      have hmul0 : (lam₁ : ℤ) * deltaScalar (Configuration.leviGraph P L)
          (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = 0 := by
        rw [hd3_def]
        linear_combination hint - ((y : ℤ) - 1) * hp23 + ((y : ℤ) - 1) * hc'3_mul
      exact (mul_eq_zero.mp hmul0).resolve_left hlam1_ne
  have h2_iff :
      IsTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ↔
      IsAlmostTwoYHomogeneous (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) ∧
      deltaScalar (Configuration.leviGraph P L)
        (Set.range (Sum.inl : P → P ⊕ L)) (Set.range (Sum.inr : L → P ⊕ L)) 3 = 0 := by
    rw [hbip.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega),
      hbip.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero (by omega), heccL, heccR]
    constructor
    · intro hall
      refine ⟨fun i hi1 hi2 ↦ hall i hi1 (by omega), hall 3 (by omega) (by omega)⟩
    · rintro ⟨halm, hd3⟩ i hi1 hi2
      have hi_cases : i = 2 ∨ i = 3 := by omega
      rcases hi_cases with rfl | rfl
      · exact halm 2 le_rfl (by omega)
      · exact hd3
  rw [h2_iff, prop_k3_almostTwoYHomogeneous_iff hD hQS hy hyk htk, hdelta3_iff]

end PointHomogeneity

end Papers.arxiv_2308_09011
