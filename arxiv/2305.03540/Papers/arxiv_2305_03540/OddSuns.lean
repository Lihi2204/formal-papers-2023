module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Defs

/-!
# Imperfection of Odd Suns and Odd Extended Suns

Formalization of Lemmas `\ref{oddsunlemma}` and `\ref{oddextendedsun}` in Section 2 of
G. Ravindra, Sanghita Ghosh, and Abraham V. M.,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`): computing
$\alpha_S(G) = (k-1)/2$ and $\theta_S(G) = (k+1)/2$ for any odd $k$-sun and deducing that every
$S$-perfect graph is odd sun-free and odd extended sun-free.

## Main declarations

- **Odd suns (`\ref{oddsunlemma}`)**: `IsSun.sIndepNumber_eq_of_odd`,
  `IsSun.dominationNumber_eq_of_odd`, `IsSun.not_isSPerfect_of_odd`,
  `not_isSPerfect_of_hasInducedSun_of_odd`, `IsSPerfect.isOddSunFree`.
- **Odd extended suns (`\ref{oddextendedsun}`)**: `IsExtendedSun.not_isSPerfect_of_odd`,
  `not_isSPerfect_of_hasInducedExtendedSun_of_odd`, `IsSPerfect.isOddExtendedSunFree`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Section 2: `oddsunlemma` and
`oddextendedsun` (lines 202–212).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### Odd Suns and Odd Extended Suns -/

section OddSuns

private lemma fin_ne_add_one_of_three_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i ≠ i + 1 := fun h ↦ by
  have h1 : (1 : Fin k) = 0 := by simpa using h.symm
  have hv := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma isSun_inj {V : Type*} {k : ℕ} {v u : Fin k → V}
    (hbij : Function.Bijective (Sum.elim v u)) :
    Function.Injective v ∧ Function.Injective u ∧ ∀ i j : Fin k, v i ≠ u j :=
  ⟨fun _ _ h ↦ Sum.inl.inj (hbij.injective h), fun _ _ h ↦ Sum.inr.inj (hbij.injective h),
   fun i j h ↦ by cases hbij.injective (show Sum.elim v u (.inl i) = Sum.elim v u (.inr j) from h)⟩

/-- The $S$-independence number of an odd $k$-sun is $(k - 1)/2$. -/
theorem IsSun.sIndepNumber_eq_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : IsSun G k) : sIndepNumber G = (k - 1) / 2 := by
  classical
  obtain ⟨hk3, v, u, hbij, hvadj, huadj⟩ := (isSun_iff G k).mp h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨hvinj, huinj, hvu_ne⟩ := isSun_inj hbij
  let V_hubs : Finset V := Finset.univ.image v
  have hhubs_card : V_hubs.card = k := by
    rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]
  have hhub_two : ∀ t : V, 2 ≤ (G.closedNeighborFinset t ∩ V_hubs).card := fun t ↦ by
    rcases hbij.surjective t with ⟨i | i, rfl⟩
    · have hne : v i ≠ v (i + 1) := hvinj.ne (fin_ne_add_one_of_three_le hk3 i)
      refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨G.self_mem_closedNeighborFinset _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_closedNeighborFinset _ _).mpr (Or.inr (hvadj i)),
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · have hne : v i ≠ v (i + 1) := hvinj.ne (fin_ne_add_one_of_three_le hk3 i)
      refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_closedNeighborFinset _ _).mpr (Or.inr ((huadj i _).mpr (Or.inl rfl))),
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_closedNeighborFinset _ _).mpr (Or.inr ((huadj i _).mpr (Or.inr rfl))),
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hle : sIndepNumber G ≤ (k - 1) / 2 := by
    obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber G
    have hdisj : Set.Pairwise (T : Set V)
        (fun x y ↦ Disjoint (G.closedNeighborFinset x ∩ V_hubs)
          (G.closedNeighborFinset y ∩ V_hubs)) :=
      fun x hx y hy hxy ↦ (Finset.disjoint_coe.mp <| by
        rw [coe_closedNeighborFinset, coe_closedNeighborFinset]
        exact (isSIndepSet_iff _ _).mp hT hx hy hxy).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have h1 : ∑ t ∈ T, 2 ≤ ∑ t ∈ T, (G.closedNeighborFinset t ∩ V_hubs).card :=
      Finset.sum_le_sum fun t _ ↦ hhub_two t
    have h2 : ∑ t ∈ T, (G.closedNeighborFinset t ∩ V_hubs).card =
        (T.biUnion fun t ↦ G.closedNeighborFinset t ∩ V_hubs).card :=
      (Finset.card_biUnion hdisj).symm
    have h3 : (T.biUnion fun t ↦ G.closedNeighborFinset t ∩ V_hubs).card ≤ V_hubs.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    simp only [Finset.sum_const, smul_eq_mul] at h1; obtain ⟨m, rfl⟩ := hk; omega
  let m := (k - 1) / 2
  let emb : Fin m ↪ V := ⟨fun j ↦ u ⟨2 * j.val, by have := j.isLt; omega⟩, fun a b h ↦ by
    have := Fin.mk.inj (huinj h); exact Fin.ext (by omega)⟩
  let T₀ : Finset V := (Finset.univ : Finset (Fin m)).map emb
  have hT₀_card : T₀.card = m := by simp [T₀]
  have hT₀_ind : IsSIndepSet G (T₀ : Set V) := by
    intro x hx y hy hxy
    simp only [T₀, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
      at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    have hab : a.val ≠ b.val := fun h ↦ hxy (congrArg emb (Fin.ext h))
    rw [Set.disjoint_left]; intro z hzx hzy
    let ia : Fin k := ⟨2 * a.val, by have := a.isLt; omega⟩
    let ib : Fin k := ⟨2 * b.val, by have := b.isLt; omega⟩
    change z ∈ G.closedNeighborSet (u ia) at hzx; change z ∈ G.closedNeighborSet (u ib) at hzy
    rw [mem_closedNeighborSet, huadj ia z] at hzx
    rw [mem_closedNeighborSet, huadj ib z] at hzy
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have hsucc_a : (ia + 1).val = 2 * a.val + 1 := by
      dsimp [ia]; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < k)]
    have hsucc_b : (ib + 1).val = 2 * b.val + 1 := by
      dsimp [ib]; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < k)]
    rcases hzx with rfl | rfl | rfl <;> rcases hzy with hzy1 | hzy2 | hzy3
    · have := congrArg Fin.val (huinj hzy1.symm); dsimp [ia, ib] at this; omega
    · exact absurd hzy2.symm (hvu_ne _ _)
    · exact absurd hzy3.symm (hvu_ne _ _)
    · exact absurd hzy1 (hvu_ne _ _)
    · have := congrArg Fin.val (hvinj hzy2); dsimp [ia, ib] at this; omega
    · have := congrArg Fin.val (hvinj hzy3); dsimp [ia] at this; rw [hsucc_b] at this; omega
    · exact absurd hzy1 (hvu_ne _ _)
    · have := congrArg Fin.val (hvinj hzy2); dsimp [ib] at this; rw [hsucc_a] at this; omega
    · have := congrArg Fin.val (hvinj hzy3); rw [hsucc_a, hsucc_b] at this; omega
  have hge : m ≤ sIndepNumber G :=
    le_trans (le_of_eq hT₀_card.symm) (card_le_sIndepNumber_of_isSIndepSet hT₀_ind)
  omega

/-- The domination number of an odd $k$-sun is $(k + 1)/2$. -/
theorem IsSun.dominationNumber_eq_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : IsSun G k) : G.dominationNumber = (k + 1) / 2 := by
  classical
  obtain ⟨hk3, v, u, hbij, hvadj, huadj⟩ := (isSun_iff G k).mp h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨hvinj, huinj, hvu_ne⟩ := isSun_inj hbij
  let U_tips : Finset V := Finset.univ.image u
  have hutips_card : U_tips.card = k := by
    rw [Finset.card_image_of_injective _ huinj, Finset.card_univ, Fintype.card_fin]
  have htip_two : ∀ d : V, (G.closedNeighborFinset d ∩ U_tips).card ≤ 2 := by
    intro d
    rcases hbij.surjective d with ⟨r | r, rfl⟩
    · have hsub : G.closedNeighborFinset (v r) ∩ U_tips ⊆ ({u r, u (r - 1)} : Finset V) := by
        intro w hw
        obtain ⟨hwcl, hwtip⟩ := Finset.mem_inter.mp hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwtip
        rw [mem_closedNeighborFinset] at hwcl
        rcases hwcl with heq | hadj
        · exact absurd heq (hvu_ne r i).symm
        · rcases (huadj i (v r)).mp hadj.symm with hvr | hvr
          · have hir : i = r := hvinj hvr.symm; subst hir; simp
          · have hir : r = i + 1 := hvinj hvr
            have hir' : i = r - 1 := by rw [hir, add_sub_cancel_right]
            subst hir'; simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : G.closedNeighborFinset (u r) ∩ U_tips ⊆ ({u r} : Finset V) := by
        intro w hw
        obtain ⟨hwcl, hwtip⟩ := Finset.mem_inter.mp hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwtip
        rw [mem_closedNeighborFinset] at hwcl
        rcases hwcl with heq | hadj
        · simp [heq]
        · rcases (huadj r (u i)).mp hadj with h1 | h2
          · exact absurd h1.symm (hvu_ne r i)
          · exact absurd h2.symm (hvu_ne (r + 1) i)
      exact (Finset.card_le_card hsub).trans (by simp)
  have hge : (k + 1) / 2 ≤ G.dominationNumber := by
    obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have hsub : U_tips ⊆ D.biUnion fun d ↦ G.closedNeighborFinset d ∩ U_tips := by
      intro w hw
      have hcov : w ∈ G.finsetClosedNeighborFinset D := by
        rw [(isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ G D).mp hD]
        exact Finset.mem_univ w
      rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.mem_biUnion] at hcov
      obtain ⟨d, hd, hwd⟩ := hcov
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_inter.mpr ⟨hwd, hw⟩⟩
    have hsum : k ≤ 2 * D.card := by
      have h1 := (hutips_card ▸ Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∑ d ∈ D, (G.closedNeighborFinset d ∩ U_tips).card ≤ ∑ d ∈ D, 2 :=
        Finset.sum_le_sum fun d _ ↦ htip_two d
      simp only [Finset.sum_const, smul_eq_mul] at h2
      omega
    obtain ⟨m, rfl⟩ := hk
    omega
  let m := (k + 1) / 2
  let D₀ : Finset V := (Finset.univ : Finset (Fin m)).image
    fun j ↦ v ⟨2 * j.val, by obtain ⟨r, rfl⟩ := hk; have := j.isLt; omega⟩
  have hD₀_card : D₀.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_fin m)
  have hD₀_dom : G.IsDominatingSet (D₀ : Set V) := by
    intro w hw
    obtain ⟨r, rfl⟩ := hk
    rcases hbij.surjective w with ⟨i | i, rfl⟩
    · have hi_odd : i.val % 2 = 1 := by
        by_contra hev
        refine hw (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i.val / 2, by omega⟩,
          Finset.mem_univ _, congrArg v (Fin.ext (by change 2 * (i.val / 2) = i.val; omega))⟩))
      have hi_lt : i.val + 1 < 2 * r + 1 := by have := i.isLt; omega
      have hvD : v ⟨i.val + 1, hi_lt⟩ ∈ D₀ := Finset.mem_image.mpr
        ⟨⟨(i.val + 1) / 2, by omega⟩, Finset.mem_univ _,
          congrArg v (Fin.ext (by change 2 * ((i.val + 1) / 2) = i.val + 1; omega))⟩
      have hi1 : i + 1 = ⟨i.val + 1, hi_lt⟩ := by
        ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hi_lt]
      exact ⟨v ⟨i.val + 1, hi_lt⟩, hvD, hi1 ▸ hvadj i⟩
    · by_cases hev : i.val % 2 = 0
      · have hvD : v i ∈ D₀ := Finset.mem_image.mpr
          ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _,
            congrArg v (Fin.ext (by change 2 * (i.val / 2) = i.val; omega))⟩
        exact ⟨v i, hvD, (huadj i (v i)).mpr (Or.inl rfl)⟩
      · have hi_lt : i.val + 1 < 2 * r + 1 := by have := i.isLt; omega
        have hvD : v ⟨i.val + 1, hi_lt⟩ ∈ D₀ := Finset.mem_image.mpr
          ⟨⟨(i.val + 1) / 2, by omega⟩, Finset.mem_univ _,
            congrArg v (Fin.ext (by change 2 * ((i.val + 1) / 2) = i.val + 1; omega))⟩
        have hi1 : i + 1 = ⟨i.val + 1, hi_lt⟩ := by
          ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hi_lt]
        exact ⟨v ⟨i.val + 1, hi_lt⟩, hvD, (huadj i _).mpr (Or.inr (congrArg v hi1.symm))⟩
  have hle := (G.dominationNumber_le_of_isDominatingSet hD₀_dom).trans hD₀_card
  omega

/-- No odd $k$-sun is $S$-perfect. -/
theorem IsSun.not_isSPerfect_of_odd {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : IsSun G k) : ¬ IsSPerfect G := by
  obtain ⟨hk3, v, u, hbij, _, _⟩ := (isSun_iff G k).mp h
  let _ : NeZero k := ⟨by omega⟩
  let _ : Fintype V := Fintype.ofEquiv (Fin k ⊕ Fin k) (Equiv.ofBijective _ hbij)
  intro hsp
  have heq := hsp.dominationNumber_eq_sIndepNumber
  rw [h.dominationNumber_eq_of_odd hk, h.sIndepNumber_eq_of_odd hk] at heq
  omega

/-- Any graph containing an induced odd $k$-sun is not $S$-perfect. -/
theorem not_isSPerfect_of_hasInducedSun_of_odd {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : HasInducedSun G k) : ¬ IsSPerfect G := by
  obtain ⟨S, hS⟩ := (hasInducedSun_iff G k).mp h
  intro hsp
  exact hS.not_isSPerfect_of_odd hk (hsp.induce S)

/-- Every $S$-perfect graph is odd sun-free. -/
theorem IsSPerfect.isOddSunFree {V : Type*} {G : SimpleGraph V} (h : IsSPerfect G) :
    IsOddSunFree G :=
  fun _ hk hsun ↦ not_isSPerfect_of_hasInducedSun_of_odd hk hsun h

/-- No odd $k$-extended sun is $S$-perfect. -/
theorem IsExtendedSun.not_isSPerfect_of_odd {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : IsExtendedSun G k) : ¬ IsSPerfect G :=
  not_isSPerfect_of_hasInducedSun_of_odd hk h.hasInducedSun

/-- Any graph containing an induced odd $k$-extended sun is not $S$-perfect. -/
theorem not_isSPerfect_of_hasInducedExtendedSun_of_odd {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (h : HasInducedExtendedSun G k) : ¬ IsSPerfect G :=
  not_isSPerfect_of_hasInducedSun_of_odd hk h.hasInducedSun

/-- Every $S$-perfect graph is odd extended sun-free. -/
theorem IsSPerfect.isOddExtendedSunFree {V : Type*} {G : SimpleGraph V} (h : IsSPerfect G) :
    IsOddExtendedSunFree G :=
  fun _ hk hex ↦ not_isSPerfect_of_hasInducedExtendedSun_of_odd hk hex h

end OddSuns

end Papers.arxiv_2305_03540
