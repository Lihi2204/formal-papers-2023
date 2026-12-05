module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.CycleBridgeDefs

/-!
# Bridge-Friendliness of Edge Ideals of Cycle Graphs

Building on `Papers.arxiv_2307_03633.CycleBridgeDefs`, we establish the complete
bridge-friendliness classification of `SimpleGraph.edgeIdeal k (cycleGraph n)` across all cycle
lengths `n ≥ 3` over any `[CommRing k] [Nontrivial k]`:

1. **Positive bridge-friendliness (`n ∈ {3, 5, 6}`)**: universal bridge-friendliness for `n = 3`
   under every linear order, and explicit cyclic-order witnesses `0 < 1 < 2 < 3 < 4` (`n = 5`) and
   `0 < 1 < 2 < 3 < 4 < 5` (`n = 6`).
2. **Conceptual obstructions (`n = 4` and all `n ≥ 7`)**: conceptual proofs valid for every
   linear order on `𝒢(I)` that `n = 4` and every `n ≥ 7` fail bridge-friendliness, yielding the
   full classification `isBridgeFriendly_cycleGraph_iff_mem_three_five_six` and explicit
   evaluation for `3 ≤ n ≤ 10`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial SimpleGraph

/-! ### 4. Positive Bridge-Friendliness (`n = 3, 5, 6`) -/

section PositiveCases

/-- Every linear order on `𝒢(edgeIdeal k (cycleGraph 3))` is bridge-friendly. -/
theorem isBridgeFriendlyOrder_cycleGraph_three (k : Type*) [CommRing k] [Nontrivial k]
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph 3).edgeIdeal k))) :
    IsBridgeFriendlyOrder ((cycleGraph 3).edgeIdeal k) ord :=
  isBridgeFriendlyOrder_of_card_le_three (edgeIdeal_ne_top k (cycleGraph 3))
    (card_minimalMonomialGenFinset_cycleGraph k (by decide : 3 ≤ 3)).le ord

/-- `edgeIdeal k (cycleGraph 3)` is bridge-friendly over every `[CommRing k] [Nontrivial k]`. -/
theorem isBridgeFriendly_cycleGraph_three (k : Type*) [CommRing k] [Nontrivial k] :
    IsBridgeFriendly ((cycleGraph 3).edgeIdeal k) :=
  let ord := @linearOrderOfEquiv _ _ (inferInstance : LinearOrder (Fin 3))
    (cycleGenEquiv k (by decide : 3 ≤ 3))
  ⟨ord, isBridgeFriendlyOrder_cycleGraph_three k ord⟩

private lemma cycleSmallestBridge_ne_of_erase_eq_card_n {n : ℕ}
    {S S' : Finset (Fin n)} (hS : S.card = n) (hS' : S'.card = n)
    {b b' : Fin n} (her : S.erase b = S'.erase b') : b = b' := by
  have hSu : S = Finset.univ :=
    Finset.eq_univ_of_card S (by simpa only [Fintype.card_fin] using hS)
  have hS'u : S' = Finset.univ :=
    Finset.eq_univ_of_card S' (by simpa only [Fintype.card_fin] using hS')
  rw [hSu, hS'u] at her
  by_contra hne
  exact (Finset.mem_erase.mp (her ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)).1 rfl

private lemma eq_of_card_three_erase_bridge_eq {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {S S' : Finset (Fin n)} (hS : S.card = 3) (hS' : S'.card = 3) {b b' : Fin n}
    (hb : b ∈ cycleBridges n S) (hb' : b' ∈ cycleBridges n S')
    (her : S.erase b = S'.erase b') : b = b' := by
  have unpack : ∀ {U : Finset (Fin n)} {u : Fin n}, U.card = 3 → u ∈ cycleBridges n U →
      U.erase u = ({u - 1, u + 1} : Finset (Fin n)) := by
    intro U u hUc hu
    obtain ⟨huU, hum, hup⟩ := mem_cycleBridges_iff.mp hu
    have hsub : ({u - 1, u, u + 1} : Finset (Fin n)) ⊆ U := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u - 1, u, u + 1} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (fin_add_one_ne_self (by omega) u).symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fin_sub_one_ne_self (by omega) u, (fin_add_one_ne_sub_one (by omega) u).symm⟩
    have hUeq : U = {u - 1, u, u + 1} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hUc])).symm
    rw [hUeq]
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact False.elim (hz rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨fin_sub_one_ne_self (by omega) u, Or.inl rfl⟩
      · exact ⟨fin_add_one_ne_self (by omega) u, Or.inr (Or.inr rfl)⟩
  have hpair : ({b - 1, b + 1} : Finset (Fin n)) = {b' - 1, b' + 1} := by
    rw [← unpack hS hb, ← unpack hS' hb', her]
  have hmem : b - 1 = b' - 1 ∨ b - 1 = b' + 1 := by
    have hm : b - 1 ∈ ({b' - 1, b' + 1} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self _ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hmem2 : b + 1 = b' - 1 ∨ b + 1 = b' + 1 := by
    have hm : b + 1 ∈ ({b' - 1, b' + 1} : Finset (Fin n)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hmem with h1 | h1
  · exact sub_left_inj.mp h1
  · rcases hmem2 with h2 | h2
    · exfalso
      have h4 : (Fin.ofNat n 4 : Fin n) = 0 := by
        have hid : ((b + 1) - (b - 1)) - ((b' - 1) - (b' + 1)) = 0 := by
          rw [h1, h2, sub_self]
        have hlhs : ((b + 1) - (b - 1)) - ((b' - 1) - (b' + 1)) = Fin.ofNat n 4 := by
          have h2eq : (1 : Fin n) + 1 + 1 + 1 = Fin.ofNat n 4 := Fin.ext (by simp [Fin.val_add])
          calc ((b + 1) - (b - 1)) - ((b' - 1) - (b' + 1)) = (1 : Fin n) + 1 + 1 + 1 := by abel
            _ = Fin.ofNat n 4 := h2eq
        exact hlhs.symm.trans hid
      have hval := congrArg Fin.val h4
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 4 < n), Fin.val_zero] at hval
      omega
    · exact add_right_cancel h2

private lemma erase_eq_of_card_pred_erase_eq {n : ℕ} {S S' : Finset (Fin n)}
    (hS : S.card = n - 1) (hS' : S'.card = n - 1) {b b' : Fin n}
    (hne : b ≠ b') (her : S.erase b = S'.erase b') :
    S = Finset.univ.erase b' ∧ S' = Finset.univ.erase b := by
  have hb'_not_S : b' ∉ S := fun h ↦
    (Finset.mem_erase.mp (her ▸ Finset.mem_erase.mpr ⟨hne.symm, h⟩)).1 rfl
  have hb_not_S' : b ∉ S' := fun h ↦
    (Finset.mem_erase.mp (her.symm ▸ Finset.mem_erase.mpr ⟨hne, h⟩)).1 rfl
  have hSu : S ⊆ Finset.univ.erase b' := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun hzb ↦ hb'_not_S (hzb ▸ hz), Finset.mem_univ z⟩
  have hS'u : S' ⊆ Finset.univ.erase b := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun hzb ↦ hb_not_S' (hzb ▸ hz), Finset.mem_univ z⟩
  have hc1 : (Finset.univ.erase b' : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b'), Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ.erase b : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  exact ⟨Finset.eq_of_subset_of_card_le hSu (by rw [hc1, hS]),
    Finset.eq_of_subset_of_card_le hS'u (by rw [hc2, hS'])⟩

private lemma fin5_erase_bridges_iff (x z : Fin 5) :
    (z ≠ x ∧ z - 1 ≠ x ∧ z + 1 ≠ x) ↔ (z = x + 2 ∨ z = x + 3) := by
  revert x z; decide

private lemma cycleBridges_five_univ_erase (x : Fin 5) :
    cycleBridges 5 (Finset.univ.erase x) = {x + 2, x + 3} := by
  ext z
  rw [mem_cycleBridges_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
  exact fin5_erase_bridges_iff x z

private lemma cycleSmallestBridge_five_univ_erase (x : Fin 5)
    (h : (cycleBridges 5 (Finset.univ.erase x)).Nonempty) :
    cycleSmallestBridge 5 (inferInstance : LinearOrder (Fin 5)) (Finset.univ.erase x) h =
      min (x + 2) (x + 3) := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_five_univ_erase]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]; exact min_choice _ _
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma cycleFive_min_collision (b' b : Fin 5) :
    b' < b → min (b' + 2) (b' + 3) = b → min (b + 2) (b + 3) = b' → b' = 0 := by
  revert b' b; decide

/-- The standard cyclic order `0 < 1 < 2 < 3 < 4` is bridge-friendly for `cycleGraph 5`. -/
theorem isCycleBridgeFriendlyOrder_five :
    IsCycleBridgeFriendlyOrder 5 (inferInstance : LinearOrder (Fin 5)) := by
  rw [isCycleBridgeFriendlyOrder_iff]
  intro S S' T h h' hST hS'T hlt
  let ord₅ : LinearOrder (Fin 5) := inferInstance
  let b := cycleSmallestBridge 5 ord₅ S h
  let b' := cycleSmallestBridge 5 ord₅ S' h'
  have hbS := cycleSmallestBridge_mem 5 ord₅ h
  have hb'S' := cycleSmallestBridge_mem 5 ord₅ h'
  have hne : b ≠ b' := ne_of_gt hlt
  have hcard_eq : S.card = S'.card := by
    have h1 := Finset.card_erase_add_one hbS
    have h2 := Finset.card_erase_add_one hb'S'
    rw [hST] at h1; rw [hS'T] at h2; omega
  have h3le := three_le_card_of_cycleBridges_nonempty (by decide) h
  have hle5 : S.card ≤ 5 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hne3 : S.card ≠ 3 := fun hc3 ↦
    hne (eq_of_card_three_erase_bridge_eq (by decide : 5 ≤ 5) hc3 (hcard_eq.symm.trans hc3)
      (cycleSmallestBridge_mem_cycleBridges 5 ord₅ h)
      (cycleSmallestBridge_mem_cycleBridges 5 ord₅ h') (hST.trans hS'T.symm))
  have hne5 : S.card ≠ 5 := fun hc5 ↦
    hne (cycleSmallestBridge_ne_of_erase_eq_card_n hc5 (hcard_eq.symm.trans hc5)
      (hST.trans hS'T.symm))
  have hc4 : S.card = 4 := by omega
  have hS_pair := erase_eq_of_card_pred_erase_eq hc4 (hcard_eq.symm.trans hc4) hne
    (hST.trans hS'T.symm)
  have h1 : (cycleBridges 5 (Finset.univ.erase b')).Nonempty := hS_pair.1 ▸ h
  have h2 : (cycleBridges 5 (Finset.univ.erase b)).Nonempty := hS_pair.2 ▸ h'
  have hmin1 : min (b' + 2) (b' + 3) = b :=
    (cycleSmallestBridge_five_univ_erase b' h1).symm.trans
      (cycleSmallestBridge_congr ord₅ hS_pair.1.symm h1 h)
  have hmin2 : min (b + 2) (b + 3) = b' :=
    (cycleSmallestBridge_five_univ_erase b h2).symm.trans
      (cycleSmallestBridge_congr ord₅ hS_pair.2.symm h2 h')
  have hb'0 := cycleFive_min_collision b' b hlt hmin1 hmin2
  have huniv_br : (cycleBridges 5 Finset.univ).Nonempty :=
    ⟨0, mem_cycleBridges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hsb_univ : cycleSmallestBridge 5 ord₅ Finset.univ huniv_br = 0 := by
    rw [cycleSmallestBridge_eq_iff]
    exact ⟨mem_cycleBridges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩,
      fun i _ ↦ Fin.zero_le i⟩
  refine ⟨Finset.univ, huniv_br, ?_⟩
  rw [hsb_univ, ← hb'0, hS_pair.1]

/-- `edgeIdeal k (cycleGraph 5)` is bridge-friendly over every `[CommRing k] [Nontrivial k]`. -/
theorem isBridgeFriendly_cycleGraph_five (k : Type*) [CommRing k] [Nontrivial k] :
    IsBridgeFriendly ((cycleGraph 5).edgeIdeal k) :=
  (isBridgeFriendly_cycleGraph_iff k (by decide : 3 ≤ 5)).mpr
    (isCycleBridgeFriendly_iff.mpr ⟨_, isCycleBridgeFriendlyOrder_five⟩)

private lemma fin6_erase_bridges_iff (x z : Fin 6) :
    (z ≠ x ∧ z - 1 ≠ x ∧ z + 1 ≠ x) ↔ (z = x + 2 ∨ z = x + 3 ∨ z = x + 4) := by
  revert x z; decide

private lemma cycleBridges_six_univ_erase (x : Fin 6) :
    cycleBridges 6 (Finset.univ.erase x) = {x + 2, x + 3, x + 4} := by
  ext z
  rw [mem_cycleBridges_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
  exact fin6_erase_bridges_iff x z

private lemma cycleSmallestBridge_six_univ_erase (x : Fin 6)
    (h : (cycleBridges 6 (Finset.univ.erase x)).Nonempty) :
    cycleSmallestBridge 6 (inferInstance : LinearOrder (Fin 6)) (Finset.univ.erase x) h =
      min (x + 2) (min (x + 3) (x + 4)) := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_six_univ_erase]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases min_choice (x + 2) (min (x + 3) (x + 4)) with hm | hm
    · exact Or.inl hm
    · rcases min_choice (x + 3) (x + 4) with hm2 | hm2
      · exact Or.inr (Or.inl (hm.trans hm2))
      · exact Or.inr (Or.inr (hm.trans hm2))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_of_right_le (min_le_right _ _)

private lemma cycleSix_five_min_collision (b' b : Fin 6) :
    b' < b → min (b' + 2) (min (b' + 3) (b' + 4)) = b →
      min (b + 2) (min (b + 3) (b + 4)) = b' → b' = 0 := by
  revert b' b; decide

private lemma fin6_not_neg1_zero_one (x : Fin 6) :
    x ≠ 5 → x ≠ 0 → x ≠ 1 → x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

private lemma cycleSix_shift_step_elim (d e : Fin 6)
    (hd5 : d ≠ 5) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (he5 : e ≠ 5) (he0 : e ≠ 0) (he1 : e ≠ 1) (hed : e ≠ d)
    (hm : e - 1 = 5 ∨ e - 1 = 1 ∨ e - 1 = d)
    (hp : e + 1 = 5 ∨ e + 1 = 1 ∨ e + 1 = d) :
    d = 3 ∧ (e = 2 ∨ e = 4) := by
  rcases fin6_not_neg1_zero_one d hd5 hd0 hd1 with rfl | rfl | rfl <;>
    rcases fin6_not_neg1_zero_one e he5 he0 he1 with rfl | rfl | rfl <;>
    revert hed hm hp <;> decide

private lemma cycleSix_four_step_elim (b x b' : Fin 6)
    (hx1 : x ≠ b - 1) (hx2 : x ≠ b) (hx3 : x ≠ b + 1)
    (hb1 : b' ≠ b - 1) (hb2 : b' ≠ b) (hb3 : b' ≠ b + 1) (hb4 : b' ≠ x)
    (hm : b' - 1 = b - 1 ∨ b' - 1 = b + 1 ∨ b' - 1 = x)
    (hp : b' + 1 = b - 1 ∨ b' + 1 = b + 1 ∨ b' + 1 = x) :
    x = b + 3 ∧ (b' = b + 2 ∨ b' = b + 4) := by
  let d := x - b
  let e := b' - b
  have hxd : x = b + d := (add_sub_cancel b x).symm
  have hb'e : b' = b + e := (add_sub_cancel b b').symm
  have h5 : (5 : Fin 6) = -1 := rfl
  have hd5 : d ≠ 5 := fun h ↦ hx1 (by rw [hxd, h, h5]; abel)
  have hd0 : d ≠ 0 := fun h ↦ hx2 (by rw [hxd, h, add_zero])
  have hd1 : d ≠ 1 := fun h ↦ hx3 (by rw [hxd, h])
  have he5 : e ≠ 5 := fun h ↦ hb1 (by rw [hb'e, h, h5]; abel)
  have he0 : e ≠ 0 := fun h ↦ hb2 (by rw [hb'e, h, add_zero])
  have he1 : e ≠ 1 := fun h ↦ hb3 (by rw [hb'e, h])
  have hed : e ≠ d := fun h ↦ hb4 (by rw [hb'e, hxd, h])
  have hm' : e - 1 = 5 ∨ e - 1 = 1 ∨ e - 1 = d := by
    rcases hm with h | h | h
    · exact Or.inl (by
        have heq : (b' - 1) - b = (b - 1) - b := congrArg (· - b) h
        have hL : e - 1 = (b' - 1) - b := by simp only [e]; abel
        have hR : (b - 1) - b = (5 : Fin 6) := by rw [h5]; abel
        exact hL.trans (heq.trans hR))
    · exact Or.inr (Or.inl (by
        have heq : (b' - 1) - b = (b + 1) - b := congrArg (· - b) h
        have hL : e - 1 = (b' - 1) - b := by simp only [e]; abel
        have hR : (b + 1) - b = (1 : Fin 6) := by abel
        exact hL.trans (heq.trans hR)))
    · exact Or.inr (Or.inr (by
        have heq : (b' - 1) - b = x - b := congrArg (· - b) h
        have hL : e - 1 = (b' - 1) - b := by simp only [e]; abel
        exact hL.trans heq))
  have hp' : e + 1 = 5 ∨ e + 1 = 1 ∨ e + 1 = d := by
    rcases hp with h | h | h
    · exact Or.inl (by
        have heq : (b' + 1) - b = (b - 1) - b := congrArg (· - b) h
        have hL : e + 1 = (b' + 1) - b := by simp only [e]; abel
        have hR : (b - 1) - b = (5 : Fin 6) := by rw [h5]; abel
        exact hL.trans (heq.trans hR))
    · exact Or.inr (Or.inl (by
        have heq : (b' + 1) - b = (b + 1) - b := congrArg (· - b) h
        have hL : e + 1 = (b' + 1) - b := by simp only [e]; abel
        have hR : (b + 1) - b = (1 : Fin 6) := by abel
        exact hL.trans (heq.trans hR)))
    · exact Or.inr (Or.inr (by
        have heq : (b' + 1) - b = x - b := congrArg (· - b) h
        have hL : e + 1 = (b' + 1) - b := by simp only [e]; abel
        exact hL.trans heq))
  obtain ⟨hd3, he24⟩ := cycleSix_shift_step_elim d e hd5 hd0 hd1 he5 he0 he1 hed hm' hp'
  refine ⟨by rw [hxd, hd3], ?_⟩
  rcases he24 with h | h <;> [exact Or.inl (by rw [hb'e, h]); exact Or.inr (by rw [hb'e, h])]

private lemma cycleSix_four_min_bridge (b : Fin 6) :
    (b + 2 < b ∨ b + 4 < b) → min (b + 4) (min (b + 5) b) = b + 4 := by
  revert b; decide

private lemma fin6_erase_two_four_iff (b z : Fin 6) :
    (z ≠ b + 4 ∧ z ≠ b + 2) ↔ (z = b + 3 ∨ z = b - 1 ∨ z = b ∨ z = b + 1) := by
  revert b z; decide

private lemma cycleSix_four_erase_eq (b : Fin 6) :
    (Finset.univ.erase (b + 2)).erase (b + 4) =
      ({b + 3, b - 1, b, b + 1} : Finset (Fin 6)) := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
  exact fin6_erase_two_four_iff b z

/-- The standard cyclic order `0 < 1 < 2 < 3 < 4 < 5` is bridge-friendly for `cycleGraph 6`. -/
theorem isCycleBridgeFriendlyOrder_six :
    IsCycleBridgeFriendlyOrder 6 (inferInstance : LinearOrder (Fin 6)) := by
  rw [isCycleBridgeFriendlyOrder_iff]
  intro S S' T h h' hST hS'T hlt
  let ord₆ : LinearOrder (Fin 6) := inferInstance
  let b := cycleSmallestBridge 6 ord₆ S h
  let b' := cycleSmallestBridge 6 ord₆ S' h'
  have hbS := cycleSmallestBridge_mem 6 ord₆ h
  have hb'S' := cycleSmallestBridge_mem 6 ord₆ h'
  have hne : b ≠ b' := ne_of_gt hlt
  have hcard_eq : S.card = S'.card := by
    have h1 := Finset.card_erase_add_one hbS
    have h2 := Finset.card_erase_add_one hb'S'
    rw [hST] at h1; rw [hS'T] at h2; omega
  have h3le := three_le_card_of_cycleBridges_nonempty (by decide) h
  have hle6 : S.card ≤ 6 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hne3 : S.card ≠ 3 := fun hc3 ↦
    hne (eq_of_card_three_erase_bridge_eq (by decide : 5 ≤ 6) hc3 (hcard_eq.symm.trans hc3)
      (cycleSmallestBridge_mem_cycleBridges 6 ord₆ h)
      (cycleSmallestBridge_mem_cycleBridges 6 ord₆ h') (hST.trans hS'T.symm))
  have hne6 : S.card ≠ 6 := fun hc6 ↦
    hne (cycleSmallestBridge_ne_of_erase_eq_card_n hc6 (hcard_eq.symm.trans hc6)
      (hST.trans hS'T.symm))
  have hc45 : S.card = 5 ∨ S.card = 4 := by omega
  rcases hc45 with hc5 | hc4
  · have hS_pair := erase_eq_of_card_pred_erase_eq hc5 (hcard_eq.symm.trans hc5) hne
      (hST.trans hS'T.symm)
    have h1 : (cycleBridges 6 (Finset.univ.erase b')).Nonempty := hS_pair.1 ▸ h
    have h2 : (cycleBridges 6 (Finset.univ.erase b)).Nonempty := hS_pair.2 ▸ h'
    have hmin1 : min (b' + 2) (min (b' + 3) (b' + 4)) = b :=
      (cycleSmallestBridge_six_univ_erase b' h1).symm.trans
        (cycleSmallestBridge_congr ord₆ hS_pair.1.symm h1 h)
    have hmin2 : min (b + 2) (min (b + 3) (b + 4)) = b' :=
      (cycleSmallestBridge_six_univ_erase b h2).symm.trans
        (cycleSmallestBridge_congr ord₆ hS_pair.2.symm h2 h')
    have hb'0 := cycleSix_five_min_collision b' b hlt hmin1 hmin2
    have huniv_br : (cycleBridges 6 Finset.univ).Nonempty :=
      ⟨0, mem_cycleBridges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩⟩
    have hsb_univ : cycleSmallestBridge 6 ord₆ Finset.univ huniv_br = 0 := by
      rw [cycleSmallestBridge_eq_iff]
      exact ⟨mem_cycleBridges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩,
        fun i _ ↦ Fin.zero_le i⟩
    refine ⟨Finset.univ, huniv_br, ?_⟩
    rw [hsb_univ, ← hb'0, hS_pair.1]
  · obtain ⟨_, hbm, hbp⟩ :=
      mem_cycleBridges_iff.mp (cycleSmallestBridge_mem_cycleBridges 6 ord₆ h)
    have hsub : ({b - 1, b, b + 1} : Finset (Fin 6)) ⊆ S := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({b - 1, b, b + 1} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem,
        Finset.card_pair (fin_add_one_ne_self (by decide : 2 ≤ 6) b).symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fin_sub_one_ne_self (by decide : 2 ≤ 6) b,
        (fin_add_one_ne_sub_one (by decide : 3 ≤ 6) b).symm⟩
    have hsd_card : (S \ {b - 1, b, b + 1}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc4, hcard3]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd_card
    have hx_sd : x ∈ S \ {b - 1, b, b + 1} := hx_eq ▸ Finset.mem_singleton_self x
    have hx_not : x ∉ ({b - 1, b, b + 1} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hx_sd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
    have hSeq : S = {x, b - 1, b, b + 1} := by
      rw [← Finset.union_sdiff_of_subset hsub, hx_eq, Finset.union_comm, Finset.singleton_union]
    have hTeq : T = {x, b - 1, b + 1} := by
      have hT_er : ({x, b - 1, b, b + 1} : Finset (Fin 6)).erase b = T :=
        (congrArg (fun U : Finset (Fin 6) ↦ U.erase b) hSeq).symm.trans hST
      rw [← hT_er]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzb, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hzb rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hx_not.2.1, Or.inl rfl⟩
        · exact ⟨fin_sub_one_ne_self (by decide : 2 ≤ 6) b, Or.inr (Or.inl rfl)⟩
        · exact ⟨fin_add_one_ne_self (by decide : 2 ≤ 6) b, Or.inr (Or.inr (Or.inr rfl))⟩
    have hb'_not_T : b' ∉ T := fun hb'T ↦ by
      rw [← hS'T] at hb'T
      exact (Finset.mem_erase.mp hb'T).1 rfl
    rw [hTeq] at hb'_not_T
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'_not_T
    obtain ⟨_, hb'm, hb'p⟩ := mem_cycleBridges_iff.mp
      (cycleSmallestBridge_mem_cycleBridges 6 ord₆ h')
    have hb'm_T : b' - 1 ∈ T := by
      rw [← hS'T]
      exact Finset.mem_erase.mpr ⟨fin_sub_one_ne_self (by decide : 2 ≤ 6) b', hb'm⟩
    have hb'p_T : b' + 1 ∈ T := by
      rw [← hS'T]
      exact Finset.mem_erase.mpr ⟨fin_add_one_ne_self (by decide : 2 ≤ 6) b', hb'p⟩
    rw [hTeq] at hb'm_T hb'p_T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'm_T hb'p_T
    obtain ⟨hx_val, hb'_cases⟩ := cycleSix_four_step_elim b x b' hx_not.1 hx_not.2.1 hx_not.2.2
      hb'_not_T.2.1 hne.symm hb'_not_T.2.2 hb'_not_T.1
      (by rcases hb'm_T with h1 | h1 | h1
          · exact Or.inr (Or.inr h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1))
      (by rcases hb'p_T with h1 | h1 | h1
          · exact Or.inr (Or.inr h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1))
    have hlt_cases : b + 2 < b ∨ b + 4 < b := by
      rcases hb'_cases with h1 | h1
      · exact Or.inl (h1 ▸ hlt)
      · exact Or.inr (h1 ▸ hlt)
    have hmin_b := cycleSix_four_min_bridge b hlt_cases
    have heq1 : b + 2 + 2 = b + 4 := by
      rw [add_assoc]; exact congrArg (b + ·) (by decide : (2 + 2 : Fin 6) = 4)
    have hStilde_br : (cycleBridges 6 (Finset.univ.erase (b + 2))).Nonempty := by
      rw [cycleBridges_six_univ_erase, heq1]
      exact ⟨b + 4, Finset.mem_insert_self _ _⟩
    have hsb_Stilde :
        cycleSmallestBridge 6 ord₆ (Finset.univ.erase (b + 2)) hStilde_br = b + 4 := by
      rw [cycleSmallestBridge_six_univ_erase (b + 2) hStilde_br]
      have heq2 : b + 2 + 3 = b + 5 := by
        rw [add_assoc]; exact congrArg (b + ·) (by decide : (2 + 3 : Fin 6) = 5)
      have heq3 : b + 2 + 4 = b := by
        rw [add_assoc, (by decide : (2 + 4 : Fin 6) = 0), add_zero]
      rw [heq1, heq2, heq3, hmin_b]
    refine ⟨Finset.univ.erase (b + 2), hStilde_br, ?_⟩
    rw [hsb_Stilde, cycleSix_four_erase_eq, hSeq, hx_val]

/-- `edgeIdeal k (cycleGraph 6)` is bridge-friendly over every `[CommRing k] [Nontrivial k]`. -/
theorem isBridgeFriendly_cycleGraph_six (k : Type*) [CommRing k] [Nontrivial k] :
    IsBridgeFriendly ((cycleGraph 6).edgeIdeal k) :=
  (isBridgeFriendly_cycleGraph_iff k (by decide : 3 ≤ 6)).mpr
    (isCycleBridgeFriendly_iff.mpr ⟨_, isCycleBridgeFriendlyOrder_six⟩)

end PositiveCases

/-! ### 5. Negative Bridge-Friendliness (`n = 4` and All `n ≥ 7`) -/

section NegativeCases

private lemma fin4_step_ne (b : Fin 4) :
    b + 1 ≠ b ∧ b + 2 ≠ b ∧ b + 3 ≠ b ∧ b + 2 ≠ b + 1 ∧ b + 3 ≠ b + 1 ∧ b + 3 ≠ b + 2 := by
  revert b; decide

/-- No linear order on `Fin 4` is bridge-friendly for `cycleGraph 4`. -/
theorem not_isCycleBridgeFriendlyOrder_four (ord₀ : LinearOrder (Fin 4)) :
    ¬ IsCycleBridgeFriendlyOrder 4 ord₀ := by
  intro hBF
  rw [isCycleBridgeFriendlyOrder_iff] at hBF
  have h4_br : (cycleBridges 4 Finset.univ).Nonempty :=
    ⟨0, mem_cycleBridges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  let b := cycleSmallestBridge 4 ord₀ Finset.univ h4_br
  have hb_all := fin4_step_ne b
  let S₁ : Finset (Fin 4) := {b, b + 1, b + 2}
  let S₂ : Finset (Fin 4) := {b, b + 2, b + 3}
  let T : Finset (Fin 4) := {b, b + 2}
  have hb_step1 : (b + 1) - 1 = b := by abel
  have hb_step2 : (b + 1) + 1 = b + 2 := by
    rw [add_assoc]; exact congrArg (b + ·) (by decide : (1 + 1 : Fin 4) = 2)
  have hb_step3 : (b + 2) + 1 = b + 3 := by
    rw [add_assoc]; exact congrArg (b + ·) (by decide : (2 + 1 : Fin 4) = 3)
  have hb_sub0 : b - 1 = b + 3 := by
    rw [sub_eq_add_neg]; exact congrArg (b + ·) (by decide : (-1 : Fin 4) = 3)
  have hb_sub2 : (b + 2) - 1 = b + 1 := by
    rw [add_sub_assoc]; exact congrArg (b + ·) (by decide : (2 - 1 : Fin 4) = 1)
  have hb_sub3 : (b + 3) - 1 = b + 2 := by
    rw [add_sub_assoc]; exact congrArg (b + ·) (by decide : (3 - 1 : Fin 4) = 2)
  have hb_add3 : (b + 3) + 1 = b := by
    rw [add_assoc, (by decide : (3 + 1 : Fin 4) = 0), add_zero]
  have h1_mem : b + 1 ∈ cycleBridges 4 S₁ := by
    rw [mem_cycleBridges_iff, hb_step1, hb_step2]; simp [S₁]
  have h1_br : (cycleBridges 4 S₁).Nonempty := ⟨b + 1, h1_mem⟩
  have h1_only : cycleBridges 4 S₁ = {b + 1} := by
    ext z
    rw [mem_cycleBridges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hzm, hzp⟩ ↦ ?_, fun h ↦ h ▸ mem_cycleBridges_iff.mp h1_mem⟩
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hz hzm hzp
    rcases hz with rfl | rfl | rfl
    · rw [hb_sub0] at hzm
      rcases hzm with h | h | h
      · exact False.elim (hb_all.2.2.1 h)
      · exact False.elim (hb_all.2.2.2.2.1 h)
      · exact False.elim (hb_all.2.2.2.2.2 h)
    · rfl
    · rw [hb_step3] at hzp
      rcases hzp with h | h | h
      · exact False.elim (hb_all.2.2.1 h)
      · exact False.elim (hb_all.2.2.2.2.1 h)
      · exact False.elim (hb_all.2.2.2.2.2 h)
  have hsb1 : cycleSmallestBridge 4 ord₀ S₁ h1_br = b + 1 := by
    rw [cycleSmallestBridge_eq_iff, h1_only]
    exact ⟨Finset.mem_singleton_self _, fun i hi ↦ (Finset.mem_singleton.mp hi) ▸
      @le_refl _ ord₀.toPreorder (b + 1)⟩
  have h1_er : S₁.erase (cycleSmallestBridge 4 ord₀ S₁ h1_br) = T := by
    rw [hsb1]
    ext z
    simp only [S₁, T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact False.elim (hz rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hb_all.1.symm, Or.inl rfl⟩
      · exact ⟨hb_all.2.2.2.1, Or.inr (Or.inr rfl)⟩
  have h2_mem : b + 3 ∈ cycleBridges 4 S₂ := by
    rw [mem_cycleBridges_iff, hb_sub3, hb_add3]; simp [S₂]
  have h2_br : (cycleBridges 4 S₂).Nonempty := ⟨b + 3, h2_mem⟩
  have h2_only : cycleBridges 4 S₂ = {b + 3} := by
    ext z
    rw [mem_cycleBridges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hzm, hzp⟩ ↦ ?_, fun h ↦ h ▸ mem_cycleBridges_iff.mp h2_mem⟩
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hz hzm hzp
    rcases hz with rfl | rfl | rfl
    · rcases hzp with h | h | h
      · exact False.elim (hb_all.1 h)
      · exact False.elim (hb_all.2.2.2.1.symm h)
      · exact False.elim (hb_all.2.2.2.2.1.symm h)
    · rw [hb_sub2] at hzm
      rcases hzm with h | h | h
      · exact False.elim (hb_all.1 h)
      · exact False.elim (hb_all.2.2.2.1.symm h)
      · exact False.elim (hb_all.2.2.2.2.1.symm h)
    · rfl
  have hsb2 : cycleSmallestBridge 4 ord₀ S₂ h2_br = b + 3 := by
    rw [cycleSmallestBridge_eq_iff, h2_only]
    exact ⟨Finset.mem_singleton_self _, fun i hi ↦ (Finset.mem_singleton.mp hi) ▸
      @le_refl _ ord₀.toPreorder (b + 3)⟩
  have h2_er : S₂.erase (cycleSmallestBridge 4 ord₀ S₂ h2_br) = T := by
    rw [hsb2]
    ext z
    simp only [S₂, T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hz rfl)
    · rintro (rfl | rfl)
      · exact ⟨hb_all.2.2.1.symm, Or.inl rfl⟩
      · exact ⟨hb_all.2.2.2.2.2.symm, Or.inr (Or.inl rfl)⟩
  have hne12 : cycleSmallestBridge 4 ord₀ S₁ h1_br ≠ cycleSmallestBridge 4 ord₀ S₂ h2_br := by
    rw [hsb1, hsb2]; exact hb_all.2.2.2.2.1.symm
  rcases @lt_trichotomy _ ord₀
      (cycleSmallestBridge 4 ord₀ S₁ h1_br) (cycleSmallestBridge 4 ord₀ S₂ h2_br) with
      hlt | heq | hlt
  · obtain ⟨Stilde, htilde, her⟩ := hBF h2_br h1_br h2_er h1_er hlt
    have hcard_st : Stilde.card = 4 := by
      have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem 4 ord₀ htilde)
      rw [her] at h1
      have hS2c : S₂.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hb_all.2.2.2.2.2.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hb_all.2.1.symm, hb_all.2.2.1.symm⟩
      omega
    have hSu : Stilde = Finset.univ :=
      Finset.eq_univ_of_card Stilde (by simpa only [Fintype.card_fin] using hcard_st)
    have hb_eq := cycleSmallestBridge_congr ord₀ hSu htilde h4_br
    have hnot : b ∉ S₂ := by
      rw [← her, hb_eq]
      exact Finset.notMem_erase _ _
    exact hnot (Finset.mem_insert_self b _)
  · exact hne12 heq
  · obtain ⟨Stilde, htilde, her⟩ := hBF h1_br h2_br h1_er h2_er hlt
    have hcard_st : Stilde.card = 4 := by
      have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem 4 ord₀ htilde)
      rw [her] at h1
      have hS1c : S₁.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hb_all.2.2.2.1.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hb_all.1.symm, hb_all.2.1.symm⟩
      omega
    have hSu : Stilde = Finset.univ :=
      Finset.eq_univ_of_card Stilde (by simpa only [Fintype.card_fin] using hcard_st)
    have hb_eq := cycleSmallestBridge_congr ord₀ hSu htilde h4_br
    have hnot : b ∉ S₁ := by
      rw [← her, hb_eq]
      exact Finset.notMem_erase _ _
    exact hnot (Finset.mem_insert_self b _)

/-- `edgeIdeal k (cycleGraph 4)` is NOT bridge-friendly over any `[CommRing k] [Nontrivial k]`. -/
theorem not_isBridgeFriendly_cycleGraph_four (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsBridgeFriendly ((cycleGraph 4).edgeIdeal k) := by
  rw [isBridgeFriendly_cycleGraph_iff k (by decide : 3 ≤ 4), isCycleBridgeFriendly_iff]
  rintro ⟨ord₀, hBF⟩
  exact not_isCycleBridgeFriendlyOrder_four ord₀ hBF

private lemma fin_add_ofNat_inj_lt {n : ℕ} [NeZero n] (p : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) : p + Fin.ofNat n a = p + Fin.ofNat n b ↔ a = b := by
  constructor
  · intro h
    have hval := congrArg Fin.val (add_left_cancel h)
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hval
  · intro h; rw [h]

private lemma fin_add_ofNat_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : Fin n) (k : ℕ) :
    (p + Fin.ofNat n k) + 1 = p + Fin.ofNat n (k + 1) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_one' n, Fin.val_ofNat, Fin.val_ofNat,
    Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.add_assoc]

/-- **All cycles `n ≥ 7` fail bridge-friendliness for every linear order on `Fin n`**:
taking `e` to be the global minimum of `Finset.univ`, the 5-edge subpath `{e - 2, ..., e + 2}`
blocks both 4-edge cells `σ_L = {e - 2, e - 1, e, e + 2}` and `σ_R = {e - 2, e, e + 1, e + 2}`
from being matched from above while colliding at `τ = {e - 2, e, e + 2}`. -/
theorem not_isCycleBridgeFriendlyOrder_of_seven_le {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (ord₀ : LinearOrder (Fin n)) : ¬ IsCycleBridgeFriendlyOrder n ord₀ := by
  intro hBF
  rw [isCycleBridgeFriendlyOrder_iff] at hBF
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let e : Fin n := @Finset.min' _ ord₀ Finset.univ huniv_ne
  have he_min : ∀ x : Fin n, @LE.le _ ord₀.toLE e x := fun x ↦
    @Finset.min'_le _ ord₀ Finset.univ x (Finset.mem_univ x)
  let p : Fin n := e - 3
  let x : ℕ → Fin n := fun k ↦ p + Fin.ofNat n k
  have hinj : ∀ {a b : ℕ}, a < 7 → b < 7 → (x a = x b ↔ a = b) := fun ha hb ↦
    fin_add_ofNat_inj_lt p (by omega) (by omega)
  have hne : ∀ {a b : ℕ}, a < 7 → b < 7 → a ≠ b → x a ≠ x b := fun ha hb hab heq ↦
    hab ((hinj ha hb).mp heq)
  have hx_add : ∀ k : ℕ, x k + 1 = x (k + 1) := fun k ↦ fin_add_ofNat_add_one (by omega) p k
  have hx_sub : ∀ k : ℕ, x (k + 1) - 1 = x k := fun k ↦ sub_eq_of_eq_add (hx_add k).symm
  have hx3 : x 3 = e := sub_add_cancel e 3
  let σ₅ : Finset (Fin n) := {x 1, x 2, x 3, x 4, x 5}
  let σ_L : Finset (Fin n) := {x 1, x 2, x 3, x 5}
  let σ_R : Finset (Fin n) := {x 1, x 3, x 4, x 5}
  let τ : Finset (Fin n) := {x 1, x 3, x 5}
  let σ₆ : Finset (Fin n) := {x 1, x 2, x 3, x 4, x 5, x 6}
  have hx1_5 : x 1 ∈ σ₅ := Finset.mem_insert_self _ _
  have hx2_5 : x 2 ∈ σ₅ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx3_5 : x 3 ∈ σ₅ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx4_5 : x 4 ∈ σ₅ := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hx5_5 : x 5 ∈ σ₅ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hx1_L : x 1 ∈ σ_L := Finset.mem_insert_self _ _
  have hx2_L : x 2 ∈ σ_L := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx3_L : x 3 ∈ σ_L :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx5_L : x 5 ∈ σ_L := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hx1_R : x 1 ∈ σ_R := Finset.mem_insert_self _ _
  have hx3_R : x 3 ∈ σ_R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx4_R : x 4 ∈ σ_R :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx5_R : x 5 ∈ σ_R := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hx1_6 : x 1 ∈ σ₆ := Finset.mem_insert_self _ _
  have hx2_6 : x 2 ∈ σ₆ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx3_6 : x 3 ∈ σ₆ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx4_6 : x 4 ∈ σ₆ := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hx5_6 : x 5 ∈ σ₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hx6_6 : x 6 ∈ σ₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hx3_br5 : x 3 ∈ cycleBridges n σ₅ :=
    mem_cycleBridges_iff.mpr ⟨hx3_5, by rw [hx_sub 2]; exact hx2_5, by rw [hx_add 3]; exact hx4_5⟩
  have h5_br : (cycleBridges n σ₅).Nonempty := ⟨x 3, hx3_br5⟩
  have hsb5 : cycleSmallestBridge n ord₀ σ₅ h5_br = x 3 :=
    (cycleSmallestBridge_eq_iff n ord₀ h5_br).mpr ⟨hx3_br5, fun i _ ↦ hx3 ▸ he_min i⟩
  have hL_only : cycleBridges n σ_L = {x 2} := by
    ext z
    rw [mem_cycleBridges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hzm, hzp⟩ ↦ ?_, fun hz ↦ ?_⟩
    · simp only [σ_L, Finset.mem_insert, Finset.mem_singleton] at hz hzm hzp
      rcases hz with rfl | rfl | rfl | rfl
      · rw [hx_sub 0] at hzm
        rcases hzm with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
      · rfl
      · rw [hx_add 3] at hzp
        rcases hzp with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
      · rw [hx_sub 4] at hzm
        rcases hzm with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
    · subst hz
      exact ⟨hx2_L, by rw [hx_sub 1]; exact hx1_L, by rw [hx_add 2]; exact hx3_L⟩
  have hL_br : (cycleBridges n σ_L).Nonempty := ⟨x 2, hL_only ▸ Finset.mem_singleton_self _⟩
  have hsbL : cycleSmallestBridge n ord₀ σ_L hL_br = x 2 :=
    (cycleSmallestBridge_eq_iff n ord₀ hL_br).mpr
      ⟨hL_only ▸ Finset.mem_singleton_self _, fun i hi ↦
        (Finset.mem_singleton.mp (hL_only ▸ hi)) ▸ @le_refl _ ord₀.toPreorder (x 2)⟩
  have hL_er : σ_L.erase (cycleSmallestBridge n ord₀ σ_L hL_br) = τ := by
    rw [hsbL]
    ext z
    simp only [σ_L, τ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact False.elim (hz rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inl rfl⟩
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inr (Or.inr (Or.inr rfl))⟩
  have hR_only : cycleBridges n σ_R = {x 4} := by
    ext z
    rw [mem_cycleBridges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hzm, hzp⟩ ↦ ?_, fun hz ↦ ?_⟩
    · simp only [σ_R, Finset.mem_insert, Finset.mem_singleton] at hz hzm hzp
      rcases hz with rfl | rfl | rfl | rfl
      · rw [hx_sub 0] at hzm
        rcases hzm with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
      · rw [hx_sub 2] at hzm
        rcases hzm with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
      · rfl
      · rw [hx_add 5] at hzp
        rcases hzp with h | h | h | h <;>
          exact absurd ((hinj (by omega) (by omega)).mp h) (by omega)
    · subst hz
      exact ⟨hx4_R, by rw [hx_sub 3]; exact hx3_R, by rw [hx_add 4]; exact hx5_R⟩
  have hR_br : (cycleBridges n σ_R).Nonempty := ⟨x 4, hR_only ▸ Finset.mem_singleton_self _⟩
  have hsbR : cycleSmallestBridge n ord₀ σ_R hR_br = x 4 :=
    (cycleSmallestBridge_eq_iff n ord₀ hR_br).mpr
      ⟨hR_only ▸ Finset.mem_singleton_self _, fun i hi ↦
        (Finset.mem_singleton.mp (hR_only ▸ hi)) ▸ @le_refl _ ord₀.toPreorder (x 4)⟩
  have hR_er : σ_R.erase (cycleSmallestBridge n ord₀ σ_R hR_br) = τ := by
    rw [hsbR]
    ext z
    simp only [σ_R, τ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (hz rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inl rfl⟩
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inr (Or.inl rfl)⟩
      · exact ⟨hne (by omega) (by omega) (by omega), Or.inr (Or.inr (Or.inr rfl))⟩
  have hcov_sub_gen : ∀ {S : Finset (Fin n)}, S ⊆ σ₅ → cycleCover n S ⊆ σ₆ := by
    intro S hS v hv
    rw [mem_cycleCover_iff] at hv
    rcases hv with hv | hv
    · have h1 := hS hv
      simp only [σ₅, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      exacts [hx1_6, hx2_6, hx3_6, hx4_6, hx5_6]
    · have h1 := hS hv
      simp only [σ₅, Finset.mem_insert, Finset.mem_singleton] at h1
      rw [← sub_add_cancel v 1]
      rcases h1 with h | h | h | h | h <;> rw [h]
      · rw [hx_add 1]; exact hx2_6
      · rw [hx_add 2]; exact hx3_6
      · rw [hx_add 3]; exact hx4_6
      · rw [hx_add 4]; exact hx5_6
      · rw [hx_add 5]; exact hx6_6
  have hL_sub5 : σ_L ⊆ σ₅ := by
    intro z hz
    simp only [σ_L, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hx1_5, hx2_5, hx3_5, hx5_5]
  have hcover_L : cycleCover n σ_L = σ₆ := by
    refine Finset.Subset.antisymm (hcov_sub_gen hL_sub5) fun v hv ↦ ?_
    simp only [σ₆, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_cycleCover_iff]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hx1_L
    · exact Or.inl hx2_L
    · exact Or.inl hx3_L
    · exact Or.inr (by rw [hx_sub 3]; exact hx3_L)
    · exact Or.inl hx5_L
    · exact Or.inr (by rw [hx_sub 5]; exact hx5_L)
  have hR_sub5 : σ_R ⊆ σ₅ := by
    intro z hz
    simp only [σ_R, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hx1_5, hx3_5, hx4_5, hx5_5]
  have hcover_R : cycleCover n σ_R = σ₆ := by
    refine Finset.Subset.antisymm (hcov_sub_gen hR_sub5) fun v hv ↦ ?_
    simp only [σ₆, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_cycleCover_iff]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hx1_R
    · exact Or.inr (by rw [hx_sub 1]; exact hx1_R)
    · exact Or.inl hx3_R
    · exact Or.inl hx4_R
    · exact Or.inl hx5_R
    · exact Or.inr (by rw [hx_sub 5]; exact hx5_R)
  have hcover_sub : ∀ {Stilde : Finset (Fin n)}, cycleCover n Stilde = σ₆ → Stilde ⊆ σ₅ := by
    intro Stilde hcov u hu
    have hu1 : u ∈ σ₆ := hcov ▸ mem_cycleCover_iff.mpr (Or.inl hu)
    have hu2 : u + 1 ∈ σ₆ :=
      hcov ▸ mem_cycleCover_iff.mpr (Or.inr (by simpa only [add_sub_cancel_right] using hu))
    simp only [σ₆, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx1_5
    · exact hx2_5
    · exact hx3_5
    · exact hx4_5
    · exact hx5_5
    · exfalso
      rw [hx_add 6] at hu2
      have hk : ∀ {m : ℕ}, 1 ≤ m → m ≤ 6 → x 7 = x m → False := fun {m} hm1 hm6 heq ↦ by
        have hval := congrArg Fin.val (add_left_cancel heq)
        rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m < n)] at hval
        rcases eq_or_lt_of_le hn with rfl | hgt
        · rw [Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt hgt] at hval; omega
      rcases hu2 with h | h | h | h | h | h <;> exact hk (by omega) (by omega) h
  have hL_card : σ_L.card = 4 := by
    have h2 : x 2 ∉ ({x 3, x 5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega)⟩
    have h1 : x 1 ∉ ({x 2, x 3, x 5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega),
        hne (by omega) (by omega) (by omega)⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_pair (hne (by omega) (by omega) (by omega))]
  have hR_card : σ_R.card = 4 := by
    have h3 : x 3 ∉ ({x 4, x 5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega)⟩
    have h1 : x 1 ∉ ({x 3, x 4, x 5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (by omega) (by omega) (by omega), hne (by omega) (by omega) (by omega),
        hne (by omega) (by omega) (by omega)⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h3,
      Finset.card_pair (hne (by omega) (by omega) (by omega))]
  have hneLR : cycleSmallestBridge n ord₀ σ_L hL_br ≠ cycleSmallestBridge n ord₀ σ_R hR_br := by
    rw [hsbL, hsbR]; exact hne (by omega) (by omega) (by omega)
  rcases @lt_trichotomy _ ord₀
      (cycleSmallestBridge n ord₀ σ_L hL_br) (cycleSmallestBridge n ord₀ σ_R hR_br) with
      hlt | heq | hlt
  · obtain ⟨Stilde, htilde, her⟩ := hBF hR_br hL_br hR_er hL_er hlt
    have hcov : cycleCover n Stilde = σ₆ := by
      rw [← cycleCover_erase_of_mem_cycleBridges (by omega)
        (cycleSmallestBridge_mem_cycleBridges n ord₀ htilde), her, hcover_R]
    have hSt_eq : Stilde = σ₅ := Finset.eq_of_subset_of_card_le (hcover_sub hcov) (by
      have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ htilde)
      have h5le : σ₅.card ≤ 5 := Finset.card_le_five
      rw [her, hR_card] at h1; omega)
    have hsb_eq := cycleSmallestBridge_congr ord₀ hSt_eq htilde h5_br
    have hnot : x 3 ∉ σ₅.erase (cycleSmallestBridge n ord₀ σ₅ h5_br) := by
      rw [hsb5]; exact Finset.notMem_erase _ _
    exact hnot (by rw [← hsb_eq, ← hSt_eq, her]; exact hx3_R)
  · exact hneLR heq
  · obtain ⟨Stilde, htilde, her⟩ := hBF hL_br hR_br hL_er hR_er hlt
    have hcov : cycleCover n Stilde = σ₆ := by
      rw [← cycleCover_erase_of_mem_cycleBridges (by omega)
        (cycleSmallestBridge_mem_cycleBridges n ord₀ htilde), her, hcover_L]
    have hSt_eq : Stilde = σ₅ := Finset.eq_of_subset_of_card_le (hcover_sub hcov) (by
      have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ htilde)
      have h5le : σ₅.card ≤ 5 := Finset.card_le_five
      rw [her, hL_card] at h1; omega)
    have hsb_eq := cycleSmallestBridge_congr ord₀ hSt_eq htilde h5_br
    have hnot : x 3 ∉ σ₅.erase (cycleSmallestBridge n ord₀ σ₅ h5_br) := by
      rw [hsb5]; exact Finset.notMem_erase _ _
    exact hnot (by rw [← hsb_eq, ← hSt_eq, her]; exact hx3_L)

/-- For every `n ≥ 7` and `[CommRing k] [Nontrivial k]`, `edgeIdeal k (cycleGraph n)` is NOT
bridge-friendly. -/
theorem not_isBridgeFriendly_cycleGraph_of_seven_le (k : Type*) [CommRing k] [Nontrivial k]
    {n : ℕ} (hn : 7 ≤ n) : ¬ IsBridgeFriendly ((cycleGraph n).edgeIdeal k) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [isBridgeFriendly_cycleGraph_iff k (by omega), isCycleBridgeFriendly_iff]
  rintro ⟨ord₀, hBF⟩
  exact not_isCycleBridgeFriendlyOrder_of_seven_le hn ord₀ hBF

end NegativeCases

/-! ### 6. Complete Classification and Table 1 Column 2 (`3 ≤ n ≤ 10`) -/

section Classification

/-- **Complete bridge-friendliness classification for cycle graphs (`3 ≤ n`)**:
over any `[CommRing k] [Nontrivial k]`, `edgeIdeal k (cycleGraph n)` is bridge-friendly if and
only if `n ∈ {3, 5, 6}`. -/
theorem isBridgeFriendly_cycleGraph_iff_mem_three_five_six (k : Type*) [CommRing k]
    [Nontrivial k] {n : ℕ} (hn : 3 ≤ n) :
    IsBridgeFriendly ((cycleGraph n).edgeIdeal k) ↔ n = 3 ∨ n = 5 ∨ n = 6 := by
  constructor
  · intro hBF
    by_contra hnot
    have hcases : n = 4 ∨ 7 ≤ n := by omega
    rcases hcases with rfl | hn7
    · exact not_isBridgeFriendly_cycleGraph_four k hBF
    · exact not_isBridgeFriendly_cycleGraph_of_seven_le k hn7 hBF
  · rintro (rfl | rfl | rfl)
    · exact isBridgeFriendly_cycleGraph_three k
    · exact isBridgeFriendly_cycleGraph_five k
    · exact isBridgeFriendly_cycleGraph_six k

/-- **Table 1 Column 2 classification (`3 ≤ n ≤ 10`)**: over any `[CommRing k] [Nontrivial k]`
(including any field `k`), `edgeIdeal k (cycleGraph n)` is bridge-friendly for `n ∈ {3, 5, 6}` and
not bridge-friendly for `n ∈ {4, 7, 8, 9, 10}`. -/
theorem cycleGraph_bridgeFriendly_classification (k : Type*) [CommRing k] [Nontrivial k] :
    IsBridgeFriendly ((cycleGraph 3).edgeIdeal k) ∧
    ¬ IsBridgeFriendly ((cycleGraph 4).edgeIdeal k) ∧
    IsBridgeFriendly ((cycleGraph 5).edgeIdeal k) ∧
    IsBridgeFriendly ((cycleGraph 6).edgeIdeal k) ∧
    ¬ IsBridgeFriendly ((cycleGraph 7).edgeIdeal k) ∧
    ¬ IsBridgeFriendly ((cycleGraph 8).edgeIdeal k) ∧
    ¬ IsBridgeFriendly ((cycleGraph 9).edgeIdeal k) ∧
    ¬ IsBridgeFriendly ((cycleGraph 10).edgeIdeal k) :=
  ⟨isBridgeFriendly_cycleGraph_three k,
   not_isBridgeFriendly_cycleGraph_four k,
   isBridgeFriendly_cycleGraph_five k,
   isBridgeFriendly_cycleGraph_six k,
   not_isBridgeFriendly_cycleGraph_of_seven_le k (by decide),
   not_isBridgeFriendly_cycleGraph_of_seven_le k (by decide),
   not_isBridgeFriendly_cycleGraph_of_seven_le k (by decide),
   not_isBridgeFriendly_cycleGraph_of_seven_le k (by decide)⟩

end Classification

end Papers.arxiv_2307_03633
