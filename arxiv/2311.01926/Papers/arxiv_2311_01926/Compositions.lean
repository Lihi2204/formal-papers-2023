module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01926.Defs
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# $\ell$-Strong Schreier Sets and Integer Compositions (Section 3)

Formalizes Section 3 and verifies sample values of Kevin Beanland and Hùng Việt Chu,
*On Schreier-type Sets, Partitions, and Compositions* (`arXiv:2311.01926v1`):

- **Composition bijection and cardinality identities** (`compositionsPartsGeCardEquiv`,
  `card_compositionsPartsGeCard`, `card_strongSchreierCardFinset`, `card_strongSchreierFinset`):
  for all $1 \le m$, $1 \le n$, and $\ell \ge 0$,
  $$|\mathcal{B}_{n, \ell, m}| = c(n + \ell, \ell + 1, m)
    \quad \text{and} \quad
    |\mathcal{B}_{n, \ell}| = c(n + \ell, \ell + 1).$$
- **Sample cardinality checks** (`strongSchreier_sample_checks`): verified small-parameter
  values of $|\mathcal{B}_{n,\ell,m}|$ and $|\mathcal{B}_{n,\ell}|$.
-/

public section

namespace Papers.arxiv_2311_01926

/-! ### 1. Stars-and-bars formula for compositions with lower-bounded parts -/

/-- Hockey-stick identity: $\sum_{j=0}^{N} \binom{j}{k} = \binom{N + 1}{k + 1}$. -/
theorem sum_range_succ_choose (N k : ℕ) :
    ∑ j ∈ Finset.range (N + 1), j.choose k = (N + 1).choose (k + 1) := by
  induction N with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm]
    exact (Nat.choose_succ_succ (N + 1) k).symm

private theorem sum_map_sub_add_mul_length (bs : List ℕ) (ℓ : ℕ) (hbs : ∀ b ∈ bs, ℓ + 1 ≤ b) :
    (bs.map (· - ℓ)).sum + ℓ * bs.length = bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    have ih' := ih fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem sum_map_add_eq_add_mul_length (bs : List ℕ) (ℓ : ℕ) :
    (bs.map (· + ℓ)).sum = bs.sum + ℓ * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem mul_length_le_sum_of_ge (bs : List ℕ) (v : ℕ) (hbs : ∀ b ∈ bs, v ≤ b) :
    v * bs.length ≤ bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    have ih' := ih fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Bijection between compositions of `u` into `s` parts each at least `ℓ + 1` and compositions of
`u - ℓ * s` into `s` positive parts, given by subtracting `ℓ` from each part. -/
def compositionsPartsGeCardEquiv (u ℓ s : ℕ) :
    compositionsPartsGeCard u (ℓ + 1) s ≃ {c : Composition (u - ℓ * s) // c.length = s} where
  toFun c := by
    rcases c with ⟨c, hc⟩
    simp only [compositionsPartsGeCard_def, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hlen, hge⟩ := hc
    have hpos : ∀ {i}, i ∈ c.blocks.map (· - ℓ) → 0 < i := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      have hb1 := hge b hb
      omega
    have hsum : (c.blocks.map (· - ℓ)).sum = u - ℓ * s := by
      have h1 := sum_map_sub_add_mul_length c.blocks ℓ hge
      rw [c.blocks_sum, c.blocks_length, hlen] at h1
      omega
    refine ⟨⟨c.blocks.map (· - ℓ), hpos, hsum⟩, ?_⟩
    simp only [Composition.length, List.length_map]
    exact hlen
  invFun c := by
    rcases c with ⟨c, hlen⟩
    have hpos : ∀ {i}, i ∈ c.blocks.map (· + ℓ) → 0 < i := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      have hb1 := c.one_le_blocks hb
      omega
    have hsum : (c.blocks.map (· + ℓ)).sum = u := by
      rw [sum_map_add_eq_add_mul_length, c.blocks_sum, c.blocks_length, hlen]
      have hle : ℓ * s ≤ u := by
        by_contra hlt
        push Not at hlt
        have hz : u - ℓ * s = 0 := Nat.sub_eq_zero_of_le hlt.le
        have hlen0 : c.length = 0 := c.length_eq_zero.mpr hz
        have hpos_s : 1 ≤ s := by
          by_contra hs0
          have hs : s = 0 := by omega
          subst hs
          omega
        omega
      exact Nat.sub_add_cancel hle
    refine ⟨⟨c.blocks.map (· + ℓ), hpos, hsum⟩, ?_⟩
    simp only [compositionsPartsGeCard_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Composition.length, List.length_map, hlen, true_and]
    intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    have hb1 := c.one_le_blocks hb
    omega
  left_inv c := by
    rcases c with ⟨c, hc⟩
    simp only [compositionsPartsGeCard_def, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    ext1
    apply Composition.ext
    simp only [List.map_map, Function.comp_def]
    refine map_id_of_forall _ c.blocks fun b hb ↦ ?_
    have hb1 := hc.2 b hb
    omega
  right_inv c := by
    rcases c with ⟨c, _⟩
    ext1
    apply Composition.ext
    simp [List.map_map, Function.comp_def]

/-- Stars-and-bars formula: for `1 ≤ s` and `(ℓ + 1) * s ≤ u`,
$c(u, \ell + 1, s) = \binom{u - \ell s - 1}{s - 1}$. -/
theorem card_compositionsPartsGeCard {u ℓ s : ℕ} (hs : 1 ≤ s) (hu : (ℓ + 1) * s ≤ u) :
    (compositionsPartsGeCard u (ℓ + 1) s).card = (u - ℓ * s - 1).choose (s - 1) := by
  simp only [← Fintype.card_coe]
  rw [Fintype.card_congr (compositionsPartsGeCardEquiv u ℓ s)]
  let w := u - ℓ * s
  have hw : s ≤ w := by
    dsimp [w]
    rw [Nat.add_mul, one_mul] at hu
    omega
  have hw1 : 1 ≤ w := hs.trans hw
  have h0_ne_last : (0 : Fin (w + 1)) ≠ Fin.last w := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let e1 : {c : Composition w // c.length = s} ≃
      {c : CompositionAsSet w // c.boundaries.card = s + 1} :=
    Equiv.subtypeEquiv (compositionEquiv w) fun c ↦ by
      simp [compositionEquiv, Composition.card_boundaries_eq_succ_length]
  let e2 : {c : CompositionAsSet w // c.boundaries.card = s + 1} ≃
      ((Finset.Ioo (0 : Fin (w + 1)) (Fin.last w)).powersetCard (s - 1)) :=
    { toFun := fun ⟨c, hc⟩ ↦ by
        refine ⟨(c.boundaries.erase 0).erase (Fin.last w), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro x hx
          obtain ⟨hx_last, hx_er⟩ := Finset.mem_erase.mp hx
          obtain ⟨hx0, _⟩ := Finset.mem_erase.mp hx_er
          refine Finset.mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr hx0, ?_⟩
          exact lt_of_le_of_ne (Fin.le_last x) hx_last
        · have hlast_mem : Fin.last w ∈ c.boundaries.erase 0 :=
            Finset.mem_erase.mpr ⟨h0_ne_last.symm, c.getLast_mem⟩
          rw [Finset.card_erase_of_mem hlast_mem, Finset.card_erase_of_mem c.zero_mem, hc]
          omega
      invFun := fun ⟨S, hS⟩ ↦ by
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
        have h0S : (0 : Fin (w + 1)) ∉ S := fun h ↦ lt_irrefl _ (Finset.mem_Ioo.mp (hS_sub h)).1
        have hlastS : Fin.last w ∉ S := fun h ↦ lt_irrefl _ (Finset.mem_Ioo.mp (hS_sub h)).2
        have h0_ins : (0 : Fin (w + 1)) ∉ insert (Fin.last w) S := by
          rw [Finset.mem_insert, not_or]; exact ⟨h0_ne_last, h0S⟩
        refine ⟨⟨insert 0 (insert (Fin.last w) S), Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
        rw [Finset.card_insert_of_notMem h0_ins, Finset.card_insert_of_notMem hlastS, hS_card]
        omega
      left_inv := fun ⟨c, _⟩ ↦ by
        ext1
        apply CompositionAsSet.ext
        dsimp only
        have hlast_mem : Fin.last w ∈ c.boundaries.erase 0 :=
          Finset.mem_erase.mpr ⟨h0_ne_last.symm, c.getLast_mem⟩
        rw [Finset.insert_erase hlast_mem, Finset.insert_erase c.zero_mem]
      right_inv := fun ⟨S, hS⟩ ↦ by
        obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp hS
        have h0S : (0 : Fin (w + 1)) ∉ S := fun h ↦ lt_irrefl _ (Finset.mem_Ioo.mp (hS_sub h)).1
        have hlastS : Fin.last w ∉ S := fun h ↦ lt_irrefl _ (Finset.mem_Ioo.mp (hS_sub h)).2
        have h0_ins : (0 : Fin (w + 1)) ∉ insert (Fin.last w) S := by
          rw [Finset.mem_insert, not_or]; exact ⟨h0_ne_last, h0S⟩
        ext1
        dsimp only
        rw [Finset.erase_insert h0_ins, Finset.erase_insert hlastS] }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_coe, Finset.card_powersetCard]
  have hcard_Ioo : (Finset.Ioo (0 : Fin (w + 1)) (Fin.last w)).card = w - 1 := by
    rw [Fin.card_Ioo]
    simp
  rw [hcard_Ioo]

/-- Vanishing of `c(u, ℓ + 1, s)` when `u < (ℓ + 1) * s`. -/
theorem card_compositionsPartsGeCard_eq_zero {u ℓ s : ℕ} (hu : u < (ℓ + 1) * s) :
    (compositionsPartsGeCard u (ℓ + 1) s).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  simp only [compositionsPartsGeCard_def, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨hlen, hge⟩ := hc
  have hsum := mul_length_le_sum_of_ge c.blocks (ℓ + 1) hge
  rw [c.blocks_sum, c.blocks_length, hlen] at hsum
  omega

/-! ### 2. Counting $\ell$-strong Schreier sets of fixed size -/

/-- Sum formula for $|\mathcal{B}_{n, \ell, m}|$ when `2 ≤ m`:
$|\mathcal{B}_{n, \ell, m}| = \sum_{i = \ell m - \ell + 1}^{n - 1} \binom{n - i - 1}{m - 2}$. -/
theorem card_strongSchreierCardFinset_eq_sum {n ℓ m : ℕ} (hm : 2 ≤ m) :
    (strongSchreierCardFinset n ℓ m).card =
      ∑ i ∈ Finset.Ico (ℓ * (m - 1) + 1) n, (n - i - 1).choose (m - 2) := by
  let a := ℓ * (m - 1) + 1
  have hsplit : strongSchreierCardFinset n ℓ m =
      (Finset.Ico a n).biUnion fun i ↦
        ((Finset.Ioo i n).powersetCard (m - 2)).image fun S ↦ insert i (insert n S) := by
    ext B
    simp only [strongSchreierCardFinset_def, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hnB, hcard, hSch⟩
      have hne : B.Nonempty := ⟨n, hnB⟩
      let i := B.min' hne
      have hiB : i ∈ B := Finset.min'_mem B hne
      have hai : a ≤ i := by
        have h1 := hSch hne
        rw [hcard] at h1
        exact h1
      have hin : i < n := by
        have hle := Finset.min'_le B n hnB
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hB1 : B = {n} := by
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2 ?_, fun hx ↦ hx ▸ hnB⟩
          exact heq ▸ Finset.min'_le B x hx
        rw [hB1, Finset.card_singleton] at hcard
        omega
      have hn_er : n ∈ B.erase i := Finset.mem_erase.mpr ⟨hin.ne', hnB⟩
      refine ⟨i, ⟨hai, hin⟩, (B.erase i).erase n, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨hx_n, hx_er⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx_i, hxB⟩ := Finset.mem_erase.mp hx_er
        exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne (Finset.min'_le B x hxB) hx_i.symm,
          lt_of_le_of_ne (Finset.mem_Icc.mp (hsub hxB)).2 hx_n⟩
      · rw [Finset.card_erase_of_mem hn_er, Finset.card_erase_of_mem hiB, hcard]
        omega
      · rw [Finset.insert_erase hn_er, Finset.insert_erase hiB]
    · rintro ⟨i, ⟨hai, hin⟩, S, ⟨hS_sub, hS_card⟩, rfl⟩
      have hiS : i ∉ S := fun h ↦ lt_irrefl i (Finset.mem_Ioo.mp (hS_sub h)).1
      have hnS : n ∉ S := fun h ↦ lt_irrefl n (Finset.mem_Ioo.mp (hS_sub h)).2
      have hi_ins : i ∉ insert n S := by
        rw [Finset.mem_insert, not_or]; exact ⟨hin.ne, hiS⟩
      have hB_card : (insert i (insert n S)).card = m := by
        rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hnS, hS_card]
        omega
      have hB_ne : (insert i (insert n S)).Nonempty := Finset.insert_nonempty _ _
      have hB_min : (insert i (insert n S)).min' hB_ne = i := by
        refine le_antisymm (Finset.min'_le _ i (Finset.mem_insert_self _ _)) ?_
        refine Finset.le_min' _ _ _ fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · rcases Finset.mem_insert.mp hx' with rfl | hxS
          · exact hin.le
          · exact (Finset.mem_Ioo.mp (hS_sub hxS)).1.le
      refine ⟨fun x hx ↦ ?_, Finset.mem_insert_of_mem (Finset.mem_insert_self n S),
        hB_card, fun _ ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨by omega, hin.le⟩
        · rcases Finset.mem_insert.mp hx' with rfl | hxS
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · obtain ⟨hix, hxn⟩ := Finset.mem_Ioo.mp (hS_sub hxS)
            exact Finset.mem_Icc.mpr ⟨by omega, hxn.le⟩
      · rw [hB_card, hB_min]
        exact hai
  have hdisj : (Finset.Ico a n : Set ℕ).PairwiseDisjoint fun i ↦
      ((Finset.Ioo i n).powersetCard (m - 2)).image fun S ↦ insert i (insert n S) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun B hBi hBj ↦ ?_
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hBi
    obtain ⟨S₂, hS₂, heq⟩ := Finset.mem_image.mp hBj
    have hS₁_sub := (Finset.mem_powersetCard.mp hS₁).1
    have hS₂_sub := (Finset.mem_powersetCard.mp hS₂).1
    have hin_j : j < n := (Finset.mem_Ico.mp hj).2
    have hmin₁ : (insert i (insert n S₁)).min' (Finset.insert_nonempty _ _) = i := by
      refine le_antisymm (Finset.min'_le _ i (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hxS
        · exact (Finset.mem_Ico.mp hi).2.le
        · exact (Finset.mem_Ioo.mp (hS₁_sub hxS)).1.le
    have hmin₂ : (insert j (insert n S₂)).min' (Finset.insert_nonempty _ _) = j := by
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hxS
        · exact hin_j.le
        · exact (Finset.mem_Ioo.mp (hS₂_sub hxS)).1.le
    have : i = j := by
      rw [← hmin₁, ← hmin₂]
      congr 1
      exact heq.symm
    exact hij this
  rw [hsplit, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := (Finset.mem_Ico.mp hi).2
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ insert i (insert n S))
      ((Finset.Ioo i n).powersetCard (m - 2)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).1
    have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).1
    have her : ∀ S : Finset ℕ, S ⊆ Finset.Ioo i n →
        ((insert i (insert n S)).erase i).erase n = S := by
      intro S hsub
      have hiS : i ∉ insert n S := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hin.ne, fun h ↦ lt_irrefl i (Finset.mem_Ioo.mp (hsub h)).1⟩
      rw [Finset.erase_insert hiS,
        Finset.erase_insert fun h ↦ lt_irrefl n (Finset.mem_Ioo.mp (hsub h)).2]
    have h1 := her S₁ hsub₁
    have h2 := her S₂ hsub₂
    change insert i (insert n S₁) = insert i (insert n S₂) at heq
    rw [heq] at h1
    exact h1.symm.trans h2
  rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Nat.card_Ioo]

/-! ### 3. Composition cardinality identities -/

/-- Fixed-cardinality $\ell$-strong Schreier composition identity: for all $1 \le m$, $1 \le n$,
and $\ell \ge 0$, $|\mathcal{B}_{n, \ell, m}| = c(n + \ell, \ell + 1, m)$. -/
theorem card_strongSchreierCardFinset {n ℓ m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (strongSchreierCardFinset n ℓ m).card = (compositionsPartsGeCard (n + ℓ) (ℓ + 1) m).card := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : strongSchreierCardFinset n ℓ 1 = {{n}} := by
      ext B
      simp only [strongSchreierCardFinset_def, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hnB, hcard, _⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [Finset.mem_singleton.mp hnB]
      · rintro rfl
        exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩),
          Finset.mem_singleton_self n, Finset.card_singleton n,
          isStrongSchreier_singleton_iff.mpr hn⟩
    rw [h1, Finset.card_singleton, card_compositionsPartsGeCard le_rfl (by omega)]
    simp
  · have hm_sub : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hmul : (ℓ + 1) * m = ℓ * m + m := by rw [Nat.add_mul, one_mul]
    have ha : ℓ * (m - 1) + 1 = ℓ * m + 1 - ℓ := by
      have : ℓ * m = ℓ * (m - 1) + ℓ := by
        conv_lhs => rw [← hm_sub, Nat.mul_succ]
      omega
    by_cases hfeas : (ℓ + 1) * m ≤ n + ℓ
    · rw [card_strongSchreierCardFinset_eq_sum hm2, card_compositionsPartsGeCard hm hfeas]
      have hreindex :
          ∑ i ∈ Finset.Ico (ℓ * (m - 1) + 1) n, (n - i - 1).choose (m - 2) =
            ∑ j ∈ Finset.range (n + ℓ - ℓ * m - 1), j.choose (m - 2) := by
        refine Finset.sum_nbij' (fun i ↦ n - i - 1) (fun j ↦ n - j - 1) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_range]
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Ico]
          omega
        · intro i hi
          rw [Finset.mem_Ico] at hi
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          omega
        · intro _ _
          rfl
      rw [hreindex]
      have hN : n + ℓ - ℓ * m - 1 = (n + ℓ - ℓ * m - 2) + 1 := by omega
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hN, hm1, sum_range_succ_choose]
    · push Not at hfeas
      rw [card_compositionsPartsGeCard_eq_zero hfeas, card_strongSchreierCardFinset_eq_sum hm2]
      have hℓm : ℓ * m = ℓ * (m - 1) + ℓ := by
        conv_lhs => rw [← hm_sub, Nat.mul_succ]
      refine Finset.sum_eq_zero fun i hi ↦ Nat.choose_eq_zero_of_lt ?_
      rw [Finset.mem_Ico] at hi
      omega

/-- Total $\ell$-strong Schreier composition identity: for all $1 \le n$ and $\ell \ge 0$,
$|\mathcal{B}_{n, \ell}| = c(n + \ell, \ell + 1)$. -/
theorem card_strongSchreierFinset {n ℓ : ℕ} (hn : 1 ≤ n) :
    (strongSchreierFinset n ℓ).card = (compositionsPartsGe (n + ℓ) (ℓ + 1)).card := by
  have h1 : strongSchreierFinset n ℓ =
      (Finset.Icc 1 (n + ℓ)).biUnion fun m ↦ strongSchreierCardFinset n ℓ m := by
    ext B
    simp only [strongSchreierFinset_def, strongSchreierCardFinset_def, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hnB, hSch⟩
      have hne : B.Nonempty := ⟨n, hnB⟩
      have hcard_le : B.card ≤ n :=
        (Finset.card_le_card hsub).trans (by simp)
      refine ⟨B.card, ⟨hne.card_pos, by omega⟩, hsub, hnB, rfl, hSch⟩
    · rintro ⟨_, _, hsub, hnB, _, hSch⟩
      exact ⟨hsub, hnB, hSch⟩
  have hdisj1 : (Finset.Icc 1 (n + ℓ) : Set ℕ).PairwiseDisjoint
      fun m ↦ strongSchreierCardFinset n ℓ m := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun B hBa hBb ↦ ?_
    simp only [strongSchreierCardFinset_def, Finset.mem_filter] at hBa hBb
    omega
  have h2 : compositionsPartsGe (n + ℓ) (ℓ + 1) =
      (Finset.Icc 1 (n + ℓ)).biUnion fun m ↦ compositionsPartsGeCard (n + ℓ) (ℓ + 1) m := by
    ext c
    simp only [compositionsPartsGe_def, compositionsPartsGeCard_def, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hge
      have hpos : 0 < c.length := c.length_pos_iff.mpr (by omega)
      refine ⟨c.length, ⟨hpos, c.length_le⟩, rfl, hge⟩
    · rintro ⟨_, _, _, hge⟩
      exact hge
  have hdisj2 : (Finset.Icc 1 (n + ℓ) : Set ℕ).PairwiseDisjoint
      fun m ↦ compositionsPartsGeCard (n + ℓ) (ℓ + 1) m := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun c hca hcb ↦ ?_
    simp only [compositionsPartsGeCard_def, Finset.mem_filter] at hca hcb
    omega
  rw [h1, Finset.card_biUnion hdisj1, h2, Finset.card_biUnion hdisj2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact card_strongSchreierCardFinset hn (Finset.mem_Icc.mp hm).1

/-! ### 4. Sample cardinality checks -/

/-- Sanity checks on $\ell$-strong Schreier counts $|\mathcal{B}_{n, \ell}|$ and
$|\mathcal{B}_{n, \ell, m}|$. -/
theorem strongSchreier_sample_checks :
    (strongSchreierFinset 5 1).card = 5 ∧
    (strongSchreierFinset 6 2).card = 4 ∧
    (strongSchreierCardFinset 6 1 3).card = 3 := by
  decide

end Papers.arxiv_2311_01926
