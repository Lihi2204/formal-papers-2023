module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruizhong Wei, "Combinatorial Analysis of
   Coded Caching Schemes", arXiv:2311.15178 (v1), https://arxiv.org/abs/2311.15178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2311_15178.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Basic Optimality Bounds and Concrete Constructions for Placement Delivery Arrays

Exact values of the minimum delivery packet count $s(F, K, Z)$ in boundary regimes, structural
disjointness for regular PDAs, the two-user formula $s(F, 2, Z)$, the general ceiling lower bound
$s(F, K, Z) \ge \lceil K(F - Z) / (Z + 1) \rceil$, and optimal concrete constructions.

## Main declarations

* `Papers.arxiv_2311_15178.minPackets_zero`, `Papers.arxiv_2311_15178.minPackets_self`,
  `Papers.arxiv_2311_15178.minPackets_sub_one`,
  `Papers.arxiv_2311_15178.minPackets_sub_one_eq_ceil`,
  `Papers.arxiv_2311_15178.minPackets_sub_of_mul_le`,
  `Papers.arxiv_2311_15178.minPackets_zero_cols`: exact values of
  $s(F, K, Z)$ for $Z = 0$, $Z = F$, $Z = F - 1$, $Z = F - t$ with $tK \le F$, and $K = 0$.
* `Papers.arxiv_2311_15178.example24Left`, `Papers.arxiv_2311_15178.isPDA_example24Left`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example24Left`,
  `Papers.arxiv_2311_15178.example24Right`,
  `Papers.arxiv_2311_15178.isPDA_example24Right`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example24Right`: optimal
  $3$-$\mathrm{PDA}(4, 10, 3)$ and $2$-$\mathrm{PDA}(8, 4, 6)$ arrays.
* `Papers.arxiv_2311_15178.regularPDA_upper_subarray_disjoint`: symbols in the first column of a
  regular
  $\mathrm{PDA}(F, K, Z)$ cannot reappear in the upper $(F - Z) \times K$ sub-array.
* `Papers.arxiv_2311_15178.minPackets_two_ge`, `Papers.arxiv_2311_15178.minPackets_two_lt`,
  `Papers.arxiv_2311_15178.minPackets_two`: exact determination of $s(F, 2, Z)$ for all $Z \le F$.
* `Papers.arxiv_2311_15178.card_eq_of_symFreq_eq_succ`,
  `Papers.arxiv_2311_15178.isOptimalPDA_of_symFreq_eq_succ`:
  optimality of any $\mathrm{PDA}(F, K, Z)$ in which every symbol appears $Z + 1$ times.
* `Papers.arxiv_2311_15178.card_ge_ceil_of_isPDA`,
  `Papers.arxiv_2311_15178.ceil_div_le_minPackets`,
  `Papers.arxiv_2311_15178.card_ge_natCeil_of_isPDA`,
  `Papers.arxiv_2311_15178.natCeil_le_minPackets`,
  `Papers.arxiv_2311_15178.isOptimalPDA_of_isRPDA`: the ceiling lower bound on $|S|$ and $s(F, K,
  Z)$, and
  optimality of every $\mathrm{RPDA}(F, K, Z)$.
* `Papers.arxiv_2311_15178.diagOnePDA`, `Papers.arxiv_2311_15178.diagOnePDA_symm`,
  `Papers.arxiv_2311_15178.isPDA_diagOnePDA`,
  `Papers.arxiv_2311_15178.isRPDA_diagOnePDA`,
  `Papers.arxiv_2311_15178.isOptimalPDA_diagOnePDA`,
  `Papers.arxiv_2311_15178.minPackets_diag_one`: explicit symmetric upper-triangular
  $\mathrm{RPDA}(F, F, 1)$
  and proof that $s(F, F, 1) = F(F - 1) / 2$.
* `Papers.arxiv_2311_15178.example211`, `Papers.arxiv_2311_15178.isPDA_example211`,
  `Papers.arxiv_2311_15178.isRPDA_example211`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example211`: optimal
  $4$-$\mathrm{PDA}(4, 6, 2)$ in which every symbol has frequency $3$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`), Section 2
(`\label{s.PDA}`, lines 270–434):
* Lemma `\label{l.simple}` (lines 270–291): `Papers.arxiv_2311_15178.minPackets_zero`,
  `Papers.arxiv_2311_15178.minPackets_self`, `Papers.arxiv_2311_15178.minPackets_sub_one`,
  `Papers.arxiv_2311_15178.minPackets_sub_one_eq_ceil`,
  `Papers.arxiv_2311_15178.minPackets_sub_of_mul_le`,
  `Papers.arxiv_2311_15178.minPackets_zero_cols`.
* Example `\label{e.2-3}` (lines 296–335): `Papers.arxiv_2311_15178.example24Left`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example24Left`,
  `Papers.arxiv_2311_15178.example24Right`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example24Right`.
* Lemma `\label{l.upsub}` (lines 348–355):
  `Papers.arxiv_2311_15178.regularPDA_upper_subarray_disjoint`.
* Lemma `\label{l.k=2}` (lines 357–368): `Papers.arxiv_2311_15178.minPackets_two_ge`,
  `Papers.arxiv_2311_15178.minPackets_two_lt`, `Papers.arxiv_2311_15178.minPackets_two`.
* Corollary 2.9 (lines 386–388, following Lemma 2.8
  `Papers.arxiv_2311_15178.symFreq_le_succ_empty`):
  `Papers.arxiv_2311_15178.card_eq_of_symFreq_eq_succ`,
  `Papers.arxiv_2311_15178.isOptimalPDA_of_symFreq_eq_succ`.
* Theorem `\label{t.lowbound}` (lines 392–401): `Papers.arxiv_2311_15178.card_ge_ceil_of_isPDA`,
  `Papers.arxiv_2311_15178.ceil_div_le_minPackets`,
  `Papers.arxiv_2311_15178.isOptimalPDA_of_isRPDA`.
* Lemma `\label{l.z=1}` (lines 407–414): `Papers.arxiv_2311_15178.diagOnePDA`,
  `Papers.arxiv_2311_15178.isRPDA_diagOnePDA`, `Papers.arxiv_2311_15178.minPackets_diag_one`.
* Example `\label{e.2}` (lines 418–434): `Papers.arxiv_2311_15178.example211`,
  `Papers.arxiv_2311_15178.isRPDA_example211`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example211`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section Helpers

private lemma add_div_le_iff (a d n : ℕ) : (a + d) / (d + 1) ≤ n ↔ a ≤ n * (d + 1) := by
  rw [Nat.lt_add_one_iff.symm, Nat.div_lt_iff_lt_mul (Nat.succ_pos d), Nat.add_one_mul]
  simp only [Nat.succ_eq_add_one]
  omega

private lemma natCeil_div_succ_eq (a d : ℕ) :
    Nat.ceil ((a : ℚ) / ((d + 1 : ℕ) : ℚ)) = (a + d) / (d + 1) := by
  have hiff : ∀ n : ℕ, Nat.ceil ((a : ℚ) / ((d + 1 : ℕ) : ℚ)) ≤ n ↔ (a + d) / (d + 1) ≤ n := by
    intro n
    rw [Nat.ceil_le, div_le_iff₀ (by positivity), add_div_le_iff]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

private lemma card_filter_eq_of_map_fin {F m : ℕ} (P : Fin F → Prop) [DecidablePred P]
    (f : Fin m → Fin F) (hf : Function.Injective f)
    (hiff : ∀ j : Fin F, P j ↔ ∃ i : Fin m, f i = j) :
    (Finset.univ.filter P).card = m := by
  have hmap : Finset.univ.filter P = Finset.univ.map ⟨f, hf⟩ := by
    ext j
    simp [hiff]
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_isNone_eq_sub_of_card_isSome {F K t : ℕ} {S : Type*}
    (R : Fin F → Fin K → Option S) (k : Fin K) (ht : t ≤ F)
    (hsome : (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome).card = t) :
    (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone).card = F - t := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun j : Fin F ↦ (R j k).isNone
  have hneg :
      (Finset.univ.filter fun j : Fin F ↦ ¬(R j k).isNone) =
        (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome) := by
    ext j
    simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
  rw [hneg, hsome, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma card_biUnion_toFinset_col {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (k : Fin K)
    (J : Finset (Fin F)) (hJ : ∀ j ∈ J, (R j k).isSome) :
    (J.biUnion fun j ↦ (R j k).toFinset).card = J.card := by
  rw [Finset.card_biUnion]
  · have h1 : ∀ j ∈ J, (R j k).toFinset.card = 1 := by
      intro j hj
      rcases Option.isSome_iff_exists.mp (hJ j hj) with ⟨t, ht⟩
      simp [ht]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Option.mem_toFinset] at ht₁ ht₂
    exact hne (hR.col_inj ht₁ ht₂)

private lemma card_filled_col_le_card {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) (k : Fin K) :
    F - Z ≤ Fintype.card S := by
  classical
  let J : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ (R j k).isSome
  have hJ : ∀ j ∈ J, (R j k).isSome := fun j hj ↦ (Finset.mem_filter.mp hj).2
  calc
    F - Z = J.card := (hR.card_filled_col hZ k).symm
    _ = (J.biUnion fun j ↦ (R j k).toFinset).card := (card_biUnion_toFinset_col hR k J hJ).symm
    _ ≤ Fintype.card S := Finset.card_le_univ _

private lemma mul_sub_le_succ_mul_card {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    K * (F - Z) ≤ Fintype.card S * (Z + 1) := by
  classical
  calc
    K * (F - Z) = ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i :=
      (sum_mul_freqCount_eq hR hZ).symm
    _ ≤ ∑ i ∈ Finset.Icc 1 (Z + 1), (Z + 1) * freqCount R i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hi).2
    _ = (Z + 1) * ∑ i ∈ Finset.Icc 1 (Z + 1), freqCount R i :=
      (Finset.mul_sum _ _ _).symm
    _ = (Z + 1) * (usedSymbols R).card := by
      rw [sum_freqCount_eq_card hR]
    _ ≤ (Z + 1) * Fintype.card S :=
      Nat.mul_le_mul_left _ (card_usedSymbols_le R)
    _ = Fintype.card S * (Z + 1) :=
      Nat.mul_comm _ _

end Helpers

section BoundaryCases

/-- When `Z = 0` (no cached packets), the minimum number of delivery packets is `F * K`. -/
theorem minPackets_zero (F K : ℕ) : minPackets F K 0 (Nat.zero_le F) = F * K := by
  apply le_antisymm
  · let R : Fin F → Fin K → Option (Fin F × Fin K) := fun j k ↦ some (j, k)
    have hR : IsPDA F K 0 R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        have hemp : (Finset.univ.filter fun j : Fin F ↦ (R j k).isNone) = ∅ := by ext j; simp [R]
        rw [hemp, Finset.card_empty]
      · intro j k₁ k₂ t h₁ h₂
        simp only [R, Option.some.injEq] at h₁ h₂
        exact congrArg Prod.snd (h₁.trans h₂.symm)
      · intro k j₁ j₂ t h₁ h₂
        simp only [R, Option.some.injEq] at h₁ h₂
        exact congrArg Prod.fst (h₁.trans h₂.symm)
      · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
        simp only [R, Option.some.injEq] at h₁ h₂
        exact False.elim (hne (h₁.trans h₂.symm))
    simpa [Fintype.card_prod] using minPackets_le_of_isPDA (Nat.zero_le F) hR
  · rcases minPackets_spec F K 0 (Nat.zero_le F) with ⟨R, hR⟩
    simpa [Nat.mul_comm] using mul_sub_le_succ_mul_card hR (Nat.zero_le F)

/-- When `Z = F` (every file is fully cached), zero delivery packets are needed. -/
theorem minPackets_self (F K : ℕ) : minPackets F K F (le_refl F) = 0 := by
  let R : Fin F → Fin K → Option (Fin 0) := fun _ _ ↦ none
  have hR : IsPDA F K F R :=
    ⟨fun _ ↦ by simp [R], fun _ _ _ _ h ↦ by simp [R] at h,
      fun _ _ _ _ h ↦ by simp [R] at h, fun _ _ _ _ _ _ h ↦ by simp [R] at h⟩
  simpa using minPackets_le_of_isPDA (le_refl F) hR

/-- When `Z = F - 1` and `1 ≤ F`, the minimum number of delivery packets is `(K + F - 1) / F`. -/
theorem minPackets_sub_one (F K : ℕ) (hF : 1 ≤ F) :
    minPackets F K (F - 1) (Nat.sub_le F 1) = (K + F - 1) / F := by
  apply le_antisymm
  · have hdiv_lt : ∀ k : Fin K, k.val / F < (K + F - 1) / F := by
      intro k
      have hk1 : k.val ≤ K - 1 := by omega
      have hle : k.val / F ≤ (K - 1) / F := Nat.div_le_div_right hk1
      have hadd : (K + F - 1) / F = (K - 1) / F + 1 := by
        have heq : K + F - 1 = (K - 1) + F := by omega
        rw [heq, Nat.add_div_right _ hF]
      omega
    let R : Fin F → Fin K → Option (Fin ((K + F - 1) / F)) :=
      fun j k ↦ if j.val = k.val % F then some ⟨k.val / F, hdiv_lt k⟩ else none
    have hsome_iff : ∀ j : Fin F, ∀ k : Fin K, ∀ t : Fin ((K + F - 1) / F),
        R j k = some t ↔ j.val = k.val % F ∧ k.val / F = t.val := by
      intro j k t
      dsimp only [R]
      by_cases hm : j.val = k.val % F
      · rw [ite_eq_left hm, Option.some.injEq, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨hm, h⟩, fun h ↦ h.2⟩
      · rw [ite_eq_right hm]
        simp [hm]
    have hR : IsPDA F K (F - 1) R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        refine card_isNone_eq_sub_of_card_isSome R k hF ?_
        let f : Fin 1 → Fin F := fun _ ↦ ⟨k.val % F, Nat.mod_lt k.val hF⟩
        have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
        refine card_filter_eq_of_map_fin (fun j : Fin F ↦ (R j k).isSome) f hf fun j ↦ ?_
        dsimp only [R, f]
        constructor
        · intro hj
          by_cases hmod : j.val = k.val % F
          · exact ⟨⟨0, by decide⟩, Fin.ext hmod.symm⟩
          · rw [ite_eq_right hmod] at hj
            simp at hj
        · rintro ⟨_, rfl⟩
          rw [ite_eq_left rfl]
          rfl
      · intro j k₁ k₂ t h₁ h₂
        obtain ⟨hm₁, hq₁⟩ := (hsome_iff j k₁ t).mp h₁
        obtain ⟨hm₂, hq₂⟩ := (hsome_iff j k₂ t).mp h₂
        exact Fin.ext (by
          rw [← Nat.div_add_mod k₁.val F, ← Nat.div_add_mod k₂.val F, hq₁, hq₂, ← hm₁, hm₂])
      · intro k j₁ j₂ t h₁ h₂
        exact Fin.ext (((hsome_iff j₁ k t).mp h₁).1.trans ((hsome_iff j₂ k t).mp h₂).1.symm)
      · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
        obtain ⟨hm₁, hq₁⟩ := (hsome_iff j₁ k₁ t).mp h₁
        obtain ⟨hm₂, hq₂⟩ := (hsome_iff j₂ k₂ t).mp h₂
        have hj_ne : j₁.val ≠ j₂.val := by
          intro hjeq
          have hk_eq : k₁ = k₂ := Fin.ext (by
            rw [← Nat.div_add_mod k₁.val F, ← Nat.div_add_mod k₂.val F, hq₁, hq₂, ← hm₁, hjeq, hm₂])
          exact hne (Prod.ext (Fin.ext hjeq) hk_eq)
        have hne₁ : j₁.val ≠ k₂.val % F := fun h ↦ hj_ne (h.trans hm₂.symm)
        have hne₂ : j₂.val ≠ k₁.val % F := fun h ↦ hj_ne (hm₁.trans h.symm)
        simp [R, hne₁, hne₂]
    simpa using minPackets_le_of_isPDA (Nat.sub_le F 1) hR
  · rcases minPackets_spec F K (F - 1) (Nat.sub_le F 1) with ⟨R, hR⟩
    have hmul : K * (F - (F - 1)) ≤ minPackets F K (F - 1) (Nat.sub_le F 1) * ((F - 1) + 1) := by
      simpa using mul_sub_le_succ_mul_card hR (Nat.sub_le F 1)
    have hK_le : K ≤ minPackets F K (F - 1) (Nat.sub_le F 1) * ((F - 1) + 1) := by
      rwa [(by omega : F - (F - 1) = 1), mul_one] at hmul
    have hdiv := (add_div_le_iff K (F - 1) (minPackets F K (F - 1) (Nat.sub_le F 1))).mpr hK_le
    rwa [(by omega : K + (F - 1) = K + F - 1), (by omega : (F - 1) + 1 = F)] at hdiv

/-- Rational ceiling form of `minPackets_sub_one`: `s(F, K, F - 1) = ⌈K / F⌉` for `1 ≤ F`. -/
theorem minPackets_sub_one_eq_ceil (F K : ℕ) (hF : 1 ≤ F) :
    minPackets F K (F - 1) (Nat.sub_le F 1) = Nat.ceil ((K : ℚ) / (F : ℚ)) := by
  rw [minPackets_sub_one F K hF]
  have hceil := natCeil_div_succ_eq K (F - 1)
  have hF_eq : ((F - 1 + 1 : ℕ) : ℚ) = (F : ℚ) := by exact_mod_cast (by omega : F - 1 + 1 = F)
  rw [hF_eq, (by omega : K + (F - 1) = K + F - 1), (by omega : F - 1 + 1 = F)] at hceil
  exact hceil.symm

/-- When `K = 0` (no users), zero delivery packets are needed for any `Z ≤ F`. -/
theorem minPackets_zero_cols (F Z : ℕ) (hZ : Z ≤ F) : minPackets F 0 Z hZ = 0 := by
  let R : Fin F → Fin 0 → Option (Fin 0) := fun _ k ↦ Fin.elim0 k
  have hR : IsPDA F 0 Z R :=
    ⟨fun k ↦ Fin.elim0 k, fun _ k₁ ↦ Fin.elim0 k₁, fun k ↦ Fin.elim0 k, fun _ _ k₁ ↦ Fin.elim0 k₁⟩
  have hle := minPackets_le_of_isPDA hZ hR
  simp only [Fintype.card_fin] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- When `1 ≤ K` and `t * K ≤ F`, the minimum number of delivery packets for `Z = F - t` is `t`. -/
theorem minPackets_sub_of_mul_le (F K t : ℕ) (hK : 1 ≤ K) (h : t * K ≤ F) :
    minPackets F K (F - t) (Nat.sub_le F t) = t := by
  have ht_le : t ≤ F := by
    calc
      t = t * 1 := (mul_one t).symm
      _ ≤ t * K := Nat.mul_le_mul_left t hK
      _ ≤ F := h
  apply le_antisymm
  · let R : Fin F → Fin K → Option (Fin t) :=
      fun j k ↦
        if hj : t * k.val ≤ j.val ∧ j.val < t * k.val + t then
          some ⟨j.val - t * k.val, by omega⟩
        else
          none
    have hsome_iff : ∀ j : Fin F, ∀ k : Fin K, ∀ x : Fin t,
        R j k = some x ↔ t * k.val ≤ j.val ∧ j.val < t * k.val + t ∧ j.val - t * k.val = x.val := by
      intro j k x
      dsimp only [R]
      by_cases hc : t * k.val ≤ j.val ∧ j.val < t * k.val + t
      · rw [dite_eq_left hc, Option.some.injEq, Fin.ext_iff]
        exact ⟨fun hv ↦ ⟨hc.1, hc.2, hv⟩, fun hv ↦ hv.2.2⟩
      · rw [dite_eq_right hc]
        exact ⟨(by intro h; cases h), fun h ↦ False.elim (hc ⟨h.1, h.2.1⟩)⟩
    have hR : IsPDA F K (F - t) R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        refine card_isNone_eq_sub_of_card_isSome R k ht_le ?_
        have hk_bound : t * k.val + t ≤ F := by
          calc
            t * k.val + t = t * (k.val + 1) := by ring
            _ ≤ t * K := Nat.mul_le_mul_left t k.isLt
            _ ≤ F := h
        let f : Fin t → Fin F := fun r ↦ ⟨t * k.val + r.val, by omega⟩
        have hf : Function.Injective f := fun r₁ r₂ heq ↦
          Fin.ext (by have hv := Fin.mk.inj heq; omega)
        refine card_filter_eq_of_map_fin (fun j : Fin F ↦ (R j k).isSome) f hf fun j ↦ ?_
        dsimp only [R, f]
        constructor
        · intro hj
          by_cases hcond : t * k.val ≤ j.val ∧ j.val < t * k.val + t
          · exact ⟨⟨j.val - t * k.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rw [dite_eq_right hcond] at hj
            simp at hj
        · rintro ⟨r, rfl⟩
          have hcond : t * k.val ≤ t * k.val + r.val ∧ t * k.val + r.val < t * k.val + t :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
          rw [dite_eq_left hcond]
          rfl
      · intro j k₁ k₂ x h₁ h₂
        obtain ⟨hl₁, hr₁, hv₁⟩ := (hsome_iff j k₁ x).mp h₁
        obtain ⟨hl₂, hr₂, hv₂⟩ := (hsome_iff j k₂ x).mp h₂
        have ht_pos : 0 < t := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left ht_pos (by omega))
      · intro k j₁ j₂ x h₁ h₂
        obtain ⟨hl₁, _, hv₁⟩ := (hsome_iff j₁ k x).mp h₁
        obtain ⟨hl₂, _, hv₂⟩ := (hsome_iff j₂ k x).mp h₂
        exact Fin.ext (by omega)
      · intro j₁ j₂ k₁ k₂ x hne h₁ h₂
        obtain ⟨hl₁, hr₁, hv₁⟩ := (hsome_iff j₁ k₁ x).mp h₁
        obtain ⟨hl₂, hr₂, hv₂⟩ := (hsome_iff j₂ k₂ x).mp h₂
        have hk_ne : k₁.val ≠ k₂.val := by
          intro hkeq
          have hjeq : j₁ = j₂ := Fin.ext (by rw [hkeq] at hl₁ hv₁; omega)
          exact hne (Prod.ext hjeq (Fin.ext hkeq))
        have hstep : ∀ a b : Fin K, a.val < b.val → t * a.val + t ≤ t * b.val := by
          intro a b hab
          calc
            t * a.val + t = t * (a.val + 1) := by ring
            _ ≤ t * b.val := Nat.mul_le_mul_left t hab
        rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
        · have := hstep k₁ k₂ hlt
          dsimp only [R]
          rw [dite_eq_right (fun ⟨hb, _⟩ ↦ by omega), dite_eq_right (fun ⟨_, hb⟩ ↦ by omega)]
          exact ⟨rfl, rfl⟩
        · have := hstep k₂ k₁ hgt
          dsimp only [R]
          rw [dite_eq_right (fun ⟨_, hb⟩ ↦ by omega), dite_eq_right (fun ⟨hb, _⟩ ↦ by omega)]
          exact ⟨rfl, rfl⟩
    simpa using minPackets_le_of_isPDA (Nat.sub_le F t) hR
  · rcases minPackets_spec F K (F - t) (Nat.sub_le F t) with ⟨R, hR⟩
    have hle := card_filled_col_le_card hR (Nat.sub_le F t) ⟨0, hK⟩
    simp only [Fintype.card_fin] at hle
    omega

end BoundaryCases

section Examples24

/-- Optimal `3`-`PDA(4, 10, 3)` formed from `4 × 4` diagonal blocks. -/
def example24Left : Fin 4 → Fin 10 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ if j.val = k.val % 4 then k.val / 4 + 1 else 0

/-- `example24Left` is a valid `PDA(4, 10, 3)` over `Fin 3`. -/
theorem isPDA_example24Left : IsPDA 4 10 3 example24Left := by
  have hg : ∀ j : Fin 4, ∀ k : Fin 10,
      (if j.val = k.val % 4 then k.val / 4 + 1 else 0) ≤ 3 := by decide
  rw [example24Left, isPDA_ofNatGrid_iff hg]
  decide

/-- `example24Left` achieves the minimum packet count `s(4, 10, 3) = 3`. -/
theorem isOptimalPDA_example24Left : IsOptimalPDA 4 10 3 (by decide) example24Left := by
  refine IsOptimalPDA.of_le_minPackets isPDA_example24Left ?_
  rw [minPackets_sub_one 4 10 (by decide)]
  decide

/-- Optimal `2`-`PDA(8, 4, 6)` formed from disjoint `2`-row column blocks. -/
def example24Right : Fin 8 → Fin 4 → Option (Fin 2) :=
  ofNatGrid (s := 2) fun j k ↦ if j.val / 2 = k.val then j.val % 2 + 1 else 0

/-- `example24Right` is a valid `PDA(8, 4, 6)` over `Fin 2`. -/
theorem isPDA_example24Right : IsPDA 8 4 6 example24Right := by
  have hg : ∀ j : Fin 8, ∀ k : Fin 4,
      (if j.val / 2 = k.val then j.val % 2 + 1 else 0) ≤ 2 := by decide
  rw [example24Right, isPDA_ofNatGrid_iff hg]
  decide

/-- `example24Right` achieves the minimum packet count `s(8, 4, 6) = 2`. -/
theorem isOptimalPDA_example24Right : IsOptimalPDA 8 4 6 (by decide) example24Right := by
  refine IsOptimalPDA.of_le_minPackets isPDA_example24Right ?_
  have hmin : minPackets 8 4 6 (by decide) = 2 :=
    minPackets_sub_of_mul_le 8 4 2 (by decide) (by decide)
  rw [hmin]
  decide

end Examples24

section RegularAndTwoCols

/-- In a regular `PDA(F, K, Z)`, no entry in the upper `(F - Z) × K` sub-array outside the
first column equals any symbol `e i` from the first column. -/
theorem regularPDA_upper_subarray_disjoint {F K Z : ℕ} {S : Type*} {hK : 0 < K}
    {e : Fin (F - Z) ↪ S} {R : Fin F → Fin K → Option S}
    (hR : IsRegularPDA F K Z hK e R) {j : Fin F} (hj : j.val < F - Z)
    {k : Fin K} (hk : k ≠ ⟨0, hK⟩) (i : Fin (F - Z)) :
    R j k ≠ some (e i) := by
  intro hjk
  rcases isRegularPDA_def.mp hR with ⟨hpda, hcol0⟩
  let i' : Fin F := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le F Z)⟩
  have hi'_col0 : R i' ⟨0, hK⟩ = some (e i) := by
    have h0 := hcol0 i'
    rw [dite_eq_left i.isLt] at h0
    exact h0
  have hj_col0 : R j ⟨0, hK⟩ = some (e ⟨j.val, hj⟩) := by
    have h0 := hcol0 j
    rw [dite_eq_left hj] at h0
    exact h0
  have hne : (i', ⟨0, hK⟩) ≠ (j, k) := by
    intro heq
    exact hk (congrArg Prod.snd heq).symm
  have hempty : R j ⟨0, hK⟩ = none := hpda.rect_empty_right hne hi'_col0 hjk
  rw [hj_col0] at hempty
  cases hempty

private lemma fin_two_cases (k : Fin 2) : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by
  rcases k with ⟨_ | _ | n, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma isPDA_of_two_cols {F Z : ℕ} {S : Type*} (R : Fin F → Fin 2 → Option S)
    (hemp0 : (Finset.univ.filter fun j : Fin F ↦ (R j ⟨0, by decide⟩).isNone).card = Z)
    (hemp1 : (Finset.univ.filter fun j : Fin F ↦ (R j ⟨1, by decide⟩).isNone).card = Z)
    (hrow : ∀ j : Fin F, ∀ t : S,
      R j ⟨0, by decide⟩ = some t → R j ⟨1, by decide⟩ = some t → False)
    (hcol0 : ∀ j₁ j₂ : Fin F, ∀ t : S,
      R j₁ ⟨0, by decide⟩ = some t → R j₂ ⟨0, by decide⟩ = some t → j₁ = j₂)
    (hcol1 : ∀ j₁ j₂ : Fin F, ∀ t : S,
      R j₁ ⟨1, by decide⟩ = some t → R j₂ ⟨1, by decide⟩ = some t → j₁ = j₂)
    (hrect : ∀ j₁ j₂ : Fin F, ∀ t : S,
      R j₁ ⟨0, by decide⟩ = some t → R j₂ ⟨1, by decide⟩ = some t →
        R j₁ ⟨1, by decide⟩ = none ∧ R j₂ ⟨0, by decide⟩ = none) :
    IsPDA F 2 Z R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rcases fin_two_cases k with rfl | rfl
    · exact hemp0
    · exact hemp1
  · intro j k₁ k₂ t h₁ h₂
    rcases fin_two_cases k₁ with rfl | rfl <;> rcases fin_two_cases k₂ with rfl | rfl
    · rfl
    · exact False.elim (hrow j t h₁ h₂)
    · exact False.elim (hrow j t h₂ h₁)
    · rfl
  · intro k j₁ j₂ t h₁ h₂
    rcases fin_two_cases k with rfl | rfl
    · exact hcol0 j₁ j₂ t h₁ h₂
    · exact hcol1 j₁ j₂ t h₁ h₂
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    rcases fin_two_cases k₁ with rfl | rfl <;> rcases fin_two_cases k₂ with rfl | rfl
    · exact False.elim (hne (Prod.ext (hcol0 j₁ j₂ t h₁ h₂) rfl))
    · exact hrect j₁ j₂ t h₁ h₂
    · exact (hrect j₂ j₁ t h₂ h₁).symm
    · exact False.elim (hne (Prod.ext (hcol1 j₁ j₂ t h₁ h₂) rfl))

private def twoColGeArray (F Z : ℕ) (h : 2 * Z ≤ F) :
    Fin F → Fin 2 → Option (Fin (2 * F - 3 * Z)) :=
  fun j k ↦
    if k.val = 0 then
      if hj : j.val < F - Z then some ⟨j.val, by omega⟩ else none
    else
      if hj₁ : j.val < Z then none
      else if hj₂ : j.val < F - Z then some ⟨(F - Z) + (j.val - Z), by omega⟩
      else some ⟨j.val - (F - Z), by omega⟩

private lemma card_filter_ge_sub {F Z : ℕ} (hZ : Z ≤ F) (P : Fin F → Prop) [DecidablePred P]
    (hiff : ∀ j : Fin F, P j ↔ F - Z ≤ j.val) :
    (Finset.univ.filter P).card = Z := by
  let f : Fin Z → Fin F := fun r ↦ ⟨(F - Z) + r.val, by omega⟩
  have hf : Function.Injective f := fun r₁ r₂ heq ↦
    Fin.ext (by have hv := Fin.mk.inj heq; omega)
  refine card_filter_eq_of_map_fin P f hf fun j ↦ ?_
  rw [hiff]
  dsimp only [f]
  exact ⟨fun hge ↦ ⟨⟨j.val - (F - Z), by omega⟩, Fin.ext (by dsimp only; omega)⟩,
    fun ⟨r, hr⟩ ↦ by subst hr; dsimp only; omega⟩

private lemma card_filter_lt_self {F Z : ℕ} (hZ : Z ≤ F) (P : Fin F → Prop) [DecidablePred P]
    (hiff : ∀ j : Fin F, P j ↔ j.val < Z) :
    (Finset.univ.filter P).card = Z := by
  let f : Fin Z → Fin F := fun r ↦ ⟨r.val, by omega⟩
  have hf : Function.Injective f := fun r₁ r₂ heq ↦ Fin.ext (Fin.mk.inj heq)
  refine card_filter_eq_of_map_fin P f hf fun j ↦ ?_
  rw [hiff]
  dsimp only [f]
  exact ⟨fun hlt ↦ ⟨⟨j.val, hlt⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩

private lemma isPDA_twoColGeArray (F Z : ℕ) (h : 2 * Z ≤ F) :
    IsPDA F 2 Z (twoColGeArray F Z h) := by
  have hcol0_some : ∀ j : Fin F, ∀ t : Fin (2 * F - 3 * Z),
      twoColGeArray F Z h j ⟨0, by decide⟩ = some t ↔ j.val < F - Z ∧ j.val = t.val := by
    intro j t
    dsimp only [twoColGeArray]
    rw [ite_eq_left rfl]
    by_cases hj : j.val < F - Z
    · rw [dite_eq_left hj, Option.some.injEq, Fin.ext_iff]
      exact ⟨fun hv ↦ ⟨hj, hv⟩, fun hv ↦ hv.2⟩
    · rw [dite_eq_right hj]
      simp [hj]
  have hcol1_some : ∀ j : Fin F, ∀ t : Fin (2 * F - 3 * Z),
      twoColGeArray F Z h j ⟨1, by decide⟩ = some t →
        Z ≤ j.val ∧ (if j.val < F - Z then (F - Z) + (j.val - Z) = t.val
          else j.val - (F - Z) = t.val) := by
    intro j t ht
    dsimp only [twoColGeArray] at ht
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0))] at ht
    by_cases ha : j.val < Z
    · rw [dite_eq_left ha] at ht; cases ht
    · rw [dite_eq_right ha] at ht
      refine ⟨by omega, ?_⟩
      by_cases hb : j.val < F - Z
      · rw [dite_eq_left hb, Option.some.injEq, Fin.ext_iff] at ht
        rw [ite_eq_left hb]; exact ht
      · rw [dite_eq_right hb, Option.some.injEq, Fin.ext_iff] at ht
        rw [ite_eq_right hb]; exact ht
  apply isPDA_of_two_cols
  · refine card_filter_ge_sub (by omega) _ fun j ↦ ?_
    dsimp only [twoColGeArray]
    rw [ite_eq_left rfl]
    by_cases hlt : j.val < F - Z
    · rw [dite_eq_left hlt]; simp; omega
    · rw [dite_eq_right hlt]; simp; omega
  · refine card_filter_lt_self (by omega) _ fun j ↦ ?_
    dsimp only [twoColGeArray]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0))]
    by_cases ha : j.val < Z
    · rw [dite_eq_left ha]; simp [ha]
    · rw [dite_eq_right ha]
      by_cases hb : j.val < F - Z
      · rw [dite_eq_left hb]; simp [ha]
      · rw [dite_eq_right hb]; simp [ha]
  · intro j t h₁ h₂
    obtain ⟨hj, hv₁⟩ := (hcol0_some j t).mp h₁
    obtain ⟨_, hv₂⟩ := hcol1_some j t h₂
    rw [ite_eq_left hj] at hv₂
    omega
  · intro j₁ j₂ t h₁ h₂
    exact Fin.ext (((hcol0_some j₁ t).mp h₁).2.trans ((hcol0_some j₂ t).mp h₂).2.symm)
  · intro j₁ j₂ t h₁ h₂
    obtain ⟨ha₁, hv₁⟩ := hcol1_some j₁ t h₁
    obtain ⟨ha₂, hv₂⟩ := hcol1_some j₂ t h₂
    have := j₁.isLt; have := j₂.isLt
    by_cases hb₁ : j₁.val < F - Z <;> by_cases hb₂ : j₂.val < F - Z
    · rw [ite_eq_left hb₁] at hv₁; rw [ite_eq_left hb₂] at hv₂; exact Fin.ext (by omega)
    · rw [ite_eq_left hb₁] at hv₁; rw [ite_eq_right hb₂] at hv₂; omega
    · rw [ite_eq_right hb₁] at hv₁; rw [ite_eq_left hb₂] at hv₂; omega
    · rw [ite_eq_right hb₁] at hv₁; rw [ite_eq_right hb₂] at hv₂; exact Fin.ext (by omega)
  · intro j₁ j₂ t h₁ h₂
    obtain ⟨hlt₁, hv₁⟩ := (hcol0_some j₁ t).mp h₁
    obtain ⟨ha₂, hv₂⟩ := hcol1_some j₂ t h₂
    have := j₂.isLt
    by_cases hb₂ : j₂.val < F - Z
    · rw [ite_eq_left hb₂] at hv₂; omega
    · rw [ite_eq_right hb₂] at hv₂
      dsimp only [twoColGeArray]
      rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0)), ite_eq_left rfl,
        dite_eq_left (by omega : j₁.val < Z), dite_eq_right hb₂]
      exact ⟨rfl, rfl⟩

private def twoColLtArray (F Z : ℕ) (hZ : Z ≤ F) :
    Fin F → Fin 2 → Option (Fin (F - Z)) :=
  fun j k ↦
    if k.val = 0 then
      if hj : j.val < F - Z then some ⟨j.val, hj⟩ else none
    else
      if hj : Z ≤ j.val then some ⟨j.val - Z, by omega⟩ else none

private lemma isPDA_twoColLtArray (F Z : ℕ) (hZ : Z ≤ F) (hlt : F < 2 * Z) :
    IsPDA F 2 Z (twoColLtArray F Z hZ) := by
  have hFZ : F - Z ≤ Z := by omega
  have hcol0_some : ∀ j : Fin F, ∀ t : Fin (F - Z),
      twoColLtArray F Z hZ j ⟨0, by decide⟩ = some t ↔ j.val < F - Z ∧ j.val = t.val := by
    intro j t
    dsimp only [twoColLtArray]
    rw [ite_eq_left rfl]
    by_cases hj : j.val < F - Z
    · rw [dite_eq_left hj, Option.some.injEq, Fin.ext_iff]
      exact ⟨fun hv ↦ ⟨hj, hv⟩, fun hv ↦ hv.2⟩
    · rw [dite_eq_right hj]
      simp [hj]
  have hcol1_some : ∀ j : Fin F, ∀ t : Fin (F - Z),
      twoColLtArray F Z hZ j ⟨1, by decide⟩ = some t ↔ Z ≤ j.val ∧ j.val - Z = t.val := by
    intro j t
    dsimp only [twoColLtArray]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0))]
    by_cases hj : Z ≤ j.val
    · rw [dite_eq_left hj, Option.some.injEq, Fin.ext_iff]
      exact ⟨fun hv ↦ ⟨hj, hv⟩, fun hv ↦ hv.2⟩
    · rw [dite_eq_right hj]
      simp [hj]
  apply isPDA_of_two_cols
  · refine card_filter_ge_sub hZ _ fun j ↦ ?_
    dsimp only [twoColLtArray]
    rw [ite_eq_left rfl]
    by_cases hjlt : j.val < F - Z
    · rw [dite_eq_left hjlt]; simp; omega
    · rw [dite_eq_right hjlt]; simp; omega
  · refine card_filter_lt_self hZ _ fun j ↦ ?_
    dsimp only [twoColLtArray]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0))]
    by_cases hjge : Z ≤ j.val
    · rw [dite_eq_left hjge]; simp [hjge]
    · rw [dite_eq_right hjge]; simp; omega
  · intro j t h₁ h₂
    have := ((hcol0_some j t).mp h₁).1
    have := ((hcol1_some j t).mp h₂).1
    omega
  · intro j₁ j₂ t h₁ h₂
    exact Fin.ext (((hcol0_some j₁ t).mp h₁).2.trans ((hcol0_some j₂ t).mp h₂).2.symm)
  · intro j₁ j₂ t h₁ h₂
    obtain ⟨hge₁, hv₁⟩ := (hcol1_some j₁ t).mp h₁
    obtain ⟨hge₂, hv₂⟩ := (hcol1_some j₂ t).mp h₂
    exact Fin.ext (by omega)
  · intro j₁ j₂ t h₁ h₂
    have hlt₁ := ((hcol0_some j₁ t).mp h₁).1
    have hge₂ := ((hcol1_some j₂ t).mp h₂).1
    dsimp only [twoColLtArray]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0)), ite_eq_left rfl,
      dite_eq_right (by omega : ¬(Z ≤ j₁.val)),
      dite_eq_right (by omega : ¬(j₂.val < F - Z))]
    exact ⟨rfl, rfl⟩

/-- For `K = 2` users and `2 * Z ≤ F`, the minimum number of delivery packets is `2 * F - 3 * Z`. -/
theorem minPackets_two_ge (F Z : ℕ) (h : 2 * Z ≤ F) :
    minPackets F 2 Z (by omega) = 2 * F - 3 * Z := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by omega : Z ≤ F) (isPDA_twoColGeArray F Z h)
  · rcases minPackets_spec F 2 Z (by omega) with ⟨R₀, hR₀⟩
    obtain ⟨σ, e, hR⟩ := exists_regular_equiv hR₀ (by decide : 0 < 2) (by omega : Z ≤ F)
    let R := permuteRows σ R₀
    have hpda : IsPDA F 2 Z R := (isRegularPDA_def.mp hR).1
    let k₁ : Fin 2 := ⟨1, by decide⟩
    let C₁ : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ (R j k₁).isSome
    let C₁_up : Finset (Fin F) := C₁.filter fun j : Fin F ↦ j.val < F - Z
    let C₁_lo : Finset (Fin F) := C₁.filter fun j : Fin F ↦ ¬(j.val < F - Z)
    have hsplit : C₁_up.card + C₁_lo.card = C₁.card :=
      Finset.card_filter_add_card_filter_not (s := C₁) fun j : Fin F ↦ j.val < F - Z
    have hC₁ : C₁.card = F - Z := hpda.card_filled_col (by omega) k₁
    have hlo_sub : C₁_lo ⊆ Finset.univ.filter fun j : Fin F ↦ F - Z ≤ j.val := by
      intro j hj
      have hnot : ¬(j.val < F - Z) := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hZ_card : (Finset.univ.filter fun j : Fin F ↦ F - Z ≤ j.val).card = Z :=
      card_filter_ge_sub (by omega) _ fun _ ↦ Iff.rfl
    have hlo_le : C₁_lo.card ≤ Z := (Finset.card_le_card hlo_sub).trans hZ_card.le
    have hup_ge : F - 2 * Z ≤ C₁_up.card := by omega
    let E : Finset (Fin (minPackets F 2 Z (by omega))) := Finset.univ.image e
    let S₁ : Finset (Fin (minPackets F 2 Z (by omega))) :=
      C₁_up.biUnion fun j ↦ (R j k₁).toFinset
    have hE_card : E.card = F - Z := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hS₁_card : S₁.card = C₁_up.card := by
      refine card_biUnion_toFinset_col hpda k₁ C₁_up fun j hj ↦ ?_
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hdisj : Disjoint E S₁ := by
      rw [Finset.disjoint_left]
      intro t htE htS₁
      rcases Finset.mem_image.mp htE with ⟨i, _, rfl⟩
      rcases Finset.mem_biUnion.mp htS₁ with ⟨j, hj_up, htj⟩
      have hj_lt : j.val < F - Z := (Finset.mem_filter.mp hj_up).2
      have hjk₁ : R j k₁ = some (e i) := Option.mem_toFinset.mp htj
      have hk₁_ne : k₁ ≠ ⟨0, by decide⟩ := fun heq ↦ by
        have := congrArg Fin.val heq
        simp [k₁] at this
      exact regularPDA_upper_subarray_disjoint hR hj_lt hk₁_ne i hjk₁
    have hunion_le : (E ∪ S₁).card ≤ minPackets F 2 Z (by omega) := by
      simpa using Finset.card_le_univ (E ∪ S₁)
    rw [Finset.card_union_of_disjoint hdisj, hE_card, hS₁_card] at hunion_le
    omega

/-- For `K = 2` users and `Z ≤ F < 2 * Z`, the minimum number of delivery packets is `F - Z`. -/
theorem minPackets_two_lt (F Z : ℕ) (hZ : Z ≤ F) (h : F < 2 * Z) :
    minPackets F 2 Z hZ = F - Z := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA hZ (isPDA_twoColLtArray F Z hZ h)
  · rcases minPackets_spec F 2 Z hZ with ⟨R, hR⟩
    simpa using card_filled_col_le_card hR hZ ⟨0, by decide⟩

/-- Exact formula for `s(F, 2, Z)` for all `Z ≤ F`. -/
theorem minPackets_two (F Z : ℕ) (hZ : Z ≤ F) :
    minPackets F 2 Z hZ = if 2 * Z ≤ F then 2 * F - 3 * Z else F - Z := by
  split
  · next h => exact minPackets_two_ge F Z h
  · next h => exact minPackets_two_lt F Z hZ (Nat.not_le.mp h)

end RegularAndTwoCols

section LowerBoundAndRPDA

/-- If every symbol of a `PDA(F, K, Z)` over `S` appears `Z + 1` times, then
`Fintype.card S = (K * (F - Z) + Z) / (Z + 1)`. -/
theorem card_eq_of_symFreq_eq_succ {F K Z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F)
    (hfreq : ∀ t : S, symFreq R t = Z + 1) :
    Fintype.card S = (K * (F - Z) + Z) / (Z + 1) := by
  have hused : usedSymbols R = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    exact symFreq_pos_iff_mem_usedSymbols.mp (by rw [hfreq t]; exact Nat.succ_pos Z)
  have hsum := sum_mul_freqCount_eq hR hZ
  have hsingle :
      ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i = (Z + 1) * (usedSymbols R).card := by
    have hmem : Z + 1 ∈ Finset.Icc 1 (Z + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 Z, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∀ i ∈ (Finset.Icc 1 (Z + 1)).erase (Z + 1), i * freqCount R i = 0 := by
      intro i hi
      have hne : i ≠ Z + 1 := (Finset.mem_erase.mp hi).1
      have hfc : freqCount R i = 0 := by
        rw [freqCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ heq
        exact hne (heq.symm.trans (hfreq t))
      simp [hfc]
    rw [Finset.sum_eq_zero hzero, add_zero, freqCount_def]
    have hfilt : (usedSymbols R).filter (fun t ↦ symFreq R t = Z + 1) = usedSymbols R := by
      ext t
      simp [hfreq t]
    rw [hfilt]
  rw [hsingle, hused, Finset.card_univ] at hsum
  have hdiv : (K * (F - Z) + Z) / (Z + 1) = Fintype.card S := by
    rw [← hsum, Nat.mul_add_div (Nat.succ_pos Z), Nat.div_eq_of_lt (Nat.lt_succ_self Z), add_zero]
  exact hdiv.symm

/-- A `PDA(F, K, Z)` over a finite alphabet `S` in which every symbol appears `Z + 1` times is
optimal. -/
theorem isOptimalPDA_of_symFreq_eq_succ {F K Z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F)
    (hfreq : ∀ t : S, symFreq R t = Z + 1) :
    IsOptimalPDA F K Z hZ R := by
  refine IsOptimalPDA.of_le_minPackets hR ?_
  have hcard := card_eq_of_symFreq_eq_succ hR hZ hfreq
  rcases minPackets_spec F K Z hZ with ⟨R', hR'⟩
  have hmul : K * (F - Z) ≤ minPackets F K Z hZ * (Z + 1) := by
    simpa using mul_sub_le_succ_mul_card hR' hZ
  have hle : (K * (F - Z) + Z) / (Z + 1) ≤ minPackets F K Z hZ :=
    (add_div_le_iff _ _ _).mpr hmul
  rwa [hcard]

/-- In any `PDA(F, K, Z)` over a finite alphabet `S` with `Z ≤ F`,
`(K * (F - Z) + Z) / (Z + 1) ≤ Fintype.card S`. -/
theorem card_ge_ceil_of_isPDA {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    (K * (F - Z) + Z) / (Z + 1) ≤ Fintype.card S :=
  (add_div_le_iff _ _ _).mpr (mul_sub_le_succ_mul_card hR hZ)

/-- Rational ceiling lower bound: in any `PDA(F, K, Z)` over `S` with `Z ≤ F`,
`⌈K(F - Z) / (Z + 1)⌉ ≤ Fintype.card S`. -/
theorem card_ge_natCeil_of_isPDA {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    Nat.ceil ((K * (F - Z) : ℚ) / ((Z + 1 : ℕ) : ℚ)) ≤ Fintype.card S := by
  have hceil : Nat.ceil (((K * (F - Z) : ℕ) : ℚ) / ((Z + 1 : ℕ) : ℚ)) =
      (K * (F - Z) + Z) / (Z + 1) := natCeil_div_succ_eq (K * (F - Z)) Z
  rw [Nat.cast_mul, Nat.cast_sub hZ] at hceil
  rw [hceil]
  exact card_ge_ceil_of_isPDA hR hZ

/-- Lower bound `(K * (F - Z) + Z) / (Z + 1) ≤ minPackets F K Z hZ` for all `Z ≤ F`. -/
theorem ceil_div_le_minPackets (F K Z : ℕ) (hZ : Z ≤ F) :
    (K * (F - Z) + Z) / (Z + 1) ≤ minPackets F K Z hZ := by
  rcases minPackets_spec F K Z hZ with ⟨R, hR⟩
  simpa using card_ge_ceil_of_isPDA hR hZ

/-- Rational ceiling lower bound `⌈K(F - Z) / (Z + 1)⌉ ≤ minPackets F K Z hZ` for all `Z ≤ F`. -/
theorem natCeil_le_minPackets (F K Z : ℕ) (hZ : Z ≤ F) :
    Nat.ceil ((K * (F - Z) : ℚ) / ((Z + 1 : ℕ) : ℚ)) ≤ minPackets F K Z hZ := by
  rcases minPackets_spec F K Z hZ with ⟨R, hR⟩
  simpa using card_ge_natCeil_of_isPDA hR hZ

/-- Every restricted PDA (`RPDA(F, K, Z)`) is an optimal `PDA(F, K, Z)`. -/
theorem isOptimalPDA_of_isRPDA {F K Z : ℕ} (hZ : Z ≤ F) {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsRPDA F K Z R) :
    IsOptimalPDA F K Z hZ R := by
  rcases isRPDA_def.mp hR with ⟨hpda, hcard⟩
  exact IsOptimalPDA.of_le_minPackets hpda (hcard.symm ▸ ceil_div_le_minPackets F K Z hZ)

end LowerBoundAndRPDA

section DiagOneAndExample211

private def tri (n : ℕ) : ℕ := n * (n - 1) / 2

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + n := by
  rcases n with _ | m
  · rfl
  · simp only [tri, Nat.add_sub_cancel]
    have heq : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private lemma tri_mono {m n : ℕ} (h : m ≤ n) : tri m ≤ tri n :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private lemma tri_add_inj {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : tri b₁ + a₁ = tri b₂ + a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have hbound : tri b₁ + a₁ < tri b₂ + a₂ := by
      calc
        tri b₁ + a₁ < tri b₁ + b₁ := Nat.add_lt_add_left h₁ _
        _ = tri (b₁ + 1) := (tri_succ b₁).symm
        _ ≤ tri b₂ := tri_mono hlt
        _ ≤ tri b₂ + a₂ := Nat.le_add_right _ _
    omega
  · exact ⟨by omega, rfl⟩
  · have hbound : tri b₂ + a₂ < tri b₁ + a₁ := by
      calc
        tri b₂ + a₂ < tri b₂ + b₂ := Nat.add_lt_add_left h₂ _
        _ = tri (b₂ + 1) := (tri_succ b₂).symm
        _ ≤ tri b₁ := tri_mono hgt
        _ ≤ tri b₁ + a₁ := Nat.le_add_right _ _
    omega

private def pairIdx (a b : ℕ) : ℕ :=
  tri (max a b) + min a b

private lemma pairIdx_inj {a₁ b₁ a₂ b₂ : ℕ} (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂)
    (heq : pairIdx a₁ b₁ = pairIdx a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  have h₁ : min a₁ b₁ < max a₁ b₁ := by omega
  have h₂ : min a₂ b₂ < max a₂ b₂ := by omega
  obtain ⟨hmin, hmax⟩ := tri_add_inj h₁ h₂ heq
  omega

/-- Explicit symmetric `F × F` placement delivery array with empty diagonal and `F * (F - 1) / 2`
distinct off-diagonal pair symbols. -/
def diagOnePDA (F : ℕ) : Fin F → Fin F → Option (Fin (F * (F - 1) / 2)) :=
  fun j k ↦
    if hne : j.val ≠ k.val then
      let a := min j.val k.val
      let b := max j.val k.val
      some ⟨b * (b - 1) / 2 + a, by
        have hab : a < b := by omega
        have hbF : b < F := by omega
        have h1 : b * (b - 1) / 2 + a < b * (b - 1) / 2 + b := Nat.add_lt_add_left hab _
        have h2 : b * (b - 1) / 2 + b = (b + 1) * b / 2 := by
          have heq : (b + 1) * b = b * (b - 1) + b * 2 := by
            rcases hb : b with _ | m
            · omega
            · simp only [Nat.add_sub_cancel]; ring
          rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
        have h3 : (b + 1) * b / 2 ≤ F * (F - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hbF (Nat.sub_le_sub_right hbF 1))
        exact lt_of_lt_of_le (h2 ▸ h1) h3⟩
    else
      none

/-- `diagOnePDA F` is symmetric: entry `(j, k)` equals entry `(k, j)`. -/
theorem diagOnePDA_symm (F : ℕ) (j k : Fin F) :
    diagOnePDA F j k = diagOnePDA F k j := by
  dsimp only [diagOnePDA]
  by_cases hne : j.val ≠ k.val
  · rw [dite_eq_left hne, dite_eq_left hne.symm]
    simp only [Option.some.injEq, Fin.ext_iff]
    rw [Nat.max_comm, Nat.min_comm]
  · have hne' : ¬(k.val ≠ j.val) := fun h ↦ hne h.symm
    rw [dite_eq_right hne, dite_eq_right hne']

private lemma diagOnePDA_eq_none_iff (F : ℕ) (j k : Fin F) :
    diagOnePDA F j k = none ↔ j = k := by
  dsimp only [diagOnePDA]
  by_cases hne : j.val ≠ k.val
  · rw [dite_eq_left hne]
    exact ⟨(by intro h; cases h), (by intro heq; subst heq; exact False.elim (hne rfl))⟩
  · rw [dite_eq_right hne]
    exact ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ rfl⟩

private lemma diagOnePDA_eq_some_iff (F : ℕ) (j k : Fin F) (t : Fin (F * (F - 1) / 2)) :
    diagOnePDA F j k = some t ↔ j.val ≠ k.val ∧ pairIdx j.val k.val = t.val := by
  dsimp only [diagOnePDA]
  by_cases hne : j.val ≠ k.val
  · rw [dite_eq_left hne]
    simp only [Option.some.injEq, Fin.ext_iff, pairIdx, tri]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  · rw [dite_eq_right hne]
    simp [hne]

/-- `diagOnePDA F` is a valid `PDA(F, F, 1)` over `Fin (F * (F - 1) / 2)`. -/
theorem isPDA_diagOnePDA (F : ℕ) : IsPDA F F 1 (diagOnePDA F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    let f : Fin 1 → Fin F := fun _ ↦ k
    have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
    refine card_filter_eq_of_map_fin (fun j : Fin F ↦ (diagOnePDA F j k).isNone) f hf fun j ↦ ?_
    rw [Option.isNone_iff_eq_none, diagOnePDA_eq_none_iff]
    exact ⟨fun heq ↦ ⟨⟨0, by decide⟩, heq.symm⟩, fun ⟨_, heq⟩ ↦ heq.symm⟩
  · intro j k₁ k₂ t h₁ h₂
    obtain ⟨hne₁, hp₁⟩ := (diagOnePDA_eq_some_iff F j k₁ t).mp h₁
    obtain ⟨hne₂, hp₂⟩ := (diagOnePDA_eq_some_iff F j k₂ t).mp h₂
    rcases pairIdx_inj hne₁ hne₂ (hp₁.trans hp₂.symm) with ⟨_, hk⟩ | ⟨h₁', h₂'⟩
    · exact Fin.ext hk
    · exact Fin.ext (h₂'.trans h₁')
  · intro k j₁ j₂ t h₁ h₂
    obtain ⟨hne₁, hp₁⟩ := (diagOnePDA_eq_some_iff F j₁ k t).mp h₁
    obtain ⟨hne₂, hp₂⟩ := (diagOnePDA_eq_some_iff F j₂ k t).mp h₂
    rcases pairIdx_inj hne₁ hne₂ (hp₁.trans hp₂.symm) with ⟨hj, _⟩ | ⟨h₁', h₂'⟩
    · exact Fin.ext hj
    · exact Fin.ext (h₁'.trans h₂')
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    obtain ⟨hne₁, hp₁⟩ := (diagOnePDA_eq_some_iff F j₁ k₁ t).mp h₁
    obtain ⟨hne₂, hp₂⟩ := (diagOnePDA_eq_some_iff F j₂ k₂ t).mp h₂
    rcases pairIdx_inj hne₁ hne₂ (hp₁.trans hp₂.symm) with ⟨hj, hk⟩ | ⟨h₁', h₂'⟩
    · exact False.elim (hne (Prod.ext (Fin.ext hj) (Fin.ext hk)))
    · exact ⟨(diagOnePDA_eq_none_iff F j₁ k₂).mpr (Fin.ext h₁'),
        (diagOnePDA_eq_none_iff F j₂ k₁).mpr (Fin.ext h₂'.symm)⟩

/-- `diagOnePDA F` is a restricted PDA (`RPDA(F, F, 1)`). -/
theorem isRPDA_diagOnePDA (F : ℕ) : IsRPDA F F 1 (diagOnePDA F) := by
  refine isRPDA_def.mpr ⟨isPDA_diagOnePDA F, ?_⟩
  rw [Fintype.card_fin]
  have heven : ∃ m, F * (F - 1) = 2 * m := by
    rcases Nat.even_or_odd F with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  rcases heven with ⟨m, hm⟩
  rw [hm]
  omega

/-- `diagOnePDA F` is an optimal `PDA(F, F, 1)` for all `1 ≤ F`. -/
theorem isOptimalPDA_diagOnePDA (F : ℕ) (hF : 1 ≤ F) :
    IsOptimalPDA F F 1 hF (diagOnePDA F) :=
  isOptimalPDA_of_isRPDA hF (isRPDA_diagOnePDA F)

/-- For `1 ≤ F`, the minimum number of delivery packets for `F` rows, `F` columns, and `Z = 1`
is `F * (F - 1) / 2`. -/
theorem minPackets_diag_one (F : ℕ) (hF : 1 ≤ F) :
    minPackets F F 1 hF = F * (F - 1) / 2 := by
  have hopt := (isOptimalPDA_def.mp (isOptimalPDA_diagOnePDA F hF)).2
  rw [Fintype.card_fin] at hopt
  exact hopt.symm

/-- Optimal `4`-`PDA(4, 6, 2)` in which every symbol appears `3` times. -/
def example211 : Fin 4 → Fin 6 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    match (j.val, k.val) with
    | (0, 3) | (1, 1) | (2, 0) => 4
    | (0, 4) | (1, 2) | (3, 0) => 3
    | (0, 5) | (2, 2) | (3, 1) => 2
    | (1, 5) | (2, 4) | (3, 3) => 1
    | _ => 0

/-- `example211` is a valid `PDA(4, 6, 2)` over `Fin 4`. -/
theorem isPDA_example211 : IsPDA 4 6 2 example211 := by
  have hg : ∀ j : Fin 4, ∀ k : Fin 6,
      (match (j.val, k.val) with
      | (0, 3) | (1, 1) | (2, 0) => 4
      | (0, 4) | (1, 2) | (3, 0) => 3
      | (0, 5) | (2, 2) | (3, 1) => 2
      | (1, 5) | (2, 4) | (3, 3) => 1
      | _ => 0) ≤ 4 := by decide
  rw [example211, isPDA_ofNatGrid_iff hg]
  decide

/-- `example211` is a restricted PDA (`RPDA(4, 6, 2)`). -/
theorem isRPDA_example211 : IsRPDA 4 6 2 example211 :=
  isRPDA_def.mpr ⟨isPDA_example211, by decide⟩

/-- `example211` achieves the minimum packet count `s(4, 6, 2) = 4`. -/
theorem isOptimalPDA_example211 : IsOptimalPDA 4 6 2 (by decide) example211 :=
  isOptimalPDA_of_isRPDA (by decide) isRPDA_example211

end DiagOneAndExample211

end Papers.arxiv_2311_15178
