module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Csaba Sándor, Quan-Hui
   Yang, "On a problem of Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2301.11148, https://arxiv.org/abs/2301.11148, DOI: https://doi.org/10.5802/crmath.530.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2301_11148.Lemmas
public import Papers.arxiv_2301_11148.BinarySums

/-!
# Simultaneous Prefix-Balance Criterion for Minimal Binary Power Asymptotic Bases

Formalization of the simultaneous prefix-balance criterion for minimal asymptotic additive bases
`⋃ i : Fin h, (W i).binaryPowerBasis` and its specializations to periodic block, modulo-`h`
residue, and modulo-`6` residue-pair partitions from Shi-Qiang Chen, Csaba Sándor, and Quan-Hui
Yang, *On a problem of Nathanson related to minimal asymptotic bases of order $h$*
(`arXiv:2301.11148`, `main.tex`).

## Main declarations

- `infinite_simultaneous_Iic_card_iff_Iio`, `infinite_int_simultaneous_prefix_card_iff_Iio`,
  `infinite_int_simultaneous_prefix_card_iff_Iic`: equivalences (`1 ≤ h`) between
  `Set.Iio (h * t)`, guarded `Set.Iic (h * t - 1)`, and `ℤ`-indexed prefix-balance infinitude.
- `infinite_of_infinite_simultaneous_Iio_card`: infinitude of each cell `W j`.
- `isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card`,
  `isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_prefix_card`,
  `isMinimalAsymptoticAddBasisOfOrder_of_infinite_int_simultaneous_prefix_card`:
  simultaneous prefix-balance theorem in `Set.Iio`, guarded `Set.Iic`, and `ℤ` forms.
- `isMinimalAsymptoticAddBasisOfOrder_periodicBlock`,
  `isMinimalAsymptoticAddBasisOfOrder_modPartition`,
  `isMinimalAsymptoticAddBasisOfOrder_three_modSix`: periodic length-`t` block, modulo-`h`
  residue, and order-`3` modulo-`6` residue-pair constructions.

## Source correspondence

- `\label{thA}` (Section 1, lines 87–90, Nathanson 1988):
  `isMinimalAsymptoticAddBasisOfOrder_modPartition`.
- `theoremC` (Section 1, lines 100–101, Ling–Tang 2020):
  `isMinimalAsymptoticAddBasisOfOrder_three_modSix`.
- `theoremD` (Section 1, lines 104–107, Sun 2021):
  `isMinimalAsymptoticAddBasisOfOrder_periodicBlock`.
- `\label{thm1}` and Section 3 (`Proof of Theorem \ref{thm1}`, lines 117–120, 161–195):
  `infinite_simultaneous_Iic_card_iff_Iio`, `infinite_int_simultaneous_prefix_card_iff_Iio`,
  `infinite_int_simultaneous_prefix_card_iff_Iic`,
  `isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card`,
  `isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_prefix_card`,
  `isMinimalAsymptoticAddBasisOfOrder_of_infinite_int_simultaneous_prefix_card`.
  See `README.md#formalization-notes` for the simultaneous vs. pointwise quantifier-order note.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2301_11148

/-! ### 1. Simultaneous prefix-counting equivalences -/

private lemma eq_insert_zero_simultaneous_Iic_card {h : ℕ} (hh : 1 ≤ h) (W : Fin h → Set ℕ) :
    {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t} =
      insert 0 {t : ℕ | 1 ≤ t ∧ ∀ j : Fin h, (W j ∩ Set.Iic (h * t - 1)).ncard = t} := by
  ext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    have hht : 1 ≤ h * t := Nat.mul_pos hh (Nat.pos_of_ne_zero ht)
    have hIio : Set.Iio (h * t) = Set.Iic (h * t - 1) := by
      ext n; simp only [Set.mem_Iio, Set.mem_Iic]; omega
    simp [ht, ht1, hIio]

private lemma eq_image_natCast_simultaneous_Iio_card {h : ℕ} (hh : 1 ≤ h) (W : Fin h → Set ℕ) :
    {t : ℤ | ∀ j : Fin h,
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * t - 1}.ncard : ℤ) = t} =
      Nat.cast '' {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t} := by
  have hset : ∀ (k : ℕ) (j : Fin h),
      {n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * (k : ℤ) - 1} = W j ∩ Set.Iio (h * k) := fun k j ↦ by
    have hmul : ((h * k : ℕ) : ℤ) = (h : ℤ) * (k : ℤ) := Nat.cast_mul h k
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, ← hmul]
    exact ⟨fun ⟨hnW, hn⟩ ↦ ⟨hnW, by omega⟩, fun ⟨hnW, hn⟩ ↦ ⟨hnW, by omega⟩⟩
  ext t
  refine ⟨fun ht ↦ ?_, fun ⟨k, hk, hkt⟩ ↦ hkt ▸ fun j ↦ by rw [hset k j]; exact congrArg _ (hk j)⟩
  have ht0 : 0 ≤ t := by rw [← ht ⟨0, hh⟩]; exact Int.natCast_nonneg _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  refine ⟨k, fun j ↦ ?_, rfl⟩
  have hj : ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * (k : ℤ) - 1}.ncard : ℤ) = (k : ℤ) := ht j
  rw [hset k j] at hj
  exact Nat.cast_inj.mp hj

/-- Equivalence for `1 ≤ h` between the guarded `Set.Iic (h * t - 1)` and `Set.Iio (h * t)`
simultaneous prefix-balance infinitude conditions. -/
theorem infinite_simultaneous_Iic_card_iff_Iio {h : ℕ} (hh : 1 ≤ h) (W : Fin h → Set ℕ) :
    {t : ℕ | 1 ≤ t ∧ ∀ j : Fin h, (W j ∩ Set.Iic (h * t - 1)).ncard = t}.Infinite ↔
      {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t}.Infinite := by
  rw [eq_insert_zero_simultaneous_Iic_card hh W]
  refine ⟨fun hinf ↦ hinf.mono (Set.subset_insert 0 _), fun hinf ↦
    (hinf.sdiff (Set.finite_singleton 0)).mono fun t ht ↦ ?_⟩
  rcases ht.1 with rfl | htS
  · exact (ht.2 rfl).elim
  · exact htS

/-- Equivalence for `1 ≤ h` between the `ℤ`-indexed prefix-balance condition
`|{n ∈ W j : n ≤ h * t - 1}| = t` and the `ℕ`-indexed `Set.Iio (h * t)` condition. -/
theorem infinite_int_simultaneous_prefix_card_iff_Iio {h : ℕ} (hh : 1 ≤ h) (W : Fin h → Set ℕ) :
    {t : ℤ | ∀ j : Fin h,
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * t - 1}.ncard : ℤ) = t}.Infinite ↔
      {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t}.Infinite := by
  rw [eq_image_natCast_simultaneous_Iio_card hh W,
    Set.infinite_image_iff Nat.cast_injective.injOn]

/-- Equivalence for `1 ≤ h` between the `ℤ`-indexed prefix-balance condition and the guarded
`ℕ`-indexed `Set.Iic (h * t - 1)` condition. -/
theorem infinite_int_simultaneous_prefix_card_iff_Iic {h : ℕ} (hh : 1 ≤ h) (W : Fin h → Set ℕ) :
    {t : ℤ | ∀ j : Fin h,
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * t - 1}.ncard : ℤ) = t}.Infinite ↔
      {t : ℕ | 1 ≤ t ∧ ∀ j : Fin h, (W j ∩ Set.Iic (h * t - 1)).ncard = t}.Infinite :=
  (infinite_int_simultaneous_prefix_card_iff_Iio hh W).trans
    (infinite_simultaneous_Iic_card_iff_Iio hh W).symm

/-- Every cell `W j` is infinite whenever `{t : ℕ | ∀ j, (W j ∩ Set.Iio (h * t)).ncard = t}` is
infinite. -/
theorem infinite_of_infinite_simultaneous_Iio_card {h : ℕ} {W : Fin h → Set ℕ}
    (hbal : {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t}.Infinite) (j : Fin h) :
    (W j).Infinite := fun hfin ↦ by
  obtain ⟨t, ht, hlt⟩ := hbal.exists_gt (W j).ncard
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio (h * t))) hfin
  have heq : (W j ∩ Set.Iio (h * t)).ncard = t := ht j
  omega

/-! ### 2. Simultaneous prefix-balance criterion for minimal asymptotic bases -/

private lemma modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma modEq_sum_bitSupport_filter (n M : ℕ) :
    n ≡ (∑ u ∈ n.bitSupport.filter (· < M), 2 ^ u) [MOD 2 ^ M] := by
  have hrem := Nat.sum_two_pow_mod_two_pow n.bitSupport M
  rw [Nat.sum_two_pow_bitSupport] at hrem
  rw [Nat.ModEq, hrem, Nat.mod_eq_of_lt]
  exact Nat.sum_two_pow_lt_two_pow fun u hu ↦ (Finset.mem_filter.mp hu).2

private lemma exists_summand_mem_binaryPowerBasis_of_simultaneous_Iio_card
    {h t₁ : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hbal_t₁ : ∀ j : Fin h, (W j ∩ Set.Iio (h * t₁)).ncard = t₁)
    {i₀ : Fin h} {a T : ℕ} (ha : a ∈ (W i₀).binaryPowerBasis)
    (hk₀ : ∃ k₀ ∈ a.bitSupport, k₀ < h * t₁) (hMT : h * t₁ ≤ T + 1)
    {b : Fin h → ℕ} (hb : ∀ r, b r ∈ ⋃ i, (W i).binaryPowerBasis)
    (hsum : ∑ r, b r = a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T)
    (m : Fin h) (hm : m ≠ i₀) : ∃ r : Fin h, b r ∈ (W m).binaryPowerBasis := by
  classical
  let M : ℕ := h * t₁
  let IM : Fin h → Finset ℕ := fun j ↦ (Finset.range M).filter (· ∈ W j)
  have hIM_card : ∀ j : Fin h, (IM j).card = t₁ := fun j ↦ by
    have hcoe : (IM j : Set ℕ) = W j ∩ Set.Iio M := by ext v; simp [IM, M, and_comm]
    rw [← Set.ncard_coe_finset, hcoe]; exact hbal_t₁ j
  have hIM_W : ∀ j : Fin h, (IM j : Set ℕ) ⊆ W j := fun j _ hv ↦ (Finset.mem_filter.mp hv).2
  have hKaW := Set.bitSupport_subset_of_mem_binaryPowerBasis ha
  let KM : Finset ℕ := a.bitSupport.filter (· < M)
  obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hk₀
  have hKM_pos : 1 ≤ KM.card :=
    Finset.one_le_card.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀_mem, hk₀_lt⟩⟩
  have hIM_disj : ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint IM :=
    fun j₁ _ j₂ _ hjne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp (hdisj hjne) (hIM_W j₁ hv₁) (hIM_W j₂ hv₂)
  have hKM_disj : Disjoint KM ((Finset.univ.erase i₀).biUnion IM) :=
    Finset.disjoint_left.mpr fun v hvK hvU ↦ by
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvU
      exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm)
        (hKaW (Finset.mem_filter.mp hvK).1) (hIM_W j hvj)
  let U : Finset ℕ := KM ∪ (Finset.univ.erase i₀).biUnion IM
  have hU_lt : ∀ u ∈ U, u < M := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with huK | huI
    · exact (Finset.mem_filter.mp huK).2
    · obtain ⟨j, -, huj⟩ := Finset.mem_biUnion.mp huI
      exact Finset.mem_range.mp (Finset.mem_filter.mp huj).1
  have htrunc_mod : ∀ j : Fin h, binaryTruncSum (W j) T ≡ (∑ v ∈ IM j, 2 ^ v) [MOD 2 ^ M] := by
    intro j
    have hmod := binaryTruncSum_modEq_of_le (W j) hMT
    have hrhs : ∑ v ∈ Finset.range M, (W j).indicator (fun v ↦ 2 ^ v) v = ∑ v ∈ IM j, 2 ^ v := by
      dsimp only [IM]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ W j <;> simp [hv]
    rwa [hrhs] at hmod
  choose c hc using fun r : Fin h ↦ Set.mem_iUnion.mp (hb r)
  let Fr : Fin h → Finset ℕ := fun r ↦ (b r).bitSupport.filter (· < M)
  have hFr_sub_IM : ∀ r : Fin h, Fr r ⊆ IM (c r) := fun r v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hv).2,
      Set.bitSupport_subset_of_mem_binaryPowerBasis (hc r) (Finset.mem_filter.mp hv).1⟩
  let Tidx : Finset (Σ _ : Fin h, ℕ) := Finset.univ.sigma Fr
  have hTidx_card_le : Tidx.card ≤ h * t₁ := by
    rw [Finset.card_sigma]
    calc ∑ r : Fin h, (Fr r).card
        ≤ ∑ _r : Fin h, t₁ := Finset.sum_le_sum fun r _ ↦
          (Finset.card_le_card (hFr_sub_IM r)).trans_eq (hIM_card (c r))
      _ = h * t₁ := by simp
  have hcong : (∑ u ∈ U, 2 ^ u) ≡ (∑ p ∈ Tidx, 2 ^ p.2) [MOD 2 ^ M] := by
    have hU_mod : (∑ u ∈ U, 2 ^ u) ≡
        (a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T) [MOD 2 ^ M] := by
      rw [Finset.sum_union hKM_disj, Finset.sum_biUnion hIM_disj]
      exact (modEq_sum_bitSupport_filter a M).symm.add
        (modEq_sum _ fun j _ ↦ (htrunc_mod j).symm)
    rw [← hsum] at hU_mod
    exact hU_mod.trans (by
      rw [Finset.sum_sigma]; exact modEq_sum _ fun r _ ↦ modEq_sum_bitSupport_filter (b r) M)
  obtain ⟨J, hJspec, hJdisj⟩ :=
    exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq U Tidx Sigma.snd M hU_lt hcong
  have hU_sum_le : ∑ u ∈ U, (J u).card ≤ h * t₁ := by
    rw [← Finset.card_biUnion hJdisj]
    exact (Finset.card_le_card fun p hp ↦ by
      obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp; exact (hJspec u hu).1 hpu).trans
      hTidx_card_le
  have hIMm_sub_U : IM m ⊆ U := fun v hv ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩, hv⟩)
  have hU_card : U.card = KM.card + (h - 1) * t₁ := by
    rw [Finset.card_union_of_disjoint hKM_disj, Finset.card_biUnion hIM_disj]
    simp [hIM_card, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hsdiff_card : (U \ IM m).card + t₁ = KM.card + (h - 1) * t₁ := by
    rw [← hU_card, ← hIM_card m, Finset.card_sdiff_add_card_eq_card hIMm_sub_U]
  have hmul_split : (h - 1) * t₁ + t₁ = h * t₁ := by
    rw [← Nat.add_one_mul (h - 1) t₁, Nat.sub_add_cancel (by omega)]
  have hsdiff_sum_ge : (U \ IM m).card ≤ ∑ u ∈ U \ IM m, (J u).card := by
    simpa using Finset.sum_le_sum fun u (hu : u ∈ U \ IM m) ↦
      Finset.one_le_card.mpr (hJspec u (Finset.sdiff_subset hu)).2.1
  have hsplit_sum := Finset.sum_sdiff hIMm_sub_U (f := fun u ↦ (J u).card)
  have hnot_all_ge_two : ¬ ∀ u ∈ IM m, 2 ≤ (J u).card := fun hall ↦ by
    have hge : 2 * t₁ ≤ ∑ u ∈ IM m, (J u).card := by
      simpa [hIM_card m, smul_eq_mul, mul_comm] using Finset.sum_le_sum hall
    omega
  push Not at hnot_all_ge_two
  obtain ⟨w₀, hw₀_IM, hw₀_lt⟩ := hnot_all_ge_two
  obtain ⟨hJw₀_sub, hJw₀_ne, hJw₀_sum⟩ := hJspec w₀ (hIMm_sub_U hw₀_IM)
  obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp (by
    have := Finset.one_le_card.mpr hJw₀_ne; omega : (J w₀).card = 1)
  have hp₀_val : p₀.2 = w₀ := by
    rw [hp₀_eq, Finset.sum_singleton] at hJw₀_sum
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hJw₀_sum
  have hw₀_Wcr : w₀ ∈ W (c p₀.1) := hIM_W (c p₀.1) (hFr_sub_IM p₀.1
    (hp₀_val ▸ (Finset.mem_sigma.mp (hJw₀_sub (hp₀_eq ▸ Finset.mem_singleton_self p₀))).2))
  have hcm : c p₀.1 = m := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hw₀_Wcr (hIM_W m hw₀_IM)
  exact ⟨p₀.1, hcm ▸ hc p₀.1⟩

/-- **Simultaneous prefix-balance criterion (`Set.Iio` form).**
If `2 ≤ h`, `W : Fin h → Set ℕ` partitions `ℕ`, and
`{t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t}` is infinite, then
`⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic additive basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ)
    (hbal : {t : ℕ | ∀ j : Fin h, (W j ∩ Set.Iio (h * t)).ncard = t}.Infinite) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  let A : Set ℕ := ⋃ i, (W i).binaryPowerBasis
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  refine ⟨isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis hcov, fun a haA ↦ ?_⟩
  obtain ⟨i₀, ha⟩ := Set.mem_iUnion.mp haA
  have hKne : a.bitSupport.Nonempty := Set.bitSupport_nonempty_of_mem_binaryPowerBasis ha
  let k₀ : ℕ := a.bitSupport.min' hKne
  have hk₀_mem : k₀ ∈ a.bitSupport := Finset.min'_mem a.bitSupport hKne
  obtain ⟨t₁, ht₁_bal, hk₀_lt_t₁⟩ := hbal.exists_gt k₀
  have hk₀_lt_M : k₀ < h * t₁ := lt_of_lt_of_le hk₀_lt_t₁ (Nat.le_mul_of_pos_left t₁ (by omega))
  rw [Set.infinite_iff_exists_gt]
  intro N
  let j₁ : Fin h := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₁_ne : j₁ ≠ i₀ := fun heq ↦ by
    have hval := congrArg Fin.val heq
    rcases eq_or_ne i₀.1 0 with hi₀ | hi₀
    · simp [j₁, hi₀] at hval
    · simp [j₁, hi₀] at hval; omega
  obtain ⟨w, hwW, hNw⟩ := (infinite_of_infinite_simultaneous_Iio_card hbal j₁).exists_gt N
  let T : ℕ := max w (max (h * t₁) a)
  have hwT : w ≤ T := le_max_left _ _
  have hMT_le : h * t₁ ≤ T := le_trans (le_max_left (h * t₁) a) (le_max_right w _)
  have haT : a < 2 ^ (T + 1) := lt_of_le_of_lt (Nat.le_succ_of_le
    (le_trans (le_max_right (h * t₁) a) (le_max_right w _))) Nat.lt_two_pow_self
  let nT : ℕ := a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T
  have hWj_ne : ∀ j : Fin h, j ≠ i₀ → (W j ∩ Set.Iic T).Nonempty := fun j _ ↦ by
    have hcard : (W j ∩ Set.Iio (h * t₁)).ncard = t₁ := ht₁_bal j
    obtain ⟨v, hvW, hv_lt⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
      (W j ∩ Set.Iio (h * t₁)).ncard ≠ 0)
    rw [Set.mem_Iio] at hv_lt
    exact ⟨v, hvW, Set.mem_Iic.mpr (by omega)⟩
  have hnT_mem : nT ∈ h • A := add_sum_binaryTruncSum_erase_mem_nsmul_iUnion ha hWj_ne
  have hnT_notMem : nT ∉ h • (A \ {a}) := fun hn_erase ↦ by
    obtain ⟨b, hb_mem, hb_sum⟩ := (Set.mem_nsmul_iff_exists_fin_sum (A \ {a}) h nT).mp hn_erase
    have hbA : ∀ r, b r ∈ A := fun r ↦ (hb_mem r).1
    have hsurj : ∀ m : Fin h, m ≠ i₀ → ∃ r, b r ∈ (W m).binaryPowerBasis :=
      fun m hm ↦ exists_summand_mem_binaryPowerBasis_of_simultaneous_Iio_card hh hdisj
        ht₁_bal ha ⟨k₀, hk₀_mem, hk₀_lt_M⟩ (Nat.le_succ_of_le hMT_le) hbA hb_sum m hm
    obtain ⟨r₀, hr₀⟩ := exists_eq_of_sum_eq_add_binaryTruncSum_compl hdisj ha haT hbA hsurj hb_sum
    exact (hb_mem r₀).2 hr₀
  have hN_lt_nT : N < nT := by
    classical
    have hpow_le_trunc : 2 ^ w ≤ binaryTruncSum (W j₁) T := by
      rw [binaryTruncSum_eq_sum_filter]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hwT, hwW⟩)
    have htrunc_le_sum := Finset.single_le_sum (f := fun j ↦ binaryTruncSum (W j) T)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩)
    have hN_lt_pow : N < 2 ^ w := lt_trans hNw Nat.lt_two_pow_self
    dsimp only [nT]; omega
  exact ⟨nT, Set.mem_essentialSumset_iff.mpr ⟨hnT_mem, hnT_notMem⟩, hN_lt_nT⟩

/-- **Simultaneous prefix-balance criterion (guarded `Set.Iic` form).**
If `2 ≤ h`, `W : Fin h → Set ℕ` partitions `ℕ`, and
`{t : ℕ | 1 ≤ t ∧ ∀ j : Fin h, (W j ∩ Set.Iic (h * t - 1)).ncard = t}` is infinite, then
`⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic additive basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_prefix_card
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ i, W i = Set.univ)
    (hbal : {t : ℕ | 1 ≤ t ∧ ∀ j : Fin h, (W j ∩ Set.Iic (h * t - 1)).ncard = t}.Infinite) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  rw [infinite_simultaneous_Iic_card_iff_Iio (by omega) W] at hbal
  exact isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card hh hdisj hcov hbal

/-- **Simultaneous prefix-balance criterion (`ℤ`-indexed form).**
If `2 ≤ h`, `W : Fin h → Set ℕ` partitions `ℕ`, and there exist infinitely many integers `t : ℤ`
such that `|{n ∈ W j : n ≤ h * t - 1}| = t` simultaneously for all `j : Fin h`, then
`⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic additive basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_infinite_int_simultaneous_prefix_card
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ i, W i = Set.univ)
    (hbal : {t : ℤ | ∀ j : Fin h,
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * t - 1}.ncard : ℤ) = t}.Infinite) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  rw [infinite_int_simultaneous_prefix_card_iff_Iio (by omega) W] at hbal
  exact isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card hh hdisj hcov hbal

/-! ### 3. Periodic block, residue modulo `h`, and residue-pair modulo `6` partitions -/

private lemma ncard_periodic_inter_Iio {S : Set ℕ} {P c : ℕ}
    (hper : ∀ x : ℕ, x + P ∈ S ↔ x ∈ S) (hbase : (S ∩ Set.Iio P).ncard = c) (m : ℕ) :
    (S ∩ Set.Iio (P * m)).ncard = c * m := by
  have hper_mul : ∀ k x : ℕ, x + P * k ∈ S ↔ x ∈ S := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [show x + P * (k + 1) = (x + P * k) + P by ring, hper, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : S ∩ Set.Iio (P * (m + 1)) =
        (S ∩ Set.Iio (P * m)) ∪ ((· + P * m) '' (S ∩ Set.Iio P)) := by
      ext n; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_image]
      refine ⟨fun ⟨hnS, hn_lt⟩ ↦ ?_, ?_⟩
      · by_cases hlt_m : n < P * m
        · exact Or.inl ⟨hnS, hlt_m⟩
        · have hge : P * m ≤ n := by omega
          have hn_lt' : n < P * m + P := by linarith [mul_add P m 1, mul_one P]
          exact Or.inr ⟨n - P * m, ⟨by rwa [← hper_mul m (n - P * m),
            Nat.sub_add_cancel hge], by omega⟩, by omega⟩
      · rintro (⟨hnS, _⟩ | ⟨x, ⟨hxS, _⟩, rfl⟩)
        · exact ⟨hnS, by linarith [mul_add P m 1, mul_one P]⟩
        · exact ⟨(hper_mul m x).mpr hxS, by linarith [mul_add P m 1, mul_one P]⟩
    have hdisj : Disjoint (S ∩ Set.Iio (P * m)) ((· + P * m) '' (S ∩ Set.Iio P)) :=
      Set.disjoint_left.mpr fun n ⟨_, hn_lt⟩ ⟨_, _, hxn⟩ ↦ by
        dsimp only at hxn; rw [Set.mem_Iio] at hn_lt; omega
    rw [hsplit, Set.ncard_union_eq hdisj
      ((Set.finite_lt_nat (P * m)).subset Set.inter_subset_right)
      (((Set.finite_lt_nat P).subset Set.inter_subset_right).image _), ih,
      Set.ncard_image_of_injective _ (add_left_injective (P * m)), hbase]
    ring

private lemma nat_div_eq_iff_bounds {t n q : ℕ} (ht : 1 ≤ t) :
    n / t = q ↔ q * t ≤ n ∧ n < (q + 1) * t := by
  have hmod_lt : n % t < t := Nat.mod_lt n ht
  have hdiv_mod : (n / t) * t + n % t = n := by rw [mul_comm]; exact Nat.div_add_mod n t
  have hsucc_mul : (n / t + 1) * t = (n / t) * t + t := by ring
  refine ⟨fun h ↦ h ▸ ⟨by omega, by omega⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_q | hgt_q
  · have hm : (n / t + 1) * t ≤ q * t := Nat.mul_le_mul_right t hlt_q; omega
  · have hm : (q + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t hgt_q; omega

private lemma iUnion_periodicBlock_eq_div_mod {h t : ℕ} (ht : 1 ≤ t) (j : Fin h) :
    (⋃ i : ℕ, Set.Icc (i * h * t + j.1 * t) (i * h * t + j.1 * t + t - 1)) =
      {n : ℕ | (n / t) % h = j.1} := by
  ext n; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hle, hhi⟩ ↦ ?_, fun hmod ↦ ⟨(n / t) / h, ?_⟩⟩
  · have hlo : (i * h + j.1) * t = i * h * t + j.1 * t := by ring
    have hup : i * h * t + j.1 * t + t - 1 + 1 = (i * h + j.1 + 1) * t := by
      calc i * h * t + j.1 * t + t - 1 + 1 = i * h * t + j.1 * t + t := by omega
        _ = (i * h + j.1 + 1) * t := by ring
    rw [(nat_div_eq_iff_bounds (n := n) (q := i * h + j.1) ht).mpr ⟨by omega, by omega⟩,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  · have hq_eq : ((n / t) / h) * h + j.1 = n / t := by
      rw [← hmod, mul_comm]; exact Nat.div_add_mod (n / t) h
    obtain ⟨hle, hlt⟩ := (nat_div_eq_iff_bounds ht).mp hq_eq.symm
    have hlo : ((n / t) / h) * h * t + j.1 * t = (((n / t) / h) * h + j.1) * t := by ring
    have hup : (((n / t) / h) * h + j.1 + 1) * t = ((n / t) / h) * h * t + j.1 * t + t := by ring
    omega

/-- **Sun's periodic block binary power basis.**
For integers `h ≥ 2` and `t ≥ 1`, partitioning `ℕ` into the periodic length-`t` block unions
`W j = ⋃ i : ℕ, [i * h * t + j * t, i * h * t + j * t + t - 1]` (`j : Fin h`) yields a minimal
asymptotic additive basis `⋃ j, (W j).binaryPowerBasis` of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_periodicBlock {h t : ℕ} (hh : 2 ≤ h) (ht : 1 ≤ t) :
    (⋃ j : Fin h,
      (⋃ i : ℕ, Set.Icc (i * h * t + j.1 * t) (i * h * t + j.1 * t + t - 1)).binaryPowerBasis
    ).IsMinimalAsymptoticAddBasisOfOrder h := by
  let W : Fin h → Set ℕ := fun j ↦
    ⋃ i : ℕ, Set.Icc (i * h * t + j.1 * t) (i * h * t + j.1 * t + t - 1)
  have hW_eq : ∀ j : Fin h, W j = {n : ℕ | (n / t) % h = j.1} :=
    iUnion_periodicBlock_eq_div_mod ht
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂) := fun j₁ j₂ hne ↦ by
    change Disjoint (W j₁) (W j₂); rw [hW_eq j₁, hW_eq j₂]
    exact Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne (Fin.ext (hn₁.symm.trans hn₂))
  have hcov : ⋃ j : Fin h, W j = Set.univ := by
    ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨(n / t) % h, Nat.mod_lt _ (by omega)⟩, by rw [hW_eq]; rfl⟩
  have hinj : Function.Injective (fun m : ℕ ↦ m * t) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right ht h
  refine isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card hh hdisj hcov
    ((Set.infinite_univ.image hinj.injOn).mono ?_)
  rintro _ ⟨m, -, rfl⟩ j
  change (W j ∩ Set.Iio (h * (m * t))).ncard = m * t
  rw [hW_eq j, show h * (m * t) = (h * t) * m by ring]
  have hper : ∀ x : ℕ, x + h * t ∈ {n : ℕ | (n / t) % h = j.1} ↔
      x ∈ {n : ℕ | (n / t) % h = j.1} := fun x ↦ by
    simp only [Set.mem_ofPred_eq, mul_comm h t, Nat.add_mul_div_left _ _ ht, Nat.add_mod_right]
  have hbase : ({n : ℕ | (n / t) % h = j.1} ∩ Set.Iio (h * t)).ncard = t := by
    have hIco : {n : ℕ | (n / t) % h = j.1} ∩ Set.Iio (h * t) =
        ((Finset.Ico (j.1 * t) ((j.1 + 1) * t) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.coe_Ico, Set.mem_Ico,
        ← nat_div_eq_iff_bounds ht]
      refine ⟨fun ⟨hmod, hlt⟩ ↦ ?_, fun hdiv ↦ ⟨by rw [hdiv, Nat.mod_eq_of_lt j.2], ?_⟩⟩
      · have hlt_h : n / t < h := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        rwa [Nat.mod_eq_of_lt hlt_h] at hmod
      · exact lt_of_lt_of_le ((nat_div_eq_iff_bounds ht).mp hdiv).2 (Nat.mul_le_mul_right t j.2)
    rw [hIco, Set.ncard_coe_finset, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  simpa [mul_comm] using ncard_periodic_inter_Iio hper hbase m

/-- **Nathanson's modulo-`h` residue partition basis.**
For every integer `h ≥ 2`, partitioning `ℕ` into the residue classes `{n : ℕ | n % h = i.1}`
(`i : Fin h`) yields a minimal asymptotic additive basis
`⋃ i, {n | n % h = i.1}.binaryPowerBasis` of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_modPartition {h : ℕ} (hh : 2 ≤ h) :
    (⋃ i : Fin h, {n : ℕ | n % h = i.1}.binaryPowerBasis
    ).IsMinimalAsymptoticAddBasisOfOrder h := by
  have hset : ∀ j : Fin h, {n : ℕ | n % h = j.1} =
      ⋃ i : ℕ, Set.Icc (i * h * 1 + j.1 * 1) (i * h * 1 + j.1 * 1 + 1 - 1) := fun j ↦ by
    simpa using (iUnion_periodicBlock_eq_div_mod (le_refl 1) j).symm
  simpa only [← hset] using isMinimalAsymptoticAddBasisOfOrder_periodicBlock hh (le_refl 1)

private lemma ncard_modSix_pair_inter_Iio {a b : ℕ} (hab : a % 6 ≠ b % 6) (m : ℕ) :
    ({n : ℕ | n ≡ a [MOD 6] ∨ n ≡ b [MOD 6]} ∩ Set.Iio (6 * m)).ncard = 2 * m := by
  let S : Set ℕ := {n : ℕ | n ≡ a [MOD 6] ∨ n ≡ b [MOD 6]}
  have hper : ∀ x : ℕ, x + 6 ∈ S ↔ x ∈ S := fun x ↦ by
    simp only [S, Set.mem_ofPred_eq, Nat.ModEq, Nat.add_mod_right]
  have hbase : (S ∩ Set.Iio 6).ncard = 2 := by
    have heq : S ∩ Set.Iio 6 = {a % 6, b % 6} := by
      ext n; simp only [S, Nat.ModEq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
        Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [heq]; exact Set.ncard_pair hab
  exact ncard_periodic_inter_Iio hper hbase m

/-- **Ling and Tang's modulo-`6` residue-pair basis of order `3`.**
For every shift `i : ℕ`, partitioning `ℕ` into `{n | n ≡ i [MOD 6] ∨ n ≡ i + 1 [MOD 6]}`,
`{n | n ≡ i + 2 [MOD 6] ∨ n ≡ i + 4 [MOD 6]}`, and
`{n | n ≡ i + 3 [MOD 6] ∨ n ≡ i + 5 [MOD 6]}` yields a minimal asymptotic additive basis of order
`3`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_three_modSix (i : ℕ) :
    ({n : ℕ | n ≡ i [MOD 6] ∨ n ≡ i + 1 [MOD 6]}.binaryPowerBasis ∪
      {n : ℕ | n ≡ i + 2 [MOD 6] ∨ n ≡ i + 4 [MOD 6]}.binaryPowerBasis ∪
      {n : ℕ | n ≡ i + 3 [MOD 6] ∨ n ≡ i + 5 [MOD 6]}.binaryPowerBasis
    ).IsMinimalAsymptoticAddBasisOfOrder 3 := by
  let W0 : Set ℕ := {n : ℕ | n ≡ i [MOD 6] ∨ n ≡ i + 1 [MOD 6]}
  let W1 : Set ℕ := {n : ℕ | n ≡ i + 2 [MOD 6] ∨ n ≡ i + 4 [MOD 6]}
  let W2 : Set ℕ := {n : ℕ | n ≡ i + 3 [MOD 6] ∨ n ≡ i + 5 [MOD 6]}
  let W : Fin 3 → Set ℕ := fun | 0 => W0 | 1 => W1 | 2 => W2
  have hiU : (⋃ j : Fin 3, (W j).binaryPowerBasis) =
      W0.binaryPowerBasis ∪ W1.binaryPowerBasis ∪ W2.binaryPowerBasis := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all [W], ?_⟩
    rintro ((h0 | h1) | h2); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
  rw [← hiU]
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
      fin_cases j₁ <;> fin_cases j₂
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ne_eq, not_true_eq_false] at hne
      all_goals simp only [W, W0, W1, W2, Set.mem_ofPred_eq, Nat.ModEq] at hn₁ hn₂; omega
  have hcov : ⋃ j : Fin 3, W j = Set.univ := by
    ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have h6 : (n ≡ i [MOD 6] ∨ n ≡ i + 1 [MOD 6]) ∨
        (n ≡ i + 2 [MOD 6] ∨ n ≡ i + 4 [MOD 6]) ∨
        (n ≡ i + 3 [MOD 6] ∨ n ≡ i + 5 [MOD 6]) := by dsimp only [Nat.ModEq]; omega
    rcases h6 with h0 | h1 | h2; exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) :=
    fun m₁ m₂ (h : 2 * m₁ = 2 * m₂) ↦ by omega
  refine isMinimalAsymptoticAddBasisOfOrder_of_infinite_simultaneous_Iio_card
    (by decide : 2 ≤ 3) hdisj hcov ((Set.infinite_univ.image hinj.injOn).mono ?_)
  rintro _ ⟨m, -, rfl⟩ j
  rw [show 3 * (2 * m) = 6 * m by ring]
  fin_cases j
  · simpa [W, W0] using ncard_modSix_pair_inter_Iio (a := i) (b := i + 1) (by omega) m
  · simpa [W, W1] using ncard_modSix_pair_inter_Iio (a := i + 2) (b := i + 4) (by omega) m
  · simpa [W, W2] using ncard_modSix_pair_inter_Iio (a := i + 3) (b := i + 5) (by omega) m

end Papers.arxiv_2301_11148
