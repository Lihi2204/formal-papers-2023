module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05931.MixedProductsUpper

/-!
# Exact Metric Dimension for Mixed Direct Products (Repaired Corollary 3.2)

This module establishes the twin-excess lower bounds via quotient pigeonhole on `validMixedCodes`
and combines them with `MixedProductsUpper` to prove the sharp repaired form of Corollary 3.2
(`\label{isomorphismqwen}`):
- When `2 ≤ n` (in particular for all `n ≥ 4`) and `m, k ∉ {1, 2, 3}`,
  `dim_M(PIS(R)) = |A(R)^*| - 3 ^ (n + m) * 2 ^ k + 2 * m + k + 1`.
- When `n = 0`, `m, k ∉ {1, 2, 3}`, and `(m, k) ≠ (0, 0)`,
  `dim_M(PIS(R)) = 2 * m + k`, equivalently
  `((primeIdealSumGraph R).metricDim : ℤ) = |A(R)^*| - 3 ^ (n + m) * 2 ^ k + 2 * m + k + 2`.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Lower bounds via twin-excess and quotient pigeonhole -/

section LowerBounds

private lemma add_two_lt_two_pow_mixed {q : ℕ} (hq : 3 ≤ q) : q + 2 < 2 ^ q := by
  induction q with
  | zero => omega
  | succ d ih =>
    by_cases hd : 3 ≤ d
    · have ihd := ih hd
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    · have hd2 : d = 2 := by omega
      subst hd2; decide

private lemma le_of_two_pow_le_add_two {k q : ℕ} (hk : 4 ≤ k)
    (h : 2 ^ k - 2 - q ≤ 2 ^ q) : k ≤ q := by
  by_contra hlt
  have hqk : q + 1 ≤ k := by omega
  have h16 : 16 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  by_cases hq3 : 3 ≤ q
  · have hstep : 2 ^ q + q + 2 < 2 ^ (q + 1) := by
      have := add_two_lt_two_pow_mixed hq3
      rw [pow_succ']; omega
    have hle : 2 ^ (q + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hqk
    omega
  · have hsmall : 2 ^ q + q + 2 < 16 := by interval_cases q <;> decide
    omega

private lemma le_succ_of_two_pow_le_succ {k q : ℕ} (hk : 4 ≤ k)
    (h : 2 ^ k - 2 - q ≤ 2 ^ (q + 1)) : k - 1 ≤ q := by
  by_contra hlt
  have hqk : q + 2 ≤ k := by omega
  have h16 : 16 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  by_cases hq2 : 2 ≤ q
  · have hstep : 2 ^ (q + 1) + q + 2 < 2 ^ (q + 2) := by
      have := add_two_lt_two_pow_mixed (q := q + 1) (by omega)
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ']; omega
    have hle : 2 ^ (q + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hqk
    omega
  · have hsmall : 2 ^ (q + 1) + q + 2 < 16 := by interval_cases q <;> decide
    omega

private lemma two_pow_add_le_two_pow_add_mixed {a d : ℕ} (had : a ≤ d) :
    2 ^ a + d ≤ 2 ^ d + a := by
  induction d with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ r ih =>
    rcases eq_or_lt_of_le had with rfl | hlt
    · rfl
    · have := ih (by omega)
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ]; omega

private lemma add_four_le_two_pow_pred {m : ℕ} (hm : 4 ≤ m) : m + 4 ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr : 4 ≤ r
    · have := ih hr
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]
      omega
    · have : r = 3 := by omega
      subst this; norm_num

private lemma two_mul_add_two_le_of_jPrime {a m t : ℕ} (hm : 4 ≤ m) (ha : a ≤ m - 1)
    (h : 2 ^ m - 1 - t ≤ 2 ^ a) : 2 * m + 2 ≤ a + t := by
  have hmono := two_pow_add_le_two_pow_add_mixed ha
  have hbig := add_four_le_two_pow_pred hm
  have hpow2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    omega
  omega

private lemma two_pow_add_le_two_pow_sum_mixed (c s : ℕ) : 2 ^ c + s ≤ 2 ^ (c + s) := by
  induction s with
  | zero => simp
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ (c + r) := Nat.one_le_two_pow
    rw [show c + (r + 1) = (c + r) + 1 by omega, pow_succ]
    omega

private lemma two_mul_add_one_lt_two_pow_pred {s : ℕ} (hs : 8 ≤ s) :
    2 * s + 1 < 2 ^ (s - 1) := by
  induction s with
  | zero => omega
  | succ r ih =>
    by_cases hr : 8 ≤ r
    · have := ih hr
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]
      omega
    · have : r = 7 := by omega
      subst this; norm_num

private def jPrimeCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  ((Finset.univ : Finset (Fin m → Bool)).erase (fun _ ↦ false)).image fun g ↦
    (fun _ ↦ 0, fun j ↦ if g j then 1 else 0, fun _ ↦ false)

private lemma card_jPrimeCodes (n m k : ℕ) : (jPrimeCodes n m k).card = 2 ^ m - 1 := by
  have hinj : Function.Injective (fun g : Fin m → Bool ↦
      ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if g j then (1 : Fin 3) else 0),
        (fun _ : Fin k ↦ false))) := by
    intro g₁ g₂ h
    funext j
    have hj : (if g₁ j then (1 : Fin 3) else 0) = (if g₂ j then 1 else 0) :=
      congrFun (congrArg (fun x ↦ x.2.1) h) j
    cases hg₁ : g₁ j <;> cases hg₂ : g₂ j
    · rfl
    · simp [hg₁, hg₂] at hj
    · simp [hg₁, hg₂] at hj
    · rfl
  unfold jPrimeCodes
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp

private lemma jPrimeCodes_subset_valid (n m k : ℕ) :
    jPrimeCodes n m k ⊆ validMixedCodes n m k := by
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨g, hg, rfl⟩
  have hg_ne : g ≠ fun _ ↦ false := (Finset.mem_erase.mp hg).1
  have hex : ∃ j : Fin m, g j = true := by
    by_contra hall; push Not at hall
    exact hg_ne (funext fun j ↦ by cases h : g j <;> simp_all)
  obtain ⟨j, hj⟩ := hex
  have hbot : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j' ↦ if g j' then (1 : Fin 3) else 0),
      (fun _ : Fin k ↦ false)) ≠ botMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.1) h) j
    rw [botMixedCode_def] at this
    simp [hj] at this
  have htop : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j' ↦ if g j' then (1 : Fin 3) else 0),
      (fun _ : Fin k ↦ false)) ≠ topMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.1) h) j
    rw [topMixedCode_def] at this
    simp [hj] at this
  exact mem_validMixedCodes_iff.mpr ⟨htop, Or.inr hbot⟩

private lemma disjoint_b0_jPrime {n m k : ℕ} (hm : 2 ≤ m) :
    Disjoint (b0CodeSet n m k) (jPrimeCodes n m k) := by
  rw [Finset.disjoint_left]
  intro c hc0 hcJ
  rcases Finset.mem_image.mp hc0 with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hcJ with ⟨g, _, heq⟩
  have hex : ∃ j' : Fin m, j' ≠ j := by
    by_cases hj0 : j.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hj0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
  obtain ⟨j', hj'⟩ := hex
  have h := congrFun (congrArg (fun x ↦ x.2.1) (heq.trans (b0Code_def n k j))) j'
  dsimp only at h
  rw [Function.update_of_ne hj'] at h
  cases hg : g j' <;> simp [hg] at h

private lemma codePrimeSum_const_on_jPrime {n m k : ℕ} {c : MixedCode n m k}
    (hc : c ∉ b0CodeSet n m k) {u v : MixedCode n m k}
    (hu : u ∈ jPrimeCodes n m k) (hv : v ∈ jPrimeCodes n m k) :
    codePrimeSum c u ↔ codePrimeSum c v := by
  suffices hiff : ∀ w ∈ jPrimeCodes n m k, codePrimeSum c w ↔
      ((∃ i : Fin n, c.1 i = 1 ∧ ∀ i', i' ≠ i → c.1 i' = 2) ∧
        (∀ j : Fin m, c.2.1 j = 2) ∧ (∀ t : Fin k, c.2.2 t = true)) ∨
      ((∀ i : Fin n, c.1 i = 2) ∧
        (∃ j : Fin m, c.2.1 j = 1 ∧ ∀ j', j' ≠ j → c.2.1 j' = 2) ∧
        (∀ t : Fin k, c.2.2 t = true)) ∨
      ((∀ i : Fin n, c.1 i = 2) ∧ (∀ j : Fin m, c.2.1 j = 2) ∧
        (∃ t : Fin k, c.2.2 t = false ∧ ∀ t', t' ≠ t → c.2.2 t' = true)) by
    rw [hiff u hu, hiff v hv]
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨g, _, rfl⟩
  have hmax0 : ∀ a : Fin 3, max a 0 = a := fun a ↦ by fin_cases a <;> decide
  have hmax2_iff : ∀ j : Fin m,
      max (c.2.1 j) (if g j then 1 else 0) = 2 ↔ c.2.1 j = 2 := by
    intro j
    rcases fin3_cases_mixed (c.2.1 j) with h | h | h <;> cases g j <;> simp [h]
  rw [codePrimeSum_iff]
  dsimp only
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine and_congr ?_ (and_congr ?_ ?_)
    · exact exists_congr fun i ↦ and_congr (by rw [hmax0])
        (forall_congr' fun i' ↦ imp_congr_right fun _ ↦ by rw [hmax0])
    · exact forall_congr' hmax2_iff
    · exact forall_congr' fun _ ↦ by simp
  · constructor
    · rintro ⟨hi2, ⟨j, hj1, hjrest⟩, htT⟩
      have hi2' : ∀ i, c.1 i = 2 := fun i ↦ by simpa [hmax0] using hi2 i
      have htT' : ∀ t, c.2.2 t = true := fun t ↦ by simpa using htT t
      have hjrest' : ∀ j', j' ≠ j → c.2.1 j' = 2 :=
        fun j' hj' ↦ (hmax2_iff j').mp (hjrest j' hj')
      refine ⟨hi2', ⟨j, ?_, hjrest'⟩, htT'⟩
      rcases fin3_cases_mixed (c.2.1 j) with hc0 | hc1 | hc2
      · exfalso
        apply hc
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        rw [b0Code_def]
        refine Prod.ext (funext fun i ↦ (hi2' i).symm)
          (Prod.ext (funext fun j' ↦ ?_) (funext fun t ↦ (htT' t).symm))
        by_cases hjj' : j' = j
        · subst hjj'; simp [hc0]
        · simp [Function.update_of_ne hjj', hjrest' j' hjj']
      · exact hc1
      · rw [hc2, fin3_max_two_left_mixed] at hj1
        exact absurd hj1 (by decide)
    · rintro ⟨hi2, ⟨j, hj1, hjrest⟩, htT⟩
      refine ⟨fun i ↦ by rw [hmax0, hi2 i],
        ⟨j, ?_, fun j' hj' ↦ (hmax2_iff j').mpr (hjrest j' hj')⟩,
        fun t ↦ by simp [htT t]⟩
      rw [hj1]
      cases g j <;> decide
  · refine and_congr (forall_congr' fun i ↦ by rw [hmax0])
      (and_congr (forall_congr' hmax2_iff) ?_)
    exact exists_congr fun t ↦ and_congr (by simp)
      (forall_congr' fun t' ↦ imp_congr_right fun _ ↦ by simp)

private def uFldCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  ((Finset.univ : Finset (Fin k → Bool)) \ {fun _ ↦ false, fun _ ↦ true}).image fun h ↦
    (fun _ ↦ 0, fun _ ↦ 2, h)

private lemma card_uFldCodes {n m k : ℕ} (hk : 1 ≤ k) :
    (uFldCodes n m k).card = 2 ^ k - 2 := by
  have hinj : Function.Injective (fun h : Fin k → Bool ↦
      ((fun _ : Fin n ↦ (0 : Fin 3)), (fun _ : Fin m ↦ (2 : Fin 3)), h)) :=
    fun _ _ heq ↦ congrArg (fun x ↦ x.2.2) heq
  have hne : (fun _ : Fin k ↦ false) ≠ fun _ ↦ true := fun h ↦ by
    have := congrFun h ⟨0, hk⟩; simp at this
  unfold uFldCodes
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Finset.card_pair hne]
  simp

private lemma uFldCodes_subset_valid (n m k : ℕ) :
    uFldCodes n m k ⊆ validMixedCodes n m k := by
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨h, hh, rfl⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hh
  have hexT : ∃ t : Fin k, h t = true := by
    by_contra hall; push Not at hall
    exact hh.1 (funext fun t ↦ by cases ht : h t <;> simp_all)
  have hexF : ∃ t : Fin k, h t = false := by
    by_contra hall; push Not at hall
    exact hh.2 (funext fun t ↦ by cases ht : h t <;> simp_all)
  obtain ⟨t₁, ht₁⟩ := hexT
  obtain ⟨t₂, ht₂⟩ := hexF
  have hbot : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun _ : Fin m ↦ (2 : Fin 3)), h) ≠
      botMixedCode n m k := fun e ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.2) e) t₁
    rw [botMixedCode_def] at this
    simp [ht₁] at this
  have htop : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun _ : Fin m ↦ (2 : Fin 3)), h) ≠
      topMixedCode n m k := fun e ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.2) e) t₂
    rw [topMixedCode_def] at this
    simp [ht₂] at this
  exact mem_validMixedCodes_iff.mpr ⟨htop, Or.inr hbot⟩

private lemma disjoint_b0_uFld (n m k : ℕ) :
    Disjoint (b0CodeSet n m k) (uFldCodes n m k) := by
  rw [Finset.disjoint_left]
  intro c hc0 hcU
  rcases Finset.mem_image.mp hc0 with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hcU with ⟨h, hh, heq⟩
  have hh2 : h ≠ fun _ ↦ true := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact hh.2.2
  exact hh2 (congrArg (fun x ↦ x.2.2) heq)

private lemma disjoint_jPrime_uFld (n m k : ℕ) :
    Disjoint (jPrimeCodes n m k) (uFldCodes n m k) := by
  rw [Finset.disjoint_left]
  intro c hcJ hcU
  rcases Finset.mem_image.mp hcJ with ⟨g, _, rfl⟩
  rcases Finset.mem_image.mp hcU with ⟨h, hh, heq⟩
  have hh1 : h ≠ fun _ ↦ false := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact hh.2.1
  exact hh1 (congrArg (fun x ↦ x.2.2) heq)

private lemma not_codePrimeSum_b0_uFld {n m k : ℕ} {c u : MixedCode n m k}
    (hc : c ∈ b0CodeSet n m k) (hu : u ∈ uFldCodes n m k) :
    ¬ codePrimeSum c u := by
  rcases Finset.mem_image.mp hc with ⟨j₀, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨h, _, rfl⟩
  rw [b0Code_def, codePrimeSum_iff]
  rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
  · simp at hi
  · simp [fin3_max_two_right_mixed] at hj
  · simp at ht

private lemma codePrimeSum_eq_on_uFld_of_jPrime {n m k : ℕ} {c q u : MixedCode n m k}
    (hc : c ∈ jPrimeCodes n m k) (hq : q ∈ jPrimeCodes n m k) (hu : u ∈ uFldCodes n m k) :
    codePrimeSum c u ↔ codePrimeSum q u := by
  rcases Finset.mem_image.mp hc with ⟨gc, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨gq, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨h, _, rfl⟩
  rw [codePrimeSum_iff, codePrimeSum_iff]
  simp [fin3_max_two_right_mixed]

private def tUntCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  ((Finset.univ : Finset (Fin m → Bool)) \ {fun _ ↦ false, fun _ ↦ true}).image fun g ↦
    (fun _ ↦ 0, fun j ↦ if g j then 2 else 0, fun _ ↦ true)

private lemma card_tUntCodes {n m k : ℕ} (hm : 1 ≤ m) :
    (tUntCodes n m k).card = 2 ^ m - 2 := by
  have hinj : Function.Injective (fun g : Fin m → Bool ↦
      ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if g j then (2 : Fin 3) else 0),
        (fun _ : Fin k ↦ true))) := by
    intro g₁ g₂ h
    funext j
    have hj : (if g₁ j then (2 : Fin 3) else 0) = (if g₂ j then 2 else 0) :=
      congrFun (congrArg (fun x ↦ x.2.1) h) j
    cases hg₁ : g₁ j <;> cases hg₂ : g₂ j
    · rfl
    · simp [hg₁, hg₂] at hj
    · simp [hg₁, hg₂] at hj
    · rfl
  have hne : (fun _ : Fin m ↦ false) ≠ fun _ ↦ true := fun h ↦ by
    have := congrFun h ⟨0, hm⟩; simp at this
  unfold tUntCodes
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Finset.card_pair hne]
  simp

private lemma tUntCodes_subset_valid (n m k : ℕ) :
    tUntCodes n m k ⊆ validMixedCodes n m k := by
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨g, hg, rfl⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hg
  have hexT : ∃ j : Fin m, g j = true := by
    by_contra hall; push Not at hall
    exact hg.1 (funext fun j ↦ by cases hj : g j <;> simp_all)
  have hexF : ∃ j : Fin m, g j = false := by
    by_contra hall; push Not at hall
    exact hg.2 (funext fun j ↦ by cases hj : g j <;> simp_all)
  obtain ⟨j₁, hj₁⟩ := hexT
  obtain ⟨j₂, hj₂⟩ := hexF
  have hbot : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if g j then (2 : Fin 3) else 0),
      (fun _ : Fin k ↦ true)) ≠ botMixedCode n m k := fun e ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.1) e) j₁
    rw [botMixedCode_def] at this
    simp [hj₁] at this
  have htop : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if g j then (2 : Fin 3) else 0),
      (fun _ : Fin k ↦ true)) ≠ topMixedCode n m k := fun e ↦ by
    have := congrFun (congrArg (fun x ↦ x.2.1) e) j₂
    rw [topMixedCode_def] at this
    simp [hj₂] at this
  exact mem_validMixedCodes_iff.mpr ⟨htop, Or.inr hbot⟩

private lemma not_codePrimeSum_b0_tUnt {n m k : ℕ} {c u : MixedCode n m k}
    (hc : c ∈ b0CodeSet n m k) (hu : u ∈ tUntCodes n m k) :
    ¬ codePrimeSum c u := by
  rcases Finset.mem_image.mp hc with ⟨j₀, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨g, _, rfl⟩
  rw [b0Code_def, codePrimeSum_iff]
  rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
  · simp at hi
  · by_cases h : j = j₀
    · subst h
      dsimp only at hj
      rw [Function.update_self] at hj
      revert hj
      cases g j <;> decide
    · simp [Function.update_of_ne h, fin3_max_two_left_mixed] at hj
  · simp at ht

private lemma not_codePrimeSum_tUnt_tUnt {n m k : ℕ} {c u : MixedCode n m k}
    (hc : c ∈ tUntCodes n m k) (hu : u ∈ tUntCodes n m k) :
    ¬ codePrimeSum c u := by
  rcases Finset.mem_image.mp hc with ⟨gc, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨gu, _, rfl⟩
  rw [codePrimeSum_iff]
  rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
  · simp at hi
  · dsimp only at hj
    revert hj
    cases gc j <;> cases gu j <;> decide
  · simp at ht

private def tMixCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  ((Finset.univ : Finset ((Fin m → Bool) × (Fin k → Bool))) \
      {(fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ true)}).image fun gh ↦
    (fun _ ↦ 0, fun j ↦ if gh.1 j then 2 else 0, gh.2)

private lemma card_tMixCodes {n m k : ℕ} (hmk : 1 ≤ m + k) :
    (tMixCodes n m k).card = 2 ^ (m + k) - 2 := by
  have hinj : Function.Injective (fun gh : (Fin m → Bool) × (Fin k → Bool) ↦
      ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if gh.1 j then (2 : Fin 3) else 0), gh.2)) := by
    intro p₁ p₂ h
    refine Prod.ext (funext fun j ↦ ?_) (congrArg (fun x ↦ x.2.2) h)
    have hj : (if p₁.1 j then (2 : Fin 3) else 0) = (if p₂.1 j then 2 else 0) :=
      congrFun (congrArg (fun x ↦ x.2.1) h) j
    cases hp₁ : p₁.1 j <;> cases hp₂ : p₂.1 j
    · rfl
    · simp [hp₁, hp₂] at hj
    · simp [hp₁, hp₂] at hj
    · rfl
  have hne : ((fun _ : Fin m ↦ false), (fun _ : Fin k ↦ false)) ≠
      ((fun _ ↦ true), (fun _ ↦ true)) := by
    intro h
    by_cases hm : 1 ≤ m
    · have := congrFun (congrArg Prod.fst h) ⟨0, hm⟩; simp at this
    · have hk : 1 ≤ k := by omega
      have := congrFun (congrArg Prod.snd h) ⟨0, hk⟩; simp at this
  unfold tMixCodes
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Finset.card_pair hne]
  simp [pow_add]

private lemma tMixCodes_subset_valid (n m k : ℕ) :
    tMixCodes n m k ⊆ validMixedCodes n m k := by
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨gh, hgh, rfl⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hgh
  have hbot : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if gh.1 j then (2 : Fin 3) else 0), gh.2) ≠
      botMixedCode n m k := by
    intro e
    apply hgh.1
    refine Prod.ext (funext fun j ↦ ?_) (congrArg (fun x ↦ x.2.2) e)
    have hj : (if gh.1 j then (2 : Fin 3) else 0) = 0 :=
      congrFun (congrArg (fun x ↦ x.2.1) e) j
    cases h : gh.1 j
    · rfl
    · simp [h] at hj
  have htop : ((fun _ : Fin n ↦ (0 : Fin 3)), (fun j ↦ if gh.1 j then (2 : Fin 3) else 0), gh.2) ≠
      topMixedCode n m k := by
    intro e
    by_cases hn : 1 ≤ n
    · have := congrFun (congrArg Prod.fst e) ⟨0, hn⟩
      rw [topMixedCode_def] at this
      simp at this
    · apply hgh.2
      refine Prod.ext (funext fun j ↦ ?_) (congrArg (fun x ↦ x.2.2) e)
      have hj : (if gh.1 j then (2 : Fin 3) else 0) = 2 :=
        congrFun (congrArg (fun x ↦ x.2.1) e) j
      cases h : gh.1 j
      · simp [h] at hj
      · rfl
  exact mem_validMixedCodes_iff.mpr ⟨htop, Or.inr hbot⟩

private lemma not_codePrimeSum_b0_tMix {n m k : ℕ} {c u : MixedCode n m k}
    (hc : c ∈ b0CodeSet n m k) (hu : u ∈ tMixCodes n m k) :
    ¬ codePrimeSum c u := by
  rcases Finset.mem_image.mp hc with ⟨j₀, _, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨gh, _, rfl⟩
  rw [b0Code_def, codePrimeSum_iff]
  rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
  · simp at hi
  · by_cases h : j = j₀
    · subst h
      dsimp only at hj
      rw [Function.update_self] at hj
      revert hj
      cases gh.1 j <;> decide
    · simp [Function.update_of_ne h, fin3_max_two_left_mixed] at hj
  · simp at ht

/-- Master quotient pigeonhole lemma on `validMixedCodes n m k`. -/
private lemma card_codes_sdiff_le_two_pow {n m k : ℕ} (h3 : 3 ≤ n + m + k)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    [Fintype (NonTrivialIdeal (MixedRing R₁ R₂ F))]
    [DecidableEq (NonTrivialIdeal (MixedRing R₁ R₂ F))]
    {S : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F))}
    (hS : (primeIdealSumGraph (MixedRing R₁ R₂ F)).IsMetricGenerator (S : Set _))
    {U Q' : Finset (MixedCode n m k)}
    (hU_valid : U ⊆ validMixedCodes n m k)
    (hU_zero : ∀ u ∈ U, u.1 = fun _ ↦ 0)
    (hQ'_sub : Q' ⊆ (validMixedCodes n m k).filter fun c ↦
      Finset.univ.filter (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦ mixedClass v = c) ⊆ S)
    (hrest : ∀ c ∈ ((validMixedCodes n m k).filter fun c ↦
        Finset.univ.filter
          (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦ mixedClass v = c) ⊆ S) \ Q',
      (∀ u ∈ U, ∀ v ∈ U, (codePrimeSum c u ↔ codePrimeSum c v)) ∨
        (∃ q ∈ Q', ∀ u ∈ U, (codePrimeSum c u ↔ codePrimeSum q u))) :
    (U \ ((validMixedCodes n m k).filter fun c ↦
      Finset.univ.filter
        (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦ mixedClass v = c) ⊆ S)).card ≤
      2 ^ Q'.card := by
  classical
  let G := primeIdealSumGraph (MixedRing R₁ R₂ F)
  let fib : MixedCode n m k → Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) :=
    fun c ↦ Finset.univ.filter fun v ↦ mixedClass v = c
  let E : Finset (MixedCode n m k) := (validMixedCodes n m k).filter fun c ↦ fib c ⊆ S
  have hne_out : ∀ c ∈ validMixedCodes n m k \ E, (fib c \ S).Nonempty := by
    intro c hc
    rw [Finset.sdiff_nonempty]
    have hc' := Finset.mem_sdiff.mp hc
    exact fun hsub ↦ hc'.2 (Finset.mem_filter.mpr ⟨hc'.1, hsub⟩)
  let pickOut : {c // c ∈ U \ E} → NonTrivialIdeal (MixedRing R₁ R₂ F) := fun c ↦
    (hne_out c.1 (Finset.sdiff_subset_sdiff hU_valid (Finset.Subset.refl E) c.2)).choose
  have hpick_spec : ∀ c : {c // c ∈ U \ E}, mixedClass (pickOut c) = c.1 ∧ pickOut c ∉ S := by
    intro c
    have hm :=
      (hne_out c.1 (Finset.sdiff_subset_sdiff hU_valid (Finset.Subset.refl E) c.2)).choose_spec
    simp only [fib, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  have hpick_inj : Function.Injective pickOut := by
    intro c₁ c₂ h
    apply Subtype.ext
    rw [← (hpick_spec c₁).1, ← (hpick_spec c₂).1, h]
  let Uv : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) := Finset.univ.image pickOut
  have hUv_card : Uv.card = (U \ E).card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
  let W₀ : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) :=
    Q'.attach.image fun q ↦
      repOfValidCode R₁ R₂ F hR₁ hu q.1 (Finset.mem_filter.mp (hQ'_sub q.2)).1
  have hW₀_sub_S : W₀ ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨q, hq⟩, _, rfl⟩
    have hqE := Finset.mem_filter.mp (hQ'_sub hq)
    apply hqE.2
    simp [mixedClass_repOfValidCode]
  have hdisj : Disjoint Uv W₀ := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    rcases Finset.mem_image.mp hxU with ⟨c, _, rfl⟩
    exact (hpick_spec c).2 (hW₀_sub_S hxW)
  have hed_iff : ∀ (z x y : NonTrivialIdeal (MixedRing R₁ R₂ F)),
      z ∈ S → x ∉ S → y ∉ S →
      (G.edist z x = G.edist z y ↔
        (codePrimeSum (mixedClass z) (mixedClass x) ↔
          codePrimeSum (mixedClass z) (mixedClass y))) := by
    intro z x y hzS hxS hyS
    have hzx : z ≠ x := fun h ↦ hxS (h ▸ hzS)
    have hzy : z ≠ y := fun h ↦ hyS (h ▸ hzS)
    have hd_zx := edist_le_two_mixedRing h3 hR₁ hu z x
    have hd_zy := edist_le_two_mixedRing h3 hR₁ hu z y
    constructor
    · intro hed
      have hadj_iff : G.Adj z x ↔ G.Adj z y := by
        rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hed]
      rw [adj_mixedRing_iff_codePrimeSum hu, adj_mixedRing_iff_codePrimeSum hu] at hadj_iff
      exact ⟨fun h ↦ (hadj_iff.mp ⟨hzx, h⟩).2, fun h ↦ (hadj_iff.mpr ⟨hzy, h⟩).2⟩
    · intro hcp
      by_cases hadj : G.Adj z x
      · have hadj' : G.Adj z y :=
          (adj_mixedRing_iff_codePrimeSum hu z y).mpr
            ⟨hzy, hcp.mp ((adj_mixedRing_iff_codePrimeSum hu z x).mp hadj).2⟩
        rw [(edist_eq_one_iff_adj G).mpr hadj, (edist_eq_one_iff_adj G).mpr hadj']
      · have hnadj' : ¬ G.Adj z y := fun hy ↦
          hadj ((adj_mixedRing_iff_codePrimeSum hu z x).mpr
            ⟨hzx, hcp.mpr ((adj_mixedRing_iff_codePrimeSum hu z y).mp hy).2⟩)
        rw [edist_eq_two_of_not_adj G hzx hadj hd_zx,
          edist_eq_two_of_not_adj G hzy hnadj' hd_zy]
  have hcomm : ∀ a b, G.edist a b = G.edist b a := fun _ _ ↦ SimpleGraph.edist_comm
  have hres : ∀ x ∈ Uv, ∀ y ∈ Uv, (∀ w ∈ W₀, G.edist w x = G.edist w y) → x = y := by
    intro x hxU y hyU hW₀_eq
    rcases Finset.mem_image.mp hxU with ⟨cu, _, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨cv, _, rfl⟩
    have hx_spec := hpick_spec cu
    have hy_spec := hpick_spec cv
    have hcuU : cu.1 ∈ U := (Finset.mem_sdiff.mp cu.2).1
    have hcvU : cv.1 ∈ U := (Finset.mem_sdiff.mp cv.2).1
    apply (G.isMetricGenerator_iff (S : Set _)).mp hS
    intro w hwS
    by_cases hwE : mixedClass w ∈ E
    · by_cases hwQ : mixedClass w ∈ Q'
      · let w₀ := repOfValidCode R₁ R₂ F hR₁ hu (mixedClass w) (Finset.mem_filter.mp hwE).1
        have hw₀W : w₀ ∈ W₀ :=
          Finset.mem_image.mpr ⟨⟨mixedClass w, hwQ⟩, Finset.mem_attach _ _, rfl⟩
        have hw₀S : w₀ ∈ S := hW₀_sub_S hw₀W
        have hcls : mixedClass w = mixedClass w₀ := (mixedClass_repOfValidCode _ _ _ _ _ _ _).symm
        have htwin_w := twin_of_mixedClass_eq hu hcls
        have hex_x : G.edist (pickOut cu) w = G.edist (pickOut cu) w₀ :=
          edist_eq_of_adj_iff G htwin_w
            (fun h ↦ hx_spec.2 (h ▸ hwS)) (fun h ↦ hx_spec.2 (h ▸ hw₀S))
        have hex_y : G.edist (pickOut cv) w = G.edist (pickOut cv) w₀ :=
          edist_eq_of_adj_iff G htwin_w
            (fun h ↦ hy_spec.2 (h ▸ hwS)) (fun h ↦ hy_spec.2 (h ▸ hw₀S))
        rw [hcomm w, hcomm w, hex_x, hex_y, hcomm _ w₀, hcomm _ w₀]
        exact hW₀_eq w₀ hw₀W
      · rw [hed_iff w (pickOut cu) (pickOut cv) hwS hx_spec.2 hy_spec.2, hx_spec.1, hy_spec.1]
        rcases hrest (mixedClass w) (Finset.mem_sdiff.mpr ⟨hwE, hwQ⟩) with hconst | ⟨q, hqQ, hmatch⟩
        · exact hconst cu.1 hcuU cv.1 hcvU
        · let wq := repOfValidCode R₁ R₂ F hR₁ hu q (Finset.mem_filter.mp (hQ'_sub hqQ)).1
          have hwqW : wq ∈ W₀ :=
            Finset.mem_image.mpr ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, rfl⟩
          have hwq_eq := (hed_iff wq (pickOut cu) (pickOut cv) (hW₀_sub_S hwqW)
            hx_spec.2 hy_spec.2).mp (hW₀_eq wq hwqW)
          rw [mixedClass_repOfValidCode, hx_spec.1, hy_spec.1] at hwq_eq
          exact (hmatch cu.1 hcuU).trans (hwq_eq.trans (hmatch cv.1 hcvU).symm)
    · have hw_valid := mixedClass_mem_validMixedCodes hu w
      obtain ⟨w', hw'_out⟩ := hne_out (mixedClass w) (Finset.mem_sdiff.mpr ⟨hw_valid, hwE⟩)
      simp only [fib, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hw'_out
      have hww' : w ≠ w' := fun h ↦ hw'_out.2 (h ▸ hwS)
      obtain ⟨i₀, hi₀⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu hw'_out.1.symm hww'
      rw [hed_iff w (pickOut cu) (pickOut cv) hwS hx_spec.2 hy_spec.2, hx_spec.1, hy_spec.1]
      have hnu := not_codePrimeSum_of_zero hi₀ (congrFun (hU_zero cu.1 hcuU) i₀)
      have hnv := not_codePrimeSum_of_zero hi₀ (congrFun (hU_zero cv.1 hcvU) i₀)
      exact ⟨fun h ↦ (hnu h).elim, fun h ↦ (hnv h).elim⟩
  have hle := card_le_two_pow_of_resolves_on G hdisj
    (fun w _ x _ ↦ edist_le_two_mixedRing h3 hR₁ hu w x) hres
  have hW₀_card : W₀.card ≤ Q'.card :=
    Finset.card_image_le.trans (by simp)
  rw [← hUv_card]
  exact hle.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hW₀_card)

/-- Key twin-excess theorem: when `m ∈ {0} ∪ [4, ∞)` and `k ∈ {0} ∪ [4, ∞)`, any metric
generator `S` contains at least `2 * m + k` complete twin fibers. -/
theorem two_mul_add_le_excess {n m k : ℕ}
    (hm : m = 0 ∨ 4 ≤ m) (hk : k = 0 ∨ 4 ≤ k)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    [Fintype (NonTrivialIdeal (MixedRing R₁ R₂ F))]
    [DecidableEq (NonTrivialIdeal (MixedRing R₁ R₂ F))]
    {S : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F))}
    (hS : (primeIdealSumGraph (MixedRing R₁ R₂ F)).IsMetricGenerator (S : Set _)) :
    2 * m + k ≤ ((validMixedCodes n m k).filter fun c ↦
      Finset.univ.filter
        (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦ mixedClass v = c) ⊆ S).card := by
  let E := (validMixedCodes n m k).filter fun c ↦
    Finset.univ.filter (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦ mixedClass v = c) ⊆ S
  change 2 * m + k ≤ E.card
  rcases hm with rfl | hm4 <;> rcases hk with rfl | hk4
  · exact Nat.zero_le _
  · -- Case `m = 0, k ≥ 4`
    have h3 : 3 ≤ n + 0 + k := by omega
    have hpig := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
      (uFldCodes_subset_valid n 0 k)
      (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
      (Finset.Subset.refl E)
      (fun c hc ↦ ((Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp hc).1).elim)
    have hsdiff : (2 ^ k - 2) - E.card ≤ (uFldCodes n 0 k \ E).card := by
      have hle : (uFldCodes n 0 k ∩ E).card ≤ E.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hs : (uFldCodes n 0 k \ E).card = 2 ^ k - 2 - (uFldCodes n 0 k ∩ E).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, card_uFldCodes (by omega)]
      omega
    simpa using le_of_two_pow_le_add_two hk4 (hsdiff.trans hpig)
  · -- Case `m ≥ 4, k = 0`
    have h3 : 3 ≤ n + m + 0 := by omega
    let B₀ := b0CodeSet n m 0
    let J' := jPrimeCodes n m 0
    have hdisj_BJ : Disjoint B₀ J' := disjoint_b0_jPrime (by omega)
    let a := (B₀ ∩ E).card
    let tJ := (J' ∩ E).card
    have ha_le : a ≤ m :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_b0CodeSet n m 0)
    by_cases ha_lt : a ≤ m - 1
    · have hpigJ := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
        (jPrimeCodes_subset_valid n m 0)
        (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
        (Finset.inter_subset_right : B₀ ∩ E ⊆ E)
        (fun c hc ↦ Or.inl fun u huU v hvU ↦ by
          have hcE := (Finset.mem_sdiff.mp hc).1
          have hcB : c ∉ B₀ :=
            fun hB ↦ (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mpr ⟨hB, hcE⟩)
          exact codePrimeSum_const_on_jPrime hcB huU hvU)
      change (J' \ E).card ≤ 2 ^ a at hpigJ
      have hJsdiff : (J' \ E).card = 2 ^ m - 1 - tJ := by
        rw [Finset.card_sdiff, Finset.inter_comm, card_jPrimeCodes]
      rw [hJsdiff] at hpigJ
      have hat := two_mul_add_two_le_of_jPrime hm4 ha_lt hpigJ
      have hsub : (B₀ ∩ E) ∪ (J' ∩ E) ⊆ E :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hdisj_E : Disjoint (B₀ ∩ E) (J' ∩ E) :=
        hdisj_BJ.mono Finset.inter_subset_left Finset.inter_subset_left
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_E] at hcard_le
      omega
    · have ha_eq : a = m := by omega
      have hB₀_sub : B₀ ⊆ E := by
        have heq : B₀ ∩ E = B₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by change B₀.card ≤ a; rw [card_b0CodeSet]; omega)
        exact heq ▸ Finset.inter_subset_right
      let Tᵤ := tUntCodes n m 0
      let Sin := (Tᵤ \ B₀) ∩ E
      let Cout := E \ (B₀ ∪ Tᵤ)
      have hpigT := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
        (tUntCodes_subset_valid n m 0)
        (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
        (Finset.sdiff_subset : Cout ⊆ E)
        (fun c hc ↦ Or.inl fun u huU v hvU ↦ by
          have hcE := (Finset.mem_sdiff.mp hc).1
          have hcBT : c ∈ B₀ ∪ Tᵤ := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mpr ⟨hcE, hnot⟩)
          rcases Finset.mem_union.mp hcBT with hcB | hcT
          · simp [not_codePrimeSum_b0_tUnt hcB huU, not_codePrimeSum_b0_tUnt hcB hvU]
          · simp [not_codePrimeSum_tUnt_tUnt hcT huU, not_codePrimeSum_tUnt_tUnt hcT hvU])
      change (Tᵤ \ E).card ≤ 2 ^ Cout.card at hpigT
      have hE_part : E.card = m + Sin.card + Cout.card := by
        have hd1 : Disjoint B₀ Sin :=
          Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_sdiff_self_right
        have hd2 : Disjoint (B₀ ∪ Sin) Cout := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxnot := (Finset.mem_sdiff.mp hx2).2
          rcases Finset.mem_union.mp hx1 with hxB | hxS
          · exact hxnot (Finset.mem_union_left _ hxB)
          · exact hxnot
              (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxS).1).1)
        have hunion : B₀ ∪ Sin ∪ Cout = E := by
          ext x
          simp only [Sin, Cout, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, not_or]
          constructor
          · rintro ((hxB | ⟨_, hxE⟩) | ⟨hxE, _⟩)
            · exact hB₀_sub hxB
            · exact hxE
            · exact hxE
          · intro hxE
            by_cases hxB : x ∈ B₀
            · exact Or.inl (Or.inl hxB)
            · by_cases hxT : x ∈ Tᵤ
              · exact Or.inl (Or.inr ⟨⟨hxT, hxB⟩, hxE⟩)
              · exact Or.inr ⟨hxE, hxB, hxT⟩
        have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          card_b0CodeSet] at hc
        omega
      have hTsdiff : 2 ^ m - 2 - m - Sin.card ≤ (Tᵤ \ E).card := by
        have hsub_TE : Tᵤ ∩ E ⊆ B₀ ∪ Sin := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxT, hxE⟩
          by_cases hxB : x ∈ B₀
          · exact Finset.mem_union_left _ hxB
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxB⟩, hxE⟩)
        have hTE_le : (Tᵤ ∩ E).card ≤ m + Sin.card :=
          (Finset.card_le_card hsub_TE).trans
            ((Finset.card_union_le _ _).trans (by rw [card_b0CodeSet]))
        have hs : (Tᵤ \ E).card = 2 ^ m - 2 - (Tᵤ ∩ E).card := by
          rw [Finset.card_sdiff, Finset.inter_comm, card_tUntCodes (by omega)]
        omega
      have hcomb := hTsdiff.trans hpigT
      by_contra hlt
      have hsum_le : Cout.card + Sin.card ≤ m - 1 := by omega
      have hpow1 := two_pow_add_le_two_pow_sum_mixed Cout.card Sin.card
      have hpow2 : 2 ^ (Cout.card + Sin.card) ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hsum_le
      have hbig := add_four_le_two_pow_pred hm4
      have hpow_m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        omega
      omega
  · -- Case `m ≥ 4, k ≥ 4`
    have h3 : 3 ≤ n + m + k := by omega
    let B₀ := b0CodeSet n m k
    let J' := jPrimeCodes n m k
    have hdisj_BJ : Disjoint B₀ J' := disjoint_b0_jPrime (by omega)
    let a := (B₀ ∩ E).card
    let tJ := (J' ∩ E).card
    let Q := E \ (B₀ ∪ J')
    have ha_le : a ≤ m :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_b0CodeSet n m k)
    have hE_split : E.card = a + tJ + Q.card := by
      have hd1 : Disjoint (B₀ ∩ E) (J' ∩ E) :=
        hdisj_BJ.mono Finset.inter_subset_left Finset.inter_subset_left
      have hd2 : Disjoint ((B₀ ∩ E) ∪ (J' ∩ E)) Q := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxnot := (Finset.mem_sdiff.mp hx2).2
        rcases Finset.mem_union.mp hx1 with hxB | hxJ
        · exact hxnot (Finset.mem_union_left _ (Finset.mem_inter.mp hxB).1)
        · exact hxnot (Finset.mem_union_right _ (Finset.mem_inter.mp hxJ).1)
      have hunion : (B₀ ∩ E) ∪ (J' ∩ E) ∪ Q = E := by
        ext x
        simp only [Q, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, not_or]
        tauto
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
      omega
    by_cases ha_lt : a ≤ m - 1
    · have hpigJ := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
        (jPrimeCodes_subset_valid n m k)
        (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
        (Finset.inter_subset_right : B₀ ∩ E ⊆ E)
        (fun c hc ↦ Or.inl fun u huU v hvU ↦ by
          have hcE := (Finset.mem_sdiff.mp hc).1
          have hcB : c ∉ B₀ :=
            fun hB ↦ (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mpr ⟨hB, hcE⟩)
          exact codePrimeSum_const_on_jPrime hcB huU hvU)
      change (J' \ E).card ≤ 2 ^ a at hpigJ
      have hJsdiff : (J' \ E).card = 2 ^ m - 1 - tJ := by
        rw [Finset.card_sdiff, Finset.inter_comm, card_jPrimeCodes]
      rw [hJsdiff] at hpigJ
      have hat := two_mul_add_two_le_of_jPrime hm4 ha_lt hpigJ
      -- Bound `Q.card` via `uFldCodes`
      let Uf := uFldCodes n m k
      have hUf_disj : Disjoint Uf (B₀ ∪ J') :=
        Finset.disjoint_union_right.mpr ⟨(disjoint_b0_uFld n m k).symm,
          (disjoint_jPrime_uFld n m k).symm⟩
      have hUf_sdiff : 2 ^ k - 2 - Q.card ≤ (Uf \ E).card := by
        have hsub : Uf ∩ E ⊆ Q := fun x hx ↦ by
          rcases Finset.mem_inter.mp hx with ⟨hxU, hxE⟩
          exact Finset.mem_sdiff.mpr ⟨hxE, Finset.disjoint_left.mp hUf_disj hxU⟩
        have hle := Finset.card_le_card hsub
        have hs : (Uf \ E).card = 2 ^ k - 2 - (Uf ∩ E).card := by
          rw [Finset.card_sdiff, Finset.inter_comm, card_uFldCodes (by omega)]
        omega
      have hUf_pig : (Uf \ E).card ≤ 2 ^ (Q.card + 1) := by
        by_cases hJne : (J' ∩ E).Nonempty
        · obtain ⟨c₀, hc₀⟩ := hJne
          let Q' := insert c₀ Q
          have hQ'_sub : Q' ⊆ E :=
            Finset.insert_subset (Finset.mem_inter.mp hc₀).2 Finset.sdiff_subset
          have hp := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
            (uFldCodes_subset_valid n m k)
            (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
            hQ'_sub
            (fun c hc ↦ by
              have hcE := (Finset.mem_sdiff.mp hc).1
              have hcQ : c ∉ Q := fun hQ ↦
                (Finset.mem_sdiff.mp hc).2 (Finset.mem_insert_of_mem hQ)
              have hcBJ : c ∈ B₀ ∪ J' := by
                by_contra hnot
                exact hcQ (Finset.mem_sdiff.mpr ⟨hcE, hnot⟩)
              rcases Finset.mem_union.mp hcBJ with hcB | hcJ
              · exact Or.inl fun u huU v hvU ↦ by
                  simp [not_codePrimeSum_b0_uFld hcB huU, not_codePrimeSum_b0_uFld hcB hvU]
              · exact Or.inr ⟨c₀, Finset.mem_insert_self c₀ Q, fun u huU ↦
                  codePrimeSum_eq_on_uFld_of_jPrime hcJ (Finset.mem_inter.mp hc₀).1 huU⟩)
          exact hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_insert_le c₀ Q))
        · rw [Finset.not_nonempty_iff_eq_empty] at hJne
          have hp := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
            (uFldCodes_subset_valid n m k)
            (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
            (Finset.sdiff_subset : Q ⊆ E)
            (fun c hc ↦ by
              have hcE := (Finset.mem_sdiff.mp hc).1
              have hcBJ : c ∈ B₀ ∪ J' := by
                by_contra hnot
                exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mpr ⟨hcE, hnot⟩)
              rcases Finset.mem_union.mp hcBJ with hcB | hcJ
              · exact Or.inl fun u huU v hvU ↦ by
                  simp [not_codePrimeSum_b0_uFld hcB huU, not_codePrimeSum_b0_uFld hcB hvU]
              · exfalso
                have hmem : c ∈ J' ∩ E := Finset.mem_inter.mpr ⟨hcJ, hcE⟩
                rw [hJne] at hmem
                exact Finset.notMem_empty c hmem)
          exact hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))
      have hQ_ge := le_succ_of_two_pow_le_succ hk4 (hUf_sdiff.trans hUf_pig)
      omega
    · have ha_eq : a = m := by omega
      have hB₀_sub : B₀ ⊆ E := by
        have heq : B₀ ∩ E = B₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by change B₀.card ≤ a; rw [card_b0CodeSet]; omega)
        exact heq ▸ Finset.inter_subset_right
      let Tm := tMixCodes n m k
      have hpigT := card_codes_sdiff_le_two_pow h3 hR₁ hu hS
        (tMixCodes_subset_valid n m k)
        (fun u huU ↦ by rcases Finset.mem_image.mp huU with ⟨_, _, rfl⟩; rfl)
        (Finset.sdiff_subset : E \ B₀ ⊆ E)
        (fun c hc ↦ Or.inl fun u huU v hvU ↦ by
          have hcE := (Finset.mem_sdiff.mp hc).1
          have hcB : c ∈ B₀ := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mpr ⟨hcE, hnot⟩)
          simp [not_codePrimeSum_b0_tMix hcB huU, not_codePrimeSum_b0_tMix hcB hvU])
      change (Tm \ E).card ≤ 2 ^ (E \ B₀).card at hpigT
      have hTsdiff : 2 ^ (m + k) - 2 - E.card ≤ (Tm \ E).card := by
        have hle : (Tm ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        have hs : (Tm \ E).card = 2 ^ (m + k) - 2 - (Tm ∩ E).card := by
          rw [Finset.card_sdiff, Finset.inter_comm, card_tMixCodes (by omega)]
        omega
      have hEB_card : (E \ B₀).card = E.card - m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀_sub, card_b0CodeSet]
      have hcomb : 2 ^ (m + k) - 2 - E.card ≤ 2 ^ (E.card - m) := by
        rw [← hEB_card]
        exact hTsdiff.trans hpigT
      by_contra hlt
      have hd_le : E.card - m ≤ m + k - 1 := by omega
      have hpow_le : 2 ^ (E.card - m) ≤ 2 ^ (m + k - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hd_le
      have hbig := two_mul_add_one_lt_two_pow_pred (s := m + k) (by omega)
      have hpow_mk : 2 ^ (m + k) = 2 ^ (m + k - 1) + 2 ^ (m + k - 1) := by
        conv_lhs => rw [show m + k = (m + k - 1) + 1 by omega, pow_succ]
        omega
      omega

/-- Lower bound for `PIS(MixedRing R₁ R₂ F)` when `2 ≤ n` and `m, k ∈ {0} ∪ [4, ∞)`. -/
theorem metricDim_mixedRing_ge_pos {n m k : ℕ} (hn : 2 ≤ n)
    (hm : m = 0 ∨ 4 ≤ m) (hk : k = 0 ∨ 4 ≤ k)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    Nat.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) - (3 ^ (n + m) * 2 ^ k - 1) +
      (2 * m + k) ≤ (primeIdealSumGraph (MixedRing R₁ R₂ F)).metricDim := by
  classical
  have : Finite (Ideal (MixedRing R₁ R₂ F)) := finite_ideal_mixedRing hu
  have := Fintype.ofFinite (NonTrivialIdeal (MixedRing R₁ R₂ F))
  obtain ⟨S, hScard, hS⟩ := (primeIdealSumGraph (MixedRing R₁ R₂ F)).exists_finset_card_eq_metricDim
  have htw := card_add_card_classes_eq_of_twin
    (primeIdealSumGraph (MixedRing R₁ R₂ F)) mixedClass (validMixedCodes n m k)
    (mixedClass_mem_validMixedCodes hu) (fun x y hxy ↦ twin_of_mixedClass_eq hu hxy) hS
  rw [← Finset.card_filter] at htw
  have hex := two_mul_add_le_excess hm hk hR₁ hu hS
  have hlt : 3 ^ (n + m) * 2 ^ k < Fintype.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) := by
    rw [← Nat.card_eq_fintype_card]
    exact three_pow_mul_two_pow_lt_card_nonTrivialIdeal hn hR₁ hu
  rw [card_validMixedCodes_pos (by omega)] at htw
  rw [Nat.card_eq_fintype_card, ← hScard]
  omega

/-- Lower bound for `PIS(MixedRing R₁ R₂ F)` when `n = 0`, `m, k ∈ {0} ∪ [4, ∞)`, and
`1 ≤ m + k`. -/
theorem metricDim_mixedRing_ge_zero {m k : ℕ} (hmk : 1 ≤ m + k)
    (hm : m = 0 ∨ 4 ≤ m) (hk : k = 0 ∨ 4 ≤ k)
    {R₁ : Fin 0 → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    2 * m + k ≤ (primeIdealSumGraph (MixedRing R₁ R₂ F)).metricDim := by
  classical
  have : Finite (Ideal (MixedRing R₁ R₂ F)) := finite_ideal_mixedRing hu
  have := Fintype.ofFinite (NonTrivialIdeal (MixedRing R₁ R₂ F))
  obtain ⟨S, hScard, hS⟩ := (primeIdealSumGraph (MixedRing R₁ R₂ F)).exists_finset_card_eq_metricDim
  have htw := card_add_card_classes_eq_of_twin
    (primeIdealSumGraph (MixedRing R₁ R₂ F)) mixedClass (validMixedCodes 0 m k)
    (mixedClass_mem_validMixedCodes hu) (fun x y hxy ↦ twin_of_mixedClass_eq hu hxy) hS
  rw [← Finset.card_filter] at htw
  have hex := two_mul_add_le_excess hm hk hR₁ hu hS
  have hV_eq : Fintype.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) =
      (validMixedCodes 0 m k).card := by
    rw [← Nat.card_eq_fintype_card, card_nonTrivialIdeal_mixedRing_zero hmk hR₁ hu,
      card_validMixedCodes_zero hmk]
  rw [← hScard]
  omega

end LowerBounds

/-! ### Repaired Corollary 3.2 (`\label{isomorphismqwen}`) -/

section Corollary32

private lemma eq_zero_or_four_le_of_notMem {x : ℕ} (hx : x ∉ ({1, 2, 3} : Finset ℕ)) :
    x = 0 ∨ 4 ≤ x := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  omega

/-- **Repaired Corollary 3.2 (positive `S₁`-block, `2 ≤ n`)** (`\label{isomorphismqwen}`):
If `R ≃+* S₁ × S₂ × S₃` with `S₁ ≃+* ∀ i : Fin n, R₁ i` (`2 ≤ n`, in particular for all
`n ≥ 4`), `S₂ ≃+* ∀ j : Fin m, R₂ j`, and `S₃ ≃+* ∀ t : Fin k, F t`, where `m, k ∉ {1, 2, 3}`,
each `R₁ i` is an Artinian local PIR with `|A(R₁ i)^*| ≥ 2`, each `R₂ j` is a local ring with
`|A(R₂ j)^*| = 1` (hence automatically Artinian), and each `F t` is a field, then
`dim_M(PIS(R)) = |A(R)^*| - 3 ^ (n + m) * 2 ^ k + 2 * m + k + 1`
(correcting the `+ 2` off-by-one constant in the printed formula). -/
theorem corollary_3_2_repaired_pos
    {R S₁ S₂ S₃ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing S₃]
    {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (eR : R ≃+* S₁ × S₂ × S₃)
    (e₁ : S₁ ≃+* ∀ i : Fin n, R₁ i)
    (e₂ : S₂ ≃+* ∀ j : Fin m, R₂ j)
    (e₃ : S₃ ≃+* ∀ t : Fin k, F t)
    (hn : 2 ≤ n)
    (hm : m ∉ ({1, 2, 3} : Finset ℕ))
    (hk : k ∉ ({1, 2, 3} : Finset ℕ))
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    (hR₂ : ∀ j, Nat.card (NonTrivialIdeal (R₂ j)) = 1) :
    (primeIdealSumGraph R).metricDim =
      Nat.card (NonTrivialIdeal R) - 3 ^ (n + m) * 2 ^ k + 2 * m + k + 1 := by
  let eTot : R ≃+* MixedRing R₁ R₂ F :=
    eR.trans (prodRingEquivCongr e₁ (prodRingEquivCongr e₂ e₃))
  have hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j) := fun j ↦
    hasUniqueNonTrivialIdeal_iff_card_eq_one.mpr (hR₂ j)
  rw [metricDim_primeIdealSumGraph_congr eTot, card_nonTrivialIdeal_congr eTot]
  have hle := metricDim_mixedRing_le_pos hn hR₁ hu (F := F)
  have hge := metricDim_mixedRing_ge_pos hn
    (eq_zero_or_four_le_of_notMem hm) (eq_zero_or_four_le_of_notMem hk) hR₁ hu (F := F)
  have hlt := three_pow_mul_two_pow_lt_card_nonTrivialIdeal hn hR₁ hu (F := F)
  have hpos : 1 ≤ 3 ^ (n + m) * 2 ^ k :=
    Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))
  omega

/-- **Repaired Corollary 3.2 (empty `S₁`-block, `n = 0`)** (`\label{isomorphismqwen}`):
When `n = 0`, `m, k ∉ {1, 2, 3}`, and `(m, k) ≠ (0, 0)`, the printed integer formula
`|A(R)^*| - 3 ^ (n + m) * 2 ^ k + 2 * m + k + 2` holds and simplifies to `2 * m + k`. -/
theorem corollary_3_2_repaired_zero
    {R S₁ S₂ S₃ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing S₃]
    {m k : ℕ}
    (R₁ : Fin 0 → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (eR : R ≃+* S₁ × S₂ × S₃)
    (e₁ : S₁ ≃+* ∀ i : Fin 0, R₁ i)
    (e₂ : S₂ ≃+* ∀ j : Fin m, R₂ j)
    (e₃ : S₃ ≃+* ∀ t : Fin k, F t)
    (hm : m ∉ ({1, 2, 3} : Finset ℕ))
    (hk : k ∉ ({1, 2, 3} : Finset ℕ))
    (hmk : (m, k) ≠ (0, 0))
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    (hR₂ : ∀ j, Nat.card (NonTrivialIdeal (R₂ j)) = 1) :
    (primeIdealSumGraph R).metricDim = 2 * m + k ∧
      ((primeIdealSumGraph R).metricDim : ℤ) =
        (Nat.card (NonTrivialIdeal R) : ℤ) - 3 ^ (0 + m) * 2 ^ k + 2 * m + k + 2 := by
  let eTot : R ≃+* MixedRing R₁ R₂ F :=
    eR.trans (prodRingEquivCongr e₁ (prodRingEquivCongr e₂ e₃))
  have hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j) := fun j ↦
    hasUniqueNonTrivialIdeal_iff_card_eq_one.mpr (hR₂ j)
  have hm' := eq_zero_or_four_le_of_notMem hm
  have hk' := eq_zero_or_four_le_of_notMem hk
  have hmk4 : 4 ≤ m + k := by
    rcases hm' with rfl | hm4 <;> rcases hk' with rfl | hk4
    · exact (hmk rfl).elim
    · omega
    · omega
    · omega
  rw [metricDim_primeIdealSumGraph_congr eTot, card_nonTrivialIdeal_congr eTot]
  have hdim : (primeIdealSumGraph (MixedRing R₁ R₂ F)).metricDim = 2 * m + k :=
    le_antisymm (metricDim_mixedRing_le_zero (by omega) hR₁ hu)
      (metricDim_mixedRing_ge_zero (by omega) hm' hk' hR₁ hu)
  have hcard := card_nonTrivialIdeal_mixedRing_zero (by omega) hR₁ hu (F := F)
  have h2_le : 2 ≤ 3 ^ m * 2 ^ k := by
    rcases hm' with rfl | hm4
    · have : 16 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
      simp; omega
    · have : 81 ≤ 3 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hm4
      have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
  refine ⟨hdim, ?_⟩
  rw [hdim, hcard, zero_add, Nat.cast_sub h2_le]
  push_cast
  ring

/-- **Unified Repaired Corollary 3.2** (`\label{isomorphismqwen}`):
For all `n, m, k ∉ {1, 2, 3}` with `(n, m, k) ≠ (0, 0, 0)`,
`dim_M(PIS(R)) = |A(R)^*| - 3 ^ (n + m) * 2 ^ k + 2 * m + k + (if n = 0 then 2 else 1)` in `ℤ`. -/
theorem corollary_3_2_repaired
    {R S₁ S₂ S₃ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing S₃]
    {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (eR : R ≃+* S₁ × S₂ × S₃)
    (e₁ : S₁ ≃+* ∀ i : Fin n, R₁ i)
    (e₂ : S₂ ≃+* ∀ j : Fin m, R₂ j)
    (e₃ : S₃ ≃+* ∀ t : Fin k, F t)
    (hn : n ∉ ({1, 2, 3} : Finset ℕ))
    (hm : m ∉ ({1, 2, 3} : Finset ℕ))
    (hk : k ∉ ({1, 2, 3} : Finset ℕ))
    (hne : (n, m, k) ≠ (0, 0, 0))
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    (hR₂ : ∀ j, Nat.card (NonTrivialIdeal (R₂ j)) = 1) :
    ((primeIdealSumGraph R).metricDim : ℤ) =
      (Nat.card (NonTrivialIdeal R) : ℤ) - 3 ^ (n + m) * 2 ^ k + 2 * m + k +
        (if n = 0 then 2 else 1) := by
  rcases eq_zero_or_four_le_of_notMem hn with rfl | hn4
  · have hmk : (m, k) ≠ (0, 0) := fun h ↦ hne (by cases h; rfl)
    simp only [↓reduceIte]
    exact (corollary_3_2_repaired_zero R₁ R₂ F eR e₁ e₂ e₃ hm hk hmk hR₁ hR₂).2
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hpos := corollary_3_2_repaired_pos R₁ R₂ F eR e₁ e₂ e₃ (by omega) hm hk hR₁ hR₂
    let eTot : R ≃+* MixedRing R₁ R₂ F :=
      eR.trans (prodRingEquivCongr e₁ (prodRingEquivCongr e₂ e₃))
    have hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j) := fun j ↦
      hasUniqueNonTrivialIdeal_iff_card_eq_one.mpr (hR₂ j)
    have hlt : 3 ^ (n + m) * 2 ^ k < Nat.card (NonTrivialIdeal R) := by
      rw [card_nonTrivialIdeal_congr eTot]
      exact three_pow_mul_two_pow_lt_card_nonTrivialIdeal (by omega) hR₁ hu (F := F)
    rw [hpos]
    push_cast [Nat.cast_sub hlt.le]
    ring

end Corollary32

end

end Papers.arxiv_2303_05931
