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

public import Papers.arxiv_2303_05931.MixedProductsBase

/-!
# Cardinality Estimates and Resolving-Set Upper Bounds for Mixed Direct Products

This module establishes:
1. Exact and lower-bound cardinality estimates on `NonTrivialIdeal (MixedRing R₁ R₂ F)`:
   - `three_pow_mul_two_pow_lt_card_nonTrivialIdeal`: strict inequality
     `3 ^ (n + m) * 2 ^ k < |A(R)^*|` whenever `2 ≤ n`;
   - `card_nonTrivialIdeal_mixedRing_zero`: exact count `|A(R)^*| = 3 ^ m * 2 ^ k - 2` when
     `n = 0` and `1 ≤ m + k`.
2. Explicit resolving-set upper bounds on `dim_M(PIS(MixedRing R₁ R₂ F))`:
   - `metricDim_mixedRing_le_pos` (`2 ≤ n`);
   - `metricDim_mixedRing_le_zero` (`n = 0`, `2 ≤ m + k`).
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Explicit unfolding API for `MixedCode` definitions -/

section CodeAPI

/-- Explicit tuple formula for `botMixedCode`. -/
theorem botMixedCode_def (n m k : ℕ) :
    botMixedCode n m k = (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ false) := rfl

/-- Explicit tuple formula for `topMixedCode`. -/
theorem topMixedCode_def (n m k : ℕ) :
    topMixedCode n m k = (fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ true) := rfl

/-- Explicit tuple formula for `b0Code`. -/
theorem b0Code_def (n : ℕ) {m : ℕ} (k : ℕ) (j : Fin m) :
    b0Code n k j = (fun _ ↦ 2, Function.update (fun _ ↦ 2) j 0, fun _ ↦ true) := rfl

/-- Explicit tuple formula for `dCode`. -/
theorem dCode_def (n m : ℕ) {k : ℕ} (t : Fin k) :
    dCode n m t = (fun _ ↦ 2, fun _ ↦ 2, Function.update (fun _ ↦ true) t false) := rfl

/-- Explicit characterization of `codePrimeSum`. -/
theorem codePrimeSum_iff {n m k : ℕ} (c d : MixedCode n m k) :
    codePrimeSum c d ↔
      ((∃ i : Fin n, max (c.1 i) (d.1 i) = 1 ∧ ∀ i', i' ≠ i → max (c.1 i') (d.1 i') = 2) ∧
        (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
        (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
      ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
        (∃ j : Fin m, max (c.2.1 j) (d.2.1 j) = 1 ∧
          ∀ j', j' ≠ j → max (c.2.1 j') (d.2.1 j') = 2) ∧
        (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
      ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
        (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
        (∃ t : Fin k, (c.2.2 t = false ∧ d.2.2 t = false) ∧
          ∀ t', t' ≠ t → (c.2.2 t' || d.2.2 t') = true)) := Iff.rfl

/-- Membership criterion for `validMixedCodes n m k`. -/
theorem mem_validMixedCodes_iff {n m k : ℕ} {c : MixedCode n m k} :
    c ∈ validMixedCodes n m k ↔
      c ≠ topMixedCode n m k ∧ (n ≠ 0 ∨ c ≠ botMixedCode n m k) := by
  have hdef : validMixedCodes n m k =
      if n = 0 then Finset.univ \ {botMixedCode n m k, topMixedCode n m k}
      else Finset.univ.erase (topMixedCode n m k) := rfl
  rw [hdef]
  by_cases hn : n = 0 <;> simp [hn, not_or, and_comm]

/-- Membership criterion for `validMixedCodes 0 m k`. -/
theorem mem_validMixedCodes_zero_iff {m k : ℕ} {c : MixedCode 0 m k} :
    c ∈ validMixedCodes 0 m k ↔ c ≠ botMixedCode 0 m k ∧ c ≠ topMixedCode 0 m k := by
  rw [mem_validMixedCodes_iff]
  simp [and_comm]

/-- First-block evaluation of `decodeMixedCode`. -/
theorem decodeMixedCode_fst {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (c : MixedCode n m k) (i : Fin n) :
    (decodeMixedCode R₁ R₂ F c).1 i =
      if c.1 i = 0 then ⊥ else if c.1 i = 1 then IsLocalRing.maximalIdeal (R₁ i) else ⊤ := rfl

end CodeAPI

/-! ### Non-trivial ideal cardinality bounds -/

section CardinalityBounds

private lemma card_nonTrivialIdeal_add_two_of_nontrivial {A : Type*} [CommRing A] [Nontrivial A]
    [Finite (Ideal A)] :
    Nat.card (NonTrivialIdeal A) + 2 = Nat.card (Ideal A) := by
  classical
  have := Fintype.ofFinite (Ideal A)
  have := Fintype.ofFinite (NonTrivialIdeal A)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hbot_ne_top : (⊥ : Ideal A) ≠ ⊤ := bot_ne_top
  have hsub : (Finset.univ \ ({⊥, ⊤} : Finset (Ideal A))).card + 2 = Fintype.card (Ideal A) := by
    have hpair : ({⊥, ⊤} : Finset (Ideal A)).card = 2 := Finset.card_pair hbot_ne_top
    simpa [hpair] using Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ({⊥, ⊤} : Finset (Ideal A)))
  have heq : Fintype.card (NonTrivialIdeal A) =
      (Finset.univ \ ({⊥, ⊤} : Finset (Ideal A))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun I ↦ ⟨I.1, by simp [I.2.1, I.2.2]⟩
        invFun := fun I ↦ ⟨I.1, by
          have h := I.2
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at h
          exact h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  omega

private lemma three_pow_add_seven_le_four_pow {n : ℕ} (hn : 2 ≤ n) :
    3 ^ n + 7 ≤ 4 ^ n := by
  induction n with
  | zero => omega
  | succ d ih =>
    by_cases hd : 2 ≤ d
    · have := ih hd
      rw [pow_succ, pow_succ]
      omega
    · have : d = 1 := by omega
      subst this; norm_num

/-- Strict bound `3 ^ (n + m) * 2 ^ k < Nat.card (NonTrivialIdeal (MixedRing R₁ R₂ F))`
whenever `2 ≤ n` (ensuring natural-number subtraction in Corollary 3.2 never truncates). -/
theorem three_pow_mul_two_pow_lt_card_nonTrivialIdeal {n m k : ℕ} (hn : 2 ≤ n)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    3 ^ (n + m) * 2 ^ k < Nat.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) := by
  have : ∀ i, Finite (Ideal (R₁ i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : ∀ j, Finite (Ideal (R₂ j)) := fun j ↦ (hu j).finite_ideal
  have : ∀ t, Finite (Ideal (F t)) := fun t ↦
    Finite.of_surjective (fun b : Bool ↦ if b then (⊤ : Ideal (F t)) else ⊥) fun I ↦ by
      rcases Ideal.eq_bot_or_top I with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have : Finite (Ideal (MixedRing R₁ R₂ F)) := finite_ideal_mixedRing hu
  let i0 : Fin n := ⟨0, by omega⟩
  have : Nontrivial (R₁ i0) :=
    ⟨⟨0, 1, fun h01 ↦ (IsLocalRing.maximalIdeal.isMaximal (R₁ i0)).ne_top
      ((Ideal.eq_top_iff_one _).mpr (h01 ▸ (IsLocalRing.maximalIdeal (R₁ i0)).zero_mem))⟩⟩
  have : Nontrivial (MixedRing R₁ R₂ F) :=
    ⟨⟨0, (Pi.single i0 1, 0, 0), fun h ↦ zero_ne_one (α := R₁ i0)
      (by simpa using congrFun (congrArg Prod.fst h) i0)⟩⟩
  have h1 : ∀ i : Fin n, 4 ≤ Nat.card (Ideal (R₁ i)) := fun i ↦ by
    have : Nontrivial (R₁ i) :=
      ⟨⟨0, 1, fun h01 ↦ (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
        ((Ideal.eq_top_iff_one _).mpr (h01 ▸ (IsLocalRing.maximalIdeal (R₁ i)).zero_mem))⟩⟩
    have hc := card_nonTrivialIdeal_add_two_of_nontrivial (A := R₁ i)
    have hge := hR₁ i
    omega
  have h2 : ∀ j : Fin m, Nat.card (Ideal (R₂ j)) = 3 := fun j ↦ by
    have : Nontrivial (R₂ j) := (hu j).nontrivial
    have hc := card_nonTrivialIdeal_add_two_of_nontrivial (A := R₂ j)
    have h1' := hasUniqueNonTrivialIdeal_iff_card_eq_one.mp (hu j)
    omega
  have h3 : ∀ t : Fin k, Nat.card (Ideal (F t)) = 2 := fun t ↦ by
    have hc := card_nonTrivialIdeal_add_two_of_nontrivial (A := F t)
    have h0 : Nat.card (NonTrivialIdeal (F t)) = 0 := by
      rw [Nat.card_eq_zero]
      refine Or.inl ⟨fun (I : NonTrivialIdeal (F t)) ↦ ?_⟩
      rcases Ideal.eq_bot_or_top I.1 with hb | ht
      · exact I.2.1 hb
      · exact I.2.2 ht
    omega
  have hprod : 4 ^ n * (3 ^ m * 2 ^ k) ≤ Nat.card (Ideal (MixedRing R₁ R₂ F)) := by
    rw [Nat.card_congr (mixedIdealEquiv R₁ R₂ F).toEquiv, Nat.card_prod, Nat.card_prod,
      Nat.card_pi, Nat.card_pi, Nat.card_pi]
    have hp1 : 4 ^ n ≤ ∏ i : Fin n, Nat.card (Ideal (R₁ i)) := by
      calc 4 ^ n = ∏ _i : Fin n, 4 := by simp
        _ ≤ ∏ i : Fin n, Nat.card (Ideal (R₁ i)) := Finset.prod_le_prod fun i _ ↦ h1 i
    have hp2 : (∏ j : Fin m, Nat.card (Ideal (R₂ j))) = 3 ^ m := by simp [h2]
    have hp3 : (∏ t : Fin k, Nat.card (Ideal (F t))) = 2 ^ k := by simp [h3]
    rw [hp2, hp3]
    exact Nat.mul_le_mul_right _ hp1
  have hnt := card_nonTrivialIdeal_add_two_of_nontrivial (A := MixedRing R₁ R₂ F)
  have h34 := three_pow_add_seven_le_four_pow hn
  have hpos : 1 ≤ 3 ^ m * 2 ^ k :=
    Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))
  have hexp : 3 ^ (n + m) * 2 ^ k + 7 ≤ 4 ^ n * (3 ^ m * 2 ^ k) := by
    calc 3 ^ (n + m) * 2 ^ k + 7
        = 3 ^ n * (3 ^ m * 2 ^ k) + 7 := by rw [pow_add, mul_assoc]
      _ ≤ 3 ^ n * (3 ^ m * 2 ^ k) + 7 * (3 ^ m * 2 ^ k) :=
          Nat.add_le_add_left (by omega) _
      _ = (3 ^ n + 7) * (3 ^ m * 2 ^ k) := by ring
      _ ≤ 4 ^ n * (3 ^ m * 2 ^ k) := Nat.mul_le_mul_right _ h34
  omega

/-- Exact cardinality `3 ^ m * 2 ^ k - 2` of `NonTrivialIdeal (MixedRing R₁ R₂ F)` when
`n = 0` and `1 ≤ m + k`. -/
theorem card_nonTrivialIdeal_mixedRing_zero {m k : ℕ} (hmk : 1 ≤ m + k)
    {R₁ : Fin 0 → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    Nat.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) = 3 ^ m * 2 ^ k - 2 := by
  classical
  have : Finite (Ideal (MixedRing R₁ R₂ F)) := finite_ideal_mixedRing hu
  have := Fintype.ofFinite (NonTrivialIdeal (MixedRing R₁ R₂ F))
  rw [Nat.card_eq_fintype_card, ← card_validMixedCodes_zero hmk]
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun v : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦
        (⟨mixedClass v, mixedClass_mem_validMixedCodes hu v⟩ :
          {c // c ∈ validMixedCodes 0 m k})) := by
      intro x y h
      by_contra hne
      obtain ⟨i, _⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu (congrArg Subtype.val h) hne
      exact Fin.elim0 i
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  · have hinj : Function.Injective (fun c : {c // c ∈ validMixedCodes 0 m k} ↦
        repOfValidCode R₁ R₂ F hR₁ hu c.1 c.2) := by
      intro c₁ c₂ h
      apply Subtype.ext
      have hcls := congrArg mixedClass h
      rwa [mixedClass_repOfValidCode, mixedClass_repOfValidCode] at hcls
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

end CardinalityBounds

/-! ### Upper bounds on `PIS(MixedRing R₁ R₂ F)` -/

section UpperBounds

/-- Upper bound for `PIS(MixedRing R₁ R₂ F)` when `2 ≤ n` (for arbitrary `m, k : ℕ`). -/
theorem metricDim_mixedRing_le_pos {n m k : ℕ} (hn : 2 ≤ n)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    (primeIdealSumGraph (MixedRing R₁ R₂ F)).metricDim ≤
      Nat.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) -
        (3 ^ (n + m) * 2 ^ k - 1) + (2 * m + k) := by
  classical
  have : Finite (Ideal (MixedRing R₁ R₂ F)) := finite_ideal_mixedRing hu
  have := Fintype.ofFinite (NonTrivialIdeal (MixedRing R₁ R₂ F))
  have h2sum : 2 ≤ n + m + k := by omega
  let RoutCodes : Finset (MixedCode n m k) := validMixedCodes n m k \ specialCodes n m k
  have hsub_spec : specialCodes n m k ⊆ validMixedCodes n m k := specialCodes_subset_valid h2sum
  have hRout_card : RoutCodes.card = (3 ^ (n + m) * 2 ^ k - 1) - (2 * m + k) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_spec,
      card_validMixedCodes_pos (by omega), card_specialCodes]
  let Rout : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) :=
    RoutCodes.attach.image fun c ↦
      repOfValidCode R₁ R₂ F hR₁ hu c.1 (Finset.mem_sdiff.mp c.2).1
  have hRout_v_card : Rout.card = RoutCodes.card := by
    have hinj : Function.Injective (fun c : {c // c ∈ RoutCodes} ↦
        repOfValidCode R₁ R₂ F hR₁ hu c.1 (Finset.mem_sdiff.mp c.2).1) := by
      intro c₁ c₂ h
      apply Subtype.ext
      have hcls := congrArg mixedClass h
      rwa [mixedClass_repOfValidCode, mixedClass_repOfValidCode] at hcls
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  let W : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) := Finset.univ \ Rout
  have hW_card : W.card = Fintype.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) -
      (3 ^ (n + m) * 2 ^ k - 1) + (2 * m + k) := by
    have hspec_le : 2 * m + k ≤ 3 ^ (n + m) * 2 ^ k - 1 := by
      rw [← card_specialCodes n m k, ← card_validMixedCodes_pos (by omega)]
      exact Finset.card_le_card hsub_spec
    have hlt : 3 ^ (n + m) * 2 ^ k < Fintype.card (NonTrivialIdeal (MixedRing R₁ R₂ F)) := by
      rw [← Nat.card_eq_fintype_card]
      exact three_pow_mul_two_pow_lt_card_nonTrivialIdeal hn hR₁ hu
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hRout_v_card, hRout_card]
    omega
  have hspec_mem_W : ∀ c (hc : c ∈ specialCodes n m k),
      repOfValidCode R₁ R₂ F hR₁ hu c (hsub_spec hc) ∈ W := by
    intro c hc
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨c', hc'⟩, _, heq⟩
    have hcls : c' = c := by
      have h := congrArg mixedClass heq
      rwa [mixedClass_repOfValidCode, mixedClass_repOfValidCode] at h
    exact (Finset.mem_sdiff.mp hc').2 (hcls ▸ hc)
  have botValid : botMixedCode n m k ∈ validMixedCodes n m k :=
    mem_validMixedCodes_iff.mpr ⟨bot_ne_top_mixedCode n m k (by omega), Or.inl (by omega)⟩
  let Kstar := repOfValidCode R₁ R₂ F hR₁ hu (botMixedCode n m k) botValid
  have hK_mem_W_of_sq : ∀ (w : NonTrivialIdeal (MixedRing R₁ R₂ F)) (i : Fin n),
      (mixedIdealEquiv R₁ R₂ F w.1).1 i = IsLocalRing.maximalIdeal (R₁ i) ^ 2 →
      w ≠ Kstar → w ∈ W := by
    intro w i hwi hwK
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨c, hc⟩, _, heq⟩
    by_cases hcbot : c = botMixedCode n m k
    · apply hwK
      subst hcbot
      exact heq.symm
    · have hsq := maximalIdeal_sq_ne_bot_and_lt (hR₁ i)
      have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
      have htop_c : c ≠ topMixedCode n m k :=
        (mem_validMixedCodes_iff.mp (Finset.mem_sdiff.mp hc).1).1
      have hrep : repOfValidCode R₁ R₂ F hR₁ hu c (Finset.mem_sdiff.mp hc).1 =
          mkMixedNT (decodeMixedCode R₁ R₂ F c)
            (decodeMixedCode_ne_bot (fun i' h0 ↦ not_lt_of_ge bot_le
              (h0 ▸ (maximalIdeal_sq_ne_bot_and_lt (hR₁ i')).2))
              (fun j ↦ (hu j).maximalIdeal_ne_bot) hcbot)
            (decodeMixedCode_ne_top htop_c) := by
        change dite (c = botMixedCode n m k) _ _ = _
        simp [hcbot]
      have hcoord := congrArg (fun z : NonTrivialIdeal (MixedRing R₁ R₂ F) ↦
        (mixedIdealEquiv R₁ R₂ F z.1).1 i) (heq.symm.trans hrep)
      rw [hwi, mixedIdealEquiv_mkMixedNT, decodeMixedCode_fst] at hcoord
      split_ifs at hcoord
      · exact hsq.1 hcoord
      · exact hsq.2.ne hcoord
      · exact hm_top (top_le_iff.mp (hcoord ▸ hsq.2.le))
  let t1 : Fin n → NonTrivialIdeal (MixedRing R₁ R₂ F) := fun i ↦
    let f : (∀ i', Ideal (R₁ i')) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)) :=
      (Function.update (fun _ ↦ ⊤) i (IsLocalRing.maximalIdeal (R₁ i) ^ 2),
       fun _ ↦ ⊤, fun _ ↦ ⊤)
    have hsq := maximalIdeal_sq_ne_bot_and_lt (hR₁ i)
    have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
    mkMixedNT f
      (fun h ↦ hsq.1 (by simpa [f] using congrFun (congrArg Prod.fst h) i))
      (fun h ↦ hm_top (top_le_iff.mp (by
        have hti : IsLocalRing.maximalIdeal (R₁ i) ^ 2 = ⊤ := by
          simpa [f] using congrFun (congrArg Prod.fst h) i
        exact hti ▸ hsq.2.le)))
  have ht1_mem_W : ∀ i : Fin n, t1 i ∈ W := by
    intro i
    refine hK_mem_W_of_sq (t1 i) i (by simp [t1]) fun heq ↦ ?_
    have hex_i' : ∃ i' : Fin n, i' ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    obtain ⟨i', hi'⟩ := hex_i'
    have hcls := congrArg (fun z ↦ (mixedClass z).1 i') heq
    rw [mixedClass_repOfValidCode] at hcls
    have ht1_top : (mixedClass (t1 i)).1 i' = 2 := by
      change localIdealCode ((mixedIdealEquiv R₁ R₂ F (t1 i).1).1 i') = 2
      dsimp only [t1]
      rw [mixedIdealEquiv_mkMixedNT]
      simp [Function.update_of_ne hi', localIdealCode_eq_two.mpr rfl]
    rw [ht1_top, botMixedCode_def] at hcls
    simp at hcls
  have ht1_cls : ∀ i : Fin n, mixedClass (t1 i) =
      (Function.update (fun _ ↦ 2) i 0, fun _ ↦ 2, fun _ ↦ true) := by
    intro i
    refine Prod.ext (funext fun i' ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun t ↦ ?_))
    · change localIdealCode ((mixedIdealEquiv R₁ R₂ F (t1 i).1).1 i') = _
      dsimp only [t1]
      rw [mixedIdealEquiv_mkMixedNT]
      by_cases h : i' = i
      · subst h
        simp [localIdealCode_eq_zero.mpr (maximalIdeal_sq_ne_bot_and_lt (hR₁ i')).2]
      · simp [Function.update_of_ne h, localIdealCode_eq_two.mpr rfl]
    · change localIdealCode ((mixedIdealEquiv R₁ R₂ F (t1 i).1).2.1 j) = 2
      dsimp only [t1]
      rw [mixedIdealEquiv_mkMixedNT]
      exact localIdealCode_eq_two.mpr rfl
    · change fieldIdealCode ((mixedIdealEquiv R₁ R₂ F (t1 i).1).2.2 t) = true
      dsimp only [t1]
      rw [mixedIdealEquiv_mkMixedNT]
      exact fieldIdealCode_eq_true.mpr rfl
  have ht1_codePrime : ∀ (i : Fin n) (c : MixedCode n m k),
      codePrimeSum (mixedClass (t1 i)) c ↔ c.1 i = 1 := by
    intro i c
    rw [ht1_cls i, codePrimeSum_iff]
    constructor
    · rintro (⟨⟨i₀, hi₀, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
      · by_cases h : i₀ = i
        · subst h; simpa using hi₀
        · simp [Function.update_of_ne h, fin3_max_two_left_mixed] at hi₀
      · simp [fin3_max_two_left_mixed] at hj
      · simp at ht
    · intro hci
      left
      refine ⟨⟨i, by simp [hci], fun i' hi' ↦ ?_⟩,
        fun _ ↦ fin3_max_two_left_mixed _, fun _ ↦ by simp⟩
      simp [Function.update_of_ne hi', fin3_max_two_left_mixed]
  have hsep : ∀ {X Y : NonTrivialIdeal (MixedRing R₁ R₂ F)},
      X ∈ Rout → Y ∈ Rout →
      (∀ w ∈ W, (primeIdealSumGraph (MixedRing R₁ R₂ F)).edist w X =
        (primeIdealSumGraph (MixedRing R₁ R₂ F)).edist w Y) →
      ∀ i : Fin n, (mixedClass X).1 i = 2 → (mixedClass Y).1 i = 0 → False := by
    intro X Y hXR _ hdist i hXi hYi
    have hex_r : ∃ r : MixedIdx n m k, ¬ isTopAt (mixedClass X) r := by
      by_contra hall
      push Not at hall
      exact mixedClass_ne_top X (Prod.ext (funext fun i' ↦ hall (.inl i'))
        (Prod.ext (funext fun j ↦ hall (.inr (.inl j)))
          (funext fun t ↦ hall (.inr (.inr t)))))
    obtain ⟨r, hXr⟩ := hex_r
    have hri : r ≠ .inl i := fun h ↦ hXr (by subst h; exact hXi)
    let f : (∀ i', Ideal (R₁ i')) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)) :=
      Sum.elim
        (fun i' ↦
          (Function.update (Function.update (fun _ ↦ ⊤) i' (IsLocalRing.maximalIdeal (R₁ i')))
             i (IsLocalRing.maximalIdeal (R₁ i) ^ 2),
           fun _ ↦ ⊤, fun _ ↦ ⊤))
        (Sum.elim
          (fun j ↦
            (Function.update (fun _ ↦ ⊤) i (IsLocalRing.maximalIdeal (R₁ i) ^ 2),
             Function.update (fun _ ↦ ⊤) j (IsLocalRing.maximalIdeal (R₂ j)),
             fun _ ↦ ⊤))
          (fun t ↦
            (Function.update (fun _ ↦ ⊤) i (IsLocalRing.maximalIdeal (R₁ i) ^ 2),
             fun _ ↦ ⊤,
             Function.update (fun _ ↦ ⊤) t ⊥)))
        r
    have hfi : f.1 i = IsLocalRing.maximalIdeal (R₁ i) ^ 2 := by
      rcases r with i' | j | t <;> (dsimp only [f, Sum.elim_inl, Sum.elim_inr]; simp)
    have hsq := maximalIdeal_sq_ne_bot_and_lt (hR₁ i)
    have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
    have hf_bot : f ≠ ⊥ :=
      fun h ↦ hsq.1 (by rw [← hfi]; exact congrFun (congrArg Prod.fst h) i)
    have hf_top : f ≠ ⊤ := fun h ↦ hm_top (top_le_iff.mp (by
      have hti : f.1 i = ⊤ := congrFun (congrArg Prod.fst h) i
      rw [hfi] at hti
      exact hti ▸ hsq.2.le))
    let w := mkMixedNT f hf_bot hf_top
    have hw_ne_K : w ≠ Kstar := by
      intro heq
      have hcls := congrArg mixedClass heq
      rw [mixedClass_repOfValidCode] at hcls
      rcases r with i' | j | t
      · have hii' : i' ≠ i := fun h ↦ hri (congrArg Sum.inl h)
        have h1 : (mixedClass w).1 i' = 1 := by
          change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 i') = 1
          rw [mixedIdealEquiv_mkMixedNT]
          dsimp only [f, Sum.elim_inl]
          rw [Function.update_of_ne hii', Function.update_self]
          exact localIdealCode_eq_one.mpr rfl
        have h0 : (mixedClass w).1 i' = 0 := congrFun (congrArg Prod.fst hcls) i'
        exact (by decide : (1 : Fin 3) ≠ 0) (h1.symm.trans h0)
      · have h1 : (mixedClass w).2.1 j = 1 := by
          change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.1 j) = 1
          rw [mixedIdealEquiv_mkMixedNT]
          dsimp only [f, Sum.elim_inr, Sum.elim_inl]
          rw [Function.update_self]
          exact localIdealCode_eq_one.mpr rfl
        have h0 : (mixedClass w).2.1 j = 0 :=
          congrFun (congrArg (fun z ↦ z.2.1) hcls) j
        exact (by decide : (1 : Fin 3) ≠ 0) (h1.symm.trans h0)
      · have hex_i' : ∃ i' : Fin n, i' ≠ i := by
          by_cases hi0 : i.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
        obtain ⟨i', hi'⟩ := hex_i'
        have h2 : (mixedClass w).1 i' = 2 := by
          change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 i') = 2
          rw [mixedIdealEquiv_mkMixedNT]
          dsimp only [f, Sum.elim_inr]
          rw [Function.update_of_ne hi']
          exact localIdealCode_eq_two.mpr rfl
        have h0 : (mixedClass w).1 i' = 0 := congrFun (congrArg Prod.fst hcls) i'
        exact (by decide : (2 : Fin 3) ≠ 0) (h2.symm.trans h0)
    have hwW : w ∈ W :=
      hK_mem_W_of_sq w i (by rw [mixedIdealEquiv_mkMixedNT]; exact hfi) hw_ne_K
    have hwX_ne : w ≠ X := fun h ↦ (Finset.mem_sdiff.mp hwW).2 (h ▸ hXR)
    have hw_cls_i : (mixedClass w).1 i = 0 := by
      change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 i) = 0
      rw [mixedIdealEquiv_mkMixedNT, hfi]
      exact localIdealCode_eq_zero.mpr hsq.2
    have hnadjY : ¬ (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w Y := by
      rw [adj_mixedRing_iff_codePrimeSum hu]
      exact fun ⟨_, hp⟩ ↦ not_codePrimeSum_of_zero hw_cls_i hYi hp
    have hadjX : (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w X := by
      rw [adj_mixedRing_iff_codePrimeSum hu]
      refine ⟨hwX_ne, ?_⟩
      rcases r with i' | j | t
      · have hii' : i' ≠ i := fun h ↦ hri (congrArg Sum.inl h)
        left
        refine ⟨⟨i', ?_, fun l hl ↦ ?_⟩, fun j ↦ ?_, fun t ↦ ?_⟩
        · have hw1 : (mixedClass w).1 i' = 1 := by
            change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 i') = 1
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inl]
            rw [Function.update_of_ne hii', Function.update_self]
            exact localIdealCode_eq_one.mpr rfl
          rw [hw1]
          exact max_eq_left (fin3_le_one_of_ne_two_mixed hXr)
        · by_cases hli : l = i
          · subst hli; rw [hXi, fin3_max_two_right_mixed]
          · have hw2 : (mixedClass w).1 l = 2 := by
              change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 l) = 2
              rw [mixedIdealEquiv_mkMixedNT]
              dsimp only [f, Sum.elim_inl]
              rw [Function.update_of_ne hli, Function.update_of_ne hl]
              exact localIdealCode_eq_two.mpr rfl
            rw [hw2, fin3_max_two_left_mixed]
        · have hw2 : (mixedClass w).2.1 j = 2 := by
            change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.1 j) = 2
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inl]
            exact localIdealCode_eq_two.mpr rfl
          rw [hw2, fin3_max_two_left_mixed]
        · have hwT : (mixedClass w).2.2 t = true := by
            change fieldIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.2 t) = true
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inl]
            exact fieldIdealCode_eq_true.mpr rfl
          simp [hwT]
      · right; left
        refine ⟨fun l ↦ ?_, ⟨j, ?_, fun j' hj' ↦ ?_⟩, fun t ↦ ?_⟩
        · by_cases hli : l = i
          · subst hli; rw [hXi, fin3_max_two_right_mixed]
          · have hw2 : (mixedClass w).1 l = 2 := by
              change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 l) = 2
              rw [mixedIdealEquiv_mkMixedNT]
              dsimp only [f, Sum.elim_inr, Sum.elim_inl]
              rw [Function.update_of_ne hli]
              exact localIdealCode_eq_two.mpr rfl
            rw [hw2, fin3_max_two_left_mixed]
        · have hw1 : (mixedClass w).2.1 j = 1 := by
            change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.1 j) = 1
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inr, Sum.elim_inl]
            rw [Function.update_self]
            exact localIdealCode_eq_one.mpr rfl
          rw [hw1]
          exact max_eq_left (fin3_le_one_of_ne_two_mixed hXr)
        · have hw2 : (mixedClass w).2.1 j' = 2 := by
            change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.1 j') = 2
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inr, Sum.elim_inl]
            rw [Function.update_of_ne hj']
            exact localIdealCode_eq_two.mpr rfl
          rw [hw2, fin3_max_two_left_mixed]
        · have hwT : (mixedClass w).2.2 t = true := by
            change fieldIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.2 t) = true
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inr, Sum.elim_inl]
            exact fieldIdealCode_eq_true.mpr rfl
          simp [hwT]
      · right; right
        refine ⟨fun l ↦ ?_, fun j ↦ ?_, ⟨t, ⟨?_, ?_⟩, fun t' ht' ↦ ?_⟩⟩
        · by_cases hli : l = i
          · subst hli; rw [hXi, fin3_max_two_right_mixed]
          · have hw2 : (mixedClass w).1 l = 2 := by
              change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).1 l) = 2
              rw [mixedIdealEquiv_mkMixedNT]
              dsimp only [f, Sum.elim_inr]
              rw [Function.update_of_ne hli]
              exact localIdealCode_eq_two.mpr rfl
            rw [hw2, fin3_max_two_left_mixed]
        · have hw2 : (mixedClass w).2.1 j = 2 := by
            change localIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.1 j) = 2
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inr]
            exact localIdealCode_eq_two.mpr rfl
          rw [hw2, fin3_max_two_left_mixed]
        · change fieldIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.2 t) = false
          rw [mixedIdealEquiv_mkMixedNT]
          dsimp only [f, Sum.elim_inr]
          rw [Function.update_self]
          exact fieldIdealCode_eq_false.mpr rfl
        · change ¬ (mixedClass X).2.2 t = true at hXr
          cases h : (mixedClass X).2.2 t <;> simp_all
        · have hwT : (mixedClass w).2.2 t' = true := by
            change fieldIdealCode ((mixedIdealEquiv R₁ R₂ F w.1).2.2 t') = true
            rw [mixedIdealEquiv_mkMixedNT]
            dsimp only [f, Sum.elim_inr]
            rw [Function.update_of_ne ht']
            exact fieldIdealCode_eq_true.mpr rfl
          simp [hwT]
    have h1X := (edist_eq_one_iff_adj _).mpr hadjX
    have h1Y := (hdist w hwW).symm.trans h1X
    exact hnadjY ((edist_eq_one_iff_adj _).mp h1Y)
  have hgen : (primeIdealSumGraph (MixedRing R₁ R₂ F)).IsMetricGenerator (W : Set _) := by
    rw [SimpleGraph.isMetricGenerator_iff]
    intro X Y hdist
    by_cases hXW : X ∈ W
    · have h0 := hdist X hXW
      rw [SimpleGraph.edist_self] at h0
      exact edist_eq_zero_iff.mp h0.symm
    by_cases hYW : Y ∈ W
    · have h0 := hdist Y hYW
      rw [SimpleGraph.edist_self] at h0
      exact (edist_eq_zero_iff.mp h0).symm
    have hXR : X ∈ Rout := by simpa [W] using hXW
    have hYR : Y ∈ Rout := by simpa [W] using hYW
    have hcp_eq : ∀ w ∈ W, w ≠ X → w ≠ Y →
        (codePrimeSum (mixedClass w) (mixedClass X) ↔
          codePrimeSum (mixedClass w) (mixedClass Y)) := by
      intro w hw hneX hneY
      have heq : (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w X ↔
          (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w Y := by
        rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hdist w hw]
      rw [adj_mixedRing_iff_codePrimeSum hu, adj_mixedRing_iff_codePrimeSum hu] at heq
      exact ⟨fun h ↦ (heq.mp ⟨hneX, h⟩).2, fun h ↦ (heq.mpr ⟨hneY, h⟩).2⟩
    have h2_eq : (mixedClass X).2.1 = (mixedClass Y).2.1 := by
      funext j
      have hb0_spec : b0Code n k j ∈ specialCodes n m k :=
        Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hb1_spec : b1Code n k j ∈ specialCodes n m k :=
        Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      let wb0 := repOfValidCode R₁ R₂ F hR₁ hu (b0Code n k j) (hsub_spec hb0_spec)
      let wb1 := repOfValidCode R₁ R₂ F hR₁ hu (b1Code n k j) (hsub_spec hb1_spec)
      have hwb0W : wb0 ∈ W := hspec_mem_W _ hb0_spec
      have hwb1W : wb1 ∈ W := hspec_mem_W _ hb1_spec
      have hne0X : wb0 ≠ X := fun h ↦ hXW (h ▸ hwb0W)
      have hne0Y : wb0 ≠ Y := fun h ↦ hYW (h ▸ hwb0W)
      have hne1X : wb1 ≠ X := fun h ↦ hXW (h ▸ hwb1W)
      have hne1Y : wb1 ≠ Y := fun h ↦ hYW (h ▸ hwb1W)
      have hc1 : (mixedClass X).2.1 j = 1 ↔ (mixedClass Y).2.1 j = 1 := by
        have h := hcp_eq wb0 hwb0W hne0X hne0Y
        rwa [mixedClass_repOfValidCode, codePrimeSum_b0Code_iff, codePrimeSum_b0Code_iff] at h
      have hc2 : (mixedClass X).2.1 j = 2 ↔ (mixedClass Y).2.1 j = 2 := by
        have hne2 : (mixedClass X).2.1 j ≠ 2 ↔ (mixedClass Y).2.1 j ≠ 2 := by
          have h := hcp_eq wb1 hwb1W hne1X hne1Y
          rwa [mixedClass_repOfValidCode, codePrimeSum_b1Code_iff, codePrimeSum_b1Code_iff] at h
        exact not_iff_not.mp hne2
      exact fin3_eq_of_iff_mixed hc1 hc2
    have h3_eq : (mixedClass X).2.2 = (mixedClass Y).2.2 := by
      funext t
      have hd_spec : dCode n m t ∈ specialCodes n m k :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      let wd := repOfValidCode R₁ R₂ F hR₁ hu (dCode n m t) (hsub_spec hd_spec)
      have hwdW : wd ∈ W := hspec_mem_W _ hd_spec
      have hneX : wd ≠ X := fun h ↦ hXW (h ▸ hwdW)
      have hneY : wd ≠ Y := fun h ↦ hYW (h ▸ hwdW)
      have hf : (mixedClass X).2.2 t = false ↔ (mixedClass Y).2.2 t = false := by
        have h := hcp_eq wd hwdW hneX hneY
        rwa [mixedClass_repOfValidCode, codePrimeSum_dCode_iff, codePrimeSum_dCode_iff] at h
      cases hX : (mixedClass X).2.2 t <;> cases hY : (mixedClass Y).2.2 t
      · rfl
      · exfalso; exact Bool.false_ne_true ((hf.mp hX).symm.trans hY)
      · exfalso; exact Bool.false_ne_true ((hf.mpr hY).symm.trans hX)
      · rfl
    have h1_one : ∀ i : Fin n, (mixedClass X).1 i = 1 ↔ (mixedClass Y).1 i = 1 := by
      intro i
      have hwW := ht1_mem_W i
      have hneX : t1 i ≠ X := fun h ↦ hXW (h ▸ hwW)
      have hneY : t1 i ≠ Y := fun h ↦ hYW (h ▸ hwW)
      have h := hcp_eq (t1 i) hwW hneX hneY
      rwa [ht1_codePrime, ht1_codePrime] at h
    have hcls_eq : mixedClass X = mixedClass Y := by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext h2_eq h3_eq)
      rcases fin3_cases_mixed ((mixedClass X).1 i) with hXi | hXi | hXi <;>
      rcases fin3_cases_mixed ((mixedClass Y).1 i) with hYi | hYi | hYi
      · exact hXi.trans hYi.symm
      · exact absurd (hXi.symm.trans ((h1_one i).mpr hYi)) (by decide)
      · exact (hsep hYR hXR (fun w hw ↦ (hdist w hw).symm) i hYi hXi).elim
      · exact absurd (((h1_one i).mp hXi).symm.trans hYi) (by decide)
      · exact hXi.trans hYi.symm
      · exact absurd (((h1_one i).mp hXi).symm.trans hYi) (by decide)
      · exact (hsep hXR hYR hdist i hXi hYi).elim
      · exact absurd (hXi.symm.trans ((h1_one i).mpr hYi)) (by decide)
      · exact hXi.trans hYi.symm
    rcases Finset.mem_image.mp hXR with ⟨⟨cX, hcX⟩, _, rfl⟩
    rcases Finset.mem_image.mp hYR with ⟨⟨cY, hcY⟩, _, rfl⟩
    rw [mixedClass_repOfValidCode, mixedClass_repOfValidCode] at hcls_eq
    subst hcls_eq
    rfl
  rw [Nat.card_eq_fintype_card, ← hW_card]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator hgen

/-- Upper bound for `PIS(MixedRing R₁ R₂ F)` when `n = 0` and `2 ≤ m + k`. -/
theorem metricDim_mixedRing_le_zero {m k : ℕ} (hmk : 2 ≤ m + k)
    {R₁ : Fin 0 → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    (primeIdealSumGraph (MixedRing R₁ R₂ F)).metricDim ≤ 2 * m + k := by
  classical
  have h2sum : 2 ≤ 0 + m + k := by omega
  have hsub_spec := specialCodes_subset_valid h2sum
  let W : Finset (NonTrivialIdeal (MixedRing R₁ R₂ F)) :=
    (specialCodes 0 m k).attach.image fun c ↦ repOfValidCode R₁ R₂ F hR₁ hu c.1 (hsub_spec c.2)
  have hW_le : W.card ≤ 2 * m + k :=
    Finset.card_image_le.trans (by simp [card_specialCodes])
  have hspec_mem : ∀ c (hc : c ∈ specialCodes 0 m k),
      repOfValidCode R₁ R₂ F hR₁ hu c (hsub_spec hc) ∈ W := fun c hc ↦
    Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩
  have hgen : (primeIdealSumGraph (MixedRing R₁ R₂ F)).IsMetricGenerator (W : Set _) := by
    rw [SimpleGraph.isMetricGenerator_iff]
    intro X Y hdist
    by_cases hXW : X ∈ W
    · have h0 := hdist X hXW
      rw [SimpleGraph.edist_self] at h0
      exact edist_eq_zero_iff.mp h0.symm
    by_cases hYW : Y ∈ W
    · have h0 := hdist Y hYW
      rw [SimpleGraph.edist_self] at h0
      exact (edist_eq_zero_iff.mp h0).symm
    have hcp_eq : ∀ w ∈ W, w ≠ X → w ≠ Y →
        (codePrimeSum (mixedClass w) (mixedClass X) ↔
          codePrimeSum (mixedClass w) (mixedClass Y)) := by
      intro w hw hneX hneY
      have heq : (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w X ↔
          (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj w Y := by
        rw [← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hdist w hw]
      rw [adj_mixedRing_iff_codePrimeSum hu, adj_mixedRing_iff_codePrimeSum hu] at heq
      exact ⟨fun h ↦ (heq.mp ⟨hneX, h⟩).2, fun h ↦ (heq.mpr ⟨hneY, h⟩).2⟩
    have h2_eq : (mixedClass X).2.1 = (mixedClass Y).2.1 := by
      funext j
      have hb0 : b0Code 0 k j ∈ specialCodes 0 m k :=
        Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hb1 : b1Code 0 k j ∈ specialCodes 0 m k :=
        Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      let wb0 := repOfValidCode R₁ R₂ F hR₁ hu (b0Code 0 k j) (hsub_spec hb0)
      let wb1 := repOfValidCode R₁ R₂ F hR₁ hu (b1Code 0 k j) (hsub_spec hb1)
      have hne0X : wb0 ≠ X := fun h ↦ hXW (h ▸ hspec_mem _ hb0)
      have hne0Y : wb0 ≠ Y := fun h ↦ hYW (h ▸ hspec_mem _ hb0)
      have hne1X : wb1 ≠ X := fun h ↦ hXW (h ▸ hspec_mem _ hb1)
      have hne1Y : wb1 ≠ Y := fun h ↦ hYW (h ▸ hspec_mem _ hb1)
      have hc1 : (mixedClass X).2.1 j = 1 ↔ (mixedClass Y).2.1 j = 1 := by
        have h := hcp_eq wb0 (hspec_mem _ hb0) hne0X hne0Y
        rwa [mixedClass_repOfValidCode, codePrimeSum_b0Code_iff, codePrimeSum_b0Code_iff] at h
      have hc2 : (mixedClass X).2.1 j = 2 ↔ (mixedClass Y).2.1 j = 2 := by
        have hne2 : (mixedClass X).2.1 j ≠ 2 ↔ (mixedClass Y).2.1 j ≠ 2 := by
          have h := hcp_eq wb1 (hspec_mem _ hb1) hne1X hne1Y
          rwa [mixedClass_repOfValidCode, codePrimeSum_b1Code_iff, codePrimeSum_b1Code_iff] at h
        exact not_iff_not.mp hne2
      exact fin3_eq_of_iff_mixed hc1 hc2
    have h3_eq : (mixedClass X).2.2 = (mixedClass Y).2.2 := by
      funext t
      have hd : dCode 0 m t ∈ specialCodes 0 m k :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      let wd := repOfValidCode R₁ R₂ F hR₁ hu (dCode 0 m t) (hsub_spec hd)
      have hneX : wd ≠ X := fun h ↦ hXW (h ▸ hspec_mem _ hd)
      have hneY : wd ≠ Y := fun h ↦ hYW (h ▸ hspec_mem _ hd)
      have hf : (mixedClass X).2.2 t = false ↔ (mixedClass Y).2.2 t = false := by
        have h := hcp_eq wd (hspec_mem _ hd) hneX hneY
        rwa [mixedClass_repOfValidCode, codePrimeSum_dCode_iff, codePrimeSum_dCode_iff] at h
      cases hX : (mixedClass X).2.2 t <;> cases hY : (mixedClass Y).2.2 t
      · rfl
      · exfalso; exact Bool.false_ne_true ((hf.mp hX).symm.trans hY)
      · exfalso; exact Bool.false_ne_true ((hf.mpr hY).symm.trans hX)
      · rfl
    have hcls : mixedClass X = mixedClass Y :=
      Prod.ext (funext fun i ↦ Fin.elim0 i) (Prod.ext h2_eq h3_eq)
    by_contra hne
    obtain ⟨i, _⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu hcls hne
    exact Fin.elim0 i
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator hgen).trans hW_le

end UpperBounds

end

end Papers.arxiv_2303_05931
