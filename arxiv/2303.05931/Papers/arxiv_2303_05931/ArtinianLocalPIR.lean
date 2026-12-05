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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_05931.Defs

/-!
# Metric Dimension of Prime Ideal Sum Graphs for Products of Artinian Local PIRs

This module formalizes the exact metric dimension formula for finite direct products of
Artinian local principal ideal rings with at least two non-trivial ideals (Section 3,
Theorem 3.2 of the paper), together with the counterexample at `n = 1` (`ZMod 8`) and the
sharp `n ≥ 2` repair for Corollary 3.1.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Helper lemmas for Artinian local principal ideal rings -/

section Helpers

/-- Equivalence between a 1-factor dependent product of rings and its unique factor. -/
private def piFinOneRingEquiv (F : Fin 1 → Type*) [∀ i, CommRing (F i)] :
    (∀ i : Fin 1, F i) ≃+* F 0 where
  toFun f := f 0
  invFun a i := (Fin.eq_zero i).symm ▸ a
  left_inv f := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- In a local ring, the supremum of two ideals is `⊤` iff one of them is `⊤`. -/
private lemma sup_eq_top_iff_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    {I J : Ideal A} : I ⊔ J = ⊤ ↔ I = ⊤ ∨ J = ⊤ := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hle : I ⊔ J ≤ IsLocalRing.maximalIdeal A :=
      sup_le (IsLocalRing.le_maximalIdeal hnot.1) (IsLocalRing.le_maximalIdeal hnot.2)
    rw [h] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
  · rintro (rfl | rfl) <;> simp

/-- In an Artinian local PIR, `I ⊔ J` is prime iff one of `I, J` is the maximal ideal and
the other is proper. -/
private lemma sup_isPrime_iff_of_isArtinianRing_local_pir {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsLocalRing A] [IsPrincipalIdealRing A] {I J : Ideal A} :
    (I ⊔ J).IsPrime ↔
      (I = IsLocalRing.maximalIdeal A ∧ J ≠ ⊤) ∨
        (I ≠ ⊤ ∧ J = IsLocalRing.maximalIdeal A) := by
  rw [isPrime_iff_eq_maximalIdeal_of_isArtinianRing_local]
  have hm_ne_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  constructor
  · intro h
    have hI_top : I ≠ ⊤ := fun hI ↦ hm_ne_top (by rw [← h, hI, top_sup_eq])
    have hJ_top : J ≠ ⊤ := fun hJ ↦ hm_ne_top (by rw [← h, hJ, sup_top_eq])
    have hI_le : I ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hI_top
    have hJ_le : J ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hJ_top
    by_cases hIm : I = IsLocalRing.maximalIdeal A
    · exact Or.inl ⟨hIm, hJ_top⟩
    · by_cases hJm : J = IsLocalRing.maximalIdeal A
      · exact Or.inr ⟨hI_top, hJm⟩
      · exfalso
        have hlt := sup_lt_maximalIdeal_of_lt_of_lt
          (lt_of_le_of_ne hI_le hIm) (lt_of_le_of_ne hJ_le hJm)
        exact hlt.ne h
  · rintro (⟨rfl, hJ⟩ | ⟨hI, rfl⟩)
    · exact sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hJ)
    · exact sup_eq_right.mpr (IsLocalRing.le_maximalIdeal hI)

/-- Classification of an ideal in a local ring into `< m` (`0`), `= m` (`1`), or `= ⊤` (`2`). -/
private noncomputable def idealClass {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) : Fin 3 := by
  classical
  exact if I = ⊤ then 2 else if I = IsLocalRing.maximalIdeal A then 1 else 0

private lemma idealClass_eq_two_iff {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A} :
    idealClass I = 2 ↔ I = ⊤ := by
  classical
  unfold idealClass
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h1 h).elim⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h1 h).elim⟩

private lemma idealClass_eq_one_iff {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A} :
    idealClass I = 1 ↔ I = IsLocalRing.maximalIdeal A := by
  classical
  have hm_ne_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  unfold idealClass
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hm_ne_top (h.symm.trans h1)).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h2 h).elim⟩

/-- In a nontrivial ring with finitely many ideals, `|NonTrivialIdeal A| + 2 = |Ideal A|`. -/
private lemma card_nonTrivialIdeal_add_two {A : Type*} [CommRing A] [Nontrivial A]
    [Finite (Ideal A)] :
    Nat.card (NonTrivialIdeal A) + 2 = Nat.card (Ideal A) := by
  classical
  have := Fintype.ofFinite (Ideal A)
  have := Fintype.ofFinite (NonTrivialIdeal A)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hbot_ne_top : (⊥ : Ideal A) ≠ ⊤ := bot_ne_top
  have hsub : (Finset.univ \ ({⊥, ⊤} : Finset (Ideal A))).card + 2 = Fintype.card (Ideal A) := by
    have hpair : ({⊥, ⊤} : Finset (Ideal A)).card = 2 := Finset.card_pair hbot_ne_top
    have hsdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ({⊥, ⊤} : Finset (Ideal A)))
    simpa [hpair] using hsdiff
  have heq : Fintype.card (NonTrivialIdeal A) =
      (Finset.univ \ ({⊥, ⊤} : Finset (Ideal A))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun I ↦ ⟨I.1, by simp [I.2.1, I.2.2]⟩
        invFun := fun I ↦ ⟨I.1, by
          have h := I.2
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at h
          exact h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  omega

/-- Arithmetic inequality `3 ^ n + 2 ≤ 4 ^ n` for `2 ≤ n`. -/
private lemma three_pow_add_two_le_four_pow {n : ℕ} (hn : 2 ≤ n) :
    3 ^ n + 2 ≤ 4 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; norm_num
    · have hih := ih (by omega)
      have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega

/-- Cardinality of `NonTrivialIdeal` of a finite product of Artinian local PIRs with at least
two non-trivial ideals per factor is at least `4 ^ n - 2`. -/
private lemma four_pow_sub_two_le_card_nonTrivialIdeal {n : ℕ} (hn : 1 ≤ n)
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (hcard : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (F i))) :
    4 ^ n - 2 ≤ Nat.card (NonTrivialIdeal (∀ i, F i)) := by
  have : ∀ i, Finite (Ideal (F i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : Finite (∀ i, Ideal (F i)) := Pi.finite
  have : Finite (Ideal (∀ i, F i)) := Finite.of_equiv _ (piIdealEquiv F).symm.toEquiv
  have : Nontrivial (∀ i, F i) := by
    let i0 : Fin n := ⟨0, by omega⟩
    exact ⟨⟨0, Pi.single i0 (1 : F i0),
      fun h ↦ (zero_ne_one (α := F i0)) (by simpa using congrFun h i0)⟩⟩
  have hpi_card : Nat.card (Ideal (∀ i, F i)) = ∏ i : Fin n, Nat.card (Ideal (F i)) := by
    rw [Nat.card_congr (piIdealEquiv F).toEquiv, Nat.card_pi]
  have hfac : ∀ i : Fin n, 4 ≤ Nat.card (Ideal (F i)) := fun i ↦ by
    have h2 := card_nonTrivialIdeal_add_two (A := F i)
    have hc := hcard i
    omega
  have hprod : 4 ^ n ≤ Nat.card (Ideal (∀ i, F i)) := by
    rw [hpi_card]
    calc 4 ^ n = ∏ _i : Fin n, 4 := by simp
      _ ≤ ∏ i : Fin n, Nat.card (Ideal (F i)) := Finset.prod_le_prod fun i _ ↦ hfac i
  have hnt := card_nonTrivialIdeal_add_two (A := ∀ i, F i)
  omega

/-- Single-factor Artinian local PIR with exactly 2 non-trivial ideals has `metricDim = 1`. -/
private lemma metricDim_eq_one_of_card_eq_two {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsLocalRing A] [IsPrincipalIdealRing A]
    (hcard : Nat.card (NonTrivialIdeal A) = 2) :
    (primeIdealSumGraph A).metricDim = 1 := by
  classical
  have : Finite (Ideal A) := finite_ideal_of_isArtinianRing_local_pir
  have := Fintype.ofFinite (NonTrivialIdeal A)
  have hcard' : Fintype.card (NonTrivialIdeal A) = 2 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hnt : Nontrivial (NonTrivialIdeal A) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hge : 1 ≤ (primeIdealSumGraph A).metricDim :=
    SimpleGraph.one_le_metricDim_of_nontrivial (primeIdealSumGraph A)
  obtain ⟨hK_ne_bot, hK_lt⟩ :=
    maximalIdeal_sq_ne_bot_and_lt (by omega : 2 ≤ Nat.card (NonTrivialIdeal A))
  have hm_ne_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hm_ne_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := fun hbot ↦
    not_lt_of_ge bot_le (hbot ▸ hK_lt)
  let M : NonTrivialIdeal A := ⟨IsLocalRing.maximalIdeal A, hm_ne_bot, hm_ne_top⟩
  let K : NonTrivialIdeal A :=
    ⟨IsLocalRing.maximalIdeal A ^ 2, hK_ne_bot,
      fun htop ↦ hm_ne_top (top_le_iff.mp (htop ▸ hK_lt.le))⟩
  have hKM : K ≠ M := fun h ↦ hK_lt.ne (congrArg Subtype.val h)
  have hall : ∀ x : NonTrivialIdeal A, x = K ∨ x = M := by
    intro x
    by_contra hnot
    push Not at hnot
    have h3 : ({K, M, x} : Finset (NonTrivialIdeal A)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnot.2.symm]
      · simp [hKM, hnot.1.symm]
    have hle := Finset.card_le_univ ({K, M, x} : Finset (NonTrivialIdeal A))
    omega
  have hgen :
      (primeIdealSumGraph A).IsMetricGenerator (({M} : Finset (NonTrivialIdeal A)) : Set _) := by
    rw [SimpleGraph.isMetricGenerator_iff]
    intro x y hxy
    have hM := hxy M (by simp)
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · rfl
    · exfalso
      rw [SimpleGraph.edist_self] at hM
      exact (edist_pos_of_ne hKM.symm).ne' hM
    · exfalso
      rw [SimpleGraph.edist_self] at hM
      exact (edist_pos_of_ne hKM.symm).ne hM
    · rfl
  have hle : (primeIdealSumGraph A).metricDim ≤ 1 := by
    simpa using SimpleGraph.metricDim_le_of_isMetricGenerator hgen
  omega

/-- Single-factor Artinian local PIR with at least 3 non-trivial ideals has
`metricDim = |NonTrivialIdeal A| - 2`. -/
private lemma metricDim_eq_card_sub_two_of_three_le {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsLocalRing A] [IsPrincipalIdealRing A]
    (hcard : 3 ≤ Nat.card (NonTrivialIdeal A)) :
    (primeIdealSumGraph A).metricDim = Nat.card (NonTrivialIdeal A) - 2 := by
  classical
  have : Finite (Ideal A) := finite_ideal_of_isArtinianRing_local_pir
  have := Fintype.ofFinite (NonTrivialIdeal A)
  have hcard' : 3 ≤ Fintype.card (NonTrivialIdeal A) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let f : NonTrivialIdeal A → Fin 2 := fun I ↦
    if I.1 = IsLocalRing.maximalIdeal A then 1 else 0
  have htwin : ∀ x y : NonTrivialIdeal A, f x = f y →
      ∀ z, (primeIdealSumGraph A).Adj x z ↔ (primeIdealSumGraph A).Adj y z := by
    intro x y hxy z
    have hstep : ∀ a b : NonTrivialIdeal A, f a = f b →
        (primeIdealSumGraph A).Adj a z → (primeIdealSumGraph A).Adj b z := by
      intro a b hab hadj
      rw [primeIdealSumGraph_adj, sup_isPrime_iff_of_isArtinianRing_local_pir] at hadj ⊢
      by_cases ha : a.1 = IsLocalRing.maximalIdeal A
      · have hb : b.1 = IsLocalRing.maximalIdeal A := by
          by_contra hbn
          simp [f, ha, hbn] at hab
        have heq : a = b := Subtype.ext (ha.trans hb.symm)
        subst heq
        exact hadj
      · have hb : b.1 ≠ IsLocalRing.maximalIdeal A := by
          intro hbm
          simp [f, ha, hbm] at hab
        rcases hadj.2 with ⟨ham, _⟩ | ⟨_, hzm⟩
        · exact (ha ham).elim
        · exact ⟨fun hbz ↦ hb (hbz ▸ hzm), Or.inr ⟨b.2.2, hzm⟩⟩
    exact ⟨hstep x y hxy, hstep y x hxy.symm⟩
  have hge : Fintype.card (NonTrivialIdeal A) - 2 ≤ (primeIdealSumGraph A).metricDim := by
    simpa using remark_3_1_metricDim_ge_card_sub (primeIdealSumGraph A) f htwin
  obtain ⟨hK_ne_bot, hK_lt⟩ :=
    maximalIdeal_sq_ne_bot_and_lt (by omega : 2 ≤ Nat.card (NonTrivialIdeal A))
  have hm_ne_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hm_ne_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := fun hbot ↦
    not_lt_of_ge bot_le (hbot ▸ hK_lt)
  let M : NonTrivialIdeal A := ⟨IsLocalRing.maximalIdeal A, hm_ne_bot, hm_ne_top⟩
  let K : NonTrivialIdeal A :=
    ⟨IsLocalRing.maximalIdeal A ^ 2, hK_ne_bot,
      fun htop ↦ hm_ne_top (top_le_iff.mp (htop ▸ hK_lt.le))⟩
  have hKM : K ≠ M := fun h ↦ hK_lt.ne (congrArg Subtype.val h)
  let W : Finset (NonTrivialIdeal A) := Finset.univ \ {K, M}
  have hW_card : W.card = Fintype.card (NonTrivialIdeal A) - 2 := by
    rw [Finset.card_sdiff]
    simp [Finset.card_pair hKM]
  obtain ⟨w₀, hw₀⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  have hw₀_ne_M : w₀ ≠ M := fun h ↦ by simp [W, h] at hw₀
  have hw₀_lt_m : w₀.1 < IsLocalRing.maximalIdeal A :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal w₀.2.2) (fun h ↦ hw₀_ne_M (Subtype.ext h))
  have hgen : (primeIdealSumGraph A).IsMetricGenerator (W : Set (NonTrivialIdeal A)) := by
    rw [SimpleGraph.isMetricGenerator_iff]
    intro x y hxy
    by_cases hxW : x ∈ W
    · have h0 := hxy x hxW
      rw [SimpleGraph.edist_self] at h0
      exact edist_eq_zero_iff.mp h0.symm
    · by_cases hyW : y ∈ W
      · have h0 := hxy y hyW
        rw [SimpleGraph.edist_self] at h0
        exact (edist_eq_zero_iff.mp h0).symm
      · have hxKM : x = K ∨ x = M := by
          simpa [W, or_iff_not_imp_left] using hxW
        have hyKM : y = K ∨ y = M := by
          simpa [W, or_iff_not_imp_left] using hyW
        have hdist_ne :
            (primeIdealSumGraph A).edist w₀ K ≠ (primeIdealSumGraph A).edist w₀ M := by
          have hadjM : (primeIdealSumGraph A).Adj w₀ M := by
            rw [primeIdealSumGraph_adj, sup_isPrime_iff_of_isArtinianRing_local_pir]
            exact ⟨hw₀_ne_M, Or.inr ⟨w₀.2.2, rfl⟩⟩
          have hnadjK : ¬ (primeIdealSumGraph A).Adj w₀ K := by
            rw [primeIdealSumGraph_adj, sup_isPrime_iff_of_isArtinianRing_local_pir]
            rintro ⟨_, ⟨hm, _⟩ | ⟨_, hm⟩⟩
            · exact hw₀_lt_m.ne hm
            · exact hK_lt.ne hm
          rw [(edist_eq_one_iff_adj (primeIdealSumGraph A)).mpr hadjM]
          intro h1
          exact hnadjK ((edist_eq_one_iff_adj (primeIdealSumGraph A)).mp h1)
        have h0 := hxy w₀ hw₀
        rcases hxKM with rfl | rfl <;> rcases hyKM with rfl | rfl
        · rfl
        · exact (hdist_ne h0).elim
        · exact (hdist_ne h0.symm).elim
        · rfl
  have hle : (primeIdealSumGraph A).metricDim ≤ Fintype.card (NonTrivialIdeal A) - 2 := by
    rw [← hW_card]
    exact SimpleGraph.metricDim_le_of_isMetricGenerator hgen
  rw [Nat.card_eq_fintype_card]
  omega

/-- Lower bound for `primeIdealSumGraph (∀ i : Fin n, F i)` via the `3 ^ n - 1` twin classes. -/
private lemma metricDim_pi_ge {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)] :
    Nat.card (NonTrivialIdeal (∀ i, F i)) - (3 ^ n - 1) ≤
      (primeIdealSumGraph (∀ i, F i)).metricDim := by
  classical
  have : ∀ i, Finite (Ideal (F i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : Finite (∀ i, Ideal (F i)) := Pi.finite
  have : Finite (Ideal (∀ i, F i)) := Finite.of_equiv _ (piIdealEquiv F).symm.toEquiv
  have := Fintype.ofFinite (NonTrivialIdeal (∀ i, F i))
  let ι := {c : Fin n → Fin 3 // c ≠ fun _ ↦ 2}
  let f : NonTrivialIdeal (∀ i, F i) → ι := fun I ↦
    ⟨fun i ↦ idealClass (piIdealEquiv F I.1 i), fun h ↦ by
      apply I.2.2
      apply (piIdealEquiv F).injective
      rw [map_top (piIdealEquiv F)]
      funext i
      exact idealClass_eq_two_iff.mp (congrFun h i)⟩
  have hprime_iff : ∀ x y z : NonTrivialIdeal (∀ i, F i), f x = f y →
      ((x.1 ⊔ z.1).IsPrime ↔ (y.1 ⊔ z.1).IsPrime) := by
    intro x y z hxy
    have hcoord : ∀ i, idealClass (piIdealEquiv F x.1 i) = idealClass (piIdealEquiv F y.1 i) :=
      fun i ↦ congrFun (congrArg Subtype.val hxy) i
    simp only [piIdeal_isPrime_iff, map_sup, Pi.sup_apply]
    refine exists_congr fun k ↦ and_congr ?_ (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
    · simp only [sup_isPrime_iff_of_isArtinianRing_local_pir, ne_eq, ← idealClass_eq_one_iff,
        ← idealClass_eq_two_iff, hcoord k]
    · rw [sup_eq_top_iff_of_isLocalRing, sup_eq_top_iff_of_isLocalRing,
        ← idealClass_eq_two_iff, ← idealClass_eq_two_iff, ← idealClass_eq_two_iff, hcoord j]
  have htwin : ∀ x y : NonTrivialIdeal (∀ i, F i), f x = f y →
      ∀ z, (primeIdealSumGraph (∀ i, F i)).Adj x z ↔ (primeIdealSumGraph (∀ i, F i)).Adj y z := by
    intro x y hxy z
    have hstep : ∀ a b : NonTrivialIdeal (∀ i, F i), f a = f b →
        (primeIdealSumGraph (∀ i, F i)).Adj a z → (primeIdealSumGraph (∀ i, F i)).Adj b z := by
      intro a b hab hadj
      rw [primeIdealSumGraph_adj] at hadj ⊢
      refine ⟨?_, (hprime_iff a b z hab).mp hadj.2⟩
      intro hbz
      subst hbz
      have hcoord : ∀ i, idealClass (piIdealEquiv F a.1 i) = idealClass (piIdealEquiv F b.1 i) :=
        fun i ↦ congrFun (congrArg Subtype.val hab) i
      have hp := hadj.2
      rw [piIdeal_isPrime_iff] at hp
      simp only [map_sup, Pi.sup_apply] at hp
      obtain ⟨k, hk, htop⟩ := hp
      apply hadj.1
      apply Subtype.ext
      apply (piIdealEquiv F).injective
      funext i
      by_cases hik : i = k
      · subst hik
        rw [sup_isPrime_iff_of_isArtinianRing_local_pir] at hk
        rcases hk with ⟨ha, _⟩ | ⟨_, hb⟩
        · have hb1 : idealClass (piIdealEquiv F b.1 i) = 1 :=
            (hcoord i).symm.trans (idealClass_eq_one_iff.mpr ha)
          exact ha.trans (idealClass_eq_one_iff.mp hb1).symm
        · have ha1 : idealClass (piIdealEquiv F a.1 i) = 1 :=
            (hcoord i).trans (idealClass_eq_one_iff.mpr hb)
          exact (idealClass_eq_one_iff.mp ha1).trans hb.symm
      · have hti := sup_eq_top_iff_of_isLocalRing.mp (htop i hik)
        rcases hti with ha | hb
        · have hb2 : idealClass (piIdealEquiv F b.1 i) = 2 :=
            (hcoord i).symm.trans (idealClass_eq_two_iff.mpr ha)
          exact ha.trans (idealClass_eq_two_iff.mp hb2).symm
        · have ha2 : idealClass (piIdealEquiv F a.1 i) = 2 :=
            (hcoord i).trans (idealClass_eq_two_iff.mpr hb)
          exact (idealClass_eq_two_iff.mp ha2).trans hb.symm
    exact ⟨hstep x y hxy, hstep y x hxy.symm⟩
  have hcard_ι : Fintype.card ι = 3 ^ n - 1 := by
    simp [ι, Fintype.card_subtype_compl]
  have hge := remark_3_1_metricDim_ge_card_sub (primeIdealSumGraph (∀ i, F i)) f htwin
  rw [Nat.card_eq_fintype_card, ← hcard_ι]
  exact hge

/-- Construct a non-trivial ideal of a finite product from a non-trivial tuple of factor ideals. -/
private def mkPiNT {n : ℕ} {F : Fin n → Type*} [∀ i, CommRing (F i)]
    (f : ∀ i, Ideal (F i)) (h0 : f ≠ ⊥) (h1 : f ≠ ⊤) : NonTrivialIdeal (∀ i, F i) :=
  ⟨(piIdealEquiv F).symm f,
    fun h ↦ h0 ((piIdealEquiv F).symm.injective (by simpa using h)),
    fun h ↦ h1 ((piIdealEquiv F).symm.injective (by simpa using h))⟩

private lemma piIdealEquiv_mkPiNT {n : ℕ} {F : Fin n → Type*} [∀ i, CommRing (F i)]
    (f : ∀ i, Ideal (F i)) (h0 : f ≠ ⊥) (h1 : f ≠ ⊤) (i : Fin n) :
    piIdealEquiv F (mkPiNT f h0 h1).1 i = f i := by
  change piIdealEquiv F ((piIdealEquiv F).symm f) i = f i
  rw [(piIdealEquiv F).apply_symm_apply]

/-- Upper bound for `primeIdealSumGraph (∀ i : Fin n, F i)` when `n ≥ 2`. -/
private lemma metricDim_pi_le_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (hcard : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (F i))) :
    (primeIdealSumGraph (∀ i, F i)).metricDim ≤
      Nat.card (NonTrivialIdeal (∀ i, F i)) - (3 ^ n - 1) := by
  classical
  have : ∀ i, Finite (Ideal (F i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : Finite (∀ i, Ideal (F i)) := Pi.finite
  have : Finite (Ideal (∀ i, F i)) := Finite.of_equiv _ (piIdealEquiv F).symm.toEquiv
  have := Fintype.ofFinite (NonTrivialIdeal (∀ i, F i))
  let m : ∀ i, Ideal (F i) := fun i ↦ IsLocalRing.maximalIdeal (F i)
  let K : ∀ i, Ideal (F i) := fun i ↦ m i ^ 2
  have hK_props : ∀ i, K i ≠ ⊥ ∧ K i < m i := fun i ↦ maximalIdeal_sq_ne_bot_and_lt (hcard i)
  have hm_ne_top : ∀ i, m i ≠ ⊤ := fun i ↦ (IsLocalRing.maximalIdeal.isMaximal (F i)).ne_top
  have hm_ne_bot : ∀ i, m i ≠ ⊥ := fun i hbot ↦ not_lt_of_ge bot_le (hbot ▸ (hK_props i).2)
  have hK_ne_top : ∀ i, K i ≠ ⊤ := fun i htop ↦
    hm_ne_top i (top_le_iff.mp (htop ▸ (hK_props i).2.le))
  have hbot_ne_top : ∀ i, (⊥ : Ideal (F i)) ≠ ⊤ := fun i h ↦
    hm_ne_top i (top_le_iff.mp (h ▸ bot_le))
  let i0 : Fin n := ⟨0, by omega⟩
  let Kstar : NonTrivialIdeal (∀ i, F i) :=
    mkPiNT K (fun h ↦ (hK_props i0).1 (congrFun h i0)) (fun h ↦ hK_ne_top i0 (congrFun h i0))
  have hKstar_coord : ∀ i, piIdealEquiv F Kstar.1 i = K i := fun i ↦ piIdealEquiv_mkPiNT K _ _ i
  let B : Finset (NonTrivialIdeal (∀ i, F i)) :=
    Finset.univ.filter fun I ↦
      ∀ i, piIdealEquiv F I.1 i = ⊥ ∨ piIdealEquiv F I.1 i = m i ∨ piIdealEquiv F I.1 i = ⊤
  have hKstar_not_B : Kstar ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hKstar_coord, not_forall, not_or]
    exact ⟨i0, (hK_props i0).1, (hK_props i0).2.ne, hK_ne_top i0⟩
  let Aset : Finset (NonTrivialIdeal (∀ i, F i)) := insert Kstar B
  -- Lower bound `3 ^ n - 2 ≤ B.card` via injection from `(Fin n → Fin 3) \ {0, 2}`
  let codeSet : Finset (Fin n → Fin 3) := Finset.univ \ {fun _ ↦ 0, fun _ ↦ 2}
  have hcode_card : codeSet.card = 3 ^ n - 2 := by
    have h02 : (fun _ : Fin n ↦ (0 : Fin 3)) ≠ fun _ ↦ 2 := fun h ↦ by
      have := congrFun h i0; omega
    rw [Finset.card_sdiff]
    simp [Finset.card_pair h02]
  have hB_ge : 3 ^ n - 2 ≤ B.card := by
    let decode : (Fin n → Fin 3) → ∀ i, Ideal (F i) := fun c i ↦
      if c i = 0 then ⊥ else if c i = 1 then m i else ⊤
    have hdec_inj : Function.Injective decode := by
      intro c₁ c₂ h
      funext i
      have hi := congrFun h i
      dsimp only [decode] at hi
      have h1lt := (c₁ i).2; have h2lt := (c₂ i).2
      split_ifs at hi with a0 b0 b1 a1 b0' b1' a1' b0''
      · exact a0.trans b0.symm
      · exact (hm_ne_bot i hi.symm).elim
      · exact (hbot_ne_top i hi).elim
      · exact (hm_ne_bot i hi).elim
      · exact a1.trans b1'.symm
      · exact (hm_ne_top i hi).elim
      · exact (hbot_ne_top i hi.symm).elim
      · exact (hm_ne_top i hi.symm).elim
      · ext; omega
    let emb : {c // c ∈ codeSet} → {I // I ∈ B} := fun c ↦
      have hc := Finset.mem_sdiff.mp c.2
      have hc0 : c.1 ≠ fun _ ↦ 0 := fun h ↦ hc.2 (by simp [h])
      have hc2 : c.1 ≠ fun _ ↦ 2 := fun h ↦ hc.2 (by simp [h])
      have hf0 : decode c.1 ≠ ⊥ := fun hbot ↦ hc0 <| funext fun i ↦ by
        have hi := congrFun hbot i; dsimp only [decode, Pi.bot_apply] at hi
        split_ifs at hi with h0 h1
        · exact h0
        · exact (hm_ne_bot i hi).elim
        · exact (hbot_ne_top i hi.symm).elim
      have hf2 : decode c.1 ≠ ⊤ := fun htop ↦ hc2 <| funext fun i ↦ by
        have hi := congrFun htop i; dsimp only [decode, Pi.top_apply] at hi
        split_ifs at hi with h0 h1
        · exact (hbot_ne_top i hi).elim
        · exact (hm_ne_top i hi).elim
        · have hlt := (c.1 i).2; ext; omega
      ⟨mkPiNT (decode c.1) hf0 hf2, by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [piIdealEquiv_mkPiNT]
        dsimp only [decode]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)⟩
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ h
      apply Subtype.ext
      apply hdec_inj
      funext i
      have h1 := congrArg (fun x : {I // I ∈ B} ↦ piIdealEquiv F x.1.1 i) h
      simpa [emb, piIdealEquiv_mkPiNT] using h1
    have hle := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_coe, hcode_card] using hle
  have hA_ge : 3 ^ n - 1 ≤ Aset.card := by
    have h3 : 2 ≤ 3 ^ n :=
      le_trans (by norm_num : 2 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hn)
    rw [Finset.card_insert_of_notMem hKstar_not_B]
    omega
  let W : Finset (NonTrivialIdeal (∀ i, F i)) := Finset.univ \ Aset
  have hW_card : W.card ≤ Fintype.card (NonTrivialIdeal (∀ i, F i)) - (3 ^ n - 1) := by
    rw [Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_univ]
    omega
  -- Test family T₁: K i at coordinate i, ⊤ elsewhere
  let t1 : Fin n → NonTrivialIdeal (∀ i, F i) := fun i ↦
    let f : ∀ k, Ideal (F k) := Function.update (fun _ ↦ ⊤) i (K i)
    mkPiNT f
      (fun h ↦ (hK_props i).1 (by simpa [f] using congrFun h i))
      (fun h ↦ hK_ne_top i (by simpa [f] using congrFun h i))
  have ht1_self : ∀ i, piIdealEquiv F (t1 i).1 i = K i := fun i ↦ by
    dsimp only [t1]
    rw [piIdealEquiv_mkPiNT, Function.update_self]
  have ht1_ne : ∀ {i k}, k ≠ i → piIdealEquiv F (t1 i).1 k = ⊤ := fun {i k} hki ↦ by
    dsimp only [t1]
    rw [piIdealEquiv_mkPiNT, Function.update_of_ne hki]
  have ht1_mem_W : ∀ i, t1 i ∈ W := by
    intro i
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Aset, Finset.mem_insert, not_or]
    constructor
    · intro heq
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i = i0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by
            have := congrArg Fin.val (h.trans hi0)
            simp [i0] at this⟩
        · exact ⟨i0, Ne.symm hi0⟩
      have hcoord := congrArg (fun X : NonTrivialIdeal (∀ k, F k) ↦ piIdealEquiv F X.1 j) heq
      rw [ht1_ne hj, hKstar_coord] at hcoord
      exact hK_ne_top j hcoord.symm
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or]
      exact ⟨i, by rw [ht1_self]; exact (hK_props i).1,
        by rw [ht1_self]; exact (hK_props i).2.ne, by rw [ht1_self]; exact hK_ne_top i⟩
  have ht1_adj_iff : ∀ i (X : NonTrivialIdeal (∀ k, F k)), X ∈ Aset →
      ((primeIdealSumGraph (∀ k, F k)).Adj (t1 i) X ↔ piIdealEquiv F X.1 i = m i) := by
    intro i X hXA
    have hne : t1 i ≠ X := fun h ↦ (Finset.mem_sdiff.mp (ht1_mem_W i)).2 (h ▸ hXA)
    rw [pi_primeIdealSumGraph_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, k, hk, _⟩
      have hki : k = i := by
        by_contra hne_ki
        rw [ht1_ne hne_ki, top_sup_eq] at hk
        exact hk.ne_top rfl
      subst hki
      rw [ht1_self, sup_isPrime_iff_of_isArtinianRing_local_pir] at hk
      rcases hk with ⟨hKm, _⟩ | ⟨_, hXm⟩
      · exact ((hK_props k).2.ne hKm).elim
      · exact hXm
    · intro hXm
      refine ⟨hne, i, ?_, ?_⟩
      · rw [ht1_self, sup_isPrime_iff_of_isArtinianRing_local_pir]
        exact Or.inr ⟨hK_ne_top i, hXm⟩
      · intro j hji
        rw [ht1_ne hji, top_sup_eq]
  -- Test family T₂: K i at i, m j at j (j ≠ i), ⊤ elsewhere
  let t2 : ∀ i j : Fin n, i ≠ j → NonTrivialIdeal (∀ k, F k) := fun i j _ ↦
    let f : ∀ k, Ideal (F k) := Function.update (Function.update (fun _ ↦ ⊤) j (m j)) i (K i)
    mkPiNT f
      (fun h ↦ (hK_props i).1 (by simpa [f] using congrFun h i))
      (fun h ↦ hK_ne_top i (by simpa [f] using congrFun h i))
  have ht2_fst : ∀ i j (hij : i ≠ j), piIdealEquiv F (t2 i j hij).1 i = K i := fun i j _ ↦ by
    dsimp only [t2]
    rw [piIdealEquiv_mkPiNT, Function.update_self]
  have ht2_snd : ∀ i j (hij : i ≠ j), piIdealEquiv F (t2 i j hij).1 j = m j := fun i j hij ↦ by
    dsimp only [t2]
    rw [piIdealEquiv_mkPiNT, Function.update_of_ne hij.symm, Function.update_self]
  have ht2_other : ∀ {i j k} (hij : i ≠ j), k ≠ i → k ≠ j →
      piIdealEquiv F (t2 i j hij).1 k = ⊤ := fun {i j k} _ hki hkj ↦ by
    dsimp only [t2]
    rw [piIdealEquiv_mkPiNT, Function.update_of_ne hki, Function.update_of_ne hkj]
  have ht2_mem_W : ∀ i j (hij : i ≠ j), t2 i j hij ∈ W := by
    intro i j hij
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Aset, Finset.mem_insert, not_or]
    constructor
    · intro heq
      have hcoord := congrArg (fun X : NonTrivialIdeal (∀ k, F k) ↦ piIdealEquiv F X.1 j) heq
      rw [ht2_snd i j hij, hKstar_coord] at hcoord
      exact (hK_props j).2.ne hcoord.symm
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or]
      exact ⟨i, by rw [ht2_fst i j hij]; exact (hK_props i).1,
        by rw [ht2_fst i j hij]; exact (hK_props i).2.ne,
        by rw [ht2_fst i j hij]; exact hK_ne_top i⟩
  -- Key separation lemma: if I_i = ⊤ and J_i < m i, then some element of T₂ distinguishes I, J
  have hsep : ∀ {I J : NonTrivialIdeal (∀ k, F k)}, I ∈ Aset →
      (∀ w ∈ W, (primeIdealSumGraph (∀ k, F k)).edist w I =
        (primeIdealSumGraph (∀ k, F k)).edist w J) →
      (∃ i : Fin n, piIdealEquiv F I.1 i = ⊤ ∧ piIdealEquiv F J.1 i < m i) → False := by
    rintro I J hIA hdist ⟨i, hIi, hJi⟩
    have hex_j : ∃ j : Fin n, piIdealEquiv F I.1 j ≠ ⊤ := by
      by_contra hall
      push Not at hall
      apply I.2.2
      apply (piIdealEquiv F).injective
      rw [map_top (piIdealEquiv F)]
      exact funext hall
    obtain ⟨j, hIj⟩ := hex_j
    have hij : i ≠ j := fun h ↦ hIj (h ▸ hIi)
    let w := t2 i j hij
    have hwW : w ∈ W := ht2_mem_W i j hij
    have hadjI : (primeIdealSumGraph (∀ k, F k)).Adj w I := by
      rw [pi_primeIdealSumGraph_adj_iff]
      refine ⟨fun h ↦ (Finset.mem_sdiff.mp hwW).2 (h ▸ hIA), j, ?_, ?_⟩
      · rw [ht2_snd i j hij, sup_isPrime_iff_of_isArtinianRing_local_pir]
        exact Or.inl ⟨rfl, hIj⟩
      · intro l hlj
        by_cases hli : l = i
        · subst hli; rw [hIi, sup_top_eq]
        · rw [ht2_other hij hli hlj, top_sup_eq]
    have hnadjJ : ¬ (primeIdealSumGraph (∀ k, F k)).Adj w J := by
      rw [pi_primeIdealSumGraph_adj_iff]
      rintro ⟨_, k, hk, htop⟩
      have hsup_lt : piIdealEquiv F w.1 i ⊔ piIdealEquiv F J.1 i < m i := by
        rw [ht2_fst i j hij]
        exact sup_lt_maximalIdeal_of_lt_of_lt (hK_props i).2 hJi
      by_cases hki : k = i
      · subst hki
        rw [isPrime_iff_eq_maximalIdeal_of_isArtinianRing_local] at hk
        exact hsup_lt.ne hk
      · have hti := htop i (Ne.symm hki)
        exact hm_ne_top i (top_le_iff.mp (hti ▸ hsup_lt.le))
    have h1 : (primeIdealSumGraph (∀ k, F k)).edist w I = 1 :=
      (edist_eq_one_iff_adj _).mpr hadjI
    have h1J : (primeIdealSumGraph (∀ k, F k)).edist w J = 1 := (hdist w hwW).symm.trans h1
    exact hnadjJ ((edist_eq_one_iff_adj _).mp h1J)
  -- Helper for the case where one vertex is `Kstar` and the other is in `B`
  have hKstar_case : ∀ {I : NonTrivialIdeal (∀ k, F k)}, I ∈ B →
      (∀ w ∈ W, (primeIdealSumGraph (∀ k, F k)).edist w I =
        (primeIdealSumGraph (∀ k, F k)).edist w Kstar) →
      (∀ i, piIdealEquiv F I.1 i = m i ↔ piIdealEquiv F Kstar.1 i = m i) → False := by
    intro I hIB hdist hm_eq
    have hex_top : ∃ i, piIdealEquiv F I.1 i = ⊤ := by
      by_contra hall
      push Not at hall
      apply I.2.1
      apply (piIdealEquiv F).injective
      rw [map_bot (piIdealEquiv F)]
      funext i
      rcases (Finset.mem_filter.mp hIB).2 i with hbot | hm | htop
      · exact hbot
      · exact ((hK_props i).2.ne (by simpa [hKstar_coord] using (hm_eq i).mp hm)).elim
      · exact (hall i htop).elim
    obtain ⟨i, hIi⟩ := hex_top
    exact hsep (Finset.mem_insert_of_mem hIB) hdist
      ⟨i, hIi, by rw [hKstar_coord]; exact (hK_props i).2⟩
  -- Show W is a metric generator
  have hgen : (primeIdealSumGraph (∀ k, F k)).IsMetricGenerator
      (W : Set (NonTrivialIdeal (∀ k, F k))) := by
    rw [SimpleGraph.isMetricGenerator_iff]
    intro I J hdist
    by_cases hIW : I ∈ W
    · have h0 := hdist I hIW
      rw [SimpleGraph.edist_self] at h0
      exact edist_eq_zero_iff.mp h0.symm
    · by_cases hJW : J ∈ W
      · have h0 := hdist J hJW
        rw [SimpleGraph.edist_self] at h0
        exact (edist_eq_zero_iff.mp h0).symm
      · have hIA : I ∈ Aset := by simpa [W] using hIW
        have hJA : J ∈ Aset := by simpa [W] using hJW
        have hm_eq : ∀ i, piIdealEquiv F I.1 i = m i ↔ piIdealEquiv F J.1 i = m i := by
          intro i
          rw [← ht1_adj_iff i I hIA, ← ht1_adj_iff i J hJA,
            ← edist_eq_one_iff_adj, ← edist_eq_one_iff_adj, hdist (t1 i) (ht1_mem_W i)]
        by_contra hne
        by_cases hJK : J = Kstar
        · subst hJK
          exact hKstar_case ((Finset.mem_insert.mp hIA).resolve_left hne) hdist hm_eq
        · by_cases hIK : I = Kstar
          · subst hIK
            exact hKstar_case ((Finset.mem_insert.mp hJA).resolve_left (Ne.symm hne))
              (fun w hw ↦ (hdist w hw).symm) (fun i ↦ (hm_eq i).symm)
          · have hIB : I ∈ B := (Finset.mem_insert.mp hIA).resolve_left hIK
            have hJB : J ∈ B := (Finset.mem_insert.mp hJA).resolve_left hJK
            have hex_ne : ∃ i, piIdealEquiv F I.1 i ≠ piIdealEquiv F J.1 i := by
              by_contra hall
              push Not at hall
              exact hne (Subtype.ext ((piIdealEquiv F).injective (funext hall)))
            obtain ⟨i, hi_ne⟩ := hex_ne
            rcases (Finset.mem_filter.mp hIB).2 i with hIb | hIm | hIt <;>
              rcases (Finset.mem_filter.mp hJB).2 i with hJb | hJm | hJt
            · exact hi_ne (hIb.trans hJb.symm)
            · exact hi_ne (((hm_eq i).mpr hJm).trans hJm.symm)
            · exact hsep hJA (fun w hw ↦ (hdist w hw).symm)
                ⟨i, hJt, hIb.symm ▸ lt_of_le_of_ne bot_le (hm_ne_bot i).symm⟩
            · exact hi_ne (hIm.trans ((hm_eq i).mp hIm).symm)
            · exact hi_ne (hIm.trans hJm.symm)
            · exact hi_ne (hIm.trans ((hm_eq i).mp hIm).symm)
            · exact hsep hIA hdist
                ⟨i, hIt, hJb.symm ▸ lt_of_le_of_ne bot_le (hm_ne_bot i).symm⟩
            · exact hi_ne (((hm_eq i).mpr hJm).trans hJm.symm)
            · exact hi_ne (hIt.trans hJt.symm)
  have hle := (SimpleGraph.metricDim_le_of_isMetricGenerator hgen).trans hW_card
  rwa [← Nat.card_eq_fintype_card] at hle

/-- Odd elements of `ZMod 8` are units. -/
private lemma isUnit_zmod8_of_odd {x : ZMod 8} (hx : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) :
    IsUnit x := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact isUnit_one
  · exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  · exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  · exact isUnit_iff_exists_inv.mpr ⟨7, by decide⟩

end Helpers

/-! ### Theorem 3.2: Exact metric dimension for products of Artinian local PIRs -/

/-- Part (2) of Theorem 3.2: if `R ≃+* ∀ i : Fin 1, F i` where `F 0` is an Artinian local
principal ideal ring with `|A(F 0)^*| = 2`, then `dim_M(PIS(R)) = 1`. -/
theorem theorem_3_2_part2 {R : Type*} [CommRing R]
    (F : Fin 1 → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (e : R ≃+* ∀ i : Fin 1, F i)
    (hcard : Nat.card (NonTrivialIdeal (F 0)) = 2) :
    (primeIdealSumGraph R).metricDim = 1 := by
  rw [metricDim_primeIdealSumGraph_congr (e.trans (piFinOneRingEquiv F))]
  exact metricDim_eq_one_of_card_eq_two hcard

/-- Part (1) of Theorem 3.2 in the `n = 1` case: if `R ≃+* ∀ i : Fin 1, F i` where `F 0` is
an Artinian local principal ideal ring with `|A(F 0)^*| ≥ 3`, then
`dim_M(PIS(R)) = |A(R)^*| - 3 ^ 1 + 1`. -/
theorem theorem_3_2_part1_one {R : Type*} [CommRing R]
    (F : Fin 1 → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (e : R ≃+* ∀ i : Fin 1, F i)
    (hcard : 3 ≤ Nat.card (NonTrivialIdeal (F 0))) :
    (primeIdealSumGraph R).metricDim = Nat.card (NonTrivialIdeal R) - 3 ^ 1 + 1 := by
  let e' := e.trans (piFinOneRingEquiv F)
  rw [metricDim_primeIdealSumGraph_congr e', card_nonTrivialIdeal_congr e',
    metricDim_eq_card_sub_two_of_three_le hcard]
  omega

/-- Part (1) of Theorem 3.2 in the `n ≥ 2` case: if `R ≃+* ∀ i : Fin n, F i` with `2 ≤ n`
where each `F i` is an Artinian local principal ideal ring with `|A(F i)^*| ≥ 2`, then
`dim_M(PIS(R)) = |A(R)^*| - 3 ^ n + 1`. -/
theorem theorem_3_2_part1_ge_two {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hn : 2 ≤ n)
    (hcard : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (F i))) :
    (primeIdealSumGraph R).metricDim = Nat.card (NonTrivialIdeal R) - 3 ^ n + 1 := by
  rw [metricDim_primeIdealSumGraph_congr e, card_nonTrivialIdeal_congr e]
  have hge := metricDim_pi_ge F
  have hle := metricDim_pi_le_of_two_le hn F hcard
  have h4 := four_pow_sub_two_le_card_nonTrivialIdeal (by omega) F hcard
  have h34 := three_pow_add_two_le_four_pow hn
  have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
  omega

/-- Combined Part (1) of Theorem 3.2: if `R ≃+* ∀ i : Fin n, F i` (`1 ≤ n`) with each `F i`
an Artinian local principal ideal ring having `|A(F i)^*| ≥ 2`, and either `n ≠ 1` or some
factor has `|A(F i)^*| ≥ 3`, then `dim_M(PIS(R)) = |A(R)^*| - 3 ^ n + 1`. -/
theorem theorem_3_2_part1 {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)] [∀ i, IsPrincipalIdealRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hn : 1 ≤ n)
    (hcard : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (F i)))
    (hcond : n ≠ 1 ∨ ∃ i : Fin n, 3 ≤ Nat.card (NonTrivialIdeal (F i))) :
    (primeIdealSumGraph R).metricDim = Nat.card (NonTrivialIdeal R) - 3 ^ n + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    rcases hcond with hne | ⟨i, hi⟩
    · exact (hne rfl).elim
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      exact theorem_3_2_part1_one F e hi
  · exact theorem_3_2_part1_ge_two F e (by omega) hcard

/-! ### Corollary 3.1: Counterexample at `n = 1` (`ZMod 8`) and sharp `n ≥ 2` repair -/

/-- `ZMod 8` is an Artinian ring. -/
theorem isArtinianRing_zmod8 : IsArtinianRing (ZMod 8) :=
  isArtinian_of_finite

/-- `ZMod 8` is a local ring. -/
theorem isLocalRing_zmod8 : IsLocalRing (ZMod 8) := by
  have : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a <;> dsimp only
  · exact Or.inr (isUnit_zmod8_of_odd (Or.inl rfl))
  · exact Or.inl (isUnit_zmod8_of_odd (Or.inl rfl))
  · exact Or.inr (isUnit_zmod8_of_odd (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inl (isUnit_zmod8_of_odd (Or.inr (Or.inl rfl)))
  · exact Or.inr (isUnit_zmod8_of_odd (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (isUnit_zmod8_of_odd (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (isUnit_zmod8_of_odd (Or.inr (Or.inl rfl)))
  · exact Or.inl (isUnit_zmod8_of_odd (Or.inr (Or.inr (Or.inr rfl))))

/-- `ZMod 8` has exactly two non-trivial ideals, namely `(4)` and `(2)`. -/
theorem card_nonTrivialIdeal_zmod8 : Nat.card (NonTrivialIdeal (ZMod 8)) = 2 := by
  let I2 : Ideal (ZMod 8) := Ideal.span {(2 : ZMod 8)}
  let I4 : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)}
  have hI2_ne_bot : I2 ≠ ⊥ := fun h ↦ by
    have hmem : (2 : ZMod 8) ∈ (⊥ : Ideal (ZMod 8)) := h ▸ Ideal.subset_span (Set.mem_singleton 2)
    exact (by decide : (2 : ZMod 8) ≠ 0) (Ideal.mem_bot.mp hmem)
  have hI2_ne_top : I2 ≠ ⊤ := fun h ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (h ▸ (Submodule.mem_top : (1 : ZMod 8) ∈ ⊤))
    fin_cases r <;> revert hr <;> decide
  have hI4_ne_bot : I4 ≠ ⊥ := fun h ↦ by
    have hmem : (4 : ZMod 8) ∈ (⊥ : Ideal (ZMod 8)) := h ▸ Ideal.subset_span (Set.mem_singleton 4)
    exact (by decide : (4 : ZMod 8) ≠ 0) (Ideal.mem_bot.mp hmem)
  have hI4_ne_top : I4 ≠ ⊤ := fun h ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (h ▸ (Submodule.mem_top : (1 : ZMod 8) ∈ ⊤))
    fin_cases r <;> revert hr <;> decide
  let nt2 : NonTrivialIdeal (ZMod 8) := ⟨I2, hI2_ne_bot, hI2_ne_top⟩
  let nt4 : NonTrivialIdeal (ZMod 8) := ⟨I4, hI4_ne_bot, hI4_ne_top⟩
  have hne : nt4 ≠ nt2 := fun h ↦ by
    have h42 : I4 = I2 := congrArg Subtype.val h
    have hmem : (2 : ZMod 8) ∈ I4 := h42 ▸ Ideal.subset_span (Set.mem_singleton 2)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    fin_cases r <;> revert hr <;> decide
  have hall : ∀ I : NonTrivialIdeal (ZMod 8), I = nt4 ∨ I = nt2 := by
    intro I
    have hnu : ∀ x : ZMod 8, x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 → x ∉ I.1 := fun x hx hmem ↦
      I.2.2 (Ideal.eq_top_of_isUnit_mem I.1 hmem (isUnit_zmod8_of_odd hx))
    have h1 : (1 : ZMod 8) ∉ I.1 := hnu 1 (by decide)
    have h3 : (3 : ZMod 8) ∉ I.1 := hnu 3 (by decide)
    have h5 : (5 : ZMod 8) ∉ I.1 := hnu 5 (by decide)
    have h7 : (7 : ZMod 8) ∉ I.1 := hnu 7 (by decide)
    by_cases h2 : (2 : ZMod 8) ∈ I.1
    · right
      apply Subtype.ext
      refine le_antisymm (fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr h2)
      rw [Ideal.mem_span_singleton]
      fin_cases x <;> dsimp only
      · exact ⟨0, rfl⟩
      · exact (h1 hx).elim
      · exact ⟨1, rfl⟩
      · exact (h3 hx).elim
      · exact ⟨2, rfl⟩
      · exact (h5 hx).elim
      · exact ⟨3, rfl⟩
      · exact (h7 hx).elim
    · left
      have h6 : (6 : ZMod 8) ∉ I.1 := fun h6m ↦ by
        apply h2
        have hmul : (3 : ZMod 8) * 6 = 2 := by decide
        rw [← hmul]
        exact I.1.mul_mem_left 3 h6m
      have h4 : (4 : ZMod 8) ∈ I.1 := by
        by_contra h4m
        apply I.2.1
        refine le_antisymm (fun x hx ↦ ?_) bot_le
        rw [Ideal.mem_bot]
        fin_cases x
        · rfl
        · exact (h1 hx).elim
        · exact (h2 hx).elim
        · exact (h3 hx).elim
        · exact (h4m hx).elim
        · exact (h5 hx).elim
        · exact (h6 hx).elim
        · exact (h7 hx).elim
      apply Subtype.ext
      refine le_antisymm (fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr h4)
      rw [Ideal.mem_span_singleton]
      fin_cases x <;> dsimp only
      · exact ⟨0, rfl⟩
      · exact (h1 hx).elim
      · exact (h2 hx).elim
      · exact (h3 hx).elim
      · exact ⟨1, rfl⟩
      · exact (h5 hx).elim
      · exact (h6 hx).elim
      · exact (h7 hx).elim
  classical
  have heq : NonTrivialIdeal (ZMod 8) ≃ Bool :=
    { toFun := fun I ↦ if I = nt4 then false else true
      invFun := fun b ↦ if b then nt2 else nt4
      left_inv := fun I ↦ by rcases hall I with rfl | rfl <;> simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr heq]
  simp

/-- Counterexample to the unguarded `n = 1` case of Corollary 3.1: `ZMod 8` is an Artinian
local ring with `|A(ZMod 8)^*| = 2`, yet `dim_M(PIS(ZMod 8)) = 1 ≠ 4 ^ 1 - 3 ^ 1 - 1`. -/
theorem corollary_3_1_counterexample_zmod8 :
    (primeIdealSumGraph (ZMod 8)).metricDim = 1 ∧
      (primeIdealSumGraph (ZMod 8)).metricDim ≠ 4 ^ 1 - 3 ^ 1 - 1 := by
  have : IsArtinianRing (ZMod 8) := isArtinianRing_zmod8
  have : IsLocalRing (ZMod 8) := isLocalRing_zmod8
  have : IsPrincipalIdealRing (ZMod 8) :=
    isPrincipalIdealRing_of_card_nonTrivialIdeal_eq_two card_nonTrivialIdeal_zmod8
  have h1 : (primeIdealSumGraph (ZMod 8)).metricDim = 1 :=
    metricDim_eq_one_of_card_eq_two card_nonTrivialIdeal_zmod8
  exact ⟨h1, by omega⟩

/-- Counterexample to the unguarded `n = 1` case of Corollary 3.1 stated directly on the
1-factor product `Fin 1 → ZMod 8`. -/
theorem corollary_3_1_counterexample_fin_one_zmod8 :
    (primeIdealSumGraph (Fin 1 → ZMod 8)).metricDim = 1 ∧
      (primeIdealSumGraph (Fin 1 → ZMod 8)).metricDim ≠ 4 ^ 1 - 3 ^ 1 - 1 := by
  have hcongr : (primeIdealSumGraph (Fin 1 → ZMod 8)).metricDim =
      (primeIdealSumGraph (ZMod 8)).metricDim :=
    metricDim_primeIdealSumGraph_congr (piFinOneRingEquiv (fun _ : Fin 1 ↦ ZMod 8))
  rw [hcongr]
  exact corollary_3_1_counterexample_zmod8

/-- Sharp repaired Corollary 3.1: if `R ≃+* ∀ i : Fin n, F i` with `2 ≤ n` where each `F i`
is an Artinian local ring with `|A(F i)^*| = 2`, then `dim_M(PIS(R)) = 4 ^ n - 3 ^ n - 1`. -/
theorem corollary_3_1_repaired {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin n → Type*) [∀ i, CommRing (F i)] [∀ i, IsArtinianRing (F i)]
    [∀ i, IsLocalRing (F i)]
    (e : R ≃+* ∀ i : Fin n, F i)
    (hn : 2 ≤ n)
    (hcard : ∀ i, Nat.card (NonTrivialIdeal (F i)) = 2) :
    (primeIdealSumGraph R).metricDim = 4 ^ n - 3 ^ n - 1 := by
  have : ∀ i, IsPrincipalIdealRing (F i) := fun i ↦
    isPrincipalIdealRing_of_card_nonTrivialIdeal_eq_two (hcard i)
  have hthm := theorem_3_2_part1_ge_two F e hn (fun i ↦ by rw [hcard i])
  rw [hthm, card_nonTrivialIdeal_congr e]
  have : ∀ i, Finite (Ideal (F i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : Finite (∀ i, Ideal (F i)) := Pi.finite
  have : Finite (Ideal (∀ i, F i)) := Finite.of_equiv _ (piIdealEquiv F).symm.toEquiv
  have : Nontrivial (∀ i, F i) := by
    let i0 : Fin n := ⟨0, by omega⟩
    exact ⟨⟨0, Pi.single i0 (1 : F i0),
      fun h ↦ (zero_ne_one (α := F i0)) (by simpa using congrFun h i0)⟩⟩
  have hfac : ∀ i : Fin n, Nat.card (Ideal (F i)) = 4 := fun i ↦ by
    have h2 := card_nonTrivialIdeal_add_two (A := F i)
    have hc := hcard i
    omega
  have hpi_card : Nat.card (Ideal (∀ i, F i)) = 4 ^ n := by
    rw [Nat.card_congr (piIdealEquiv F).toEquiv, Nat.card_pi]
    simp [hfac]
  have hnt := card_nonTrivialIdeal_add_two (A := ∀ i, F i)
  have h34 := three_pow_add_two_le_four_pow hn
  omega

end

end Papers.arxiv_2303_05931
