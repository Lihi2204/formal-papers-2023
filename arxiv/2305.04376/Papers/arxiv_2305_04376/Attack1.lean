module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04376.Defs

import Mathlib.Tactic.Linarith

/-!
# Attack 1: Reliable-Feedback Majority-Then-Switch Attack

This module formalizes Section 4.1 (`lem:13` and `lem:attack1`) of Gupta and Zhang
(`arXiv:2305.04376`), implementing the Berlekamp-style attack that leaves Bob's feedback
uncorrupted while corrupting at most `A / 3 + 1` of Alice's bits.

## Main results

* `Papers.arxiv_2305_04376.exists_attack_one_third` (`lem:13`): for any interactive protocol
  and any three distinct inputs `x₁, x₂, x₃`, there exist two distinct inputs `y₁, y₂` among
  them and a transcript `T` achievable with at most `A / 3 + 1` corruptions for both `y₁` and
  `y₂` (and zero corruptions on Bob's rounds).
* `Papers.arxiv_2305_04376.attack1_succeeds` (`lem:attack1`): for any `k ≥ 2` and any
  protocol split into two sections, Attack 1 succeeds with at most `(A₁ + A₂) / 3 + 1`
  corruptions.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-- Prefix state for the recursive construction of the Attack 1 transcript in Lemma `lem:13`. -/
private structure Attack1State (n : ℕ) where
  T : Fin n → Bool
  d : Fin 3 → ℕ
  mode : Option (Fin 3)

/-- Number of Alice rounds strictly before index `m`. -/
private def aliceBefore {n : ℕ} (speaker : Fin n → Party) (m : ℕ) : ℕ :=
  #{t : Fin n | t.1 < m ∧ speaker t = .alice}

private theorem aliceBefore_zero {n : ℕ} (speaker : Fin n → Party) :
    aliceBefore speaker 0 = 0 := by
  simp [aliceBefore]

private theorem aliceBefore_eq_total {n : ℕ} (speaker : Fin n → Party) :
    aliceBefore speaker n = aliceCount speaker := by
  rw [aliceBefore, aliceCount_eq_card]
  congr 1; ext t
  simp

private theorem aliceBefore_succ {n : ℕ} (speaker : Fin n → Party) {m : ℕ} (hm : m < n) :
    aliceBefore speaker (m + 1) =
      aliceBefore speaker m + if speaker ⟨m, hm⟩ = .alice then 1 else 0 := by
  rw [aliceBefore, aliceBefore]
  have hdisj : Disjoint
      (univ.filter fun t : Fin n ↦ t.1 < m ∧ speaker t = .alice)
      (univ.filter fun t : Fin n ↦ t.1 = m ∧ speaker t = .alice) := by
    rw [Finset.disjoint_filter]
    intro t _ ha hb
    omega
  have hunion : (univ.filter fun t : Fin n ↦ t.1 < m + 1 ∧ speaker t = .alice) =
      (univ.filter fun t : Fin n ↦ t.1 < m ∧ speaker t = .alice) ∪
      (univ.filter fun t : Fin n ↦ t.1 = m ∧ speaker t = .alice) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases htm : t.1 < m
      · exact Or.inl ⟨htm, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hsp : speaker ⟨m, hm⟩ = .alice
  · simp only [hsp, ↓reduceIte]
    have hsing : (univ.filter fun t : Fin n ↦ t.1 = m ∧ speaker t = .alice) = {⟨m, hm⟩} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ⟨h1, _⟩; exact Fin.ext h1
      · rintro rfl; exact ⟨rfl, hsp⟩
    rw [hsing, Finset.card_singleton]
  · simp only [hsp, ↓reduceIte]
    have hemp : (univ.filter fun t : Fin n ↦ t.1 = m ∧ speaker t = .alice) = ∅ := by
      ext t
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      have ht : t = ⟨m, hm⟩ := Fin.ext h1
      subst ht
      exact hsp h2
    rw [hemp, Finset.card_empty]

private theorem aliceBefore_le {n : ℕ} (speaker : Fin n → Party) {m : ℕ} (hm : m ≤ n) :
    aliceBefore speaker m ≤ aliceCount speaker := by
  rw [← aliceBefore_eq_total]
  exact Finset.card_le_card fun t ht ↦ by
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le ht.2.1 hm, ht.2.2⟩

private theorem fin3_sum_perm (d : Fin 3 → ℕ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    d i + d j + d k = d 0 + d 1 + d 2 := by
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, h2] at * <;>
    first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | omega

/-- Build the Attack 1 transcript and track invariants up to round `m ≤ n` when `A ≥ 1`. -/
private theorem exists_attack1State {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (x : Fin 3 → X) (hApos : 1 ≤ aliceCount P.speaker) :
    let A := aliceCount P.speaker
    let M := (A + 2) / 3
    ∀ (m : ℕ), m ≤ n →
      ∃ st : Attack1State n,
        (∀ t : Fin n, t.1 < m → P.speaker t = .bob → bobResponse P st.T t = st.T t) ∧
        (∀ i : Fin 3, st.d i =
          #{t : Fin n | t.1 < m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) st.T t ≠ st.T t}) ∧
        (match st.mode with
         | none =>
           st.d 0 + st.d 1 + st.d 2 ≤ aliceBefore P.speaker m ∧
           #{i : Fin 3 | M ≤ st.d i} ≤ 1
         | some j₀ =>
           st.d j₀ = M ∧
           ∃ i₀ : Fin 3, i₀ ≠ j₀ ∧ st.d i₀ + (A - aliceBefore P.speaker m) ≤ M) := by
  intro A M
  have hMpos : 1 ≤ M := by dsimp only [M]; omega
  have h3M : A ≤ 3 * M := by dsimp only [M]; omega
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨fun _ ↦ false, fun _ ↦ 0, none⟩, ?_, ?_, ?_⟩
    · intro t ht; omega
    · intro i
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ h; omega
    · dsimp only
      refine ⟨by rw [aliceBefore_zero], ?_⟩
      have hemp : (univ.filter fun i : Fin 3 ↦ M ≤ 0) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hemp, Finset.card_empty]; omega
  | succ m ih =>
    intro hm
    obtain ⟨st, hbob, hd, hmode⟩ := ih (Nat.le_of_succ_le hm)
    let t₀ : Fin n := ⟨m, hm⟩
    have hupd_eq : ∀ (b : Bool) (r : Fin n), r.1 < m →
        (Function.update st.T t₀ b) r = st.T r := by
      intro b r hr
      have hne : r ≠ t₀ := fun heq ↦ by
        have hv : r.1 = m := congrArg Fin.val heq
        omega
      exact Function.update_of_ne hne b st.T
    have hbob_pres : ∀ (b : Bool),
        (P.speaker t₀ = .bob → bobResponse P st.T t₀ = b) →
        ∀ t : Fin n, t.1 < m + 1 → P.speaker t = .bob →
          bobResponse P (Function.update st.T t₀ b) t = Function.update st.T t₀ b t := by
      intro b hb t ht hsp
      by_cases htm : t.1 < m
      · rw [hupd_eq b t htm,
          bobResponse_congr P (fun r hr _ ↦ hupd_eq b r (Nat.lt_trans hr htm))]
        exact hbob t htm hsp
      · have hteq : t = t₀ := Fin.ext (by dsimp only [t₀]; omega)
        subst hteq
        rw [Function.update_self, bobResponse_congr P (fun r hr _ ↦ hupd_eq b r hr)]
        exact hb hsp
    have hd_step : ∀ (b : Bool) (i : Fin 3),
        #{t : Fin n | t.1 < m + 1 ∧ P.speaker t = .alice ∧
            aliceResponse P (x i) (Function.update st.T t₀ b) t ≠
              Function.update st.T t₀ b t} =
          st.d i + if P.speaker t₀ = .alice ∧ aliceResponse P (x i) st.T t₀ ≠ b then 1 else 0 := by
      intro b i
      let T' := Function.update st.T t₀ b
      have hdisj : Disjoint
          (univ.filter fun t : Fin n ↦
            t.1 < m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t)
          (univ.filter fun t : Fin n ↦
            t.1 = m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) := by
        rw [Finset.disjoint_filter]
        intro t _ ha hb; omega
      have hunion :
          (univ.filter fun t : Fin n ↦
            t.1 < m + 1 ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) =
          (univ.filter fun t : Fin n ↦
            t.1 < m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) ∪
          (univ.filter fun t : Fin n ↦
            t.1 = m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases htm : t.1 < m
          · exact Or.inl ⟨htm, h2, h3⟩
          · exact Or.inr ⟨by omega, h2, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, h2, h3⟩
      change #{t : Fin n | t.1 < m + 1 ∧ P.speaker t = .alice ∧
        aliceResponse P (x i) T' t ≠ T' t} = _
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hleft :
          #{t : Fin n | t.1 < m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t} =
            st.d i := by
        rw [hd i]
        congr 1; ext t
        simp only [mem_filter, mem_univ, true_and]
        by_cases htm : t.1 < m
        · have hTt : T' t = st.T t := hupd_eq b t htm
          have hresp : aliceResponse P (x i) T' t = aliceResponse P (x i) st.T t :=
            aliceResponse_congr P (x i) (fun r hr _ ↦ hupd_eq b r (Nat.lt_trans hr htm))
          rw [hTt, hresp]
        · simp [htm]
      have hright :
          #{t : Fin n | t.1 = m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t} =
            if P.speaker t₀ = .alice ∧ aliceResponse P (x i) st.T t₀ ≠ b then 1 else 0 := by
        have hresp : aliceResponse P (x i) T' t₀ = aliceResponse P (x i) st.T t₀ :=
          aliceResponse_congr P (x i) (fun r hr _ ↦ hupd_eq b r hr)
        have hT't : T' t₀ = b := Function.update_self t₀ b st.T
        split_ifs with hcond
        · have hsing :
              (univ.filter fun t : Fin n ↦
                t.1 = m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) = {t₀} := by
            ext t
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro ⟨h1, _, _⟩; exact Fin.ext h1
            · rintro rfl; exact ⟨rfl, hcond.1, by rw [hresp, hT't]; exact hcond.2⟩
          rw [hsing, Finset.card_singleton]
        · have hemp :
              (univ.filter fun t : Fin n ↦
                t.1 = m ∧ P.speaker t = .alice ∧ aliceResponse P (x i) T' t ≠ T' t) = ∅ := by
            ext t
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨h1, h2, h3⟩
            have hteq : t = t₀ := Fin.ext h1
            subst hteq
            rw [hresp, hT't] at h3
            exact hcond ⟨h2, h3⟩
          rw [hemp, Finset.card_empty]
      rw [hleft, hright]
    cases hsp : P.speaker t₀
    · -- Alice speaks at round `t₀`.
      have hab_succ : aliceBefore P.speaker (m + 1) = aliceBefore P.speaker m + 1 := by
        rw [aliceBefore_succ P.speaker hm, hsp]; simp
      have hab_le : aliceBefore P.speaker (m + 1) ≤ A := aliceBefore_le P.speaker hm
      cases hst_mode : st.mode with
      | some j₀ =>
        rw [hst_mode] at hmode
        rcases hmode with ⟨hdj₀, i₀, hi₀_ne, hdi₀⟩
        let b := aliceResponse P (x j₀) st.T t₀
        let T' := Function.update st.T t₀ b
        let d' : Fin 3 → ℕ :=
          fun i ↦ st.d i + if aliceResponse P (x i) st.T t₀ ≠ b then 1 else 0
        refine ⟨⟨T', d', some j₀⟩,
          hbob_pres b (fun h ↦ by rw [hsp] at h; exact Party.noConfusion h), ?_, ?_⟩
        · intro i
          simpa only [d', T', hsp, true_and] using (hd_step b i).symm
        · dsimp only
          refine ⟨?_, i₀, hi₀_ne, ?_⟩
          · simp only [d', b, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
            exact hdj₀
          · have hinc : d' i₀ ≤ st.d i₀ + 1 := by
              dsimp only [d']; split_ifs <;> omega
            omega
      | none =>
        rw [hst_mode] at hmode
        rcases hmode with ⟨hsum, hcard1⟩
        let b := maj3 (aliceResponse P (x 0) st.T t₀) (aliceResponse P (x 1) st.T t₀)
          (aliceResponse P (x 2) st.T t₀)
        let T' := Function.update st.T t₀ b
        let d' : Fin 3 → ℕ :=
          fun i ↦ st.d i + if aliceResponse P (x i) st.T t₀ ≠ b then 1 else 0
        have hsum' : d' 0 + d' 1 + d' 2 ≤ aliceBefore P.speaker (m + 1) := by
          have hmaj := maj3_ne_count_le_one (aliceResponse P (x 0) st.T t₀)
            (aliceResponse P (x 1) st.T t₀) (aliceResponse P (x 2) st.T t₀)
          dsimp only [d', b] at hmaj ⊢
          omega
        by_cases hcard2 : #{i : Fin 3 | M ≤ d' i} ≤ 1
        · refine ⟨⟨T', d', none⟩,
            hbob_pres b (fun h ↦ by rw [hsp] at h; exact Party.noConfusion h),
            fun i ↦ by simpa only [d', T', hsp, true_and] using (hd_step b i).symm,
            ⟨hsum', hcard2⟩⟩
        · have hex_j : ∃ j₀ : Fin 3, M ≤ d' j₀ ∧ st.d j₀ < M := by
            by_contra hno
            push Not at hno
            have hsub : (univ.filter fun i : Fin 3 ↦ M ≤ d' i) ⊆
                (univ.filter fun i : Fin 3 ↦ M ≤ st.d i) := by
              intro i hi
              rw [Finset.mem_filter] at hi ⊢
              exact ⟨Finset.mem_univ _, hno i hi.2⟩
            have hle := Finset.card_le_card hsub
            omega
          obtain ⟨j₀, hj₀_ge, hj₀_lt⟩ := hex_j
          have hdj₀_eq : d' j₀ = M := by
            have hstep1 : d' j₀ ≤ st.d j₀ + 1 := by dsimp only [d']; split_ifs <;> omega
            omega
          have hex_k : ∃ k₀ : Fin 3, k₀ ≠ j₀ ∧ M ≤ d' k₀ := by
            have h1 : 1 < #{i : Fin 3 | M ≤ d' i} := by omega
            obtain ⟨a, ha, c, hc, hne⟩ := Finset.one_lt_card.mp h1
            rw [Finset.mem_filter] at ha hc
            by_cases haj : a = j₀
            · exact ⟨c, by subst haj; exact hne.symm, hc.2⟩
            · exact ⟨a, haj, ha.2⟩
          obtain ⟨k₀, hk₀_ne, hdk₀_ge⟩ := hex_k
          have hex_i : ∃ i₀ : Fin 3, i₀ ≠ j₀ ∧ i₀ ≠ k₀ := by
            fin_cases j₀ <;> fin_cases k₀ <;> decide
          obtain ⟨i₀, hi₀_j, hi₀_k⟩ := hex_i
          have hperm_sum : d' i₀ + d' j₀ + d' k₀ = d' 0 + d' 1 + d' 2 :=
            fin3_sum_perm d' hi₀_j hi₀_k hk₀_ne.symm
          have hdi₀ : d' i₀ + (A - aliceBefore P.speaker (m + 1)) ≤ M := by omega
          refine ⟨⟨T', d', some j₀⟩,
            hbob_pres b (fun h ↦ by rw [hsp] at h; exact Party.noConfusion h),
            fun i ↦ by simpa only [d', T', hsp, true_and] using (hd_step b i).symm,
            ⟨hdj₀_eq, i₀, hi₀_j, hdi₀⟩⟩
    · -- Bob speaks at round `t₀`: leave Bob's bit uncorrupted.
      have hab_succ : aliceBefore P.speaker (m + 1) = aliceBefore P.speaker m := by
        rw [aliceBefore_succ P.speaker hm, hsp]; simp
      let b := bobResponse P st.T t₀
      let T' := Function.update st.T t₀ b
      refine ⟨⟨T', st.d, st.mode⟩, hbob_pres b (fun _ ↦ rfl), ?_, ?_⟩
      · intro i
        simpa only [T', hsp, reduceCtorEq, false_and, ↓reduceIte, add_zero] using (hd_step b i).symm
      · rw [hab_succ]
        exact hmode

/-- Lemma `lem:13` (`arXiv:2305.04376`, main.tex:446): for any protocol consisting of `A` bits
from Alice and `B` bits from Bob, and for any three distinct inputs `x₁, x₂, x₃`, there exist
two distinct inputs `y₁, y₂ ∈ {x₁, x₂, x₃}` and a transcript `T` such that
`OnlineAdversary.ofTarget T` corrupts at most `A / 3 + 1` bits (and zero of Bob's bits) in
both cases. -/
theorem exists_attack_one_third {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    {x₁ x₂ x₃ : X} (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h13 : x₁ ≠ x₃) :
    ∃ y₁ y₂ : X, y₁ ≠ y₂ ∧ (y₁ = x₁ ∨ y₁ = x₂ ∨ y₁ = x₃) ∧ (y₂ = x₁ ∨ y₂ = x₂ ∨ y₂ = x₃) ∧
      ∃ T : Fin n → Bool,
        (corruptions P (OnlineAdversary.ofTarget T) y₁ : ℝ) ≤
          (1 / 3 : ℝ) * aliceCount P.speaker + 1 ∧
        (corruptions P (OnlineAdversary.ofTarget T) y₂ : ℝ) ≤
          (1 / 3 : ℝ) * aliceCount P.speaker + 1 := by
  let x : Fin 3 → X := ![x₁, x₂, x₃]
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [x] at hij
    · rfl
    · exact (h12 hij).elim
    · exact (h13 hij).elim
    · exact (h12 hij.symm).elim
    · rfl
    · exact (h23 hij).elim
    · exact (h13 hij.symm).elim
    · exact (h23 hij.symm).elim
    · rfl
  have hx_mem : ∀ i : Fin 3, x i = x₁ ∨ x i = x₂ ∨ x i = x₃ := by
    intro i; fin_cases i <;> simp [x]
  by_cases hA0 : aliceCount P.speaker = 0
  · refine ⟨x₁, x₂, h12, Or.inl rfl, Or.inr (Or.inl rfl), uncorruptedTranscript P x₁, ?_, ?_⟩
    · have hcor : corruptions P (OnlineAdversary.ofTarget (uncorruptedTranscript P x₁)) x₁ = 0 := by
        rw [corruptions_ofTarget_eq_add]
        have h1 : #{t : Fin n | P.speaker t = .alice ∧
            aliceResponse P x₁ (uncorruptedTranscript P x₁) t ≠
              uncorruptedTranscript P x₁ t} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨hsp, _⟩
          have hpos := aliceCount_pos_of_speaker hsp
          omega
        have h2 : #{t : Fin n | P.speaker t = .bob ∧
            bobResponse P (uncorruptedTranscript P x₁) t ≠ uncorruptedTranscript P x₁ t} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨hsp, hne⟩
          exact hne (bobResponse_uncorruptedTranscript P x₁ hsp)
        omega
      rw [hcor, Nat.cast_zero, hA0, Nat.cast_zero]
      norm_num
    · have hcor : corruptions P (OnlineAdversary.ofTarget (uncorruptedTranscript P x₁)) x₂ = 0 := by
        rw [corruptions_ofTarget_eq_add]
        have h1 : #{t : Fin n | P.speaker t = .alice ∧
            aliceResponse P x₂ (uncorruptedTranscript P x₁) t ≠
              uncorruptedTranscript P x₁ t} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨hsp, _⟩
          have hpos := aliceCount_pos_of_speaker hsp
          omega
        have h2 : #{t : Fin n | P.speaker t = .bob ∧
            bobResponse P (uncorruptedTranscript P x₁) t ≠ uncorruptedTranscript P x₁ t} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨hsp, hne⟩
          exact hne (bobResponse_uncorruptedTranscript P x₁ hsp)
        omega
      rw [hcor, Nat.cast_zero, hA0, Nat.cast_zero]
      norm_num
  · have hApos : 1 ≤ aliceCount P.speaker := by omega
    obtain ⟨st, hbob, hd, hmode⟩ := exists_attack1State P x hApos n le_rfl
    set A := aliceCount P.speaker
    set M := (A + 2) / 3
    have hM_le : (M : ℝ) ≤ (1 / 3 : ℝ) * A + 1 := by
      have hnat : 3 * M ≤ A + 2 := by dsimp only [M]; omega
      have hR : (3 : ℝ) * M ≤ (A : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have hcor_eq : ∀ i : Fin 3, corruptions P (OnlineAdversary.ofTarget st.T) (x i) = st.d i := by
      intro i
      rw [corruptions_ofTarget_eq_add]
      have hbob0 : #{t : Fin n | P.speaker t = .bob ∧ bobResponse P st.T t ≠ st.T t} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ⟨hsp, hne⟩
        exact hne (hbob t t.2 hsp)
      rw [hbob0, add_zero, hd i]
      congr 1; ext t
      simp
    have hex_pair : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ st.d i₁ ≤ M ∧ st.d i₂ ≤ M := by
      cases hst_mode : st.mode with
      | some j₀ =>
        rw [hst_mode] at hmode
        rcases hmode with ⟨hdj₀, i₀, hi₀_ne, hdi₀⟩
        rw [aliceBefore_eq_total] at hdi₀
        exact ⟨i₀, j₀, hi₀_ne, by omega, by omega⟩
      | none =>
        rw [hst_mode] at hmode
        rcases hmode with ⟨_, hcard1⟩
        have hlt_card : 2 ≤ #{i : Fin 3 | st.d i < M} := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
            (p := fun i : Fin 3 ↦ M ≤ st.d i)
          have hrew : (univ.filter fun i : Fin 3 ↦ ¬ M ≤ st.d i) =
              (univ.filter fun i : Fin 3 ↦ st.d i < M) := by
            ext i; simp only [mem_filter, mem_univ, true_and, not_le]
          rw [hrew, card_univ, Fintype.card_fin] at hsum
          omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < #{i : Fin 3 | st.d i < M})
        rw [Finset.mem_filter] at hi₁ hi₂
        exact ⟨i₁, i₂, hne, Nat.le_of_lt hi₁.2, Nat.le_of_lt hi₂.2⟩
    obtain ⟨i₁, i₂, hne, h1, h2⟩ := hex_pair
    refine ⟨x i₁, x i₂, fun heq ↦ hne (hx_inj heq), hx_mem i₁, hx_mem i₂, st.T, ?_, ?_⟩
    · rw [hcor_eq i₁]
      exact (Nat.cast_le.mpr h1).trans hM_le
    · rw [hcor_eq i₂]
      exact (Nat.cast_le.mpr h2).trans hM_le

/-- Lemma `lem:attack1` (`arXiv:2305.04376`, main.tex:475): for any `k ≥ 2` and any protocol
split at `n₁ ≤ n` into Alice-bit counts `A₁, A₂`, Attack 1 succeeds with corrupting at most
`A₁ / 3 + A₂ / 3 + 1` bits. -/
theorem attack1_succeeds {k n n₁ : ℕ} (hk : 2 ≤ k) (hsplit : n₁ ≤ n)
    (P : InteractiveProtocol (Fin k → Bool) n) :
    let A₁ := aliceCount (splitFirst P hsplit).speaker
    let A₂ := aliceCount (splitSecond P hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
    AttackSucceedsWithBits P ((1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂ + 1) := by
  intro A₁ A₂
  let x₁ : Fin k → Bool := fun _ ↦ false
  let x₂ : Fin k → Bool := fun i ↦ decide (i.1 = 0)
  let x₃ : Fin k → Bool := fun i ↦ decide (i.1 = 1)
  have h12 : x₁ ≠ x₂ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    simp [x₁, x₂] at this
  have h23 : x₂ ≠ x₃ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    simp [x₂, x₃] at this
  have h13 : x₁ ≠ x₃ := fun h ↦ by
    have := congrFun h ⟨1, by omega⟩
    simp [x₁, x₃] at this
  obtain ⟨y₁, y₂, hne, _, _, T, h1, h2⟩ := exists_attack_one_third P h12 h23 h13
  have hAtot : aliceCount P.speaker = A₁ + A₂ :=
    (aliceCount_split P hsplit (fun _ _ ↦ false) (fun _ ↦ false)).symm
  have hbound : (1 / 3 : ℝ) * aliceCount P.speaker + 1 =
      (1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂ + 1 := by
    rw [hAtot, Nat.cast_add]; ring
  rw [hbound] at h1 h2
  rw [attackSucceedsWithBits_iff]
  exact ⟨y₁, y₂, hne, OnlineAdversary.ofTarget T, OnlineAdversary.ofTarget T, h1, h2,
    bobView_ofTarget_eq_of_alice_eq P y₁ y₂ fun _ _ ↦ rfl⟩

end Papers.arxiv_2305_04376

end
