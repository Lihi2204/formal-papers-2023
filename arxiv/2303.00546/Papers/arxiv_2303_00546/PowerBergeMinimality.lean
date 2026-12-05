module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_00546.PowerCyclic

/-!
# Minimality of the Cyclic Berge-Hamiltonian Obstruction Witness

This module formalizes the minimality assertion in Section 4.1 (Note, lines 334–340) of
Cameron, Lakshmanan, and Ajith (`arXiv:2303.00546v1`), working inside
`namespace Papers.arxiv_2303_00546`: for every positive integer `n` with
`2 ≤ n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13` (`326918592000`), the power hypergraph
`Papers.arxiv_2303_00546.powerHypergraph (Multiplicative (ZMod n))` has strictly fewer hyperedges
than vertices (`size < n`), and consequently no finite cyclic group of order `< 326918592000` has a
Berge-Hamiltonian power hypergraph.

## Main declarations

- `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_lt_of_lt_witness`
- `Papers.arxiv_2303_00546.not_isBergeHamiltonian_powerHypergraph_of_card_lt`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 4.1, Note (lines 334–340):
    `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_lt_of_lt_witness`,
    `Papers.arxiv_2303_00546.not_isBergeHamiltonian_powerHypergraph_of_card_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

section BergeMinimality

private lemma prime_mem_seven_of_le_17 {p : ℕ} (hp : p.Prime) (hle : p ≤ 17) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
  have hdisj : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 := by
    omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · decide
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · decide

private lemma prod_threshold_bound {α : Type*} (M B : Finset α)
    (w : α → ℕ) (T : ℕ) (hwB : ∀ x ∈ B, w x ≤ T) (hw_out : ∀ x ∈ M, x ∉ B → T ≤ w x) :
    (∏ x ∈ B, w x) * T ^ M.card ≤ (∏ x ∈ M, w x) * T ^ B.card := by
  classical
  have hdisjM : Disjoint (M ∩ B) (M \ B) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunionM : (M ∩ B) ∪ (M \ B) = M := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hpartM : ∏ x ∈ M, w x = (∏ x ∈ M ∩ B, w x) * ∏ x ∈ M \ B, w x := by
    rw [← Finset.prod_union hdisjM, hunionM]
  have hdisjB : Disjoint (M ∩ B) (B \ M) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hunionB : (M ∩ B) ∪ (B \ M) = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hpartB : ∏ x ∈ B, w x = (∏ x ∈ M ∩ B, w x) * ∏ x ∈ B \ M, w x := by
    rw [← Finset.prod_union hdisjB, hunionB]
  have hcardM : M.card = (M ∩ B).card + (M \ B).card := by
    rw [← Finset.card_union_of_disjoint hdisjM, hunionM]
  have hcardB : B.card = (M ∩ B).card + (B \ M).card := by
    rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
  have hle1 : ∏ x ∈ B \ M, w x ≤ T ^ (B \ M).card := by
    calc ∏ x ∈ B \ M, w x ≤ ∏ _x ∈ B \ M, T := by
          gcongr with x hx
          exact hwB x (Finset.mem_sdiff.mp hx).1
      _ = T ^ (B \ M).card := by simp
  have hle2 : T ^ (M \ B).card ≤ ∏ x ∈ M \ B, w x := by
    calc T ^ (M \ B).card = ∏ _x ∈ M \ B, T := by simp
      _ ≤ ∏ x ∈ M \ B, w x := by
          gcongr with x hx
          exact hw_out x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  rw [hpartM, hpartB, hcardM, hcardB, pow_add, pow_add]
  have hmul : (∏ x ∈ B \ M, w x) * T ^ (M \ B).card ≤ T ^ (B \ M).card * ∏ x ∈ M \ B, w x :=
    Nat.mul_le_mul hle1 hle2
  calc (∏ x ∈ M ∩ B, w x) * (∏ x ∈ B \ M, w x) * (T ^ (M ∩ B).card * T ^ (M \ B).card)
      = (∏ x ∈ M ∩ B, w x) * T ^ (M ∩ B).card * ((∏ x ∈ B \ M, w x) * T ^ (M \ B).card) := by
          ring
    _ ≤ (∏ x ∈ M ∩ B, w x) * T ^ (M ∩ B).card * (T ^ (B \ M).card * ∏ x ∈ M \ B, w x) :=
          Nat.mul_le_mul_left _ hmul
    _ = (∏ x ∈ M ∩ B, w x) * (∏ x ∈ M \ B, w x) * (T ^ (M ∩ B).card * T ^ (B \ M).card) := by
          ring

private noncomputable def multisetPairsOfNat (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p ↦ (Finset.Icc 1 (n.factorization p)).image fun m ↦ (p, m)

private lemma mem_multisetPairsOfNat {n : ℕ} {x : ℕ × ℕ} :
    x ∈ multisetPairsOfNat n ↔ x.1 ∈ n.primeFactors ∧ 1 ≤ x.2 ∧ x.2 ≤ n.factorization x.1 := by
  simp only [multisetPairsOfNat, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨_, hp, _, hm, h⟩ ↦ h ▸ ⟨hp, hm⟩,
    fun ⟨hp, hm1, hm2⟩ ↦ ⟨x.1, hp, x.2, ⟨hm1, hm2⟩, rfl⟩⟩

private lemma pairwiseDisjoint_pairs (n : ℕ) :
    Set.PairwiseDisjoint (n.primeFactors : Set ℕ)
      (fun p ↦ (Finset.Icc 1 (n.factorization p)).image fun m ↦ (p, m)) := by
  intro _ _ _ _ hp
  rw [Function.onFun, Finset.disjoint_left]
  intro _ h1 h2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
  exact hp (congrArg Prod.fst h2').symm

private lemma card_multisetPairsOfNat (n : ℕ) :
    (multisetPairsOfNat n).card = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [multisetPairsOfNat, Finset.card_biUnion (pairwiseDisjoint_pairs n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Nat.card_Icc]
  simp

private lemma prod_fst_multisetPairsOfNat {n : ℕ} (hn : n ≠ 0) :
    ∏ x ∈ multisetPairsOfNat n, x.1 = n := by
  rw [multisetPairsOfNat, Finset.prod_biUnion (pairwiseDisjoint_pairs n)]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  simp [Finset.prod_const]

private lemma prod_snd_multisetPairsOfNat (n : ℕ) :
    ∏ x ∈ multisetPairsOfNat n, x.2 = ∏ p ∈ n.primeFactors, Nat.factorial (n.factorization p) := by
  rw [multisetPairsOfNat, Finset.prod_biUnion (pairwiseDisjoint_pairs n)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  have hIcc : Finset.Icc 1 (n.factorization p) = Finset.Ico 1 (n.factorization p + 1) := rfl
  rw [hIcc]
  exact Finset.prod_Ico_id_eq_factorial (n.factorization p)

private lemma card_multisetPairs_le_38 {n : ℕ} (hn_pos : 0 < n)
    (hn_lt : n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13) :
    (multisetPairsOfNat n).card ≤ 38 := by
  have h2pow : 2 ^ (multisetPairsOfNat n).card ≤ n := by
    calc 2 ^ (multisetPairsOfNat n).card = ∏ _x ∈ multisetPairsOfNat n, 2 := by simp
      _ ≤ ∏ x ∈ multisetPairsOfNat n, x.1 := by
            gcongr with x hx
            exact (Nat.prime_of_mem_primeFactors (mem_multisetPairsOfNat.mp hx).1).two_le
      _ = n := prod_fst_multisetPairsOfNat hn_pos.ne'
  have hlt39 : 2 ^ (multisetPairsOfNat n).card < 2 ^ 39 :=
    h2pow.trans_lt (hn_lt.trans (by norm_num))
  have hcard_lt : (multisetPairsOfNat n).card < 39 :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt39
  omega

private lemma prod_le_multinomial_check {n : ℕ} (hn : n ≠ 0) (u v : ℕ)
    (h : Nat.factorial (multisetPairsOfNat n).card ^ u * n ^ v <
      ∏ x ∈ multisetPairsOfNat n, x.2 ^ u * x.1 ^ (u + v)) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  have : NeZero n := ⟨hn⟩
  rw [powerHypergraph_zmod_size_eq_multinomial_factorization, Nat.multinomial]
  have hcard := card_multisetPairsOfNat n
  have hprod_w : ∏ x ∈ multisetPairsOfNat n, x.2 ^ u * x.1 ^ (u + v) =
      (∏ p ∈ n.primeFactors, Nat.factorial (n.factorization p)) ^ u * n ^ (u + v) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
      prod_snd_multisetPairsOfNat n, prod_fst_multisetPairsOfNat hn]
  rw [hcard, hprod_w] at h
  have hu_pos : 0 < u := by
    by_contra! hu0
    have hu0' : u = 0 := Nat.eq_zero_of_le_zero hu0
    subst hu0'
    simp only [pow_zero, one_mul, zero_add] at h
    exact lt_irrefl _ h
  let D := ∏ p ∈ n.primeFactors, Nat.factorial (n.factorization p)
  have hdiv_lt : (Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) / D) ^ u < n ^ u := by
    have hdvd : D ∣ Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) :=
      Nat.prod_factorial_dvd_factorial_sum _ _
    have hpow_div : D ^ u * (Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) / D) ^ u =
        Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) ^ u := by
      rw [← mul_pow, Nat.mul_div_cancel' hdvd]
    have hmul_lt : D ^ u * n ^ v *
        (Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) / D) ^ u <
        D ^ u * n ^ v * n ^ u := by
      calc D ^ u * n ^ v * (Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) / D) ^ u
          = Nat.factorial (∑ p ∈ n.primeFactors, n.factorization p) ^ u * n ^ v := by
              rw [mul_right_comm, hpow_div]
        _ < D ^ u * n ^ (u + v) := h
        _ = D ^ u * n ^ v * n ^ u := by rw [pow_add]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  exact (Nat.pow_lt_pow_iff_left hu_pos.ne').mp hdiv_lt

private lemma factorial_pow_le_endpoints (T B Kmin : ℕ) (hKmin : Kmin ≤ B) :
    ∀ k : ℕ, Kmin ≤ k → k ≤ B →
      Nat.factorial k * T ^ (B - k) ≤
        max (Nat.factorial Kmin * T ^ (B - Kmin)) (Nat.factorial B) := by
  intro k hk1 hk2
  by_cases hkT : k ≤ T
  · have hdown : ∀ m : ℕ, Kmin ≤ m → m ≤ T → m ≤ B →
        Nat.factorial m * T ^ (B - m) ≤ Nat.factorial Kmin * T ^ (B - Kmin) := by
      intro m hm1 hmT hmB
      induction m with
      | zero =>
        have h0 : Kmin = 0 := by omega
        subst h0
        exact le_rfl
      | succ m ih =>
        by_cases hmk : Kmin ≤ m
        · have hprev := ih hmk (by omega) (by omega)
          have hpow : T ^ (B - m) = T * T ^ (B - (m + 1)) := by
            conv_lhs => rw [show B - m = (B - (m + 1)) + 1 by omega, pow_succ']
          rw [Nat.factorial_succ]
          have hstep : (m + 1) * Nat.factorial m * T ^ (B - (m + 1)) ≤
              Nat.factorial m * T ^ (B - m) := by
            rw [hpow]
            calc (m + 1) * Nat.factorial m * T ^ (B - (m + 1))
                ≤ T * Nat.factorial m * T ^ (B - (m + 1)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmT)
              _ = Nat.factorial m * (T * T ^ (B - (m + 1))) := by ring
          exact hstep.trans hprev
        · have heq : m + 1 = Kmin := by omega
          rw [heq]
    exact (hdown k hk1 hkT hk2).trans (le_max_left _ _)
  · have hup : ∀ d : ℕ, k + d = B → T < k →
        Nat.factorial k * T ^ (B - k) ≤ Nat.factorial B := by
      intro d
      induction d generalizing k with
      | zero =>
        intro hkd _
        simp only [add_zero] at hkd
        subst hkd
        simp
      | succ d ih =>
        intro hkd _
        have hprev := ih (k + 1) (by omega) (by omega) (by omega) (by omega)
        have hpow : T ^ (B - k) = T * T ^ (B - (k + 1)) := by
          conv_lhs => rw [show B - k = (B - (k + 1)) + 1 by omega, pow_succ']
        have hstep : Nat.factorial k * T ^ (B - k) ≤
            Nat.factorial (k + 1) * T ^ (B - (k + 1)) := by
          rw [hpow, Nat.factorial_succ]
          calc Nat.factorial k * (T * T ^ (B - (k + 1)))
              = T * Nat.factorial k * T ^ (B - (k + 1)) := by ring
            _ ≤ (k + 1) * Nat.factorial k * T ^ (B - (k + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        exact hstep.trans (hprev (by omega))
    exact (hup (B - k) (Nat.add_sub_of_le hk2) (by omega)).trans (le_max_right _ _)

private lemma small_K_list_window {n : ℕ} (hn_pos : 0 < n) (T Kmin : ℕ) (L : List (ℕ × ℕ))
    (hnodup : L.Nodup) (hTpos : 0 < T) (hT17 : T ≤ 17)
    (hKmin : Kmin ≤ (multisetPairsOfNat n).card) (hKL : (multisetPairsOfNat n).card ≤ L.length)
    (hB_le : ∀ x ∈ L, x.2 * x.1 ≤ T)
    (hB_cov : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), ∀ m ∈ List.range (T + 1),
      1 ≤ m → m * p ≤ T → (p, m) ∈ L)
    (h1 : Nat.factorial Kmin * T ^ (L.length - Kmin) < (L.map (fun x ↦ x.2 * x.1)).prod)
    (h2 : Nat.factorial L.length < (L.map (fun x ↦ x.2 * x.1)).prod) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  let w : ℕ × ℕ → ℕ := fun x ↦ x.2 * x.1
  have hprod_eq : ∏ x ∈ L.toFinset, w x = (L.map w).prod := List.prod_toFinset w hnodup
  have hcard_eq : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
  have hwB : ∀ x ∈ L.toFinset, w x ≤ T := fun x hx ↦ hB_le x (List.mem_toFinset.mp hx)
  have hw_out : ∀ x ∈ multisetPairsOfNat n, x ∉ L.toFinset → T ≤ w x := by
    intro x hx hxL
    obtain ⟨hp_mem, hm1, -⟩ := mem_multisetPairsOfNat.mp hx
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    by_contra! hlt
    have hp_le : x.1 ≤ 17 := (Nat.le_mul_of_pos_left x.1 hm1).trans (hlt.le.trans hT17)
    have hm_le : x.2 ≤ T := (Nat.le_mul_of_pos_right x.2 hp.pos).trans hlt.le
    have hp7 := prime_mem_seven_of_le_17 hp hp_le
    have hm_range : x.2 ∈ List.range (T + 1) := List.mem_range.mpr (by omega)
    exact hxL (List.mem_toFinset.mpr (hB_cov x.1 hp7 x.2 hm_range hm1 hlt.le))
  have hthresh := prod_threshold_bound (multisetPairsOfNat n) L.toFinset w T hwB hw_out
  rw [hprod_eq, hcard_eq] at hthresh
  have hmax : Nat.factorial (multisetPairsOfNat n).card *
      T ^ (L.length - (multisetPairsOfNat n).card) < (L.map w).prod :=
    lt_of_le_of_lt (factorial_pow_le_endpoints T L.length Kmin (hKmin.trans hKL)
      (multisetPairsOfNat n).card hKmin hKL) (max_lt h1 h2)
  have h1' : Nat.factorial (multisetPairsOfNat n).card *
      T ^ (L.length - (multisetPairsOfNat n).card) * T ^ (multisetPairsOfNat n).card <
      (L.map w).prod * T ^ (multisetPairsOfNat n).card :=
    Nat.mul_lt_mul_of_pos_right hmax (pow_pos hTpos _)
  have hpow : T ^ (L.length - (multisetPairsOfNat n).card) * T ^ (multisetPairsOfNat n).card =
      T ^ L.length := by
    rw [← pow_add, Nat.sub_add_cancel hKL]
  have hmul : Nat.factorial (multisetPairsOfNat n).card * T ^ L.length <
      (∏ x ∈ multisetPairsOfNat n, w x) * T ^ L.length := by
    calc Nat.factorial (multisetPairsOfNat n).card * T ^ L.length
        = Nat.factorial (multisetPairsOfNat n).card *
            (T ^ (L.length - (multisetPairsOfNat n).card) * T ^ (multisetPairsOfNat n).card) := by
            rw [hpow]
      _ = Nat.factorial (multisetPairsOfNat n).card *
            T ^ (L.length - (multisetPairsOfNat n).card) * T ^ (multisetPairsOfNat n).card := by
            ring
      _ < (L.map w).prod * T ^ (multisetPairsOfNat n).card := h1'
      _ ≤ (∏ x ∈ multisetPairsOfNat n, w x) * T ^ L.length := hthresh
  exact prod_le_multinomial_check hn_pos.ne' 1 0
    (by simpa [w] using Nat.lt_of_mul_lt_mul_right hmul)

private lemma small_K_regime {n : ℕ} (hn_pos : 0 < n)
    (hK1 : 1 ≤ (multisetPairsOfNat n).card) (hK21 : (multisetPairsOfNat n).card ≤ 21) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  let K := (multisetPairsOfNat n).card
  by_cases h13 : 13 ≤ K
  · let L : List (ℕ × ℕ) :=
      [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
       (3, 1), (3, 2), (3, 3), (3, 4), (3, 5),
       (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (13, 1), (17, 1)]
    refine small_K_list_window hn_pos 17 13 L (by decide) (by decide) (by decide) h13
      (by simpa [L] using hK21) (by decide) (by decide) ?_ ?_ <;> norm_num [L, Nat.factorial]
  · by_cases h8 : 8 ≤ K
    · let L : List (ℕ × ℕ) :=
        [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
         (3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (7, 1), (7, 2), (11, 1), (13, 1)]
      refine small_K_list_window hn_pos 14 8 L (by decide) (by decide) (by decide) h8
        (by simpa [L] using (by omega : K ≤ 17)) (by decide) (by decide) ?_ ?_ <;>
        norm_num [L, Nat.factorial]
    · by_cases h5 : 5 ≤ K
      · let L : List (ℕ × ℕ) :=
          [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)]
        refine small_K_list_window hn_pos 10 5 L (by decide) (by decide) (by decide) h5
          (by simpa [L] using (by omega : K ≤ 11)) (by decide) (by decide) ?_ ?_ <;>
          norm_num [L, Nat.factorial]
      · by_cases h2 : 2 ≤ K
        · let L : List (ℕ × ℕ) := [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)]
          refine small_K_list_window hn_pos 6 2 L (by decide) (by decide) (by decide) h2
            (by simpa [L] using (by omega : K ≤ 6)) (by decide) (by decide) ?_ ?_ <;>
            norm_num [L, Nat.factorial]
        · let L : List (ℕ × ℕ) := [(2, 1), (3, 1)]
          refine small_K_list_window hn_pos 3 1 L (by decide) (by decide) (by decide) hK1
            (by simpa [L] using (by omega : K ≤ 2)) (by decide) (by decide) ?_ ?_ <;>
            norm_num [L, Nat.factorial]

private lemma large_K_base_num :
    Nat.factorial 24 ^ 2 * 326918592000 ≤
      134482541938899306814867548873720140641861632000000000000000 := by
  norm_num [Nat.factorial]

private lemma large_K_37_num :
    Nat.factorial 37 ^ 2 * 326918592000 ≤
      134482541938899306814867548873720140641861632000000000000000 * 1335 ^ 13 := by
  norm_num [Nat.factorial]

private lemma large_K_38_num :
    Nat.factorial 38 ^ 2 * 326918592000 ≤
      134482541938899306814867548873720140641861632000000000000000 * 1335 ^ 14 := by
  norm_num [Nat.factorial]

private lemma large_K_regime {n : ℕ} (hn_pos : 0 < n)
    (hn_lt : n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13)
    (hK24 : 24 ≤ (multisetPairsOfNat n).card)
    (hK38 : (multisetPairsOfNat n).card ≤ 38) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  let L : List (ℕ × ℕ) :=
    [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10),
     (2, 11), (2, 12), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7),
     (5, 1), (5, 2), (5, 3), (7, 1), (11, 1)]
  have hnodup : L.Nodup := by decide
  have hLlen : L.length = 24 := by decide
  let w : ℕ × ℕ → ℕ := fun x ↦ x.2 ^ 2 * x.1 ^ 3
  have hwL : ∀ x ∈ L, w x ≤ 1335 := by decide
  have hL_cov : ∀ p ∈ ([2, 3, 5, 7, 11] : List ℕ), ∀ m ∈ List.range 13,
      1 ≤ m → m ^ 2 * p ^ 3 ≤ 1335 → (p, m) ∈ L := by
    decide
  have hw_out : ∀ x ∈ multisetPairsOfNat n, x ∉ L.toFinset → 1335 ≤ w x := by
    intro x hx hxL
    obtain ⟨hp_mem, hm1, -⟩ := mem_multisetPairsOfNat.mp hx
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    by_contra! hlt
    have hp11 : x.1 ≤ 11 := by
      by_contra! hp12
      have h12 : 12 ^ 3 ≤ x.1 ^ 3 := Nat.pow_le_pow_left hp12 3
      have h13 : 1 ^ 2 * x.1 ^ 3 ≤ w x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm1 2)
      omega
    have hm12 : x.2 ≤ 12 := by
      have h2_3 : 8 ≤ x.1 ^ 3 := Nat.pow_le_pow_left hp.two_le 3
      have hm2 : x.2 ^ 2 * 8 ≤ w x := Nat.mul_le_mul_left _ h2_3
      by_contra! hm13
      have h13 : 13 ^ 2 * 8 ≤ x.2 ^ 2 * 8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm13 2)
      omega
    have hp5 : x.1 ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
      have hp17 := prime_mem_seven_of_le_17 hp (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp17
      rcases hp17 with h | h | h | h | h | h | h
      · exact by simp [h]
      · exact by simp [h]
      · exact by simp [h]
      · exact by simp [h]
      · exact by simp [h]
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    exact hxL (List.mem_toFinset.mpr (hL_cov x.1 hp5 x.2 (List.mem_range.mpr (by omega)) hm1
      hlt.le))
  have hthresh := prod_threshold_bound (multisetPairsOfNat n) L.toFinset w 1335
    (fun x hx ↦ hwL x (List.mem_toFinset.mp hx)) hw_out
  rw [List.prod_toFinset w hnodup, List.toFinset_card_of_nodup hnodup, hLlen] at hthresh
  have hprodL : (L.map w).prod =
      134482541938899306814867548873720140641861632000000000000000 := by
    norm_num [L, w]
  let K := (multisetPairsOfNat n).card
  have hK_ineq : Nat.factorial K ^ 2 * 326918592000 ≤ (L.map w).prod * 1335 ^ (K - 24) := by
    have hstep : ∀ k : ℕ, 24 ≤ k → k ≤ 36 →
        Nat.factorial k ^ 2 * 326918592000 ≤ (L.map w).prod * 1335 ^ (k - 24) := by
      intro k hk1 hk2
      have hsub24 : ∀ d : ℕ, 24 + d ≤ 36 →
          Nat.factorial (24 + d) ^ 2 * 326918592000 ≤ (L.map w).prod * 1335 ^ d := by
        intro d hd
        induction d with
        | zero =>
          simp only [add_zero, pow_zero, mul_one]
          rw [hprodL]
          exact large_K_base_num
        | succ d ih =>
          have hprev := ih (by omega)
          have hsq : (24 + d + 1) ^ 2 ≤ 1335 := by nlinarith
          rw [show 24 + (d + 1) = (24 + d) + 1 by omega, Nat.factorial_succ, mul_pow, pow_succ]
          calc (24 + d + 1) ^ 2 * Nat.factorial (24 + d) ^ 2 * 326918592000
              = (24 + d + 1) ^ 2 * (Nat.factorial (24 + d) ^ 2 * 326918592000) := by ring
            _ ≤ 1335 * ((L.map w).prod * 1335 ^ d) := Nat.mul_le_mul hsq hprev
            _ = (L.map w).prod * (1335 ^ d * 1335) := by ring
      have hk_eq := hsub24 (k - 24) (by omega)
      rwa [Nat.add_sub_cancel' hk1] at hk_eq
    by_cases h36 : K ≤ 36
    · exact hstep K hK24 h36
    · rcases (by omega : K = 37 ∨ K = 38) with hK37 | hK38'
      · rw [hK37, hprodL]; exact large_K_37_num
      · rw [hK38', hprodL]; exact large_K_38_num
  have hn_lt' : n < 326918592000 := lt_of_lt_of_eq hn_lt (by norm_num)
  have hlt1 : Nat.factorial K ^ 2 * n < (L.map w).prod * 1335 ^ (K - 24) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn_lt' (pow_pos (Nat.factorial_pos K) 2)) hK_ineq
  have hmul : Nat.factorial K ^ 2 * n * 1335 ^ 24 <
      (∏ x ∈ multisetPairsOfNat n, w x) * 1335 ^ 24 := by
    have hpow : 1335 ^ (K - 24) * 1335 ^ 24 = 1335 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hK24]
    calc Nat.factorial K ^ 2 * n * 1335 ^ 24
        < (L.map w).prod * 1335 ^ (K - 24) * 1335 ^ 24 :=
          Nat.mul_lt_mul_of_pos_right hlt1 (by decide)
      _ = (L.map w).prod * 1335 ^ K := by rw [mul_assoc, hpow]
      _ ≤ (∏ x ∈ multisetPairsOfNat n, w x) * 1335 ^ 24 := hthresh
  exact prod_le_multinomial_check hn_pos.ne' 2 1
    (by simpa [w, pow_one] using Nat.lt_of_mul_lt_mul_right hmul)

private lemma factorial_pow_step_bound (a u p M : ℕ) (ha : a ≤ u) (hup : u * p ≤ M) :
    Nat.factorial u * p ^ u ≤ Nat.factorial a * p ^ a * M ^ (u - a) := by
  induction u with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ u ih =>
    rcases eq_or_lt_of_le ha with rfl | halt
    · simp
    · have hau : a ≤ u := by omega
      have hprev := ih hau ((Nat.mul_le_mul_right p (Nat.le_succ u)).trans hup)
      have hpow : M ^ (u + 1 - a) = M * M ^ (u - a) := by
        rw [show u + 1 - a = (u - a) + 1 by omega, pow_succ']
      rw [Nat.factorial_succ, pow_succ', hpow]
      calc (u + 1) * Nat.factorial u * (p * p ^ u)
          = (u + 1) * p * (Nat.factorial u * p ^ u) := by ring
        _ ≤ M * (Nat.factorial a * p ^ a * M ^ (u - a)) := Nat.mul_le_mul hup hprev
        _ = Nat.factorial a * p ^ a * (M * M ^ (u - a)) := by ring

private lemma prod_factor_six_eq {n : ℕ} (hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11, 13})
    (f : ℕ → ℕ) (hf : ∀ p, p ∉ n.primeFactors → f p = 1) :
    ∏ p ∈ n.primeFactors, f p = f 2 * f 3 * f 5 * f 7 * f 11 * f 13 := by
  have heq : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), f p :=
    Finset.prod_subset hsub (fun p _ hp ↦ hf p hp)
  rw [heq, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma sum_factor_six_eq {n : ℕ} (hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11, 13})
    (f : ℕ → ℕ) (hf : ∀ p, p ∉ n.primeFactors → f p = 0) :
    ∑ p ∈ n.primeFactors, f p = f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have heq : ∑ p ∈ n.primeFactors, f p = ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), f p :=
    Finset.sum_subset hsub (fun p _ hp ↦ hf p hp)
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma mid_K_a0_10_num :
    Nat.factorial 22 * 18 <
      (Nat.factorial 10 * 2 ^ 10) * (Nat.factorial 6 * 3 ^ 6 * (Nat.factorial 3 * 5 ^ 3) *
      (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1) *
      (Nat.factorial 1 * 13 ^ 1)) := by
  norm_num [Nat.factorial]

private lemma mid_K_a0_11_k23_num :
    Nat.factorial 23 * 15 <
      (Nat.factorial 11 * 2 ^ 11) * (Nat.factorial 6 * 3 ^ 6) *
      (Nat.factorial 3 * 5 ^ 3 * (Nat.factorial 2 * 7 ^ 2) *
      (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1)) := by
  norm_num [Nat.factorial]

private lemma mid_K_a0_11_k22_num :
    Nat.factorial 22 * 18 ^ 2 <
      (Nat.factorial 11 * 2 ^ 11) * (Nat.factorial 6 * 3 ^ 6 * (Nat.factorial 3 * 5 ^ 3) *
      (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1) *
      (Nat.factorial 1 * 13 ^ 1)) := by
  norm_num [Nat.factorial]

private lemma mid_K_out_22_num :
    Nat.factorial 22 ^ 4 * 326918592000 ≤
      583443 * (3135283200 ^ 4 * 25147584000 ^ 5) := by
  norm_num [Nat.factorial]

private lemma mid_K_out_23_num :
    Nat.factorial 23 ^ 4 * 326918592000 ≤
      583443 * (3135283200 ^ 4 * 25147584000 ^ 5 * 314928) := by
  norm_num [Nat.factorial]

private lemma mid_K_tail18_bound (a1 a2 a3 a4 a5 : ℕ)
    (ha1 : a1 ≤ 6) (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 2) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) :
    Nat.factorial 6 * 3 ^ 6 * (Nat.factorial 3 * 5 ^ 3) *
      (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1) ≤
      (Nat.factorial a1 * 3 ^ a1) * (Nat.factorial a2 * 5 ^ a2) *
        (Nat.factorial a3 * 7 ^ a3) * (Nat.factorial a4 * 11 ^ a4) *
        (Nat.factorial a5 * 13 ^ a5) *
        18 ^ ((6 - a1) + (3 - a2) + (2 - a3) + (1 - a4) + (1 - a5)) := by
  have s1 := factorial_pow_step_bound a1 6 3 18 ha1 (by decide)
  have s2 := factorial_pow_step_bound a2 3 5 18 ha2 (by decide)
  have s3 := factorial_pow_step_bound a3 2 7 18 ha3 (by decide)
  have s4 := factorial_pow_step_bound a4 1 11 18 ha4 (by decide)
  have s5 := factorial_pow_step_bound a5 1 13 18 ha5 (by decide)
  let t1 := Nat.factorial a1 * 3 ^ a1
  let t2 := Nat.factorial a2 * 5 ^ a2
  let t3 := Nat.factorial a3 * 7 ^ a3
  let t4 := Nat.factorial a4 * 11 ^ a4
  let t5 := Nat.factorial a5 * 13 ^ a5
  have h12 : (Nat.factorial 6 * 3 ^ 6) * (Nat.factorial 3 * 5 ^ 3) ≤
      (t1 * t2) * 18 ^ ((6 - a1) + (3 - a2)) := by
    calc (Nat.factorial 6 * 3 ^ 6) * (Nat.factorial 3 * 5 ^ 3)
        ≤ (t1 * 18 ^ (6 - a1)) * (t2 * 18 ^ (3 - a2)) := Nat.mul_le_mul s1 s2
      _ = (t1 * t2) * (18 ^ (6 - a1) * 18 ^ (3 - a2)) := by ring
      _ = _ := by rw [← pow_add]
  have h34 : (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1) ≤
      (t3 * t4) * 18 ^ ((2 - a3) + (1 - a4)) := by
    calc (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1)
        ≤ (t3 * 18 ^ (2 - a3)) * (t4 * 18 ^ (1 - a4)) := Nat.mul_le_mul s3 s4
      _ = (t3 * t4) * (18 ^ (2 - a3) * 18 ^ (1 - a4)) := by ring
      _ = _ := by rw [← pow_add]
  have h14 := Nat.mul_le_mul h12 h34
  have h15 := Nat.mul_le_mul h14 s5
  have hpow : 18 ^ ((6 - a1) + (3 - a2)) * 18 ^ ((2 - a3) + (1 - a4)) * 18 ^ (1 - a5) =
      18 ^ ((6 - a1) + (3 - a2) + (2 - a3) + (1 - a4) + (1 - a5)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc Nat.factorial 6 * 3 ^ 6 * (Nat.factorial 3 * 5 ^ 3) *
        (Nat.factorial 2 * 7 ^ 2) * (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1)
      = (Nat.factorial 6 * 3 ^ 6 * (Nat.factorial 3 * 5 ^ 3)) *
          (Nat.factorial 2 * 7 ^ 2 * (Nat.factorial 1 * 11 ^ 1)) * (Nat.factorial 1 * 13 ^ 1) := by
          ring
    _ ≤ ((t1 * t2) * 18 ^ ((6 - a1) + (3 - a2))) *
          ((t3 * t4) * 18 ^ ((2 - a3) + (1 - a4))) * (t5 * 18 ^ (1 - a5)) := h15
    _ = (t1 * t2 * t3 * t4 * t5) *
          (18 ^ ((6 - a1) + (3 - a2)) * 18 ^ ((2 - a3) + (1 - a4)) * 18 ^ (1 - a5)) := by ring
    _ = _ := by rw [hpow]

private lemma mid_K_tail15_bound (a2 a3 a4 a5 : ℕ)
    (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 2) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) :
    Nat.factorial 3 * 5 ^ 3 * (Nat.factorial 2 * 7 ^ 2) *
      (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1) ≤
      (Nat.factorial a2 * 5 ^ a2) * (Nat.factorial a3 * 7 ^ a3) *
        (Nat.factorial a4 * 11 ^ a4) * (Nat.factorial a5 * 13 ^ a5) *
        15 ^ ((3 - a2) + (2 - a3) + (1 - a4) + (1 - a5)) := by
  have s2 := factorial_pow_step_bound a2 3 5 15 ha2 (by decide)
  have s3 := factorial_pow_step_bound a3 2 7 15 ha3 (by decide)
  have s4 := factorial_pow_step_bound a4 1 11 15 ha4 (by decide)
  have s5 := factorial_pow_step_bound a5 1 13 15 ha5 (by decide)
  let t2 := Nat.factorial a2 * 5 ^ a2
  let t3 := Nat.factorial a3 * 7 ^ a3
  let t4 := Nat.factorial a4 * 11 ^ a4
  let t5 := Nat.factorial a5 * 13 ^ a5
  have h23 : (Nat.factorial 3 * 5 ^ 3) * (Nat.factorial 2 * 7 ^ 2) ≤
      (t2 * t3) * 15 ^ ((3 - a2) + (2 - a3)) := by
    calc (Nat.factorial 3 * 5 ^ 3) * (Nat.factorial 2 * 7 ^ 2)
        ≤ (t2 * 15 ^ (3 - a2)) * (t3 * 15 ^ (2 - a3)) := Nat.mul_le_mul s2 s3
      _ = (t2 * t3) * (15 ^ (3 - a2) * 15 ^ (2 - a3)) := by ring
      _ = _ := by rw [← pow_add]
  have h45 : (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1) ≤
      (t4 * t5) * 15 ^ ((1 - a4) + (1 - a5)) := by
    calc (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1)
        ≤ (t4 * 15 ^ (1 - a4)) * (t5 * 15 ^ (1 - a5)) := Nat.mul_le_mul s4 s5
      _ = (t4 * t5) * (15 ^ (1 - a4) * 15 ^ (1 - a5)) := by ring
      _ = _ := by rw [← pow_add]
  have hpow : 15 ^ ((3 - a2) + (2 - a3)) * 15 ^ ((1 - a4) + (1 - a5)) =
      15 ^ ((3 - a2) + (2 - a3) + (1 - a4) + (1 - a5)) := by
    rw [← pow_add]
    congr 1
    omega
  calc Nat.factorial 3 * 5 ^ 3 * (Nat.factorial 2 * 7 ^ 2) *
        (Nat.factorial 1 * 11 ^ 1) * (Nat.factorial 1 * 13 ^ 1)
      = (Nat.factorial 3 * 5 ^ 3 * (Nat.factorial 2 * 7 ^ 2)) *
          (Nat.factorial 1 * 11 ^ 1 * (Nat.factorial 1 * 13 ^ 1)) := by ring
    _ ≤ ((t2 * t3) * 15 ^ ((3 - a2) + (2 - a3))) * ((t4 * t5) * 15 ^ ((1 - a4) + (1 - a5))) :=
        Nat.mul_le_mul h23 h45
    _ = (t2 * t3 * t4 * t5) * (15 ^ ((3 - a2) + (2 - a3)) * 15 ^ ((1 - a4) + (1 - a5))) := by ring
    _ = _ := by rw [hpow]

private lemma mid_K_sub_regime {n : ℕ} (hn_lt' : n < 326918592000)
    (a0 a1 a2 a3 a4 a5 : ℕ)
    (ha0 : a0 ≤ 11) (ha1 : a1 ≤ 6) (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 2) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1)
    (hn_eq : n = 2 ^ a0 * 3 ^ a1 * 5 ^ a2 * 7 ^ a3 * 11 ^ a4 * 13 ^ a5)
    (hsum_eq : a0 + a1 + a2 + a3 + a4 + a5 = 22 ∨ a0 + a1 + a2 + a3 + a4 + a5 = 23)
    (hsz_bound : (powerHypergraph (Multiplicative (ZMod n))).size ≤
      Nat.factorial (a0 + a1 + a2 + a3 + a4 + a5) /
        (Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
         Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5)) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  have htail_step := mid_K_tail18_bound a1 a2 a3 a4 a5 ha1 ha2 ha3 ha4 ha5
  have ha0_ge10 : 10 ≤ a0 := by
    by_contra! ha0_le9
    have h9 : a0 = 9 ∧ a1 = 6 ∧ a2 = 3 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1 := by omega
    rcases h9 with ⟨h0, h1, h2, h3, h4, h5⟩
    rw [h0, h1, h2, h3, h4, h5] at hn_eq
    norm_num at hn_eq
    omega
  have hdenom_pos : 0 < Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
      Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5 := by positivity
  have hfin_lt : Nat.factorial (a0 + a1 + a2 + a3 + a4 + a5) <
      n * (Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
        Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5) := by
    rw [hn_eq]
    have hprod_eq : (2 ^ a0 * 3 ^ a1 * 5 ^ a2 * 7 ^ a3 * 11 ^ a4 * 13 ^ a5) *
        (Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
         Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5) =
        (Nat.factorial a0 * 2 ^ a0) * ((Nat.factorial a1 * 3 ^ a1) *
        (Nat.factorial a2 * 5 ^ a2) * (Nat.factorial a3 * 7 ^ a3) *
        (Nat.factorial a4 * 11 ^ a4) * (Nat.factorial a5 * 13 ^ a5)) := by ring
    rw [hprod_eq]
    rcases (by omega : a0 = 10 ∨ a0 = 11) with ha0_10 | ha0_11
    · by_cases hsum23 : a0 + a1 + a2 + a3 + a4 + a5 = 23
      · have hfull : a1 = 6 ∧ a2 = 3 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1 := by omega
        rcases hfull with ⟨h1, h2, h3, h4, h5⟩
        rw [ha0_10, h1, h2, h3, h4, h5] at hn_eq
        norm_num at hn_eq
        omega
      · have hsum22 : a0 + a1 + a2 + a3 + a4 + a5 = 22 := by omega
        have hdef1 : (6 - a1) + (3 - a2) + (2 - a3) + (1 - a4) + (1 - a5) = 1 := by omega
        rw [hsum22, ha0_10]
        rw [hdef1, pow_one] at htail_step
        have hmul : Nat.factorial 22 * 18 <
            (Nat.factorial 10 * 2 ^ 10) *
            ((Nat.factorial a1 * 3 ^ a1) * (Nat.factorial a2 * 5 ^ a2) *
             (Nat.factorial a3 * 7 ^ a3) * (Nat.factorial a4 * 11 ^ a4) *
             (Nat.factorial a5 * 13 ^ a5) * 18) :=
          lt_of_lt_of_le mid_K_a0_10_num (Nat.mul_le_mul_left _ htail_step)
        rw [← mul_assoc] at hmul
        exact Nat.lt_of_mul_lt_mul_right hmul
    · by_cases hsum23 : a0 + a1 + a2 + a3 + a4 + a5 = 23
      · by_cases ha1_6 : a1 = 6
        · have htail_15 := mid_K_tail15_bound a2 a3 a4 a5 ha2 ha3 ha4 ha5
          have hdef1 : (3 - a2) + (2 - a3) + (1 - a4) + (1 - a5) = 1 := by omega
          rw [hsum23, ha0_11, ha1_6]
          rw [hdef1, pow_one] at htail_15
          have hmul : Nat.factorial 23 * 15 <
              (Nat.factorial 11 * 2 ^ 11) * (Nat.factorial 6 * 3 ^ 6) *
              ((Nat.factorial a2 * 5 ^ a2) * (Nat.factorial a3 * 7 ^ a3) *
               (Nat.factorial a4 * 11 ^ a4) * (Nat.factorial a5 * 13 ^ a5) * 15) :=
            lt_of_lt_of_le mid_K_a0_11_k23_num (Nat.mul_le_mul_left _ htail_15)
          have hmul' : Nat.factorial 23 * 15 <
              ((Nat.factorial 11 * 2 ^ 11) * ((Nat.factorial 6 * 3 ^ 6) *
              (Nat.factorial a2 * 5 ^ a2) * (Nat.factorial a3 * 7 ^ a3) *
              (Nat.factorial a4 * 11 ^ a4) * (Nat.factorial a5 * 13 ^ a5))) * 15 := by
            calc Nat.factorial 23 * 15
                < (Nat.factorial 11 * 2 ^ 11) * (Nat.factorial 6 * 3 ^ 6) *
                  ((Nat.factorial a2 * 5 ^ a2) * (Nat.factorial a3 * 7 ^ a3) *
                   (Nat.factorial a4 * 11 ^ a4) * (Nat.factorial a5 * 13 ^ a5) * 15) := hmul
              _ = _ := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul'
        · have ha1_5 : a1 = 5 ∧ a2 = 3 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1 := by omega
          rcases ha1_5 with ⟨h1, h2, h3, h4, h5⟩
          rw [ha0_11, h1, h2, h3, h4, h5] at hn_eq
          norm_num at hn_eq
          omega
      · have hsum22 : a0 + a1 + a2 + a3 + a4 + a5 = 22 := by omega
        have hdef2 : (6 - a1) + (3 - a2) + (2 - a3) + (1 - a4) + (1 - a5) = 2 := by omega
        rw [hsum22, ha0_11]
        rw [hdef2] at htail_step
        have hmul : Nat.factorial 22 * 18 ^ 2 <
            (Nat.factorial 11 * 2 ^ 11) *
            ((Nat.factorial a1 * 3 ^ a1) * (Nat.factorial a2 * 5 ^ a2) *
             (Nat.factorial a3 * 7 ^ a3) * (Nat.factorial a4 * 11 ^ a4) *
             (Nat.factorial a5 * 13 ^ a5) * 18 ^ 2) :=
          lt_of_lt_of_le mid_K_a0_11_k22_num (Nat.mul_le_mul_left _ htail_step)
        rw [← mul_assoc] at hmul
        exact Nat.lt_of_mul_lt_mul_right hmul
  exact lt_of_le_of_lt hsz_bound ((Nat.div_lt_iff_lt_mul hdenom_pos).mpr hfin_lt)

private lemma mid_K_regime {n : ℕ} (hn_pos : 0 < n)
    (hn_lt : n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13)
    (hK : (multisetPairsOfNat n).card = 22 ∨ (multisetPairsOfNat n).card = 23) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  let L24 : List (ℕ × ℕ) :=
    [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11),
     (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
     (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (13, 1)]
  let w : ℕ × ℕ → ℕ := fun x ↦ x.2 ^ 4 * x.1 ^ 5
  have hn_lt' : n < 326918592000 := lt_of_lt_of_eq hn_lt (by norm_num)
  by_cases hsub : multisetPairsOfNat n ⊆ L24.toFinset
  · let a0 := n.factorization 2
    let a1 := n.factorization 3
    let a2 := n.factorization 5
    let a3 := n.factorization 7
    let a4 := n.factorization 11
    let a5 := n.factorization 13
    have hpf_sub : n.primeFactors ⊆ {2, 3, 5, 7, 11, 13} := by
      intro p hp
      have hpos : 0 < n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn_pos.ne'
          (Nat.dvd_of_mem_primeFactors hp)
      have hmem : (p, 1) ∈ L24 := List.mem_toFinset.mp
        (hsub (mem_multisetPairsOfNat.mpr ⟨hp, le_rfl, hpos⟩))
      have hcov : ∀ x ∈ L24, x.1 ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
      exact hcov (p, 1) hmem
    have ha0 : a0 ≤ 11 := by
      by_contra! h12
      have hmem : (2, 12) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
          (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h12⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have ha1 : a1 ≤ 6 := by
      by_contra! h7
      have hmem : (3, 7) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
          (Nat.prime_three.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h7⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have ha2 : a2 ≤ 3 := by
      by_contra! h4
      have hmem : (5, 4) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨by decide,
          ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h4⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have ha3 : a3 ≤ 2 := by
      by_contra! h3
      have hmem : (7, 3) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨by decide,
          ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h3⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have ha4 : a4 ≤ 1 := by
      by_contra! h2
      have hmem : (11, 2) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨by decide,
          ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h2⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have ha5 : a5 ≤ 1 := by
      by_contra! h2
      have hmem : (13, 2) ∈ multisetPairsOfNat n := mem_multisetPairsOfNat.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨by decide,
          ((by decide : Nat.Prime 13).dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega),
          hn_pos.ne'⟩, by decide, h2⟩
      exact absurd (List.mem_toFinset.mp (hsub hmem)) (by decide)
    have hn_eq : n = 2 ^ a0 * 3 ^ a1 * 5 ^ a2 * 7 ^ a3 * 11 ^ a4 * 13 ^ a5 := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn_pos.ne']
      exact prod_factor_six_eq hpf_sub (fun p ↦ p ^ n.factorization p)
        fun p hp ↦ by
          have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
          rw [h0, pow_zero]
    have hsum_n : ∑ p ∈ n.primeFactors, n.factorization p = a0 + a1 + a2 + a3 + a4 + a5 :=
      sum_factor_six_eq hpf_sub n.factorization fun p hp ↦ Finsupp.notMem_support_iff.mp hp
    have hsum_eq : a0 + a1 + a2 + a3 + a4 + a5 = 22 ∨ a0 + a1 + a2 + a3 + a4 + a5 = 23 := by
      have hcard := card_multisetPairsOfNat n
      rw [hsum_n] at hcard
      omega
    have hsz_bound : (powerHypergraph (Multiplicative (ZMod n))).size ≤
        Nat.factorial (a0 + a1 + a2 + a3 + a4 + a5) /
          (Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
           Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5) := by
      have : NeZero n := ⟨hn_pos.ne'⟩
      rw [powerHypergraph_zmod_size_eq_multinomial_factorization, Nat.multinomial, hsum_n]
      have hprod_n : ∏ p ∈ n.primeFactors, Nat.factorial (n.factorization p) =
          Nat.factorial a0 * Nat.factorial a1 * Nat.factorial a2 *
          Nat.factorial a3 * Nat.factorial a4 * Nat.factorial a5 :=
        prod_factor_six_eq hpf_sub (fun p ↦ Nat.factorial (n.factorization p))
          fun p hp ↦ by
            have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
            rw [h0, Nat.factorial_zero]
      rw [hprod_n]
    exact mid_K_sub_regime hn_lt' a0 a1 a2 a3 a4 a5 ha0 ha1 ha2 ha3 ha4 ha5
      hn_eq hsum_eq hsz_bound
  · rw [Finset.not_subset] at hsub
    obtain ⟨y, hyM, hyL⟩ := hsub
    have hL24_cov : ∀ p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), ∀ m ∈ List.range 12,
        1 ≤ m → m ^ 4 * p ^ 5 ≤ 583442 → (p, m) ∈ L24 := by
      decide
    have hy_w : 583443 ≤ w y := by
      obtain ⟨hp_mem, hm1, -⟩ := mem_multisetPairsOfNat.mp hyM
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      by_contra! hlt
      have hwy : y.2 ^ 4 * y.1 ^ 5 ≤ 583442 := by
        change y.2 ^ 4 * y.1 ^ 5 < 583443 at hlt
        omega
      have hp13 : y.1 ≤ 13 := by
        by_contra! hp14
        have hp17 : 17 ≤ y.1 := by
          have hdisj : y.1 = 14 ∨ y.1 = 15 ∨ y.1 = 16 ∨ 17 ≤ y.1 := by omega
          rcases hdisj with h14 | h15 | h16 | h17
          · exact absurd (h14 ▸ hp) (by decide)
          · exact absurd (h15 ▸ hp) (by decide)
          · exact absurd (h16 ▸ hp) (by decide)
          · exact h17
        have h17 : 1419857 ≤ y.1 ^ 5 := by
          have : (17 : ℕ) ^ 5 = 1419857 := by norm_num
          exact this ▸ Nat.pow_le_pow_left hp17 5
        have h18 : y.1 ^ 5 ≤ y.2 ^ 4 * y.1 ^ 5 := by
          simpa using Nat.mul_le_mul_right (y.1 ^ 5) (Nat.pow_le_pow_left hm1 4)
        omega
      have hm11 : y.2 ≤ 11 := by
        have h2_5 : 32 ≤ y.1 ^ 5 := Nat.pow_le_pow_left hp.two_le 5
        have hm4 : y.2 ^ 4 * 32 ≤ y.2 ^ 4 * y.1 ^ 5 := Nat.mul_le_mul_left _ h2_5
        by_contra! hm12
        have h12 : 12 ^ 4 * 32 ≤ y.2 ^ 4 * 32 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm12 4)
        linarith
      have hp6 : y.1 ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
        have hp17 := prime_mem_seven_of_le_17 hp (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp17
        rcases hp17 with h | h | h | h | h | h | h
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact absurd h (by omega)
      exact hyL (List.mem_toFinset.mpr
        (hL24_cov y.1 hp6 y.2 (List.mem_range.mpr (by omega)) hm1 hwy))
    let L21 : List (ℕ × ℕ) :=
      [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9),
       (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
       (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1)]
    have hnodup21 : L21.Nodup := by decide
    have hlen21 : L21.length = 21 := by decide
    have hwL21 : ∀ x ∈ L21, w x ≤ 314928 := by decide
    have hL21_cov : ∀ p ∈ ([2, 3, 5, 7, 11] : List ℕ), ∀ m ∈ List.range 10,
        1 ≤ m → m ^ 4 * p ^ 5 ≤ 314927 → (p, m) ∈ L21 := by
      decide
    have hwB21_out : ∀ x ∈ (multisetPairsOfNat n).erase y, x ∉ L21.toFinset → 314928 ≤ w x := by
      intro x hx hxL
      have hxM := (Finset.mem_erase.mp hx).2
      obtain ⟨hp_mem, hm1, -⟩ := mem_multisetPairsOfNat.mp hxM
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      by_contra! hlt
      have hwx : x.2 ^ 4 * x.1 ^ 5 ≤ 314927 := by
        change x.2 ^ 4 * x.1 ^ 5 < 314928 at hlt
        omega
      have hp11 : x.1 ≤ 11 := by
        by_contra! hp12
        have hp13 : 13 ≤ x.1 := by
          rcases (by omega : x.1 = 12 ∨ 13 ≤ x.1) with h12 | h13
          · exact absurd (h12 ▸ hp) (by decide)
          · exact h13
        have h13 : 371293 ≤ x.1 ^ 5 := by
          have : (13 : ℕ) ^ 5 = 371293 := by norm_num
          exact this ▸ Nat.pow_le_pow_left hp13 5
        have h14 : x.1 ^ 5 ≤ x.2 ^ 4 * x.1 ^ 5 := by
          simpa using Nat.mul_le_mul_right (x.1 ^ 5) (Nat.pow_le_pow_left hm1 4)
        omega
      have hm9 : x.2 ≤ 9 := by
        have h2_5 : 32 ≤ x.1 ^ 5 := Nat.pow_le_pow_left hp.two_le 5
        have hm4 : x.2 ^ 4 * 32 ≤ x.2 ^ 4 * x.1 ^ 5 := Nat.mul_le_mul_left _ h2_5
        by_contra! hm10
        have h10 : 10 ^ 4 * 32 ≤ x.2 ^ 4 * 32 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm10 4)
        linarith
      have hp5 : x.1 ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
        have hp17 := prime_mem_seven_of_le_17 hp (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp17
        rcases hp17 with h | h | h | h | h | h | h
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact by simp [h]
        · exact absurd h (by omega)
        · exact absurd h (by omega)
      exact hxL (List.mem_toFinset.mpr
        (hL21_cov x.1 hp5 x.2 (List.mem_range.mpr (by omega)) hm1 hwx))
    have hthresh := prod_threshold_bound ((multisetPairsOfNat n).erase y) L21.toFinset w 314928
      (fun x hx ↦ hwL21 x (List.mem_toFinset.mp hx)) hwB21_out
    rw [List.prod_toFinset w hnodup21, List.toFinset_card_of_nodup hnodup21, hlen21] at hthresh
    have hpb21 : (L21.map w).prod = 3135283200 ^ 4 * 25147584000 ^ 5 := by norm_num [L21, w]
    have hsplit : ∏ x ∈ multisetPairsOfNat n, w x =
        w y * ∏ x ∈ (multisetPairsOfNat n).erase y, w x :=
      (Finset.mul_prod_erase (multisetPairsOfNat n) w hyM).symm
    have hcard_er : ((multisetPairsOfNat n).erase y).card = (multisetPairsOfNat n).card - 1 :=
      Finset.card_erase_of_mem hyM
    have h314_pow_pos : 0 < 314928 ^ 21 := by positivity
    have hprod_lt : Nat.factorial (multisetPairsOfNat n).card ^ 4 * n <
        ∏ x ∈ multisetPairsOfNat n, w x := by
      rcases hK with h22 | h23
      · rw [h22]
        have her21 : ((multisetPairsOfNat n).erase y).card = 21 := by omega
        rw [her21] at hthresh
        have hle_er : (L21.map w).prod ≤ ∏ x ∈ (multisetPairsOfNat n).erase y, w x :=
          Nat.le_of_mul_le_mul_right hthresh h314_pow_pos
        have hnum : Nat.factorial 22 ^ 4 * 326918592000 ≤ 583443 * (L21.map w).prod := by
          rw [hpb21]; exact mid_K_out_22_num
        have hlt_n : Nat.factorial 22 ^ 4 * n < 583443 * (L21.map w).prod :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn_lt' (by positivity)) hnum
        exact lt_of_lt_of_le hlt_n (by rw [hsplit]; exact Nat.mul_le_mul hy_w hle_er)
      · rw [h23]
        have her22 : ((multisetPairsOfNat n).erase y).card = 22 := by omega
        rw [her22] at hthresh
        have hthresh' : (L21.map w).prod * 314928 ≤
            ∏ x ∈ (multisetPairsOfNat n).erase y, w x := by
          have hp22 : 314928 ^ 22 = 314928 * 314928 ^ 21 := by ring
          rw [hp22, ← mul_assoc] at hthresh
          exact Nat.le_of_mul_le_mul_right hthresh h314_pow_pos
        have hnum : Nat.factorial 23 ^ 4 * 326918592000 ≤
            583443 * ((L21.map w).prod * 314928) := by
          rw [hpb21, ← mul_assoc]; exact mid_K_out_23_num
        have hlt_n : Nat.factorial 23 ^ 4 * n < 583443 * ((L21.map w).prod * 314928) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn_lt' (by positivity)) hnum
        exact lt_of_lt_of_le hlt_n (by rw [hsplit]; exact Nat.mul_le_mul hy_w hthresh')
    exact prod_le_multinomial_check hn_pos.ne' 4 1 (by simpa [w, pow_one] using hprod_lt)

/-- Minimality for Berge Hamiltonicity witness: for every integer `n` with `2 ≤ n` and
`n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13`, the power hypergraph
`Papers.arxiv_2303_00546.powerHypergraph (Multiplicative (ZMod n))` has strictly fewer hyperedges
than vertices. -/
theorem powerHypergraph_zmod_size_lt_of_lt_witness {n : ℕ} (hn2 : 2 ≤ n)
    (hn : n < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13) :
    (powerHypergraph (Multiplicative (ZMod n))).size < n := by
  have hn_pos : 0 < n := by omega
  have hK38 : (multisetPairsOfNat n).card ≤ 38 := card_multisetPairs_le_38 hn_pos hn
  have hK1 : 1 ≤ (multisetPairsOfNat n).card := by
    rw [card_multisetPairsOfNat]
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn_pos.ne'⟩
    have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn_pos.ne' hpdvd
    exact hpos.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  by_cases h21 : (multisetPairsOfNat n).card ≤ 21
  · exact small_K_regime hn_pos hK1 h21
  · by_cases h24 : 24 ≤ (multisetPairsOfNat n).card
    · exact large_K_regime hn_pos hn h24 hK38
    · have h22_23 : (multisetPairsOfNat n).card = 22 ∨ (multisetPairsOfNat n).card = 23 := by omega
      exact mid_K_regime hn_pos hn h22_23

/-- For every finite cyclic group `G` with `Nat.card G < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13`,
`Papers.arxiv_2303_00546.powerHypergraph G` is not Berge-Hamiltonian. -/
theorem not_isBergeHamiltonian_powerHypergraph_of_card_lt {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hcard : Nat.card G < 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13) :
    ¬ IsBergeHamiltonian (powerHypergraph G) := by
  intro hB
  have h2 : 2 ≤ (powerHypergraph G).order := hB.two_le_order
  rw [Hypergraph.order_def, powerHypergraph_vertexSet, Set.ncard_univ] at h2
  have hle : (powerHypergraph G).order ≤ (powerHypergraph G).size :=
    hB.order_le_size (Set.toFinite _)
  rw [Hypergraph.order_def, powerHypergraph_vertexSet, Set.ncard_univ] at hle
  have hsz_eq : (powerHypergraph (Multiplicative (ZMod (Nat.card G)))).size =
      (powerHypergraph G).size := by
    have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    rw [powerHypergraph_zmod_size_eq_ncard_isMaximalDivisorChain,
      powerHypergraph_size_eq_ncard_isMaximalDivisorChain]
  have hlt := powerHypergraph_zmod_size_lt_of_lt_witness (by omega) hcard
  omega

end BergeMinimality

end Papers.arxiv_2303_00546
