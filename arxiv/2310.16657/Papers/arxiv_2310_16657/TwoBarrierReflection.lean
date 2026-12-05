module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2310_16657.PathLaw

/-!
# Two-Barrier Reflection Formula for Nearest-Neighbor Lattice Strip Paths

This module establishes the finite-horizon strip decomposition of the strict interior bridge event
`C₁(m + 2) = {0 < S_l < S_{m+2} for all 0 < l < m + 2}` and proves the exact alternating
two-barrier reflection formula expressing the number of nearest-neighbor trajectories confined to
`[0, H]` as a finite sum of second differences of binomial coefficients, preparing the asymptotic
limit `(3.1)` for Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The
asymptotic behavior of rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.boxWords`: binary step words of length `m` with `r` down-steps
  whose trajectory stays within `[0, H]`.
- `Papers.arxiv_2310_16657.intChoose`, `Papers.arxiv_2310_16657.Δ2Choose`: integer-indexed
  binomial coefficients and their second differences.
- `Papers.arxiv_2310_16657.prob_eventC1_eq_sum_boxWords`: exact decomposition of
  `P.real (eventC1 S (m + 2))` as `(1 / 4) * ∑_{r ≤ m / 2} #(boxWords m r (m - 2 * r)) * 2^(-m)`.
- `Papers.arxiv_2310_16657.card_boxWords_eq_sum_secondDiff`: exact two-barrier reflection
  identity `#(boxWords m r H) = ∑_{j < m + 2} Δ2Choose m (r - j * (H + 2))`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)` (lines 387–392): combinatorial strip
  decomposition and two-barrier reflection count for `C₁(t)`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Finite binary-word strip decomposition for `eventC1` -/

section StripDecomposition

private def wordWalk (m : ℕ) : ℕ → (Fin m → Bool) → ℤ :=
  fun k ε ↦ binaryWalkPos 0 ε k

@[simp]
private lemma wordWalk_zero (m : ℕ) (ε : Fin m → Bool) : wordWalk m 0 ε = 0 :=
  binaryWalkPos_zero 0 ε

private lemma wordWalk_succ_of_lt {m k : ℕ} (hk : k < m) (ε : Fin m → Bool) :
    wordWalk m (k + 1) ε = wordWalk m k ε + binaryStep (ε ⟨k, hk⟩) :=
  binaryWalkPos_succ_of_lt 0 ε hk

private lemma abs_wordWalk_succ_sub_le_one (m k : ℕ) (ε : Fin m → Bool) :
    |wordWalk m (k + 1) ε - wordWalk m k ε| ≤ 1 :=
  abs_binaryWalkPos_succ_sub_le_one 0 ε k

private lemma fairProb_weight_eq {m : ℕ} (ε : Fin m → Bool) :
    (fairProb : ℝ) ^ #{j : Fin m | ε j = true} *
      (1 - (fairProb : ℝ)) ^ (m - #{j : Fin m | ε j = true}) = (1 / 2 : ℝ) ^ m := by
  have hle : #{j : Fin m | ε j = true} ≤ m := by
    simpa using card_filter_le (univ : Finset (Fin m)) (fun j : Fin m ↦ ε j = true)
  rw [coe_fairProb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

/-- Binary step words of length `m` with `r` `false` steps (`m - r` `true` steps) whose walk
started at `0` stays in `[0, H]` at every step `0 ≤ k ≤ m`. -/
def boxWords (m r H : ℕ) : Finset (Fin m → Bool) :=
  univ.filter fun η ↦
    #{j : Fin m | η j = true} = m - r ∧
      ∀ k ≤ m, 0 ≤ wordWalk m k η ∧ wordWalk m k η ≤ (H : ℤ)

private lemma cons_snoc_mid {m : ℕ} (η : Fin m → Bool) (i : Fin m) :
    (Fin.cons true (Fin.snoc η true) : Fin (m + 2) → Bool) ⟨i.1 + 1, by omega⟩ = η i := by
  have h1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) = i.castSucc.succ := by
    ext; simp
  rw [h1, Fin.cons_succ, Fin.snoc_castSucc]

private lemma wordWalk_cons_snoc_true {m : ℕ} (η : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    wordWalk (m + 2) (k + 1) (Fin.cons true (Fin.snoc η true)) = 1 + wordWalk m k η := by
  simp only [wordWalk, binaryWalkPos_def, zero_add]
  have hfilt : ({j : Fin (m + 2) | j.1 < k + 1} : Finset (Fin (m + 2))) =
      insert 0 (({i : Fin m | i.1 < k} : Finset (Fin m)).map
        ⟨fun i ↦ i.succ.castSucc, fun _ _ h ↦ Fin.succ_injective m (Fin.castSucc_inj.mp h)⟩) := by
    ext j
    refine Fin.cases (by simp) (fun i ↦ ?_) j
    refine Fin.lastCases (by simp; omega) (fun i' ↦ ?_) i
    simp
  have h0 : (0 : Fin (m + 2)) ∉
      (({i : Fin m | i.1 < k} : Finset (Fin m)).map
        ⟨fun i ↦ i.succ.castSucc, fun _ _ h ↦ Fin.succ_injective m (Fin.castSucc_inj.mp h)⟩) := by
    simp [Fin.succ_ne_zero]
  rw [hfilt, sum_insert h0, sum_map]
  simp only [Fin.cons_zero, binaryStep_true]
  congr 1
  refine sum_congr rfl fun i _ ↦ congrArg binaryStep (cons_snoc_mid η i)

private lemma wordWalk_cons_snoc_last {m : ℕ} (η : Fin m → Bool) :
    wordWalk (m + 2) (m + 2) (Fin.cons true (Fin.snoc η true)) = 2 + wordWalk m m η := by
  rw [wordWalk_succ_of_lt (Nat.lt_succ_self (m + 1)), wordWalk_cons_snoc_true η le_rfl]
  have h1 : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = (Fin.last m).succ := by
    ext; simp
  have hlast : (Fin.cons true (Fin.snoc η true) : Fin (m + 2) → Bool)
      ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = true := by
    rw [h1, Fin.cons_succ, Fin.snoc_last]
  rw [hlast, binaryStep_true]
  ring

private lemma first_step_true_of_Q {m : ℕ} {ε : Fin (m + 2) → Bool}
    (hQ : ∀ (l : ℕ) (_ : 0 < l) (_ : l < m + 2),
      0 < wordWalk (m + 2) l ε ∧ wordWalk (m + 2) l ε < wordWalk (m + 2) (m + 2) ε) :
    ε 0 = true := by
  have h1 := (hQ 1 Nat.zero_lt_one (by omega)).1
  have hs := wordWalk_succ_of_lt (Nat.zero_lt_succ (m + 1)) ε
  simp only [wordWalk_zero, zero_add] at hs
  change wordWalk (m + 2) 1 ε = binaryStep (ε 0) at hs
  cases hb : ε 0
  · rw [hb, binaryStep_false] at hs; omega
  · rfl

private lemma last_step_true_of_Q {m : ℕ} {ε : Fin (m + 2) → Bool}
    (hQ : ∀ (l : ℕ) (_ : 0 < l) (_ : l < m + 2),
      0 < wordWalk (m + 2) l ε ∧ wordWalk (m + 2) l ε < wordWalk (m + 2) (m + 2) ε) :
    ε (Fin.last (m + 1)) = true := by
  have hlast := (hQ (m + 1) (Nat.succ_pos m) (by omega)).2
  have hs := wordWalk_succ_of_lt (Nat.lt_succ_self (m + 1)) ε
  change wordWalk (m + 2) (m + 2) ε =
    wordWalk (m + 2) (m + 1) ε + binaryStep (ε (Fin.last (m + 1))) at hs
  cases hb : ε (Fin.last (m + 1))
  · rw [hb, binaryStep_false] at hs; omega
  · rfl

private lemma eq_cons_snoc_of_Q {m : ℕ} {ε : Fin (m + 2) → Bool}
    (hQ : ∀ (l : ℕ) (_ : 0 < l) (_ : l < m + 2),
      0 < wordWalk (m + 2) l ε ∧ wordWalk (m + 2) l ε < wordWalk (m + 2) (m + 2) ε) :
    ε = Fin.cons true (Fin.snoc (fun i : Fin m ↦ ε i.succ.castSucc) true) := by
  ext j
  refine Fin.cases (first_step_true_of_Q hQ) (fun i ↦ ?_) j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [Fin.cons_succ, Fin.snoc_last]
    exact last_step_true_of_Q hQ
  · rw [Fin.cons_succ, Fin.snoc_castSucc]
    rfl

/-- Decomposition of `P.real (eventC1 S (m + 2))` into fixed-endpoint strip counts `boxWords`. -/
theorem prob_eventC1_eq_sum_boxWords {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    (m : ℕ) :
    P.real (eventC1 S (m + 2)) =
      (1 / 4 : ℝ) * ∑ r ∈ Finset.Iic (m / 2),
        ((boxWords m r (m - 2 * r)).card : ℝ) * (1 / 2 : ℝ) ^ m := by
  classical
  let Q : (Fin (m + 3) → ℤ) → Prop :=
    fun u ↦ ∀ (l : ℕ) (_ : 0 < l) (hlt : l < m + 2),
      0 < u ⟨l, by omega⟩ ∧ u ⟨l, by omega⟩ < u ⟨m + 2, by omega⟩
  have hev : eventC1 S (m + 2) = {ω | Q (fun i : Fin (m + 3) ↦ S i.1 ω)} := by
    ext ω; simp only [mem_eventC1, Set.mem_ofPred_eq, Q]
  let A : Set (ℕ → ℤ) := {w | Q (fun i : Fin (m + 3) ↦ w i.1)}
  have hA : MeasurableSet A :=
    MeasurableSet.preimage (f := fun (w : ℕ → ℤ) (i : Fin (m + 3)) ↦ w i.1)
      (MeasurableSet.of_discrete (s := {u : Fin (m + 3) → ℤ | Q u}))
      (measurable_pi_iff.mpr fun i : Fin (m + 3) ↦ measurable_pi_apply i.1)
  have hpre : {ω : Ω | Q (fun i : Fin (m + 3) ↦ S i.1 ω)} = (fun ω k ↦ S k ω) ⁻¹' A := rfl
  rw [hev, hpre, measureReal_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := 0) hA,
    measureReal_def]
  have hsum : markovChainLaw (Measure.dirac 0) (integerWalk fairProb) A =
      #{ε : Fin (m + 2) → Bool | Q (fun i : Fin (m + 3) ↦ wordWalk (m + 2) i.1 ε)} •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) := by
    rw [markovChainLaw_integerWalk_prefix_event fairProb 0 (m + 2) Q, ← sum_const]
    exact sum_congr rfl fun ε _ ↦ by rw [fairProb_weight_eq ε]
  rw [hsum, ENNReal.toReal_nsmul, ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul, mul_comm]
  have hcard : #{ε : Fin (m + 2) → Bool | Q (fun i : Fin (m + 3) ↦ wordWalk (m + 2) i.1 ε)} =
      ∑ r ∈ Finset.Iic (m / 2), (boxWords m r (m - 2 * r)).card := by
    rw [← card_sigma]
    refine card_bij
      (fun ε hε ↦ ⟨#{i : Fin m | ε i.succ.castSucc = false},
        fun i : Fin m ↦ ε i.succ.castSucc⟩) ?_ ?_ ?_
    · intro ε hε
      have hQ := (mem_filter.mp hε).2
      dsimp only [Q] at hQ
      have hεeq := eq_cons_snoc_of_Q hQ
      set η : Fin m → Bool := fun i ↦ ε i.succ.castSucc
      set r := #{i : Fin m | η i = false}
      have hr_le_m : r ≤ m := by
        simpa [r] using card_filter_le (univ : Finset (Fin m)) (fun i : Fin m ↦ η i = false)
      have htrue : #{i : Fin m | η i = true} = m - r := by
        have hc : #{i : Fin m | η i = true} + #{i : Fin m | η i = false} = m := by
          simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
            (p := fun i : Fin m ↦ η i = true)
        omega
      have hWend : wordWalk m m η = (m : ℤ) - 2 * (r : ℤ) := by
        rw [wordWalk, binaryWalkPos_end, htrue]; omega
      have h1end := (hQ 1 Nat.zero_lt_one (by omega)).2
      rw [hεeq, wordWalk_cons_snoc_true η (Nat.zero_le m), wordWalk_zero, add_zero,
        wordWalk_cons_snoc_last η, hWend] at h1end
      have hrle : r ≤ m / 2 := by omega
      rw [mem_sigma]
      refine ⟨mem_Iic.mpr hrle, ?_⟩
      change η ∈ boxWords m r (m - 2 * r)
      dsimp [boxWords]
      rw [mem_filter]
      refine ⟨mem_univ _, htrue, fun k hk ↦ ?_⟩
      have hlk := hQ (k + 1) (Nat.succ_pos k) (by omega)
      rw [hεeq, wordWalk_cons_snoc_true η hk, wordWalk_cons_snoc_last η, hWend] at hlk
      omega
    · intro ε₁ hε₁ ε₂ hε₂ hpair
      have hQ₁ := (mem_filter.mp hε₁).2
      have hQ₂ := (mem_filter.mp hε₂).2
      dsimp only [Q] at hQ₁ hQ₂
      have hη := Sigma.mk.inj_iff.mp hpair
      have hfun : (fun i : Fin m ↦ ε₁ i.succ.castSucc) = (fun i : Fin m ↦ ε₂ i.succ.castSucc) :=
        eq_of_heq hη.2
      rw [eq_cons_snoc_of_Q hQ₁, eq_cons_snoc_of_Q hQ₂, hfun]
    · rintro ⟨r, η⟩ hp
      obtain ⟨hr, hη⟩ := mem_sigma.mp hp
      change r ∈ Finset.Iic (m / 2) at hr
      change η ∈ boxWords m r (m - 2 * r) at hη
      rcases mem_filter.mp hη with ⟨_, htrue, hbox⟩
      have hr2 : 2 * r ≤ m := by have := mem_Iic.mp hr; omega
      have hfalse : #{i : Fin m | η i = false} = r := by
        have hc : #{i : Fin m | η i = true} + #{i : Fin m | η i = false} = m := by
          simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
            (p := fun i : Fin m ↦ η i = true)
        omega
      refine ⟨Fin.cons true (Fin.snoc η true), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · dsimp only [Q]
        intro l hl0 hlt
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        rw [wordWalk_cons_snoc_true η (by omega), wordWalk_cons_snoc_last η]
        have hWend : wordWalk m m η = ((m - 2 * r : ℕ) : ℤ) := by
          rw [wordWalk, binaryWalkPos_end, htrue]; omega
        rw [hWend]
        rcases hbox k (by omega) with ⟨hlo, hhi⟩
        omega
      · ext
        · simp [hfalse]
        · refine heq_of_eq ?_; ext i; simp
  rw [hcard, Nat.cast_sum]
  have hpow : (1 / 2 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
    rw [pow_add]; norm_num; exact mul_comm _ _
  rw [hpow, ← sum_mul, mul_assoc (1 / 4 : ℝ)]
  exact congrArg (1 / 4 * ·) (mul_comm _ _)

end StripDecomposition

/-! ### Exact two-barrier alternating reflection identity -/

section TwoBarrierCounting

/-- Integer-extended binomial coefficient `m.choose z` (`0` for `z < 0` or `z > m`). -/
@[expose] def intChoose (m : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then (m.choose z.toNat : ℤ) else 0

theorem intChoose_def (m : ℕ) (z : ℤ) :
    intChoose m z = if 0 ≤ z then (m.choose z.toNat : ℤ) else 0 := rfl

theorem intChoose_of_nonneg (m : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    intChoose m z = (m.choose z.toNat : ℤ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

theorem intChoose_of_neg (m : ℕ) {z : ℤ} (hz : z < 0) : intChoose m z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

theorem intChoose_of_gt (m : ℕ) {z : ℤ} (hz : (m : ℤ) < z) : intChoose m z = 0 := by
  rw [intChoose_of_nonneg m (by omega)]
  exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))

theorem intChoose_sub (m : ℕ) (z : ℤ) : intChoose m ((m : ℤ) - z) = intChoose m z := by
  by_cases hz0 : z < 0
  · rw [intChoose_of_neg m hz0, intChoose_of_gt m (by omega)]
  · by_cases hzm : (m : ℤ) < z
    · rw [intChoose_of_gt m hzm, intChoose_of_neg m (by omega)]
    · rw [intChoose_of_nonneg m (by omega), intChoose_of_nonneg m (by omega)]
      congr 1
      have hconv : ((m : ℤ) - z).toNat = m - z.toNat := by omega
      rw [hconv, Nat.choose_symm (by omega)]

/-- Second difference `intChoose m z - 2 * intChoose m (z - 1) + intChoose m (z - 2)`. -/
@[expose] def Δ2Choose (m : ℕ) (z : ℤ) : ℤ :=
  intChoose m z - 2 * intChoose m (z - 1) + intChoose m (z - 2)

theorem Δ2Choose_def (m : ℕ) (z : ℤ) :
    Δ2Choose m z = intChoose m z - 2 * intChoose m (z - 1) + intChoose m (z - 2) := rfl

private def firstHit (m : ℕ) (L : ℤ) (η : Fin m → Bool) : ℕ :=
  if h : ∃ t ≤ m, wordWalk m t η = L then
    ({t ∈ Finset.Iic m | wordWalk m t η = L}).min'
      (by rcases h with ⟨t, htm, htL⟩; exact ⟨t, mem_filter.mpr ⟨mem_Iic.mpr htm, htL⟩⟩)
  else m + 1

private lemma firstHit_spec {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    (h : ∃ t ≤ m, wordWalk m t η = L) :
    firstHit m L η ≤ m ∧ wordWalk m (firstHit m L η) η = L ∧
      ∀ k < firstHit m L η, wordWalk m k η ≠ L := by
  classical
  have hdef : firstHit m L η = ({t ∈ Finset.Iic m | wordWalk m t η = L}).min'
      (by rcases h with ⟨t, htm, htL⟩; exact ⟨t, mem_filter.mpr ⟨mem_Iic.mpr htm, htL⟩⟩) := by
    simp [firstHit, h]
  have hmem := Finset.min'_mem ({t ∈ Finset.Iic m | wordWalk m t η = L})
    (by rcases h with ⟨t, htm, htL⟩; exact ⟨t, mem_filter.mpr ⟨mem_Iic.mpr htm, htL⟩⟩)
  rw [← hdef] at hmem
  rcases mem_filter.mp hmem with ⟨hmIic, hmL⟩
  refine ⟨mem_Iic.mp hmIic, hmL, fun k hk hne ↦ ?_⟩
  have hle := Finset.min'_le ({t ∈ Finset.Iic m | wordWalk m t η = L}) k
    (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_of_lt hk).trans (mem_Iic.mp hmIic)), hne⟩)
  rw [← hdef] at hle
  omega

private def reflectFirst (m : ℕ) (L : ℤ) (η : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ if firstHit m L η ≤ i.1 then !η i else η i

private lemma wordWalk_reflectFirst_of_le {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    {k : ℕ} (hk : k ≤ firstHit m L η) :
    wordWalk m k (reflectFirst m L η) = wordWalk m k η := by
  simp only [wordWalk, binaryWalkPos_def]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjlt : j.1 < k := (mem_filter.mp hj).2
  rw [show reflectFirst m L η j = η j from
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma wordWalk_reflectFirst_of_ge {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    (h : ∃ t ≤ m, wordWalk m t η = L) {k : ℕ} (hk : firstHit m L η ≤ k) :
    wordWalk m k (reflectFirst m L η) = 2 * L - wordWalk m k η := by
  rcases firstHit_spec h with ⟨_, hWτ, _⟩
  set τ := firstHit m L η
  have hsplit : ({j : Fin m | j.1 < k} : Finset (Fin m)) =
      ({j : Fin m | j.1 < τ} : Finset (Fin m)) ∪
        ({j : Fin m | τ ≤ j.1 ∧ j.1 < k} : Finset (Fin m)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  have hdisj : Disjoint ({j : Fin m | j.1 < τ} : Finset (Fin m))
      ({j : Fin m | τ ≤ j.1 ∧ j.1 < k} : Finset (Fin m)) := by
    rw [disjoint_filter]; intro j _ h1 h2; omega
  have hpre : ∑ j : Fin m with j.1 < τ, binaryStep (reflectFirst m L η j) =
      ∑ j : Fin m with j.1 < τ, binaryStep (η j) :=
    sum_congr rfl fun j hj ↦ congrArg binaryStep <| by
      have hjlt := (mem_filter.mp hj).2
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hpost : ∑ j : Fin m with τ ≤ j.1 ∧ j.1 < k, binaryStep (reflectFirst m L η j) =
      -∑ j : Fin m with τ ≤ j.1 ∧ j.1 < k, binaryStep (η j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjge := (mem_filter.mp hj).2.1
    rw [show reflectFirst m L η j = !η j from ite_eq_left_iff.mpr fun h ↦ absurd hjge h,
      binaryStep_not]
  simp only [wordWalk, binaryWalkPos_def, zero_add] at hWτ ⊢
  rw [hsplit, sum_union hdisj, hpre, hpost, sum_union hdisj, hWτ]
  ring

private lemma firstHit_reflectFirst_eq {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    (h : ∃ t ≤ m, wordWalk m t η = L) :
    firstHit m L (reflectFirst m L η) = firstHit m L η := by
  rcases firstHit_spec h with ⟨hτm, hWτ, hlt⟩
  have h' : ∃ t ≤ m, wordWalk m t (reflectFirst m L η) = L :=
    ⟨firstHit m L η, hτm, by rw [wordWalk_reflectFirst_of_le le_rfl, hWτ]⟩
  rcases firstHit_spec h' with ⟨_, hWτ', hlt'⟩
  refine le_antisymm ?_ ?_
  · by_contra hgt
    exact hlt' (firstHit m L η) (by omega) (by rw [wordWalk_reflectFirst_of_le le_rfl, hWτ])
  · by_contra hgt
    have heq := hWτ'
    rw [wordWalk_reflectFirst_of_le (Nat.le_of_lt (by omega : firstHit m L (reflectFirst m L η) <
      firstHit m L η))] at heq
    exact hlt _ (by omega) heq

private lemma reflectFirst_involutive {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    (h : ∃ t ≤ m, wordWalk m t η = L) :
    reflectFirst m L (reflectFirst m L η) = η := by
  ext i
  simp only [reflectFirst, firstHit_reflectFirst_eq h]
  split_ifs <;> simp

private def hasAltFrom (t₀ m : ℕ) (L₁ L₂ : ℤ) : ℕ → (Fin m → Bool) → Prop
  | 0, _ => True
  | s + 1, η => ∃ t, t₀ ≤ t ∧ t ≤ m ∧ wordWalk m t η = L₁ ∧ hasAltFrom t m L₂ L₁ s η

private noncomputable def altTargetSet (m : ℕ) (E L₁ L₂ : ℤ) (s : ℕ) : Finset (Fin m → Bool) := by
  classical exact univ.filter fun η ↦ wordWalk m m η = E ∧ hasAltFrom 0 m L₁ L₂ s η

private lemma mem_altTargetSet {m : ℕ} {E L₁ L₂ : ℤ} {s : ℕ} {η : Fin m → Bool} :
    η ∈ altTargetSet m E L₁ L₂ s ↔ wordWalk m m η = E ∧ hasAltFrom 0 m L₁ L₂ s η := by
  classical
  simp [altTargetSet]

private lemma hasAltFrom_mono {t₀ t₁ m : ℕ} (ht : t₀ ≤ t₁) (L₁ L₂ : ℤ) :
    ∀ s η, hasAltFrom t₁ m L₁ L₂ s η → hasAltFrom t₀ m L₁ L₂ s η
  | 0, _, _ => trivial
  | _ + 1, _, ⟨t, ht1, htm, hL, hrest⟩ => ⟨t, ht.trans ht1, htm, hL, hrest⟩

private lemma exists_hit_of_between {m : ℕ} (η : Fin m → Bool) {L E : ℤ}
    (hE : wordWalk m m η = E) (hL : (0 ≤ L ∧ L ≤ E) ∨ (E ≤ L ∧ L ≤ 0)) :
    ∃ t ≤ m, wordWalk m t η = L := by
  rcases hL with ⟨h0L, hLE⟩ | ⟨hEL, hL0⟩
  · exact exists_eq_of_unit_step (f := fun k ↦ wordWalk m k η) (a := L) (r := m)
      (by simp [h0L]) (by simp [hE, hLE]) (fun j _ ↦ abs_wordWalk_succ_sub_le_one m j η)
  · obtain ⟨t, htm, ht⟩ := exists_eq_of_unit_step (f := fun k ↦ -wordWalk m k η) (a := -L) (r := m)
      (by simp; omega) (by simp [hE]; omega) (fun j _ ↦ by
        have hstep := abs_wordWalk_succ_sub_le_one m j η
        rw [show -wordWalk m (j + 1) η - -wordWalk m j η =
          -(wordWalk m (j + 1) η - wordWalk m j η) by ring, abs_neg]
        exact hstep)
    exact ⟨t, htm, by omega⟩

private lemma hasAltFrom_reflectFirst_iff {m : ℕ} {L : ℤ} {η : Fin m → Bool}
    (h : ∃ t ≤ m, wordWalk m t η = L) :
    ∀ (s t₀ : ℕ) (A B : ℤ), firstHit m L η ≤ t₀ →
      (hasAltFrom t₀ m A B s η ↔
        hasAltFrom t₀ m (2 * L - A) (2 * L - B) s (reflectFirst m L η))
  | 0, _, _, _, _ => Iff.rfl
  | s + 1, t₀, A, B, ht₀ => by
    simp only [hasAltFrom]
    refine exists_congr fun t ↦ and_congr_right fun ht₀t ↦ and_congr_right fun _ ↦ ?_
    have hτt : firstHit m L η ≤ t := ht₀.trans ht₀t
    rw [wordWalk_reflectFirst_of_ge h hτt]
    refine and_congr ⟨fun hA ↦ by omega, fun hA ↦ by omega⟩ ?_
    exact hasAltFrom_reflectFirst_iff h s t B A hτt

private lemma hasAltFrom_zero_to_firstHit {m : ℕ} {L₁ A B : ℤ} {η' : Fin m → Bool}
    (hL₁A : (0 ≤ L₁ ∧ L₁ ≤ A) ∨ (A ≤ L₁ ∧ L₁ ≤ 0)) :
    ∀ s, hasAltFrom 0 m A B s η' → hasAltFrom (firstHit m L₁ η') m A B s η'
  | 0, _ => trivial
  | _ + 1, ⟨t, _, htm, hA, hrest⟩ => by
    have hhit : ∃ u ≤ t, wordWalk m u η' = L₁ := by
      rcases hL₁A with ⟨h0, hLA⟩ | ⟨hAL, h0⟩
      · exact exists_eq_of_unit_step (f := fun k ↦ wordWalk m k η') (a := L₁) (r := t)
          (by simp [h0]) (by omega) (fun j _ ↦ abs_wordWalk_succ_sub_le_one m j η')
      · obtain ⟨u, hut, hu⟩ := exists_eq_of_unit_step (f := fun k ↦ -wordWalk m k η')
          (a := -L₁) (r := t) (by simp; omega) (by omega) (fun j _ ↦ by
            have hstep := abs_wordWalk_succ_sub_le_one m j η'
            rw [show -wordWalk m (j + 1) η' - -wordWalk m j η' =
              -(wordWalk m (j + 1) η' - wordWalk m j η') by ring, abs_neg]
            exact hstep)
        exact ⟨u, hut, by omega⟩
    rcases hhit with ⟨u, hut, hu⟩
    have hum : u ≤ m := hut.trans htm
    have hτu : firstHit m L₁ η' ≤ u := by
      by_contra hgt
      exact (firstHit_spec ⟨u, hum, hu⟩).2.2 u (by omega) hu
    exact ⟨t, hτu.trans hut, htm, hA, hrest⟩

private lemma card_altTargetSet_succ {m : ℕ} {E L₁ L₂ : ℤ}
    (hbetween : (0 ≤ L₁ ∧ L₁ ≤ 2 * L₁ - E) ∨ (2 * L₁ - E ≤ L₁ ∧ L₁ ≤ 0))
    (hL₂between : (0 ≤ L₁ ∧ L₁ ≤ 2 * L₁ - L₂) ∨ (2 * L₁ - L₂ ≤ L₁ ∧ L₁ ≤ 0)) (s : ℕ) :
    (altTargetSet m E L₁ L₂ (s + 1)).card =
      (altTargetSet m (2 * L₁ - E) (2 * L₁ - L₂) L₁ s).card := by
  refine card_bij (fun η _ ↦ reflectFirst m L₁ η) ?_ ?_ ?_
  · intro η hη
    rcases (mem_altTargetSet.mp hη).2 with ⟨t, _, htm, hW₁, hrest⟩
    have hhit : ∃ t' ≤ m, wordWalk m t' η = L₁ := ⟨t, htm, hW₁⟩
    rcases firstHit_spec hhit with ⟨hτm, _, hlt⟩
    have hτt : firstHit m L₁ η ≤ t := by
      by_contra hgt; exact hlt t (by omega) hW₁
    have hE' : wordWalk m m (reflectFirst m L₁ η) = 2 * L₁ - E := by
      rw [wordWalk_reflectFirst_of_ge hhit hτm, (mem_altTargetSet.mp hη).1]
    have hrest' := (hasAltFrom_reflectFirst_iff hhit s t L₂ L₁ hτt).mp hrest
    have hzero : hasAltFrom 0 m (2 * L₁ - L₂) L₁ s (reflectFirst m L₁ η) := by
      simpa only [show 2 * L₁ - L₁ = L₁ by ring] using
        hasAltFrom_mono (Nat.zero_le t) (2 * L₁ - L₂) (2 * L₁ - L₁) s _ hrest'
    exact mem_altTargetSet.mpr ⟨hE', hzero⟩
  · intro η₁ hη₁ η₂ hη₂ heq
    rcases (mem_altTargetSet.mp hη₁).2 with ⟨t₁, _, htm₁, hW₁, _⟩
    rcases (mem_altTargetSet.mp hη₂).2 with ⟨t₂, _, htm₂, hW₂, _⟩
    rw [← reflectFirst_involutive (⟨t₁, htm₁, hW₁⟩ : ∃ t ≤ m, wordWalk m t η₁ = L₁),
      ← reflectFirst_involutive (⟨t₂, htm₂, hW₂⟩ : ∃ t ≤ m, wordWalk m t η₂ = L₁), heq]
  · intro η' hη'
    rcases mem_altTargetSet.mp hη' with ⟨hE', hrest'⟩
    have hhit' : ∃ t ≤ m, wordWalk m t η' = L₁ := exists_hit_of_between η' hE' hbetween
    rcases firstHit_spec hhit' with ⟨hτm, hWτ', _⟩
    set η := reflectFirst m L₁ η'
    have hinv : reflectFirst m L₁ η = η' := reflectFirst_involutive hhit'
    have hE : wordWalk m m η = E := by
      have h1 := wordWalk_reflectFirst_of_ge hhit' hτm
      rw [hE'] at h1
      linarith
    have hWτ : wordWalk m (firstHit m L₁ η') η = L₁ := by
      rw [wordWalk_reflectFirst_of_le le_rfl, hWτ']
    have hrest : hasAltFrom (firstHit m L₁ η') m L₂ L₁ s η := by
      have h1 := (hasAltFrom_reflectFirst_iff hhit' s (firstHit m L₁ η') (2 * L₁ - L₂) L₁ le_rfl).mp
        (hasAltFrom_zero_to_firstHit hL₂between s hrest')
      simpa only [show 2 * L₁ - (2 * L₁ - L₂) = L₂ by ring,
        show 2 * L₁ - L₁ = L₁ by ring] using h1
    exact ⟨η, mem_altTargetSet.mpr ⟨hE, firstHit m L₁ η', Nat.zero_le _, hτm, hWτ, hrest⟩, hinv⟩

private lemma card_targetSet_eq_intChoose (m : ℕ) (r A B : ℤ) :
    ((altTargetSet m ((m : ℤ) - 2 * r) A B 0).card : ℤ) = intChoose m r := by
  classical
  have hset : altTargetSet m ((m : ℤ) - 2 * r) A B 0 =
      univ.filter fun η : Fin m → Bool ↦ (#{j : Fin m | η j = true} : ℤ) = (m : ℤ) - r := by
    ext η
    rw [mem_altTargetSet]
    simp only [hasAltFrom, and_true, mem_filter, mem_univ, true_and, wordWalk, binaryWalkPos_end]
    omega
  rw [hset, ← intChoose_sub m r]
  by_cases hr0 : 0 ≤ (m : ℤ) - r
  · by_cases hrm : (m : ℤ) - r ≤ m
    · rw [intChoose_of_nonneg m hr0]
      have hnat : univ.filter (fun η : Fin m → Bool ↦
          (#{j : Fin m | η j = true} : ℤ) = (m : ℤ) - r) =
          univ.filter (fun η : Fin m → Bool ↦
            #{j : Fin m | η j = true} = ((m : ℤ) - r).toNat) := by
        ext η; simp only [mem_filter, mem_univ, true_and]; omega
      rw [hnat]
      set k := ((m : ℤ) - r).toNat
      have heq : #(univ.filter fun η : Fin m → Bool ↦ #{j : Fin m | η j = true} = k) =
          #(powersetCard k (univ : Finset (Fin m))) := by
        refine card_bij (fun η _ ↦ univ.filter fun j : Fin m ↦ η j = true) ?_ ?_ ?_
        · intro η hη; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hη).2⟩
        · intro η₁ _ η₂ _ h
          ext j
          have hj := Finset.ext_iff.mp h j
          simp only [mem_filter, mem_univ, true_and] at hj
          cases h1 : η₁ j <;> cases h2 : η₂ j <;> simp_all
        · intro s hs
          refine ⟨fun j ↦ decide (j ∈ s), ?_, ?_⟩
          · simp [(mem_powersetCard.mp hs).2]
          · ext j; simp
      rw [heq, card_powersetCard, card_fin]
    · rw [intChoose_of_gt m (by omega)]
      have hemp : (univ.filter fun η : Fin m → Bool ↦
          (#{j : Fin m | η j = true} : ℤ) = (m : ℤ) - r) = ∅ := by
        ext η; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have hle : #{j : Fin m | η j = true} ≤ m := by
          simpa using card_filter_le (univ : Finset (Fin m)) (fun j : Fin m ↦ η j = true)
        omega
      rw [hemp, card_empty, Nat.cast_zero]
  · rw [intChoose_of_neg m (by omega)]
    have hemp : (univ.filter fun η : Fin m → Bool ↦
        (#{j : Fin m | η j = true} : ℤ) = (m : ℤ) - r) = ∅ := by
      ext η; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    rw [hemp, card_empty, Nat.cast_zero]

private lemma card_altTargetSet_iter_pos {m : ℕ} {b : ℤ} (hb : 0 < b) :
    ∀ (j k : ℕ) (E L₁ L₂ : ℤ), 0 ≤ L₁ → L₁ ≤ 2 * L₁ - E → L₁ - E ≤ b → L₁ - L₂ = b →
      (altTargetSet m E L₁ L₂ (2 * j + k)).card =
        (altTargetSet m (E + 2 * (j : ℤ) * b) (L₁ + 2 * (j : ℤ) * b)
          (L₂ + 2 * (j : ℤ) * b) k).card
  | 0, k, E, L₁, L₂, _, _, _, _ => by simp
  | j + 1, k, E, L₁, L₂, hL₁, hE, hLE, hdiff => by
    have h2L : 2 * L₁ - L₂ = L₁ + b := by linear_combination hdiff
    have h2E : 2 * (2 * L₁ - L₂) - (2 * L₁ - E) = E + 2 * b := by linear_combination 2 * hdiff
    have hL₁' : 0 ≤ 2 * L₁ - L₂ := by rw [h2L]; linarith
    have hE' : 2 * L₁ - L₂ ≤ 2 * (2 * L₁ - L₂) - (2 * L₁ - E) := by
      rw [h2E, h2L]; linarith
    have hstep :
        (altTargetSet m E L₁ L₂ (2 * (j + 1) + k)).card =
          (altTargetSet m (E + 2 * b) (L₁ + 2 * b) (L₂ + 2 * b) (2 * j + k)).card := by
      rw [show 2 * (j + 1) + k = (2 * j + k) + 2 by ring,
        card_altTargetSet_succ (Or.inl ⟨hL₁, hE⟩) (Or.inl ⟨hL₁, by rw [h2L]; linarith⟩)
          ((2 * j + k) + 1),
        card_altTargetSet_succ (Or.inl ⟨hL₁', hE'⟩)
          (Or.inl ⟨hL₁', by
            rw [show 2 * (2 * L₁ - L₂) - L₁ = L₁ + 2 * b by linear_combination 2 * hdiff, h2L]
            linarith⟩)
          (2 * j + k),
        h2E,
        show 2 * (2 * L₁ - L₂) - L₁ = L₁ + 2 * b by linear_combination 2 * hdiff,
        h2L,
        show L₁ + b = L₂ + 2 * b by linear_combination hdiff]
    rw [hstep, card_altTargetSet_iter_pos hb j k (E + 2 * b) (L₁ + 2 * b) (L₂ + 2 * b)
      (by linarith) (by linarith) (by linarith) (by linear_combination hdiff)]
    have hE1 : E + 2 * b + 2 * (j : ℤ) * b = E + 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    have hL1 : L₁ + 2 * b + 2 * (j : ℤ) * b = L₁ + 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    have hL2' : L₂ + 2 * b + 2 * (j : ℤ) * b = L₂ + 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    rw [hE1, hL1, hL2']

private lemma card_altTargetSet_iter_neg {m : ℕ} {b : ℤ} (hb : 0 < b) :
    ∀ (j k : ℕ) (E L₁ L₂ : ℤ), L₁ ≤ 0 → 2 * L₁ - E ≤ L₁ → E - L₁ ≤ b → L₂ - L₁ = b →
      (altTargetSet m E L₁ L₂ (2 * j + k)).card =
        (altTargetSet m (E - 2 * (j : ℤ) * b) (L₁ - 2 * (j : ℤ) * b)
          (L₂ - 2 * (j : ℤ) * b) k).card
  | 0, k, E, L₁, L₂, _, _, _, _ => by simp
  | j + 1, k, E, L₁, L₂, hL₁, hE, hLE, hdiff => by
    have h2L : 2 * L₁ - L₂ = L₁ - b := by linear_combination -hdiff
    have h2E : 2 * (2 * L₁ - L₂) - (2 * L₁ - E) = E - 2 * b := by linear_combination -2 * hdiff
    have hL₁' : 2 * L₁ - L₂ ≤ 0 := by rw [h2L]; linarith
    have hE' : 2 * (2 * L₁ - L₂) - (2 * L₁ - E) ≤ 2 * L₁ - L₂ := by
      rw [h2E, h2L]; linarith
    have hstep :
        (altTargetSet m E L₁ L₂ (2 * (j + 1) + k)).card =
          (altTargetSet m (E - 2 * b) (L₁ - 2 * b) (L₂ - 2 * b) (2 * j + k)).card := by
      rw [show 2 * (j + 1) + k = (2 * j + k) + 2 by ring,
        card_altTargetSet_succ (Or.inr ⟨hE, hL₁⟩) (Or.inr ⟨by rw [h2L]; linarith, hL₁⟩)
          ((2 * j + k) + 1),
        card_altTargetSet_succ (Or.inr ⟨hE', hL₁'⟩)
          (Or.inr ⟨by
            rw [show 2 * (2 * L₁ - L₂) - L₁ = L₁ - 2 * b by linear_combination -2 * hdiff, h2L]
            linarith, hL₁'⟩)
          (2 * j + k),
        h2E,
        show 2 * (2 * L₁ - L₂) - L₁ = L₁ - 2 * b by linear_combination -2 * hdiff,
        h2L,
        show L₁ - b = L₂ - 2 * b by linear_combination -hdiff]
    rw [hstep, card_altTargetSet_iter_neg hb j k (E - 2 * b) (L₁ - 2 * b) (L₂ - 2 * b)
      (by linarith) (by linarith) (by linarith) (by linear_combination hdiff)]
    have hE1 : E - 2 * b - 2 * (j : ℤ) * b = E - 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    have hL1 : L₁ - 2 * b - 2 * (j : ℤ) * b = L₁ - 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    have hL2' : L₂ - 2 * b - 2 * (j : ℤ) * b = L₂ - 2 * ((j + 1 : ℕ) : ℤ) * b := by
      push_cast; ring
    rw [hE1, hL1, hL2']

private lemma card_altSet_four (m r H : ℕ) (hE0 : 0 ≤ (m : ℤ) - 2 * (r : ℤ))
    (hEH : (m : ℤ) - 2 * (r : ℤ) ≤ (H : ℤ)) (j : ℕ) :
    let E : ℤ := (m : ℤ) - 2 * (r : ℤ)
    let b : ℤ := (H : ℤ) + 2
    ((altTargetSet m E ((H : ℤ) + 1) (-1) (2 * j + 1)).card : ℤ) =
        intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b - 1) ∧
      ((altTargetSet m E (-1) ((H : ℤ) + 1) (2 * j + 1)).card : ℤ) =
        intChoose m ((r : ℤ) - (j : ℤ) * b - 1) ∧
      ((altTargetSet m E ((H : ℤ) + 1) (-1) (2 * j + 2)).card : ℤ) =
        intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b) ∧
      ((altTargetSet m E (-1) ((H : ℤ) + 1) (2 * j + 2)).card : ℤ) =
        intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b) := by
  intro E b
  have hb : 0 < b := by dsimp [b]; omega
  have hjb : 0 ≤ 2 * (j : ℤ) * b := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_altTargetSet_iter_pos hb j 1 E ((H : ℤ) + 1) (-1) (by omega) (by omega)
        (by dsimp [E, b]; omega) (by dsimp [b]; omega),
      card_altTargetSet_succ (Or.inl ⟨by omega, by dsimp [E]; omega⟩)
        (Or.inl ⟨by omega, by dsimp [b]; omega⟩) 0]
    have hE' : 2 * ((H : ℤ) + 1 + 2 * (j : ℤ) * b) - (E + 2 * (j : ℤ) * b) =
        (m : ℤ) - 2 * ((m : ℤ) - ((r : ℤ) + ((j : ℤ) + 1) * b - 1)) := by
      dsimp [E, b]; ring
    rw [hE', card_targetSet_eq_intChoose, intChoose_sub]
  · rw [card_altTargetSet_iter_neg hb j 1 E (-1) ((H : ℤ) + 1) (by omega) (by omega)
        (by dsimp [E, b]; omega) (by dsimp [b]; omega),
      card_altTargetSet_succ (Or.inr ⟨by dsimp [E]; omega, by omega⟩)
        (Or.inr ⟨by dsimp [b]; omega, by omega⟩) 0]
    have hE' : 2 * (-1 - 2 * (j : ℤ) * b) - (E - 2 * (j : ℤ) * b) =
        (m : ℤ) - 2 * ((m : ℤ) - ((r : ℤ) - (j : ℤ) * b - 1)) := by
      dsimp [E, b]; ring
    rw [hE', card_targetSet_eq_intChoose, intChoose_sub]
  · rw [show 2 * j + 2 = 2 * (j + 1) + 0 by ring,
      card_altTargetSet_iter_pos hb (j + 1) 0 E ((H : ℤ) + 1) (-1) (by omega) (by omega)
        (by dsimp [E, b]; omega) (by dsimp [b]; omega)]
    have hE' : E + 2 * ((j + 1 : ℕ) : ℤ) * b =
        (m : ℤ) - 2 * ((r : ℤ) - ((j : ℤ) + 1) * b) := by
      dsimp [E]; ring
    rw [hE', card_targetSet_eq_intChoose]
  · rw [show 2 * j + 2 = 2 * (j + 1) + 0 by ring,
      card_altTargetSet_iter_neg hb (j + 1) 0 E (-1) ((H : ℤ) + 1) (by omega) (by omega)
        (by dsimp [E, b]; omega) (by dsimp [b]; omega)]
    have hE' : E - 2 * ((j + 1 : ℕ) : ℤ) * b =
        (m : ℤ) - 2 * ((r : ℤ) + ((j : ℤ) + 1) * b) := by
      dsimp [E]; ring
    rw [hE', card_targetSet_eq_intChoose]

private lemma hasAltFrom_pred {t₀ m : ℕ} {L₁ L₂ : ℤ} :
    ∀ s {η : Fin m → Bool}, hasAltFrom t₀ m L₁ L₂ (s + 1) η → hasAltFrom t₀ m L₁ L₂ s η
  | 0, _, _ => trivial
  | s + 1, _, ⟨t, ht₀t, htm, hL₁, hrest⟩ => ⟨t, ht₀t, htm, hL₁, hasAltFrom_pred s hrest⟩

private lemma altTargetSet_inter_eq_union (m : ℕ) (E L₁ L₂ : ℤ) (s : ℕ) :
    altTargetSet m E L₁ L₂ (s + 1) ∩ altTargetSet m E L₂ L₁ (s + 1) =
      altTargetSet m E L₁ L₂ (s + 2) ∪ altTargetSet m E L₂ L₁ (s + 2) := by
  ext η
  rw [Finset.mem_inter, Finset.mem_union, mem_altTargetSet, mem_altTargetSet,
    mem_altTargetSet, mem_altTargetSet]
  simp only [hasAltFrom]
  constructor
  · rintro ⟨⟨hE, t₁, ht₁0, ht₁m, hL₁, hr₁⟩, ⟨_, u₁, hu₁0, hu₁m, hL₂, hr₂⟩⟩
    rcases le_total t₁ u₁ with htu | hut
    · exact Or.inl ⟨hE, t₁, ht₁0, ht₁m, hL₁, u₁, htu, hu₁m, hL₂, hr₂⟩
    · exact Or.inr ⟨hE, u₁, hu₁0, hu₁m, hL₂, t₁, hut, ht₁m, hL₁, hr₁⟩
  · rintro (⟨hE, t₁, ht₁0, ht₁m, hL₁, t₂, ht₁₂, ht₂m, hL₂, hr₂⟩ |
      ⟨hE, u₁, hu₁0, hu₁m, hL₂, u₂, hu₁₂, hu₂m, hL₁, hr₁⟩)
    · have hL₂s : hasAltFrom t₁ m L₂ L₁ (s + 1) η := ⟨t₂, ht₁₂, ht₂m, hL₂, hr₂⟩
      exact ⟨⟨hE, ⟨t₁, ⟨ht₁0, ht₁m, hL₁, hasAltFrom_pred s hL₂s⟩⟩⟩,
        ⟨hE, ⟨t₂, ⟨Nat.zero_le t₂, ht₂m, hL₂, hr₂⟩⟩⟩⟩
    · have hL₁s : hasAltFrom u₁ m L₁ L₂ (s + 1) η := ⟨u₂, hu₁₂, hu₂m, hL₁, hr₁⟩
      exact ⟨⟨hE, ⟨u₂, ⟨Nat.zero_le u₂, hu₂m, hL₁, hr₁⟩⟩⟩,
        ⟨hE, ⟨u₁, ⟨hu₁0, hu₁m, hL₂, hasAltFrom_pred s hL₁s⟩⟩⟩⟩

private lemma hasAltFrom_le_sub (s : ℕ) {t₀ m : ℕ} {L₁ L₂ : ℤ} (hne : L₁ ≠ L₂)
    (ht₀ : t₀ ≤ m + 1) {η : Fin m → Bool} (halt : hasAltFrom t₀ m L₁ L₂ s η) :
    t₀ + s ≤ m + 1 := by
  induction s generalizing t₀ L₁ L₂ with
  | zero => omega
  | succ s ih =>
    rcases halt with ⟨t, ht₀t, htm, hL₁, hrest⟩
    rcases s with _ | s'
    · omega
    · rcases hrest with ⟨t', htt', ht'm, hL₂, hrest'⟩
      have hlt : t < t' := by
        rcases lt_or_eq_of_le htt' with hlt | rfl
        · exact hlt
        · exact absurd (hL₁.symm.trans hL₂) hne
      have hih := ih hne.symm (by omega) ⟨t', le_rfl, ht'm, hL₂, hrest'⟩
      omega

private lemma altTargetSet_eq_empty_of_gt {m : ℕ} {E L₁ L₂ : ℤ} (hne : L₁ ≠ L₂) {s : ℕ}
    (hs : m + 2 ≤ s) : altTargetSet m E L₁ L₂ s = ∅ := by
  ext η
  rw [mem_altTargetSet]
  simp only [notMem_empty, iff_false, not_and]
  intro _ halt
  have hle := hasAltFrom_le_sub s hne (Nat.zero_le _) halt
  omega

private lemma card_altUnion_telescope (m : ℕ) (E L₁ L₂ : ℤ) :
    ∀ N : ℕ,
      ((altTargetSet m E L₁ L₂ 1 ∪ altTargetSet m E L₂ L₁ 1).card : ℤ) -
          (-1 : ℤ) ^ N *
            ((altTargetSet m E L₁ L₂ (N + 1) ∪ altTargetSet m E L₂ L₁ (N + 1)).card : ℤ) =
        ∑ s ∈ range N, (-1 : ℤ) ^ s *
          (((altTargetSet m E L₁ L₂ (s + 1)).card : ℤ) +
            ((altTargetSet m E L₂ L₁ (s + 1)).card : ℤ))
  | 0 => by simp only [pow_zero, one_mul, zero_add, range_zero, sum_empty]; ring
  | N + 1 => by
    rw [sum_range_succ, ← card_altUnion_telescope m E L₁ L₂ N]
    have hci := card_union_add_card_inter
      (altTargetSet m E L₁ L₂ (N + 1)) (altTargetSet m E L₂ L₁ (N + 1))
    rw [altTargetSet_inter_eq_union] at hci
    have hciZ : ((altTargetSet m E L₁ L₂ (N + 1) ∪ altTargetSet m E L₂ L₁ (N + 1)).card : ℤ) +
        ((altTargetSet m E L₁ L₂ (N + 2) ∪ altTargetSet m E L₂ L₁ (N + 2)).card : ℤ) =
        ((altTargetSet m E L₁ L₂ (N + 1)).card : ℤ) +
          ((altTargetSet m E L₂ L₁ (N + 1)).card : ℤ) := by exact_mod_cast hci
    have hpow : (-1 : ℤ) ^ (N + 1) = -((-1 : ℤ) ^ N) := by ring
    rw [hpow]
    linear_combination (-1 : ℤ) ^ N * hciZ

private lemma boxWords_eq_sdiff (m r H : ℕ) (hE0 : 0 ≤ (m : ℤ) - 2 * (r : ℤ)) :
    boxWords m r H =
      altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) 0 0 0 \
        (altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) 1 ∪
          altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) 1) := by
  ext η
  dsimp [boxWords]
  rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
    mem_altTargetSet, mem_altTargetSet, mem_altTargetSet]
  simp only [mem_univ, true_and, hasAltFrom, and_true, not_or]
  have hcard : #{j : Fin m | η j = true} = m - r ↔
      wordWalk m m η = (m : ℤ) - 2 * (r : ℤ) := by
    rw [wordWalk, binaryWalkPos_end]
    have hle : #{j : Fin m | η j = true} ≤ m := by
      simpa using card_filter_le (univ : Finset (Fin m)) (fun j : Fin m ↦ η j = true)
    omega
  rw [hcard]
  refine ⟨fun ⟨hend, hbox⟩ ↦ ⟨hend, fun ⟨_, t, _, htm, htH⟩ ↦ ?_, fun ⟨_, t, _, htm, ht1⟩ ↦ ?_⟩,
    fun ⟨hend, hnoH, hno1⟩ ↦ ⟨hend, fun t htm ↦ ?_⟩⟩
  · have := (hbox t htm).2; omega
  · have := (hbox t htm).1; omega
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      obtain ⟨u, hut, hu⟩ := exists_eq_of_unit_step (f := fun k ↦ -wordWalk m k η) (a := 1) (r := t)
        (by simp) (by omega) (fun j _ ↦ by
          have hstep := abs_wordWalk_succ_sub_le_one m j η
          rw [show -wordWalk m (j + 1) η - -wordWalk m j η =
            -(wordWalk m (j + 1) η - wordWalk m j η) by ring, abs_neg]
          exact hstep)
      exact hno1 ⟨hend, u, Nat.zero_le u, hut.trans htm, by omega⟩
    · by_contra hgt
      obtain ⟨u, hut, hu⟩ := exists_eq_of_unit_step (f := fun k ↦ wordWalk m k η)
        (a := (H : ℤ) + 1) (r := t) (by simp; omega) (by omega)
        (fun j _ ↦ abs_wordWalk_succ_sub_le_one m j η)
      exact hnoH ⟨hend, u, Nat.zero_le u, hut.trans htm, hu⟩

private lemma altUnion_subset_target (m : ℕ) (E L₁ L₂ : ℤ) :
    altTargetSet m E L₁ L₂ 1 ∪ altTargetSet m E L₂ L₁ 1 ⊆ altTargetSet m E 0 0 0 := by
  intro η hη
  simp only [mem_union, mem_altTargetSet, hasAltFrom, and_true] at hη ⊢
  rcases hη with ⟨hE, _⟩ | ⟨hE, _⟩ <;> exact hE

/-- Exact two-barrier alternating reflection identity expressing `#(boxWords m r (m - 2 * r))`
as a finite sum of second differences `Δ2Choose m (r - j * (m - 2 * r + 2))`. -/
theorem card_boxWords_eq_sum_secondDiff (m r : ℕ) (hr : r ≤ m / 2) :
    ((boxWords m r (m - 2 * r)).card : ℤ) =
      ∑ j ∈ range (m + 2), Δ2Choose m (r - (j : ℤ) * ((m - 2 * r : ℕ) + 2)) := by
  set H := m - 2 * r
  have hE0 : 0 ≤ (m : ℤ) - 2 * (r : ℤ) := by omega
  have hEH : (m : ℤ) - 2 * (r : ℤ) ≤ (H : ℤ) := by dsimp [H]; omega
  rw [boxWords_eq_sdiff m r H hE0,
    card_sdiff_of_subset (altUnion_subset_target m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1)),
    Nat.cast_sub (card_le_card (altUnion_subset_target m _ _ _)),
    card_targetSet_eq_intChoose]
  have htel := card_altUnion_telescope m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * (m + 2))
  have hemp1 : altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * (m + 2) + 1) = ∅ :=
    altTargetSet_eq_empty_of_gt (by omega) (by omega)
  have hemp2 : altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (2 * (m + 2) + 1) = ∅ :=
    altTargetSet_eq_empty_of_gt (by omega) (by omega)
  rw [hemp1, hemp2, union_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero] at htel
  rw [htel]
  have hpair : ∀ N : ℕ,
      ∑ s ∈ range (2 * N), (-1 : ℤ) ^ s *
        (((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (s + 1)).card : ℤ) +
          ((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (s + 1)).card : ℤ)) =
      ∑ j ∈ range N,
        ((((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * j + 1)).card : ℤ) +
            ((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (2 * j + 1)).card : ℤ)) -
          (((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * j + 2)).card : ℤ) +
          ((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (2 * j + 2)).card : ℤ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, sum_range_succ, sum_range_succ,
        sum_range_succ, ih]
      have hp1 : (-1 : ℤ) ^ (2 * N) = 1 := Even.neg_one_pow ⟨N, by ring⟩
      have hp2 : (-1 : ℤ) ^ (2 * N + 1) = -1 := Odd.neg_one_pow ⟨N, rfl⟩
      rw [hp1, hp2]
      ring
  rw [hpair (m + 2)]
  set b : ℤ := (H : ℤ) + 2
  have hb_eq : b = (m : ℤ) - 2 * (r : ℤ) + 2 := by dsimp [b, H]; omega
  have hfour : ∀ j ∈ range (m + 2),
      ((((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * j + 1)).card : ℤ) +
          ((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (2 * j + 1)).card : ℤ)) -
        (((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) ((H : ℤ) + 1) (-1) (2 * j + 2)).card : ℤ) +
          ((altTargetSet m ((m : ℤ) - 2 * (r : ℤ)) (-1) ((H : ℤ) + 1) (2 * j + 2)).card : ℤ))) =
      (intChoose m ((r : ℤ) - (j : ℤ) * b - 1) - intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b)) -
        (intChoose m ((r : ℤ) - (j : ℤ) * b - 2) - intChoose m ((r : ℤ) - (j : ℤ) * b - 1)) := by
    intro j _
    rcases card_altSet_four m r H hE0 hEH j with ⟨h1, h2, h3, h4⟩
    change _ = intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b - 1) at h1
    change _ = intChoose m ((r : ℤ) - (j : ℤ) * b - 1) at h2
    change _ = intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b) at h3
    change _ = intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b) at h4
    rw [h1, h2, h3, h4]
    have hsym1 : intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b - 1) =
        intChoose m ((r : ℤ) - (j : ℤ) * b - 1) := by
      rw [← intChoose_sub m ((r : ℤ) + ((j : ℤ) + 1) * b - 1)]
      congr 1; rw [hb_eq]; ring
    have hsym2 : intChoose m ((r : ℤ) + ((j : ℤ) + 1) * b) =
        intChoose m ((r : ℤ) - (j : ℤ) * b - 2) := by
      rw [← intChoose_sub m ((r : ℤ) + ((j : ℤ) + 1) * b)]
      congr 1; rw [hb_eq]; ring
    rw [hsym1, hsym2]
    ring
  rw [sum_congr rfl hfour, sum_sub_distrib]
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hvanish : intChoose m ((r : ℤ) - ((m + 2 : ℕ) : ℤ) * b) = 0 := by
    apply intChoose_of_neg
    push_cast
    have hmul : ((m : ℤ) + 2) * 2 ≤ ((m : ℤ) + 2) * b :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    omega
  have hshift :
      ∑ j ∈ range (m + 2),
        (intChoose m ((r : ℤ) - (j : ℤ) * b - 1) - intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b)) =
      intChoose m r -
        ∑ j ∈ range (m + 2), (intChoose m ((r : ℤ) - (j : ℤ) * b) -
          intChoose m ((r : ℤ) - (j : ℤ) * b - 1)) := by
    have hsplit : ∑ j ∈ range (m + 2),
        (intChoose m ((r : ℤ) - (j : ℤ) * b - 1) - intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b)) =
        (∑ j ∈ range (m + 2), intChoose m ((r : ℤ) - (j : ℤ) * b - 1)) -
          ∑ j ∈ range (m + 2), intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b) :=
      sum_sub_distrib _ _
    have hshift2 :
        (∑ j ∈ range (m + 2), intChoose m ((r : ℤ) - (j : ℤ) * b)) +
          intChoose m ((r : ℤ) - ((m + 2 : ℕ) : ℤ) * b) =
        intChoose m r + ∑ j ∈ range (m + 2), intChoose m ((r : ℤ) - ((j : ℤ) + 1) * b) := by
      have h1 := sum_range_succ (fun j ↦ intChoose m ((r : ℤ) - (j : ℤ) * b)) (m + 2)
      have h2 := sum_range_succ' (fun j ↦ intChoose m ((r : ℤ) - (j : ℤ) * b)) (m + 2)
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at h2
      linarith
    rw [hsplit, sum_sub_distrib, hvanish] at *
    linarith
  rw [hshift, sub_sub, sub_sub_cancel, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp [Δ2Choose, b]
  ring

end TwoBarrierCounting

end Papers.arxiv_2310_16657
