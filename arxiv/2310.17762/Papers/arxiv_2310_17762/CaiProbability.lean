module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.CaiDecider
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.BitString.AffineHash.Word
import CslibFrontier.Probability.PairwiseIndependentHash
import Mathlib.Tactic.Ring

/-!
# Soundness and Failure-Probability Analysis of Cai's Protocol

Proves zero-error soundness (`caiDecider_sound`) and the exponential failure-probability bound
(`caiDecider_fail_count_le`) for the unified `NP^A`-oracle decider `caiDecider`.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Complexity Cslib.Probability Finset
open Turing.MultiTapeTM

/-! ### Zero-Error Soundness and Success Probability of `caiDecider` -/

private theorem caiCollectY_mem_length_and_uncovered {α : Type}
    {V : α × (List Bool × List Bool) → Bool} {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : ∀ q : CaiQuery α, encCaiQuery enc q ∈ O ↔ q ∈ caiQueryLang V)
    (a : α) (m c : ℕ) (X : List (List Bool)) (roundBits : List Bool) :
    ∀ y ∈ caiCollectY O enc a m c X roundBits,
      y.length = m ∧ ∀ x ∈ X, V (a, (x, y)) = false := by
  classical
  rw [caiCollectY_eq]
  suffices hinv : ∀ k (st : ℕ × List (List Bool)),
      (∀ y ∈ st.2, y.length = m ∧ ∀ x ∈ X, V (a, (x, y)) = false) →
      ∀ y ∈ ((fun st : ℕ × List (List Bool) =>
        let idx := st.1; let K := caiTrials m c; let r := idx / K + 1
        let seed := (listRow (caiSlotWidth m) idx roundBits).take (r * m + r)
        let isEx := decide (encCaiQuery enc (.inl ((a, m), (X, ((r, seed), [])))) ∈ O)
        let isTwo := decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (r, seed))))) ∈ O)
        let yCand := extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (r, seed))) m
        (idx + 1, if isEx && !isTwo then yCand.take m :: st.2 else st.2))^[k] st).2,
        y.length = m ∧ ∀ x ∈ X, V (a, (x, y)) = false by
    exact hinv _ (0, []) (fun _ hy => nomatch hy)
  intro k
  induction k with
  | zero => intro st hst; exact hst
  | succ k ih =>
    intro st hst
    rw [Function.iterate_succ_apply]
    apply ih
    dsimp only
    split_ifs with hcond
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyOld
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hex := (hO _).mp hcond.1
        rw [mem_caiQueryLang_inl] at hex
        obtain ⟨y₀, hy₀Len, hy₀X, hy₀H, _⟩ := hex
        set K := caiTrials m c
        set r := st.1 / K + 1
        set seed := (listRow (caiSlotWidth m) st.1 roundBits).take (r * m + r)
        have hspec := extractBitsOracle_spec (O := O) (qFun := caiQ0Enc enc)
          (b := ((a, m), (X, (r, seed)))) (m := m)
          (P := fun y => (∀ x ∈ X, V (a, (x, y)) = false) ∧ (r = 0 ∨ hashZero r m seed y = true))
          (fun pref _ => by
            simpa [caiQ0Enc_apply, mem_caiQueryLang_inl, and_assoc] using
              hO (.inl ((a, m), (X, ((r, seed), pref)))))
          ⟨y₀, hy₀Len, hy₀X, hy₀H⟩
        have htake : (extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (r, seed))) m).take m =
            extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (r, seed))) m := by
          rw [List.take_of_length_le (le_of_eq hspec.1)]
        rw [htake]
        exact ⟨hspec.1, hspec.2.1⟩
      · exact hst y hyOld
    · exact hst

/-- Zero-error soundness of `caiDecider`: whenever `V` satisfies the symmetric `S_2` witness
condition for predicate `P` at `(a, m)`, any `some b` returned by `caiDecider` is guaranteed to
agree with `P`. -/
theorem caiDecider_sound {α : Type} {V : α × (List Bool × List Bool) → Bool}
    {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : ∀ q : CaiQuery α, encCaiQuery enc q ∈ O ↔ q ∈ caiQueryLang V)
    {a : α} {m c : ℕ} {P : Prop}
    (hS2 : (P → ∃ π₁ : List Bool, π₁.length = m ∧
        ∀ π₂ : List Bool, π₂.length = m → V (a, (π₁, π₂)) = true) ∧
      (¬P → ∃ π₂ : List Bool, π₂.length = m ∧
        ∀ π₁ : List Bool, π₁.length = m → V (a, (π₁, π₂)) = false))
    (rBits : List Bool) (b : Bool)
    (hres : caiDecider O enc a m c rBits = some b) :
    b = true ↔ P := by
  classical
  let step : ℕ × (Option Bool × List (List Bool)) → ℕ × (Option Bool × List (List Bool)) :=
    fun st =>
      let stepIdx := st.1; let res := st.2.1; let X := st.2.2
      let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
      let roundBits := listRow (caiRoundLen m c) stepIdx rBits
      let Y := caiCollectY O enc a m c X roundBits
      let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
      let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
      if res.isSome then (stepIdx + 1, (res, X))
      else if !hasUncov then (stepIdx + 1, (some true, X))
      else if !hasCover then (stepIdx + 1, (some false, X))
      else (stepIdx + 1, (none, xCand.take m :: X))
  have hinv : ∀ k (st : ℕ × (Option Bool × List (List Bool))),
      (∀ x ∈ st.2.2, x.length = m) →
      (∀ b', st.2.1 = some b' → (b' = true ↔ P)) →
      (∀ x ∈ (step^[k] st).2.2, x.length = m) ∧
        (∀ b', (step^[k] st).2.1 = some b' → (b' = true ↔ P)) := by
    intro k
    induction k with
    | zero => intro st hX hR; exact ⟨hX, hR⟩
    | succ k ih =>
      intro st hX hR
      rw [Function.iterate_succ_apply]
      apply ih
      · dsimp only [step]
        split_ifs with h1 h2 h3
        · exact hX
        · exact hX
        · exact hX
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxOld
          · rw [List.length_take, length_extractBitsOracle, min_self]
          · exact hX x hxOld
      · dsimp only [step]
        split_ifs with h1 h2 h3
        · exact hR
        · intro b' hb'
          have hbt : b' = true := (Option.some.inj hb').symm
          subst hbt
          simp only [true_iff]
          by_contra hnotP
          obtain ⟨yStar, hyStarLen, hyStarAll⟩ := hS2.2 hnotP
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
          exact h2 ((hO _).mpr ⟨yStar, hyStarLen, fun x hx => hyStarAll x (hX x hx), Or.inl rfl,
            rfl⟩)
        · intro b' hb'
          have hbf : b' = false := (Option.some.inj hb').symm
          subst hbf
          simp only [Bool.false_eq_true, false_iff]
          intro hP
          obtain ⟨xStar, hxStarLen, hxStarAll⟩ := hS2.1 hP
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h3
          have hY := caiCollectY_mem_length_and_uncovered hO a m c st.2.2
            (listRow (caiRoundLen m c) st.1 rBits)
          exact h3 ((hO _).mpr ⟨xStar, hxStarLen, fun y hy => hxStarAll y (hY y hy).1, rfl⟩)
        · intro b' hb'; exact nomatch hb'
  obtain ⟨hXfin, hRfin⟩ :=
    hinv (m + 1) (0, (none, [])) (fun _ h => nomatch h) (fun _ h => nomatch h)
  rw [caiDecider_eq] at hres
  change (let finalSt := step^[m + 1] (0, (none, []))
    let res := finalSt.2.1; let X := finalSt.2.2
    if res.isSome then res
    else if !(decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)) then some true
    else none) = some b at hres
  dsimp only at hres
  split_ifs at hres with h1 h2
  · exact hRfin b hres
  · have hbt : b = true := (Option.some.inj hres).symm
    subst hbt
    simp only [true_iff]
    by_contra hnotP
    obtain ⟨yStar, hyStarLen, hyStarAll⟩ := hS2.2 hnotP
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact h2 ((hO _).mpr ⟨yStar, hyStarLen, fun x hx => hyStarAll x (hXfin x hx), Or.inl rfl, rfl⟩)

/-- If a round's affine-hash trial `(r, seed)` isolates a unique `y ∈ B(X)` and that `y` is in `G`,
then `List.ofFn y` is added to `caiCollectY`. -/
private theorem mem_caiCollectY_of_unique {α : Type}
    {V : α × (List Bool × List Bool) → Bool} {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : ∀ q : CaiQuery α, encCaiQuery enc q ∈ O ↔ q ∈ caiQueryLang V)
    (a : α) (m c : ℕ) (X : List (List Bool)) (roundBits : List Bool)
    (rIdx : Fin (m + 1)) (j : Fin (caiTrials m c)) (yStar : BitString m)
    (huniq : (∀ x ∈ X, V (a, (x, List.ofFn yStar)) = false) ∧
      hashZero (rIdx.val + 1) m
        ((listRow (caiSlotWidth m) (rIdx.val * caiTrials m c + j.val) roundBits).take
          ((rIdx.val + 1) * m + (rIdx.val + 1))) (List.ofFn yStar) = true ∧
      ∀ y : BitString m, (∀ x ∈ X, V (a, (x, List.ofFn y)) = false) →
        hashZero (rIdx.val + 1) m
          ((listRow (caiSlotWidth m) (rIdx.val * caiTrials m c + j.val) roundBits).take
            ((rIdx.val + 1) * m + (rIdx.val + 1))) (List.ofFn y) = true →
        y = yStar) :
    List.ofFn yStar ∈ caiCollectY O enc a m c X roundBits := by
  classical
  let K := caiTrials m c
  let idx0 := rIdx.val * K + j.val
  have hidx0Lt : idx0 < (m + 1) * K := by
    calc idx0 = rIdx.val * K + j.val := rfl
      _ < rIdx.val * K + K := Nat.add_lt_add_left j.isLt _
      _ = (rIdx.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (m + 1) * K := Nat.mul_le_mul_right K (by omega)
  let step : ℕ × List (List Bool) → ℕ × List (List Bool) := fun st =>
    let idx := st.1; let r := idx / K + 1
    let seed := (listRow (caiSlotWidth m) idx roundBits).take (r * m + r)
    let isEx := decide (encCaiQuery enc (.inl ((a, m), (X, ((r, seed), [])))) ∈ O)
    let isTwo := decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (r, seed))))) ∈ O)
    let yCand := extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (r, seed))) m
    (idx + 1, if isEx && !isTwo then yCand.take m :: st.2 else st.2)
  have hfst : ∀ k, (step^[k] (0, [])).1 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg (· + 1) ih
  have hmono : ∀ k st y, y ∈ st.2 → y ∈ (step^[k] st).2 := by
    intro k
    induction k with
    | zero => intro _ _ hy; exact hy
    | succ k ih =>
      intro st y hy
      rw [Function.iterate_succ_apply]
      apply ih
      dsimp only [step]
      split_ifs
      · exact List.mem_cons_of_mem _ hy
      · exact hy
  rw [caiCollectY_eq]
  change List.ofFn yStar ∈ (step^[((m + 1) * K)] (0, [])).2
  have hsplit : (m + 1) * K = ((m + 1) * K - (idx0 + 1)) + (idx0 + 1) := by omega
  rw [hsplit, Function.iterate_add_apply]
  apply hmono
  rw [Function.iterate_succ_apply']
  dsimp only [step]
  rw [hfst idx0]
  have hKpos : 0 < K := by dsimp only [K]; rw [caiTrials_eq]; omega
  have hrEq : idx0 / K + 1 = rIdx.val + 1 := by
    have : idx0 / K = rIdx.val := by
      simp only [idx0]
      rw [Nat.mul_comm rIdx.val K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    omega
  simp only [hrEq]
  set seed := (listRow (caiSlotWidth m) idx0 roundBits).take
    ((rIdx.val + 1) * m + (rIdx.val + 1))
  have hEx : encCaiQuery enc (.inl ((a, m), (X, ((rIdx.val + 1, seed), [])))) ∈ O :=
    (hO _).mpr ⟨List.ofFn yStar, List.length_ofFn, huniq.1, Or.inr huniq.2.1, rfl⟩
  have hNotTwo : encCaiQuery enc (.inr (.inl ((a, m), (X, (rIdx.val + 1, seed))))) ∉ O := by
    intro hmem
    obtain ⟨y₁, y₂, h1, h2, hne, ha1, ha2, hh1, hh2⟩ := (hO _).mp hmem
    have he1 : List.ofFn (ofList m y₁) = y₁ := ofFn_ofList h1
    have he2 : List.ofFn (ofList m y₂) = y₂ := ofFn_ofList h2
    have eq1 := huniq.2.2 (ofList m y₁) (by rwa [he1]) (by rwa [he1])
    have eq2 := huniq.2.2 (ofList m y₂) (by rwa [he2]) (by rwa [he2])
    exact hne (he1.symm.trans (congrArg List.ofFn (eq1.trans eq2.symm) |>.trans he2))
  have hcond : (decide (encCaiQuery enc (.inl ((a, m), (X, ((rIdx.val + 1, seed), [])))) ∈ O) &&
      !decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (rIdx.val + 1, seed))))) ∈ O)) = true := by
    simp [hEx, hNotTwo]
  rw [hcond]
  simp only [↓reduceIte]
  have hspec := extractBitsOracle_spec (O := O) (qFun := caiQ0Enc enc)
    (b := ((a, m), (X, (rIdx.val + 1, seed)))) (m := m)
    (P := fun y => (∀ x ∈ X, V (a, (x, y)) = false) ∧
      (rIdx.val + 1 = 0 ∨ hashZero (rIdx.val + 1) m seed y = true))
    (fun pref _ => by
      simpa [caiQ0Enc_apply, mem_caiQueryLang_inl, and_assoc] using
        hO (.inl ((a, m), (X, ((rIdx.val + 1, seed), pref)))))
    ⟨List.ofFn yStar, List.length_ofFn, huniq.1, Or.inr huniq.2.1⟩
  set yExt := extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (rIdx.val + 1, seed))) m
  have hyExtEq : yExt = List.ofFn yStar := by
    have he : List.ofFn (ofList m yExt) = yExt := ofFn_ofList hspec.1
    have hhz : hashZero (rIdx.val + 1) m seed (List.ofFn (ofList m yExt)) = true := by
      rcases hspec.2.2 with h0 | hh
      · omega
      · rwa [he]
    have hfn := huniq.2.2 (ofList m yExt) (by rw [he]; exact hspec.2.1) hhz
    exact he.symm.trans (congrArg List.ofFn hfn)
  have htake : yExt.take m = List.ofFn yStar := by
    rw [hyExtEq, List.take_of_length_le (by simp)]
  rw [htake]
  exact List.mem_cons_self

/-- Single-round failure bound: for any `X` with `B(X) ≠ ∅`, at most a `2 ^ (-(m + c + 2))`
fraction of single-round random strings `w : BitString (caiRoundLen m c)` fail to kill every
bad row `x` (one leaving at least half of `B(X)` uncovered). -/
private theorem caiRound_bad_count_le {α : Type}
    {V : α × (List Bool × List Bool) → Bool} {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : ∀ q : CaiQuery α, encCaiQuery enc q ∈ O ↔ q ∈ caiQueryLang V)
    (a : α) (m c : ℕ) (X : List (List Bool))
    (hBne : (univ.filter fun y : BitString m => ∀ x ∈ X, V (a, (x, List.ofFn y)) =
      false).Nonempty) :
    2 ^ (m + c + 2) *
      #{w : BitString (caiRoundLen m c) |
        ∃ x : BitString m,
          #{y : BitString m | ∀ x' ∈ X, V (a, (x', List.ofFn y)) = false} ≤
            2 * #{y : BitString m | (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
              V (a, (List.ofFn x, List.ofFn y)) = false} ∧
          ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w),
            V (a, (List.ofFn x, y)) = true} ≤
      2 ^ (caiRoundLen m c) := by
  classical
  let B : Finset (BitString m) :=
    univ.filter fun y : BitString m => ∀ x ∈ X, V (a, (x, List.ofFn y)) = false
  have hB1 : 1 ≤ #B := Finset.card_pos.mpr hBne
  have hBm : #B ≤ 2 ^ m := by
    calc #B ≤ #(univ : Finset (BitString m)) := card_le_univ B
      _ = 2 ^ m := by simp
  obtain ⟨r, hr1, hrm, hlo, hhi⟩ := exists_level_between hB1 hBm
  let rIdx : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hrVal : rIdx.val + 1 = r := by dsimp [rIdx]; omega
  let K := caiTrials m c
  let S := caiSlotWidth m
  have hrmLeS : r * m + r ≤ S := by
    dsimp only [S]; rw [caiSlotWidth_eq]
    have : r * m ≤ (m + 1) * m := Nat.mul_le_mul_right m hrm
    omega
  -- For each fixed bad row `x`, bound the number of `w` failing to kill `x`.
  have hperX : ∀ x : BitString m,
      #B ≤ 2 * #{y ∈ B | V (a, (List.ofFn x, List.ofFn y)) = false} →
      2 ^ (2 * m + c + 2) *
        #{w : BitString (caiRoundLen m c) |
          ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true} ≤
        2 ^ (caiRoundLen m c) := by
    intro x hbadX
    let G : Finset (BitString m) :=
      B.filter fun y => V (a, (List.ofFn x, List.ofFn y)) = false
    have hGB : G ⊆ B := filter_subset _ _
    let hAff : BitString (r * m + r) → BitString m → BitString r :=
      fun s y => LinearHash.affineHash (affineSeedEquiv r m s) y
    have hhAff : IsPairwiseIndependentHash hAff :=
      (LinearHash.isPairwiseIndependentHash_affineHash r m).comp_seedEquiv (affineSeedEquiv r m)
    have hiso0 := sixteen_mul_card_filter_unique_ge hhAff hGB hbadX
      (by simpa using hlo) (by simpa using hhi) (0 : BitString r)
    -- Lift from `BitString (r * m + r)` to a slot `BitString S` via `card_filter_take`.
    let IsoSlot : BitString S → Prop := fun s =>
      ∃ g ∈ G, hashZero r m ((List.ofFn s).take (r * m + r)) (List.ofFn g) = true ∧
        ∀ b ∈ B, hashZero r m ((List.ofFn s).take (r * m + r)) (List.ofFn b) = true → b = g
    have hisoSlot : 2 ^ S ≤ 16 * #{s : BitString S | IsoSlot s} := by
      have hcardEq : #{s : BitString S | IsoSlot s} =
          2 ^ (S - (r * m + r)) *
            #{s : BitString (r * m + r) |
              ∃ g ∈ G, hAff s g = 0 ∧ ∀ b ∈ B, hAff s b = 0 → b = g} := by
        have h1 := card_filter_take hrmLeS
          (fun u : List Bool => ∃ g ∈ G, hashZero r m u (List.ofFn g) = true ∧
            ∀ b ∈ B, hashZero r m u (List.ofFn b) = true → b = g)
        refine h1.trans (congrArg (2 ^ (S - (r * m + r)) * ·) ?_)
        congr 1
        ext s
        simp only [mem_filter, mem_univ, true_and, hAff, hashZero_ofFn]
      rw [hcardEq]
      have hpowS : 2 ^ S = 2 ^ (S - (r * m + r)) * 2 ^ (r * m + r) := by
        rw [← pow_add, Nat.sub_add_cancel hrmLeS]
      have hcardSeed : Fintype.card (BitString (r * m + r)) = 2 ^ (r * m + r) := by simp
      rw [hcardSeed] at hiso0
      calc 2 ^ S = 2 ^ (S - (r * m + r)) * 2 ^ (r * m + r) := hpowS
        _ ≤ 2 ^ (S - (r * m + r)) *
            (16 * #{s : BitString (r * m + r) |
              ∃ g ∈ G, hAff s g = 0 ∧ ∀ b ∈ B, hAff s b = 0 → b = g}) :=
            Nat.mul_le_mul_left _ hiso0
        _ = 16 * (2 ^ (S - (r * m + r)) *
            #{s : BitString (r * m + r) |
              ∃ g ∈ G, hAff s g = 0 ∧ ∀ b ∈ B, hAff s b = 0 → b = g}) := by ring
    have hKbound := two_pow_mul_card_filter_forall_block_le_of_sixteen
      (e := 2 * m + c + 2) (P := fun s => ¬IsoSlot s)
      (by simpa only [not_not] using hisoSlot)
    -- Show every `w` failing to kill `x` has `¬IsoSlot` in every trial `j < K` at level `rIdx`.
    let eRound : BitString (caiRoundLen m c) ≃
        (Fin (m + 1) → BitString (K * S)) :=
      (Equiv.piCongrLeft' (fun _ => Bool)
        (finCongr (Nat.mul_assoc (m + 1) K S))).trans blocksEquiv
    have hsub : #{w : BitString (caiRoundLen m c) |
          ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true} ≤
        #{w : BitString (caiRoundLen m c) |
          ∀ j : Fin K, ¬IsoSlot (block (eRound w rIdx) j)} := by
      refine card_le_card fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      intro j hiso
      obtain ⟨g, hgG, hhg, huniqB⟩ := hiso
      have hgB : g ∈ B := hGB hgG
      have hrowEq : listRow S (rIdx.val * K + j.val) (List.ofFn w) =
          List.ofFn (block (eRound w rIdx) j) := by
        have h1 := listRow_eq_ofFn (count := (m + 1) * K) S
          ⟨rIdx.val * K + j.val, by
            have : rIdx.val * K + j.val < (rIdx.val + 1) * K := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right K (by omega))⟩ (List.ofFn w)
        have hof : ofList ((m + 1) * K * S) (List.ofFn w) = w := ofList_ofFn w
        rw [h1, hof]
        refine congrArg List.ofFn (funext fun k => ?_)
        simp only [block, eRound]
        congr 1
        ext
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
        ring
      have hmemY := mem_caiCollectY_of_unique hO a m c X (List.ofFn w) rIdx j g
        ⟨(mem_filter.mp hgB).2,
          by simpa only [hrVal, S, K, ← hrowEq] using hhg,
          fun y hyX hyH => huniqB y (mem_filter.mpr ⟨mem_univ _, hyX⟩)
            (by simpa only [hrVal, S, K, hrowEq] using hyH)⟩
      have ht := hw (List.ofFn g) hmemY
      have hf : V (a, (List.ofFn x, List.ofFn g)) = false := (mem_filter.mp hgG).2
      rw [ht] at hf
      exact Bool.noConfusion hf
    -- Count `w` via `eRound` (projected onto coordinate `rIdx`).
    have hcountLevel : #{w : BitString (caiRoundLen m c) |
          ∀ j : Fin K, ¬IsoSlot (block (eRound w rIdx) j)} =
        2 ^ (m * (K * S)) * #{u : BitString (K * S) | ∀ j : Fin K, ¬IsoSlot (block u j)} := by
      rw [card_equiv eRound (s :=
        univ.filter fun w => ∀ j : Fin K, ¬IsoSlot (block (eRound w rIdx) j))
        (t := univ.filter fun f : Fin (m + 1) → BitString (K * S) =>
          ∀ j : Fin K, ¬IsoSlot (block (f rIdx) j)) (fun _ => by simp)]
      let eSplit : (Fin (m + 1) → BitString (K * S)) ≃
          BitString (K * S) × ({i : Fin (m + 1) // i ≠ rIdx} → BitString (K * S)) :=
        Equiv.piSplitAt rIdx (fun _ => BitString (K * S))
      rw [card_equiv eSplit
        (t := (univ.filter fun u : BitString (K * S) => ∀ j : Fin K, ¬IsoSlot (block u j)) ×ˢ
          (univ : Finset ({i : Fin (m + 1) // i ≠ rIdx} → BitString (K * S))))
        (fun f => by simp [eSplit])]
      rw [card_product, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        show Fintype.card {x : Fin (m + 1) // x = rIdx} = 1 from Fintype.card_unique,
        Nat.add_sub_cancel, ← pow_mul, Nat.mul_comm (K * S) m, Nat.mul_comm]
    calc 2 ^ (2 * m + c + 2) *
          #{w : BitString (caiRoundLen m c) |
            ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true}
        ≤ 2 ^ (2 * m + c + 2) *
          #{w : BitString (caiRoundLen m c) |
            ∀ j : Fin K, ¬IsoSlot (block (eRound w rIdx) j)} := Nat.mul_le_mul_left _ hsub
      _ = 2 ^ (m * (K * S)) *
          (2 ^ (2 * m + c + 2) *
            #{u : BitString (K * S) | ∀ j : Fin K, ¬IsoSlot (block u j)}) := by
          rw [hcountLevel]; ring
      _ ≤ 2 ^ (m * (K * S)) * 2 ^ (K * S) := Nat.mul_le_mul_left _ hKbound
      _ = 2 ^ (caiRoundLen m c) := by
          rw [← pow_add]
          congr 1
          rw [caiRoundLen_eq]
          change m * (K * S) + K * S = (m + 1) * K * S
          ring
  -- Union bound over all `2 ^ m` rows `x : BitString m`.
  let BadW : BitString m → Finset (BitString (caiRoundLen m c)) := fun x =>
    univ.filter fun w =>
      #B ≤ 2 * #{y ∈ B | V (a, (List.ofFn x, List.ofFn y)) = false} ∧
      ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true
  have hcov : (univ.filter fun w : BitString (caiRoundLen m c) =>
        ∃ x : BitString m,
          #B ≤ 2 * #{y : BitString m | (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
            V (a, (List.ofFn x, List.ofFn y)) = false} ∧
          ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true) ⊆
      univ.biUnion BadW := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨x, hx1, hx2⟩ := hw
    refine mem_biUnion.mpr ⟨x, mem_univ x, mem_filter.mpr ⟨mem_univ w, ?_, hx2⟩⟩
    simpa only [B, filter_filter] using hx1
  have hunion : #{w : BitString (caiRoundLen m c) |
        ∃ x : BitString m,
          #B ≤ 2 * #{y : BitString m | (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
            V (a, (List.ofFn x, List.ofFn y)) = false} ∧
          ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true} ≤
      ∑ x : BitString m, #(BadW x) :=
    (card_le_card hcov).trans card_biUnion_le
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos m)
  calc 2 ^ m * (2 ^ (m + c + 2) * #{w : BitString (caiRoundLen m c) |
          ∃ x : BitString m,
            #B ≤ 2 * #{y : BitString m | (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
              V (a, (List.ofFn x, List.ofFn y)) = false} ∧
            ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true})
      ≤ 2 ^ (2 * m + c + 2) * ∑ x : BitString m, #(BadW x) := by
        rw [← mul_assoc, ← pow_add, show m + (m + c + 2) = 2 * m + c + 2 by omega]
        exact Nat.mul_le_mul_left _ hunion
    _ = ∑ x : BitString m, 2 ^ (2 * m + c + 2) * #(BadW x) := Finset.mul_sum _ _ _
    _ ≤ ∑ _x : BitString m, 2 ^ (caiRoundLen m c) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : #B ≤ 2 * #{y ∈ B | V (a, (List.ofFn x, List.ofFn y)) = false}
        · have hsubB : BadW x ⊆ univ.filter fun w =>
              ∀ y ∈ caiCollectY O enc a m c X (List.ofFn w), V (a, (List.ofFn x, y)) = true :=
            fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩
          exact (Nat.mul_le_mul_left _ (card_le_card hsubB)).trans (hperX x hx)
        · have hempty : BadW x = ∅ := by
            ext w; simp [BadW, hx]
          simp [hempty]
    _ = 2 ^ m * 2 ^ (caiRoundLen m c) := by simp

/-- **Main failure-probability bound for `caiDecider`**: at most a `2 ^ (-(c + 2))` fraction of
random strings of length `caiTotalLen m c` return `none`. -/
theorem caiDecider_fail_count_le {α : Type}
    {V : α × (List Bool × List Bool) → Bool} {O : Set (List Bool)} {enc : α ↪ List Bool}
    (hO : ∀ q : CaiQuery α, encCaiQuery enc q ∈ O ↔ q ∈ caiQueryLang V)
    (a : α) (m c : ℕ) :
    2 ^ (c + 2) *
      #{w : BitString (caiTotalLen m c) | caiDecider O enc a m c (List.ofFn w) = none} ≤
      2 ^ (caiTotalLen m c) := by
  classical
  let R := caiRoundLen m c
  let Bset : List (List Bool) → Finset (BitString m) :=
    fun X => univ.filter fun y : BitString m => ∀ x ∈ X, V (a, (x, List.ofFn y)) = false
  let oneRound : List (List Bool) → List Bool → Option Bool × List (List Bool) :=
    fun X roundBits =>
      let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
      let Y := caiCollectY O enc a m c X roundBits
      let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
      let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
      if !hasUncov then (some true, X)
      else if !hasCover then (some false, X)
      else (none, xCand.take m :: X)
  let runRounds : ℕ → List (List Bool) → List Bool → Option Bool × List (List Bool) :=
    Nat.rec (fun X _ => (none, X)) fun _ ih X bits =>
      let (res, X') := oneRound X (bits.take R)
      if res.isSome then (res, X')
      else ih X' (bits.drop R)
  -- Express `caiDecider` in terms of `runRounds (m + 1) []`.
  have hrunEq : ∀ (k : ℕ) (stepIdx : ℕ) (res : Option Bool) (X : List (List Bool))
      (rBits : List Bool), (stepIdx + k) * R ≤ rBits.length →
      ((fun st : ℕ × (Option Bool × List (List Bool)) =>
          let sIdx := st.1; let rs := st.2.1; let Xs := st.2.2
          let (r', X') := oneRound Xs (listRow R sIdx rBits)
          if rs.isSome then (sIdx + 1, (rs, Xs)) else (sIdx + 1, (r', X')))^[k]
        (stepIdx, (res, X))).2 =
        if res.isSome then (res, X)
        else runRounds k X (rBits.drop (stepIdx * R)) := by
    intro k
    induction k with
    | zero =>
      intro stepIdx res X rBits _
      cases res <;> simp [runRounds]
    | succ k ih =>
      intro stepIdx res X rBits hLen
      rw [Function.iterate_succ_apply]
      have hLen' : (stepIdx + 1 + k) * R ≤ rBits.length := by
        have : stepIdx + 1 + k = stepIdx + (k + 1) := by omega
        rwa [this]
      by_cases h : res.isSome
      · simp only [h, ↓reduceIte]
        rw [ih (stepIdx + 1) res X rBits hLen']
        simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [ih (stepIdx + 1) _ _ rBits hLen']
        have hstepR : stepIdx * R + R ≤ rBits.length := by
          have : (stepIdx + 1) * R ≤ (stepIdx + (k + 1)) * R :=
            Nat.mul_le_mul_right R (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have hrow : listRow R stepIdx rBits = (rBits.drop (stepIdx * R)).take R := by
          refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
          have hiR : i < R := by simpa using hi₁
          rw [getElem_listRow hiR, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
          rfl
        have hdrop : rBits.drop ((stepIdx + 1) * R) = (rBits.drop (stepIdx * R)).drop R := by
          rw [List.drop_drop, Nat.add_mul, Nat.one_mul]
        simp only [runRounds, hrow, hdrop]
  -- Define the failure predicate `hasBadRound`: some round fails to strictly halve `#(Bset X)`.
  let hasBadRound : ℕ → List (List Bool) → List Bool → Bool :=
    Nat.rec (fun _ _ => false) fun _ ih X bits =>
      let res := (oneRound X (bits.take R)).1
      let X' := (oneRound X (bits.take R)).2
      res.isNone && (decide (#(Bset X) ≤ 2 * #(Bset X')) || ih X' (bits.drop R))
  -- If no round is bad and the decider has not halted after `k` rounds, `Bset` shrank by `2 ^ k`.
  have hhalve : ∀ (k : ℕ) (X : List (List Bool)) (bits : List Bool),
      hasBadRound k X bits = false → (runRounds k X bits).1 = none →
      2 ^ k * #(Bset (runRounds k X bits).2) ≤ #(Bset X) ∧
        (1 ≤ k → 0 < #(Bset X) → 2 ^ k * #(Bset (runRounds k X bits).2) < #(Bset X)) := by
    intro k
    induction k with
    | zero =>
      intro X bits _ _
      exact ⟨by simp [runRounds], fun hk => by omega⟩
    | succ k ih =>
      intro X bits hnot hnone
      simp only [runRounds] at hnone ⊢
      rcases h1 : oneRound X (bits.take R) with ⟨res, X'⟩
      rw [h1] at hnone
      dsimp only at hnone ⊢
      cases res with
      | some b => simp at hnone
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
        change (runRounds k X' (bits.drop R)).1 = none at hnone
        change 2 ^ (k + 1) * #(Bset (runRounds k X' (bits.drop R)).2) ≤ #(Bset X) ∧
          (1 ≤ k + 1 → 0 < #(Bset X) →
            2 ^ (k + 1) * #(Bset (runRounds k X' (bits.drop R)).2) < #(Bset X))
        have hbadDef : (decide (#(Bset X) ≤ 2 * #(Bset X')) ||
            hasBadRound k X' (bits.drop R)) = false := by
          simpa only [hasBadRound, h1, Option.isNone_none, Bool.true_and] using hnot
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbadDef
        have hstrict : 2 * #(Bset X') < #(Bset X) := by omega
        have hih := (ih X' (bits.drop R) hbadDef.2 hnone).1
        have hlt : 2 ^ (k + 1) * #(Bset (runRounds k X' (bits.drop R)).2) < #(Bset X) := by
          calc 2 ^ (k + 1) * #(Bset (runRounds k X' (bits.drop R)).2)
              = 2 * (2 ^ k * #(Bset (runRounds k X' (bits.drop R)).2)) := by rw [pow_succ']; ring
            _ ≤ 2 * #(Bset X') := Nat.mul_le_mul_left 2 hih
            _ < #(Bset X) := hstrict
        exact ⟨le_of_lt hlt, fun _ _ => hlt⟩
  -- Every failure of `caiDecider` implies `hasBadRound (m + 1) [] = true`.
  have hfailImp : ∀ bits : List Bool, (m + 1) * R ≤ bits.length →
      caiDecider O enc a m c bits = none → hasBadRound (m + 1) [] bits = true := by
    intro bits hbitsLen hnone
    cases hbad : hasBadRound (m + 1) [] bits with
    | true => rfl
    | false =>
      exfalso
      have hstepEq := hrunEq (m + 1) 0 none [] bits (by simpa using hbitsLen)
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul, List.drop_zero]
        at hstepEq
      rw [caiDecider_eq] at hnone
      have hstepFunEq :
          (fun st : ℕ × (Option Bool × List (List Bool)) =>
            let stepIdx := st.1; let res := st.2.1; let X := st.2.2
            let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
            let roundBits := listRow (caiRoundLen m c) stepIdx bits
            let Y := caiCollectY O enc a m c X roundBits
            let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
            let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
            if res.isSome then (stepIdx + 1, (res, X))
            else if !hasUncov then (stepIdx + 1, (some true, X))
            else if !hasCover then (stepIdx + 1, (some false, X))
            else (stepIdx + 1, (none, xCand.take m :: X))) =
          (fun st : ℕ × (Option Bool × List (List Bool)) =>
            let sIdx := st.1; let rs := st.2.1; let Xs := st.2.2
            let (r', X') := oneRound Xs (listRow R sIdx bits)
            if rs.isSome then (sIdx + 1, (rs, Xs)) else (sIdx + 1, (r', X'))) := by
        funext st
        dsimp only [oneRound, R]
        split_ifs <;> rfl
      have hfinEq : ((fun st : ℕ × (Option Bool × List (List Bool)) =>
          let stepIdx := st.1; let res := st.2.1; let X := st.2.2
          let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
          let roundBits := listRow (caiRoundLen m c) stepIdx bits
          let Y := caiCollectY O enc a m c X roundBits
          let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
          let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
          if res.isSome then (stepIdx + 1, (res, X))
          else if !hasUncov then (stepIdx + 1, (some true, X))
          else if !hasCover then (stepIdx + 1, (some false, X))
          else (stepIdx + 1, (none, xCand.take m :: X)))^[m + 1] (0, (none, []))).2 =
          runRounds (m + 1) [] bits := by
        rw [hstepFunEq]
        exact hstepEq
      set finalSt := (fun st : ℕ × (Option Bool × List (List Bool)) =>
          let stepIdx := st.1; let res := st.2.1; let X := st.2.2
          let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
          let roundBits := listRow (caiRoundLen m c) stepIdx bits
          let Y := caiCollectY O enc a m c X roundBits
          let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
          let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
          if res.isSome then (stepIdx + 1, (res, X))
          else if !hasUncov then (stepIdx + 1, (some true, X))
          else if !hasCover then (stepIdx + 1, (some false, X))
          else (stepIdx + 1, (none, xCand.take m :: X)))^[m + 1] (0, (none, []))
      change (if finalSt.2.1.isSome then finalSt.2.1
        else if !decide (encCaiQuery enc (.inl ((a, m), (finalSt.2.2, ((0, []), [])))) ∈ O) then
          some true
        else none) = none at hnone
      rw [hfinEq] at hnone
      split_ifs at hnone with h1 h2
      · cases hr : (runRounds (m + 1) [] bits).1 with
        | none => simp [hr] at h1
        | some b => rw [hr] at hnone; exact nomatch hnone
      · have hrNone : (runRounds (m + 1) [] bits).1 = none := Option.not_isSome_iff_eq_none.mp h1
        have huncov : encCaiQuery enc
            (.inl ((a, m), ((runRounds (m + 1) [] bits).2, ((0, []), [])))) ∈ O := by
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using h2
        obtain ⟨y, hyLen, hyX, _, _⟩ := (hO _).mp huncov
        have hyMem : ofList m y ∈ Bset (runRounds (m + 1) [] bits).2 := by
          simp only [Bset, mem_filter, mem_univ, true_and, ofFn_ofList hyLen]
          exact hyX
        have hposFin : 1 ≤ #(Bset (runRounds (m + 1) [] bits).2) :=
          Finset.card_pos.mpr ⟨ofList m y, hyMem⟩
        have hpos0 : 0 < #(Bset []) := by
          have : #(Bset []) = 2 ^ m := by simp [Bset]
          rw [this]; exact Nat.two_pow_pos m
        have hlt := (hhalve (m + 1) [] bits hbad hrNone).2 (by omega) hpos0
        have hB0 : #(Bset []) = 2 ^ m := by simp [Bset]
        rw [hB0] at hlt
        have hge : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * #(Bset (runRounds (m + 1) [] bits).2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
        omega
  -- Single-step bound on `oneRound`: bad `u : BitString R` have density `≤ 2 ^ (-(m + c + 2))`.
  have honeBad : ∀ X : List (List Bool),
      2 ^ (m + c + 2) *
        #{u : BitString R | (oneRound X (List.ofFn u)).1 = none ∧
          #(Bset X) ≤ 2 * #(Bset (oneRound X (List.ofFn u)).2)} ≤ 2 ^ R := by
    intro X
    by_cases hBne : (Bset X).Nonempty
    · have hsub : #{u : BitString R | (oneRound X (List.ofFn u)).1 = none ∧
            #(Bset X) ≤ 2 * #(Bset (oneRound X (List.ofFn u)).2)} ≤
          #{u : BitString R |
            ∃ x : BitString m,
              #(Bset X) ≤ 2 * #{y : BitString m |
                (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
                V (a, (List.ofFn x, List.ofFn y)) = false} ∧
              ∀ y ∈ caiCollectY O enc a m c X (List.ofFn u),
                V (a, (List.ofFn x, y)) = true} := by
        refine card_le_card fun u hu => ?_
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        obtain ⟨hresNone, hcardGe⟩ := hu
        dsimp only [oneRound] at hresNone hcardGe
        split_ifs at hresNone hcardGe with h1 h2
        have hcov : encCaiQuery enc
            (.inr (.inr ((a, m), (caiCollectY O enc a m c X (List.ofFn u), [])))) ∈ O := by
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using h2
        obtain ⟨x₀, hx₀Len, hx₀All, _⟩ := (hO _).mp hcov
        have hspec := extractBitsOracle_spec (O := O) (qFun := caiQ2Enc enc)
          (b := ((a, m), caiCollectY O enc a m c X (List.ofFn u))) (m := m)
          (P := fun x => ∀ y ∈ caiCollectY O enc a m c X (List.ofFn u), V (a, (x, y)) = true)
          (fun pref _ => by
            simpa [caiQ2Enc_apply, mem_caiQueryLang_inr_inr] using
              hO (.inr (.inr ((a, m), (caiCollectY O enc a m c X (List.ofFn u), pref)))))
          ⟨x₀, hx₀Len, hx₀All⟩
        set xExt := extractBitsOracle O (caiQ2Enc enc)
          ((a, m), caiCollectY O enc a m c X (List.ofFn u)) m
        have htake : xExt.take m = xExt := List.take_of_length_le (le_of_eq hspec.1)
        rw [htake] at hcardGe
        refine ⟨ofList m xExt, ?_, ?_⟩
        · have heq : Bset (xExt :: X) = univ.filter fun y : BitString m =>
              (∀ x' ∈ X, V (a, (x', List.ofFn y)) = false) ∧
              V (a, (List.ofFn (ofList m xExt), List.ofFn y)) = false := by
            ext y
            simp only [Bset, mem_filter, mem_univ, true_and, List.mem_cons, forall_eq_or_imp,
              ofFn_ofList hspec.1, and_comm]
          rwa [heq] at hcardGe
        · simpa only [ofFn_ofList hspec.1] using hspec.2
      exact (Nat.mul_le_mul_left _ hsub).trans (caiRound_bad_count_le hO a m c X hBne)
    · have hempty : #{u : BitString R | (oneRound X (List.ofFn u)).1 = none ∧
          #(Bset X) ≤ 2 * #(Bset (oneRound X (List.ofFn u)).2)} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hnone, _⟩
        dsimp only [oneRound] at hnone
        have hnoUncov : encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∉ O := by
          intro hmem
          obtain ⟨y, hyLen, hyX, _, _⟩ := (hO _).mp hmem
          exact hBne ⟨ofList m y, by
            simp only [Bset, mem_filter, mem_univ, true_and, ofFn_ofList hyLen]; exact hyX⟩
        simp [hnoUncov] at hnone
      simp [hempty]
  -- Count `hasBadRound k X` by induction on `k`.
  let badSet (k : ℕ) (X : List (List Bool)) : Finset (BitString (k * R)) :=
    @Finset.filter (BitString (k * R)) (fun w => hasBadRound k X (List.ofFn w) = true)
      (fun _ => instDecidableEqBool _ _) univ
  have hcountInd : ∀ (k : ℕ) (X : List (List Bool)),
      2 ^ (m + c + 2) * #(badSet k X) ≤ k * 2 ^ (k * R) := by
    intro k
    induction k with
    | zero =>
      intro X
      simp [badSet, hasBadRound]
    | succ k ih =>
      intro X
      have hcast : (k + 1) * R = R + k * R := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      let g : List Bool → List Bool → Prop := fun u v =>
        ((oneRound X u).1.isNone &&
          (decide (#(Bset X) ≤ 2 * #(Bset (oneRound X u).2)) ||
            hasBadRound k (oneRound X u).2 v)) = true
      have hcardEq : #(badSet (k + 1) X) =
          ∑ u : BitString R,
            #{v : BitString (k * R) | g (List.ofFn u) (List.ofFn v)} := by
        have h1 : #(badSet (k + 1) X) =
            #{w : BitString (R + k * R) | g ((List.ofFn w).take R) ((List.ofFn w).drop R)} := by
          refine card_equiv (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hcast)) fun w => ?_
          simp only [badSet, mem_filter, mem_univ, true_and]
          have hof : List.ofFn (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hcast) w) =
              List.ofFn w := by
            refine List.ext_getElem (by simp [hcast]) fun i hi₁ hi₂ => ?_
            simp [Equiv.piCongrLeft'_apply]
          rw [hof]
        rw [h1, card_filter_ofFn_add R (k * R) g]
      rw [hcardEq, Finset.mul_sum]
      let badU : Finset (BitString R) :=
        univ.filter fun u => (oneRound X (List.ofFn u)).1 = none ∧
          #(Bset X) ≤ 2 * #(Bset (oneRound X (List.ofFn u)).2)
      have hsumSplit :
          ∑ u : BitString R, 2 ^ (m + c + 2) *
            #{v : BitString (k * R) | g (List.ofFn u) (List.ofFn v)} ≤
          ∑ u : BitString R,
            ((if u ∈ badU then 2 ^ (m + c + 2) * 2 ^ (k * R) else 0) + k * 2 ^ (k * R)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ badU
        · simp only [hu, ↓reduceIte]
          have hle : #{v : BitString (k * R) | g (List.ofFn u) (List.ofFn v)} ≤ 2 ^ (k * R) := by
            calc _ ≤ #(univ : Finset (BitString (k * R))) := card_le_univ _
              _ = 2 ^ (k * R) := by simp
          have := Nat.mul_le_mul_left (2 ^ (m + c + 2)) hle
          omega
        · simp only [hu, ↓reduceIte, zero_add]
          rcases Option.eq_none_or_eq_some (oneRound X (List.ofFn u)).1 with hres | ⟨b, hres⟩
          · have hnotGe : ¬(#(Bset X) ≤ 2 * #(Bset (oneRound X (List.ofFn u)).2)) := fun hge =>
              hu (mem_filter.mpr ⟨mem_univ u, hres, hge⟩)
            have hfilt : (univ.filter fun v : BitString (k * R) => g (List.ofFn u) (List.ofFn v)) =
                badSet k (oneRound X (List.ofFn u)).2 := by
              ext v
              simp [badSet, g, hres, hnotGe]
            rw [hfilt]
            exact ih (oneRound X (List.ofFn u)).2
          · have hem : #{v : BitString (k * R) | g (List.ofFn u) (List.ofFn v)} = 0 := by
              simp [g, hres]
            simp [hem]
      calc _ ≤ ∑ u : BitString R,
            ((if u ∈ badU then 2 ^ (m + c + 2) * 2 ^ (k * R) else 0) + k * 2 ^ (k * R)) := hsumSplit
        _ = (∑ u : BitString R, if u ∈ badU then 2 ^ (m + c + 2) * 2 ^ (k * R) else 0) +
            ∑ _u : BitString R, k * 2 ^ (k * R) := Finset.sum_add_distrib
        _ = (2 ^ (m + c + 2) * #badU) * 2 ^ (k * R) + 2 ^ R * (k * 2 ^ (k * R)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            simp only [Nat.cast_id]
            ring
        _ ≤ 2 ^ R * 2 ^ (k * R) + 2 ^ R * (k * 2 ^ (k * R)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (honeBad X)) _
        _ = (k + 1) * 2 ^ ((k + 1) * R) := by
            rw [hcast, pow_add]; ring
  have hsub : #{w : BitString (caiTotalLen m c) | caiDecider O enc a m c (List.ofFn w) = none} ≤
      #(badSet (m + 1) []) :=
    card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w,
      hfailImp _ (by
        change (m + 1) * R ≤ (List.ofFn (w : Fin (caiTotalLen m c) → Bool)).length
        rw [List.length_ofFn]; exact le_rfl) (mem_filter.mp hw).2⟩
  have hm1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos m)
  calc 2 ^ m * (2 ^ (c + 2) *
        #{w : BitString (caiTotalLen m c) | caiDecider O enc a m c (List.ofFn w) = none})
      = 2 ^ (m + c + 2) *
        #{w : BitString (caiTotalLen m c) | caiDecider O enc a m c (List.ofFn w) = none} := by
        rw [← mul_assoc, ← pow_add, show m + (c + 2) = m + c + 2 by omega]
    _ ≤ 2 ^ (m + c + 2) * #(badSet (m + 1) []) := Nat.mul_le_mul_left _ hsub
    _ ≤ (m + 1) * 2 ^ ((m + 1) * R) := hcountInd (m + 1) []
    _ ≤ 2 ^ m * 2 ^ (caiTotalLen m c) := Nat.mul_le_mul_right _ hm1


end Papers.arxiv_2310_17762
