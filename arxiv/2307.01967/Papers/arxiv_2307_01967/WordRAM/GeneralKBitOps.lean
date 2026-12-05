module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Bit-Packing Primitives for General `k` Strings

Provides the foundational bit-packed Word-RAM primitives shared by `GeneralKMaskProg` and
`GeneralKClassifyProg` (`main.tex:796-863`):
1. `bitWidthProg`: computes exact `ω = Nat.log 2 (n' + 2) ≥ 1` in `O(n')` time.
2. `scanBitVecProg`: scans `B[0..k)` in `O(k)` time to count zeros and locate a unique zero `i₀`.
3. `bitOrSliceProg`: bitwise ORs two `W`-word bitvectors in `3 * W` memory operations.

## Main definitions

* `Papers.arxiv_2307_01967.bitsInWord`, `bitWidthProg`, `scanBitVecProg`, `bitOrSliceProg`.

## Main results

* `bitWidthProg_realizes`, `bitWidthProg_spec`.
* `scanBitVecProg_realizes`, `scanBitVecProg_spec`.
* `bitOrSliceProg_realizes`, `bitOrSliceProg_spec`.
* `lor_lt_two_pow`, `shiftLeft_one_eq_two_pow`: bit-packing arithmetic helpers shared with
  `GeneralKMaskProg` and `GeneralKClassifyProg`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Bit-arithmetic helpers -/

public section

/-- Bitwise OR preserves strict upper bounds `2 ^ m`. -/
theorem lor_lt_two_pow {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    a ||| b < 2 ^ m :=
  Nat.or_lt_two_pow ha hb

/-- `1 <<< b = 2 ^ b`. -/
theorem shiftLeft_one_eq_two_pow (b : ℕ) : (1 : ℕ) <<< b = 2 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- Bit `r` of `1 <<< b` is `true` iff `r = b`. -/
theorem testBit_shiftLeft_one (b r : ℕ) :
    ((1 : ℕ) <<< b).testBit r = decide (r = b) := by
  rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
  by_cases h : r = b
  · subst h; simp
  · simp [h, Ne.symm h]

end

private theorem testBit_eq_false_of_lt_two_pow {x m r : ℕ} (hx : x < 2 ^ m) (hr : m ≤ r) :
    x.testBit r = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hr))

private theorem eq_of_testBit_eq_below {x y m : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ r < m, x.testBit r = y.testBit r) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < m
  · exact h r hr
  · rw [testBit_eq_false_of_lt_two_pow hx (by omega),
      testBit_eq_false_of_lt_two_pow hy (by omega)]

private theorem testBit_two_pow_sub_one (m r : ℕ) :
    (2 ^ m - 1).testBit r = decide (r < m) :=
  Nat.testBit_two_pow_sub_one m r

private theorem testBit_add_of_disjoint (r : ℕ) :
    ∀ {a b : ℕ}, (∀ k, a.testBit k = false ∨ b.testBit k = false) →
      (a + b).testBit r = (a.testBit r || b.testBit r) := by
  induction r with
  | zero =>
    intro a b h
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0 ⊢
    have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb] at h0 ⊢
  | succ r ih =>
    intro a b h
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    exact ih fun k => by simpa [Nat.testBit_succ] using h (k + 1)

public section

/-- `x < 2 ^ m` equals `2 ^ m - 1` iff all bits `< m` are `true`. -/
theorem eq_fullMask_iff {x m : ℕ} (hx : x < 2 ^ m) :
    x = 2 ^ m - 1 ↔ ∀ r < m, x.testBit r = true := by
  constructor
  · rintro rfl r hr; rw [testBit_two_pow_sub_one]; simp [hr]
  · intro hall
    refine eq_of_testBit_eq_below hx (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos) fun r hr => ?_
    rw [hall r hr, testBit_two_pow_sub_one]; simp [hr]

/-- `x < 2 ^ m` equals `0` iff all bits `< m` are `false`. -/
theorem eq_zero_iff_testBit {x m : ℕ} (hx : x < 2 ^ m) :
    x = 0 ↔ ∀ r < m, x.testBit r = false := by
  constructor
  · rintro rfl r _; simp
  · intro hall
    exact eq_of_testBit_eq_below hx (Nat.two_pow_pos m) fun r hr => by simp [hall r hr]

/-- `x < 2 ^ m` equals `2 ^ m - 1 - 2 ^ b` iff bit `b` is `false` and all other bits `< m`
are `true`. -/
theorem eq_fullMask_sub_bit_iff {x m b : ℕ} (hx : x < 2 ^ m) (hb : b < m) :
    x = 2 ^ m - 1 - 2 ^ b ↔ x.testBit b = false ∧ ∀ r < m, r ≠ b → x.testBit r = true := by
  have hle : 2 ^ b ≤ 2 ^ m - 1 := by
    have : 2 ^ b < 2 ^ m := Nat.pow_lt_pow_right (by omega) hb; omega
  let y := (2 ^ m - 1) ^^^ 2 ^ b
  have hy_bit : ∀ r, y.testBit r = (decide (r < m) ^^ decide (r = b)) := fun r => by
    dsimp only [y]
    rw [Nat.testBit_xor, testBit_two_pow_sub_one, Nat.testBit_two_pow]
    by_cases h : r = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hy_add : y + 2 ^ b = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [testBit_add_of_disjoint r (fun k => by
      rw [hy_bit, Nat.testBit_two_pow]
      by_cases hk : k = b
      · subst hk; simp [hb]
      · simp [hk, Ne.symm hk])]
    rw [hy_bit, Nat.testBit_two_pow, testBit_two_pow_sub_one]
    by_cases h : r = b
    · subst h; simp [hb]
    · simp [h, Ne.symm h]
  have hy_eq : y = 2 ^ m - 1 - 2 ^ b := by omega
  have hbit_rhs : (2 ^ m - 1 - 2 ^ b).testBit b = false ∧
      ∀ r < m, r ≠ b → (2 ^ m - 1 - 2 ^ b).testBit r = true := by
    rw [← hy_eq]
    exact ⟨by rw [hy_bit]; simp [hb], fun r hr hne => by rw [hy_bit]; simp [hr, hne]⟩
  constructor
  · rintro rfl; exact hbit_rhs
  · rintro ⟨h0, h1⟩
    have hlt_sub : 2 ^ m - 1 - 2 ^ b < 2 ^ m :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
    refine eq_of_testBit_eq_below hx hlt_sub fun r hr => ?_
    by_cases hrb : r = b
    · subst hrb; rw [h0, hbit_rhs.1]
    · rw [h1 r hr hrb, hbit_rhs.2 r hr hrb]

/-- `x < 2 ^ m` equals `2 ^ b` iff bit `b` is `true` and all other bits `< m` are `false`. -/
theorem eq_single_bit_iff {x m b : ℕ} (hx : x < 2 ^ m) (hb : b < m) :
    x = 2 ^ b ↔ x.testBit b = true ∧ ∀ r < m, r ≠ b → x.testBit r = false := by
  constructor
  · rintro rfl
    rw [← shiftLeft_one_eq_two_pow]
    exact ⟨by rw [testBit_shiftLeft_one]; simp,
      fun r _ hne => by rw [testBit_shiftLeft_one]; simp [hne]⟩
  · rintro ⟨h1, h0⟩
    refine eq_of_testBit_eq_below hx (Nat.pow_lt_pow_right (by omega) hb) fun r hr => ?_
    rw [← shiftLeft_one_eq_two_pow, testBit_shiftLeft_one]
    by_cases hrb : r = b
    · subst hrb; simp [h1]
    · simp [h0 r hr hrb, hrb]

end

private theorem add_two_lt_two_pow_succ {n : ℕ} (hn : 1 ≤ n) : n + 2 < 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]; omega

/-! ### Part 1: `bitWidthProg` — exact `ω = Nat.log 2 (n' + 2)` in `O(n')` ops -/

private def bitWidthStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read 0
  let limit := x.1 + 2
  let p := x.2.1
  let om := x.2.2
  if 2 * p ≤ limit then
    pure (2 * p, om + 1)
  else
    pure (p, om)

private abbrev BitWidthStepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  Fits w (x.1 + 2) ∧ Fits w (2 * x.2.1) ∧ Fits w (x.2.2 + 1)

private theorem bitWidthStep_realizes :
    Realizes .exact bitWidthStep (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) BitWidthStepSafe (fun _ _ => 0) := by
  unfold bitWidthStep
  realize
  all_goals
    rcases h with ⟨hl, hp, ho⟩
    first | exact hl | exact hp | exact ho | exact hl.of_le (by omega)

private theorem one_le_memoryCost_bitWidthStep (x : ℕ × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (bitWidthStep x) s := by
  unfold bitWidthStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(n')` Word-RAM kernel computing exact `ω = Nat.log 2 (n' + 2) ≥ 1` for `1 ≤ n'`. -/
def bitWidthProg (n' : ℕ) : Memory.Prog ℕ := do
  let st ← iterate bitWidthStep n' n' (1, 0)
  pure st.2

/-- Safety precondition for `bitWidthProg`. -/
def BitWidthSafe (w : ℕ) (n' : ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe bitWidthStep BitWidthStepSafe w n' n' (1, 0) s

/-- `realize` certificate for `bitWidthProg` (`Realizes .exact`, zero local work). -/
theorem bitWidthProg_realizes :
    Realizes .exact bitWidthProg wordWords wordWords BitWidthSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact bitWidthProg wordWords wordWords BitWidthSafe
      (fun n' s => iterationWork bitWidthStep (fun _ _ => 0) n' n' (1, 0) s) := by
    unfold bitWidthProg
    realize [bitWidthStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact h2
  refine hraw.mono_mul 1 fun n' s => ?_
  have hw := iterationWork_zero_le bitWidthStep one_le_memoryCost_bitWidthStep n' n' (1, 0) s
  unfold bitWidthProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- Specification of `bitWidthProg`: returns `ω = Nat.log 2 (n' + 2)` (`1 ≤ ω`, `2 ^ ω ≤ n' + 2`,
`n' + 2 < 2 ^ (ω + 1)`) in `≤ n'` reads without modifying memory or frontier. -/
theorem bitWidthProg_spec {w n' : ℕ} (hn' : 1 ≤ n') {s₀ : Memory.State}
    (hfr : 1 ≤ s₀.frontier) (hfit : Fits w (2 * (n' + 2))) :
    let om := (Memory.spec 0).clientResult s₀ (bitWidthProg n')
    BitWidthSafe w n' s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bitWidthProg n')) ∧
      memoryCost (bitWidthProg n') s₀ ≤ n' ∧
      (Memory.spec 0).clientState s₀ (bitWidthProg n') = s₀ ∧
      om = Nat.log 2 (n' + 2) ∧ 1 ≤ om ∧ 2 ^ om ≤ n' + 2 ∧ n' + 2 < 2 ^ (om + 1) := by
  dsimp only
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun r st s =>
    s = s₀ ∧ st.1 = 2 ^ st.2 ∧ st.1 ≤ n' + 2 ∧ st.2 ≤ r ∧
    (2 * st.1 ≤ n' + 2 → st.2 = r)
  have hstep : ∀ r < n', ∀ st s, Inv r st s →
      BitWidthStepSafe w (n', st) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (bitWidthStep (n', st))) ∧
      memoryCost (bitWidthStep (n', st)) s ≤ 1 ∧
      Inv (r + 1) ((Memory.spec 0).clientResult s (bitWidthStep (n', st)))
        ((Memory.spec 0).clientState s (bitWidthStep (n', st))) := by
    intro r hr st s hInv
    obtain ⟨hs_eq, hp_pow, hp_le, ho_le, hgrow⟩ := hInv
    subst s
    have hsafe : BitWidthStepSafe w (n', st) s₀ := by
      dsimp only [BitWidthStepSafe]
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
    have hval : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (bitWidthStep (n', st))) := by
      unfold bitWidthStep; dsimp only
      refine validHistory_read_bind (by omega) ?_
      split_ifs <;> exact validHistory_pure w _ _
    have hmc : memoryCost (bitWidthStep (n', st)) s₀ ≤ 1 := by
      unfold bitWidthStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      split_ifs <;> rw [memoryCost_pure]
    have hst : (Memory.spec 0).clientState s₀ (bitWidthStep (n', st)) = s₀ := by
      unfold bitWidthStep; dsimp only
      rw [clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
    have hres : (Memory.spec 0).clientResult s₀ (bitWidthStep (n', st)) =
        if 2 * st.1 ≤ n' + 2 then (2 * st.1, st.2 + 1) else (st.1, st.2) := by
      unfold bitWidthStep; dsimp only
      rw [clientResult_bind_read]
      split_ifs <;> rw [clientResult_pure]
    refine ⟨hsafe, hval, hmc, ?_⟩
    rw [hst, hres]
    by_cases h2 : 2 * st.1 ≤ n' + 2
    · rw [ite_eq_left h2]
      refine ⟨rfl, by rw [hp_pow, Nat.pow_succ]; omega, h2, by omega,
        fun _ => by have := hgrow h2; omega⟩
    · rw [ite_eq_right h2]
      exact ⟨rfl, hp_pow, hp_le, by omega, fun h => absurd h h2⟩
  have hloop : ∀ m r, r + m ≤ n' → ∀ st s, Inv r st s →
      iterationSafe bitWidthStep BitWidthStepSafe w n' m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate bitWidthStep n' m st)) ∧
      memoryCost (iterate bitWidthStep n' m st) s ≤ m ∧
      Inv (r + m) ((Memory.spec 0).clientResult s (iterate bitWidthStep n' m st))
        ((Memory.spec 0).clientState s (iterate bitWidthStep n' m st)) := by
    intro m; induction m with
    | zero =>
      intro r _ st s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro r hrm st s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep r (by omega) st s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (r + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show r + (m + 1) = r + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, hs_eq, hp_pow, hp_le, _, hgrow⟩ :=
    hloop n' 0 (by omega) (1, 0) s₀ ⟨rfl, rfl, by omega, le_rfl, fun _ => rfl⟩
  rw [Nat.zero_add] at hgrow
  set st := (Memory.spec 0).clientResult s₀ (iterate bitWidthStep n' n' (1, 0))
  have hlt_next : n' + 2 < 2 ^ (st.2 + 1) := by
    by_contra hge
    have h2le : 2 * st.1 ≤ n' + 2 := by rw [Nat.pow_succ] at hge; rw [hp_pow]; omega
    have heq := hgrow h2le
    have hlt := add_two_lt_two_pow_succ hn'
    rw [heq] at hge; omega
  have hlog : st.2 = Nat.log 2 (n' + 2) := by
    symm; rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
    exact ⟨hp_pow ▸ hp_le, hlt_next⟩
  have hom_pos : 1 ≤ st.2 := by
    by_contra h0
    have hst0 : st.2 = 0 := by omega
    rw [hst0] at hlt_next; omega
  have hres_all : (Memory.spec 0).clientResult s₀ (bitWidthProg n') = st.2 := by
    unfold bitWidthProg; rw [clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s₀ (bitWidthProg n') = s₀ := by
    unfold bitWidthProg; rw [clientState_bind, hs_eq, clientState_pure]
  refine ⟨⟨hfit.of_le (by omega), hsf⟩,
    by unfold bitWidthProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold bitWidthProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    hst_all, by rw [hres_all]; exact hlog, by rw [hres_all]; exact hom_pos,
    by rw [hres_all, ← hp_pow]; exact hp_le, by rw [hres_all]; exact hlt_next⟩

/-! ### Part 2: `scanBitVecProg` — scan `B[0..k)` in `O(k)` ops -/

/-- Two-word descriptor for `scanBitVecProg`. -/
structure ScanBitVecArgs where
  /-- Base address of bit vector `B[0..k)` (`0` or `1` words). -/
  bBase : ℕ
  /-- Number of strings `k`. -/
  k : ℕ

/-- Faithful two-word encoding of `ScanBitVecArgs`. -/
word_enc_structure encScanBitVecArgs : ScanBitVecArgs where
  bBase : wordWords, k : wordWords

/-- Registered `WordEncoding` for `ScanBitVecArgs`. -/
instance : WordEncoding ScanBitVecArgs := ⟨2, encScanBitVecArgs⟩

end

private structure ScanBVState where
  i : ℕ
  zeroCnt : ℕ
  lastZero : ℕ

private word_enc_structure encScanBVState : ScanBVState where
  i : wordWords, zeroCnt : wordWords, lastZero : wordWords

private instance : WordEncoding ScanBVState := ⟨3, encScanBVState⟩

private def scanBitVecStep (x : ScanBitVecArgs × ScanBVState) : Memory.Prog ScanBVState := do
  let b ← Memory.read (x.1.bBase + x.2.i)
  if b = 0 then
    pure ⟨x.2.i + 1, x.2.zeroCnt + 1, x.2.i⟩
  else
    pure ⟨x.2.i + 1, x.2.zeroCnt, x.2.lastZero⟩

private abbrev ScanBitVecStepSafe (w : ℕ) (x : ScanBitVecArgs × ScanBVState)
    (_ : Memory.State) : Prop :=
  Fits w (x.1.bBase + x.2.i) ∧ Fits w (x.2.i + 1) ∧ Fits w (x.2.zeroCnt + 1)

private theorem scanBitVecStep_realizes :
    Realizes .exact scanBitVecStep (appendWords encScanBitVecArgs encScanBVState) encScanBVState
      ScanBitVecStepSafe (fun _ _ => 0) := by
  unfold scanBitVecStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    first | exact h1 | exact h2 | exact h3

private theorem one_le_memoryCost_scanBitVecStep (x : ScanBitVecArgs × ScanBVState)
    (s : Memory.State) : 1 ≤ memoryCost (scanBitVecStep x) s := by
  unfold scanBitVecStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(k)` Word-RAM kernel scanning `B[0..k)` to return `(zeroCount, lastZeroIndex)`. -/
def scanBitVecProg (d : ScanBitVecArgs) : Memory.Prog (ℕ × ℕ) := do
  let st ← iterate scanBitVecStep d d.k ⟨0, 0, 0⟩
  pure (st.zeroCnt, st.lastZero)

/-- Safety precondition for `scanBitVecProg`. -/
def ScanBitVecSafe (w : ℕ) (d : ScanBitVecArgs) (s : Memory.State) : Prop :=
  iterationSafe scanBitVecStep ScanBitVecStepSafe w d d.k ⟨0, 0, 0⟩ s

/-- `realize` certificate for `scanBitVecProg` (`Realizes .exact`, zero local work). -/
theorem scanBitVecProg_realizes :
    Realizes .exact scanBitVecProg encScanBitVecArgs (appendWords wordWords wordWords)
      ScanBitVecSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact scanBitVecProg encScanBitVecArgs (appendWords wordWords wordWords)
      ScanBitVecSafe (fun d s => iterationWork scanBitVecStep (fun _ _ => 0) d d.k ⟨0, 0,
        0⟩ s) := by
    unfold scanBitVecProg
    realize [scanBitVecStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le scanBitVecStep one_le_memoryCost_scanBitVecStep d d.k ⟨0, 0, 0⟩ s
  unfold scanBitVecProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- Complete specification of `scanBitVecProg`: runs in `≤ k` reads without modifying memory or
frontier, returning `zeroCnt = 0` for `B = 1^k` and `(1, i₀.val)` for unique-zero `B`. -/
theorem scanBitVecProg_spec {w : ℕ} (d : ScanBitVecArgs) {B : Fin d.k → Bool} {s₀ : Memory.State}
    (hB_mem : ∀ i : Fin d.k, s₀.mem (d.bBase + i.val) = if B i then 1 else 0)
    (hfr : d.bBase + d.k ≤ s₀.frontier) (hfit : Fits w (d.bBase + d.k)) :
    let res := (Memory.spec 0).clientResult s₀ (scanBitVecProg d)
    ScanBitVecSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scanBitVecProg d)) ∧
      memoryCost (scanBitVecProg d) s₀ ≤ d.k ∧
      (Memory.spec 0).clientState s₀ (scanBitVecProg d) = s₀ ∧
      ((∀ i : Fin d.k, B i = true) → res.1 = 0) ∧
      (∀ i₀ : Fin d.k, (∀ i : Fin d.k, B i = false ↔ i = i₀) → res.1 = 1 ∧ res.2 = i₀.val) := by
  dsimp only
  let Inv : ℕ → ScanBVState → Memory.State → Prop := fun r st s =>
    s = s₀ ∧ st.i = r ∧ st.zeroCnt ≤ r ∧
    ((∀ i : Fin d.k, i.val < r → B i = true) → st.zeroCnt = 0) ∧
    (∀ i₀ : Fin d.k, (∀ i : Fin d.k, B i = false ↔ i = i₀) →
      if i₀.val < r then st.zeroCnt = 1 ∧ st.lastZero = i₀.val else st.zeroCnt = 0)
  have hstep : ∀ r (hr : r < d.k), ∀ st s, Inv r st s →
      ScanBitVecStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanBitVecStep (d, st))) ∧
      memoryCost (scanBitVecStep (d, st)) s ≤ 1 ∧
      Inv (r + 1) ((Memory.spec 0).clientResult s (scanBitVecStep (d, st)))
        ((Memory.spec 0).clientState s (scanBitVecStep (d, st))) := by
    intro r hr st s hInv
    obtain ⟨hs_eq, hi_eq, hzc_le, hall, huniq⟩ := hInv
    subst s
    have hsafe : ScanBitVecStepSafe w (d, st) s₀ := by
      dsimp only [ScanBitVecStepSafe]
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
    have hval : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (scanBitVecStep (d, st))) := by
      unfold scanBitVecStep; dsimp only
      refine validHistory_read_bind (by omega) ?_
      split_ifs <;> exact validHistory_pure w _ _
    have hmc : memoryCost (scanBitVecStep (d, st)) s₀ ≤ 1 := by
      unfold scanBitVecStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
      split_ifs <;> rw [memoryCost_pure]
    have hst : (Memory.spec 0).clientState s₀ (scanBitVecStep (d, st)) = s₀ := by
      unfold scanBitVecStep; dsimp only; rw [clientState_bind_read]
      split_ifs <;> rw [clientState_pure]
    have hbr : s₀.mem (d.bBase + st.i) = if B ⟨r, hr⟩ then 1 else 0 := by
      rw [hi_eq]; exact hB_mem ⟨r, hr⟩
    have hres : (Memory.spec 0).clientResult s₀ (scanBitVecStep (d, st)) =
        if B ⟨r, hr⟩ = false then ⟨r + 1, st.zeroCnt + 1, r⟩
        else ⟨r + 1, st.zeroCnt, st.lastZero⟩ := by
      unfold scanBitVecStep; dsimp only
      rw [clientResult_bind_read, hbr, hi_eq]
      cases B ⟨r, hr⟩ <;> simp [clientResult_pure]
    refine ⟨hsafe, hval, hmc, ?_⟩
    rw [hst, hres]
    cases hBr : B ⟨r, hr⟩
    · simp only [↓reduceIte]
      dsimp only [Inv]
      refine ⟨rfl, rfl, by omega,
        fun h => absurd (h ⟨r, hr⟩ (by dsimp only; omega)) (by rw [hBr]; decide),
        fun i₀ hi₀ => ?_⟩
      have heq : (⟨r, hr⟩ : Fin d.k) = i₀ := (hi₀ ⟨r, hr⟩).mp hBr
      have hi₀_val : i₀.val = r := congrArg Fin.val heq.symm
      have hprev := huniq i₀ hi₀
      rw [ite_eq_right (by omega)] at hprev
      rw [ite_eq_left (by omega)]; exact ⟨by omega, hi₀_val.symm⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      dsimp only [Inv]
      refine ⟨rfl, rfl, by omega,
        fun h => hall (fun i hi => h i (by omega)),
        fun i₀ hi₀ => ?_⟩
      have hne : i₀.val ≠ r := fun heq => by
        have : (⟨r, hr⟩ : Fin d.k) = i₀ := Fin.ext heq.symm
        have := (hi₀ ⟨r, hr⟩).mpr this; rw [hBr] at this; cases this
      have hprev := huniq i₀ hi₀
      by_cases hlt : i₀.val < r
      · rw [ite_eq_left hlt] at hprev; rw [ite_eq_left (by omega)]; exact hprev
      · rw [ite_eq_right hlt] at hprev; rw [ite_eq_right (by omega)]; exact hprev
  have hloop : ∀ m r, r + m ≤ d.k → ∀ st s, Inv r st s →
      iterationSafe scanBitVecStep ScanBitVecStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate scanBitVecStep d m st)) ∧
      memoryCost (iterate scanBitVecStep d m st) s ≤ m ∧
      Inv (r + m) ((Memory.spec 0).clientResult s (iterate scanBitVecStep d m st))
        ((Memory.spec 0).clientState s (iterate scanBitVecStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro r _ st s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro r hrm st s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep r (by omega) st s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (r + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show r + (m + 1) = r + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, hs_eq, _, _, hall, huniq⟩ :=
    hloop d.k 0 (by omega) ⟨0, 0, 0⟩ s₀
      ⟨rfl, rfl, le_rfl, fun _ => rfl, fun _ _ => by simp⟩
  rw [Nat.zero_add] at hall huniq
  have hres_all : (Memory.spec 0).clientResult s₀ (scanBitVecProg d) =
      let st := (Memory.spec 0).clientResult s₀ (iterate scanBitVecStep d d.k ⟨0, 0, 0⟩)
      (st.zeroCnt, st.lastZero) := by
    unfold scanBitVecProg; rw [clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s₀ (scanBitVecProg d) = s₀ := by
    unfold scanBitVecProg; rw [clientState_bind, hs_eq, clientState_pure]
  refine ⟨hsf,
    by unfold scanBitVecProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold scanBitVecProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    hst_all,
    fun h => by rw [hres_all]; exact hall (fun i _ => h i),
    fun i₀ hi₀ => by
      rw [hres_all]
      have h := huniq i₀ hi₀
      rw [ite_eq_left i₀.isLt] at h; exact h⟩

/-! ### Part 3: `bitOrSliceProg` — `W`-word bitwise OR accumulation -/

/-- Three-word descriptor for `bitOrSliceProg`. -/
structure BitOrArgs where
  /-- Destination `W`-word bitmask slice base. -/
  dst : ℕ
  /-- Source `W`-word bitmask slice base. -/
  src : ℕ
  /-- Number of packed words `W`. -/
  W : ℕ

/-- Faithful three-word encoding of `BitOrArgs`. -/
word_enc_structure encBitOrArgs : BitOrArgs where
  dst : wordWords, src : wordWords, W : wordWords

/-- Registered `WordEncoding` for `BitOrArgs`. -/
instance : WordEncoding BitOrArgs := ⟨3, encBitOrArgs⟩

end

private def bitOrStep (x : BitOrArgs × ℕ) : Memory.Prog ℕ := do
  let a ← Memory.read (x.1.dst + x.2)
  let b ← Memory.read (x.1.src + x.2)
  Memory.write (x.1.dst + x.2) (a ||| b)
  pure (x.2 + 1)

private abbrev BitOrStepSafe (w : ℕ) (x : BitOrArgs × ℕ) (s : Memory.State) : Prop :=
  let a := s.mem (x.1.dst + x.2)
  let b := s.mem (x.1.src + x.2)
  Fits w (x.1.dst + x.2) ∧ Fits w (x.1.src + x.2) ∧ Fits w (a ||| b) ∧ Fits w (x.2 + 1)

private theorem bitOrStep_realizes :
    Realizes .exact bitOrStep (appendWords encBitOrArgs wordWords) wordWords BitOrStepSafe
      (fun _ _ => 0) := by
  unfold bitOrStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    first | exact h1 | exact h2 | exact h3 | exact h4

private theorem one_le_memoryCost_bitOrStep (x : BitOrArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (bitOrStep x) s := by
  unfold bitOrStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(W)` in-place bitwise OR `dst[j] := dst[j] ||| src[j]` for `j < W`. -/
def bitOrSliceProg (d : BitOrArgs) : Memory.Prog ℕ :=
  iterate bitOrStep d d.W 0

/-- Safety precondition for `bitOrSliceProg`. -/
def BitOrSliceSafe (w : ℕ) (d : BitOrArgs) (s : Memory.State) : Prop :=
  iterationSafe bitOrStep BitOrStepSafe w d d.W 0 s

/-- `realize` certificate for `bitOrSliceProg` (`Realizes .exact`, zero local work). -/
theorem bitOrSliceProg_realizes :
    Realizes .exact bitOrSliceProg encBitOrArgs wordWords BitOrSliceSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact bitOrSliceProg encBitOrArgs wordWords BitOrSliceSafe
      (fun d s => iterationWork bitOrStep (fun _ _ => 0) d d.W 0 s) := by
    unfold bitOrSliceProg
    realize [bitOrStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le bitOrStep one_le_memoryCost_bitOrStep d d.W 0 s
  unfold bitOrSliceProg; omega

/-- Complete specification of `bitOrSliceProg`: runs in `≤ 3 * W` ops, preserves frontier and
all outside addresses, and bitwise-ORs `src[0..W)` into `dst[0..W)`. -/
theorem bitOrSliceProg_spec {w om : ℕ} (d : BitOrArgs) {s₀ : Memory.State}
    (hdisj : d.dst + d.W ≤ d.src ∨ d.src + d.W ≤ d.dst)
    (hfr_d : d.dst + d.W ≤ s₀.frontier) (hfr_s : d.src + d.W ≤ s₀.frontier)
    (hfit_d : Fits w (d.dst + d.W)) (hfit_s : Fits w (d.src + d.W))
    (hfit_om : Fits w (2 ^ om))
    (hbd_d : ∀ j < d.W, s₀.mem (d.dst + j) < 2 ^ om)
    (hbd_s : ∀ j < d.W, s₀.mem (d.src + j) < 2 ^ om) :
    let s' := (Memory.spec 0).clientState s₀ (bitOrSliceProg d)
    BitOrSliceSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bitOrSliceProg d)) ∧
      memoryCost (bitOrSliceProg d) s₀ ≤ 3 * d.W ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.dst ≤ a ∧ a < d.dst + d.W) → s'.mem a = s₀.mem a) ∧
      (∀ j < d.W, s'.mem (d.dst + j) = s₀.mem (d.dst + j) ||| s₀.mem (d.src + j)) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun k idx s =>
    k = idx ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.dst ≤ a ∧ a < d.dst + k) → s.mem a = s₀.mem a) ∧
    (∀ j < k, s.mem (d.dst + j) = s₀.mem (d.dst + j) ||| s₀.mem (d.src + j))
  have hstep : ∀ k < d.W, ∀ idx s, Inv k idx s →
      BitOrStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bitOrStep (d, idx))) ∧
      memoryCost (bitOrStep (d, idx)) s ≤ 3 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (bitOrStep (d, idx)))
        ((Memory.spec 0).clientState s (bitOrStep (d, idx))) := by
    intro k hk idx s ⟨rfl, hsfr, hframe, hdone⟩
    have ha_eq : s.mem (d.dst + k) = s₀.mem (d.dst + k) := hframe _ (by omega)
    have hb_eq : s.mem (d.src + k) = s₀.mem (d.src + k) := hframe _ (by omega)
    have hlor_lt : s₀.mem (d.dst + k) ||| s₀.mem (d.src + k) < 2 ^ om :=
      lor_lt_two_pow (hbd_d k hk) (hbd_s k hk)
    have hfit_lor : Fits w (s₀.mem (d.dst + k) ||| s₀.mem (d.src + k)) :=
      hfit_om.of_le (le_of_lt hlor_lt)
    have hst : (Memory.spec 0).clientState s (bitOrStep (d, k)) =
        ⟨Function.update s.mem (d.dst + k) (s₀.mem (d.dst + k) ||| s₀.mem (d.src + k)),
          s.frontier⟩ := by
      unfold bitOrStep; dsimp only
      rw [clientState_bind_read, ha_eq, clientState_bind_read, hb_eq, clientState_bind_write,
        clientState_pure]
    have hres : (Memory.spec 0).clientResult s (bitOrStep (d, k)) = k + 1 := by
      unfold bitOrStep; dsimp only
      rw [clientResult_bind_read, ha_eq, clientResult_bind_read, hb_eq, clientResult_bind_write,
        clientResult_pure]
    refine ⟨by dsimp only [BitOrStepSafe]; rw [ha_eq, hb_eq]
               exact ⟨hfit_d.of_le (by omega), hfit_s.of_le (by omega), hfit_lor,
                 hfit_d.of_le (by omega)⟩,
      by unfold bitOrStep; dsimp only
         refine validHistory_read_bind (by omega) ?_; rw [ha_eq]
         refine validHistory_read_bind (by omega) ?_; rw [hb_eq]
         exact validHistory_write_bind (by omega) hfit_lor (validHistory_pure w _ _),
      by unfold bitOrStep; dsimp only
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ha_eq,
           memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_eq,
           memoryCost_bind', memoryCost_write, memoryCost_pure],
      by rw [hst, hres]; dsimp only [Inv]
         refine ⟨rfl, hsfr, fun a ha => ?_, fun j hj => ?_⟩
         · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
         · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
           · rw [Function.update_of_ne (by omega)]; exact hdone j hlt
           · rw [Function.update_self]⟩
  have hloop : ∀ m k, k + m ≤ d.W → ∀ idx s, Inv k idx s →
      iterationSafe bitOrStep BitOrStepSafe w d m idx s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate bitOrStep d m idx)) ∧
      memoryCost (iterate bitOrStep d m idx) s ≤ 3 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate bitOrStep d m idx))
        ((Memory.spec 0).clientState s (iterate bitOrStep d m idx)) := by
    intro m; induction m with
    | zero =>
      intro k _ idx s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro k hkm idx s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep k (by omega) idx s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hdone'⟩ :=
    hloop d.W 0 (by omega) 0 s₀
      ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add] at hframe' hdone'
  exact ⟨hsf, hv, hmc, hfr', hframe', hdone'⟩


/-- Number of active bits stored in word `j < W` when packing `k` bits at `om` bits per word. -/
@[expose] def bitsInWord (k om j : ℕ) : ℕ :=
  if (j + 1) * om ≤ k then om else k - j * om

/-- Evaluation equation for `bitsInWord`. -/
theorem bitsInWord_val (k om j : ℕ) :
    bitsInWord k om j = if (j + 1) * om ≤ k then om else k - j * om := rfl

/-- Lift `iterationSafe` across a constant extra parameter paired onto the state environment. -/
theorem iterationSafe_fst_gk {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (P : ℕ → α × γ → Memory.State → Prop) {w : ℕ} {a : α} {b : β} {n : ℕ} {st : γ}
    {s : Memory.State} (h : iterationSafe step P w a n st s) :
    iterationSafe (fun x : (α × β) × γ => step (x.1.1, x.2))
      (fun w x s => P w (x.1.1, x.2) s) w (a, b) n st s := by
  induction n generalizing st s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih h.2⟩

/-- `memoryCost` of `iterate` is invariant under pairing a constant unused parameter. -/
theorem memoryCost_iterate_fst_gk {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (a : α) (b : β) (n : ℕ) (st : γ) (s : Memory.State) :
    memoryCost (iterate (fun x : (α × β) × γ => step (x.1.1, x.2)) (a, b) n st) s =
      memoryCost (iterate step a n st) s := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih => dsimp only [iterate]; rw [memoryCost_bind', memoryCost_bind', ih]

end

end Papers.arxiv_2307_01967
