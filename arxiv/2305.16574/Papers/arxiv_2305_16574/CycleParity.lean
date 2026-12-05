module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16574.CycleGluing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# Odd-Cycle Parity, Bell Violations, and Single-Negative Couplings
Odd-subset cycle parity on `CyclicState n`, single-bad-edge state constructions, mutual exclusivity
of odd-cycle Bell violations, LP bounds and complementary slackness for `CNTF` and `CNT3`, and
exact odd-cycle formulas via cycle gluing for Section 2 of Camillo–Cervantes (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.
## Main declarations
- `badEdges`, `odd_card_badEdges_iff`, `existsUnique_state_badEdges`, `stateWithSingleBadEdge`,
  `exists_state_compl_singleton_badEdges`, `singleBadEdge_eq_on_base_iff_odd`.
- `edgeBadProb`, `oddViolation`, `oddSubsets`, `maxOddViolation`, `oddViolation_add_nonpos_of_ne`,
  `maxOddViolation_le_cntf`, `oddViolation_le_sub_one_mul_l1Norm_sub_one`.
- `isNoncontextual_iff_maxOddViolation_nonpos`, `IsContextual.existsUnique_maxOddViolation`,
  `cnt3_eq_max_zero_div`, `exists_w_single_neg_of_card_badEdges`, `cnt3Optimal_badEdges_of_pos`,
  `cnt3Optimal_badEdges_of_neg`.
## Source correspondence
- Section 2.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2305_16574
open scoped BigOperators Matrix
section CycleParity
/-- Cycle edges `e : ZMod (2 * n)` where `s` violates the parity constraint prescribed by `F`. -/
def badEdges {n : ℕ} [NeZero n] (F : Finset (ZMod (2 * n))) (s : CyclicState n) :
    Finset (ZMod (2 * n)) :=
  Finset.univ.filter fun e ↦ Bool.xor (s (cycleVertex e)) (s (cycleVertex (e + 1))) ≠ decide (e ∈ F)
/-- Membership in `badEdges F s` characterizes parity mismatch along directed cycle edge `e`. -/
@[simp] lemma mem_badEdges {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))} {s : CyclicState n}
    {e : ZMod (2 * n)} :
    e ∈ badEdges F s ↔
      Bool.xor (s (cycleVertex e)) (s (cycleVertex (e + 1))) ≠ decide (e ∈ F) := by simp [badEdges]

private def boolZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
private lemma zmod2_dichotomy (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma boolZMod2_eq_iff {a b : Bool} : boolZMod2 a = boolZMod2 b ↔ a = b := by
  cases a <;> cases b <;> decide
private lemma boolZMod2_add_eq_zero_iff {a b : Bool} : boolZMod2 a + boolZMod2 b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide
private lemma boolZMod2_decide_eq_one (x : ZMod 2) : boolZMod2 (decide (x = 1)) = x := by
  rcases zmod2_dichotomy x with rfl | rfl <;> decide
private lemma boolZMod2_xor_ne (a b f : Bool) :
    boolZMod2 (decide (Bool.xor a b ≠ f)) = boolZMod2 a + boolZMod2 b + boolZMod2 f := by
  cases a <;> cases b <;> cases f <;> decide
private lemma xor_ne_eq_iff_boolZMod2 (a b f g : Bool) : (decide (Bool.xor a b ≠ f) = g) ↔
    boolZMod2 b = boolZMod2 a + (boolZMod2 f + boolZMod2 g) := by
  cases a <;> cases b <;> cases f <;> cases g <;> decide
private lemma sum_boolZMod2_mem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ a : α, boolZMod2 (decide (a ∈ S))) = (S.card : ZMod 2) := by simp [boolZMod2]
private lemma odd_iff_natCast_zmod2_eq_one (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  exact ⟨fun h ↦ ZMod.val_injective 2 (by simpa),
    fun h ↦ by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_one] at hv⟩
private lemma natCast_zmod2_eq_iff_odd_iff (a b : ℕ) :
    (a : ZMod 2) = (b : ZMod 2) ↔ (Odd a ↔ Odd b) := by
  rw [odd_iff_natCast_zmod2_eq_one, odd_iff_natCast_zmod2_eq_one]
  rcases zmod2_dichotomy (a : ZMod 2) with ha | ha <;>
    rcases zmod2_dichotomy (b : ZMod 2) with hb | hb <;> simp [ha, hb]
private lemma cast_two_mul_sub_one {n : ℕ} [NeZero n] :
    ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
  rw [Nat.cast_sub (by have := NeZero.pos n; omega)]; push_cast; ring
private lemma natCast_zmod_eq_iff {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a : ZMod M) = (b : ZMod M) ↔ a = b :=
  ⟨fun h ↦ by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha,
    ZMod.val_natCast_of_lt hb] at hv, fun h ↦ by rw [h]⟩
private lemma natCast_zmod_ne_zero {M k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < M) : (k : ZMod M) ≠ 0 := by
  intro h0; have := (natCast_zmod_eq_iff hk2 (by omega : 0 < M)).mp (h0.trans Nat.cast_zero.symm)
  omega
private lemma sum_bool_pair_ite_eq (x y : Bool) (c : ℝ) :
    (∑ p : Bool × Bool, if x = p.1 ∧ y = p.2 then c else 0) = c := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases Bool.dichotomy x with hx | hx <;> rcases Bool.dichotomy y with hy | hy <;> simp [hx, hy]
/-- For every state `s : CyclicState n`, `(badEdges F s).card` shares parity with `F.card`. -/
theorem odd_card_badEdges_iff {n : ℕ} [NeZero n] (F : Finset (ZMod (2 * n))) (s : CyclicState n) :
    Odd (badEdges F s).card ↔ Odd F.card := by
  rw [← natCast_zmod2_eq_iff_odd_iff, ← sum_boolZMod2_mem (badEdges F s), ← sum_boolZMod2_mem F]
  have hterm : ∀ e : ZMod (2 * n), boolZMod2 (decide (e ∈ badEdges F s)) =
      boolZMod2 (s (cycleVertex e)) + boolZMod2 (s (cycleVertex (e + 1))) +
        boolZMod2 (decide (e ∈ F)) := fun e ↦ by
    rw [decide_eq_decide.mpr mem_badEdges, boolZMod2_xor_ne]
  have hshift : (∑ e : ZMod (2 * n), boolZMod2 (s (cycleVertex (e + 1)))) =
      ∑ e : ZMod (2 * n), boolZMod2 (s (cycleVertex e)) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n))) fun e ↦ boolZMod2 (s (cycleVertex e))
  simp only [hterm, Finset.sum_add_distrib, hshift, zmod2_add_self, zero_add]
/-- Every state violates at least one edge constraint of any odd-cardinality subset `F`. -/
theorem one_le_card_badEdges {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))} (hF : Odd F.card)
    (s : CyclicState n) : 1 ≤ (badEdges F s).card := by
  obtain ⟨m, hm⟩ := (odd_card_badEdges_iff F s).mpr hF; omega
/-- Every state violates at most `2 * n - 1` edge constraints of any odd-cardinality subset `F`. -/
theorem card_badEdges_le_two_mul_sub_one {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (s : CyclicState n) : (badEdges F s).card ≤ 2 * n - 1 := by
  have hle : (badEdges F s).card ≤ 2 * n := by simpa [ZMod.card] using (badEdges F s).card_le_univ
  obtain ⟨m, hm⟩ := (odd_card_badEdges_iff F s).mpr hF; omega
private lemma state_zmod2_succ_of_badEdges {n : ℕ} [NeZero n] {F B : Finset (ZMod (2 * n))}
    {s : CyclicState n} (hs : badEdges F s = B) (e : ZMod (2 * n)) :
    boolZMod2 (s (cycleVertex (e + 1))) =
      boolZMod2 (s (cycleVertex e)) + (boolZMod2 (decide (e ∈ F)) + boolZMod2 (decide (e ∈ B))) :=
  (xor_ne_eq_iff_boolZMod2 _ _ _ _).mp (hs ▸ (decide_eq_decide.mpr mem_badEdges).symm)
private lemma state_zmod2_add_nat {n : ℕ} [NeZero n] {F B : Finset (ZMod (2 * n))}
    {s : CyclicState n} (hs : badEdges F s = B) (e₀ : ZMod (2 * n)) :
    ∀ m : ℕ, boolZMod2 (s (cycleVertex (e₀ + m))) = boolZMod2 (s (cycleVertex e₀)) +
      ∑ i ∈ Finset.range m, (boolZMod2 (decide (e₀ + i ∈ F)) + boolZMod2 (decide (e₀ + i ∈ B)))
  | 0 => by simp
  | m + 1 => by
    rw [show e₀ + ((m + 1 : ℕ) : ZMod (2 * n)) = e₀ + (m : ZMod (2 * n)) + 1 by push_cast; ring,
      state_zmod2_succ_of_badEdges hs, state_zmod2_add_nat hs e₀ m, Finset.sum_range_succ,
      add_assoc]
private def cyclePrefixState {n : ℕ} [NeZero n] (F B : Finset (ZMod (2 * n)))
    (e₀ : ZMod (2 * n)) (b₀ : Bool) : CyclicState n := fun p ↦
  let j := cycleVertexEquiv.symm p
  decide (boolZMod2 b₀ + (∑ i ∈ Finset.range (j - e₀).val,
    (boolZMod2 (decide (e₀ + i ∈ F)) + boolZMod2 (decide (e₀ + i ∈ B)))) = 1)
private lemma cyclePrefixState_spec {n : ℕ} [NeZero n] (F B : Finset (ZMod (2 * n)))
    (hFB : Odd B.card ↔ Odd F.card) (e₀ : ZMod (2 * n)) (b₀ : Bool) :
    badEdges F (cyclePrefixState F B e₀ b₀) = B ∧
      cyclePrefixState F B e₀ b₀ (cycleVertex e₀) = b₀ := by
  let d : ZMod (2 * n) → ZMod 2 := fun e ↦ boolZMod2 (decide (e ∈ F)) + boolZMod2 (decide (e ∈ B))
  have hd_sum : (∑ i ∈ Finset.range (2 * n), d (e₀ + i)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    let eqv : Fin (2 * n) ≃ ZMod (2 * n) :=
      ⟨fun i ↦ e₀ + (i.val : ZMod (2 * n)), fun e ↦ ⟨(e - e₀).val, ZMod.val_lt _⟩,
        fun i ↦ by ext; simp [ZMod.val_natCast_of_lt i.isLt], fun e ↦ by simp⟩
    change (∑ i : Fin (2 * n), d (eqv i)) = 0
    rw [Equiv.sum_comp eqv d]; simp only [d, Finset.sum_add_distrib, sum_boolZMod2_mem]
    rw [(natCast_zmod2_eq_iff_odd_iff B.card F.card).mpr hFB, zmod2_add_self]
  have happly : ∀ j : ZMod (2 * n), boolZMod2 (cyclePrefixState F B e₀ b₀ (cycleVertex j)) =
      boolZMod2 b₀ + ∑ i ∈ Finset.range (j - e₀).val, d (e₀ + i) := fun j ↦ by
    have hsymm : cycleVertexEquiv.symm (cycleVertex j) = j := by
      rw [← cycleVertexEquiv_apply]; exact cycleVertexEquiv.symm_apply_apply j
    simp only [cyclePrefixState, hsymm, boolZMod2_decide_eq_one]; rfl
  refine ⟨Finset.ext fun e ↦ ?_, boolZMod2_eq_iff.mp (by rw [happly]; simp)⟩
  have hstep_b : boolZMod2 (cyclePrefixState F B e₀ b₀ (cycleVertex (e + 1))) =
      boolZMod2 (cyclePrefixState F B e₀ b₀ (cycleVertex e)) + d e := by
    rw [happly, happly]; set u : ZMod (2 * n) := e - e₀
    have he_eq : e = e₀ + (u.val : ZMod (2 * n)) := by simp [u]
    rw [show e + 1 - e₀ = u + 1 by ring, ZMod.val_add,
      ZMod.val_one'' (by have := NeZero.pos n; omega)]
    by_cases hwrap : u.val + 1 = 2 * n
    · rw [hwrap, Nat.mod_self, Finset.range_zero, Finset.sum_empty, add_zero, add_assoc]
      have htot : (∑ i ∈ Finset.range u.val, d (e₀ + i)) + d e =
          ∑ i ∈ Finset.range (2 * n), d (e₀ + i) := by
        rw [he_eq, ← Finset.sum_range_succ (fun i ↦ d (e₀ + i)) u.val]
        exact congrArg (fun m ↦ ∑ i ∈ Finset.range m, d (e₀ + i)) hwrap
      change _ = boolZMod2 b₀ + ((∑ i ∈ Finset.range u.val, d (e₀ + i)) + d e)
      rw [htot, hd_sum, add_zero]
    · rw [Nat.mod_eq_of_lt (by have := ZMod.val_lt u; omega), Finset.sum_range_succ, add_assoc,
        ← he_eq]
  have hdec := (xor_ne_eq_iff_boolZMod2 _ _ _ _).mpr hstep_b; rw [mem_badEdges]
  exact ⟨fun h ↦ by simpa [h] using hdec.symm, fun h ↦ by simpa [h] using hdec⟩
/-- Unique state `s` with `badEdges F s = B` and `s (cycleVertex e₀) = b₀` when parities match. -/
theorem existsUnique_state_badEdges {n : ℕ} [NeZero n] (F B : Finset (ZMod (2 * n)))
    (hFB : Odd B.card ↔ Odd F.card) (e₀ : ZMod (2 * n)) (b₀ : Bool) :
    ∃! s : CyclicState n, badEdges F s = B ∧ s (cycleVertex e₀) = b₀ := by
  have hB₀ := cyclePrefixState_spec F B hFB e₀ b₀
  refine ⟨cyclePrefixState F B e₀ b₀, hB₀, fun s ⟨hsB, hsb⟩ ↦ ?_⟩
  funext p; obtain ⟨j, rfl⟩ := cycleVertex_bijective.2 p
  rw [show j = e₀ + ((j - e₀).val : ZMod (2 * n)) by simp]; apply boolZMod2_eq_iff.mp
  rw [state_zmod2_add_nat hsB, state_zmod2_add_nat hB₀.1, hsb, hB₀.2]
/-- State constructed with singleton bad-edge set `{e₁}` and `s (cycleVertex e₁) = b₀`. -/
def stateWithSingleBadEdge {n : ℕ} [NeZero n] (F : Finset (ZMod (2 * n)))
    (e₁ : ZMod (2 * n)) (b₀ : Bool) : CyclicState n := cyclePrefixState F {e₁} e₁ b₀
/-- For odd `F`, there is a unique `s` with `badEdges F s = {e₁}` and `s (cycleVertex e₁) = b₀`. -/
theorem unique_state_singleton_badEdges {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (e₁ : ZMod (2 * n)) (b₀ : Bool) :
    ∃! s : CyclicState n, badEdges F s = {e₁} ∧ s (cycleVertex e₁) = b₀ :=
  existsUnique_state_badEdges F {e₁} (by simp [hF]) e₁ b₀
/-- Specification of `stateWithSingleBadEdge F e₁ b₀` when `Odd F.card`. -/
theorem badEdges_stateWithSingleBadEdge {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (e₁ : ZMod (2 * n)) (b₀ : Bool) :
    badEdges F (stateWithSingleBadEdge F e₁ b₀) = {e₁} ∧
      stateWithSingleBadEdge F e₁ b₀ (cycleVertex e₁) = b₀ :=
  cyclePrefixState_spec F {e₁} (by simp [hF]) e₁ b₀
/-- Existence of `v` with `badEdges F v = univ \ {e₀}` and `v (cycleVertex e₀) = b₀` for odd `F`. -/
theorem exists_state_compl_singleton_badEdges {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (e₀ : ZMod (2 * n)) (b₀ : Bool) :
    ∃ v : CyclicState n, badEdges F v = Finset.univ \ {e₀} ∧
      (badEdges F v).card = 2 * n - 1 ∧ v (cycleVertex e₀) = b₀ := by
  have hcard : (Finset.univ \ ({e₀} : Finset (ZMod (2 * n)))).card = 2 * n - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, Finset.card_singleton]
  have hodd : Odd (Finset.univ \ ({e₀} : Finset (ZMod (2 * n)))).card := by
    rw [hcard]; exact ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨hB, hb⟩ := cyclePrefixState_spec F (Finset.univ \ {e₀}) (by simp [hodd, hF]) e₀ b₀
  exact ⟨cyclePrefixState F (Finset.univ \ {e₀}) e₀ b₀, hB, hB.symm ▸ hcard, hb⟩
/-- Step equality propagation along `e₀ + k` when `badEdges F v = univ \ {e₀}` and
`badEdges F t = {e₀ + k}`. -/
theorem singleBadEdge_apply_succ_eq {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    {v t : CyclicState n} {e₀ : ZMod (2 * n)} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1)
    (hv : badEdges F v = Finset.univ \ {e₀}) (ht : badEdges F t = {e₀ + (k : ZMod (2 * n))})
    (htv : t (cycleVertex (e₀ + (k : ZMod (2 * n)))) =
      v (cycleVertex (e₀ + (k : ZMod (2 * n))))) :
    t (cycleVertex (e₀ + (k : ZMod (2 * n)) + 1)) =
      v (cycleVertex (e₀ + (k : ZMod (2 * n)) + 1)) := by
  have hk_ne := natCast_zmod_ne_zero hk1 (by have := NeZero.pos n; omega : k < 2 * n)
  apply boolZMod2_eq_iff.mp
  rw [state_zmod2_succ_of_badEdges ht, state_zmod2_succ_of_badEdges hv, htv]; simp [hk_ne]
/-- States with singleton bad-edge sets `{e₀ + k₁}` and `{e₀ + k₂}` (`k₁ < k₂ ≤ 2n - 1`) differ. -/
theorem singleBadEdge_ne_of_lt {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    {t₁ t₂ : CyclicState n} {e₀ : ZMod (2 * n)} {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk2 : k₂ ≤ 2 * n - 1)
    (ht₁ : badEdges F t₁ = {e₀ + (k₁ : ZMod (2 * n))})
    (ht₂ : badEdges F t₂ = {e₀ + (k₂ : ZMod (2 * n))}) : t₁ ≠ t₂ := by
  rintro rfl; have hn := NeZero.pos n
  have := (natCast_zmod_eq_iff (by omega : k₁ < 2 * n) (by omega : k₂ < 2 * n)).mp
    (add_left_cancel (Finset.singleton_injective (ht₁.symm.trans ht₂))); omega
/-- For `2 ≤ n`, no singleton-bad-edge state `t` equals `v` with `badEdges F v = univ \ {e₀}`. -/
theorem singleBadEdge_ne_compl {n : ℕ} [NeZero n] (hn : 2 ≤ n) {F : Finset (ZMod (2 * n))}
    {v t : CyclicState n} {e₀ e₁ : ZMod (2 * n)}
    (hv : badEdges F v = Finset.univ \ {e₀}) (ht : badEdges F t = {e₁}) : t ≠ v := by
  rintro rfl; have hc := congrArg Finset.card (ht.symm.trans hv)
  rw [Finset.card_singleton, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
    Finset.card_singleton] at hc; omega
/-- Endpoints of `e₀` agree between `v` (`univ \ {e₀}`) and `t` (`{e₀ + k}`) matching at `e₀ + k`
iff `Odd k`. -/
theorem singleBadEdge_eq_on_base_iff_odd {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    {v t : CyclicState n} {e₀ : ZMod (2 * n)} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1)
    (hv : badEdges F v = Finset.univ \ {e₀}) (ht : badEdges F t = {e₀ + (k : ZMod (2 * n))})
    (htv : t (cycleVertex (e₀ + (k : ZMod (2 * n)))) =
      v (cycleVertex (e₀ + (k : ZMod (2 * n))))) :
    (t (cycleVertex e₀) = v (cycleVertex e₀) ∧
        t (cycleVertex (e₀ + 1)) = v (cycleVertex (e₀ + 1))) ↔ Odd k := by
  have hn := NeZero.pos n; have hk_ne := natCast_zmod_ne_zero hk1 (by omega : k < 2 * n)
  have h01 : boolZMod2 (t (cycleVertex (e₀ + 1))) + boolZMod2 (v (cycleVertex (e₀ + 1))) =
      boolZMod2 (t (cycleVertex e₀)) + boolZMod2 (v (cycleVertex e₀)) := by
    rw [state_zmod2_succ_of_badEdges ht, state_zmod2_succ_of_badEdges hv]
    have hne : e₀ ∉ ({e₀ + (k : ZMod (2 * n))} : Finset (ZMod (2 * n))) := by simp [hk_ne]
    simp [hne, show boolZMod2 false = 0 from rfl]
    linear_combination zmod2_add_self (boolZMod2 (decide (e₀ ∈ F)))
  have h0 : boolZMod2 (t (cycleVertex (e₀ + (k : ZMod (2 * n))))) +
      boolZMod2 (v (cycleVertex (e₀ + (k : ZMod (2 * n))))) = 0 := by rw [htv, zmod2_add_self]
  rw [state_zmod2_add_nat ht e₀ k, state_zmod2_add_nat hv e₀ k] at h0
  let diff : ℕ → ZMod 2 := fun i ↦ (boolZMod2 (decide (e₀ + ↑i ∈ F)) +
    boolZMod2 (decide (e₀ + ↑i ∈ ({e₀ + (k : ZMod (2 * n))} : Finset (ZMod (2 * n)))))) +
    (boolZMod2 (decide (e₀ + ↑i ∈ F)) +
      boolZMod2 (decide (e₀ + ↑i ∈ (Finset.univ \ {e₀} : Finset (ZMod (2 * n))))))
  have hterm : ∀ i ∈ Finset.range k, diff i = if i = 0 then (0 : ZMod 2) else 1 := fun i hi ↦ by
    rw [Finset.mem_range] at hi; dsimp only [diff]
    have hnik : e₀ + (i : ZMod (2 * n)) ∉ ({e₀ + (k : ZMod (2 * n))} : Finset (ZMod (2 * n))) := by
      simp only [Finset.mem_singleton]; intro h
      have := (natCast_zmod_eq_iff (by omega : i < 2 * n) (by omega : k < 2 * n)).mp
        (add_left_cancel h); omega
    have hni0 : (e₀ + (i : ZMod (2 * n)) ∈ Finset.univ \ ({e₀} : Finset (ZMod (2 * n)))) ↔
        i ≠ 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and, not_iff_not]
      exact ⟨fun h ↦ (natCast_zmod_eq_iff (by omega : i < 2 * n) (by omega : 0 < 2 * n)).mp
        (add_left_cancel (h.trans (by simp))), fun h ↦ by simp [h]⟩
    by_cases h0i : i = 0
    · rw [decide_eq_false hnik, decide_eq_false (hni0.not.mpr (not_not.mpr h0i))]
      simp [h0i, show boolZMod2 false = 0 from rfl, zmod2_add_self]
    · simp only [hnik, hni0.mpr h0i, h0i, decide_false, decide_true, ↓reduceIte]
      rw [show boolZMod2 false = 0 from rfl, show boolZMod2 true = 1 from rfl, add_zero]
      linear_combination zmod2_add_self (boolZMod2 (decide (e₀ + (i : ZMod (2 * n)) ∈ F)))
  have hsum_k : (∑ i ∈ Finset.range k, if i = 0 then (0 : ZMod 2) else 1) =
      ((k - 1 : ℕ) : ZMod 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Finset.sum_range_succ']
  have hsum : boolZMod2 (t (cycleVertex e₀)) + boolZMod2 (v (cycleVertex e₀)) +
      ((k - 1 : ℕ) : ZMod 2) = 0 := by
    rw [← hsum_k, ← Finset.sum_congr rfl hterm]; dsimp only [diff]
    rw [Finset.sum_add_distrib]; linear_combination h0
  rw [← boolZMod2_add_eq_zero_iff (a := t (cycleVertex e₀)),
    ← boolZMod2_add_eq_zero_iff (a := t (cycleVertex (e₀ + 1))), h01, and_self]
  have hiff : boolZMod2 (t (cycleVertex e₀)) + boolZMod2 (v (cycleVertex e₀)) = 0 ↔
      ((k - 1 : ℕ) : ZMod 2) = 0 :=
    ⟨fun h ↦ by simpa [h] using hsum, fun h ↦ by simpa [h] using hsum⟩
  have hpar : (((k - 1 : ℕ) : ZMod 2) = 0) ↔ ¬ Odd (k - 1) := by
    rw [odd_iff_natCast_zmod2_eq_one]
    rcases zmod2_dichotomy ((k - 1 : ℕ) : ZMod 2) with h | h <;> simp [h]
  rw [hiff, hpar, Nat.odd_iff, Nat.odd_iff]; omega
end CycleParity
section OddViolations
/-- Bad-edge probability on cycle edge `e` relative to subset `F`. -/
noncomputable def edgeBadProb {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (F : Finset (ZMod (2 * n))) (e : ZMod (2 * n)) : ℝ :=
  ∑ p : Bool × Bool, if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then cycleEdgeProb R e p.1 p.2 else 0
/-- Explicit sum definition of `edgeBadProb R F e`. -/
lemma edgeBadProb_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (F : Finset (ZMod (2 * n)))
    (e : ZMod (2 * n)) : edgeBadProb R F e = ∑ p : Bool × Bool,
      if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then cycleEdgeProb R e p.1 p.2 else 0 := by
  rw [edgeBadProb]
/-- Nonnegativity of `edgeBadProb R F e`. -/
theorem edgeBadProb_nonneg {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (F : Finset (ZMod (2 * n))) (e : ZMod (2 * n)) : 0 ≤ edgeBadProb R F e := by
  rw [edgeBadProb_def]; exact Finset.sum_nonneg fun p _ ↦ by
    split_ifs; exacts [cycleEdgeProb_nonneg R e p.1 p.2, le_rfl]
/-- Odd-cycle Bell violation `1 - ∑_e edgeBadProb R F e` associated with subset `F`. -/
noncomputable def oddViolation {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (F : Finset (ZMod (2 * n))) : ℝ := 1 - ∑ e : ZMod (2 * n), edgeBadProb R F e
/-- Explicit formula for `oddViolation R F`. -/
lemma oddViolation_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (F : Finset (ZMod (2 * n))) :
    oddViolation R F = 1 - ∑ e : ZMod (2 * n), edgeBadProb R F e := by rw [oddViolation]
/-- Finite family of all odd-cardinality subsets of `ZMod (2 * n)`. -/
def oddSubsets (n : ℕ) [NeZero n] : Finset (Finset (ZMod (2 * n))) :=
  Finset.univ.filter fun F ↦ Odd F.card
/-- Membership in `oddSubsets n` holds precisely when `Odd F.card`. -/
@[simp] lemma mem_oddSubsets {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))} :
    F ∈ oddSubsets n ↔ Odd F.card := by simp [oddSubsets]
/-- The family `oddSubsets n` is nonempty as it contains `{0}`. -/
theorem oddSubsets_nonempty (n : ℕ) [NeZero n] : (oddSubsets n).Nonempty := ⟨{0}, by simp⟩
/-- Maximum odd-cycle violation `max_{F ∈ oddSubsets n} oddViolation R F`. -/
noncomputable def maxOddViolation {n : ℕ} [NeZero n] (R : CyclicSystem n) : ℝ :=
  ((oddSubsets n).image (oddViolation R)).max' ((oddSubsets_nonempty n).image (oddViolation R))
/-- Every odd-cardinality subset `F` satisfies `oddViolation R F ≤ maxOddViolation R`. -/
theorem oddViolation_le_maxOddViolation {n : ℕ} [NeZero n] (R : CyclicSystem n)
    {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n) :
    oddViolation R F ≤ maxOddViolation R := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hF)
/-- Upper-bound characterization of `maxOddViolation R`. -/
theorem maxOddViolation_le_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) {c : ℝ} :
    maxOddViolation R ≤ c ↔ ∀ F ∈ oddSubsets n, oddViolation R F ≤ c := by
  rw [maxOddViolation, Finset.max'_le_iff]; simp
/-- Some odd-cardinality subset `F ∈ oddSubsets n` attains `maxOddViolation R`. -/
theorem exists_mem_oddSubsets_oddViolation_eq {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    ∃ F ∈ oddSubsets n, oddViolation R F = maxOddViolation R := by
  rw [maxOddViolation]
  simpa only [Finset.mem_image] using Finset.max'_mem _ ((oddSubsets_nonempty n).image _)
/-- Double-counting identity summing bad-edge rows of `x` into `∑_s |(badEdges F s)| * x s`. -/
theorem sum_mulVec_cycleEdgeRow_bad_eq {n : ℕ} [NeZero n] (F : Finset (ZMod (2 * n)))
    (x : CyclicState n → ℝ) :
    (∑ e : ZMod (2 * n), ∑ p : Bool × Bool, if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then
        (fullIncidenceMatrix n *ᵥ x) (cycleEdgeRow e p.1 p.2) else 0) =
      ∑ s : CyclicState n, ((badEdges F s).card : ℝ) * x s := by
  have hinner : ∀ e : ZMod (2 * n),
      (∑ p : Bool × Bool, if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then
        (fullIncidenceMatrix n *ᵥ x) (cycleEdgeRow e p.1 p.2) else 0) =
        ∑ s : CyclicState n, (if e ∈ badEdges F s then (1 : ℝ) else 0) * x s := fun e ↦ by
    simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, cycleEdgeRow_holds,
      mem_badEdges]
    trans ∑ p : Bool × Bool, ∑ s : CyclicState n, (if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then
      (if s (cycleVertex e) = p.1 ∧ s (cycleVertex (e + 1)) = p.2 then (1 : ℝ) else 0) * x s else 0)
    · refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rcases Bool.dichotomy (s (cycleVertex e)) with ha | ha <;>
        rcases Bool.dichotomy (s (cycleVertex (e + 1))) with hb | hb <;> simp [ha, hb]
  simp only [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
/-- Mutual exclusivity of odd violations: `oddViolation R F₁ + oddViolation R F₂ ≤ 0` for
`F₁ ≠ F₂`. -/
theorem oddViolation_add_nonpos_of_ne {n : ℕ} [NeZero n] (R : CyclicSystem n)
    {F₁ F₂ : Finset (ZMod (2 * n))} (hF₁ : Odd F₁.card) (hF₂ : Odd F₂.card) (hne : F₁ ≠ F₂) :
    oddViolation R F₁ + oddViolation R F₂ ≤ 0 := by
  let D : Finset (ZMod (2 * n)) := Finset.univ.filter fun e ↦ decide (e ∈ F₁) ≠ decide (e ∈ F₂)
  have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr (by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hne; ext e
    simpa [D] using (show e ∉ D by simp [hemp]))
  have hD_even : ¬ Odd D.card := by
    rw [odd_iff_natCast_zmod2_eq_one, ← sum_boolZMod2_mem D]
    have hterm : ∀ e : ZMod (2 * n), boolZMod2 (decide (e ∈ D)) =
        boolZMod2 (decide (e ∈ F₁)) + boolZMod2 (decide (e ∈ F₂)) := fun e ↦ by
      rw [show decide (e ∈ D) = decide (decide (e ∈ F₁) ≠ decide (e ∈ F₂)) by simp [D]]
      cases decide (e ∈ F₁) <;> cases decide (e ∈ F₂) <;> decide
    simp only [hterm, Finset.sum_add_distrib, sum_boolZMod2_mem,
      (odd_iff_natCast_zmod2_eq_one _).mp hF₁, (odd_iff_natCast_zmod2_eq_one _).mp hF₂]; decide
  have hD_two : 2 ≤ D.card := by rw [Nat.odd_iff] at hD_even; omega
  have h_on_D : ∀ e ∈ D, edgeBadProb R F₁ e + edgeBadProb R F₂ e = 1 := fun e he ↦ by
    have hne_e : decide (e ∈ F₁) ≠ decide (e ∈ F₂) := by simpa [D] using he
    rw [edgeBadProb_def, edgeBadProb_def, ← Finset.sum_add_distrib]
    have hpair : ∀ p : Bool × Bool,
        (if Bool.xor p.1 p.2 ≠ decide (e ∈ F₁) then cycleEdgeProb R e p.1 p.2 else 0) +
          (if Bool.xor p.1 p.2 ≠ decide (e ∈ F₂) then cycleEdgeProb R e p.1 p.2 else 0) =
          cycleEdgeProb R e p.1 p.2 := fun p ↦ by
      rcases Bool.dichotomy (Bool.xor p.1 p.2) with hx | hx <;>
        rcases Bool.dichotomy (decide (e ∈ F₁)) with h1 | h1 <;>
        rcases Bool.dichotomy (decide (e ∈ F₂)) with h2 | h2 <;> simp_all
    simp only [hpair, Fintype.sum_prod_type, sum_cycleEdgeProb]
  have hsum_ge : (2 : ℝ) ≤ ∑ e : ZMod (2 * n), (edgeBadProb R F₁ e + edgeBadProb R F₂ e) := by
    calc (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_two
      _ = ∑ e ∈ D, (1 : ℝ) := by simp
      _ = ∑ e ∈ D, (edgeBadProb R F₁ e + edgeBadProb R F₂ e) :=
          Finset.sum_congr rfl fun e he ↦ (h_on_D e he).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun e ↦
          add_nonneg (edgeBadProb_nonneg R F₁ e) (edgeBadProb_nonneg R F₂ e)
  rw [oddViolation_def, oddViolation_def]; rw [Finset.sum_add_distrib] at hsum_ge; linarith
private lemma cntf_bad_sum_le {n : ℕ} [NeZero n] {R : CyclicSystem n} {z : CyclicState n → ℝ}
    (hz : IsCNTFFeasible R z) (F : Finset (ZMod (2 * n))) :
    ∑ s, ((badEdges F s).card : ℝ) * z s ≤ 1 - oddViolation R F := by
  obtain ⟨hle_row, _⟩ := (mem_quasiCouplingPyramid_iff R z).mp ((isCNTFFeasible_iff R z).mp hz).1
  rw [oddViolation_def, sub_sub_cancel, ← sum_mulVec_cycleEdgeRow_bad_eq]
  refine Finset.sum_le_sum fun e _ ↦ ?_; rw [edgeBadProb_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs; exacts [cycleEdgeProb_def R e p.1 p.2 ▸ hle_row (cycleEdgeRow e p.1 p.2), le_rfl]
/-- Every feasible defective coupling `z` satisfies `oddViolation R F ≤ 1 - ∑ s, z s` on odd `F`. -/
theorem oddViolation_le_one_sub_sum_of_cntfFeasible {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFFeasible R z) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) : oddViolation R F ≤ 1 - ∑ s, z s := by
  obtain ⟨_, hnonneg⟩ := (isCNTFFeasible_iff R z).mp hz
  have h1 : ∑ s, z s ≤ ∑ s, ((badEdges F s).card : ℝ) * z s := Finset.sum_le_sum fun s _ ↦ by
    have hc : (1 : ℝ) ≤ ((badEdges F s).card : ℝ) := by exact_mod_cast one_le_card_badEdges hF s
    nlinarith [hnonneg s]
  linarith [cntf_bad_sum_le hz F]
private lemma sum_card_sub_one_mul_eq_zero {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) {x : CyclicState n → ℝ} (hx_nn : ∀ s, 0 ≤ x s)
    (hx_le : ∑ s, ((badEdges F s).card : ℝ) * x s ≤ ∑ s, x s) :
    ∀ s, 0 < x s → (badEdges F s).card = 1 := by
  have hdiff_nn : ∀ u : CyclicState n, 0 ≤ (((badEdges F u).card : ℝ) - 1) * x u := fun u ↦ by
    have hc : (1 : ℝ) ≤ ((badEdges F u).card : ℝ) := by exact_mod_cast one_le_card_badEdges hF u
    exact mul_nonneg (by linarith) (hx_nn u)
  have hsum_zero : ∑ u : CyclicState n, (((badEdges F u).card : ℝ) - 1) * x u = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun u _ ↦ hdiff_nn u)
    rw [show (∑ u, (((badEdges F u).card : ℝ) - 1) * x u) =
      (∑ u, ((badEdges F u).card : ℝ) * x u) - ∑ u, x u from by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]]; linarith
  intro s hs; have hle := Finset.single_le_sum (fun u _ ↦ hdiff_nn u) (Finset.mem_univ s)
  rcases mul_eq_zero.mp (le_antisymm (hsum_zero ▸ hle) (hdiff_nn s)) with hb | hx0
  · exact_mod_cast (by linarith : ((badEdges F s).card : ℝ) = 1)
  · linarith
/-- Complementary slackness for `CNTF`: if `z` is `CNTF`-feasible and attains
`1 - ∑ s, z s = oddViolation R F` on odd `F`, every `0 < z s` has `(badEdges F s).card = 1`. -/
theorem cntfFeasible_card_badEdges_of_pos {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFFeasible R z) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (heq : 1 - ∑ s, z s = oddViolation R F) {s : CyclicState n} (hs : 0 < z s) :
    (badEdges F s).card = 1 :=
  sum_card_sub_one_mul_eq_zero hF ((isCNTFFeasible_iff R z).mp hz).2
    (by linarith [cntf_bad_sum_le hz F]) s hs
/-- Every `0 < z s` of an optimal `CNTF` coupling `z` attaining `cntf R = oddViolation R F` on
odd `F` has `(badEdges F s).card = 1`. -/
theorem cntfOptimal_badEdges_of_pos {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFOptimal R z) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (heq : cntf R = oddViolation R F) {s : CyclicState n} (hs : 0 < z s) :
    (badEdges F s).card = 1 :=
  let ⟨hzf, hopt⟩ := (isCNTFOptimal_iff R z).mp hz
  cntfFeasible_card_badEdges_of_pos hzf hF (hopt.trans heq) hs
/-- Every odd-cycle violation bounds `cntf R` from below: `maxOddViolation R ≤ cntf R`. -/
theorem maxOddViolation_le_cntf {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    maxOddViolation R ≤ cntf R := by
  rw [maxOddViolation_le_iff]; intro F hF; rw [cntf_def]
  have hne : ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z}).Nonempty :=
    ⟨0, ⟨0, IsCNTFFeasible.zero R, by simp⟩⟩
  have hsup : sSup ((fun z : CyclicState n → ℝ ↦ ∑ s, z s) '' {z | IsCNTFFeasible R z}) ≤
      1 - oddViolation R F := csSup_le hne fun _ ⟨z, hz, hzs⟩ ↦ by
    subst hzs; linarith [oddViolation_le_one_sub_sum_of_cntfFeasible hz (mem_oddSubsets.mp hF)]
  linarith
private lemma cnt3_slack_identity {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) (F : Finset (ZMod (2 * n))) :
    ((n : ℝ) - 1) * (l1Norm y - 1) - oddViolation R F =
      ∑ s : CyclicState n, ((((badEdges F s).card : ℝ) - 1) * max (y s) 0 +
        ((2 * (n : ℝ) - 1) - ((badEdges F s).card : ℝ)) * max (-y s) 0) := by
  have hmul : fullIncidenceMatrix n *ᵥ y = R.fullProbVec := (isCNT3QuasiCoupling_iff R y).mp hy
  have hbad : (∑ e : ZMod (2 * n), edgeBadProb R F e) =
      ∑ s : CyclicState n, ((badEdges F s).card : ℝ) * y s := by
    simpa [edgeBadProb_def, cycleEdgeProb_def, hmul] using sum_mulVec_cycleEdgeRow_bad_eq F y
  have hpt : ∀ s : CyclicState n, ((((badEdges F s).card : ℝ) - 1) * max (y s) 0 +
      ((2 * (n : ℝ) - 1) - ((badEdges F s).card : ℝ)) * max (-y s) 0) =
      ((badEdges F s).card : ℝ) * y s - y s + ((n : ℝ) - 1) * (2 * max (-y s) 0) := fun s ↦ by
    rcases le_total 0 (y s) with hs | hs
    · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]; ring
    · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs)]; ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [oddViolation_def, hbad, hy.sum_eq_one, hy.l1Norm_sub_one_eq_two_mul_neg]; ring
private lemma cnt3_slack_term_nonneg {n : ℕ} [NeZero n] {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (y : CyclicState n → ℝ) (s : CyclicState n) :
    0 ≤ (((badEdges F s).card : ℝ) - 1) * max (y s) 0 +
      ((2 * (n : ℝ) - 1) - ((badEdges F s).card : ℝ)) * max (-y s) 0 := by
  have hlo : (1 : ℝ) ≤ ((badEdges F s).card : ℝ) := by exact_mod_cast one_le_card_badEdges hF s
  have hhi : ((badEdges F s).card : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    rw [← cast_two_mul_sub_one]; exact_mod_cast card_badEdges_le_two_mul_sub_one hF s
  exact add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
    (mul_nonneg (by linarith) (le_max_right _ _))
/-- Every quasi-coupling `y` satisfies `oddViolation R F ≤ (n - 1) * (l1Norm y - 1)` on odd `F`. -/
theorem oddViolation_le_sub_one_mul_l1Norm_sub_one {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) : oddViolation R F ≤ ((n : ℝ) - 1) * (l1Norm y - 1) :=
  have hid := cnt3_slack_identity hy F
  by linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ cnt3_slack_term_nonneg hF y s]
/-- Complementary slackness at equality in the odd-subset bound: `0 < y s` forces
`(badEdges F s).card = 1`. -/
theorem cnt3QuasiCoupling_card_badEdges_of_pos {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (heq : oddViolation R F = ((n : ℝ) - 1) * (l1Norm y - 1))
    {s : CyclicState n} (hs : 0 < y s) : (badEdges F s).card = 1 := by
  have hid := cnt3_slack_identity hy F; rw [heq, sub_self] at hid
  have hle := Finset.single_le_sum (fun u _ ↦ cnt3_slack_term_nonneg hF y u) (Finset.mem_univ s)
  rw [← hid, max_eq_left (le_of_lt hs), max_eq_right (by linarith), mul_zero, add_zero] at hle
  have hlo : (1 : ℝ) ≤ ((badEdges F s).card : ℝ) := by exact_mod_cast one_le_card_badEdges hF s
  rcases mul_eq_zero.mp (le_antisymm hle (mul_nonneg (by linarith) (le_of_lt hs))) with hb | hy0
  · exact_mod_cast (by linarith : ((badEdges F s).card : ℝ) = 1)
  · linarith
/-- Complementary slackness at equality in the odd-subset bound: `y s < 0` forces
`(badEdges F s).card = 2 * n - 1`. -/
theorem cnt3QuasiCoupling_card_badEdges_of_neg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3QuasiCoupling R y) {F : Finset (ZMod (2 * n))}
    (hF : Odd F.card) (heq : oddViolation R F = ((n : ℝ) - 1) * (l1Norm y - 1))
    {s : CyclicState n} (hs : y s < 0) : (badEdges F s).card = 2 * n - 1 := by
  have hid := cnt3_slack_identity hy F; rw [heq, sub_self] at hid
  have hle := Finset.single_le_sum (fun u _ ↦ cnt3_slack_term_nonneg hF y u) (Finset.mem_univ s)
  rw [← hid, max_eq_right (le_of_lt hs), max_eq_left (by linarith), mul_zero, zero_add] at hle
  have hhi : ((badEdges F s).card : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    rw [← cast_two_mul_sub_one]; exact_mod_cast card_badEdges_le_two_mul_sub_one hF s
  have hc := cast_two_mul_sub_one (n := n)
  rcases mul_eq_zero.mp (le_antisymm hle (mul_nonneg (by linarith) (by linarith))) with hb | hy0
  · exact_mod_cast (by linarith : ((badEdges F s).card : ℝ) = ((2 * n - 1 : ℕ) : ℝ))
  · linarith
end OddViolations
section ContextualityCharacterization
private lemma cycle_gluing_zmod {n : ℕ} [NeZero n] {T : ℝ}
    (μ : ZMod (2 * n) → Bool × Bool → ℝ) (hnn : ∀ e a b, 0 ≤ μ e (a, b))
    (hsum : ∀ e, ∑ p : Bool × Bool, μ e p = T)
    (hmarg : ∀ (e : ZMod (2 * n)) (b : Bool),
      μ e (false, b) + μ e (true, b) = μ (e + 1) (b, false) + μ (e + 1) (b, true))
    (hbell : ∀ F ∈ oddSubsets n, T ≤ ∑ e : ZMod (2 * n), ∑ p : Bool × Bool,
      if Bool.xor p.1 p.2 ≠ decide (e ∈ F) then μ e p else 0) :
    ∃ w : CyclicState n → ℝ, (∀ s, 0 ≤ w s) ∧
      ∀ e a b, (fullIncidenceMatrix n *ᵥ w) (cycleEdgeRow e a b) = μ e (a, b) := by
  have h2n : 2 ≤ 2 * n := by have := NeZero.pos n; omega
  let eqvE : Fin (2 * n) ≃ ZMod (2 * n) :=
    ⟨fun k ↦ (k.val : ZMod (2 * n)), fun e ↦ ⟨e.val, ZMod.val_lt e⟩,
      fun k ↦ by ext; exact ZMod.val_natCast_of_lt k.isLt, fun e ↦ ZMod.natCast_zmod_val e⟩
  have heqv_succ : ∀ k : Fin (2 * n),
      eqvE ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ = eqvE k + 1 := fun k ↦ by
    dsimp [eqvE]; rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  obtain ⟨wFin, hwFin_nn, hwFin_edge⟩ := cycle_gluing h2n (fun k ↦ μ (eqvE k))
    (fun k a b ↦ hnn (eqvE k) a b) (fun k ↦ hsum (eqvE k))
    (fun k b ↦ by rw [heqv_succ]; exact hmarg (eqvE k) b)
    (fun G hG ↦ by
      let F : Finset (ZMod (2 * n)) := G.map eqvE.toEmbedding
      have hb := hbell F (by simp [F, hG]); rw [← Equiv.sum_comp eqvE] at hb; simpa [F] using hb)
  let eqvS : (Fin (2 * n) → Bool) ≃ CyclicState n :=
    Equiv.arrowCongr (eqvE.trans cycleVertexEquiv) (Equiv.refl Bool)
  refine ⟨fun s ↦ wFin (eqvS.symm s), fun s ↦ hwFin_nn _, fun e a b ↦ ?_⟩
  obtain ⟨k, rfl⟩ := eqvE.surjective e; rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqvS]
  simp only [fullIncidenceMatrix_apply, cycleEdgeRow_holds, Equiv.symm_apply_apply]
  have hv0 : ∀ u : Fin (2 * n) → Bool, eqvS u (cycleVertex (eqvE k)) = u k := fun u ↦ by
    simp [eqvS, ← cycleVertexEquiv_apply]
  have hv1 : ∀ u : Fin (2 * n) → Bool, eqvS u (cycleVertex (eqvE k + 1)) =
      u ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := fun u ↦ by
    rw [← heqv_succ]; simp [eqvS, ← cycleVertexEquiv_apply]
  simp only [hv0, hv1, boole_mul]; exact hwFin_edge k a b
/-- A rank-`n` cyclic system `R` is noncontextual if and only if `maxOddViolation R ≤ 0`. -/
theorem isNoncontextual_iff_maxOddViolation_nonpos {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsNoncontextual R ↔ maxOddViolation R ≤ 0 := by
  constructor
  · intro hnc; obtain ⟨h, hh_nn, hh_eq⟩ := (isNoncontextual_iff R).mp hnc
    have hy : IsCNT3QuasiCoupling R h := (isCNT3QuasiCoupling_iff R h).mpr hh_eq
    have hl1 : l1Norm h = 1 := by
      rw [l1Norm_apply, Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg (hh_nn s), hy.sum_eq_one]
    rw [maxOddViolation_le_iff]; intro F hF
    have hle := oddViolation_le_sub_one_mul_l1Norm_sub_one hy (mem_oddSubsets.mp hF)
    rwa [hl1, sub_self, mul_zero] at hle
  · intro hle
    obtain ⟨w, hw_nn, hw_edge⟩ := cycle_gluing_zmod (n := n)
      (fun e p ↦ cycleEdgeProb R e p.1 p.2) (fun e a b ↦ cycleEdgeProb_nonneg R e a b)
      (fun e ↦ by rw [Fintype.sum_prod_type]; exact sum_cycleEdgeProb R e)
      (fun e b ↦ cycleEdgeProb_snd_eq_succ_fst R e b)
      (fun F hF ↦ by
        have hF_le := (oddViolation_le_maxOddViolation R hF).trans hle
        rw [oddViolation_def] at hF_le; simp only [edgeBadProb_def] at hF_le; linarith)
    exact (isNoncontextual_iff R).mpr
      ⟨w, hw_nn, fullIncidence_mulVec_eq_of_cycleEdgeRow R w hw_edge⟩
/-- A rank-`n` cyclic system `R` is contextual if and only if `0 < maxOddViolation R`. -/
theorem isContextual_iff_maxOddViolation_pos {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsContextual R ↔ 0 < maxOddViolation R := by
  rw [isContextual_iff, isNoncontextual_iff_maxOddViolation_nonpos, not_le]
/-- Every noncontextual cyclic system `R` satisfies `cntf R = 0`. -/
theorem IsNoncontextual.cntf_eq_zero {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (h : IsNoncontextual R) : cntf R = 0 := by
  obtain ⟨w, hw_nn, hw_eq⟩ := (isNoncontextual_iff R).mp h
  have hpyr := (isCNT3QuasiCoupling_iff_mem_pyramid_and_sum_eq_one R w).mp
    ((isCNT3QuasiCoupling_iff R w).mpr hw_eq)
  have hle := ((isCNTFFeasible_iff R w).mpr ⟨hpyr.1, hw_nn⟩).one_sub_sum_ge_cntf
  rw [hpyr.2, sub_self] at hle; exact le_antisymm hle (cntf_nonneg R)
/-- Every noncontextual cyclic system `R` satisfies `cnt3 R = 0`. -/
theorem IsNoncontextual.cnt3_eq_zero {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (h : IsNoncontextual R) : cnt3 R = 0 := by
  obtain ⟨w, hw_nn, hw_eq⟩ := (isNoncontextual_iff R).mp h
  have hy : IsCNT3QuasiCoupling R w := (isCNT3QuasiCoupling_iff R w).mpr hw_eq
  have hl1 : l1Norm w - 1 = 0 := by
    rw [hy.l1Norm_sub_one_eq_two_mul_neg]; simp [fun s ↦ max_eq_right (neg_nonpos.mpr (hw_nn s))]
  refine le_antisymm (hl1 ▸ hy.cnt3_le_l1Norm_sub_one) ?_
  rw [cnt3_def]; refine le_csInf ⟨0, ⟨w, hy, hl1⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; have hu' : IsCNT3QuasiCoupling R u := hu; linarith [hu'.one_le_l1Norm]
/-- If `R` is contextual, a unique odd subset `F` attains `oddViolation R F = maxOddViolation R`. -/
theorem IsContextual.existsUnique_maxOddViolation {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) :
    ∃! F : Finset (ZMod (2 * n)), F ∈ oddSubsets n ∧ oddViolation R F = maxOddViolation R := by
  have hpos : 0 < maxOddViolation R := (isContextual_iff_maxOddViolation_pos R).mp hc
  obtain ⟨F, hF, hFeq⟩ := exists_mem_oddSubsets_oddViolation_eq R
  refine ⟨F, ⟨hF, hFeq⟩, fun F' ⟨hF', hF'eq⟩ ↦ ?_⟩; by_contra hne
  linarith [oddViolation_add_nonpos_of_ne R (mem_oddSubsets.mp hF') (mem_oddSubsets.mp hF) hne]
private lemma sub_one_pos_of_system {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    (0 : ℝ) < (n : ℝ) - 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
  linarith
private lemma mulVec_ite_state {n : ℕ} [NeZero n] (v : CyclicState n) (α : ℝ) (r : FullRow n) :
    (fullIncidenceMatrix n *ᵥ fun s ↦ if s = v then α else 0) r = if r.holds v then α else 0 := by
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ v]; simp only [Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
private lemma contextual_gluing_core {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) (v : CyclicState n)
    (hv : (badEdges F v).card = 2 * n - 1) :
    let α := oddViolation R F / (2 * ((n : ℝ) - 1))
    ∃ w : CyclicState n → ℝ, (∀ s, 0 ≤ w s) ∧ w v = 0 ∧ ∑ s, w s = 1 + α ∧
      fullIncidenceMatrix n *ᵥ w = (fun r ↦ R.fullProbVec r + if r.holds v then α else 0) ∧
      IsCNT3QuasiCoupling R (fun s ↦ w s - if s = v then α else 0) ∧
      l1Norm (fun s ↦ w s - if s = v then α else 0) - 1 = maxOddViolation R / ((n : ℝ) - 1) := by
  have hn_pos := sub_one_pos_of_system R
  have hv_pos : 0 < oddViolation R F := hFmax ▸ (isContextual_iff_maxOddViolation_pos R).mp hc
  set α : ℝ := oddViolation R F / (2 * ((n : ℝ) - 1))
  have hα_pos : 0 < α := div_pos hv_pos (by linarith)
  have hα_mul : 2 * ((n : ℝ) - 1) * α = oddViolation R F := by
    dsimp [α]; field_simp [ne_of_gt hn_pos]
  let μ' : ZMod (2 * n) → Bool × Bool → ℝ := fun e p ↦ cycleEdgeProb R e p.1 p.2 +
    if v (cycleVertex e) = p.1 ∧ v (cycleVertex (e + 1)) = p.2 then α else 0
  have hc2n := cast_two_mul_sub_one (n := n)
  have hbad_μ' : ∀ F' : Finset (ZMod (2 * n)), (∑ e : ZMod (2 * n), ∑ p : Bool × Bool,
      if Bool.xor p.1 p.2 ≠ decide (e ∈ F') then μ' e p else 0) =
      (∑ e, edgeBadProb R F' e) + ((badEdges F' v).card : ℝ) * α := fun F' ↦ by
    have hterm : ∀ e : ZMod (2 * n), (∑ p : Bool × Bool,
        if Bool.xor p.1 p.2 ≠ decide (e ∈ F') then μ' e p else 0) =
        edgeBadProb R F' e + if e ∈ badEdges F' v then α else 0 := fun e ↦ by
      simp only [μ', edgeBadProb_def, mem_badEdges, ite_add_zero, Finset.sum_add_distrib]; congr 1
      have hsub : ∀ p : Bool × Bool,
          (if Bool.xor p.1 p.2 ≠ decide (e ∈ F') then
            if v (cycleVertex e) = p.1 ∧ v (cycleVertex (e + 1)) = p.2 then α else 0 else 0) =
          if Bool.xor (v (cycleVertex e)) (v (cycleVertex (e + 1))) ≠ decide (e ∈ F') then
            if v (cycleVertex e) = p.1 ∧ v (cycleVertex (e + 1)) = p.2 then α else 0 else 0 :=
        fun p ↦ by split_ifs with h1 h2 h3 <;> try rfl
                   all_goals simp_all
      simp_rw [hsub]; split_ifs with h
      · exact sum_bool_pair_ite_eq (v (cycleVertex e)) (v (cycleVertex (e + 1))) α
      · exact Finset.sum_const_zero
    simp only [hterm, Finset.sum_add_distrib]; congr 1
    rw [show (fun e ↦ if e ∈ badEdges F' v then α else 0) =
        fun e ↦ (if e ∈ badEdges F' v then (1 : ℝ) else 0) * α from by funext e; split_ifs <;> ring,
      ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  obtain ⟨w, hw_nn, hw_edge⟩ := cycle_gluing_zmod (n := n) (T := 1 + α) μ'
    (fun e a b ↦ by dsimp [μ']; split_ifs <;> linarith [cycleEdgeProb_nonneg R e a b])
    (fun e ↦ by
      simp only [μ', Finset.sum_add_distrib]
      rw [Fintype.sum_prod_type, sum_cycleEdgeProb R e, sum_bool_pair_ite_eq])
    (fun e b ↦ by
      simp only [μ']; have hce := cycleEdgeProb_snd_eq_succ_fst R e b
      rcases Bool.dichotomy (v (cycleVertex e)) with h0 | h0 <;>
        rcases Bool.dichotomy (v (cycleVertex (e + 1))) with h1 | h1 <;>
        rcases Bool.dichotomy (v (cycleVertex (e + 1 + 1))) with h2 | h2 <;>
        cases b <;> simp_all <;> linarith)
    (fun F' hF' ↦ by
      rw [hbad_μ']; have hodd_def := oddViolation_def R F'
      by_cases heqF : F' = F
      · subst heqF; rw [hv, hc2n]; linarith
      · have hneg := oddViolation_add_nonpos_of_ne R
          (mem_oddSubsets.mp hF') (mem_oddSubsets.mp hF) heqF
        have hlo : (1 : ℝ) ≤ ((badEdges F' v).card : ℝ) := by
          exact_mod_cast one_le_card_badEdges (mem_oddSubsets.mp hF') v
        nlinarith)
  let y : CyclicState n → ℝ := fun s ↦ w s - if s = v then α else 0
  have hy_full : fullIncidenceMatrix n *ᵥ y = R.fullProbVec :=
    fullIncidence_mulVec_eq_of_cycleEdgeRow R y fun e a b ↦ by
      rw [show y = w - fun s ↦ if s = v then α else 0 from rfl, Matrix.mulVec_sub, Pi.sub_apply,
        hw_edge e a b, mulVec_ite_state]; simp only [cycleEdgeRow_holds, μ']; ring
  have hy_qc : IsCNT3QuasiCoupling R y := (isCNT3QuasiCoupling_iff R y).mpr hy_full
  have hw_full : fullIncidenceMatrix n *ᵥ w =
      fun r ↦ R.fullProbVec r + if r.holds v then α else 0 := by
    ext r; rw [show w = y + fun s ↦ if s = v then α else 0 from by funext s; simp [y],
      Matrix.mulVec_add, Pi.add_apply, hy_full, mulVec_ite_state]
  have hw_sum : ∑ s, w s = 1 + α := by
    have hys : (∑ s, y s) = (∑ s, w s) - α := by simp [y, Finset.sum_sub_distrib]
    linarith [hy_qc.sum_eq_one]
  have hw_v : w v = 0 := by
    have hbad_w := sum_mulVec_cycleEdgeRow_bad_eq F w
    simp only [hw_edge] at hbad_w; rw [hbad_μ' F, hv, hc2n] at hbad_w
    have hlhs : (∑ e, edgeBadProb R F e) + (2 * (n : ℝ) - 1) * α = 1 + α := by
      linarith [oddViolation_def R F]
    have hcard_one := sum_card_sub_one_mul_eq_zero (mem_oddSubsets.mp hF) hw_nn (by linarith)
    by_contra hne0; have hc1 := hcard_one v (lt_of_le_of_ne (hw_nn v) (Ne.symm hne0))
    have h2le := R.two_le; omega
  have hl1_y : l1Norm y - 1 = maxOddViolation R / ((n : ℝ) - 1) := by
    rw [hy_qc.l1Norm_sub_one_eq_two_mul_neg]
    have hterm : ∀ s : CyclicState n, max (-y s) 0 = if s = v then α else 0 := fun s ↦ by
      by_cases hs : s = v
      · subst hs; simp [y, hw_v, max_eq_left (le_of_lt hα_pos)]
      · simp [y, hs, max_eq_right (neg_nonpos.mpr (hw_nn s))]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hFmax, α]
    field_simp [ne_of_gt hn_pos]
  exact ⟨w, hw_nn, hw_v, hw_sum, hw_full, hy_qc, hl1_y⟩
/-- Every cyclic system `R` admits at least one signed quasi-coupling `y`. -/
theorem exists_cnt3QuasiCoupling {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    ∃ y : CyclicState n → ℝ, IsCNT3QuasiCoupling R y := by
  by_cases hnc : IsNoncontextual R
  · obtain ⟨w, _, hw⟩ := (isNoncontextual_iff R).mp hnc
    exact ⟨w, (isCNT3QuasiCoupling_iff R w).mpr hw⟩
  · obtain ⟨F, hF, hFmax⟩ := exists_mem_oddSubsets_oddViolation_eq R
    obtain ⟨v, _, hv_card, _⟩ :=
      exists_state_compl_singleton_badEdges (mem_oddSubsets.mp hF) 0 false
    obtain ⟨w, _, _, _, _, hy_qc, _⟩ :=
      contextual_gluing_core ((isContextual_iff R).mpr hnc) hF hFmax v hv_card
    exact ⟨_, hy_qc⟩
/-- Nonnegativity of `cnt3 R` on every cyclic system `R`. -/
theorem cnt3_nonneg {n : ℕ} [NeZero n] (R : CyclicSystem n) : 0 ≤ cnt3 R := by
  obtain ⟨y₀, hy₀⟩ := exists_cnt3QuasiCoupling R; rw [cnt3_def]
  refine le_csInf ⟨l1Norm y₀ - 1, ⟨y₀, hy₀, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; have hy' : IsCNT3QuasiCoupling R y := hy; linarith [hy'.one_le_l1Norm]
/-- Every odd-cycle violation bounds `(n - 1) * cnt3 R` from below. -/
theorem maxOddViolation_le_sub_one_mul_cnt3 {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    maxOddViolation R ≤ ((n : ℝ) - 1) * cnt3 R := by
  have hn_pos := sub_one_pos_of_system R; obtain ⟨y₀, hy₀⟩ := exists_cnt3QuasiCoupling R
  have hdiv : maxOddViolation R / ((n : ℝ) - 1) ≤ cnt3 R := by
    rw [cnt3_def]; refine le_csInf ⟨l1Norm y₀ - 1, ⟨y₀, hy₀, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; have hy' : IsCNT3QuasiCoupling R y := hy
    obtain ⟨F, hF, hFmax⟩ := exists_mem_oddSubsets_oddViolation_eq R
    have hle := oddViolation_le_sub_one_mul_l1Norm_sub_one hy' (mem_oddSubsets.mp hF)
    rw [hFmax] at hle; exact (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith [(div_le_iff₀ hn_pos).mp hdiv]
/-- For any contextual cyclic system `R`, `cnt3 R = maxOddViolation R / (n - 1)`. -/
theorem IsContextual.cnt3_eq_maxOddViolation_div {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) : cnt3 R = maxOddViolation R / ((n : ℝ) - 1) := by
  have hn_pos := sub_one_pos_of_system R
  obtain ⟨F, hF, hFmax⟩ := exists_mem_oddSubsets_oddViolation_eq R
  obtain ⟨v, _, hv_card, _⟩ := exists_state_compl_singleton_badEdges (mem_oddSubsets.mp hF) 0 false
  obtain ⟨_, _, _, _, _, hy_qc, hl1_y⟩ := contextual_gluing_core hc hF hFmax v hv_card
  exact le_antisymm (hl1_y ▸ hy_qc.cnt3_le_l1Norm_sub_one)
    ((div_le_iff₀ hn_pos).mpr (by linarith [maxOddViolation_le_sub_one_mul_cnt3 R]))
/-- Exact formula `cnt3 R = max 0 (maxOddViolation R) / (n - 1)` for all cyclic systems `R`. -/
theorem cnt3_eq_max_zero_div {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cnt3 R = max 0 (maxOddViolation R) / ((n : ℝ) - 1) := by
  by_cases hnc : IsNoncontextual R
  · rw [hnc.cnt3_eq_zero, max_eq_left ((isNoncontextual_iff_maxOddViolation_nonpos R).mp hnc),
      zero_div]
  · have hc : IsContextual R := (isContextual_iff R).mpr hnc
    rw [hc.cnt3_eq_maxOddViolation_div,
      max_eq_right (le_of_lt ((isContextual_iff_maxOddViolation_pos R).mp hc))]
/-- Strictly positive `cnt3 R` for every contextual cyclic system `R`. -/
theorem IsContextual.cnt3_pos {n : ℕ} [NeZero n] {R : CyclicSystem n} (hc : IsContextual R) :
    0 < cnt3 R := by
  rw [hc.cnt3_eq_maxOddViolation_div]
  exact div_pos ((isContextual_iff_maxOddViolation_pos R).mp hc) (sub_one_pos_of_system R)
/-- A cyclic system `R` is noncontextual if and only if `cnt3 R = 0`. -/
theorem isNoncontextual_iff_cnt3_eq_zero {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsNoncontextual R ↔ cnt3 R = 0 :=
  ⟨IsNoncontextual.cnt3_eq_zero, fun h0 ↦ by
    by_contra hnc; linarith [((isContextual_iff R).mpr hnc).cnt3_pos]⟩
/-- Given contextual `R`, maximizing `F`, and `v` with `(badEdges F v).card = 2 * n - 1`,
builds `w ≥ 0` with `w v = 0`, mass `1 + cnt3 R / 2`, and optimal single-negative quasi-coupling. -/
theorem exists_w_single_neg_of_card_badEdges {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) (v : CyclicState n)
    (hv : (badEdges F v).card = 2 * n - 1) :
    ∃ w : CyclicState n → ℝ, (∀ s, 0 ≤ w s) ∧ w v = 0 ∧ ∑ s, w s = 1 + cnt3 R / 2 ∧
      fullIncidenceMatrix n *ᵥ w = (fun r ↦ R.fullProbVec r + if r.holds v then cnt3 R / 2 else 0) ∧
      IsCNT3Optimal R (fun s ↦ w s - if s = v then cnt3 R / 2 else 0) := by
  obtain ⟨w, hw_nn, hw_v, hw_sum, hw_full, hy_qc, hl1_y⟩ :=
    contextual_gluing_core hc hF hFmax v hv
  have hα_eq : oddViolation R F / (2 * ((n : ℝ) - 1)) = cnt3 R / 2 := by
    rw [hFmax, hc.cnt3_eq_maxOddViolation_div, div_div, mul_comm]
  rw [hα_eq] at hw_sum hw_full hy_qc hl1_y; rw [← hc.cnt3_eq_maxOddViolation_div] at hl1_y
  exact ⟨w, hw_nn, hw_v, hw_sum, hw_full, (isCNT3Optimal_iff R _).mpr ⟨hy_qc, hl1_y⟩⟩
private lemma cnt3Optimal_eq_bound {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hFmax : oddViolation R F = maxOddViolation R)
    {y : CyclicState n → ℝ} (hy : IsCNT3Optimal R y) :
    IsCNT3QuasiCoupling R y ∧ oddViolation R F = ((n : ℝ) - 1) * (l1Norm y - 1) := by
  obtain ⟨hy_qc, hl1⟩ := (isCNT3Optimal_iff R y).mp hy; refine ⟨hy_qc, ?_⟩
  rw [hl1, hc.cnt3_eq_maxOddViolation_div, hFmax]
  exact (mul_div_cancel₀ _ (ne_of_gt (sub_one_pos_of_system R))).symm
/-- Every `0 < y s` of an optimal `CNT3` quasi-coupling `y` has `(badEdges F s).card = 1`. -/
theorem cnt3Optimal_badEdges_of_pos {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) {y : CyclicState n → ℝ}
    (hy : IsCNT3Optimal R y) {s : CyclicState n} (hs : 0 < y s) : (badEdges F s).card = 1 :=
  let ⟨hy_qc, heq⟩ := cnt3Optimal_eq_bound hc hFmax hy
  cnt3QuasiCoupling_card_badEdges_of_pos hy_qc (mem_oddSubsets.mp hF) heq hs
/-- Every `y s < 0` of an optimal `CNT3` quasi-coupling `y` has
`(badEdges F s).card = 2 * n - 1`. -/
theorem cnt3Optimal_badEdges_of_neg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {F : Finset (ZMod (2 * n))} (hF : F ∈ oddSubsets n)
    (hFmax : oddViolation R F = maxOddViolation R) {y : CyclicState n → ℝ}
    (hy : IsCNT3Optimal R y) {s : CyclicState n} (hs : y s < 0) :
    (badEdges F s).card = 2 * n - 1 :=
  let ⟨hy_qc, heq⟩ := cnt3Optimal_eq_bound hc hFmax hy
  cnt3QuasiCoupling_card_badEdges_of_neg hy_qc (mem_oddSubsets.mp hF) heq hs
end ContextualityCharacterization
end Papers.arxiv_2305_16574
