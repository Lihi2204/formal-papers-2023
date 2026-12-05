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

public import Papers.arxiv_2310_17762.PostProcess
public import CslibFrontier.Probability.BitString.AffineHash.Word
public import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cai Protocol Infrastructure: Pairwise-Independent Isolation and `NP^A`-Oracle Decider

Builds the algorithmic and combinatorial foundations for Cai's theorem (`S_2P^A ⊆ ZPP^{NP^A}`,
`S_2E^A ⊆ ZPE^{NP^A}`, and `FS_2P^A → FZPP^{NP^A}`):

* `sixteen_mul_card_filter_unique_ge`: pairwise-independent subset isolation lemma.
* `two_pow_mul_card_filter_forall_block_le_of_sixteen`: `15/16` independent-block amplification.
* `CaiQuery`, `encCaiQuery`, `caiQueryLang`, `caiQueryLang_mem_NPWithOracle`: unified `NP^A`
  oracle language for iterative halving.
* `caiDecider`, `computableInPolyTimeWithOracle_caiDecider`: unified polynomial-time `NP^A`-oracle
  randomized decider.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Probability Finset Turing.MultiTapeTM

/-! ### `ZPP^{NP}` Complexity Classes -/

/-- `ZPP^{NP}`: zero-error probabilistic polynomial time with an `NP` oracle. -/
@[expose] def ZPPNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPPWithOracle O enc

/-- Relativized `ZPP^{NP^A}`: zero-error probabilistic polynomial time with an `NP^A` oracle. -/
@[expose] def ZPPNPOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NPWithOracle A encBits, ZPPWithOracle O enc

/-- Relative to the empty oracle, `ZPPNPOracle ∅` coincides with `ZPPNP`. -/
theorem ZPPNPOracle_empty_eq_ZPPNP {α : Type} (enc : α ↪ List Bool) :
    ZPPNPOracle (∅ : Set (List Bool)) enc = ZPPNP enc := by
  simp only [ZPPNPOracle, ZPPNP, NPWithOracle_eq_NP empty_mem_P]

/-! ### Pairwise-Independent Subset Isolation and Amplification -/

/-- **Pairwise-independent subset isolation lemma**: if `G ⊆ B` has `#B ≤ 2 * #G` and
`2 * #B ≤ |Y| < 4 * #B`, then at least a `1 / 16` fraction of seeds `s` isolate a unique element
of `B` at `y₀` that lies in `G`. -/
theorem sixteen_mul_card_filter_unique_ge
    {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    {G B : Finset X} (hGB : G ⊆ B) (hhalf : #B ≤ 2 * #G)
    (hlo : 2 * #B ≤ Fintype.card Y) (hhi : Fintype.card Y < 4 * #B)
    (y₀ : Y) :
    Fintype.card ι ≤
      16 * #{s : ι | ∃ g ∈ G, h s g = y₀ ∧ ∀ b ∈ B, h s b = y₀ → b = g} := by
  classical
  have hBpos : 0 < #B := by omega
  have hYpos : 0 < Fintype.card Y := by omega
  have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₀, _⟩ := hGne
  have hιpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (hh.nonempty g₀ y₀)
  let U : X → Finset ι := fun g =>
    univ.filter fun s => h s g = y₀ ∧ ∀ b ∈ B, h s b = y₀ → b = g
  let Good : Finset ι :=
    univ.filter fun s => ∃ g ∈ G, h s g = y₀ ∧ ∀ b ∈ B, h s b = y₀ → b = g
  have hdisj : (G : Set X).PairwiseDisjoint U := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [U, mem_filter, mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.2 g₂ (hGB hg₂) hs₂.1).symm
  have hsubGood : G.biUnion U ⊆ Good := by
    intro s hs
    rw [mem_biUnion] at hs
    obtain ⟨g, hg, hsU⟩ := hs
    simp only [U, Good, mem_filter, mem_univ, true_and] at hsU ⊢
    exact ⟨g, hg, hsU⟩
  have hsumLe : ∑ g ∈ G, #(U g) ≤ #Good := by
    rw [← card_biUnion hdisj]
    exact card_le_card hsubGood
  have hUg : ∀ g ∈ G, (Fintype.card ι : ℚ) / (2 * Fintype.card Y) ≤ (#(U g) : ℚ) := by
    intro g hg
    have hcover : (univ.filter fun s : ι => h s g = y₀) ⊆
        U g ∪ (B.erase g).biUnion (fun b => univ.filter fun s : ι => h s g = y₀ ∧ h s b = y₀) := by
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      by_cases hall : ∀ b ∈ B, h s b = y₀ → b = g
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ s, hs, hall⟩)
      · push Not at hall
        obtain ⟨b, hbB, hsb, hne⟩ := hall
        refine mem_union_right _ (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hne, hbB⟩, ?_⟩)
        simp [hs, hsb]
    have hcard : #{s : ι | h s g = y₀} ≤
        #(U g) + ∑ b ∈ B.erase g, #{s : ι | h s g = y₀ ∧ h s b = y₀} := by
      calc #{s : ι | h s g = y₀}
          ≤ #(U g ∪ (B.erase g).biUnion
              (fun b => univ.filter fun s : ι => h s g = y₀ ∧ h s b = y₀)) := card_le_card hcover
        _ ≤ #(U g) + #((B.erase g).biUnion
              (fun b => univ.filter fun s : ι => h s g = y₀ ∧ h s b = y₀)) := card_union_le _ _
        _ ≤ #(U g) + ∑ b ∈ B.erase g, #{s : ι | h s g = y₀ ∧ h s b = y₀} :=
            Nat.add_le_add_left card_biUnion_le _
    have hcardQ : (#{s : ι | h s g = y₀} : ℚ) ≤
        (#(U g) : ℚ) + ∑ b ∈ B.erase g, (#{s : ι | h s g = y₀ ∧ h s b = y₀} : ℚ) := by
      exact_mod_cast hcard
    have hιQ : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hιpos)
    have hYQ : (Fintype.card Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hYpos)
    have h1 : (#{s : ι | h s g = y₀} : ℚ) = (Fintype.card ι : ℚ) / (Fintype.card Y : ℚ) := by
      have hd := hh.dens_filter_apply_eq g y₀
      rw [Finset.dens_eq_card_div_card] at hd
      have hfeq : #{s : ι | h s g = y₀} = (univ.filter fun i : ι => h i g = y₀).card := by
        congr 1
      rw [hfeq]
      have hdQ : ((univ.filter fun i : ι => h i g = y₀).card : ℚ) / (Fintype.card ι : ℚ) =
          1 / (Fintype.card Y : ℚ) := by
        have hcast := congrArg ((↑) : ℚ≥0 → ℚ) hd
        push_cast at hcast
        simpa [one_div] using hcast
      field_simp [hιQ, hYQ] at hdQ ⊢
      linarith
    have h2 : ∀ b ∈ B.erase g,
        (#{s : ι | h s g = y₀ ∧ h s b = y₀} : ℚ) =
          (Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ)) := by
      intro b hb
      have hne : g ≠ b := (ne_of_mem_erase hb).symm
      have hd := hh.dens_filter_apply_eq_and_apply_eq hne y₀ y₀
      rw [Finset.dens_eq_card_div_card] at hd
      have hfeq : #{s : ι | h s g = y₀ ∧ h s b = y₀} =
          (univ.filter fun i : ι => h i g = y₀ ∧ h i b = y₀).card := by
        congr 1
      rw [hfeq]
      have hdQ :
          ((univ.filter fun i : ι => h i g = y₀ ∧ h i b = y₀).card : ℚ) / (Fintype.card ι : ℚ) =
            1 / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ)) := by
        have hcast := congrArg ((↑) : ℚ≥0 → ℚ) hd
        push_cast at hcast
        simpa [one_div, sq] using hcast
      field_simp [hιQ, hYQ] at hdQ ⊢
      linarith
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at hcardQ
    have herase : (#(B.erase g) : ℚ) ≤ (#B : ℚ) := by
      exact_mod_cast card_erase_le
    have hloQ : 2 * (#B : ℚ) ≤ (Fintype.card Y : ℚ) := by exact_mod_cast hlo
    have hYposQ : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr hYpos
    have hιposQ : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr hιpos
    have hcoll : (#(B.erase g) : ℚ) *
        ((Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ))) ≤
        (Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ)) := by
      have hdivpos : (0 : ℚ) ≤
        (Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ)) :=
        by positivity
      calc (#(B.erase g) : ℚ) *
            ((Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ)))
          ≤ (#B : ℚ) * ((Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ))) :=
            mul_le_mul_of_nonneg_right herase hdivpos
        _ ≤ ((Fintype.card Y : ℚ) / 2) *
            ((Fintype.card ι : ℚ) / ((Fintype.card Y : ℚ) * (Fintype.card Y : ℚ))) :=
            mul_le_mul_of_nonneg_right (by linarith) hdivpos
        _ = (Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ)) := by
            field_simp [hYQ]
    have hsub : (Fintype.card ι : ℚ) / (Fintype.card Y : ℚ) -
        (Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ)) =
        (Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ)) := by
      field_simp [hYQ]; ring
    linarith
  have hGoodQ : (Fintype.card ι : ℚ) ≤ 16 * (#Good : ℚ) := by
    have hsumQ : ∑ g ∈ G, ((Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ))) ≤
        (#Good : ℚ) := by
      calc ∑ g ∈ G, ((Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ)))
          ≤ ∑ g ∈ G, (#(U g) : ℚ) := Finset.sum_le_sum hUg
        _ ≤ (#Good : ℚ) := by exact_mod_cast hsumLe
    rw [Finset.sum_const, nsmul_eq_mul] at hsumQ
    have hhalfQ : (#B : ℚ) ≤ 2 * (#G : ℚ) := by exact_mod_cast hhalf
    have hhiQ : (Fintype.card Y : ℚ) ≤ 4 * (#B : ℚ) := by
      have : Fintype.card Y ≤ 4 * #B := le_of_lt hhi
      exact_mod_cast this
    have hYposQ : (0 : ℚ) < (Fintype.card Y : ℚ) := Nat.cast_pos.mpr hYpos
    have hιposQ : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr hιpos
    have hmul : (Fintype.card ι : ℚ) / 16 ≤
        (#G : ℚ) * ((Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ))) := by
      have hGge : (Fintype.card Y : ℚ) / 8 ≤ (#G : ℚ) := by linarith
      calc (Fintype.card ι : ℚ) / 16
          = ((Fintype.card Y : ℚ) / 8) * ((Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ))) := by
            field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hYpos)]; ring
        _ ≤ (#G : ℚ) * ((Fintype.card ι : ℚ) / (2 * (Fintype.card Y : ℚ))) :=
            mul_le_mul_of_nonneg_right hGge (by positivity)
    linarith
  exact_mod_cast hGoodQ

private theorem two_pow_mul_fifteen_pow_le_sixteen_pow (e : ℕ) :
    2 ^ e * 15 ^ (11 * e) ≤ 16 ^ (11 * e) := by
  have hbase : 2 * 15 ^ 11 ≤ 16 ^ 11 := by decide
  calc 2 ^ e * 15 ^ (11 * e)
      = (2 * 15 ^ 11) ^ e := by rw [mul_pow, ← pow_mul]
    _ ≤ (16 ^ 11) ^ e := Nat.pow_le_pow_left hbase e
    _ = 16 ^ (11 * e) := by rw [← pow_mul]

/-- Independent amplification of a `1 / 16` success event over `11 * e` trials reduces failure
probability to at most `2 ^ (-e)`. -/
theorem two_pow_mul_card_filter_forall_block_le_of_sixteen {L e : ℕ}
    (P : BitString L → Prop) [DecidablePred P]
    (hfail : 2 ^ L ≤ 16 * #{s : BitString L | ¬P s}) :
    2 ^ e * #{w : BitString (11 * e * L) | ∀ j : Fin (11 * e), P (block w j)} ≤
      2 ^ (11 * e * L) := by
  have hsum : #{s : BitString L | P s} + #{s : BitString L | ¬P s} = 2 ^ L := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hP : 16 * #{s : BitString L | P s} ≤ 15 * 2 ^ L := by omega
  rw [card_filter_forall_block]
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 16 ^ (11 * e))
  calc 16 ^ (11 * e) * (2 ^ e * #{s : BitString L | P s} ^ (11 * e))
      = 2 ^ e * (16 * #{s : BitString L | P s}) ^ (11 * e) := by rw [mul_pow]; ring
    _ ≤ 2 ^ e * (15 * 2 ^ L) ^ (11 * e) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _)
    _ = (2 ^ e * 15 ^ (11 * e)) * 2 ^ (11 * e * L) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm L]; ring
    _ ≤ 16 ^ (11 * e) * 2 ^ (11 * e * L) :=
        Nat.mul_le_mul_right _ (two_pow_mul_fifteen_pow_le_sixteen_pow e)

/-- There exists a hash output dimension `r ∈ [1, m + 1]` with `2 * b ≤ 2 ^ r < 4 * b`. -/
theorem exists_level_between {m b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ 2 ^ m) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ 2 * b ≤ 2 ^ r ∧ 2 ^ r < 4 * b := by
  let r := Nat.clog 2 (2 * b)
  have hgt : 1 < 2 * b := by omega
  have hrpos : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (2 * b)
    change 2 * b ≤ 2 ^ r at hle
    rw [h0, pow_zero] at hle
    omega
  refine ⟨r, hrpos, ?_, Nat.le_pow_clog (by decide) (2 * b), ?_⟩
  · have hle : 2 * b ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
    exact Nat.clog_le_of_le_pow hle
  · have hlt : 2 ^ (r - 1) < 2 * b := Nat.pow_pred_clog_lt_self 2 hgt
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega

/-! ### Unified `NP^A` Oracle Language for Cai's Protocol -/

/-- Tagged query type for the `NP^A` oracle used in Cai's protocol:
* `.inl ((a, m), (X, ((r, seed), pref)))`: existence of an uncovered `y ∈ {0,1}^m` (with optional
  affine-hash-to-zero constraint when `r > 0`) extending `pref`;
* `.inr (.inl ((a, m), (X, (r, seed))))`: existence of two distinct uncovered `y₁ ≠ y₂ ∈ {0,1}^m`
  both hashing to zero under `(r, seed)`;
* `.inr (.inr ((a, m), (Y, pref)))`: existence of a row `x ∈ {0,1}^m` covering all `y ∈ Y` and
  extending `pref`. -/
abbrev CaiQuery (α : Type) :=
  ((α × ℕ) × (List (List Bool) × ((ℕ × List Bool) × List Bool))) ⊕
  (((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) ⊕
   ((α × ℕ) × (List (List Bool) × List Bool)))

private abbrev encCaiQ0 {α : Type} (enc : α ↪ List Bool) :=
  encPair (encPair enc encUnary)
    (encPair (encList encBits) (encPair (encPair encUnary encBits) encBits))

private abbrev encCaiQ1 {α : Type} (enc : α ↪ List Bool) :=
  encPair (encPair enc encUnary) (encPair (encList encBits) (encPair encUnary encBits))

private abbrev encCaiQ2 {α : Type} (enc : α ↪ List Bool) :=
  encPair (encPair enc encUnary) (encPair (encList encBits) encBits)

/-- Bitstring encoding of `CaiQuery α`, with length parameters in unary. -/
@[expose] def encCaiQuery {α : Type} (enc : α ↪ List Bool) : CaiQuery α ↪ List Bool :=
  encSum
    (encPair (encPair enc encUnary)
      (encPair (encList encBits) (encPair (encPair encUnary encBits) encBits)))
    (encSum
      (encPair (encPair enc encUnary)
        (encPair (encList encBits) (encPair encUnary encBits)))
      (encPair (encPair enc encUnary) (encPair (encList encBits) encBits)))

/-- The `NP^A` oracle language answering the three query types for an `A`-oracle verifier `V`. -/
@[expose] def caiQueryLang {α : Type} (V : α × (List Bool × List Bool) → Bool) :
    Set (CaiQuery α) :=
  {q | match q with
    | .inl ((a, m), (X, ((r, seed), pref))) =>
      ∃ y : List Bool, y.length = m ∧ (∀ x ∈ X, V (a, (x, y)) = false) ∧
        (r = 0 ∨ hashZero r m seed y = true) ∧ y.take pref.length = pref
    | .inr (.inl ((a, m), (X, (r, seed)))) =>
      ∃ y₁ y₂ : List Bool, y₁.length = m ∧ y₂.length = m ∧ y₁ ≠ y₂ ∧
        (∀ x ∈ X, V (a, (x, y₁)) = false) ∧ (∀ x ∈ X, V (a, (x, y₂)) = false) ∧
        hashZero r m seed y₁ = true ∧ hashZero r m seed y₂ = true
    | .inr (.inr ((a, m), (Y, pref))) =>
      ∃ x : List Bool, x.length = m ∧ (∀ y ∈ Y, V (a, (x, y)) = true) ∧
        x.take pref.length = pref}

/-- Membership in `caiQueryLang V` for a type-0 (existence of uncovered `y`) query. -/
theorem mem_caiQueryLang_inl {α : Type} {V : α × (List Bool × List Bool) → Bool}
    {a : α} {m r : ℕ} {X : List (List Bool)} {seed pref : List Bool} :
    Sum.inl ((a, m), (X, ((r, seed), pref))) ∈ caiQueryLang V ↔
      ∃ y : List Bool, y.length = m ∧ (∀ x ∈ X, V (a, (x, y)) = false) ∧
        (r = 0 ∨ hashZero r m seed y = true) ∧ y.take pref.length = pref := Iff.rfl

/-- Membership in `caiQueryLang V` for a type-1 (two distinct uncovered `y₁ ≠ y₂`) query. -/
theorem mem_caiQueryLang_inr_inl {α : Type} {V : α × (List Bool × List Bool) → Bool}
    {a : α} {m r : ℕ} {X : List (List Bool)} {seed : List Bool} :
    Sum.inr (Sum.inl ((a, m), (X, (r, seed)))) ∈ caiQueryLang V ↔
      ∃ y₁ y₂ : List Bool, y₁.length = m ∧ y₂.length = m ∧ y₁ ≠ y₂ ∧
        (∀ x ∈ X, V (a, (x, y₁)) = false) ∧ (∀ x ∈ X, V (a, (x, y₂)) = false) ∧
        hashZero r m seed y₁ = true ∧ hashZero r m seed y₂ = true := Iff.rfl

/-- Membership in `caiQueryLang V` for a type-2 (covering row `x`) query. -/
theorem mem_caiQueryLang_inr_inr {α : Type} {V : α × (List Bool × List Bool) → Bool}
    {a : α} {m : ℕ} {Y : List (List Bool)} {pref : List Bool} :
    Sum.inr (Sum.inr ((a, m), (Y, pref))) ∈ caiQueryLang V ↔
      ∃ x : List Bool, x.length = m ∧ (∀ y ∈ Y, V (a, (x, y)) = true) ∧
        x.take pref.length = pref := Iff.rfl

private theorem m_le_length_encCaiQuery {α : Type} (enc : α ↪ List Bool) (q : CaiQuery α) :
    (match q with
      | .inl ((_, m), _) => m
      | .inr (.inl ((_, m), _)) => m
      | .inr (.inr ((_, m), _)) => m) ≤ (encCaiQuery enc q).length := by
  rcases q with ⟨⟨a, m⟩, rest⟩ | (⟨⟨a, m⟩, rest⟩ | ⟨⟨a, m⟩, rest⟩) <;>
  · simp only [encCaiQuery, length_encSum, Sum.elim_inl, Sum.elim_inr, length_encPair,
      encUnary_apply, List.length_replicate]
    omega

/-- Checking `∀ z ∈ zs, P (a, z) = want` in `ComputableInPolyTimeWithOracle A`. -/
private theorem computableInPolyTimeWithOracle_allList {A : Set (List Bool)} {α : Type}
    {encA : α ↪ List Bool} {P : α × List Bool → Bool}
    (hP : ComputableInPolyTimeWithOracle A P (encPair encA encBits) encBool) (want : Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : α × List (List Bool) => p.2.all fun z => P (p.1, z) == want)
      (encPair encA (encList encBits)) encBool := by
  let encIn := encPair encA (encList encBits)
  let encSt := encPair (encList encBits) encBool
  let obs : (α × List (List Bool)) × (List (List Bool) × Bool) → Bool :=
    fun q => P (q.1.1, q.2.1.headD [])
  let trans : ((α × List (List Bool)) × (List (List Bool) × Bool)) × Bool →
      List (List Bool) × Bool :=
    fun q => (q.1.2.1.tail, q.1.2.2 && (q.2 == want))
  have hcount : ComputableInPolyTime (fun p : α × List (List Bool) => p.2.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp
      (ComputableInPolyTime.snd encA (encList encBits))
  have hinit : ComputableInPolyTime (fun p : α × List (List Bool) => (p.2, true)) encIn encSt :=
    (ComputableInPolyTime.snd encA (encList encBits)).prod (ComputableInPolyTime.const true)
  have hobs : ComputableInPolyTimeWithOracle A obs (encPair encIn encSt) encBool := by
    have hpre : ComputableInPolyTime
        (fun q : (α × List (List Bool)) × (List (List Bool) × Bool) => (q.1.1, q.2.1.headD []))
        (encPair encIn encSt) (encPair encA encBits) := by
      have ha := (ComputableInPolyTime.fst encIn encSt).fst'
      have hl := (ComputableInPolyTime.snd encIn encSt).fst'
      exact ha.prod ((ComputableInPolyTime.headD (encA := encBits) []).comp hl)
    exact hP.preprocess hpre
  have htrans : ComputableInPolyTime trans (encPair (encPair encIn encSt) encBool) encSt := by
    have hst := (ComputableInPolyTime.fst (encPair encIn encSt) encBool).snd'
    have htl := (ComputableInPolyTime.listTail encBits).comp hst.fst'
    have hacc := hst.snd'
    have hbit := ComputableInPolyTime.snd (encPair encIn encSt) encBool
    have hcmp := computableInPolyTime_beq hbit (ComputableInPolyTime.const want)
    exact htl.prod (ComputableInPolyTime.bool_and.comp (hacc.prod hcmp))
  have hbound : ∀ (p : α × List (List Bool)) (st : List (List Bool) × Bool) (r : Bool),
      (encSt (trans ((p, st), r))).length ≤ (encSt st).length + 0 := by
    intro p ⟨ls, acc⟩ r
    have hb1 : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
    simp only [encSt, trans, length_encPair, hb1, Nat.add_zero]
    cases ls with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons, length_encList, List.map_cons, List.sum_cons]
      omega
  have hiter := computableInPolyTimeWithOracle_iterate_map hcount hinit hobs htrans
    (growth := fun _ => 0) (ComputableInPolyTime.const 0).polyBounded hbound
  have hstep : ∀ (a : α) (ls : List (List Bool)) (acc : Bool),
      ((fun st : List (List Bool) × Bool =>
          (st.1.tail, st.2 && (P (a, st.1.headD []) == want)))^[ls.length] (ls, acc)).2 =
        (acc && ls.all fun z => P (a, z) == want) := by
    intro a ls
    induction ls with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.tail_cons, List.headD_cons, List.all_cons]
      rw [ih (acc && (P (a, x) == want)), Bool.and_assoc]
  have hres := hiter.map (ComputableInPolyTime.snd (encList encBits) encBool)
  refine Eq.mp ?_ hres
  congr 1
  funext ⟨a, ls⟩
  simpa only [Function.comp_apply, Bool.true_and] using hstep a ls true

/-- `caiQueryLang V` lies in `NPWithOracle A (encCaiQuery enc)`. -/
theorem caiQueryLang_mem_NPWithOracle {A : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {V : α × (List Bool × List Bool) → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool) :
    caiQueryLang V ∈ NPWithOracle A (encCaiQuery enc) := by
  let encQ := encCaiQuery enc
  let Vrow : (α × List Bool) × List Bool → Bool := fun p => V (p.1.1, (p.2, p.1.2))
  have hVrow : ComputableInPolyTimeWithOracle A Vrow
      (encPair (encPair enc encBits) encBits) encBool :=
    hV.preprocess (by
      have h1 := ComputableInPolyTime.fst (encPair enc encBits) encBits
      have h2 := ComputableInPolyTime.snd (encPair enc encBits) encBits
      exact h1.fst'.prod (h2.prod h1.snd'))
  have hallX := computableInPolyTimeWithOracle_allList hVrow false
  let Vcol : (α × List Bool) × List Bool → Bool := fun p => V (p.1.1, (p.1.2, p.2))
  have hVcol : ComputableInPolyTimeWithOracle A Vcol
      (encPair (encPair enc encBits) encBits) encBool :=
    hV.preprocess (by
      have h1 := ComputableInPolyTime.fst (encPair enc encBits) encBits
      have h2 := ComputableInPolyTime.snd (encPair enc encBits) encBits
      exact h1.fst'.prod (h1.snd'.prod h2))
  have hallY := computableInPolyTimeWithOracle_allList hVcol true
  let checkQ0 : (((α × ℕ) × (List (List Bool) × ((ℕ × List Bool) × List Bool))) × List Bool) →
      Bool := fun p =>
    let a := p.1.1.1; let m := p.1.1.2; let X := p.1.2.1
    let r := p.1.2.2.1.1; let seed := p.1.2.2.1.2; let pref := p.1.2.2.2
    let y := p.2.take m
    (y.length == m) && (X.all fun x => V (a, (x, y)) == false) &&
      ((r == 0) || hashZero r m seed y) && (y.take pref.length == pref)
  let checkQ1 : (((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) × List Bool) → Bool := fun p =>
    let a := p.1.1.1; let m := p.1.1.2; let X := p.1.2.1
    let r := p.1.2.2.1; let seed := p.1.2.2.2
    let y₁ := p.2.take m; let y₂ := (p.2.drop m).take m
    (y₁.length == m) && (y₂.length == m) && (y₁ != y₂) &&
      (X.all fun x => V (a, (x, y₁)) == false) &&
      (X.all fun x => V (a, (x, y₂)) == false) &&
      hashZero r m seed y₁ && hashZero r m seed y₂
  let checkQ2 : (((α × ℕ) × (List (List Bool) × List Bool)) × List Bool) → Bool := fun p =>
    let a := p.1.1.1; let m := p.1.1.2; let Y := p.1.2.1; let pref := p.1.2.2
    let x := p.2.take m
    (x.length == m) && (Y.all fun y => V (a, (x, y)) == true) && (x.take pref.length == pref)
  let enc0 := encCaiQ0 enc
  let enc1 := encCaiQ1 enc
  let enc2 := encCaiQ2 enc
  -- Express the unified verifier using `Option`-guarded oracle checks so no oracle `ite` is needed.
  let dummyA : CaiQuery α → α := fun q =>
    match q with
    | .inl ((a, _), _) => a
    | .inr (.inl ((a, _), _)) => a
    | .inr (.inr ((a, _), _)) => a
  let getM : CaiQuery α → ℕ := fun q =>
    match q with
    | .inl ((_, m), _) => m
    | .inr (.inl ((_, m), _)) => m
    | .inr (.inr ((_, m), _)) => m
  let getListX : CaiQuery α → List (List Bool) := fun q =>
    match q with
    | .inl (_, (X, _)) => X
    | .inr (.inl (_, (X, _))) => X
    | .inr (.inr _) => []
  let getListY : CaiQuery α → List (List Bool) := fun q =>
    match q with
    | .inl _ => []
    | .inr (.inl _) => []
    | .inr (.inr (_, (Y, _))) => Y
  have hdummyA : ComputableInPolyTime dummyA encQ enc :=
    (ComputableInPolyTime.sumElim (encA := enc0) (encB := encSum enc1 enc2)
      ((ComputableInPolyTime.fst (encPair enc encUnary) _).fst')
      (ComputableInPolyTime.sumElim (encA := enc1) (encB := enc2)
        ((ComputableInPolyTime.fst (encPair enc encUnary) _).fst')
        ((ComputableInPolyTime.fst (encPair enc encUnary) _).fst'))).of_enc_eq fun q => by
      rcases q with _ | (_ | _) <;> rfl
  have hgetM : ComputableInPolyTime getM encQ encUnary :=
    (ComputableInPolyTime.sumElim (encA := enc0) (encB := encSum enc1 enc2)
      ((ComputableInPolyTime.fst (encPair enc encUnary) _).snd')
      (ComputableInPolyTime.sumElim (encA := enc1) (encB := enc2)
        ((ComputableInPolyTime.fst (encPair enc encUnary) _).snd')
        ((ComputableInPolyTime.fst (encPair enc encUnary) _).snd'))).of_enc_eq fun q => by
      rcases q with _ | (_ | _) <;> rfl
  have hgetX : ComputableInPolyTime getListX encQ (encList encBits) :=
    (ComputableInPolyTime.sumElim (encA := enc0) (encB := encSum enc1 enc2)
      ((ComputableInPolyTime.snd (encPair enc encUnary) _).fst')
      (ComputableInPolyTime.sumElim (encA := enc1) (encB := enc2)
        ((ComputableInPolyTime.snd (encPair enc encUnary) _).fst')
        (ComputableInPolyTime.const []))).of_enc_eq fun q => by
      rcases q with _ | (_ | _) <;> rfl
  have hgetY : ComputableInPolyTime getListY encQ (encList encBits) :=
    (ComputableInPolyTime.sumElim (encA := enc0) (encB := encSum enc1 enc2)
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.sumElim (encA := enc1) (encB := enc2)
        (ComputableInPolyTime.const [])
        ((ComputableInPolyTime.snd (encPair enc encUnary) _).fst'))).of_enc_eq fun q => by
      rcases q with _ | (_ | _) <;> rfl
  let obs : CaiQuery α × List Bool → (Bool × Bool) × Bool := fun p =>
    let a := dummyA p.1; let m := getM p.1
    let y₁ := p.2.take m; let y₂ := (p.2.drop m).take m
    (((getListX p.1).all fun x => V (a, (x, y₁)) == false,
      (getListX p.1).all fun x => V (a, (x, y₂)) == false),
      (getListY p.1).all fun y => V (a, (y₁, y)) == true)
  have hobs : ComputableInPolyTimeWithOracle A obs (encPair encQ encBits)
      (encPair (encPair encBool encBool) encBool) := by
    have hq := ComputableInPolyTime.fst encQ encBits
    have hw := ComputableInPolyTime.snd encQ encBits
    have ha := hdummyA.comp hq
    have hm := hgetM.comp hq
    have hX := hgetX.comp hq
    have hY := hgetY.comp hq
    have hy1 := ComputableInPolyTime.bitsTakeWithInput hw hm
    have hy2 := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw hm) hm
    have h1 := hallX.preprocess ((ha.prod hy1).prod hX)
    have h2 := hallX.preprocess ((ha.prod hy2).prod hX)
    have h3 := hallY.preprocess ((ha.prod hy1).prod hY)
    exact (h1.prod h2).prod h3
  let combine : (CaiQuery α × List Bool) × ((Bool × Bool) × Bool) → Bool := fun t =>
    let w := t.1.2
    let bX1 := t.2.1.1; let bX2 := t.2.1.2; let bY := t.2.2
    match t.1.1 with
    | .inl ((_, m), (_, ((r, seed), pref))) =>
      let y := w.take m
      (y.length == m) && bX1 && ((r == 0) || hashZero r m seed y) && (y.take pref.length == pref)
    | .inr (.inl ((_, m), (_, (r, seed)))) =>
      let y₁ := w.take m; let y₂ := (w.drop m).take m
      (y₁.length == m) && (y₂.length == m) && (y₁ != y₂) && bX1 && bX2 &&
        hashZero r m seed y₁ && hashZero r m seed y₂
    | .inr (.inr ((_, m), (_, pref))) =>
      let x := w.take m
      (x.length == m) && bY && (x.take pref.length == pref)
  have hcombine : ComputableInPolyTime combine
      (encPair (encPair encQ encBits) (encPair (encPair encBool encBool) encBool)) encBool := by
    let encB3 := encPair (encPair encBool encBool) encBool
    let encCtx := encPair (encPair encQ encBits) encB3
    have hctxQ := (ComputableInPolyTime.fst (encPair encQ encBits) encB3).fst'
    have hctxW := (ComputableInPolyTime.fst (encPair encQ encBits) encB3).snd'
    have hctxB := ComputableInPolyTime.snd (encPair encQ encBits) encB3
    let f0 : ((CaiQuery α × List Bool) × ((Bool × Bool) × Bool)) →
        ((α × ℕ) × (List (List Bool) × ((ℕ × List Bool) × List Bool))) → Bool :=
      fun c b =>
        let w := c.1.2; let bX1 := c.2.1.1
        let m := b.1.2; let r := b.2.2.1.1; let seed := b.2.2.1.2; let pref := b.2.2.2
        let y := w.take m
        (y.length == m) && bX1 && ((r == 0) || hashZero r m seed y) &&
          (y.take pref.length == pref)
    let f1 : (((CaiQuery α × List Bool) × ((Bool × Bool) × Bool)) ×
          (((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) ⊕
            ((α × ℕ) × (List (List Bool) × List Bool)))) →
        ((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) → Bool :=
      fun c b =>
        let w := c.1.1.2; let bX1 := c.1.2.1.1; let bX2 := c.1.2.1.2
        let m := b.1.2; let r := b.2.2.1; let seed := b.2.2.2
        let y₁ := w.take m; let y₂ := (w.drop m).take m
        (y₁.length == m) && (y₂.length == m) && (y₁ != y₂) && bX1 && bX2 &&
          hashZero r m seed y₁ && hashZero r m seed y₂
    let f2 : (((CaiQuery α × List Bool) × ((Bool × Bool) × Bool)) ×
          (((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) ⊕
            ((α × ℕ) × (List (List Bool) × List Bool)))) →
        ((α × ℕ) × (List (List Bool) × List Bool)) → Bool :=
      fun c b =>
        let w := c.1.1.2; let bY := c.1.2.2
        let m := b.1.2; let pref := b.2.2
        let x := w.take m
        (x.length == m) && bY && (x.take pref.length == pref)
    have h0 : ComputableInPolyTime (fun p => f0 p.1 p.2) (encPair encCtx enc0) encBool := by
      have hf := ComputableInPolyTime.fst encCtx enc0
      have hs := ComputableInPolyTime.snd encCtx enc0
      have hw := hctxW.comp hf
      have hbX1 := (hctxB.comp hf).fst'.fst'
      have hm := hs.fst'.snd'
      have hr := hs.snd'.snd'.fst'.fst'
      have hseed := hs.snd'.snd'.fst'.snd'
      have hpref := hs.snd'.snd'.snd'
      have hy := ComputableInPolyTime.bitsTakeWithInput hw hm
      have hlen := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hy) hm
      have hr0 := ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0)
      have hhz := computableInPolyTime_hashZero hr hm hseed hy
      have hprefEq := computableInPolyTime_beq
        (ComputableInPolyTime.bitsTakeWithInput hy (ComputableInPolyTime.length_bits_comp hpref))
        hpref
      have hc1 := ComputableInPolyTime.bool_and.comp (hlen.prod hbX1)
      have hc2 := ComputableInPolyTime.bool_or.comp (hr0.prod hhz)
      have hc3 := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
      exact ComputableInPolyTime.bool_and.comp (hc3.prod hprefEq)
    have h1' : ComputableInPolyTime (fun p => f1 p.1 p.2)
        (encPair (encPair encCtx (encSum enc1 enc2)) enc1) encBool := by
      have hf := (ComputableInPolyTime.fst (encPair encCtx (encSum enc1 enc2)) enc1).fst'
      have hs := ComputableInPolyTime.snd (encPair encCtx (encSum enc1 enc2)) enc1
      have hw := hctxW.comp hf
      have hbX1 := (hctxB.comp hf).fst'.fst'
      have hbX2 := (hctxB.comp hf).fst'.snd'
      have hm := hs.fst'.snd'
      have hr := hs.snd'.snd'.fst'
      have hseed := hs.snd'.snd'.snd'
      have hy1 := ComputableInPolyTime.bitsTakeWithInput hw hm
      have hy2 := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hw hm) hm
      have hl1 := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hy1) hm
      have hl2 := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hy2) hm
      have hne := ComputableInPolyTime.bne hy1 hy2
      have hh1 := computableInPolyTime_hashZero hr hm hseed hy1
      have hh2 := computableInPolyTime_hashZero hr hm hseed hy2
      have c1 := ComputableInPolyTime.bool_and.comp (hl1.prod hl2)
      have c2 := ComputableInPolyTime.bool_and.comp (c1.prod hne)
      have c3 := ComputableInPolyTime.bool_and.comp (c2.prod hbX1)
      have c4 := ComputableInPolyTime.bool_and.comp (c3.prod hbX2)
      have c5 := ComputableInPolyTime.bool_and.comp (c4.prod hh1)
      exact ComputableInPolyTime.bool_and.comp (c5.prod hh2)
    have h2' : ComputableInPolyTime (fun p => f2 p.1 p.2)
        (encPair (encPair encCtx (encSum enc1 enc2)) enc2) encBool := by
      have hf := (ComputableInPolyTime.fst (encPair encCtx (encSum enc1 enc2)) enc2).fst'
      have hs := ComputableInPolyTime.snd (encPair encCtx (encSum enc1 enc2)) enc2
      have hw := hctxW.comp hf
      have hbY := (hctxB.comp hf).snd'
      have hm := hs.fst'.snd'
      have hpref := hs.snd'.snd'
      have hx := ComputableInPolyTime.bitsTakeWithInput hw hm
      have hlen := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hx) hm
      have hprefEq := computableInPolyTime_beq
        (ComputableInPolyTime.bitsTakeWithInput hx (ComputableInPolyTime.length_bits_comp hpref))
        hpref
      have c1 := ComputableInPolyTime.bool_and.comp (hlen.prod hbY)
      exact ComputableInPolyTime.bool_and.comp (c1.prod hprefEq)
    have h12 := ComputableInPolyTime.sumElimWithInput
      (ComputableInPolyTime.snd encCtx (encSum enc1 enc2)) h1' h2'
    have hres := ComputableInPolyTime.sumElimWithInput
      (right := fun c b => b.elim (f1 (c, b)) (f2 (c, b))) hctxQ h0 h12
    exact hres.of_enc_eq fun p => by
      rcases p with ⟨⟨a | (b | c), w⟩, ⟨⟨bX1, bX2⟩, bY⟩⟩ <;> rfl
  let Ver : CaiQuery α × List Bool → Bool := fun p => combine (p, obs p)
  have hVerPT : ComputableInPolyTimeWithOracle A Ver (encPair encQ encBits) encBool :=
    hobs.map_with (g := fun p b => combine (p, b)) hcombine
  refine ⟨2 * Polynomial.X, Ver, hVerPT, fun q => ?_⟩
  have hmLe := m_le_length_encCaiQuery enc q
  rcases q with ⟨⟨a, m⟩, ⟨X, ⟨⟨r, seed⟩, pref⟩⟩⟩ |
      (⟨⟨a, m⟩, ⟨X, ⟨r, seed⟩⟩⟩ | ⟨⟨a, m⟩, ⟨Y, pref⟩⟩)
  · have hmLe0 : m ≤ (encQ (.inl ((a, m), (X, ((r, seed), pref))))).length := hmLe
    simp only [caiQueryLang]
    constructor
    · rintro ⟨y, hyLen, hall, hhash, hpref⟩
      have hlenW : (y ++ List.replicate
          (2 * (encQ (.inl ((a, m), (X, ((r, seed), pref))))).length - m) false).length =
          (2 * Polynomial.X).eval (encQ (.inl ((a, m), (X, ((r, seed), pref))))).length := by
        simp only [List.length_append, List.length_replicate, hyLen, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        exact Nat.add_sub_of_le (le_trans hmLe0 (Nat.le_mul_of_pos_left _ (by decide)))
      refine ⟨y ++ List.replicate (2 * (encQ (.inl ((a, m), (X, ((r, seed), pref))))).length - m)
          false, hlenW, ?_⟩
      have htake : (y ++ List.replicate
          (2 * (encQ (.inl ((a, m), (X, ((r, seed), pref))))).length - m) false).take m = y := by
        rw [← hyLen]; exact List.take_left' rfl
      simp only [Ver, combine, obs, dummyA, getM, getListX, htake, hyLen, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨fun x hx => hall x hx, hhash⟩, hpref⟩
    · rintro ⟨w, -, hw⟩
      simp only [Ver, combine, obs, dummyA, getM, getListX, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, List.all_eq_true] at hw
      exact ⟨w.take m, hw.1.1.1, fun x hx => hw.1.1.2 x hx, hw.1.2, hw.2⟩
  · have hmLe1 : m ≤ (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length := hmLe
    simp only [caiQueryLang]
    constructor
    · rintro ⟨y₁, y₂, h1, h2, hne, ha1, ha2, hh1, hh2⟩
      have hlenW : (y₁ ++ y₂ ++ List.replicate
          (2 * (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length - 2 * m) false).length =
          (2 * Polynomial.X).eval (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length := by
        simp only [List.length_append, List.length_replicate, h1, h2, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        have h2m : 2 * m ≤ 2 * (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length :=
          Nat.mul_le_mul_left 2 hmLe1
        omega
      refine ⟨y₁ ++ y₂ ++ List.replicate
          (2 * (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length - 2 * m) false, hlenW, ?_⟩
      have ht1 : (y₁ ++ y₂ ++ List.replicate
          (2 * (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length - 2 * m) false).take m =
          y₁ := by
        rw [List.append_assoc, ← h1]; exact List.take_left' rfl
      have ht2 : ((y₁ ++ y₂ ++ List.replicate
          (2 * (encQ (.inr (.inl ((a, m), (X, (r, seed)))))).length - 2 * m) false).drop m).take
          m = y₂ := by
        rw [List.append_assoc, List.drop_left' h1, ← h2]; exact List.take_left' rfl
      simp only [Ver, combine, obs, dummyA, getM, getListX, ht1, ht2, h1, h2, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨hne, fun x hx => ha1 x hx⟩, fun x hx => ha2 x hx⟩, hh1⟩, hh2⟩
    · rintro ⟨w, -, hw⟩
      simp only [Ver, combine, obs, dummyA, getM, getListX, Bool.and_eq_true, bne_iff_ne,
        List.all_eq_true, beq_iff_eq] at hw
      exact ⟨w.take m, (w.drop m).take m, hw.1.1.1.1.1.1, hw.1.1.1.1.1.2, hw.1.1.1.1.2,
        fun x hx => hw.1.1.1.2 x hx, fun x hx => hw.1.1.2 x hx, hw.1.2, hw.2⟩
  · have hmLe2 : m ≤ (encQ (.inr (.inr ((a, m), (Y, pref))))).length := hmLe
    simp only [caiQueryLang]
    constructor
    · rintro ⟨x, hxLen, hall, hpref⟩
      have hlenW : (x ++ List.replicate
          (2 * (encQ (.inr (.inr ((a, m), (Y, pref))))).length - m) false).length =
          (2 * Polynomial.X).eval (encQ (.inr (.inr ((a, m), (Y, pref))))).length := by
        simp only [List.length_append, List.length_replicate, hxLen, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        exact Nat.add_sub_of_le (le_trans hmLe2 (Nat.le_mul_of_pos_left _ (by decide)))
      refine ⟨x ++ List.replicate (2 * (encQ (.inr (.inr ((a, m), (Y, pref))))).length - m) false,
        hlenW, ?_⟩
      have htake : (x ++ List.replicate
          (2 * (encQ (.inr (.inr ((a, m), (Y, pref))))).length - m) false).take m = x := by
        rw [← hxLen]; exact List.take_left' rfl
      simp only [Ver, combine, obs, dummyA, getM, getListY, htake, hxLen, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨fun y hy => hall y hy, hpref⟩
    · rintro ⟨w, -, hw⟩
      simp only [Ver, combine, obs, dummyA, getM, getListY, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hw
      exact ⟨w.take m, hw.1.1, fun y hy => hw.1.2 y hy, hw.2⟩

/-! ### Reusable Prefix-Search Extraction and Unified Cai Decider -/

/-- Bit-by-bit prefix extraction of a length-`m` bitstring using an oracle `O` and query encoder
`qFun`. -/
@[expose] noncomputable def extractBitsOracle {β : Type} (O : Set (List Bool))
    (qFun : β × List Bool → List Bool) (b : β) (m : ℕ) : List Bool :=
  (fun pref : List Bool =>
    pref ++ [!(@decide (qFun (b, pref ++ [false]) ∈ O) (Classical.propDecidable _))])^[m] []

/-- `extractBitsOracle` always returns a bitstring of exact length `m`. -/
theorem length_extractBitsOracle {β : Type} (O : Set (List Bool))
    (qFun : β × List Bool → List Bool) (b : β) (m : ℕ) :
    (extractBitsOracle O qFun b m).length = m := by
  classical
  unfold extractBitsOracle
  suffices ∀ k (pref : List Bool),
      ((fun p : List Bool => p ++ [!(decide (qFun (b, p ++ [false]) ∈ O))])^[k] pref).length =
        pref.length + k by
    simpa using this m []
  intro k
  induction k with
  | zero => intro pref; simp
  | succ k ih =>
    intro pref
    rw [Function.iterate_succ_apply, ih]
    simp; omega

/-- Exactness of bit-by-bit prefix search `extractBitsOracle`. -/
theorem extractBitsOracle_spec {β : Type} {O : Set (List Bool)}
    {qFun : β × List Bool → List Bool} {b : β} {m : ℕ} {P : List Bool → Prop}
    (hO : ∀ pref : List Bool, pref.length ≤ m →
      (qFun (b, pref) ∈ O ↔ ∃ z : List Bool, z.length = m ∧ P z ∧ z.take pref.length = pref))
    (hex : ∃ z : List Bool, z.length = m ∧ P z) :
    (extractBitsOracle O qFun b m).length = m ∧ P (extractBitsOracle O qFun b m) := by
  classical
  let step : List Bool → List Bool := fun p => p ++ [!(decide (qFun (b, p ++ [false]) ∈ O))]
  have hdef : extractBitsOracle O qFun b m = step^[m] [] := by
    unfold extractBitsOracle; rfl
  rw [hdef]
  suffices hinv : ∀ k ≤ m,
      (step^[k] []).length = k ∧ ∃ z : List Bool, z.length = m ∧ P z ∧ z.take k = step^[k] [] by
    obtain ⟨hlen, z, hzLen, hPz, htake⟩ := hinv m le_rfl
    rw [List.take_of_length_le (le_of_eq hzLen)] at htake
    exact ⟨hlen, htake ▸ hPz⟩
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨z, hzLen, hPz⟩ := hex
    exact ⟨rfl, z, hzLen, hPz, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hlen, z, hzLen, hPz, htake⟩ := ih (by omega)
    set pref := step^[k] []
    rw [Function.iterate_succ_apply']
    change (pref ++ [!(decide (qFun (b, pref ++ [false]) ∈ O))]).length = k + 1 ∧
      ∃ z : List Bool, z.length = m ∧ P z ∧
        z.take (k + 1) = pref ++ [!(decide (qFun (b, pref ++ [false]) ∈ O))]
    have hlenF : (pref ++ [false]).length = k + 1 := by simp [hlen]
    by_cases hmem : qFun (b, pref ++ [false]) ∈ O
    · simp only [decide_eq_true hmem, Bool.not_true]
      obtain ⟨z', hz'Len, hPz', hz'Take⟩ := (hO (pref ++ [false]) (by omega)).mp hmem
      rw [hlenF] at hz'Take
      exact ⟨by simp [hlen], z', hz'Len, hPz', hz'Take⟩
    · simp only [decide_eq_false hmem, Bool.not_false]
      have hzK : z[k]'(by omega) = true := by
        cases hzk : z[k]'(by omega) with
        | true => rfl
        | false =>
          exfalso
          apply hmem
          refine (hO (pref ++ [false]) (by omega)).mpr ⟨z, hzLen, hPz, ?_⟩
          rw [hlenF, List.take_add_one, List.getElem?_eq_getElem (by omega), hzk, htake]
          simp
      refine ⟨by simp [hlen], z, hzLen, hPz, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hzK, htake]
      simp

private theorem computableInPolyTimeWithOracle_extractBitsOracle {O : Set (List Bool)}
    {β : Type} {encB : β ↪ List Bool} {qFun : β × List Bool → List Bool}
    (hq : ComputableInPolyTime qFun (encPair encB encBits) encBits) :
    ComputableInPolyTimeWithOracle O
      (fun p : β × ℕ => extractBitsOracle O qFun p.1 p.2) (encPair encB encUnary) encBits := by
  classical
  let encIn := encPair encB encUnary
  let obs : (β × ℕ) × List Bool → Bool := fun t => decide (qFun (t.1.1, t.2 ++ [false]) ∈ O)
  let trans : ((β × ℕ) × List Bool) × Bool → List Bool := fun t => t.1.2 ++ [!t.2]
  have hcount : ComputableInPolyTime (fun p : β × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd encB encUnary
  have hinit : ComputableInPolyTime (fun _ : β × ℕ => ([] : List Bool)) encIn encBits :=
    ComputableInPolyTime.const []
  have hobs : ComputableInPolyTimeWithOracle O obs (encPair encIn encBits) encBool := by
    have harg : ComputableInPolyTime
        (fun t : (β × ℕ) × List Bool => qFun (t.1.1, t.2 ++ [false]))
        (encPair encIn encBits) encBits := by
      have hb := (ComputableInPolyTime.fst encIn encBits).fst'
      have hp := ComputableInPolyTime.snd encIn encBits
      exact hq.comp (hb.prod (ComputableInPolyTime.bitsAppend hp
        (ComputableInPolyTime.const [false])))
    exact (computableInPolyTimeWithOracle_mem O).preprocess harg
  have htrans : ComputableInPolyTime trans (encPair (encPair encIn encBits) encBool) encBits := by
    have hp := (ComputableInPolyTime.fst (encPair encIn encBits) encBool).snd'
    have hbit := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.snd (encPair encIn encBits) encBool)
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bitsAppend hp (hsing.comp hbit)
  have hbound : ∀ (p : β × ℕ) (st : List Bool) (r : Bool),
      (encBits (trans ((p, st), r))).length ≤ (encBits st).length + 1 := by
    intro _ st r
    simp [trans]
  exact computableInPolyTimeWithOracle_iterate_map hcount hinit hobs htrans
    (growth := fun _ => 1) (ComputableInPolyTime.const 1).polyBounded hbound

/-! ### Dimensions and Steps of Cai's Protocol -/

/-- Width of a single affine-hash seed slot for witness length `m`: enough bits for every output
dimension `r ∈ {1, ..., m + 1}`. -/
@[expose] def caiSlotWidth (m : ℕ) : ℕ :=
  (m + 1) * m + (m + 1)

/-- Closed formula for `caiSlotWidth`. -/
theorem caiSlotWidth_eq (m : ℕ) : caiSlotWidth m = (m + 1) * m + (m + 1) := rfl

/-- Number of independent affine-hash trials per output dimension `r` for error parameter `c`. -/
@[expose] def caiTrials (m c : ℕ) : ℕ :=
  11 * (2 * m + c + 2)

/-- Closed formula for `caiTrials`. -/
theorem caiTrials_eq (m c : ℕ) : caiTrials m c = 11 * (2 * m + c + 2) := rfl

/-- Number of random bits consumed in one round of Cai's protocol. -/
@[expose] def caiRoundLen (m c : ℕ) : ℕ :=
  (m + 1) * caiTrials m c * caiSlotWidth m

/-- Closed formula for `caiRoundLen`. -/
theorem caiRoundLen_eq (m c : ℕ) :
    caiRoundLen m c = (m + 1) * caiTrials m c * caiSlotWidth m := rfl

/-- Total number of random bits consumed by `m + 1` rounds of Cai's protocol. -/
@[expose] def caiTotalLen (m c : ℕ) : ℕ :=
  (m + 1) * caiRoundLen m c

/-- Closed formula for `caiTotalLen`. -/
theorem caiTotalLen_eq (m c : ℕ) : caiTotalLen m c = (m + 1) * caiRoundLen m c := rfl

/-- Query encoder for extracting a unique uncovered `y ∈ B(X)` hashing to zero. -/
@[expose] def caiQ0Enc {α : Type} (enc : α ↪ List Bool) :
    (((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) × List Bool) → List Bool :=
  fun p => encCaiQuery enc (.inl ((p.1.1.1, p.1.1.2), (p.1.2.1, (p.1.2.2, p.2))))

/-- Evaluation equation for `caiQ0Enc`. -/
theorem caiQ0Enc_apply {α : Type} (enc : α ↪ List Bool)
    (p : ((α × ℕ) × (List (List Bool) × (ℕ × List Bool))) × List Bool) :
    caiQ0Enc enc p = encCaiQuery enc (.inl ((p.1.1.1, p.1.1.2), (p.1.2.1, (p.1.2.2, p.2)))) := rfl

/-- Query encoder for extracting a row `x` covering all `y ∈ Y`. -/
@[expose] def caiQ2Enc {α : Type} (enc : α ↪ List Bool) :
    (((α × ℕ) × List (List Bool)) × List Bool) → List Bool :=
  fun p => encCaiQuery enc (.inr (.inr ((p.1.1.1, p.1.1.2), (p.1.2, p.2))))

/-- Evaluation equation for `caiQ2Enc`. -/
theorem caiQ2Enc_apply {α : Type} (enc : α ↪ List Bool)
    (p : ((α × ℕ) × List (List Bool)) × List Bool) :
    caiQ2Enc enc p = encCaiQuery enc (.inr (.inr ((p.1.1.1, p.1.1.2), (p.1.2, p.2)))) := rfl

private theorem computableInPolyTime_caiQ0Enc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (caiQ0Enc enc)
      (encPair (encPair (encPair enc encUnary)
        (encPair (encList encBits) (encPair encUnary encBits))) encBits) encBits := by
  let encLeft := encCaiQ1 enc
  have hf := ComputableInPolyTime.fst encLeft encBits
  have hs := ComputableInPolyTime.snd encLeft encBits
  have hval := hf.fst'.prod (hf.snd'.fst'.prod (hf.snd'.snd'.prod hs))
  have hinl := (ComputableInPolyTime.sumInl (encCaiQ0 enc)
    (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp hval
  exact hinl.encoding_comp

private theorem computableInPolyTime_caiQ2Enc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (caiQ2Enc enc)
      (encPair (encPair (encPair enc encUnary) (encList encBits)) encBits) encBits := by
  let encLeft := encPair (encPair enc encUnary) (encList encBits)
  have hf := ComputableInPolyTime.fst encLeft encBits
  have hs := ComputableInPolyTime.snd encLeft encBits
  have hval := hf.fst'.prod (hf.snd'.prod hs)
  have hinr := (ComputableInPolyTime.sumInr (encCaiQ0 enc)
    (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
    ((ComputableInPolyTime.sumInr (encCaiQ1 enc) (encCaiQ2 enc)).comp hval)
  exact hinr.encoding_comp

/-- One round's sample collection `Y` in Cai's protocol: for every level `r ∈ {1, ..., m + 1}` and
trial `j < caiTrials m c`, whenever `(r, seed)` isolates a unique uncovered `y ∈ B(X)`, extract
and prepend `y` to `Y`. -/
@[expose] noncomputable def caiCollectY {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (a : α) (m c : ℕ) (X : List (List Bool)) (roundBits : List Bool) : List (List Bool) :=
  ((fun st : ℕ × List (List Bool) =>
      let idx := st.1
      let K := caiTrials m c
      let r := idx / K + 1
      let seed := (listRow (caiSlotWidth m) idx roundBits).take (r * m + r)
      let isEx := @decide (encCaiQuery enc (.inl ((a, m), (X, ((r, seed), [])))) ∈ O)
        (Classical.propDecidable _)
      let isTwo := @decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (r, seed))))) ∈ O)
        (Classical.propDecidable _)
      let yCand := extractBitsOracle O (caiQ0Enc enc) (((a, m), (X, (r, seed)))) m
      (idx + 1, if isEx && !isTwo then yCand.take m :: st.2 else st.2))^[(m + 1) * caiTrials m c]
    (0, [])).2

/-- Iterative loop expansion of `caiCollectY`. -/
theorem caiCollectY_eq {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (a : α) (m c : ℕ) (X : List (List Bool)) (roundBits : List Bool) :
    caiCollectY O enc a m c X roundBits =
      ((fun st : ℕ × List (List Bool) =>
        let idx := st.1
        let K := caiTrials m c
        let r := idx / K + 1
        let seed := (listRow (caiSlotWidth m) idx roundBits).take (r * m + r)
        let isEx := @decide (encCaiQuery enc (.inl ((a, m), (X, ((r, seed), [])))) ∈ O)
          (Classical.propDecidable _)
        let isTwo := @decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (r, seed))))) ∈ O)
          (Classical.propDecidable _)
        let yCand := extractBitsOracle O (caiQ0Enc enc) (((a, m), (X, (r, seed)))) m
        (idx + 1, if isEx && !isTwo then yCand.take m :: st.2 else st.2))^[(m + 1) * caiTrials m c]
        (0, [])).2 := rfl

/-- Unified zero-error `NP^A`-oracle decider for an `S_2` verifier at witness length `m` and error
parameter `c`. Runs `m + 1` rounds of affine-hash sampling and row selection, followed by a final
emptiness check on `B(X)`. -/
@[expose] noncomputable def caiDecider {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (a : α) (m c : ℕ) (rBits : List Bool) : Option Bool :=
  let finalSt :=
    (fun st : ℕ × (Option Bool × List (List Bool)) =>
      let stepIdx := st.1
      let res := st.2.1
      let X := st.2.2
      let hasUncov := @decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
        (Classical.propDecidable _)
      let roundBits := listRow (caiRoundLen m c) stepIdx rBits
      let Y := caiCollectY O enc a m c X roundBits
      let hasCover := @decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
        (Classical.propDecidable _)
      let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
      if res.isSome then (stepIdx + 1, (res, X))
      else if !hasUncov then (stepIdx + 1, (some true, X))
      else if !hasCover then (stepIdx + 1, (some false, X))
      else (stepIdx + 1, (none, xCand.take m :: X)))^[m + 1] (0, (none, []))
  let res := finalSt.2.1
  let X := finalSt.2.2
  if res.isSome then res
  else if !(@decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
      (Classical.propDecidable _)) then some true
  else none

/-- Iterative loop expansion of `caiDecider`. -/
theorem caiDecider_eq {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (a : α) (m c : ℕ) (rBits : List Bool) :
    caiDecider O enc a m c rBits =
      let finalSt :=
        (fun st : ℕ × (Option Bool × List (List Bool)) =>
          let stepIdx := st.1
          let res := st.2.1
          let X := st.2.2
          let hasUncov := @decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
            (Classical.propDecidable _)
          let roundBits := listRow (caiRoundLen m c) stepIdx rBits
          let Y := caiCollectY O enc a m c X roundBits
          let hasCover := @decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
            (Classical.propDecidable _)
          let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
          if res.isSome then (stepIdx + 1, (res, X))
          else if !hasUncov then (stepIdx + 1, (some true, X))
          else if !hasCover then (stepIdx + 1, (some false, X))
          else (stepIdx + 1, (none, xCand.take m :: X)))^[m + 1] (0, (none, []))
      let res := finalSt.2.1
      let X := finalSt.2.2
      if res.isSome then res
      else if !(@decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
          (Classical.propDecidable _)) then some true
      else none := rfl

/-! ### Polynomial-Time Oracle Computability of `caiDecider` -/

private theorem computableInPolyTimeWithOracle_caiCollectY {α : Type}
    (O : Set (List Bool)) (enc : α ↪ List Bool) :
    ComputableInPolyTimeWithOracle O
      (fun p : ((α × (ℕ × ℕ)) × List (List Bool)) × List Bool =>
        caiCollectY O enc p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits)) encBits)
      (encList encBits) := by
  classical
  let encIn := encPair (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits)) encBits
  let encSt := encPair encUnary (encList encBits)
  let encObs := encPair (encPair encBool encBool) encBits
  let count : (((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) → ℕ :=
    fun p => (p.1.1.2.1 + 1) * caiTrials p.1.1.2.1 p.1.1.2.2
  let obs : ((((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool))) →
      (Bool × Bool) × List Bool := fun t =>
    let a := t.1.1.1.1; let m := t.1.1.1.2.1; let c := t.1.1.1.2.2
    let X := t.1.1.2; let roundBits := t.1.2; let idx := t.2.1
    let r := idx / caiTrials m c + 1
    let seed := (listRow (caiSlotWidth m) idx roundBits).take (r * m + r)
    ((decide (encCaiQuery enc (.inl ((a, m), (X, ((r, seed), [])))) ∈ O),
      decide (encCaiQuery enc (.inr (.inl ((a, m), (X, (r, seed))))) ∈ O)),
      extractBitsOracle O (caiQ0Enc enc) ((a, m), (X, (r, seed))) m)
  let trans : (((((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool))) ×
      ((Bool × Bool) × List Bool)) → ℕ × List (List Bool) := fun t =>
    let m := t.1.1.1.1.2.1
    let idx := t.1.2.1; let Y := t.1.2.2
    let isEx := t.2.1.1; let isTwo := t.2.1.2; let yCand := t.2.2
    (idx + 1, if isEx && !isTwo then yCand.take m :: Y else Y)
  have hcount : ComputableInPolyTime count encIn encUnary := by
    have hm := (ComputableInPolyTime.fst
      (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits)) encBits).fst'.snd'.fst'
    have hc := (ComputableInPolyTime.fst
      (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits)) encBits).fst'.snd'.snd'
    have hK : ComputableInPolyTime
        (fun p : ((α × (ℕ × ℕ)) × List (List Bool)) × List Bool =>
          caiTrials p.1.1.2.1 p.1.1.2.2) encIn encUnary := by
      unfold caiTrials
      exact ComputableInPolyTime.unary_mul' (.const 11)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hm) hc)
          (.const 2))
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hm (.const 1)) hK
  have hinit : ComputableInPolyTime
      (fun _ : ((α × (ℕ × ℕ)) × List (List Bool)) × List Bool => (0, ([] : List (List Bool))))
      encIn encSt :=
    ComputableInPolyTime.const (0, [])
  have hobs : ComputableInPolyTimeWithOracle O obs (encPair encIn encSt) encObs := by
    have hf := ComputableInPolyTime.fst encIn encSt
    have hs := ComputableInPolyTime.snd encIn encSt
    have ha := hf.fst'.fst'.fst'
    have hm := hf.fst'.fst'.snd'.fst'
    have hc := hf.fst'.fst'.snd'.snd'
    have hX := hf.fst'.snd'
    have hrb := hf.snd'
    have hidx := hs.fst'
    have hK : ComputableInPolyTime
        (fun t : (((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool)) =>
          caiTrials t.1.1.1.2.1 t.1.1.1.2.2) (encPair encIn encSt) encUnary := by
      unfold caiTrials
      exact ComputableInPolyTime.unary_mul' (.const 11)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hm) hc)
          (.const 2))
    have hr := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_div' hidx hK) (.const 1)
    have hS : ComputableInPolyTime
        (fun t : (((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool)) =>
          caiSlotWidth t.1.1.1.2.1) (encPair encIn encSt) encUnary := by
      unfold caiSlotWidth
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hm (.const 1)) hm)
        (ComputableInPolyTime.unary_add' hm (.const 1))
    have hrow := ComputableInPolyTime.bitsRowWithInput hS hidx hrb
    have hseedLen := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr hm) hr
    have hseed := ComputableInPolyTime.bitsTakeWithInput hrow hseedLen
    have hq0Arg : ComputableInPolyTime
        (fun t : (((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool)) =>
          encCaiQuery enc (.inl ((t.1.1.1.1, t.1.1.1.2.1),
            (t.1.1.2, ((t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1,
              (listRow (caiSlotWidth t.1.1.1.2.1) t.2.1 t.1.2).take
                ((t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1) * t.1.1.1.2.1 +
                  (t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1))), [])))))
        (encPair encIn encSt) encBits :=
      ((ComputableInPolyTime.sumInl (encCaiQ0 enc) (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
        ((ha.prod hm).prod (hX.prod ((hr.prod hseed).prod (.const []))))).encoding_comp
    have hq1Arg : ComputableInPolyTime
        (fun t : (((α × (ℕ × ℕ)) × List (List Bool)) × List Bool) × (ℕ × List (List Bool)) =>
          encCaiQuery enc (.inr (.inl ((t.1.1.1.1, t.1.1.1.2.1),
            (t.1.1.2, (t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1,
              (listRow (caiSlotWidth t.1.1.1.2.1) t.2.1 t.1.2).take
                ((t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1) * t.1.1.1.2.1 +
                  (t.2.1 / caiTrials t.1.1.1.2.1 t.1.1.1.2.2 + 1))))))))
        (encPair encIn encSt) encBits :=
      ((ComputableInPolyTime.sumInr (encCaiQ0 enc) (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
        ((ComputableInPolyTime.sumInl (encCaiQ1 enc) (encCaiQ2 enc)).comp
          ((ha.prod hm).prod (hX.prod (hr.prod hseed))))).encoding_comp
    have hEx := (computableInPolyTimeWithOracle_mem O).preprocess hq0Arg
    have hTwo := (computableInPolyTimeWithOracle_mem O).preprocess hq1Arg
    have hYcand := (computableInPolyTimeWithOracle_extractBitsOracle (O := O)
      (computableInPolyTime_caiQ0Enc enc)).preprocess
        (((ha.prod hm).prod (hX.prod (hr.prod hseed))).prod hm)
    exact (hEx.prod hTwo).prod hYcand
  have htrans : ComputableInPolyTime trans (encPair (encPair encIn encSt) encObs) encSt := by
    have hf := ComputableInPolyTime.fst (encPair encIn encSt) encObs
    have hs := ComputableInPolyTime.snd (encPair encIn encSt) encObs
    have hm := hf.fst'.fst'.fst'.snd'.fst'
    have hidx := hf.snd'.fst'
    have hY := hf.snd'.snd'
    have hcond := ComputableInPolyTime.bool_and.comp
      (hs.fst'.fst'.prod (ComputableInPolyTime.bool_not.comp hs.fst'.snd'))
    have hyTake := ComputableInPolyTime.bitsTakeWithInput hs.snd' hm
    have hcons := (ComputableInPolyTime.cons encBits).comp (hyTake.prod hY)
    have hnextY := ComputableInPolyTime.ite hcond hcons hY
    exact (ComputableInPolyTime.unary_add' hidx (.const 1)).prod hnextY
  have hgrowth : PolyBounded (fun p => (encIn p).length) (fun p => 2 * p.1.1.2.1 + 3) := by
    have hmU : ComputableInPolyTime
        (fun p : ((α × (ℕ × ℕ)) × List (List Bool)) × List Bool => p.1.1.2.1) encIn encUnary :=
      (ComputableInPolyTime.fst
        (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits))
        encBits).fst'.snd'.fst'
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) hmU) (.const 3)).polyBounded
  have hbound : ∀ p st r, (encSt (trans ((p, st), r))).length ≤
      (encSt st).length + (2 * p.1.1.2.1 + 3) := by
    intro p ⟨idx, Y⟩ ⟨⟨isEx, isTwo⟩, yCand⟩
    simp only [encSt, trans, length_encPair, encUnary_apply, List.length_replicate]
    by_cases hcond : isEx && !isTwo
    · simp only [hcond, ↓reduceIte, length_encList, List.map_cons, List.sum_cons,
        encBits, Function.Embedding.refl_apply, List.length_take]
      have : min p.1.1.2.1 yCand.length ≤ p.1.1.2.1 := Nat.min_le_left _ _
      omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      omega
  have hiter := computableInPolyTimeWithOracle_iterate_map hcount hinit hobs htrans hgrowth hbound
  exact hiter.map (ComputableInPolyTime.snd encUnary (encList encBits))

private noncomputable def caiStepY {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool)))) :
    List (List Bool) :=
  caiCollectY O enc t.1.1.1 t.1.1.2.1 t.1.1.2.2 t.2.2.2
    (listRow (caiRoundLen t.1.1.2.1 t.1.1.2.2) t.2.1 t.1.2)

private theorem computableInPolyTimeWithOracle_caiStepY {α : Type}
    (O : Set (List Bool)) (enc : α ↪ List Bool) :
    ComputableInPolyTimeWithOracle O (caiStepY O enc)
      (encPair (encPair (encPair enc (encPair encUnary encUnary)) encBits)
        (encPair encUnary (encPair (encOption encBool) (encList encBits))))
      (encList encBits) := by
  let encIn := encPair (encPair enc (encPair encUnary encUnary)) encBits
  let encSt := encPair encUnary (encPair (encOption encBool) (encList encBits))
  have hf := ComputableInPolyTime.fst encIn encSt
  have hs := ComputableInPolyTime.snd encIn encSt
  have hm := hf.fst'.snd'.fst'
  have hc := hf.fst'.snd'.snd'
  have hrBits := hf.snd'
  have hstep := hs.fst'
  have hX := hs.snd'.snd'
  have hK : ComputableInPolyTime
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        caiTrials t.1.1.2.1 t.1.1.2.2) (encPair encIn encSt) encUnary := by
    unfold caiTrials
    exact ComputableInPolyTime.unary_mul' (.const 11)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hm) hc)
        (.const 2))
  have hS : ComputableInPolyTime
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        caiSlotWidth t.1.1.2.1) (encPair encIn encSt) encUnary := by
    unfold caiSlotWidth
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hm (.const 1)) hm)
      (ComputableInPolyTime.unary_add' hm (.const 1))
  have hRL : ComputableInPolyTime
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        caiRoundLen t.1.1.2.1 t.1.1.2.2) (encPair encIn encSt) encUnary := by
    unfold caiRoundLen
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hm (.const 1)) hK) hS
  have hRB := ComputableInPolyTime.bitsRowWithInput hRL hstep hrBits
  have hprep : ComputableInPolyTime
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        ((t.1.1, t.2.2.2), listRow (caiRoundLen t.1.1.2.1 t.1.1.2.2) t.2.1 t.1.2))
      (encPair encIn encSt)
      (encPair (encPair (encPair enc (encPair encUnary encUnary)) (encList encBits)) encBits) :=
    (hf.fst'.prod hX).prod hRB
  have hres := (computableInPolyTimeWithOracle_caiCollectY O enc).preprocess hprep
  have heq : (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
      caiCollectY O enc t.1.1.1 t.1.1.2.1 t.1.1.2.2 t.2.2.2
        (listRow (caiRoundLen t.1.1.2.1 t.1.1.2.2) t.2.1 t.1.2)) = caiStepY O enc := rfl
  exact heq ▸ hres

private noncomputable def caiStepObs {α : Type} (O : Set (List Bool)) (enc : α ↪ List Bool)
    (t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool)))) :
    (Bool × Bool) × List Bool :=
  let a := t.1.1.1; let m := t.1.1.2.1; let X := t.2.2.2
  let hasUncov := @decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
    (Classical.propDecidable _)
  let Y := caiStepY O enc t
  let hasCover := @decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
    (Classical.propDecidable _)
  let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
  ((hasUncov, hasCover), xCand)

private theorem computableInPolyTimeWithOracle_caiStepObs {α : Type}
    (O : Set (List Bool)) (enc : α ↪ List Bool) :
    ComputableInPolyTimeWithOracle O (caiStepObs O enc)
      (encPair (encPair (encPair enc (encPair encUnary encUnary)) encBits)
        (encPair encUnary (encPair (encOption encBool) (encList encBits))))
      (encPair (encPair encBool encBool) encBits) := by
  classical
  let encIn := encPair (encPair enc (encPair encUnary encUnary)) encBits
  let encSt := encPair encUnary (encPair (encOption encBool) (encList encBits))
  have hf := ComputableInPolyTime.fst encIn encSt
  have hs := ComputableInPolyTime.snd encIn encSt
  have ha := hf.fst'.fst'
  have hm := hf.fst'.snd'.fst'
  have hX := hs.snd'.snd'
  have hqUncov : ComputableInPolyTime
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        encCaiQuery enc (.inl ((t.1.1.1, t.1.1.2.1), (t.2.2.2, ((0, []), [])))))
      (encPair encIn encSt) encBits :=
    ((ComputableInPolyTime.sumInl (encCaiQ0 enc) (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
      ((ha.prod hm).prod (hX.prod (.const ((0, []), []))))).encoding_comp
  have hUncov := (computableInPolyTimeWithOracle_mem O).preprocess hqUncov
  have hY := computableInPolyTimeWithOracle_caiStepY O enc
  have hCover : ComputableInPolyTimeWithOracle O
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        decide (encCaiQuery enc (.inr (.inr ((t.1.1.1, t.1.1.2.1),
          (caiStepY O enc t, [])))) ∈ O))
      (encPair encIn encSt) encBool := by
    have hq2 := hY.map_with (g := fun t Y =>
        encCaiQuery enc (.inr (.inr ((t.1.1.1, t.1.1.2.1), (Y, []))))) (by
      have htf := ComputableInPolyTime.fst (encPair encIn encSt) (encList encBits)
      have hts := ComputableInPolyTime.snd (encPair encIn encSt) (encList encBits)
      exact ((ComputableInPolyTime.sumInr (encCaiQ0 enc)
        (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
        ((ComputableInPolyTime.sumInr (encCaiQ1 enc) (encCaiQ2 enc)).comp
          (((ha.comp htf).prod (hm.comp htf)).prod (hts.prod (.const []))))).encoding_comp)
    exact (computableInPolyTimeWithOracle_mem O).comp hq2
  have hXcand : ComputableInPolyTimeWithOracle O
      (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
        extractBitsOracle O (caiQ2Enc enc) ((t.1.1.1, t.1.1.2.1), caiStepY O enc t) t.1.1.2.1)
      (encPair encIn encSt) encBits := by
    have harg : ComputableInPolyTimeWithOracle O
        (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
          (((t.1.1.1, t.1.1.2.1), caiStepY O enc t), t.1.1.2.1))
        (encPair encIn encSt)
        (encPair (encPair (encPair enc encUnary) (encList encBits)) encUnary) :=
      hY.map_with (g := fun t Y => (((t.1.1.1, t.1.1.2.1), Y), t.1.1.2.1)) (by
        have htf := ComputableInPolyTime.fst (encPair encIn encSt) (encList encBits)
        have hts := ComputableInPolyTime.snd (encPair encIn encSt) (encList encBits)
        exact (((ha.comp htf).prod (hm.comp htf)).prod hts).prod (hm.comp htf))
    have hres := (computableInPolyTimeWithOracle_extractBitsOracle (O := O)
      (computableInPolyTime_caiQ2Enc enc)).comp harg
    exact hres
  have hprod := (hUncov.prod hCover).prod hXcand
  have heq : (fun t : ((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool))) =>
      ((decide (encCaiQuery enc (.inl ((t.1.1.1, t.1.1.2.1), (t.2.2.2, ((0, []), [])))) ∈ O),
        decide (encCaiQuery enc (.inr (.inr ((t.1.1.1, t.1.1.2.1),
          (caiStepY O enc t, [])))) ∈ O)),
       extractBitsOracle O (caiQ2Enc enc) ((t.1.1.1, t.1.1.2.1), caiStepY O enc t) t.1.1.2.1)) =
      caiStepObs O enc := by
    funext t
    unfold caiStepObs
    rfl
  exact heq ▸ hprod

/-- `caiDecider` is computable in polynomial time with oracle `O` when `m` and `c` are given in
unary. -/
theorem computableInPolyTimeWithOracle_caiDecider {α : Type}
    (O : Set (List Bool)) (enc : α ↪ List Bool) :
    ComputableInPolyTimeWithOracle O
      (fun p : (α × (ℕ × ℕ)) × List Bool => caiDecider O enc p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair enc (encPair encUnary encUnary)) encBits) (encOption encBool) := by
  classical
  let encIn := encPair (encPair enc (encPair encUnary encUnary)) encBits
  let encSt := encPair encUnary (encPair (encOption encBool) (encList encBits))
  let encObs := encPair (encPair encBool encBool) encBits
  let count : ((α × (ℕ × ℕ)) × List Bool) → ℕ := fun p => p.1.2.1 + 1
  let obs : (((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool)))) →
      (Bool × Bool) × List Bool := caiStepObs O enc
  let trans : ((((α × (ℕ × ℕ)) × List Bool) × (ℕ × (Option Bool × List (List Bool)))) ×
      ((Bool × Bool) × List Bool)) → ℕ × (Option Bool × List (List Bool)) := fun t =>
    let m := t.1.1.1.2.1
    let stepIdx := t.1.2.1; let res := t.1.2.2.1; let X := t.1.2.2.2
    let hasUncov := t.2.1.1; let hasCover := t.2.1.2; let xCand := t.2.2
    if res.isSome then (stepIdx + 1, (res, X))
    else if !hasUncov then (stepIdx + 1, (some true, X))
    else if !hasCover then (stepIdx + 1, (some false, X))
    else (stepIdx + 1, (none, xCand.take m :: X))
  have hcount : ComputableInPolyTime count encIn encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.fst (encPair enc (encPair encUnary encUnary)) encBits).snd'.fst')
      (.const 1)
  have hinit : ComputableInPolyTime
      (fun _ : (α × (ℕ × ℕ)) × List Bool =>
        (0, ((none : Option Bool), ([] : List (List Bool))))) encIn encSt :=
    ComputableInPolyTime.const (0, (none, []))
  have hobs : ComputableInPolyTimeWithOracle O obs (encPair encIn encSt) encObs :=
    computableInPolyTimeWithOracle_caiStepObs O enc
  have htrans : ComputableInPolyTime trans (encPair (encPair encIn encSt) encObs) encSt := by
    have hf := ComputableInPolyTime.fst (encPair encIn encSt) encObs
    have hs := ComputableInPolyTime.snd (encPair encIn encSt) encObs
    have hm := hf.fst'.fst'.snd'.fst'
    have hstep1 := ComputableInPolyTime.unary_add' hf.snd'.fst' (.const 1)
    have hres := hf.snd'.snd'.fst'
    have hX := hf.snd'.snd'.snd'
    have hUncov := hs.fst'.fst'
    have hCover := hs.fst'.snd'
    have hxTake := ComputableInPolyTime.bitsTakeWithInput hs.snd' hm
    have hcons := (ComputableInPolyTime.cons encBits).comp (hxTake.prod hX)
    have b4 :=
      (ComputableInPolyTime.const (encOut := encOption encBool) (none : Option Bool)).prod hcons
    have b3 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hCover)
      ((ComputableInPolyTime.const (encOut := encOption encBool) (some false)).prod hX) b4
    have b2 := ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hUncov)
      ((ComputableInPolyTime.const (encOut := encOption encBool) (some true)).prod hX) b3
    have b1 := ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hres)
      (hres.prod hX) b2
    exact (hstep1.prod b1).of_enc_eq fun x => by
      dsimp only [trans, Function.comp_apply]
      split_ifs <;> rfl
  have hgrowth : PolyBounded (fun p => (encIn p).length) (fun p => 2 * p.1.2.1 + 7) := by
    have hmU : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × List Bool => p.1.2.1) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair enc (encPair encUnary encUnary)) encBits).snd'.fst'
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) hmU) (.const 7)).polyBounded
  have hbound : ∀ p st r, (encSt (trans ((p, st), r))).length ≤
      (encSt st).length + (2 * p.1.2.1 + 7) := by
    intro p ⟨stepIdx, ⟨res, X⟩⟩ ⟨⟨hasUncov, hasCover⟩, xCand⟩
    have hoptLe : ∀ o : Option Bool, (encOption encBool o).length ≤ 2 := by
      rintro (_ | b)
      · simp [encOption_none]
      · simp [encOption_some]
    simp only [encSt, trans]
    split_ifs
    · simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    · have := hoptLe (some true)
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    · have := hoptLe (some false)
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    · have := hoptLe none
      simp only [length_encPair, encUnary_apply, List.length_replicate, length_encList,
        List.map_cons, List.sum_cons, encBits, Function.Embedding.refl_apply, List.length_take]
      have : min p.1.2.1 xCand.length ≤ p.1.2.1 := Nat.min_le_left _ _
      omega
  have hiter := computableInPolyTimeWithOracle_iterate_map hcount hinit hobs htrans hgrowth hbound
  have hfinalCheck : ComputableInPolyTimeWithOracle O
      (fun p : (α × (ℕ × ℕ)) × List Bool =>
        let st := (fun s => trans ((p, s), obs (p, s)))^[p.1.2.1 + 1] (0, (none, []))
        (st.2.1, decide (encCaiQuery enc (.inl ((p.1.1, p.1.2.1), (st.2.2, ((0, []), [])))) ∈ O)))
      encIn (encPair (encOption encBool) encBool) := by
    have hres := hiter.map ((ComputableInPolyTime.snd _ _).fst')
    have hq := hiter.map_with (g := fun p st =>
        encCaiQuery enc (.inl ((p.1.1, p.1.2.1), (st.2.2, ((0, []), []))))) (by
      have hf := ComputableInPolyTime.fst encIn encSt
      have hs := ComputableInPolyTime.snd encIn encSt
      exact ((ComputableInPolyTime.sumInl (encCaiQ0 enc)
        (encSum (encCaiQ1 enc) (encCaiQ2 enc))).comp
        ((hf.fst'.fst'.prod hf.fst'.snd'.fst').prod
          (hs.snd'.snd'.prod (.const ((0, []), []))))).encoding_comp)
    exact hres.prod ((computableInPolyTimeWithOracle_mem O).comp hq)
  have hres := hfinalCheck.map (by
    have hres := ComputableInPolyTime.fst (encOption encBool) encBool
    have hunc := ComputableInPolyTime.snd (encOption encBool) encBool
    exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hres) hres
      (ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hunc)
        (.const (encOut := encOption encBool) (some true))
        (.const (encOut := encOption encBool) none)))
  have hstEq : ∀ p : (α × (ℕ × ℕ)) × List Bool,
      (fun s => trans ((p, s), obs (p, s))) =
        (fun st : ℕ × (Option Bool × List (List Bool)) =>
          let stepIdx := st.1
          let res := st.2.1
          let X := st.2.2
          let hasUncov := decide (encCaiQuery enc (.inl ((p.1.1, p.1.2.1), (X, ((0, []), [])))) ∈ O)
          let roundBits := listRow (caiRoundLen p.1.2.1 p.1.2.2) stepIdx p.2
          let Y := caiCollectY O enc p.1.1 p.1.2.1 p.1.2.2 X roundBits
          let hasCover := decide (encCaiQuery enc (.inr (.inr ((p.1.1, p.1.2.1), (Y, [])))) ∈ O)
          let xCand := extractBitsOracle O (caiQ2Enc enc) ((p.1.1, p.1.2.1), Y) p.1.2.1
          if res.isSome then (stepIdx + 1, (res, X))
          else if !hasUncov then (stepIdx + 1, (some true, X))
          else if !hasCover then (stepIdx + 1, (some false, X))
          else (stepIdx + 1, (none, xCand.take p.1.2.1 :: X))) := fun p => by
    funext st; rfl
  have heq : (fun p : (α × (ℕ × ℕ)) × List Bool =>
      let st := (fun s => trans ((p, s), obs (p, s)))^[p.1.2.1 + 1] (0, (none, []))
      if st.2.1.isSome then st.2.1
      else if !(decide (encCaiQuery enc (.inl ((p.1.1, p.1.2.1), (st.2.2, ((0, []), [])))) ∈ O))
        then some true
      else none) =
      (fun p : (α × (ℕ × ℕ)) × List Bool => caiDecider O enc p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    funext p
    unfold caiDecider
    dsimp only
    rw [hstEq p]
  exact heq ▸ hres


end Papers.arxiv_2310_17762
