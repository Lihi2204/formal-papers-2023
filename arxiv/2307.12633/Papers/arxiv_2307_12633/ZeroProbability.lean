module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, Matteo Vannacci,
   "Commuting and product-zero probability in finite rings", arXiv:2307.12633,
   https://arxiv.org/abs/2307.12633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SubsetProduct.Eberhard
public import PaperLib.RingTheory.Noncommutative.Commutativity.Probability
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Product-Zero Probability in Finite Rings

Formalization of the product-zero probability results (Section 1 and Section 3) of
Pavel Shumyatsky and Matteo Vannacci, *"Commuting and product-zero probability in finite rings"*
(`arXiv:2307.12633v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_12633.ringSquareSet`,
  `Papers.arxiv_2307_12633.twoSidedIdeal_span_ringSquareSet_eq_addSubgroup_closure`, and
  `Papers.arxiv_2307_12633.twoSidedIdeal_span_ringSquareSet_card_le`: product-square set
  `S^2 = {d₁ * d₂ | d₁, d₂ ∈ S}` and the `|⟨D^2⟩| ≤ K ^ K` bound for `|D^2| ≤ K` (`main.tex:136`).
- `Papers.arxiv_2307_12633.prop_bounded_square_ring` and
  `Papers.arxiv_2307_12633.prop_bounded_square_ring_finite`: quantitative Neumann-type bound
  `|R^2| ≤ n ^ (n ^ n + 1)` when left and right annihilators have index `≤ n` (Proposition 3.1).
- `Papers.arxiv_2307_12633.RightBoundedUnboundedSquareRing`,
  `Papers.arxiv_2307_12633.counterexample_right_only_prop_bounded_square_ring`, and
  `Papers.arxiv_2307_12633.counterexample_left_only_prop_bounded_square_ring`: finite rings of
  order `2 ^ (N + 1)` with one-sided annihilator indices `≤ 2`, opposite annihilator index
  `2 ^ (N + 1)`, and `|R^2| = 2 ^ (N + 1)`.
- `Papers.arxiv_2307_12633.lem_two_sided_right` and
  `Papers.arxiv_2307_12633.lem_two_sided_left`: one-sided to two-sided ideal promotion
  (Lemma 3.2).
- `Papers.arxiv_2307_12633.thm_zero_explicit`,
  `Papers.arxiv_2307_12633.thm_zero_exists_bound`, and `Papers.arxiv_2307_12633.thm_zero_ring`:
  explicit and existential forms of Theorem 1.3 (`main.tex:132-134, 218-237`).
- `Papers.arxiv_2307_12633.ring_zeroProb_ge_of_twoSidedIdeal_index_and_square_le` and
  `zmod_four_zeroProb_witness`, `strictlyUpperTriangular2ZMod2_zeroProb_witness`,
  `mat2_zmod2_zeroProb_witness`: quantitative converse (`main.tex:139`) and explicit witnesses.

## Formalization Notes

- Section 3 (`main.tex:183, 185-195, 216`): `main.tex:183` defines `Ann(S)` as the right
  annihilator `{y ∈ R | s y = 0 for all s ∈ S}`, and Proposition 3.1 states that if `[R : Ann(x)]`
  is at most `n` for all `x ∈ R`, then `R^2` has `n`-bounded order; `main.tex:216` further claims
  that Proposition 3.1 shows right annihilators have `n`-bounded index if and only if left
  annihilators have `n`-bounded index. In fact, in the proof (`main.tex:190-192`), `(a + x) b_i =
  a b_i + x b_i` requires `x` to lie in the *left* annihilator of `b_i`, while `a R` having size
  `[R : Ann(a)]` uses the *right* annihilator. Both one-sided statements fail: on
  `RightBoundedUnboundedSquareRing N` (`(Fin N → ZMod 2) × ZMod 2` with
  `(u, c) * (v, d) = (d • u, c * d)`), every right annihilator has index at most `2` while
  `leftAnnihilator {(0, 1)}` has index `2 ^ (N + 1)` and `|R^2| = 2 ^ (N + 1)` (and the opposite
  ring has left annihilators of index at most `2` with unbounded right annihilator index and
  `|R^2|`). Proposition 3.1 holds under the two-sided bound on both left and right annihilators
  (`prop_bounded_square_ring`), which suffices for Theorem 1.3.
-/

public section

open PaperLib

namespace Papers.arxiv_2307_12633

section SquareSet

/-- The product-square set `S^2 = {d₁ * d₂ | d₁, d₂ ∈ S}` of a subset `S` of a multiplicative
structure (matching `D^2` in Section 1 of `arXiv:2307.12633`). -/
@[expose] def ringSquareSet {R : Type*} [Mul R] (S : Set R) : Set R :=
  {z : R | ∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ * d₂ = z}

/-- Definitional unfolding of `ringSquareSet`. -/
theorem ringSquareSet_def {R : Type*} [Mul R] (S : Set R) :
    ringSquareSet S = {z : R | ∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ * d₂ = z} :=
  rfl

/-- Membership characterization for `ringSquareSet`. -/
@[simp]
theorem mem_ringSquareSet_iff {R : Type*} [Mul R] {S : Set R} {z : R} :
    z ∈ ringSquareSet S ↔ ∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ * d₂ = z :=
  Iff.rfl

/-- Products of two elements of `S` belong to `ringSquareSet S`. -/
theorem mul_mem_ringSquareSet {R : Type*} [Mul R] {S : Set R} {d₁ d₂ : R}
    (h₁ : d₁ ∈ S) (h₂ : d₂ ∈ S) : d₁ * d₂ ∈ ringSquareSet S :=
  ⟨d₁, h₁, d₂, h₂, rfl⟩

/-- `0` belongs to `ringSquareSet S` whenever `0 ∈ S`. -/
theorem zero_mem_ringSquareSet {R : Type*} [MulZeroClass R] {S : Set R} (h0 : (0 : R) ∈ S) :
    (0 : R) ∈ ringSquareSet S :=
  ⟨0, h0, 0, h0, zero_mul 0⟩

/-- `ringSquareSet` is monotone with respect to subset inclusion. -/
theorem ringSquareSet_mono {R : Type*} [Mul R] {S T : Set R} (hST : S ⊆ T) :
    ringSquareSet S ⊆ ringSquareSet T := by
  rintro z ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  exact ⟨d₁, hST hd₁, d₂, hST hd₂, rfl⟩

/-- For a two-sided ideal `D` of a non-unital ring `R`, the two-sided ideal generated by `D^2`
coincides with the additive subgroup generated by `D^2` (`main.tex:136`). -/
theorem twoSidedIdeal_span_ringSquareSet_eq_addSubgroup_closure
    {R : Type*} [NonUnitalRing R] (D : TwoSidedIdeal R) :
    (TwoSidedIdeal.span (ringSquareSet (D : Set R)) : Set R) =
      (AddSubgroup.closure (ringSquareSet (D : Set R)) : Set R) := by
  ext z
  apply TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure_absorbing
  · rintro r y ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    exact ⟨r * d₁, D.mul_mem_left r d₁ hd₁, d₂, hd₂, mul_assoc r d₁ d₂⟩
  · rintro y r ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    exact ⟨d₁, hd₁, d₂ * r, D.mul_mem_right d₂ r hd₂, (mul_assoc d₁ d₂ r).symm⟩

private theorem nsmul_mem_ringSquareSet_twoSidedIdeal {R : Type*} [NonUnitalRing R]
    (D : TwoSidedIdeal R) (k : ℕ) {z : R} (hz : z ∈ ringSquareSet (D : Set R)) :
    k • z ∈ ringSquareSet (D : Set R) := by
  rcases hz with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  exact ⟨k • d₁, D.nsmul_mem k hd₁, d₂, hd₂, smul_mul_assoc k d₁ d₂⟩

private theorem exists_nsmul_eq_zero_of_finite_closed {A : Type*} [AddCommGroup A]
    {S : Set A} (hfin : S.Finite) (hclosed : ∀ k : ℕ, ∀ z ∈ S, k • z ∈ S)
    {z : A} (hz : z ∈ S) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.card S ∧ m • z = 0 := by
  have : Fintype S := hfin.fintype
  let f : Fin (Nat.card S + 1) → S := fun k ↦ ⟨k.1 • z, hclosed k.1 z hz⟩
  have hlt : Fintype.card S < Fintype.card (Fin (Nat.card S + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij, heq⟩
  have hval : i.1 • z = j.1 • z := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hgt_ij
  · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
    apply add_right_cancel (b := i.1 • z)
    rw [← add_nsmul, Nat.sub_add_cancel hlt_ij.le, hval, zero_add]
  · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
    apply add_right_cancel (b := j.1 • z)
    rw [← add_nsmul, Nat.sub_add_cancel hgt_ij.le, hval, zero_add]

private theorem mod_nsmul_eq_nsmul {A : Type*} [AddCommGroup A] {m k : ℕ} {x : A}
    (hm : m • x = 0) : (k % m) • x = k • x := by
  conv_rhs => rw [← Nat.div_add_mod k m, add_nsmul, mul_nsmul, hm, smul_zero, zero_add]

private theorem card_addSubgroup_closure_le_pow_of_torsion {A : Type*} [AddCommGroup A]
    {S : Set A} (hfin : S.Finite) (h0 : (0 : A) ∈ S) {K : ℕ} (hK : Nat.card S ≤ K)
    (htor : ∀ z ∈ S, ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ∧ m • z = 0) :
    Nat.card ↥(AddSubgroup.closure S) ≤ K ^ K := by
  have hK_pos : 1 ≤ K :=
    (@Nat.card_pos S ⟨⟨0, h0⟩⟩ hfin.to_subtype).trans_le hK
  let T : Finset A := hfin.toFinset
  have hT_coe : (T : Set A) = S := hfin.coe_toFinset
  have hT_card : T.card ≤ K := by
    have hcard_eq : T.card = Nat.card S := by
      rw [← hT_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  choose m hm_pos hm_le hm_zero using fun x : T ↦ htor x.1 (hT_coe ▸ x.2)
  let g : (T → Fin K) → A := fun f ↦ ∑ x : T, (f x).1 • x.1
  let W : AddSubgroup A :=
    { carrier := Set.range g
      zero_mem' := ⟨fun _ ↦ ⟨0, hK_pos⟩, by simp [g]⟩
      add_mem' := by
        rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
        refine ⟨fun x ↦ ⟨((f₁ x).1 + (f₂ x).1) % m x,
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (hm_pos x)) (hm_le x)⟩, ?_⟩
        simp only [g, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [mod_nsmul_eq_nsmul (hm_zero x), add_nsmul]
      neg_mem' := by
        rintro _ ⟨f, rfl⟩
        refine ⟨fun x ↦ ⟨(m x - (f x).1 % m x) % m x,
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (hm_pos x)) (hm_le x)⟩, ?_⟩
        simp only [g, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ eq_neg_of_add_eq_zero_left ?_
        have hlt : (f x).1 % m x < m x := Nat.mod_lt _ (hm_pos x)
        rw [mod_nsmul_eq_nsmul (hm_zero x), ← mod_nsmul_eq_nsmul (hm_zero x) (k := (f x).1),
          ← add_nsmul, Nat.sub_add_cancel hlt.le, hm_zero x] }
  have hle : AddSubgroup.closure S ≤ W := by
    rw [AddSubgroup.closure_le]
    intro s hs
    let t : T := ⟨s, by rwa [← Finset.mem_coe, hT_coe]⟩
    by_cases hm1 : m t = 1
    · have hs0 : s = 0 := by simpa [hm1] using hm_zero t
      rw [hs0]
      exact W.zero_mem
    · have h1ltK : 1 < K := lt_of_lt_of_le (by have := hm_pos t; omega) (hm_le t)
      classical
      refine ⟨fun x ↦ if x = t then ⟨1, h1ltK⟩ else ⟨0, hK_pos⟩, ?_⟩
      have hite : ∀ x : T, ((if x = t then (⟨1, h1ltK⟩ : Fin K) else ⟨0, hK_pos⟩).1 • x.1) =
          if x = t then s else 0 := fun x ↦ by
        split_ifs with hxt
        · subst hxt; simp [t]
        · simp
      simp only [g, hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have : Finite ↥W := (Set.finite_range g).to_subtype
  have hcard_le_W : Nat.card ↥(AddSubgroup.closure S) ≤ Nat.card W :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  have hcard_W_le : Nat.card W ≤ Nat.card (T → Fin K) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective
  have hcard_fn : Nat.card (T → Fin K) = K ^ T.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  exact hcard_le_W.trans (hcard_W_le.trans (hcard_fn ▸ Nat.pow_le_pow_right hK_pos hT_card))

/-- In a finite non-unital ring `R`, if a two-sided ideal `D` has `|D^2| ≤ K`, then the two-sided
ideal generated by `D^2` has cardinality at most `K ^ K` (`main.tex:136`). -/
theorem twoSidedIdeal_span_ringSquareSet_card_le {R : Type*} [NonUnitalRing R] [Finite R]
    (D : TwoSidedIdeal R) {K : ℕ} (hK : Nat.card ↥(ringSquareSet (D : Set R)) ≤ K) :
    Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ K ^ K := by
  have hset := twoSidedIdeal_span_ringSquareSet_eq_addSubgroup_closure D
  have hcard_eq :
      Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) =
        Nat.card ↥(AddSubgroup.closure (ringSquareSet (D : Set R))) :=
    congrArg (fun S : Set R ↦ Nat.card ↥S) hset
  rw [hcard_eq]
  have hfin : (ringSquareSet (D : Set R)).Finite := Set.toFinite _
  have h0 : (0 : R) ∈ ringSquareSet (D : Set R) := zero_mem_ringSquareSet D.zero_mem
  refine card_addSubgroup_closure_le_pow_of_torsion hfin h0 hK fun z hz ↦ ?_
  rcases exists_nsmul_eq_zero_of_finite_closed hfin
    (fun k _ h ↦ nsmul_mem_ringSquareSet_twoSidedIdeal D k h) hz with ⟨m, hm1, hm_le, hm0⟩
  exact ⟨m, hm1, hm_le.trans hK, hm0⟩

end SquareSet

section BoundedSquareRing

/-- Explicit upper bound `n ^ (n ^ n + 1)` appearing in Proposition 3.1. -/
@[expose] def ringSquareBound (n : ℕ) : ℕ :=
  n ^ (n ^ n + 1)

/-- Definitional unfolding of `ringSquareBound`. -/
theorem ringSquareBound_def (n : ℕ) : ringSquareBound n = n ^ (n ^ n + 1) :=
  rfl

private theorem pow_add_two_le_ringSquareBound {n : ℕ} (hn : 1 ≤ n) :
    n ^ (n + 2) ≤ ringSquareBound n := by
  rw [ringSquareBound_def]
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [← hn1]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with hn2' | hn3
    · rw [← hn2']; norm_num
    · apply Nat.pow_le_pow_right hn
      have hlin : ∀ m : ℕ, m + 1 ≤ 3 ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
          calc
            k + 1 + 1 ≤ 3 ^ k + 3 ^ k := by omega
            _ ≤ 3 ^ k * 3 := by omega
            _ = 3 ^ (k + 1) := (pow_succ 3 k).symm
      have hlin_n := hlin n
      have h3 : 3 ^ n ≤ n ^ n := Nat.pow_le_pow_left (Nat.succ_le_of_lt hn3) n
      omega

private theorem finiteIndex_and_index_iInf_fin {A : Type*} [AddGroup A] :
    ∀ {m : ℕ} {H : Fin m → AddSubgroup A} {n : ℕ},
      (∀ i, (H i).FiniteIndex ∧ (H i).index ≤ n) →
      (⨅ i, H i).FiniteIndex ∧ (⨅ i, H i).index ≤ n ^ m
  | 0, H, n, _ => by
    have htop : (⨅ i : Fin 0, H i) = ⊤ := iInf_of_empty H
    rw [htop]
    exact ⟨inferInstance, by simp⟩
  | m + 1, H, n, hH => by
    have hsplit : (⨅ i : Fin (m + 1), H i) = H 0 ⊓ ⨅ i : Fin m, H i.succ :=
      le_antisymm
        (le_inf (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ))
        (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)
    rw [hsplit]
    rcases hH 0 with ⟨h0_fin, h0_idx⟩
    rcases finiteIndex_and_index_iInf_fin (fun i ↦ hH i.succ) with ⟨htail_fin, htail_idx⟩
    refine ⟨inferInstance, ?_⟩
    calc
      (H 0 ⊓ ⨅ i : Fin m, H i.succ).index
          ≤ (H 0).index * (⨅ i : Fin m, H i.succ).index := AddSubgroup.index_inf_le
      _ ≤ n * n ^ m := Nat.mul_le_mul h0_idx htail_idx
      _ = n ^ (m + 1) := (pow_succ' n m).symm

/-- **Proposition 3.1** (`\label{prop:bounded_square_ring}`, `main.tex:185-195`): in an arbitrary
non-unital ring `R` (not necessarily finite), if both left and right annihilators of every element
have index at most `n`, then `R^2` is finite of cardinality at most `ringSquareBound n`. -/
theorem prop_bounded_square_ring {R : Type*} [NonUnitalRing R] {n : ℕ}
    (hleft : ∀ x : R, (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup.FiniteIndex ∧
      (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ n)
    (hright : ∀ x : R, (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup.FiniteIndex ∧
      (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ n) :
    Finite ↥(ringSquareSet (Set.univ : Set R)) ∧
      Nat.card ↥(ringSquareSet (Set.univ : Set R)) ≤ ringSquareBound n := by
  have hfin_left : ∀ x : R, Finite (Ring.mulLeftRange x) := fun x ↦
    (Ring.finiteIndex_leftAnnihilator_singleton_iff x).mp (hleft x).1
  have hcard_left : ∀ x : R, Nat.card (Ring.mulLeftRange x) ≤ n := fun x ↦ by
    rw [← Ring.index_leftAnnihilator_singleton x]
    exact (hleft x).2
  have hn_pos : 1 ≤ n := by
    have h0 : 1 ≤ Nat.card (Ring.mulLeftRange (0 : R)) :=
      @Nat.card_pos _ ⟨⟨0, (Ring.mulLeftRange (0 : R)).zero_mem⟩⟩ (hfin_left 0)
    exact h0.trans (hcard_left 0)
  let S_card : Set ℕ := Set.range (fun x : R ↦ Nat.card (Ring.mulLeftRange x))
  have hS_ne : S_card.Nonempty := ⟨Nat.card (Ring.mulLeftRange (0 : R)), 0, rfl⟩
  have hS_fin : S_card.Finite :=
    (Set.finite_le_nat n).subset (by rintro _ ⟨x, rfl⟩; exact hcard_left x)
  rcases hS_fin.exists_maximal hS_ne with ⟨_, ⟨a, rfl⟩, hmax⟩
  have hmax_all : ∀ x : R, Nat.card (Ring.mulLeftRange x) ≤ Nat.card (Ring.mulLeftRange a) := by
    intro x
    by_contra hlt
    have hlt' : Nat.card (Ring.mulLeftRange a) < Nat.card (Ring.mulLeftRange x) := by omega
    have heq := hmax ⟨x, rfl⟩ hlt'.le
    dsimp only at heq
    omega
  set m := Nat.card (Ring.mulLeftRange a)
  have hm_le : m ≤ n := hcard_left a
  have : Finite (Ring.mulLeftRange a) := hfin_left a
  let e : Fin m ≃ Ring.mulLeftRange a := (Finite.equivFinOfCardEq rfl).symm
  choose b hb using fun i : Fin m ↦ (Ring.mem_mulLeftRange_iff.mp (e i).2)
  let C : AddSubgroup R :=
    ⨅ i : Fin m, (NonUnitalSubring.rightAnnihilator ({b i} : Set R)).toAddSubgroup
  have hC_props : C.FiniteIndex ∧ C.index ≤ n ^ m :=
    finiteIndex_and_index_iInf_fin fun i ↦ hright (b i)
  have : C.FiniteIndex := hC_props.1
  have hC_idx : C.index ≤ n ^ n := hC_props.2.trans (Nat.pow_le_pow_right hn_pos hm_le)
  have hC_mul : ∀ x ∈ C, ∀ r : R, r * x ∈ Ring.mulLeftRange a := by
    intro x hx r
    have hsub : Ring.mulLeftRange a ≤ Ring.mulLeftRange (a + x) := by
      intro z hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hxi : b i * x = 0 :=
        (NonUnitalSubring.mem_rightAnnihilator_iff.mp (AddSubgroup.mem_iInf.mp hx i))
          (b i) (Set.mem_singleton _)
      exact Ring.mem_mulLeftRange_iff.mpr
        ⟨b i, by rw [mul_add, hb i, congrArg Subtype.val hi, hxi, add_zero]⟩
    have : Finite (Ring.mulLeftRange (a + x)) := hfin_left (a + x)
    have hcard_eq : Nat.card (Ring.mulLeftRange a) = Nat.card (Ring.mulLeftRange (a + x)) :=
      le_antisymm (Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub)
        (AddSubgroup.inclusion_injective hsub)) (hmax_all (a + x))
    have : Fintype (Ring.mulLeftRange a) := Fintype.ofFinite _
    have : Fintype (Ring.mulLeftRange (a + x)) := Fintype.ofFinite _
    have hfcard_eq : Fintype.card (Ring.mulLeftRange a) =
        Fintype.card (Ring.mulLeftRange (a + x)) := by
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
    have hsurj : Function.Surjective (AddSubgroup.inclusion hsub) :=
      ((Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hsub)).mpr
        ⟨AddSubgroup.inclusion_injective hsub, hfcard_eq⟩).2
    rcases hsurj ⟨r * (a + x), Ring.mem_mulLeftRange_iff.mpr ⟨r, rfl⟩⟩ with ⟨u, hu⟩
    have hval : u.1 = r * (a + x) := congrArg Subtype.val hu
    have hrax_mem : r * (a + x) ∈ Ring.mulLeftRange a := hval ▸ u.2
    have hrx_eq : r * x = r * (a + x) - r * a := by rw [mul_add, add_sub_cancel_left]
    rw [hrx_eq]
    exact (Ring.mulLeftRange a).sub_mem hrax_mem (Ring.mem_mulLeftRange_iff.mpr ⟨r, rfl⟩)
  set s := C.index
  let eqC : Fin s ≃ R ⧸ C := (Finite.equivFinOfCardEq (AddSubgroup.index_eq_card C).symm).symm
  choose t ht using fun j : Fin s ↦ QuotientAddGroup.mk_surjective (eqC j)
  let Dom := (Ring.mulLeftRange a) × (Σ j : Fin s, Ring.mulLeftRange (t j))
  have : ∀ j : Fin s, Finite (Ring.mulLeftRange (t j)) := fun j ↦ hfin_left (t j)
  have : Finite Dom := inferInstance
  let g : Dom → R := fun p ↦ p.1.1 + p.2.2.1
  have hsub_range : ringSquareSet (Set.univ : Set R) ⊆ Set.range g := by
    rintro _ ⟨r, -, y, -, rfl⟩
    obtain ⟨j, hj⟩ := eqC.surjective (QuotientAddGroup.mk y)
    have hmk_eq : QuotientAddGroup.mk y = QuotientAddGroup.mk (t j) := hj.symm.trans (ht j).symm
    have hc_mem : y - t j ∈ C := by
      have hneg := C.neg_mem (QuotientAddGroup.eq.mp hmk_eq)
      rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at hneg
    refine ⟨⟨⟨r * (y - t j), hC_mul (y - t j) hc_mem r⟩,
      ⟨j, ⟨r * t j, Ring.mem_mulLeftRange_iff.mpr ⟨r, rfl⟩⟩⟩⟩, ?_⟩
    simp only [g]
    conv_rhs => rw [(sub_add_cancel y (t j)).symm, mul_add]
  refine ⟨((Set.finite_range g).subset hsub_range).to_subtype, ?_⟩
  have hcard_sq_le : Nat.card ↥(ringSquareSet (Set.univ : Set R)) ≤ Nat.card (Set.range g) := by
    have : Finite ↥(Set.range g) := (Set.finite_range g).to_subtype
    exact Nat.card_le_card_of_injective (Set.inclusion hsub_range)
      (Set.inclusion_injective hsub_range)
  have hcard_range_le : Nat.card (Set.range g) ≤ Nat.card Dom :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective
  have hsum_le : ∑ j : Fin s, Nat.card (Ring.mulLeftRange (t j)) ≤ s * n := by
    calc
      ∑ j : Fin s, Nat.card (Ring.mulLeftRange (t j)) ≤ ∑ _j : Fin s, n :=
        Finset.sum_le_sum fun j _ ↦ hcard_left (t j)
      _ = s * n := by simp
  have hprod_le : Nat.card Dom ≤ ringSquareBound n := by
    rw [Nat.card_prod, Nat.card_sigma]
    calc
      m * ∑ j : Fin s, Nat.card (Ring.mulLeftRange (t j)) ≤ n * (s * n) :=
        Nat.mul_le_mul hm_le hsum_le
      _ ≤ n * (n ^ n * n) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right n hC_idx)
      _ = n ^ (n + 2) := by ring
      _ ≤ ringSquareBound n := pow_add_two_le_ringSquareBound hn_pos
  exact hcard_sq_le.trans (hcard_range_le.trans hprod_le)

/-- Finite-ring specialization of `prop_bounded_square_ring`. -/
theorem prop_bounded_square_ring_finite {R : Type*} [NonUnitalRing R] [Finite R] {n : ℕ}
    (hleft : ∀ x : R, (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ n)
    (hright : ∀ x : R, (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ n) :
    Nat.card ↥(ringSquareSet (Set.univ : Set R)) ≤ ringSquareBound n :=
  (prop_bounded_square_ring
    (fun x ↦ ⟨inferInstance, hleft x⟩)
    (fun x ↦ ⟨inferInstance, hright x⟩)).2

private theorem index_op_eq_of_iff {A : Type*} [AddCommGroup A]
    (H_op : AddSubgroup Aᵐᵒᵖ) (H : AddSubgroup A)
    (hiff : ∀ z : Aᵐᵒᵖ, z ∈ H_op ↔ z.unop ∈ H) :
    H_op.index = H.index := by
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  refine Nat.card_congr (Quotient.congr (MulOpposite.opEquiv.symm) fun a b ↦ ?_)
  change (QuotientAddGroup.leftRel H_op) a b ↔ (QuotientAddGroup.leftRel H) a.unop b.unop
  rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, hiff]
  rfl

private theorem card_ringSquareSet_op {R : Type*} [Mul R] (S : Set R) :
    Nat.card ↥(ringSquareSet (MulOpposite.unop ⁻¹' S : Set Rᵐᵒᵖ)) =
      Nat.card ↥(ringSquareSet S) := by
  have hsq :
      ringSquareSet (MulOpposite.unop ⁻¹' S : Set Rᵐᵒᵖ) = MulOpposite.op '' ringSquareSet S := by
    ext z
    simp only [mem_ringSquareSet_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b.unop * a.unop, ⟨b.unop, hb, a.unop, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨MulOpposite.op b, hb, MulOpposite.op a, ha, rfl⟩
  rw [hsq, Nat.card_image_of_injective MulOpposite.op_injective]

end BoundedSquareRing

section TwoSidedPromotion

/-- Additive subgroup underlying a two-sided ideal of a non-unital ring. -/
@[expose] def twoSidedAddSubgroup {R : Type*} [NonUnitalRing R] (A : TwoSidedIdeal R) :
    AddSubgroup R where
  carrier := (A : Set R)
  zero_mem' := A.zero_mem
  add_mem' ha hb := A.add_mem ha hb
  neg_mem' ha := A.neg_mem ha

/-- Definitional carrier of `twoSidedAddSubgroup`. -/
theorem coe_twoSidedAddSubgroup {R : Type*} [NonUnitalRing R] (A : TwoSidedIdeal R) :
    (twoSidedAddSubgroup A : Set R) = (A : Set R) :=
  rfl

/-- Iterated squaring `M ↦ M ^ (2 ^ k)` tracking annihilator index bounds across the
one-sided-to-two-sided ideal promotion induction in Lemma 3.2. -/
@[expose] def iterSq : ℕ → ℕ → ℕ
  | 0, M => M
  | k + 1, M => iterSq k (M ^ 2)

private theorem self_le_iterSq : ∀ (k M : ℕ), 1 ≤ M → M ≤ iterSq k M
  | 0, M, _ => le_refl M
  | k + 1, M, hM =>
    have hsq : M ≤ M ^ 2 := by
      calc
        M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 2 := Nat.pow_le_pow_right hM (by norm_num)
    hsq.trans (self_le_iterSq k (M ^ 2) (Nat.one_le_pow 2 M hM))

private theorem addSubgroup_index_comap_le {A B : Type*} [AddGroup A] [AddGroup B]
    [Finite B] (f : A →+ B) (H : AddSubgroup B) :
    (H.comap f).index ≤ H.index := by
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  let φ : (A ⧸ H.comap f) → (B ⧸ H) :=
    Quotient.lift (fun a ↦ QuotientAddGroup.mk (f a)) fun _ _ h ↦
      QuotientAddGroup.eq.mpr (by
        have hmem := QuotientAddGroup.leftRel_apply.mp h
        rwa [AddSubgroup.mem_comap, map_add, map_neg] at hmem)
  refine Nat.card_le_card_of_injective φ fun q₁ q₂ hq ↦ ?_
  refine QuotientAddGroup.induction_on q₁ (fun a₁ ↦ ?_) hq
  refine QuotientAddGroup.induction_on q₂ (fun a₂ hq' ↦ ?_)
  apply QuotientAddGroup.eq.mpr
  change -a₁ + a₂ ∈ H.comap f
  rw [AddSubgroup.mem_comap, map_add, map_neg]
  exact QuotientAddGroup.eq.mp hq'

private theorem index_le_of_le_finite {A : Type*} [AddGroup A] [Finite A]
    {H K : AddSubgroup A} (hHK : H ≤ K) :
    K.index ≤ H.index := by
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  let φ : (A ⧸ H) → (A ⧸ K) :=
    Quotient.lift (fun a ↦ QuotientAddGroup.mk a) fun _ _ h ↦
      QuotientAddGroup.eq.mpr (hHK (QuotientAddGroup.leftRel_apply.mp h))
  exact Nat.card_le_card_of_surjective φ fun q ↦
    QuotientAddGroup.induction_on q fun a ↦ ⟨QuotientAddGroup.mk a, rfl⟩

private theorem index_lt_of_lt_finite {A : Type*} [AddGroup A] [Finite A]
    {H K : AddSubgroup A} (hHK : H < K) :
    K.index < H.index := by
  have hcardH : Nat.card H * H.index = Nat.card A := AddSubgroup.card_mul_index H
  have hcardK : Nat.card K * K.index = Nat.card A := AddSubgroup.card_mul_index K
  have hK_pos : 1 ≤ K.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have hnot_surj : ¬ Function.Surjective (AddSubgroup.inclusion hHK.le) := by
    intro hsurj
    apply hHK.not_ge
    intro x hxK
    rcases hsurj ⟨x, hxK⟩ with ⟨⟨y, hyH⟩, hy_eq⟩
    have hyx : y = x := congrArg Subtype.val hy_eq
    rwa [← hyx]
  have hf_lt : Fintype.card H < Fintype.card K :=
    Fintype.card_lt_of_injective_not_surjective (AddSubgroup.inclusion hHK.le)
      (AddSubgroup.inclusion_injective hHK.le) hnot_surj
  have hc_lt : Nat.card H < Nat.card K := by simpa only [Nat.card_eq_fintype_card] using hf_lt
  nlinarith

private theorem card_ringSquareSet_twoSidedIdeal_le {R : Type*} [NonUnitalRing R] [Finite R]
    (A : TwoSidedIdeal R) {M : ℕ}
    (hleft : ∀ a ∈ A, (NonUnitalSubring.leftAnnihilator ({a} : Set R)).toAddSubgroup.index ≤ M)
    (hright : ∀ a ∈ A, (NonUnitalSubring.rightAnnihilator ({a} : Set R)).toAddSubgroup.index ≤ M) :
    Nat.card ↥(ringSquareSet (A : Set R)) ≤ ringSquareBound M := by
  let S : NonUnitalSubring R :=
    { carrier := (A : Set R)
      zero_mem' := A.zero_mem
      add_mem' := fun ha hb ↦ A.add_mem ha hb
      neg_mem' := fun ha ↦ A.neg_mem ha
      mul_mem' := fun ha _ ↦ A.mul_mem_right _ _ ha }
  have hS_left : ∀ a : S,
      (NonUnitalSubring.leftAnnihilator ({a} : Set S)).toAddSubgroup.index ≤ M := by
    intro a
    have hle :
        (NonUnitalSubring.leftAnnihilator ({a.1} : Set R)).toAddSubgroup.comap
            S.toAddSubgroup.subtype ≤
          (NonUnitalSubring.leftAnnihilator ({a} : Set S)).toAddSubgroup := by
      intro u hu
      simp only [AddSubgroup.mem_comap, NonUnitalSubring.mem_toAddSubgroup,
        NonUnitalSubring.mem_leftAnnihilator_iff, Set.mem_singleton_iff, forall_eq] at hu ⊢
      exact Subtype.ext hu
    exact (index_le_of_le_finite hle).trans
      ((addSubgroup_index_comap_le S.toAddSubgroup.subtype _).trans (hleft a.1 a.2))
  have hS_right : ∀ a : S,
      (NonUnitalSubring.rightAnnihilator ({a} : Set S)).toAddSubgroup.index ≤ M := by
    intro a
    have hle :
        (NonUnitalSubring.rightAnnihilator ({a.1} : Set R)).toAddSubgroup.comap
            S.toAddSubgroup.subtype ≤
          (NonUnitalSubring.rightAnnihilator ({a} : Set S)).toAddSubgroup := by
      intro u hu
      simp only [AddSubgroup.mem_comap, NonUnitalSubring.mem_toAddSubgroup,
        NonUnitalSubring.mem_rightAnnihilator_iff, Set.mem_singleton_iff, forall_eq] at hu ⊢
      exact Subtype.ext hu
    exact (index_le_of_le_finite hle).trans
      ((addSubgroup_index_comap_le S.toAddSubgroup.subtype _).trans (hright a.1 a.2))
  have hboundS := prop_bounded_square_ring_finite hS_left hS_right
  have hcard_eq :
      Nat.card ↥(ringSquareSet (A : Set R)) = Nat.card ↥(ringSquareSet (Set.univ : Set S)) := by
    refine Nat.card_congr
      { toFun := fun z ↦
          ⟨⟨z.1, by rcases z.2 with ⟨d₁, hd₁, d₂, _, hz⟩; exact hz ▸ A.mul_mem_right d₁ d₂ hd₁⟩,
            by rcases z.2 with ⟨d₁, hd₁, d₂, hd₂, hz⟩
               exact ⟨⟨d₁, hd₁⟩, trivial, ⟨d₂, hd₂⟩, trivial, Subtype.ext hz⟩⟩
        invFun := fun z ↦
          ⟨z.1.1, by rcases z.2 with ⟨d₁, -, d₂, -, hz⟩
                     exact ⟨d₁.1, d₁.2, d₂.1, d₂.2, congrArg Subtype.val hz⟩⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  rwa [hcard_eq]

private theorem lem_two_sided_right_aux {R : Type*} [NonUnitalRing R] [Finite R] :
    ∀ (k M : ℕ) (B : AddSubgroup R),
      1 ≤ M →
      (∀ b ∈ B, ∀ r : R, b * r ∈ B) →
      B.index ≤ k →
      (∀ b ∈ B, (NonUnitalSubring.leftAnnihilator ({b} : Set R)).toAddSubgroup.index ≤ M ∧
        (NonUnitalSubring.rightAnnihilator ({b} : Set R)).toAddSubgroup.index ≤ M) →
      ∃ A : TwoSidedIdeal R,
        (twoSidedAddSubgroup A).index ≤ B.index ∧
        Nat.card ↥(ringSquareSet (A : Set R)) ≤ ringSquareBound (iterSq k M)
  | 0, _, B, _, _, hB_idx, _ => by
    have hpos : 1 ≤ B.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    omega
  | k + 1, M, B, hM_pos, hB_right, hB_idx, hB_ann => by
    by_cases hB_left : ∀ y : R, ∀ b ∈ B, y * b ∈ B
    · let A : TwoSidedIdeal R :=
        TwoSidedIdeal.mk' (B : Set R) B.zero_mem B.add_mem B.neg_mem
          (fun {r b} hb ↦ hB_left r b hb) (fun {b r} hb ↦ hB_right b hb r)
      have hA_mem : ∀ x : R, x ∈ A ↔ x ∈ B := fun x ↦
        TwoSidedIdeal.mem_mk' (B : Set R) B.zero_mem B.add_mem B.neg_mem
          (fun {r b} hb ↦ hB_left r b hb) (fun {b r} hb ↦ hB_right b hb r) x
      have hA_sub : twoSidedAddSubgroup A = B := by ext x; exact hA_mem x
      refine ⟨A, by rw [hA_sub], ?_⟩
      have hM_le : M ≤ iterSq (k + 1) M := self_le_iterSq (k + 1) M hM_pos
      exact card_ringSquareSet_twoSidedIdeal_le A
        (fun a ha ↦ (hB_ann a ((hA_mem a).mp ha)).1.trans hM_le)
        (fun a ha ↦ (hB_ann a ((hA_mem a).mp ha)).2.trans hM_le)
    · push Not at hB_left
      rcases hB_left with ⟨y, b₀, hb₀, hyb₀⟩
      let D : AddSubgroup R := B ⊔ B.map (Ring.mulRightHom y)
      have hD_right : ∀ d ∈ D, ∀ r : R, d * r ∈ D := by
        intro d hd r
        rw [AddSubgroup.mem_sup] at hd
        rcases hd with ⟨b₂, hb₂, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
        rw [add_mul, Ring.mulRightHom_apply, mul_assoc]
        exact D.add_mem (AddSubgroup.mem_sup_left (hB_right b₂ hb₂ r))
          (AddSubgroup.mem_sup_right ⟨b₁ * r, hB_right b₁ hb₁ r, rfl⟩)
      have hBD_lt : B < D := lt_of_le_of_ne le_sup_left fun hEq ↦ hyb₀ <|
        hEq ▸ AddSubgroup.mem_sup_right ⟨b₀, hb₀, rfl⟩
      have hD_idx_lt : D.index < B.index := index_lt_of_lt_finite hBD_lt
      have hD_ann : ∀ d ∈ D,
          (NonUnitalSubring.leftAnnihilator ({d} : Set R)).toAddSubgroup.index ≤ M ^ 2 ∧
          (NonUnitalSubring.rightAnnihilator ({d} : Set R)).toAddSubgroup.index ≤ M ^ 2 := by
        intro d hd
        rw [AddSubgroup.mem_sup] at hd
        rcases hd with ⟨b₂, hb₂, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
        rw [Ring.mulRightHom_apply]
        constructor
        · have hle :
              ((NonUnitalSubring.leftAnnihilator ({b₁} : Set R)).toAddSubgroup.comap
                  (Ring.mulLeftHom y)) ⊓
                (NonUnitalSubring.leftAnnihilator ({b₂} : Set R)).toAddSubgroup ≤
              (NonUnitalSubring.leftAnnihilator ({b₂ + y * b₁} : Set R)).toAddSubgroup := by
            rintro u ⟨hu₁, hu₂⟩
            have hu₁' : u * y * b₁ = 0 := by
              simpa [Ring.mulLeftHom_apply] using hu₁ b₁ (Set.mem_singleton b₁)
            simp only [NonUnitalSubring.mem_toAddSubgroup, NonUnitalSubring.mem_leftAnnihilator_iff,
              Set.mem_singleton_iff, forall_eq]
            rw [mul_add, ← mul_assoc, hu₁', hu₂ b₂ (Set.mem_singleton b₂), add_zero]
          refine (index_le_of_le_finite hle).trans (AddSubgroup.index_inf_le.trans ?_)
          have h1 :
              ((NonUnitalSubring.leftAnnihilator ({b₁} : Set R)).toAddSubgroup.comap
                (Ring.mulLeftHom y)).index ≤ M :=
            (addSubgroup_index_comap_le (Ring.mulLeftHom y) _).trans (hB_ann b₁ hb₁).1
          calc
            ((NonUnitalSubring.leftAnnihilator ({b₁} : Set R)).toAddSubgroup.comap
                (Ring.mulLeftHom y)).index *
              (NonUnitalSubring.leftAnnihilator ({b₂} : Set R)).toAddSubgroup.index
                ≤ M * M := Nat.mul_le_mul h1 (hB_ann b₂ hb₂).1
            _ = M ^ 2 := (sq M).symm
        · have hle :
              (NonUnitalSubring.rightAnnihilator ({b₁} : Set R)).toAddSubgroup ⊓
                (NonUnitalSubring.rightAnnihilator ({b₂} : Set R)).toAddSubgroup ≤
              (NonUnitalSubring.rightAnnihilator ({b₂ + y * b₁} : Set R)).toAddSubgroup := by
            rintro v ⟨hv₁, hv₂⟩
            simp only [NonUnitalSubring.mem_toAddSubgroup,
              NonUnitalSubring.mem_rightAnnihilator_iff, Set.mem_singleton_iff, forall_eq]
            rw [add_mul, mul_assoc, hv₁ b₁ (Set.mem_singleton b₁), mul_zero,
              hv₂ b₂ (Set.mem_singleton b₂), add_zero]
          refine (index_le_of_le_finite hle).trans (AddSubgroup.index_inf_le.trans ?_)
          calc
            (NonUnitalSubring.rightAnnihilator ({b₁} : Set R)).toAddSubgroup.index *
              (NonUnitalSubring.rightAnnihilator ({b₂} : Set R)).toAddSubgroup.index
                ≤ M * M := Nat.mul_le_mul (hB_ann b₁ hb₁).2 (hB_ann b₂ hb₂).2
            _ = M ^ 2 := (sq M).symm
      rcases lem_two_sided_right_aux k (M ^ 2) D (Nat.one_le_pow 2 M hM_pos) hD_right
        (by omega) hD_ann with ⟨A, hA_idx, hA_sq⟩
      exact ⟨A, hA_idx.trans hD_idx_lt.le, hA_sq⟩

private theorem lem_two_sided_right_sq_aux {R : Type*} [NonUnitalRing R] [Finite R] :
    ∀ (k M : ℕ) (B : AddSubgroup R),
      1 ≤ M →
      (∀ b ∈ B, ∀ r : R, b * r ∈ B) →
      B.index ≤ k →
      Nat.card ↥(ringSquareSet (B : Set R)) ≤ M →
      ∃ A : TwoSidedIdeal R,
        (twoSidedAddSubgroup A).index ≤ B.index ∧
        Nat.card ↥(ringSquareSet (A : Set R)) ≤ iterSq (2 * k) M
  | 0, _, B, _, _, hB_idx, _ => by
    have hpos : 1 ≤ B.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    omega
  | k + 1, M, B, hM_pos, hB_right, hB_idx, hB_sq => by
    by_cases hB_left : ∀ y : R, ∀ b ∈ B, y * b ∈ B
    · let A : TwoSidedIdeal R :=
        TwoSidedIdeal.mk' (B : Set R) B.zero_mem B.add_mem B.neg_mem
          (fun {r b} hb ↦ hB_left r b hb) (fun {b r} hb ↦ hB_right b hb r)
      have hA_mem : ∀ x : R, x ∈ A ↔ x ∈ B := fun x ↦
        TwoSidedIdeal.mem_mk' (B : Set R) B.zero_mem B.add_mem B.neg_mem
          (fun {r b} hb ↦ hB_left r b hb) (fun {b r} hb ↦ hB_right b hb r) x
      have hA_sub : twoSidedAddSubgroup A = B := by ext x; exact hA_mem x
      have hA_set : (A : Set R) = (B : Set R) := Set.ext hA_mem
      refine ⟨A, by rw [hA_sub], ?_⟩
      rw [hA_set]
      exact hB_sq.trans (self_le_iterSq (2 * (k + 1)) M hM_pos)
    · push Not at hB_left
      rcases hB_left with ⟨y, b₀, hb₀, hyb₀⟩
      let D : AddSubgroup R := B ⊔ B.map (Ring.mulRightHom y)
      have hD_right : ∀ d ∈ D, ∀ r : R, d * r ∈ D := by
        intro d hd r
        rw [AddSubgroup.mem_sup] at hd
        rcases hd with ⟨b₂, hb₂, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
        rw [add_mul, Ring.mulRightHom_apply, mul_assoc]
        exact D.add_mem (AddSubgroup.mem_sup_left (hB_right b₂ hb₂ r))
          (AddSubgroup.mem_sup_right ⟨b₁ * r, hB_right b₁ hb₁ r, rfl⟩)
      have hBD_lt : B < D := lt_of_le_of_ne le_sup_left fun hEq ↦ hyb₀ <|
        hEq ▸ AddSubgroup.mem_sup_right ⟨b₀, hb₀, rfl⟩
      have hD_idx_lt : D.index < B.index := index_lt_of_lt_finite hBD_lt
      let S := ringSquareSet (B : Set R)
      let φ : (S × S) × (S × S) → R :=
        fun p ↦ (p.1.1.1 + p.1.2.1) + y * (p.2.1.1 + p.2.2.1)
      have hsub : ringSquareSet (D : Set R) ⊆ Set.range φ := by
        rintro _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        change d₁ ∈ D at hd₁
        change d₂ ∈ D at hd₂
        rw [AddSubgroup.mem_sup] at hd₁ hd₂
        rcases hd₁ with ⟨b₂, hb₂, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
        rcases hd₂ with ⟨b₄, hb₄, _, ⟨b₃, hb₃, rfl⟩, rfl⟩
        refine ⟨((⟨b₂ * b₄, ⟨b₂, hb₂, b₄, hb₄, rfl⟩⟩,
            ⟨(b₂ * y) * b₃, ⟨b₂ * y, hB_right b₂ hb₂ y, b₃, hb₃, rfl⟩⟩),
          (⟨b₁ * b₄, ⟨b₁, hb₁, b₄, hb₄, rfl⟩⟩,
            ⟨(b₁ * y) * b₃, ⟨b₁ * y, hB_right b₁ hb₁ y, b₃, hb₃, rfl⟩⟩)), ?_⟩
        dsimp only [φ, Ring.mulRightHom_apply]
        calc
          (b₂ * b₄ + b₂ * y * b₃) + y * (b₁ * b₄ + b₁ * y * b₃)
              = (b₂ * b₄ + b₂ * (y * b₃)) + (y * (b₁ * b₄) + y * (b₁ * (y * b₃))) := by
                rw [mul_add, mul_assoc b₂ y b₃, mul_assoc b₁ y b₃]
          _ = (b₂ + y * b₁) * (b₄ + y * b₃) := by
                rw [mul_add, add_mul, add_mul, mul_assoc y b₁ b₄, mul_assoc y b₁ (y * b₃)]
                abel
      have hD_sq : Nat.card ↥(ringSquareSet (D : Set R)) ≤ (M ^ 2) ^ 2 := by
        have h1 : Nat.card ↥(ringSquareSet (D : Set R)) ≤ Nat.card (Set.range φ) :=
          Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
        have h2 : Nat.card (Set.range φ) ≤ Nat.card ((S × S) × (S × S)) :=
          Nat.card_le_card_of_surjective
            (Set.rangeFactorization φ) Set.rangeFactorization_surjective
        refine h1.trans (h2.trans ?_)
        rw [Nat.card_prod, Nat.card_prod]
        calc
          Nat.card S * Nat.card S * (Nat.card S * Nat.card S) ≤ (M * M) * (M * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul hB_sq hB_sq) (Nat.mul_le_mul hB_sq hB_sq)
          _ = (M ^ 2) ^ 2 := by ring
      have hM4_pos : 1 ≤ (M ^ 2) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow 2 M hM_pos)
      rcases lem_two_sided_right_sq_aux k ((M ^ 2) ^ 2) D hM4_pos hD_right (by omega) hD_sq with
        ⟨A, hA_idx, hA_sq⟩
      exact ⟨A, hA_idx.trans hD_idx_lt.le, hA_sq⟩

/-- **Lemma 3.2 (right-ideal form)** (`\label{lem:two_sided}`, `main.tex:207-214`): if `B` is a
right ideal of a finite non-unital ring `R` with `[R : B] ≤ n` and `|B^2| ≤ n`, then `R` contains
a two-sided ideal `A` with `[R : A] ≤ n` and `|A^2| ≤ iterSq (2 * n) n` (`n ^ (4 ^ n)`). -/
theorem lem_two_sided_right {R : Type*} [NonUnitalRing R] [Finite R] {n : ℕ}
    (B : AddSubgroup R)
    (hB_right : ∀ b ∈ B, ∀ r : R, b * r ∈ B)
    (hB_idx : B.index ≤ n)
    (hB_sq : Nat.card ↥(ringSquareSet (B : Set R)) ≤ n) :
    ∃ A : TwoSidedIdeal R,
      (twoSidedAddSubgroup A).index ≤ n ∧
      Nat.card ↥(ringSquareSet (A : Set R)) ≤ iterSq (2 * n) n := by
  have hn_pos : 1 ≤ n :=
    le_trans (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) hB_idx
  rcases lem_two_sided_right_sq_aux n n B hn_pos hB_right hB_idx hB_sq with ⟨A, hA_idx, hA_sq⟩
  exact ⟨A, hA_idx.trans hB_idx, hA_sq⟩

/-- **Lemma 3.2 (left-ideal form)** (`main.tex:207-216`): if `B` is a left ideal of a finite
non-unital ring `R` with `[R : B] ≤ n` and `|B^2| ≤ n`, then `R` contains a two-sided ideal `A`
with `[R : A] ≤ n` and `|A^2| ≤ iterSq (2 * n) n` (`n ^ (4 ^ n)`). -/
theorem lem_two_sided_left {R : Type*} [NonUnitalRing R] [Finite R] {n : ℕ}
    (B : AddSubgroup R)
    (hB_left : ∀ b ∈ B, ∀ r : R, r * b ∈ B)
    (hB_idx : B.index ≤ n)
    (hB_sq : Nat.card ↥(ringSquareSet (B : Set R)) ≤ n) :
    ∃ A : TwoSidedIdeal R,
      (twoSidedAddSubgroup A).index ≤ n ∧
      Nat.card ↥(ringSquareSet (A : Set R)) ≤ iterSq (2 * n) n := by
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  let B_op : AddSubgroup Rᵐᵒᵖ :=
    { carrier := MulOpposite.unop ⁻¹' (B : Set R)
      zero_mem' := B.zero_mem
      add_mem' := fun ha hb ↦ B.add_mem ha hb
      neg_mem' := fun ha ↦ B.neg_mem ha }
  have hB_op_idx : B_op.index = B.index := index_op_eq_of_iff B_op B (fun _ ↦ Iff.rfl)
  have hB_op_sq : Nat.card ↥(ringSquareSet (B_op : Set Rᵐᵒᵖ)) ≤ n := by
    have heq : (B_op : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' (B : Set R) := rfl
    rwa [heq, card_ringSquareSet_op]
  rcases lem_two_sided_right B_op (fun b hb r ↦ hB_left b.unop hb r.unop)
    (hB_op_idx.trans_le hB_idx) hB_op_sq with ⟨A_op, hA_op_idx, hA_op_sq⟩
  refine ⟨A_op.unop, ?_, ?_⟩
  · have hidx_eq : (twoSidedAddSubgroup A_op).index = (twoSidedAddSubgroup A_op.unop).index :=
      index_op_eq_of_iff (twoSidedAddSubgroup A_op) (twoSidedAddSubgroup A_op.unop) fun _ ↦
        TwoSidedIdeal.mem_unop_iff.symm
    rwa [← hidx_eq]
  · have hset_eq : (A_op : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' (A_op.unop : Set R) := by
      ext z
      exact TwoSidedIdeal.mem_unop_iff.symm
    rwa [hset_eq, card_ringSquareSet_op] at hA_op_sq

end TwoSidedPromotion

section TheoremZero

/-- Explicit upper bound `f(ε)` for Theorem 1.3 in terms of `r = ⌊2 / ε⌋₊`:
with `M₀ = r ^ (3 * r)`, `M₁ = M₀ ^ (r ^ 2 + 1)`, and
`K = ringSquareBound (iterSq (r ^ 2) M₁)`, `zeroProbBound ε = max (r ^ 2) (K ^ K)`. -/
@[expose] noncomputable def zeroProbBound (ε : ℝ) : ℕ :=
  let r := ⌊2 / ε⌋₊
  let M₀ := r ^ (3 * r)
  let M₁ := M₀ ^ (r ^ 2 + 1)
  let K := ringSquareBound (iterSq (r ^ 2) M₁)
  max (r ^ 2) (K ^ K)

private theorem two_le_floor_two_div {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    2 ≤ ⌊2 / ε⌋₊ := by
  rw [Nat.le_floor_iff (div_nonneg (by norm_num) hε_pos.le), le_div_iff₀ hε_pos]
  norm_num
  linarith

open scoped Pointwise in
private theorem eberhard_annihilator_counting {R : Type*} [AddCommGroup R] [Fintype R]
    (H : R → AddSubgroup R)
    (hH0 : H 0 = ⊤)
    (hHneg : ∀ x : R, H (-x) = H x)
    (hHsum : ∀ (k : ℕ) (f : Fin k → R), (⨅ i : Fin k, H (f i)) ≤ H (∑ i : Fin k, f i))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hprob : (Nat.card R : ℝ) ^ 2 * ε ≤ ∑ x : R, (Nat.card (H x) : ℝ)) :
    let r := ⌊2 / ε⌋₊
    let B := AddSubgroup.closure {x : R | (H x).index ≤ r}
    B.index ≤ r ∧ ∀ b ∈ B, (H b).index ≤ r ^ (3 * r) := by
  classical
  intro r B
  have hr_ge : 2 ≤ r := two_le_floor_two_div hε_pos hε_le
  have hr_pos : 1 ≤ r := by omega
  let X : Set R := {x : R | (H x).index ≤ r}
  have h0X : (0 : R) ∈ X := by
    change (H 0).index ≤ r
    rw [hH0, AddSubgroup.index_top]
    exact hr_pos
  have hsymX : -X = X := by
    ext x
    change (H (-x)).index ≤ r ↔ (H x).index ≤ r
    rw [hHneg]
  have hN_pos : (0 : ℝ) < (Nat.card R : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card R)
  let XF : Finset R := Finset.univ.filter (fun x : R ↦ (H x).index ≤ r)
  have hXF_card : XF.card = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hX_real : (ε / 2) * (Nat.card R : ℝ) < (Nat.card X : ℝ) := by
    rw [← hXF_card]
    have hsplit :
        ∑ x : R, (Nat.card (H x) : ℝ) =
          (∑ x ∈ XF, (Nat.card (H x) : ℝ)) +
            (∑ x ∈ Finset.univ \ XF, (Nat.card (H x) : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hsum1 : ∑ x ∈ XF, (Nat.card (H x) : ℝ) ≤ (XF.card : ℝ) * (Nat.card R : ℝ) := by
      calc
        ∑ x ∈ XF, (Nat.card (H x) : ℝ) ≤ ∑ _x ∈ XF, (Nat.card R : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ by
            exact_mod_cast Nat.card_le_card_of_injective (H x).subtype Subtype.val_injective
        _ = (XF.card : ℝ) * (Nat.card R : ℝ) := by simp
    by_cases hcomp : (Finset.univ \ XF).Nonempty
    · have hlt_term : ∀ x ∈ Finset.univ \ XF,
          (Nat.card (H x) : ℝ) < (ε / 2) * (Nat.card R : ℝ) := by
        intro x hx
        have hnotX : ¬ (H x).index ≤ r := fun hle ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hidx_gt : (2 : ℝ) / ε < ((H x).index : ℝ) := by
          have h1 : (2 : ℝ) / ε < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
          have h2 : (r : ℝ) + 1 ≤ ((H x).index : ℝ) := by
            exact_mod_cast (by omega : r + 1 ≤ (H x).index)
          linarith
        have hlag : ((H x).index : ℝ) * (Nat.card (H x) : ℝ) = (Nat.card R : ℝ) := by
          exact_mod_cast AddSubgroup.index_mul_card (H x)
        have hHx_pos : (0 : ℝ) < (Nat.card (H x) : ℝ) := by
          exact_mod_cast (Nat.card_pos : 0 < Nat.card (H x))
        have hmul_lt : (2 / ε) * (Nat.card (H x) : ℝ) < (Nat.card R : ℝ) := by
          calc
            (2 / ε) * (Nat.card (H x) : ℝ) < ((H x).index : ℝ) * (Nat.card (H x) : ℝ) :=
              mul_lt_mul_of_pos_right hidx_gt hHx_pos
            _ = (Nat.card R : ℝ) := hlag
        calc
          (Nat.card (H x) : ℝ) = (ε / 2) * ((2 / ε) * (Nat.card (H x) : ℝ)) := by
            field_simp [hε_pos.ne']
          _ < (ε / 2) * (Nat.card R : ℝ) := mul_lt_mul_of_pos_left hmul_lt (by linarith)
      have hsum2 :
          ∑ x ∈ Finset.univ \ XF, (Nat.card (H x) : ℝ) <
            ((Finset.univ \ XF).card : ℝ) * ((ε / 2) * (Nat.card R : ℝ)) := by
        calc
          ∑ x ∈ Finset.univ \ XF, (Nat.card (H x) : ℝ) <
              ∑ _x ∈ Finset.univ \ XF, ((ε / 2) * (Nat.card R : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hcomp hlt_term
          _ = ((Finset.univ \ XF).card : ℝ) * ((ε / 2) * (Nat.card R : ℝ)) := by simp
      have hcomp_le : ((Finset.univ \ XF).card : ℝ) ≤ (Nat.card R : ℝ) := by
        have hnat : (Finset.univ \ XF).card ≤ Nat.card R := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          exact Finset.card_le_card Finset.sdiff_subset
        exact_mod_cast hnat
      have hsum2_le :
          ((Finset.univ \ XF).card : ℝ) * ((ε / 2) * (Nat.card R : ℝ)) ≤
            (Nat.card R : ℝ) * ((ε / 2) * (Nat.card R : ℝ)) :=
        mul_le_mul_of_nonneg_right hcomp_le (by positivity)
      have hmul_lt :
          ((Nat.card R : ℝ) * ε) * (Nat.card R : ℝ) <
            ((XF.card : ℝ) + (ε / 2) * (Nat.card R : ℝ)) * (Nat.card R : ℝ) := by nlinarith
      have hcancel := lt_of_mul_lt_mul_right hmul_lt hN_pos.le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcomp
      have hXF_eq : XF = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hcomp
      have hcard_eq : (XF.card : ℝ) = (Nat.card R : ℝ) := by
        rw [hXF_eq, Finset.card_univ, Nat.card_eq_fintype_card]
      rw [hcard_eq]
      nlinarith
  have heb := AddSubgroup.index_closure_le_and_closure_eq_nsmul_of_mul_card_lt
    h0X hsymX hε_pos hX_real
  refine ⟨heb.1, fun b hb ↦ ?_⟩
  have hr_card : Nat.card R < (r + 1) * Nat.card X := by
    have h2 : (2 : ℝ) / ε < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
    have hmul1 : (Nat.card R : ℝ) < (2 / ε) * (Nat.card X : ℝ) := by
      have : (Nat.card R : ℝ) * (ε / 2) < (Nat.card X : ℝ) := by linarith
      calc
        (Nat.card R : ℝ) = ((Nat.card R : ℝ) * (ε / 2)) * (2 / ε) := by field_simp [hε_pos.ne']
        _ < (Nat.card X : ℝ) * (2 / ε) :=
          mul_lt_mul_of_pos_right this (div_pos (by norm_num) hε_pos)
        _ = (2 / ε) * (Nat.card X : ℝ) := mul_comm _ _
    have hreal_lt : (Nat.card R : ℝ) < ((r + 1 : ℕ) : ℝ) * (Nat.card X : ℝ) := by
      have hle : (2 / ε) * (Nat.card X : ℝ) ≤ ((r : ℝ) + 1) * (Nat.card X : ℝ) :=
        mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg _)
      simpa [Nat.cast_add] using lt_of_lt_of_le hmul1 hle
    exact_mod_cast hreal_lt
  rcases AddSubgroup.exists_fin_univ_sum_eq_of_mem_closure h0X hsymX hr_card hb with
    ⟨f, hfX, rfl⟩
  have hinf := finiteIndex_and_index_iInf_fin (H := fun i : Fin (3 * r) ↦ H (f i)) (n := r)
    (fun i ↦ ⟨inferInstance, hfX i⟩)
  exact (index_le_of_le_finite (hHsum (3 * r) f)).trans hinf.2

private theorem rightIdeal_closure_representation {R : Type*} [NonUnitalRing R] [Finite R]
    (B : AddSubgroup R) :
    let S_R : Set R := (B : Set R) ∪ {z : R | ∃ b ∈ B, ∃ x : R, b * x = z}
    let I_R : AddSubgroup R := AddSubgroup.closure S_R
    (∀ z ∈ I_R, ∀ y : R, z * y ∈ I_R) ∧
    B ≤ I_R ∧
    ∀ m : ℕ, ∃ H : AddSubgroup R,
      B ≤ H ∧ H ≤ I_R ∧ (H = I_R ∨ H.index + m ≤ B.index) ∧
      ∀ z ∈ H, ∃ (b₀ : R) (b x : Fin m → R),
        b₀ ∈ B ∧ (∀ j, b j ∈ B) ∧ z = b₀ + ∑ j : Fin m, b j * x j := by
  intro S_R I_R
  have hS_right : ∀ z ∈ S_R, ∀ y : R, z * y ∈ S_R := by
    rintro z (hzB | ⟨b, hb, x, rfl⟩) y
    · exact Or.inr ⟨z, hzB, y, rfl⟩
    · exact Or.inr ⟨b, hb, x * y, (mul_assoc b x y).symm⟩
  have hI_right : ∀ z ∈ I_R, ∀ y : R, z * y ∈ I_R := by
    intro z hz y
    induction hz using AddSubgroup.closure_induction with
    | mem s hs => exact AddSubgroup.subset_closure (hS_right s hs y)
    | zero => rw [zero_mul]; exact I_R.zero_mem
    | add u v _ _ ihu ihv => rw [add_mul]; exact I_R.add_mem ihu ihv
    | neg u _ ihu => rw [neg_mul]; exact I_R.neg_mem ihu
  have hBI : B ≤ I_R := fun b hb ↦ AddSubgroup.subset_closure (Or.inl hb)
  refine ⟨hI_right, hBI, fun m ↦ ?_⟩
  induction m with
  | zero =>
    refine ⟨B, le_refl B, hBI, Or.inr (by simp), fun z hz ↦ ?_⟩
    exact ⟨z, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hz, fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    rcases ih with ⟨H, hBH, hHI, hstep, hrep⟩
    have htrivial : H = I_R →
        ∃ H' : AddSubgroup R, B ≤ H' ∧ H' ≤ I_R ∧ (H' = I_R ∨ H'.index + (k + 1) ≤ B.index) ∧
          ∀ z ∈ H', ∃ (b₀ : R) (b x : Fin (k + 1) → R),
            b₀ ∈ B ∧ (∀ j, b j ∈ B) ∧ z = b₀ + ∑ j : Fin (k + 1), b j * x j := by
      intro hEq
      refine ⟨H, hBH, hHI, Or.inl hEq, fun z hz ↦ ?_⟩
      rcases hrep z hz with ⟨b₀, b, x, hb₀, hb, rfl⟩
      refine ⟨b₀, Fin.snoc b 0, Fin.snoc x 0, hb₀,
        Fin.lastCases (by simp [B.zero_mem]) (fun i ↦ by simpa using hb i), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp
    rcases hstep with hEq | hidx
    · exact htrivial hEq
    · by_cases hHI_eq : H = I_R
      · exact htrivial hHI_eq
      · have hex : ∃ b_new ∈ B, ∃ x_new : R, b_new * x_new ∉ H := by
          by_contra hall
          push Not at hall
          apply hHI_eq
          refine le_antisymm hHI ?_
          rw [AddSubgroup.closure_le]
          rintro z (hzB | ⟨b, hb, x, rfl⟩)
          · exact hBH hzB
          · exact hall b hb x
        rcases hex with ⟨b_new, hb_new, x_new, hnotH⟩
        let H' : AddSubgroup R := H ⊔ AddSubgroup.zmultiples (b_new * x_new)
        have hHH' : H < H' := lt_of_le_of_ne le_sup_left fun hEq ↦ hnotH <|
          hEq ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
        have hH'I : H' ≤ I_R := sup_le hHI (AddSubgroup.zmultiples_le.mpr
          (AddSubgroup.subset_closure (Or.inr ⟨b_new, hb_new, x_new, rfl⟩)))
        have hH'_idx : H'.index + (k + 1) ≤ B.index := by
          have hlt : H'.index < H.index := index_lt_of_lt_finite hHH'
          omega
        refine ⟨H', hBH.trans le_sup_left, hH'I, Or.inr hH'_idx, fun z hz ↦ ?_⟩
        rw [AddSubgroup.mem_sup] at hz
        rcases hz with ⟨h, hh, _, ⟨c, rfl⟩, rfl⟩
        rcases hrep h hh with ⟨b₀, b, x, hb₀, hb, rfl⟩
        refine ⟨b₀, Fin.snoc b (c • b_new), Fin.snoc x x_new, hb₀,
          Fin.lastCases (by simpa using B.zsmul_mem hb_new c) (fun i ↦ by simpa using hb i), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp [smul_mul_assoc, add_assoc]

/-- **Theorem 1.3 (explicit constructive bound)** (`\label{thm:zero}`, `main.tex:132-134`, proof
`main.tex:218-237`): if `R` is a finite non-unital ring with `0 < ε` and `ε ≤ Ring.zeroProb R`,
then `R` contains a two-sided ideal `D` such that `[R : D]`, `|D^2|`, and the order of the
two-sided ideal generated by `D^2` are all at most `zeroProbBound ε`. -/
theorem thm_zero_explicit {R : Type*} [NonUnitalRing R] [Finite R] {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ (Ring.zeroProb R : ℝ)) :
    ∃ D : TwoSidedIdeal R,
      (twoSidedAddSubgroup D).index ≤ zeroProbBound ε ∧
      Nat.card ↥(ringSquareSet (D : Set R)) ≤ zeroProbBound ε ∧
      Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ zeroProbBound ε := by
  have hzp_le_one : (Ring.zeroProb R : ℝ) ≤ 1 := by exact_mod_cast Ring.zeroProb_le_one
  have hε_le_one : ε ≤ 1 := hε_le.trans hzp_le_one
  have : Fintype R := Fintype.ofFinite R
  have hprobR :
      (Nat.card R : ℝ) ^ 2 * ε ≤
        ∑ x : R, (Nat.card (NonUnitalSubring.rightAnnihilator ({x} : Set R)) : ℝ) := by
    have hid : (Nat.card R : ℝ) ^ 2 * (Ring.zeroProb R : ℝ) =
        ∑ x : R, (Nat.card (NonUnitalSubring.rightAnnihilator ({x} : Set R)) : ℝ) := by
      exact_mod_cast Ring.card_sq_mul_zeroProb_eq_sum_card_rightAnnihilator (R := R)
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hε_le (sq_nonneg _)
  have hprobL :
      (Nat.card R : ℝ) ^ 2 * ε ≤
        ∑ x : R, (Nat.card (NonUnitalSubring.leftAnnihilator ({x} : Set R)) : ℝ) := by
    have hid : (Nat.card R : ℝ) ^ 2 * (Ring.zeroProb R : ℝ) =
        ∑ x : R, (Nat.card (NonUnitalSubring.leftAnnihilator ({x} : Set R)) : ℝ) := by
      exact_mod_cast Ring.card_sq_mul_zeroProb_eq_sum_card_leftAnnihilator (R := R)
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hε_le (sq_nonneg _)
  have hebR := eberhard_annihilator_counting
    (H := fun x : R ↦ (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup)
    (by ext y; simp)
    (fun x ↦ by ext y; simp [NonUnitalSubring.mem_rightAnnihilator_iff])
    (fun k f u hu ↦ by
      simp only [AddSubgroup.mem_iInf, NonUnitalSubring.mem_toAddSubgroup,
        NonUnitalSubring.mem_rightAnnihilator_iff, Set.mem_singleton_iff, forall_eq] at hu ⊢
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ hu i)
    hε_pos hε_le_one hprobR
  have hebL := eberhard_annihilator_counting
    (H := fun x : R ↦ (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup)
    (by ext y; simp)
    (fun x ↦ by ext y; simp [NonUnitalSubring.mem_leftAnnihilator_iff])
    (fun k f u hu ↦ by
      simp only [AddSubgroup.mem_iInf, NonUnitalSubring.mem_toAddSubgroup,
        NonUnitalSubring.mem_leftAnnihilator_iff, Set.mem_singleton_iff, forall_eq] at hu ⊢
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦ hu i)
    hε_pos hε_le_one hprobL
  set r := ⌊2 / ε⌋₊
  have hr_ge : 2 ≤ r := two_le_floor_two_div hε_pos hε_le_one
  have hr_pos : 1 ≤ r := by omega
  set B_R := AddSubgroup.closure {x : R |
    (NonUnitalSubring.rightAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ r}
  set B_L := AddSubgroup.closure {x : R |
    (NonUnitalSubring.leftAnnihilator ({x} : Set R)).toAddSubgroup.index ≤ r}
  let B : AddSubgroup R := B_R ⊓ B_L
  have hB_idx : B.index ≤ r ^ 2 := by
    calc
      B.index ≤ B_R.index * B_L.index := AddSubgroup.index_inf_le
      _ ≤ r * r := Nat.mul_le_mul hebR.1 hebL.1
      _ = r ^ 2 := (sq r).symm
  set M₀ := r ^ (3 * r)
  have hM₀_pos : 1 ≤ M₀ := Nat.one_le_pow (3 * r) r hr_pos
  have hB_ann : ∀ b ∈ B,
      (NonUnitalSubring.leftAnnihilator ({b} : Set R)).toAddSubgroup.index ≤ M₀ ∧
      (NonUnitalSubring.rightAnnihilator ({b} : Set R)).toAddSubgroup.index ≤ M₀ :=
    fun b ⟨hbR, hbL⟩ ↦ ⟨hebL.2 b hbL, hebR.2 b hbR⟩
  rcases rightIdeal_closure_representation B with ⟨hI_right, hBI, hI_rep⟩
  set I_R : AddSubgroup R :=
    AddSubgroup.closure ((B : Set R) ∪ {z : R | ∃ b ∈ B, ∃ x : R, b * x = z})
  have hI_idx : I_R.index ≤ r ^ 2 := (index_le_of_le_finite hBI).trans hB_idx
  rcases hI_rep (r ^ 2) with ⟨H, _, _, hH_eq_or, hH_rep⟩
  have hH_eq : H = I_R := by
    rcases hH_eq_or with rfl | hle
    · rfl
    · have hpos : 1 ≤ H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
      omega
  subst hH_eq
  set M₁ := M₀ ^ (r ^ 2 + 1)
  have hM₁_pos : 1 ≤ M₁ := Nat.one_le_pow (r ^ 2 + 1) M₀ hM₀_pos
  have hI_ann : ∀ z ∈ I_R,
      (NonUnitalSubring.leftAnnihilator ({z} : Set R)).toAddSubgroup.index ≤ M₁ ∧
      (NonUnitalSubring.rightAnnihilator ({z} : Set R)).toAddSubgroup.index ≤ M₁ := by
    intro z hz
    rcases hH_rep z hz with ⟨b₀, b, x, hb₀, hb, rfl⟩
    constructor
    · have hle :
          (NonUnitalSubring.leftAnnihilator ({b₀} : Set R)).toAddSubgroup ⊓
            (⨅ j : Fin (r ^ 2),
              (NonUnitalSubring.leftAnnihilator ({b j} : Set R)).toAddSubgroup) ≤
          (NonUnitalSubring.leftAnnihilator
            ({b₀ + ∑ j : Fin (r ^ 2), b j * x j} : Set R)).toAddSubgroup := by
        rintro u ⟨hu₀, hu⟩
        have hu' : ∀ j : Fin (r ^ 2), u * b j = 0 := fun j ↦
          AddSubgroup.mem_iInf.mp hu j (b j) (Set.mem_singleton _)
        simp only [NonUnitalSubring.mem_toAddSubgroup, NonUnitalSubring.mem_leftAnnihilator_iff,
          Set.mem_singleton_iff, forall_eq]
        rw [mul_add, hu₀ b₀ (Set.mem_singleton b₀), zero_add, Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [← mul_assoc, hu' j, zero_mul]
      have hinf := finiteIndex_and_index_iInf_fin
        (H := fun j : Fin (r ^ 2) ↦
          (NonUnitalSubring.leftAnnihilator ({b j} : Set R)).toAddSubgroup)
        (n := M₀) (fun j ↦ ⟨inferInstance, (hB_ann (b j) (hb j)).1⟩)
      refine (index_le_of_le_finite hle).trans (AddSubgroup.index_inf_le.trans ?_)
      calc
        (NonUnitalSubring.leftAnnihilator ({b₀} : Set R)).toAddSubgroup.index *
          (⨅ j : Fin (r ^ 2),
            (NonUnitalSubring.leftAnnihilator ({b j} : Set R)).toAddSubgroup).index
            ≤ M₀ * M₀ ^ (r ^ 2) := Nat.mul_le_mul (hB_ann b₀ hb₀).1 hinf.2
        _ = M₁ := (pow_succ' M₀ (r ^ 2)).symm
    · have hle :
          (NonUnitalSubring.rightAnnihilator ({b₀} : Set R)).toAddSubgroup ⊓
            (⨅ j : Fin (r ^ 2),
              (NonUnitalSubring.rightAnnihilator ({b j} : Set R)).toAddSubgroup.comap
                (Ring.mulRightHom (x j))) ≤
          (NonUnitalSubring.rightAnnihilator
            ({b₀ + ∑ j : Fin (r ^ 2), b j * x j} : Set R)).toAddSubgroup := by
        rintro v ⟨hv₀, hv⟩
        have hv' : ∀ j : Fin (r ^ 2), b j * (x j * v) = 0 := fun j ↦ by
          simpa [Ring.mulRightHom_apply] using
            AddSubgroup.mem_iInf.mp hv j (b j) (Set.mem_singleton _)
        simp only [NonUnitalSubring.mem_toAddSubgroup, NonUnitalSubring.mem_rightAnnihilator_iff,
          Set.mem_singleton_iff, forall_eq]
        rw [add_mul, hv₀ b₀ (Set.mem_singleton b₀), zero_add, Finset.sum_mul]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [mul_assoc, hv' j]
      have hinf := finiteIndex_and_index_iInf_fin
        (H := fun j : Fin (r ^ 2) ↦
          (NonUnitalSubring.rightAnnihilator ({b j} : Set R)).toAddSubgroup.comap
            (Ring.mulRightHom (x j)))
        (n := M₀)
        (fun j ↦ ⟨inferInstance,
          (addSubgroup_index_comap_le (Ring.mulRightHom (x j)) _).trans (hB_ann (b j) (hb j)).2⟩)
      refine (index_le_of_le_finite hle).trans (AddSubgroup.index_inf_le.trans ?_)
      calc
        (NonUnitalSubring.rightAnnihilator ({b₀} : Set R)).toAddSubgroup.index *
          (⨅ j : Fin (r ^ 2),
            (NonUnitalSubring.rightAnnihilator ({b j} : Set R)).toAddSubgroup.comap
              (Ring.mulRightHom (x j))).index
            ≤ M₀ * M₀ ^ (r ^ 2) := Nat.mul_le_mul (hB_ann b₀ hb₀).2 hinf.2
        _ = M₁ := (pow_succ' M₀ (r ^ 2)).symm
  rcases lem_two_sided_right_aux (r ^ 2) M₁ I_R hM₁_pos hI_right hI_idx hI_ann with
    ⟨D, hD_idx, hD_sq⟩
  set K := ringSquareBound (iterSq (r ^ 2) M₁)
  have hK_pos : 1 ≤ K :=
    (@Nat.card_pos _ ⟨⟨0, zero_mem_ringSquareSet D.zero_mem⟩⟩
      (Set.toFinite _).to_subtype).trans_le hD_sq
  have hK_le_pow : K ≤ K ^ K := (pow_one K).symm.trans_le (Nat.pow_le_pow_right hK_pos hK_pos)
  have hspan_le : Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ K ^ K :=
    twoSidedIdeal_span_ringSquareSet_card_le D hD_sq
  change ∃ D : TwoSidedIdeal R,
    (twoSidedAddSubgroup D).index ≤ max (r ^ 2) (K ^ K) ∧
    Nat.card ↥(ringSquareSet (D : Set R)) ≤ max (r ^ 2) (K ^ K) ∧
    Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ max (r ^ 2) (K ^ K)
  exact ⟨D, (hD_idx.trans hI_idx).trans (le_max_left _ _),
    (hD_sq.trans hK_le_pow).trans (le_max_right _ _), hspan_le.trans (le_max_right _ _)⟩

/-- **Theorem 1.3** (`\label{thm:zero}`, `main.tex:132-134`): there exists a function `f : ℝ → ℕ`
such that for every finite non-unital ring `R` with product-zero probability `ε`, there is a
two-sided ideal `D` of `R` with `[R : D] ≤ f(ε)`, `|D^2| ≤ f(ε)`, and the two-sided ideal
generated by `D^2` having cardinality at most `f(ε)`. -/
theorem thm_zero_exists_bound :
    ∃ f : ℝ → ℕ, ∀ (R : Type*) [NonUnitalRing R] [Finite R] (ε : ℝ),
      (Ring.zeroProb R : ℝ) = ε →
      ∃ D : TwoSidedIdeal R,
        (twoSidedAddSubgroup D).index ≤ f ε ∧
        Nat.card ↥(ringSquareSet (D : Set R)) ≤ f ε ∧
        Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ f ε := by
  refine ⟨zeroProbBound, fun R _ _ ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε ▸ by exact_mod_cast Ring.zeroProb_pos (R := R)
  exact thm_zero_explicit hε_pos hε.ge

/-- Unital `[Ring R]` specialization of `thm_zero_exists_bound`. -/
theorem thm_zero_ring :
    ∃ f : ℝ → ℕ, ∀ (R : Type*) [Ring R] [Finite R] (ε : ℝ),
      (Ring.zeroProb R : ℝ) = ε →
      ∃ D : TwoSidedIdeal R,
        (twoSidedAddSubgroup D).index ≤ f ε ∧
        Nat.card ↥(ringSquareSet (D : Set R)) ≤ f ε ∧
        Nat.card ↥(TwoSidedIdeal.span (ringSquareSet (D : Set R))) ≤ f ε :=
  let ⟨f, hf⟩ := thm_zero_exists_bound
  ⟨f, fun R _ _ ε hε ↦ hf R ε hε⟩

end TheoremZero

section ConverseAndWitnesses

/-- **Converse to Theorem 1.3** (`main.tex:139`): if a finite non-unital ring `R` contains a
two-sided ideal `D` of index at most `M` (`1 ≤ M`) with `|D^2| ≤ K` (`1 ≤ K`), then the
product-zero probability of `R` is bounded away from zero by `1 / (M ^ 2 * K)`. -/
theorem ring_zeroProb_ge_of_twoSidedIdeal_index_and_square_le
    {R : Type*} [NonUnitalRing R] [Finite R] (D : TwoSidedIdeal R) {M K : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hidx : (twoSidedAddSubgroup D).index ≤ M)
    (hsq : Nat.card ↥(ringSquareSet (D : Set R)) ≤ K) :
    (1 : ℚ) / ((M : ℚ) ^ 2 * (K : ℚ)) ≤ Ring.zeroProb R := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have : Fintype ↥(ringSquareSet (D : Set R)) := Fintype.ofFinite _
  let φ : D × D → ↥(ringSquareSet (D : Set R)) := fun p ↦
    ⟨p.1.1 * p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
  have hfiber_le : ∀ z : ↥(ringSquareSet (D : Set R)),
      Nat.card {p : D × D // φ p = z} ≤ Nat.card {p : D × D // p.1.1 * p.2.1 = 0} := by
    intro z
    let eZ : {p : D × D // φ p = z} ≃ Σ x : D, {y : D // x.1 * y.1 = z.1} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, congrArg Subtype.val p.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), Subtype.ext p.2.2⟩
        left_inv := fun _ ↦ by ext <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    let e0 : {p : D × D // p.1.1 * p.2.1 = 0} ≃ Σ x : D, {y : D // x.1 * y.1 = 0} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ by ext <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    have hsplit_z :
        Nat.card {p : D × D // φ p = z} = ∑ x : D, Nat.card {y : D // x.1 * y.1 = z.1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eZ, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
    have hsplit_0 :
        Nat.card {p : D × D // p.1.1 * p.2.1 = 0} = ∑ x : D, Nat.card {y : D // x.1 * y.1 = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e0, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
    rw [hsplit_z, hsplit_0]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hne : Nonempty {y : D // x.1 * y.1 = z.1}
    · rcases hne with ⟨⟨y₀, hy₀⟩⟩
      let ψ : {y : D // x.1 * y.1 = z.1} → {y : D // x.1 * y.1 = 0} := fun y ↦
        ⟨⟨y.1.1 - y₀.1, D.sub_mem y.1.2 y₀.2⟩, by rw [mul_sub, y.2, hy₀, sub_self]⟩
      refine Nat.card_le_card_of_injective ψ fun y₁ y₂ heq ↦ ?_
      ext
      exact sub_left_inj.mp (congrArg (fun u ↦ u.1.1) heq)
    · rw [not_nonempty_iff] at hne
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  have hD_sq_le : (Nat.card D) ^ 2 ≤ K * Nat.card {p : R × R // p.1 * p.2 = 0} := by
    let eSig : (D × D) ≃ Σ z : ↥(ringSquareSet (D : Set R)), {p : D × D // φ p = z} :=
      { toFun := fun p ↦ ⟨φ p, ⟨p, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
    have htotal : Nat.card (D × D) =
        ∑ z : ↥(ringSquareSet (D : Set R)), Nat.card {p : D × D // φ p = z} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eSig, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
    have hsum_le :
        ∑ z : ↥(ringSquareSet (D : Set R)), Nat.card {p : D × D // φ p = z} ≤
          K * Nat.card {p : D × D // p.1.1 * p.2.1 = 0} := by
      calc
        ∑ z : ↥(ringSquareSet (D : Set R)), Nat.card {p : D × D // φ p = z} ≤
            ∑ _z : ↥(ringSquareSet (D : Set R)), Nat.card {p : D × D // p.1.1 * p.2.1 = 0} :=
          Finset.sum_le_sum fun z _ ↦ hfiber_le z
        _ = Nat.card ↥(ringSquareSet (D : Set R)) *
              Nat.card {p : D × D // p.1.1 * p.2.1 = 0} := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
        _ ≤ K * Nat.card {p : D × D // p.1.1 * p.2.1 = 0} := Nat.mul_le_mul_right _ hsq
    let ι : {p : D × D // p.1.1 * p.2.1 = 0} → {p : R × R // p.1 * p.2 = 0} := fun p ↦
      ⟨(p.1.1.1, p.1.2.1), p.2⟩
    have hinj_ι : Function.Injective ι := fun p₁ p₂ heq ↦ by
      have h1 : p₁.1.1.1 = p₂.1.1.1 := congrArg (fun u ↦ u.1.1) heq
      have h2 : p₁.1.2.1 = p₂.1.2.1 := congrArg (fun u ↦ u.1.2) heq
      ext <;> assumption
    calc
      (Nat.card D) ^ 2 = Nat.card (D × D) := by rw [Nat.card_prod, sq]
      _ ≤ K * Nat.card {p : D × D // p.1.1 * p.2.1 = 0} := htotal ▸ hsum_le
      _ ≤ K * Nat.card {p : R × R // p.1 * p.2 = 0} :=
        Nat.mul_le_mul_left K (Nat.card_le_card_of_injective ι hinj_ι)
  have hR_le : Nat.card R ≤ M * Nat.card D := by
    have hlag : Nat.card D * (twoSidedAddSubgroup D).index = Nat.card R :=
      AddSubgroup.card_mul_index (twoSidedAddSubgroup D)
    calc
      Nat.card R = (twoSidedAddSubgroup D).index * Nat.card D := by linarith
      _ ≤ M * Nat.card D := Nat.mul_le_mul_right _ hidx
  have hR_sq_le :
      (Nat.card R) ^ 2 ≤ M ^ 2 * K * Nat.card {p : R × R // p.1 * p.2 = 0} := by
    calc
      (Nat.card R) ^ 2 ≤ (M * Nat.card D) ^ 2 := Nat.pow_le_pow_left hR_le 2
      _ = M ^ 2 * (Nat.card D) ^ 2 := by ring
      _ ≤ M ^ 2 * (K * Nat.card {p : R × R // p.1 * p.2 = 0}) :=
        Nat.mul_le_mul_left (M ^ 2) hD_sq_le
      _ = M ^ 2 * K * Nat.card {p : R × R // p.1 * p.2 = 0} := by ring
  rw [Ring.zeroProb_def]
  have hR_pos : (0 : ℚ) < (Nat.card R : ℚ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card R)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq :
      (Nat.card R : ℚ) ^ 2 ≤
        ((M : ℚ) ^ 2 * (K : ℚ)) * (Nat.card {p : R × R // p.1 * p.2 = 0} : ℚ) := by
    exact_mod_cast hR_sq_le
  linarith

/-- Strict positivity corollary of `ring_zeroProb_ge_of_twoSidedIdeal_index_and_square_le`. -/
theorem ring_zeroProb_pos_of_twoSidedIdeal_index_and_square_le
    {R : Type*} [NonUnitalRing R] [Finite R] (D : TwoSidedIdeal R) {M K : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hidx : (twoSidedAddSubgroup D).index ≤ M)
    (hsq : Nat.card ↥(ringSquareSet (D : Set R)) ≤ K) :
    0 < Ring.zeroProb R :=
  lt_of_lt_of_le (by positivity)
    (ring_zeroProb_ge_of_twoSidedIdeal_index_and_square_le D hM hK hidx hsq)

/-- Concrete witness on `ZMod 4`: the ideal `2ℤ / 4ℤ` has index `2`, product-square `{0}` of
cardinality `1`, and `Ring.zeroProb (ZMod 4) = 1 / 2 ≥ 1 / (2 ^ 2 * 1)`. -/
theorem zmod_four_zeroProb_witness :
    ∃ D : TwoSidedIdeal (ZMod 4),
      (twoSidedAddSubgroup D).index = 2 ∧
      Nat.card ↥(ringSquareSet (D : Set (ZMod 4))) = 1 ∧
      (1 : ℚ) / (2 ^ 2 * 1) ≤ Ring.zeroProb (ZMod 4) := by
  let S : Set (ZMod 4) := {x | x = 0 ∨ x = 2}
  have hadd : ∀ {x y : ZMod 4}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  have hneg : ∀ {x : ZMod 4}, x ∈ S → -x ∈ S := by rintro x (rfl | rfl) <;> decide
  have hmulL : ∀ {x y : ZMod 4}, y ∈ S → x * y ∈ S := by
    rintro x y (rfl | rfl) <;> fin_cases x <;> decide
  have hmulR : ∀ {x y : ZMod 4}, x ∈ S → x * y ∈ S := by
    rintro x y (rfl | rfl) <;> fin_cases y <;> decide
  let D : TwoSidedIdeal (ZMod 4) := TwoSidedIdeal.mk' S (Or.inl rfl) hadd hneg hmulL hmulR
  have hD_mem : ∀ x : ZMod 4, x ∈ D ↔ x = 0 ∨ x = 2 :=
    TwoSidedIdeal.mem_mk' S (Or.inl rfl) hadd hneg hmulL hmulR
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hD_card : Nat.card ↥(twoSidedAddSubgroup D) = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨⟨0, (hD_mem 0).mpr (Or.inl rfl)⟩,
      ⟨2, (hD_mem 2).mpr (Or.inr rfl)⟩, fun h ↦ h02 (congrArg Subtype.val h), ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (hD_mem x).mp hx with rfl | rfl <;> simp
  have hD_idx : (twoSidedAddSubgroup D).index = 2 := by
    have hlag := AddSubgroup.index_mul_card (twoSidedAddSubgroup D)
    have hR : Nat.card (ZMod 4) = 4 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hD_card, hR] at hlag
    omega
  have hsq_eq : ringSquareSet (D : Set (ZMod 4)) = {0} := by
    ext z
    simp only [mem_ringSquareSet_iff, SetLike.mem_coe, hD_mem, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> decide
    · rintro rfl; exact ⟨0, Or.inl rfl, 0, Or.inl rfl, zero_mul 0⟩
  refine ⟨D, hD_idx, by rw [hsq_eq, Nat.card_unique], by rw [ZMod.zeroProb_four]; norm_num⟩

/-- Concrete witness on the non-commutative zero ring `Matrix.strictlyUpperTriangular2ZMod2`:
the top two-sided ideal `⊤` has index `1`, product-square `{0}` of cardinality `1`, and
`Ring.zeroProb = 1`. -/
theorem strictlyUpperTriangular2ZMod2_zeroProb_witness :
    ∃ D : TwoSidedIdeal Matrix.strictlyUpperTriangular2ZMod2,
      (twoSidedAddSubgroup D).index = 1 ∧
      Nat.card ↥(ringSquareSet (D : Set Matrix.strictlyUpperTriangular2ZMod2)) = 1 ∧
      Ring.zeroProb Matrix.strictlyUpperTriangular2ZMod2 = 1 := by
  let D : TwoSidedIdeal Matrix.strictlyUpperTriangular2ZMod2 := ⊤
  have htop : twoSidedAddSubgroup D = ⊤ := by
    ext x; change x ∈ (⊤ : TwoSidedIdeal Matrix.strictlyUpperTriangular2ZMod2) ↔ True; simp
  have hsq_eq : ringSquareSet (D : Set Matrix.strictlyUpperTriangular2ZMod2) = {0} := by
    ext z
    simp only [mem_ringSquareSet_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d₁, -, d₂, -, rfl⟩; exact Ring.IsZeroRing.mul_eq_zero d₁ d₂
    · rintro rfl; exact ⟨0, trivial, 0, trivial, zero_mul 0⟩
  refine ⟨D, by rw [htop, AddSubgroup.index_top], by rw [hsq_eq, Nat.card_unique],
    Matrix.zeroProb_strictlyUpperTriangular2ZMod2⟩

/-- Concrete witness on the non-commutative unital ring `Matrix (Fin 2) (Fin 2) (ZMod 2)`:
the zero two-sided ideal `⊥` has index `16`, product-square `{0}` of cardinality `1`, and
`1 / (16 ^ 2 * 1) ≤ Ring.zeroProb (Matrix (Fin 2) (Fin 2) (ZMod 2))`. -/
theorem mat2_zmod2_zeroProb_witness :
    ∃ D : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (twoSidedAddSubgroup D).index = 16 ∧
      Nat.card ↥(ringSquareSet (D : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))) = 1 ∧
      (1 : ℚ) / (16 ^ 2 * 1) ≤ Ring.zeroProb (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  let D : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⊥
  have hbot : twoSidedAddSubgroup D = ⊥ := by
    ext x; change x ∈ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2))) ↔ x = 0; simp
  have hidx : (twoSidedAddSubgroup D).index = 16 := by
    rw [hbot, AddSubgroup.index_bot, Nat.card_eq_fintype_card]
    change Fintype.card (Fin 2 → Fin 2 → ZMod 2) = 16
    simp [ZMod.card]
  have hsq_eq : ringSquareSet (D : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = {0} := by
    ext z
    simp only [mem_ringSquareSet_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d₁, hd₁, _, _, rfl⟩
      rw [(show d₁ = 0 by simpa [D] using hd₁), zero_mul]
    · rintro rfl; exact ⟨0, rfl, 0, rfl, zero_mul 0⟩
  have hsq_card : Nat.card ↥(ringSquareSet (D : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))) = 1 := by
    rw [hsq_eq, Nat.card_unique]
  exact ⟨D, hidx, hsq_card,
    ring_zeroProb_ge_of_twoSidedIdeal_index_and_square_le D (by norm_num) (by norm_num)
      hidx.le hsq_card.le⟩

end ConverseAndWitnesses

end Papers.arxiv_2307_12633
