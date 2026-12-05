module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Disjoint
public import Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Stagewise $\mathbb{Q}^3$ Lower Bound with Fixed Subgroup Generators

Uniform $\mathbf{0}'$ lower bound for Walker's Cancellation Theorem even when both the rank $r$ and
explicit finite generating tuples $a_1, \dots, a_n$ and $b_1, \dots, b_n$ of the isomorphic
finitely generated summands $A$ and $B$ are supplied as inputs, formalizing Section 3 of Layth
Al-Hellawi, Rachael Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's
Cancellation Theorem"* (`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.uniform_walker_cancellation_lower_bound_with_generators_pfun`:
  partial-operator $\mathbf{0}'$ lower bound when rank and equal-length generator lists of $A$ and
  $B$ are given.
- `Papers.arxiv_2309_01844.uniform_walker_cancellation_lower_bound_with_generators`:
  total-function $\mathbf{0}'$ lower bound when rank and equal-length generator lists of $A$ and
  $B$ are given.

## Source correspondence

- Theorem 3.2 and its stagewise $\mathbb{Q}^3$ proof:
  `Draft2.tex`, lines 476–567 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Non-multiples of $5$, cumulative products, and $\mathbb{Q}$-denominator lemmas -/

private def nonFiveSeq (i : ℕ) : ℕ := 5 * (i / 4) + (i % 4 + 1)

private theorem nonFiveSeq_pos (i : ℕ) : 0 < nonFiveSeq i := by unfold nonFiveSeq; omega

private theorem not_five_dvd_nonFiveSeq (i : ℕ) : ¬ (5 ∣ nonFiveSeq i) := by
  unfold nonFiveSeq; omega

private theorem exists_nonFiveSeq_eq {m : ℕ} (hm5 : ¬ (5 ∣ m)) : ∃ i : ℕ, nonFiveSeq i = m :=
  ⟨4 * (m / 5) + (m % 5 - 1), by unfold nonFiveSeq; omega⟩

private theorem primrec_nonFiveSeq : Primrec nonFiveSeq :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.nat_div.comp Primrec.id (Primrec.const 4)))
    (Primrec.succ.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4)))

private def nonFiveProd (s : ℕ) : ℕ := ∏ i ∈ Finset.range s, nonFiveSeq i

private theorem primrec_nonFiveProd : Primrec nonFiveProd :=
  Primrec.finset_prod_range Primrec.id (primrec_nonFiveSeq.comp Primrec.snd)

private theorem nonFiveProd_pos (s : ℕ) : 0 < nonFiveProd s :=
  Finset.prod_pos fun i _ ↦ nonFiveSeq_pos i

private theorem not_five_dvd_nonFiveProd (s : ℕ) : ¬ (5 ∣ nonFiveProd s) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [nonFiveProd, Finset.prod_range_succ]
    exact fun h ↦ ((by decide : Nat.Prime 5).dvd_mul.mp h).elim ih (not_five_dvd_nonFiveSeq s)

private theorem nonFiveSeq_dvd_nonFiveProd {i s : ℕ} (hi : i < s) :
    nonFiveSeq i ∣ nonFiveProd s :=
  Finset.dvd_prod_of_mem nonFiveSeq (Finset.mem_range.mpr hi)

private theorem rat_num_eq {q : ℚ} (h : q.den = 1) : (q.num : ℚ) = q :=
  (Rat.den_eq_one_iff q).mp h

private theorem rat_den_eq_one_iff_exists_int (q : ℚ) : q.den = 1 ↔ ∃ z : ℤ, (z : ℚ) = q :=
  ⟨fun h ↦ ⟨q.num, rat_num_eq h⟩, fun ⟨z, hz⟩ ↦ hz ▸ Rat.den_intCast z⟩

private theorem rat_den_one_add {p q : ℚ} (hp : p.den = 1) (hq : q.den = 1) :
    (p + q).den = 1 := by
  obtain ⟨z₁, rfl⟩ := (rat_den_eq_one_iff_exists_int p).mp hp
  obtain ⟨z₂, rfl⟩ := (rat_den_eq_one_iff_exists_int q).mp hq
  exact (rat_den_eq_one_iff_exists_int _).mpr ⟨z₁ + z₂, by push_cast; rfl⟩

private theorem rat_den_one_neg {p : ℚ} (hp : p.den = 1) : (-p).den = 1 := by
  obtain ⟨z, rfl⟩ := (rat_den_eq_one_iff_exists_int p).mp hp
  exact (rat_den_eq_one_iff_exists_int _).mpr ⟨-z, by push_cast; rfl⟩

private theorem rat_den_one_sub {p q : ℚ} (hp : p.den = 1) (hq : q.den = 1) :
    (p - q).den = 1 :=
  sub_eq_add_neg p q ▸ rat_den_one_add hp (rat_den_one_neg hq)

private theorem rat_den_one_nat_mul (k : ℕ) {p : ℚ} (hp : p.den = 1) : ((k : ℚ) * p).den = 1 := by
  obtain ⟨z, rfl⟩ := (rat_den_eq_one_iff_exists_int p).mp hp
  exact (rat_den_eq_one_iff_exists_int _).mpr ⟨(k : ℤ) * z, by push_cast; rfl⟩

private theorem rat_nat_mul_den_eq_one_iff (N : ℕ) (q : ℚ) :
    ((N : ℚ) * q).den = 1 ↔ q.den ∣ N := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (rat_den_eq_one_iff_exists_int _).mp h
    have hmul : ((z * (q.den : ℤ) : ℤ) : ℚ) = (((N : ℤ) * q.num : ℤ) : ℚ) := by
      push_cast; rw [hz, mul_assoc, Rat.mul_den_eq_num]
    have hdvdZ : (q.den : ℤ) ∣ (N : ℤ) * q.num := ⟨z, by linarith [Int.cast_injective hmul]⟩
    have hdvdN : q.den ∣ q.num.natAbs * N := by
      rw [mul_comm]; simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN
  · rintro ⟨k, rfl⟩
    refine (rat_den_eq_one_iff_exists_int _).mpr ⟨(k : ℤ) * q.num, ?_⟩
    calc
      (((k : ℤ) * q.num : ℤ) : ℚ) = (k : ℚ) * (q * (q.den : ℚ)) := by
        rw [Rat.mul_den_eq_num]; push_cast; ring
      _ = ((q.den * k : ℕ) : ℚ) * q := by push_cast; ring

/-! ### Stagewise enumeration of $\emptyset'$ and $\mathbb{Q}^3$ lattice `genLattice` -/

private def emptyAnswers : ℕ → Option ℕ := fun _ ↦ some 0

private def inJumpStage (u s : ℕ) : Prop :=
  (TauCeti.Oracle.Single.Code.evaln emptyAnswers s
    (ofNat TauCeti.Oracle.Single.Code u) u).isSome = true

private instance instDecidableRelInJumpStage : DecidableRel inJumpStage :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private theorem not_inJumpStage_zero (u : ℕ) : ¬ inJumpStage u 0 := by
  simp [inJumpStage, TauCeti.Oracle.Single.Code.evaln_zero]

private theorem inJumpStage_mono {u s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (hu : inJumpStage u s₁) :
    inJumpStage u s₂ := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hu
  exact Option.isSome_iff_exists.mpr ⟨d, TauCeti.Oracle.Single.Code.evaln_mono h hd⟩

private theorem exists_inJumpStage_iff (u : ℕ) :
    (∃ s, inJumpStage u s) ↔ u ∈ (∅ : Set ℕ).jump := by
  have hσ : ∀ z y, emptyAnswers z = some y ↔ y ∈ (∅ : Set ℕ).oracle z := fun z y ↦ by
    simp [emptyAnswers, Set.oracle_apply, eq_comm]
  rw [Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d.output, (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mpr ⟨s, d, hd, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, d, hd, _⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mp hy
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩

private theorem primrecRel_inJumpStage : PrimrecRel inJumpStage := by
  have hev := TauCeti.Oracle.Single.Code.primrec_evaln
    (σ := fun (_ : Unit) ↦ emptyAnswers) (Primrec.const (some 0)).to₂
  have h1 : Primrec (fun p : ℕ × ℕ ↦ ((), p.2, ofNat TauCeti.Oracle.Single.Code p.1, p.1)) :=
    (Primrec.const ()).pair (Primrec.snd.pair
      (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp Primrec.fst).pair Primrec.fst))
  exact ((Primrec.option_isSome.comp (hev.comp h1)).of_eq fun p ↦ by
    cases h : (TauCeti.Oracle.Single.Code.evaln emptyAnswers p.2
      (ofNat TauCeti.Oracle.Single.Code p.1) p.1).isSome <;> simp [inJumpStage, h]).primrecPred

private def firstStage (u s : ℕ) : ℕ :=
  Nat.boundedMin (fun p : ℕ × ℕ ↦ p.2 + 1) (fun p y ↦ inJumpStage p.1 y) (u, s)

private theorem primrec₂_firstStage : Primrec₂ firstStage :=
  Primrec.nat_boundedMin (Primrec.succ.comp Primrec.snd)
    (primrecRel_inJumpStage.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private theorem firstStage_spec {u s : ℕ} (hu : inJumpStage u s) :
    inJumpStage u (firstStage u s) :=
  Nat.boundedMin_spec ⟨s, Nat.lt_succ_self s, hu⟩

private theorem firstStage_eq_of_inJumpStage {u s₁ s₂ : ℕ} (h₁ : inJumpStage u s₁)
    (h₂ : inJumpStage u s₂) : firstStage u s₁ = firstStage u s₂ :=
  le_antisymm (Nat.boundedMin_le_of_prop _ (firstStage_spec h₂))
    (Nat.boundedMin_le_of_prop _ (firstStage_spec h₁))

private theorem firstStage_transition {u s : ℕ} (hnot : ¬ inJumpStage u s)
    (hin : inJumpStage u (s + 1)) : firstStage u (s + 1) = s + 1 := by
  have hle : firstStage u (s + 1) ≤ s + 1 := Nat.boundedMin_le_of_prop _ hin
  by_contra hne
  exact hnot (inJumpStage_mono (by omega : firstStage u (s + 1) ≤ s) (firstStage_spec hin))

private def stageScale (u s : ℕ) : ℕ := 5 * nonFiveProd (firstStage u s - 1)

private theorem primrec₂_stageScale : Primrec₂ stageScale :=
  Primrec.nat_mul.comp (Primrec.const 5)
    (primrec_nonFiveProd.comp (Primrec.nat_sub.comp primrec₂_firstStage (Primrec.const 1)))

private def vecA : ℚ × ℚ × ℚ := (1, 0, 0)
private def vecB : ℚ × ℚ × ℚ := (2, 1, 2)
private def vecG1 : ℚ × ℚ × ℚ := (0, 1, 0)
private def vecG2 : ℚ × ℚ × ℚ := (0, 0, 1)
private def vecH1 : ℚ × ℚ × ℚ := (5, 2, 5)
private def hatG1 (n : ℕ) : ℚ × ℚ × ℚ := (0, 1 / 5, 1 / (5 * (n : ℚ)))
private def hatG2 (n : ℕ) : ℚ × ℚ × ℚ := (0, 0, 1 / (n : ℚ))
private def hatH1 (n : ℕ) : ℚ × ℚ × ℚ := (1, 2 / 5, (5 * (n : ℚ) + 2) / (5 * (n : ℚ)))
private def hatH2 (n : ℕ) : ℚ × ℚ × ℚ := (0, 0, 1 / (n : ℚ))

private def stageTransform (u s : ℕ) (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  if inJumpStage u s then (v.1, 5 * v.2.1, (stageScale u s : ℚ) * v.2.2 - v.2.1)
  else (v.1, v.2.1, (nonFiveProd s : ℚ) * v.2.2)

private def isIntQ3 (w : ℚ × ℚ × ℚ) : Prop := w.1.den = 1 ∧ w.2.1.den = 1 ∧ w.2.2.den = 1

private def inStageQ3 (u s : ℕ) (v : ℚ × ℚ × ℚ) : Prop := isIntQ3 (stageTransform u s v)

private theorem inStageQ3_zero_elem (u s : ℕ) : inStageQ3 u s (0, 0, 0) := by
  unfold inStageQ3 stageTransform isIntQ3; split_ifs <;> simp

private theorem inStageQ3_add {u s : ℕ} {v w : ℚ × ℚ × ℚ}
    (hv : inStageQ3 u s v) (hw : inStageQ3 u s w) : inStageQ3 u s (v + w) := by
  have htr : stageTransform u s (v + w) = stageTransform u s v + stageTransform u s w := by
    unfold stageTransform; split_ifs <;> (ext <;> simp <;> ring)
  unfold inStageQ3; rw [htr]
  exact ⟨rat_den_one_add hv.1 hw.1, rat_den_one_add hv.2.1 hw.2.1, rat_den_one_add hv.2.2 hw.2.2⟩

private theorem inStageQ3_neg {u s : ℕ} {v : ℚ × ℚ × ℚ}
    (hv : inStageQ3 u s v) : inStageQ3 u s (-v) := by
  have htr : stageTransform u s (-v) = -stageTransform u s v := by
    unfold stageTransform; split_ifs <;> (ext <;> simp); ring
  unfold inStageQ3; rw [htr]
  exact ⟨rat_den_one_neg hv.1, rat_den_one_neg hv.2.1, rat_den_one_neg hv.2.2⟩

private theorem inStageQ3_step {u s : ℕ} {v : ℚ × ℚ × ℚ}
    (hv : inStageQ3 u s v) : inStageQ3 u (s + 1) v := by
  unfold inStageQ3 stageTransform isIntQ3 at hv ⊢
  by_cases hj : inJumpStage u s
  · have hj' : inJumpStage u (s + 1) := inJumpStage_mono (Nat.le_succ s) hj
    have hsc : stageScale u (s + 1) = stageScale u s := by
      simp [stageScale, firstStage_eq_of_inJumpStage hj' hj]
    simp only [hj, ↓reduceIte] at hv; simpa [hj', hsc] using hv
  · simp only [hj, ↓reduceIte] at hv
    by_cases hj' : inJumpStage u (s + 1)
    · simp only [hj', ↓reduceIte]
      have hsc : stageScale u (s + 1) = 5 * nonFiveProd s := by
        simp [stageScale, firstStage_transition hj hj']
      have heq : (stageScale u (s + 1) : ℚ) * v.2.2 - v.2.1 =
          (5 : ℕ) * ((nonFiveProd s : ℚ) * v.2.2) - v.2.1 := by rw [hsc]; push_cast; ring
      exact ⟨hv.1, by simpa using rat_den_one_nat_mul 5 hv.2.1,
        heq ▸ rat_den_one_sub (rat_den_one_nat_mul 5 hv.2.2) hv.2.1⟩
    · simp only [hj', ↓reduceIte]
      have heq : (nonFiveProd (s + 1) : ℚ) * v.2.2 =
          (nonFiveSeq s : ℚ) * ((nonFiveProd s : ℚ) * v.2.2) := by
        rw [nonFiveProd, Finset.prod_range_succ, ← nonFiveProd]; push_cast; ring
      exact ⟨hv.1, hv.2.1, heq ▸ rat_den_one_nat_mul (nonFiveSeq s) hv.2.2⟩

private theorem inStageQ3_mono {u s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) {v : ℚ × ℚ × ℚ}
    (hv : inStageQ3 u s₁ v) : inStageQ3 u s₂ v := by
  induction s₂, hle using Nat.le_induction with
  | base => exact hv
  | succ _ _ ih => exact inStageQ3_step ih

private def genLattice (u : ℕ) : AddSubgroup (ℚ × ℚ × ℚ) where
  carrier := {v | ∃ s, inStageQ3 u s v}
  zero_mem' := ⟨0, inStageQ3_zero_elem u 0⟩
  add_mem' := fun ⟨s₁, hv⟩ ⟨s₂, hw⟩ ↦
    ⟨max s₁ s₂, inStageQ3_add (inStageQ3_mono (le_max_left s₁ s₂) hv)
      (inStageQ3_mono (le_max_right s₁ s₂) hw)⟩
  neg_mem' := fun ⟨s, hv⟩ ↦ ⟨s, inStageQ3_neg hv⟩

private theorem fst_den_eq_one_of_mem_genLattice {u : ℕ} {v : ℚ × ℚ × ℚ}
    (hv : v ∈ genLattice u) : v.1.den = 1 := by
  obtain ⟨s, hs⟩ := hv
  unfold inStageQ3 stageTransform isIntQ3 at hs; split_ifs at hs <;> exact hs.1

private theorem five_mul_snd_den_eq_one_of_mem_genLattice {u : ℕ} {v : ℚ × ℚ × ℚ}
    (hv : v ∈ genLattice u) : (5 * v.2.1).den = 1 := by
  obtain ⟨s, hs⟩ := hv; unfold inStageQ3 stageTransform isIntQ3 at hs
  split_ifs at hs
  · exact hs.2.1
  · simpa using rat_den_one_nat_mul 5 hs.2.1

/-! ### Computable boolean tests and course-of-values bijection $\nu_u : \mathbb{N} \simeq L_u$ -/

private def ratEqBool (p q : ℚ) : Bool := (p.num == q.num) && (p.den == q.den)

private theorem ratEqBool_eq_true_iff (p q : ℚ) : ratEqBool p q = true ↔ p = q := by
  simp only [ratEqBool, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ Rat.ext h1 h2, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩

private theorem computable₂_ratEqBool : Computable₂ ratEqBool :=
  (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (Computability.computable_rat_num.comp Computable.fst)
      (Computability.computable_rat_num.comp Computable.snd))
    (Primrec.eq.decide.to_comp.comp (Computability.computable_rat_den.comp Computable.fst)
      (Computability.computable_rat_den.comp Computable.snd))).to₂

attribute [local irreducible] ratEqBool

private def q3EqBool (v w : ℚ × ℚ × ℚ) : Bool :=
  ratEqBool v.1 w.1 && ratEqBool v.2.1 w.2.1 && ratEqBool v.2.2 w.2.2

private theorem q3EqBool_eq_true_iff (v w : ℚ × ℚ × ℚ) : q3EqBool v w = true ↔ v = w := by
  simp [q3EqBool, Bool.and_assoc, ratEqBool_eq_true_iff, Prod.ext_iff]

private theorem computable₂_q3EqBool : Computable₂ q3EqBool := by
  have h1 : Computable (fun p : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) ↦ ratEqBool p.1.1 p.2.1) :=
    computable₂_ratEqBool.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have h2 : Computable (fun p : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) ↦ ratEqBool p.1.2.1 p.2.2.1) :=
    computable₂_ratEqBool.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have h3 : Computable (fun p : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) ↦ ratEqBool p.1.2.2 p.2.2.2) :=
    computable₂_ratEqBool.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).to₂

attribute [local irreducible] q3EqBool

private def inStageQ3Bool (u s : ℕ) (v : ℚ × ℚ × ℚ) : Bool :=
  let w := stageTransform u s v
  (w.1.den == 1) && (w.2.1.den == 1) && (w.2.2.den == 1)

private theorem inStageQ3Bool_eq_true_iff (u s : ℕ) (v : ℚ × ℚ × ℚ) :
    inStageQ3Bool u s v = true ↔ inStageQ3 u s v := by
  simp [inStageQ3Bool, inStageQ3, isIntQ3, Bool.and_assoc]

private theorem computable_inStageQ3Bool :
    Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ inStageQ3Bool p.1.1 p.1.2 p.2) := by
  have hj : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ decide (inJumpStage p.1.1 p.1.2)) :=
    (primrecRel_inJumpStage.decide.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)).to_comp
  have hv1 : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ p.2.1) :=
    Computable.fst.comp Computable.snd
  have hv2 : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hv3 : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hsc : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ (stageScale p.1.1 p.1.2 : ℚ)) :=
    Computability.computable_rat_ofNat.comp (Primrec.comp primrec₂_stageScale Primrec.fst).to_comp
  have hpr : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ (nonFiveProd p.1.2 : ℚ)) :=
    Computability.computable_rat_ofNat.comp
      (primrec_nonFiveProd.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have htr : Computable (fun p : (ℕ × ℕ) × (ℚ × ℚ × ℚ) ↦ stageTransform p.1.1 p.1.2 p.2) :=
    (Computable.cond hj
      (hv1.pair ((Computability.computable_rat_mul.comp (Computable.const 5) hv2).pair
        (Computability.computable_rat_sub.comp (Computability.computable_rat_mul.comp hsc hv3)
          hv2)))
      (hv1.pair (hv2.pair (Computability.computable_rat_mul.comp hpr hv3)))).of_eq fun p ↦ by
      unfold stageTransform; by_cases h : inJumpStage p.1.1 p.1.2 <;> simp [h]
  have hd1 : ∀ f : (ℕ × ℕ) × (ℚ × ℚ × ℚ) → ℚ, Computable f →
      Computable (fun p ↦ (f p).den == 1) := fun _ hf ↦
    Primrec.beq.to_comp.comp (Computability.computable_rat_den.comp hf) (Computable.const 1)
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (hd1 _ (Computable.fst.comp htr))
      (hd1 _ (Computable.fst.comp (Computable.snd.comp htr))))
    (hd1 _ (Computable.snd.comp (Computable.snd.comp htr)))

attribute [local irreducible] inStageQ3Bool

private abbrev RawQ3 := (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)

private def enumQ3 (c : ℕ) : ℚ × ℚ × ℚ :=
  let t := ofNat RawQ3 c
  (Rat.divInt t.1.1 t.1.2, Rat.divInt t.2.1.1 t.2.1.2, Rat.divInt t.2.2.1 t.2.2.2)

private theorem computable_enumQ3 : Computable enumQ3 := by
  have ht : Primrec (ofNat RawQ3) := Primrec.ofNat RawQ3
  have hd : ∀ f : ℕ → ℤ × ℕ, Primrec f → Computable (fun c ↦ Rat.divInt (f c).1 (f c).2) :=
    fun _ hf ↦ Computability.computable_divInt.comp (Primrec.fst.comp hf).to_comp
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp hf)).to_comp
  exact (hd _ (Primrec.fst.comp ht)).pair
    ((hd _ (Primrec.fst.comp (Primrec.snd.comp ht))).pair
      (hd _ (Primrec.snd.comp (Primrec.snd.comp ht))))

private def codeQ3 (v : ℚ × ℚ × ℚ) : ℕ :=
  @Encodable.encode RawQ3 Denumerable.toEncodable
    ((v.1.num, v.1.den), (v.2.1.num, v.2.1.den), (v.2.2.num, v.2.2.den))

private theorem enumQ3_codeQ3 (v : ℚ × ℚ × ℚ) : enumQ3 (codeQ3 v) = v := by
  rw [enumQ3, codeQ3, Denumerable.ofNat_encode]
  exact Prod.ext (Rat.num_divInt_den v.1)
    (Prod.ext (Rat.num_divInt_den v.2.1) (Rat.num_divInt_den v.2.2))

attribute [local irreducible] enumQ3 codeQ3

private theorem exists_computable_min_bool {α : Type*} [Primcodable α] {b : α × ℕ → Bool}
    (hb : Computable b) (hex : ∀ a, ∃ n, b (a, n) = true) :
    ∃ f : α → ℕ, Computable f ∧ (∀ a, b (a, f a) = true) ∧ ∀ a m, m < f a → b (a, m) ≠ true := by
  have hpart : Partrec (fun a : α ↦ Nat.rfind fun n ↦ Part.some (b (a, n))) :=
    Partrec.rfind (Computable.partrec hb)
  have hdom : ∀ a : α, (Nat.rfind fun n ↦ Part.some (b (a, n))).Dom := fun a ↦
    let ⟨n, hn⟩ := hex a
    Nat.rfind_dom.mpr ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ ↦ trivial⟩
  let f : α → ℕ := fun a ↦ (Nat.rfind fun n ↦ Part.some (b (a, n))).get (hdom a)
  refine ⟨f, hpart.of_eq fun a ↦ Part.eq_some_iff.mpr (Part.get_mem (hdom a)),
    fun a ↦ (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hdom a)))).symm,
    fun a m hm ↦ ?_⟩
  rw [(Part.mem_some_iff.mp (Nat.rfind_min (Part.get_mem (hdom a)) hm)).symm]; decide

private def initVecs : List (ℚ × ℚ × ℚ) := [(0, 0, 0), vecA, vecB, vecG1, vecG2, vecH1]

private theorem nodup_initVecs : initVecs.Nodup := by
  simp [initVecs, vecA, vecB, vecG1, vecG2, vecH1]

private theorem mem_initVecs_inStageQ3 (u : ℕ) : ∀ v ∈ initVecs, inStageQ3 u 0 v := by
  intro v hv
  simp only [initVecs, vecA, vecB, vecG1, vecG2, vecH1, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  have h0 : nonFiveProd 0 = 1 := Finset.prod_range_zero nonFiveSeq
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inStageQ3, stageTransform, isIntQ3, not_inJumpStage_zero, h0]

private def initCodes : List ℕ := initVecs.map codeQ3

private theorem map_enumQ3_initCodes : initCodes.map enumQ3 = initVecs := by
  simp [initCodes, List.map_map, Function.comp_def, enumQ3_codeQ3]

attribute [local irreducible] initCodes

private def codeEqBool (c₁ c₂ : ℕ) : Bool := q3EqBool (enumQ3 c₁) (enumQ3 c₂)

private theorem computable₂_codeEqBool : Computable₂ codeEqBool :=
  (computable₂_q3EqBool.comp (computable_enumQ3.comp Computable.fst)
    (computable_enumQ3.comp Computable.snd)).to₂

private def memCodeBool (c : ℕ) (L : List ℕ) : Bool :=
  L.foldr (fun d acc ↦ codeEqBool c d || acc) false

private theorem memCodeBool_eq_true_iff (c : ℕ) (L : List ℕ) :
    memCodeBool c L = true ↔ enumQ3 c ∈ L.map enumQ3 := by
  induction L with
  | nil => simp [memCodeBool]
  | cons d L ih =>
    change (codeEqBool c d || memCodeBool c L) = true ↔ enumQ3 c ∈ enumQ3 d :: L.map enumQ3
    simp only [Bool.or_eq_true, codeEqBool, q3EqBool_eq_true_iff, ih, List.mem_cons]

private theorem computable₂_memCodeBool : Computable₂ memCodeBool := by
  have hfold : Computable (fun L : List (ℕ × ℕ) ↦
      L.foldr (fun cd acc ↦ codeEqBool cd.1 cd.2 || acc) false) :=
    Computable.list_foldr (Primrec.or.to_comp.comp
      (computable₂_codeEqBool.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)) Computable.snd).to₂ false
  have hmap : Computable (fun p : ℕ × List ℕ ↦ p.2.map fun d ↦ (p.1, d)) :=
    Computable.list_map Computable.snd
      ((Computable.fst.comp Computable.fst).pair Computable.snd).to₂
  have hmem : Computable (fun p : ℕ × List ℕ ↦ memCodeBool p.1 p.2) := by
    refine (hfold.comp hmap).of_eq fun p ↦ ?_
    rcases p with ⟨c, L⟩
    induction L with
    | nil => rfl
    | cons d L ih => exact congrArg (codeEqBool c d || ·) ih
  exact hmem.to₂

attribute [local irreducible] codeEqBool memCodeBool

private def stepValidBool (q : (ℕ × ℕ × List ℕ) × ℕ) : Bool :=
  inStageQ3Bool q.1.1 q.1.2.1 (enumQ3 q.2) && !(memCodeBool q.2 q.1.2.2)

private theorem stepValidBool_eq_true_iff (p : ℕ × ℕ × List ℕ) (c : ℕ) :
    stepValidBool (p, c) = true ↔
      inStageQ3 p.1 p.2.1 (enumQ3 c) ∧ enumQ3 c ∉ p.2.2.map enumQ3 := by
  simp [stepValidBool, inStageQ3Bool_eq_true_iff, ← memCodeBool_eq_true_iff]

private theorem exists_stepValidBool (p : ℕ × ℕ × List ℕ) :
    ∃ c : ℕ, stepValidBool (p, c) = true := by
  let M := p.2.2.map enumQ3
  let S : Finset (ℚ × ℚ × ℚ) := (Finset.range (M.length + 1)).image fun k : ℕ ↦ ((k : ℚ), 0, 0)
  have hinj : Function.Injective (fun k : ℕ ↦ ((k : ℚ), (0 : ℚ), (0 : ℚ))) :=
    fun _ _ h ↦ Nat.cast_injective (congrArg Prod.fst h)
  have hlt : M.toFinset.card < S.card :=
    (List.toFinset_card_le M).trans_lt (by simp [S, Finset.card_image_of_injective _ hinj])
  obtain ⟨v, hvS, hvNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvS
  have h0 : nonFiveProd 0 = 1 := Finset.prod_range_zero nonFiveSeq
  have hv0 : inStageQ3 p.1 0 ((k : ℚ), 0, 0) := by
    simp [inStageQ3, stageTransform, isIntQ3, not_inJumpStage_zero, h0, Rat.den_natCast]
  refine ⟨codeQ3 ((k : ℚ), 0, 0), (stepValidBool_eq_true_iff _ _).mpr ?_⟩
  rw [enumQ3_codeQ3]
  exact ⟨inStageQ3_mono (Nat.zero_le _) hv0, fun hm ↦ hvNot (List.mem_toFinset.mpr hm)⟩

private theorem computable_stepValidBool : Computable stepValidBool := by
  have hev : Computable (fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ enumQ3 q.2) :=
    computable_enumQ3.comp Computable.snd
  have h1 : Computable (fun q : (ℕ × ℕ × List ℕ) × ℕ ↦
      inStageQ3Bool q.1.1 q.1.2.1 (enumQ3 q.2)) :=
    (computable_inStageQ3Bool.comp
      (((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair hev)).of_eq
      fun _ ↦ rfl
  have h2 : Computable (fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ !(memCodeBool q.2 q.1.2.2)) :=
    (Primrec.not.to_comp.comp
      (computable₂_memCodeBool.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))).of_eq
      fun _ ↦ rfl
  exact (Primrec.and.to_comp.comp h1 h2).of_eq fun _ ↦ rfl

attribute [local irreducible] stepValidBool

private noncomputable def nextStepCode : ℕ × ℕ × List ℕ → ℕ :=
  (exists_computable_min_bool computable_stepValidBool exists_stepValidBool).choose

private theorem computable_nextStepCode : Computable nextStepCode :=
  (exists_computable_min_bool computable_stepValidBool exists_stepValidBool).choose_spec.1

private theorem nextStepCode_spec (p : ℕ × ℕ × List ℕ) :
    inStageQ3 p.1 p.2.1 (enumQ3 (nextStepCode p)) ∧
      enumQ3 (nextStepCode p) ∉ p.2.2.map enumQ3 :=
  (stepValidBool_eq_true_iff _ _).mp
    ((exists_computable_min_bool computable_stepValidBool exists_stepValidBool).choose_spec.2.1 p)

private theorem nextStepCode_min {p : ℕ × ℕ × List ℕ} {c : ℕ} (hc : c < nextStepCode p) :
    ¬ (inStageQ3 p.1 p.2.1 (enumQ3 c) ∧ enumQ3 c ∉ p.2.2.map enumQ3) := fun h ↦
  (exists_computable_min_bool computable_stepValidBool exists_stepValidBool).choose_spec.2.2
    p c hc ((stepValidBool_eq_true_iff _ _).mpr h)

private noncomputable def nuCodes (u m : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ ↦ List ℕ) initCodes (fun k L ↦ L ++ [nextStepCode (u, k, L)]) m

private theorem computable_nuCodes : Computable (fun p : ℕ × ℕ ↦ nuCodes p.1 p.2) := by
  have harg : Computable (fun q : (ℕ × ℕ) × (ℕ × List ℕ) ↦ (q.1.1, q.2.1, q.2.2)) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd))
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (kl : ℕ × List ℕ) ↦
      kl.2 ++ [nextStepCode (p.1, kl.1, kl.2)]) :=
    ((Primrec.list_append (α := ℕ)).to_comp.comp (Computable.snd.comp Computable.snd)
      ((Primrec.list_cons (α := ℕ)).to_comp.comp (computable_nextStepCode.comp harg)
        (Computable.const ([] : List ℕ)))).to₂
  exact (Computable.nat_rec Computable.snd (Computable.const initCodes) hstep).of_eq
    fun ⟨_, m⟩ ↦ by induction m <;> rfl

private noncomputable def nuPrefix (u m : ℕ) : List (ℚ × ℚ × ℚ) := (nuCodes u m).map enumQ3

private theorem nuPrefix_zero (u : ℕ) : nuPrefix u 0 = initVecs := map_enumQ3_initCodes

private theorem nuPrefix_succ (u m : ℕ) :
    nuPrefix u (m + 1) = nuPrefix u m ++ [enumQ3 (nextStepCode (u, m, nuCodes u m))] := by
  simp [nuPrefix, nuCodes]

attribute [local irreducible] nuCodes

private theorem length_nuPrefix (u m : ℕ) : (nuPrefix u m).length = 6 + m := by
  induction m with
  | zero => simp [nuPrefix_zero, initVecs]
  | succ m ih => simp only [nuPrefix_succ, List.length_append, List.length_singleton, ih]; omega

private theorem prefix_nuPrefix {u m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    nuPrefix u m₁ <+: nuPrefix u m₂ := by
  induction m₂, hle using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ _ _ ih => rw [nuPrefix_succ]; exact ih.trans (List.prefix_append _ _)

private theorem nodup_nuPrefix (u m : ℕ) : (nuPrefix u m).Nodup := by
  induction m with
  | zero => rw [nuPrefix_zero]; exact nodup_initVecs
  | succ m ih =>
    rw [nuPrefix_succ, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    subst hxy; rw [List.mem_singleton.mp hy] at hx
    exact (nextStepCode_spec (u, m, nuCodes u m)).2 hx

private theorem mem_nuPrefix_mem_genLattice (u m : ℕ) :
    ∀ v ∈ nuPrefix u m, v ∈ genLattice u := by
  induction m with
  | zero => rw [nuPrefix_zero]; exact fun v hv ↦ ⟨0, mem_initVecs_inStageQ3 u v hv⟩
  | succ m ih =>
    intro v hv
    rw [nuPrefix_succ] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ih v hv
    · rw [List.mem_singleton.mp hv]; exact ⟨m, (nextStepCode_spec (u, m, nuCodes u m)).1⟩

private theorem exists_mem_nuPrefix_of_mem_genLattice {u : ℕ} {v : ℚ × ℚ × ℚ}
    (hv : v ∈ genLattice u) : ∃ m : ℕ, v ∈ nuPrefix u m := by
  obtain ⟨s₀, hs₀⟩ := hv
  by_contra hnotAll; push Not at hnotAll
  let c₀ : ℕ := codeQ3 v
  have hc_le : ∀ i : Fin (c₀ + 2),
      nextStepCode (u, s₀ + i.1, nuCodes u (s₀ + i.1)) ≤ c₀ := fun i ↦ by
    by_contra hgt
    exact nextStepCode_min (Nat.lt_of_not_ge hgt)
      (by rw [enumQ3_codeQ3]; exact ⟨inStageQ3_mono (Nat.le_add_right s₀ i.1) hs₀,
        hnotAll (s₀ + i.1)⟩)
  let f : Fin (c₀ + 2) → Fin (c₀ + 1) :=
    fun i ↦ ⟨nextStepCode (u, s₀ + i.1, nuCodes u (s₀ + i.1)), Nat.lt_succ_of_le (hc_le i)⟩
  have hlt_ne : ∀ {i j : Fin (c₀ + 2)}, i.1 < j.1 → f i ≠ f j := fun {i j} hij heq ↦ by
    have hm1 : enumQ3 (nextStepCode (u, s₀ + i.1, nuCodes u (s₀ + i.1))) ∈
        nuPrefix u (s₀ + i.1 + 1) := by simp [nuPrefix_succ]
    have hm2 := (prefix_nuPrefix (by omega : s₀ + i.1 + 1 ≤ s₀ + j.1)).subset hm1
    have hcode : nextStepCode (u, s₀ + i.1, nuCodes u (s₀ + i.1)) =
        nextStepCode (u, s₀ + j.1, nuCodes u (s₀ + j.1)) := congrArg Fin.val heq
    rw [hcode] at hm2
    exact (nextStepCode_spec (u, s₀ + j.1, nuCodes u (s₀ + j.1))).2 hm2
  have hinj : Function.Injective f := fun i j heq ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | hval | hgt
    · exact absurd heq (hlt_ne hlt)
    · exact Fin.ext hval
    · exact absurd heq.symm (hlt_ne hgt)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard; omega

private noncomputable def nuRaw (u k : ℕ) : ℚ × ℚ × ℚ :=
  enumQ3 (((nuCodes u k)[k]?).getD 0)

private theorem computable₂_nuRaw : Computable₂ nuRaw :=
  (computable_enumQ3.comp ((Primrec.option_getD (α := ℕ)).to_comp.comp
    ((Primrec.list_getElem? (α := ℕ)).to_comp.comp computable_nuCodes Computable.snd)
    (Computable.const 0))).to₂

private theorem getElem?_nuPrefix_eq_nuRaw {u m k : ℕ} (hk : k < 6 + m) :
    (nuPrefix u m)[k]? = some (nuRaw u k) := by
  have hlen_m : k < (nuPrefix u m).length := by rw [length_nuPrefix]; exact hk
  have hlen_k : k < (nuCodes u k).length := by
    have := length_nuPrefix u k; simp only [nuPrefix, List.length_map] at this; omega
  obtain ⟨t₁, ht₁⟩ := prefix_nuPrefix (u := u) (le_max_left m k)
  obtain ⟨t₂, ht₂⟩ := prefix_nuPrefix (u := u) (le_max_right m k)
  have h1 : (nuPrefix u (max m k))[k]? = (nuPrefix u m)[k]? := by
    rw [← ht₁, List.getElem?_append_left hlen_m]
  have h2 : (nuPrefix u (max m k))[k]? = (nuPrefix u k)[k]? := by
    rw [← ht₂, List.getElem?_append_left (by rw [length_nuPrefix]; omega)]
  rw [← h1, h2]
  simp [nuPrefix, nuRaw, List.getElem?_eq_getElem hlen_k]

attribute [local irreducible] nuRaw

private theorem nuRaw_init (u : ℕ) :
    nuRaw u 0 = (0, 0, 0) ∧ nuRaw u 1 = vecA ∧ nuRaw u 2 = vecB ∧
      nuRaw u 3 = vecG1 ∧ nuRaw u 4 = vecG2 ∧ nuRaw u 5 = vecH1 := by
  have h : ∀ k (hk : k < 6), nuRaw u k = initVecs[k]'hk := fun k hk ↦ by
    have hopt := getElem?_nuPrefix_eq_nuRaw (u := u) (m := 0) (k := k) (by omega)
    rw [nuPrefix_zero, List.getElem?_eq_getElem hk] at hopt
    exact (Option.some.inj hopt).symm
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)⟩

private theorem nuRaw_mem_genLattice (u k : ℕ) : nuRaw u k ∈ genLattice u :=
  mem_nuPrefix_mem_genLattice u k _ (List.mem_of_getElem?
    (getElem?_nuPrefix_eq_nuRaw (m := k) (by omega)))

private theorem nuRaw_injective (u : ℕ) : Function.Injective (nuRaw u) := fun i j hij ↦ by
  let m := max i j
  have hli : i < (nuPrefix u m).length := by rw [length_nuPrefix]; omega
  have hlj : j < (nuPrefix u m).length := by rw [length_nuPrefix]; omega
  have hi := (List.getElem?_eq_getElem hli).symm.trans (getElem?_nuPrefix_eq_nuRaw (by omega))
  have hj := (List.getElem?_eq_getElem hlj).symm.trans (getElem?_nuPrefix_eq_nuRaw (by omega))
  exact (nodup_nuPrefix u m).getElem_inj_iff.mp
    ((Option.some.inj hi).trans (hij.trans (Option.some.inj hj).symm))

private theorem exists_nuRaw_eq {u : ℕ} {v : ℚ × ℚ × ℚ} (hv : v ∈ genLattice u) :
    ∃ k : ℕ, nuRaw u k = v := by
  obtain ⟨m, hm⟩ := exists_mem_nuPrefix_of_mem_genLattice hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  have hopt := getElem?_nuPrefix_eq_nuRaw (u := u) (by rw [← length_nuPrefix u m]; exact hk)
  rw [List.getElem?_eq_getElem hk] at hopt
  exact ⟨k, (Option.some.inj hopt).symm⟩

private noncomputable def nuEquiv (u : ℕ) : ℕ ≃ genLattice u :=
  Equiv.ofBijective (fun k ↦ ⟨nuRaw u k, nuRaw_mem_genLattice u k⟩)
    ⟨fun _ _ h ↦ nuRaw_injective u (congrArg Subtype.val h),
      fun ⟨_, hv⟩ ↦ let ⟨k, hk⟩ := exists_nuRaw_eq hv; ⟨k, Subtype.ext hk⟩⟩

/-! ### Uniform subgroups $A_u, B_u, G_u, H_u$ and numbered indices -/

private def subA (u : ℕ) : AddSubgroup (genLattice u) where
  carrier := {x | x.1.2.1 = 0 ∧ x.1.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by change x.1.2.1 + y.1.2.1 = 0; linarith [hx.1, hy.1],
    by change x.1.2.2 + y.1.2.2 = 0; linarith [hx.2, hy.2]⟩
  neg_mem' {x} hx := ⟨by change -x.1.2.1 = 0; linarith [hx.1],
    by change -x.1.2.2 = 0; linarith [hx.2]⟩

private def subB (u : ℕ) : AddSubgroup (genLattice u) where
  carrier := {x | x.1.2.1.den = 1 ∧ x.1.1 = 2 * x.1.2.1 ∧ x.1.2.2 = 2 * x.1.2.1}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' {x y} hx hy := ⟨rat_den_one_add hx.1 hy.1,
    by change x.1.1 + y.1.1 = 2 * (x.1.2.1 + y.1.2.1); linarith [hx.2.1, hy.2.1],
    by change x.1.2.2 + y.1.2.2 = 2 * (x.1.2.1 + y.1.2.1); linarith [hx.2.2, hy.2.2]⟩
  neg_mem' {x} hx := ⟨rat_den_one_neg hx.1,
    by change -x.1.1 = 2 * (-x.1.2.1); linarith [hx.2.1],
    by change -x.1.2.2 = 2 * (-x.1.2.1); linarith [hx.2.2]⟩

private def subG (u : ℕ) : AddSubgroup (genLattice u) where
  carrier := {x | x.1.1 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    have h1 : x.1.1 = 0 := hx; have h2 : y.1.1 = 0 := hy
    change x.1.1 + y.1.1 = 0; linarith
  neg_mem' {x} hx := by have h1 : x.1.1 = 0 := hx; change -x.1.1 = 0; linarith

private def subH (u : ℕ) : AddSubgroup (genLattice u) where
  carrier := {x | 2 * x.1.1 = 5 * x.1.2.1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have h1 : 2 * x.1.1 = 5 * x.1.2.1 := hx; have h2 : 2 * y.1.1 = 5 * y.1.2.1 := hy
    change 2 * (x.1.1 + y.1.1) = 5 * (x.1.2.1 + y.1.2.1); linarith
  neg_mem' {x} hx := by
    have h1 : 2 * x.1.1 = 5 * x.1.2.1 := hx; change 2 * (-x.1.1) = 5 * (-x.1.2.1); linarith

private theorem exists_group_and_subgroups :
    ∃ (eIdx aIdx bIdx gIdx hIdx : ℕ → ℕ),
      Computable eIdx ∧ Computable aIdx ∧ Computable bIdx ∧ Computable gIdx ∧ Computable hIdx ∧
      ∃ (he : ∀ u, IsCompAbelianGroupIndex (eIdx u))
        (hdom : ∀ u, compSet (groupDomIdx (eIdx u)) = Set.univ)
        (eqv : ∀ u, CompGroup (he u) ≃+ genLattice u)
        (_ha : ∀ u, IsCompSubgroupIndex (he u) (aIdx u))
        (_hb : ∀ u, IsCompSubgroupIndex (he u) (bIdx u))
        (_hg : ∀ u, IsCompSubgroupIndex (he u) (gIdx u))
        (_hh : ∀ u, IsCompSubgroupIndex (he u) (hIdx u)),
        (∀ u (x : CompGroup (he u)), (eqv u x).1 = nuRaw u x.val) ∧
        (∀ u x, x ∈ compSet (aIdx u) ↔ eqv u ⟨x, by simp [hdom u]⟩ ∈ subA u) ∧
        (∀ u x, x ∈ compSet (bIdx u) ↔ eqv u ⟨x, by simp [hdom u]⟩ ∈ subB u) ∧
        (∀ u x, x ∈ compSet (gIdx u) ↔ eqv u ⟨x, by simp [hdom u]⟩ ∈ subG u) ∧
        (∀ u x, x ∈ compSet (hIdx u) ↔ eqv u ⟨x, by simp [hdom u]⟩ ∈ subH u) := by
  obtain ⟨addC, haddC, haddSpec, _⟩ := exists_computable_min_bool
    (b := fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦
      q3EqBool (nuRaw q.1.1 q.2) (nuRaw q.1.1 q.1.2.1 + nuRaw q.1.1 q.1.2.2))
    (computable₂_q3EqBool.comp
      (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.add
        (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
    (by
      rintro ⟨u, i, j⟩
      obtain ⟨k, hk⟩ := exists_nuRaw_eq
        ((genLattice u).add_mem (nuRaw_mem_genLattice u i) (nuRaw_mem_genLattice u j))
      exact ⟨k, (q3EqBool_eq_true_iff _ _).mpr hk⟩)
  obtain ⟨negC, hnegC, hnegSpec, _⟩ := exists_computable_min_bool
    (b := fun q : (ℕ × ℕ) × ℕ ↦ q3EqBool (nuRaw q.1.1 q.2) (-nuRaw q.1.1 q.1.2))
    (computable₂_q3EqBool.comp
      (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (computable_neg.comp (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))))
    (by
      rintro ⟨u, i⟩
      obtain ⟨k, hk⟩ := exists_nuRaw_eq ((genLattice u).neg_mem (nuRaw_mem_genLattice u i))
      exact ⟨k, (q3EqBool_eq_true_iff _ _).mpr hk⟩)
  obtain ⟨eIdx, heIdx, he, hdom, eqv, heqv⟩ := exists_groupIndex_of_computable_equiv nuEquiv
    (zeroCode := fun _ ↦ 0) (addCode := fun u ij ↦ addC (u, ij))
    (negCode := fun u i ↦ negC (u, i)) (Computable.const 0) haddC.to₂ hnegC.to₂
    (fun u ↦ Subtype.ext (nuRaw_init u).1)
    (fun u i j ↦ Subtype.ext ((q3EqBool_eq_true_iff _ _).mp (haddSpec (u, i, j))))
    (fun u i ↦ Subtype.ext ((q3EqBool_eq_true_iff _ _).mp (hnegSpec (u, i))))
  have hx_val : ∀ u (x : CompGroup (he u)), (eqv u x).1 = nuRaw u x.val :=
    fun u x ↦ congrArg Subtype.val (heqv u x)
  have hc1 : Computable (fun p : ℕ × ℕ ↦ (nuRaw p.1 p.2).1) := Computable.fst.comp computable₂_nuRaw
  have hc2 : Computable (fun p : ℕ × ℕ ↦ (nuRaw p.1 p.2).2.1) :=
    Computable.fst.comp (Computable.snd.comp computable₂_nuRaw)
  have hc3 : Computable (fun p : ℕ × ℕ ↦ (nuRaw p.1 p.2).2.2) :=
    Computable.snd.comp (Computable.snd.comp computable₂_nuRaw)
  have h2c2 := Computability.computable_rat_mul.comp (Computable.const 2) hc2
  have hSA : ComputablePred (fun p : ℕ × ℕ ↦ eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ subA p.1) :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ ratEqBool (nuRaw p.1 p.2).2.1 0 && ratEqBool (nuRaw p.1 p.2).2.2 0,
        Primrec.and.to_comp.comp (computable₂_ratEqBool.comp hc2 (Computable.const 0))
          (computable₂_ratEqBool.comp hc3 (Computable.const 0)),
        funext fun ⟨u, x⟩ ↦ propext (by simp [subA, hx_val, ratEqBool_eq_true_iff])⟩
  have hSB : ComputablePred (fun p : ℕ × ℕ ↦ eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ subB p.1) :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ ((nuRaw p.1 p.2).2.1.den == 1) &&
          ratEqBool (nuRaw p.1 p.2).1 (2 * (nuRaw p.1 p.2).2.1) &&
          ratEqBool (nuRaw p.1 p.2).2.2 (2 * (nuRaw p.1 p.2).2.1),
        Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp
            (Primrec.beq.to_comp.comp (Computability.computable_rat_den.comp hc2)
              (Computable.const 1))
            (computable₂_ratEqBool.comp hc1 h2c2))
          (computable₂_ratEqBool.comp hc3 h2c2),
        funext fun ⟨u, x⟩ ↦ propext
          (by simp [subB, hx_val, Bool.and_assoc, ratEqBool_eq_true_iff])⟩
  have hSG : ComputablePred (fun p : ℕ × ℕ ↦ eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ subG p.1) :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ ratEqBool (nuRaw p.1 p.2).1 0,
        computable₂_ratEqBool.comp hc1 (Computable.const 0),
        funext fun ⟨u, x⟩ ↦ propext (by simp [subG, hx_val, ratEqBool_eq_true_iff])⟩
  have hSH : ComputablePred (fun p : ℕ × ℕ ↦ eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ subH p.1) :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ ratEqBool (2 * (nuRaw p.1 p.2).1) (5 * (nuRaw p.1 p.2).2.1),
        computable₂_ratEqBool.comp
          (Computability.computable_rat_mul.comp (Computable.const 2) hc1)
          (Computability.computable_rat_mul.comp (Computable.const 5) hc2),
        funext fun ⟨u, x⟩ ↦ propext (by simp [subH, hx_val, ratEqBool_eq_true_iff])⟩
  obtain ⟨aIdx, haIdx, ha, haMem, _⟩ := exists_subgroupIndex_of_computablePred he hdom eqv subA hSA
  obtain ⟨bIdx, hbIdx, hb, hbMem, _⟩ := exists_subgroupIndex_of_computablePred he hdom eqv subB hSB
  obtain ⟨gIdx, hgIdx, hg, hgMem, _⟩ := exists_subgroupIndex_of_computablePred he hdom eqv subG hSG
  obtain ⟨hIdx, hhIdx, hh, hhMem, _⟩ := exists_subgroupIndex_of_computablePred he hdom eqv subH hSH
  exact ⟨eIdx, aIdx, bIdx, gIdx, hIdx, heIdx, haIdx, hbIdx, hgIdx, hhIdx,
    he, hdom, eqv, ha, hb, hg, hh, hx_val, haMem, hbMem, hgMem, hhMem⟩

private theorem cyclic_subgroup_props {e s : ℕ} {he : IsCompAbelianGroupIndex e}
    {hs : IsCompSubgroupIndex he s} (c : CompGroup he) (hc : c ∈ compSubgroup he hs)
    (coord : CompGroup he → ℤ) (hleft : ∀ k : ℤ, coord (k • c) = k)
    (hright : ∀ x ∈ compSubgroup he hs, x = coord x • c) :
    Nonempty (ℤ ≃+ compSubgroup he hs) ∧ AddGroup.FG (compSubgroup he hs) ∧
      Module.finrank ℤ (compSubgroup he hs) = 1 ∧ IsSubgroupGeneratorList he hs [c.val] := by
  let iso : ℤ ≃+ compSubgroup he hs :=
    { toFun := fun k ↦ k • ⟨c, hc⟩
      invFun := fun x ↦ coord x.1
      left_inv := fun k ↦ hleft k
      right_inv := fun x ↦ Subtype.ext (hright x.1 x.2).symm
      map_add' := fun k₁ k₂ ↦ by simp [add_zsmul] }
  have hgen : IsSubgroupGeneratorList he hs [c.val] := by
    rw [isSubgroupGeneratorList_def]
    refine ⟨fun d hd ↦ List.mem_singleton.mp hd ▸ (mem_compSubgroup_iff c).mp hc,
      le_antisymm ((AddSubgroup.closure_le _).mpr fun x hx ↦
        CompGroup.ext (List.mem_singleton.mp hx) ▸ hc) fun x hx ↦ ?_⟩
    rw [hright x hx]
    exact (AddSubgroup.closure _).zsmul_mem
      (AddSubgroup.subset_closure (List.mem_singleton_self c.val)) _
  exact ⟨⟨iso⟩, Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv iso.toIntLinearEquiv),
    iso.symm.toIntLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℤ), hgen⟩

private theorem subgroup_props_of_equiv {u e a b g h : ℕ}
    (he : IsCompAbelianGroupIndex e) (hdom : compSet (groupDomIdx e) = Set.univ)
    (eqv : CompGroup he ≃+ genLattice u)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hx_val : ∀ x : CompGroup he, (eqv x).1 = nuRaw u x.val)
    (haMem : ∀ x, x ∈ compSet a ↔ eqv ⟨x, by simp [hdom]⟩ ∈ subA u)
    (hbMem : ∀ x, x ∈ compSet b ↔ eqv ⟨x, by simp [hdom]⟩ ∈ subB u)
    (hgMem : ∀ x, x ∈ compSet g ↔ eqv ⟨x, by simp [hdom]⟩ ∈ subG u)
    (hhMem : ∀ x, x ∈ compSet h ↔ eqv ⟨x, by simp [hdom]⟩ ∈ subH u) :
    IsCompl (compSubgroup he ha) (compSubgroup he hg) ∧
      IsCompl (compSubgroup he hb) (compSubgroup he hh) ∧
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) ∧
      AddGroup.FG (compSubgroup he ha) ∧ AddGroup.FG (compSubgroup he hb) ∧
      Module.finrank ℤ (compSubgroup he ha) = 1 ∧ Module.finrank ℤ (compSubgroup he hb) = 1 ∧
      IsSubgroupGeneratorList he ha [1] ∧ IsSubgroupGeneratorList he hb [2] := by
  have hmA : ∀ x : CompGroup he, x ∈ compSubgroup he ha ↔ eqv x ∈ subA u :=
    fun x ↦ (mem_compSubgroup_iff x).trans (haMem x.val)
  have hmB : ∀ x : CompGroup he, x ∈ compSubgroup he hb ↔ eqv x ∈ subB u :=
    fun x ↦ (mem_compSubgroup_iff x).trans (hbMem x.val)
  have hmG : ∀ x : CompGroup he, x ∈ compSubgroup he hg ↔ eqv x ∈ subG u :=
    fun x ↦ (mem_compSubgroup_iff x).trans (hgMem x.val)
  have hmH : ∀ x : CompGroup he, x ∈ compSubgroup he hh ↔ eqv x ∈ subH u :=
    fun x ↦ (mem_compSubgroup_iff x).trans (hhMem x.val)
  let c1 : CompGroup he := ⟨1, by simp [hdom]⟩
  let c2 : CompGroup he := ⟨2, by simp [hdom]⟩
  have hc1_vec : (eqv c1).1 = vecA := (hx_val c1).trans (nuRaw_init u).2.1
  have hc2_vec : (eqv c2).1 = vecB := (hx_val c2).trans (nuRaw_init u).2.2.1
  have hc1_mem : c1 ∈ compSubgroup he ha := by rw [hmA]; simp [subA, hc1_vec, vecA]
  have hc2_mem : c2 ∈ compSubgroup he hb := by rw [hmB]; simp [subB, hc2_vec, vecB]
  obtain ⟨⟨isoA⟩, hfgA, hrA, hgenA⟩ := cyclic_subgroup_props c1 hc1_mem
    (fun x ↦ (eqv x).1.1.num)
    (fun k ↦ by
      have h : (eqv (k • c1)).1 = k • vecA := by rw [map_zsmul, AddSubgroup.coe_zsmul, hc1_vec]
      rw [h]; simp [vecA])
    (fun x hx ↦ by
      obtain ⟨h2, h3⟩ := (hmA x).mp hx
      apply eqv.injective; apply Subtype.ext
      have hnum := rat_num_eq (fst_den_eq_one_of_mem_genLattice (eqv x).2)
      rw [map_zsmul, AddSubgroup.coe_zsmul, hc1_vec]; ext <;> simp [vecA, h2, h3, hnum])
  obtain ⟨⟨isoB⟩, hfgB, hrB, hgenB⟩ := cyclic_subgroup_props c2 hc2_mem
    (fun x ↦ (eqv x).1.2.1.num)
    (fun k ↦ by
      have h : (eqv (k • c2)).1 = k • vecB := by rw [map_zsmul, AddSubgroup.coe_zsmul, hc2_vec]
      rw [h]; simp [vecB])
    (fun x hx ↦ by
      obtain ⟨hd, h1, h3⟩ := (hmB x).mp hx
      apply eqv.injective; apply Subtype.ext; have hnum := rat_num_eq hd
      rw [map_zsmul, AddSubgroup.coe_zsmul, hc2_vec]; ext <;> simp [vecB, h1, h3, hnum] <;> ring)
  have hcomplAG : IsCompl (compSubgroup he ha) (compSubgroup he hg) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext x; simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot, hmA, hmG, subA, subG,
        AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨h2, h3⟩, h1⟩ ↦ ?_, fun hx0 ↦ by subst hx0; simp⟩
      apply eqv.injective; rw [map_zero]; exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
    · ext x; simp only [AddSubgroup.mem_top, iff_true]
      let k : ℤ := (eqv x).1.1.num
      have hk := rat_num_eq (fst_den_eq_one_of_mem_genLattice (eqv x).2)
      have hg_rem : x - k • c1 ∈ compSubgroup he hg := by
        rw [hmG]; change (eqv (x - k • c1)).1.1 = 0
        rw [map_sub, map_zsmul, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, hc1_vec]
        simp [vecA, k, hk]
      simpa using AddSubgroup.add_mem_sup ((compSubgroup he ha).zsmul_mem hc1_mem k) hg_rem
  have hcomplBH : IsCompl (compSubgroup he hb) (compSubgroup he hh) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext x; simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot, hmB, hmH, subB, subH,
        AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨_, hb1, hb3⟩, hh12⟩ ↦ ?_, fun hx0 ↦ by subst hx0; simp⟩
      have hy0 : (eqv x).1.2.1 = 0 := by linarith
      apply eqv.injective; apply Subtype.ext; rw [map_zero, AddSubgroup.coe_zero]
      ext <;> simp [hb1, hb3, hy0]
    · ext x; simp only [AddSubgroup.mem_top, iff_true]
      have hden : (5 * (eqv x).1.2.1 - 2 * (eqv x).1.1).den = 1 :=
        rat_den_one_sub (five_mul_snd_den_eq_one_of_mem_genLattice (eqv x).2)
          (rat_den_one_nat_mul 2 (fst_den_eq_one_of_mem_genLattice (eqv x).2))
      let k : ℤ := (5 * (eqv x).1.2.1 - 2 * (eqv x).1.1).num
      have hk : (k : ℚ) = 5 * (eqv x).1.2.1 - 2 * (eqv x).1.1 := rat_num_eq hden
      have hh_rem : x - k • c2 ∈ compSubgroup he hh := by
        rw [hmH]; change 2 * (eqv (x - k • c2)).1.1 = 5 * (eqv (x - k • c2)).1.2.1
        rw [map_sub, map_zsmul, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, hc2_vec]
        change 2 * ((eqv x).1.1 - (k : ℚ) * 2) = 5 * ((eqv x).1.2.1 - (k : ℚ) * 1); linarith
      simpa using AddSubgroup.add_mem_sup ((compSubgroup he hb).zsmul_mem hc2_mem k) hh_rem
  exact ⟨hcomplAG, hcomplBH, ⟨isoA.symm.trans isoB⟩, hfgA, hfgB, hrA, hrB, hgenA, hgenB⟩

/-! ### Algebraic separation on $G_u \simeq^+ H_u$ -/

private def elemG1 (u : ℕ) : subG u :=
  ⟨⟨vecG1, ⟨0, mem_initVecs_inStageQ3 u vecG1 (by decide)⟩⟩, rfl⟩

private def elemG2 (u : ℕ) : subG u :=
  ⟨⟨vecG2, ⟨0, mem_initVecs_inStageQ3 u vecG2 (by decide)⟩⟩, rfl⟩

private theorem mem_genLattice_of_not_jump {u : ℕ} (hu : u ∉ (∅ : Set ℕ).jump) {v : ℚ × ℚ × ℚ} :
    v ∈ genLattice u ↔ v.1.den = 1 ∧ v.2.1.den = 1 ∧ ¬ (5 ∣ v.2.2.den) := by
  have hnot : ∀ s, ¬ inJumpStage u s := fun s hs ↦ hu ((exists_inJumpStage_iff u).mp ⟨s, hs⟩)
  constructor
  · rintro ⟨s, hs⟩; simp only [inStageQ3, stageTransform, isIntQ3, hnot s, ↓reduceIte] at hs
    exact ⟨hs.1, hs.2.1, fun h5 ↦ not_five_dvd_nonFiveProd s
      (dvd_trans h5 ((rat_nat_mul_den_eq_one_iff _ _).mp hs.2.2))⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i, hi⟩ := exists_nonFiveSeq_eq h3
    exact ⟨i + 1, by
      simp only [inStageQ3, stageTransform, isIntQ3, hnot (i + 1), ↓reduceIte]
      exact ⟨h1, h2, (rat_nat_mul_den_eq_one_iff _ _).mpr
        (hi ▸ nonFiveSeq_dvd_nonFiveProd (Nat.lt_succ_self i))⟩⟩

private theorem iso_not_jump_props {u : ℕ} (hu : u ∉ (∅ : Set ℕ).jump) (f : subG u ≃+ subH u) :
    (f (elemG2 u)).1.1.1 = 0 ∧ (f (elemG2 u)).1.1.2.1 = 0 ∧
      ¬ (5 ∣ ((f (elemG1 u)).1.1.2.2 - (f (elemG1 u)).1.1.1).den) := by
  let w2 : ℚ × ℚ × ℚ := (f (elemG2 u)).1.1
  have hw2 := (mem_genLattice_of_not_jump hu).mp (f (elemG2 u)).1.2
  let y : ℤ := w2.2.1.num
  have hy : (y : ℚ) = w2.2.1 := rat_num_eq hw2.2.1
  let m : ℕ := 5 * y.natAbs + 1
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨i, hi⟩ := exists_nonFiveSeq_eq (m := m) (by omega)
  have hum_mem : ((0 : ℚ), (0 : ℚ), 1 / (m : ℚ)) ∈ genLattice u := by
    refine ⟨i + 1, ?_⟩
    have hnot : ¬ inJumpStage u (i + 1) := fun hs ↦ hu ((exists_inJumpStage_iff u).mp ⟨_, hs⟩)
    simp only [inStageQ3, stageTransform, isIntQ3, hnot, ↓reduceIte]
    obtain ⟨k, hk⟩ : m ∣ nonFiveProd (i + 1) :=
      hi ▸ nonFiveSeq_dvd_nonFiveProd (Nat.lt_succ_self i)
    exact ⟨by simp, by simp, (rat_den_eq_one_iff_exists_int _).mpr
      ⟨k, by rw [hk]; push_cast; field_simp⟩⟩
  let um : subG u := ⟨⟨(0, 0, 1 / (m : ℚ)), hum_mem⟩, rfl⟩
  have hsmul : m • um = elemG2 u := by
    apply Subtype.ext; apply Subtype.ext
    change m • ((0 : ℚ), (0 : ℚ), 1 / (m : ℚ)) = vecG2; ext <;> simp [vecG2, nsmul_eq_mul, hmQ]
  have hfy : (m : ℚ) * (f um).1.1.2.1 = (y : ℚ) := by
    have h := congrArg (fun z : subH u ↦ z.1.1.2.1) (map_nsmul f m um)
    have h2 : (m • f um).1.1.2.1 = (m : ℚ) * (f um).1.1.2.1 := by
      change (m • (f um).1.1).2.1 = _; simp [nsmul_eq_mul]
    rw [hsmul, h2] at h; exact h.symm.trans hy.symm
  have hfum := (mem_genLattice_of_not_jump hu).mp (f um).1.2
  let z : ℤ := (f um).1.1.2.1.num
  have hz : (z : ℚ) = (f um).1.1.2.1 := rat_num_eq hfum.2.1
  have hmzQ : (((m : ℤ) * z : ℤ) : ℚ) = (y : ℚ) := by push_cast; rw [hz, hfy]
  have hnat : m * z.natAbs = y.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (Int.cast_injective hmzQ)
  have hy0_abs : y.natAbs = 0 := by
    rcases hzk : z.natAbs with _ | k
    · rw [hzk, mul_zero] at hnat; exact hnat.symm
    · rw [hzk] at hnat
      have hle : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
      have hm_def : m = 5 * y.natAbs + 1 := rfl
      omega
  have hy0 : w2.2.1 = 0 := by rw [← hy, Int.natAbs_eq_zero.mp hy0_abs]; simp
  have hx0 : w2.1 = 0 := by have hh2 : 2 * w2.1 = 5 * w2.2.1 := (f (elemG2 u)).2; linarith
  let w1 : ℚ × ℚ × ℚ := (f (elemG1 u)).1.1
  obtain ⟨s₁, hs₁⟩ := (f (elemG1 u)).1.2
  have hnot1 : ¬ inJumpStage u s₁ := fun hs ↦ hu ((exists_inJumpStage_iff u).mp ⟨s₁, hs⟩)
  simp only [inStageQ3, stageTransform, isIntQ3, hnot1, ↓reduceIte] at hs₁
  have hdiff_int : ((nonFiveProd s₁ : ℚ) * (w1.2.2 - w1.1)).den = 1 := by
    have heq : (nonFiveProd s₁ : ℚ) * (w1.2.2 - w1.1) =
        (nonFiveProd s₁ : ℚ) * w1.2.2 - (nonFiveProd s₁ : ℚ) * w1.1 := by ring
    exact heq ▸ rat_den_one_sub hs₁.2.2 (rat_den_one_nat_mul (nonFiveProd s₁) hs₁.1)
  have hdvd1 := (rat_nat_mul_den_eq_one_iff (nonFiveProd s₁) (w1.2.2 - w1.1)).mp hdiff_int
  exact ⟨hx0, hy0, fun h5 ↦ not_five_dvd_nonFiveProd s₁ (dvd_trans h5 hdvd1)⟩

private theorem z2_aut_det_unit (ψ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    (ψ (1, 0)).1 * (ψ (0, 1)).2 - (ψ (1, 0)).2 * (ψ (0, 1)).1 = 1 ∨
      (ψ (1, 0)).1 * (ψ (0, 1)).2 - (ψ (1, 0)).2 * (ψ (0, 1)).1 = -1 := by
  have hexp : ∀ φ : (ℤ × ℤ) ≃+ (ℤ × ℤ), ∀ x y : ℤ,
      φ (x, y) = (x * (φ (1, 0)).1 + y * (φ (0, 1)).1,
        x * (φ (1, 0)).2 + y * (φ (0, 1)).2) := fun φ x y ↦ by
    have hd : (x, y) = x • ((1 : ℤ), (0 : ℤ)) + y • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    (conv_lhs => rw [hd]); rw [map_add, map_zsmul, map_zsmul]; ext <;> simp
  have he1 := (hexp ψ.symm (ψ (1, 0)).1 (ψ (1, 0)).2).symm.trans (ψ.symm_apply_apply (1, 0))
  have he2 := (hexp ψ.symm (ψ (0, 1)).1 (ψ (0, 1)).2).symm.trans (ψ.symm_apply_apply (0, 1))
  have h11 : (ψ (1, 0)).1 * (ψ.symm (1, 0)).1 + (ψ (1, 0)).2 * (ψ.symm (0, 1)).1 = 1 :=
    congrArg Prod.fst he1
  have h12 : (ψ (1, 0)).1 * (ψ.symm (1, 0)).2 + (ψ (1, 0)).2 * (ψ.symm (0, 1)).2 = 0 :=
    congrArg Prod.snd he1
  have h21 : (ψ (0, 1)).1 * (ψ.symm (1, 0)).1 + (ψ (0, 1)).2 * (ψ.symm (0, 1)).1 = 0 :=
    congrArg Prod.fst he2
  have h22 : (ψ (0, 1)).1 * (ψ.symm (1, 0)).2 + (ψ (0, 1)).2 * (ψ.symm (0, 1)).2 = 1 :=
    congrArg Prod.snd he2
  have hdet : ((ψ (1, 0)).1 * (ψ (0, 1)).2 - (ψ (1, 0)).2 * (ψ (0, 1)).1) *
      ((ψ.symm (1, 0)).1 * (ψ.symm (0, 1)).2 - (ψ.symm (1, 0)).2 * (ψ.symm (0, 1)).1) = 1 := by
    calc
      _ = ((ψ (1, 0)).1 * (ψ.symm (1, 0)).1 + (ψ (1, 0)).2 * (ψ.symm (0, 1)).1) *
            ((ψ (0, 1)).1 * (ψ.symm (1, 0)).2 + (ψ (0, 1)).2 * (ψ.symm (0, 1)).2) -
          ((ψ (1, 0)).1 * (ψ.symm (1, 0)).2 + (ψ (1, 0)).2 * (ψ.symm (0, 1)).2) *
            ((ψ (0, 1)).1 * (ψ.symm (1, 0)).1 + (ψ (0, 1)).2 * (ψ.symm (0, 1)).1) := by ring
      _ = 1 := by rw [h11, h12, h21, h22]; ring
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).imp And.left And.left

private theorem mem_genLattice_of_jump {u s₀ : ℕ} (hs₀ : inJumpStage u s₀) {v : ℚ × ℚ × ℚ} :
    v ∈ genLattice u ↔
      v.1.den = 1 ∧ (5 * v.2.1).den = 1 ∧ ((stageScale u s₀ : ℚ) * v.2.2 - v.2.1).den = 1 := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨s₀, by simpa [inStageQ3, stageTransform, isIntQ3, hs₀]
    using h⟩⟩
  have hm := inStageQ3_mono (le_max_left s s₀) hs
  have hj := inJumpStage_mono (le_max_right s s₀) hs₀
  have hsc : stageScale u (max s s₀) = stageScale u s₀ := by
    simp [stageScale, firstStage_eq_of_inJumpStage hj hs₀]
  simpa [inStageQ3, stageTransform, isIntQ3, hj, hsc] using hm

private def mkZ2Equiv {M : Type*} [AddCommGroup M] (b₁ b₂ : M) (coord : M → ℤ × ℤ)
    (hleft : ∀ c₁ c₂ : ℤ, coord (c₁ • b₁ + c₂ • b₂) = (c₁, c₂))
    (hright : ∀ x : M, (coord x).1 • b₁ + (coord x).2 • b₂ = x) : (ℤ × ℤ) ≃+ M where
  toFun p := p.1 • b₁ + p.2 • b₂
  invFun := coord
  left_inv p := hleft p.1 p.2
  right_inv := hright
  map_add' p q := by dsimp; rw [add_zsmul, add_zsmul]; abel

private noncomputable def subGEquivZ2 {u s₀ : ℕ} (hs₀ : inJumpStage u s₀) :
    (ℤ × ℤ) ≃+ subG u := by
  let n : ℕ := stageScale u s₀
  have hn0 : 0 < n := by have := nonFiveProd_pos (firstStage u s₀ - 1); unfold n stageScale; omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g1 : subG u := ⟨⟨hatG1 n, (mem_genLattice_of_jump hs₀).mpr ⟨by simp [hatG1], by simp [hatG1],
    (rat_den_eq_one_iff_exists_int _).mpr ⟨0, by
      change (0 : ℚ) = (n : ℚ) * (1 / (5 * (n : ℚ))) - 1 / 5; field_simp; ring⟩⟩⟩, rfl⟩
  let g2 : subG u := ⟨⟨hatG2 n, (mem_genLattice_of_jump hs₀).mpr ⟨by simp [hatG2], by simp [hatG2],
    (rat_den_eq_one_iff_exists_int _).mpr ⟨1, by
      change (1 : ℚ) = (n : ℚ) * (1 / (n : ℚ)) - 0; field_simp; ring⟩⟩⟩, rfl⟩
  refine mkZ2Equiv g1 g2 (fun x ↦ ((5 * x.1.1.2.1).num, ((n : ℚ) * x.1.1.2.2 - x.1.1.2.1).num))
    (fun c₁ c₂ ↦ ?_) (fun x ↦ ?_)
  · have h1 : 5 * (c₁ • g1 + c₂ • g2).1.1.2.1 = (c₁ : ℚ) := by
      change 5 * ((c₁ : ℚ) * (1 / 5) + (c₂ : ℚ) * 0) = (c₁ : ℚ); ring
    have h2 : (n : ℚ) * (c₁ • g1 + c₂ • g2).1.1.2.2 - (c₁ • g1 + c₂ • g2).1.1.2.1 = (c₂ : ℚ) := by
      change (n : ℚ) * ((c₁ : ℚ) * (1 / (5 * (n : ℚ))) + (c₂ : ℚ) * (1 / (n : ℚ))) -
        ((c₁ : ℚ) * (1 / 5) + (c₂ : ℚ) * 0) = (c₂ : ℚ); field_simp; ring
    exact Prod.ext (by rw [h1]; exact Rat.num_intCast c₁) (by rw [h2]; exact Rat.num_intCast c₂)
  · have hlat := (mem_genLattice_of_jump hs₀).mp x.1.2
    have hx1 : x.1.1.1 = 0 := x.2
    have hc1 := rat_num_eq hlat.2.1; have hc2 := rat_num_eq hlat.2.2
    apply Subtype.ext; apply Subtype.ext; ext
    · simp [g1, g2, hatG1, hatG2, hx1]
    · change ((5 * x.1.1.2.1).num : ℚ) * (1 / 5) + _ * 0 = x.1.1.2.1; rw [hc1]; ring
    · change ((5 * x.1.1.2.1).num : ℚ) * (1 / (5 * (n : ℚ))) +
        (((n : ℚ) * x.1.1.2.2 - x.1.1.2.1).num : ℚ) * (1 / (n : ℚ)) = x.1.1.2.2
      rw [hc1, hc2]; field_simp; ring

private noncomputable def subHEquivZ2 {u s₀ : ℕ} (hs₀ : inJumpStage u s₀) :
    (ℤ × ℤ) ≃+ subH u := by
  let n : ℕ := stageScale u s₀
  have hn0 : 0 < n := by have := nonFiveProd_pos (firstStage u s₀ - 1); unfold n stageScale; omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h1 : subH u := ⟨⟨hatH1 n, (mem_genLattice_of_jump hs₀).mpr ⟨by simp [hatH1],
    by norm_num [hatH1], (rat_den_eq_one_iff_exists_int _).mpr ⟨(n : ℤ), by
      change ((n : ℤ) : ℚ) = (n : ℚ) * ((5 * (n : ℚ) + 2) / (5 * (n : ℚ))) - 2 / 5
      push_cast; field_simp; ring⟩⟩⟩, by norm_num [subH, hatH1]⟩
  let h2 : subH u := ⟨⟨hatH2 n, (mem_genLattice_of_jump hs₀).mpr ⟨by simp [hatH2], by simp [hatH2],
    (rat_den_eq_one_iff_exists_int _).mpr ⟨1, by
      change (1 : ℚ) = (n : ℚ) * (1 / (n : ℚ)) - 0; field_simp; ring⟩⟩⟩, by simp [subH, hatH2]⟩
  refine mkZ2Equiv h1 h2
    (fun y ↦ (y.1.1.1.num, ((n : ℚ) * y.1.1.2.2 - y.1.1.2.1).num - y.1.1.1.num * (n : ℤ)))
    (fun d₁ d₂ ↦ ?_) (fun y ↦ ?_)
  · have eq1 : (d₁ • h1 + d₂ • h2).1.1.1 = (d₁ : ℚ) := by
      change (d₁ : ℚ) * 1 + (d₂ : ℚ) * 0 = (d₁ : ℚ); ring
    have eq2 : (n : ℚ) * (d₁ • h1 + d₂ • h2).1.1.2.2 - (d₁ • h1 + d₂ • h2).1.1.2.1 =
        ((d₁ * (n : ℤ) + d₂ : ℤ) : ℚ) := by
      change (n : ℚ) * ((d₁ : ℚ) * ((5 * (n : ℚ) + 2) / (5 * (n : ℚ))) +
        (d₂ : ℚ) * (1 / (n : ℚ))) - ((d₁ : ℚ) * (2 / 5) + (d₂ : ℚ) * 0) = _
      have hrhs : ((d₁ * (n : ℤ) + d₂ : ℤ) : ℚ) = (d₁ : ℚ) * (n : ℚ) + (d₂ : ℚ) := by
        push_cast; rfl
      rw [hrhs]; field_simp; ring
    exact Prod.ext (by rw [eq1]; exact Rat.num_intCast d₁)
      (by rw [eq1, eq2, Rat.num_intCast, Rat.num_intCast]; ring)
  · have hlat := (mem_genLattice_of_jump hs₀).mp y.1.2
    have hy12 : 2 * y.1.1.1 = 5 * y.1.1.2.1 := y.2
    have hd1 := rat_num_eq hlat.1; have hm := rat_num_eq hlat.2.2
    apply Subtype.ext; apply Subtype.ext; ext
    · change (y.1.1.1.num : ℚ) * 1 + _ * 0 = y.1.1.1; rw [hd1]; ring
    · change (y.1.1.1.num : ℚ) * (2 / 5) + _ * 0 = y.1.1.2.1; rw [hd1]; linarith
    · change (y.1.1.1.num : ℚ) * ((5 * (n : ℚ) + 2) / (5 * (n : ℚ))) +
        ((((n : ℚ) * y.1.1.2.2 - y.1.1.2.1).num - y.1.1.1.num * (n : ℤ) : ℤ) : ℚ) *
          (1 / (n : ℚ)) = y.1.1.2.2
      have hy2 : y.1.1.2.1 = 2 * y.1.1.1 / 5 := by linarith
      push_cast; rw [hd1, hm, hy2]; field_simp; ring

private theorem iso_jump_props {u : ℕ} (hu : u ∈ (∅ : Set ℕ).jump) (f : subG u ≃+ subH u) :
    (f (elemG2 u)).1.1.1 ≠ 0 ∨ (f (elemG2 u)).1.1.2.1 ≠ 0 ∨
      5 ∣ ((f (elemG1 u)).1.1.2.2 - (f (elemG1 u)).1.1.1).den := by
  obtain ⟨s₀, hs₀⟩ := (exists_inJumpStage_iff u).mpr hu
  let n : ℕ := stageScale u s₀
  let N : ℕ := nonFiveProd (firstStage u s₀ - 1)
  have hn_eq : n = 5 * N := rfl
  have hN0 : 0 < N := nonFiveProd_pos _
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hx0 : (f (elemG2 u)).1.1.1 = 0
  · right; right
    let eG := subGEquivZ2 hs₀; let eH := subHEquivZ2 hs₀
    let ψ : (ℤ × ℤ) ≃+ (ℤ × ℤ) := eG.trans (f.trans eH.symm)
    let t₁₁ : ℤ := (ψ (1, 0)).1; let t₁₂ : ℤ := (ψ (1, 0)).2
    let t₂₁ : ℤ := (ψ (0, 1)).1; let t₂₂ : ℤ := (ψ (0, 1)).2
    have hdet := z2_aut_det_unit ψ
    change t₁₁ * t₂₂ - t₁₂ * t₂₁ = 1 ∨ t₁₁ * t₂₂ - t₁₂ * t₂₁ = -1 at hdet
    have hf_apply : ∀ a b : ℤ, (f (eG (a, b))).1.1 =
        (a * t₁₁ + b * t₂₁) • hatH1 n + (a * t₁₂ + b * t₂₂) • hatH2 n := fun a b ↦ by
      have hd : (a, b) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
      have hψ : ψ (a, b) = (a * t₁₁ + b * t₂₁, a * t₁₂ + b * t₂₂) := by
        (conv_lhs => rw [hd]); rw [map_add, map_zsmul, map_zsmul]; ext <;> simp [t₁₁, t₁₂, t₂₁, t₂₂]
      have heH : f (eG (a, b)) = eH (ψ (a, b)) := by simp [ψ]
      rw [heH, hψ]; rfl
    have hg2_eq : elemG2 u = eG (0, (n : ℤ)) := by
      apply Subtype.ext; apply Subtype.ext
      change vecG2 = (0 : ℤ) • hatG1 n + (n : ℤ) • hatG2 n
      ext <;> simp [vecG2, hatG1, hatG2, zsmul_eq_mul, hnQ]
    have ht21_zero : t₂₁ = 0 := by
      have hf2 := congrArg Prod.fst (hf_apply 0 (n : ℤ))
      rw [← hg2_eq, hx0] at hf2
      have hf2' : (0 : ℚ) = (n : ℚ) * (t₂₁ : ℚ) := by simpa [hatH1, hatH2, zsmul_eq_mul] using hf2
      exact Int.cast_injective ((mul_eq_zero.mp hf2'.symm).resolve_left hnQ)
    rw [ht21_zero, mul_zero, sub_zero] at hdet
    have ht_cases : (t₁₁ = 1 ∧ t₂₂ = 1) ∨ (t₁₁ = -1 ∧ t₂₂ = -1) ∨
        (t₁₁ = 1 ∧ t₂₂ = -1) ∨ (t₁₁ = -1 ∧ t₂₂ = 1) := by
      rcases hdet with h1 | hm1
      · exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1).imp id Or.inl
      · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by linarith : t₁₁ * (-t₂₂) = 1) with
          ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ha, by linarith⟩))
    have hg1_eq : elemG1 u = eG (5, -1) := by
      apply Subtype.ext; apply Subtype.ext
      change vecG1 = (5 : ℤ) • hatG1 n + (-1 : ℤ) • hatG2 n
      (ext <;> simp [vecG1, hatG1, hatG2, zsmul_eq_mul]); field_simp; ring
    let M : ℤ := 2 * t₁₁ + 5 * t₁₂ - t₂₂
    have hM_not5 : ¬ ((5 : ℤ) ∣ M) := by
      have hM_def : M = 2 * t₁₁ + 5 * t₁₂ - t₂₂ := rfl
      rcases ht_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1, h2] at hM_def; omega)
    have hf1_diff : (f (elemG1 u)).1.1.2.2 - (f (elemG1 u)).1.1.1 = (M : ℚ) / (n : ℚ) := by
      rw [hg1_eq, hf_apply 5 (-1), ht21_zero]; simp only [mul_zero, add_zero]
      change (((5 * t₁₁ : ℤ) : ℚ) * ((5 * (n : ℚ) + 2) / (5 * (n : ℚ))) +
        ((5 * t₁₂ + -1 * t₂₂ : ℤ) : ℚ) * (1 / (n : ℚ))) -
          (((5 * t₁₁ : ℤ) : ℚ) * 1 + ((5 * t₁₂ + -1 * t₂₂ : ℤ) : ℚ) * 0) =
        ((2 * t₁₁ + 5 * t₁₂ - t₂₂ : ℤ) : ℚ) / (n : ℚ)
      push_cast; field_simp; ring
    let q : ℚ := (f (elemG1 u)).1.1.2.2 - (f (elemG1 u)).1.1.1
    change 5 ∣ q.den
    have hq_eq : q * (n : ℚ) = (M : ℚ) := by
      change ((f (elemG1 u)).1.1.2.2 - (f (elemG1 u)).1.1.1) * (n : ℚ) = (M : ℚ)
      rw [hf1_diff]; field_simp
    have hclearQ : ((q.num * (n : ℤ) : ℤ) : ℚ) = ((M * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc
        (q.num : ℚ) * (n : ℚ) = (q * (q.den : ℚ)) * (n : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
        _ = (M : ℚ) * (q.den : ℚ) := by rw [hq_eq]
    have hclearZ : q.num * (5 * (N : ℤ)) = M * (q.den : ℤ) := by
      have := Int.cast_injective hclearQ
      rwa [hn_eq, Nat.cast_mul, Nat.cast_ofNat] at this
    have hdvdN : 5 ∣ M.natAbs * q.den := by
      simpa [Int.natAbs_mul] using
        Int.natAbs_dvd_natAbs.mpr (⟨q.num * (N : ℤ), by linarith⟩ : (5 : ℤ) ∣ M * (q.den : ℤ))
    exact ((by decide : Nat.Prime 5).dvd_mul.mp hdvdN).resolve_left
      fun hM5 ↦ hM_not5 (Int.ofNat_dvd_left.mpr hM5)
  · exact Or.inl hx0

/-! ### Oracle decision procedure and main lower-bound theorems -/

private def isoTest (v₁ v₂ : ℚ × ℚ × ℚ) : Bool :=
  (v₂.1.num != 0) || (v₂.2.1.num != 0) || ((v₁.2.2 - v₁.1).den % 5 == 0)

private theorem isoTest_eq_true_iff (v₁ v₂ : ℚ × ℚ × ℚ) :
    isoTest v₁ v₂ = true ↔ v₂.1 ≠ 0 ∨ v₂.2.1 ≠ 0 ∨ 5 ∣ (v₁.2.2 - v₁.1).den := by
  simp [isoTest, Bool.or_assoc, bne_iff_ne, Rat.num_eq_zero, Nat.dvd_iff_mod_eq_zero]

private theorem computable₂_isoTest : Computable₂ isoTest := by
  have hne0 : ∀ f : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) → ℚ, Computable f →
      Computable (fun p ↦ (f p).num != 0) := fun _ hf ↦
    Primrec.not.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (Computability.computable_rat_num.comp hf)
        (Computable.const (0 : ℤ)))
  have hdiff : Computable (fun p : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) ↦ p.1.2.2 - p.1.1) :=
    Computability.computable_rat_sub.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.fst)
  have h3 : Computable (fun p : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) ↦
      (p.1.2.2 - p.1.1).den % 5 == 0) :=
    Primrec.beq.to_comp.comp
      (Primrec.nat_mod.to_comp.comp (Computability.computable_rat_den.comp hdiff)
        (Computable.const 5)) (Computable.const 0)
  exact (Primrec.or.to_comp.comp
    (Primrec.or.to_comp.comp (hne0 _ (Computable.fst.comp Computable.snd))
      (hne0 _ (Computable.fst.comp (Computable.snd.comp Computable.snd)))) h3).to₂

private noncomputable def subEquiv {e s u : ℕ} (he : IsCompAbelianGroupIndex e)
    (hdom : compSet (groupDomIdx e) = Set.univ) (eqv : CompGroup he ≃+ genLattice u)
    (hs : IsCompSubgroupIndex he s) (S : AddSubgroup (genLattice u))
    (hmem : ∀ x, x ∈ compSet s ↔ eqv ⟨x, by simp [hdom]⟩ ∈ S) :
    compSubgroup he hs ≃+ S where
  toFun x := ⟨eqv x.1, (hmem x.1.val).mp ((mem_compSubgroup_iff x.1).mp x.2)⟩
  invFun y := ⟨eqv.symm y.1, (mem_compSubgroup_iff _).mpr ((hmem _).mpr (by
    rw [show (⟨(eqv.symm y.1).val, _⟩ : CompGroup he) = eqv.symm y.1 from rfl,
      AddEquiv.apply_symm_apply]
    exact y.2))⟩
  left_inv x := Subtype.ext (eqv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (eqv.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add eqv x.1 y.1)

/-- Any partial operator `F(e, a, b, g, h, r, as, bs)` that converges to an isomorphism index
from `G` onto `H` whenever `E = A ⊕ G = B ⊕ H` with `A ≅ B` finitely generated of rank `r` and
generated by equal-length tuples `as` and `bs` computes the halting jump `∅'`. -/
theorem uniform_walker_cancellation_lower_bound_with_generators_pfun
    (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ →. ℕ)
    (hF : ∀ (e a b g h r : ℕ) (as bs : List ℕ) (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      IsCompl (compSubgroup he ha) (compSubgroup he hg) →
      IsCompl (compSubgroup he hb) (compSubgroup he hh) →
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
      AddGroup.FG (compSubgroup he ha) →
      AddGroup.FG (compSubgroup he hb) →
      Module.finrank ℤ (compSubgroup he ha) = r →
      Module.finrank ℤ (compSubgroup he hb) = r →
      as.length = bs.length →
      IsSubgroupGeneratorList he ha as →
      IsSubgroupGeneratorList he hb bs →
      ∃ idx ∈ F (e, a, b, g, h, r, as, bs), IsGroupIsoIndex he hg hh idx) :
    TuringReducible (∅ : Set ℕ).jump.oracle (pfunOracle F) := by
  obtain ⟨eIdx, aIdx, bIdx, gIdx, hIdx, heIdx, haIdx, hbIdx, hgIdx, hhIdx,
    he, hdom, eqv, ha, hb, hg, hh, hx_val, haMem, hbMem, hgMem, hhMem⟩ :=
    exists_group_and_subgroups
  let queryInput : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ :=
    fun u ↦ (eIdx u, aIdx u, bIdx u, gIdx u, hIdx u, 1, [1], [2])
  have hquery_comp : Computable queryInput :=
    heIdx.pair (haIdx.pair (hbIdx.pair (hgIdx.pair (hhIdx.pair
      ((Computable.const 1).pair ((Computable.const [1]).pair (Computable.const [2])))))))
  let fIdx : ℕ →. ℕ := fun u ↦ (Part.some (queryInput u)).bind fun q ↦ F q
  have hfIdx_rec : RecursiveIn {pfunOracle F} fIdx :=
    RecursiveIn.bind hquery_comp.computableIn.recursiveIn (recursiveIn_pfunOracle_self F)
  let fPaired : ℕ →. ℕ := fun u ↦ Nat.pair <$> Part.some u <*> fIdx u
  have hfPaired_rec : RecursiveIn {pfunOracle F} fPaired := by
    rw [RecursiveIn.iff_nat] at hfIdx_rec ⊢
    exact Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hfIdx_rec
  let postStep : ℕ →. Bool := fun p ↦
    (evalCode p.unpair.2 3).bind fun c₁ ↦ (evalCode p.unpair.2 4).bind fun c₂ ↦
      Part.some (isoTest (nuRaw p.unpair.1 c₁) (nuRaw p.unpair.1 c₂))
  have hpost_part : Partrec postStep := by
    refine Partrec.bind
      (partrec₂_evalCode.comp (Primrec.snd.comp Primrec.unpair).to_comp (Computable.const 3)) ?_
    refine Partrec.bind
      (partrec₂_evalCode.comp ((Primrec.snd.comp Primrec.unpair).comp Primrec.fst).to_comp
        (Computable.const 4)) ?_
    exact Computable.partrec (computable₂_isoTest.comp
      (computable₂_nuRaw.comp
        ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.fst)).to_comp
        (Computable.snd.comp Computable.fst))
      (computable₂_nuRaw.comp
        ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.fst)).to_comp
        Computable.snd))
  let decidePart : ℕ →. Bool := fun u ↦ (fPaired u).bind postStep
  have hdec_rec : RecursiveIn {pfunOracle F} decidePart :=
    RecursiveIn.bind hfPaired_rec hpost_part.recursiveIn
  have hexact : ∀ u : ℕ, ∃ b : Bool, decidePart u = Part.some b ∧
      (u ∈ (∅ : Set ℕ).jump ↔ b = true) := fun u ↦ by
    obtain ⟨hAG, hBH, hiso, hfgA, hfgB, hrA, hrB, hgenA, hgenB⟩ :=
      subgroup_props_of_equiv (he u) (hdom u) (eqv u) (ha u) (hb u) (hg u) (hh u)
        (hx_val u) (haMem u) (hbMem u) (hgMem u) (hhMem u)
    obtain ⟨idx, hidxMem, hisoIdx⟩ := hF (eIdx u) (aIdx u) (bIdx u) (gIdx u) (hIdx u) 1 [1] [2]
      (he u) (ha u) (hb u) (hg u) (hh u) hAG hBH hiso hfgA hfgB hrA hrB rfl hgenA hgenB
    rw [isGroupIsoIndex_def] at hisoIdx; obtain ⟨φ, hφ⟩ := hisoIdx
    have hF_eq : F (queryInput u) = Part.some idx := Part.eq_some_iff.mpr hidxMem
    let eSubG := subEquiv (he u) (hdom u) (eqv u) (hg u) (subG u) (hgMem u)
    let eSubH := subEquiv (he u) (hdom u) (eqv u) (hh u) (subH u) (hhMem u)
    let fIso : subG u ≃+ subH u := eSubG.symm.trans (φ.trans eSubH)
    let cg1 : compSubgroup (he u) (hg u) := ⟨⟨3, by simp [hdom u]⟩, (mem_compSubgroup_iff _).mpr
      ((hgMem u 3).mpr (by change (eqv u _).1.1 = 0; rw [hx_val u, (nuRaw_init u).2.2.2.1]; rfl))⟩
    let cg2 : compSubgroup (he u) (hg u) := ⟨⟨4, by simp [hdom u]⟩, (mem_compSubgroup_iff _).mpr
      ((hgMem u 4).mpr (by
        change (eqv u _).1.1 = 0; rw [hx_val u, (nuRaw_init u).2.2.2.2.1]; rfl))⟩
    have hcg1 : eSubG.symm (elemG1 u) = cg1 := eSubG.injective (Subtype.ext (Subtype.ext
      (by simp [eSubG, subEquiv, elemG1, cg1, hx_val u, (nuRaw_init u).2.2.2.1])))
    have hcg2 : eSubG.symm (elemG2 u) = cg2 := eSubG.injective (Subtype.ext (Subtype.ext
      (by simp [eSubG, subEquiv, elemG2, cg2, hx_val u, (nuRaw_init u).2.2.2.2.1])))
    have hev1 : evalCode idx 3 = Part.some (φ cg1).1.val := hφ cg1
    have hev2 : evalCode idx 4 = Part.some (φ cg2).1.val := hφ cg2
    have hnu1 : nuRaw u (φ cg1).1.val = (fIso (elemG1 u)).1.1 := by
      simp [fIso, hcg1, eSubH, subEquiv, hx_val u]
    have hnu2 : nuRaw u (φ cg2).1.val = (fIso (elemG2 u)).1.1 := by
      simp [fIso, hcg2, eSubH, subEquiv, hx_val u]
    refine ⟨isoTest (fIso (elemG1 u)).1.1 (fIso (elemG2 u)).1.1, ?_, ?_⟩
    · have hfp : fPaired u = Part.some (Nat.pair u idx) := by
        simp [fPaired, fIdx, hF_eq, Seq.seq]
      simp only [decidePart, hfp, Part.bind_some, postStep, Nat.unpair_pair, hev1, hev2, hnu1, hnu2]
    · rw [isoTest_eq_true_iff]
      by_cases hu : u ∈ (∅ : Set ℕ).jump
      · exact ⟨fun _ ↦ iso_jump_props hu fIso, fun _ ↦ hu⟩
      · obtain ⟨hx0, hy0, hndvd⟩ := iso_not_jump_props hu fIso
        refine ⟨fun h ↦ absurd h hu, fun h ↦ False.elim ?_⟩
        rcases h with h1 | h2 | h3
        · exact h1 hx0
        · exact h2 hy0
        · exact hndvd h3
  have hdom_dec : ∀ u : ℕ, (decidePart u).Dom := fun u ↦ by
    obtain ⟨b, hb, _⟩ := hexact u; rw [hb]; trivial
  let decFun : ℕ → Bool := fun u ↦ (decidePart u).get (hdom_dec u)
  have hcomp_dec : ComputableIn {pfunOracle F} decFun :=
    hdec_rec.of_eq fun u ↦ Part.eq_some_iff.mpr (Part.get_mem (hdom_dec u))
  refine computablePredIn_singleton_iff_turingReducible_oracle.mp
    (computablePredIn_iff.mpr ⟨decFun, hcomp_dec, fun u ↦ ?_⟩)
  obtain ⟨b, hb, hiff⟩ := hexact u
  have hget : decFun u = b := Part.some_injective
    ((Part.eq_some_iff.mpr (Part.get_mem (hdom_dec u))).symm.trans hb)
  rwa [hget]

/-- Any uniform function `F(e, a, b, g, h, r, as, bs)` outputting an isomorphism index from `G`
onto `H` whenever `E = A ⊕ G = B ⊕ H` with `A ≅ B` finitely generated of rank `r` and generated by
equal-length tuples `as` and `bs` computes the halting jump `∅'`. -/
theorem uniform_walker_cancellation_lower_bound_with_generators
    (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ → ℕ)
    (hF : ∀ (e a b g h r : ℕ) (as bs : List ℕ) (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      IsCompl (compSubgroup he ha) (compSubgroup he hg) →
      IsCompl (compSubgroup he hb) (compSubgroup he hh) →
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
      AddGroup.FG (compSubgroup he ha) →
      AddGroup.FG (compSubgroup he hb) →
      Module.finrank ℤ (compSubgroup he ha) = r →
      Module.finrank ℤ (compSubgroup he hb) = r →
      as.length = bs.length →
      IsSubgroupGeneratorList he ha as →
      IsSubgroupGeneratorList he hb bs →
      IsGroupIsoIndex he hg hh (F (e, a, b, g, h, r, as, bs))) :
    TuringReducible (∅ : Set ℕ).jump.oracle (funOracle F) := by
  rw [funOracle_def]
  exact uniform_walker_cancellation_lower_bound_with_generators_pfun (fun q ↦ Part.some (F q))
    fun e a b g h r as bs he ha hb hg hh hAG hBH hiso hfgA hfgB hrA hrB hlen hgenA hgenB ↦
      ⟨F (e, a, b, g, h, r, as, bs), Part.mem_some _,
        hF e a b g h r as bs he ha hb hg hh hAG hBH hiso hfgA hfgB hrA hrB hlen hgenA hgenB⟩

end Papers.arxiv_2309_01844
