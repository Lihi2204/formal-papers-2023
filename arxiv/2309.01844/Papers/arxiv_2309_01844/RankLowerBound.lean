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
public import Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Stagewise Lower Bound for Uniform Walker Cancellation with Rank

Formalizes Section 3, Theorem 3.1 of Layth Al-Hellawi, Rachael
Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"*
(`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

Given any partial or total uniform operator $F(e, a, b, g, h, r)$ that outputs an index for a
computable isomorphism $G \cong H$ whenever $\mathcal{G}_e = A \oplus G = B \oplus H$ with
$A \cong B$ finitely generated of rank $r$, we construct a uniformly computable sequence of
numbered abelian groups realizing subgroups of $\mathbb{Q}^2$ (either $\mathbb{Z} \times \mathbb{Z}$
when $n \notin \emptyset'$ or $\frac{1}{2}\mathbb{Z} \times \mathbb{Z}$ when $n \in \emptyset'$)
with $A_n = H_n$ and $B_n = G_n$ infinite cyclic of rank $1$, showing $\emptyset' \le_T F$.

## Main declarations

- `Papers.arxiv_2309_01844.uniform_walker_cancellation_lower_bound_pfun`: partial-operator form
  of Theorem 3.1 showing $\emptyset' \le_T F$ for any partial uniform operator $F$.
- `Papers.arxiv_2309_01844.uniform_walker_cancellation_lower_bound`: total-function form of
  Theorem 3.1 matching the statement in the paper.

## Source correspondence

- Theorem 3.1 and proof:
  `Draft2.tex`, lines 433–464 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Computable search and boolean predicate combinators -/

private theorem computable_nat_find {α : Type*} [Primcodable α] {P : α → ℕ → Prop}
    [∀ a, DecidablePred (P a)] (hP : ComputablePred (fun p : α × ℕ ↦ P p.1 p.2))
    (hex : ∀ a, ∃ k, P a k) : Computable (fun a ↦ Nat.find (hex a)) := by
  obtain ⟨f, hf, hiff⟩ := ComputablePred.computable_iff.mp hP
  refine (Partrec.rfind (p := fun (a : α) (k : ℕ) ↦ (f (a, k) : Part Bool))
    (Computable.partrec hf).to₂).of_eq_tot fun a ↦ Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩
  · simp [(Eq.to_iff (congrFun hiff (a, Nat.find (hex a)))).mp (Nat.find_spec (hex a))]
  · have hfm := Eq.to_iff (congrFun hiff (a, m))
    simp [Bool.eq_false_iff.mpr fun h ↦ Nat.find_min (hex a) hm (hfm.mpr h)]

private theorem computablePred_not {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ComputablePred p) : ComputablePred (fun a ↦ ¬ p a) :=
  computablePredIn_empty_iff.mp ((computablePredIn_empty_iff.mpr hp).not)

private theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a ↦ p a ∧ q a) :=
  computablePredIn_empty_iff.mp
    ((computablePredIn_empty_iff.mpr hp).and (computablePredIn_empty_iff.mpr hq))

private theorem computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a ↦ p a ∨ q a) :=
  computablePredIn_empty_iff.mp
    ((computablePredIn_empty_iff.mpr hp).or (computablePredIn_empty_iff.mpr hq))

/-! ### Stagewise enumeration of the halting jump $\emptyset'$ -/

private def inJumpByStage (n s : ℕ) : Bool :=
  (TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
    (ofNat TauCeti.Oracle.Single.Code n) n).isSome

private theorem primrec₂_inJumpByStage : Primrec₂ inJumpByStage := by
  have hev := TauCeti.Oracle.Single.Code.primrec_evaln
    (σ := fun (_ : Unit) (_ : ℕ) ↦ some 0) (Primrec.const (some 0)).to₂
  have harg : Primrec (fun q : ℕ × ℕ ↦ ((), q.2, ofNat TauCeti.Oracle.Single.Code q.1, q.1)) :=
    (Primrec.const ()).pair (Primrec.snd.pair
      (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp Primrec.fst).pair Primrec.fst))
  exact Primrec.option_isSome.comp (hev.comp harg)

private theorem inJumpByStage_mono {n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : inJumpByStage n s₁ = true) : inJumpByStage n s₂ = true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨d, TauCeti.Oracle.Single.Code.evaln_mono hs hd⟩

private theorem exists_inJumpByStage_iff {n : ℕ} :
    (∃ s, inJumpByStage n s = true) ↔ n ∈ (∅ : Set ℕ).jump := by
  have hσ : ∀ z y, (fun _ : ℕ ↦ some (0 : ℕ)) z = some y ↔ y ∈ (∅ : Set ℕ).oracle z := fun z y ↦ by
    simp [Set.oracle_apply, eq_comm]
  rw [Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d.output, (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mpr ⟨s, d, hd, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, d, hd, _⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mp hy
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩

attribute [local irreducible] inJumpByStage

/-! ### Stagewise lattices in $\mathbb{Q} \times \mathbb{Q}$ -/

private theorem rat_den_eq_one_iff_exists_int (q : ℚ) : q.den = 1 ↔ ∃ z : ℤ, (z : ℚ) = q :=
  ⟨fun h ↦ ⟨q.num, (Rat.den_eq_one_iff q).mp h⟩, fun ⟨z, hz⟩ ↦ hz ▸ Rat.den_intCast z⟩

private theorem rat_den_add {q₁ q₂ : ℚ} (h₁ : q₁.den = 1) (h₂ : q₂.den = 1) :
    (q₁ + q₂).den = 1 := by
  obtain ⟨z₁, rfl⟩ := (rat_den_eq_one_iff_exists_int q₁).mp h₁
  obtain ⟨z₂, rfl⟩ := (rat_den_eq_one_iff_exists_int q₂).mp h₂
  exact_mod_cast Rat.den_intCast (z₁ + z₂)

private theorem rat_den_neg {q : ℚ} (hq : q.den = 1) : (-q).den = 1 := by
  obtain ⟨z, rfl⟩ := (rat_den_eq_one_iff_exists_int q).mp hq
  exact_mod_cast Rat.den_intCast (-z)

private theorem rat_two_mul_den_of_den_eq_one {q : ℚ} (hq : q.den = 1) : (2 * q).den = 1 := by
  obtain ⟨z, rfl⟩ := (rat_den_eq_one_iff_exists_int q).mp hq
  have h2 : (2 : ℚ) * (z : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast; ring
  rw [h2]; exact Rat.den_intCast (2 * z)

private def inStageLattice (n s : ℕ) (p : ℚ × ℚ) : Prop :=
  if inJumpByStage n s = true then (2 * p.1).den = 1 ∧ p.2.den = 1
  else p.1.den = 1 ∧ p.2.den = 1

private theorem computablePred_inStageLattice :
    ComputablePred (fun x : ℕ × ℕ × (ℚ × ℚ) ↦ inStageLattice x.1 x.2.1 x.2.2) := by
  have hj : ComputablePred (fun x : ℕ × ℕ × (ℚ × ℚ) ↦ inJumpByStage x.1 x.2.1 = true) :=
    Computable.computablePred_eq
      (primrec₂_inJumpByStage.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.const true)
  have hq1 : Computable (fun x : ℕ × ℕ × (ℚ × ℚ) ↦ x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hq2 : Computable (fun x : ℕ × ℕ × (ℚ × ℚ) ↦ x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hd1 := Computable.computablePred_eq
    (Computability.computable_rat_den.comp hq1) (Computable.const 1)
  have hd2 := Computable.computablePred_eq
    (Computability.computable_rat_den.comp hq2) (Computable.const 1)
  have h2d1 := Computable.computablePred_eq
    (Computability.computable_rat_den.comp
      (Computability.computable_rat_mul.comp (Computable.const 2) hq1)) (Computable.const 1)
  have hcomb := computablePred_or (computablePred_and hj (computablePred_and h2d1 hd2))
    (computablePred_and (computablePred_not hj) (computablePred_and hd1 hd2))
  refine computablePredIn_empty_iff.mp
    (ComputablePredIn.of_eq (computablePredIn_empty_iff.mpr hcomb) fun x ↦ ?_)
  dsimp only [inStageLattice]; split_ifs with h <;> simp [h]

private theorem inStageLattice_of_int_pair (n s : ℕ) (z₁ z₂ : ℤ) :
    inStageLattice n s ((z₁ : ℚ), (z₂ : ℚ)) := by
  unfold inStageLattice; split_ifs
  · exact ⟨rat_two_mul_den_of_den_eq_one (Rat.den_intCast z₁), Rat.den_intCast z₂⟩
  · exact ⟨Rat.den_intCast z₁, Rat.den_intCast z₂⟩

private theorem inStageLattice_mono {n s₁ s₂ : ℕ} {p : ℚ × ℚ} (hs : s₁ ≤ s₂)
    (hp : inStageLattice n s₁ p) : inStageLattice n s₂ p := by
  unfold inStageLattice at hp ⊢
  split_ifs at hp with h₁
  · simp [inJumpByStage_mono hs h₁, hp]
  · split_ifs
    · exact ⟨rat_two_mul_den_of_den_eq_one hp.1, hp.2⟩
    · exact hp

private theorem inStageLattice_add {n s : ℕ} {p q : ℚ × ℚ}
    (hp : inStageLattice n s p) (hq : inStageLattice n s q) :
    inStageLattice n s (p + q) := by
  unfold inStageLattice at hp hq ⊢; split_ifs at hp hq ⊢
  · refine ⟨?_, rat_den_add hp.2 hq.2⟩
    have hmul : (2 : ℚ) * (p.1 + q.1) = 2 * p.1 + 2 * q.1 := by ring
    rw [Prod.fst_add, hmul]; exact rat_den_add hp.1 hq.1
  · exact ⟨rat_den_add hp.1 hq.1, rat_den_add hp.2 hq.2⟩

private theorem inStageLattice_neg {n s : ℕ} {p : ℚ × ℚ}
    (hp : inStageLattice n s p) : inStageLattice n s (-p) := by
  unfold inStageLattice at hp ⊢; split_ifs at hp ⊢
  · refine ⟨?_, rat_den_neg hp.2⟩
    have hmul : (2 : ℚ) * (-p.1) = -(2 * p.1) := by ring
    rw [Prod.fst_neg, hmul]; exact rat_den_neg hp.1
  · exact ⟨rat_den_neg hp.1, rat_den_neg hp.2⟩

private def rankLattice (n : ℕ) : AddSubgroup (ℚ × ℚ) where
  carrier := {p : ℚ × ℚ | ∃ s : ℕ, inStageLattice n s p}
  zero_mem' := ⟨0, inStageLattice_of_int_pair n 0 0 0⟩
  add_mem' := fun ⟨s₁, hp⟩ ⟨s₂, hq⟩ ↦
    ⟨max s₁ s₂, inStageLattice_add (inStageLattice_mono (le_max_left _ _) hp)
      (inStageLattice_mono (le_max_right _ _) hq)⟩
  neg_mem' := fun ⟨s, hp⟩ ↦ ⟨s, inStageLattice_neg hp⟩

private theorem mem_rankLattice_of_notMem_jump {n : ℕ} (hn : n ∉ (∅ : Set ℕ).jump) (p : ℚ × ℚ) :
    p ∈ rankLattice n ↔ p.1.den = 1 ∧ p.2.den = 1 := by
  have hall : ∀ s, ¬ inJumpByStage n s = true := fun s hs ↦
    hn (exists_inJumpByStage_iff.mp ⟨s, hs⟩)
  change (∃ s, inStageLattice n s p) ↔ _; simp [inStageLattice, hall]

private theorem mem_rankLattice_of_mem_jump {n : ℕ} (hn : n ∈ (∅ : Set ℕ).jump) (p : ℚ × ℚ) :
    p ∈ rankLattice n ↔ (2 * p.1).den = 1 ∧ p.2.den = 1 := by
  obtain ⟨s₀, hs₀⟩ := exists_inJumpByStage_iff.mpr hn
  change (∃ s, inStageLattice n s p) ↔ _
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hp ↦ ⟨s₀, by simpa [inStageLattice, hs₀] using hp⟩⟩
  simpa [inStageLattice, inJumpByStage_mono (le_max_right s s₀) hs₀] using
    inStageLattice_mono (le_max_left s s₀) hs

/-! ### Uniform computable bijection $\nu_n : \mathbb{N} \simeq \mathrm{rankLattice}_n$ -/

private def ratOfCode (c : ℕ) : ℚ := Rat.divInt (ofNat ℤ c.unpair.1) c.unpair.2

private def ratPairOfCode (c : ℕ) : ℚ × ℚ := (ratOfCode c.unpair.1, ratOfCode c.unpair.2)

private theorem computable_ratPairOfCode : Computable ratPairOfCode := by
  have hr : Computable ratOfCode :=
    Computability.computable_divInt.comp
      ((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.unpair)).to_comp
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.unpair)).to_comp
  exact (hr.comp (Primrec.fst.comp Primrec.unpair).to_comp).pair
    (hr.comp (Primrec.snd.comp Primrec.unpair).to_comp)

private noncomputable def codeOfRat (q : ℚ) : ℕ :=
  Nat.pair (@Encodable.encode ℤ Denumerable.toEncodable q.num) q.den

private noncomputable def codeOfRatPair (p : ℚ × ℚ) : ℕ :=
  Nat.pair (codeOfRat p.1) (codeOfRat p.2)

private theorem ratOfCode_codeOfRat (q : ℚ) : ratOfCode (codeOfRat q) = q := by
  rw [codeOfRat, ratOfCode, Nat.unpair_pair, Denumerable.ofNat_encode, Rat.num_divInt_den]

private theorem ratPairOfCode_codeOfRatPair (p : ℚ × ℚ) :
    ratPairOfCode (codeOfRatPair p) = p := by
  rw [codeOfRatPair, ratPairOfCode, Nat.unpair_pair, ratOfCode_codeOfRat, ratOfCode_codeOfRat]

attribute [local irreducible] ratOfCode ratPairOfCode codeOfRat codeOfRatPair

private def pairGet (c i : ℕ) : ℕ :=
  (((fun x : ℕ ↦ x.unpair.2)^[i] c)).unpair.1

private theorem primrec₂_pairGet : Primrec₂ pairGet :=
  Primrec.fst.comp <| Primrec.unpair.comp <|
    Primrec.nat_iterate Primrec.snd Primrec.fst
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))

@[simp] private theorem pairGet_zero (a b : ℕ) : pairGet (Nat.pair a b) 0 = a := by
  simp [pairGet]

@[simp] private theorem pairGet_succ (a b i : ℕ) :
    pairGet (Nat.pair a b) (i + 1) = pairGet b i := by
  simp [pairGet, Function.iterate_succ_apply]

attribute [local irreducible] pairGet

private def allNeChainBool (acc c : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    bif allNeChainBool acc c k then
      decide (ratPairOfCode c ≠ ratPairOfCode (pairGet acc k))
    else false

private theorem allNeChainBool_eq_true (acc c len : ℕ) :
    allNeChainBool acc c len = true ↔
      ∀ i < len, ratPairOfCode c ≠ ratPairOfCode (pairGet acc i) := by
  induction len with
  | zero => simp [allNeChainBool]
  | succ k ih =>
    rw [allNeChainBool]
    cases h : allNeChainBool acc c k
    · simp only [Bool.cond_false, Bool.false_eq_true, false_iff]
      intro hall
      exact absurd (ih.mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)) (by simp [h])
    · simp only [Bool.cond_true, decide_eq_true_eq]
      have hall := ih.mp h
      refine ⟨fun hne i hi ↦ ?_, fun H ↦ H k (Nat.lt_succ_self k)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact hall i hik
      · exact hne

private theorem computable_allNeChainBool :
    Computable (fun p : (ℕ × ℕ) × ℕ ↦ allNeChainBool p.1.2 p.2 p.1.1) := by
  have hneq : ComputablePred (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦
      ratPairOfCode r.1.2 ≠ ratPairOfCode (pairGet r.1.1.2 r.2.1)) := by
    have hc : Computable (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦ r.1.2) :=
      Computable.snd.comp Computable.fst
    have hacc : Computable (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦ r.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hidx : Computable (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦ r.2.1) :=
      Computable.fst.comp Computable.snd
    exact computablePred_not (Computable.computablePred_eq (computable_ratPairOfCode.comp hc)
      (computable_ratPairOfCode.comp (primrec₂_pairGet.to_comp.comp hacc hidx)))
  obtain ⟨b, hb, hb_iff⟩ := ComputablePred.computable_iff.mp hneq
  have hneBool : Computable (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦
      decide (ratPairOfCode r.1.2 ≠ ratPairOfCode (pairGet r.1.1.2 r.2.1))) :=
    Computable.of_eq hb fun r ↦
      Bool.eq_iff_iff.mpr (by simpa using (Eq.to_iff (congrFun hb_iff r)).symm)
  have hcond : Computable (fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦ r.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × Bool) ↦
      bif q.2 then decide (ratPairOfCode p.2 ≠ ratPairOfCode (pairGet p.1.2 q.1)) else false) :=
    Computable₂.mk (Computable.cond hcond hneBool (Computable.const false))
  have hlen : Computable (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) := Computable.fst.comp Computable.fst
  have hrec := Computable.nat_rec hlen (Computable.const true) hstep
  refine Computable.of_eq hrec fun p ↦ ?_
  induction p.1.1 with
  | zero => rfl
  | succ k ih => dsimp only [allNeChainBool]; rw [← ih]

attribute [local irreducible] allNeChainBool

private def isFreshStageCode (n m acc c : ℕ) : Prop :=
  inStageLattice n m (ratPairOfCode c) ∧
    ∀ i < m + 3, ratPairOfCode c ≠ ratPairOfCode (pairGet acc i)

private theorem exists_isFreshStageCode (n m acc : ℕ) :
    ∃ c : ℕ, isFreshStageCode n m acc c := by
  let f : ℕ → ℚ × ℚ := fun k ↦ ((k : ℚ), 0)
  have hinj : Function.Injective f := fun _ _ h ↦ Nat.cast_injective (congrArg Prod.fst h)
  let S : Finset (ℚ × ℚ) := (Finset.range (m + 3)).image (fun i ↦ ratPairOfCode (pairGet acc i))
  have hnot_sub : ¬ (Finset.range (m + 4)).image f ⊆ S := fun hsub ↦ by
    have hc1 : ((Finset.range (m + 4)).image f).card = m + 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hc2 : ((Finset.range (m + 4)).image f).card ≤ m + 3 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega
  obtain ⟨q, hq_im, hq_nmem⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq_im
  refine ⟨codeOfRatPair (f k), ?_, ?_⟩ <;> rw [ratPairOfCode_codeOfRatPair]
  · simpa [f] using inStageLattice_of_int_pair n m k 0
  · exact fun i hi heq ↦ hq_nmem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩)

private theorem computablePred_isFreshStageCode :
    ComputablePred (fun p : (ℕ × ℕ × ℕ) × ℕ ↦
      isFreshStageCode p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hq : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ ratPairOfCode p.2) :=
    computable_ratPairOfCode.comp Computable.snd
  have hmap : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ ↦
      (p.1.1, p.1.2.1, ratPairOfCode p.2)) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair hq)
  have hstage := computablePredIn_empty_iff.mp
    ((computablePredIn_empty_iff.mpr computablePred_inStageLattice).preimage hmap.computableIn)
  have hlen : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.1.2.1 + 3) :=
    Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
      (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hacc : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hbool := computable_allNeChainBool.comp ((hlen.pair hacc).pair Computable.snd)
  have hfresh0 := Computable.computablePred_eq hbool (Computable.const true)
  have hfresh : ComputablePred (fun p : (ℕ × ℕ × ℕ) × ℕ ↦
      ∀ i < p.1.2.1 + 3, ratPairOfCode p.2 ≠ ratPairOfCode (pairGet p.1.2.2 i)) :=
    computablePredIn_empty_iff.mp (ComputablePredIn.of_eq
      (computablePredIn_empty_iff.mpr hfresh0) fun p ↦ allNeChainBool_eq_true _ _ _)
  exact computablePred_and hstage hfresh

private noncomputable def nextFreshCode (n m acc : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isFreshStageCode n m acc)

private theorem computable_nextFreshCode :
    Computable (fun p : ℕ × ℕ × ℕ ↦ nextFreshCode p.1 p.2.1 p.2.2) := by
  classical
  exact computable_nat_find computablePred_isFreshStageCode
    (fun p : ℕ × ℕ × ℕ ↦ exists_isFreshStageCode p.1 p.2.1 p.2.2)

private theorem nextFreshCode_spec (n m acc : ℕ) :
    inStageLattice n m (ratPairOfCode (nextFreshCode n m acc)) ∧
      ∀ i < m + 3, ratPairOfCode (nextFreshCode n m acc) ≠ ratPairOfCode (pairGet acc i) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isFreshStageCode n m acc)

private theorem nextFreshCode_le_of_isFresh (n m acc c : ℕ)
    (hc : isFreshStageCode n m acc c) : nextFreshCode n m acc ≤ c :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isFreshStageCode n m acc) c hc

attribute [local irreducible] nextFreshCode

private noncomputable def initChain : ℕ :=
  Nat.pair (codeOfRatPair (0, 1))
    (Nat.pair (codeOfRatPair (1, 0)) (Nat.pair (codeOfRatPair (0, 0)) 0))

private theorem pairGet_initChain_zero : pairGet initChain 0 = codeOfRatPair (0, 1) := by
  simp [initChain]

private theorem pairGet_initChain_one : pairGet initChain 1 = codeOfRatPair (1, 0) := by
  simp [initChain]

private theorem pairGet_initChain_two : pairGet initChain 2 = codeOfRatPair (0, 0) := by
  simp [initChain]

attribute [local irreducible] initChain

private noncomputable def nuChain (n : ℕ) : ℕ → ℕ
  | 0 => initChain
  | m + 1 => Nat.pair (nextFreshCode n m (nuChain n m)) (nuChain n m)

private theorem nuChain_zero (n : ℕ) : nuChain n 0 = initChain := rfl

private theorem nuChain_succ (n m : ℕ) :
    nuChain n (m + 1) = Nat.pair (nextFreshCode n m (nuChain n m)) (nuChain n m) := rfl

attribute [local irreducible] nuChain

private theorem natRec_nuChain (n m : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ) initChain
      (fun y IH ↦ Nat.pair (nextFreshCode n y IH) IH) m = nuChain n m := by
  induction m with
  | zero => exact (nuChain_zero n).symm
  | succ m ih =>
    rw [nuChain_succ]
    exact congrArg (fun x ↦ Nat.pair (nextFreshCode n m x) x) ih

private theorem computable₂_nuChain : Computable₂ nuChain := by
  have hn : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦ r.1.1) :=
    Computable.fst.comp Computable.fst
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦
      Nat.pair (nextFreshCode p.1 q.1 q.2) q.2) :=
    Computable₂.mk (Primrec₂.natPair.to_comp.comp
      (computable_nextFreshCode.comp (hn.pair Computable.snd))
      (Computable.snd.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const initChain) hstep
  exact Computable₂.mk (hrec.of_eq fun p ↦ natRec_nuChain p.1 p.2)

private noncomputable def nuRaw (n k : ℕ) : ℚ × ℚ :=
  ratPairOfCode (pairGet (nuChain n k) 2)

private theorem computable₂_nuRaw : Computable₂ nuRaw :=
  computable_ratPairOfCode.comp (primrec₂_pairGet.to_comp.comp computable₂_nuChain
    (Computable.const 2))

private theorem pairGet_nuChain_le (n : ℕ) {k m₁ m₂ : ℕ} (hk : k < m₁ + 3) (h : m₁ ≤ m₂) :
    pairGet (nuChain n m₂) (m₂ + 2 - k) = pairGet (nuChain n m₁) (m₁ + 2 - k) := by
  induction h with
  | refl => rfl
  | @step m hle ih =>
    have hm : m₁ ≤ m := hle
    have hsub : m + 1 + 2 - k = (m + 2 - k) + 1 := by omega
    rw [nuChain_succ, hsub, pairGet_succ, ih]

private theorem pairGet_nuChain_eq {n k m : ℕ} (hk : k < m + 3) :
    pairGet (nuChain n m) (m + 2 - k) = pairGet (nuChain n k) 2 := by
  have h2 : k + 2 - k = 2 := by omega
  rcases le_total k m with hkm | hmk
  · rw [pairGet_nuChain_le n (by omega) hkm, h2]
  · rw [← pairGet_nuChain_le n hk hmk, h2]

private theorem nuRaw_zero (n : ℕ) : nuRaw n 0 = (0, 0) := by
  rw [nuRaw, ← pairGet_nuChain_eq (m := 0) (by omega), nuChain_zero, pairGet_initChain_two,
    ratPairOfCode_codeOfRatPair]

private theorem nuRaw_one (n : ℕ) : nuRaw n 1 = (1, 0) := by
  rw [nuRaw, ← pairGet_nuChain_eq (m := 0) (by omega), nuChain_zero, pairGet_initChain_one,
    ratPairOfCode_codeOfRatPair]

private theorem nuRaw_two (n : ℕ) : nuRaw n 2 = (0, 1) := by
  rw [nuRaw, ← pairGet_nuChain_eq (m := 0) (by omega), nuChain_zero, pairGet_initChain_zero,
    ratPairOfCode_codeOfRatPair]

private theorem nuRaw_add_three (n m : ℕ) :
    nuRaw n (m + 3) = ratPairOfCode (nextFreshCode n m (nuChain n m)) := by
  rw [nuRaw, ← pairGet_nuChain_eq (m := m + 1) (by omega)]
  have h0 : m + 1 + 2 - (m + 3) = 0 := by omega
  rw [h0, nuChain_succ, pairGet_zero]

private theorem nuRaw_mem_rankLattice (n k : ℕ) : nuRaw n k ∈ rankLattice n := by
  match k with
  | 0 => rw [nuRaw_zero]; exact ⟨0, inStageLattice_of_int_pair n 0 0 0⟩
  | 1 => rw [nuRaw_one]; exact ⟨0, by simpa using inStageLattice_of_int_pair n 0 1 0⟩
  | 2 => rw [nuRaw_two]; exact ⟨0, by simpa using inStageLattice_of_int_pair n 0 0 1⟩
  | m + 3 => rw [nuRaw_add_three]; exact ⟨m, (nextFreshCode_spec n m (nuChain n m)).1⟩

private theorem nuRaw_ne_of_lt (n : ℕ) {i j : ℕ} (hij : i < j) : nuRaw n i ≠ nuRaw n j := by
  match j with
  | 0 => omega
  | 1 =>
    obtain rfl : i = 0 := by omega
    rw [nuRaw_zero, nuRaw_one]; simp
  | 2 =>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [nuRaw_zero, nuRaw_two]; simp
    · rw [nuRaw_one, nuRaw_two]; simp
  | m + 3 =>
    have hi : i < m + 3 := by omega
    rw [nuRaw, ← pairGet_nuChain_eq hi, nuRaw_add_three]
    exact fun h ↦ (nextFreshCode_spec n m (nuChain n m)).2 (m + 2 - i) (by omega) h.symm

private theorem injective_nuRaw (n : ℕ) : Function.Injective (nuRaw n) := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (nuRaw_ne_of_lt n hlt)
  · rfl
  · exact absurd hij.symm (nuRaw_ne_of_lt n hgt)

private theorem exists_nuRaw_eq (n : ℕ) {p : ℚ × ℚ} (hp : p ∈ rankLattice n) :
    ∃ k : ℕ, nuRaw n k = p := by
  by_contra hnone; push Not at hnone
  obtain ⟨s₀, hs₀⟩ := hp
  let c₀ : ℕ := codeOfRatPair p
  have hnot_mem : ∀ m : ℕ, ∀ i < m + 3, p ≠ ratPairOfCode (pairGet (nuChain n m) i) :=
    fun m i hi heq ↦ by
      let k := m + 2 - i
      have hk : m + 2 - k = i := by omega
      have hraw : nuRaw n k = ratPairOfCode (pairGet (nuChain n m) i) := by
        rw [nuRaw, ← pairGet_nuChain_eq (m := m) (by omega), hk]
      exact hnone k (hraw.trans heq.symm)
  let chosenCode : ℕ → ℕ := fun t ↦ nextFreshCode n (s₀ + t) (nuChain n (s₀ + t))
  have hlt : ∀ t : ℕ, chosenCode t < c₀ := fun t ↦ by
    have hc₀ : isFreshStageCode n (s₀ + t) (nuChain n (s₀ + t)) c₀ := by
      refine ⟨?_, ?_⟩ <;> rw [ratPairOfCode_codeOfRatPair]
      · exact inStageLattice_mono (Nat.le_add_right s₀ t) hs₀
      · exact hnot_mem (s₀ + t)
    have hle : chosenCode t ≤ c₀ :=
      nextFreshCode_le_of_isFresh _ _ _ _ hc₀
    refine lt_of_le_of_ne hle fun heq ↦ hnone (s₀ + t + 3) ?_
    rw [nuRaw_add_three]
    change ratPairOfCode (chosenCode t) = p
    rw [heq, ratPairOfCode_codeOfRatPair]
  have hinj : Function.Injective chosenCode := fun t₁ t₂ ht ↦ by
    have helem : nuRaw n (s₀ + t₁ + 3) = nuRaw n (s₀ + t₂ + 3) := by
      rw [nuRaw_add_three, nuRaw_add_three]; exact congrArg ratPairOfCode ht
    have hidx := injective_nuRaw n helem; omega
  have hsub : (Finset.range (c₀ + 1)).image chosenCode ⊆ Finset.range c₀ := fun c hc ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc; exact Finset.mem_range.mpr (hlt t)
  have hc1 : ((Finset.range (c₀ + 1)).image chosenCode).card = c₀ + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hc2 : ((Finset.range (c₀ + 1)).image chosenCode).card ≤ c₀ := by
    simpa using Finset.card_le_card hsub
  omega

private noncomputable def nuEquiv (n : ℕ) : ℕ ≃ rankLattice n :=
  Equiv.ofBijective (fun k ↦ ⟨nuRaw n k, nuRaw_mem_rankLattice n k⟩)
    ⟨fun _ _ h ↦ injective_nuRaw n (congrArg Subtype.val h),
     fun ⟨_, hp⟩ ↦ let ⟨k, hk⟩ := exists_nuRaw_eq n hp; ⟨k, Subtype.ext hk⟩⟩

@[simp] private theorem nuEquiv_val (n k : ℕ) : (nuEquiv n k).1 = nuRaw n k := rfl

/-! ### Computable group operations and direct-sum subgroups -/

private theorem exists_addCode (n : ℕ) (p : ℕ × ℕ) :
    ∃ k : ℕ, nuRaw n k = nuRaw n p.1 + nuRaw n p.2 :=
  exists_nuRaw_eq n ((rankLattice n).add_mem (nuRaw_mem_rankLattice n p.1)
    (nuRaw_mem_rankLattice n p.2))

private theorem exists_negCode (n i : ℕ) : ∃ k : ℕ, nuRaw n k = -nuRaw n i :=
  exists_nuRaw_eq n ((rankLattice n).neg_mem (nuRaw_mem_rankLattice n i))

private noncomputable def addCode (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.find (exists_addCode n p)

private noncomputable def negCode (n i : ℕ) : ℕ :=
  Nat.find (exists_negCode n i)

private theorem computable₂_addCode : Computable₂ addCode := by
  have lhs : Computable (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦ nuRaw q.1.1 q.2) :=
    computable₂_nuRaw.comp (Computable.fst.comp Computable.fst) Computable.snd
  have r1 : Computable (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦ nuRaw q.1.1 q.1.2.1) :=
    computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have r2 : Computable (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦ nuRaw q.1.1 q.1.2.2) :=
    computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hpred : ComputablePred (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦
      nuRaw q.1.1 q.2 = nuRaw q.1.1 q.1.2.1 + nuRaw q.1.1 q.1.2.2) :=
    Computable.computablePred_eq lhs (Computable.add r1 r2)
  exact computable_nat_find hpred (fun p : ℕ × (ℕ × ℕ) ↦ exists_addCode p.1 p.2)

private theorem computable₂_negCode : Computable₂ negCode := by
  have lhs : Computable (fun q : (ℕ × ℕ) × ℕ ↦ nuRaw q.1.1 q.2) :=
    computable₂_nuRaw.comp (Computable.fst.comp Computable.fst) Computable.snd
  have rhs : Computable (fun q : (ℕ × ℕ) × ℕ ↦ -nuRaw q.1.1 q.1.2) :=
    computable_neg.comp (computable₂_nuRaw.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))
  have hpred : ComputablePred (fun q : (ℕ × ℕ) × ℕ ↦ nuRaw q.1.1 q.2 = -nuRaw q.1.1 q.1.2) :=
    Computable.computablePred_eq lhs rhs
  exact computable_nat_find hpred (fun p : ℕ × ℕ ↦ exists_negCode p.1 p.2)

private theorem nuEquiv_addCode (n i j : ℕ) :
    nuEquiv n (addCode n (i, j)) = nuEquiv n i + nuEquiv n j :=
  Subtype.ext (Nat.find_spec (exists_addCode n (i, j)))

private theorem nuEquiv_negCode (n i : ℕ) : nuEquiv n (negCode n i) = -nuEquiv n i :=
  Subtype.ext (Nat.find_spec (exists_negCode n i))

private def horizSubgroup (n : ℕ) : AddSubgroup (rankLattice n) where
  carrier := {x : rankLattice n | x.1.2 = 0}
  zero_mem' := rfl
  add_mem' := fun {x y} hx hy ↦ by change x.1.2 + y.1.2 = 0; rw [hx, hy, add_zero]
  neg_mem' := fun {x} hx ↦ by change -x.1.2 = 0; rw [hx, neg_zero]

private def vertSubgroup (n : ℕ) : AddSubgroup (rankLattice n) where
  carrier := {x : rankLattice n | x.1.1 = 0}
  zero_mem' := rfl
  add_mem' := fun {x y} hx hy ↦ by change x.1.1 + y.1.1 = 0; rw [hx, hy, add_zero]
  neg_mem' := fun {x} hx ↦ by change -x.1.1 = 0; rw [hx, neg_zero]

private theorem isCompl_horiz_vert (n : ℕ) : IsCompl (horizSubgroup n) (vertSubgroup n) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ Subtype.ext (Prod.ext hx2 hx1),
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  obtain ⟨s, hs⟩ := x.2
  have hfst : (x.1.1, (0 : ℚ)) ∈ rankLattice n := ⟨s, by
    unfold inStageLattice at hs ⊢; split_ifs at hs ⊢ <;> exact ⟨hs.1, Rat.den_intCast 0⟩⟩
  have hsnd : ((0 : ℚ), x.1.2) ∈ rankLattice n := ⟨s, by
    unfold inStageLattice at hs ⊢; split_ifs at hs ⊢
    · exact ⟨rat_two_mul_den_of_den_eq_one (Rat.den_intCast 0), hs.2⟩
    · exact ⟨Rat.den_intCast 0, hs.2⟩⟩
  let u : rankLattice n := ⟨(x.1.1, 0), hfst⟩
  let v : rankLattice n := ⟨(0, x.1.2), hsnd⟩
  have huv : u + v = x := Subtype.ext (Prod.ext (add_zero _) (zero_add _))
  rw [← huv]
  exact AddSubgroup.add_mem_sup (show u ∈ horizSubgroup n from rfl)
    (show v ∈ vertSubgroup n from rfl)

private theorem isCompl_comap_addEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (e : M₁ ≃+ M₂) {S T : AddSubgroup M₂} (hc : IsCompl S T) :
    IsCompl (S.comap e.toAddMonoidHom) (T.comap e.toAddMonoidHom) := by
  rw [isCompl_iff] at hc ⊢
  refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hxS, hxT⟩ ↦
      e.injective ((hc.1.le_bot ⟨hxS, hxT⟩).trans (map_zero e).symm),
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  obtain ⟨s, hs, t, ht, hst⟩ := AddSubgroup.mem_sup.mp (hc.2.top_le (show e x ∈ ⊤ from trivial))
  rw [← (e.injective (by simp [hst]) : e.symm s + e.symm t = x)]
  exact AddSubgroup.add_mem_sup (by simpa using hs) (by simpa using ht)

private def comapAddEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (e : M₁ ≃+ M₂) (S : AddSubgroup M₂) : S.comap e.toAddMonoidHom ≃+ S where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

private def subgroupEqAddEquiv {M : Type*} [AddCommGroup M] {S T : AddSubgroup M}
    (h : S = T) : S ≃+ T := h ▸ AddEquiv.refl S

private theorem eqv_comap_subgroupEq {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (e : M₁ ≃+ M₂) {S : AddSubgroup M₂} {T : AddSubgroup M₁}
    (hT : T = S.comap e.toAddMonoidHom) (y : S) :
    e (((comapAddEquiv e S).symm.trans (subgroupEqAddEquiv hT.symm)) y).1 = y.1 := by
  subst hT; exact e.apply_symm_apply y.1

/-! ### Explicit $\mathbb{Z}$-isomorphisms, rank $1$, and generator readout -/

private def vertAddEquivInt (n : ℕ) : ℤ ≃+ vertSubgroup n where
  toFun z := ⟨⟨(0, (z : ℚ)), ⟨0, by simpa using inStageLattice_of_int_pair n 0 0 z⟩⟩, rfl⟩
  invFun y := y.1.1.2.num
  left_inv z := by simp
  right_inv y := by
    ext1; ext1; obtain ⟨s, hs⟩ := y.1.2
    have hden : y.1.1.2.den = 1 := by unfold inStageLattice at hs; split_ifs at hs <;> exact hs.2
    exact Prod.ext y.2.symm ((Rat.den_eq_one_iff y.1.1.2).mp hden)
  map_add' _ _ := by ext1; ext1; simp

private def horizAddEquivIntOfNotMem {n : ℕ} (hn : n ∉ (∅ : Set ℕ).jump) :
    ℤ ≃+ horizSubgroup n where
  toFun z := ⟨⟨((z : ℚ), 0), ⟨0, by simpa using inStageLattice_of_int_pair n 0 z 0⟩⟩, rfl⟩
  invFun y := y.1.1.1.num
  left_inv z := by simp
  right_inv y := by
    ext1; ext1
    have hden : y.1.1.1.den = 1 := ((mem_rankLattice_of_notMem_jump hn y.1.1).mp y.1.2).1
    exact Prod.ext ((Rat.den_eq_one_iff y.1.1.1).mp hden) y.2.symm
  map_add' _ _ := by ext1; ext1; simp

private def horizAddEquivIntOfMem {n : ℕ} (hn : n ∈ (∅ : Set ℕ).jump) :
    ℤ ≃+ horizSubgroup n where
  toFun z := ⟨⟨((z : ℚ) / 2, 0), (mem_rankLattice_of_mem_jump hn _).mpr
    ⟨by have h : (2 : ℚ) * ((z : ℚ) / 2) = (z : ℚ) := by ring
        rw [h]; exact Rat.den_intCast z, Rat.den_intCast 0⟩⟩, rfl⟩
  invFun y := (2 * y.1.1.1).num
  left_inv z := by
    have h : (2 : ℚ) * ((z : ℚ) / 2) = (z : ℚ) := by ring
    simp [h]
  right_inv y := by
    ext1; ext1
    have hden : (2 * y.1.1.1).den = 1 := ((mem_rankLattice_of_mem_jump hn y.1.1).mp y.1.2).1
    have hnum : ((2 * y.1.1.1).num : ℚ) = 2 * y.1.1.1 := (Rat.den_eq_one_iff _).mp hden
    exact Prod.ext (by linarith) y.2.symm
  map_add' z₁ z₂ := by
    ext1; ext1
    change (((z₁ + z₂ : ℤ) : ℚ) / 2, (0 : ℚ)) = ((z₁ : ℚ) / 2 + (z₂ : ℚ) / 2, 0 + 0)
    exact Prod.ext (by push_cast; ring) (by ring)

private noncomputable def horizAddEquivInt (n : ℕ) : ℤ ≃+ horizSubgroup n :=
  @dite _ (n ∈ (∅ : Set ℕ).jump) (Classical.propDecidable _)
    (fun hn ↦ horizAddEquivIntOfMem hn) (fun hn ↦ horizAddEquivIntOfNotMem hn)

private theorem horizAddEquivInt_fst_of_mem {n : ℕ} (hn : n ∈ (∅ : Set ℕ).jump) (z : ℤ) :
    ((horizAddEquivInt n z).1 : ℚ × ℚ).1 = (z : ℚ) / 2 := by
  dsimp only [horizAddEquivInt]; split_ifs; rfl

private theorem horizAddEquivInt_fst_of_notMem {n : ℕ} (hn : n ∉ (∅ : Set ℕ).jump) (z : ℤ) :
    ((horizAddEquivInt n z).1 : ℚ × ℚ).1 = (z : ℚ) := by
  dsimp only [horizAddEquivInt]; split_ifs; rfl

private theorem addGroup_fg_of_int_equiv {M : Type*} [AddCommGroup M] (e : ℤ ≃+ M) :
    AddGroup.FG M :=
  Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv e.toIntLinearEquiv)

private theorem finrank_eq_one_of_int_equiv {M : Type*} [AddCommGroup M] (e : ℤ ≃+ M) :
    Module.finrank ℤ M = 1 :=
  e.toIntLinearEquiv.symm.finrank_eq.trans (CommSemiring.finrank_self ℤ)

private theorem int_addEquiv_apply_one (ψ : ℤ ≃+ ℤ) : ψ 1 = 1 ∨ ψ 1 = -1 := by
  have h1 : ψ.symm (ψ 1) = 1 := ψ.symm_apply_apply 1
  have h2 : ψ 1 = ψ 1 • (1 : ℤ) := by simp
  rw [h2, map_zsmul, zsmul_eq_mul] at h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1

/-! ### Theorem 3.1: Uniform lower bound -/

/-- Theorem 3.1 (partial-operator form): any partial operator `F` converging to a computable
isomorphism index on all valid rank-annotated Walker cancellation instances computes the halting
jump `∅'`. -/
theorem uniform_walker_cancellation_lower_bound_pfun
    (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ →. ℕ)
    (hF : ∀ (e a b g h r : ℕ) (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      IsCompl (compSubgroup he ha) (compSubgroup he hg) →
      IsCompl (compSubgroup he hb) (compSubgroup he hh) →
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
      AddGroup.FG (compSubgroup he ha) →
      AddGroup.FG (compSubgroup he hb) →
      Module.finrank ℤ (compSubgroup he ha) = r →
      Module.finrank ℤ (compSubgroup he hb) = r →
      ∃ idx ∈ F (e, a, b, g, h, r), IsGroupIsoIndex he hg hh idx) :
    TuringReducible (∅ : Set ℕ).jump.oracle (pfunOracle F) := by
  obtain ⟨eIdx, heIdx, he, hdom, eqv, heqv⟩ :=
    exists_groupIndex_of_computable_equiv nuEquiv
      (zeroCode := fun _ ↦ 0) (addCode := addCode) (negCode := negCode)
      (Computable.const 0) computable₂_addCode computable₂_negCode
      (fun n ↦ Subtype.ext (nuRaw_zero n)) nuEquiv_addCode nuEquiv_negCode
  have hpredH : ComputablePred (fun p : ℕ × ℕ ↦
      eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ horizSubgroup p.1) := by
    have h := Computable.computablePred_eq
      (Computable.snd.comp computable₂_nuRaw) (Computable.const (0 : ℚ))
    refine computablePredIn_empty_iff.mp
      (ComputablePredIn.of_eq (computablePredIn_empty_iff.mpr h) fun ⟨n, k⟩ ↦ ?_)
    change (nuRaw n k).2 = 0 ↔ ((eqv n ⟨k, _⟩).1).2 = 0; rw [heqv]; rfl
  have hpredV : ComputablePred (fun p : ℕ × ℕ ↦
      eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ vertSubgroup p.1) := by
    have h := Computable.computablePred_eq
      (Computable.fst.comp computable₂_nuRaw) (Computable.const (0 : ℚ))
    refine computablePredIn_empty_iff.mp
      (ComputablePredIn.of_eq (computablePredIn_empty_iff.mpr h) fun ⟨n, k⟩ ↦ ?_)
    change (nuRaw n k).1 = 0 ↔ ((eqv n ⟨k, _⟩).1).1 = 0; rw [heqv]; rfl
  obtain ⟨hIdx, hhIdx, hh, _, hsubH⟩ :=
    exists_subgroupIndex_of_computablePred he hdom eqv horizSubgroup hpredH
  obtain ⟨vIdx, hvIdx, hv, _, hsubV⟩ :=
    exists_subgroupIndex_of_computablePred he hdom eqv vertSubgroup hpredV
  let isHalfFst : ℚ × ℚ → Bool := fun q ↦ decide (q.1 = 1 / 2 ∨ q.1 = -(1 / 2))
  have hHalf_comp : Computable isHalfFst := by
    have hp1 := Computable.computablePred_eq
      (Computable.fst : Computable (Prod.fst : ℚ × ℚ → ℚ)) (Computable.const (1 / 2 : ℚ))
    have hp2 := Computable.computablePred_eq
      (Computable.fst : Computable (Prod.fst : ℚ × ℚ → ℚ)) (Computable.const (-(1 / 2) : ℚ))
    obtain ⟨b, hb, hb_iff⟩ := ComputablePred.computable_iff.mp (computablePred_or hp1 hp2)
    refine hb.of_eq fun q ↦ Bool.eq_iff_iff.mpr ?_
    simpa [isHalfFst] using (Eq.to_iff (congrFun hb_iff q)).symm
  let tupleMap : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun n ↦ (eIdx n, hIdx n, vIdx n, vIdx n, hIdx n, 1)
  have htuple : Computable tupleMap :=
    heIdx.pair (hhIdx.pair (hvIdx.pair (hvIdx.pair (hhIdx.pair (Computable.const 1)))))
  let step2 : ℕ →. ℕ := fun p ↦
    (evalCode p.unpair.2 2).map fun m ↦ bif isHalfFst (nuRaw p.unpair.1 m) then 1 else 0
  have hstep2 : Partrec step2 := by
    have hev : Partrec (fun p : ℕ ↦ evalCode p.unpair.2 2) :=
      partrec₂_evalCode.comp (Primrec.snd.comp Primrec.unpair).to_comp (Computable.const 2)
    have hout : Computable₂ (fun (p : ℕ) (m : ℕ) ↦
        bif isHalfFst (nuRaw p.unpair.1 m) then (1 : ℕ) else 0) :=
      Computable.cond
        (hHalf_comp.comp (computable₂_nuRaw.comp
          ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst) Computable.snd))
        (Computable.const 1) (Computable.const 0)
    exact Partrec.map hev hout
  have hF_tup : Nat.RecursiveIn {pfunOracle F} (fun n ↦ F (tupleMap n)) :=
    RecursiveIn.iff_nat.mp
      ((RecursiveIn.bind htuple.computableIn.recursiveIn
        (recursiveIn_pfunOracle_self F)).of_eq fun n ↦ Part.bind_some (tupleMap n) F)
  have hpaired : Nat.RecursiveIn {pfunOracle F} (fun n ↦ (F (tupleMap n)).map (Nat.pair n)) :=
    (Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hF_tup).of_eq fun _ ↦ by simp [Seq.seq]
  have hfull : RecursiveIn {pfunOracle F}
      (fun n : ℕ ↦ ((F (tupleMap n)).map (Nat.pair n)).bind step2) :=
    RecursiveIn.bind (RecursiveIn.iff_nat.mpr hpaired) hstep2.recursiveIn
  rw [Set.turingReducible_iff_computableIn_indicator]
  refine hfull.of_eq fun n ↦ ?_
  let heqvH : ℤ ≃+ compSubgroup (he n) (hh n) :=
    (horizAddEquivInt n).trans ((comapAddEquiv (eqv n) (horizSubgroup n)).symm.trans
      (subgroupEqAddEquiv (hsubH n).symm))
  let heqvV : ℤ ≃+ compSubgroup (he n) (hv n) :=
    (vertAddEquivInt n).trans ((comapAddEquiv (eqv n) (vertSubgroup n)).symm.trans
      (subgroupEqAddEquiv (hsubV n).symm))
  have hcomplHV : IsCompl (compSubgroup (he n) (hh n)) (compSubgroup (he n) (hv n)) := by
    rw [hsubH n, hsubV n]; exact isCompl_comap_addEquiv (eqv n) (isCompl_horiz_vert n)
  obtain ⟨idx, hidx_mem, hiso⟩ := hF (eIdx n) (hIdx n) (vIdx n) (vIdx n) (hIdx n) 1
    (he n) (hh n) (hv n) (hv n) (hh n) hcomplHV hcomplHV.symm ⟨heqvH.symm.trans heqvV⟩
    (addGroup_fg_of_int_equiv heqvH) (addGroup_fg_of_int_equiv heqvV)
    (finrank_eq_one_of_int_equiv heqvH) (finrank_eq_one_of_int_equiv heqvV)
  rw [isGroupIsoIndex_def] at hiso
  obtain ⟨φ, hφ⟩ := hiso
  let gGen : compSubgroup (he n) (hv n) := heqvV 1
  have hgGen_val : gGen.1.val = 2 := by
    have h1 : eqv n gGen.1 = (vertAddEquivInt n 1).1 :=
      eqv_comap_subgroupEq (eqv n) (hsubV n) (vertAddEquivInt n 1)
    rw [heqv n gGen.1] at h1
    exact injective_nuRaw n ((congrArg Subtype.val h1).trans (nuRaw_two n).symm)
  have heval2 : evalCode idx 2 = Part.some (φ gGen).1.val := hgGen_val ▸ hφ gGen
  let ψ : ℤ ≃+ ℤ := heqvV.trans (φ.trans heqvH.symm)
  have hnu_img : nuRaw n (φ gGen).1.val = (horizAddEquivInt n (ψ 1)).1.1 := by
    have h1 : (nuEquiv n (φ gGen).1.val).1 = ((eqv n) (φ gGen).1).1 := by rw [heqv]
    have hφ_eq : φ gGen = heqvH (ψ 1) := by simp [ψ, gGen]
    rw [← nuEquiv_val, h1, hφ_eq]
    exact congrArg Subtype.val (eqv_comap_subgroupEq (eqv n) (hsubH n) (horizAddEquivInt n (ψ 1)))
  rw [Part.eq_some_iff.mpr hidx_mem]
  simp only [Part.map_some, Part.bind_some, step2, Nat.unpair_pair, heval2]
  congr 1
  have hb_pos1 : decide ((1 / 2 : ℚ) = 1 / 2 ∨ (1 / 2 : ℚ) = -(1 / 2)) = true :=
    decide_eq_true (by norm_num)
  have hb_pos2 : decide ((-(1 / 2) : ℚ) = 1 / 2 ∨ (-(1 / 2) : ℚ) = -(1 / 2)) = true :=
    decide_eq_true (by norm_num)
  have hb_neg1 : decide ((1 : ℚ) = 1 / 2 ∨ (1 : ℚ) = -(1 / 2)) = false :=
    decide_eq_false (by norm_num)
  have hb_neg2 : decide ((-1 : ℚ) = 1 / 2 ∨ (-1 : ℚ) = -(1 / 2)) = false :=
    decide_eq_false (by norm_num)
  rcases int_addEquiv_apply_one ψ with hψ | hψ <;> by_cases hn : n ∈ (∅ : Set ℕ).jump
  · have hc : (nuRaw n (φ gGen).1.val).1 = 1 / 2 := by
      rw [hnu_img, hψ, horizAddEquivInt_fst_of_mem hn]; norm_num
    dsimp only [isHalfFst]; rw [hc, hb_pos1, Set.indicator_of_mem hn]; rfl
  · have hc : (nuRaw n (φ gGen).1.val).1 = 1 := by
      rw [hnu_img, hψ, horizAddEquivInt_fst_of_notMem hn]; norm_num
    dsimp only [isHalfFst]; rw [hc, hb_neg1, Set.indicator_of_notMem hn]; rfl
  · have hc : (nuRaw n (φ gGen).1.val).1 = -(1 / 2) := by
      rw [hnu_img, hψ, horizAddEquivInt_fst_of_mem hn]; norm_num
    dsimp only [isHalfFst]; rw [hc, hb_pos2, Set.indicator_of_mem hn]; rfl
  · have hc : (nuRaw n (φ gGen).1.val).1 = -1 := by
      rw [hnu_img, hψ, horizAddEquivInt_fst_of_notMem hn]; norm_num
    dsimp only [isHalfFst]; rw [hc, hb_neg2, Set.indicator_of_notMem hn]; rfl

/-- Theorem 3.1: any uniform total function `F(e, a, b, g, h, r)` outputting an isomorphism index
between `G` and `H` on valid rank-annotated Walker cancellation instances satisfies `∅' ≤_T F`. -/
theorem uniform_walker_cancellation_lower_bound
    (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ)
    (hF : ∀ (e a b g h r : ℕ) (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      IsCompl (compSubgroup he ha) (compSubgroup he hg) →
      IsCompl (compSubgroup he hb) (compSubgroup he hh) →
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
      AddGroup.FG (compSubgroup he ha) →
      AddGroup.FG (compSubgroup he hb) →
      Module.finrank ℤ (compSubgroup he ha) = r →
      Module.finrank ℤ (compSubgroup he hb) = r →
      IsGroupIsoIndex he hg hh (F (e, a, b, g, h, r))) :
    TuringReducible (∅ : Set ℕ).jump.oracle (funOracle F) := by
  rw [funOracle_def]
  refine uniform_walker_cancellation_lower_bound_pfun (fun p ↦ Part.some (F p)) ?_
  intro e a b g h r he ha hb hg hh hc1 hc2 hiso hfgA hfgB hrA hrB
  exact ⟨F (e, a, b, g, h, r), Part.mem_some _,
    hF e a b g h r he ha hb hg hh hc1 hc2 hiso hfgA hfgB hrA hrB⟩

end Papers.arxiv_2309_01844
