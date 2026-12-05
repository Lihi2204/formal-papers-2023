module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.ZFC.Rank
public import Papers.arxiv_2312_00650.Basic
public import Papers.arxiv_2312_00650.Quotients
public import Papers.arxiv_2312_00650.MinimumQuotient
public import Papers.arxiv_2312_00650.Enumeration

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Enumerating Simple Rulegraphs and Gamegraphs by Number of Positions

Formalizes Section 8.2 ("Counting by the number of positions") of `arXiv:2312.00650`:

1. **Simple rulegraphs and gamegraphs of fixed size**: `SimpleRulegraphSizeClass`,
   `Rulegraph.sourceCount`, `SimpleRulegraphSizeClass.sourceCount`, `eHat` ($\hat{e}_n$),
   `eHatS` ($\hat{e}_{n,s}$), `SimpleGamegraphSizeClass`, and
   `card_simpleGamegraphSizeClass_eq_eHatS_one` showing simple gamegraphs with `n` positions are
   in bijection with simple rulegraphs with `n` positions and `1` source.
2. **Transitive-set representation**: `simpleRulegraphSizeClassEquivTransSet`,
   `eHat_eq_card_transitive_sets`, `eHatS_eq_card_transitive_sets_sources`, and base cases
   (`eHatS_zero_zero`, `eHatS_zero_succ`, `eHatS_succ_zero`).
3. **Source-removal bijection and inclusion-exclusion recurrence**: `eHatS_recurrence`, expressing
   $\hat{e}_{n,s}$ for $s \le n$ in terms of $\hat{e}_{n-s, k}$ and alternating binomial sums.
4. **Memoized evaluator and Table `cvert`**: `eHatTable`, `eHatRec`, `eHatTotalRec`, correctness
   lemmas `eHatS_eq_eHatRec` and `eHat_eq_eHatTotalRec`, and `table_cvert_values` verifying every
   value for $1 \le n \le 9$.

## Main declarations

- `simpleRulegraphSizeSetoid`, `SimpleRulegraphSizeClass`, `Rulegraph.sourceCount`,
  `SimpleRulegraphSizeClass.sourceCount`
- `eHat`, `eHatS`, `eHat_eq_sum_eHatS`
- `simpleGamegraphSizeSetoid`, `SimpleGamegraphSizeClass`,
  `simpleGamegraphSizeClassEquivRulegraphSourceOne`, `card_simpleGamegraphSizeClass_eq_eHatS_one`
- `simpleRulegraphSizeClassEquivTransSet`, `eHat_eq_card_transitive_sets`,
  `eHatS_eq_card_transitive_sets_sources`
- `eHatS_recurrence`, `eHatTable`, `eHatRec`, `eHatTotalRec`, `eHatS_eq_eHatRec`,
  `eHat_eq_eHatTotalRec`, `table_cvert_values`

## Source correspondence

- `main.tex` (`\label{sec:enumeration}`, Subsection 8.2, Table
  `\label{cvert}`): `eHat`, `eHatS`, `card_simpleGamegraphSizeClass_eq_eHatS_one`,
  `eHat_eq_card_transitive_sets`, `eHatS_recurrence`, and `table_cvert_values`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set
open scoped ZFSet

namespace Papers.arxiv_2312_00650

universe u v

/-! ### 1. Size classes, source counts, `eHat`, `eHatS`, and gamegraphs -/

section SizeClasses

/-- Setoid of finite simple rulegraphs with `n` positions up to digraph isomorphism. -/
def simpleRulegraphSizeSetoid (n : ℕ) :
    Setoid {R : Rulegraph.{u} // R.IsSimple ∧ Finite R ∧ Nat.card R = n} where
  r R₁ R₂ := RulegraphIsoRel R₁.1 R₂.1
  iseqv := equivalence_rulegraphIsoRel.comap Subtype.val

/-- Isomorphism classes of finite simple rulegraphs with `n` positions. -/
abbrev SimpleRulegraphSizeClass (n : ℕ) : Type (u + 1) :=
  Quotient (simpleRulegraphSizeSetoid.{u} n)

/-- Number of source positions of a rulegraph `R`. -/
noncomputable def Rulegraph.sourceCount (R : Rulegraph.{u}) : ℕ :=
  Nat.card {p : R // R.digraph.IsSource p}

/-- Definitional unfolding of `Rulegraph.sourceCount`. -/
lemma Rulegraph.sourceCount_def (R : Rulegraph.{u}) :
    R.sourceCount = Nat.card {p : R // R.digraph.IsSource p} := rfl

private theorem isSimple_of_iso_hetero {R : Rulegraph.{u}} {S : Rulegraph.{v}}
    (φ : R.digraph.Iso S.digraph) (hR : R.IsSimple) : S.IsSimple := by
  rw [isSimple_iff_opt_injective] at hR ⊢
  intro a b hab
  obtain ⟨a', rfl⟩ := φ.surjective a
  obtain ⟨b', rfl⟩ := φ.surjective b
  congr 1; apply hR; ext p
  have := congrArg (fun T ↦ φ p ∈ T) hab
  simpa [Rulegraph.mem_opt_iff, φ.map_rel_iff] using this

private theorem sourceCount_eq_of_iso_hetero {R : Rulegraph.{u}} {S : Rulegraph.{v}}
    (φ : R.digraph.Iso S.digraph) : S.sourceCount = R.sourceCount := by
  let e : {p : R // R.digraph.IsSource p} ≃ {q : S // S.digraph.IsSource q} :=
    Equiv.subtypeEquiv φ.toEquiv fun p ↦ φ.isSource_iff.symm
  exact (Nat.card_congr e).symm

/-- Digraph isomorphisms preserve `Rulegraph.sourceCount`. -/
theorem Rulegraph.sourceCount_eq_of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph) :
    S.sourceCount = R.sourceCount := sourceCount_eq_of_iso_hetero φ

/-- The number of source positions of a finite rulegraph is at most its total position count. -/
theorem Rulegraph.sourceCount_le_card (R : Rulegraph.{u}) [Finite R] :
    R.sourceCount ≤ Nat.card R :=
  Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective

/-- Every nonempty finite rulegraph possesses at least one source position. -/
theorem Rulegraph.sourceCount_pos (R : Rulegraph.{u}) [Finite R] [Nonempty R] :
    0 < R.sourceCount := by
  obtain ⟨s, hs⟩ := R.isAcyclic.exists_isSource
  exact Nat.card_pos_iff.mpr ⟨⟨⟨s, hs⟩⟩, inferInstance⟩

/-- Number of source positions of an isomorphism class `C : SimpleRulegraphSizeClass.{u} n`. -/
noncomputable def SimpleRulegraphSizeClass.sourceCount {n : ℕ}
    (C : SimpleRulegraphSizeClass.{u} n) : ℕ :=
  Quotient.lift (fun R ↦ R.1.sourceCount)
    (fun _ _ h ↦ by obtain ⟨φ⟩ := h; exact (Rulegraph.sourceCount_eq_of_iso φ).symm) C

/-- Evaluation of `SimpleRulegraphSizeClass.sourceCount` on a quotient representative. -/
@[simp] theorem SimpleRulegraphSizeClass.sourceCount_mk {n : ℕ}
    (R : {R : Rulegraph.{u} // R.IsSimple ∧ Finite R ∧ Nat.card R = n}) :
    SimpleRulegraphSizeClass.sourceCount
      (Quotient.mk (simpleRulegraphSizeSetoid.{u} n) R) = R.1.sourceCount := rfl

/-- The source count of any `C : SimpleRulegraphSizeClass.{u} n` is at most `n`. -/
theorem SimpleRulegraphSizeClass.sourceCount_le {n : ℕ} (C : SimpleRulegraphSizeClass.{u} n) :
    C.sourceCount ≤ n := by
  obtain ⟨⟨R, _, _, hcard⟩, rfl⟩ := Quotient.exists_rep C
  rw [SimpleRulegraphSizeClass.sourceCount_mk]
  simpa [hcard] using R.sourceCount_le_card

/-- Total number `\hat{e}_n` of isomorphism classes of simple rulegraphs on `n` positions. -/
noncomputable def eHat (n : ℕ) : ℕ := Nat.card (SimpleRulegraphSizeClass.{0} n)

/-- Definitional unfolding of `eHat`. -/
lemma eHat_def (n : ℕ) : eHat n = Nat.card (SimpleRulegraphSizeClass.{0} n) := rfl

/-- Number `\hat{e}_{n,s}` of isomorphism classes of simple rulegraphs on `n` positions with
`s` sources. -/
noncomputable def eHatS (n s : ℕ) : ℕ :=
  Nat.card {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s}

/-- Definitional unfolding of `eHatS`. -/
lemma eHatS_def (n s : ℕ) :
    eHatS n s = Nat.card {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s} := rfl

private noncomputable def comapFinRulegraphIso {n : ℕ} (R : Rulegraph.{u}) (e : R ≃ Fin n) :
    R.digraph.Iso ({
      carrier := Fin n
      digraph := ⟨fun i j ↦ R.digraph.Adj (e.symm i) (e.symm j)⟩
      wellFounded_flip := InvImage.wf e.symm R.wellFounded_flip } : Rulegraph.{0}).digraph :=
  ⟨e, @fun _ _ ↦ by dsimp only; simp only [Equiv.symm_apply_apply]⟩

private noncomputable def uliftRulegraphIso (R : Rulegraph.{0}) :
    R.digraph.Iso ({
      carrier := ULift.{u} R
      digraph := ⟨fun a b ↦ R.digraph.Adj a.down b.down⟩
      wellFounded_flip := InvImage.wf ULift.down R.wellFounded_flip } : Rulegraph.{u}).digraph :=
  ⟨Equiv.ulift.symm, @fun _ _ ↦ .rfl⟩

/-- Canonical equivalence identifying `SimpleRulegraphSizeClass.{u} n` across universes with
`SimpleRulegraphSizeClass.{0} n`. -/
noncomputable def simpleRulegraphSizeClassEquivZero (n : ℕ) :
    SimpleRulegraphSizeClass.{u} n ≃ SimpleRulegraphSizeClass.{0} n where
  toFun := Quotient.lift
    (fun R ↦
      let _ : Finite R.1 := R.2.2.1
      let e := Finite.equivFinOfCardEq R.2.2.2
      Quotient.mk (simpleRulegraphSizeSetoid.{0} n)
        ⟨⟨Fin n, ⟨fun i j ↦ R.1.digraph.Adj (e.symm i) (e.symm j)⟩,
            InvImage.wf e.symm R.1.wellFounded_flip⟩,
          by exact isSimple_of_iso_hetero (comapFinRulegraphIso R.1 e) R.2.1,
          inferInstance, Nat.card_fin n⟩)
    (fun R₁ R₂ h ↦ by
      obtain ⟨φ⟩ := h
      exact Quotient.sound ⟨(comapFinRulegraphIso R₁.1 _).symm.trans
        (φ.trans (comapFinRulegraphIso R₂.1 _))⟩)
  invFun := Quotient.lift
    (fun R ↦ Quotient.mk (simpleRulegraphSizeSetoid.{u} n)
      ⟨⟨ULift.{u} R.1, ⟨fun a b ↦ R.1.digraph.Adj a.down b.down⟩,
          InvImage.wf ULift.down R.1.wellFounded_flip⟩,
        by exact isSimple_of_iso_hetero (uliftRulegraphIso.{u} R.1) R.2.1,
        @Equiv.finite_iff _ _ Equiv.ulift |>.mpr R.2.2.1,
        (Nat.card_congr Equiv.ulift).trans R.2.2.2⟩)
    (fun R₁ R₂ h ↦ by
      obtain ⟨φ⟩ := h
      exact Quotient.sound ⟨(uliftRulegraphIso.{u} R₁.1).symm.trans
        (φ.trans (uliftRulegraphIso.{u} R₂.1))⟩)
  left_inv C := by
    obtain ⟨R, rfl⟩ := Quotient.exists_rep C
    exact Quotient.sound ⟨((comapFinRulegraphIso R.1 _).trans (uliftRulegraphIso.{u} _)).symm⟩
  right_inv C := by
    obtain ⟨R, rfl⟩ := Quotient.exists_rep C
    exact Quotient.sound ⟨((uliftRulegraphIso.{u} R.1).trans (comapFinRulegraphIso _ _)).symm⟩

/-- `simpleRulegraphSizeClassEquivZero` preserves `sourceCount`. -/
theorem simpleRulegraphSizeClassEquivZero_sourceCount {n : ℕ}
    (C : SimpleRulegraphSizeClass.{u} n) :
    (simpleRulegraphSizeClassEquivZero.{u} n C).sourceCount = C.sourceCount := by
  obtain ⟨R, rfl⟩ := Quotient.exists_rep C
  have : Finite R.1 := R.2.2.1
  exact sourceCount_eq_of_iso_hetero (comapFinRulegraphIso R.1 (Finite.equivFinOfCardEq R.2.2.2))

/-- `Nat.card (SimpleRulegraphSizeClass.{u} n)` is independent of universe `u` and equals
`eHat n`. -/
theorem card_simpleRulegraphSizeClass (n : ℕ) :
    Nat.card (SimpleRulegraphSizeClass.{u} n) = eHat n :=
  Nat.card_congr (simpleRulegraphSizeClassEquivZero.{u} n)

/-- `Nat.card {C : SimpleRulegraphSizeClass.{u} n // C.sourceCount = s}` equals `eHatS n s` in
every universe `u`. -/
theorem card_simpleRulegraphSizeClass_sourceCount (n s : ℕ) :
    Nat.card {C : SimpleRulegraphSizeClass.{u} n // C.sourceCount = s} = eHatS n s :=
  Nat.card_congr (Equiv.subtypeEquiv (simpleRulegraphSizeClassEquivZero.{u} n) fun C ↦ by
    rw [simpleRulegraphSizeClassEquivZero_sourceCount])

/-- Setoid of finite simple gamegraphs with `n` positions up to digraph isomorphism. -/
def simpleGamegraphSizeSetoid (n : ℕ) :
    Setoid {G : Gamegraph.{u} // G.toRulegraph.IsSimple ∧ Finite G ∧ Nat.card G = n} where
  r G₁ G₂ := GamegraphIsoRel G₁.1 G₂.1
  iseqv := equivalence_gamegraphIsoRel.comap Subtype.val

/-- Isomorphism classes of finite simple gamegraphs with `n` positions. -/
abbrev SimpleGamegraphSizeClass (n : ℕ) : Type (u + 1) :=
  Quotient (simpleGamegraphSizeSetoid.{u} n)

/-- There is no gamegraph with `0` positions, so `SimpleGamegraphSizeClass.{u} 0` is empty. -/
theorem simpleGamegraphSizeClass_isEmpty_zero : IsEmpty (SimpleGamegraphSizeClass.{u} 0) :=
  ⟨fun C ↦ by
    obtain ⟨⟨G, _, hfin, hcard⟩, rfl⟩ := Quotient.exists_rep C
    have hpos : 0 < Nat.card G := Nat.card_pos
    omega⟩

/-- A rulegraph with `sourceCount = 1` possesses a unique source position. -/
theorem Rulegraph.exists_unique_source_of_sourceCount_eq_one {R : Rulegraph.{u}}
    (hsrc : R.sourceCount = 1) :
    ∃ s : R, R.digraph.IsSource s ∧ ∀ s', R.digraph.IsSource s' → s' = s := by
  obtain ⟨hsub, ⟨⟨s, hs⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp
    (by rw [← Rulegraph.sourceCount_def]; exact hsrc)
  exact ⟨s, hs, fun s' hs' ↦ congrArg Subtype.val (hsub.elim ⟨s', hs'⟩ ⟨s, hs⟩)⟩

/-- Equivalence between isomorphism classes of simple gamegraphs on `n` positions and simple
rulegraphs on `n` positions with exactly `1` source. -/
noncomputable def simpleGamegraphSizeClassEquivRulegraphSourceOne (n : ℕ) :
    SimpleGamegraphSizeClass.{u} n ≃ {C : SimpleRulegraphSizeClass.{u} n // C.sourceCount = 1} where
  toFun := Quotient.lift
    (fun G ↦ ⟨Quotient.mk (simpleRulegraphSizeSetoid.{u} n)
        ⟨G.1.toRulegraph, G.2.1, G.2.2.1, G.2.2.2⟩, by
      have : Finite G.1 := G.2.2.1
      let e : {p : G.1.toRulegraph // G.1.digraph.IsSource p} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨G.1.start, G.1.isSource_start⟩,
          fun ⟨_, hp⟩ ↦ Subtype.ext (G.1.unique_source _ hp).symm, fun _ ↦ rfl⟩
      rw [SimpleRulegraphSizeClass.sourceCount_mk, Rulegraph.sourceCount_def]
      exact (Nat.card_congr e).trans Nat.card_unique⟩)
    (fun _ _ h ↦ Subtype.ext (Quotient.sound h))
  invFun C :=
    let R := C.1.out
    let _ : Finite R.1 := R.2.2.1
    let hsrc : R.1.sourceCount = 1 := by
      rw [← SimpleRulegraphSizeClass.sourceCount_mk R, Quotient.out_eq, C.2]
    Quotient.mk (simpleGamegraphSizeSetoid.{u} n)
      ⟨Gamegraph.ofFiniteUniqueSource R.1
          (R.1.exists_unique_source_of_sourceCount_eq_one hsrc).choose
          (R.1.exists_unique_source_of_sourceCount_eq_one hsrc).choose_spec.1
          (R.1.exists_unique_source_of_sourceCount_eq_one hsrc).choose_spec.2,
        R.2.1, R.2.2.1, R.2.2.2⟩
  left_inv C := by
    obtain ⟨⟨G, hG, hfin, hcard⟩, rfl⟩ := Quotient.exists_rep C
    dsimp only
    let C₀ : SimpleRulegraphSizeClass.{u} n :=
      Quotient.mk (simpleRulegraphSizeSetoid.{u} n) ⟨G.toRulegraph, hG, hfin, hcard⟩
    obtain ⟨φ⟩ := Quotient.exact (Quotient.out_eq C₀)
    exact Quotient.sound ⟨φ⟩
  right_inv C := by
    apply Subtype.ext; dsimp only
    have hmk : Quotient.mk (simpleRulegraphSizeSetoid.{u} n)
        ⟨C.1.out.1, C.1.out.2.1, C.1.out.2.2.1, C.1.out.2.2.2⟩ = C.1 := by
      convert Quotient.out_eq C.1
    exact hmk

/-- For every `n : ℕ`, the number of simple gamegraphs with `n` positions up to isomorphism
equals `\hat{e}_{n,1}`. -/
theorem card_simpleGamegraphSizeClass_eq_eHatS_one (n : ℕ) :
    Nat.card (SimpleGamegraphSizeClass.{u} n) = eHatS n 1 :=
  (Nat.card_congr (simpleGamegraphSizeClassEquivRulegraphSourceOne.{u} n)).trans
    (card_simpleRulegraphSizeClass_sourceCount.{u} n 1)

end SizeClasses

/-! ### 2. Equivalence with finite transitive sets -/

section TransitiveSetSizeBridge

private lemma exists_rank_eq_of_le_trans {S : ZFSet.{u}} (hS : S.IsTransitive) (m : ℕ)
    {a : ZFSet.{u}} (ha : a ∈ S) (hm : (m : Ordinal.{u}) ≤ a.rank) :
    ∃ c ∈ S, c.rank = (m : Ordinal.{u}) := by
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    rcases hm.eq_or_lt with heq | hlt
    · exact ⟨a, ha, heq.symm⟩
    · rw [← not_le, ZFSet.rank_le_iff] at hlt; push Not at hlt
      obtain ⟨b, hba, hbm⟩ := hlt
      exact ih b hba (hS.subset_of_mem ha hba) hbm

/-- Every finite transitive `ZFSet` `S` has `S.rank ≤ (Nat.card S : Ordinal.{u})`. -/
theorem rank_le_card_of_isTransitive {S : ZFSet.{u}} (hS : S.IsTransitive) [Finite S] :
    S.rank ≤ (Nat.card S : Ordinal.{u}) := by
  refine ZFSet.rank_le_iff.mpr fun a ha ↦ ?_
  by_contra hle; push Not at hle
  let f : Fin (Nat.card S + 1) → S := fun k ↦
    let hk := exists_rank_eq_of_le_trans hS k.1 ha
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hle)
    ⟨hk.choose, hk.choose_spec.1⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ Fin.ext (Nat.cast_injective (by
    have h1 := (exists_rank_eq_of_le_trans hS k₁.1 ha
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k₁.2)).trans hle)).choose_spec.2
    have h2 := (exists_rank_eq_of_le_trans hS k₂.1 ha
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k₂.2)).trans hle)).choose_spec.2
    have hval := congrArg (fun x : S ↦ x.1.rank) hk
    dsimp only [f] at hval; rw [h1, h2] at hval; exact hval : (k₁.1 : Ordinal.{u}) = k₂.1))
  have hle_card := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_fin] at hle_card; omega

/-- Equivalence between `SimpleRulegraphSizeClass.{0} n` and finite transitive `ZFSet`s of
cardinality `n`. -/
noncomputable def simpleRulegraphSizeClassEquivTransSet (n : ℕ) :
    SimpleRulegraphSizeClass.{0} n ≃
      {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n} where
  toFun := Quotient.lift
    (fun R ↦
      let φ := isoZfSetTransRulegraphCanonicalRangeSet R.2.1
      let e := φ.toEquiv.trans (zfSetTransEquiv (canonicalRangeSet R.1))
      ⟨canonicalRangeSet R.1, canonicalRangeSet_isTransitive R.1,
        @Equiv.finite_iff _ _ e.symm |>.mpr R.2.2.1,
        (Nat.card_congr e.symm).trans R.2.2.2⟩)
    (fun _ _ h ↦ Subtype.ext (canonicalRangeSet_eq_of_iso h))
  invFun S := Quotient.mk (simpleRulegraphSizeSetoid.{0} n)
    ⟨zfSetTransRulegraph S.1, zfSetTransRulegraph_isSimple S.2.1,
      @Equiv.finite_iff _ _ (zfSetTransEquiv S.1) |>.mpr S.2.2.1,
      (Nat.card_congr (zfSetTransEquiv S.1)).trans S.2.2.2⟩
  left_inv C := by
    obtain ⟨⟨R, hR, _, _⟩, rfl⟩ := Quotient.exists_rep C
    exact Quotient.sound ⟨(isoZfSetTransRulegraphCanonicalRangeSet hR).symm⟩
  right_inv S := Subtype.ext (canonicalRangeSet_zfSetTransRulegraph S.2.1)

/-- `SimpleRulegraphSizeClass.{u} n` is finite for every `n : ℕ`. -/
instance instFiniteSimpleRulegraphSizeClass (n : ℕ) : Finite (SimpleRulegraphSizeClass.{u} n) := by
  let emb : {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n} →
      ZFSet.vonNeumann ((n : Ordinal.{0}) + 1) := fun S ↦ ⟨S.1, by
    have : Finite S.1 := S.2.2.1
    rw [ZFSet.mem_vonNeumann, Order.lt_add_one_iff]
    exact (rank_le_card_of_isTransitive S.2.1).trans_eq (congrArg Nat.cast S.2.2.2)⟩
  have hfinV : Finite (ZFSet.vonNeumann ((n : Ordinal.{0}) + 1)) := by
    simpa [Nat.cast_succ] using finite_vonNeumann_nat.{0} (n + 1)
  have hfin0 : Finite {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n} :=
    Finite.of_injective emb fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  have hfinC0 : Finite (SimpleRulegraphSizeClass.{0} n) :=
    Finite.of_equiv _ (simpleRulegraphSizeClassEquivTransSet n).symm
  exact Finite.of_equiv _ (simpleRulegraphSizeClassEquivZero.{u} n).symm

/-- Partition identity `\hat{e}_n = \sum_{s=0}^{n} \hat{e}_{n,s}`. -/
theorem eHat_eq_sum_eHatS (n : ℕ) : eHat n = ∑ s ∈ Finset.range (n + 1), eHatS n s := by
  classical
  have : Fintype (SimpleRulegraphSizeClass.{0} n) := Fintype.ofFinite _
  let e : SimpleRulegraphSizeClass.{0} n ≃
      Σ s : Finset.range (n + 1), {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s.1} :=
    { toFun := fun C ↦ ⟨⟨C.sourceCount, Finset.mem_range.mpr (Nat.lt_succ_of_le C.sourceCount_le)⟩,
        ⟨C, rfl⟩⟩
      invFun := fun ⟨_, C⟩ ↦ C.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨s, hs⟩, ⟨C, hC⟩⟩ ↦ by
        have h : (⟨C.sourceCount, Finset.mem_range.mpr (Nat.lt_succ_of_le C.sourceCount_le)⟩ :
            Finset.range (n + 1)) = ⟨s, hs⟩ := Subtype.ext hC
        cases h; rfl }
  have : ∀ s : ℕ, Fintype {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s} :=
    fun _ ↦ Fintype.ofFinite _
  rw [eHat, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort (Finset.range (n + 1))
      fun s ↦ Fintype.card {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s}]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eHatS, Nat.card_eq_fintype_card]

/-- In `zfSetTransRulegraph S`, a position is a source iff it does not belong to `⋃₀ S`. -/
theorem zfSetTransRulegraph_isSource_iff (S : ZFSet.{u}) (a : zfSetTransRulegraph S) :
    (zfSetTransRulegraph S).digraph.IsSource a ↔ (zfSetTransEquiv S a).1 ∉ ⋃₀ S := by
  rw [Digraph.isSource_iff, ZFSet.mem_sUnion]
  constructor
  · rintro h ⟨z, hzS, haz⟩
    exact h ((zfSetTransEquiv S).symm ⟨z, hzS⟩)
      (by rw [zfSetTransRulegraph_adj_iff, Equiv.apply_symm_apply]; exact haz)
  · intro h b hba
    exact h ⟨(zfSetTransEquiv S b).1, (zfSetTransEquiv S b).2,
      (zfSetTransRulegraph_adj_iff S b a).mp hba⟩

private lemma zfSetTransRulegraph_sourceCount (S : ZFSet.{0}) :
    (zfSetTransRulegraph S).sourceCount = Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) := by
  let e : {a : zfSetTransRulegraph S // (zfSetTransRulegraph S).digraph.IsSource a} ≃
      ↥(S \ ⋃₀ S : Set ZFSet.{0}) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨(zfSetTransEquiv S a).1, (zfSetTransEquiv S a).2,
        (zfSetTransRulegraph_isSource_iff S a).mp ha⟩
      invFun := fun ⟨x, hxS, hxn⟩ ↦ ⟨(zfSetTransEquiv S).symm ⟨x, hxS⟩,
        (zfSetTransRulegraph_isSource_iff S _).mpr (by simpa using hxn)⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext ((zfSetTransEquiv S).symm_apply_apply a)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp) }
  exact Nat.card_congr e

/-- `\hat{e}_n` equals the number of finite transitive `ZFSet`s of cardinality `n`. -/
theorem eHat_eq_card_transitive_sets (n : ℕ) :
    eHat n = Nat.card {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n} :=
  Nat.card_congr (simpleRulegraphSizeClassEquivTransSet n)

/-- `\hat{e}_{n,s}` equals the number of finite transitive `ZFSet`s `S` of cardinality `n` with
`Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = s`. -/
theorem eHatS_eq_card_transitive_sets_sources (n s : ℕ) :
    eHatS n s = Nat.card {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n ∧
      Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = s} := by
  let e : {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s} ≃
      {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n ∧
        Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = s} :=
    { toFun := fun ⟨C, hC⟩ ↦
        let S := simpleRulegraphSizeClassEquivTransSet n C
        ⟨S.1, S.2.1, S.2.2.1, S.2.2.2, by
          have hiso : (simpleRulegraphSizeClassEquivTransSet n).symm S = C :=
            (simpleRulegraphSizeClassEquivTransSet n).symm_apply_apply C
          have hsrc : (zfSetTransRulegraph S.1).sourceCount = C.sourceCount := by
            have h := congrArg SimpleRulegraphSizeClass.sourceCount hiso
            exact h
          rw [← zfSetTransRulegraph_sourceCount, hsrc, hC]⟩
      invFun := fun ⟨S, hS, hfin, hcard, hsrc⟩ ↦
        ⟨Quotient.mk (simpleRulegraphSizeSetoid.{0} n)
          ⟨zfSetTransRulegraph S, zfSetTransRulegraph_isSimple hS,
            @Equiv.finite_iff _ _ (zfSetTransEquiv S) |>.mpr hfin,
            (Nat.card_congr (zfSetTransEquiv S)).trans hcard⟩, by
          rw [SimpleRulegraphSizeClass.sourceCount_mk, zfSetTransRulegraph_sourceCount, hsrc]⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext ((simpleRulegraphSizeClassEquivTransSet n).left_inv C)
      right_inv := fun ⟨S, hS, hfin, hcard, _⟩ ↦ by
        apply Subtype.ext
        exact congrArg (fun x ↦ x.1)
          ((simpleRulegraphSizeClassEquivTransSet n).apply_symm_apply ⟨S, hS, hfin, hcard⟩) }
  exact Nat.card_congr e

/-- Base case `\hat{e}_{0,0} = 1`. -/
theorem eHatS_zero_zero : eHatS 0 0 = 1 := by
  rw [eHatS_eq_card_transitive_sets_sources]
  have hsub : Subsingleton {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = 0 ∧
      Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = 0} := ⟨fun ⟨S₁, _, hfin₁, hc₁, _⟩
      ⟨S₂, _, hfin₂, hc₂, _⟩ ↦ by
    have he₁ : S₁ = ∅ := (ZFSet.eq_empty S₁).mpr fun x hx ↦ by
      have : Finite S₁ := hfin₁
      have hpos : 0 < Nat.card S₁ := Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, this⟩
      omega
    have he₂ : S₂ = ∅ := (ZFSet.eq_empty S₂).mpr fun x hx ↦ by
      have : Finite S₂ := hfin₂
      have hpos : 0 < Nat.card S₂ := Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, this⟩
      omega
    exact Subtype.ext (he₁.trans he₂.symm)⟩
  have : IsEmpty ↥(∅ : ZFSet.{0}) := ⟨fun ⟨_, h⟩ ↦ ZFSet.notMem_empty _ h⟩
  have hne : Nonempty {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = 0 ∧
      Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = 0} :=
    ⟨⟨∅, fun _ h ↦ (ZFSet.notMem_empty _ h).elim, inferInstance,
      @Nat.card_of_isEmpty _ this,
      @Nat.card_of_isEmpty _ ⟨fun ⟨_, h, _⟩ ↦ ZFSet.notMem_empty _ h⟩⟩⟩
  exact Nat.card_unique

/-- Base case `\hat{e}_{0, s+1} = 0`. -/
theorem eHatS_zero_succ (s : ℕ) : eHatS 0 (s + 1) = 0 := by
  have he : IsEmpty {C : SimpleRulegraphSizeClass.{0} 0 // C.sourceCount = s + 1} :=
    ⟨fun ⟨C, hC⟩ ↦ by have := C.sourceCount_le; omega⟩
  rw [eHatS]; exact @Nat.card_of_isEmpty _ he

/-- When `n < s`, `\hat{e}_{n, s} = 0`. -/
theorem eHatS_eq_zero_of_lt {n s : ℕ} (h : n < s) : eHatS n s = 0 := by
  have he : IsEmpty {C : SimpleRulegraphSizeClass.{0} n // C.sourceCount = s} :=
    ⟨fun ⟨C, hC⟩ ↦ by have := C.sourceCount_le; omega⟩
  rw [eHatS]; exact @Nat.card_of_isEmpty _ he

/-- Every nonempty finite simple rulegraph has at least one source, so `\hat{e}_{n+1, 0} = 0`. -/
theorem eHatS_succ_zero (n : ℕ) : eHatS (n + 1) 0 = 0 := by
  have he : IsEmpty {C : SimpleRulegraphSizeClass.{0} (n + 1) // C.sourceCount = 0} :=
    ⟨fun ⟨C, hC⟩ ↦ by
      obtain ⟨⟨R, _, hfin, hcard⟩, rfl⟩ := Quotient.exists_rep C
      have : Finite R := hfin
      have : Nonempty R := (Nat.card_pos_iff.mp (by omega)).1
      have hpos := R.sourceCount_pos
      change R.sourceCount = 0 at hC; omega⟩
  rw [eHatS]; exact @Nat.card_of_isEmpty _ he

/-- Base case `\hat{e}_0 = 1`. -/
theorem eHat_zero : eHat 0 = 1 := by
  rw [eHat_eq_sum_eHatS, Finset.range_one, Finset.sum_singleton, eHatS_zero_zero]

end TransitiveSetSizeBridge

/-! ### 3. Source-removal bijection and inclusion-exclusion recurrence -/

section Recurrence

private noncomputable def zfToFinset (x : ZFSet.{0}) (hx : (x : Set ZFSet.{0}).Finite) :
    Finset ZFSet.{0} := hx.toFinset

@[simp] private lemma mem_zfToFinset {x y : ZFSet.{0}} {hx : (x : Set ZFSet.{0}).Finite} :
    y ∈ zfToFinset x hx ↔ y ∈ x := hx.mem_toFinset

private lemma card_zfToFinset {x : ZFSet.{0}} (hx : (x : Set ZFSet.{0}).Finite) :
    (zfToFinset x hx).card = Nat.card x := by
  classical
  have : Finite x := Set.finite_coe_iff.mp hx
  let e : zfToFinset x hx ≃ x :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, mem_zfToFinset.mp ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, mem_zfToFinset.mpr ha⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.card_coe (zfToFinset x hx), ← Nat.card_eq_fintype_card, Nat.card_congr e]

private noncomputable def finsetToZF (A : Finset ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun x : A ↦ x.1)

@[simp] private lemma mem_finsetToZF {A : Finset ZFSet.{0}} {y : ZFSet.{0}} :
    y ∈ finsetToZF A ↔ y ∈ A := by
  rw [finsetToZF, ZFSet.mem_range]
  exact ⟨fun ⟨⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

private lemma finsetToZF_zfToFinset {x : ZFSet.{0}} {hx : (x : Set ZFSet.{0}).Finite} :
    finsetToZF (zfToFinset x hx) = x := by ext y; simp

private lemma finsetToZF_inj : Function.Injective finsetToZF := fun A B hAB ↦ by
  ext y; rw [← mem_finsetToZF (A := A), ← mem_finsetToZF (A := B), hAB]

private lemma finite_coe_of_isTransitive_subset {S x : ZFSet.{0}}
    (hfin : (S : Set ZFSet.{0}).Finite) (hsub : x ⊆ S) : (x : Set ZFSet.{0}).Finite :=
  hfin.subset (ZFSet.coe_subset_coe.mpr hsub)

private lemma finite_coe_powerset {x : ZFSet.{0}} (hx : (x : Set ZFSet.{0}).Finite) :
    (x.powerset : Set ZFSet.{0}).Finite := by
  classical
  have hsub : (x.powerset : Set ZFSet.{0}) ⊆
      Set.range (fun A : (zfToFinset x hx).powerset ↦ finsetToZF A.1) := by
    intro y hy
    have hyx : y ⊆ x := ZFSet.mem_powerset.mp hy
    refine ⟨⟨zfToFinset y (finite_coe_of_isTransitive_subset hx hyx),
      Finset.mem_powerset.mpr fun _ hz ↦ mem_zfToFinset.mpr (hyx (mem_zfToFinset.mp hz))⟩,
      finsetToZF_zfToFinset⟩
  exact (Set.finite_range _).subset hsub

private lemma sUnion_subset_of_isTransitive {S : ZFSet.{u}} (hS : S.IsTransitive) :
    ⋃₀ S ⊆ S := fun _ hy ↦ by
  obtain ⟨z, hzS, hyz⟩ := ZFSet.mem_sUnion.mp hy
  exact hS.subset_of_mem hzS hyz

private lemma isTransitive_sUnion {S : ZFSet.{u}} (hS : S.IsTransitive) :
    (⋃₀ S).IsTransitive := fun _ hy _ hxy ↦
  ZFSet.mem_sUnion_of_mem hxy (sUnion_subset_of_isTransitive hS hy)

private lemma mem_sdiff_sUnion_subset_sUnion {S u : ZFSet.{u}}
    (hu : u ∈ S \ ⋃₀ S) : u ⊆ ⋃₀ S := fun _ hx ↦
  ZFSet.mem_sUnion_of_mem hx (ZFSet.mem_sdiff.mp hu).1

private lemma mem_sUnion_union_iff {x y z : ZFSet.{u}} :
    z ∈ ⋃₀ (x ∪ y) ↔ z ∈ ⋃₀ x ∨ z ∈ ⋃₀ y := by
  simp only [ZFSet.mem_sUnion, ZFSet.mem_union]
  constructor
  · rintro ⟨w, hw | hw, hzw⟩
    · exact .inl ⟨w, hw, hzw⟩
    · exact .inr ⟨w, hw, hzw⟩
  · rintro (⟨w, hw, hzw⟩ | ⟨w, hw, hzw⟩)
    · exact ⟨w, .inl hw, hzw⟩
    · exact ⟨w, .inr hw, hzw⟩

private noncomputable def candidateExtensions (S' : ZFSet.{0}) (hfin : Finite S') :
    Finset ZFSet.{0} :=
  zfToFinset (S'.powerset \ S')
    (by rw [ZFSet.coe_sdiff]; exact (finite_coe_powerset (Set.finite_coe_iff.mpr hfin)).sdiff)

@[simp] private lemma mem_candidateExtensions {S' : ZFSet.{0}} {hfin : Finite S'}
    {u : ZFSet.{0}} : u ∈ candidateExtensions S' hfin ↔ u ⊆ S' ∧ u ∉ S' := by
  rw [candidateExtensions, mem_zfToFinset, ZFSet.mem_sdiff, ZFSet.mem_powerset]

private noncomputable def sourcesFinset (S' : ZFSet.{0}) (hfin : Finite S') : Finset ZFSet.{0} :=
  zfToFinset (S' \ ⋃₀ S')
    (by rw [ZFSet.coe_sdiff]; exact Set.Finite.sdiff (Set.finite_coe_iff.mpr hfin))

@[simp] private lemma mem_sourcesFinset {S' : ZFSet.{0}} {hfin : Finite S'} {w : ZFSet.{0}} :
    w ∈ sourcesFinset S' hfin ↔ w ∈ S' ∧ w ∉ ⋃₀ S' := by
  rw [sourcesFinset, mem_zfToFinset, ZFSet.mem_sdiff]

private lemma card_sourcesFinset {S' : ZFSet.{0}} {hfin : Finite S'} :
    (sourcesFinset S' hfin).card = Nat.card ↥(S' \ ⋃₀ S' : Set ZFSet.{0}) := by
  classical
  let e : sourcesFinset S' hfin ≃ ↥(S' \ ⋃₀ S' : Set ZFSet.{0}) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_sourcesFinset.mp hx).1, (mem_sourcesFinset.mp hx).2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, mem_sourcesFinset.mpr ⟨hx.1, hx.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact Nat.card_congr e

private lemma finite_coe_finsetToZF (F : Finset ZFSet.{0}) :
    (finsetToZF F : Set ZFSet.{0}).Finite := by
  refine (Set.finite_range fun a : F ↦ a.1).subset fun y hy ↦ ?_
  have hyF : y ∈ F := mem_finsetToZF.mp hy
  exact ⟨⟨y, hyF⟩, rfl⟩

private lemma zfSetPair_ext {n s : ℕ}
    {p q : Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ Finite S' ∧ Nat.card S' = n - s},
      {F : Finset ZFSet.{0} //
        F ∈ (candidateExtensions S'.1 S'.2.2.1).powersetCard s ∧
        ∀ w ∈ sourcesFinset S'.1 S'.2.2.1, ∃ u ∈ F, w ∈ u}}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨⟨S₁, _⟩, ⟨F₁, _⟩⟩; rcases q with ⟨⟨S₂, _⟩, ⟨F₂, _⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private noncomputable def sourceRemovalEquiv {n s : ℕ} (hsn : s ≤ n) :
    {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n ∧
        Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = s} ≃
      Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ Finite S' ∧ Nat.card S' = n - s},
        {F : Finset ZFSet.{0} //
          F ∈ (candidateExtensions S'.1 S'.2.2.1).powersetCard s ∧
          ∀ w ∈ sourcesFinset S'.1 S'.2.2.1, ∃ u ∈ F, w ∈ u} where
  toFun := fun ⟨S, hS, hfinS, hcardS, hsrcS⟩ ↦
    let hfinCoe : (S : Set ZFSet.{0}).Finite := Set.finite_coe_iff.mpr hfinS
    let S' := ⋃₀ S
    have hS'_sub : S' ⊆ S := sUnion_subset_of_isTransitive hS
    have hS'_trans : S'.IsTransitive := isTransitive_sUnion hS
    have hfinCoe' : (S' : Set ZFSet.{0}).Finite := finite_coe_of_isTransitive_subset hfinCoe hS'_sub
    have hfin' : Finite S' := Set.finite_coe_iff.mp hfinCoe'
    let F := sourcesFinset S hfinS
    have hF_card : F.card = s := by rw [card_sourcesFinset, hsrcS]
    have hS'_card : Nat.card S' = n - s := by
      classical
      let e : zfToFinset S' hfinCoe' ⊕ F ≃ S :=
        { toFun := fun | .inl a => ⟨a.1, hS'_sub (mem_zfToFinset.mp a.2)⟩
                       | .inr b => ⟨b.1, (mem_sourcesFinset.mp b.2).1⟩
          invFun := fun a ↦ if h : a.1 ∈ S' then .inl ⟨a.1, mem_zfToFinset.mpr h⟩
            else .inr ⟨a.1, mem_sourcesFinset.mpr ⟨a.2, h⟩⟩
          left_inv := fun
            | .inl ⟨a, ha⟩ => by simp [mem_zfToFinset.mp ha]
            | .inr ⟨b, hb⟩ => by
              dsimp only; split_ifs with h
              · exact ((mem_sourcesFinset.mp hb).2 h).elim
              · rfl
          right_inv := fun a ↦ by by_cases h : a.1 ∈ S' <;> simp [h] }
      have := Nat.card_congr e
      rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Fintype.card_coe, card_zfToFinset hfinCoe', hF_card, hcardS] at this
      omega
    ⟨⟨S', hS'_trans, hfin', hS'_card⟩, ⟨F, Finset.mem_powersetCard.mpr ⟨fun u hu ↦ by
        rw [mem_candidateExtensions]; exact ⟨mem_sdiff_sUnion_subset_sUnion
          (ZFSet.mem_sdiff.mpr (mem_sourcesFinset.mp hu)), (mem_sourcesFinset.mp hu).2⟩, hF_card⟩,
      fun w hw ↦ by
        rw [mem_sourcesFinset] at hw
        obtain ⟨u, huS, hwu⟩ := ZFSet.mem_sUnion.mp hw.1
        refine ⟨u, mem_sourcesFinset.mpr ⟨huS, fun huS' ↦ hw.2 ?_⟩, hwu⟩
        exact ZFSet.mem_sUnion_of_mem hwu huS'⟩⟩
  invFun := fun ⟨⟨S', hS', hfin', hcard'⟩, ⟨F, hF_mem, hF_cov⟩⟩ ↦
    let hfinCoe' : (S' : Set ZFSet.{0}).Finite := Set.finite_coe_iff.mpr hfin'
    let S := S' ∪ finsetToZF F
    have hF_sub : F ⊆ candidateExtensions S' hfin' := (Finset.mem_powersetCard.mp hF_mem).1
    have hF_card : F.card = s := (Finset.mem_powersetCard.mp hF_mem).2
    have hS_trans : S.IsTransitive := fun _ hy _ hxy ↦ by
      rcases ZFSet.mem_union.mp hy with hyS' | hyF
      · exact ZFSet.mem_union.mpr (.inl (hS'.mem_trans hxy hyS'))
      · exact ZFSet.mem_union.mpr (.inl ((mem_candidateExtensions.mp
          (hF_sub (mem_finsetToZF.mp hyF))).1 hxy))
    have hfinCoe : (S : Set ZFSet.{0}).Finite := by
      have hcoe : (S : Set ZFSet.{0}) = ↑S' ∪ ↑(finsetToZF F) := by ext; simp [S]
      rw [hcoe]; exact hfinCoe'.union (finite_coe_finsetToZF F)
    have hfinS : Finite S := Set.finite_coe_iff.mpr hfinCoe
    have hsU : ⋃₀ S = S' := by
      ext x; rw [mem_sUnion_union_iff]; constructor
      · rintro (hx | hx)
        · exact sUnion_subset_of_isTransitive hS' hx
        · obtain ⟨u, huF, hxu⟩ := ZFSet.mem_sUnion.mp hx
          exact (mem_candidateExtensions.mp (hF_sub (mem_finsetToZF.mp huF))).1 hxu
      · intro hxS'
        by_cases hxU : x ∈ ⋃₀ S'
        · exact .inl hxU
        · right; obtain ⟨u, huF, hxu⟩ := hF_cov x (mem_sourcesFinset.mpr ⟨hxS', hxU⟩)
          exact ZFSet.mem_sUnion_of_mem hxu (mem_finsetToZF.mpr huF)
    have hcardS : Nat.card S = n := by
      classical
      let e : zfToFinset S' hfinCoe' ⊕ F ≃ S :=
        { toFun := fun | .inl a => ⟨a.1, ZFSet.mem_union.mpr (.inl (mem_zfToFinset.mp a.2))⟩
                       | .inr b => ⟨b.1, ZFSet.mem_union.mpr (.inr (mem_finsetToZF.mpr b.2))⟩
          invFun := fun a ↦ if h : a.1 ∈ S' then .inl ⟨a.1, mem_zfToFinset.mpr h⟩
            else .inr ⟨a.1, mem_finsetToZF.mp ((ZFSet.mem_union.mp a.2).resolve_left h)⟩
          left_inv := fun
            | .inl ⟨a, ha⟩ => by simp [mem_zfToFinset.mp ha]
            | .inr ⟨b, hb⟩ => by
              dsimp only; split_ifs with h
              · exact ((mem_candidateExtensions.mp (hF_sub hb)).2 h).elim
              · rfl
          right_inv := fun a ↦ by by_cases h : a.1 ∈ S' <;> simp [h] }
      rw [← Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Fintype.card_coe, card_zfToFinset hfinCoe', hcard', hF_card]
      omega
    have hsrcS : Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = s := by
      classical
      let e : F ≃ ↥(S \ ⋃₀ S : Set ZFSet.{0}) :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u, ZFSet.mem_union.mpr (.inr (mem_finsetToZF.mpr hu)),
            by rw [hsU]; exact (mem_candidateExtensions.mp (hF_sub hu)).2⟩
          invFun := fun ⟨u, huS, hun⟩ ↦ by
            rw [hsU] at hun
            exact ⟨u, mem_finsetToZF.mp ((ZFSet.mem_union.mp huS).resolve_left hun)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hF_card]
    ⟨S, hS_trans, hfinS, hcardS, hsrcS⟩
  left_inv := fun ⟨S, hS, hfinS, _, _⟩ ↦ by
    apply Subtype.ext; ext x
    simp only [ZFSet.mem_union, mem_finsetToZF, mem_sourcesFinset]
    exact ⟨fun h ↦ h.elim (fun hx ↦ sUnion_subset_of_isTransitive hS hx) And.left,
      fun hxS ↦ by by_cases hx : x ∈ ⋃₀ S <;> simp [hx, hxS]⟩
  right_inv := fun ⟨⟨S', hS', hfin', hcard'⟩, ⟨F, hF_mem, hF_cov⟩⟩ ↦ by
    classical
    let hfinCoe' : (S' : Set ZFSet.{0}).Finite := Set.finite_coe_iff.mpr hfin'
    have hF_sub := (Finset.mem_powersetCard.mp hF_mem).1
    have hsU : ⋃₀ (S' ∪ finsetToZF F) = S' := by
      ext x; rw [mem_sUnion_union_iff]; constructor
      · rintro (hx | hx)
        · exact sUnion_subset_of_isTransitive hS' hx
        · obtain ⟨u, huF, hxu⟩ := ZFSet.mem_sUnion.mp hx
          exact (mem_candidateExtensions.mp (hF_sub (mem_finsetToZF.mp huF))).1 hxu
      · intro hxS'
        by_cases hxU : x ∈ ⋃₀ S'
        · exact .inl hxU
        · right; obtain ⟨u, huF, hxu⟩ := hF_cov x (mem_sourcesFinset.mpr ⟨hxS', hxU⟩)
          exact ZFSet.mem_sUnion_of_mem hxu (mem_finsetToZF.mpr huF)
    have hfinCoeU : (↑(S' ∪ finsetToZF F) : Set ZFSet.{0}).Finite := by
      have hcoe : (↑(S' ∪ finsetToZF F) : Set ZFSet.{0}) = ↑S' ∪ ↑(finsetToZF F) := by ext; simp
      rw [hcoe]; exact hfinCoe'.union (finite_coe_finsetToZF F)
    have hfinU : Finite ↥(S' ∪ finsetToZF F) := Set.finite_coe_iff.mp hfinCoeU
    have hF_eq : sourcesFinset (S' ∪ finsetToZF F) hfinU = F := by
      ext x; rw [mem_sourcesFinset, hsU, ZFSet.mem_union, mem_finsetToZF]
      exact ⟨fun ⟨hx, hxn⟩ ↦ hx.resolve_left hxn,
        fun hxF ↦ ⟨.inr hxF, (mem_candidateExtensions.mp (hF_sub hxF)).2⟩⟩
    exact zfSetPair_ext hsU hF_eq

private lemma sum_powerset_neg_one_pow {α : Type*} (T : Finset α) :
    (∑ J ∈ T.powerset, (-1 : ℤ) ^ J.card) = if T.card = 0 then 1 else 0 := by
  classical
  have hprod : (∏ _ ∈ T, (1 + (-1 : ℤ))) = ∑ J ∈ T.powerset, ∏ _ ∈ J, (-1 : ℤ) :=
    Finset.prod_one_add T
  have h1 : (∑ J ∈ T.powerset, ∏ _ ∈ J, (-1 : ℤ)) = ∑ J ∈ T.powerset, (-1 : ℤ) ^ J.card :=
    Finset.sum_congr rfl fun J _ ↦ by simp [Finset.prod_const]
  rw [← h1, ← hprod]
  simp only [add_neg_cancel, Finset.prod_const, zero_pow_eq]

private lemma card_filter_forall_hit {α β : Type*} (W : Finset α) (B : Finset β)
    (hit : α → β → Prop) [DecidableRel hit] :
    ((B.filter fun b ↦ ∀ w ∈ W, hit w b).card : ℤ) =
      ∑ J ∈ W.powerset, (-1 : ℤ) ^ J.card *
        ((B.filter fun b ↦ ∀ w ∈ J, ¬ hit w b).card : ℤ) := by
  classical
  have hrhs : (∑ J ∈ W.powerset, (-1 : ℤ) ^ J.card *
      ((B.filter fun b ↦ ∀ w ∈ J, ¬ hit w b).card : ℤ)) =
      ∑ J ∈ W.powerset, ∑ b ∈ B,
        (if ∀ w ∈ J, ¬ hit w b then (-1 : ℤ) ^ J.card else 0) := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.card_filter]; push_cast
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hrhs, Finset.sum_comm]
  have hlhs : ((B.filter fun b ↦ ∀ w ∈ W, hit w b).card : ℤ) =
      ∑ b ∈ B, (if (W.filter fun w ↦ ¬ hit w b).card = 0 then (1 : ℤ) else 0) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rw [hlhs]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let miss := W.filter (fun w ↦ ¬ hit w b)
  have hmiss : (∑ J ∈ W.powerset, if ∀ w ∈ J, ¬ hit w b then (-1 : ℤ) ^ J.card else 0) =
      ∑ J ∈ miss.powerset, (-1 : ℤ) ^ J.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext J; simp only [Finset.mem_filter, Finset.mem_powerset, miss]
      exact ⟨fun ⟨hJW, hJ⟩ w hwJ ↦ Finset.mem_filter.mpr ⟨hJW hwJ, hJ w hwJ⟩,
        fun hJ ↦ ⟨fun w hw ↦ (Finset.mem_filter.mp (hJ hw)).1,
          fun w hw ↦ (Finset.mem_filter.mp (hJ hw)).2⟩⟩) fun _ _ ↦ rfl
  rw [hmiss, sum_powerset_neg_one_pow]

private lemma sum_powerset_card_fn {α : Type*} (W : Finset α) (f : ℕ → ℤ) :
    (∑ J ∈ W.powerset, f J.card) =
      ∑ j ∈ Finset.range (W.card + 1), (W.card.choose j : ℤ) * f j := by
  classical
  have hmaps : ∀ J ∈ W.powerset, J.card ∈ Finset.range (W.card + 1) := fun J hJ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hJ)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter]
  rw [Finset.sum_congr rfl fun J hJ ↦ congrArg f (Finset.mem_powersetCard.mp hJ).2,
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma card_avoid_candidateExtensions {S' : ZFSet.{0}} (hS' : S'.IsTransitive)
    (hfin : Finite S') {J : Finset ZFSet.{0}} (hJ : J ⊆ sourcesFinset S' hfin)
    [DecidablePred fun u : ZFSet.{0} ↦ ∀ w ∈ J, w ∉ u] :
    ((candidateExtensions S' hfin).filter fun u ↦ ∀ w ∈ J, w ∉ u).card =
      2 ^ ((zfToFinset S' (Set.finite_coe_iff.mpr hfin)).card - J.card) -
        (zfToFinset S' (Set.finite_coe_iff.mpr hfin)).card := by
  classical
  have hfinCoe : (S' : Set ZFSet.{0}).Finite := Set.finite_coe_iff.mpr hfin
  let FJ := zfToFinset S' hfinCoe \ J
  have hJ_sub_S' : J ⊆ zfToFinset S' hfinCoe := fun w hw ↦
    mem_zfToFinset.mpr (mem_sourcesFinset.mp (hJ hw)).1
  have hFJ_card : FJ.card = (zfToFinset S' hfinCoe).card - J.card :=
    Finset.card_sdiff_of_subset hJ_sub_S'
  let allFJ := FJ.powerset.image finsetToZF
  let imgS' := zfToFinset S' hfinCoe
  have hS'_sub_allFJ : imgS' ⊆ allFJ := fun y hy ↦ by
    have hyS' : y ∈ S' := mem_zfToFinset.mp hy
    refine Finset.mem_image.mpr ⟨zfToFinset y (finite_coe_of_isTransitive_subset hfinCoe
      (fun _ hx ↦ hS'.mem_trans hx hyS')), Finset.mem_powerset.mpr fun z hz ↦ ?_,
      finsetToZF_zfToFinset⟩
    have hzy : z ∈ y := mem_zfToFinset.mp hz
    exact Finset.mem_sdiff.mpr ⟨mem_zfToFinset.mpr (hS'.mem_trans hzy hyS'),
      fun hzJ ↦ (mem_sourcesFinset.mp (hJ hzJ)).2 (ZFSet.mem_sUnion_of_mem hzy hyS')⟩
  have hfilt_eq : ((candidateExtensions S' hfin).filter fun u ↦ ∀ w ∈ J, w ∉ u) =
      allFJ \ imgS' := by
    ext u
    simp only [Finset.mem_filter, mem_candidateExtensions, Finset.mem_sdiff]
    dsimp only [allFJ, imgS']
    simp only [Finset.mem_image, Finset.mem_powerset, mem_zfToFinset]
    constructor
    · rintro ⟨⟨huS', hun⟩, huJ⟩
      refine ⟨⟨zfToFinset u (finite_coe_of_isTransitive_subset hfinCoe huS'), fun z hz ↦ ?_,
        finsetToZF_zfToFinset⟩, hun⟩
      exact Finset.mem_sdiff.mpr ⟨mem_zfToFinset.mpr (huS' (mem_zfToFinset.mp hz)),
        fun hzJ ↦ huJ z hzJ (mem_zfToFinset.mp hz)⟩
    · rintro ⟨⟨A, hAFJ, rfl⟩, hun⟩
      refine ⟨⟨fun z hz ↦ mem_zfToFinset.mp (Finset.mem_sdiff.mp (hAFJ (mem_finsetToZF.mp hz))).1,
        hun⟩, fun w hwJ hwu ↦ ?_⟩
      exact (Finset.mem_sdiff.mp (hAFJ (mem_finsetToZF.mp hwu))).2 hwJ
  rw [hfilt_eq, Finset.card_sdiff_of_subset hS'_sub_allFJ,
    Finset.card_image_of_injective _ finsetToZF_inj, Finset.card_powerset, hFJ_card]

private lemma card_covering_extensions {n s : ℕ}
    (S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ Finite S' ∧ Nat.card S' = n - s}) :
    (Nat.card {F : Finset ZFSet.{0} //
        F ∈ (candidateExtensions S'.1 S'.2.2.1).powersetCard s ∧
        ∀ w ∈ sourcesFinset S'.1 S'.2.2.1, ∃ u ∈ F, w ∈ u} : ℤ) =
      ∑ j ∈ Finset.range (Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0}) + 1),
        (-1 : ℤ) ^ j * ((Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0})).choose j : ℤ) *
          ((2 ^ (n - s - j) - (n - s)).choose s : ℤ) := by
  classical
  let hfinCoe' : (S'.1 : Set ZFSet.{0}).Finite := Set.finite_coe_iff.mpr S'.2.2.1
  let U := candidateExtensions S'.1 S'.2.2.1
  let W := sourcesFinset S'.1 S'.2.2.1
  let B := U.powersetCard s
  let hit : ZFSet.{0} → Finset ZFSet.{0} → Prop := fun w F ↦ ∃ u ∈ F, w ∈ u
  let e : {F : Finset ZFSet.{0} // F ∈ B ∧ ∀ w ∈ W, hit w F} ≃
      ↥(B.filter fun F ↦ ∀ w ∈ W, hit w F) :=
    ⟨fun ⟨F, hF⟩ ↦ ⟨F, Finset.mem_filter.mpr hF⟩,
      fun ⟨F, hF⟩ ↦ ⟨F, Finset.mem_filter.mp hF⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_filter_forall_hit W B hit]
  have hS'_card : (zfToFinset S'.1 hfinCoe').card = n - s := by
    rw [card_zfToFinset hfinCoe', S'.2.2.2]
  have hJ_card : ∀ J ∈ W.powerset,
      (-1 : ℤ) ^ J.card * ((B.filter fun F ↦ ∀ w ∈ J, ¬ hit w F).card : ℤ) =
        (-1 : ℤ) ^ J.card * ((2 ^ (n - s - J.card) - (n - s)).choose s : ℤ) := by
    intro J hJ
    have hfilt : B.filter (fun F ↦ ∀ w ∈ J, ¬ hit w F) =
        (U.filter fun u ↦ ∀ w ∈ J, w ∉ u).powersetCard s := by
      ext F; simp only [Finset.mem_filter, Finset.mem_powersetCard, B, hit]
      constructor
      · rintro ⟨⟨hFU, hFcard⟩, hFnot⟩
        exact ⟨fun u huF ↦ Finset.mem_filter.mpr ⟨hFU huF, fun w hwJ hwu ↦
          hFnot w hwJ ⟨u, huF, hwu⟩⟩, hFcard⟩
      · rintro ⟨hFfilt, hFcard⟩
        exact ⟨⟨fun u huF ↦ (Finset.mem_filter.mp (hFfilt huF)).1, hFcard⟩,
          fun w hwJ ⟨u, huF, hwu⟩ ↦ (Finset.mem_filter.mp (hFfilt huF)).2 w hwJ hwu⟩
    have havoid := card_avoid_candidateExtensions S'.2.1 S'.2.2.1 (Finset.mem_powerset.mp hJ)
    rw [hfilt, Finset.card_powersetCard]
    congr 2; congr 1; rw [← hS'_card]; exact havoid
  rw [Finset.sum_congr rfl hJ_card,
    sum_powerset_card_fn W (fun j ↦ (-1 : ℤ) ^ j * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ)),
    card_sourcesFinset]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sigma_size_source_ext {n s : ℕ}
    {p q : Σ k : Finset.range (n - s + 1),
      {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ Finite S' ∧ Nat.card S' = n - s} //
        Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0}) = k.1}}
    (hk : p.1.1 = q.1.1) (hS : p.2.1.1 = q.2.1.1) : p = q := by
  have hk' : p.1 = q.1 := Subtype.ext hk
  rcases p with ⟨k₁, ⟨S₁, h₁⟩⟩; rcases q with ⟨k₂, ⟨S₂, h₂⟩⟩
  dsimp only at hk'; subst hk'; congr 1; exact Subtype.ext (Subtype.ext hS)

/-- Inclusion-exclusion recurrence for `\hat{e}_{n, s}` when `s ≤ n`:
`\hat{e}_{n,s} = \sum_{k=0}^{n-s} \hat{e}_{n-s, k} \sum_{j=0}^{k} (-1)^j \binom{k}{j}
\binom{2^{n-s-j} - (n-s)}{s}`. -/
theorem eHatS_recurrence {n s : ℕ} (hsn : s ≤ n) :
    (eHatS n s : ℤ) =
      ∑ k ∈ Finset.range (n - s + 1), (eHatS (n - s) k : ℤ) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ) := by
  classical
  rw [eHatS_eq_card_transitive_sets_sources, Nat.card_congr (sourceRemovalEquiv hsn)]
  let T := {S' : ZFSet.{0} // S'.IsTransitive ∧ Finite S' ∧ Nat.card S' = n - s}
  have : Fintype (SimpleRulegraphSizeClass.{0} (n - s)) := Fintype.ofFinite _
  have : Fintype T := Fintype.ofEquiv (SimpleRulegraphSizeClass.{0} (n - s))
    (simpleRulegraphSizeClassEquivTransSet (n - s))
  let Fset (S' : T) := {F : Finset ZFSet.{0} //
    F ∈ (candidateExtensions S'.1 S'.2.2.1).powersetCard s ∧
    ∀ w ∈ sourcesFinset S'.1 S'.2.2.1, ∃ u ∈ F, w ∈ u}
  have : ∀ S' : T, Finite (Fset S') := fun S' ↦
    Finite.of_injective (fun x : Fset S' ↦
      (⟨x.1, Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp x.2.1).1⟩ :
        (candidateExtensions S'.1 S'.2.2.1).powerset))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
  have : ∀ S' : T, Fintype (Fset S') := fun S' ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  have hsum_T : (∑ S' : T, (Fintype.card (Fset S') : ℤ)) =
      ∑ S' : T, ∑ j ∈ Finset.range (Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0}) + 1),
        (-1 : ℤ) ^ j * ((Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0})).choose j : ℤ) *
          ((2 ^ (n - s - j) - (n - s)).choose s : ℤ) := by
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]; exact card_covering_extensions S'
  rw [hsum_T]
  let srcCard (S' : T) : ℕ := Nat.card ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0})
  have hsrc_le : ∀ S' : T, srcCard S' ≤ n - s := fun S' ↦ by
    have : Finite S'.1 := S'.2.2.1
    have hinj : Function.Injective (fun x : ↥(S'.1 \ ⋃₀ S'.1 : Set ZFSet.{0}) ↦
        (⟨x.1, x.2.1⟩ : S'.1)) := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
    simpa [srcCard, S'.2.2.2] using Nat.card_le_card_of_injective _ hinj
  let ePart : T ≃ Σ k : Finset.range (n - s + 1), {S' : T // srcCard S' = k.1} :=
    { toFun := fun S' ↦ ⟨⟨srcCard S', Finset.mem_range.mpr (Nat.lt_succ_of_le (hsrc_le S'))⟩,
        ⟨S', rfl⟩⟩
      invFun := fun ⟨_, S'⟩ ↦ S'.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hk⟩⟩ ↦ sigma_size_source_ext hk rfl }
  have : ∀ k : Finset.range (n - s + 1), Fintype {S' : T // srcCard S' = k.1} :=
    fun _ ↦ Fintype.ofFinite _
  change (∑ S' : T, ∑ j ∈ Finset.range (srcCard S' + 1), (-1 : ℤ) ^ j *
      ((srcCard S').choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ)) = _
  rw [Fintype.sum_equiv ePart
      (fun S' ↦ ∑ j ∈ Finset.range (srcCard S' + 1), (-1 : ℤ) ^ j *
        ((srcCard S').choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ))
      (fun x ↦ ∑ j ∈ Finset.range (x.1.1 + 1), (-1 : ℤ) ^ j * (x.1.1.choose j : ℤ) *
        ((2 ^ (n - s - j) - (n - s)).choose s : ℤ))
      (fun _ ↦ rfl),
    Fintype.sum_sigma]
  dsimp only
  have hinner : ∀ x : Finset.range (n - s + 1),
      (∑ _ : {S' : T // srcCard S' = x.1}, ∑ j ∈ Finset.range (x.1 + 1),
        (-1 : ℤ) ^ j * (x.1.choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ)) =
      (Nat.card {S' : T // srcCard S' = x.1} : ℤ) * ∑ j ∈ Finset.range (x.1 + 1),
        (-1 : ℤ) ^ j * (x.1.choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ) :=
    fun _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  simp_rw [hinner]
  rw [Finset.sum_coe_sort (Finset.range (n - s + 1))
    (fun k ↦ (Nat.card {S' : T // srcCard S' = k} : ℤ) * ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 ^ (n - s - j) - (n - s)).choose s : ℤ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; congr 1
  have hfib : {S' : T // srcCard S' = k} ≃
      {S : ZFSet.{0} // S.IsTransitive ∧ Finite S ∧ Nat.card S = n - s ∧
        Nat.card ↥(S \ ⋃₀ S : Set ZFSet.{0}) = k} :=
    ⟨fun ⟨⟨S', hS', hfin', hcard'⟩, hk⟩ ↦ ⟨S', hS', hfin', hcard', hk⟩,
      fun ⟨S', hS', hfin', hcard', hk⟩ ↦ ⟨⟨S', hS', hfin', hcard'⟩, hk⟩,
      fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
  rw [eHatS_eq_card_transitive_sets_sources, Nat.card_congr hfib]

end Recurrence

/-! ### 4. Memoized evaluator and Table `cvert` (`n = 1 .. 9`) -/

section ComputableTable

/-- Fast `O(k)` binomial coefficient computed via `Nat.descFactorial`. -/
def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / Nat.factorial k

/-- Equivalence of `fastChoose` and `Nat.choose`. -/
theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Inclusion-exclusion multiplier in `eHatS_recurrence` for parameters `(m, s, k)`. -/
def ieCoeff (m s k : ℕ) : ℤ :=
  (List.range (k + 1)).foldl
    (fun acc j ↦ acc + (if j % 2 = 0 then (1 : ℤ) else -1) *
      (fastChoose k j : ℤ) * (fastChoose (2 ^ (m - j) - m) s : ℤ)) 0

/-- Single DP step computing `\hat{e}_{n,s}` from rows `[n-1, ..., 0]`. -/
def eHatEntry (prevRows : List (List ℕ)) (n s : ℕ) : ℕ :=
  if s = 0 then 0
  else
    let m := n - s
    let prevRow := prevRows.getD (s - 1) []
    ((List.range (m + 1)).foldl
      (fun acc k ↦ acc + (prevRow.getD k 0 : ℤ) * ieCoeff m s k) 0).toNat

/-- Memoized table `[row n, row (n-1), ..., row 0]` where `row i = [eHatS i 0, ..., eHatS i i]`. -/
def eHatTable : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    let prev := eHatTable n
    let row := (List.range (n + 2)).map (eHatEntry prev (n + 1))
    row :: prev

/-- Computable DP evaluator for `\hat{e}_{n,s}`. -/
def eHatRec (n s : ℕ) : ℕ := ((eHatTable n).headD []).getD s 0

/-- Computable DP evaluator for `\hat{e}_n`. -/
def eHatTotalRec (n : ℕ) : ℕ := ((eHatTable n).headD []).sum

private lemma list_foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, List.sum_cons, add_assoc]

private lemma list_range_map_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma ieCoeff_eq_sum (m s k : ℕ) :
    ieCoeff m s k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 ^ (m - j) - m).choose s : ℤ) := by
  rw [ieCoeff, list_foldl_add_eq_sum, zero_add, list_range_map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fastChoose_eq_choose, fastChoose_eq_choose]
  have hsign : (if j % 2 = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ j := by
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · simp [Nat.mul_mod_right, pow_mul]
    · simp [pow_add, pow_mul]
  rw [hsign]

private lemma eHatTable_spec (N : ℕ) :
    (eHatTable N).length = N + 1 ∧
      ∀ i ≤ N, (eHatTable N)[N - i]? = some ((List.range (i + 1)).map (eHatS i)) := by
  induction N with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [eHatTable, eHatS_zero_zero]
  | succ n ih =>
    rcases ih with ⟨hlen, hget⟩
    refine ⟨by simp [eHatTable, hlen], fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp only [Nat.sub_self, eHatTable, List.getElem?_cons_zero, Option.some.injEq]
      refine List.ext_getElem (by simp) fun s hs₁ hs₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      have hs_le : s ≤ n + 1 := by
        rw [List.length_map, List.length_range] at hs₁; exact Nat.lt_succ_iff.mp hs₁
      dsimp only [eHatEntry]
      split_ifs with hs0
      · subst hs0; exact eHatS_succ_zero n |>.symm
      · let m := n + 1 - s
        have hm_le : m ≤ n := by omega
        have hprev_eq : (eHatTable n).getD (s - 1) [] = (List.range (m + 1)).map (eHatS m) := by
          have hidx : n - m = s - 1 := by omega
          have hsome := hget m hm_le
          rw [hidx] at hsome
          simp [List.getD, hsome]
        have hsum_fold : ((List.range (m + 1)).foldl
            (fun acc k ↦ acc + (((eHatTable n).getD (s - 1) []).getD k 0 : ℤ) *
              ieCoeff m s k) 0) = (eHatS (n + 1) s : ℤ) := by
          rw [list_foldl_add_eq_sum, zero_add, hprev_eq, list_range_map_sum]
          have hLHS : ∑ k ∈ Finset.range (m + 1),
              (((List.range (m + 1)).map (eHatS m)).getD k 0 : ℤ) * ieCoeff m s k =
              ∑ k ∈ Finset.range (m + 1), (eHatS m k : ℤ) *
                ∑ j ∈ Finset.range (k + 1),
                  (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 ^ (m - j) - m).choose s : ℤ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < m + 1 := Finset.mem_range.mp hk
            have hkget : ((List.range (m + 1)).map (eHatS m)).getD k 0 = eHatS m k := by
              simp [List.getD, hk_lt]
            rw [hkget, ieCoeff_eq_sum]
          rw [hLHS]; exact (eHatS_recurrence hs_le).symm
        dsimp only [m] at hsum_fold
        rw [hsum_fold, Int.toNat_natCast]
    · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hlt
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, eHatTable, List.getElem?_cons_succ]
      exact hget i hi_le

/-- Correctness of `eHatRec`: `eHatS n s = eHatRec n s` for all `n` and `s`. -/
theorem eHatS_eq_eHatRec (n s : ℕ) : eHatS n s = eHatRec n s := by
  have hhead : (eHatTable n).headD [] = (List.range (n + 1)).map (eHatS n) := by
    have h0 := (eHatTable_spec n).2 n le_rfl
    rw [Nat.sub_self] at h0
    cases ht : eHatTable n with
    | nil => simp [ht] at h0
    | cons r rs => simp [ht] at h0; simp [List.headD, h0]
  rw [eHatRec, hhead]
  by_cases hs : s < n + 1
  · simp [List.getD, hs]
  · have hlt : n < s := by omega
    rw [eHatS_eq_zero_of_lt hlt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using hs)]
    rfl

/-- Correctness of `eHatTotalRec`: `eHat n = eHatTotalRec n` for all `n`. -/
theorem eHat_eq_eHatTotalRec (n : ℕ) : eHat n = eHatTotalRec n := by
  have hhead : (eHatTable n).headD [] = (List.range (n + 1)).map (eHatS n) := by
    have h0 := (eHatTable_spec n).2 n le_rfl
    rw [Nat.sub_self] at h0
    cases ht : eHatTable n with
    | nil => simp [ht] at h0
    | cons r rs => simp [ht] at h0; simp [List.headD, h0]
  rw [eHatTotalRec, hhead, eHat_eq_sum_eHatS, list_range_map_sum]

private theorem table_cvert_rec_values :
    (eHatTotalRec 1 = 1 ∧ eHatTotalRec 2 = 1 ∧ eHatTotalRec 3 = 2 ∧
     eHatTotalRec 4 = 9 ∧ eHatTotalRec 5 = 88 ∧ eHatTotalRec 6 = 1802 ∧
     eHatTotalRec 7 = 75598 ∧ eHatTotalRec 8 = 6421599 ∧ eHatTotalRec 9 = 1097780312) ∧
    (eHatRec 1 1 = 1 ∧ eHatRec 2 1 = 1 ∧ eHatRec 3 1 = 2 ∧
     eHatRec 4 1 = 8 ∧ eHatRec 5 1 = 68 ∧ eHatRec 6 1 = 1248 ∧
     eHatRec 7 1 = 48640 ∧ eHatRec 8 1 = 3944336 ∧ eHatRec 9 1 = 655539168) := by
  decide

/-- Every entry of Table `cvert` (`1 ≤ n ≤ 9`) for simple rulegraphs (`eHat n`) and simple
gamegraphs (`eHatS n 1`). -/
theorem table_cvert_values :
    (eHat 1 = 1 ∧ eHat 2 = 1 ∧ eHat 3 = 2 ∧ eHat 4 = 9 ∧ eHat 5 = 88 ∧
     eHat 6 = 1802 ∧ eHat 7 = 75598 ∧ eHat 8 = 6421599 ∧ eHat 9 = 1097780312) ∧
    (eHatS 1 1 = 1 ∧ eHatS 2 1 = 1 ∧ eHatS 3 1 = 2 ∧ eHatS 4 1 = 8 ∧ eHatS 5 1 = 68 ∧
     eHatS 6 1 = 1248 ∧ eHatS 7 1 = 48640 ∧ eHatS 8 1 = 3944336 ∧ eHatS 9 1 = 655539168) := by
  simpa only [eHat_eq_eHatTotalRec, eHatS_eq_eHatRec] using table_cvert_rec_values

/-- Every entry of Table `cvert` (`1 ≤ n ≤ 9`) expressed directly on `SimpleRulegraphSizeClass`
and `SimpleGamegraphSizeClass`. -/
theorem table_cvert_gamegraph_values :
    Nat.card (SimpleGamegraphSizeClass.{u} 1) = 1 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 2) = 1 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 3) = 2 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 4) = 8 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 5) = 68 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 6) = 1248 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 7) = 48640 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 8) = 3944336 ∧
    Nat.card (SimpleGamegraphSizeClass.{u} 9) = 655539168 := by
  simp only [card_simpleGamegraphSizeClass_eq_eHatS_one]
  exact table_cvert_values.2

end ComputableTable

end Papers.arxiv_2312_00650
