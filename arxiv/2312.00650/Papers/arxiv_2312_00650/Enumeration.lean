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
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Papers.arxiv_2312_00650.Basic
public import Papers.arxiv_2312_00650.OptionPreserving
public import Papers.arxiv_2312_00650.Quotients
public import Papers.arxiv_2312_00650.MinimumQuotient

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Enumerating Simple Rulegraphs and Gamegraphs by Formal Birthday

Formalizes the first part of Section 8 of `arXiv:2312.00650`:

1. **Tetration and ZFC von Neumann counting**: `tetration` (${}^n 2$), bounds, and
   `card_vonNeumann_add_one`.
2. **Simple gamegraphs with formal birthday at most `n`**: `GamegraphIsoRel`,
   `simpleGamegraphSetoid`, and `card_simpleGamegraph_fbd_le` (${}^n 2$).
3. **Mostowski collapse onto transitive ZFC sets**: `zfSetTransRulegraph`, `canonicalRangeSet`.
4. **Rulegraph classes, indices, and recurrences for `x_d`**: `SimpleRulegraphClass`,
   `Rulegraph.topPositions`, `Rulegraph.restPositions`, `Rulegraph.index`, `indexCount`,
   `indexSet`, `simpleRulegraphCount`, `mem_indexSet_succ_iff`, `indexCount_succ`,
   `simpleRulegraphCount_eq_sum_pred`, small values (`d = 0, 1, 2`), and
   `simpleRulegraphCount_three` (`4125`).
5. **Rigidity and extremal bounds**: `eq_of_subgamegraph_iso`, `subgamegraph_eq_of_iso`,
   `simple_rigid`, `MRulegraph`, `exists_simple_rulegraph_card_fbd_iff` ($d + 1 \le m \le {}^d 2$),
   `unique_simple_rulegraph_tetration`, `card_simple_rulegraph_succ_fbd`
   ($2^{\binom{d+1}{2} - d}$), and `isGamegraph_of_card_eq_fbd_add_one`.

## Main declarations

- `tetration`, `tetration_pos`, `tetration_strictMono`, `add_one_le_tetration`, `tetration_values`
- `GamegraphIsoRel`, `simpleGamegraphSetoid`, `card_simpleGamegraph_fbd_le`
- `RulegraphIsoRel`, `zfSetTransRulegraph`, `canonicalRangeSet`
- `SimpleRulegraphClass`, `Rulegraph.topPositions`, `Rulegraph.restPositions`, `Rulegraph.index`,
  `indexCount`, `indexSet`, `simpleRulegraphCount`, `simpleRulegraphCount_eq_sum_indexCount`
- `mem_indexSet_succ_iff`, `indexCount_succ`, `simpleRulegraphCount_eq_sum_pred`,
  `simpleRulegraphCount_three`
- `eq_of_subgamegraph_iso`, `subgamegraph_eq_of_iso`, `simple_rigid`, `MRulegraph`,
  `exists_simple_rulegraph_card_fbd_iff`, `unique_simple_rulegraph_tetration`,
  `card_simple_rulegraph_succ_fbd`, `isGamegraph_of_card_eq_fbd_add_one`

## Source correspondence

- `main.tex` (`\label{sec:enumeration}`, Subsection 8.1):
  `\label{prop:number of rulegraphs}`, `\label{exa:Md}`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u

/-! ### 1. Tetration and von Neumann stage cardinalities -/

section Tetration

/-- Base-2 tetration `tetration n` (${}^n 2$): `tetration 0 = 1` and
`tetration (n + 1) = 2 ^ tetration n`. -/
def tetration : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tetration n

/-- Base case `tetration 0 = 1`. -/
@[simp] theorem tetration_zero : tetration 0 = 1 := rfl

/-- Recursive step `tetration (n + 1) = 2 ^ tetration n`. -/
@[simp] theorem tetration_succ (n : ℕ) : tetration (n + 1) = 2 ^ tetration n := rfl

/-- `tetration n` is always strictly positive. -/
theorem tetration_pos (n : ℕ) : 0 < tetration n := by
  cases n <;> [exact Nat.zero_lt_one; exact Nat.two_pow_pos _]

/-- `tetration` is strictly monotone. -/
theorem tetration_strictMono : StrictMono tetration :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_two_pow_self

/-- Lower bound `d + 1 ≤ tetration d`. -/
theorem add_one_le_tetration (d : ℕ) : d + 1 ≤ tetration d := by
  induction d with | zero => simp | succ k ih =>
    have := Nat.lt_two_pow_self (n := tetration k); rw [tetration_succ]; omega

/-- Small concrete values of `tetration`. -/
theorem tetration_values :
    tetration 0 = 1 ∧ tetration 1 = 2 ∧ tetration 2 = 4 ∧ tetration 3 = 16 := by decide

/-- The ZFC cardinality of `ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)` equals `tetration n`. -/
theorem zfSet_card_vonNeumann_add_one (n : ℕ) :
    (ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)).card = (tetration n : Cardinal.{u}) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_add, ← zero_add (1 : Ordinal.{u}), ZFSet.vonNeumann_add_one,
      ZFSet.vonNeumann_zero, ZFSet.card_powerset, ZFSet.card_empty]; simp
  | succ k ih => rw [show (((k + 1 : ℕ) : Ordinal.{u}) + 1) = ((k : Ordinal.{u}) + 1) + 1 by
      push_cast; rfl, ZFSet.vonNeumann_add_one, ZFSet.card_powerset, ih, tetration_succ]; norm_cast

/-- The natural-number cardinality of `ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)` equals
`tetration n`. -/
theorem card_vonNeumann_add_one (n : ℕ) :
    Nat.card (ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)) = tetration n := by
  have hmk : Cardinal.mk (ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)) =
      (tetration n : Cardinal.{u + 1}) := by
    rw [ZFSet.cardinalMk_coe_sort, zfSet_card_vonNeumann_add_one]; simp
  rw [Nat.card, hmk, Cardinal.toNat_natCast]

/-- Every finite von Neumann stage `ZFSet.vonNeumann (n : Ordinal.{u})` has finite membership
type. -/
theorem finite_vonNeumann_nat (n : ℕ) : Finite (ZFSet.vonNeumann (n : Ordinal.{u})) := by
  cases n with
  | zero => exact @Finite.of_subsingleton _ ⟨fun ⟨_, hx⟩ ↦ by
      rw [Nat.cast_zero, ZFSet.vonNeumann_zero] at hx; exact (ZFSet.notMem_empty _ hx).elim⟩
  | succ k => refine Nat.finite_of_card_ne_zero ?_; rw [show ((k + 1 : ℕ) : Ordinal.{u}) =
      (k : Ordinal.{u}) + 1 by push_cast; rfl, card_vonNeumann_add_one]; exact (tetration_pos k).ne'

end Tetration

/-! ### 2. Simple gamegraphs with formal birthday at most `n` -/

section SimpleGamegraphCounting

/-- Isomorphism relation between gamegraphs in universe `u`. -/
def GamegraphIsoRel (G₁ G₂ : Gamegraph.{u}) : Prop := Nonempty (G₁.digraph.Iso G₂.digraph)

/-- Definitional unfolding of `GamegraphIsoRel`. -/
lemma gamegraphIsoRel_def (G₁ G₂ : Gamegraph.{u}) :
    GamegraphIsoRel G₁ G₂ = Nonempty (G₁.digraph.Iso G₂.digraph) := rfl

/-- `GamegraphIsoRel` is an equivalence relation. -/
theorem equivalence_gamegraphIsoRel : Equivalence GamegraphIsoRel.{u} where
  refl _ := ⟨RelIso.refl _⟩; symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩; trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩

/-- Setoid of simple gamegraphs with formal birthday at most `n` modulo digraph isomorphism. -/
def simpleGamegraphSetoid (n : ℕ) :
    Setoid {G : Gamegraph.{u} // G.toRulegraph.IsSimple ∧ G.fbd ≤ (n : Ordinal.{u})} where
  r G₁ G₂ := GamegraphIsoRel G₁.1 G₂.1
  iseqv := equivalence_gamegraphIsoRel.comap Subtype.val

/-- If `R` is simple, then `canonicalSet R : R → ZFSet.{u}` is injective. -/
theorem canonicalSet_injective_of_isSimple {R : Rulegraph.{u}} (hR : R.IsSimple) :
    Function.Injective (canonicalSet R) := fun p q hpq ↦ by
  have hbow : Con.bowtie R p q := (Con.bowtie_apply p q).mpr hpq
  rwa [hR (Con.bowtie R), Con.diag_apply] at hbow

/-- Every simple gamegraph `G` is digraph-isomorphic to `zfSetGamegraph` of the Mostowski
collapse of its starting position. -/
theorem iso_zfSetGamegraph_of_isSimple {G : Gamegraph.{u}} (hG : G.toRulegraph.IsSimple) :
    Nonempty (G.digraph.Iso (zfSetGamegraph (canonicalSet G.toRulegraph G.start)).digraph) := by
  let φ : G.digraph.Iso G.minimumQuotient.digraph := (minimumQuotientIsoOfSurjectiveIsSimple
    (isOptionPreserving_id G.digraph) Function.surjective_id hG).symm
  obtain ⟨ψ⟩ := minimumQuotient_iso_zfSetGamegraph G; exact ⟨φ.trans ψ⟩

/-- The formal birthday of `zfSetGamegraph x` equals `x.rank`. -/
@[simp] theorem zfSetGamegraph_fbd (x : ZFSet.{u}) : (zfSetGamegraph x).fbd = x.rank := by
  change (zfSetGamegraph x).toRulegraph.fbd (zfSetGamegraph x).start = x.rank
  rw [← canonicalSet_rank_eq_fbd, canonicalSet_zfSetGamegraph_start]

/-- Digraph-isomorphic gamegraphs yield the same Mostowski collapse at their starting positions. -/
theorem canonicalSet_start_eq_of_gamegraph_iso {G H : Gamegraph.{u}}
    (h : GamegraphIsoRel G H) :
    canonicalSet G.toRulegraph G.start = canonicalSet H.toRulegraph H.start := by
  obtain ⟨φ⟩ := h
  have hstart : φ G.start = H.start :=
    H.unique_source (φ G.start) (φ.isSource_iff.mpr G.isSource_start)
  rw [← hstart]; exact (canonicalSet_map (Digraph.Iso.isOptionPreserving φ) G.start).symm

/-- Explicit equivalence between isomorphism classes of simple gamegraphs with formal birthday
`≤ n` and elements of `ZFSet.vonNeumann ((n : Ordinal.{u}) + 1)`. -/
noncomputable def simpleGamegraphEquivVonNeumann (n : ℕ) :
    Quotient (simpleGamegraphSetoid.{u} n) ≃ ZFSet.vonNeumann ((n : Ordinal.{u}) + 1) :=
  ⟨Quotient.lift (fun G ↦ ⟨canonicalSet G.1.toRulegraph G.1.start, by
      rw [ZFSet.mem_vonNeumann, canonicalSet_rank_eq_fbd]; exact Order.lt_add_one_iff.mpr G.2.2⟩)
    (fun _ _ h ↦ Subtype.ext (canonicalSet_start_eq_of_gamegraph_iso h)),
    fun x ↦ Quotient.mk (simpleGamegraphSetoid.{u} n) ⟨zfSetGamegraph x.1, zfSetGamegraph_isSimple
      x.1, by rw [zfSetGamegraph_fbd]; exact Order.lt_add_one_iff.mp (ZFSet.mem_vonNeumann.mp x.2)⟩,
    fun C ↦ by
      obtain ⟨⟨G, hG, _⟩, rfl⟩ := Quotient.exists_rep C
      exact Quotient.sound ⟨(iso_zfSetGamegraph_of_isSimple hG).some.symm⟩,
    fun x ↦ Subtype.ext (canonicalSet_zfSetGamegraph_start x.1)⟩

/-- The number of simple gamegraphs up to isomorphism with formal birthday at most `n` equals
`tetration n` (`{}^n 2`). -/
theorem card_simpleGamegraph_fbd_le (n : ℕ) :
    Nat.card (Quotient (simpleGamegraphSetoid.{u} n)) = tetration n := by
  rw [Nat.card_congr (simpleGamegraphEquivVonNeumann.{u} n), card_vonNeumann_add_one]

end SimpleGamegraphCounting

/-! ### 3. Mostowski collapse for simple rulegraphs and transitive sets -/

section TransitiveSetBridge

/-- Isomorphism relation between rulegraphs in universe `u`. -/
def RulegraphIsoRel (R₁ R₂ : Rulegraph.{u}) : Prop := Nonempty (R₁.digraph.Iso R₂.digraph)

/-- Definitional unfolding of `RulegraphIsoRel`. -/
lemma rulegraphIsoRel_def (R₁ R₂ : Rulegraph.{u}) :
    RulegraphIsoRel R₁ R₂ = Nonempty (R₁.digraph.Iso R₂.digraph) := rfl

/-- `RulegraphIsoRel` is an equivalence relation. -/
theorem equivalence_rulegraphIsoRel : Equivalence RulegraphIsoRel.{u} where
  refl _ := ⟨RelIso.refl _⟩; symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩; trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩

/-- The canonical rulegraph `zfSetTransRulegraph S` associated to a `ZFSet` `S`, with vertex
carrier `Shrink.{u} S` and arcs `a → b` whenever `b ∈ a`. -/
noncomputable def zfSetTransRulegraph (S : ZFSet.{u}) : Rulegraph.{u} where
  carrier := Shrink.{u} S
  digraph := ⟨fun a b ↦ ((equivShrink S).symm b).1 ∈ ((equivShrink S).symm a).1⟩
  wellFounded_flip := InvImage.wf (fun a ↦ ((equivShrink S).symm a).1) ZFSet.mem_wf

/-- Canonical equivalence between the positions of `zfSetTransRulegraph S` and `S`. -/
noncomputable def zfSetTransEquiv (S : ZFSet.{u}) : zfSetTransRulegraph S ≃ S :=
  (equivShrink S).symm

/-- Adjacency in `zfSetTransRulegraph S` is reverse set membership. -/
@[simp] theorem zfSetTransRulegraph_adj_iff (S : ZFSet.{u}) (a b : zfSetTransRulegraph S) :
    (zfSetTransRulegraph S).digraph.Adj a b ↔
      (zfSetTransEquiv S b).1 ∈ (zfSetTransEquiv S a).1 := .rfl

/-- For a transitive set `S`, the Mostowski collapse of `a : zfSetTransRulegraph S` recovers
`(zfSetTransEquiv S a).1`. -/
theorem canonicalSet_zfSetTransRulegraph {S : ZFSet.{u}} (hS : S.IsTransitive)
    (a : zfSetTransRulegraph S) :
    canonicalSet (zfSetTransRulegraph S) a = (zfSetTransEquiv S a).1 := by
  induction a using (zfSetTransRulegraph S).wellFounded_flip.induction with
  | h a ih =>
    ext z; rw [mem_canonicalSet_iff]
    refine ⟨fun ⟨b, hba, hbz⟩ ↦ hbz ▸ ih b hba ▸ hba, fun hz ↦ ?_⟩
    let b : zfSetTransRulegraph S :=
      (zfSetTransEquiv S).symm ⟨z, hS.subset_of_mem (zfSetTransEquiv S a).2 hz⟩
    have hba : (zfSetTransRulegraph S).digraph.Adj a b := by
      rw [zfSetTransRulegraph_adj_iff]; simpa [b] using hz
    exact ⟨b, hba, by rw [ih b hba]; simp [b]⟩

/-- Every transitive set yields a simple rulegraph `zfSetTransRulegraph S`. -/
theorem zfSetTransRulegraph_isSimple {S : ZFSet.{u}} (hS : S.IsTransitive) :
    (zfSetTransRulegraph S).IsSimple := by
  rw [isSimple_iff_opt_injective]; intro a b hopt
  apply (zfSetTransEquiv S).injective; apply Subtype.ext; ext z
  have hmem : ∀ u : zfSetTransRulegraph S, z ∈ (zfSetTransEquiv S u).1 ↔
      ∃ hz : z ∈ S, (zfSetTransEquiv S).symm ⟨z, hz⟩ ∈ (zfSetTransRulegraph S).opt u := fun u ↦
    ⟨fun hz ↦ ⟨hS.subset_of_mem (zfSetTransEquiv S u).2 hz, by
        rw [Rulegraph.mem_opt_iff, zfSetTransRulegraph_adj_iff]; simpa using hz⟩,
      fun ⟨_, hc⟩ ↦ by
        rw [Rulegraph.mem_opt_iff, zfSetTransRulegraph_adj_iff] at hc; simpa using hc⟩
  rw [hmem a, hmem b, hopt]

/-- The formal birthday of a position `a` in `zfSetTransRulegraph S` (for transitive `S`) equals
`(zfSetTransEquiv S a).1.rank`. -/
@[simp] theorem zfSetTransRulegraph_fbd {S : ZFSet.{u}} (hS : S.IsTransitive)
    (a : zfSetTransRulegraph S) :
    (zfSetTransRulegraph S).fbd a = (zfSetTransEquiv S a).1.rank := by
  rw [← canonicalSet_rank_eq_fbd, canonicalSet_zfSetTransRulegraph hS a]

/-- The ZFC set `canonicalRangeSet R` formed by the Mostowski collapses of all positions of `R`. -/
noncomputable def canonicalRangeSet (R : Rulegraph.{u}) : ZFSet.{u} :=
  ZFSet.range (canonicalSet R)

/-- Membership characterization for `canonicalRangeSet R`. -/
@[simp] theorem mem_canonicalRangeSet_iff {R : Rulegraph.{u}} {z : ZFSet.{u}} :
    z ∈ canonicalRangeSet R ↔ ∃ p : R, canonicalSet R p = z := ZFSet.mem_range

/-- `canonicalRangeSet R` is always a transitive `ZFSet`. -/
theorem canonicalRangeSet_isTransitive (R : Rulegraph.{u}) :
    (canonicalRangeSet R).IsTransitive := fun _ hy _ hz ↦ by
  obtain ⟨_, rfl⟩ := mem_canonicalRangeSet_iff.mp hy
  obtain ⟨q, -, rfl⟩ := mem_canonicalSet_iff.mp hz; exact mem_canonicalRangeSet_iff.mpr ⟨q, rfl⟩

/-- Digraph-isomorphic rulegraphs have identical `canonicalRangeSet`. -/
theorem canonicalRangeSet_eq_of_iso {R₁ R₂ : Rulegraph.{u}} (h : RulegraphIsoRel R₁ R₂) :
    canonicalRangeSet R₁ = canonicalRangeSet R₂ := by
  obtain ⟨φ⟩ := h; ext z; rw [mem_canonicalRangeSet_iff, mem_canonicalRangeSet_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨φ p, hp ▸ canonicalSet_map (Digraph.Iso.isOptionPreserving φ) p⟩,
    fun ⟨q, hq⟩ ↦ ⟨φ.symm q, hq ▸ by
      rw [← canonicalSet_map (Digraph.Iso.isOptionPreserving φ) (φ.symm q), φ.apply_symm_apply]⟩⟩

/-- For a transitive set `S`, `canonicalRangeSet (zfSetTransRulegraph S) = S`. -/
@[simp] theorem canonicalRangeSet_zfSetTransRulegraph {S : ZFSet.{u}} (hS : S.IsTransitive) :
    canonicalRangeSet (zfSetTransRulegraph S) = S := by
  ext z; rw [mem_canonicalRangeSet_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (canonicalSet_zfSetTransRulegraph hS a ▸ (zfSetTransEquiv S a).2),
    fun hz ↦ ⟨(zfSetTransEquiv S).symm ⟨z, hz⟩, by rw [canonicalSet_zfSetTransRulegraph hS]; simp⟩⟩

/-- Two transitive sets give isomorphic `zfSetTransRulegraph`s iff they are equal. -/
theorem zfSetTransRulegraph_iso_iff_eq {S₁ S₂ : ZFSet.{u}} (h₁ : S₁.IsTransitive)
    (h₂ : S₂.IsTransitive) :
    RulegraphIsoRel (zfSetTransRulegraph S₁) (zfSetTransRulegraph S₂) ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨RelIso.refl _⟩⟩
  have heq := canonicalRangeSet_eq_of_iso h
  rwa [canonicalRangeSet_zfSetTransRulegraph h₁, canonicalRangeSet_zfSetTransRulegraph h₂] at heq

/-- Every simple rulegraph `R` is digraph-isomorphic to `zfSetTransRulegraph (canonicalRangeSet R)`.
-/
noncomputable def isoZfSetTransRulegraphCanonicalRangeSet {R : Rulegraph.{u}} (hR : R.IsSimple) :
    R.digraph.Iso (zfSetTransRulegraph (canonicalRangeSet R)).digraph := by
  let f : R → zfSetTransRulegraph (canonicalRangeSet R) := fun p ↦ (zfSetTransEquiv
    (canonicalRangeSet R)).symm ⟨canonicalSet R p, mem_canonicalRangeSet_iff.mpr ⟨p, rfl⟩⟩
  have hf_bij : Function.Bijective f := ⟨fun _ _ hpq ↦ canonicalSet_injective_of_isSimple hR
      (by simpa [f] using congrArg (fun x ↦ (zfSetTransEquiv (canonicalRangeSet R) x).1) hpq),
    fun y ↦ by
      obtain ⟨p, hp⟩ := mem_canonicalRangeSet_iff.mp (zfSetTransEquiv _ y).2
      exact ⟨p, (zfSetTransEquiv _).injective (Subtype.ext (by simpa [f] using hp))⟩⟩
  refine { toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := @fun p q ↦ ?_ }
  change (zfSetTransRulegraph (canonicalRangeSet R)).digraph.Adj (f p) (f q) ↔ R.digraph.Adj p q
  rw [zfSetTransRulegraph_adj_iff]
  simp only [f, Equiv.apply_symm_apply, mem_canonicalSet_iff, Rulegraph.mem_opt_iff]
  exact ⟨fun ⟨_, hpr, hrq⟩ ↦ canonicalSet_injective_of_isSimple hR hrq ▸ hpr,
    fun hpq ↦ ⟨q, hpq, rfl⟩⟩

/-- Formal birthday of a rulegraph equals the supremum across an isomorphism. -/
theorem Rulegraph.fbdRulegraph_eq_of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph) :
    S.fbdRulegraph = R.fbdRulegraph := by
  refine le_antisymm (Ordinal.iSup_le fun q ↦ ?_) (Ordinal.iSup_le fun p ↦ ?_)
  · rw [← φ.apply_symm_apply q, Rulegraph.fbd_eq_of_iso φ (φ.symm q)]; exact Ordinal.le_iSup R.fbd _
  · rw [← Rulegraph.fbd_eq_of_iso φ p]; exact Ordinal.le_iSup S.fbd (φ p)

/-- If a simple rulegraph `R` has `R.fbdRulegraph ≤ (d : Ordinal.{u})`, then `R` is `Finite`
and `Nat.card R ≤ tetration d`. -/
theorem card_le_tetration_of_isSimple_fbdRulegraph_le {R : Rulegraph.{u}} {d : ℕ}
    (hR : R.IsSimple) (hfbd : R.fbdRulegraph ≤ (d : Ordinal.{u})) :
    Finite R ∧ Nat.card R ≤ tetration d := by
  let f : R → ZFSet.vonNeumann ((d : Ordinal.{u}) + 1) := fun p ↦ ⟨canonicalSet R p, by
    rw [ZFSet.mem_vonNeumann, canonicalSet_rank_eq_fbd, Order.lt_add_one_iff]
    exact (Ordinal.le_iSup R.fbd p).trans hfbd⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    canonicalSet_injective_of_isSimple hR (congrArg Subtype.val h)
  have hfinV : Finite (ZFSet.vonNeumann ((d : Ordinal.{u}) + 1)) :=
    Nat.finite_of_card_ne_zero (by rw [card_vonNeumann_add_one]; exact (tetration_pos d).ne')
  refine ⟨Finite.of_injective f hf_inj, ?_⟩
  rw [← card_vonNeumann_add_one.{u} d]; exact Nat.card_le_card_of_injective f hf_inj

/-- Every simple rulegraph `R` with `R.fbdRulegraph ≤ (d : Ordinal.{u})` has finitely many
positions. -/
theorem finite_of_isSimple_fbdRulegraph_le {R : Rulegraph.{u}} {d : ℕ}
    (hR : R.IsSimple) (hfbd : R.fbdRulegraph ≤ (d : Ordinal.{u})) : Finite R :=
  (card_le_tetration_of_isSimple_fbdRulegraph_le hR hfbd).1

/-- Every simple rulegraph `R` with `R.fbdRulegraph < (d : Ordinal.{u})` has finitely many
positions. -/
theorem finite_of_isSimple_fbdRulegraph_lt {R : Rulegraph.{u}} {d : ℕ}
    (hR : R.IsSimple) (hfbd : R.fbdRulegraph < (d : Ordinal.{u})) : Finite R :=
  finite_of_isSimple_fbdRulegraph_le hR hfbd.le

/-- In a nonempty rulegraph with `R.fbdRulegraph = (d : Ordinal.{u})`, every natural number
`k ≤ d` is attained as `R.fbd p` for some `p : R`. -/
theorem exists_fbd_eq_of_le_fbdRulegraph {R : Rulegraph.{u}} {d : ℕ} (hne : Nonempty R)
    (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) {k : ℕ} (hk : k ≤ d) :
    ∃ p : R, R.fbd p = (k : Ordinal.{u}) := by
  have hd : ∃ p : R, R.fbd p = (d : Ordinal.{u}) := by
    cases d with
    | zero => obtain ⟨p⟩ := hne; exact ⟨p, le_antisymm (hfbd ▸ Ordinal.le_iSup R.fbd p) zero_le⟩
    | succ m =>
      obtain ⟨p, hp⟩ := Ordinal.lt_iSup_iff.mp (by rw [hfbd]; norm_cast; omega :
        (m : Ordinal.{u}) < R.fbdRulegraph)
      exact ⟨p, le_antisymm (hfbd ▸ Ordinal.le_iSup R.fbd p)
        (by rw [Nat.cast_succ]; exact Order.add_one_le_iff.mpr hp)⟩
  have hstep : ∀ {m : ℕ} {p : R}, R.fbd p = ((m + 1 : ℕ) : Ordinal.{u}) →
      ∃ q : R, R.digraph.Adj p q ∧ R.fbd q = (m : Ordinal.{u}) := fun {m p} hp ↦ by
    obtain ⟨q, hq, hqm⟩ := (R.lt_fbd_iff).mp (by
      rw [hp]; norm_cast; omega : (m : Ordinal.{u}) < R.fbd p)
    have hqlt : R.fbd q < ((m + 1 : ℕ) : Ordinal.{u}) := hp ▸ R.fbd_lt_of_adj hq
    exact ⟨q, hq, le_antisymm
      (by rw [Nat.cast_succ] at hqlt; exact Order.lt_add_one_iff.mp hqlt) hqm⟩
  have hdown : ∀ n : ℕ, n ≤ d → ∃ p : R, R.fbd p = ((d - n : ℕ) : Ordinal.{u}) := fun n ↦ by
    induction n with
    | zero => intro _; simpa using hd
    | succ n ih =>
      intro hn; obtain ⟨p, hp⟩ := ih (by omega)
      rw [show d - n = (d - (n + 1)) + 1 by omega] at hp; exact ⟨_, (hstep hp).choose_spec.2⟩
  obtain ⟨p, hp⟩ := hdown (d - k) (by omega)
  exact ⟨p, by rwa [show d - (d - k) = k by omega] at hp⟩

/-- For a transitive set `S : ZFSet.{u}` and `d : ℕ`, `zfSetTransRulegraph S` is nonempty with
`fbdRulegraph = d` if and only if `S.rank = d + 1`. -/
theorem zfSetTransRulegraph_nonempty_fbdRulegraph_iff {S : ZFSet.{u}} (hS : S.IsTransitive)
    (d : ℕ) :
    (Nonempty (zfSetTransRulegraph S) ∧ (zfSetTransRulegraph S).fbdRulegraph = (d : Ordinal.{u})) ↔
      S.rank = (d : Ordinal.{u}) + 1 := by
  constructor
  · rintro ⟨hne, hfbd⟩
    have hle : S.rank ≤ (d : Ordinal.{u}) + 1 := ZFSet.rank_le_iff.mpr fun y hy ↦ by
      let a := (zfSetTransEquiv S).symm ⟨y, hy⟩
      have ha : (zfSetTransRulegraph S).fbd a ≤ (d : Ordinal.{u}) :=
        hfbd ▸ Ordinal.le_iSup (zfSetTransRulegraph S).fbd a
      rw [zfSetTransRulegraph_fbd hS] at ha; exact Order.lt_add_one_iff.mpr (by simpa [a] using ha)
    obtain ⟨a, ha⟩ := exists_fbd_eq_of_le_fbdRulegraph hne hfbd le_rfl
    rw [zfSetTransRulegraph_fbd hS] at ha; exact le_antisymm hle
      (Order.add_one_le_iff.mpr (ha ▸ ZFSet.rank_lt_of_mem (zfSetTransEquiv S a).2))
  · intro hrk
    have hneS : S ≠ ∅ := by
      rintro rfl; rw [ZFSet.rank_empty] at hrk
      exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' hrk.symm
    obtain ⟨y₀, hy₀⟩ := (ZFSet.eq_empty_or_nonempty S).resolve_left hneS
    refine ⟨⟨(zfSetTransEquiv S).symm ⟨y₀, hy₀⟩⟩, le_antisymm (Ordinal.iSup_le fun a ↦ ?_) ?_⟩
    · rw [zfSetTransRulegraph_fbd hS]
      exact Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem (zfSetTransEquiv S a).2)
    · have hnle : ¬ S.rank ≤ (d : Ordinal.{u}) := by
        rw [hrk]; exact (Order.lt_add_one_iff.mpr le_rfl).not_ge
      rw [ZFSet.rank_le_iff] at hnle; push Not at hnle; obtain ⟨y, hy, hyd⟩ := hnle
      let a := (zfSetTransEquiv S).symm ⟨y, hy⟩
      refine hyd.trans ?_; have hya : y = (zfSetTransEquiv S a).1 := by simp [a]
      rw [hya, ← zfSetTransRulegraph_fbd hS]; exact Ordinal.le_iSup (zfSetTransRulegraph S).fbd a

end TransitiveSetBridge

/-! ### 4. Rulegraph classes, top/rest positions, indices, and recurrences -/

section RulegraphEnumeration

/-- Setoid of nonempty simple rulegraphs with formal birthday `d` up to digraph isomorphism. -/
def simpleRulegraphFbdSetoid (d : ℕ) :
    Setoid {R : Rulegraph.{u} // R.IsSimple ∧ Nonempty R ∧ R.fbdRulegraph = (d : Ordinal.{u})} where
  r R₁ R₂ := RulegraphIsoRel R₁.1 R₂.1
  iseqv := equivalence_rulegraphIsoRel.comap Subtype.val

/-- Isomorphism classes of nonempty simple rulegraphs with formal birthday `d`. -/
abbrev SimpleRulegraphClass (d : ℕ) : Type (u + 1) :=
  Quotient (simpleRulegraphFbdSetoid.{u} d)

/-- Top positions of `R`: positions whose formal birthday equals `R.fbdRulegraph`. -/
def Rulegraph.topPositions (R : Rulegraph.{u}) : Set R := {p : R | R.fbd p = R.fbdRulegraph}

/-- Rest positions of `R`: positions whose formal birthday is strictly below `R.fbdRulegraph`. -/
def Rulegraph.restPositions (R : Rulegraph.{u}) : Set R := {p : R | R.fbd p < R.fbdRulegraph}

/-- Every position of `R` is either a top position or a rest position, and never both. -/
theorem Rulegraph.top_or_rest_position (R : Rulegraph.{u}) (p : R) :
    (p ∈ R.topPositions ∨ p ∈ R.restPositions) ∧ ¬ (p ∈ R.topPositions ∧ p ∈ R.restPositions) :=
  ⟨(Ordinal.le_iSup R.fbd p).eq_or_lt, fun ⟨ht, hr⟩ ↦ hr.ne ht⟩

/-- The index `(t, u)` of a rulegraph `R`, counting top positions and rest positions. -/
noncomputable def Rulegraph.index (R : Rulegraph.{u}) : ℕ × ℕ :=
  (Nat.card R.topPositions, Nat.card R.restPositions)

/-- Digraph isomorphisms preserve `Rulegraph.index`. -/
theorem Rulegraph.index_eq_of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph) :
    S.index = R.index := by
  have hfbd := Rulegraph.fbdRulegraph_eq_of_iso φ
  let eTop : R.topPositions ≃ S.topPositions := Equiv.subtypeEquiv φ.toEquiv fun p ↦ by
    change R.fbd p = R.fbdRulegraph ↔ S.fbd (φ p) = S.fbdRulegraph
    rw [Rulegraph.fbd_eq_of_iso φ p, hfbd]
  let eRest : R.restPositions ≃ S.restPositions := Equiv.subtypeEquiv φ.toEquiv fun p ↦ by
    change R.fbd p < R.fbdRulegraph ↔ S.fbd (φ p) < S.fbdRulegraph
    rw [Rulegraph.fbd_eq_of_iso φ p, hfbd]
  exact Prod.ext (Nat.card_congr eTop).symm (Nat.card_congr eRest).symm

/-- For a finite rulegraph `R`, `(R.index).1 + (R.index).2 = Nat.card R`. -/
theorem Rulegraph.index_sum_eq_card (R : Rulegraph.{u}) [Finite R] :
    R.index.1 + R.index.2 = Nat.card R := by
  classical
  let e : R.topPositions ⊕ R.restPositions ≃ R :=
    { toFun := fun | .inl p => p.1 | .inr p => p.1
      invFun := fun p ↦ if h : p ∈ R.topPositions then .inl ⟨p, h⟩
        else .inr ⟨p, (R.top_or_rest_position p).1.resolve_left h⟩
      left_inv := fun
        | .inl ⟨_, hp⟩ => by simp [hp]
        | .inr ⟨p, hp⟩ => by
          have hn : p ∉ R.topPositions := fun ht ↦ (R.top_or_rest_position p).2 ⟨ht, hp⟩; simp [hn]
      right_inv := fun p ↦ by by_cases hp : p ∈ R.topPositions <;> simp [hp] }
  rw [Rulegraph.index, ← Nat.card_sum, Nat.card_congr e]

/-- The index `(t, u)` of an isomorphism class `C : SimpleRulegraphClass.{u} d`. -/
noncomputable def SimpleRulegraphClass.index {d : ℕ} (C : SimpleRulegraphClass.{u} d) : ℕ × ℕ :=
  Quotient.lift (fun R ↦ R.1.index)
    (fun _ _ h ↦ by obtain ⟨φ⟩ := h; exact (Rulegraph.index_eq_of_iso φ).symm) C

/-- The total number of positions of an isomorphism class `C : SimpleRulegraphClass.{u} d`. -/
noncomputable def SimpleRulegraphClass.card {d : ℕ} (C : SimpleRulegraphClass.{u} d) : ℕ :=
  Quotient.lift (fun R ↦ Nat.card R.1)
    (fun _ _ h ↦ by obtain ⟨φ⟩ := h; exact Nat.card_congr φ.toEquiv) C

/-- For any `C : SimpleRulegraphClass.{u} d`, `C.index.1 + C.index.2 = C.card`. -/
theorem SimpleRulegraphClass.index_sum_eq_card {d : ℕ} (C : SimpleRulegraphClass.{u} d) :
    C.index.1 + C.index.2 = C.card := by
  obtain ⟨⟨R, hR, _, hfbd⟩, rfl⟩ := Quotient.exists_rep C
  have := finite_of_isSimple_fbdRulegraph_le hR hfbd.le; exact R.index_sum_eq_card

/-- Equivalence between `SimpleRulegraphClass.{u} d` and transitive `ZFSet`s of rank `d + 1`. -/
noncomputable def simpleRulegraphClassEquivTransSet (d : ℕ) :
    SimpleRulegraphClass.{u} d ≃
      {S : ZFSet.{u} // S.IsTransitive ∧ S.rank = (d : Ordinal.{u}) + 1} where
  toFun := Quotient.lift (fun R ↦ ⟨canonicalRangeSet R.1, canonicalRangeSet_isTransitive R.1, by
      obtain ⟨p⟩ := R.2.2.1
      exact (zfSetTransRulegraph_nonempty_fbdRulegraph_iff
        (canonicalRangeSet_isTransitive R.1) d).mp
        ⟨⟨isoZfSetTransRulegraphCanonicalRangeSet R.2.1 p⟩, by
          rw [Rulegraph.fbdRulegraph_eq_of_iso (isoZfSetTransRulegraphCanonicalRangeSet R.2.1),
            R.2.2.2]⟩⟩) (fun _ _ h ↦ Subtype.ext (canonicalRangeSet_eq_of_iso h))
  invFun S := Quotient.mk (simpleRulegraphFbdSetoid.{u} d)
    ⟨zfSetTransRulegraph S.1, zfSetTransRulegraph_isSimple S.2.1,
      (zfSetTransRulegraph_nonempty_fbdRulegraph_iff S.2.1 d).mpr S.2.2⟩
  left_inv C := by
    obtain ⟨⟨R, hR, _, _⟩, rfl⟩ := Quotient.exists_rep C
    exact Quotient.sound ⟨(isoZfSetTransRulegraphCanonicalRangeSet hR).symm⟩
  right_inv S := Subtype.ext (canonicalRangeSet_zfSetTransRulegraph S.2.1)

/-- `SimpleRulegraphClass.{u} d` is finite for every `d : ℕ`. -/
instance instFiniteSimpleRulegraphClass (d : ℕ) : Finite (SimpleRulegraphClass.{u} d) := by
  let emb : {S : ZFSet.{u} // S.IsTransitive ∧ S.rank = (d : Ordinal.{u}) + 1} →
      ZFSet.vonNeumann (((d + 2 : ℕ) : Ordinal.{u})) := fun S ↦ ⟨S.1, by
    rw [ZFSet.mem_vonNeumann, S.2.2, show ((d + 2 : ℕ) : Ordinal.{u}) = (d : Ordinal.{u}) + 2 by
      push_cast; norm_num]; norm_num⟩
  have hfinV := finite_vonNeumann_nat.{u} (d + 2)
  have : Finite {S : ZFSet.{u} // S.IsTransitive ∧ S.rank = (d : Ordinal.{u}) + 1} :=
    Finite.of_injective emb fun _ _ h ↦ Subtype.ext
      (congrArg (fun x : ZFSet.vonNeumann ((d + 2 : ℕ) : Ordinal.{u}) ↦ x.1) h)
  exact Finite.of_equiv _ (simpleRulegraphClassEquivTransSet.{u} d).symm

/-- Number `x_{d,t,u}` of isomorphism classes of simple rulegraphs of formal birthday `d` and
index `(t, u)`. -/
noncomputable def indexCount (d t u : ℕ) : ℕ :=
  Nat.card {C : SimpleRulegraphClass.{0} d // C.index = (t, u)}

/-- Total number `x_d` of isomorphism classes of nonempty simple rulegraphs with formal
birthday `d`. -/
noncomputable def simpleRulegraphCount (d : ℕ) : ℕ := Nat.card (SimpleRulegraphClass.{0} d)

private theorem index_bounds_of_pos {d t u : ℕ} (h : 0 < indexCount d t u) :
    t ≤ tetration d ∧ u ≤ tetration d := by
  obtain ⟨⟨C, hC⟩⟩ := (Nat.card_pos_iff.mp h).1
  obtain ⟨⟨R, hR, _, hfbd⟩, rfl⟩ := Quotient.exists_rep C
  have hle := (card_le_tetration_of_isSimple_fbdRulegraph_le hR hfbd.le).2
  have := finite_of_isSimple_fbdRulegraph_le hR hfbd.le
  have hsum := R.index_sum_eq_card; change R.index = (t, u) at hC; rw [hC] at hsum; omega

/-- Finite set `I_d` of realized indices `(t, u)` for simple rulegraphs of formal birthday `d`. -/
noncomputable def indexSet (d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (tetration d + 1) ×ˢ Finset.range (tetration d + 1)).filter
    fun p ↦ 0 < indexCount d p.1 p.2

/-- Membership in `indexSet d` holds if and only if `0 < indexCount d t u`. -/
@[simp] theorem mem_indexSet_iff {d t u : ℕ} :
    (t, u) ∈ indexSet d ↔ 0 < indexCount d t u := by
  classical
  simp only [indexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.lt_succ_of_le (index_bounds_of_pos h).1,
    Nat.lt_succ_of_le (index_bounds_of_pos h).2⟩, h⟩⟩

private lemma sigma_fiber_ext {α β : Type*} {f : α → β} {P : β → Prop} {p q : Subtype P}
    (hpq : p.1 = q.1) {x : {a : α // f a = p.1}} {y : {a : α // f a = q.1}} (hxy : x.1 = y.1) :
    (⟨p, x⟩ : Σ r : Subtype P, {a : α // f a = r.1}) = ⟨q, y⟩ := by
  have hpq' : p = q := Subtype.ext hpq; subst hpq'; congr 1; exact Subtype.ext hxy

/-- Partition formula `x_d = ∑ (t, u) ∈ I_d, x_{d,t,u}`. -/
theorem simpleRulegraphCount_eq_sum_indexCount (d : ℕ) :
    simpleRulegraphCount d = ∑ p ∈ indexSet d, indexCount d p.1 p.2 := by
  classical
  have : Fintype (SimpleRulegraphClass.{0} d) := Fintype.ofFinite _
  let e : SimpleRulegraphClass.{0} d ≃ Σ p : indexSet d,
      {C : SimpleRulegraphClass.{0} d // C.index = p.1} :=
    { toFun := fun C ↦ ⟨⟨C.index, mem_indexSet_iff.mpr (Nat.card_pos_iff.mpr
        ⟨⟨⟨C, rfl⟩⟩, inferInstance⟩)⟩, ⟨C, rfl⟩⟩
      invFun := fun ⟨_, C⟩ ↦ C.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hC⟩⟩ ↦ sigma_fiber_ext hC rfl }
  rw [simpleRulegraphCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort (indexSet d) fun p ↦ Fintype.card {C : SimpleRulegraphClass.{0} d //
      C.index = p}]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [indexCount, Nat.card_eq_fintype_card]

/-! ### 5. Transitive-set inductive step for `SimpleRulegraphClass` -/

section TransitiveInduction

private noncomputable def zfSetToFinset (x : ZFSet.{0}) (hx : (x : Set ZFSet.{0}).Finite) :
    Finset ZFSet.{0} := hx.toFinset

private lemma mem_zfSetToFinset {x y : ZFSet.{0}} {hx : (x : Set ZFSet.{0}).Finite} :
    y ∈ zfSetToFinset x hx ↔ y ∈ x := hx.mem_toFinset

private lemma card_zfSetToFinset {x : ZFSet.{0}} (hx : (x : Set ZFSet.{0}).Finite) :
    (zfSetToFinset x hx).card = Nat.card x := by
  classical
  have : Finite x := Set.finite_coe_iff.mp hx
  let e : zfSetToFinset x hx ≃ x := ⟨fun ⟨a, ha⟩ ↦ ⟨a, mem_zfSetToFinset.mp ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, mem_zfSetToFinset.mpr ha⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.card_coe (zfSetToFinset x hx), ← Nat.card_eq_fintype_card, Nat.card_congr e]

private noncomputable def finsetToZFSet (A : Finset ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun x : A ↦ x.1)

private lemma mem_finsetToZFSet {A : Finset ZFSet.{0}} {y : ZFSet.{0}} :
    y ∈ finsetToZFSet A ↔ y ∈ A := by
  rw [finsetToZFSet, ZFSet.mem_range]
  exact ⟨fun ⟨⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

private lemma finsetToZFSet_zfSetToFinset {x : ZFSet.{0}} {hx : (x : Set ZFSet.{0}).Finite} :
    finsetToZFSet (zfSetToFinset x hx) = x := by ext y; rw [mem_finsetToZFSet, mem_zfSetToFinset]

private lemma finite_coe_vonNeumann (n : ℕ) :
    (ZFSet.vonNeumann (n : Ordinal.{0}) : Set ZFSet.{0}).Finite :=
  Set.finite_coe_iff.mp (finite_vonNeumann_nat.{0} n)

private lemma finite_coe_of_rank_eq_add_one {S : ZFSet.{0}} {d : ℕ}
    (hrk : S.rank = (d : Ordinal.{0}) + 1) : (S : Set ZFSet.{0}).Finite :=
  (finite_coe_vonNeumann (d + 1)).subset fun _ ha ↦ by
    rw [SetLike.mem_coe, ZFSet.mem_vonNeumann, Nat.cast_succ]; exact hrk ▸ ZFSet.rank_lt_of_mem ha

private noncomputable def zfSetIndex (S : ZFSet.{0}) (d : ℕ) : ℕ × ℕ :=
  (Nat.card {a : S // a.1.rank = (d : Ordinal.{0})},
   Nat.card {a : S // a.1.rank < (d : Ordinal.{0})})

private lemma simpleRulegraphClass_index_eq_zfSetIndex {d : ℕ} (C : SimpleRulegraphClass.{0} d) :
    C.index = zfSetIndex (simpleRulegraphClassEquivTransSet d C).1 d := by
  obtain ⟨⟨R, hR, hne, hfbd⟩, rfl⟩ := Quotient.exists_rep C
  let S := canonicalRangeSet R; have hS := canonicalRangeSet_isTransitive R
  have hS_rk := (simpleRulegraphClassEquivTransSet d (Quotient.mk _ ⟨R, hR, hne, hfbd⟩)).2.2
  have hSfbd := ((zfSetTransRulegraph_nonempty_fbdRulegraph_iff hS d).mpr hS_rk).2
  have hidx := Rulegraph.index_eq_of_iso (isoZfSetTransRulegraphCanonicalRangeSet hR)
  change R.index = zfSetIndex S d; rw [← hidx, Rulegraph.index, zfSetIndex]
  let e1 : (zfSetTransRulegraph S).topPositions ≃ {a : S // a.1.rank = (d : Ordinal.{0})} :=
    Equiv.subtypeEquiv (zfSetTransEquiv S) fun x ↦ by
      change (zfSetTransRulegraph S).fbd x = (zfSetTransRulegraph S).fbdRulegraph ↔ _
      rw [zfSetTransRulegraph_fbd hS, hSfbd]
  let e2 : (zfSetTransRulegraph S).restPositions ≃ {a : S // a.1.rank < (d : Ordinal.{0})} :=
    Equiv.subtypeEquiv (zfSetTransEquiv S) fun x ↦ by
      change (zfSetTransRulegraph S).fbd x < (zfSetTransRulegraph S).fbdRulegraph ↔ _
      rw [zfSetTransRulegraph_fbd hS, hSfbd]
  exact Prod.ext (Nat.card_congr e1) (Nat.card_congr e2)

private lemma zfSetIndex_sum_eq_card {S : ZFSet.{0}} {d : ℕ}
    (hrk : S.rank = (d : Ordinal.{0}) + 1) :
    (zfSetIndex S d).1 + (zfSetIndex S d).2 = Nat.card S := by
  classical
  have : Finite S := Set.finite_coe_iff.mp (finite_coe_of_rank_eq_add_one hrk)
  let e : {a : S // a.1.rank = (d : Ordinal.{0})} ⊕ {a : S // a.1.rank < (d : Ordinal.{0})} ≃ S :=
    { toFun := fun | .inl a => a.1 | .inr a => a.1
      invFun := fun a ↦ if h : a.1.rank = (d : Ordinal.{0}) then .inl ⟨a, h⟩
        else .inr ⟨a, lt_of_le_of_ne (Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem a.2)) h⟩
      left_inv := fun | .inl ⟨_, ha⟩ => by simp [ha] | .inr ⟨_, ha⟩ => by simp [ha.ne]
      right_inv := fun a ↦ by by_cases ha : a.1.rank = (d : Ordinal.{0}) <;> simp [ha] }
  rw [zfSetIndex, ← Nat.card_sum, Nat.card_congr e]

private noncomputable def candidateTopFinset (S' : ZFSet.{0}) (d : ℕ) : Finset ZFSet.{0} := by
  classical
  exact if hrk : S'.rank = (d : Ordinal.{0}) + 1 then
    ((zfSetToFinset S' (finite_coe_of_rank_eq_add_one hrk)).powerset.image finsetToZFSet).filter
      fun a ↦ ∃ b ∈ a, b.rank = (d : Ordinal.{0}) else ∅

private lemma mem_candidateTopFinset {S' : ZFSet.{0}} {d : ℕ}
    (hrk : S'.rank = (d : Ordinal.{0}) + 1) {a : ZFSet.{0}} :
    a ∈ candidateTopFinset S' d ↔ a ⊆ S' ∧ ∃ b ∈ a, b.rank = (d : Ordinal.{0}) := by
  classical
  rw [candidateTopFinset, dite_eq_left hrk]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  refine ⟨fun ⟨⟨B, hB, hBa⟩, hb⟩ ↦
      ⟨fun _ hx ↦ mem_zfSetToFinset.mp (hB (mem_finsetToZFSet.mp (hBa ▸ hx))), hb⟩,
    fun ⟨haS, hb⟩ ↦ ⟨⟨zfSetToFinset a ((finite_coe_of_rank_eq_add_one hrk).subset
      (ZFSet.coe_subset_coe.mpr haS)), fun _ hx ↦ mem_zfSetToFinset.mpr
        (haS (mem_zfSetToFinset.mp hx)), finsetToZFSet_zfSetToFinset⟩, hb⟩⟩

private lemma rank_eq_succ_of_mem_candidateTop {S' : ZFSet.{0}} {d : ℕ}
    (hrk : S'.rank = (d : Ordinal.{0}) + 1) {a : ZFSet.{0}} (ha : a ∈ candidateTopFinset S' d) :
    a.rank = (d : Ordinal.{0}) + 1 := by
  obtain ⟨haS, b, hba, hbrk⟩ := (mem_candidateTopFinset hrk).mp ha
  exact le_antisymm (ZFSet.rank_le_iff.mpr fun _ hx ↦ hrk ▸ ZFSet.rank_lt_of_mem (haS hx))
    (Order.add_one_le_iff.mpr (hbrk ▸ ZFSet.rank_lt_of_mem hba))

private lemma card_candidateTopFinset {S' : ZFSet.{0}} {d : ℕ}
    (hrk : S'.rank = (d : Ordinal.{0}) + 1) :
    (candidateTopFinset S' d).card =
      2 ^ ((zfSetIndex S' d).1 + (zfSetIndex S' d).2) - 2 ^ (zfSetIndex S' d).2 := by
  classical
  have hfinS' := finite_coe_of_rank_eq_add_one hrk
  let F := zfSetToFinset S' hfinS'; let restF := F.filter fun b ↦ b.rank < (d : Ordinal.{0})
  have hF_card : F.card = (zfSetIndex S' d).1 + (zfSetIndex S' d).2 := by
    rw [zfSetIndex_sum_eq_card hrk, card_zfSetToFinset hfinS']
  have hrest_card : restF.card = (zfSetIndex S' d).2 := by
    rw [zfSetIndex]; dsimp only
    let e : restF ≃ {a : S' // a.1.rank < (d : Ordinal.{0})} :=
      ⟨fun ⟨b, hb⟩ ↦ ⟨⟨b, mem_zfSetToFinset.mp (Finset.mem_filter.mp hb).1⟩,
          (Finset.mem_filter.mp hb).2⟩,
        fun ⟨⟨b, hbS⟩, hbrk⟩ ↦ ⟨b, Finset.mem_filter.mpr ⟨mem_zfSetToFinset.mpr hbS, hbrk⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    rw [← Fintype.card_coe restF, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have h_inj : Function.Injective finsetToZFSet := fun _ _ hAB ↦ by
    ext z; rw [← mem_finsetToZFSet, ← mem_finsetToZFSet, hAB]
  let allSub := F.powerset.image finsetToZFSet; let restSub := restF.powerset.image finsetToZFSet
  have hsub : restSub ⊆ allSub := fun _ ha ↦ by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha; exact Finset.mem_image.mpr ⟨B,
      Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _)), rfl⟩
  have hfilt : candidateTopFinset S' d = allSub \ restSub := by
    ext a; rw [Finset.mem_sdiff, mem_candidateTopFinset hrk]
    refine ⟨fun ⟨haS, b, hba, hbrk⟩ ↦ ⟨Finset.mem_image.mpr ⟨zfSetToFinset a
        (hfinS'.subset (ZFSet.coe_subset_coe.mpr haS)), Finset.mem_powerset.mpr fun _ hx ↦
          mem_zfSetToFinset.mpr (haS (mem_zfSetToFinset.mp hx)), finsetToZFSet_zfSetToFinset⟩,
        fun ha_rest ↦ by
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha_rest
          have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hB (mem_finsetToZFSet.mp hba))).2
          rw [hbrk] at this; exact lt_irrefl _ this⟩, fun ⟨ha_all, ha_not⟩ ↦ ?_⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha_all; refine ⟨fun _ hx ↦ mem_zfSetToFinset.mp
      (Finset.mem_powerset.mp hB (mem_finsetToZFSet.mp hx)), ?_⟩
    by_contra hno; push Not at hno; refine ha_not (Finset.mem_image.mpr ⟨B,
      Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hB hx,
        lt_of_le_of_ne (Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem
          (mem_zfSetToFinset.mp (Finset.mem_powerset.mp hB hx))))
          (hno x (mem_finsetToZFSet.mpr hx))⟩, rfl⟩)
  rw [hfilt, Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ h_inj,
    Finset.card_image_of_injective _ h_inj, Finset.card_powerset, Finset.card_powerset,
    hF_card, hrest_card]

private noncomputable def predTransSet (d : ℕ) (S : ZFSet.{0}) : ZFSet.{0} :=
  S.sep fun a ↦ a.rank < (d : Ordinal.{0}) + 1

private noncomputable def topFinset (d : ℕ) (S : ZFSet.{0})
    (hfin : (S : Set ZFSet.{0}).Finite) : Finset ZFSet.{0} :=
  (zfSetToFinset S hfin).filter fun a ↦ a.rank = ((d + 1 : ℕ) : Ordinal.{0})

private lemma transSetSuccPair_ext {d : ℕ}
    {S₁ S₂ : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1}}
    (hS : S₁.1 = S₂.1) {A₁ : {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S₁.1 d}}
    {A₂ : {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S₂.1 d}} (hA : A₁.1 = A₂.1) :
    (⟨S₁, A₁⟩ : Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1},
      {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S'.1 d}) = ⟨S₂, A₂⟩ := by
  have hS' : S₁ = S₂ := Subtype.ext hS; subst hS'; congr 1; exact Subtype.ext hA

private lemma predTransSet_rank {d : ℕ} {S : ZFSet.{0}} (hS : S.IsTransitive)
    (hrk : S.rank = ((d + 1 : ℕ) : Ordinal.{0}) + 1) :
    (predTransSet d S).rank = (d : Ordinal.{0}) + 1 := by
  refine le_antisymm (ZFSet.rank_le_iff.mpr fun _ ha ↦ (ZFSet.mem_sep.mp ha).2) ?_
  have hnle : ¬ S.rank ≤ (d : Ordinal.{0}) + 1 := by
    rw [hrk, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    exact (by norm_num : (d : Ordinal.{0}) + 1 < d + 2).not_ge
  rw [ZFSet.rank_le_iff] at hnle; push Not at hnle; obtain ⟨a, haS, ha_ge⟩ := hnle
  have hnle2 : ¬ a.rank ≤ (d : Ordinal.{0}) := fun h ↦
    ha_ge.not_gt (h.trans_lt (by norm_num : (d : Ordinal.{0}) < d + 1))
  rw [ZFSet.rank_le_iff] at hnle2; push Not at hnle2; obtain ⟨b, hba, hb_ge⟩ := hnle2
  have ha_le1 : a.rank ≤ (d : Ordinal.{0}) + 1 :=
    (Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem haS)).trans_eq (by push_cast; rfl)
  exact Order.add_one_le_iff.mpr (hb_ge.trans_lt (ZFSet.rank_lt_of_mem (ZFSet.mem_sep.mpr
    ⟨hS.mem_trans hba haS, (ZFSet.rank_lt_of_mem hba).trans_le ha_le1⟩)))

private noncomputable def transSetSuccEquiv (d : ℕ) :
    {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((d + 1 : ℕ) : Ordinal.{0}) + 1} ≃
      Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1},
        {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S'.1 d} where
  toFun := fun ⟨S, hS, hrk⟩ ↦
    let hS'_trans : (predTransSet d S).IsTransitive := fun _ hy _ hz ↦ by
      rw [predTransSet, ZFSet.mem_sep] at hy ⊢
      exact ⟨hS.mem_trans hz hy.1, (ZFSet.rank_lt_of_mem hz).trans hy.2⟩
    let hS'_rk := predTransSet_rank hS hrk
    ⟨⟨predTransSet d S, hS'_trans, hS'_rk⟩, ⟨topFinset d S (finite_coe_of_rank_eq_add_one hrk), by
        have hnle : ¬ S.rank ≤ ((d + 1 : ℕ) : Ordinal.{0}) := by
          rw [hrk]; exact (Order.lt_add_one_iff.mpr le_rfl).not_ge
        rw [ZFSet.rank_le_iff] at hnle; push Not at hnle; obtain ⟨a, haS, ha_ge⟩ := hnle
        exact ⟨a, Finset.mem_filter.mpr ⟨mem_zfSetToFinset.mpr haS,
          le_antisymm (Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem haS)) ha_ge⟩⟩,
      fun a ha ↦ by
        obtain ⟨haS, hark⟩ := Finset.mem_filter.mp ha; rw [mem_zfSetToFinset] at haS
        rw [mem_candidateTopFinset hS'_rk]; refine ⟨fun x hx ↦ ZFSet.mem_sep.mpr
          ⟨hS.mem_trans hx haS, by
            have := ZFSet.rank_lt_of_mem hx; rwa [hark, Nat.cast_succ] at this⟩, ?_⟩
        have hnle : ¬ a.rank ≤ (d : Ordinal.{0}) := by
          rw [hark, Nat.cast_succ]; exact (Order.lt_add_one_iff.mpr le_rfl).not_ge
        rw [ZFSet.rank_le_iff] at hnle; push Not at hnle; obtain ⟨b, hba, hb_ge⟩ := hnle
        have hb_lt := ZFSet.rank_lt_of_mem hba; rw [hark, Nat.cast_succ] at hb_lt
        exact ⟨b, hba, le_antisymm (Order.lt_add_one_iff.mp hb_lt) hb_ge⟩⟩⟩
  invFun := fun ⟨⟨S', hS', hrk'⟩, ⟨A, hAne, hA⟩⟩ ↦ ⟨S' ∪ finsetToZFSet A,
    fun _ hy _ hz ↦ (ZFSet.mem_union.mp hy).elim
      (fun h ↦ ZFSet.mem_union.mpr (.inl (hS'.mem_trans hz h)))
      (fun h ↦ ZFSet.mem_union.mpr (.inl (((mem_candidateTopFinset hrk').mp
        (hA (mem_finsetToZFSet.mp h))).1 hz))),
    le_antisymm (ZFSet.rank_le_iff.mpr fun _ hy ↦ by
        rcases ZFSet.mem_union.mp hy with hyS' | hyA
        · exact (hrk' ▸ ZFSet.rank_lt_of_mem hyS').trans
            (by rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]; norm_num)
        · rw [rank_eq_succ_of_mem_candidateTop hrk' (hA (mem_finsetToZFSet.mp hyA)),
            Nat.cast_succ, add_assoc, one_add_one_eq_two]; norm_num)
      (by
        obtain ⟨a, haA⟩ := hAne
        have hlt : a.rank < (S' ∪ finsetToZFSet A).rank :=
          ZFSet.rank_lt_of_mem (ZFSet.mem_union.mpr (.inr (mem_finsetToZFSet.mpr haA)))
        rw [rank_eq_succ_of_mem_candidateTop hrk' (hA haA), ← Nat.cast_succ] at hlt
        exact Order.add_one_le_iff.mpr hlt)⟩
  left_inv := fun ⟨S, _, hrk⟩ ↦ by
    apply Subtype.ext; ext z; simp only [ZFSet.mem_union, predTransSet, topFinset, ZFSet.mem_sep,
      mem_finsetToZFSet, Finset.mem_filter, mem_zfSetToFinset]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hzS ↦ ?_⟩
    rcases (Order.lt_add_one_iff.mp (hrk ▸ ZFSet.rank_lt_of_mem hzS)).eq_or_lt with heq | hlt
    · exact .inr ⟨hzS, heq⟩
    · exact .inl ⟨hzS, by rw [Nat.cast_succ] at hlt; exact hlt⟩
  right_inv := fun ⟨⟨S', _, hrk'⟩, ⟨A, _, hA⟩⟩ ↦ by
    have hS'_eq : predTransSet d (S' ∪ finsetToZFSet A) = S' := by
      ext z; rw [predTransSet, ZFSet.mem_sep, ZFSet.mem_union, mem_finsetToZFSet]
      refine ⟨fun ⟨hz, hz_lt⟩ ↦ hz.resolve_right fun hzA ↦ ?_,
        fun hzS' ↦ ⟨.inl hzS', hrk' ▸ ZFSet.rank_lt_of_mem hzS'⟩⟩
      rw [rank_eq_succ_of_mem_candidateTop hrk' (hA hzA)] at hz_lt; exact lt_irrefl _ hz_lt
    have hA_eq : ∀ hfin, topFinset d (S' ∪ finsetToZFSet A) hfin = A := fun hfin ↦ by
      ext z; simp only [topFinset, Finset.mem_filter, mem_zfSetToFinset, ZFSet.mem_union,
        mem_finsetToZFSet]
      refine ⟨fun ⟨hz, hzrk⟩ ↦ hz.resolve_left fun hzS' ↦ ?_, fun hzA ↦ ⟨.inr hzA, by
        rw [Nat.cast_succ]; exact rank_eq_succ_of_mem_candidateTop hrk' (hA hzA)⟩⟩
      have hlt := ZFSet.rank_lt_of_mem hzS'
      rw [hrk', ← Nat.cast_succ, hzrk] at hlt; exact lt_irrefl _ hlt
    exact transSetSuccPair_ext hS'_eq (hA_eq _)

private lemma transSetSuccEquiv_index {d : ℕ}
    (S : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((d + 1 : ℕ) : Ordinal.{0}) + 1}) :
    zfSetIndex S.1 (d + 1) = ((transSetSuccEquiv d S).2.1.card,
      (zfSetIndex (transSetSuccEquiv d S).1.1 d).1 +
        (zfSetIndex (transSetSuccEquiv d S).1.1 d).2) := by
  classical
  have hS'_rk := (transSetSuccEquiv d S).1.2.2
  have htop : Nat.card {a : S.1 // a.1.rank = ((d + 1 : ℕ) : Ordinal.{0})} =
      (transSetSuccEquiv d S).2.1.card := by
    let eTop : {a : S.1 // a.1.rank = ((d + 1 : ℕ) : Ordinal.{0})} ≃
        topFinset d S.1 (finite_coe_of_rank_eq_add_one S.2.2) :=
      ⟨fun ⟨⟨a, haS⟩, hark⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨mem_zfSetToFinset.mpr haS, hark⟩⟩,
        fun ⟨a, ha⟩ ↦ ⟨⟨a, mem_zfSetToFinset.mp (Finset.mem_filter.mp ha).1⟩,
          (Finset.mem_filter.mp ha).2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    change _ = (topFinset d S.1 (finite_coe_of_rank_eq_add_one S.2.2)).card
    rw [Nat.card_congr eTop, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hrest : Nat.card {a : S.1 // a.1.rank < ((d + 1 : ℕ) : Ordinal.{0})} =
      (zfSetIndex (transSetSuccEquiv d S).1.1 d).1 +
        (zfSetIndex (transSetSuccEquiv d S).1.1 d).2 := by
    rw [zfSetIndex_sum_eq_card hS'_rk]
    let eRest : {a : S.1 // a.1.rank < ((d + 1 : ℕ) : Ordinal.{0})} ≃ predTransSet d S.1 :=
      ⟨fun ⟨⟨a, haS⟩, hark⟩ ↦ ⟨a, ZFSet.mem_sep.mpr ⟨haS, by simpa [Nat.cast_succ] using hark⟩⟩,
        fun ⟨a, haS'⟩ ↦ ⟨⟨a, (ZFSet.mem_sep.mp haS').1⟩,
          by simpa [Nat.cast_succ] using (ZFSet.mem_sep.mp haS').2⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    exact Nat.card_congr eRest
  exact Prod.ext htop hrest

/-- Characterization of the index set `I_{d+1}` in terms of `I_d`:
`(T, U) ∈ indexSet (d + 1)` iff there exists `(t, u) ∈ indexSet d` with `U = t + u` and
`1 ≤ T ≤ 2 ^ (t + u) - 2 ^ u`. -/
theorem mem_indexSet_succ_iff (d T U : ℕ) :
    (T, U) ∈ indexSet (d + 1) ↔
      ∃ t u : ℕ, (t, u) ∈ indexSet d ∧ U = t + u ∧ 1 ≤ T ∧ T ≤ 2 ^ (t + u) - 2 ^ u := by
  classical
  rw [mem_indexSet_iff, indexCount, Nat.card_pos_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨C, hC⟩⟩, -⟩; let S := simpleRulegraphClassEquivTransSet (d + 1) C
    have hidx := ((simpleRulegraphClass_index_eq_zfSetIndex C).symm.trans hC).symm.trans
      (transSetSuccEquiv_index S)
    rcases Prod.ext_iff.mp hidx.symm with ⟨hT, hU⟩; dsimp only at hT hU
    let S' := (transSetSuccEquiv d S).1
    have hC'_pos : 0 < indexCount d (zfSetIndex S'.1 d).1 (zfSetIndex S'.1 d).2 :=
      Nat.card_pos_iff.mpr ⟨⟨⟨(simpleRulegraphClassEquivTransSet d).symm S', by
        rw [simpleRulegraphClass_index_eq_zfSetIndex, Equiv.apply_symm_apply]⟩⟩, inferInstance⟩
    exact ⟨(zfSetIndex S'.1 d).1, (zfSetIndex S'.1 d).2, mem_indexSet_iff.mpr hC'_pos, hU.symm,
      hT ▸ (transSetSuccEquiv d S).2.2.1.card_pos,
      hT ▸ (card_candidateTopFinset S'.2.2 ▸ Finset.card_le_card (transSetSuccEquiv d S).2.2.2)⟩
  · rintro ⟨t, u, htu, rfl, hT1, hTle⟩
    obtain ⟨⟨⟨C', hC'⟩⟩, -⟩ := Nat.card_pos_iff.mp (mem_indexSet_iff.mp htu)
    let S' := simpleRulegraphClassEquivTransSet d C'
    have hS'_idx := (simpleRulegraphClass_index_eq_zfSetIndex C').symm.trans hC'
    have hcand : (candidateTopFinset S'.1 d).card = 2 ^ (t + u) - 2 ^ u := by
      rw [card_candidateTopFinset S'.2.2, hS'_idx]
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (hcand ▸ hTle)
    let C := (simpleRulegraphClassEquivTransSet (d + 1)).symm
      ((transSetSuccEquiv d).symm ⟨S', ⟨A, Finset.card_pos.mp (hAcard.symm ▸ hT1), hAsub⟩⟩)
    refine ⟨⟨⟨C, ?_⟩⟩, inferInstance⟩
    rw [simpleRulegraphClass_index_eq_zfSetIndex C, Equiv.apply_symm_apply,
      transSetSuccEquiv_index, Equiv.apply_symm_apply]; exact Prod.ext hAcard (by rw [hS'_idx])

private lemma sum_filter_index_by_index {k : ℕ} [Fintype (SimpleRulegraphClass.{0} k)]
    (P : ℕ × ℕ → Prop) [DecidablePred P] (f : ℕ × ℕ → ℕ) :
    (∑ C ∈ Finset.univ.filter (fun C : SimpleRulegraphClass.{0} k ↦ P C.index), f C.index) =
      ∑ p ∈ (indexSet k).filter P, f p * indexCount k p.1 p.2 := by
  classical
  let e : (Σ p : ↥((indexSet k).filter P), {C : SimpleRulegraphClass.{0} k // C.index = p.1}) ≃
      ↥(Finset.univ.filter fun C : SimpleRulegraphClass.{0} k ↦ P C.index) :=
    ⟨fun ⟨⟨_, hp⟩, ⟨C, hC⟩⟩ ↦ ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hC.symm ▸ (Finset.mem_filter.mp hp).2⟩⟩,
      fun ⟨C, hC⟩ ↦ ⟨⟨C.index, Finset.mem_filter.mpr ⟨mem_indexSet_iff.mpr
        (Nat.card_pos_iff.mpr ⟨⟨⟨C, rfl⟩⟩, inferInstance⟩), (Finset.mem_filter.mp hC).2⟩⟩,
        ⟨C, rfl⟩⟩,
      fun ⟨_, ⟨_, hC⟩⟩ ↦ sigma_fiber_ext hC rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have : ∀ p : ℕ × ℕ, Fintype {C : SimpleRulegraphClass.{0} k // C.index = p} :=
    fun _ ↦ Fintype.ofFinite _
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun C : SimpleRulegraphClass.{0} k ↦ P C.index)
      (fun C ↦ f C.index), ← Fintype.sum_equiv e (fun x ↦ f x.1.1) (fun C ↦ f C.1.index)
      (fun ⟨⟨_, _⟩, ⟨_, hC⟩⟩ ↦ by simp [e, hC]), Fintype.sum_sigma]
  dsimp only; rw [Finset.sum_coe_sort ((indexSet k).filter P)
    (fun p ↦ ∑ _ : {C : SimpleRulegraphClass.{0} k // C.index = p}, f p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, indexCount,
    Nat.card_eq_fintype_card]

private lemma sigma_finset_snd_eq {α : Type 1} {P : α → Finset ZFSet.{0} → Prop}
    {p q : Σ z, Subtype (P z)} (h : p = q) : p.2.1 = q.2.1 := by cases h; rfl

private lemma powCardPair_ext {d T U : ℕ}
    {p q : Σ S' : {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1} //
        (zfSetIndex S'.1 d).1 + (zfSetIndex S'.1 d).2 = U},
      {A : Finset ZFSet.{0} // A ∈ (candidateTopFinset S'.1.1 d).powersetCard T}}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨⟨S₁, _⟩, ⟨A₁, _⟩⟩; rcases q with ⟨⟨S₂, _⟩, ⟨A₂, _⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Recurrence for `indexCount (d + 1) T U` when `1 ≤ T`. -/
theorem indexCount_succ_of_pos (d T U : ℕ) (hT : 1 ≤ T) :
    indexCount (d + 1) T U =
      ∑ p ∈ (indexSet d).filter (fun p ↦ p.1 + p.2 = U),
        Nat.choose (2 ^ (p.1 + p.2) - 2 ^ p.2) T * indexCount d p.1 p.2 := by
  classical
  let e1 : {C : SimpleRulegraphClass.{0} (d + 1) // C.index = (T, U)} ≃
      {S : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((d + 1 : ℕ) : Ordinal.{0}) + 1} //
        zfSetIndex S.1 (d + 1) = (T, U)} :=
    Equiv.subtypeEquiv (simpleRulegraphClassEquivTransSet (d + 1)) fun C ↦ by
      rw [simpleRulegraphClass_index_eq_zfSetIndex C]
  let e2 : {S : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((d + 1 : ℕ) : Ordinal.{0}) + 1} //
        zfSetIndex S.1 (d + 1) = (T, U)} ≃
      Σ S' : {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1} //
          (zfSetIndex S'.1 d).1 + (zfSetIndex S'.1 d).2 = U},
        {A : Finset ZFSet.{0} // A ∈ (candidateTopFinset S'.1.1 d).powersetCard T} :=
    { toFun := fun ⟨S, hS⟩ ↦ let hidx := (transSetSuccEquiv_index S).symm.trans hS
        ⟨⟨(transSetSuccEquiv d S).1, (Prod.ext_iff.mp hidx).2⟩, ⟨(transSetSuccEquiv d S).2.1,
          Finset.mem_powersetCard.mpr ⟨(transSetSuccEquiv d S).2.2.2, (Prod.ext_iff.mp hidx).1⟩⟩⟩
      invFun := fun ⟨⟨S', hS'⟩, ⟨A, hA⟩⟩ ↦ ⟨(transSetSuccEquiv d).symm ⟨S', ⟨A, Finset.card_pos.mp
          ((Finset.mem_powersetCard.mp hA).2.symm ▸ hT), (Finset.mem_powersetCard.mp hA).1⟩⟩, by
        rw [transSetSuccEquiv_index, Equiv.apply_symm_apply]
        exact Prod.ext (Finset.mem_powersetCard.mp hA).2 hS'⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext ((transSetSuccEquiv d).left_inv S)
      right_inv := fun ⟨⟨S', _⟩, ⟨A, hA⟩⟩ ↦ by
        let x : Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1},
            {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S'.1 d} :=
          ⟨S', ⟨A, Finset.card_pos.mp ((Finset.mem_powersetCard.mp hA).2.symm ▸ hT),
            (Finset.mem_powersetCard.mp hA).1⟩⟩
        have hr := Equiv.apply_symm_apply (transSetSuccEquiv d) x
        have h1 : (transSetSuccEquiv d ((transSetSuccEquiv d).symm x)).1 = S' :=
          congrArg Sigma.fst hr
        have h2 : (transSetSuccEquiv d ((transSetSuccEquiv d).symm x)).2.1 = A :=
          sigma_finset_snd_eq hr
        exact powCardPair_ext h1 h2 }
  have : Fintype (SimpleRulegraphClass.{0} d) := Fintype.ofFinite _
  let e3 : {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1} //
        (zfSetIndex S'.1 d).1 + (zfSetIndex S'.1 d).2 = U} ≃
      ↥(Finset.univ.filter fun C' : SimpleRulegraphClass.{0} d ↦ C'.index.1 + C'.index.2 = U) :=
    ⟨fun ⟨S', hS'⟩ ↦ ⟨(simpleRulegraphClassEquivTransSet d).symm S', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [simpleRulegraphClass_index_eq_zfSetIndex, Equiv.apply_symm_apply]; exact hS'⟩⟩,
      fun ⟨C', hC'⟩ ↦ ⟨simpleRulegraphClassEquivTransSet d C', by
        rw [← simpleRulegraphClass_index_eq_zfSetIndex C']; exact (Finset.mem_filter.mp hC').2⟩,
      fun ⟨S', _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ S'),
      fun ⟨C', _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ C')⟩
  have : Fintype {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (d : Ordinal.{0}) + 1} //
      (zfSetIndex S'.1 d).1 + (zfSetIndex S'.1 d).2 = U} := Fintype.ofEquiv _ e3.symm
  rw [indexCount, Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_eq : (∑ S' : {S' : {S' : ZFSet.{0} // S'.IsTransitive ∧
      S'.rank = (d : Ordinal.{0}) + 1} // (zfSetIndex S'.1 d).1 + (zfSetIndex S'.1 d).2 = U},
      Fintype.card {A : Finset ZFSet.{0} // A ∈ (candidateTopFinset S'.1.1 d).powersetCard T}) =
      ∑ C' ∈ Finset.univ.filter (fun C' : SimpleRulegraphClass.{0} d ↦
        C'.index.1 + C'.index.2 = U),
        Nat.choose (2 ^ (C'.index.1 + C'.index.2) - 2 ^ C'.index.2) T := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun C' : SimpleRulegraphClass.{0} d ↦
      C'.index.1 + C'.index.2 = U) fun C' ↦ Nat.choose (2 ^ (C'.index.1 + C'.index.2) -
        2 ^ C'.index.2) T]
    refine Fintype.sum_equiv e3 _ _ fun S' ↦ ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, card_candidateTopFinset S'.1.2.2]
    dsimp [e3]; rw [simpleRulegraphClass_index_eq_zfSetIndex, Equiv.apply_symm_apply]
  rw [hsum_eq]; exact sum_filter_index_by_index (fun p ↦ p.1 + p.2 = U)
    (fun p ↦ Nat.choose (2 ^ (p.1 + p.2) - 2 ^ p.2) T)

/-- Recurrence for `x_{d+1,T,U}` when `(T, U) ∈ I_{d+1}`. -/
theorem indexCount_succ {d T U : ℕ} (hTU : (T, U) ∈ indexSet (d + 1)) :
    indexCount (d + 1) T U =
      ∑ p ∈ (indexSet d).filter (fun p ↦ p.1 + p.2 = U),
        Nat.choose (2 ^ (p.1 + p.2) - 2 ^ p.2) T * indexCount d p.1 p.2 :=
  indexCount_succ_of_pos d T U ((mem_indexSet_succ_iff d T U).mp hTU).choose_spec.choose_spec.2.2.1

private noncomputable def nonemptySubsetEquiv [DecidableEq (Finset ZFSet.{0})]
    (cand : Finset ZFSet.{0}) :
    {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ cand} ≃ ↥(cand.powerset.erase ∅) :=
  ⟨fun ⟨A, hAne, hAsub⟩ ↦ ⟨A, Finset.mem_erase.mpr ⟨hAne.ne_empty, Finset.mem_powerset.mpr hAsub⟩⟩,
    fun ⟨A, hA⟩ ↦ ⟨A, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1,
      Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2⟩, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma classSubsetPair_ext {k : ℕ}
    {p q : Σ C' : SimpleRulegraphClass.{0} k,
      {A : Finset ZFSet.{0} // A.Nonempty ∧
        A ⊆ candidateTopFinset (simpleRulegraphClassEquivTransSet k C').1 k}}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨C₁, ⟨A₁, _⟩⟩; rcases q with ⟨C₂, ⟨A₂, _⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Alternate recurrence for `x_d` when `1 ≤ d`:
`x_d = ∑ (t, u) ∈ I_{d - 1}, (2 ^ (2 ^ (t + u) - 2 ^ u) - 1) * x_{d - 1, t, u}`. -/
theorem simpleRulegraphCount_eq_sum_pred {d : ℕ} (hd : 1 ≤ d) :
    simpleRulegraphCount d =
      ∑ p ∈ indexSet (d - 1),
        (2 ^ (2 ^ (p.1 + p.2) - 2 ^ p.2) - 1) * indexCount (d - 1) p.1 p.2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_sub_cancel]; classical
  let e2 : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((k + 1 : ℕ) : Ordinal.{0}) + 1} ≃
      Σ C' : SimpleRulegraphClass.{0} k,
        {A : Finset ZFSet.{0} // A.Nonempty ∧
          A ⊆ candidateTopFinset (simpleRulegraphClassEquivTransSet k C').1 k} :=
    ⟨fun S ↦ ⟨(simpleRulegraphClassEquivTransSet k).symm (transSetSuccEquiv k S).1,
        ⟨(transSetSuccEquiv k S).2.1, (transSetSuccEquiv k S).2.2.1, by
          rw [Equiv.apply_symm_apply]; exact (transSetSuccEquiv k S).2.2.2⟩⟩,
      fun ⟨C', A, hAne, hAsub⟩ ↦
        (transSetSuccEquiv k).symm ⟨simpleRulegraphClassEquivTransSet k C', ⟨A, hAne, hAsub⟩⟩,
      fun S ↦ by
        have heq : (⟨simpleRulegraphClassEquivTransSet k ((simpleRulegraphClassEquivTransSet k).symm
            (transSetSuccEquiv k S).1), ⟨(transSetSuccEquiv k S).2.1,
            (transSetSuccEquiv k S).2.2.1, by
              rw [Equiv.apply_symm_apply]; exact (transSetSuccEquiv k S).2.2.2⟩⟩ :
            Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (k : Ordinal.{0}) + 1},
              {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S'.1 k}) =
            transSetSuccEquiv k S := transSetSuccPair_ext (congrArg Subtype.val
          (Equiv.apply_symm_apply (simpleRulegraphClassEquivTransSet k) _)) rfl
        exact (congrArg (transSetSuccEquiv k).symm heq).trans ((transSetSuccEquiv k).left_inv S),
      fun ⟨C', ⟨A, hAne, hAsub⟩⟩ ↦ by
        let x : Σ S' : {S' : ZFSet.{0} // S'.IsTransitive ∧ S'.rank = (k : Ordinal.{0}) + 1},
            {A : Finset ZFSet.{0} // A.Nonempty ∧ A ⊆ candidateTopFinset S'.1 k} :=
          ⟨simpleRulegraphClassEquivTransSet k C', ⟨A, hAne, hAsub⟩⟩
        have hr := Equiv.apply_symm_apply (transSetSuccEquiv k) x
        have h1 : (simpleRulegraphClassEquivTransSet k).symm
            (transSetSuccEquiv k ((transSetSuccEquiv k).symm x)).1 = C' := by
          rw [congrArg Sigma.fst hr, Equiv.symm_apply_apply]
        have h2 : (transSetSuccEquiv k ((transSetSuccEquiv k).symm x)).2.1 = A :=
          sigma_finset_snd_eq hr
        exact classSubsetPair_ext h1 h2⟩
  have : Fintype (SimpleRulegraphClass.{0} k) := Fintype.ofFinite _
  have : ∀ C' : SimpleRulegraphClass.{0} k, Fintype {A : Finset ZFSet.{0} // A.Nonempty ∧
      A ⊆ candidateTopFinset (simpleRulegraphClassEquivTransSet k C').1 k} := fun C' ↦
    Fintype.ofEquiv _ (nonemptySubsetEquiv _).symm
  rw [simpleRulegraphCount, Nat.card_congr ((simpleRulegraphClassEquivTransSet (k + 1)).trans e2),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_eq : (∑ C' : SimpleRulegraphClass.{0} k,
      Fintype.card {A : Finset ZFSet.{0} // A.Nonempty ∧
        A ⊆ candidateTopFinset (simpleRulegraphClassEquivTransSet k C').1 k}) =
      ∑ C' ∈ Finset.univ.filter (fun _ : SimpleRulegraphClass.{0} k ↦ True),
        (2 ^ (2 ^ (C'.index.1 + C'.index.2) - 2 ^ C'.index.2) - 1) := by
    rw [Finset.filter_true]; refine Finset.sum_congr rfl fun C' _ ↦ ?_
    let S' := simpleRulegraphClassEquivTransSet k C'
    rw [Fintype.card_congr (nonemptySubsetEquiv _), Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      card_candidateTopFinset S'.2.2, simpleRulegraphClass_index_eq_zfSetIndex C']
  rw [hsum_eq, sum_filter_index_by_index (fun _ ↦ True)
    (fun p ↦ 2 ^ (2 ^ (p.1 + p.2) - 2 ^ p.2) - 1), Finset.filter_true]

/-! ### 6. Small values (`d = 0, 1, 2, 3`) -/

private lemma transRank0_unique
    (S : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((0 : ℕ) : Ordinal.{0}) + 1}) :
    S.1 = ({∅} : ZFSet.{0}) := by
  rcases S with ⟨S, _, hrk⟩; rw [Nat.cast_zero, zero_add] at hrk
  have hne : S ≠ ∅ := by rintro rfl; rw [ZFSet.rank_empty] at hrk; exact zero_ne_one hrk
  ext x; rw [ZFSet.mem_singleton]
  refine ⟨fun hx ↦ (ZFSet.eq_empty x).mpr fun y hy ↦ ((Order.lt_one_iff.mp
      (hrk ▸ ZFSet.rank_lt_of_mem hx) ▸ ZFSet.rank_lt_of_mem hy).not_ge zero_le).elim, fun hx ↦ ?_⟩
  subst hx; obtain ⟨y, hy⟩ := (ZFSet.eq_empty_or_nonempty S).resolve_left hne
  have hy_eq : y = ∅ := (ZFSet.eq_empty y).mpr fun z hz ↦ ((Order.lt_one_iff.mp
    (hrk ▸ ZFSet.rank_lt_of_mem hy) ▸ ZFSet.rank_lt_of_mem hz).not_ge zero_le).elim
  rwa [← hy_eq]

/-- For `d = 0`, `{∅}` is the unique transitive `ZFSet` of rank `1`. -/
theorem indexSet_zero : indexSet 0 = {(1, 0)} := by
  let S0 : {S : ZFSet.{0} // S.IsTransitive ∧ S.rank = ((0 : ℕ) : Ordinal.{0}) + 1} := ⟨{∅},
    fun _ hy ↦ (by rw [ZFSet.mem_singleton] at hy; subst hy; exact ZFSet.empty_subset _), by simp⟩
  have hidx0 : zfSetIndex S0.1 0 = (1, 0) := by
    rw [zfSetIndex]; let e1 : {a : S0.1 // a.1.rank = ((0 : ℕ) : Ordinal.{0})} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨⟨∅, ZFSet.mem_singleton.mpr rfl⟩, by simp⟩,
        fun ⟨⟨a, ha⟩, _⟩ ↦ by have : a = ∅ := ZFSet.mem_singleton.mp ha; subst this; rfl,
        fun _ ↦ rfl⟩
    have e2 : IsEmpty {a : S0.1 // a.1.rank < ((0 : ℕ) : Ordinal.{0})} :=
      ⟨fun ⟨_, ha⟩ ↦ by simp at ha⟩
    exact Prod.ext (by rw [Nat.card_congr e1]; simp) (@Nat.card_of_isEmpty _ e2)
  ext ⟨t, u⟩; rw [Finset.mem_singleton, mem_indexSet_iff, indexCount, Nat.card_pos_iff]
  refine ⟨fun ⟨⟨⟨C, hC⟩⟩, _⟩ ↦ ?_, fun htu ↦ ?_⟩
  · have hS : simpleRulegraphClassEquivTransSet 0 C = S0 := Subtype.ext (transRank0_unique _)
    have hidx := (simpleRulegraphClass_index_eq_zfSetIndex C).symm.trans hC
    rw [hS, hidx0] at hidx; exact hidx.symm
  · rcases Prod.ext_iff.mp htu with ⟨rfl, rfl⟩
    refine ⟨⟨⟨(simpleRulegraphClassEquivTransSet 0).symm S0, ?_⟩⟩, inferInstance⟩
    rw [simpleRulegraphClass_index_eq_zfSetIndex, Equiv.apply_symm_apply, hidx0]

/-- `indexCount 0 1 0 = 1`. -/
theorem indexCount_zero : indexCount 0 1 0 = 1 := by
  have : Subsingleton {C : SimpleRulegraphClass.{0} 0 // C.index = (1, 0)} :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext ((simpleRulegraphClassEquivTransSet 0).injective
      (Subtype.ext ((transRank0_unique _).trans (transRank0_unique _).symm)))⟩
  have : Nonempty {C : SimpleRulegraphClass.{0} 0 // C.index = (1, 0)} :=
    (Nat.card_pos_iff.mp (mem_indexSet_iff.mp (by rw [indexSet_zero]; simp))).1
  exact Nat.card_unique

/-- `simpleRulegraphCount 0 = 1`. -/
theorem simpleRulegraphCount_zero : simpleRulegraphCount 0 = 1 := by
  rw [simpleRulegraphCount_eq_sum_indexCount, indexSet_zero, Finset.sum_singleton, indexCount_zero]

/-- For `d = 1`, `I₁ = {(1, 1)}`. -/
theorem indexSet_one : indexSet 1 = {(1, 1)} := by
  ext ⟨T, U⟩; rw [mem_indexSet_succ_iff, indexSet_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, htu, hU, _, hTle⟩ ↦ (by
    rcases Prod.ext_iff.mp (Finset.mem_singleton.mp htu) with ⟨rfl, rfl⟩
    norm_num at hTle; exact Prod.ext (by omega) hU), fun hTU ↦ (by
    rcases Prod.ext_iff.mp hTU with ⟨rfl, rfl⟩
    exact ⟨1, 0, Finset.mem_singleton.mpr rfl, rfl, le_rfl, by norm_num⟩)⟩

/-- `indexCount 1 1 1 = 1`. -/
theorem indexCount_one : indexCount 1 1 1 = 1 := by
  rw [indexCount_succ (by rw [indexSet_one]; simp), indexSet_zero, Finset.filter_singleton]
  simp [indexCount_zero]

/-- `simpleRulegraphCount 1 = 1`. -/
theorem simpleRulegraphCount_one : simpleRulegraphCount 1 = 1 := by
  rw [simpleRulegraphCount_eq_sum_indexCount, indexSet_one, Finset.sum_singleton, indexCount_one]

/-- For `d = 2`, `I₂ = {(1, 2), (2, 2)}`. -/
theorem indexSet_two : indexSet 2 = {(1, 2), (2, 2)} := by
  ext ⟨T, U⟩; rw [mem_indexSet_succ_iff, indexSet_one, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, htu, hU, _, hTle⟩ ↦ (by
    rcases Prod.ext_iff.mp (Finset.mem_singleton.mp htu) with ⟨rfl, rfl⟩
    norm_num at hTle; rcases show T = 1 ∨ T = 2 by omega with rfl | rfl <;> simp [hU]), fun h ↦ (by
    rcases h with h | h <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    · exact ⟨1, 1, Finset.mem_singleton.mpr rfl, rfl, le_rfl, by norm_num⟩
    · exact ⟨1, 1, Finset.mem_singleton.mpr rfl, rfl, by omega, by norm_num⟩)⟩

/-- `indexCount 2 1 2 = 2` and `indexCount 2 2 2 = 1`. -/
theorem indexCount_two : indexCount 2 1 2 = 2 ∧ indexCount 2 2 2 = 1 := by constructor <;>
  (rw [indexCount_succ (by rw [indexSet_two]; simp), indexSet_one, Finset.filter_singleton]; simp
    [indexCount_one])

/-- `simpleRulegraphCount 2 = 3`. -/
theorem simpleRulegraphCount_two : simpleRulegraphCount 2 = 3 := by
  rw [simpleRulegraphCount_eq_sum_indexCount, indexSet_two, Finset.sum_pair (by decide),
    indexCount_two.1, indexCount_two.2]

/-- `simpleRulegraphCount 3 = 4125`. -/
theorem simpleRulegraphCount_three : simpleRulegraphCount 3 = 4125 := by
  rw [simpleRulegraphCount_eq_sum_pred (by omega), show (3 - 1 : ℕ) = 2 by rfl, indexSet_two,
    Finset.sum_pair (by decide)]; norm_num [indexCount_two.1, indexCount_two.2]

end TransitiveInduction

end RulegraphEnumeration

/-! ### 7. Rigidity and extremal birthday/size bounds -/

section RigidityAndExtremals

/-- Every digraph automorphism of a simple rulegraph is the identity. -/
theorem simple_rigid {R : Rulegraph.{u}} (hR : R.IsSimple) (φ : R.digraph.Iso R.digraph) :
    φ = RelIso.refl _ :=
  RelIso.ext fun p ↦ canonicalSet_injective_of_isSimple hR
    (canonicalSet_map (Digraph.Iso.isOptionPreserving φ) p)

private lemma subgamegraph_val_isOptionPreserving (R : Rulegraph.{u}) (p : R) :
    IsOptionPreserving (R.subgamegraph p).digraph R.digraph R.subgamegraphVal := by
  intro x; ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image]
  exact ⟨fun hadj ↦ ⟨R.subgamegraphMk y ((R.subgamegraphProp x).tail hadj),
      (R.subgamegraph_adj_iff p _ _).mpr hadj, R.subgamegraphVal_mk y _⟩,
    fun ⟨_, hxz, hzy⟩ ↦ hzy ▸ (R.subgamegraph_adj_iff p _ _).mp hxz⟩

/-- If `R` is simple and the subgamegraphs `R_p` and `R_q` are isomorphic, then `p = q`. -/
theorem eq_of_subgamegraph_iso {R : Rulegraph.{u}} (hR : R.IsSimple) {p q : R}
    (hiso : Nonempty ((R.subgamegraph p).digraph.Iso (R.subgamegraph q).digraph)) : p = q := by
  obtain ⟨φ⟩ := hiso; have hstart : φ (R.subgamegraph p).start = (R.subgamegraph q).start :=
    (R.subgamegraph q).unique_source _ (φ.isSource_iff.mpr (R.subgamegraph p).isSource_start)
  have hp := canonicalSet_map (subgamegraph_val_isOptionPreserving R p) (R.subgamegraph p).start
  have hq := canonicalSet_map (subgamegraph_val_isOptionPreserving R q) (R.subgamegraph q).start
  have hm := canonicalSet_map (Digraph.Iso.isOptionPreserving φ) (R.subgamegraph p).start
  rw [R.subgamegraphVal_start p] at hp; rw [R.subgamegraphVal_start q] at hq
  rw [hstart] at hm; exact canonicalSet_injective_of_isSimple hR (hp.trans (hm.symm.trans hq.symm))

/-- If `R` is simple and `R_p` and `R_q` are isomorphic, then `R_p = R_q`. -/
theorem subgamegraph_eq_of_iso {R : Rulegraph.{u}} (hR : R.IsSimple) {p q : R}
    (hiso : Nonempty ((R.subgamegraph p).digraph.Iso (R.subgamegraph q).digraph)) :
    R.subgamegraph p = R.subgamegraph q := congrArg R.subgamegraph (eq_of_subgamegraph_iso hR hiso)

/-- The maximal simple rulegraph `MRulegraph d` (`M^d`) on
`ZFSet.vonNeumann ((d : Ordinal.{0}) + 1)` with arcs `A → B` iff `B ∈ A`. -/
noncomputable def MRulegraph (d : ℕ) : Rulegraph.{0} :=
  zfSetTransRulegraph (ZFSet.vonNeumann ((d : Ordinal.{0}) + 1))

/-- Canonical equivalence identifying positions of `MRulegraph d` with
`ZFSet.vonNeumann ((d : Ordinal.{0}) + 1)`. -/
noncomputable def MRulegraphEquiv (d : ℕ) :
    MRulegraph d ≃ ZFSet.vonNeumann ((d : Ordinal.{0}) + 1) :=
  zfSetTransEquiv (ZFSet.vonNeumann ((d : Ordinal.{0}) + 1))

/-- Adjacency in `MRulegraph d` is reverse set membership. -/
@[simp] theorem MRulegraph_adj_iff (d : ℕ) (A B : MRulegraph d) :
    (MRulegraph d).digraph.Adj A B ↔ (MRulegraphEquiv d B).1 ∈ (MRulegraphEquiv d A).1 :=
  zfSetTransRulegraph_adj_iff (ZFSet.vonNeumann ((d : Ordinal.{0}) + 1)) A B

/-- `MRulegraph d` is simple. -/
theorem MRulegraph_isSimple (d : ℕ) : (MRulegraph d).IsSimple :=
  zfSetTransRulegraph_isSimple (ZFSet.isTransitive_vonNeumann _)

/-- `MRulegraph d` has `tetration d` positions. -/
theorem MRulegraph_card (d : ℕ) : Nat.card (MRulegraph d) = tetration d :=
  (Nat.card_congr (MRulegraphEquiv d)).trans (card_vonNeumann_add_one _)

/-- `MRulegraph d` is nonempty. -/
theorem MRulegraph_nonempty (d : ℕ) : Nonempty (MRulegraph d) :=
  ((zfSetTransRulegraph_nonempty_fbdRulegraph_iff (ZFSet.isTransitive_vonNeumann _) d).mpr
    (ZFSet.rank_vonNeumann _)).1

/-- `MRulegraph d` has formal birthday `d`. -/
theorem MRulegraph_fbdRulegraph (d : ℕ) : (MRulegraph d).fbdRulegraph = (d : Ordinal.{0}) :=
  ((zfSetTransRulegraph_nonempty_fbdRulegraph_iff (ZFSet.isTransitive_vonNeumann _) d).mpr
    (ZFSet.rank_vonNeumann _)).2

private noncomputable def singletonChain : ℕ → ZFSet.{0}
  | 0 => ∅ | k + 1 => {singletonChain k}

@[simp] private lemma rank_singletonChain (k : ℕ) :
    (singletonChain k).rank = (k : Ordinal.{0}) := by
  induction k with | zero => simp [singletonChain] | succ k ih => simp [singletonChain, ih]

private noncomputable def fbdChainMap {R : Rulegraph.{u}} {d : ℕ} (hne : Nonempty R)
    (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) (k : Fin (d + 1)) : R :=
  (exists_fbd_eq_of_le_fbdRulegraph hne hfbd (Nat.lt_succ_iff.mp k.2)).choose

private lemma fbdChainMap_fbd {R : Rulegraph.{u}} {d : ℕ} (hne : Nonempty R)
    (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) (k : Fin (d + 1)) :
    R.fbd (fbdChainMap hne hfbd k) = (k.1 : Ordinal.{u}) :=
  (exists_fbd_eq_of_le_fbdRulegraph hne hfbd (Nat.lt_succ_iff.mp k.2)).choose_spec

private lemma fbdChainMap_injective {R : Rulegraph.{u}} {d : ℕ} (hne : Nonempty R)
    (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) : Function.Injective (fbdChainMap hne hfbd) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective
    (by rw [← fbdChainMap_fbd hne hfbd, ← fbdChainMap_fbd hne hfbd, h] : (_ : Ordinal.{u}) = _))

/-- There exists a nonempty simple rulegraph with `m` positions and formal birthday `d` iff
`d + 1 ≤ m ∧ m ≤ tetration d`. -/
theorem exists_simple_rulegraph_card_fbd_iff (d m : ℕ) :
    (∃ R : Rulegraph.{0},
        R.IsSimple ∧ Nonempty R ∧ Nat.card R = m ∧ R.fbdRulegraph = (d : Ordinal.{0})) ↔
      d + 1 ≤ m ∧ m ≤ tetration d := by
  classical
  constructor
  · rintro ⟨R, hR, hne, rfl, hfbd⟩; have : Finite R := finite_of_isSimple_fbdRulegraph_le hR hfbd.le
    refine ⟨?_, (card_le_tetration_of_isSimple_fbdRulegraph_le hR hfbd.le).2⟩
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective _ (fbdChainMap_injective hne hfbd)
  · rintro ⟨_, hhi⟩; have hfinV := finite_coe_vonNeumann (d + 1); rw [Nat.cast_succ] at hfinV
    let U := zfSetToFinset (ZFSet.vonNeumann ((d : Ordinal.{0}) + 1)) hfinV
    have hU_card : U.card = tetration d := by
      rw [card_zfSetToFinset hfinV, card_vonNeumann_add_one.{0} d]
    let P := (Finset.range (d + 1)).image singletonChain
    have hP_inj : Function.Injective singletonChain := fun _ _ h ↦
      Nat.cast_injective (by simpa only [rank_singletonChain] using congrArg ZFSet.rank h)
    have hP_sub_U : P ⊆ U := fun _ hx ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; refine mem_zfSetToFinset.mpr ?_
      rw [ZFSet.mem_vonNeumann, rank_singletonChain, Order.lt_add_one_iff]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hP_trans : ∀ x ∈ P, ∀ y ∈ x, y ∈ P := fun _ hx y hy ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      cases k with
      | zero => exact (ZFSet.notMem_empty y hy).elim
      | succ k' =>
        rw [singletonChain, ZFSet.mem_singleton] at hy; subst hy
        exact Finset.mem_image.mpr
          ⟨k', Finset.mem_range.mpr (lt_trans (Nat.lt_succ_self _) (Finset.mem_range.mp hk)), rfl⟩
    have hex : ∀ k : ℕ, d + 1 + k ≤ U.card → ∃ S : Finset ZFSet.{0}, P ⊆ S ∧ S ⊆ U ∧
        (∀ x ∈ S, ∀ y ∈ x, y ∈ S) ∧ S.card = d + 1 + k := fun k ↦ by induction k with
      | zero => intro _; exact ⟨P, Finset.Subset.rfl, hP_sub_U, hP_trans,
          by rw [Finset.card_image_of_injective _ hP_inj, Finset.card_range]⟩
      | succ k ih =>
        intro hle; obtain ⟨S, hPS, hSU, hStrans, hScard⟩ := ih (by omega)
        have hne_diff : (U \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
          intro hUS; have := Finset.card_le_card hUS; omega
        obtain ⟨x, hx_diff, hx_min⟩ := (U \ S).exists_min_image ZFSet.rank hne_diff
        refine ⟨insert x S, hPS.trans (Finset.subset_insert _ _), Finset.insert_subset_iff.mpr
          ⟨(Finset.mem_sdiff.mp hx_diff).1, hSU⟩, fun a ha y hy ↦ ?_, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx_diff).2, hScard]; ring⟩
        rcases Finset.mem_insert.mp ha with rfl | haS
        · have hyU : y ∈ U := mem_zfSetToFinset.mpr ((ZFSet.isTransitive_vonNeumann _).mem_trans
            hy (mem_zfSetToFinset.mp (Finset.mem_sdiff.mp hx_diff).1))
          by_cases hyS : y ∈ S
          · exact Finset.mem_insert.mpr (.inr hyS)
          · exact ((ZFSet.rank_lt_of_mem hy).not_ge
              (hx_min y (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩))).elim
        · exact Finset.mem_insert.mpr (.inr (hStrans a haS y hy))
    obtain ⟨Sfin, hPS, hSU, hStrans, hScard⟩ := hex (m - (d + 1)) (by omega)
    let S := finsetToZFSet Sfin
    have hS_trans : S.IsTransitive := fun _ hy _ hz ↦
      mem_finsetToZFSet.mpr (hStrans _ (mem_finsetToZFSet.mp hy) _ hz)
    have hS_rk : S.rank = (d : Ordinal.{0}) + 1 := le_antisymm (ZFSet.rank_le_iff.mpr fun _ ha ↦
        ZFSet.mem_vonNeumann.mp (mem_zfSetToFinset.mp (hSU (mem_finsetToZFSet.mp ha))))
      (Order.add_one_le_iff.mpr (by
        have hlt := ZFSet.rank_lt_of_mem (mem_finsetToZFSet.mpr (hPS
          (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d), rfl⟩)))
        rwa [rank_singletonChain] at hlt))
    have hpair := (zfSetTransRulegraph_nonempty_fbdRulegraph_iff hS_trans d).mpr hS_rk
    have hcard_R : Nat.card (zfSetTransRulegraph S) = m := by
      let e : zfSetTransRulegraph S ≃ Sfin := (zfSetTransEquiv S).trans
        ⟨fun ⟨a, ha⟩ ↦ ⟨a, mem_finsetToZFSet.mp ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, mem_finsetToZFSet.mpr ha⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]; omega
    exact ⟨zfSetTransRulegraph S, zfSetTransRulegraph_isSimple hS_trans, hpair.1, hcard_R, hpair.2⟩

/-- Any nonempty simple rulegraph with `tetration d` positions and formal birthday `d` is
isomorphic to `MRulegraph d`. -/
theorem unique_simple_rulegraph_tetration {R : Rulegraph.{0}} {d : ℕ} (hR : R.IsSimple)
    (hcard : Nat.card R = tetration d) (hfbd : R.fbdRulegraph = (d : Ordinal.{0})) :
    Nonempty (R.digraph.Iso (MRulegraph d).digraph) := by
  have : Finite R := finite_of_isSimple_fbdRulegraph_le hR hfbd.le
  have : Finite (MRulegraph d) :=
    finite_of_isSimple_fbdRulegraph_le (MRulegraph_isSimple d) (MRulegraph_fbdRulegraph d).le
  let f : R → MRulegraph d := fun p ↦ (MRulegraphEquiv d).symm ⟨canonicalSet R p, by
    rw [ZFSet.mem_vonNeumann, canonicalSet_rank_eq_fbd, Order.lt_add_one_iff]
    exact (Ordinal.le_iSup R.fbd p).trans hfbd.le⟩
  have hf_bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ canonicalSet_injective_of_isSimple hR
      (by simpa [f] using congrArg (fun x ↦ (MRulegraphEquiv d x).1) h),
      hcard.trans (MRulegraph_card d).symm⟩
  refine ⟨⟨Equiv.ofBijective f hf_bij, @fun p q ↦ ?_⟩⟩
  change (MRulegraph d).digraph.Adj (f p) (f q) ↔ R.digraph.Adj p q; rw [MRulegraph_adj_iff]
  simp only [f, Equiv.apply_symm_apply, mem_canonicalSet_iff, Rulegraph.mem_opt_iff]
  exact ⟨fun ⟨_, hpr, hrq⟩ ↦ canonicalSet_injective_of_isSimple hR hrq ▸ hpr,
    fun hpq ↦ ⟨q, hpq, rfl⟩⟩

/-! ### 8. Minimal-size simple rulegraphs of formal birthday `d` -/

private def OptionalArc (d : ℕ) := {p : Fin (d + 1) × Fin (d + 1) // p.2.1 + 1 < p.1.1}
private instance (d : ℕ) : Fintype (OptionalArc d) :=
  inferInstanceAs (Fintype {p : Fin (d + 1) × Fin (d + 1) // p.2.1 + 1 < p.1.1})
private instance (d : ℕ) : DecidableEq (OptionalArc d) :=
  inferInstanceAs (DecidableEq {p : Fin (d + 1) × Fin (d + 1) // p.2.1 + 1 < p.1.1})

private lemma card_optionalArc (d : ℕ) : Fintype.card (OptionalArc d) = (d + 1).choose 2 - d := by
  induction d with
  | zero => have : IsEmpty (OptionalArc 0) := ⟨fun ⟨⟨_, _⟩, h⟩ ↦ by dsimp at h; omega⟩; simp
  | succ k ih =>
    let hsplit : OptionalArc (k + 1) ≃ OptionalArc k ⊕ Fin k :=
      ⟨fun ⟨⟨j, i⟩, h⟩ ↦ if hj : j.1 < k + 1 then .inl ⟨⟨⟨j.1, hj⟩, ⟨i.1, by dsimp at h; omega⟩⟩,
          h⟩ else .inr ⟨i.1, by have := j.2; dsimp at h; omega⟩,
        fun | .inl ⟨⟨j, i⟩, h⟩ => ⟨⟨j.castSucc, i.castSucc⟩, h⟩
            | .inr i => ⟨⟨⟨k + 1, Nat.lt_succ_self _⟩, ⟨i.1, by omega⟩⟩, by dsimp; omega⟩,
        fun ⟨⟨j, _⟩, h⟩ ↦ by
          dsimp at h ⊢; by_cases hj : j.1 < k + 1
          · rw [dite_eq_left hj]; rfl
          · rw [dite_eq_right hj]; have hjk : j.1 = k + 1 := by have := j.2; omega
            exact Subtype.ext (Prod.ext (Fin.ext hjk.symm) rfl),
        fun | .inl ⟨⟨j, _⟩, _⟩ => by dsimp; simp [Nat.lt_succ_iff.mp j.2]
            | .inr _ => by dsimp; simp⟩
    have hchoose_le : ∀ n : ℕ, n ≤ (n + 1).choose 2 := fun n ↦ by induction n with
      | zero => simp | succ m _ => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    have hrec : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Fintype.card_congr hsplit, Fintype.card_sum, ih, Fintype.card_fin, hrec]
    have := hchoose_le k; omega

private def pathPlusRulegraph (d : ℕ) (E : Finset (OptionalArc d)) : Rulegraph.{0} where
  carrier := Fin (d + 1)
  digraph := ⟨fun j i ↦ j.1 = i.1 + 1 ∨ ∃ h : i.1 + 1 < j.1, ⟨(j, i), h⟩ ∈ E⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {_ _} h ↦
    h.elim (fun _ ↦ by omega) fun ⟨_, _⟩ ↦ by omega

private lemma pathPlusRulegraph_isSimple (d : ℕ) (E : Finset (OptionalArc d)) :
    (pathPlusRulegraph d E).IsSimple := by
  rw [isSimple_iff_opt_injective]; intro a b hab; by_contra hne
  have hcase : ∀ x y : Fin (d + 1), (pathPlusRulegraph d E).opt x =
      (pathPlusRulegraph d E).opt y → x.1 < y.1 → False := fun _ y hxy _ ↦ by
    let y' : Fin (d + 1) := ⟨y.1 - 1, by omega⟩
    have hy' : y' ∈ (pathPlusRulegraph d E).opt y := .inl (by dsimp [y']; omega); rw [← hxy] at hy'
    rcases hy' with h1 | ⟨h2, _⟩ <;> [ (dsimp [y'] at h1; omega); (dsimp [y'] at h2; omega) ]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h <;>
    [exact hcase a b hab h; exact hcase b a hab.symm h]

private lemma pathPlusRulegraph_fbd (d : ℕ) (E : Finset (OptionalArc d)) (k : Fin (d + 1)) :
    (pathPlusRulegraph d E).fbd k = (k.1 : Ordinal.{0}) := by
  rcases k with ⟨k, hk⟩; induction k using Nat.strong_induction_on with
  | ind k ih => cases k with
    | zero =>
      refine ((pathPlusRulegraph d E).fbd_eq_zero_iff_isSink).mpr fun ⟨_, _⟩ hq ↦ ?_
      dsimp only [pathPlusRulegraph] at hq; rcases hq with h1 | ⟨h2, _⟩ <;>
        [ (have : (0 : ℕ) = _ + 1 := h1; omega); (have : _ + 1 < (0 : ℕ) := h2; omega) ]
    | succ m =>
      refine le_antisymm ((pathPlusRulegraph d E).fbd_le_iff.mpr fun ⟨qval, hqval⟩ hq ↦ ?_) ?_
      · dsimp only [pathPlusRulegraph] at hq
        have hqm : qval < m + 1 := by rcases hq with h1 | ⟨h2, _⟩ <;>
          [ (have : m + 1 = qval + 1 := h1; omega); (have : qval + 1 < m + 1 := h2; omega) ]
        rw [ih qval hqm hqval]; exact Nat.cast_lt.mpr hqm
      · have hm_lt : m < d + 1 := by omega
        have hlt := (pathPlusRulegraph d E).fbd_lt_of_adj
          (show (pathPlusRulegraph d E).digraph.Adj ⟨m + 1, hk⟩ ⟨m, hm_lt⟩ from .inl rfl)
        rw [ih m (Nat.lt_succ_self m) hm_lt] at hlt; rw [Nat.cast_succ]
        exact Order.add_one_le_iff.mpr hlt

private lemma pathPlusRulegraph_fbdRulegraph (d : ℕ) (E : Finset (OptionalArc d)) :
    (pathPlusRulegraph d E).fbdRulegraph = (d : Ordinal.{0}) := le_antisymm
  (Ordinal.iSup_le fun k : Fin (d + 1) ↦ by
    rw [pathPlusRulegraph_fbd d E k]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  (by have h := Ordinal.le_iSup (pathPlusRulegraph d E).fbd ⟨d, Nat.lt_succ_self d⟩
      rwa [pathPlusRulegraph_fbd] at h)

private lemma fbdChainMap_adj_of_succ {R : Rulegraph.{u}} {d : ℕ} (hne : Nonempty R)
    (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) (hcard : Nat.card R = d + 1)
    {j i : Fin (d + 1)} (hsucc : j.1 = i.1 + 1) :
    R.digraph.Adj (fbdChainMap hne hfbd j) (fbdChainMap hne hfbd i) := by
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have hv_bij : Function.Bijective (fbdChainMap hne hfbd) := (Nat.bijective_iff_injective_and_card
    _).mpr ⟨fbdChainMap_injective hne hfbd, by rw [Nat.card_fin, hcard]⟩
  obtain ⟨q, hjq, hqi⟩ := (R.lt_fbd_iff).mp (by
    rw [fbdChainMap_fbd hne hfbd j, hsucc]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _) :
    (i.1 : Ordinal.{u}) < R.fbd (fbdChainMap hne hfbd j))
  have hqlt := R.fbd_lt_of_adj hjq; rw [fbdChainMap_fbd hne hfbd j, hsucc, Nat.cast_succ] at hqlt
  obtain ⟨i', hi'⟩ := hv_bij.2 q; have hii' : i' = i := Fin.ext (Nat.cast_injective (by
    rw [← fbdChainMap_fbd hne hfbd i', hi']
    exact le_antisymm (Order.lt_add_one_iff.mp hqlt) hqi : (i'.1 : Ordinal.{u}) = i.1))
  rw [← hii', hi']; exact hjq

/-- Every rulegraph with `d + 1` positions and formal birthday `d` (in particular, every simple
such rulegraph) is a gamegraph. -/
theorem isGamegraph_of_card_eq_fbd_add_one {R : Rulegraph.{u}} {d : ℕ}
    (hcard : Nat.card R = d + 1) (hfbd : R.fbdRulegraph = (d : Ordinal.{u})) :
    IsGamegraph R.digraph := by
  classical
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have hne : Nonempty R := (Nat.card_pos_iff.mp (by omega)).1; let v := fbdChainMap hne hfbd
  have hv_bij : Function.Bijective v := (Nat.bijective_iff_injective_and_card v).mpr
    ⟨fbdChainMap_injective hne hfbd, by rw [Nat.card_fin, hcard]⟩
  refine isGamegraph_of_finite_unique_source R.isRulegraph ⟨v ⟨d, Nat.lt_succ_self d⟩,
    fun p hp ↦ (R.fbd_lt_of_adj hp).not_ge (by
      rw [fbdChainMap_fbd]; exact hfbd ▸ Ordinal.le_iSup R.fbd p), fun s hs ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hv_bij.2 s; by_cases hkd : k.1 = d
  · congr 1; exact Fin.ext hkd
  · exact (hs (v ⟨k.1 + 1, by omega⟩) (fbdChainMap_adj_of_succ hne hfbd hcard rfl)).elim

/-- There are `2 ^ ((d + 1).choose 2 - d)` simple rulegraphs with `d + 1` positions and formal
birthday `d` up to isomorphism. -/
theorem card_simple_rulegraph_succ_fbd (d : ℕ) :
    Nat.card {C : SimpleRulegraphClass.{0} d // C.card = d + 1} = 2 ^ ((d + 1).choose 2 - d) := by
  classical
  let toClass : Finset (OptionalArc d) → {C : SimpleRulegraphClass.{0} d // C.card = d + 1} :=
    fun E ↦ ⟨Quotient.mk (simpleRulegraphFbdSetoid.{0} d) ⟨pathPlusRulegraph d E,
      pathPlusRulegraph_isSimple d E, ⟨⟨0, Nat.zero_lt_succ d⟩⟩,
      pathPlusRulegraph_fbdRulegraph d E⟩, Nat.card_fin (d + 1)⟩
  have h_bij : Function.Bijective toClass := by
    refine ⟨fun E₁ E₂ hE ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · obtain ⟨φ⟩ : RulegraphIsoRel (pathPlusRulegraph d E₁) (pathPlusRulegraph d E₂) :=
        Quotient.exact (congrArg Subtype.val hE)
      have hφ_id : ∀ k : Fin (d + 1), (φ k : Fin (d + 1)) = k := fun k ↦ by
        have hfbd := Rulegraph.fbd_eq_of_iso φ k
        change (pathPlusRulegraph d E₂).fbd (φ k : Fin (d + 1)) = _ at hfbd
        rw [pathPlusRulegraph_fbd d E₂ (φ k), pathPlusRulegraph_fbd d E₁ k] at hfbd
        exact Fin.ext (Nat.cast_injective hfbd)
      ext ⟨⟨j, i⟩, hij⟩; dsimp only at hij
      have hadj := φ.map_rel_iff (a := j) (b := i); rw [hφ_id j, hφ_id i] at hadj
      change (j.1 = i.1 + 1 ∨ ∃ h : i.1 + 1 < j.1, ⟨(j, i), h⟩ ∈ E₂) ↔
        (j.1 = i.1 + 1 ∨ ∃ h : i.1 + 1 < j.1, ⟨(j, i), h⟩ ∈ E₁) at hadj
      have hne : j.1 ≠ i.1 + 1 := (by omega); simp only [hne, false_or] at hadj
      exact ⟨fun h ↦ (hadj.mpr ⟨hij, h⟩).2, fun h ↦ (hadj.mp ⟨hij, h⟩).2⟩
    · obtain ⟨⟨R, _, hne, hfbd⟩, rfl⟩ := Quotient.exists_rep C
      have hcard : Nat.card R = d + 1 := hC
      have : Finite R := Nat.finite_of_card_ne_zero (by omega)
      let v := fbdChainMap hne hfbd
      have hv_bij : Function.Bijective v := (Nat.bijective_iff_injective_and_card v).mpr
        ⟨fbdChainMap_injective hne hfbd, by rw [Nat.card_fin, hcard]⟩
      let E := Finset.univ.filter fun p : OptionalArc d ↦ R.digraph.Adj (v p.1.1) (v p.1.2)
      refine ⟨E, Subtype.ext (Quotient.sound ⟨⟨Equiv.ofBijective v hv_bij,
        @fun (j : Fin (d + 1)) (i : Fin (d + 1)) ↦ by
          change R.digraph.Adj (v j) (v i) ↔
            (j.1 = i.1 + 1 ∨ ∃ h : i.1 + 1 < j.1, ⟨(j, i), h⟩ ∈ E)
          refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fbdChainMap_adj_of_succ hne hfbd hcard)
            fun ⟨_, hm⟩ ↦ (Finset.mem_filter.mp hm).2⟩
          have hlt := R.fbd_lt_of_adj hadj
          rw [fbdChainMap_fbd hne hfbd j, fbdChainMap_fbd hne hfbd i, Nat.cast_lt] at hlt
          by_cases hsucc : j.1 = i.1 + 1
          · exact .inl hsucc
          · exact .inr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩⟩⟩)⟩
  rw [← Nat.card_eq_of_bijective toClass h_bij, Nat.card_eq_fintype_card,
    Fintype.card_finset, card_optionalArc]

end RigidityAndExtremals

end Papers.arxiv_2312_00650
