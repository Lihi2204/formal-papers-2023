module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.PartrecCode
public import Papers.arxiv_2311_15861.Admissibility
public import Papers.arxiv_2311_15861.MetricCauchy
public import Papers.arxiv_2311_15861.MetricSpace

import TauCeti.Computability.Primrec.List

/-!
# Equivalence Notions Between Numbered Subbases

This module formalizes Section 7.2 (`subsec:Equivalence-between-bases`) of Emmanuel Rauzy,
*Multi-representation associated to the numbering of a subbasis and formal inclusion relations*
(`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025), proved under standard
Lean axioms.

## Main declarations

- `LacombeCoarser`, `LacombeEquiv`, `LacombeCoarserZero`, `LacombeEquivZero`: Lacombe coarseness
  and equivalence (Definition 7.4) and its `0`-padded variant.
- `not_lacombeEquiv_of_lacombeOpenRep_equiv`, `not_forall_lacombeOpenRep_equiv_iff_lacombeEquiv`:
  public refutation of the literal forward direction of Proposition 7.5 (`Erratum 2`).
- `lacombeOpenRep_computablyEquiv_iff_lacombeEquivZero`,
  `LacombeEquiv.computablyEquiv_lacombeOpenRep`,
  `lacombeOpenRep_computablyEquiv_iff_lacombeEquiv_of_hasEmpty`: repaired Proposition 7.5.

## Source correspondence

- `NoteRPZ.tex` Section 2.5 (`L730–736`) and Section 7.2 (`L1464–1497`; remaining declarations
  from `L1499–1718` are formalized in `RepEquivalence.lean`).

## Formalization Notes

- **Erratum 2** (`NoteRPZ.tex` L1493–1497): Proposition 7.5 claims `S₁.lacombeOpenRep` and
  `S₂.lacombeOpenRep` are computably equivalent iff `S₁` and `S₂` are Lacombe equivalent. Because
  `lacombeOpenRep` allows `0` (representing `∅`) whereas Definition 7.4 uses nonempty `n ≥ 2`
  sequences, the forward direction fails when `∅ ∈ S₁.sets \ S₂.sets`; repaired unconditionally
  under `LacombeEquivZero` and for `LacombeEquiv` when both bases agree on containing `∅`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

private theorem mem_cast_opens_rep {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (h : τ₁ = τ₂)
    (δ : Representation (@TopologicalSpace.Opens X τ₂))
    {f : ℕ → ℕ} {O : @TopologicalSpace.Opens X τ₁} :
    O ∈ (h.symm ▸ MultiRepresentation.ofRepresentation δ) f ↔ (h ▸ O) ∈ δ f := by
  subst h
  exact MultiRepresentation.mem_ofRepresentation_iff δ

private theorem coe_cast_opens {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (h : τ₁ = τ₂)
    (O : @TopologicalSpace.Opens X τ₁) :
    (@TopologicalSpace.Opens.carrier X τ₂ (h ▸ O)) = @TopologicalSpace.Opens.carrier X τ₁ O := by
  subst h; rfl

private theorem computablyTranslates_cast_opens_iff {X : Type*} {τ₁ τ₂ : TopologicalSpace X}
    (h : τ₁ = τ₂)
    (ρ₂ : MultiRepresentation (@TopologicalSpace.Opens X τ₂))
    (ρ₁ : MultiRepresentation (@TopologicalSpace.Opens X τ₁)) :
    ComputablyTranslates (h.symm ▸ ρ₂) ρ₁ ↔ ComputablyTranslates ρ₂ (h ▸ ρ₁) := by
  subst h; rfl

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem setAt_eq_of_eq {X : Type*} (S : NumberedSubbasis X) {n m : ℕ} (h : n = m)
    (hn : n ∈ S.dom) (hm : m ∈ S.dom) : S.setAt n hn = S.setAt m hm := by
  subst h; rfl

/-! ## Section 7.2: Lacombe equivalence, Erratum 2, and Repaired Proposition 7.5 -/

/-- Literal Lacombe coarseness (Definition 7.4 of `NoteRPZ.tex`): there is a partial recursive
function `f` mapping every `a ∈ S₁.dom` to a code `e` of a total computable stream on `{n | 2 ≤ n}`
into `S₂.dom` whose union equals `S₁.setAt a ha`. -/
def LacombeCoarser {X : Type*} (S₁ S₂ : NumberedSubbasis X) : Prop :=
  ∃ f : ℕ →. ℕ, Partrec f ∧
    ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
      ∃ he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
      ∃ hdom : ∀ (n : ℕ) (hn : 2 ≤ n),
        ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) ∈ S₂.dom,
      S₁.setAt a ha =
        ⋃ n : {n : ℕ // 2 ≤ n},
          S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1 n.2))
            (hdom n.1 n.2)

theorem lacombeCoarser_def {X : Type*} (S₁ S₂ : NumberedSubbasis X) :
    LacombeCoarser S₁ S₂ =
      ∃ f : ℕ →. ℕ, Partrec f ∧
        ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
          ∃ he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
          ∃ hdom : ∀ (n : ℕ) (hn : 2 ≤ n),
            ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) ∈ S₂.dom,
          S₁.setAt a ha =
            ⋃ n : {n : ℕ // 2 ≤ n},
              S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1 n.2))
                (hdom n.1 n.2) := by
  rfl

@[grind =]
theorem lacombeCoarser_iff {X : Type*} {S₁ S₂ : NumberedSubbasis X} :
    LacombeCoarser S₁ S₂ ↔
      ∃ f : ℕ →. ℕ, Partrec f ∧
        ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
          ∃ he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
          ∃ hdom : ∀ (n : ℕ) (hn : 2 ≤ n),
            ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) ∈ S₂.dom,
          S₁.setAt a ha =
            ⋃ n : {n : ℕ // 2 ≤ n},
              S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1 n.2))
                (hdom n.1 n.2) := Iff.rfl

/-- Two numbered subbases `S₁` and `S₂` are Lacombe equivalent (`Definition 7.4`) if each is
Lacombe coarser than the other. -/
def LacombeEquiv {X : Type*} (S₁ S₂ : NumberedSubbasis X) : Prop :=
  LacombeCoarser S₁ S₂ ∧ LacombeCoarser S₂ S₁

theorem lacombeEquiv_def {X : Type*} (S₁ S₂ : NumberedSubbasis X) :
    LacombeEquiv S₁ S₂ = (LacombeCoarser S₁ S₂ ∧ LacombeCoarser S₂ S₁) := by rfl

@[grind =]
theorem lacombeEquiv_iff {X : Type*} {S₁ S₂ : NumberedSubbasis X} :
    LacombeEquiv S₁ S₂ ↔ LacombeCoarser S₁ S₂ ∧ LacombeCoarser S₂ S₁ := Iff.rfl

/-- Zero-padded Lacombe coarseness matching `lacombeOpenRep`: `0` skips an entry and nonzero
entries `v` index `S₂.setAt (v - 1) _`. -/
def LacombeCoarserZero {X : Type*} (S₁ S₂ : NumberedSubbasis X) : Prop :=
  ∃ f : ℕ →. ℕ, Partrec f ∧
    ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
      ∃ he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
      ∃ hdom : ∀ n : ℕ,
        ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0 →
          ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) - 1 ∈ S₂.dom,
      S₁.setAt a ha =
        ⋃ n : {n : ℕ // ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0},
          S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1) - 1)
            (hdom n.1 n.2)

theorem lacombeCoarserZero_def {X : Type*} (S₁ S₂ : NumberedSubbasis X) :
    LacombeCoarserZero S₁ S₂ =
      ∃ f : ℕ →. ℕ, Partrec f ∧
        ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
          ∃ he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
          ∃ hdom : ∀ n : ℕ,
            ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0 →
              ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) - 1 ∈ S₂.dom,
          S₁.setAt a ha =
            ⋃ n : {n : ℕ // ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0},
              S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1) - 1)
                (hdom n.1 n.2) := by
  rfl

@[grind =]
theorem lacombeCoarserZero_iff {X : Type*} {S₁ S₂ : NumberedSubbasis X} :
    LacombeCoarserZero S₁ S₂ ↔
      ∃ f : ℕ →. ℕ, Partrec f ∧
        ∀ (a : ℕ) (ha : a ∈ S₁.dom), ∃ e ∈ f a,
          ∃ he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom,
          ∃ hdom : ∀ n : ℕ,
            ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0 →
              ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) - 1 ∈ S₂.dom,
          S₁.setAt a ha =
            ⋃ n : {n : ℕ // ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0},
              S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1) - 1)
                (hdom n.1 n.2) := Iff.rfl

/-- Zero-padded Lacombe equivalence of numbered subbases. -/
def LacombeEquivZero {X : Type*} (S₁ S₂ : NumberedSubbasis X) : Prop :=
  LacombeCoarserZero S₁ S₂ ∧ LacombeCoarserZero S₂ S₁

theorem lacombeEquivZero_def {X : Type*} (S₁ S₂ : NumberedSubbasis X) :
    LacombeEquivZero S₁ S₂ = (LacombeCoarserZero S₁ S₂ ∧ LacombeCoarserZero S₂ S₁) := by rfl

@[grind =]
theorem lacombeEquivZero_iff {X : Type*} {S₁ S₂ : NumberedSubbasis X} :
    LacombeEquivZero S₁ S₂ ↔ LacombeCoarserZero S₁ S₂ ∧ LacombeCoarserZero S₂ S₁ := Iff.rfl

private theorem partrec_eval_ofNat_code :
    Partrec (fun p : ℕ × ℕ ↦ (Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2) :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst)
    Computable.snd

private theorem exists_code_of_partrec₂ {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ c : Nat.Partrec.Code, ∀ a n : ℕ, c.eval (Nat.pair a n) = f a n := by
  have hnat : Nat.Partrec (fun p : ℕ ↦ f p.unpair.1 p.unpair.2) :=
    Partrec.nat_iff.mp (Partrec.comp hf Primrec.unpair.to_comp)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  refine ⟨c, fun a n ↦ ?_⟩
  rw [hc]
  dsimp only
  rw [Nat.unpair_pair]

/-- Literal Lacombe coarseness implies zero-padded Lacombe coarseness. -/
theorem LacombeCoarser.lacombeCoarserZero {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeCoarser S₁ S₂) : LacombeCoarserZero S₁ S₂ := by
  obtain ⟨f, hf_part, hf_spec⟩ := h
  obtain ⟨cG, hcG⟩ := exists_code_of_partrec₂ (f := fun e n ↦
    ((Denumerable.ofNat Nat.Partrec.Code e).eval (n + 2)).map (· + 1))
    ((partrec_eval_ofNat_code.comp
      (Computable.fst.pair (Computable.succ.comp (Computable.succ.comp Computable.snd)))).map
      (Computable.succ.comp Computable.snd).to₂)
  have hcurry_comp : Computable (fun e : ℕ ↦ Encodable.encode (cG.curry e)) :=
    Computable.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cG) Computable.id)
  refine ⟨fun a ↦ (f a).map fun e ↦ Encodable.encode (cG.curry e),
    hf_part.map (hcurry_comp.comp Computable.snd).to₂, fun a ha ↦ ?_⟩
  obtain ⟨e, hea, he, hdom, hset⟩ := hf_spec a ha
  let e' := Encodable.encode (cG.curry e)
  have heval : ∀ n : ℕ, (Denumerable.ofNat Nat.Partrec.Code e').eval n =
      ((Denumerable.ofNat Nat.Partrec.Code e).eval (n + 2)).map (· + 1) := fun n ↦ by
    dsimp only [e']
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcG]
  have he' : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e').eval n).Dom := fun n ↦ by
    rw [heval n]
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map (· + 1) (Part.get_mem (he (n + 2) (by omega)))⟩
  have hget : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n) =
      ((Denumerable.ofNat Nat.Partrec.Code e).eval (n + 2)).get (he (n + 2) (by omega)) + 1 :=
    fun n ↦ Part.mem_unique (Part.get_mem (he' n))
      (heval n ▸ Part.mem_map (· + 1) (Part.get_mem (he (n + 2) (by omega))))
  have hdom' : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n) ≠ 0 →
      ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n) - 1 ∈ S₂.dom := fun n _ ↦ by
    rw [hget n, Nat.add_sub_cancel]
    exact hdom (n + 2) (by omega)
  refine ⟨e', Part.mem_map _ hea, he', hdom', ?_⟩
  rw [hset]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists]
  refine ⟨fun ⟨n, hn, hx⟩ ↦ ?_, fun ⟨n, _, hx⟩ ↦ ⟨n + 2, by omega, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨m, by rw [hget m]; omega, ?_⟩
    have hidx : ((Denumerable.ofNat Nat.Partrec.Code e').eval m).get (he' m) - 1 =
        ((Denumerable.ofNat Nat.Partrec.Code e).eval (m + 2)).get (he (m + 2) hn) := by
      rw [hget m, Nat.add_sub_cancel]
    exact setAt_eq_of_eq S₂ hidx.symm (hdom (m + 2) hn) (hdom' m (by rw [hget m]; omega)) ▸ hx
  · have hidx : ((Denumerable.ofNat Nat.Partrec.Code e).eval (n + 2)).get (he (n + 2) (by omega)) =
        ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n) - 1 := by
      rw [hget n, Nat.add_sub_cancel]
    exact setAt_eq_of_eq S₂ hidx.symm (hdom' n (by rw [hget n]; omega))
      (hdom (n + 2) (by omega)) ▸ hx

/-- Literal Lacombe equivalence implies zero-padded Lacombe equivalence. -/
theorem LacombeEquiv.lacombeEquivZero {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeEquiv S₁ S₂) : LacombeEquivZero S₁ S₂ :=
  ⟨h.1.lacombeCoarserZero, h.2.lacombeCoarserZero⟩

/-- Reflexivity of `LacombeCoarser`. -/
@[refl]
theorem LacombeCoarser.refl {X : Type*} (S : NumberedSubbasis X) : LacombeCoarser S S := by
  refine ⟨fun a ↦ Part.some (Encodable.encode (Nat.Partrec.Code.const a)),
    (Computable.encode.comp Nat.Partrec.Code.primrec_const.to_comp).partrec, fun a ha ↦ ?_⟩
  let e := Encodable.encode (Nat.Partrec.Code.const a)
  have heval : ∀ n : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval n = Part.some a := fun n ↦ by
    dsimp only [e]; rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const]
  have he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom :=
    fun n _ ↦ by rw [heval n]; trivial
  have hget : ∀ (n : ℕ) (hn : 2 ≤ n),
      ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) = a :=
    fun n hn ↦ Part.mem_unique (Part.get_mem (he n hn)) (heval n ▸ Part.mem_some a)
  refine ⟨e, Part.mem_some e, he, fun n hn ↦ by rw [hget n hn]; exact ha, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Subtype.exists]
  exact ⟨fun hx ↦ ⟨2, le_rfl,
      setAt_eq_of_eq S (hget 2 le_rfl).symm ha (by rw [hget 2 le_rfl]; exact ha) ▸ hx⟩,
    fun ⟨n, hn, hx⟩ ↦ setAt_eq_of_eq S (hget n hn) (by rw [hget n hn]; exact ha) ha ▸ hx⟩

/-- Reflexivity of `LacombeCoarserZero`. -/
@[refl]
theorem LacombeCoarserZero.refl {X : Type*} (S : NumberedSubbasis X) : LacombeCoarserZero S S :=
  (LacombeCoarser.refl S).lacombeCoarserZero

/-- Reflexivity of `LacombeEquiv`. -/
@[refl]
theorem LacombeEquiv.refl {X : Type*} (S : NumberedSubbasis X) : LacombeEquiv S S :=
  ⟨LacombeCoarser.refl S, LacombeCoarser.refl S⟩

/-- Symmetry of `LacombeEquiv`. -/
@[symm]
theorem LacombeEquiv.symm {X : Type*} {S₁ S₂ : NumberedSubbasis X} (h : LacombeEquiv S₁ S₂) :
    LacombeEquiv S₂ S₁ := ⟨h.2, h.1⟩

/-- Reflexivity of `LacombeEquivZero`. -/
@[refl]
theorem LacombeEquivZero.refl {X : Type*} (S : NumberedSubbasis X) : LacombeEquivZero S S :=
  ⟨LacombeCoarserZero.refl S, LacombeCoarserZero.refl S⟩

/-- Symmetry of `LacombeEquivZero`. -/
@[symm]
theorem LacombeEquivZero.symm {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeEquivZero S₁ S₂) : LacombeEquivZero S₂ S₁ := ⟨h.2, h.1⟩

/-- `LacombeCoarserZero S₁ S₂` implies that the topology generated by `S₂` is finer than the
topology generated by `S₁`. -/
theorem LacombeCoarserZero.generatedTopology_le {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeCoarserZero S₁ S₂) : S₂.generatedTopology ≤ S₁.generatedTopology := by
  obtain ⟨_, _, hf⟩ := h
  rw [S₁.generatedTopology_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨a, ha, rfl⟩ := S₁.mem_sets_iff_exists_dom.mp hU
  obtain ⟨e, _, he, hdom, hset⟩ := hf a ha
  rw [hset]
  exact @isOpen_iUnion X _ S₂.generatedTopology _ fun n ↦
    S₂.isOpen_setAt_generatedTopology (hdom n.1 n.2)

/-- `LacombeCoarser S₁ S₂` implies `S₂.generatedTopology ≤ S₁.generatedTopology`. -/
theorem LacombeCoarser.generatedTopology_le {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeCoarser S₁ S₂) : S₂.generatedTopology ≤ S₁.generatedTopology :=
  h.lacombeCoarserZero.generatedTopology_le

/-- `LacombeEquivZero S₁ S₂` implies `S₁.generatedTopology = S₂.generatedTopology`. -/
theorem LacombeEquivZero.generatedTopology_eq {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeEquivZero S₁ S₂) : S₁.generatedTopology = S₂.generatedTopology :=
  le_antisymm h.2.generatedTopology_le h.1.generatedTopology_le

/-- `LacombeEquiv S₁ S₂` implies `S₁.generatedTopology = S₂.generatedTopology`. -/
theorem LacombeEquiv.generatedTopology_eq {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeEquiv S₁ S₂) : S₁.generatedTopology = S₂.generatedTopology :=
  h.lacombeEquivZero.generatedTopology_eq

/-- Backward direction of Proposition 7.5 (for `LacombeCoarserZero`): zero-padded Lacombe
coarseness induces a computable translation between `lacombeOpenRep`s. -/
theorem LacombeCoarserZero.computablyTranslates_lacombeOpenRep {X : Type*}
    {S₁ S₂ : NumberedSubbasis X} (h : LacombeCoarserZero S₁ S₂) (h₁ : S₁.IsBasis)
    (h₂ : S₂.IsBasis) (htop : S₁.generatedTopology = S₂.generatedTopology) :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
      (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) := by
  obtain ⟨f, hf_part, hf_spec⟩ := h
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf_part)
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    if k.unpair.1 < w.length then
      match w.getD k.unpair.1 0 with
      | 0 => some 0
      | a + 1 =>
        (Nat.Partrec.Code.evaln w.length cf a).bind fun e ↦
          Nat.Partrec.Code.evaln w.length (Denumerable.ofNat Nat.Partrec.Code e) k.unpair.2
    else none
  have hcomp_step : Computable₂ step := by
    let p₁ : List ℕ × ℕ → ℕ := fun p ↦ p.2.unpair.1
    let p₂ : List ℕ × ℕ → ℕ := fun p ↦ p.2.unpair.2
    have hp₁ : Primrec p₁ := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hp₂ : Primrec p₂ := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hcond : PrimrecPred fun p : List ℕ × ℕ ↦ p₁ p < p.1.length :=
      Primrec.nat_lt.comp hp₁ (Primrec.list_length.comp Primrec.fst)
    have hget : Primrec fun p : List ℕ × ℕ ↦ p.1.getD (p₁ p) 0 :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.fst hp₁
    have hcode : Primrec₂ fun (p : List ℕ × ℕ) (a : ℕ) ↦
        (Nat.Partrec.Code.evaln p.1.length cf a).bind fun e ↦
          Nat.Partrec.Code.evaln p.1.length (Denumerable.ofNat Nat.Partrec.Code e) (p₂ p) :=
      Primrec.option_bind
        (Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.const cf)).pair Primrec.snd))
        (Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).pair
            (hp₂.comp (Primrec.fst.comp Primrec.fst)))).to₂
    exact (Computable.of_eq (g := fun p : List ℕ × ℕ ↦ step p.1 p.2)
      (Primrec.ite hcond (Primrec.nat_casesOn hget (Primrec.const (some 0)) hcode)
        (Primrec.const none)).to_comp fun p ↦ by
        dsimp only [step, p₁, p₂]
        split_ifs <;> cases p.1.getD p.2.unpair.1 0 <;> rfl).to₂
  have hcons_step : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv k b hb
    dsimp only [step] at hb ⊢
    split_ifs at hb with hlen
    · have hlen_v : k.unpair.1 < v.length := lt_of_lt_of_le hlen huv.length_le
      have hget : v.getD k.unpair.1 0 = u.getD k.unpair.1 0 := by
        rw [list_getD_eq_getElem hlen_v 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen_v h), hget]
      cases hval : u.getD k.unpair.1 0 with
      | zero => rw [hval] at hb; exact hb
      | succ a =>
        rw [hval] at hb
        obtain ⟨e, he, heb⟩ := Option.bind_eq_some_iff.mp hb
        exact Option.bind_eq_some_iff.mpr ⟨e, Nat.Partrec.Code.evaln_mono huv.length_le he,
          Nat.Partrec.Code.evaln_mono huv.length_le heb⟩
  refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
      hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun p hp ↦ ?_⟩
  rw [MultiRepresentation.dom_ofRepresentation, S₁.dom_lacombeOpenRep] at hp
  have hstep_ex : ∀ k : ℕ, ∃ m : ℕ, ∃ b : ℕ, step (prefixWord p m) k = some b := by
    intro k
    let i := k.unpair.1; let n := k.unpair.2
    cases hpi : p i with
    | zero =>
      refine ⟨i + 1, 0, ?_⟩
      have hlen : i < (prefixWord p (i + 1)).length := by simp [i]
      dsimp only [step]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen h),
        getD_prefixWord p (Nat.lt_succ_self i) 0, hpi]
    | succ a =>
      have ha_dom : a ∈ S₁.dom := by simpa [hpi] using hp i (by rw [hpi]; exact Nat.succ_ne_zero a)
      obtain ⟨e, hea, he, _, _⟩ := hf_spec a ha_dom
      obtain ⟨m₁, hm₁⟩ := Nat.Partrec.Code.evaln_complete.mp (hcf ▸ hea)
      obtain ⟨m₂, hm₂⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (he n))
      let M := max (i + 1) (max m₁ m₂)
      have hlen : i < (prefixWord p M).length := by
        rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
      refine ⟨M, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n), ?_⟩
      dsimp only [step]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen h),
        getD_prefixWord p (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)) 0, hpi]
      simp only [length_prefixWord]
      exact Option.bind_eq_some_iff.mpr ⟨e,
        Nat.Partrec.Code.evaln_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hm₁,
        Nat.Partrec.Code.evaln_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hm₂⟩
  let q : ℕ → ℕ := fun k ↦ (hstep_ex k).choose_spec.choose
  have hq_step : ∀ k : ℕ, ∃ m : ℕ, step (prefixWord p m) k = some (q k) :=
    fun k ↦ ⟨(hstep_ex k).choose, (hstep_ex k).choose_spec.choose_spec⟩
  have hq_decode : ∀ (i n : ℕ),
      (p i = 0 → q (Nat.pair i n) = 0) ∧
        (∀ a : ℕ, p i = a + 1 →
          ∃ e ∈ f a, q (Nat.pair i n) ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval n) := by
    intro i n
    obtain ⟨m, hm⟩ := hq_step (Nat.pair i n)
    dsimp only [step] at hm
    split_ifs at hm with hlen
    rw [length_prefixWord, Nat.unpair_pair] at hlen
    rw [Nat.unpair_pair, getD_prefixWord p hlen 0] at hm
    refine ⟨fun hp0 ↦ by rw [hp0] at hm; exact (Option.some.inj hm).symm, fun a hpa ↦ ?_⟩
    rw [hpa] at hm
    obtain ⟨e, he, hqn⟩ := Option.bind_eq_some_iff.mp hm
    exact ⟨e, hcf ▸ Nat.Partrec.Code.evaln_sound he, Nat.Partrec.Code.evaln_sound hqn⟩
  refine ⟨q, hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hq_step, fun O hO ↦ ?_⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff, S₁.mem_lacombeOpenRep_iff h₁] at hO
  obtain ⟨hp₁, hO_eq⟩ := hO
  rw [mem_cast_opens_rep htop (S₂.lacombeOpenRep h₂), S₂.mem_lacombeOpenRep_iff h₂]
  have hq_dom : ∀ k : ℕ, q k ≠ 0 → q k - 1 ∈ S₂.dom := fun k hqk ↦ by
    have hpair := hq_decode k.unpair.1 k.unpair.2
    rw [Nat.pair_unpair] at hpair
    cases hpi : p k.unpair.1 with
    | zero => exact absurd (hpair.1 hpi) hqk
    | succ a =>
      have ha_dom : a ∈ S₁.dom := by
        simpa [hpi] using hp₁ k.unpair.1 (by rw [hpi]; exact Nat.succ_ne_zero a)
      obtain ⟨e, he_fa, hqe⟩ := hpair.2 a hpi
      obtain ⟨e', he'_fa, he', hdom', _⟩ := hf_spec a ha_dom
      rcases Part.mem_unique he_fa he'_fa with rfl
      have hval : q k = ((Denumerable.ofNat Nat.Partrec.Code e).eval k.unpair.2).get
          (he' k.unpair.2) :=
        Part.mem_unique hqe (Part.get_mem (he' k.unpair.2))
      rw [hval]; exact hdom' k.unpair.2 (hval ▸ hqk)
  refine ⟨hq_dom, ?_⟩
  change (@TopologicalSpace.Opens.carrier X S₂.generatedTopology (htop ▸ O)) = _
  rw [coe_cast_opens htop O]
  change (O : Set X) = _
  rw [hO_eq]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨i, hpi_ne, hx⟩
    obtain ⟨a, ha_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpi_ne
    have ha_dom : a ∈ S₁.dom := by simpa [ha_eq] using hp₁ i hpi_ne
    obtain ⟨e, hea, he, hdom, hset⟩ := hf_spec a ha_dom
    have hxa : x ∈ S₁.setAt a ha_dom :=
      setAt_eq_of_eq S₁ (show p i - 1 = a by rw [ha_eq]; exact Nat.succ_sub_one a)
        (hp₁ i hpi_ne) ha_dom ▸ hx
    rw [hset, Set.mem_iUnion] at hxa
    obtain ⟨⟨n, hqn_ne⟩, hxn⟩ := hxa
    obtain ⟨e', he'a, hq_mem_n⟩ := (hq_decode i n).2 a ha_eq
    rcases Part.mem_unique he'a hea with rfl
    have hq_eq : q (Nat.pair i n) =
        ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he n) :=
      Part.mem_unique hq_mem_n (Part.get_mem (he n))
    refine ⟨Nat.pair i n, hq_eq ▸ hqn_ne, ?_⟩
    exact setAt_eq_of_eq S₂ (show ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he n) - 1 =
        q (Nat.pair i n) - 1 by rw [hq_eq]) (hdom n hqn_ne) (hq_dom _ (hq_eq ▸ hqn_ne)) ▸ hxn
  · rintro ⟨k, hqk_ne, hx⟩
    have hpair := hq_decode k.unpair.1 k.unpair.2
    rw [Nat.pair_unpair] at hpair
    cases hpi : p k.unpair.1 with
    | zero => exact absurd (hpair.1 hpi) hqk_ne
    | succ a =>
      have ha_dom : a ∈ S₁.dom := by
        simpa [hpi] using hp₁ k.unpair.1 (by rw [hpi]; exact Nat.succ_ne_zero a)
      obtain ⟨e', he'a, hq_mem_k⟩ := hpair.2 a hpi
      obtain ⟨e, hea, he, hdom, hset⟩ := hf_spec a ha_dom
      rcases Part.mem_unique he'a hea with rfl
      have hq_eq : q k = ((Denumerable.ofNat Nat.Partrec.Code e').eval k.unpair.2).get (he _) :=
        Part.mem_unique hq_mem_k (Part.get_mem _)
      have hxn : x ∈ S₂.setAt
          (((Denumerable.ofNat Nat.Partrec.Code e').eval k.unpair.2).get (he _) - 1)
          (hdom _ (hq_eq ▸ hqk_ne)) :=
        setAt_eq_of_eq S₂ (show q k - 1 =
            ((Denumerable.ofNat Nat.Partrec.Code e').eval k.unpair.2).get (he _) - 1 by rw [hq_eq])
          (hq_dom k hqk_ne) (hdom _ (hq_eq ▸ hqk_ne)) ▸ hx
      have hpi_ne : p k.unpair.1 ≠ 0 := by rw [hpi]; exact Nat.succ_ne_zero a
      refine ⟨k.unpair.1, hpi_ne, setAt_eq_of_eq S₁
        (show a = p k.unpair.1 - 1 by rw [hpi, Nat.add_sub_cancel]) ha_dom (hp₁ k.unpair.1 hpi_ne) ▸
        (hset ▸ Set.mem_iUnion.mpr ⟨⟨k.unpair.2, hq_eq ▸ hqk_ne⟩, hxn⟩)⟩

private theorem computable_list_replicate_succ :
    Computable (fun p : ℕ × ℕ ↦ List.replicate p.2 (p.1 + 1)) := by
  have hrec : Computable (fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
        (fun _ ih ↦ (p.1 + 1) :: ih) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const [])
      (Computable.list_cons.comp (Computable.succ.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun ⟨a, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg ((a + 1) :: ·) ih

/-- Characterization of computable translation between `lacombeOpenRep`s via `LacombeCoarserZero`.
-/
theorem lacombeOpenRep_computablyTranslates_iff_lacombeCoarserZero {X : Type*}
    {S₁ S₂ : NumberedSubbasis X} (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis)
    (htop : S₁.generatedTopology = S₂.generatedTopology) :
    ComputablyTranslates
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) ↔
      LacombeCoarserZero S₁ S₂ := by
  refine ⟨fun htrans ↦ ?_, fun h ↦ h.computablyTranslates_lacombeOpenRep h₁ h₂ htop⟩
  obtain ⟨F, hF_comp, hF_sub⟩ := computablyTranslates_iff_subset.mp htrans
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF_comp
  let pBool : ℕ × ℕ → ℕ → Bool := fun ⟨a, n⟩ m ↦
    (φ (List.replicate m (a + 1)))[n]?.isSome
  have hpBool_comp : Computable₂ pBool :=
    (Primrec.option_isSome.to_comp.comp
      (Computable.list_getElem?.comp
        (hφ_comp.comp (computable_list_replicate_succ.comp
          ((Computable.fst.comp Computable.fst).pair Computable.snd)))
        (Computable.snd.comp Computable.fst))).to₂
  let search : ℕ × ℕ →. ℕ := fun p ↦
    (Nat.rfind (pBool p)).map fun m ↦ (φ (List.replicate m (p.1 + 1)))[p.2]?.getD 0
  have hsearch_part : Partrec search :=
    (Partrec.rfind hpBool_comp.partrec₂).map
      ((Primrec.option_getD.to_comp.comp
        (Computable.list_getElem?.comp
          (hφ_comp.comp (computable_list_replicate_succ.comp
            ((Computable.fst.comp Computable.fst).pair Computable.snd)))
          (Computable.snd.comp Computable.fst))
        (Computable.const 0))).to₂
  obtain ⟨cS, hcS⟩ := exists_code_of_partrec₂ (f := fun a n ↦ search (a, n)) hsearch_part.to₂
  let f : ℕ →. ℕ := fun a ↦ Part.some (Encodable.encode (cS.curry a))
  have hf_part : Partrec f :=
    (Computable.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cS) Computable.id)).partrec
  refine ⟨f, hf_part, fun a ha ↦ ?_⟩
  let p : ℕ → ℕ := fun _ ↦ a + 1
  have hp_rep : ∀ m : ℕ, List.replicate m (a + 1) = prefixWord p m := fun m ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by simp [p]
  have hp_dom_fn : ∀ i : ℕ, p i ≠ 0 → p i - 1 ∈ S₁.dom := fun _ _ ↦ by simpa [p] using ha
  have hp_mem : @TopologicalSpace.Opens.mk X S₁.generatedTopology (S₁.setAt a ha)
      (S₁.isOpen_setAt_generatedTopology ha) ∈ S₁.lacombeOpenRep h₁ p := by
    rw [S₁.mem_lacombeOpenRep_iff h₁]
    refine ⟨hp_dom_fn, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hx ↦ ⟨0, Nat.succ_ne_zero a, ?_⟩, fun ⟨k, hk, hx⟩ ↦ ?_⟩
    · rwa [setAt_eq_of_eq S₁ (show p 0 - 1 = a from rfl) (hp_dom_fn 0 (Nat.succ_ne_zero a)) ha]
    · change x ∈ S₁.setAt a ha
      rwa [← setAt_eq_of_eq S₁ (show p k - 1 = a from rfl) (hp_dom_fn k hk) ha]
  have hp_mem_rep : @TopologicalSpace.Opens.mk X S₁.generatedTopology (S₁.setAt a ha)
      (S₁.isOpen_setAt_generatedTopology ha) ∈
      (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁)) p :=
    (MultiRepresentation.mem_ofRepresentation_iff _).mpr hp_mem
  have hp_dom : p ∈ (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁)).dom := by
    rw [MultiRepresentation.mem_dom_iff]
    exact ⟨_, hp_mem_rep⟩
  obtain ⟨q, hq_eval, hq_sub⟩ := hF_sub p hp_dom
  have hq_mem := hq_sub hp_mem_rep
  rw [mem_cast_opens_rep htop (S₂.lacombeOpenRep h₂), S₂.mem_lacombeOpenRep_iff h₂] at hq_mem
  obtain ⟨hq_dom, hq_union⟩ := hq_mem
  change (@TopologicalSpace.Opens.carrier X S₂.generatedTopology (htop ▸ _)) = _ at hq_union
  rw [coe_cast_opens htop] at hq_union
  change S₁.setAt a ha = _ at hq_union
  let e := Encodable.encode (cS.curry a)
  have he_eval : ∀ n : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval n = search (a, n) :=
    fun n ↦ by
      dsimp only [e]
      rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcS]
  have hcoord : ∀ n : ℕ, q n ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval n := fun n ↦ by
    rw [he_eval n]
    obtain ⟨m₀, hm₀⟩ := hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq_eval n
    have hsome₀ : pBool (a, n) m₀ = true := by
      dsimp only [pBool]
      rw [hp_rep m₀, hm₀]; rfl
    obtain ⟨m, hm_mem, hm_le⟩ := Nat.rfind_min' (p := pBool (a, n)) hsome₀
    have htrue : (φ (List.replicate m (a + 1)))[n]?.isSome = true :=
      (Part.mem_some_iff.mp (Nat.rfind_spec hm_mem)).symm
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp htrue
    have hv_pref : (φ (prefixWord p m))[n]? = some v := hp_rep m ▸ hv
    have hv_eq : v = q n := Option.some.inj
      ((hφ_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr hm_le) hv_pref).symm.trans hm₀)
    have hget : (φ (List.replicate m (a + 1)))[n]?.getD 0 = q n := by
      rw [hv, hv_eq]; rfl
    exact hget ▸ Part.mem_map _ hm_mem
  have he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom := fun n ↦
    Part.dom_iff_mem.mpr ⟨q n, hcoord n⟩
  have hget_q : ∀ n : ℕ,
      ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) = q n := fun n ↦
    Part.mem_unique (Part.get_mem (he n)) (hcoord n)
  have hdom' : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0 →
      ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) - 1 ∈ S₂.dom := fun n hn ↦ by
    rw [hget_q n] at hn ⊢
    exact hq_dom n hn
  refine ⟨e, Part.mem_some e, he, hdom', ?_⟩
  rw [hq_union]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨n, hqn, hx⟩ ↦ ⟨n, by rwa [hget_q n],
      setAt_eq_of_eq S₂ (congrArg (· - 1) (hget_q n).symm)
        (hq_dom n hqn) (hdom' n (by rwa [hget_q n])) ▸ hx⟩,
    fun ⟨n, hqn, hx⟩ ↦ ⟨n, by rwa [← hget_q n],
      setAt_eq_of_eq S₂ (congrArg (· - 1) (hget_q n))
        (hdom' n hqn) (hq_dom n (by rwa [← hget_q n])) ▸ hx⟩⟩

/-- Unconditional equivalence (Proposition 7.5 repaired via zero-padding): `lacombeOpenRep`s are
computably equivalent iff `LacombeEquivZero` holds. -/
theorem lacombeOpenRep_computablyEquiv_iff_lacombeEquivZero {X : Type*}
    {S₁ S₂ : NumberedSubbasis X} (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis)
    (htop : S₁.generatedTopology = S₂.generatedTopology) :
    ComputablyEquiv
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) ↔
      LacombeEquivZero S₁ S₂ := by
  rw [computablyEquiv_iff, lacombeEquivZero_iff,
    lacombeOpenRep_computablyTranslates_iff_lacombeCoarserZero h₁ h₂ htop,
    computablyTranslates_cast_opens_iff htop,
    lacombeOpenRep_computablyTranslates_iff_lacombeCoarserZero h₂ h₁ htop.symm]

/-- Unconditional backward direction of literal Proposition 7.5: `LacombeEquiv S₁ S₂` implies
equality of generated topologies and computable equivalence of `lacombeOpenRep`s. -/
theorem LacombeEquiv.computablyEquiv_lacombeOpenRep {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeEquiv S₁ S₂) (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis) :
    ∃ htop : S₁.generatedTopology = S₂.generatedTopology,
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) :=
  ⟨h.generatedTopology_eq,
    (lacombeOpenRep_computablyEquiv_iff_lacombeEquivZero h₁ h₂ h.generatedTopology_eq).mpr
      h.lacombeEquivZero⟩

/-- Necessary empty-set transfer condition for literal `LacombeCoarser`. -/
theorem LacombeCoarser.hasEmpty_imp {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeCoarser S₁ S₂) :
    (∃ n₁, ∃ hn₁ : n₁ ∈ S₁.dom, S₁.setAt n₁ hn₁ = ∅) →
      ∃ n₂, ∃ hn₂ : n₂ ∈ S₂.dom, S₂.setAt n₂ hn₂ = ∅ := by
  rintro ⟨n₁, hn₁, hemp⟩
  obtain ⟨_, _, hf⟩ := h
  obtain ⟨e, _, he, hdom, hset⟩ := hf n₁ hn₁
  refine ⟨((Denumerable.ofNat Nat.Partrec.Code e).eval 2).get (he 2 le_rfl),
    hdom 2 le_rfl, ?_⟩
  rw [← Set.subset_empty_iff, ← hemp, hset]
  exact Set.subset_iUnion (fun n : {n : ℕ // 2 ≤ n} ↦
    S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1 n.2)) (hdom n.1 n.2))
    ⟨2, le_rfl⟩

private theorem lacombe_shift_witness {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    {a : ℕ} {ha : a ∈ S₁.dom} {e e' nz : ℕ}
    (he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom)
    (hdom : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0 →
      ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) - 1 ∈ S₂.dom)
    (hset : S₁.setAt a ha =
      ⋃ n : {n : ℕ // ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) ≠ 0},
        S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e).eval n.1).get (he n.1) - 1)
          (hdom n.1 n.2))
    (hnz_dom : nz ∈ S₂.dom) (hnz_sub : S₂.setAt nz hnz_dom ⊆ S₁.setAt a ha)
    (hmem_e' : ∀ n : ℕ,
      (if ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) = 0 then nz
        else ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) - 1) ∈
        (Denumerable.ofNat Nat.Partrec.Code e').eval n) :
    ∃ he' : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e').eval n).Dom,
    ∃ hdom' : ∀ (n : ℕ) (hn : 2 ≤ n),
      ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n hn) ∈ S₂.dom,
    S₁.setAt a ha =
      ⋃ n : {n : ℕ // 2 ≤ n},
        S₂.setAt (((Denumerable.ofNat Nat.Partrec.Code e').eval n.1).get (he' n.1 n.2))
          (hdom' n.1 n.2) := by
  have he' : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e').eval n).Dom :=
    fun n _ ↦ Part.dom_iff_mem.mpr ⟨_, hmem_e' n⟩
  have hget : ∀ (n : ℕ) (hn : 2 ≤ n),
      ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n hn) =
        if ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) = 0 then nz
        else ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) - 1 :=
    fun n hn ↦ Part.mem_unique (Part.get_mem (he' n hn)) (hmem_e' n)
  have hdom' : ∀ (n : ℕ) (hn : 2 ≤ n),
      ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n hn) ∈ S₂.dom := fun n hn ↦ by
    rw [hget n hn]; split_ifs with hz <;> [exact hnz_dom; exact hdom (n - 2) hz]
  refine ⟨he', hdom', ?_⟩
  ext x
  simp only [Set.mem_iUnion, Subtype.exists]
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn, hx⟩ ↦ ?_⟩
  · rw [hset, Set.mem_iUnion] at hx
    obtain ⟨⟨m, hm⟩, hxm⟩ := hx
    refine ⟨m + 2, by omega, ?_⟩
    have hidx : ((Denumerable.ofNat Nat.Partrec.Code e').eval (m + 2)).get
        (he' (m + 2) (by omega)) =
        ((Denumerable.ofNat Nat.Partrec.Code e).eval m).get (he m) - 1 := by
      rw [hget (m + 2) (by omega), Nat.add_sub_cancel, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    exact setAt_eq_of_eq S₂ hidx (hdom' (m + 2) (by omega)) (hdom m hm) ▸ hxm
  · by_cases hz : ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) = 0
    · have hidx : ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n hn) = nz := by
        rw [hget n hn, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
      exact hnz_sub (setAt_eq_of_eq S₂ hidx (hdom' n hn) hnz_dom ▸ hx)
    · have hidx : ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).get (he (n - 2)) - 1 =
          ((Denumerable.ofNat Nat.Partrec.Code e').eval n).get (he' n hn) := by
        rw [hget n hn, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      rw [hset, Set.mem_iUnion]
      exact ⟨⟨n - 2, hz⟩, setAt_eq_of_eq S₂ hidx (hdom (n - 2) hz) (hdom' n hn) ▸ hx⟩

/-- Upgrading `LacombeCoarserZero` to literal `LacombeCoarser` under the sharp empty-set
condition. -/
theorem LacombeCoarserZero.lacombeCoarser_of_hasEmpty {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    (h : LacombeCoarserZero S₁ S₂)
    (hemp : (∃ n₁, ∃ hn₁ : n₁ ∈ S₁.dom, S₁.setAt n₁ hn₁ = ∅) →
      ∃ n₂, ∃ hn₂ : n₂ ∈ S₂.dom, S₂.setAt n₂ hn₂ = ∅) :
    LacombeCoarser S₁ S₂ := by
  classical
  obtain ⟨f, hf_part, hf_spec⟩ := h
  by_cases h₁_emp : ∃ n₁, ∃ hn₁ : n₁ ∈ S₁.dom, S₁.setAt n₁ hn₁ = ∅
  · obtain ⟨n₂, hn₂, hn₂_emp⟩ := hemp h₁_emp
    obtain ⟨cG, hcG⟩ := exists_code_of_partrec₂ (f := fun e n ↦
      ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).map fun v ↦
        if v = 0 then n₂ else v - 1)
      (((partrec_eval_ofNat_code.comp (Computable.fst.pair
        (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 2)))).map
        (Computable.cond (Primrec.beq.to_comp.comp Computable.snd (Computable.const 0))
          (Computable.const n₂) (Computable.pred.comp Computable.snd)).to₂).of_eq
        fun p ↦ by simp; rfl).to₂
    have hcurry : Computable (fun e : ℕ ↦ Encodable.encode (cG.curry e)) :=
      Computable.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cG) Computable.id)
    refine ⟨fun a ↦ (f a).map fun e ↦ Encodable.encode (cG.curry e),
      hf_part.map (hcurry.comp Computable.snd).to₂, fun a ha ↦ ?_⟩
    obtain ⟨e, hea, he, hdom, hset⟩ := hf_spec a ha
    refine ⟨Encodable.encode (cG.curry e), Part.mem_map _ hea,
      lacombe_shift_witness he hdom hset hn₂ (hn₂_emp ▸ Set.empty_subset _) fun n ↦ ?_⟩
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcG]
    exact Part.mem_map _ (Part.get_mem (he (n - 2)))
  · push Not at h₁_emp
    let searchNz : ℕ →. ℕ := fun e ↦
      (Nat.rfind fun m ↦
        ((Denumerable.ofNat Nat.Partrec.Code e).eval m).map fun v ↦ !(v == 0)).bind
          fun m₀ ↦ ((Denumerable.ofNat Nat.Partrec.Code e).eval m₀).map fun v ↦ v - 1
    have hsearchNz_part : Partrec searchNz :=
      (Partrec.rfind
        ((partrec_eval_ofNat_code.map (Primrec.not.to_comp.comp
          (Primrec.beq.to_comp.comp Computable.snd (Computable.const 0))).to₂).of_eq
          fun p ↦ by simp; rfl).to₂).bind
        ((partrec_eval_ofNat_code.comp (Computable.fst.pair Computable.snd)).map
          (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)).to₂).to₂
    let G : ℕ → ℕ →. ℕ := fun e n ↦
      ((Denumerable.ofNat Nat.Partrec.Code e).eval (n - 2)).bind fun v ↦
        (searchNz e).map fun nz ↦ if v = 0 then nz else v - 1
    have hG_part : Partrec₂ G := by
      have hinner : Partrec₂ fun (p : ℕ × ℕ) (v : ℕ) ↦
          (searchNz p.1).map fun nz ↦ if v = 0 then nz else v - 1 :=
        ((hsearchNz_part.comp (Computable.fst.comp Computable.fst)).map
          (Computable.cond (Primrec.beq.to_comp.comp
              (Computable.snd.comp Computable.fst) (Computable.const 0))
            Computable.snd
            (Primrec.nat_sub.to_comp.comp
              (Computable.snd.comp Computable.fst) (Computable.const 1))).to₂).of_eq
          fun r ↦ by simp
      exact ((partrec_eval_ofNat_code.comp
        (Computable.fst.pair
          (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 2)))).bind hinner).to₂
    obtain ⟨cG, hcG⟩ := exists_code_of_partrec₂ hG_part
    have hcurry : Computable (fun e : ℕ ↦ Encodable.encode (cG.curry e)) :=
      Computable.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const cG) Computable.id)
    refine ⟨fun a ↦ (f a).map fun e ↦ Encodable.encode (cG.curry e),
      hf_part.map (hcurry.comp Computable.snd).to₂, fun a ha ↦ ?_⟩
    obtain ⟨e, hea, he, hdom, hset⟩ := hf_spec a ha
    obtain ⟨x₀, hx₀⟩ := h₁_emp a ha
    rw [hset, Set.mem_iUnion] at hx₀
    obtain ⟨⟨m_nz, hm_nz⟩, _⟩ := hx₀
    let pred : ℕ →. Bool := fun m ↦
      ((Denumerable.ofNat Nat.Partrec.Code e).eval m).map fun v ↦ !(v == 0)
    have htrue_mnz : true ∈ pred m_nz := by
      have hv : !(((Denumerable.ofNat Nat.Partrec.Code e).eval m_nz).get (he m_nz) == 0) = true :=
        by simpa using hm_nz
      exact hv ▸ Part.mem_map _ (Part.get_mem (he m_nz))
    have hrfind_dom : (Nat.rfind pred).Dom := Nat.rfind_dom.mpr
      ⟨m_nz, htrue_mnz, fun {m} _ ↦ Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem (he m))⟩⟩
    let m₀ := (Nat.rfind pred).get hrfind_dom
    have hm₀_mem : m₀ ∈ Nat.rfind pred := Part.get_mem hrfind_dom
    have hm₀_nz : ((Denumerable.ofNat Nat.Partrec.Code e).eval m₀).get (he m₀) ≠ 0 := by
      simpa using Part.mem_unique (Nat.rfind_spec hm₀_mem) (Part.mem_map _ (Part.get_mem (he m₀)))
    let nz := ((Denumerable.ofNat Nat.Partrec.Code e).eval m₀).get (he m₀) - 1
    have hnz_mem : nz ∈ searchNz e :=
      Part.mem_bind hm₀_mem (Part.mem_map (fun v ↦ v - 1) (Part.get_mem (he m₀)))
    have hnz_sub : S₂.setAt nz (hdom m₀ hm₀_nz) ⊆ S₁.setAt a ha := fun x hx ↦ by
      rw [hset, Set.mem_iUnion]; exact ⟨⟨m₀, hm₀_nz⟩, hx⟩
    refine ⟨Encodable.encode (cG.curry e), Part.mem_map _ hea,
      lacombe_shift_witness he hdom hset (hdom m₀ hm₀_nz) hnz_sub fun n ↦ ?_⟩
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcG]
    exact Part.mem_bind (Part.get_mem (he (n - 2))) (Part.mem_map _ hnz_mem)

/-- Equivalence between literal `LacombeCoarser` and `LacombeCoarserZero` plus the empty-set
transfer condition. -/
theorem lacombeCoarser_iff_lacombeCoarserZero_and_hasEmpty {X : Type*}
    (S₁ S₂ : NumberedSubbasis X) :
    LacombeCoarser S₁ S₂ ↔
      LacombeCoarserZero S₁ S₂ ∧
        ((∃ n₁, ∃ hn₁ : n₁ ∈ S₁.dom, S₁.setAt n₁ hn₁ = ∅) →
          ∃ n₂, ∃ hn₂ : n₂ ∈ S₂.dom, S₂.setAt n₂ hn₂ = ∅) :=
  ⟨fun h ↦ ⟨h.lacombeCoarserZero, h.hasEmpty_imp⟩,
    fun ⟨h, hemp⟩ ↦ h.lacombeCoarser_of_hasEmpty hemp⟩

/-- Repaired Proposition 7.5: when `S₁` and `S₂` agree on containing `∅`, computable equivalence of
`lacombeOpenRep`s coincides with literal `LacombeEquiv`. -/
theorem lacombeOpenRep_computablyEquiv_iff_lacombeEquiv_of_hasEmpty {X : Type*}
    {S₁ S₂ : NumberedSubbasis X} (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis)
    (htop : S₁.generatedTopology = S₂.generatedTopology)
    (hemp : (∃ n₁, ∃ hn₁ : n₁ ∈ S₁.dom, S₁.setAt n₁ hn₁ = ∅) ↔
      ∃ n₂, ∃ hn₂ : n₂ ∈ S₂.dom, S₂.setAt n₂ hn₂ = ∅) :
    ComputablyEquiv
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) ↔
      LacombeEquiv S₁ S₂ := by
  rw [lacombeOpenRep_computablyEquiv_iff_lacombeEquivZero h₁ h₂ htop, lacombeEquivZero_iff,
    lacombeEquiv_iff]
  exact ⟨fun ⟨h₁₂, h₂₁⟩ ↦ ⟨h₁₂.lacombeCoarser_of_hasEmpty hemp.mp,
      h₂₁.lacombeCoarser_of_hasEmpty hemp.mpr⟩,
    fun ⟨h₁₂, h₂₁⟩ ↦ ⟨h₁₂.lacombeCoarserZero, h₂₁.lacombeCoarserZero⟩⟩

private theorem unit_isBasis_of_univ_mem {S : NumberedSubbasis Unit} (huniv : Set.univ ∈ S.sets) :
    S.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff]
  let _ : TopologicalSpace Unit := S.generatedTopology
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ S.isOpen_generatedTopology_of_mem hU) (fun x U hx _ ↦ ?_)
  exact ⟨Set.univ, huniv, Set.mem_univ x, fun y _ ↦ Subsingleton.elim y x ▸ hx⟩

private theorem unit_generatedTopology_eq (S₁ S₂ : NumberedSubbasis Unit) :
    S₁.generatedTopology = S₂.generatedTopology := by
  rw [NumberedSubbasis.generatedTopology_def, NumberedSubbasis.generatedTopology_def]
  refine le_antisymm ?_ ?_
  · refine le_generateFrom fun U _ ↦ ?_
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨⟨⟩, hmem⟩
    · exact @isOpen_empty Unit (TopologicalSpace.generateFrom S₁.sets)
    · have hU : U = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hmem
      rw [hU]
      exact @isOpen_univ Unit (TopologicalSpace.generateFrom S₁.sets)
  · refine le_generateFrom fun U _ ↦ ?_
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨⟨⟩, hmem⟩
    · exact @isOpen_empty Unit (TopologicalSpace.generateFrom S₂.sets)
    · have hU : U = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hmem
      rw [hU]
      exact @isOpen_univ Unit (TopologicalSpace.generateFrom S₂.sets)

/-- **Erratum 2** (`NoteRPZ.tex` L1493–1497): counterexample refuting the literal forward direction
of Proposition 7.5 when `∅ ∈ S₁.sets \ S₂.sets`. -/
theorem not_lacombeEquiv_of_lacombeOpenRep_equiv :
    ∃ (S₁ S₂ : NumberedSubbasis Unit) (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis)
      (htop : S₁.generatedTopology = S₂.generatedTopology),
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) ∧
      ¬ LacombeEquiv S₁ S₂ := by
  let S₁ : NumberedSubbasis Unit :=
    NumberedSubbasis.ofTotal fun n ↦ if n = 0 then (∅ : Set Unit) else Set.univ
  let S₂ : NumberedSubbasis Unit := NumberedSubbasis.ofTotal fun _ ↦ (Set.univ : Set Unit)
  have h₁ : S₁.IsBasis := unit_isBasis_of_univ_mem
    (S₁.mem_sets_iff_exists_dom.mpr ⟨1, NumberedSubbasis.dom_ofTotal _ ▸ trivial, by simp [S₁]⟩)
  have h₂ : S₂.IsBasis := unit_isBasis_of_univ_mem
    (S₂.mem_sets_iff_exists_dom.mpr ⟨0, NumberedSubbasis.dom_ofTotal _ ▸ trivial, by simp [S₂]⟩)
  have htop : S₁.generatedTopology = S₂.generatedTopology := unit_generatedTopology_eq S₁ S₂
  have hconst_eval : ∀ v n : ℕ,
      (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (Nat.Partrec.Code.const v))).eval n =
        Part.some v := fun v n ↦ by rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const]
  have h₁₂ : LacombeCoarserZero S₁ S₂ := by
    let g : ℕ → ℕ := fun a ↦ if a = 0 then 0 else 1
    have hg : Computable g :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const 0) (Primrec.const 1)).to_comp
    refine ⟨fun a ↦ Part.some (Encodable.encode (Nat.Partrec.Code.const (g a))),
      (Computable.encode.comp (Nat.Partrec.Code.primrec_const.to_comp.comp hg)).partrec,
      fun a _ ↦ ?_⟩
    let e := Encodable.encode (Nat.Partrec.Code.const (g a))
    have he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom := fun n ↦ by
      rw [hconst_eval (g a) n]; trivial
    have hget : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) = g a :=
      fun n ↦ Part.mem_unique (Part.get_mem (he n)) (hconst_eval (g a) n ▸ Part.mem_some _)
    refine ⟨e, Part.mem_some e, he, fun _ _ ↦ NumberedSubbasis.dom_ofTotal _ ▸ trivial, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Subtype.exists]
    by_cases ha0 : a = 0
    · simp [S₁, g, ha0, hget]
    · simp only [S₁, NumberedSubbasis.setAt_ofTotal,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), S₂, Set.mem_univ, true_iff]
      exact ⟨0, by simp [g, hget 0, ha0], trivial⟩
  have h₂₁ : LacombeCoarserZero S₂ S₁ := by
    let e := Encodable.encode (Nat.Partrec.Code.const 2)
    have he : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom := fun n ↦ by
      rw [hconst_eval 2 n]; trivial
    have hget : ∀ n : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n) = 2 :=
      fun n ↦ Part.mem_unique (Part.get_mem (he n)) (hconst_eval 2 n ▸ Part.mem_some 2)
    refine ⟨fun _ ↦ Part.some e, (Computable.const e).partrec, fun _ _ ↦
      ⟨e, Part.mem_some e, he, fun _ _ ↦ NumberedSubbasis.dom_ofTotal _ ▸ trivial, ?_⟩⟩
    ext x
    simp only [S₂, NumberedSubbasis.setAt_ofTotal, Set.mem_univ, Set.mem_iUnion, Subtype.exists,
      true_iff]
    exact ⟨0, by simp [hget 0], by simp [S₁, hget 0]⟩
  have hequiv : ComputablyEquiv
      (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
      (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) :=
    (lacombeOpenRep_computablyEquiv_iff_lacombeEquivZero h₁ h₂ htop).mpr ⟨h₁₂, h₂₁⟩
  refine ⟨S₁, S₂, h₁, h₂, htop, hequiv, fun hL ↦ ?_⟩
  obtain ⟨n₂, hn₂, hemp₂⟩ :=
    hL.1.hasEmpty_imp ⟨0, NumberedSubbasis.dom_ofTotal _ ▸ trivial, by simp [S₁]⟩
  rw [NumberedSubbasis.setAt_ofTotal _ n₂ hn₂] at hemp₂
  exact Set.empty_ne_univ hemp₂.symm

/-- Public negation of the universal literal statement of Proposition 7.5 (`Erratum 2`). -/
theorem not_forall_lacombeOpenRep_equiv_iff_lacombeEquiv :
    ¬ ∀ (X : Type) (S₁ S₂ : NumberedSubbasis X) (h₁ : S₁.IsBasis) (h₂ : S₂.IsBasis)
      (htop : S₁.generatedTopology = S₂.generatedTopology),
      (ComputablyEquiv
        (MultiRepresentation.ofRepresentation (S₁.lacombeOpenRep h₁))
        (htop.symm ▸ MultiRepresentation.ofRepresentation (S₂.lacombeOpenRep h₂)) ↔
        LacombeEquiv S₁ S₂) := by
  intro h
  obtain ⟨S₁, S₂, h₁, h₂, htop, hequiv, hnot⟩ := not_lacombeEquiv_of_lacombeOpenRep_equiv
  exact hnot ((h Unit S₁ S₂ h₁ h₂ htop).mp hequiv)

end Papers.arxiv_2311_15861
