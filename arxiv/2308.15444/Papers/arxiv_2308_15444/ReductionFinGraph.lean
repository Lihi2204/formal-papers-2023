module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Brosse, Oscar Defrain, Kazuhiro
   Kurita, Vincent Limouzy, Takeaki Uno, Kunihiro Wasa, "On the hardness of inclusion-wise
   minimal separators enumeration", arXiv:2308.15444 (v2), https://arxiv.org/abs/2308.15444v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import Papers.arxiv_2308_15444.ReductionGraph

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time `SimpleGraph.FinGraph` Encoding of the 3-CNF Reduction Graph

This module formalizes graph isomorphism invariance of separators and inclusion-wise minimal
separators, 2-clause padding of 3-SAT instances (`padToTwoClauses`), explicit `Fin`-indexing of
conflicting pairs (`conflictPairEquivFin`) and vertices (`reductionVertEquivFin`), and the
polynomial-time construction of the finite reduction graph `reductionFinGraph` and padded map
`threeSATToInclMinSepFinGraph` from Section 3 of Brosse, Defrain, Kurita, Limouzy, Uno, and Wasa,
*On the hardness of inclusion-wise minimal separators enumeration* (`arXiv:2308.15444v2`).

## Main declarations

- `Papers.arxiv_2308_15444.Iso.isSeparator_iff`,
  `Papers.arxiv_2308_15444.Iso.isInclMinimalSeparator_iff`,
  `Papers.arxiv_2308_15444.Iso.exists_isInclMinimalSeparator_ncard_ge_four_iff`
- `Papers.arxiv_2308_15444.emptyPaddedThreeSAT`, `Papers.arxiv_2308_15444.padToTwoClauses`,
  `Papers.arxiv_2308_15444.padToTwoClauses_eq_self`,
  `Papers.arxiv_2308_15444.two_le_clauses_length_padToTwoClauses`,
  `Papers.arxiv_2308_15444.isSatisfiable_padToTwoClauses_iff`,
  `Papers.arxiv_2308_15444.computableInPolyTime_padToTwoClauses`
- `Papers.arxiv_2308_15444.isConflictCode`, `Papers.arxiv_2308_15444.conflictCodes`,
  `Papers.arxiv_2308_15444.numConflicts`, `Papers.arxiv_2308_15444.conflictRankBefore`,
  `Papers.arxiv_2308_15444.conflictPairEquivFin`,
  `Papers.arxiv_2308_15444.reductionVertEquivFin`
- `Papers.arxiv_2308_15444.reductionFinGraph`,
  `Papers.arxiv_2308_15444.reductionGraphIsoFinGraph`,
  `Papers.arxiv_2308_15444.reductionFinGraph_numVertices_le`,
  `Papers.arxiv_2308_15444.reductionFinGraph_connected`,
  `Papers.arxiv_2308_15444.reductionFinGraph_exists_isInclMinimalSeparator_iff`,
  `Papers.arxiv_2308_15444.computableInPolyTime_reductionFinGraph`
- `Papers.arxiv_2308_15444.threeSATToInclMinSepFinGraph`,
  `Papers.arxiv_2308_15444.threeSATToInclMinSepFinGraph_eq_reductionFinGraph`,
  `Papers.arxiv_2308_15444.threeSATToInclMinSepFinGraph_connected`,
  `Papers.arxiv_2308_15444.threeSATToInclMinSepFinGraph_exists_isInclMinimalSeparator_iff`,
  `Papers.arxiv_2308_15444.computableInPolyTime_threeSATToInclMinSepFinGraph`

## Source correspondence

- Section 3 (`content.tex`, lines 111–153, 229–234): polynomial-size `SimpleGraph.FinGraph`
  encoding of $G(\Phi)$, connectivity, and equivalence of inclusion-wise minimal separators of
  size at least $4$ with 3-SAT satisfiability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_15444

open SimpleGraph Computability

/-! ### 1. Graph Isomorphism Invariance of Inclusion-wise Minimal Separators -/

section IsoInvariance

private lemma iso_isVertexSep_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} {S : Set V} :
    H.IsVertexSep (e u) (e v) (e '' S) ↔ G.IsVertexSep u v S := by
  simp only [SimpleGraph.isVertexSep_iff, Set.mem_image, e.injective.eq_iff, exists_eq_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨w, hw, x', hx'S, hwx⟩ := h (p.map e.toHom)
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hx, e.injective hwx ▸ hx'S⟩
  · obtain ⟨w, hw, hwS⟩ := h ((p.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨y, hy, e.symm y, hwS, e.apply_symm_apply y⟩

/-- Separators are preserved and reflected under graph isomorphism. -/
theorem Iso.isSeparator_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} :
    IsSeparator H (e '' S) ↔ IsSeparator G S := by
  simp only [Papers.arxiv_2308_15444.isSeparator_iff]
  refine ⟨fun ⟨u, v, h⟩ ↦ ⟨e.symm u, e.symm v, ?_⟩, fun ⟨u, v, h⟩ ↦ ⟨e u, e v, ?_⟩⟩
  · exact (iso_isVertexSep_iff e).mp (by simpa [e.apply_symm_apply] using h)
  · exact (iso_isVertexSep_iff e).mpr h

/-- Inclusion-wise minimal separators are preserved and reflected under graph isomorphism. -/
theorem Iso.isInclMinimalSeparator_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} :
    IsInclMinimalSeparator H (e '' S) ↔ IsInclMinimalSeparator G S := by
  simp only [Papers.arxiv_2308_15444.isInclMinimalSeparator_iff, Iso.isSeparator_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h T hTS hT ↦ ?_, fun h T hTS hT ↦ ?_⟩
  · exact Set.image_injective.mpr e.injective <|
      h (Set.image_mono hTS) ((Iso.isSeparator_iff e).mpr hT)
  · have hpre : e ⁻¹' T ⊆ S := fun x hx ↦ by
      obtain ⟨y, hyS, hyx⟩ := hTS hx
      exact e.injective hyx ▸ hyS
    have himg : e '' (e ⁻¹' T) = T := Set.image_preimage_eq T e.surjective
    have hEq : e ⁻¹' T = S := h hpre ((Iso.isSeparator_iff e).mp (himg.symm ▸ hT))
    rw [← himg, hEq]

/-- Existence of an inclusion-wise minimal separator of cardinality at least `4` is invariant under
graph isomorphism. -/
theorem Iso.exists_isInclMinimalSeparator_ncard_ge_four_iff
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ S : Set W, IsInclMinimalSeparator H S ∧ 4 ≤ S.ncard) ↔
      (∃ S : Set V, IsInclMinimalSeparator G S ∧ 4 ≤ S.ncard) := by
  refine ⟨fun ⟨T, hT, hcard⟩ ↦ ⟨e ⁻¹' T, ?_, ?_⟩, fun ⟨S, hS, hcard⟩ ↦ ⟨e '' S, ?_, ?_⟩⟩
  · have himg : e '' (e ⁻¹' T) = T := Set.image_preimage_eq T e.surjective
    exact (Iso.isInclMinimalSeparator_iff e).mp (himg.symm ▸ hT)
  · have himg : e '' (e ⁻¹' T) = T := Set.image_preimage_eq T e.surjective
    rwa [← Set.ncard_image_of_injective _ e.injective, himg]
  · exact (Iso.isInclMinimalSeparator_iff e).mpr hS
  · rwa [Set.ncard_image_of_injective _ e.injective]

end IsoInvariance

/-! ### 2. Polynomial-Time Encoding of the 3-CNF Reduction Graph into `SimpleGraph.FinGraph` -/

section PolyTimeReductionGraph

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-- Satisfiable 2-clause 3-SAT instance used to pad an empty 0-clause 3-SAT instance. -/
def emptyPaddedThreeSAT : ThreeSATInstance :=
  ⟨1, [((⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true)),
       ((⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true))]⟩

/-- Pads any 3-SAT instance `Φ` to an equisatisfiable 3-SAT instance with at least `2` clauses:
leaves `Φ` unchanged when `2 ≤ Φ.clauses.length`, duplicates the unique clause when
`Φ.clauses = [c]`, and returns `emptyPaddedThreeSAT` when `Φ.clauses = []`. -/
def padToTwoClauses (Φ : ThreeSATInstance) : ThreeSATInstance :=
  match Φ.clauses with
  | [] => emptyPaddedThreeSAT
  | [c] => ⟨Φ.numVars, [c, c]⟩
  | _ :: _ :: _ => Φ

/-- When `2 ≤ Φ.clauses.length`, `padToTwoClauses Φ = Φ`. -/
theorem padToTwoClauses_eq_self {Φ : ThreeSATInstance} (hm : 2 ≤ Φ.clauses.length) :
    padToTwoClauses Φ = Φ := by
  rcases Φ with ⟨n, _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩⟩
  · simp at hm
  · simp at hm
  · rfl

/-- The padded instance `padToTwoClauses Φ` always has at least `2` clauses. -/
theorem two_le_clauses_length_padToTwoClauses (Φ : ThreeSATInstance) :
    2 ≤ (padToTwoClauses Φ).clauses.length := by
  rcases Φ with ⟨n, _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩⟩ <;> simp [padToTwoClauses, emptyPaddedThreeSAT]

/-- Padding `Φ` to at least two clauses preserves and reflects satisfiability. -/
theorem isSatisfiable_padToTwoClauses_iff (Φ : ThreeSATInstance) :
    (padToTwoClauses Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  rcases Φ with ⟨n, _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩⟩
  · simp only [padToTwoClauses, ThreeSATInstance.isSatisfiable_iff]
    refine ⟨fun _ ↦ ⟨fun _ ↦ true, fun _ hc ↦ (List.not_mem_nil hc).elim⟩,
      fun _ ↦ ⟨fun _ ↦ true, fun c hc ↦ ?_⟩⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl rfl
    · rcases List.mem_singleton.mp hc' with rfl
      exact Or.inl rfl
  · simp only [padToTwoClauses, ThreeSATInstance.isSatisfiable_iff, List.mem_cons,
      List.not_mem_nil, or_false, or_self]
  · rfl

private lemma poly_encodeUnaryNat {f : α → ℕ} [Finite αΓ]
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  (papp ((hf.prodMk (pconst true)).comp computableInPolyTime_list_replicate)
    (pconst [false])).of_eq fun _ ↦ rfl

private lemma poly_encodeUnaryPol {f : α → Bool} [Finite αΓ]
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (cond (f x) 1 0)) :=
  (ComputableInPolyTime.ite hf (pconst [true, false]) (pconst [false])).of_eq fun x ↦ by
    cases f x <;> rfl

/-- `padToTwoClauses` is computable in polynomial time. -/
theorem computableInPolyTime_padToTwoClauses :
    ComputableInPolyTime encodeThreeSAT encodeThreeSAT padToTwoClauses := by
  let p0 : ComputableInPolyTime encodeThreeSAT (encodeProdList encodeThreeSAT unaryUnit)
      (fun Φ ↦ (Φ, 0)) :=
    (computableInPolyTime_id encodeThreeSAT).prodMk (pconst 0)
  have hcl0 :=
    papp (papp (papp (papp (papp
      (poly_encodeUnaryNat (p0.comp computableInPolyTime_clauseLit1Var))
      (poly_encodeUnaryPol (p0.comp computableInPolyTime_clauseLit1Pol)))
      (poly_encodeUnaryNat (p0.comp computableInPolyTime_clauseLit2Var)))
      (poly_encodeUnaryPol (p0.comp computableInPolyTime_clauseLit2Pol)))
      (poly_encodeUnaryNat (p0.comp computableInPolyTime_clauseLit3Var)))
      (poly_encodeUnaryPol (p0.comp computableInPolyTime_clauseLit3Pol))
  have hm := computableInPolyTime_numClauses_threeSAT
  have hbits :=
    ComputableInPolyTime.ite (peq hm (pconst 0))
      (pconst (encodeThreeSAT emptyPaddedThreeSAT))
      (ComputableInPolyTime.ite (peq hm (pconst 1))
        (papp threeSAT_encode_id hcl0)
        threeSAT_encode_id)
  refine hbits.of_encode_eq fun Φ ↦ ?_
  rcases Φ with ⟨n, _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩⟩
  · rfl
  · change encodeThreeSAT ⟨n, [c₁, c₁]⟩ = encodeThreeSAT ⟨n, [c₁]⟩ ++ _
    rw [encodeThreeSAT_def, encodeThreeSAT_def, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    simp only [List.append_assoc]
    rfl
  · rfl

/-- Variable index of slot `r ∈ {0, 1, 2}` of clause `j` in `Φ`. -/
def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

/-- Polarity bit of slot `r ∈ {0, 1, 2}` of clause `j` in `Φ`. -/
def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

@[simp]
theorem clauseSlotVar_eq_litVar (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    clauseSlotVar Φ j.1 i.1 = (litVar Φ j i).1 := by
  fin_cases i <;>
    (change (Option.map _ Φ.clauses[j.1]?).getD _ = _; rw [List.getElem?_eq_getElem j.2]; rfl)

@[simp]
theorem clauseSlotPol_eq_litPol (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    clauseSlotPol Φ j.1 i.1 = litPol Φ j i := by
  fin_cases i <;>
    (change (Option.map _ Φ.clauses[j.1]?).getD _ = _; rw [List.getElem?_eq_getElem j.2]; rfl)

private lemma poly_clauseSlotVar [Finite αΓ]
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clauseSlotVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun x ↦ by
    simp [clauseSlotVar]

private lemma poly_clauseSlotPol [Finite αΓ]
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ clauseSlotPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ by
    simp [clauseSlotPol]

/-- Tests whether `code < 9 * m^2` encodes a conflicting pair `((j, i), (j', i'))` in `Φ`
via `code = (3 * j + i) * (3 * m) + (3 * j' + i')`. -/
def isConflictCode (Φ : ThreeSATInstance) (code : ℕ) : Bool :=
  let m := Φ.clauses.length
  let u := code / (3 * m)
  let v := code % (3 * m)
  decide (code < 9 * m * m) &&
    decide (u / 3 ≠ v / 3) &&
    decide (clauseSlotVar Φ (u / 3) (u % 3) = clauseSlotVar Φ (v / 3) (v % 3))

/-- The sorted list of all conflict codes `< 9 * Φ.clauses.length ^ 2` of `Φ`. -/
def conflictCodes (Φ : ThreeSATInstance) : List ℕ :=
  (List.range (9 * Φ.clauses.length * Φ.clauses.length)).filter (isConflictCode Φ)

/-- The number of conflicting pairs `|V_2|` of `Φ`. -/
def numConflicts (Φ : ThreeSATInstance) : ℕ :=
  (conflictCodes Φ).length

/-- The rank of `code` among all conflict codes strictly less than `code`. -/
def conflictRankBefore (Φ : ThreeSATInstance) (code : ℕ) : ℕ :=
  ((List.range code).filter (isConflictCode Φ)).length

/-- Natural-number code `(3 * j + i) * (3 * m) + (3 * j' + i')` of a pair of clause-literal
positions `p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)`. -/
def conflictPairCode (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) : ℕ :=
  (3 * p.1.1.1 + p.1.2.1) * (3 * Φ.clauses.length) + (3 * p.2.1.1 + p.2.2.1)

private lemma mul_add_lt_mul_sq {M u v : ℕ} (hu : u < M) (hv : v < M) :
    u * M + v < M * M := by
  have h1 : (u + 1) * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  rw [Nat.add_one_mul] at h1
  omega

private lemma mul_add_div_eq {M u v : ℕ} (hv : v < M) :
    (u * M + v) / M = u := by
  have hM : 0 < M := by omega
  rw [Nat.mul_comm u M, Nat.mul_add_div hM, Nat.div_eq_of_lt hv, Nat.add_zero]

private lemma mul_add_mod_eq {M u v : ℕ} (hv : v < M) :
    (u * M + v) % M = v := by
  rw [Nat.mul_comm u M, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

lemma conflictPairCode_lt (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) :
    conflictPairCode Φ p < 9 * Φ.clauses.length * Φ.clauses.length := by
  have hj1 := p.1.1.2; have hi1 := p.1.2.2; have hj2 := p.2.1.2; have hi2 := p.2.2.2
  have hlt := mul_add_lt_mul_sq (M := 3 * Φ.clauses.length) (u := 3 * p.1.1.1 + p.1.2.1)
    (v := 3 * p.2.1.1 + p.2.2.1) (by omega) (by omega)
  simpa [conflictPairCode, show (3 * Φ.clauses.length) * (3 * Φ.clauses.length) =
    9 * Φ.clauses.length * Φ.clauses.length by ring] using hlt

lemma conflictPairCode_div (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) :
    conflictPairCode Φ p / (3 * Φ.clauses.length) = 3 * p.1.1.1 + p.1.2.1 := by
  have hj2 := p.2.1.2; have hi2 := p.2.2.2
  exact mul_add_div_eq (by omega)

lemma conflictPairCode_mod (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) :
    conflictPairCode Φ p % (3 * Φ.clauses.length) = 3 * p.2.1.1 + p.2.2.1 := by
  have hj2 := p.2.1.2; have hi2 := p.2.2.2
  exact mul_add_mod_eq (by omega)

lemma isConflictCode_conflictPairCode_iff (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) :
    isConflictCode Φ (conflictPairCode Φ p) = true ↔ IsConflictingPair Φ p := by
  have hi1 := p.1.2.2; have hi2 := p.2.2.2
  have hdiv1 : (3 * p.1.1.1 + p.1.2.1) / 3 = p.1.1.1 := by omega
  have hmod1 : (3 * p.1.1.1 + p.1.2.1) % 3 = p.1.2.1 := by omega
  have hdiv2 : (3 * p.2.1.1 + p.2.2.1) / 3 = p.2.1.1 := by omega
  have hmod2 : (3 * p.2.1.1 + p.2.2.1) % 3 = p.2.2.1 := by omega
  simp only [isConflictCode, conflictPairCode_lt, decide_true, conflictPairCode_div,
    conflictPairCode_mod, hdiv1, hmod1, hdiv2, hmod2, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, clauseSlotVar_eq_litVar, isConflictingPair_iff, ne_eq, Fin.ext_iff]

lemma code_lt_imp_div_lt {m code : ℕ} (h : code < 9 * m * m) :
    (code / (3 * m)) / 3 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp at h
  · have hm : 0 < 3 * m := by omega
    have h1 : code < (3 * m) * (3 * m) := by
      simpa [show (3 * m) * (3 * m) = 9 * m * m by ring] using h
    have h2 : code / (3 * m) < 3 * m := (Nat.div_lt_iff_lt_mul hm).mpr h1
    omega

lemma code_lt_imp_mod_div_lt {m code : ℕ} (h : code < 9 * m * m) :
    (code % (3 * m)) / 3 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp at h
  · have hm : 0 < 3 * m := by omega
    have h2 : code % (3 * m) < 3 * m := Nat.mod_lt code hm
    omega

lemma isConflictCode_lt {Φ : ThreeSATInstance} {code : ℕ}
    (h : isConflictCode Φ code = true) :
    code < 9 * Φ.clauses.length * Φ.clauses.length := by
  simp only [isConflictCode, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Equivalence between `ConflictPair Φ` and `{code : ℕ // isConflictCode Φ code = true}`. -/
def conflictPairEquivCode (Φ : ThreeSATInstance) :
    ConflictPair Φ ≃ {code : ℕ // isConflictCode Φ code = true} where
  toFun p := ⟨conflictPairCode Φ p.1, (isConflictCode_conflictPairCode_iff Φ p.1).mpr p.2⟩
  invFun c :=
    let m := Φ.clauses.length
    let hlt := isConflictCode_lt c.2
    let u := c.1 / (3 * m)
    let v := c.1 % (3 * m)
    let j : Fin m := ⟨u / 3, code_lt_imp_div_lt hlt⟩
    let i : Fin 3 := ⟨u % 3, by omega⟩
    let j' : Fin m := ⟨v / 3, code_lt_imp_mod_div_lt hlt⟩
    let i' : Fin 3 := ⟨v % 3, by omega⟩
    ⟨((j, i), (j', i')), by
      have hc := c.2
      simp only [isConflictCode, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hvar1 : clauseSlotVar Φ j.1 i.1 = (litVar Φ j i).1 := clauseSlotVar_eq_litVar Φ j i
      have hvar2 : clauseSlotVar Φ j'.1 i'.1 = (litVar Φ j' i').1 := clauseSlotVar_eq_litVar Φ j' i'
      exact ⟨fun h ↦ hc.1.2 (congrArg Fin.val h), Fin.ext (hvar1.symm.trans (hc.2.trans hvar2))⟩⟩
  left_inv p := by
    ext : 1
    have hi1 := p.1.1.2.2; have hi2 := p.1.2.2.2
    apply Prod.ext
    · apply Prod.ext <;> apply Fin.ext <;>
        simp only [conflictPairCode_div] <;> omega
    · apply Prod.ext <;> apply Fin.ext <;>
        simp only [conflictPairCode_mod] <;> omega
  right_inv c := by
    ext
    dsimp [conflictPairCode]
    have hu : 3 * ((c.1 / (3 * Φ.clauses.length)) / 3) +
        (c.1 / (3 * Φ.clauses.length)) % 3 = c.1 / (3 * Φ.clauses.length) := by omega
    have hv : 3 * ((c.1 % (3 * Φ.clauses.length)) / 3) +
        (c.1 % (3 * Φ.clauses.length)) % 3 = c.1 % (3 * Φ.clauses.length) := by omega
    rw [hu, hv, Nat.mul_comm _ (3 * Φ.clauses.length), Nat.div_add_mod]

private lemma filter_range_length_mono (P : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).filter P).length ≤ ((List.range b).filter P).length := by
  induction b with
  | zero => obtain rfl : a = 0 := (by omega); exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega)).trans ?_
      rw [List.range_succ, List.filter_append, List.length_append]; omega

private lemma filter_range_getElem?_of_lt (P : ℕ → Bool) {a : ℕ} (ha : P a = true) :
    ∀ {k : ℕ}, a < k → ((List.range k).filter P)[((List.range a).filter P).length]? = some a
  | 0, h => (Nat.not_lt_zero _ h).elim
  | k + 1, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · have hlen : ((List.range a).filter P).length < ((List.range k).filter P).length := by
        have h1 : ((List.range (a + 1)).filter P).length =
            ((List.range a).filter P).length + 1 := by simp [List.range_succ, ha]
        have h2 := filter_range_length_mono P (a := a + 1) (b := k) hlt; omega
      rw [List.getElem?_append_left hlen]; exact filter_range_getElem?_of_lt P ha hlt
    · simp [ha]

lemma conflictRankBefore_lt_numConflicts {Φ : ThreeSATInstance} {code : ℕ}
    (h : isConflictCode Φ code = true) :
    conflictRankBefore Φ code < numConflicts Φ := by
  have hget : (conflictCodes Φ)[conflictRankBefore Φ code]? = some code :=
    filter_range_getElem?_of_lt (isConflictCode Φ) h (isConflictCode_lt h)
  by_contra! hge
  rw [List.getElem?_eq_none hge] at hget; cases hget

lemma conflictCodes_getElem_conflictRankBefore {Φ : ThreeSATInstance} {code : ℕ}
    (h : isConflictCode Φ code = true) :
    (conflictCodes Φ)[conflictRankBefore Φ code]'(conflictRankBefore_lt_numConflicts h) = code := by
  have hget : (conflictCodes Φ)[conflictRankBefore Φ code]? = some code :=
    filter_range_getElem?_of_lt (isConflictCode Φ) h (isConflictCode_lt h)
  rw [List.getElem?_eq_getElem (conflictRankBefore_lt_numConflicts h)] at hget
  exact Option.some.inj hget

lemma isConflictCode_conflictCodes_getElem (Φ : ThreeSATInstance) (r : Fin (numConflicts Φ)) :
    isConflictCode Φ ((conflictCodes Φ)[r.1]'r.2) = true :=
  (List.mem_filter.mp (List.getElem_mem r.2)).2

lemma conflictRankBefore_conflictCodes_getElem (Φ : ThreeSATInstance) (r : Fin (numConflicts Φ)) :
    conflictRankBefore Φ ((conflictCodes Φ)[r.1]'r.2) = r.1 := by
  have hconf := isConflictCode_conflictCodes_getElem Φ r
  have hEq := conflictCodes_getElem_conflictRankBefore hconf
  have hnodup : (conflictCodes Φ).Nodup := List.Nodup.filter _ List.nodup_range
  exact (hnodup.getElem_inj_iff (i := r.1) (hi := r.2)
    (j := conflictRankBefore Φ ((conflictCodes Φ)[r.1]'r.2))
    (hj := conflictRankBefore_lt_numConflicts hconf)).mp hEq.symm |>.symm

/-- Order-preserving equivalence between `{code : ℕ // isConflictCode Φ code = true}` and
`Fin (numConflicts Φ)`. -/
def conflictCodeEquivFin (Φ : ThreeSATInstance) :
    {code : ℕ // isConflictCode Φ code = true} ≃ Fin (numConflicts Φ) where
  toFun c := ⟨conflictRankBefore Φ c.1, conflictRankBefore_lt_numConflicts c.2⟩
  invFun r := ⟨(conflictCodes Φ)[r.1]'r.2, isConflictCode_conflictCodes_getElem Φ r⟩
  left_inv c := Subtype.ext (conflictCodes_getElem_conflictRankBefore c.2)
  right_inv r := Fin.ext (conflictRankBefore_conflictCodes_getElem Φ r)

/-- Canonical equivalence between `ConflictPair Φ` and `Fin (numConflicts Φ)`. -/
def conflictPairEquivFin (Φ : ThreeSATInstance) : ConflictPair Φ ≃ Fin (numConflicts Φ) :=
  (conflictPairEquivCode Φ).trans (conflictCodeEquivFin Φ)

theorem conflictPairEquivFin_val (Φ : ThreeSATInstance) (p : ConflictPair Φ) :
    (conflictPairEquivFin Φ p).1 = conflictRankBefore Φ (conflictPairCode Φ p.1) := rfl

/-- Total number of vertices `4 + 13 * Φ.clauses.length + 2 * numConflicts Φ` of the reduction
graph $G(\Phi)$. -/
def reductionNumVertices (Φ : ThreeSATInstance) : ℕ :=
  4 + 13 * Φ.clauses.length + 2 * numConflicts Φ

/-- Explicit index of a vertex `x : ReductionVert Φ` in `{0, …, reductionNumVertices Φ - 1}`. -/
def reductionVertToNat (Φ : ThreeSATInstance) : ReductionVert Φ → ℕ
  | .a => 0 | .b => 1 | .pendA => 2 | .pendB => 3
  | .c j => 4 + j.1
  | .u j i => 4 + Φ.clauses.length + (3 * j.1 + i.1)
  | .v j i => 4 + 4 * Φ.clauses.length + (3 * j.1 + i.1)
  | .w j i => 4 + 7 * Φ.clauses.length + (3 * j.1 + i.1)
  | .pendV j i => 4 + 10 * Φ.clauses.length + (3 * j.1 + i.1)
  | .y p => 4 + 13 * Φ.clauses.length + (conflictPairEquivFin Φ p).1
  | .pendY p => 4 + 13 * Φ.clauses.length + numConflicts Φ + (conflictPairEquivFin Φ p).1

lemma reductionVertToNat_lt (Φ : ThreeSATInstance) (x : ReductionVert Φ) :
    reductionVertToNat Φ x < reductionNumVertices Φ := by
  cases x with
  | a | b | pendA | pendB => dsimp [reductionVertToNat, reductionNumVertices]; omega
  | c j => have := j.2; dsimp [reductionVertToNat, reductionNumVertices]; omega
  | u j i | v j i | w j i | pendV j i =>
    have := j.2; have := i.2; dsimp [reductionVertToNat, reductionNumVertices]; omega
  | y p | pendY p =>
    have := (conflictPairEquivFin Φ p).2; dsimp [reductionVertToNat, reductionNumVertices]; omega

/-- Decodes a vertex index `idx : Fin (reductionNumVertices Φ)` into `ReductionVert Φ`. -/
def reductionVertOfFin (Φ : ThreeSATInstance) (idx : Fin (reductionNumVertices Φ)) :
    ReductionVert Φ :=
  let m := Φ.clauses.length
  let K := numConflicts Φ
  let k := idx.1
  if h0 : k = 0 then .a else if h01 : k = 1 then .b
  else if h02 : k = 2 then .pendA else if h03 : k = 3 then .pendB
  else if h1 : k < 4 + m then .c ⟨k - 4, by omega⟩
  else if h2 : k < 4 + 4 * m then .u ⟨(k - (4 + m)) / 3, by omega⟩ ⟨(k - (4 + m)) % 3, by omega⟩
  else if h3 : k < 4 + 7 * m then
    .v ⟨(k - (4 + 4 * m)) / 3, by omega⟩ ⟨(k - (4 + 4 * m)) % 3, by omega⟩
  else if h4 : k < 4 + 10 * m then
    .w ⟨(k - (4 + 7 * m)) / 3, by omega⟩ ⟨(k - (4 + 7 * m)) % 3, by omega⟩
  else if h5 : k < 4 + 13 * m then
    .pendV ⟨(k - (4 + 10 * m)) / 3, by omega⟩ ⟨(k - (4 + 10 * m)) % 3, by omega⟩
  else if h6 : k < 4 + 13 * m + K then
    .y ((conflictPairEquivFin Φ).symm ⟨k - (4 + 13 * m), by omega⟩)
  else
    .pendY ((conflictPairEquivFin Φ).symm
      ⟨k - (4 + 13 * m + K), by have := idx.2; dsimp [reductionNumVertices] at this; omega⟩)

private lemma dite_false {γ : Type*} {p : Prop} [inst : Decidable p] {a : p → γ} {b : ¬ p → γ}
    (h : ¬ p) : dite p a b = b h := by
  cases inst with | isTrue hp => exact (h hp).elim | isFalse _ => rfl

private lemma dite_true {γ : Type*} {p : Prop} [inst : Decidable p] {a : p → γ} {b : ¬ p → γ}
    (h : p) : dite p a b = a h := by
  cases inst with | isTrue _ => rfl | isFalse hnp => exact (hnp h).elim

/-- Canonical equivalence between `ReductionVert Φ` and
`Fin (4 + 13 * Φ.clauses.length + 2 * numConflicts Φ)`. -/
def reductionVertEquivFin (Φ : ThreeSATInstance) :
    ReductionVert Φ ≃ Fin (reductionNumVertices Φ) where
  toFun x := ⟨reductionVertToNat Φ x, reductionVertToNat_lt Φ x⟩
  invFun := reductionVertOfFin Φ
  left_inv x := by
    cases x with
    | a | b | pendA | pendB => rfl
    | c j =>
      have := j.2; dsimp only [reductionVertOfFin, reductionVertToNat]
      repeat first | rw [dite_true (by omega)] | rw [dite_false (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    | u j i | v j i | w j i | pendV j i =>
      have := j.2; have := i.2; dsimp only [reductionVertOfFin, reductionVertToNat]
      repeat first | rw [dite_true (by omega)] | rw [dite_false (by omega)]
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    | y p | pendY p =>
      have := (conflictPairEquivFin Φ p).2; dsimp only [reductionVertOfFin, reductionVertToNat]
      repeat first | rw [dite_true (by omega)] | rw [dite_false (by omega)]
      congr 1
      exact (congrArg (conflictPairEquivFin Φ).symm (Fin.ext (by dsimp; omega))).trans
        ((conflictPairEquivFin Φ).symm_apply_apply p)
  right_inv idx := by
    apply Fin.ext; dsimp only [reductionVertOfFin]
    by_cases h0 : idx.1 = 0
    · rw [dite_true h0]; exact h0.symm
    rw [dite_false h0]; by_cases h01 : idx.1 = 1
    · rw [dite_true h01]; exact h01.symm
    rw [dite_false h01]; by_cases h02 : idx.1 = 2
    · rw [dite_true h02]; exact h02.symm
    rw [dite_false h02]; by_cases h03 : idx.1 = 3
    · rw [dite_true h03]; exact h03.symm
    rw [dite_false h03]; by_cases h1 : idx.1 < 4 + Φ.clauses.length
    · rw [dite_true h1]; dsimp [reductionVertToNat]; omega
    rw [dite_false h1]; by_cases h2 : idx.1 < 4 + 4 * Φ.clauses.length
    · rw [dite_true h2]; dsimp [reductionVertToNat]; omega
    rw [dite_false h2]; by_cases h3 : idx.1 < 4 + 7 * Φ.clauses.length
    · rw [dite_true h3]; dsimp [reductionVertToNat]; omega
    rw [dite_false h3]; by_cases h4 : idx.1 < 4 + 10 * Φ.clauses.length
    · rw [dite_true h4]; dsimp [reductionVertToNat]; omega
    rw [dite_false h4]; by_cases h5 : idx.1 < 4 + 13 * Φ.clauses.length
    · rw [dite_true h5]; dsimp [reductionVertToNat]; omega
    rw [dite_false h5]; by_cases h6 : idx.1 < 4 + 13 * Φ.clauses.length + numConflicts Φ
    · rw [dite_true h6]; dsimp only [reductionVertToNat]; simp only [Equiv.apply_symm_apply]; omega
    rw [dite_false h6]; dsimp only [reductionVertToNat]; simp only [Equiv.apply_symm_apply]; omega

/-- The `SimpleGraph.FinGraph` representation of the 3-CNF reduction graph $G(\Phi)$. -/
def reductionFinGraph (Φ : ThreeSATInstance) : SimpleGraph.FinGraph :=
  ⟨reductionNumVertices Φ,
    { Adj := fun u v ↦
        (reductionGraph Φ).Adj ((reductionVertEquivFin Φ).symm u)
          ((reductionVertEquivFin Φ).symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (reductionGraph Φ).loopless.irrefl _ h⟩ }⟩

/-- Canonical graph isomorphism between `reductionGraph Φ` and `(reductionFinGraph Φ).2`. -/
def reductionGraphIsoFinGraph (Φ : ThreeSATInstance) :
    reductionGraph Φ ≃g (reductionFinGraph Φ).2 where
  toEquiv := reductionVertEquivFin Φ
  map_rel_iff' := by
    intro x z
    change (reductionGraph Φ).Adj ((reductionVertEquivFin Φ).symm (reductionVertEquivFin Φ x))
      ((reductionVertEquivFin Φ).symm (reductionVertEquivFin Φ z)) ↔ (reductionGraph Φ).Adj x z
    simp

/-- The number of conflict pairs `numConflicts Φ` is at most `9 * Φ.clauses.length ^ 2`. -/
theorem numConflicts_le (Φ : ThreeSATInstance) :
    numConflicts Φ ≤ 9 * Φ.clauses.length ^ 2 := by
  have hle : numConflicts Φ ≤ (List.range (9 * Φ.clauses.length * Φ.clauses.length)).length :=
    List.length_filter_le _ _
  rw [List.length_range] at hle
  linarith [sq (Φ.clauses.length)]

/-- The vertex count of `reductionFinGraph Φ` is at most
`4 + 13 * Φ.clauses.length + 18 * Φ.clauses.length ^ 2`. -/
theorem reductionFinGraph_numVertices_le (Φ : ThreeSATInstance) :
    (reductionFinGraph Φ).1 ≤ 4 + 13 * Φ.clauses.length + 18 * Φ.clauses.length ^ 2 := by
  have h := numConflicts_le Φ
  dsimp [reductionFinGraph, reductionNumVertices]
  omega

/-- For any 3-SAT instance `Φ` with at least one clause (`0 < Φ.clauses.length`),
`(reductionFinGraph Φ).2` is connected. -/
theorem reductionFinGraph_connected {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    (reductionFinGraph Φ).2.Connected :=
  (reductionGraphIsoFinGraph Φ).connected_iff.mp (reductionGraph_connected hm)

/-- For any 3-SAT instance `Φ` with at least two clauses (`2 ≤ Φ.clauses.length`),
`(reductionFinGraph Φ).2` has an inclusion-wise minimal separator of size at least `4` if and
only if `Φ` is satisfiable. -/
theorem reductionFinGraph_exists_isInclMinimalSeparator_iff {Φ : ThreeSATInstance}
    (hm : 2 ≤ Φ.clauses.length) :
    (∃ S : Set (Fin (reductionFinGraph Φ).1),
      IsInclMinimalSeparator (reductionFinGraph Φ).2 S ∧ 4 ≤ S.ncard) ↔
      Φ.IsSatisfiable := by
  rw [Iso.exists_isInclMinimalSeparator_ncard_ge_four_iff (reductionGraphIsoFinGraph Φ),
    exists_isInclMinimalSeparator_ncard_ge_four_iff_isSatisfiable hm]

private def reductionDirAdj (Φ : ThreeSATInstance) (x z : ReductionVert Φ) : Prop :=
  match x, z with
  | .a, .u _ _ | .b, .w _ _ | .pendA, .a | .pendB, .b => True
  | .u j i, .v j' i' | .v j i, .w j' i' | .pendV j i, .v j' i' => j = j' ∧ i = i'
  | .c j, .u j' i => j = j' ∧ litPol Φ j i = false
  | .c j, .w j' i => j = j' ∧ litPol Φ j i = true
  | .y p, .u j i => p.1.1.1 = j ∧ p.1.1.2 = i
  | .y p, .w j i => p.1.2.1 = j ∧ p.1.2.2 = i
  | .pendY p, .y p' => p = p'
  | _, _ => False

private lemma reductionAdj_iff_dir (Φ : ThreeSATInstance) (x z : ReductionVert Φ) :
    (reductionGraph Φ).Adj x z ↔ reductionDirAdj Φ x z ∨ reductionDirAdj Φ z x := by
  cases x <;> cases z <;> dsimp only [reductionDirAdj] <;>
    first | exact (or_false _).symm.to_iff | exact (false_or _).symm.to_iff

private abbrev vertKind {Φ : ThreeSATInstance} : ReductionVert Φ → ℕ
  | .a => 0 | .b => 1 | .pendA => 2 | .pendB => 3 | .c _ => 4 | .u _ _ => 5
  | .v _ _ => 6 | .w _ _ => 7 | .pendV _ _ => 8 | .y _ => 9 | .pendY _ => 10

private abbrev vertOffset (Φ : ThreeSATInstance) : ReductionVert Φ → ℕ
  | .a | .b | .pendA | .pendB => 0
  | .c j => j.1
  | .u j i | .v j i | .w j i | .pendV j i => 3 * j.1 + i.1
  | .y p | .pendY p => (conflictPairEquivFin Φ p).1

/-- Classifies a vertex index `k : ℕ` into its vertex kind `0, …, 10` in `reductionFinGraph Φ`. -/
def natVertKind (Φ : ThreeSATInstance) (k : ℕ) : ℕ :=
  let m := Φ.clauses.length
  let K := numConflicts Φ
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else if k = 3 then 3
  else if k < 4 + m then 4 else if k < 4 + 4 * m then 5 else if k < 4 + 7 * m then 6
  else if k < 4 + 10 * m then 7 else if k < 4 + 13 * m then 8
  else if k < 4 + 13 * m + K then 9 else 10

/-- Computes the local offset of a vertex index `k : ℕ` within its vertex kind block in
`reductionFinGraph Φ`. -/
def natVertOffset (Φ : ThreeSATInstance) (k : ℕ) : ℕ :=
  let m := Φ.clauses.length
  let K := numConflicts Φ
  if k < 4 then 0 else if k < 4 + m then k - 4 else if k < 4 + 4 * m then k - (4 + m)
  else if k < 4 + 7 * m then k - (4 + 4 * m) else if k < 4 + 10 * m then k - (4 + 7 * m)
  else if k < 4 + 13 * m then k - (4 + 10 * m)
  else if k < 4 + 13 * m + K then k - (4 + 13 * m) else k - (4 + 13 * m + K)

private lemma ite_false {γ : Type*} {p : Prop} [Decidable p] {a b : γ} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma ite_true {γ : Type*} {p : Prop} [Decidable p] {a b : γ} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hnp ↦ (hnp h).elim

@[simp]
private lemma natVertKind_reductionVertToNat (Φ : ThreeSATInstance) (x : ReductionVert Φ) :
    natVertKind Φ (reductionVertToNat Φ x) = vertKind x := by
  cases x with
  | a | b | pendA | pendB => rfl
  | c j =>
    have := j.2; dsimp only [natVertKind, reductionVertToNat, vertKind]
    repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]
  | u j i | v j i | w j i | pendV j i =>
    have := j.2; have := i.2; dsimp only [natVertKind, reductionVertToNat, vertKind]
    repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]
  | y p | pendY p =>
    have := (conflictPairEquivFin Φ p).2; dsimp only [natVertKind, reductionVertToNat, vertKind]
    repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]

@[simp]
private lemma natVertOffset_reductionVertToNat (Φ : ThreeSATInstance) (x : ReductionVert Φ) :
    natVertOffset Φ (reductionVertToNat Φ x) = vertOffset Φ x := by
  cases x with
  | a | b | pendA | pendB => rfl
  | c j =>
    have := j.2; dsimp only [natVertOffset, reductionVertToNat, vertOffset]
    (repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]); omega
  | u j i | v j i | w j i | pendV j i =>
    have := j.2; have := i.2; dsimp only [natVertOffset, reductionVertToNat, vertOffset]
    (repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]); omega
  | y p | pendY p =>
    have := (conflictPairEquivFin Φ p).2; dsimp only [natVertOffset, reductionVertToNat, vertOffset]
    (repeat first | rw [ite_true (by omega)] | rw [ite_false (by omega)]); omega

/-- Explicit Boolean formula testing directed adjacency in `reductionFinGraph Φ` between vertex
indices `u, v : ℕ`. -/
def reductionFinDirAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let m := Φ.clauses.length
  let ku := natVertKind Φ u; let kv := natVertKind Φ v
  let ou := natVertOffset Φ u; let ov := natVertOffset Φ v
  (decide (ku = 0) && decide (kv = 5)) || (decide (ku = 1) && decide (kv = 7)) ||
  (decide (ku = 2) && decide (kv = 0)) || (decide (ku = 3) && decide (kv = 1)) ||
  (decide (ku = 5) && decide (kv = 6) && decide (ou = ov)) ||
  (decide (ku = 6) && decide (kv = 7) && decide (ou = ov)) ||
  (decide (ku = 8) && decide (kv = 6) && decide (ou = ov)) ||
  (decide (ku = 4) && decide (kv = 5) && decide (ou = ov / 3) &&
    !(clauseSlotPol Φ (ov / 3) (ov % 3))) ||
  (decide (ku = 4) && decide (kv = 7) && decide (ou = ov / 3) &&
    clauseSlotPol Φ (ov / 3) (ov % 3)) ||
  (decide (ku = 9) && decide (kv = 5) && (List.range (3 * m)).any fun tv ↦
    isConflictCode Φ (ov * (3 * m) + tv) &&
      decide (conflictRankBefore Φ (ov * (3 * m) + tv) = ou)) ||
  (decide (ku = 9) && decide (kv = 7) && (List.range (3 * m)).any fun tu ↦
    isConflictCode Φ (tu * (3 * m) + ov) &&
      decide (conflictRankBefore Φ (tu * (3 * m) + ov) = ou)) ||
  (decide (ku = 10) && decide (kv = 9) && decide (ou = ov))

private lemma three_mul_add_eq_iff {m : ℕ} (j j' : Fin m) (i i' : Fin 3) :
    3 * j.1 + i.1 = 3 * j'.1 + i'.1 ↔ j = j' ∧ i = i' := by
  have hi := i.2; have hi' := i'.2; simp only [Fin.ext_iff]; omega

private lemma exists_tv_conflictRank_iff (Φ : ThreeSATInstance) (p : ConflictPair Φ)
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    (∃ tv < 3 * Φ.clauses.length,
      isConflictCode Φ ((3 * j.1 + i.1) * (3 * Φ.clauses.length) + tv) = true ∧
        conflictRankBefore Φ ((3 * j.1 + i.1) * (3 * Φ.clauses.length) + tv) =
          (conflictPairEquivFin Φ p).1) ↔ p.1.1.1 = j ∧ p.1.1.2 = i := by
  refine ⟨?_, fun ⟨rfl, rfl⟩ ↦ ?_⟩
  · rintro ⟨tv, htv, hconf, hrank⟩
    let c : {code : ℕ // isConflictCode Φ code = true} :=
      ⟨(3 * j.1 + i.1) * (3 * Φ.clauses.length) + tv, hconf⟩
    have hcEq : conflictCodeEquivFin Φ c = conflictCodeEquivFin Φ (conflictPairEquivCode Φ p) :=
      Fin.ext hrank
    have hcode : (3 * j.1 + i.1) * (3 * Φ.clauses.length) + tv = conflictPairCode Φ p.1 :=
      congrArg Subtype.val ((conflictCodeEquivFin Φ).injective hcEq)
    have hdiv := congrArg (· / (3 * Φ.clauses.length)) hcode
    rw [mul_add_div_eq htv, conflictPairCode_div] at hdiv
    exact (three_mul_add_eq_iff p.1.1.1 j p.1.1.2 i).mp hdiv.symm
  · have := p.1.2.1.2; have := p.1.2.2.2
    exact ⟨3 * p.1.2.1.1 + p.1.2.2.1, by omega,
      (isConflictCode_conflictPairCode_iff Φ p.1).mpr p.2, rfl⟩

private lemma exists_tu_conflictRank_iff (Φ : ThreeSATInstance) (p : ConflictPair Φ)
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    (∃ tu < 3 * Φ.clauses.length,
      isConflictCode Φ (tu * (3 * Φ.clauses.length) + (3 * j.1 + i.1)) = true ∧
        conflictRankBefore Φ (tu * (3 * Φ.clauses.length) + (3 * j.1 + i.1)) =
          (conflictPairEquivFin Φ p).1) ↔ p.1.2.1 = j ∧ p.1.2.2 = i := by
  refine ⟨?_, fun ⟨rfl, rfl⟩ ↦ ?_⟩
  · rintro ⟨tu, _, hconf, hrank⟩
    have htw : 3 * j.1 + i.1 < 3 * Φ.clauses.length := by have := j.2; have := i.2; omega
    let c : {code : ℕ // isConflictCode Φ code = true} :=
      ⟨tu * (3 * Φ.clauses.length) + (3 * j.1 + i.1), hconf⟩
    have hcEq : conflictCodeEquivFin Φ c = conflictCodeEquivFin Φ (conflictPairEquivCode Φ p) :=
      Fin.ext hrank
    have hcode : tu * (3 * Φ.clauses.length) + (3 * j.1 + i.1) = conflictPairCode Φ p.1 :=
      congrArg Subtype.val ((conflictCodeEquivFin Φ).injective hcEq)
    have hmod := congrArg (· % (3 * Φ.clauses.length)) hcode
    rw [mul_add_mod_eq htw, conflictPairCode_mod] at hmod
    exact (three_mul_add_eq_iff p.1.2.1 j p.1.2.2 i).mp hmod.symm
  · have := p.1.1.1.2; have := p.1.1.2.2
    exact ⟨3 * p.1.1.1.1 + p.1.1.2.1, by omega,
      (isConflictCode_conflictPairCode_iff Φ p.1).mpr p.2, rfl⟩

private lemma reductionFinDirAdjBool_eq_true_iff (Φ : ThreeSATInstance) (x z : ReductionVert Φ) :
    reductionFinDirAdjBool Φ (reductionVertToNat Φ x) (reductionVertToNat Φ z) = true ↔
      reductionDirAdj Φ x z := by
  dsimp only [reductionFinDirAdjBool]
  rw [natVertKind_reductionVertToNat, natVertKind_reductionVertToNat,
    natVertOffset_reductionVertToNat, natVertOffset_reductionVertToNat]
  cases x <;> cases z <;>
    dsimp only [vertKind, vertOffset, reductionDirAdj] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Nat.reduceEqDiff, false_and, and_false, or_false, false_or, true_and]
  · exact three_mul_add_eq_iff _ _ _ _
  · exact three_mul_add_eq_iff _ _ _ _
  · rename_i j j' i; have := i.2
    have hdiv : (3 * j'.1 + i.1) / 3 = j'.1 := by omega
    have hmod : (3 * j'.1 + i.1) % 3 = i.1 := by omega
    rw [hdiv, hmod, clauseSlotPol_eq_litPol, ← Fin.ext_iff]
    exact and_congr_right fun h ↦ by subst h; rfl
  · rename_i j j' i; have := i.2
    have hdiv : (3 * j'.1 + i.1) / 3 = j'.1 := by omega
    have hmod : (3 * j'.1 + i.1) % 3 = i.1 := by omega
    rw [hdiv, hmod, clauseSlotPol_eq_litPol, ← Fin.ext_iff]
    exact and_congr_right fun h ↦ by subst h; rfl
  · rename_i p j i
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact exists_tv_conflictRank_iff Φ p j i
  · rename_i p j i
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact exists_tu_conflictRank_iff Φ p j i
  · exact three_mul_add_eq_iff _ _ _ _
  · rw [← Fin.ext_iff, EmbeddingLike.apply_eq_iff_eq]

private theorem computableInPolyTime_isConflictCode :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p : ThreeSATInstance × ℕ ↦ isConflictCode p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have hcode : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have h3m := pmul (pconst 3) hm
  have hu := pdiv hcode h3m; have hv := pmod hcode h3m
  have hju := pdiv hu (pconst 3); have hiu := pmod hu (pconst 3)
  have hjv := pdiv hv (pconst 3); have hiv := pmod hv (pconst 3)
  exact ((plt hcode (pmul (pmul (pconst 9) hm) hm)).and (peq hju hjv).not).and
    (peq (poly_clauseSlotVar hΦ hju hiu) (poly_clauseSlotVar hΦ hjv hiv))

private theorem computableInPolyTime_numConflicts :
    ComputableInPolyTime encodeThreeSAT unaryUnit numConflicts :=
  (pmul (pmul (pconst 9) computableInPolyTime_numClauses_threeSAT)
    computableInPolyTime_numClauses_threeSAT).count_lt computableInPolyTime_isConflictCode

private theorem computableInPolyTime_conflictRankBefore :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ conflictRankBefore p.1 p.2) :=
  psnd.count_lt (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_isConflictCode)

private theorem computableInPolyTime_reductionNumVertices :
    ComputableInPolyTime encodeThreeSAT unaryUnit reductionNumVertices :=
  padd (padd (pconst 4) (pmul (pconst 13) computableInPolyTime_numClauses_threeSAT))
    (pmul (pconst 2) computableInPolyTime_numConflicts)

private theorem computableInPolyTime_natVertKind :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ natVertKind p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hK := hΦ.comp computableInPolyTime_numConflicts
  have hc4 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 4) := pconst 4
  refine (ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst 0)
    (ComputableInPolyTime.ite (peq hk (pconst 1)) (pconst 1)
      (ComputableInPolyTime.ite (peq hk (pconst 2)) (pconst 2)
        (ComputableInPolyTime.ite (peq hk (pconst 3)) (pconst 3)
          (ComputableInPolyTime.ite (plt hk (padd hc4 hm)) (pconst 4)
            (ComputableInPolyTime.ite (plt hk (padd hc4 (pmul (pconst 4) hm))) (pconst 5)
              (ComputableInPolyTime.ite (plt hk (padd hc4 (pmul (pconst 7) hm))) (pconst 6)
                (ComputableInPolyTime.ite (plt hk (padd hc4 (pmul (pconst 10) hm))) (pconst 7)
                  (ComputableInPolyTime.ite (plt hk (padd hc4 (pmul (pconst 13) hm))) (pconst 8)
                    (ComputableInPolyTime.ite
                      (plt hk (padd (padd hc4 (pmul (pconst 13) hm)) hK))
                      (pconst 9) (pconst 10))))))))))).of_eq fun ⟨Φ, k⟩ ↦ by
    dsimp [natVertKind]; simp only [decide_eq_true_iff]

private theorem computableInPolyTime_natVertOffset :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ natVertOffset p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hK := hΦ.comp computableInPolyTime_numConflicts
  have hc4 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 4) := pconst 4
  have h4m := padd hc4 hm; have h4_4m := padd hc4 (pmul (pconst 4) hm)
  have h4_7m := padd hc4 (pmul (pconst 7) hm); have h4_10m := padd hc4 (pmul (pconst 10) hm)
  have h4_13m := padd hc4 (pmul (pconst 13) hm); have h4_13m_K := padd h4_13m hK
  refine (ComputableInPolyTime.ite (plt hk hc4) (pconst 0)
    (ComputableInPolyTime.ite (plt hk h4m) (psub hk hc4)
      (ComputableInPolyTime.ite (plt hk h4_4m) (psub hk h4m)
        (ComputableInPolyTime.ite (plt hk h4_7m) (psub hk h4_4m)
          (ComputableInPolyTime.ite (plt hk h4_10m) (psub hk h4_7m)
            (ComputableInPolyTime.ite (plt hk h4_13m) (psub hk h4_10m)
              (ComputableInPolyTime.ite (plt hk h4_13m_K) (psub hk h4_13m)
                (psub hk h4_13m_K)))))))).of_eq fun ⟨Φ, k⟩ ↦ by
    dsimp [natVertOffset]; simp only [decide_eq_true_iff]

private theorem computableInPolyTime_reductionFinDirAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) encodeBool
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ reductionFinDirAdjBool q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  let encT := encodeProdList enc unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have h3m := pmul (pconst 3) hm
  have hku := (hΦ.prodMk hu).comp computableInPolyTime_natVertKind
  have hkv := (hΦ.prodMk hv).comp computableInPolyTime_natVertKind
  have hou := (hΦ.prodMk hu).comp computableInPolyTime_natVertOffset
  have hov := (hΦ.prodMk hv).comp computableInPolyTime_natVertOffset
  have c1 := (peq hku (pconst 0)).and (peq hkv (pconst 5))
  have c2 := (peq hku (pconst 1)).and (peq hkv (pconst 7))
  have c3 := (peq hku (pconst 2)).and (peq hkv (pconst 0))
  have c4 := (peq hku (pconst 3)).and (peq hkv (pconst 1))
  have c5 := ((peq hku (pconst 5)).and (peq hkv (pconst 6))).and (peq hou hov)
  have c6 := ((peq hku (pconst 6)).and (peq hkv (pconst 7))).and (peq hou hov)
  have c7 := ((peq hku (pconst 8)).and (peq hkv (pconst 6))).and (peq hou hov)
  have c8 := (((peq hku (pconst 4)).and (peq hkv (pconst 5))).and
    (peq hou (pdiv hov (pconst 3)))).and
    (poly_clauseSlotPol hΦ (pdiv hov (pconst 3)) (pmod hov (pconst 3))).not
  have c9 := (((peq hku (pconst 4)).and (peq hkv (pconst 7))).and
    (peq hou (pdiv hov (pconst 3)))).and
    (poly_clauseSlotPol hΦ (pdiv hov (pconst 3)) (pmod hov (pconst 3)))
  have hΦ_T : ComputableInPolyTime encT encodeThreeSAT (fun z ↦ z.1.1.1) := pfst.comp hΦ
  have hcode10_T : ComputableInPolyTime encT unaryUnit
      (fun z ↦ natVertOffset z.1.1.1 z.1.2 * (3 * z.1.1.1.clauses.length) + z.2) :=
    padd (pmul (pfst.comp hov) (pfst.comp h3m)) psnd
  have hbody10 :=
    ((hΦ_T.prodMk hcode10_T).comp computableInPolyTime_isConflictCode).and
      (peq ((hΦ_T.prodMk hcode10_T).comp computableInPolyTime_conflictRankBefore) (pfst.comp hou))
  have c10 := ((peq hku (pconst 9)).and (peq hkv (pconst 5))).and (h3m.exists_lt hbody10)
  have hcode11_T : ComputableInPolyTime encT unaryUnit
      (fun z ↦ z.2 * (3 * z.1.1.1.clauses.length) + natVertOffset z.1.1.1 z.1.2) :=
    padd (pmul psnd (pfst.comp h3m)) (pfst.comp hov)
  have hbody11 :=
    ((hΦ_T.prodMk hcode11_T).comp computableInPolyTime_isConflictCode).and
      (peq ((hΦ_T.prodMk hcode11_T).comp computableInPolyTime_conflictRankBefore) (pfst.comp hou))
  have c11 := ((peq hku (pconst 9)).and (peq hkv (pconst 7))).and (h3m.exists_lt hbody11)
  have c12 := ((peq hku (pconst 10)).and (peq hkv (pconst 9))).and (peq hou hov)
  exact (((((((((((c1.or c2).or c3).or c4).or c5).or c6).or c7).or c8).or c9).or c10).or c11).or
    c12).of_eq fun _ ↦ rfl

private lemma flatMap_finRange_eq_range {γ : Type*} (n : ℕ) (f : Fin n → List γ) (g : ℕ → List γ)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {γ : Type*} (n : ℕ) (f : Fin n → γ) (g : ℕ → γ)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `reductionFinGraph` is computable in polynomial time from `encodeThreeSAT` to
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_reductionFinGraph :
    ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph reductionFinGraph := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hswap : ComputableInPolyTime enc2 enc2
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ ((q.1.1, q.2), q.1.2)) :=
    ((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
        reductionFinDirAdjBool q.1.1 q.1.2 q.2 || reductionFinDirAdjBool q.1.1 q.2 q.1.2) :=
    computableInPolyTime_reductionFinDirAdjBool.or
      (hswap.comp computableInPolyTime_reductionFinDirAdjBool)
  have hN1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ reductionNumVertices p.1) :=
    pfst.comp computableInPolyTime_reductionNumVertices
  have hrow := hN1.build_bool_list hedge
  have hbits := computableInPolyTime_reductionNumVertices.build_flatMap_bool hrow
  refine hbits.of_encode_eq fun Φ ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range (reductionNumVertices Φ) _ _ fun u ↦ ?_
  refine map_finRange_eq_range (reductionNumVertices Φ) _ _ fun v ↦ ?_
  let x := (reductionVertEquivFin Φ).symm u
  let z := (reductionVertEquivFin Φ).symm v
  have hu : u.1 = reductionVertToNat Φ x :=
    congrArg Fin.val ((reductionVertEquivFin Φ).apply_symm_apply u).symm
  have hv : v.1 = reductionVertToNat Φ z :=
    congrArg Fin.val ((reductionVertEquivFin Φ).apply_symm_apply v).symm
  apply Bool.eq_iff_iff.mpr
  rw [@decide_eq_true_eq _ (Classical.dec _)]
  change (reductionGraph Φ).Adj x z ↔ _
  rw [hu, hv, Bool.or_eq_true, reductionFinDirAdjBool_eq_true_iff,
    reductionFinDirAdjBool_eq_true_iff]
  exact reductionAdj_iff_dir Φ x z

/-- The polynomial-time many-one reduction from 3-SAT (`ThreeSATInstance`) to
`SimpleGraph.FinGraph`, padding `Φ` to at least two clauses and constructing
`reductionFinGraph (padToTwoClauses Φ)`. -/
def threeSATToInclMinSepFinGraph (Φ : ThreeSATInstance) : SimpleGraph.FinGraph :=
  reductionFinGraph (padToTwoClauses Φ)

lemma threeSATToInclMinSepFinGraph_def (Φ : ThreeSATInstance) :
    threeSATToInclMinSepFinGraph Φ = reductionFinGraph (padToTwoClauses Φ) := rfl

/-- On any 3-SAT instance `Φ` with at least two clauses (`2 ≤ Φ.clauses.length`),
`threeSATToInclMinSepFinGraph Φ` coincides with `reductionFinGraph Φ`. -/
theorem threeSATToInclMinSepFinGraph_eq_reductionFinGraph {Φ : ThreeSATInstance}
    (hm : 2 ≤ Φ.clauses.length) :
    threeSATToInclMinSepFinGraph Φ = reductionFinGraph Φ := by
  rw [threeSATToInclMinSepFinGraph, padToTwoClauses_eq_self hm]

/-- For every 3-SAT instance `Φ`, the reduction graph `(threeSATToInclMinSepFinGraph Φ).2` is
connected. -/
theorem threeSATToInclMinSepFinGraph_connected (Φ : ThreeSATInstance) :
    (threeSATToInclMinSepFinGraph Φ).2.Connected := by
  have hm := two_le_clauses_length_padToTwoClauses Φ
  exact reductionFinGraph_connected (by omega)

/-- `threeSATToInclMinSepFinGraph Φ` has an inclusion-wise minimal separator of size at least `4`
if and only if `Φ` is satisfiable. -/
theorem threeSATToInclMinSepFinGraph_exists_isInclMinimalSeparator_iff (Φ : ThreeSATInstance) :
    (∃ S : Set (Fin (threeSATToInclMinSepFinGraph Φ).1),
      IsInclMinimalSeparator (threeSATToInclMinSepFinGraph Φ).2 S ∧ 4 ≤ S.ncard) ↔
      Φ.IsSatisfiable := by
  rw [threeSATToInclMinSepFinGraph,
    reductionFinGraph_exists_isInclMinimalSeparator_iff (two_le_clauses_length_padToTwoClauses Φ),
    isSatisfiable_padToTwoClauses_iff]

/-- `threeSATToInclMinSepFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToInclMinSepFinGraph :
    ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATToInclMinSepFinGraph :=
  computableInPolyTime_padToTwoClauses.comp computableInPolyTime_reductionFinGraph

end PolyTimeReductionGraph

end Papers.arxiv_2308_15444
