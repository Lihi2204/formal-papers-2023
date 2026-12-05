module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2311_09042.FactorVariants

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Canonical Finite Edge-Coloured Graph Encoding and Polytime Subgraph Reachability

Defines the canonical `Fin`-indexed edge-coloured graph carrier `FinEdgeColoredGraph` and target-
degree input carrier `FinFactorInput`, together with their injective prefix-free bit-string
encodings, polynomial-time edge-colour/adjacency accessors and constructors, bounded `2`-table
lookup combinators, Boolean subgraph bit-matrix verification, and polynomial-time bounded-step
reachability matrix iteration (`reachIter`) for Section 3 of Čada, Furuya, Kimura, Ozeki, Purcell,
and Yashima (`arXiv:2311.09042`).

## Main declarations

- `Papers.arxiv_2311_09042.FinEdgeColoredGraph`, `Papers.arxiv_2311_09042.FinFactorInput`,
  `Papers.arxiv_2311_09042.edgeCode`, `Papers.arxiv_2311_09042.encodeFinEdgeColoredGraph`,
  `Papers.arxiv_2311_09042.encodeFinFactorInput`,
  `Papers.arxiv_2311_09042.encodeFinEdgeColoredGraph_injective`,
  `Papers.arxiv_2311_09042.encodeFinFactorInput_injective`.
- `Papers.arxiv_2311_09042.computableInPolyTime_graphNumVerts`,
  `Papers.arxiv_2311_09042.graphEdgeCodeAt`,
  `Papers.arxiv_2311_09042.computableInPolyTime_graphEdgeCodeAt`,
  `Papers.arxiv_2311_09042.computableInPolyTime_mkFinEdgeColoredGraph`,
  `Papers.arxiv_2311_09042.computableInPolyTime_bounded2`.
- `Papers.arxiv_2311_09042.isValidSubgraphBits`, `Papers.arxiv_2311_09042.bitsToSubgraph`,
  `Papers.arxiv_2311_09042.subgraphToBits`, `Papers.arxiv_2311_09042.reachIter`,
  `Papers.arxiv_2311_09042.computableInPolyTime_reachIter`,
  `Papers.arxiv_2311_09042.computableInPolyTime_degreeCheck_r`.

## Source correspondence

- Section 3 (`main.tex:734-949`): polynomial-time representation of edge-coloured graphs,
  spanning subgraphs, degree checks, graph reachability, and bounded-distance checks.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Computability

/-! ### Section 1: Carriers and Injective Bit-String Encodings -/

/-- Canonical carrier of finite edge-coloured graphs `(n, κ, G, c)` on `Fin n` with palette
`Fin κ`. -/
abbrev FinEdgeColoredGraph : Type :=
  Σ (n κ : ℕ), Σ G : SimpleGraph (Fin n), G.EdgeLabeling (Fin κ)

/-- Canonical carrier for Problem 1 (`rc-fac`): a finite edge-coloured graph together with a
target degree function `f : Fin X.1 → ℕ`. -/
abbrev FinFactorInput : Type := Σ X : FinEdgeColoredGraph, Fin X.1 → ℕ

/-- Edge adjacency-and-colour code of `(u, v)` in `(n, κ, G, c)`: `0` when non-adjacent and
`(c ⟨s(u, v), h⟩).1 + 1` when adjacent. -/
noncomputable def edgeCode (n κ : ℕ) (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin κ))
    (u v : Fin n) : ℕ :=
  @dite ℕ (G.Adj u v) (Classical.propDecidable _)
    (fun h ↦ (c ⟨s(u, v), h⟩).1 + 1) (fun _ ↦ 0)

lemma edgeCode_def (n κ : ℕ) (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin κ))
    (u v : Fin n) [Decidable (G.Adj u v)] :
    edgeCode n κ G c u v = if h : G.Adj u v then (c ⟨s(u, v), h⟩).1 + 1 else 0 := by
  classical
  by_cases h : G.Adj u v <;> simp [edgeCode, h]

lemma edgeCode_eq_add_one {n κ : ℕ} {G : SimpleGraph (Fin n)} (c : G.EdgeLabeling (Fin κ))
    {u v : Fin n} (h : G.Adj u v) :
    edgeCode n κ G c u v = (c ⟨s(u, v), h⟩).1 + 1 := by
  simp [edgeCode, h]

lemma edgeCode_eq_zero {n κ : ℕ} {G : SimpleGraph (Fin n)} (c : G.EdgeLabeling (Fin κ))
    {u v : Fin n} (h : ¬ G.Adj u v) :
    edgeCode n κ G c u v = 0 := by
  simp [edgeCode, h]

lemma edgeCode_symm (n κ : ℕ) (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin κ))
    (u v : Fin n) : edgeCode n κ G c u v = edgeCode n κ G c v u := by
  by_cases h : G.Adj u v
  · rw [edgeCode_eq_add_one c h, edgeCode_eq_add_one c h.symm]
    exact congrArg (fun e : G.edgeSet ↦ (c e).1 + 1) (Subtype.ext Sym2.eq_swap)
  · rw [edgeCode_eq_zero c h, edgeCode_eq_zero c (fun h' ↦ h h'.symm)]

/-- Prefix-free unary token list `[n, κ] ++ adjCodeMatrix` for `X : FinEdgeColoredGraph`. -/
noncomputable def graphTokens (X : FinEdgeColoredGraph) : List ℕ :=
  [X.1, X.2.1] ++ (List.finRange X.1).flatMap fun u ↦
    (List.finRange X.1).map fun v ↦ edgeCode X.1 X.2.1 X.2.2.1 X.2.2.2 u v

lemma graphTokens_def (X : FinEdgeColoredGraph) :
    graphTokens X = [X.1, X.2.1] ++ (List.finRange X.1).flatMap fun u ↦
      (List.finRange X.1).map fun v ↦ edgeCode X.1 X.2.1 X.2.2.1 X.2.2.2 u v := by rfl

private lemma div_mod_lin_aux {S i s : ℕ} (hs : s < S) :
    (i * S + s) / S = i ∧ (i * S + s) % S = s := by
  have hS : 0 < S := by omega
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hs, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]⟩

private lemma flatMap_const_len_nat_getD {α : Type*} (L : List α) (g : α → List ℕ) (m : ℕ)
    (hm : ∀ x ∈ L, (g x).length = m) {i j : ℕ} (hi : i < L.length) (hj : j < m) :
    (L.flatMap g).getD (i * m + j) 0 = (g (L[i]'hi)).getD j 0 := by
  induction L generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    have hx : (g x).length = m := hm x (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (g x).length ≤ (i' + 1) * m + j := by rw [hx, Nat.add_one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        show (i' + 1) * m + j - (g x).length = i' * m + j by rw [hx, Nat.add_one_mul]; omega,
        ← List.getD_eq_getElem?_getD]
      exact ih (fun y hy ↦ hm y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hi)

private lemma getD_graphTokens_edge (X : FinEdgeColoredGraph) (u v : Fin X.1) :
    (graphTokens X).getD (2 + u.1 * X.1 + v.1) 0 = edgeCode X.1 X.2.1 X.2.2.1 X.2.2.2 u v := by
  rw [graphTokens_def, show 2 + u.1 * X.1 + v.1 = [X.1, X.2.1].length + (u.1 * X.1 + v.1) by
      simp [Nat.add_assoc],
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]
  rw [flatMap_const_len_nat_getD _ _ X.1 (fun _ _ ↦ by simp) (by simp [u.2]) v.2]
  have hu : (List.finRange X.1)[u.1]'(by simp [u.2]) = u := by simp
  rw [hu, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [v.2])]
  simp

/-- Canonical prefix-free bit-string encoding of `X = ⟨n, κ, G, c⟩ : FinEdgeColoredGraph`:
unary header `[n, κ]` followed by the `n × n` adjacency/colour tokens `0` or `(c e).1 + 1`. -/
noncomputable def encodeFinEdgeColoredGraph (X : FinEdgeColoredGraph) : List Bool :=
  (graphTokens X).flatMap encodeUnaryNat

lemma encodeFinEdgeColoredGraph_def (X : FinEdgeColoredGraph) :
    encodeFinEdgeColoredGraph X = (graphTokens X).flatMap encodeUnaryNat := by rfl

/-- Canonical bit-string encoding of `P = ⟨X, f⟩ : FinFactorInput`, pairing
`encodeFinEdgeColoredGraph X` with the binary list encoding `encodeBinaryNatList` of `f`. -/
noncomputable def encodeFinFactorInput (P : FinFactorInput) : List (Bool ⊕ Bool) :=
  encodeProdList encodeFinEdgeColoredGraph encodeBinaryNatList
    (P.1, (List.finRange P.1.1).map P.2)

lemma encodeFinFactorInput_def (P : FinFactorInput) :
    encodeFinFactorInput P =
      encodeProdList encodeFinEdgeColoredGraph encodeBinaryNatList
        (P.1, (List.finRange P.1.1).map P.2) := by rfl

/-- Extracting token `0` recovers `X.1` (`n`). -/
@[simp, grind =]
lemma nthUnaryToken_encodeFinEdgeColoredGraph_zero (X : FinEdgeColoredGraph) :
    nthUnaryToken (encodeFinEdgeColoredGraph X) 0 = X.1 := by
  rw [encodeFinEdgeColoredGraph_def, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

/-- Extracting token `1` recovers `X.2.1` (`κ`). -/
@[simp, grind =]
lemma nthUnaryToken_encodeFinEdgeColoredGraph_one (X : FinEdgeColoredGraph) :
    nthUnaryToken (encodeFinEdgeColoredGraph X) 1 = X.2.1 := by
  rw [encodeFinEdgeColoredGraph_def, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

/-- Extracting token `2 + u * X.1 + v` recovers `edgeCode X u v`. -/
lemma nthUnaryToken_encodeFinEdgeColoredGraph_edge (X : FinEdgeColoredGraph) (u v : Fin X.1) :
    nthUnaryToken (encodeFinEdgeColoredGraph X) (2 + u.1 * X.1 + v.1) =
      edgeCode X.1 X.2.1 X.2.2.1 X.2.2.2 u v := by
  rw [encodeFinEdgeColoredGraph_def, nthUnaryToken_flatMap_encodeUnaryNat]
  exact getD_graphTokens_edge X u v

/-- Vertex count `X.1` is bounded by `(encodeFinEdgeColoredGraph X).length`. -/
lemma numVerts_le_length_encodeFinEdgeColoredGraph (X : FinEdgeColoredGraph) :
    X.1 ≤ (encodeFinEdgeColoredGraph X).length := by
  rw [encodeFinEdgeColoredGraph_def, graphTokens_def, List.flatMap_append, List.flatMap_cons,
    List.length_append, List.length_append, length_encodeUnaryNat]
  omega

private lemma finEdgeColoredGraph_ext {n κ : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {c₁ : G₁.EdgeLabeling (Fin κ)} {c₂ : G₂.EdgeLabeling (Fin κ)}
    (hcode : ∀ u v : Fin n, edgeCode n κ G₁ c₁ u v = edgeCode n κ G₂ c₂ u v) :
    (⟨n, κ, G₁, c₁⟩ : FinEdgeColoredGraph) = ⟨n, κ, G₂, c₂⟩ := by
  have hG : G₁ = G₂ := by
    ext u v
    have hc := hcode u v
    constructor <;> intro hadj
    · rw [edgeCode_eq_add_one c₁ hadj] at hc
      by_contra hn; rw [edgeCode_eq_zero c₂ hn] at hc; omega
    · rw [edgeCode_eq_add_one c₂ hadj] at hc
      by_contra hn; rw [edgeCode_eq_zero c₁ hn] at hc; omega
  subst hG
  have hcEq : c₁ = c₂ := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G₁.Adj u v := G₁.mem_edgeSet.mp he
      have hc := hcode u v
      rw [edgeCode_eq_add_one c₁ hadj, edgeCode_eq_add_one c₂ hadj] at hc
      exact Fin.ext (by omega)
  subst hcEq; rfl

/-- `encodeFinEdgeColoredGraph` is injective on `FinEdgeColoredGraph`. -/
theorem encodeFinEdgeColoredGraph_injective : Function.Injective encodeFinEdgeColoredGraph := by
  rintro ⟨n₁, κ₁, G₁, c₁⟩ ⟨n₂, κ₂, G₂, c₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeFinEdgeColoredGraph_zero] using congrArg (nthUnaryToken · 0) heq
  have hκ : κ₁ = κ₂ := by
    simpa [nthUnaryToken_encodeFinEdgeColoredGraph_one] using congrArg (nthUnaryToken · 1) heq
  subst hn hκ
  refine finEdgeColoredGraph_ext fun u v ↦ ?_
  have ht := congrArg (nthUnaryToken · (2 + u.1 * n₁ + v.1)) heq
  rwa [nthUnaryToken_encodeFinEdgeColoredGraph_edge,
    nthUnaryToken_encodeFinEdgeColoredGraph_edge] at ht

/-- `encodeFinFactorInput` is injective on `FinFactorInput`. -/
theorem encodeFinFactorInput_injective : Function.Injective encodeFinFactorInput := by
  rintro ⟨X₁, f₁⟩ ⟨X₂, f₂⟩ heq
  rw [encodeFinFactorInput_def, encodeFinFactorInput_def, encodeProdList_def,
    encodeProdList_def] at heq
  have hfst : encodeFinEdgeColoredGraph X₁ = encodeFinEdgeColoredGraph X₂ := by
    have hfm := congrArg (List.filterMap fun x : Bool ⊕ Bool ↦ match x with
      | Sum.inl b => some b | Sum.inr _ => none) heq
    simpa [List.filterMap_append, List.filterMap_map] using hfm
  have hX : X₁ = X₂ := encodeFinEdgeColoredGraph_injective hfst
  rcases X₁ with ⟨n, κ, G₁, c₁⟩
  cases hX
  have hsnd : encodeBinaryNatList ((List.finRange n).map f₁) =
      encodeBinaryNatList ((List.finRange n).map f₂) := by
    have hfm := congrArg (List.filterMap fun x : Bool ⊕ Bool ↦ match x with
      | Sum.inl _ => none | Sum.inr b => some b) heq
    simpa [List.filterMap_append, List.filterMap_map] using hfm
  have hl := encodeBinaryNatList_injective hsnd
  refine Sigma.ext rfl (heq_of_eq (funext fun u ↦ ?_))
  have hu := congrArg (fun L : List ℕ ↦ L.getD u.1 0) hl
  simpa [List.getD_eq_getElem?_getD, List.getElem?_map] using hu

/-! ### Section 2: Polytime Accessors, Graph Constructors, and Bounded Table Lookups -/

section LocalCombinators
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
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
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
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma encodeFinEdgeColoredGraph_id :
    ComputableInPolyTime encodeFinEdgeColoredGraph (id : List Bool → List Bool)
      encodeFinEdgeColoredGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting the vertex count `X.1` in unary from `encodeFinEdgeColoredGraph` is in FP. -/
theorem computableInPolyTime_graphNumVerts :
    ComputableInPolyTime encodeFinEdgeColoredGraph unaryUnit (fun X : FinEdgeColoredGraph ↦ X.1) :=
  ((encodeFinEdgeColoredGraph_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun X ↦ nthUnaryToken_encodeFinEdgeColoredGraph_zero X

/-- Extracting the edge code of `(u, v)` from `(X, u, v)` (`0` if out of bounds). -/
noncomputable def graphEdgeCodeAt (p : FinEdgeColoredGraph × ℕ × ℕ) : ℕ :=
  if h : p.2.1 < p.1.1 ∧ p.2.2 < p.1.1 then
    edgeCode p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩
  else 0

lemma graphEdgeCodeAt_def (p : FinEdgeColoredGraph × ℕ × ℕ) :
    graphEdgeCodeAt p = if h : p.2.1 < p.1.1 ∧ p.2.2 < p.1.1 then
      edgeCode p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩ else 0 := by rfl

/-- Computing `graphEdgeCodeAt` from `encodeFinEdgeColoredGraph` is in FP. -/
theorem computableInPolyTime_graphEdgeCodeAt :
    ComputableInPolyTime
      (encodeProdList encodeFinEdgeColoredGraph (encodeProdList unaryUnit unaryUnit))
      unaryUnit graphEdgeCodeAt := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (encodeProdList unaryUnit unaryUnit)
  have hX : ComputableInPolyTime enc encodeFinEdgeColoredGraph
      (fun p : FinEdgeColoredGraph × ℕ × ℕ ↦ p.1) := pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × ℕ × ℕ ↦ p.1.1) :=
    hX.comp computableInPolyTime_graphNumVerts
  have hu : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × ℕ × ℕ ↦ p.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × ℕ × ℕ ↦ p.2.2) :=
    psnd.comp psnd
  have hbnd := (plt hu hn).and (plt hv hn)
  have hidx := padd (padd (pconst 2) (pmul hu hn)) hv
  have htok := ((hX.comp encodeFinEdgeColoredGraph_id).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken
  refine (ComputableInPolyTime.ite hbnd htok (pconst 0)).of_eq fun ⟨X, u, v⟩ ↦ ?_
  rw [graphEdgeCodeAt_def]
  by_cases h : u < X.1 ∧ v < X.1
  · change (if decide (u < X.1) && decide (v < X.1) = true then
        nthUnaryToken (encodeFinEdgeColoredGraph X) (2 + u * X.1 + v) else 0) = _
    rw [ite_eq_left (by simp [h]), dite_eq_left h]
    exact nthUnaryToken_encodeFinEdgeColoredGraph_edge X ⟨u, h.1⟩ ⟨v, h.2⟩
  · have hf : (decide (u < X.1) && decide (v < X.1)) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ht
    simp [h, hf]

lemma graphEdgeCodeAt_eq_zero_iff (X : FinEdgeColoredGraph) (u v : Fin X.1) :
    graphEdgeCodeAt (X, u.1, v.1) = 0 ↔ ¬ X.2.2.1.Adj u v := by
  rw [graphEdgeCodeAt_def, dite_eq_left ⟨u.2, v.2⟩]
  change edgeCode X.1 X.2.1 X.2.2.1 X.2.2.2 u v = 0 ↔ _
  constructor
  · intro h0 hadj
    have := edgeCode_eq_add_one X.2.2.2 hadj
    omega
  · intro hnadj; exact edgeCode_eq_zero X.2.2.2 hnadj

lemma graphEdgeCodeAt_eq_iff (X : FinEdgeColoredGraph) {u₁ v₁ u₂ v₂ : Fin X.1}
    (h1 : X.2.2.1.Adj u₁ v₁) (h2 : X.2.2.1.Adj u₂ v₂) :
    graphEdgeCodeAt (X, u₁.1, v₁.1) = graphEdgeCodeAt (X, u₂.1, v₂.1) ↔
      X.2.2.2 ⟨s(u₁, v₁), h1⟩ = X.2.2.2 ⟨s(u₂, v₂), h2⟩ := by
  rw [graphEdgeCodeAt_def, graphEdgeCodeAt_def, dite_eq_left ⟨u₁.2, v₁.2⟩,
    dite_eq_left ⟨u₂.2, v₂.2⟩, edgeCode_eq_add_one X.2.2.2 h1, edgeCode_eq_add_one X.2.2.2 h2]
  constructor
  · intro heq; exact Fin.ext (Nat.succ.inj heq)
  · intro heq; rw [heq]

private lemma graphTokens_tail_flatMap (n κ : ℕ) (G : SimpleGraph (Fin n))
    (c : G.EdgeLabeling (Fin κ)) (f : ℕ → ℕ → ℕ)
    (hf : ∀ u v : Fin n, edgeCode n κ G c u v = f u.1 v.1) :
    encodeFinEdgeColoredGraph ⟨n, κ, G, c⟩ =
      encodeUnaryNat n ++ encodeUnaryNat κ ++
        ((List.range (n * n)).flatMap fun idx ↦ encodeUnaryNat (f (idx / n) (idx % n))) := by
  rw [encodeFinEdgeColoredGraph_def, graphTokens_def, List.flatMap_append, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  dsimp only
  congr 1
  have hmat : ((List.finRange n).flatMap fun u ↦
        (List.finRange n).map fun v ↦ edgeCode n κ G c u v) =
      (List.range (n * n)).map fun idx ↦ f (idx / n) (idx % n) := by
    have hlen1 : ((List.finRange n).flatMap fun u ↦
        (List.finRange n).map fun v ↦ edgeCode n κ G c u v).length = n * n := by
      simp [List.length_flatMap, List.map_const']
    refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 ↦ ?_
    have hidx : idx < n * n := by simpa [hlen1] using h1
    have hn : 0 < n := by
      by_contra h0; have he0 : n = 0 := by omega
      subst he0; simp at hidx
    have hu : idx / n < n := (Nat.div_lt_iff_lt_mul hn).mpr hidx
    have hv : idx % n < n := Nat.mod_lt _ hn
    have hget : ((List.finRange n).flatMap fun u ↦
          (List.finRange n).map fun v ↦ edgeCode n κ G c u v)[idx]'h1 =
        ((List.finRange n).flatMap fun u ↦
          (List.finRange n).map fun v ↦ edgeCode n κ G c u v).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    rw [hget]
    conv_lhs => rw [show idx = (idx / n) * n + (idx % n) by rw [Nat.mul_comm, Nat.div_add_mod]]
    rw [flatMap_const_len_nat_getD _ _ n (fun _ _ ↦ by simp) (by simp [hu]) hv]
    have hfu : (List.finRange n)[idx / n]'(by simp [hu]) = ⟨idx / n, hu⟩ := by simp
    rw [hfu, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [hv])]
    simp [hf ⟨idx / n, hu⟩ ⟨idx % n, hv⟩]
  rw [hmat, List.flatMap_map]

/-- Generic polynomial-time constructor for `FinEdgeColoredGraph` maps `a ↦ F a` from polytime
vertex count `(F a).1`, palette size `(F a).2.1`, and adjacency-colour code `fcode (a, u, v)`. -/
theorem computableInPolyTime_mkFinEdgeColoredGraph {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {F : α → FinEdgeColoredGraph} {fcode : α × ℕ × ℕ → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fun a ↦ (F a).1)
    (hκ : ComputableInPolyTime ea unaryUnit fun a ↦ (F a).2.1)
    (hfc : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      unaryUnit fcode)
    (hspec : ∀ a (u v : Fin (F a).1),
      edgeCode (F a).1 (F a).2.1 (F a).2.2.1 (F a).2.2.2 u v = fcode (a, u.1, v.1)) :
    ComputableInPolyTime ea encodeFinEdgeColoredGraph F := by
  let enc1 := encodeProdList ea unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q : α × ℕ ↦ (F q.1).1) := pfst.comp hn
  have hidx : ComputableInPolyTime enc1 (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      (fun q : α × ℕ ↦ (q.1, q.2 / (F q.1).1, q.2 % (F q.1).1)) :=
    pfst.prodMk ((pdiv psnd hn1).prodMk (pmod psnd hn1))
  have htok := (hidx.comp hfc).comp computableInPolyTime_encodeUnaryNat
  have hmat := (pmul hn hn).build_flatMap_bool htok
  have hhdr := papp (hn.comp computableInPolyTime_encodeUnaryNat)
    (hκ.comp computableInPolyTime_encodeUnaryNat)
  exact (papp hhdr hmat).of_encode_eq fun a ↦
    graphTokens_tail_flatMap (F a).1 (F a).2.1 (F a).2.2.1 (F a).2.2.2
      (fun u v ↦ fcode (a, u, v)) (hspec a)

private lemma computableInPolyTime_bounded1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (B : ℕ) (f : ℕ → ℕ) {hj : α → ℕ} (hpj : ComputableInPolyTime ea unaryUnit hj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if hj x < B then f (hj x) else 0) := by
  induction B with
  | zero => exact (pconst 0).of_eq fun _ ↦ by simp
  | succ B ih =>
    exact (ComputableInPolyTime.ite (peq hpj (pconst B)) (pconst (f B)) ih).of_eq fun x ↦ by
      by_cases h1 : hj x = B
      · subst h1; simp
      · by_cases h2 : hj x < B
        · simp [h1, h2, Nat.lt_succ_of_lt h2]
        · simp [h1, h2, show ¬ hj x < B + 1 by omega]

/-- Any bounded `2`-parameter lookup table `(i, j) ↦ if i < A ∧ j < B then f i j else 0` is
computable in polynomial time for fixed bounds `A, B : ℕ`. -/
theorem computableInPolyTime_bounded2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (A B : ℕ) (f : ℕ → ℕ → ℕ) {hi hj : α → ℕ}
    (hpi : ComputableInPolyTime ea unaryUnit hi)
    (hpj : ComputableInPolyTime ea unaryUnit hj) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ if hi x < A ∧ hj x < B then f (hi x) (hj x) else 0) := by
  induction A with
  | zero => exact (pconst 0).of_eq fun _ ↦ by simp
  | succ A ih =>
    exact (ComputableInPolyTime.ite (peq hpi (pconst A))
      (computableInPolyTime_bounded1 B (f A) hpj) ih).of_eq fun x ↦ by
      by_cases h1 : hi x = A
      · simp [h1]
      · by_cases h2 : hi x < A
        · have h2' : hi x < A + 1 := Nat.lt_succ_of_lt h2
          simp [h1, h2, h2']
        · have h2' : ¬ hi x < A + 1 := by omega
          simp [h1, h2, h2']

/-! ### Section 3: Spanning Subgraph Bit Matrices and Reachability Closure -/

/-- Witness-check predicate on `(X, w)` for a spanning subgraph `F ≤ X.2.2.1` encoded by the
`X.1 * X.1` edge bits `w.getD (u * X.1 + v) false`. -/
noncomputable def isValidSubgraphBits (p : FinEdgeColoredGraph × List Bool) : Bool :=
  let n := p.1.1
  (List.range n).all (fun u ↦ !p.2.getD (u * n + u) false) &&
  (List.range (n * n)).all (fun idx ↦
    let u := idx / n; let v := idx % n
    (p.2.getD idx false == p.2.getD (v * n + u) false) &&
    (!(p.2.getD idx false) || decide (0 < graphEdgeCodeAt (p.1, u, v))))

lemma isValidSubgraphBits_def (p : FinEdgeColoredGraph × List Bool) :
    isValidSubgraphBits p =
      let n := p.1.1
      (List.range n).all (fun u ↦ !p.2.getD (u * n + u) false) &&
      (List.range (n * n)).all (fun idx ↦
        let u := idx / n; let v := idx % n
        (p.2.getD idx false == p.2.getD (v * n + u) false) &&
        (!(p.2.getD idx false) || decide (0 < graphEdgeCodeAt (p.1, u, v)))) := by rfl

/-- Computing `isValidSubgraphBits` is in polynomial time. -/
theorem computableInPolyTime_isValidSubgraphBits :
    ComputableInPolyTime (encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool))
      encodeBool isValidSubgraphBits := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hX1 : ComputableInPolyTime enc1 encodeFinEdgeColoredGraph
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1.1) :=
    hX1.comp computableInPolyTime_graphNumVerts
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_graphNumVerts
  have hdiag := hn0.forall_lt (pgetD hw1 (padd (pmul psnd hn1) psnd)).not
  have hu := pdiv psnd hn1
  have hv := pmod psnd hn1
  have hsym := (pgetD hw1 psnd).beq_bool (pgetD hw1 (padd (pmul hv hn1) hu))
  have hadj := (pgetD hw1 psnd).not.or
    (plt (pconst 0) ((hX1.prodMk (hu.prodMk hv)).comp computableInPolyTime_graphEdgeCodeAt))
  exact hdiag.and ((pmul hn0 hn0).forall_lt (hsym.and hadj))

/-- Simple graph decoded from a loopless symmetric Boolean adjacency table `w`. -/
def bitsToSubgraph (n : ℕ) (w : List Bool)
    (hdiag : ∀ u < n, w.getD (u * n + u) false = false)
    (hsym : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false) :
    SimpleGraph (Fin n) where
  Adj u v := w.getD (u.1 * n + v.1) false = true
  symm.symm u v h := by rw [hsym v u]; exact h
  loopless.irrefl u h := by rw [hdiag u.1 u.2] at h; cases h

@[simp, grind =]
lemma bitsToSubgraph_adj (n : ℕ) (w : List Bool)
    (hdiag : ∀ u < n, w.getD (u * n + u) false = false)
    (hsym : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false)
    (u v : Fin n) :
    (bitsToSubgraph n w hdiag hsym).Adj u v ↔ w.getD (u.1 * n + v.1) false = true := by
  rfl

/-- Boolean adjacency matrix of length `n * n` encoding `F : SimpleGraph (Fin n)`. -/
noncomputable def subgraphToBits (n : ℕ) (F : SimpleGraph (Fin n)) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    if h : idx < n * n then
      if hn : 0 < n then
        @decide (F.Adj ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩ ⟨idx % n, Nat.mod_lt _ hn⟩)
          (Classical.propDecidable _)
      else false
    else false

lemma length_subgraphToBits (n : ℕ) (F : SimpleGraph (Fin n)) :
    (subgraphToBits n F).length = n * n := by
  simp [subgraphToBits]

lemma getD_subgraphToBits_true_iff (n : ℕ) (F : SimpleGraph (Fin n)) (u v : Fin n) :
    (subgraphToBits n F).getD (u.1 * n + v.1) false = true ↔ F.Adj u v := by
  have hn : 0 < n := Nat.zero_lt_of_lt u.2
  have hlt : u.1 * n + v.1 < n * n := by
    calc u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left v.2 _
      _ = (u.1 + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n u.2
  have hdm := div_mod_lin_aux (i := u.1) v.2
  rw [subgraphToBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hlt])]
  simp only [List.getElem_range, hlt, hn, ↓reduceDIte, Option.map_some, Option.getD_some,
    decide_eq_true_eq]
  have hu : (⟨(u.1 * n + v.1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩ : Fin n) = u :=
    Fin.ext hdm.1
  have hv : (⟨(u.1 * n + v.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext hdm.2
  rw [hu, hv]

lemma getD_subgraphToBits_diag (n : ℕ) (F : SimpleGraph (Fin n)) (u : ℕ) (hu : u < n) :
    (subgraphToBits n F).getD (u * n + u) false = false := by
  rw [Bool.eq_false_iff, ne_eq, getD_subgraphToBits_true_iff n F ⟨u, hu⟩ ⟨u, hu⟩]
  exact F.loopless.irrefl _

lemma getD_subgraphToBits_symm (n : ℕ) (F : SimpleGraph (Fin n)) (u v : Fin n) :
    (subgraphToBits n F).getD (u.1 * n + v.1) false =
      (subgraphToBits n F).getD (v.1 * n + u.1) false :=
  Bool.eq_iff_iff.mpr (by
    rw [getD_subgraphToBits_true_iff, getD_subgraphToBits_true_iff]; exact F.adj_comm u v)

lemma isValidSubgraphBits_iff (X : FinEdgeColoredGraph) (w : List Bool) :
    isValidSubgraphBits (X, w) = true ↔
      ∃ hdiag : (∀ u < X.1, w.getD (u * X.1 + u) false = false),
      ∃ hsym : (∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false),
        bitsToSubgraph X.1 w hdiag hsym ≤ X.2.2.1 := by
  simp only [isValidSubgraphBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hdiag, hall⟩
    have hsym : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false :=
      fun u v ↦ by
        have hlt : u.1 * X.1 + v.1 < X.1 * X.1 := by
          calc u.1 * X.1 + v.1 < u.1 * X.1 + X.1 := Nat.add_lt_add_left v.2 _
            _ = (u.1 + 1) * X.1 := by rw [Nat.add_one_mul]
            _ ≤ X.1 * X.1 := Nat.mul_le_mul_right X.1 u.2
        have hdm := div_mod_lin_aux (i := u.1) v.2
        have h1 := (hall (u.1 * X.1 + v.1) hlt).1
        rwa [hdm.1, hdm.2] at h1
    refine ⟨hdiag, hsym, fun u v huv ↦ ?_⟩
    have hlt : u.1 * X.1 + v.1 < X.1 * X.1 := by
      calc u.1 * X.1 + v.1 < u.1 * X.1 + X.1 := Nat.add_lt_add_left v.2 _
        _ = (u.1 + 1) * X.1 := by rw [Nat.add_one_mul]
        _ ≤ X.1 * X.1 := Nat.mul_le_mul_right X.1 u.2
    have hdm := div_mod_lin_aux (i := u.1) v.2
    have h2 := (hall (u.1 * X.1 + v.1) hlt).2
    rw [hdm.1, hdm.2] at h2
    rcases h2 with hf | hpos
    · have : w.getD (u.1 * X.1 + v.1) false = true := huv
      rw [hf] at this; cases this
    · by_contra hnadj
      have h0 := (graphEdgeCodeAt_eq_zero_iff X u v).mpr hnadj
      omega
  · rintro ⟨hdiag, hsym, hle⟩
    refine ⟨hdiag, fun idx hidx ↦ ?_⟩
    have hn : 0 < X.1 := by
      by_contra h0; have he0 : X.1 = 0 := by omega
      rw [he0] at hidx; simp at hidx
    let u : Fin X.1 := ⟨idx / X.1, (Nat.div_lt_iff_lt_mul hn).mpr hidx⟩
    let v : Fin X.1 := ⟨idx % X.1, Nat.mod_lt _ hn⟩
    have hidx_eq : u.1 * X.1 + v.1 = idx := by
      dsimp only [u, v]; rw [Nat.mul_comm, Nat.div_add_mod]
    refine ⟨by simpa [hidx_eq] using hsym u v, ?_⟩
    by_cases hw : w.getD idx false = true
    · right
      have hadj : (bitsToSubgraph X.1 w hdiag hsym).Adj u v := by
        change w.getD (u.1 * X.1 + v.1) false = true; rwa [hidx_eq]
      have hG : X.2.2.1.Adj u v := hle hadj
      by_contra h0
      have hz : graphEdgeCodeAt (X, idx / X.1, idx % X.1) = 0 := by omega
      exact (graphEdgeCodeAt_eq_zero_iff X u v).mp hz hG
    · left; exact Bool.eq_false_iff.mpr hw

lemma bitsToSubgraph_subgraphToBits {n : ℕ} (F : SimpleGraph (Fin n)) :
    let w := subgraphToBits n F
    ∀ (hd : ∀ u < n, w.getD (u * n + u) false = false)
      (hs : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false),
      bitsToSubgraph n w hd hs = F := by
  intro w hd hs; ext u v
  change (subgraphToBits n F).getD (u.1 * n + v.1) false = true ↔ F.Adj u v
  exact getD_subgraphToBits_true_iff n F u v

lemma degree_bitsToSubgraph_eq_count {n : ℕ} (w : List Bool)
    (hd : ∀ u < n, w.getD (u * n + u) false = false)
    (hs : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false)
    (u : Fin n) :
    ((bitsToSubgraph n w hd hs).neighborSet u).ncard =
      ((List.range n).filter fun v ↦ w.getD (u.1 * n + v) false).length := by
  classical
  have : Fintype ((bitsToSubgraph n w hd hs).neighborSet u) := Subtype.fintype _
  rw [Set.ncard_eq_toFinset_card']
  have hflt : ((bitsToSubgraph n w hd hs).neighborSet u).toFinset =
      ((Finset.range n).filter fun v ↦ w.getD (u.1 * n + v) false = true).attach.image
        fun v ↦ ⟨v.1, Finset.mem_range.mp (Finset.mem_filter.mp v.2).1⟩ := by
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_image,
      Finset.mem_attach, Finset.mem_filter, Finset.mem_range, true_and, Subtype.exists]
    constructor
    · intro huv; exact ⟨v.1, ⟨v.2, huv⟩, Fin.ext rfl⟩
    · rintro ⟨v', ⟨_, hw⟩, rfl⟩; exact hw
  rw [hflt, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach]
  clear hflt
  suffices h : ∀ m, ((List.range m).filter fun v ↦ w.getD (u.1 * n + v) false).length =
      #((Finset.range m).filter fun v ↦ w.getD (u.1 * n + v) false = true) from h n
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
      Finset.filter_insert]
    cases h : w.getD (u.1 * n + m) false
    · simp only [List.filter_cons, List.filter_nil, List.length_nil, Bool.false_eq_true,
        ↓reduceIte, h, ih, add_zero]
    · simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil,
        ↓reduceIte, h, ih, Nat.zero_add]
      rw [Finset.card_insert_of_notMem (by simp)]

private def reachStep (n : ℕ) (w : List Bool) (R : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    let x := idx / n; let y := idx % n
    R.getD idx false ||
      (List.range n).any fun z ↦ R.getD (x * n + z) false && w.getD (z * n + y) false

private lemma length_reachStep (n : ℕ) (w R : List Bool) : (reachStep n w R).length = n * n := by
  simp [reachStep]

private lemma getD_reachStep (n : ℕ) (w R : List Bool) {x y : ℕ} (hx : x < n) (hy : y < n) :
    (reachStep n w R).getD (x * n + y) false =
      (R.getD (x * n + y) false ||
        (List.range n).any fun z ↦ R.getD (x * n + z) false && w.getD (z * n + y) false) := by
  have hlt : x * n + y < n * n := by
    calc x * n + y < x * n + n := Nat.add_lt_add_left hy _
      _ = (x + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hx
  have hdm := div_mod_lin_aux (i := x) hy
  rw [reachStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hlt])]
  simp [hdm.1, hdm.2]

private def reachInit (n : ℕ) : List Bool :=
  (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n)

private lemma length_reachInit (n : ℕ) : (reachInit n).length = n * n := by
  simp [reachInit]

private lemma getD_reachInit (n : ℕ) {x y : ℕ} (hx : x < n) (hy : y < n) :
    (reachInit n).getD (x * n + y) false = decide (x = y) := by
  have hlt : x * n + y < n * n := by
    calc x * n + y < x * n + n := Nat.add_lt_add_left hy _
      _ = (x + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hx
  have hdm := div_mod_lin_aux (i := x) hy
  rw [reachInit, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hlt])]
  simp [hdm.1, hdm.2]

/-- Bounded-length Boolean reachability closure matrix (`n × n`) after `t` steps on edge-bit
matrix `w`. Entry `(x, y)` is `true` iff there exists a walk of length `≤ t` from `x` to `y`. -/
def reachIter (n : ℕ) (w : List Bool) (t : ℕ) : List Bool :=
  iterUnary (fun q ↦ reachStep n w q.2) (fun _ ↦ reachInit n) () t

lemma length_reachIter (n : ℕ) (w : List Bool) (t : ℕ) :
    (reachIter n w t).length = n * n := by
  cases t with
  | zero => rw [reachIter, iterUnary_zero]; exact length_reachInit n
  | succ t => rw [reachIter, iterUnary_succ]; exact length_reachStep n w _

private lemma walk_exists_len_lt_card {n : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
    (h : F.Reachable u v) : ∃ p : F.Walk u v, p.length ≤ n := by
  obtain ⟨p⟩ := h
  refine ⟨p.toPath.val, ?_⟩
  have hnd : p.toPath.val.support.Nodup := p.toPath.2.support_nodup
  have hlen := hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
  omega

private lemma walk_drop_last_len {V : Type*} {F : SimpleGraph V} {x y : V} (p : F.Walk x y) :
    (x = y ∧ p.length = 0) ∨ ∃ z, ∃ p' : F.Walk x z, F.Adj z y ∧ p.length = p'.length + 1 := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x u y hxu q ih =>
    rcases ih with ⟨rfl, hq0⟩ | ⟨z, p', hzy, hqlen⟩
    · exact Or.inr ⟨x, Walk.nil, hxu, by simp [hq0]⟩
    · exact Or.inr ⟨z, Walk.cons hxu p', hzy, by simp [hqlen]⟩

lemma reachIter_spec (n : ℕ) (w : List Bool)
    (hd : ∀ u < n, w.getD (u * n + u) false = false)
    (hs : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false)
    (t : ℕ) (x y : Fin n) :
    (reachIter n w t).getD (x.1 * n + y.1) false = true ↔
      ∃ p : (bitsToSubgraph n w hd hs).Walk x y, p.length ≤ t := by
  induction t generalizing y with
  | zero =>
    rw [reachIter, iterUnary_zero, getD_reachInit n x.2 y.2, decide_eq_true_eq]
    constructor
    · intro hxy; obtain rfl : x = y := Fin.ext hxy; exact ⟨Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      have hp0 : p.length = 0 := by omega
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp0
  | succ t ih =>
    rw [reachIter, iterUnary_succ, getD_reachStep n w _ x.2 y.2, Bool.or_eq_true]
    change (reachIter n w t).getD (x.1 * n + y.1) false = true ∨
      ((List.range n).any fun z ↦ (reachIter n w t).getD (x.1 * n + z) false &&
        w.getD (z * n + y.1) false) = true ↔ _
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (ht | ⟨z, hz, hrz, hzy⟩)
      · obtain ⟨p, hp⟩ := (ih y).mp ht
        exact ⟨p, hp.trans (Nat.le_succ t)⟩
      · obtain ⟨p, hp⟩ := (ih ⟨z, hz⟩).mp hrz
        have hadj : (bitsToSubgraph n w hd hs).Adj ⟨z, hz⟩ y := hzy
        exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩
    · rintro ⟨p, hp⟩
      rcases walk_drop_last_len p with ⟨rfl, _⟩ | ⟨z, p', hadj, hplen⟩
      · left; exact (ih x).mpr ⟨Walk.nil, Nat.zero_le t⟩
      · right; exact ⟨z.1, z.2, (ih z).mpr ⟨p', by omega⟩, hadj⟩

lemma reachIter_n_iff_reachable (n : ℕ) (w : List Bool)
    (hd : ∀ u < n, w.getD (u * n + u) false = false)
    (hs : ∀ u v : Fin n, w.getD (u.1 * n + v.1) false = w.getD (v.1 * n + u.1) false)
    (x y : Fin n) :
    (reachIter n w n).getD (x.1 * n + y.1) false = true ↔
      (bitsToSubgraph n w hd hs).Reachable x y := by
  rw [reachIter_spec n w hd hs n x y]
  exact ⟨fun ⟨p, _⟩ ↦ ⟨p⟩, fun hr ↦ walk_exists_len_lt_card hr⟩

/-- `reachIter (fn a) (fw a) (ft a)` is computable in polynomial time whenever `fn`, `ft`, and `fw`
are computable in polynomial time. -/
theorem computableInPolyTime_reachIter {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn ft : α → ℕ} {fw : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (ht : ComputableInPolyTime ea unaryUnit ft)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) fw) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ reachIter (fn a) (fw a) (ft a)) := by
  let enc1 := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let enc2 := encodeProdList enc1 unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q : (α × ℕ) × List Bool ↦ fn q.1.1) :=
    (pfst.comp pfst).comp hn
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (α × ℕ) × List Bool ↦ fw q.1.1) := (pfst.comp pfst).comp hw
  have hR1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (α × ℕ) × List Bool ↦ q.2) := psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((α × ℕ) × List Bool) × ℕ ↦ fn r.1.1.1) := pfst.comp hn1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((α × ℕ) × List Bool) × ℕ ↦ fw r.1.1.1) := pfst.comp hw1
  have hR2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((α × ℕ) × List Bool) × ℕ ↦ r.1.2) := pfst.comp hR1
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ reachInit (fn a)) :=
    (pmul hn hn).build_bool_list
      (peq (pdiv psnd (pfst.comp hn)) (pmod psnd (pfst.comp hn)))
  have hex : ComputableInPolyTime enc2 encodeBool
      (fun r : ((α × ℕ) × List Bool) × ℕ ↦
        (List.range (fn r.1.1.1)).any fun z ↦
          r.1.2.getD ((r.2 / fn r.1.1.1) * fn r.1.1.1 + z) false &&
            (fw r.1.1.1).getD (z * fn r.1.1.1 + r.2 % fn r.1.1.1) false) := by
    have hn3 : ComputableInPolyTime (encodeProdList enc2 unaryUnit) unaryUnit
        (fun s ↦ fn s.1.1.1.1) := pfst.comp hn2
    have hR3 : ComputableInPolyTime (encodeProdList enc2 unaryUnit) (id : List Bool → List Bool)
        (fun s ↦ s.1.1.2) := pfst.comp hR2
    have hw3 : ComputableInPolyTime (encodeProdList enc2 unaryUnit) (id : List Bool → List Bool)
        (fun s ↦ fw s.1.1.1.1) := pfst.comp hw2
    have hx3 := pdiv (pfst.comp psnd) hn3
    have hy3 := pmod (pfst.comp psnd) hn3
    exact hn2.exists_lt
      ((pgetD hR3 (padd (pmul hx3 hn3) psnd)).and (pgetD hw3 (padd (pmul psnd hn3) hy3)))
  have hstep : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (α × ℕ) × List Bool ↦ reachStep (fn q.1.1) (fw q.1.1) q.2) :=
    (pmul hn1 hn1).build_bool_list ((pgetD hR2 psnd).or hex)
  rcases hn.exists_output_length_poly with ⟨Bn, hBn⟩
  let S := Bn * Bn
  have hiter_eq : ∀ a t,
      iterUnary (fun q : (α × ℕ) × List Bool ↦ reachStep (fn q.1.1) (fw q.1.1) q.2)
        (fun a ↦ reachInit (fn a)) a t = reachIter (fn a) (fw a) t := by
    intro a t; induction t with
    | zero => rw [iterUnary_zero, reachIter, iterUnary_zero]
    | succ t ih => simp only [reachIter, iterUnary_succ] at ih ⊢; rw [ih]
  refine (ht.iterate_unary hinit hstep S fun a j _ ↦ ?_).of_eq fun a ↦ hiter_eq a (ft a)
  have hlen := hBn a
  simp only [length_unaryUnit] at hlen
  rw [hiter_eq a j, length_reachIter, Polynomial.eval_mul]
  exact Nat.mul_le_mul hlen hlen

/-- Constant-degree `r`-regularity verification on bit-matrix `w` is in polynomial time. -/
theorem computableInPolyTime_degreeCheck_r (r : ℕ) :
    ComputableInPolyTime (encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool))
      encodeBool
      (fun p : FinEdgeColoredGraph × List Bool ↦
        (List.range p.1.1).all fun u ↦ decide
          (((List.range p.1.1).filter fun v ↦ p.2.getD (u * p.1.1 + v) false).length = r)) := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_graphNumVerts
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun s : ((FinEdgeColoredGraph × List Bool) × ℕ) × ℕ ↦ s.1.1.1.1) := pfst.comp hn1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun s : ((FinEdgeColoredGraph × List Bool) × ℕ) × ℕ ↦ s.1.1.2) := pfst.comp (pfst.comp psnd)
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun s : ((FinEdgeColoredGraph × List Bool) × ℕ) × ℕ ↦ s.1.2) := pfst.comp psnd
  have hdeg := hn1.count_lt (pgetD hw2 (padd (pmul hu2 hn2) psnd))
  exact hn0.forall_lt (peq hdeg (pconst r))

lemma idx4_bounds {n idx : ℕ} (h : idx < n * n * n * n) :
    0 < n ∧ idx / (n * n * n) < n ∧ (idx / (n * n)) % n < n ∧
      (idx / n) % n < n ∧ idx % n < n := by
  have hn : 0 < n := by
    by_contra h0; have he0 : n = 0 := by omega
    subst he0; simp at h
  have h1 : idx / (n * n * n) < n := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
    nlinarith
  exact ⟨hn, h1, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩

lemma lin4_mk {n u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hu₂ : u₂ < n)
    (hv₂ : v₂ < n) :
    let idx := ((u₁ * n + v₁) * n + u₂) * n + v₂
    idx < n * n * n * n ∧
    idx / (n * n * n) = u₁ ∧ (idx / (n * n)) % n = v₁ ∧
    (idx / n) % n = u₂ ∧ idx % n = v₂ := by
  have h1 : u₁ * n + v₁ < n * n := by
    calc u₁ * n + v₁ < u₁ * n + n := Nat.add_lt_add_left hv₁ _
      _ = (u₁ + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hu₁
  have h2 : (u₁ * n + v₁) * n + u₂ < n * n * n := by
    calc (u₁ * n + v₁) * n + u₂ < (u₁ * n + v₁) * n + n := Nat.add_lt_add_left hu₂ _
      _ = (u₁ * n + v₁ + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n * n := Nat.mul_le_mul_right n h1
  have h3 : ((u₁ * n + v₁) * n + u₂) * n + v₂ < n * n * n * n := by
    calc ((u₁ * n + v₁) * n + u₂) * n + v₂ < ((u₁ * n + v₁) * n + u₂) * n + n :=
        Nat.add_lt_add_left hv₂ _
      _ = ((u₁ * n + v₁) * n + u₂ + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n * n * n := Nat.mul_le_mul_right n h2
  have dm1 := div_mod_lin_aux (i := (u₁ * n + v₁) * n + u₂) hv₂
  have dm2 := div_mod_lin_aux (i := u₁ * n + v₁) hu₂
  have dm3 := div_mod_lin_aux (i := u₁) hv₁
  refine ⟨h3, ?_, ?_, ?_, dm1.2⟩
  · rw [show n * n * n = (n * n) * n from rfl, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, dm1.1, dm2.1, dm3.1]
  · rw [← Nat.div_div_eq_div_mul, dm1.1, dm2.1, dm3.2]
  · rw [dm1.1, dm2.2]

end Papers.arxiv_2311_09042
