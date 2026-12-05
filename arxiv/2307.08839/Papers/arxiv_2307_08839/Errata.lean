module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08839.NetworkProperties

import Mathlib.Data.Fintype.Pi

/-!
# Source Discrepancy Counterexamples (`arXiv:2307.08839v1`)

Explicit counterexamples documenting five statement-level discrepancies in Cotardo, Matthews,
Ravagnani, and Shapiro, *Multishot Adversarial Network Decoding* (`arXiv:2307.08839v1`):

1. **`cutset_arbitrary_edgeCut_counterexample` (`main.tex:183–190`, Theorem 2.6)**:
   The Singleton Cut-Set Bound requires forward vertex cuts `∂⁺W` rather than arbitrary
   path-blocking edge-cuts `E'`.
2. **`prop_lowA1_universal_counterexample` (`main.tex:335–337`, Proposition 3.1)**:
   States `|C| ≥ |A|^i - 1` universally for every unambiguous code `C` (rather than existentially
   on maximum code size); a singleton code `{x₀}` has cardinality `1 < 3`.
3. **`example_cne_tetracode_counterexample` (`main.tex:466–468`, Example 3.7)**:
   Over `A = Fin 3`, the `[4, 2, 3]_3` ternary tetracode has `9 = 3^2` codewords at pairwise
   Hamming distance `≥ 3`, exceeding the claimed maximum size `|A| = 3`.
4. **`example_contE_repetition_counterexample` (`main.tex:512–519`, Examples 4.1–4.2)**:
   The `i`-fold repetition code over `H_D^i` has cardinality `|A|^i > (|A| - 1)^i`.
5. **`scenarioA2_joint_block_coding_counterexample` (`main.tex:321, 533–535`, Scenario A.2)**:
   Under a joint 2-round block network code `diamondJointCode`, `diamondNet` over `Bool` admits
   an unambiguous 2-word outer code (`2 > (|Bool| - 1)^2 = 1`).
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

private lemma admissible_two_of_three {E A α : Type*} [Finite E] {adv : RestrictedAdversary E}
    {err : E → Option A} (hadm : adv.IsAdmissible err) (hbud : adv.budget = 1)
    {e₀ e₁ e₂ : E} (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂)
    {a₀ a₁ a₂ b₀ b₁ b₂ : α} (h₀ : a₀ ≠ b₀ → (err e₀).isSome)
    (h₁ : a₁ ≠ b₁ → (err e₁).isSome) (h₂ : a₂ ≠ b₂ → (err e₂).isSome) :
    (a₀ = b₀ ∧ a₁ = b₁) ∨ (a₀ = b₀ ∧ a₂ = b₂) ∨ (a₁ = b₁ ∧ a₂ = b₂) := by
  classical
  have hnot2 : ∀ {p q : E}, p ≠ q → (err p).isSome → (err q).isSome → False := by
    intro p q hpq hp hq
    have hsub : (({p, q} : Finset E) : Set E) ⊆ {e | (err e).isSome} := by
      intro r hr; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hr; rcases hr with rfl | rfl <;> assumption
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_pair hpq] at hcard
    have hb := ((RestrictedAdversary.isAdmissible_iff _ _).mp hadm).2; omega
  rcases em (a₀ = b₀) with c0 | c0 <;> rcases em (a₁ = b₁) with c1 | c1 <;>
    rcases em (a₂ = b₂) with c2 | c2
  · exact Or.inl ⟨c0, c1⟩
  · exact Or.inl ⟨c0, c1⟩
  · exact Or.inr (Or.inl ⟨c0, c2⟩)
  · exact False.elim (hnot2 h12 (h₁ c1) (h₂ c2))
  · exact Or.inr (Or.inr ⟨c1, c2⟩)
  · exact False.elim (hnot2 h02 (h₀ c0) (h₂ c2))
  · exact False.elim (hnot2 h01 (h₀ c0) (h₁ c1))
  · exact False.elim (hnot2 h01 (h₀ c0) (h₁ c1))

private lemma admissible_none_of_not_mem {E A : Type*} {adv : RestrictedAdversary E}
    {err : E → Option A} (hadm : adv.IsAdmissible err) {e : E} (he : e ∉ adv.vulnerable) :
    err e = none := by
  by_contra hne
  exact he (((RestrictedAdversary.isAdmissible_iff _ _).mp hadm).1 e
    (Option.isSome_iff_ne_none.mpr hne))

section ArbitraryEdgeCutCounterexample

/-- Source vertex map of the 8-edge counterexample multigraph on `Fin 4`. -/
abbrev cutsetSrc : Fin 8 → Fin 4
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 0
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => 1
  | ⟨6, _⟩ => 2

/-- Target vertex map of the 8-edge counterexample multigraph on `Fin 4`. -/
abbrev cutsetTgt : Fin 8 → Fin 4
  | ⟨0, _⟩ | ⟨1, _⟩ => 1
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨7, _⟩ => 2
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => 3

/-- Directed multigraph on `Fin 4` with `8` edges separating arbitrary path-blocking edge-cuts
from forward vertex cuts. -/
abbrev cutsetCounterexampleGraph : DirectedMultigraph (Fin 4) (Fin 8) where
  src := cutsetSrc
  tgt := cutsetTgt

private lemma cutset_transGen_lt {u v : Fin 4}
    (h : Relation.TransGen (fun x y ↦ ∃ e : Fin 8,
      cutsetCounterexampleGraph.src e = x ∧ cutsetCounterexampleGraph.tgt e = y) u v) :
    u.1 < v.1 := by
  have hlt : ∀ e : Fin 8, (cutsetSrc e).1 < (cutsetTgt e).1 := fun e ↦ by fin_cases e <;> decide
  induction h with
  | single he => rcases he with ⟨e, rfl, rfl⟩; exact hlt e
  | tail _ he ih => rcases he with ⟨e, rfl, rfl⟩; exact ih.trans (hlt e)

/-- `cutsetCounterexampleGraph` is acyclic. -/
theorem cutsetCounterexampleGraph_isAcyclic : cutsetCounterexampleGraph.IsAcyclic := by
  rw [DirectedMultigraph.isAcyclic_iff]; exact fun _ h ↦ lt_irrefl _ (cutset_transGen_lt h)

/-- Adversarial network on `cutsetCounterexampleGraph` with source `0` and terminal `{3}`. -/
abbrev cutsetCounterexampleNet : AdversarialNetwork (Fin 4) (Fin 8) where
  graph := cutsetCounterexampleGraph
  source := 0
  terminals := {3}

/-- Adversary corrupting up to `1` edge from `{0, 1, 2}`. -/
abbrev cutsetCounterexampleAdv : RestrictedAdversary (Fin 8) where
  vulnerable := {0, 1, 2}
  budget := 1

/-- Path-blocking edge-cut `{0, 1, 6}` that is not a forward vertex cut `∂⁺W`. -/
def cutsetCounterexampleEdgeCut : Finset (Fin 8) := {0, 1, 6}

private abbrev cutsetMid2Fn (u₀ u₂ a₃ : Fin 5) : Fin 5 :=
  if a₃ = 0 then (if u₂ = 4 then 0 else u₂)
  else if a₃ = 1 then (if u₀ = 3 then 1 else 4)
  else (if u₀ = 0 then 2 else 4)

private def cutsetCode : cutsetCounterexampleNet.NetworkCode (Fin 5) :=
  fun v hvS hvT uIn eOut ↦ match v with
    | ⟨0, _⟩ => False.elim (hvS rfl)
    | ⟨1, _⟩ => if eOut.1 = 5 then
        uIn ⟨1, (cutsetCounterexampleGraph.mem_inEdges 1 1).mpr rfl⟩
      else uIn ⟨0, (cutsetCounterexampleGraph.mem_inEdges 1 0).mpr rfl⟩
    | ⟨2, _⟩ => cutsetMid2Fn
        (uIn ⟨7, (cutsetCounterexampleGraph.mem_inEdges 2 7).mpr rfl⟩)
        (uIn ⟨2, (cutsetCounterexampleGraph.mem_inEdges 2 2).mpr rfl⟩)
        (uIn ⟨3, (cutsetCounterexampleGraph.mem_inEdges 2 3).mpr rfl⟩)
    | ⟨3, _⟩ => False.elim (hvT (Finset.mem_singleton_self _))

private abbrev mkCutsetWord (a₀ a₁ a₂ a₃ : Fin 5) :
    cutsetCounterexampleGraph.outEdges 0 → Fin 5 :=
  fun e ↦ if e.1 = 0 then a₀ else if e.1 = 1 then a₁ else if e.1 = 2 then a₂ else a₃

private abbrev cutsetWord (idx : Fin 6) : cutsetCounterexampleGraph.outEdges 0 → Fin 5 :=
  match idx with
  | ⟨0, _⟩ => mkCutsetWord 0 0 0 0 | ⟨1, _⟩ => mkCutsetWord 1 1 1 0
  | ⟨2, _⟩ => mkCutsetWord 2 2 2 0 | ⟨3, _⟩ => mkCutsetWord 3 3 3 0
  | ⟨4, _⟩ => mkCutsetWord 0 0 0 1 | ⟨5, _⟩ => mkCutsetWord 3 3 0 2

private lemma cutsetWord_injective : Function.Injective cutsetWord := by
  intro i j h; have h0 := congrFun h ⟨0, by decide⟩; have h3 := congrFun h ⟨3, by decide⟩
  fin_cases i <;> fin_cases j <;> simp [cutsetWord, mkCutsetWord] at h0 h3 ⊢

private abbrev cutsetOutputSpec (idx : Fin 6) (y4 y5 y6 : Fin 5) : Prop :=
  ∃ u₂ : Fin 5, let x := cutsetWord idx
    ((y4 = x ⟨0, by decide⟩ ∧ y5 = x ⟨1, by decide⟩) ∨
      (y4 = x ⟨0, by decide⟩ ∧ u₂ = x ⟨2, by decide⟩) ∨
      (y5 = x ⟨1, by decide⟩ ∧ u₂ = x ⟨2, by decide⟩)) ∧
    y6 = cutsetMid2Fn y4 u₂ (x ⟨3, by decide⟩)

private lemma cutset_eval_terminal (idx : Fin 6)
    (y : cutsetCounterexampleGraph.inEdges 3 → Fin 5)
    (hy : y ∈ cutsetCounterexampleNet.transferChannel cutsetCounterexampleAdv (Fin 5)
      cutsetCounterexampleGraph_isAcyclic cutsetCode
      (cutsetCounterexampleGraph.outEdges 0) (cutsetCounterexampleGraph.inEdges 3)
      (cutsetWord idx)) :
    cutsetOutputSpec idx (y ⟨4, by decide⟩) (y ⟨5, by decide⟩) (y ⟨6, by decide⟩) := by
  classical
  rw [AdversarialNetwork.mem_transferChannel_iff] at hy; rcases hy with ⟨err, hadm, rfl⟩
  let N := cutsetCounterexampleNet; let hacyc := cutsetCounterexampleGraph_isAcyclic
  let x := cutsetWord idx
  let eval := N.evalEdgeOut (Fin 5) hacyc cutsetCode (N.graph.outEdges 0) x err
  have he3 : eval 3 = x ⟨3, by decide⟩ := by
    dsimp only [eval]; rw [N.evalEdgeOut_none (Fin 5) hacyc cutsetCode _ x err
      (admissible_none_of_not_mem hadm (by decide)),
      N.evalEdgeIn_mem (Fin 5) hacyc cutsetCode _ x err (by decide)]
  have hmid : ∀ (e : Fin 8) (he : e ∉ N.graph.outEdges 0) (hs : N.graph.src e ≠ N.source)
      (ht : N.graph.src e ∉ N.terminals), e ∉ cutsetCounterexampleAdv.vulnerable →
      eval e = cutsetCode (N.graph.src e) hs ht (fun e' ↦ eval e'.1)
        ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩ := by
    intro e he hs ht hv; dsimp only [eval]
    rw [N.evalEdgeOut_none (Fin 5) hacyc cutsetCode _ x err (admissible_none_of_not_mem hadm hv),
      N.evalEdgeIn_intermediate (Fin 5) hacyc cutsetCode _ x err he hs ht]
  have h4 : eval 4 = eval 0 := hmid 4 (by decide) (by decide) (by decide) (by decide)
  have h5 : eval 5 = eval 1 := hmid 5 (by decide) (by decide) (by decide) (by decide)
  have h7 : eval 7 = eval 0 := hmid 7 (by decide) (by decide) (by decide) (by decide)
  have h6 : eval 6 = cutsetMid2Fn (eval 4) (eval 2) (x ⟨3, by decide⟩) := by
    rw [hmid 6 (by decide) (by decide) (by decide) (by decide), h4]
    exact congrArg₂ (fun a b ↦ cutsetMid2Fn a (eval 2) b) h7 he3
  refine ⟨eval 2, ?_, h6⟩
  change (eval 4 = x ⟨0, by decide⟩ ∧ eval 5 = x ⟨1, by decide⟩) ∨
    (eval 4 = x ⟨0, by decide⟩ ∧ eval 2 = x ⟨2, by decide⟩) ∨
    (eval 5 = x ⟨1, by decide⟩ ∧ eval 2 = x ⟨2, by decide⟩)
  rw [h4, h5]
  have hdiff : ∀ (e : Fin 8) (he : e ∈ cutsetCounterexampleGraph.outEdges 0),
      eval e ≠ x ⟨e, he⟩ → (err e).isSome := by
    intro e he hne; dsimp only [eval] at hne
    cases h : err e with
    | none => exfalso; apply hne; rw [N.evalEdgeOut_none (Fin 5) hacyc cutsetCode _ x err h,
        N.evalEdgeIn_mem (Fin 5) hacyc cutsetCode _ x err he]
    | some _ => simp
  exact admissible_two_of_three hadm rfl (by decide) (by decide) (by decide)
    (hdiff 0 (by decide)) (hdiff 1 (by decide)) (hdiff 2 (by decide))

/-- Counterexample to the Singleton Cut-Set Bound over arbitrary path-blocking edge-cuts:
`cutsetCounterexampleEdgeCut = {0, 1, 6}` blocks every directed path from `0` to `3` and has
cut-set bound `5^1 = 5`, yet `cutsetCounterexampleNet` admits an unambiguous code of cardinality
`6`. -/
theorem cutset_arbitrary_edgeCut_counterexample :
    ¬ cutsetCounterexampleGraph.ReachesAvoiding
        (cutsetCounterexampleEdgeCut : Set (Fin 8)) 0 3 ∧
      Fintype.card (Fin 5) ^
          (((cutsetCounterexampleEdgeCut \ cutsetCounterexampleAdv.vulnerable).card) +
            (((cutsetCounterexampleEdgeCut ∩ cutsetCounterexampleAdv.vulnerable).card) -
              2 * cutsetCounterexampleAdv.budget)) <
        cutsetCounterexampleNet.maxCodeCard cutsetCounterexampleAdv (Fin 5)
          cutsetCounterexampleGraph_isAcyclic := by
  refine ⟨?_, ?_⟩
  · intro hreach
    have hstay : ∀ {v : Fin 4}, cutsetCounterexampleGraph.ReachesAvoiding
        (cutsetCounterexampleEdgeCut : Set (Fin 8)) 0 v → v ∈ ({0, 2} : Finset (Fin 4)) := by
      intro v hv; rw [DirectedMultigraph.reachesAvoiding_def] at hv
      induction hv with
      | refl => decide
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e, he, hsx, hty⟩; rw [← hty]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ih
        rcases ih with rfl | rfl <;> (fin_cases e <;> revert he hsx <;> decide)
    exact absurd (hstay hreach) (by decide)
  · have hexp : ((cutsetCounterexampleEdgeCut \ cutsetCounterexampleAdv.vulnerable).card) +
        (((cutsetCounterexampleEdgeCut ∩ cutsetCounterexampleAdv.vulnerable).card) -
          2 * cutsetCounterexampleAdv.budget) = 1 := by decide
    rw [hexp, Fintype.card_fin]
    let C : Finset (cutsetCounterexampleGraph.outEdges 0 → Fin 5) := Finset.univ.image cutsetWord
    have hcard : C.card = 6 := by
      rw [Finset.card_image_of_injective _ cutsetWord_injective, Finset.card_univ, Fintype.card_fin]
    have hdisj_spec : ∀ i j : Fin 6, i ≠ j → ∀ y4 y5 y6 : Fin 5,
        cutsetOutputSpec i y4 y5 y6 → cutsetOutputSpec j y4 y5 y6 → False := by decide
    have hunamb : cutsetCounterexampleNet.IsUnambiguousCode cutsetCounterexampleAdv (Fin 5)
        cutsetCounterexampleGraph_isAcyclic cutsetCode (C : Set _) := by
      rw [AdversarialNetwork.isUnambiguousCode_iff]; intro T hT
      have hTeq : T = 3 := Finset.mem_singleton.mp hT; subst hTeq
      rw [AdversarialChannel.isUnambiguous_iff]; intro x hx y hy hxy
      rw [Set.disjoint_left]; intro z hzx hzy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, C] at hx hy
      rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
      exact hdisj_spec i j (fun hij ↦ hxy (congrArg cutsetWord hij))
        (z ⟨4, by decide⟩) (z ⟨5, by decide⟩) (z ⟨6, by decide⟩)
        (cutset_eval_terminal i z hzx) (cutset_eval_terminal j z hzy)
    have hle := cutsetCounterexampleNet.card_le_maxCodeCard cutsetCounterexampleAdv (Fin 5)
      cutsetCounterexampleGraph_isAcyclic cutsetCode ⟨cutsetWord 0, Finset.mem_image_of_mem _
        (Finset.mem_univ _)⟩ hunamb
    rw [hcard] at hle; omega

end ArbitraryEdgeCutCounterexample

section PropositionLowA1Counterexample

/-- Counterexample to the literal universal reading of Proposition 3.1: a singleton 2-shot code
`C = {x₀}` over `Fin 2 → Bool` is unambiguous for `diamondNet` of cardinality
`1 < |Bool|^2 - 1 = 3`, confirming that `|A|^i - 1` is an existential lower bound on maximum
code size rather than a universal lower bound on every unambiguous code. -/
theorem prop_lowA1_universal_counterexample :
    ¬ (∀ (F : diamondNet.NetworkCode (Fin 2 → Bool))
        (C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool))),
        C.Nonempty →
        diamondNet.IsUnambiguousCode diamondAdv (Fin 2 → Bool)
          (twoLevelGraph_isAcyclic _ _) F (C : Set _) →
        Fintype.card Bool ^ 2 - 1 ≤ C.card) := by
  intro hall
  let F₀ : diamondNet.NetworkCode (Fin 2 → Bool) := fun _ _ _ _ _ _ ↦ false
  let x₀ : diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool) := fun _ _ ↦ false
  have hunamb : diamondNet.IsUnambiguousCode diamondAdv (Fin 2 → Bool)
      (twoLevelGraph_isAcyclic _ _) F₀ ({x₀} : Finset _) := by
    rw [AdversarialNetwork.isUnambiguousCode_iff]; intro _ _; simp
  have hle := hall F₀ {x₀} (Finset.singleton_nonempty x₀) hunamb; simp at hle

end PropositionLowA1Counterexample

section TetracodeAndRepetitionCounterexamples

private def tetracodeWord (p : Fin 3 × Fin 3) : Fin 4 → Fin 3 :=
  ![p.1, p.2, p.1 + p.2, p.1 + 2 * p.2]

private lemma tetracodeWord_injective : Function.Injective tetracodeWord :=
  fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)

/-- Counterexample to the cardinality claim in Example 3.7: over `A = Fin 3`, the `[4, 2, 3]_3`
ternary tetracode has `9 = 3^2` codewords at pairwise Hamming distance `≥ 3`, exceeding the claimed
maximum size `|A| = 3`. -/
theorem example_cne_tetracode_counterexample :
    3 ^ 2 ≤ (AdversarialChannel.hammingBall (Fin 4) (Fin 3) 1).maxCodeCard := by
  let C : Finset (Fin 4 → Fin 3) := Finset.univ.image tetracodeWord
  have hcard : C.card = 3 ^ 2 := by
    rw [Finset.card_image_of_injective _ tetracodeWord_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]; norm_num
  have hdist : ∀ p q : Fin 3 × Fin 3, p ≠ q →
      3 ≤ hammingDist (tetracodeWord p) (tetracodeWord q) := by decide
  have hunamb : (AdversarialChannel.hammingBall (Fin 4) (Fin 3) 1).IsUnambiguous
      (C : Set (Fin 4 → Fin 3)) := by
    rw [AdversarialChannel.isUnambiguous_hammingBall_iff]; intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, C] at hx hy
    rcases hx with ⟨p, rfl⟩; rcases hy with ⟨q, rfl⟩
    exact hdist p q (fun hpq ↦ hxy (congrArg tetracodeWord hpq))
  exact hcard ▸ AdversarialChannel.card_le_maxCodeCard hunamb

private def repetitionBlock {A : Type*} (i : ℕ) (w : Fin i → A) : Fin i → Fin 3 → A :=
  fun r _ ↦ w r

private lemma repetitionBlock_injective {A : Type*} (i : ℕ) :
    Function.Injective (repetitionBlock (A := A) i) := by
  intro w₁ w₂ h; ext r; exact congrFun (congrFun h r) 0

/-- Counterexample to the upper bound `|C| ≤ (|A| - 1)^i` in Example 4.2: the `i`-fold repetition
code `w ↦ (r, j) ↦ w r` over `H_D^i` has cardinality `|A|^i` and is unambiguous because distinct
words differ on all `3` coordinates of at least one block `r : Fin i`. -/
theorem example_contE_repetition_counterexample (A : Type*) [Fintype A] [DecidableEq A] (i : ℕ) :
    Fintype.card A ^ i ≤ ((AdversarialChannel.hammingBall (Fin 3) A 1).pow i).maxCodeCard := by
  let C : Finset (Fin i → Fin 3 → A) := Finset.univ.image (repetitionBlock i)
  have hcard : C.card = Fintype.card A ^ i := by
    rw [Finset.card_image_of_injective _ (repetitionBlock_injective i), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hunamb : ((AdversarialChannel.hammingBall (Fin 3) A 1).pow i).IsUnambiguous (C : Set _) := by
    rw [AdversarialChannel.isUnambiguous_iff]; intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, C] at hx hy
    rcases hx with ⟨w₁, rfl⟩; rcases hy with ⟨w₂, rfl⟩
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg (repetitionBlock i) h))
    have hdist : 3 ≤ hammingDist (repetitionBlock i w₁ r) (repetitionBlock i w₂ r) := by
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦
          repetitionBlock i w₁ r j ≠ repetitionBlock i w₂ r j) = Finset.univ := by
        ext j; simp [repetitionBlock, hr]
      simp [hammingDist, hfilt]
    have hdisj := (AdversarialChannel.disjoint_hammingBall_iff 1
      (repetitionBlock i w₁ r) (repetitionBlock i w₂ r)).mpr (by omega)
    rw [Set.disjoint_left] at hdisj ⊢; intro z hz₁ hz₂
    rw [AdversarialChannel.mem_pow_apply] at hz₁ hz₂; exact hdisj (hz₁ r) (hz₂ r)
  exact hcard ▸ AdversarialChannel.card_le_maxCodeCard hunamb

end TetracodeAndRepetitionCounterexamples

section ScenarioA2JointBlockCodingCounterexample

/-- A family of `i` round-by-round edge error maps `err : Fin i → E → Option A` is **admissible
per round** for `adv` if in each round `r : Fin i` the adversary corrupts at most `adv.budget`
edges within `adv.vulnerable`. -/
def IsAdmissiblePerRound {E A : Type*} (adv : RestrictedAdversary E)
    {i : ℕ} (err : Fin i → E → Option A) : Prop :=
  ∀ r : Fin i, adv.IsAdmissible (err r)

/-- Block symbol in `Fin i → A` entering edge `e` under a joint `i`-round network code
`F : N.NetworkCode (Fin i → A)` and round-by-round adversary errors `err : Fin i → E → Option A`. -/
noncomputable def evalBlockEdgeIn {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A] (hacyc : N.graph.IsAcyclic) {i : ℕ}
    (F : N.NetworkCode (Fin i → A)) (U : Finset E) (x : U → (Fin i → A))
    (err : Fin i → E → Option A) (e : E) : Fin i → A :=
  hacyc.edgeStep_wf.fix (fun e rec ↦
    if he : e ∈ U then x ⟨e, he⟩
    else
      let v := N.graph.src e
      if hv : v ≠ N.source ∧ v ∉ N.terminals then
        F v hv.1 hv.2 (fun e' ↦
          let ht : N.graph.tgt e'.1 = N.graph.src e := (N.graph.mem_inEdges v e'.1).mp e'.2
          fun r ↦ match err r e'.1 with | some a => a | none => rec e'.1 ht r)
          ⟨e, (N.graph.mem_outEdges v e).mpr rfl⟩
      else fun _ ↦ Classical.arbitrary A) e

/-- Block symbol in `Fin i → A` exiting edge `e` after applying round-by-round adversarial errors
`err : Fin i → E → Option A`. -/
noncomputable def evalBlockEdgeOut {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A] (hacyc : N.graph.IsAcyclic) {i : ℕ}
    (F : N.NetworkCode (Fin i → A)) (U : Finset E) (x : U → (Fin i → A))
    (err : Fin i → E → Option A) (e : E) : Fin i → A :=
  fun r ↦ match err r e with | some a => a | none => evalBlockEdgeIn N A hacyc F U x err e r

private lemma evalBlockEdgeIn_mem {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A] (hacyc : N.graph.IsAcyclic) {i : ℕ}
    (F : N.NetworkCode (Fin i → A)) (U : Finset E) (x : U → (Fin i → A))
    (err : Fin i → E → Option A) {e : E} (he : e ∈ U) :
    evalBlockEdgeIn N A hacyc F U x err e = x ⟨e, he⟩ := by
  rw [evalBlockEdgeIn, WellFounded.fix_eq]; simp only [he, ↓reduceDIte]

private lemma evalBlockEdgeIn_intermediate {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : N.NetworkCode (Fin i → A))
    (U : Finset E) (x : U → (Fin i → A)) (err : Fin i → E → Option A) {e : E}
    (he : e ∉ U) (hsrc : N.graph.src e ≠ N.source) (hterm : N.graph.src e ∉ N.terminals) :
    evalBlockEdgeIn N A hacyc F U x err e =
      F (N.graph.src e) hsrc hterm (fun e' ↦ evalBlockEdgeOut N A hacyc F U x err e'.1)
        ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩ := by
  rw [evalBlockEdgeIn, WellFounded.fix_eq]; simp only [he, ↓reduceDIte]
  split_ifs with hv; · rfl
  · exact False.elim (hv ⟨hsrc, hterm⟩)

/-- Transfer channel `(U → Fin i → A) ⇢ (U' → Fin i → A)` induced by a joint `i`-round network
code `F : N.NetworkCode (Fin i → A)` against per-round admissible adversaries. -/
noncomputable def blockTransferChannel {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : N.NetworkCode (Fin i → A)) (U U' : Finset E) :
    AdversarialChannel (U → (Fin i → A)) (U' → (Fin i → A)) :=
  fun x ↦ {y | ∃ err : Fin i → E → Option A, IsAdmissiblePerRound adv err ∧
    y = fun e' : U' ↦ evalBlockEdgeOut N A hacyc F U x err e'.1}

/-- An `i`-round outer code `C ⊆ (outEdges S → Fin i → A)` is unambiguous under joint `i`-round
intermediate node coding against per-round admissible adversaries if every terminal receives
pairwise disjoint output sets from distinct codewords. -/
def IsUnambiguousBlockCode {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) {i : ℕ} (F : N.NetworkCode (Fin i → A))
    (C : Set (N.graph.outEdges N.source → (Fin i → A))) : Prop :=
  ∀ T ∈ N.terminals,
    (blockTransferChannel N adv A hacyc F (N.graph.outEdges N.source)
      (N.graph.inEdges T)).IsUnambiguous C

private def dEdge1Out : diamondNet.graph.outEdges diamondNet.source := ⟨.first 0 0, by simp⟩
private def dEdge2Out : diamondNet.graph.outEdges diamondNet.source := ⟨.first 1 0, by simp⟩
private def dEdge3Out : diamondNet.graph.outEdges diamondNet.source := ⟨.first 1 1, by simp⟩
private def dEdge4InT : diamondNet.graph.inEdges .terminal := ⟨.second 0 0, by simp⟩
private def dEdge5InT : diamondNet.graph.inEdges .terminal := ⟨.second 1 0, by simp⟩

private def mid2Combine (u₀ u₁ : Fin 2 → Bool) : Fin 2 → Bool :=
  if (u₀ = ![false, false] ∧ u₁ ≠ ![true, true]) ∨
      (u₁ = ![false, false] ∧ u₀ ≠ ![true, true]) then ![false, false]
  else if (u₀ = ![true, true] ∧ u₁ ≠ ![false, false]) ∨
      (u₁ = ![true, true] ∧ u₀ ≠ ![false, false]) then ![true, true]
  else ![false, true]

private def diamondJointCode : diamondNet.NetworkCode (Fin 2 → Bool) :=
  fun v hvS hvT uIn _ ↦ match v with
    | .source => False.elim (hvS rfl)
    | .terminal => False.elim (hvT (Finset.mem_singleton_self _))
    | .mid ⟨0, _⟩ => uIn ⟨.first 0 0, by simp⟩
    | .mid ⟨1, _⟩ => mid2Combine (uIn ⟨.first 1 0, by simp⟩) (uIn ⟨.first 1 1, by simp⟩)

private def diamondBlockWord (b : Bool) :
    diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool) := fun _ ↦ ![b, b]

private lemma diamondJointCode_eval
    (x : diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool))
    (y : diamondNet.graph.inEdges .terminal → (Fin 2 → Bool))
    (hy : y ∈ blockTransferChannel diamondNet diamondAdv Bool (twoLevelGraph_isAcyclic _ _)
      diamondJointCode (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) x) :
    ∃ u₀ u₁ u₂ : Fin 2 → Bool,
      (∀ r : Fin 2,
        (u₀ r = x dEdge1Out r ∧ u₁ r = x dEdge2Out r) ∨
        (u₀ r = x dEdge1Out r ∧ u₂ r = x dEdge3Out r) ∨
        (u₁ r = x dEdge2Out r ∧ u₂ r = x dEdge3Out r)) ∧
      y dEdge4InT = u₀ ∧ y dEdge5InT = mid2Combine u₁ u₂ := by
  classical
  rcases hy with ⟨err, hadm, rfl⟩
  let hacyc := twoLevelGraph_isAcyclic (twoBranch 1 2) (twoBranch 1 1)
  let U := diamondNet.graph.outEdges diamondNet.source
  let eval := evalBlockEdgeOut diamondNet Bool hacyc diamondJointCode U x err
  refine ⟨eval (.first 0 0), eval (.first 1 0), eval (.first 1 1), fun r ↦ ?_, ?_, ?_⟩
  · have hdiff : ∀ (e : TwoLevelEdge (twoBranch 1 2) (twoBranch 1 1))
        (he : e ∈ diamondNet.graph.outEdges diamondNet.source),
        eval e r ≠ x ⟨e, he⟩ r → (err r e).isSome := by
      intro e he hne; dsimp only [eval, evalBlockEdgeOut] at hne
      cases h : err r e with
      | none => rw [h, evalBlockEdgeIn_mem diamondNet Bool hacyc diamondJointCode U x err he] at hne
                exact False.elim (hne rfl)
      | some _ => simp
    exact admissible_two_of_three (hadm r) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
      (fun h ↦ by cases h) (hdiff (.first 0 0) dEdge1Out.2)
      (hdiff (.first 1 0) dEdge2Out.2) (hdiff (.first 1 1) dEdge3Out.2)
  · ext r; dsimp only [dEdge4InT, evalBlockEdgeOut]
    rw [admissible_none_of_not_mem (hadm r) (by simp),
      evalBlockEdgeIn_intermediate diamondNet Bool hacyc diamondJointCode U x err
        (by simp [U]) (by simp) (by simp)]; rfl
  · ext r; dsimp only [dEdge5InT, evalBlockEdgeOut]
    rw [admissible_none_of_not_mem (hadm r) (by simp),
      evalBlockEdgeIn_intermediate diamondNet Bool hacyc diamondJointCode U x err
        (by simp [U]) (by simp) (by simp)]; rfl

private lemma mid2Combine_diag_branch (b a0 a1 b0 b1 c0 c1 : Bool)
    (h0 : (a0 = b ∧ b0 = b) ∨ (a0 = b ∧ c0 = b) ∨ (b0 = b ∧ c0 = b))
    (h1 : (a1 = b ∧ b1 = b) ∨ (a1 = b ∧ c1 = b) ∨ (b1 = b ∧ c1 = b)) :
    mid2Combine ![b0, b1] ![c0, c1] = ![b, b] ∨
      (mid2Combine ![b0, b1] ![c0, c1] = ![false, true] ∧ ![a0, a1] = ![b, b]) := by
  cases b <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;>
    simp_all [mid2Combine]

private lemma diamondJointCode_diag_branch (b : Bool)
    (w : diamondNet.graph.inEdges .terminal → (Fin 2 → Bool))
    (hw : w ∈ blockTransferChannel diamondNet diamondAdv Bool (twoLevelGraph_isAcyclic _ _)
      diamondJointCode (diamondNet.graph.outEdges diamondNet.source)
      (diamondNet.graph.inEdges .terminal) (diamondBlockWord b)) :
    w dEdge5InT = ![b, b] ∨ (w dEdge5InT = ![false, true] ∧ w dEdge4InT = ![b, b]) := by
  obtain ⟨u₀, u₁, u₂, hu, hw4, hw5⟩ := diamondJointCode_eval (diamondBlockWord b) w hw
  have eq0 : u₀ = ![u₀ 0, u₀ 1] := by ext r; fin_cases r <;> rfl
  have eq1 : u₁ = ![u₁ 0, u₁ 1] := by ext r; fin_cases r <;> rfl
  have eq2 : u₂ = ![u₂ 0, u₂ 1] := by ext r; fin_cases r <;> rfl
  rw [hw4, hw5, eq0, eq1, eq2]; exact mid2Combine_diag_branch b _ _ _ _ _ _ (hu 0) (hu 1)

/-- Counterexample showing that the Scenario A.2 upper bound `(|A| - 1)^i` depends on
restricting intermediate nodes to round-by-round operations: under a joint 2-round network code
`diamondJointCode`, `diamondNet` over `Bool` admits an unambiguous code of cardinality
`2 > (|Bool| - 1)^2 = 1` against an adversary corrupting up to `1` vulnerable edge per round. -/
theorem scenarioA2_joint_block_coding_counterexample :
    ∃ (F : diamondNet.NetworkCode (Fin 2 → Bool))
      (C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool))),
      (Fintype.card Bool - 1) ^ 2 < C.card ∧
        IsUnambiguousBlockCode diamondNet diamondAdv Bool (twoLevelGraph_isAcyclic _ _) F
          (C : Set _) := by
  let C : Finset (diamondNet.graph.outEdges diamondNet.source → (Fin 2 → Bool)) :=
    {diamondBlockWord false, diamondBlockWord true}
  have hne : diamondBlockWord false ≠ diamondBlockWord true := fun h ↦ by
    have := congrFun (congrFun h dEdge1Out) 0; simp [diamondBlockWord] at this
  refine ⟨diamondJointCode, C, by simp [C, Finset.card_pair hne], ?_⟩
  rw [IsUnambiguousBlockCode]; intro T hT
  have hTeq : T = .terminal := Finset.mem_singleton.mp hT; subst hTeq
  rw [AdversarialChannel.isUnambiguous_iff]; intro x hx y hy hxy
  rw [Set.disjoint_left]; intro z hzx hzy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, C] at hx hy
  have h01 : ∀ z',
      z' ∈ blockTransferChannel diamondNet diamondAdv Bool (twoLevelGraph_isAcyclic _ _)
        diamondJointCode (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) (diamondBlockWord false) →
      z' ∈ blockTransferChannel diamondNet diamondAdv Bool (twoLevelGraph_isAcyclic _ _)
        diamondJointCode (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) (diamondBlockWord true) → False := by
    intro z' hz₀ hz₁
    rcases diamondJointCode_diag_branch false z' hz₀ with h5 | ⟨h5, h4⟩ <;>
      rcases diamondJointCode_diag_branch true z' hz₁ with h5' | ⟨h5', h4'⟩
    · have := congrFun (h5.symm.trans h5') 0; simp at this
    · have := congrFun (h5.symm.trans h5') 1; simp at this
    · have := congrFun (h5.symm.trans h5') 0; simp at this
    · have := congrFun (h4.symm.trans h4') 0; simp at this
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact h01 z hzx hzy
  · exact h01 z hzy hzx
  · exact (hxy rfl).elim

end ScenarioA2JointBlockCodingCounterexample

end Papers.arxiv_2307_08839
