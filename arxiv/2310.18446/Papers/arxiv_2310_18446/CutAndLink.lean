module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.CutAffectedExpectation
public import Papers.arxiv_2310_18446.CutPartition

/-!
# Linear Expected Time Complexity of Cut (`thm:cut`) and Link (`alg:link`)

Formalization of Theorem 3 and Procedure Link in Section
3.2 and Appendix B.1–B.2 of `arXiv:2310.18446v1` under standard Lean axioms:

1. **Theorem 3 (`\label{thm:cut}`, `appendix.tex:221-224`)**: expected total affected work
   `cutTotalAffectedWork` (removed cross rows/columns `ρ, τ` plus affected nodes across the four
   pieces `C₁₁, C₁₂, C₂₁, C₂₂`) is bounded by `12 * (2 * p + 1) / (p * (1 - p)) * |V| = O(|V|)`.
2. **Procedure Link (`\label{alg:link}`, `appendix.tex:328-347`)**: spanning-tree reconstruction
   `linkTree T₁ T₂ u v`, verification of `IsTree`, valid `EulerTourRepresentation`, edge-side
   recovery `edgeSide_linkTree_{inl,inr}`, and expected `O(|V₁| + |V₂|)` affected-node bound
   `link_expected_complexity_linear`.

## Main declarations

- `Papers.arxiv_2310_18446.cutTotalAffectedWork`
- `Papers.arxiv_2310_18446.cut_expected_complexity_linear`
- `Papers.arxiv_2310_18446.linkTree`, `Papers.arxiv_2310_18446.isTree_linkTree`,
  `Papers.arxiv_2310_18446.nonempty_eulerTourRepresentation_linkTree`,
  `Papers.arxiv_2310_18446.edgeSide_linkTree_inl`,
  `Papers.arxiv_2310_18446.edgeSide_linkTree_inr`,
  `Papers.arxiv_2310_18446.link_expected_complexity_linear`

## Source correspondence

- `body.tex`,
  `appendix.tex`.

## Formalization Notes

See `README.md#formalization-notes` and `diagCut_paper_bound_counterexample` (in
`CutAffectedExpectation.lean`) for the `p` vs. `1 - p` swap in `appendix.tex:261, 295, 311`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section CutAndLinkComplexity

private lemma embed_side_elim_injective {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ ≃ EulerTourArc (T.induce (T.edgeSide u v : Set V)))
    (e₂ : Fin n₂ ≃ EulerTourArc (T.induce (T.edgeSide v u : Set V))) :
    Function.Injective (Sum.elim (fun i ↦ embedSideArc T _ (e₁ i))
      (fun j ↦ embedSideArc T _ (e₂ j))) := by
  refine ((embedSideArc_injective T _).comp e₁.injective).sumElim
    ((embedSideArc_injective T _).comp e₂.injective) fun i j heq ↦ ?_
  have hv : (e₁ i).1.1.1 = (e₂ j).1.1.1 := by
    have h1 := congrArg (fun a : EulerTourArc T ↦ a.1.1) heq
    simpa only [Function.comp_apply, embedSideArc_apply_val] using h1
  exact Set.disjoint_left.mp (disjoint_edgeSide_of_isTree hT huv) (e₁ i).1.1.2 (hv ▸ (e₂ j).1.1.2)

/-- Total cut-affected work across removed cross rows/columns `ρ, τ` and the 4 pieces
`C₁₁, C₁₂, C₂₁, C₂₂` (`appendix.tex:221-224`). -/
def cutTotalAffectedWork {V : Type*} [Fintype V] {T : SimpleGraph V} {u v : V} (huv : T.Adj u v)
    [Fintype (EulerTourArc T)] {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ ≃ EulerTourArc (T.induce (T.edgeSide u v : Set V)))
    (e₂ : Fin n₂ ≃ EulerTourArc (T.induce (T.edgeSide v u : Set V)))
    (ω : EulerTourArc T → ℕ) : ℕ :=
  removedCutNodes ω huv +
    diagCutAffected n₁ (fun i ↦ ω (embedSideArc T _ (e₁ i))) +
    diagCutAffected n₂ (fun j ↦ ω (embedSideArc T _ (e₂ j))) +
    2 * offDiagCutAffected n₁ n₂
      (fun i ↦ ω (embedSideArc T _ (e₁ i))) (fun j ↦ ω (embedSideArc T _ (e₂ j)))

/-- Theorem 3 (`\label{thm:cut}`, `appendix.tex:221-224`): expected total affected work of `Cut`
under `canonicalSkipMeasure (EulerTourArc T) p` is bounded by `12*(2*p + 1)/(p*(1 - p)) * |V|`
(`= O(|V|)`). -/
theorem cut_expected_complexity_linear {V : Type*} [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) [Fintype (EulerTourArc T)] {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ ≃ EulerTourArc (T.induce (T.edgeSide u v : Set V)))
    (e₂ : Fin n₂ ≃ EulerTourArc (T.induce (T.edgeSide v u : Set V)))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω : EulerTourArc T → ℕ, (cutTotalAffectedWork huv e₁ e₂ ω : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc T) p ≤
      12 * (2 * p + 1) / (p * (1 - p)) * (Fintype.card V : ℝ) := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  let f₁ : Fin n₁ → EulerTourArc T := fun i ↦ embedSideArc T _ (e₁ i)
  let f₂ : Fin n₂ → EulerTourArc T := fun j ↦ embedSideArc T _ (e₂ j)
  let f₁₂ : Fin n₁ ⊕ Fin n₂ → EulerTourArc T := Sum.elim f₁ f₂
  have hf₁ : Function.Injective f₁ := (embedSideArc_injective T _).comp e₁.injective
  have hf₂ : Function.Injective f₂ := (embedSideArc_injective T _).comp e₂.injective
  have hf₁₂ : Function.Injective f₁₂ := embed_side_elim_injective hT huv e₁ e₂
  let g₀ : (EulerTourArc T → ℕ) → ℝ := fun ω ↦ (removedCutNodes ω huv : ℝ)
  let g₁ : (EulerTourArc T → ℕ) → ℝ := fun ω ↦ (diagCutAffected n₁ (ω ∘ f₁) : ℝ)
  let g₂ : (EulerTourArc T → ℕ) → ℝ := fun ω ↦ (diagCutAffected n₂ (ω ∘ f₂) : ℝ)
  let g₃ : (EulerTourArc T → ℕ) → ℝ :=
    fun ω ↦ (offDiagCutAffected n₁ n₂ ((ω ∘ f₁₂) ∘ Sum.inl) ((ω ∘ f₁₂) ∘ Sum.inr) : ℝ)
  have hi₀ : Integrable g₀ (canonicalSkipMeasure (EulerTourArc T) p) :=
    integrable_removedCutNodes huv hp₀ hp₁
  have hi₁ : Integrable g₁ (canonicalSkipMeasure (EulerTourArc T) p) :=
    integrable_comp_of_inj hf₁ (integrable_diagCutAffected n₁ hp₀ hp₁)
  have hi₂ : Integrable g₂ (canonicalSkipMeasure (EulerTourArc T) p) :=
    integrable_comp_of_inj hf₂ (integrable_diagCutAffected n₂ hp₀ hp₁)
  have hi₃ : Integrable g₃ (canonicalSkipMeasure (EulerTourArc T) p) :=
    integrable_comp_of_inj hf₁₂ (integrable_offDiagCutAffected n₁ n₂ hp₀ hp₁)
  have hfun : (fun ω : EulerTourArc T → ℕ ↦ (cutTotalAffectedWork huv e₁ e₂ ω : ℝ)) =
      fun ω ↦ g₀ ω + (g₁ ω + (g₂ ω + 2 * g₃ ω)) := funext fun ω ↦ by
    dsimp only [cutTotalAffectedWork, g₀, g₁, g₂, g₃, f₁, f₂, f₁₂,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]; push_cast; ring
  have hi₃2 : Integrable (fun ω ↦ 2 * g₃ ω) (canonicalSkipMeasure (EulerTourArc T) p) :=
    hi₃.const_mul 2
  have hi₂₃ : Integrable (fun ω ↦ g₂ ω + 2 * g₃ ω) (canonicalSkipMeasure (EulerTourArc T) p) :=
    hi₂.add hi₃2
  have hi₁₂₃ : Integrable (fun ω ↦ g₁ ω + (g₂ ω + 2 * g₃ ω))
      (canonicalSkipMeasure (EulerTourArc T) p) := hi₁.add hi₂₃
  rw [hfun, MeasureTheory.integral_add hi₀ hi₁₂₃, MeasureTheory.integral_add hi₁ hi₂₃,
    MeasureTheory.integral_add hi₂ hi₃2, MeasureTheory.integral_const_mul (2 : ℝ)]
  dsimp only [g₀, g₁, g₂, g₃]
  rw [integral_comp_of_inj hf₁ p (fun ζ ↦ (diagCutAffected n₁ ζ : ℝ)),
    integral_comp_of_inj hf₂ p (fun ζ ↦ (diagCutAffected n₂ ζ : ℝ)),
    integral_comp_of_inj hf₁₂ p
      (fun ζ ↦ (offDiagCutAffected n₁ n₂ (ζ ∘ Sum.inl) (ζ ∘ Sum.inr) : ℝ))]
  have hrem_all := expected_removedCutNodes_le hT huv hp₀ hp₁
  have hrem : (∫ ω, (removedCutNodes ω huv : ℝ) ∂canonicalSkipMeasure (EulerTourArc T) p) ≤
      12 / (1 - p) * (Fintype.card V : ℝ) := by
    rw [← hrem_all.2.1] at hrem_all; exact hrem_all.1.trans hrem_all.2.2
  have hd₁ := expected_diagCutAffected_le hp₀ hp₁ n₁
  have hd₂ := expected_diagCutAffected_le hp₀ hp₁ n₂
  have ho := expected_offDiagCutAffected_le hp₀ hp₁ n₁ n₂
  have hcards := card_eulerTourArc_cut_partition hT huv
  have hn₁ : n₁ = Nat.card (EulerTourArc (T.induce (T.edgeSide u v : Set V))) := by
    simpa using Nat.card_congr e₁
  have hn₂ : n₂ = Nat.card (EulerTourArc (T.induce (T.edgeSide v u : Set V))) := by
    simpa using Nat.card_congr e₂
  have hsum_n : (n₁ : ℝ) + n₂ ≤ 3 * (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : n₁ + n₂ ≤ 3 * Fintype.card V)
  have hmul_n := mul_le_mul_of_nonneg_left hsum_n (by positivity : 0 ≤ 4 * (1 + p) / (p * (1 - p)))
  have hsum_pieces :
      (2 * (1 + p) / (p * (1 - p)) * (n₁ : ℝ)) + (2 * (1 + p) / (p * (1 - p)) * (n₂ : ℝ)) +
        2 * ((1 + p) / (p * (1 - p)) * ((n₁ : ℝ) + n₂)) =
      4 * (1 + p) / (p * (1 - p)) * ((n₁ : ℝ) + n₂) := by ring
  have hcalc : 12 / (1 - p) * (Fintype.card V : ℝ) +
      4 * (1 + p) / (p * (1 - p)) * (3 * (Fintype.card V : ℝ)) =
      12 * (2 * p + 1) / (p * (1 - p)) * (Fintype.card V : ℝ) := by
    field_simp [hp₀.ne', h1p.ne']; ring
  linarith

/-- Spanning graph obtained by linking two trees `T₁` and `T₂` along bridge edge `(u, v)`
(`alg:link`, `appendix.tex:328-347`). -/
def linkTree {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | Sum.inl a, Sum.inl b => T₁.Adj a b
    | Sum.inr a, Sum.inr b => T₂.Adj a b
    | Sum.inl a, Sum.inr b => a = u ∧ b = v
    | Sum.inr a, Sum.inl b => a = v ∧ b = u
  symm := ⟨by
    rintro (a | a) (b | b) h <;> [exact h.symm; exact ⟨h.2, h.1⟩; exact ⟨h.2, h.1⟩; exact h.symm]⟩
  loopless := ⟨by rintro (a | a) h <;> simp at h⟩

@[simp]
lemma linkTree_adj_inl_inl {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (a b : V₁) :
    (linkTree T₁ T₂ u v).Adj (Sum.inl a) (Sum.inl b) ↔ T₁.Adj a b := Iff.rfl

@[simp]
lemma linkTree_adj_inr_inr {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (a b : V₂) :
    (linkTree T₁ T₂ u v).Adj (Sum.inr a) (Sum.inr b) ↔ T₂.Adj a b := Iff.rfl

@[simp]
lemma linkTree_adj_inl_inr {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (a : V₁) (b : V₂) :
    (linkTree T₁ T₂ u v).Adj (Sum.inl a) (Sum.inr b) ↔ a = u ∧ b = v := Iff.rfl

@[simp]
lemma linkTree_adj_inr_inl {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (a : V₂) (b : V₁) :
    (linkTree T₁ T₂ u v).Adj (Sum.inr a) (Sum.inl b) ↔ a = v ∧ b = u := Iff.rfl

private lemma linkTree_reachable_inl {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (u : V₁) (v : V₂) {a b : V₁} (hr : T₁.Reachable a b) :
    (linkTree T₁ T₂ u v).Reachable (Sum.inl a) (Sum.inl b) := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ h _ ih => exact ((linkTree_adj_inl_inl T₁ T₂ u v x y).mpr h).reachable.trans ih

private lemma linkTree_reachable_inr {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (u : V₁) (v : V₂) {a b : V₂} (hr : T₂.Reachable a b) :
    (linkTree T₁ T₂ u v).Reachable (Sum.inr a) (Sum.inr b) := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ h _ ih => exact ((linkTree_adj_inr_inr T₁ T₂ u v x y).mpr h).reachable.trans ih

/-- Linking two finite nonempty trees along `(u, v)` yields a spanning tree (`alg:link`). -/
theorem isTree_linkTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) : (linkTree T₁ T₂ u v).IsTree := by
  classical
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl u⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hbridge : (linkTree T₁ T₂ u v).Adj (Sum.inl u) (Sum.inr v) :=
    (linkTree_adj_inl_inr T₁ T₂ u v u v).mpr ⟨rfl, rfl⟩
  have hconn : (linkTree T₁ T₂ u v).Connected := ⟨fun x y ↦ by
    rcases x with a | a <;> rcases y with b | b
    · exact linkTree_reachable_inl u v (hT₁.connected a b)
    · exact (linkTree_reachable_inl u v (hT₁.connected a u)).trans
        (hbridge.reachable.trans (linkTree_reachable_inr u v (hT₂.connected v b)))
    · exact (linkTree_reachable_inr u v (hT₂.connected a v)).trans
        (hbridge.symm.reachable.trans (linkTree_reachable_inl u v (hT₁.connected u b)))
    · exact linkTree_reachable_inr u v (hT₂.connected a b)⟩
  refine ⟨hconn, ?_⟩
  let fEdge : V₁ ⊕ V₂ → V₁ ⊕ V₂ → T₁.edgeSet ⊕ T₂.edgeSet ⊕ Unit
    | Sum.inl a, Sum.inl b => if h : T₁.Adj a b then Sum.inl ⟨s(a, b), h⟩ else Sum.inr (Sum.inr ())
    | Sum.inr a, Sum.inr b =>
        if h : T₂.Adj a b then Sum.inr (Sum.inl ⟨s(a, b), h⟩) else Sum.inr (Sum.inr ())
    | Sum.inl _, Sum.inr _ => Sum.inr (Sum.inr ())
    | Sum.inr _, Sum.inl _ => Sum.inr (Sum.inr ())
  have hfEdge : ∀ x y : V₁ ⊕ V₂, fEdge x y = fEdge y x := fun x y ↦ by
    cases x with
    | inl a => cases y with
      | inl b =>
        dsimp only [fEdge]
        by_cases h1 : T₁.Adj a b
        · rw [dite_eq_left h1, dite_eq_left h1.symm]; congr 2; exact Sym2.eq_swap
        · rw [dite_eq_right h1, dite_eq_right (mt SimpleGraph.Adj.symm h1)]
      | inr b => rfl
    | inr a => cases y with
      | inl b => rfl
      | inr b =>
        dsimp only [fEdge]
        by_cases h1 : T₂.Adj a b
        · rw [dite_eq_left h1, dite_eq_left h1.symm]; congr 2; exact Subtype.ext Sym2.eq_swap
        · rw [dite_eq_right h1, dite_eq_right (mt SimpleGraph.Adj.symm h1)]
  let e : (linkTree T₁ T₂ u v).edgeSet ≃ T₁.edgeSet ⊕ T₂.edgeSet ⊕ Unit :=
    { toFun := fun ⟨s, _⟩ ↦ Sym2.lift ⟨fEdge, hfEdge⟩ s
      invFun := fun
        | Sum.inl ⟨s, hs⟩ => ⟨s.map Sum.inl, by
            induction s using Sym2.ind
            rw [SimpleGraph.mem_edgeSet] at hs
            rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
            exact (linkTree_adj_inl_inl ..).mpr hs⟩
        | Sum.inr (Sum.inl ⟨s, hs⟩) => ⟨s.map Sum.inr, by
            induction s using Sym2.ind
            rw [SimpleGraph.mem_edgeSet] at hs
            rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
            exact (linkTree_adj_inr_inr ..).mpr hs⟩
        | Sum.inr (Sum.inr ()) => ⟨s(Sum.inl u, Sum.inr v), hbridge⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        induction s using Sym2.ind with
        | _ x y =>
          rcases x with a | a <;> rcases y with b | b <;>
            simp only [SimpleGraph.mem_edgeSet, linkTree_adj_inl_inl, linkTree_adj_inl_inr,
              linkTree_adj_inr_inl, linkTree_adj_inr_inr] at hs
          · simp [Sym2.lift_mk, fEdge, hs]
          · rcases hs with ⟨rfl, rfl⟩; simp [Sym2.lift_mk, fEdge]
          · rcases hs with ⟨rfl, rfl⟩; simp [Sym2.lift_mk, fEdge, Sym2.eq_swap]
          · simp [Sym2.lift_mk, fEdge, hs]
      right_inv := fun
        | Sum.inl ⟨s, hs⟩ => by
          induction s using Sym2.ind; rw [SimpleGraph.mem_edgeSet] at hs
          simp [Sym2.lift_mk, fEdge, hs]
        | Sum.inr (Sum.inl ⟨s, hs⟩) => by
          induction s using Sym2.ind; rw [SimpleGraph.mem_edgeSet] at hs
          simp [Sym2.lift_mk, fEdge, hs]
        | Sum.inr (Sum.inr ()) => by simp [Sym2.lift_mk, fEdge] }
  have hc := Nat.card_congr e; simp only [Nat.card_sum, Nat.card_unique] at hc
  have hc₁ := (SimpleGraph.isTree_iff_connected_and_card.mp hT₁).2
  have hc₂ := (SimpleGraph.isTree_iff_connected_and_card.mp hT₂).2
  simp only [Nat.card_sum]; omega

/-- The linked spanning tree admits a valid `EulerTourRepresentation`. -/
theorem nonempty_eulerTourRepresentation_linkTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (u : V₁) (v : V₂) :
    Nonempty (EulerTourRepresentation (linkTree T₁ T₂ u v)) := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl u⟩
  exact nonempty_eulerTourRepresentation_of_isTree (isTree_linkTree hT₁ hT₂ u v)

/-- Left edge-side of the bridge `(Sum.inl u, Sum.inr v)` in `linkTree T₁ T₂ u v` is `V₁`. -/
theorem edgeSide_linkTree_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) :
    (linkTree T₁ T₂ u v).edgeSide (Sum.inl u) (Sum.inr v) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  refine SimpleGraph.edgeSide_eq_of_forall_adj
    (isTree_linkTree hT₁ hT₂ u v).connected.preconnected (by simp) (by simp) fun y z hadj hne ↦ ?_
  rcases y with a | a <;> rcases z with b | b
  · simp
  · rw [linkTree_adj_inl_inr] at hadj; rcases hadj with ⟨rfl, rfl⟩; exact absurd rfl hne
  · rw [linkTree_adj_inr_inl] at hadj; rcases hadj with ⟨rfl, rfl⟩; exact absurd Sym2.eq_swap hne
  · simp

/-- Right edge-side of the bridge `(Sum.inl u, Sum.inr v)` in `linkTree T₁ T₂ u v` is `V₂`. -/
theorem edgeSide_linkTree_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) :
    (linkTree T₁ T₂ u v).edgeSide (Sum.inr v) (Sum.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  classical
  have hbridge : (linkTree T₁ T₂ u v).Adj (Sum.inl u) (Sum.inr v) :=
    (linkTree_adj_inl_inr T₁ T₂ u v u v).mpr ⟨rfl, rfl⟩
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    (isTree_linkTree hT₁ hT₂ u v).isAcyclic) hbridge
  have hcompl := hbr.compl_edgeSide (isTree_linkTree hT₁ hT₂ u v).connected.preconnected
  rw [edgeSide_linkTree_inl hT₁ hT₂ u v] at hcompl
  ext x; rw [← hcompl]; rcases x with a | b <;> simp

/-- Expected complexity of `Link` (`\label{alg:link}`, `appendix.tex:328-347`) on `linkTree`:
symmetrically to `Cut`, the expected affected node count on the linked tree is `O(|V₁| + |V₂|)`. -/
theorem link_expected_complexity_linear {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (u : V₁) (v : V₂)
    [Fintype (EulerTourArc (linkTree T₁ T₂ u v))] {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ ≃ EulerTourArc ((linkTree T₁ T₂ u v).induce
      ((linkTree T₁ T₂ u v).edgeSide (Sum.inl u) (Sum.inr v) : Set (V₁ ⊕ V₂))))
    (e₂ : Fin n₂ ≃ EulerTourArc ((linkTree T₁ T₂ u v).induce
      ((linkTree T₁ T₂ u v).edgeSide (Sum.inr v) (Sum.inl u) : Set (V₁ ⊕ V₂))))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω : EulerTourArc (linkTree T₁ T₂ u v) → ℕ,
        (cutTotalAffectedWork ((linkTree_adj_inl_inr T₁ T₂ u v u v).mpr ⟨rfl, rfl⟩) e₁ e₂ ω : ℝ)
        ∂canonicalSkipMeasure (EulerTourArc (linkTree T₁ T₂ u v)) p ≤
      12 * (2 * p + 1) / (p * (1 - p)) * ((Fintype.card V₁ : ℝ) + Fintype.card V₂) := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl u⟩
  have h := cut_expected_complexity_linear (isTree_linkTree hT₁ hT₂ u v)
    ((linkTree_adj_inl_inr T₁ T₂ u v u v).mpr ⟨rfl, rfl⟩) e₁ e₂ hp₀ hp₁
  simpa only [Fintype.card_sum, Nat.cast_add] using h

end CutAndLinkComplexity

end Papers.arxiv_2310_18446
