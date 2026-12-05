module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.Defs
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.Combinatorics.Network.Excess
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arc Flow Graphs and Formulations (`AF_ml` and `AF_ca`)

Graph definitions, flow conservation, color-alternating inequalities, and LP/MILP feasibility
predicates for the multilayered arc flow formulation (`AF_ml`) and color-alternating arc flow
formulation (`AF_ca`) from Sections 3.1–3.2 (`sec-pseudo-mlaf`, `sec-pseudo-caaf`) of
Yulle G. F. Borges, Rafael C. S. Schouery, and Flávio K. Miyazawa,
*"Mathematical Models and Exact Algorithms for the Colored Bin Packing Problem"*
(`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/pseudo.tex`, lines 1–69:
- Lines 5–39 (`sec-pseudo-mlaf`): Multilayered graph `G_ml` (`MLVertex`, `MLArc`), flow
  conservation, demand constraints, LP relaxation (`IsMLAFLPRelaxFeasible`), and MILP feasibility
  (`IsMLAFFEasible`); also `IsMLAFLiteralFlow` recording the literal per-color sink equation.
- Lines 40–69 (`sec-pseudo-caaf`): Color-alternating multigraph `G_ca` (`CAVertex`, `CAArc`),
  flow conservation, color-alternating inequalities, demand constraints, `IsCAAFCore`,
  `IsCAAFLPRelaxFeasible`, `IsCAAFFeasible`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private lemma sum_ite_add {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (p : ∀ a, β a → Prop) [∀ a b, Decidable (p a b)] (f g : ∀ a, β a → ℝ) :
    (∑ a, ∑ b, if p a b then f a b + g a b else 0) =
      (∑ a, ∑ b, if p a b then f a b else 0) + (∑ a, ∑ b, if p a b then g a b else 0) := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma sum_ite_sub {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (p : ∀ a, β a → Prop) [∀ a b, Decidable (p a b)] (f g : ∀ a, β a → ℝ) :
    (∑ a, ∑ b, if p a b then f a b - g a b else 0) =
      (∑ a, ∑ b, if p a b then f a b else 0) - (∑ a, ∑ b, if p a b then g a b else 0) := by
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring


/-! ## 1. Multilayered Arc Flow (`G_ml` and `AF_ml`) -/

/-- Vertices of `G_ml`: unique source `(0, 0)` and `L * Q` colored points `(j + 1, q)`. -/
inductive MLVertex (I : CBPPInstance) : Type where
  | source : MLVertex I | node : Fin I.L → Fin I.Q → MLVertex I
  deriving DecidableEq

namespace MLVertex

/-- Equivalence between `MLVertex I` and `Unit ⊕ (Fin I.L × Fin I.Q)`. -/
def equivSum (I : CBPPInstance) : MLVertex I ≃ Unit ⊕ (Fin I.L × Fin I.Q) where
  toFun | .source => Sum.inl () | .node j q => Sum.inr (j, q)
  invFun | Sum.inl () => .source | Sum.inr (j, q) => .node j q
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨j, q⟩ <;> rfl

instance instFintype (I : CBPPInstance) : Fintype (MLVertex I) :=
  Fintype.ofEquiv _ (equivSum I).symm

/-- Number of vertices in `G_ml` is `L * Q + 1`. -/
theorem card_mlVertex (I : CBPPInstance) : Fintype.card (MLVertex I) = I.L * I.Q + 1 := by
  rw [Fintype.card_congr (equivSum I)]; simp [Nat.add_comm]

/-- Packing point coordinate `0..L` of a vertex in `G_ml`. -/
def pos {I : CBPPInstance} : MLVertex I → ℕ | .source => 0 | .node j _ => j.1 + 1

@[simp] theorem pos_source (I : CBPPInstance) : pos (.source : MLVertex I) = 0 := by rfl
@[simp] theorem pos_node {I : CBPPInstance} (j : Fin I.L) (q : Fin I.Q) :
    pos (.node j q) = j.1 + 1 := by rfl

/-- Sink vertex `(L, q)` of color `q` in `G_ml`. -/
def sink (I : CBPPInstance) (q : Fin I.Q) : MLVertex I :=
  .node ⟨I.L - 1, Nat.sub_lt I.L_pos Nat.one_pos⟩ q

theorem sink_def (I : CBPPInstance) (q : Fin I.Q) :
    sink I q = .node ⟨I.L - 1, Nat.sub_lt I.L_pos Nat.one_pos⟩ q := by rfl
@[simp] theorem pos_sink (I : CBPPInstance) (q : Fin I.Q) : pos (sink I q) = I.L := by
  rw [sink_def, pos_node]; dsimp only; have hL := I.L_pos; omega

end MLVertex

/-- Directed arcs of `G_ml`, partitioned into source, item, and loss arcs. -/
inductive MLArc (I : CBPPInstance) : MLVertex I → MLVertex I → Type where
  | sourceArc (j : Fin I.L) (q : Fin I.Q)
      (h : ∃ u : Fin I.m, I.len u = j.1 + 1 ∧ I.color u = q) : MLArc I .source (.node j q)
  | itemArc (i j : Fin I.L) (q q' : Fin I.Q) (hne : q ≠ q') (hij : i.1 < j.1)
      (h : ∃ u : Fin I.m, I.len u = j.1 - i.1 ∧ I.color u = q') : MLArc I (.node i q) (.node j q')
  | lossArc (i : Fin I.L) (hi : i.1 + 1 < I.L) (q : Fin I.Q) :
      MLArc I (.node i q) (.node ⟨I.L - 1, Nat.sub_lt I.L_pos Nat.one_pos⟩ q)

instance instSubsingletonMLArc (I : CBPPInstance) (v w : MLVertex I) :
    Subsingleton (MLArc I v w) where
  allEq a b := by cases a <;> cases b <;> first | rfl | exact absurd rfl ‹_›

instance instDecidableEqMLArc (I : CBPPInstance) (v w : MLVertex I) :
    DecidableEq (MLArc I v w) := fun _ _ ↦ isTrue (Subsingleton.elim _ _)

instance instFintypeMLArc (I : CBPPInstance) (v w : MLVertex I) : Fintype (MLArc I v w) :=
  match v, w with
  | .source, .source | .node _ _, .source => ⟨∅, fun e ↦ by cases e⟩
  | .source, .node j q =>
      if h : ∃ u : Fin I.m, I.len u = j.1 + 1 ∧ I.color u = q then
        ⟨{MLArc.sourceArc j q h}, fun e ↦ Finset.mem_singleton.2 (Subsingleton.elim e _)⟩
      else ⟨∅, fun e ↦ by cases e with | sourceArc _ _ he => exact absurd he h⟩
  | .node i q, .node j q' =>
      if hne : q ≠ q' then
        if hc : i.1 < j.1 ∧ ∃ u : Fin I.m, I.len u = j.1 - i.1 ∧ I.color u = q' then
          ⟨{MLArc.itemArc i j q q' hne hc.1 hc.2},
            fun e ↦ Finset.mem_singleton.2 (Subsingleton.elim e _)⟩
        else ⟨∅, fun e ↦ by
          cases e with
          | itemArc _ _ _ _ _ hij hex => exact absurd ⟨hij, hex⟩ hc
          | lossArc => exact absurd rfl hne⟩
      else if hc : i.1 + 1 < I.L ∧ j.1 = I.L - 1 then
        let hj : j = ⟨I.L - 1, Nat.sub_lt I.L_pos Nat.one_pos⟩ := Fin.ext hc.2
        ⟨{hj ▸ (not_ne_iff.1 hne) ▸ MLArc.lossArc i hc.1 q},
          fun e ↦ Finset.mem_singleton.2 (Subsingleton.elim e _)⟩
      else ⟨∅, fun e ↦ by
        cases e with
        | itemArc _ _ _ _ hne' _ _ => exact absurd hne' hne
        | lossArc _ hi _ => exact absurd ⟨hi, rfl⟩ hc⟩

/-- Every arc in `G_ml` strictly increases the packing coordinate `pos`. -/
theorem mlArc_pos_lt {I : CBPPInstance} {v w : MLVertex I} (e : MLArc I v w) : v.pos < w.pos := by
  cases e with
  | sourceArc => simp
  | itemArc _ _ _ _ _ hij => simpa using hij
  | lossArc _ hi => have hL := I.L_pos; simp only [MLVertex.pos_node]; omega

/-- Predicate identifying source/item arcs in `G_ml` corresponding to item type `u : Fin I.m`. -/
def MLArc.isItemFor (I : CBPPInstance) (u : Fin I.m) :
    ∀ {v w : MLVertex I}, MLArc I v w → Prop
  | _, _, .sourceArc j q _ => j.1 + 1 = I.len u ∧ q = I.color u
  | _, _, .itemArc i j _ q' _ _ _ => j.1 - i.1 = I.len u ∧ q' = I.color u
  | _, _, .lossArc _ _ _ => False

@[simp] theorem MLArc.isItemFor_sourceArc (I : CBPPInstance) (u : Fin I.m) (j : Fin I.L)
    (q : Fin I.Q) (h : ∃ u' : Fin I.m, I.len u' = j.1 + 1 ∧ I.color u' = q) :
    (MLArc.sourceArc j q h).isItemFor I u ↔ j.1 + 1 = I.len u ∧ q = I.color u := by rfl
@[simp] theorem MLArc.isItemFor_itemArc (I : CBPPInstance) (u : Fin I.m) (i j : Fin I.L)
    (q q' : Fin I.Q) (hne : q ≠ q') (hij : i.1 < j.1)
    (h : ∃ u' : Fin I.m, I.len u' = j.1 - i.1 ∧ I.color u' = q') :
    (MLArc.itemArc i j q q' hne hij h).isItemFor I u ↔
      j.1 - i.1 = I.len u ∧ q' = I.color u := by rfl
@[simp] theorem MLArc.isItemFor_lossArc (I : CBPPInstance) (u : Fin I.m) (i : Fin I.L)
    (hi : i.1 + 1 < I.L) (q : Fin I.Q) :
    (MLArc.lossArc i hi q).isItemFor I u ↔ False := by rfl

instance instDecidableMLArcIsItemFor (I : CBPPInstance) (u : Fin I.m)
    {v w : MLVertex I} (e : MLArc I v w) : Decidable (e.isItemFor I u) := by
  cases e with
  | sourceArc => rw [MLArc.isItemFor_sourceArc]; infer_instance
  | itemArc => rw [MLArc.isItemFor_itemArc]; infer_instance
  | lossArc => rw [MLArc.isItemFor_lossArc]; infer_instance

/-- Total flow in `AF_ml` assigned to arcs representing item type `u : Fin I.m`. -/
def mlDemandSum (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (u : Fin I.m) : ℝ :=
  ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w, if e.isItemFor I u then x e else 0

theorem mlDemandSum_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (u : Fin I.m) :
    mlDemandSum I x u = ∑ v : MLVertex I, ∑ w : MLVertex I, ∑ e : MLArc I v w,
      if e.isItemFor I u then x e else 0 := by rfl

/-- Feasibility of `(x, z)` for the LP relaxation of `AF_ml` (with summed sink balance). -/
def IsMLAFLPRelaxFeasible (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) :
    Prop :=
  (∀ v w (e : MLArc I v w), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x .source = -z ∧
    (∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0) ∧
    (∑ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) = z) ∧
    (∀ u : Fin I.m, mlDemandSum I x u = (I.demand u : ℝ))

theorem isMLAFLPRelaxFeasible_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ)
    (z : ℝ) : IsMLAFLPRelaxFeasible I x z ↔
      (∀ v w (e : MLArc I v w), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x .source = -z ∧
        (∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0) ∧
        (∑ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) = z) ∧
        (∀ u : Fin I.m, mlDemandSum I x u = (I.demand u : ℝ)) := by rfl

/-- Summed sink flow conservation follows from source and interior conservation in `G_ml`. -/
theorem ml_sum_sink_excess_of_interior (I : CBPPInstance)
    (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) (hsrc : TauCeti.excessAt x .source = -z)
    (hint : ∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0) :
    ∑ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) = z := by
  have htot := TauCeti.sum_excessAt x
  rw [Fintype.sum_equiv (MLVertex.equivSum I) _
    (fun s : Unit ⊕ (Fin I.L × Fin I.Q) ↦ match s with
      | Sum.inl _ => TauCeti.excessAt x .source
      | Sum.inr (j, q) => TauCeti.excessAt x (.node j q)) (fun v ↦ by cases v <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type] at htot
  have hsplit : (∑ j : Fin I.L, ∑ q : Fin I.Q, TauCeti.excessAt x (.node j q)) =
      ∑ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) := by
    simp_rw [MLVertex.sink_def]
    refine Finset.sum_eq_single_of_mem ⟨I.L - 1, Nat.sub_lt I.L_pos Nat.one_pos⟩
      (Finset.mem_univ _) fun j _ hjne ↦ Finset.sum_eq_zero fun q _ ↦ hint j q ?_
    have hne' : j.1 ≠ I.L - 1 := fun heq ↦ hjne (Fin.ext heq); omega
  linarith

/-- Constructor for `IsMLAFLPRelaxFeasible` deriving summed sink excess automatically. -/
theorem IsMLAFLPRelaxFeasible.of_interior {I : CBPPInstance}
    {x : TauCeti.Assignment (MLArc I) ℝ} {z : ℝ}
    (hnonneg : ∀ v w (e : MLArc I v w), 0 ≤ x e) (hz : 0 ≤ z)
    (hsrc : TauCeti.excessAt x .source = -z)
    (hint : ∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0)
    (hdem : ∀ u : Fin I.m, mlDemandSum I x u = (I.demand u : ℝ)) :
    IsMLAFLPRelaxFeasible I x z :=
  ⟨hnonneg, hz, hsrc, hint, ml_sum_sink_excess_of_interior I x z hsrc hint, hdem⟩

/-- Literal per-color sink conservation form of `\eqref{constr:mlaf:flow}` from `tex/pseudo.tex`,
where every color sink is required to have excess `z` individually. -/
def IsMLAFLiteralFlow (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) : Prop :=
  (∀ v w (e : MLArc I v w), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x .source = -z ∧
    (∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0) ∧
    (∀ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) = z) ∧
    (∀ u : Fin I.m, mlDemandSum I x u = (I.demand u : ℝ))

theorem isMLAFLiteralFlow_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) :
    IsMLAFLiteralFlow I x z ↔
      (∀ v w (e : MLArc I v w), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x .source = -z ∧
        (∀ (j : Fin I.L) (q : Fin I.Q), j.1 + 1 < I.L → TauCeti.excessAt x (.node j q) = 0) ∧
        (∀ q : Fin I.Q, TauCeti.excessAt x (MLVertex.sink I q) = z) ∧
        (∀ u : Fin I.m, mlDemandSum I x u = (I.demand u : ℝ)) := by rfl

/-- Requiring every color sink individually to have excess `z` forces `z = 0`. -/
theorem ml_literalFlow_z_eq_zero {I : CBPPInstance} {x : TauCeti.Assignment (MLArc I) ℝ}
    {z : ℝ} (h : IsMLAFLiteralFlow I x z) : z = 0 := by
  rcases h with ⟨_, _, hsrc, hint, hsink, _⟩
  have hsum := ml_sum_sink_excess_of_interior I x z hsrc hint
  simp only [hsink, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hQ : (2 : ℝ) ≤ (I.Q : ℝ) := by exact_mod_cast I.Q_ge_two
  nlinarith

/-- Integrality condition for an `AF_ml` assignment `(x, z)`. -/
def IsMLIntegral (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) : Prop :=
  (∃ zn : ℕ, z = zn) ∧ ∀ v w (e : MLArc I v w), ∃ xn : ℕ, x e = xn

theorem isMLIntegral_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) :
    IsMLIntegral I x z ↔
      (∃ zn : ℕ, z = zn) ∧ ∀ v w (e : MLArc I v w), ∃ xn : ℕ, x e = xn := by rfl

/-- Integer (MILP) feasibility for `AF_ml`. -/
def IsMLAFFEasible (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) : Prop :=
  IsMLAFLPRelaxFeasible I x z ∧ IsMLIntegral I x z

theorem isMLAFFEasible_def (I : CBPPInstance) (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ) :
    IsMLAFFEasible I x z ↔ IsMLAFLPRelaxFeasible I x z ∧ IsMLIntegral I x z := by rfl

/-! ## 2. Color-Alternating Arc Flow (`G_ca` and `AF_ca`) -/

/-- Vertices of the color-alternating multigraph `G_ca`: packing points `{0, 1, ..., L}`. -/
abbrev CAVertex (I : CBPPInstance) : Type := Fin (I.L + 1)

/-- Number of vertices in `G_ca` is `L + 1`. -/
theorem card_caVertex (I : CBPPInstance) : Fintype.card (CAVertex I) = I.L + 1 := by simp

/-- Canonical sink vertex `L` in `G_ca`. -/
def caSink (I : CBPPInstance) : CAVertex I := ⟨I.L, Nat.lt_succ_self I.L⟩

theorem caSink_def (I : CBPPInstance) : caSink I = ⟨I.L, Nat.lt_succ_self I.L⟩ := by rfl

@[simp] theorem caSink_val (I : CBPPInstance) : (caSink I).1 = I.L := by rfl

theorem ca_zero_ne_sink (I : CBPPInstance) : (0 : CAVertex I) ≠ caSink I := by
  intro h; have hv := congrArg Fin.val h; have hL := I.L_pos
  simp only [caSink_val, Fin.val_zero] at hv; omega

/-- Directed color-labeled arcs of the multigraph `G_ca`. -/
inductive CAArc (I : CBPPInstance) : CAVertex I → CAVertex I → Type where
  | itemArc (i j : CAVertex I) (q : Fin I.Q) (hlt : i.1 < j.1)
      (h : ∃ u : Fin I.m, I.len u = j.1 - i.1 ∧ I.color u = q) : CAArc I i j
  | lossArc (i : CAVertex I) (hpos : 0 < i.1) (hlt : i.1 < I.L) :
      CAArc I i ⟨I.L, Nat.lt_succ_self I.L⟩

namespace CAArc

/-- Color label in `Fin (I.Q + 1)` of an arc in `G_ca`: `q.castSucc` for item arcs of color
`q : Fin I.Q`, and `Fin.last I.Q` (representing `Q + 1`) for loss arcs. -/
def color {I : CBPPInstance} {i j : CAVertex I} : CAArc I i j → Fin (I.Q + 1)
  | .itemArc _ _ q _ _ => q.castSucc | .lossArc _ _ _ => Fin.last I.Q

@[simp] theorem color_itemArc {I : CBPPInstance} (i j : CAVertex I) (q : Fin I.Q)
    (hlt : i.1 < j.1) (h : ∃ u : Fin I.m, I.len u = j.1 - i.1 ∧ I.color u = q) :
    (itemArc i j q hlt h).color = q.castSucc := by rfl
@[simp] theorem color_lossArc {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : (lossArc i hpos hlt).color = Fin.last I.Q := by rfl

/-- On a fixed pair `(i, j)`, parallel arcs in `G_ca` are uniquely determined by their color. -/
theorem color_injective {I : CBPPInstance} {i j : CAVertex I} :
    Function.Injective (color : CAArc I i j → Fin (I.Q + 1)) := by
  intro a b hab; cases a with
  | itemArc _ qa _ _ => cases b with
    | itemArc _ qb _ _ =>
      have hq : qa = qb := Fin.castSucc_injective _ (by simpa using hab); subst hq; rfl
    | lossArc =>
      rw [color_itemArc, color_lossArc] at hab; exact absurd hab (Fin.castSucc_ne_last _)
  | lossArc => cases b with
    | itemArc =>
      rw [color_lossArc, color_itemArc] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
    | lossArc => rfl

/-- Every arc in `G_ca` strictly increases the packing coordinate. -/
theorem lt {I : CBPPInstance} {i j : CAVertex I} (e : CAArc I i j) : i.1 < j.1 := by
  cases e with | itemArc _ _ hlt _ => exact hlt | lossArc _ hlt => simpa using hlt

/-- Loss arcs never enter a vertex strictly before `L`. -/
theorem color_ne_last_of_target_lt {I : CBPPInstance} {i j : CAVertex I}
    (hj : j.1 < I.L) (e : CAArc I i j) : e.color ≠ Fin.last I.Q := by
  cases e with
  | itemArc _ q _ _ => rw [color_itemArc]; exact Fin.castSucc_ne_last q
  | lossArc => simp at hj

/-- Any arc entering `j` with `j.1 < I.L` is an item arc with color `q.castSucc`. -/
theorem exists_color_eq_castSucc_of_target_lt {I : CBPPInstance} {i j : CAVertex I}
    (hj : j.1 < I.L) (e : CAArc I i j) : ∃ q : Fin I.Q, e.color = q.castSucc := by
  cases e with | itemArc _ q _ _ => exact ⟨q, rfl⟩ | lossArc => simp at hj

end CAArc

instance instDecidableEqCAArc (I : CBPPInstance) (i j : CAVertex I) :
    DecidableEq (CAArc I i j) :=
  fun a b ↦ decidable_of_iff (a.color = b.color) ⟨fun h ↦ CAArc.color_injective h, congrArg _⟩

instance instFintypeCAArc (I : CBPPInstance) (i j : CAVertex I) : Fintype (CAArc I i j) :=
  let items : List (CAArc I i j) :=
    if hlt : i.1 < j.1 then (List.finRange I.Q).filterMap fun q ↦
      if h : ∃ u : Fin I.m, I.len u = j.1 - i.1 ∧ I.color u = q then
        some (CAArc.itemArc i j q hlt h) else none
    else []
  let losses : List (CAArc I i j) :=
    if h : 0 < i.1 ∧ i.1 < I.L ∧ j.1 = I.L then
      [(Fin.ext h.2.2 : j = ⟨I.L, Nat.lt_succ_self I.L⟩) ▸ CAArc.lossArc i h.1 h.2.1]
    else []
  ⟨(items ++ losses).toFinset, fun e ↦ by
    rw [List.mem_toFinset, List.mem_append]; cases e with
    | itemArc _ q hlt hex => exact Or.inl (by dsimp only [items]; simp [hlt, hex])
    | lossArc hpos hlt =>
      have hc : 0 < i.1 ∧ i.1 < I.L ∧ (⟨I.L, Nat.lt_succ_self I.L⟩ : CAVertex I).1 = I.L :=
        ⟨hpos, hlt, rfl⟩
      exact Or.inr (by dsimp only [losses]; simp [hc])⟩

/-- Total flow entering vertex `j` in `G_ca` along arcs of color `q`. -/
def caInColorSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : ℝ :=
  ∑ i : CAVertex I, ∑ e : CAArc I i j, if e.color = q then x e else 0

theorem caInColorSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : caInColorSum I x j q =
      ∑ i : CAVertex I, ∑ e : CAArc I i j, if e.color = q then x e else 0 := by rfl

/-- Total flow leaving vertex `j` in `G_ca` along arcs of color `q' ≠ q`. -/
def caOutOtherSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : ℝ :=
  ∑ k : CAVertex I, ∑ e : CAArc I j k, if e.color ≠ q then x e else 0

theorem caOutOtherSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : caOutOtherSum I x j q =
      ∑ k : CAVertex I, ∑ e : CAArc I j k, if e.color ≠ q then x e else 0 := by rfl

/-- Total flow leaving vertex `j` in `G_ca` along arcs of color `q`. -/
def caOutColorSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : ℝ :=
  ∑ k : CAVertex I, ∑ e : CAArc I j k, if e.color = q then x e else 0

theorem caOutColorSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) : caOutColorSum I x j q =
      ∑ k : CAVertex I, ∑ e : CAArc I j k, if e.color = q then x e else 0 := by rfl

/-- Total flow entering vertex `j` in `G_ca`. -/
def caInSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (j : CAVertex I) : ℝ :=
  ∑ i : CAVertex I, ∑ e : CAArc I i j, x e

theorem caInSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (j : CAVertex I) :
    caInSum I x j = ∑ i : CAVertex I, ∑ e : CAArc I i j, x e := by rfl

/-- Total flow leaving vertex `j` in `G_ca`. -/
def caOutSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (j : CAVertex I) : ℝ :=
  ∑ k : CAVertex I, ∑ e : CAArc I j k, x e

theorem caOutSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (j : CAVertex I) :
    caOutSum I x j = ∑ k : CAVertex I, ∑ e : CAArc I j k, x e := by rfl

theorem ca_excessAt_eq (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) : TauCeti.excessAt x j = caInSum I x j - caOutSum I x j := by
  rw [TauCeti.excessAt_def, caInSum_def, caOutSum_def]

theorem caOutColorSum_add_caOutOtherSum (I : CBPPInstance)
    (x : TauCeti.Assignment (CAArc I) ℝ) (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caOutColorSum I x j q + caOutOtherSum I x j q = caOutSum I x j := by
  rw [caOutColorSum_def, caOutOtherSum_def, caOutSum_def]; simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
    by_cases h : e.color = q <;> simp [h]

theorem sum_caInColorSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) : ∑ q : Fin (I.Q + 1), caInColorSum I x j q = caInSum I x j := by
  simp_rw [caInColorSum_def, caInSum_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp

theorem sum_caOutColorSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) : ∑ q : Fin (I.Q + 1), caOutColorSum I x j q = caOutSum I x j := by
  simp_rw [caOutColorSum_def, caOutSum_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp

@[simp] theorem caInColorSum_zero (I : CBPPInstance) (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caInColorSum I (0 : TauCeti.Assignment (CAArc I) ℝ) j q = 0 := by simp [caInColorSum_def]
@[simp] theorem caInColorSum_add (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caInColorSum I (x + y) j q = caInColorSum I x j q + caInColorSum I y j q := by
  simp only [caInColorSum_def, Pi.add_apply]; exact sum_ite_add _ _ _
@[simp] theorem caInColorSum_sub (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caInColorSum I (x - y) j q = caInColorSum I x j q - caInColorSum I y j q := by
  simp only [caInColorSum_def, Pi.sub_apply]; exact sum_ite_sub _ _ _
@[simp] theorem caOutOtherSum_zero (I : CBPPInstance) (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caOutOtherSum I (0 : TauCeti.Assignment (CAArc I) ℝ) j q = 0 := by simp [caOutOtherSum_def]
@[simp] theorem caOutOtherSum_add (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caOutOtherSum I (x + y) j q = caOutOtherSum I x j q + caOutOtherSum I y j q := by
  simp only [caOutOtherSum_def, Pi.add_apply]; exact sum_ite_add _ _ _
@[simp] theorem caOutOtherSum_sub (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin (I.Q + 1)) :
    caOutOtherSum I (x - y) j q = caOutOtherSum I x j q - caOutOtherSum I y j q := by
  simp only [caOutOtherSum_def, Pi.sub_apply]; exact sum_ite_sub _ _ _

theorem caInSum_at_zero (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) :
    caInSum I x 0 = 0 := by
  rw [caInSum_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by
    have := e.lt; simp at this

theorem caInColorSum_at_zero (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (q : Fin (I.Q + 1)) : caInColorSum I x 0 q = 0 := by
  rw [caInColorSum_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by
    have := e.lt; simp at this

theorem caOutSum_at_sink (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) :
    caOutSum I x (caSink I) = 0 := by
  rw [caOutSum_def]; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  have hlt := e.lt; have hk := Nat.lt_succ_iff.1 k.2; simp only [caSink_val] at hlt; omega

theorem ca_colorAlt_of_zero (I : CBPPInstance) {x : TauCeti.Assignment (CAArc I) ℝ}
    (hx : ∀ i j (e : CAArc I i j), 0 ≤ x e) (q : Fin I.Q) :
    caInColorSum I x 0 q.castSucc ≤ caOutOtherSum I x 0 q.castSucc := by
  rw [caInColorSum_at_zero, caOutOtherSum_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun e _ ↦ by
    split_ifs <;> [exact hx _ _ e; exact le_rfl]

/-- Total flow in `AF_ca` on item arcs representing item type `u : Fin I.m`. -/
def caDemandSum (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (u : Fin I.m) : ℝ :=
  ∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j,
    if j.1 - i.1 = I.len u ∧ e.color = (I.color u).castSucc then x e else 0

theorem caDemandSum_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (u : Fin I.m) :
    caDemandSum I x u = ∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j,
      if j.1 - i.1 = I.len u ∧ e.color = (I.color u).castSucc then x e else 0 := by rfl
@[simp] theorem caDemandSum_zero (I : CBPPInstance) (u : Fin I.m) :
    caDemandSum I (0 : TauCeti.Assignment (CAArc I) ℝ) u = 0 := by simp [caDemandSum_def]
@[simp] theorem caDemandSum_add (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (u : Fin I.m) : caDemandSum I (x + y) u = caDemandSum I x u + caDemandSum I y u := by
  simp_rw [caDemandSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Core flow-conservation and color-alternation conditions of `AF_ca` (without demand equality),
closed under subtraction along unblocked paths in `DecomposeAF`. -/
def IsCAAFCore (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) : Prop :=
  (∀ i j (e : CAArc I i j), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x 0 = -z ∧
    (∀ j : CAVertex I, j.1 ≠ 0 → j.1 ≠ I.L → TauCeti.excessAt x j = 0) ∧
    TauCeti.excessAt x (caSink I) = z ∧
    (∀ j : CAVertex I, 0 < j.1 → j.1 < I.L → ∀ q : Fin I.Q,
      caInColorSum I x j q.castSucc ≤ caOutOtherSum I x j q.castSucc)

theorem isCAAFCore_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) :
    IsCAAFCore I x z ↔
      (∀ i j (e : CAArc I i j), 0 ≤ x e) ∧ 0 ≤ z ∧ TauCeti.excessAt x 0 = -z ∧
        (∀ j : CAVertex I, j.1 ≠ 0 → j.1 ≠ I.L → TauCeti.excessAt x j = 0) ∧
        TauCeti.excessAt x (caSink I) = z ∧
        (∀ j : CAVertex I, 0 < j.1 → j.1 < I.L → ∀ q : Fin I.Q,
          caInColorSum I x j q.castSucc ≤ caOutOtherSum I x j q.castSucc) := by rfl

/-- Constructor for `IsCAAFCore` deriving sink excess conservation automatically. -/
theorem IsCAAFCore.of_interior {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (hx : ∀ i j (e : CAArc I i j), 0 ≤ x e) (hz : 0 ≤ z)
    (hsrc : TauCeti.excessAt x 0 = -z)
    (hint : ∀ j : CAVertex I, j.1 ≠ 0 → j.1 ≠ I.L → TauCeti.excessAt x j = 0)
    (halt : ∀ j : CAVertex I, 0 < j.1 → j.1 < I.L → ∀ q : Fin I.Q,
      caInColorSum I x j q.castSucc ≤ caOutOtherSum I x j q.castSucc) :
    IsCAAFCore I x z := by
  refine ⟨hx, hz, hsrc, hint, ?_, halt⟩
  have hrel := TauCeti.excessAt_source_eq_neg_sink x (s := (0 : CAVertex I)) (t := caSink I)
    fun v hv0 hvL ↦
      hint v (fun h ↦ hv0 (Fin.ext (by simp [h]))) (fun h ↦ hvL (Fin.ext (by simp [h])))
  linarith

theorem isCAAFCore_zero (I : CBPPInstance) :
    IsCAAFCore I (0 : TauCeti.Assignment (CAArc I) ℝ) 0 := by
  refine ⟨fun _ _ _ ↦ le_rfl, le_rfl, ?_, fun _ _ _ ↦ ?_, ?_, fun _ _ _ _ ↦ ?_⟩ <;> simp

theorem IsCAAFCore.add {I : CBPPInstance} {x y : TauCeti.Assignment (CAArc I) ℝ} {zx zy : ℝ}
    (hx : IsCAAFCore I x zx) (hy : IsCAAFCore I y zy) : IsCAAFCore I (x + y) (zx + zy) := by
  rcases hx with ⟨hx0, hzx0, hxsrc, hxint, _, hxalt⟩
  rcases hy with ⟨hy0, hzy0, hysrc, hyint, _, hyalt⟩
  refine IsCAAFCore.of_interior (fun i j e ↦ add_nonneg (hx0 i j e) (hy0 i j e))
    (add_nonneg hzx0 hzy0) ?_ ?_ ?_
  · rw [TauCeti.excessAt_add, hxsrc, hysrc]; ring
  · intro j hj0 hjL; rw [TauCeti.excessAt_add, hxint j hj0 hjL, hyint j hj0 hjL, add_zero]
  · intro j hj0 hjL q; rw [caInColorSum_add, caOutOtherSum_add]
    exact add_le_add (hxalt j hj0 hjL q) (hyalt j hj0 hjL q)

/-- Any `AF_ca` core flow with `z = 0` must vanish identically because `G_ca` is acyclic. -/
theorem ca_eq_zero_of_isCAAFCore_zero {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} (h : IsCAAFCore I x 0) : x = 0 := by
  rcases h with ⟨hnonneg, _, hsrc, hint, _, _⟩
  have hout : ∀ n : ℕ, ∀ i : CAVertex I, i.1 = n →
      ∀ (j : CAVertex I) (e : CAArc I i j), x e = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i rfl j e
      have hin0 : caInSum I x i = 0 := by
        rw [caInSum_def]
        exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e' _ ↦ ih u.1 e'.lt u rfl i e'
      have hout0 : caOutSum I x i = 0 := by
        by_cases hi0 : i.1 = 0
        · obtain rfl : i = 0 := Fin.ext hi0; linarith [ca_excessAt_eq I x 0, hsrc, hin0]
        · by_cases hiL : i.1 = I.L
          · obtain rfl : i = caSink I := Fin.ext hiL; exact caOutSum_at_sink I x
          · linarith [ca_excessAt_eq I x i, hint i hi0 hiL, hin0]
      rw [caOutSum_def] at hout0
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun e' _ ↦ hnonneg i k e').1 hout0 j (Finset.mem_univ j)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hnonneg i j e').1
        hj0 e (Finset.mem_univ e)
  funext i j e; exact hout i.1 i rfl j e

/-- Feasibility of `(x, z)` for the LP relaxation of `AF_ca`. -/
def IsCAAFLPRelaxFeasible (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) : Prop :=
  IsCAAFCore I x z ∧ ∀ u : Fin I.m, caDemandSum I x u = (I.demand u : ℝ)

theorem isCAAFLPRelaxFeasible_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (z : ℝ) : IsCAAFLPRelaxFeasible I x z ↔
      IsCAAFCore I x z ∧ ∀ u : Fin I.m, caDemandSum I x u = (I.demand u : ℝ) := by rfl

/-- Integrality condition for an `AF_ca` assignment `(x, z)`. -/
def IsCAIntegral (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) : Prop :=
  (∃ zn : ℕ, z = zn) ∧ ∀ i j (e : CAArc I i j), ∃ xn : ℕ, x e = xn

theorem isCAIntegral_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) :
    IsCAIntegral I x z ↔ (∃ zn : ℕ, z = zn) ∧ ∀ i j (e : CAArc I i j), ∃ xn : ℕ, x e = xn := by
  rfl

/-- Integer (MILP) feasibility for `AF_ca`. -/
def IsCAAFFeasible (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) : Prop :=
  IsCAAFLPRelaxFeasible I x z ∧ IsCAIntegral I x z

theorem isCAAFFeasible_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ) :
    IsCAAFFeasible I x z ↔ IsCAAFLPRelaxFeasible I x z ∧ IsCAIntegral I x z := by rfl


end Papers.arxiv_2305_15291
